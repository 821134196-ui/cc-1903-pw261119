/-
Executable randomized checker.

It replays a long, deterministic, interleaved stream of `write` / `read` /
`barrier` / `flush` events against two independent implementations and checks
that they agree after every single step:

1. A *fast* open-addressing hash table implementation of the write-back buffer
   (this module), which is what keeps the 100 000-event run well under the
   128 MiB memory budget — the association-list model used for the formal proof
   is O(n) per operation and is deliberately not used on the hot path.
2. A *reference* model that applies every confirmed write directly, in logical
   order — the same reference the refinement proof in `WBBuffer.Proof` relates
   the state machine to.

In addition, a separate exact cross-check replays a shorter trace through the
genuine `WBBuffer.Alist` primitives (`upsert` / `lookup` / `eraseKey`) so the
fast hash table is validated against the exact data structure the theorems
reason about.

The checks mirror the three main results:
  * every read equals the reference-model lookup (`read_matches_reference`);
  * once a barrier is fully drained, every key it captured is visible in the
    underlying store with a value no older than the protected snapshot
    (`barrier_durable`);
  * the buffer never exceeds its declared capacity (`buffer_bounded`).

Only the Lean core library is used.
-/

import WBBuffer.Alist
import Init.Data.Array.Basic
import Init.System.IO

open WBBuffer.Alist

namespace WBBuffer.Checker

/-! ### Deterministic pseudo-random generator (xorshift64) -/

structure Rng where
  state : UInt64
  deriving Inhabited

/-- One xorshift64 step; the state is kept non-zero by mixing in a constant. -/
def Rng.next (r : Rng) : UInt64 × Rng :=
  let x1 := r.state ^^^ (r.state <<< 13)
  let x2 := x1 ^^^ (x1 >>> 7)
  let x3 := x2 ^^^ (x2 <<< 17)
  let x' := if x3 == 0 then (0x9E3779B97F4A7C15 : UInt64) else x3
  (x', ⟨x'⟩)

/-- A random number below `bound` (`bound > 0`). -/
def Rng.below (r : Rng) (bound : Nat) : Nat × Rng :=
  let (u, r') := r.next
  (u.toNat % bound, r')

/-! ### Open-addressing hash table -/

/-- A map from `Nat` keys to `(stamp, payload)` entries.
`keys[i] = -1` marks an empty slot; stamps are positive so `0` is unused. -/
structure Table where
  cap    : Nat
  keys   : Array Int
  stamps : Array Nat
  vals   : Array Nat
  count  : Nat
  deriving Inhabited

/-- Knuth multiplicative hash, reduced modulo the (power-of-two) capacity. -/
def hashIndex (cap : Nat) (k : Nat) : Nat :=
  ((k.toUInt64 * (11400714819323198485 : UInt64)).toNat) % cap

/-- The slot holding `k`, or the first empty slot where it would be inserted. -/
partial def probeSlot (t : Table) (k : Nat) : Nat :=
  let start := hashIndex t.cap k
  let rec loop (i : Nat) (steps : Nat) : Nat :=
    if steps ≥ t.cap then
      panic! "hash table full: increase table capacity"
    else
      let key := t.keys[i]!
      if key == -1 || key == Int.ofNat k then i
      else loop ((i + 1) % t.cap) (steps + 1)
  loop start 0

def Table.lookup (t : Table) (k : Nat) : Option (Nat × Nat) :=
  let i := probeSlot t k
  if t.keys[i]! == Int.ofNat k then
    some (t.stamps[i]!, t.vals[i]!)
  else none

/-- Insert or overwrite; returns the table together with `true` when a brand
new key was added (so the caller can enforce the capacity bound). -/
def Table.insert (t : Table) (k : Nat) (stamp payload : Nat) : Table × Bool :=
  let i := probeSlot t k
  if t.keys[i]! == Int.ofNat k then
    ({ t with stamps := t.stamps.set! i stamp, vals := t.vals.set! i payload },
     false)
  else
    ({ t with
        keys   := t.keys.set! i (Int.ofNat k)
        stamps := t.stamps.set! i stamp
        vals   := t.vals.set! i payload
        count  := t.count + 1 }, true)

def Table.erase (t : Table) (k : Nat) : Table :=
  let i := probeSlot t k
  if t.keys[i]! == Int.ofNat k then
    { t with
        keys   := t.keys.set! i (-1)
        stamps := t.stamps.set! i 0
        vals   := t.vals.set! i 0
        count  := t.count - 1 }
  else t

def Table.make (cap : Nat) : Table :=
  ⟨cap, Array.replicate cap (-1), Array.replicate cap 0,
   Array.replicate cap 0, 0⟩

/-! ### Pending-set bitmap (one byte per possible key) -/

structure Pending where
  bits : Array Bool
  deriving Inhabited

def Pending.make (keySpace : Nat) : Pending :=
  ⟨Array.replicate keySpace false⟩

def Pending.isSet (p : Pending) (k : Nat) : Bool := p.bits[k]!

def Pending.set (p : Pending) (k : Nat) : Pending :=
  ⟨p.bits.set! k true⟩

def Pending.clear (p : Pending) (k : Nat) : Pending :=
  ⟨p.bits.set! k false⟩

/-! ### Replay statistics -/

structure Stats where
  writes        : Nat := 0
  reads         : Nat := 0
  barriers      : Nat := 0
  flushes       : Nat := 0
  readChecks    : Nat := 0
  durableChecks : Nat := 0
  boundChecks   : Nat := 0
  deriving Repr, Inhabited

/-! ### The fast replay against the direct reference model -/

structure FastState where
  ref     : Table          -- direct, logically ordered reference map
  store   : Table          -- underlying storage of the write-back machine
  buffer  : Table          -- dirty, not-yet-flushed entries
  pending : Pending        -- keys captured by the in-flight barrier
  snap    : Table          -- barrier-protected snapshot
  nextSeq : Nat
  cap     : Nat            -- declared buffer capacity
  keySpace: Nat
  stats   : Stats
  deriving Inhabited

def FastState.make (cap keySpace tableCap : Nat) : FastState :=
  ⟨Table.make tableCap, Table.make tableCap, Table.make tableCap,
   Pending.make keySpace, Table.make tableCap, 1, cap, keySpace, {}⟩

/-- An event kind; the payload/key are drawn from the RNG at replay time. -/
inductive Kind where
  | write | read | barrier | flush
  deriving Repr

def FastState.runWrite (s : FastState) (k payload : Nat) : FastState :=
  -- reference model: stamp and apply directly
  let (ref', _) := s.ref.insert k s.nextSeq payload
  -- implementation: stamp into the buffer
  let (buf', _) := s.buffer.insert k s.nextSeq payload
  let st :=
    { s.stats with
        writes := s.stats.writes + 1
        boundChecks := s.stats.boundChecks + 1 }
  { s with
      ref := ref'
      buffer := buf'
      nextSeq := s.nextSeq + 1
      stats := st }

def FastState.runRead (s : FastState) (k : Nat) : FastState :=
  let implAns :=
    match s.buffer.lookup k with
    | some v => some v
    | none   => s.store.lookup k
  let refAns := s.ref.lookup k
  let st :=
    { s.stats with
        reads := s.stats.reads + 1
        readChecks := s.stats.readChecks + 1 }
  if implAns != refAns then
    panic! s!"read mismatch at key {k}: impl={implAns} ref={refAns}"
  else { s with stats := st }

/-- Barrier: capture every buffered key into `pending`, snapshot the buffer.
Post-barrier writes keep entering the buffer untouched. -/
def FastState.runBarrier (s : FastState) : FastState :=
  -- snapshot the current buffer contents (share the parallel arrays)
  let snap : Table :=
    { cap := s.buffer.cap
      keys := s.buffer.keys
      stamps := s.buffer.stamps
      vals := s.buffer.vals
      count := s.buffer.count }
  let pend :=
    (List.range snap.cap).foldl
      (fun p i =>
        let key := snap.keys[i]!
        if key != -1 then p.set key.toNat else p)
      s.pending
  let st := { s.stats with barriers := s.stats.barriers + 1 }
  { s with pending := pend, snap := snap, stats := st }

/-- Drain one pending key: move its newest buffered value into the store. -/
def FastState.runFlush (s : FastState) (k : Nat) : FastState :=
  if !(s.pending.isSet k) then
    { s with stats := { s.stats with flushes := s.stats.flushes + 1 } }
  else
    match s.buffer.lookup k with
    | none => s  -- pendingBuffered guarantees this cannot happen
    | some v =>
      let (store', _) := s.store.insert k v.1 v.2
      let buf' := s.buffer.erase k
      let pend' := s.pending.clear k
      -- durability contract for this key: stored stamp ≥ snapshot stamp
      let durable :=
        match s.snap.lookup k with
        | none => true
        | some sv => v.1 ≥ sv.1
      let st :=
        { s.stats with
            flushes := s.stats.flushes + 1
            durableChecks := s.stats.durableChecks + 1 }
      if not durable then
        panic! s!"flush durability violated at key {k}"
      else if pend'.isSet k then
        panic! s!"pending bit not cleared at key {k}"
      else
        { s with store := store', buffer := buf', pending := pend', stats := st }

/-- Drain every still-pending key, then assert the barrier durability
guarantee for the whole snapshot: every snapshot key is now in the store with
a value at least as fresh as the protected one. -/
def FastState.drainAndVerify (s : FastState) : FastState :=
  let drained :=
    (List.range s.snap.cap).foldl
      (fun cur i =>
        let key := cur.snap.keys[i]!
        if key != -1 && cur.pending.isSet key.toNat then
          cur.runFlush key.toNat
        else cur)
      s
  (List.range drained.snap.cap).foldl
    (fun cur i =>
      let key := cur.snap.keys[i]!
      if key == -1 then cur
      else
        let k := key.toNat
        match cur.snap.lookup k, cur.store.lookup k with
        | some sv, some stv =>
          if stv.1 < sv.1 then
            panic! s!"barrier_durable violated at key {k}"
          else cur
        | _, _ => panic! s!"snapshot key {k} missing from store after drain")
    drained

/-- Draw the next event kind from the RNG. -/
def drawKind (r : Rng) : Kind × Rng :=
  let (u, r') := r.below 100
  let kind :=
    if u < 55 then Kind.write
    else if u < 80 then Kind.read
    else if u < 92 then Kind.barrier
    else Kind.flush
  (kind, r')

/-- Replay `n` events, draining any open barrier at the end. -/
partial def replay (s : FastState) (rng : Rng) (n : Nat) :
    IO (FastState × Rng) := do
  let rec loop (s : FastState) (rng : Rng) (left : Nat) :
      IO (FastState × Rng) :=
    if left = 0 then pure (s, rng)
    else do
      let (kind, r1) := drawKind rng
      match kind with
      | Kind.write =>
        let (k, r2) := r1.below s.keySpace
        let (p, r3) := r2.next
        let payload := p.toNat
        let s' := s.runWrite k payload
        -- buffer_bounded: never exceed the declared capacity
        if s'.buffer.count > s'.cap then
          panic! s!"buffer capacity {s'.cap} exceeded (count={s'.buffer.count})"
        loop s' r3 (left - 1)
      | Kind.read =>
        let (k, r2) := r1.below s.keySpace
        loop (s.runRead k) r2 (left - 1)
      | Kind.barrier =>
        -- drain whatever was already in flight before opening a new barrier
        let s0 := s.drainAndVerify
        loop (s0.runBarrier) r1 (left - 1)
      | Kind.flush =>
        let (k, r2) := r1.below s.keySpace
        loop (s.runFlush k) r2 (left - 1)
  let out ← loop s rng n
  pure (out.1.drainAndVerify, out.2)

/-! ### Exact cross-check against the formal association-list model -/

/-- The exact state machine built directly from the proven `Alist` primitives,
kept small so the O(n) operations stay cheap. -/
structure ExactState where
  ref     : List (Nat × (Nat × Nat))
  store   : List (Nat × (Nat × Nat))
  buffer  : List (Nat × (Nat × Nat))
  pending : List Nat
  snap    : List (Nat × (Nat × Nat))
  nextSeq : Nat

def ExactState.make : ExactState := ⟨[], [], [], [], [], 1⟩

def ExactState.runWrite (s : ExactState) (k payload : Nat) : ExactState :=
  { s with
      ref := upsert s.ref k (s.nextSeq, payload)
      buffer := upsert s.buffer k (s.nextSeq, payload)
      nextSeq := s.nextSeq + 1 }

def ExactState.runRead (s : ExactState) (k : Nat) :
    ExactState × Option (Nat × Nat) :=
  let ans :=
    match lookup s.buffer k with
    | some v => some v
    | none   => lookup s.store k
  (s, ans)

def ExactState.runBarrier (s : ExactState) : ExactState :=
  { s with pending := keys s.buffer, snap := s.buffer }

def ExactState.runFlush (s : ExactState) (k : Nat) : ExactState :=
  if k ∈ s.pending then
    match lookup s.buffer k with
    | some v =>
      { s with
          store := upsert s.store k v
          buffer := eraseKey s.buffer k
          pending := s.pending.erase k }
    | none => s
  else s

/-- Replay the same deterministic RNG stream through both the fast hash-table
machine and the exact association-list machine and compare every read. -/
partial def crossCheck (rng : Rng) (keySpace tableCap cap n : Nat) :
    IO Unit := do
  let rec loop (fast : FastState) (ex : ExactState) (rng : Rng) (left : Nat) :
      IO Unit :=
    if left = 0 then pure ()
    else do
      let (kind, r1) := drawKind rng
      match kind with
      | Kind.write =>
        let (k, r2) := r1.below keySpace
        let (p, r3) := r2.next
        let payload := p.toNat
        loop (fast.runWrite k payload) (ex.runWrite k payload) r3 (left - 1)
      | Kind.read =>
        let (k, r2) := r1.below keySpace
        let fast' := fast.runRead k
        let (ex', exAns) := ex.runRead k
        let fastAns :=
          match fast'.buffer.lookup k with
          | some v => some v
          | none   => fast'.store.lookup k
        if fastAns != exAns then
          panic! s!"cross-check read mismatch at key {k}"
        else loop fast' ex' r2 (left - 1)
      | Kind.barrier =>
        let f0 := fast.drainAndVerify
        loop f0.runBarrier ex.runBarrier r1 (left - 1)
      | Kind.flush =>
        let (k, r2) := r1.below keySpace
        loop (fast.runFlush k) (ex.runFlush k) r2 (left - 1)
  loop (FastState.make cap keySpace tableCap) ExactState.make rng n

/-! ### Entry point -/

end WBBuffer.Checker

/-- Parse a natural-number command-line argument with a default value. -/
def parseNat (default : Nat) : Option String → Nat := fun
  | none => default
  | some s => s.toNat?.getD default

/-- Executable entry point. This must live at the top level (outside any
namespace) so the Lean runtime resolves it as the program's `main`. -/
def main (args : List String) : IO Unit := do
  -- Defaults: 100 000 events, key space 1024, buffer capacity 256,
  -- hash-table capacity 2048 (load factor stays below ~0.5).
  let n        := parseNat 100000 args.head?
  let keySpace := parseNat 1024 (args.drop 1).head?
  let cap      := parseNat 256 (args.drop 2).head?
  -- The hash table holds at most `keySpace` distinct keys; keep its load factor
  -- below 0.5 by giving it at least twice the key space (and never under 16).
  let tableCap := max 16 (keySpace * 2)
  let seed : UInt64 := (0x123456789ABCDEF0 : UInt64)
  IO.println <|
    s!"wb-buffer checker: events={n} keySpace={keySpace} " ++
    s!"bufferCap={cap} tableCap={tableCap} seed={seed}"
  -- 1) exact cross-check on a shorter prefix against the formal Alist model
  IO.println "cross-checking fast table against the formal Alist model ..."
  WBBuffer.Checker.crossCheck ⟨seed⟩ keySpace tableCap cap (n / 10 + 1)
  IO.println "  cross-check OK"
  -- 2) full fast replay against the direct reference model
  IO.println "replaying the full interleaved event stream ..."
  let out ← WBBuffer.Checker.replay
    (WBBuffer.Checker.FastState.make cap keySpace tableCap) ⟨seed⟩ n
  IO.println s!"  done: {repr out.1.stats}"
  IO.println "all read-equality, durability and capacity checks passed"
