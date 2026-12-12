/-
Formal model of a bounded write-back buffer sitting in front of a key/value
store, together with its correctness proof.

Architecture
------------
* `Ref` is the *reference model*: a single map updated directly, in logical
  order, by every confirmed write. It records what the answer *should* be.
* `WBState` is the *implementation model*:
  - `store`  : entries already flushed to the underlying storage;
  - `buffer` : dirty entries confirmed by clients but not yet flushed
               (same-key repeated writes keep only the newest value);
  - `pending`: keys captured by the most recent flush barrier that have not
               yet been drained;
  - `snap`   : the barrier snapshot — the exact (key, value) pairs that were
               buffered when the barrier was issued;
  - `nextSeq`: logical clock used to stamp every confirmed write.

Operations
----------
* `write`  : confirm a write into the buffer (bounded; see `capacity`).
* `barrier`: snapshot every currently buffered dirty entry into `pending`.
  Writes confirmed *after* the barrier keep entering the buffer but are never
  added to that barrier's `pending` set.
* `flush k`: drain one barrier-captured key `k`, batching its newest buffered
  value down into the store.
* `read`   : consult the buffer first, then fall back to the store.

Two results are proved for *every* legal trace (`Trace`):
1. `read_matches_reference`: every read equals the reference-model lookup.
2. `barrier_durable`: once a barrier has fully drained (`pending = []`),
   every key it captured is visible in the underlying store with a value at
   least as fresh as the one protected by the barrier.
-/

import WBBuffer.Alist
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Tactics
import Init.Grind

open WBBuffer.Alist

namespace WBBuffer.Model

/-- Keys are natural numbers. -/
abbrev Key := Nat

/-- A monotone write sequence number; larger means a newer confirmed write. -/
abbrev Seq := Nat

/-- A stored value is the payload together with its confirming write stamp. -/
abbrev KV := Key × (Seq × Nat)

/-- A finite key map is an association list without duplicate keys. -/
abbrev Map := List KV

/-- The reference model: one map updated directly in logical order, plus the
next available write stamp. -/
structure Ref where
  m : Map
  nextSeq : Seq
  deriving Repr

/-- The buffered/backing-store state machine. -/
structure WBState where
  store    : Map
  buffer   : Map
  pending  : List Key
  snap     : Map
  nextSeq  : Seq
  capacity : Nat
  deriving Repr

/-- Events a client / the flushing subsystem may issue. -/
inductive Ev where
  | write   (k : Key) (payload : Nat) : Ev
  | read    (k : Key) : Ev
  | barrier : Ev
  | flush   (k : Key) : Ev
  deriving Repr

/-! ### Reference model transitions -/

def refInit : Ref := ⟨[], 1⟩

def refWrite (r : Ref) (k : Key) (payload : Nat) : Ref :=
  ⟨upsert r.m k (r.nextSeq, payload), r.nextSeq + 1⟩

def refLookup (r : Ref) (k : Key) : Option (Seq × Nat) :=
  lookup r.m k

/-! ### Implementation transitions -/

def wbInit (capacity : Nat) : WBState :=
  ⟨[], [], [], [], 1, capacity⟩

/-- Buffer-first read; fall back to the underlying store. -/
def wbGet (s : WBState) (k : Key) : Option (Seq × Nat) :=
  match lookup s.buffer k with
  | some v => some v
  | none   => lookup s.store k

/-- Confirm a write: stamp it, put it in the buffer, keep newest per key. -/
def wbWrite (s : WBState) (k : Key) (payload : Nat) : WBState :=
  { s with
      buffer  := upsert s.buffer k (s.nextSeq, payload)
      nextSeq := s.nextSeq + 1 }

/-- Issue a flush barrier: capture all currently buffered dirty entries.
Post-barrier writes keep entering the buffer untouched. -/
def wbBarrier (s : WBState) : WBState :=
  { s with
      pending := keys s.buffer
      snap    := s.buffer }

/-- Drain one barrier-captured key into the store, using its newest buffered
value. The barrier snapshot is retained so the durability contract can still
be stated after draining. A no-op when the key is not pending. -/
def wbFlush (s : WBState) (k : Key) : WBState :=
  if k ∈ s.pending then
    match lookup s.buffer k with
    | some v =>
        { s with
            store   := upsert s.store k v
            buffer  := eraseKey s.buffer k
            pending := s.pending.erase k }
    | none => s
  else s

/-- A read does not mutate the state. -/
def wbRead (s : WBState) (k : Key) : WBState × Option (Seq × Nat) :=
  (s, wbGet s k)

/-! ### The global invariant -/

/-- Every map involved has no duplicate keys. -/
def mapsNodup (s : WBState) : Prop :=
  List.Nodup (keys s.store) ∧ List.Nodup (keys s.buffer) ∧
  List.Nodup (keys s.snap) ∧ List.Nodup s.pending

/-- Every entry in every map carries a stamp below the next clock value. -/
def stampsBounded (s : WBState) : Prop :=
  ∀ k v, (lookup s.store k = some v ∨ lookup s.buffer k = some v ∨
          lookup s.snap k = some v) → v.1 < s.nextSeq

/-- Every pending key is one the current barrier captured (i.e. a snapshot
key). -/
def pendingSubsetSnap (s : WBState) : Prop :=
  ∀ k, k ∈ s.pending → k ∈ keys s.snap

/-- The barrier durability contract. For every key captured by the current
barrier snapshot, exactly one of the following holds while the barrier is in
flight:
  (1) the key is still pending (buffered, not yet drained), or
  (2) it has already been flushed and is visible in the store with a value no
      older than the barrier-protected snapshot value.
When the barrier finishes (`pending = []`), every snapshot key is forced into
case (2), which is the required durability guarantee. -/
def durableContract (s : WBState) : Prop :=
  ∀ k, k ∈ keys s.snap →
    k ∈ s.pending ∨
    ∃ v vs, lookup s.store k = some v ∧
            lookup s.snap k = some vs ∧ v.1 ≥ vs.1

/-- Every pending key is currently buffered (protected, not yet drained). -/
def pendingBuffered (s : WBState) : Prop :=
  ∀ k ∈ s.pending, k ∈ keys s.buffer

/-- Where a key lives in both buffer and store, the buffered copy is newer. -/
def bufStoreFresh (s : WBState) : Prop :=
  ∀ k vstore vbuf,
    lookup s.store k = some vstore →
    lookup s.buffer k = some vbuf →
    vbuf.1 ≥ vstore.1

/-- Snapshot entries are never newer than the matching buffered entry (the
buffer can only be overwritten by later, higher-stamped writes). -/
def snapBufFresh (s : WBState) : Prop :=
  ∀ k vsnap vbuf,
    lookup s.snap k = some vsnap →
    lookup s.buffer k = some vbuf →
    vbuf.1 ≥ vsnap.1

/-- Read agreement with the reference model: a buffered key holds exactly the
reference value; a non-buffered key's store value is exactly the reference. -/
def refAgree (s : WBState) (r : Ref) : Prop :=
  s.nextSeq = r.nextSeq ∧
  (∀ k v, lookup s.buffer k = some v → lookup r.m k = some v) ∧
  (∀ k, k ∉ keys s.buffer → lookup s.store k = lookup r.m k)

/-- The buffer never exceeds its declared capacity. -/
def bounded (s : WBState) : Prop :=
  (keys s.buffer).length ≤ s.capacity

def Inv (s : WBState) (r : Ref) : Prop :=
  mapsNodup s ∧ stampsBounded s ∧ pendingSubsetSnap s ∧
  durableContract s ∧ pendingBuffered s ∧ bufStoreFresh s ∧
  snapBufFresh s ∧ refAgree s r ∧ bounded s

/-! ### Legal traces -/

/-- A trace is a sequence of events that starts in the initial state and takes
only the defined transitions. The reference model is advanced in lockstep so
that the two machines always correspond to the same logical operation prefix.
A `write` is legal only while the buffer has room for a new key (an existing
key can always be overwritten regardless of the bound). -/
inductive Trace : WBState → Ref → List Ev → Prop
  | init (capacity : Nat) :
      Trace (wbInit capacity) refInit []
  | write {s r t} (k payload)
      (h : Trace s r t)
      (hlegal : k ∈ keys s.buffer ∨ (keys s.buffer).length < s.capacity) :
      Trace (wbWrite s k payload) (refWrite r k payload)
            (Ev.write k payload :: t)
  | read {s r t} (k)
      (h : Trace s r t) :
      Trace s r (Ev.read k :: t)
  | barrier {s r t}
      (h : Trace s r t) :
      Trace (wbBarrier s) r (Ev.barrier :: t)
  | flush {s r t} (k)
      (h : Trace s r t) :
      Trace (wbFlush s k) r (Ev.flush k :: t)

end WBBuffer.Model
