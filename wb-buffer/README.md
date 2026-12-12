# Bounded write-back buffer — formal model, proofs, and randomized checker

A bounded write-back buffer sitting in front of a key/value store, modeled and
verified from scratch in **Lean 4** (`leanprover/lean4:v4.36.0`) using only the
core library — no `mathlib` or `std4`.

## What is modeled

A confirmed write first lands in a bounded buffer and is marked dirty. Repeated
writes to the same key keep only the newest value. When a flush **barrier**
arrives, the buffer snapshots the dirty entries confirmed *before* the barrier
and drains them, in batches, into the underlying store, while writes confirmed
*after* the barrier keep entering the buffer. Reads consult the buffer first
and fall back to the store.

### Modules

| File | Role |
| --- | --- |
| `WBBuffer/Alist.lean` | Association-list finite maps (`lookup`, `upsert`, `eraseKey`, `keys`) with the `List.Nodup (keys ·)` invariant, plus every lemma used below, proved by induction. |
| `WBBuffer/Model.lean` | The two machines, the global invariant, and the legal `Trace` predicate. |
| `WBBuffer/Proof.lean` | Preservation lemmas and the two main theorems. |
| `WBBuffer/Checker.lean` | The executable randomized checker (open-addressing hash table + reference model + exact cross-check). |

### The two machines

* **Reference model `Ref`** — one map updated *directly*, in logical order, by
  every confirmed write. It records the answer every read *should* return.
* **Implementation `WBState`** —
  - `store`   : entries already flushed to underlying storage;
  - `buffer`  : dirty entries confirmed but not yet flushed (one newest value per key);
  - `pending` : keys captured by the in-flight barrier, not yet drained;
  - `snap`    : the barrier snapshot — the exact `(key, value)` pairs buffered
    when the barrier was issued;
  - `nextSeq` : monotone logical clock that stamps every confirmed write.

Transitions: `wbWrite` (bounded), `wbBarrier` (snapshot into `pending`/`snap`),
`wbFlush k` (drain one captured key, retaining `snap`), `wbGet`/`wbRead`
(buffer first, then store). A `write` is legal only when the key is already
buffered (overwrite is always allowed) or the buffer is below capacity.

## Theorems

A nine-part global invariant `Inv` is shown to hold for every legal `Trace` by
induction, with one preservation lemma per transition (`init_inv`,
`inv_write`, `inv_barrier`, `inv_flush`, combined in `inv_preserves`). The
invariant covers no-duplicate-key maps, stamp bounds, `pending ⊆ snap`, the
durability contract, the pending⇒buffered property, buffer/snapshot freshness,
agreement with the reference, and the capacity bound.

The two requested consequences are then extracted:

1. **`read_matches_reference`** — for every legal trace and every key,
   `wbGet s k = refLookup r k`: each read exactly matches the reference model
   that performs all writes directly in logical order.
2. **`barrier_durable`** — once a barrier has fully drained
   (`s.pending = []`), every key it captured is visible in the underlying store
   with a value whose stamp is at least that of the barrier-protected snapshot
   value (`v.1 ≥ vs.1`).
3. **`buffer_bounded`** — the buffer never exceeds its declared capacity.

The durability argument hinges on `durableContract`: for each snapshot key,
either it is still pending, or it is already in the store no older than the
snapshot. Draining moves a key from the first disjunct to the second; an empty
`pending` forces every key into the second.

## Building and running

```sh
lake build           # builds the library (all proofs) and the `checker` exe
./.lake/build/bin/checker [events] [keySpace] [bufferCap]
```

Defaults are `events=100000`, `keySpace=1024`, `bufferCap=256`. The hash-table
capacity is chosen automatically as `max 16 (2 * keySpace)` so its load factor
stays below 0.5.

### What the checker verifies

A deterministic xorshift64 PRNG drives an interleaved stream of
write/read/barrier/flush events.

* Every **read** of the fast machine is compared against the direct reference
  map (the runtime counterpart of `read_matches_reference`).
* Every **flush** checks the stored stamp is at least the snapshot stamp, and
  after each barrier is fully drained every snapshot key is asserted present in
  the store no older than protected (the counterpart of `barrier_durable`).
* Every **write** re-checks the buffer never exceeds capacity
  (the counterpart of `buffer_bounded`).
* A separate **exact cross-check** replays a prefix through the genuine
  `WBBuffer.Alist` primitives (`upsert`/`lookup`/`eraseKey`) — the very data
  structure the proofs reason about — and compares it read-for-read against the
  fast hash table, validating the optimized implementation against the formal
  one.

Any violation calls `panic!` with the offending key and values, so the process
exits non-zero.

### Observed results (100 000 events, default parameters)

* all read-equality, durability, and capacity checks pass;
* peak resident set ≈ **1.5–10 MiB** depending on the filesystem/mount, well
  under the 128 MiB budget (a 1 000 000-event stress run stays ≈ 1.6 MiB on the
  build overlay);
* runtime ≈ 0.9 s for 100 000 events.

The checker deliberately does **not** use the O(n)-per-operation association
list on its hot path; it uses an open-addressing hash table over functional
arrays, which is what keeps the long replay small and fast. The association list
remains the data structure used by the formal model and by the exact
cross-check.

## Notes on the toolchain

Only core Lean is used (`Init.*`). Two version-specific facts worth knowing:

* The executable entry point `main` must be declared at the **top level**, not
  inside a namespace, otherwise the Lean runtime does not resolve it as the
  program entry point.
* Array mutation in this version uses `a.set! i v` and `a[i]!`; there is no
  `MArray` in core, so the checker relies on the runtime's in-place update of
  uniquely-referenced functional arrays.
