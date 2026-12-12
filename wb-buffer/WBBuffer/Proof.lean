/-
Proofs that the write-back buffer state machine satisfies its global invariant
under every legal trace, and the two main consequences:

* `read_matches_reference` — buffer-first reads agree with the reference model;
* `barrier_durable`        — a fully drained barrier has every captured key
                             visible in the underlying store with a value at
                             least as fresh as the protected snapshot value.

The proof is by induction on the `Trace` derivation, with one preservation
lemma per transition. Only the core Lean library is used.
-/

import WBBuffer.Model
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Tactics
import Init.Grind

open WBBuffer.Alist

namespace WBBuffer.Model

/-! ### Small helper facts -/

theorem lookup_buf_upsert (l : Map) (a : Key) (v : Seq × Nat) :
    lookup (upsert l a v) a = some v :=
  lookup_upsert l a v

/-- Membership in a key set gives an explicit value via lookup. -/
theorem mem_keys_exists {l : Map} {k : Key} (h : k ∈ keys l) :
    ∃ v, lookup l k = some v := by
  have hn : lookup l k ≠ none := by
    intro heq
    exact (lookup_eq_none_iff l k).mp heq h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists.mp hn
  exact ⟨v, hv.symm⟩

/-- When a flush actually drains key `k`, the affected fields have the
expected shape. -/
theorem flush_drains_fields {s : WBState} {k} (hkp : k ∈ s.pending)
    {v} (hlook : lookup s.buffer k = some v) :
    (wbFlush s k).store = upsert s.store k v ∧
    (wbFlush s k).buffer = eraseKey s.buffer k ∧
    (wbFlush s k).pending = s.pending.erase k ∧
    (wbFlush s k).snap = s.snap ∧
    (wbFlush s k).nextSeq = s.nextSeq ∧
    (wbFlush s k).capacity = s.capacity := by
  simp [wbFlush, hkp, hlook]

/-! ### Initialization -/

theorem init_inv (capacity : Nat) : Inv (wbInit capacity) refInit := by
  simp [Inv, mapsNodup, stampsBounded, pendingSubsetSnap, durableContract,
        pendingBuffered, bufStoreFresh, snapBufFresh, refAgree, bounded,
        wbInit, refInit, lookup_nil]

/-! ### Write preservation -/

theorem inv_write {s r k payload} (h : Inv s r)
    (hlegal : k ∈ keys s.buffer ∨ (keys s.buffer).length < s.capacity) :
    Inv (wbWrite s k payload) (refWrite r k payload) := by
  obtain ⟨hmap, hstamp, hpss, hdc, hpb, hbsf, hsbf, hra, hbnd⟩ := h
  obtain ⟨hseq, hbufagree, hstoreagree⟩ := hra
  have hbuf' : (wbWrite s k payload).buffer =
      upsert s.buffer k (s.nextSeq, payload) := by
    simp [wbWrite]
  have hseq' : (wbWrite s k payload).nextSeq =
      (refWrite r k payload).nextSeq := by
    simp [wbWrite, refWrite, hseq]
  have g1 : mapsNodup (wbWrite s k payload) :=
    ⟨hmap.1, nodup_keys_upsert hmap.2.1, hmap.2.2.1, hmap.2.2.2⟩
  have g2 : stampsBounded (wbWrite s k payload) := by
    intro c w hmem
    by_cases heq : c = k
    · -- c = k
      cases hmem with
      | inl hstore =>
        have hstore' : lookup s.store k = some w := by
          simpa [wbWrite] using (heq ▸ hstore)
        exact Nat.lt_succ_of_lt (hstamp k w (Or.inl hstore'))
      | inr hmem2 =>
        cases hmem2 with
        | inl hbuf =>
          have hbuf2 : lookup (wbWrite s k payload).buffer k = some w :=
            heq ▸ hbuf
          have hval : w = (s.nextSeq, payload) := by
            rw [hbuf', lookup_buf_upsert] at hbuf2
            exact (Option.some_inj.mp hbuf2).symm
          rw [hval]
          exact Nat.lt_succ_self _
        | inr hsnap =>
          exact Nat.lt_succ_of_lt (hstamp k w (Or.inr (Or.inr (heq ▸ hsnap))))
    · have hne : c ≠ k := heq
      rw [hbuf', lookup_upsert_ne hne] at hmem
      have : w.1 < s.nextSeq := hstamp c w hmem
      exact Nat.lt_succ_of_lt this
  have g5 : pendingBuffered (wbWrite s k payload) := by
    intro c hcp
    exact (mem_keys_upsert_iff s.buffer k c (s.nextSeq, payload)).mpr
      (Or.inr (hpb c hcp))
  have g6 : bufStoreFresh (wbWrite s k payload) := by
    intro c vstore vbuf hst hbu
    by_cases heq : c = k
    · -- c = k: vbuf must be the freshly stamped write
      have hst' : lookup s.store k = some vstore := by
        simpa [wbWrite] using (heq ▸ hst)
      have hfresh : lookup (wbWrite s k payload).buffer k = some vbuf :=
        heq ▸ hbu
      have hval : vbuf = (s.nextSeq, payload) := by
        rw [hbuf', lookup_buf_upsert] at hfresh
        exact (Option.some_inj.mp hfresh.symm)
      rw [hval]
      exact Nat.le_of_lt (hstamp k vstore (Or.inl hst'))
    · have hne : c ≠ k := heq
      rw [hbuf', lookup_upsert_ne hne] at hbu
      have hst' : lookup s.store c = some vstore := by
        simpa [wbWrite] using hst
      exact hbsf c vstore vbuf hst' hbu
  have g7 : snapBufFresh (wbWrite s k payload) := by
    intro c vsnap vbuf hsn hbu
    by_cases heq : c = k
    · have hsn' : lookup s.snap k = some vsnap := by
        simpa [wbWrite] using (heq ▸ hsn)
      have hfresh : lookup (wbWrite s k payload).buffer k = some vbuf :=
        heq ▸ hbu
      have hval : vbuf = (s.nextSeq, payload) := by
        rw [hbuf', lookup_buf_upsert] at hfresh
        exact (Option.some_inj.mp hfresh.symm)
      rw [hval]
      exact Nat.le_of_lt (hstamp k vsnap (Or.inr (Or.inr hsn')))
    · have hne : c ≠ k := heq
      rw [hbuf', lookup_upsert_ne hne] at hbu
      have hsn' : lookup s.snap c = some vsnap := by
        simpa [wbWrite] using hsn
      exact hsbf c vsnap vbuf hsn' hbu
  have g8 : refAgree (wbWrite s k payload) (refWrite r k payload) := by
    simp only [refAgree]
    constructor
    · exact hseq'
    · constructor
      · -- buffered value agrees with the reference map
        intro c w hbu
        by_cases heq : c = k
        · have hfresh : lookup (wbWrite s k payload).buffer k = some w :=
            heq ▸ hbu
          have hval : w = (s.nextSeq, payload) := by
            rw [hbuf', lookup_buf_upsert] at hfresh
            exact (Option.some_inj.mp hfresh).symm
          rw [hval]
          have hrefm : (refWrite r k payload).m =
              upsert r.m k (r.nextSeq, payload) := by
            simp [refWrite]
          rw [hrefm, heq, hseq.symm]
          rw [lookup_buf_upsert]
        · have hne : c ≠ k := heq
          rw [hbuf', lookup_upsert_ne hne] at hbu
          have h3 := hbufagree c w hbu
          simpa [refWrite, lookup_upsert_ne hne] using h3
      · -- non-buffered keys: store agrees with the reference map
        intro c hc
        by_cases heq : c = k
        · have h4 : k ∈ keys (wbWrite s k payload).buffer := by
            rw [hbuf']
            exact (mem_keys_upsert_iff s.buffer k k (s.nextSeq, payload)).mpr
              (Or.inl rfl)
          exact absurd h4 (by rwa [heq] at hc)
        · have hne : c ≠ k := heq
          have hnot : c ∉ keys s.buffer := by
            intro h5
            have h6 : c ∈ keys (wbWrite s k payload).buffer := by
              rw [hbuf']
              exact (mem_keys_upsert_iff s.buffer k c (s.nextSeq, payload)).mpr
                (Or.inr h5)
            exact hc h6
          have h7 := hstoreagree c hnot
          have hgoal : lookup (wbWrite s k payload).store c =
              lookup (refWrite r k payload).m c := by
            simpa [wbWrite, refWrite, lookup_upsert_ne hne] using h7
          exact hgoal
  have g9 : bounded (wbWrite s k payload) := by
    simp only [bounded]
    by_cases hk : k ∈ keys s.buffer
    · rw [hbuf', length_keys_upsert_of_mem hk]
      exact hbnd
    · have hcapw : (wbWrite s k payload).capacity = s.capacity := by
        simp [wbWrite]
      simp only [hcapw]
      rw [hbuf', length_keys_upsert_of_not_mem hk]
      obtain hlegal' | hlegal' := hlegal
      · exact absurd hlegal' hk
      · exact Nat.succ_le_iff.mpr hlegal'
  exact ⟨g1, g2, hpss, hdc, g5, g6, g7, g8, g9⟩

/-! ### Barrier preservation -/

theorem inv_barrier {s r} (h : Inv s r) : Inv (wbBarrier s) r := by
  obtain ⟨hmap, hstamp, _, _, _, hbsf, hsbf, hra, hbnd⟩ := h
  have hpending : (wbBarrier s).pending = keys s.buffer := by
    simp [wbBarrier]
  have hsnap : (wbBarrier s).snap = s.buffer := by
    simp [wbBarrier]
  have g1 : mapsNodup (wbBarrier s) :=
    ⟨hmap.1, hmap.2.1, hmap.2.1, hmap.2.1⟩
  have g2 : stampsBounded (wbBarrier s) := by
    intro c w hmem
    rw [hsnap] at hmem
    obtain h1 | h2 | h3 := hmem
    · exact hstamp c w (Or.inl h1)
    · exact hstamp c w (Or.inr (Or.inl h2))
    · exact hstamp c w (Or.inr (Or.inl h3))
  have g3 : pendingSubsetSnap (wbBarrier s) := by
    intro c hc
    rw [hpending] at hc
    rw [hsnap]
    exact hc
  have g4 : durableContract (wbBarrier s) := by
    intro c hc
    rw [hsnap] at hc
    exact Or.inl (by rwa [hpending])
  have g5 : pendingBuffered (wbBarrier s) := by
    intro c hc
    rw [hpending] at hc
    simpa [wbBarrier] using hc
  have g7 : snapBufFresh (wbBarrier s) := by
    intro c vsnap vbuf hsn hbu
    rw [hsnap] at hsn
    have heq : vsnap = vbuf := Option.some_inj.mp (hsn ▸ hbu)
    rw [heq]
    exact Nat.le_refl _
  exact ⟨g1, g2, g3, g4, g5, hbsf, g7, hra, hbnd⟩

/-! ### Flush preservation -/

theorem inv_flush {s r k} (h : Inv s r) : Inv (wbFlush s k) r := by
  have hinv := h
  obtain ⟨hmap, hstamp, hpss, hdc, hpb, hbsf, hsbf, hra, hbnd⟩ := h
  obtain ⟨hseq, hbufagree, hstoreagree⟩ := hra
  by_cases hkp : k ∈ s.pending
  · -- the key is pending, hence buffered, hence the flush drains it
    have hkb : k ∈ keys s.buffer := hpb k hkp
    obtain ⟨v, hlook⟩ := mem_keys_exists hkb
    have hf := flush_drains_fields hkp hlook
    have hstore' : (wbFlush s k).store = upsert s.store k v := hf.1
    have hbuf' : (wbFlush s k).buffer = eraseKey s.buffer k := hf.2.1
    have hpend' : (wbFlush s k).pending = s.pending.erase k := hf.2.2.1
    have hsnap' : (wbFlush s k).snap = s.snap := hf.2.2.2.1
    have hnext : (wbFlush s k).nextSeq = s.nextSeq := hf.2.2.2.2.1
    have hcap : (wbFlush s k).capacity = s.capacity := hf.2.2.2.2.2
    have g1 : mapsNodup (wbFlush s k) := by
      simp only [mapsNodup]
      rw [hstore', hbuf', hpend', hsnap']
      exact ⟨nodup_keys_upsert hmap.1, nodup_keys_eraseKey hmap.2.1,
             hmap.2.2.1, hmap.2.2.2.erase k⟩
    have g2 : stampsBounded (wbFlush s k) := by
      intro c w hmem
      obtain h1 | h2 | h3 := hmem
      · -- entry reached through the new store
        by_cases heq : c = k
        · have hck : c = k := heq
          rw [hck] at h1
          rw [hstore', lookup_buf_upsert] at h1
          have hvw : v = w := Option.some_inj.mp h1
          rw [hnext, ←hvw]
          exact hstamp k v (Or.inr (Or.inl hlook))
        · have hne : c ≠ k := heq
          rw [hstore', lookup_upsert_ne hne] at h1
          rw [hnext]
          exact hstamp c w (Or.inl h1)
      · -- entry reached through the reduced buffer
        by_cases heq : c = k
        · have hck : c = k := heq
          rw [hck] at h2
          rw [hbuf'] at h2
          have hne2 : lookup (eraseKey s.buffer k) k = none :=
            lookup_erase hmap.2.1 k
          rw [hne2] at h2
          simp at h2
        · have hne : c ≠ k := heq
          rw [hbuf', lookup_erase_ne hne] at h2
          rw [hnext]
          exact hstamp c w (Or.inr (Or.inl h2))
      · -- the snapshot is retained unchanged
        rw [hsnap'] at h3
        rw [hnext]
        exact hstamp c w (Or.inr (Or.inr h3))
    have g3 : pendingSubsetSnap (wbFlush s k) := by
      intro c hc
      have hcp : c ∈ s.pending.erase k := by
        rw [←hpend']; exact hc
      have hcs : c ∈ keys s.snap := hpss c (List.mem_of_mem_erase hcp)
      rw [hsnap']
      exact hcs
    have g4 : durableContract (wbFlush s k) := by
      intro c hcsnap
      rw [hsnap'] at hcsnap
      by_cases heq : c = k
      · have hck : c = k := heq
        have hksnap : k ∈ keys s.snap := hpss k hkp
        obtain ⟨vs, hvs⟩ := mem_keys_exists hksnap
        have hge : v.1 ≥ vs.1 := hsbf k vs v hvs hlook
        have hstorek : lookup (wbFlush s k).store k = some v := by
          rw [hstore', lookup_buf_upsert]
        have hsnapk : lookup (wbFlush s k).snap k = some vs := by
          rw [hsnap']; exact hvs
        exact Or.inr ⟨v, vs, hck ▸ hstorek, hck ▸ hsnapk, hge⟩
      · have hne : c ≠ k := heq
        obtain hcase | hcase := hdc c hcsnap
        · have hiff : c ∈ s.pending.erase k ↔ c ≠ k ∧ c ∈ s.pending :=
            hmap.2.2.2.mem_erase_iff
          have h2 : c ∈ s.pending.erase k := hiff.mpr ⟨hne, hcase⟩
          exact Or.inl (by rwa [hpend'])
        · obtain ⟨w, ws, hst2, hsn2, hge⟩ := hcase
          have hst3 : lookup (wbFlush s k).store c = some w := by
            rw [hstore', lookup_upsert_ne hne]; exact hst2
          have hsn3 : lookup (wbFlush s k).snap c = some ws := by
            rw [hsnap']; exact hsn2
          exact Or.inr ⟨w, ws, hst3, hsn3, hge⟩
    have g5 : pendingBuffered (wbFlush s k) := by
      intro c hc
      rw [hpend'] at hc
      have hcp : c ∈ s.pending := List.mem_of_mem_erase hc
      have hcb : c ∈ keys s.buffer := hpb c hcp
      have hne : c ≠ k := by
        intro e
        rw [e] at hc
        exact hmap.2.2.2.not_mem_erase hc
      rw [hbuf']
      exact mem_eraseKey_preserves hmap.2.1 hne hcb
    have g6 : bufStoreFresh (wbFlush s k) := by
      intro c vstore vbuf hst hbu
      by_cases heq : c = k
      · have hck : c = k := heq
        rw [hck] at hbu
        rw [hbuf'] at hbu
        rw [lookup_erase hmap.2.1 k] at hbu
        simp at hbu
      · have hne : c ≠ k := heq
        rw [hbuf', lookup_erase_ne hne] at hbu
        rw [hstore', lookup_upsert_ne hne] at hst
        exact hbsf c vstore vbuf hst hbu
    have g7 : snapBufFresh (wbFlush s k) := by
      intro c vsnap vbuf hsn hbu
      rw [hsnap'] at hsn
      by_cases heq : c = k
      · have hck : c = k := heq
        rw [hck] at hbu
        rw [hbuf'] at hbu
        rw [lookup_erase hmap.2.1 k] at hbu
        simp at hbu
      · have hne : c ≠ k := heq
        rw [hbuf', lookup_erase_ne hne] at hbu
        exact hsbf c vsnap vbuf hsn hbu
    have g8 : refAgree (wbFlush s k) r := by
      simp only [refAgree]
      constructor
      · rw [hnext]; exact hseq
      · constructor
        · intro c w hbu
          by_cases heq : c = k
          · have hck : c = k := heq
            rw [hck] at hbu
            rw [hbuf'] at hbu
            rw [lookup_erase hmap.2.1 k] at hbu
            simp at hbu
          · have hne : c ≠ k := heq
            rw [hbuf', lookup_erase_ne hne] at hbu
            exact hbufagree c w hbu
        · intro c hc
          by_cases heq : c = k
          · have hck : c = k := heq
            rw [hck] at hc
            rw [hbuf'] at hc
            have hstorek : lookup (wbFlush s k).store k = some v := by
              rw [hstore', lookup_buf_upsert]
            have hgoal : lookup (wbFlush s k).store c = lookup r.m c := by
              rw [hck, hstorek]
              exact (hbufagree k v hlook).symm
            exact hgoal
          · have hne : c ≠ k := heq
            have hnotold : c ∉ keys s.buffer := by
              intro h5
              have h6 : c ∈ keys (wbFlush s k).buffer := by
                rw [hbuf']
                exact mem_eraseKey_preserves hmap.2.1 hne h5
              exact hc h6
            have h := hstoreagree c hnotold
            rw [hstore', lookup_upsert_ne hne]
            exact h
    have g9 : bounded (wbFlush s k) := by
      simp only [bounded]
      rw [hbuf', length_keys_eraseKey_of_mem hkb, hcap]
      exact Nat.le_trans (Nat.pred_le _) hbnd
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · -- key not pending: the flush is a no-op
    have hnoop : wbFlush s k = s := by
      simp [wbFlush, hkp]
    rw [hnoop]
    exact hinv

/-! ### The invariant holds for every legal trace -/

theorem inv_preserves {s r es} (h : Trace s r es) : Inv s r := by
  induction h
  case init capacity => exact init_inv capacity
  case write k payload _ hlegal ih => exact inv_write ih hlegal
  case read k _ ih => exact ih
  case barrier _ ih => exact inv_barrier ih
  case flush k _ ih => exact inv_flush ih

/-! ### Main theorem 1: reads match the reference model -/

theorem read_matches_reference {s r es} (h : Trace s r es) (k : Key) :
    wbGet s k = refLookup r k := by
  have hinv := inv_preserves h
  have hra := hinv.2.2.2.2.2.2.2.1
  obtain ⟨_, hbufagree, hstoreagree⟩ := hra
  by_cases hk : k ∈ keys s.buffer
  · obtain ⟨v, hv⟩ := mem_keys_exists hk
    have href : lookup r.m k = some v := hbufagree k v hv
    simp [wbGet, hv, href, refLookup]
  · have hstore : lookup s.store k = lookup r.m k := hstoreagree k hk
    simp [wbGet, (lookup_eq_none_iff s.buffer k).mpr hk, hstore, refLookup]

/-! ### Main theorem 2: barrier durability after draining -/

theorem barrier_durable {s r es} (h : Trace s r es)
    (hdone : s.pending = []) (k) (hk : k ∈ keys s.snap) :
    ∃ v, lookup s.store k = some v ∧
          ∃ vs, lookup s.snap k = some vs ∧ v.1 ≥ vs.1 := by
  have hinv := inv_preserves h
  have hdc := hinv.2.2.2.1
  obtain hcase | hcase := hdc k hk
  · rw [hdone] at hcase
    exact absurd hcase (by simp)
  · obtain ⟨v, vs, hst, hsn, hge⟩ := hcase
    exact ⟨v, hst, vs, hsn, hge⟩

/-! ### The buffer bound is maintained by every legal trace -/

theorem buffer_bounded {s r es} (h : Trace s r es) : bounded s :=
  (inv_preserves h).2.2.2.2.2.2.2.2

end WBBuffer.Model
