/-
Association-list API used by the formal model.

The state machine in `WBBuffer.Model` represents every finite key/value map as
an association list with no duplicate keys. This module provides the elementary
operations (`lookup`, `upsert`, `eraseKey`, `keys`) together with the lemmas
needed to reason about them. Everything is proved from first principles by
induction on the list, using only the Lean core library.
-/

import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Tactics
import Init.Grind

namespace WBBuffer.Alist

variable {α β : Type} [BEq α] [LawfulBEq α]

/-- First components of an association list. -/
def keys (l : List (α × β)) : List α :=
  l.map Prod.fst

/-- Left-biased lookup of a key. -/
def lookup (l : List (α × β)) (a : α) : Option β :=
  match l with
  | [] => none
  | (x, b) :: t => if x == a then some b else lookup t a

/-- Remove the first (and under `Nodup (keys ·)` the only) entry for `a`. -/
def eraseKey (l : List (α × β)) (a : α) : List (α × β) :=
  match l with
  | [] => []
  | (x, b) :: t => if x == a then t else (x, b) :: eraseKey t a

/-- Insert or overwrite the value stored under `a`, keeping one entry per key. -/
def upsert (l : List (α × β)) (a : α) (b : β) : List (α × β) :=
  match l with
  | [] => [(a, b)]
  | (x, y) :: t => if x == a then (a, b) :: t else (x, y) :: upsert t a b

omit [BEq α] [LawfulBEq α] in
@[simp] theorem keys_nil : keys ([] : List (α × β)) = [] := rfl

omit [BEq α] [LawfulBEq α] in
@[simp] theorem keys_cons (x : α) (b : β) (t) :
    keys ((x, b) :: t) = x :: keys t := rfl

omit [BEq α] [LawfulBEq α] in
theorem mem_keys_iff (l : List (α × β)) (a : α) :
    a ∈ keys l ↔ ∃ b, (a, b) ∈ l := by
  induction l with
  | nil => simp [keys]
  | cons p t ih =>
    cases p with
    | mk x b => grind [keys]

@[simp] theorem lookup_nil {a : α} :
    lookup ([] : List (α × β)) a = none := rfl

theorem lookup_eq_none_iff (l : List (α × β)) (a : α) :
    lookup l a = none ↔ a ∉ keys l := by
  induction l with
  | nil => simp [lookup]
  | cons p t ih =>
    cases p with
    | mk x b => grind [lookup, keys]

theorem lookup_eq_some_mem {l : List (α × β)} {a : α} {b : β}
    (h : lookup l a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => contradiction
  | cons p t ih =>
    cases p with
    | mk x c => grind [lookup]

theorem nodup_lookup_eq {l : List (α × β)} {a : α} {b : β}
    (hnd : List.Nodup (keys l)) (hmem : (a, b) ∈ l) :
    lookup l a = some b := by
  induction l with
  | nil => contradiction
  | cons p t ih =>
    cases p with
    | mk x c =>
      cases hnd with
      | cons hne hndt =>
        by_cases heq : x == a
        · have hxa : x = a := LawfulBEq.eq_of_beq heq
          have hcb : c = b := by
            have hmem' : (a, b) = (x, c) ∨ (a, b) ∈ t := by simpa using hmem
            cases hmem' with
            | inl e => injection e with _ h2; exact h2.symm
            | inr hin =>
              have haint : a ∈ keys t := (mem_keys_iff t a).mpr ⟨b, hin⟩
              have : x ≠ a := hne a haint
              exact False.elim (this hxa)
          simp only [lookup, if_pos heq, hcb]
        · simp only [lookup, if_neg heq]
          have hmemt : (a, b) ∈ t := by
            have : (a, b) = (x, c) ∨ (a, b) ∈ t := by simpa using hmem
            cases this with
            | inl e =>
              injection e with hax _
              have hxn : x ≠ a := by
                intro eq
                have : (x == a) := beq_iff_eq.mpr eq
                exact heq this
              exact False.elim (hxn hax.symm)
            | inr h => exact h
          exact ih hndt hmemt

@[simp] theorem lookup_upsert (l : List (α × β)) (a : α) (b : β) :
    lookup (upsert l a b) a = some b := by
  induction l with
  | nil => simp [upsert, lookup]
  | cons p t ih =>
    cases p with
    | mk x c => grind [lookup, upsert]

theorem lookup_upsert_ne {l : List (α × β)} {a c : α} {b : β}
    (hne : c ≠ a) : lookup (upsert l a b) c = lookup l c := by
  induction l with
  | nil => simp [upsert, lookup, hne.symm]
  | cons p t ih =>
    cases p with
    | mk x d => grind [lookup, upsert]

theorem lookup_erase {l : List (α × β)} (hnd : List.Nodup (keys l)) (a : α) :
    lookup (eraseKey l a) a = none := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    cases p with
    | mk x b =>
      cases hnd with
      | cons hne hndt =>
        by_cases h : x == a
        · -- eraseKey drops the matching head; nodup guarantees a ∉ keys t
          have hxa : x = a := LawfulBEq.eq_of_beq h
          simp only [eraseKey, if_pos h]
          have hna : a ∉ keys t := by
            intro hmem
            have : x ≠ a := hne a hmem
            exact this hxa
          exact (lookup_eq_none_iff t a).mpr hna
        · simp only [eraseKey, if_neg h, lookup, if_neg h]
          exact ih hndt

theorem lookup_erase_ne {l : List (α × β)} {a c : α}
    (hne : c ≠ a) : lookup (eraseKey l a) c = lookup l c := by
  induction l with
  | nil => simp [eraseKey, lookup]
  | cons p t ih =>
    cases p with
    | mk x b => grind [lookup, eraseKey]

theorem keys_upsert_of_mem {l : List (α × β)} {a : α} {b : β}
    (h : a ∈ keys l) : keys (upsert l a b) = keys l := by
  induction l with
  | nil => contradiction
  | cons p t ih =>
    cases p with
    | mk x c =>
      by_cases heq : x == a
      · have hxa : x = a := LawfulBEq.eq_of_beq heq
        rw [upsert, if_pos heq, keys_cons, keys_cons, hxa]
      · have hmem : a ∈ keys t := by
          simp only [keys_cons, List.mem_cons] at h
          exact h.resolve_left (by
            intro e; exact heq (beq_iff_eq.mpr e.symm))
        rw [upsert, if_neg heq, keys_cons, keys_cons, ih hmem]

theorem keys_upsert_of_not_mem {l : List (α × β)} {a : α} {b : β}
    (h : a ∉ keys l) : keys (upsert l a b) = keys l ++ [a] := by
  induction l with
  | nil => simp [upsert, keys]
  | cons p t ih =>
    cases p with
    | mk x c =>
      have hxn : x ≠ a := by
        intro e
        have : a ∈ keys ((x, c) :: t) := by
          simp [keys_cons, e]
        exact h this
      have hbeq : ¬(x == a) := by
        intro e; exact hxn (LawfulBEq.eq_of_beq e)
      have hna : a ∉ keys t := fun h2 => h (by simp [keys_cons, h2])
      rw [upsert, if_neg hbeq, keys_cons, keys_cons, ih hna]
      rw [List.cons_append]

theorem keys_upsert (l : List (α × β)) (a : α) (b : β) :
    keys (upsert l a b) = if a ∈ keys l then keys l else keys l ++ [a] := by
  by_cases h : a ∈ keys l
  · rw [if_pos h]; exact keys_upsert_of_mem h
  · rw [if_neg h]; exact keys_upsert_of_not_mem h

theorem nodup_keys_upsert {l : List (α × β)} {a : α} {b : β}
    (hnd : List.Nodup (keys l)) : List.Nodup (keys (upsert l a b)) := by
  rw [keys_upsert]
  by_cases h : a ∈ keys l
  · rw [if_pos h]; exact hnd
  · rw [if_neg h]
    rw [List.nodup_append]
    constructor
    · exact hnd
    · constructor
      · simp
      · intro y hy z hz
        simp only [List.mem_singleton] at hz
        have hza : z = a := hz
        rw [hza]
        intro heq
        exact h (heq ▸ hy)

theorem keys_eraseKey (l : List (α × β)) (a : α) :
    keys (eraseKey l a) = (keys l).erase a := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    cases p with
    | mk x b => grind [eraseKey, keys]

theorem nodup_keys_eraseKey {l : List (α × β)} {a : α}
    (hnd : List.Nodup (keys l)) : List.Nodup (keys (eraseKey l a)) := by
  rw [keys_eraseKey]
  exact hnd.erase a

theorem mem_eraseKey_iff {l : List (α × β)} {a c : α}
    (hnd : List.Nodup (keys l)) :
    c ∈ keys (eraseKey l a) ↔ c ∈ keys l ∧ c ≠ a := by
  rw [keys_eraseKey]
  rw [List.Nodup.mem_erase_iff hnd]
  grind

theorem length_keys_upsert_of_not_mem {l : List (α × β)} {a : α} {b : β}
    (h : a ∉ keys l) : (keys (upsert l a b)).length = (keys l).length + 1 := by
  rw [keys_upsert, if_neg h]
  simp

theorem length_keys_upsert_of_mem {l : List (α × β)} {a : α} {b : β}
    (h : a ∈ keys l) : (keys (upsert l a b)).length = (keys l).length := by
  rw [keys_upsert, if_pos h]

theorem length_keys_eraseKey_of_mem {l : List (α × β)} {a : α}
    (h : a ∈ keys l) : (keys (eraseKey l a)).length = (keys l).length - 1 := by
  rw [keys_eraseKey, List.length_erase_of_mem h]

theorem mem_keys_upsert_iff (l : List (α × β)) (a c : α) (b : β) :
    c ∈ keys (upsert l a b) ↔ c = a ∨ c ∈ keys l := by
  by_cases h : a ∈ keys l
  · rw [keys_upsert_of_mem h]
    constructor
    · intro hc; exact Or.inr hc
    · intro
      | Or.inl heq => rw [heq]; exact h
      | Or.inr hc => exact hc
  · rw [keys_upsert_of_not_mem h]
    rw [List.mem_append, List.mem_singleton]
    exact or_comm

theorem not_mem_keys_eraseKey_self {l : List (α × β)} {a : α}
    (hnd : List.Nodup (keys l)) : a ∉ keys (eraseKey l a) := by
  rw [keys_eraseKey]
  exact hnd.not_mem_erase

theorem mem_eraseKey_preserves {l : List (α × β)} {a c : α}
    (hnd : List.Nodup (keys l)) (hne : c ≠ a) (h : c ∈ keys l) :
    c ∈ keys (eraseKey l a) :=
  (mem_eraseKey_iff hnd).mpr ⟨h, hne⟩

end WBBuffer.Alist
