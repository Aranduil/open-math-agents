import OMAStatements.S_oeis_a188865
import Mathlib
-- Credit: @ceejcake

open OMA.S_oeis_a188865 Finset

theorem z {n A j} (h : isValid (n + 1) A) (g : A 0 j = 0) : ∀ k hk (i : Fin 8), i.1 ≤ j + k → j.1 ≤ i + k → A ⟨k, hk⟩ i = 0
  | 0, _, i, p, q => by grind
  | k + 1, hk, i, p, q => h ⟨k, by omega⟩ hk ⟨max (i - 1) (min (i + 1) j), by omega⟩ i (by grind) (by grind) (z h g k _ _ (by grind) (by grind))

noncomputable def c (n) := Nat.card {A : Fin (n + 1) → Fin 8 → Fin 2 // isValid (n + 1) A ∧ ∃ j, A 0 j = 0}

theorem F n : a (n + 1) = c n + a n := by
  classical
  simp only [a, c, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_filter_add_card_filter_not (∃ j, · 0 j = 0), filter_filter, filter_filter]
  congr 1
  refine card_nbij' (fun A i => A i.succ) (Matrix.vecCons 1) ?_ ?_ ?_ ?_ <;> intro A <;> simp
  · exact fun h _ i hi => h i.succ (by grind)
  · intro h i
    cases i using Fin.cases
    · simp
    · exact fun hi => h _ (by grind)
  · intro _ h
    ext i j
    cases i using Fin.cases <;> simp
    grind

theorem G n : c (n + 7) = c (n + 6) := by
  classical
  simp only [c, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_nbij' (fun A i => A i.castSucc) (fun A i t => if h : i.1 < n + 7 then A ⟨i, h⟩ t else 0) ?_ ?_ ?_ ?_ <;> intro A <;> simp
  · intro h j g
    exact ⟨fun i hi => h i.castSucc (by grind), j, g⟩
  · intro h j g
    refine ⟨fun i hi j j' p q => ?_, j, g⟩
    have := h ⟨i, by grind⟩
    grind
  · intro h j g
    ext i t
    have := z h g i
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a188865.main := by
  intro n h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  grind [F (n + 7), F (n + 6), G n]
