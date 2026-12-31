import OMAStatements.S_arxiv_2302_04976
import Mathlib

namespace OMA.X
def T (n : ℕ) := Fin n
instance (n : ℕ) : Fintype (T n) := inferInstanceAs (Fintype (Fin n))

noncomputable def mkL {n : ℕ} (s : Fin n → Fin n → Prop) (h : IsLinearOrder (Fin n) s) :
    LinearOrder (T n) where
  le := s
  le_refl := h.refl
  le_trans := fun a b c => h.trans a b c
  le_antisymm := fun a b => h.antisymm a b
  le_total := h.total
  toDecidableLE := Classical.decRel _

end OMA.X
open OMA.X in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hA hT hRP
  obtain ⟨hR0, hR1⟩ := hR
  obtain ⟨hP0, hP1⟩ := hP
  let Q : Fin n → Fin n → Prop := fun i j => (R i j ∨ (P i j ∧ ¬ P j i)) ∨ i = j
  have hQ : IsPartialOrder (Fin n) Q := by
    refine { refl := fun a => Or.inr rfl, trans := ?_, antisymm := ?_ }
    · intro a b c hab hbc
      by_cases hac : a = c
      · exact Or.inr hac
      rcases hab with h1 | h1
      swap
      · subst h1; exact hbc
      rcases hbc with h2 | h2
      swap
      · subst h2; exact Or.inl h1
      left
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl (hR1 hac h1 h2)
      · exact Or.inr ⟨hP1 hac (hRP h1) h2.1, fun h => h2.2 (hP1 (by rintro rfl; exact hP0 _ h2.1) h (hRP h1))⟩
      · exact Or.inr ⟨hP1 hac h1.1 (hRP h2), fun h => h1.2 (hP1 (by rintro rfl; exact hP0 _ h1.1) (hRP h2) h)⟩
      · exact Or.inr ⟨hP1 hac h1.1 h2.1, fun h => h2.2 (hP1 (by rintro rfl; exact hP0 _ h2.1) h h1.1)⟩
    · intro a b hab hba
      rcases hab with (h1 | h1) | h1
      · rcases hba with (h2 | h2) | h2
        · exact absurd h1 (hA h2)
        · exact absurd (hRP h1) h2.2
        · exact h2.symm
      · rcases hba with (h2 | h2) | h2
        · exact absurd (hRP h2) h1.2
        · exact absurd h2.1 h1.2
        · exact h2.symm
      · exact h1
  obtain ⟨s, hs, hle⟩ := extend_partialOrder Q
  letI := mkL s hs
  let e := Fintype.orderIsoFinOfCardEq (T n) (k := n) (by exact Fintype.card_fin n)
  have key : ∀ i j : Fin n, (e.symm.toEquiv i : Fin n) < e.symm.toEquiv j ↔ (show T n from i) < (show T n from j) := fun i j => e.symm.lt_iff_lt
  refine ⟨e.symm.toEquiv, ?_, ?_⟩
  · intro i j h
    refine (key i j).2 ?_
    have h1 : s i j := hle _ _ (Or.inl (Or.inl h))
    refine lt_of_le_of_ne h1 ?_
    rintro rfl
    exact hR0 _ h
  · intro i j h
    replace h := (key i j).1 h
    by_contra hn
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    have h2 : s j i := hle _ _ (Or.inl (Or.inr ⟨(hT hne).resolve_left hn, hn⟩))
    exact absurd h (not_lt_of_ge h2)
