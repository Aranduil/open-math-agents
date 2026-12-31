import OMAStatements.S_mo_421717
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  constructor
  · intro h
    rcases hb with rfl | rfl
    · exfalso
      have hd : (X : ℚ[X]) ∣ X ^ 2 + C a * X + C 0 := ⟨X + C a, by simp; ring⟩
      rcases h.isUnit_or_isUnit (show (X ^ 2 + C a * X + C 0 : ℚ[X]) = X * (X + C a) by simp; ring) with hu | hu
      · exact not_isUnit_X hu
      · have := natDegree_eq_zero_of_isUnit hu
        rcases ha with rfl | rfl <;> simp at this
        rw [show (X + 1 : ℚ[X]) = X + C 1 by simp, natDegree_X_add_C] at this; omega
    · rfl
  · rintro rfl
    have hm : (X ^ 2 + C a * X + C 1 : ℚ[X]).Monic := by
      simp only [map_one]; monicity!
    have hdeg : (X ^ 2 + C a * X + C 1 : ℚ[X]).natDegree = 2 := by
      simp only [map_one]; compute_degree!
    refine ((Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega) (by omega)).2) ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [mem_roots hm.ne_zero] at hx
    simp at hx
    rcases ha with rfl | rfl <;> simp at hx <;> nlinarith [sq_nonneg x, sq_nonneg (x + 1/2)]
