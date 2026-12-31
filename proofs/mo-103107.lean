import OMAStatements.S_mo_103107
import Mathlib

open OMA.S_mo_103107

theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  classical
  have hT0 : ∀ g : G, g ≠ 1 → T g = 0 := by
    intro g hg
    have := hT (fun a => if a = g then 1 else 0) g
    have hg' : ¬ (1 : G) = g := fun e => hg e.symm
    simpa [hg'] using this
  have hTl : ∀ y : MonoidAlgebra k G, Tlin T y = y.coeff 1 * T 1 := by
    intro y
    unfold Tlin
    rw [Finset.sum_eq_single 1]
    · intro g _ hg
      rw [hT0 g hg, mul_zero]
    · intro h1
      exact absurd (Finset.mem_univ 1) h1
  rw [hTl, hTl]
  unfold ad eps
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  simp [smul_eq_mul, mul_assoc]
