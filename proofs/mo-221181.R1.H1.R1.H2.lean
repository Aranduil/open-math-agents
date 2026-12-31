import OMAReductions.R_mo_221181_R1_H1_R1
import Mathlib

-- Problem: mo-221181.R1.H1.R1.H2
-- Credit: @parton69
-- Uses: @qixingyiguan for the padded realization in #400211, @adavidzh for R1.
-- Source: https://mathoverflow.net/questions/221181
-- Source: Mathlib Analysis/Matrix/Order.lean for positive semidefinite factorization.

open scoped BigOperators MatrixOrder

theorem OMA.solution : OMA.R_mo_221181_R1_H1_R1.H2 := by
  classical
  intro n A hA
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨fun i => WithLp.toLp 2 (Fin.append (fun k => B k i) (fun _ : Fin n => 0)), ?_⟩
  intro i j
  simp only [PiLp.inner_apply, Real.inner_apply, PiLp.toLp_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero,
    Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
