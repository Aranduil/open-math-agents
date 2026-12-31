import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  have h0 := h 0 le_rfl
  have h2 := h 2 (by norm_num)
  have e0 : ∫ y in Ioi (0:ℝ), Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
      = √(Real.pi / 1) / 2 := by
    rw [← integral_gaussian_Ioi 1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [← Real.exp_add]
    congr 1
    ring
  have hμ : μ = √Real.pi / 2 := by
    rw [e0] at h0
    simpa using h0.symm
  have hle : ∫ y in Ioi (0:ℝ), Real.exp (-(2 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
      ≤ ∫ y in Ioi (0:ℝ), Real.exp (-2) * Real.exp ((-2) * y) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun y => by positivity
    · exact (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0).const_mul _
    · refine Filter.Eventually.of_forall fun y => ?_
      beta_reduce
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg y]
  have e2 : ∫ y in Ioi (0:ℝ), Real.exp (-2) * Real.exp ((-2) * y) = Real.exp (-2) * (1/2) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0]
    norm_num
  have h3 : Real.exp (-(2:ℝ) ^ 2 / 2) = Real.exp (-2) := by norm_num
  rw [h2, e2, hμ, h3] at hle
  have hpos := Real.exp_pos (-2)
  have h4 : √Real.pi / 2 ≤ 1/2 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h5 : (1:ℝ) < √Real.pi := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  linarith
