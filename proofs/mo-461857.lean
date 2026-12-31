import OMAStatements.S_mo_461857
open OMA.S_mo_461857
open Polynomial
noncomputable def H4 : Polynomial ℝ := X ^ 4 - C 6 * X ^ 2 + C 3
noncomputable def H2 : Polynomial ℝ := X ^ 2 - C 1
noncomputable def F (t : ℝ) : Polynomial ℝ :=
  C (Real.exp (-16 * t)) * H4 + C (6 * Real.exp (-4 * t)) * H2 + C 3
theorem evalF (s x : ℝ) : (F s).eval x =
    Real.exp (-16 * s) * (x ^ 4 - 6 * x ^ 2 + 3) + 6 * Real.exp (-4 * s) * (x ^ 2 - 1) + 3 := by
  simp [F, H4, H2]
theorem OMA.solution : type_of% @OMA.S_mo_461857.main := by
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro t
    unfold F H4 H2
    compute_degree!
  · intro x
    rw [evalF]
    simp only [mul_zero, Real.exp_zero]
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
  · intro t x
    simp_rw [evalF]
    have h (a : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (a*s)) (Real.exp (a*t)*a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    refine ((((h (-16)).mul_const (x^4-6*x^2+3)).add
      (((h (-4)).const_mul 6).mul_const (x^2-1))).add_const 3).congr_deriv ?_
    simp [operator,F,H4,H2]
    ring
  · let t := -Real.log (9/10)/4
    have htpos : 0 < t := div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (by norm_num)
    have e4 : Real.exp (-4 * t) = 9 / 10 := by
      rw [show -4*t = Real.log (9/10) by unfold t; ring, Real.exp_log (by norm_num)]
    have e16 : Real.exp (-16 * t) = (9 / 10) ^ 4 := by
      rw [← e4, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine ⟨t, 0, htpos, ?_⟩
    rw [evalF, e4, e16]
    norm_num
