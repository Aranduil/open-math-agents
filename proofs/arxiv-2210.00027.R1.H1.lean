import OMAReductions.R_arxiv_2210_00027_R1

-- Proof of H1 of arxiv-2210.00027.R1: exact l^2(Z) isometry and operator norm 1 of the
-- Riesz-Titchmarsh discrete Hilbert transform, via Parseval's identity on [0,1]:
-- the functions x => sum_j a_j exp(2 pi i (j - t) x) have the same modulus for every t,
-- their Fourier coefficients are a_n for t = 0 and -i (R a)_n for t = 1/2.
-- Credit: @dynamicwebpaige

section

open Complex MeasureTheory OMA.S_arxiv_2210_00027
open scoped Real

private lemma parseval (a : ℤ →₀ ℝ) (t : ℝ) :
    HasSum (fun n : ℤ => ‖∑ j ∈ a.support,
        (a j : ℂ) * ∫ x in (0:ℝ)..1, exp (-(2 * π * I * (n - j + t)) * x)‖ ^ 2)
      (∫ x in (0:ℝ)..1, ‖∑ j ∈ a.support, (a j : ℂ) * exp (2 * π * I * j * x)‖ ^ 2) := by
  let f : ℝ → ℂ := fun x => ∑ j ∈ a.support, (a j : ℂ) * exp (2 * π * I * (j - t) * x)
  have hf : Continuous f := by fun_prop
  convert hasSum_sq_fourierCoeffOn (f := f) zero_lt_one
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      (Continuous.integrableOn_Ioc (by fun_prop))) using 1
  · ext n
    simp only [fourierCoeffOn_eq_integral, fourier_coe_apply, f, smul_eq_mul, Finset.mul_sum,
      sub_zero, div_one, one_smul]
    rw [intervalIntegral.integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    rw [mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  · simp [f, mul_sub, sub_mul, exp_sub, mul_div_assoc', ← Finset.sum_div, norm_exp]

private lemma hasSum_R_sq (a : ℤ →₀ ℝ) :
    HasSum (fun n : ℤ => R a n ^ 2) (a.sum (fun _ x => x ^ 2)) := by
  have e (m : ℤ) : exp (-(2 * π * I * m)) = 1 := by
    simpa [mul_comm] using exp_int_mul_two_pi_mul_I (-m)
  have h0 := parseval a 0
  have h1 := parseval a (1 / 2)
  have c0 (n : ℤ) : ∑ j ∈ a.support,
      (a j : ℂ) * ∫ x in (0:ℝ)..1, exp (-(2 * π * I * (n - j + (0 : ℝ))) * x) = a n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro j _ h
      rw [integral_exp_mul_complex (by simp [sub_eq_zero, h.symm, Real.pi_ne_zero])]
      have := e (n - j)
      push_cast at this ⊢
      simp [this]
    · simp +contextual
  have c1 (n : ℤ) : ∑ j ∈ a.support,
      (a j : ℂ) * ∫ x in (0:ℝ)..1, exp (-(2 * π * I * (n - j + (1 / 2 : ℝ))) * x) =
        -I * R a n := by
    simp only [R, Finsupp.sum, ofReal_mul, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : ((n : ℂ) - j + 1 / 2) ≠ 0 := by
      intro h
      have : (2 * (n - j) + 1 : ℂ) = 0 := by linear_combination 2 * h
      norm_cast at this
      omega
    rw [integral_exp_mul_complex (by simpa [Real.pi_ne_zero] using h)]
    have := e (n - j)
    push_cast at this ⊢
    rw [show -(2 * π * I * (n - j + 1 / 2)) * 1 = -(2 * π * I * (n - j)) + -(π * I) by ring,
      exp_add, this, exp_neg, exp_pi_mul_I, mul_zero, exp_zero]
    field_simp
    simp [I_sq]
    ring
  simp only [c0, c1, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs, sq_abs] at h0 h1
  rwa [h0.unique (hasSum_sum_of_ne_finset_zero (s := a.support) fun n hn => by
    simp [Finsupp.notMem_support_iff.mp hn])] at h1

theorem OMA.solution : OMA.R_arxiv_2210_00027_R1.H1 := by
  rw [OMA.R_arxiv_2210_00027_R1.H1, show hilbertNorm 2 = 1 by norm_num [hilbertNorm]]
  refine ⟨⟨zero_le_one, fun a => ⟨by simpa using (hasSum_R_sq a).summable, ?_⟩⟩, fun C hC => ?_⟩
  · simp [(hasSum_R_sq a).tsum_eq]
  · simpa [(hasSum_R_sq _).tsum_eq, abs_of_nonneg hC.1] using (hC.2 (Finsupp.single 0 1)).2

end
