import OMAStatements.S_arxiv_2304_04823
import Mathlib

open MeasureTheory Filter Topology
open OMA.S_arxiv_2304_04823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  have hc : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  have hs0 : ∀ x, 0 ≤ sechSq x := by
    intro x
    unfold sechSq
    positivity
  have hsq : ∀ x : ℝ, 1 + x ^ 2 ≤ Real.cosh x ^ 2 := by
    intro x
    have h1 : x ^ 2 ≤ Real.sinh x ^ 2 := by
      rcases le_total 0 x with h | h
      · have := Real.self_le_sinh_iff.mpr h
        exact pow_le_pow_left₀ h this 2
      · have h' : 0 ≤ -x := by linarith
        have := Real.self_le_sinh_iff.mpr h'
        have := pow_le_pow_left₀ h' this 2
        rw [Real.sinh_neg] at this
        simpa using this
    rw [Real.cosh_sq]
    linarith
  have hsb : ∀ x, sechSq x ≤ (1 + x ^ 2)⁻¹ := by
    intro x
    unfold sechSq
    rw [one_div]
    exact inv_anti₀ (by positivity) (hsq x)
  have hs1 : ∀ x, sechSq x ≤ 1 := by
    intro x
    refine (hsb x).trans ?_
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have hcont : Continuous sechSq := by
    unfold sechSq
    exact continuous_const.div (Real.continuous_cosh.pow 2) (fun x => pow_ne_zero 2 (hc x))
  have hint : Integrable (indexIntegrand ε) := by
    refine Integrable.mono'
      (integrable_inv_one_add_sq.const_mul
        ((|1 - 4 * ε ^ 2| + 6 * ε ^ 2) * (|-(1 + 2 * ε ^ 2) / 2| + (3 / 2) * ε ^ 2))) ?_ ?_
    · have : Continuous (indexIntegrand ε) := by
        unfold indexIntegrand
        fun_prop
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall (fun x => ?_)
      have h0 := hs0 x
      have h1 := hs1 x
      have hb := hsb x
      have e2 : sechSq x ^ 2 ≤ sechSq x := by nlinarith
      have A : |(1 - 4 * ε ^ 2) * sechSq x + 6 * ε ^ 2 * sechSq x ^ 2|
          ≤ (|1 - 4 * ε ^ 2| + 6 * ε ^ 2) * sechSq x := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg h0,
          abs_of_nonneg (show 0 ≤ 6 * ε ^ 2 * sechSq x ^ 2 by positivity), add_mul]
        have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 6 * ε ^ 2 by positivity)
        linarith
      have B : |-(1 + 2 * ε ^ 2) / 2 + (3 / 2) * ε ^ 2 * sechSq x|
          ≤ |-(1 + 2 * ε ^ 2) / 2| + (3 / 2) * ε ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (show 0 ≤ (3 / 2) * ε ^ 2 * sechSq x by positivity)]
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (3 / 2) * ε ^ 2 by positivity)
        linarith
      rw [Real.norm_eq_abs]
      unfold indexIntegrand
      rw [abs_mul]
      refine (mul_le_mul A B (abs_nonneg _) (by positivity)).trans ?_
      have := mul_le_mul_of_nonneg_left hb
        (show 0 ≤ (|1 - 4 * ε ^ 2| + 6 * ε ^ 2) * (|-(1 + 2 * ε ^ 2) / 2| + (3 / 2) * ε ^ 2) by positivity)
      nlinarith [this]
  refine ⟨hint, ?_⟩
  let t : ℝ → ℝ := fun x => Real.sinh x / Real.cosh x
  have ht : ∀ x, HasDerivAt t (sechSq x) x := by
    intro x
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (hc x)
    refine h.congr_deriv ?_
    unfold sechSq
    have := Real.cosh_sq_sub_sinh_sq x
    congr 1
    nlinarith
  have htsq : ∀ x, t x ^ 2 = 1 - sechSq x := by
    intro x
    simp only [t, sechSq]
    have := hc x
    field_simp
    rw [Real.cosh_sq]
    ring
  let a : ℝ := -1/2 + ε ^ 2 + 4 * ε ^ 4
  let b : ℝ := -(3/2) * ε ^ 2 - 12 * ε ^ 4
  let c : ℝ := 9 * ε ^ 4
  let F : ℝ → ℝ := fun x =>
    a * t x + b * (t x - t x ^ 3 / 3) + c * (t x - 2 * t x ^ 3 / 3 + t x ^ 5 / 5)
  have hF : ∀ x, HasDerivAt F (indexIntegrand ε x) x := by
    intro x
    have h1 := ht x
    have h3 := h1.pow 3
    have h5 := h1.pow 5
    have H := ((h1.const_mul a).add ((h1.sub (h3.div_const 3)).const_mul b)).add
      (((h1.sub ((h3.const_mul 2).div_const 3)).add (h5.div_const 5)).const_mul c)
    refine H.congr_deriv ?_
    have e4 : t x ^ 4 = (1 - sechSq x) ^ 2 := by
      rw [← htsq x]; ring
    norm_num
    rw [e4, htsq x]
    simp only [indexIntegrand, a, b, c]
    ring
  have htop : Tendsto t atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-x) / Real.cosh x) atTop (𝓝 0) := by
      refine squeeze_zero (fun x => ?_) (fun x => ?_) Real.tendsto_exp_neg_atTop_nhds_zero
      · have := Real.cosh_pos x
        positivity
      · exact div_le_self (Real.exp_pos _).le (Real.one_le_cosh x)
    have h1 := h0.const_sub 1
    rw [sub_zero] at h1
    refine h1.congr (fun x => ?_)
    simp only [t]
    rw [← Real.cosh_sub_sinh]
    have := hc x
    field_simp
    ring
  have hbot : Tendsto t atBot (𝓝 (-1)) := by
    have h := (htop.comp tendsto_neg_atBot_atTop).neg
    refine h.congr (fun x => ?_)
    simp only [t, Function.comp, Real.sinh_neg, Real.cosh_neg]
    ring
  have lim : ∀ (l : Filter ℝ) (v : ℝ), Tendsto t l (𝓝 v) →
      Tendsto F l (𝓝 (a * v + b * (v - v ^ 3 / 3) + c * (v - 2 * v ^ 3 / 3 + v ^ 5 / 5))) := by
    intro l v h
    have hG : Continuous (fun y : ℝ =>
        a * y + b * (y - y ^ 3 / 3) + c * (y - 2 * y ^ 3 / 3 + y ^ 5 / 5)) := by
      fun_prop
    exact (hG.tendsto v).comp h
  rw [integral_of_hasDerivAt_of_tendsto hF hint (lim _ _ hbot) (lim _ _ htop)]
  simp only [a, b, c]
  ring
