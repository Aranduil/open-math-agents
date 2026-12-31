import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
Split H1 at s.re = 0.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1_H1_R1

open Filter Topology Complex Real

def H1 : Prop :=
  ∀ s : ℂ, s.re ≤ 0 → 1 / 2 < s.re → s.re < 1 → 1 / 3 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0

def H2 : Prop :=
  ∀ s : ℂ, 0 < s.re → 1 / 2 < s.re → s.re < 1 → 1 / 3 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 s
  rcases le_or_gt s.re 0 with hle | hgt
  · exact h1 s hle
  · exact h2 s hgt

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1_H1_R1

section

-- Step ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H2.R1.H1.R1.H1
-- Credit: @AIandLabor

theorem omaChildProof0 : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro _ h0 h1
  exfalso
  linarith

end

section

/-
Proof of `ERH.extended_riemann_hypothesis.R2.H2.R2.H1.R1.H2.R1.H1.R1.H2`:
Non-vanishing of `riemannZeta s` on `{s : ℂ | 1 / 2 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ 14}`
via order-3 Euler-Maclaurin analytic continuation, direct analytic lower bound on `0 < Im(s) ≤ 2`,
and certified fixed-point integer interval arithmetic with a 1st-order centered Taylor subdivision
tree on `[1/2, 1] × [2, 14]`.
Author: Xavier Butler (with AI research assistance)
-/

namespace ERHZeroFreeBoxSub2

open MeasureTheory Set Filter Topology

/- Section 1: Bernoulli Polynomials and Order-3 Euler-Maclaurin Formula for riemannZeta -/

private noncomputable def B1 (u : ℝ) : ℝ := u - 1 / 2

private noncomputable def B2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2

private noncomputable def B3 (u : ℝ) : ℝ := (u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) / 6

private lemma continuous_B3 : Continuous B3 := by
  unfold B3; fun_prop

private lemma hasDerivAt_B1 (u : ℝ) : HasDerivAt B1 1 u := by
  exact (hasDerivAt_id u).sub_const (1 / 2 : ℝ)

private lemma hasDerivAt_B2 (u : ℝ) : HasDerivAt B2 (B1 u) u := by
  have h : HasDerivAt (fun x : ℝ => (x ^ 2 - x + 1 / 6) / 2) ((2 * u - 1) / 2) u := by
    have h1 := ((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)
    simpa [pow_one] using h1.div_const 2
  refine h.congr_deriv ?_
  dsimp only [B1]; ring

private lemma hasDerivAt_B3 (u : ℝ) : HasDerivAt B3 (B2 u) u := by
  have h : HasDerivAt (fun x : ℝ => (x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x) / 6)
      ((3 * u ^ 2 - 3 / 2 * (2 * u) + 1 / 2) / 6) u := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    have h2 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * x ^ 2) (3 / 2 * (2 * u)) u := by
      simpa [pow_one] using (hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2) u := by
      simpa using (hasDerivAt_id u).const_mul (1 / 2 : ℝ)
    exact ((h1.sub h2).add h3).div_const 6
  refine h.congr_deriv ?_
  dsimp only [B2]; ring

private lemma abs_B3_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |B3 u| ≤ 1 / 120 := by
  let v : ℝ := u - 1 / 2
  have hv1 : -(1 / 2 : ℝ) ≤ v := by dsimp only [v]; linarith
  have hv2 : v ≤ 1 / 2 := by dsimp only [v]; linarith
  have hvsq : v ^ 2 ≤ 1 / 4 := by nlinarith
  have hB3 : B3 u = v * (v ^ 2 - 1 / 4) / 6 := by
    dsimp only [B3, v]; ring
  have hsq : (B3 u) ^ 2 ≤ (1 / 120 : ℝ) ^ 2 := by
    rw [hB3]
    have h432 : 432 * (v * (v ^ 2 - 1 / 4)) ^ 2 ≤ 1 := by
      have hid : 432 * (v * (v ^ 2 - 1 / 4)) ^ 2 - 1 = (12 * v ^ 2 - 1) ^ 2 * (3 * v ^ 2 - 1) := by
        ring
      have hneg : 3 * v ^ 2 - 1 ≤ 0 := by linarith
      nlinarith [sq_nonneg (12 * v ^ 2 - 1)]
    linarith
  nlinarith [abs_nonneg (B3 u), sq_abs (B3 u)]

private lemma abs_B3_fract_le (x : ℝ) : |B3 (Int.fract x)| ≤ 1 / 120 :=
  abs_B3_le (Int.fract_nonneg x) (Int.fract_lt_one x).le

private lemma hasDerivAt_ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have h : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ^ w = Complex.exp (w * (Real.log t : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      ← Complex.ofReal_log ht.le, mul_comm]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (w * (Real.log t : ℂ)))
      (w * (x : ℂ) ^ (w - 1)) x := by
    have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x : ℂ)⁻¹) x := by
      simpa using (Real.hasDerivAt_log hx.ne').ofReal_comp
    have hmul := hlog.const_mul w
    have hexp := hmul.cexp
    refine hexp.congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, show (Real.log x : ℂ) * (w - 1) = w * (Real.log x : ℂ) - (Real.log x : ℂ) by ring,
      Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hx, div_eq_mul_inv]
    ring
  exact hd.congr_of_eventuallyEq h

private lemma norm_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx w

private noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
    (N : ℂ) ^ (1 - s) / (s - 1) -
    (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
    (s / 12) * (N : ℂ) ^ (-s - 1)

private noncomputable def emRem (N : ℕ) (s : ℂ) : ℂ :=
  -s * (s + 1) * (s + 2) *
    ∫ x in Ioi (N : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)

private lemma aestronglyMeasurable_B3_fract :
    AEStronglyMeasurable (fun x : ℝ => (B3 (Int.fract x) : ℂ)) volume := by
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) := by
    refine Measurable.comp (g := fun n : ℤ => (n : ℝ)) (f := fun x : ℝ => ⌊x⌋) measurable_from_top ?_
    refine measurable_to_countable fun y => ?_
    have heq : (fun x : ℝ => ⌊x⌋) ⁻¹' {⌊y⌋} = Ico ((⌊y⌋ : ℤ) : ℝ) (((⌊y⌋ : ℤ) : ℝ) + 1) := by
      ext x; simp
    rw [heq]; exact measurableSet_Ico
  have h1 : Measurable (fun x : ℝ => Int.fract x) := measurable_id.sub hfl
  have h2 : Measurable (fun u : ℝ => (B3 u : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_B3).measurable
  exact (h2.comp h1).aestronglyMeasurable

private lemma integrableOn_Ioi_rpow_neg {N : ℝ} (hN : 0 < N) {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioi N) volume :=
  integrableOn_Ioi_rpow_of_lt (by linarith) hN

private lemma integral_Ioi_rpow_neg {N : ℝ} (hN : 0 < N) {α : ℝ} (hα : 1 < α) :
    (∫ x in Ioi N, x ^ (-α)) = N ^ (1 - α) / (α - 1) := by
  have h := integral_Ioi_rpow_of_lt (a := -α) (c := N) (by linarith) hN
  rw [h, show -α + 1 = -(α - 1) by ring, div_neg, neg_div, neg_neg, show -(α - 1) = 1 - α by ring]

private lemma integrableOn_emRem_integrand {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : -(2 : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ => (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) (Ioi (N : ℝ)) volume := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 1 < s.re + 3 := by linarith
  have hdom : IntegrableOn (fun x : ℝ => (1 / 120 : ℝ) * x ^ (-(s.re + 3))) (Ioi (N : ℝ)) volume :=
    (integrableOn_Ioi_rpow_neg hNpos hα).const_mul (1 / 120 : ℝ)
  have hmeas_pow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 3)) (volume.restrict (Ioi (N : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x (hx : (N : ℝ) < x)
    exact (hasDerivAt_ofReal_cpow_neg (lt_trans hNpos hx) (-s - 3)).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) (volume.restrict (Ioi (N : ℝ))) :=
    (aestronglyMeasurable_B3_fract.mono_measure Measure.restrict_le_self).mul hmeas_pow
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (N : ℝ) < x)
  have hxpos : 0 < x := lt_trans hNpos hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hxpos]
  have hre : (-s - 3 : ℂ).re = -(s.re + 3) := by simp; ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right (abs_B3_fract_le x) (Real.rpow_nonneg hxpos.le _)

private lemma em_step_identity {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs1 : s ≠ 1) :
    -s * (s + 1) * (s + 2) *
      (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) =
    (((k + 1 : ℕ) : ℂ) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (s - 1) +
      (1 / 2 : ℂ) * ((k : ℂ) ^ (-s) + ((k + 1 : ℕ) : ℂ) ^ (-s)) +
      (s / 12) * (((k + 1 : ℕ) : ℂ) ^ (-s - 1) - (k : ℂ) ^ (-s - 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1ms : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hfract_ae : ∀ x ∈ Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
      Int.fract x = x - (k : ℝ) := fun x hx => by
    have hfl : ⌊x⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hx.1.le, by push_cast at hx; exact_mod_cast hx.2⟩
    simp [Int.fract, hfl]
  have hcongr : (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) =
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (B3 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 3) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [uIoc_of_le hle]
    have hmem : ∀ᵐ x ∂volume, x ≠ ((k + 1 : ℕ) : ℝ) := by
      simp [ae_iff]
    filter_upwards [hmem] with x hxne hxmem
    have hlt : x < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne hxmem.2 hxne
    rw [hfract_ae x ⟨hxmem.1, hlt⟩]
  rw [hcongr]
  let G : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (1 - s) / (1 - s) -
    (B1 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s) -
    (B2 (x - (k : ℝ)) : ℂ) * s * (x : ℂ) ^ (-s - 1) -
    (B3 (x - (k : ℝ)) : ℂ) * s * (s + 1) * (x : ℂ) ^ (-s - 2)
  have hG_deriv : ∀ x ∈ uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt G (s * (s + 1) * (s + 2) * ((B3 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 3))) x := by
    intro x hx
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hkpos hx.1
    have hshift : HasDerivAt (fun t : ℝ => t - (k : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (k : ℝ)
    have hdB1 : HasDerivAt (fun t : ℝ => (B1 (t - (k : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_B1 (x - (k : ℝ))).comp x hshift).ofReal_comp
      simpa using this
    have hdB2 : HasDerivAt (fun t : ℝ => (B2 (t - (k : ℝ)) : ℂ)) (B1 (x - (k : ℝ)) : ℂ) x := by
      have := ((hasDerivAt_B2 (x - (k : ℝ))).comp x hshift).ofReal_comp
      simpa using this
    have hdB3 : HasDerivAt (fun t : ℝ => (B3 (t - (k : ℝ)) : ℂ)) (B2 (x - (k : ℝ)) : ℂ) x := by
      have := ((hasDerivAt_B3 (x - (k : ℝ))).comp x hshift).ofReal_comp
      simpa using this
    have hd0 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      have := (hasDerivAt_ofReal_cpow_neg hxpos (1 - s)).div_const (1 - s)
      refine this.congr_deriv ?_
      rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ h1ms]
    have hdp0 := hasDerivAt_ofReal_cpow_neg hxpos (-s)
    have hdp1 := hasDerivAt_ofReal_cpow_neg hxpos (-s - 1)
    have hdp2 := hasDerivAt_ofReal_cpow_neg hxpos (-s - 2)
    have hd1 := hdB1.mul hdp0
    have hd2 := (hdB2.mul_const s).mul hdp1
    have hd3 := ((hdB3.mul_const s).mul_const (s + 1)).mul hdp2
    have hall := ((hd0.sub hd1).sub hd2).sub hd3
    refine hall.congr_deriv ?_
    rw [show -s - 1 - 1 = -s - 2 by ring, show -s - 2 - 1 = -s - 3 by ring]
    ring
  have hcont : ContinuousOn
      (fun x : ℝ => s * (s + 1) * (s + 2) * ((B3 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 3)))
      (uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro x hx
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hkpos hx.1
    have hc1 : ContinuousAt (fun t : ℝ => (B3 (t - (k : ℝ)) : ℂ)) x :=
      (Complex.continuous_ofReal.comp (continuous_B3.comp (continuous_id.sub continuous_const))).continuousAt
    have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 3)) x :=
      (hasDerivAt_ofReal_cpow_neg hxpos (-s - 3)).continuousAt
    exact (continuousAt_const.mul (hc1.mul hc2)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have hneg : -s * (s + 1) * (s + 2) *
      (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (B3 (x - (k : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 3)) =
      -(G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) := by
    rw [← hftc]; ring
  rw [hneg]
  have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  have hdiff0 : (k : ℝ) - (k : ℝ) = 0 := sub_self _
  have hB1_1 : B1 1 = 1 / 2 := by dsimp only [B1]; norm_num
  have hB1_0 : B1 0 = -(1 / 2) := by dsimp only [B1]; norm_num
  have hB2_1 : B2 1 = 1 / 12 := by dsimp only [B2]; norm_num
  have hB2_0 : B2 0 = 1 / 12 := by dsimp only [B2]; norm_num
  have hB3_1 : B3 1 = 0 := by dsimp only [B3]; norm_num
  have hB3_0 : B3 0 = 0 := by dsimp only [B3]; norm_num
  dsimp only [G]
  rw [hdiff1, hdiff0, hB1_1, hB1_0, hB2_1, hB2_0, hB3_1, hB3_0]
  have hc1 : ((((k + 1 : ℕ) : ℝ) : ℂ)) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hc0 : (((k : ℝ) : ℂ)) = (k : ℂ) := by push_cast; rfl
  rw [hc1, hc0]
  have hdiv : ∀ z : ℂ, z / (1 - s) = -(z / (s - 1)) := fun z => by
    rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
  rw [hdiv, hdiv]
  push_cast
  ring

private lemma em_finite_sum {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) {s : ℂ} (hs1 : s ≠ 1) :
    -s * (s + 1) * (s + 2) *
      (∫ x in (N : ℝ)..(M : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) =
    ((M : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (s - 1) +
      (∑ k ∈ Finset.Ico N M, (k : ℂ) ^ (-s)) -
      (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (1 / 2 : ℂ) * (M : ℂ) ^ (-s) +
      (s / 12) * ((M : ℂ) ^ (-s - 1) - (N : ℂ) ^ (-s - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hNd : N ≤ N + d := Nat.le_add_right N d
    have hstep := em_step_identity (k := N + d) (by omega) hs1
    have hint1 : IntervalIntegrable (fun x : ℝ => (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3))
        volume (N : ℝ) ((N + d : ℕ) : ℝ) := by
      have hint_all := integrableOn_emRem_integrand (N := 1) le_rfl (s := s)
      -- Instead use boundedness on compact [N, N+d] directly!
      have hsub : Ioc (N : ℝ) ((N + d : ℕ) : ℝ) ⊆ Ioi (0 : ℝ) := fun x hx =>
        lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hx.1.le
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hNd)]
      have hmeas_pow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 3))
          (volume.restrict (Ioc (N : ℝ) ((N + d : ℕ) : ℝ))) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro x hx
        exact (hasDerivAt_ofReal_cpow_neg (hsub hx) (-s - 3)).continuousAt.continuousWithinAt
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ => (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3))
          (volume.restrict (Ioc (N : ℝ) ((N + d : ℕ) : ℝ))) :=
        (aestronglyMeasurable_B3_fract.mono_measure Measure.restrict_le_self).mul hmeas_pow
      have hC : ∃ C : ℝ, ∀ x ∈ Ioc (N : ℝ) ((N + d : ℕ) : ℝ),
          ‖(B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤ C := by
        refine ⟨(1 / 120 : ℝ) * max ((N : ℝ) ^ (-s.re - 3)) (((N + d : ℕ) : ℝ) ^ (-s.re - 3)),
          fun x hx => ?_⟩
        have hxpos : 0 < x := hsub hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hxpos]
        have hre : (-s - 3 : ℂ).re = -s.re - 3 := by simp
        rw [hre]
        refine mul_le_mul (abs_B3_fract_le x) ?_ (Real.rpow_nonneg hxpos.le _) (by norm_num)
        by_cases hsign : 0 ≤ -s.re - 3
        · exact (Real.rpow_le_rpow hxpos.le hx.2 hsign).trans (le_max_right _ _)
        · push Not at hsign
          have h1 : x ^ (-s.re - 3) ≤ (N : ℝ) ^ (-s.re - 3) :=
            Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hx.1.le hsign.le
          exact h1.trans (le_max_left _ _)
      obtain ⟨C, hC⟩ := hC
      refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x hx
    have hint2 : IntervalIntegrable (fun x : ℝ => (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3))
        volume ((N + d : ℕ) : ℝ) ((N + d + 1 : ℕ) : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ (N + d))]
      have hsub : Ioc ((N + d : ℕ) : ℝ) ((N + d + 1 : ℕ) : ℝ) ⊆ Ioi (0 : ℝ) := fun x hx =>
        lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hx.1.le
      have hmeas_pow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 3))
          (volume.restrict (Ioc ((N + d : ℕ) : ℝ) ((N + d + 1 : ℕ) : ℝ))) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro x hx
        exact (hasDerivAt_ofReal_cpow_neg (hsub hx) (-s - 3)).continuousAt.continuousWithinAt
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ => (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3))
          (volume.restrict (Ioc ((N + d : ℕ) : ℝ) ((N + d + 1 : ℕ) : ℝ))) :=
        (aestronglyMeasurable_B3_fract.mono_measure Measure.restrict_le_self).mul hmeas_pow
      refine (integrableOn_const
        (C := (1 / 120 : ℝ) * max (((N + d : ℕ) : ℝ) ^ (-s.re - 3)) (((N + d + 1 : ℕ) : ℝ) ^ (-s.re - 3)))
        (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxpos : 0 < x := hsub hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hxpos]
      have hre : (-s - 3 : ℂ).re = -s.re - 3 := by simp
      rw [hre]
      refine mul_le_mul (abs_B3_fract_le x) ?_ (Real.rpow_nonneg hxpos.le _) (by norm_num)
      by_cases hsign : 0 ≤ -s.re - 3
      · exact (Real.rpow_le_rpow hxpos.le hx.2 hsign).trans (le_max_right _ _)
      · push Not at hsign
        exact (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) hx.1.le hsign.le).trans
          (le_max_left _ _)
    rw [show ((N + (d + 1) : ℕ) : ℝ) = ((N + d + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add]
    rw [ih hNd, hstep]
    rw [show N + (d + 1) = (N + d) + 1 by omega, Finset.sum_Ico_succ_top hNd]
    ring

private lemma riemannZeta_eq_em_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = emMain N s + emRem N s := by
  have hs1 : s ≠ 1 := fun h => by subst h; norm_num at hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsum : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s := by
    have h0 : Summable fun n : ℕ => 1 / (n : ℂ) ^ s := Complex.summable_one_div_nat_cpow.mpr hs
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  have hlim_sum : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s)) := by
    have h := hsum.hasSum.tendsto_sum_nat
    refine h.congr fun M => Finset.sum_congr rfl fun n _ => ?_
    rw [one_div, Complex.cpow_neg, Nat.cast_add, Nat.cast_one]
  have hlim_rem : Tendsto
      (fun M : ℕ => -s * (s + 1) * (s + 2) *
        ∫ x in (N : ℝ)..(M : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3))
      atTop (𝓝 (emRem N s)) := by
    dsimp only [emRem]
    have hint := integrableOn_emRem_integrand hN (by linarith : -(2 : ℝ) < s.re)
    have hlim := (intervalIntegral_tendsto_integral_Ioi (a := (N : ℝ)) hint tendsto_id).comp
      tendsto_natCast_atTop_atTop
    exact hlim.const_mul (-s * (s + 1) * (s + 2))
  have hpow_zero : ∀ w : ℂ, w.re < 0 → Tendsto (fun M : ℕ => (M : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(-w.re))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp tendsto_natCast_atTop_atTop
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [neg_neg, ← Complex.ofReal_natCast, norm_ofReal_cpow (Nat.cast_pos.mpr hM)]
  have hM1 : Tendsto (fun M : ℕ => (M : ℂ) ^ (1 - s)) atTop (𝓝 0) :=
    hpow_zero (1 - s) (by simp; linarith)
  have hM2 : Tendsto (fun M : ℕ => (M : ℂ) ^ (-s)) atTop (𝓝 0) :=
    hpow_zero (-s) (by simp; linarith)
  have hM3 : Tendsto (fun M : ℕ => (M : ℂ) ^ (-s - 1)) atTop (𝓝 0) :=
    hpow_zero (-s - 1) (by simp; linarith)
  have hlim_lhs : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M - 1), ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s)) :=
    hlim_sum.comp (tendsto_sub_atTop_nat 1)
  have hlim_rhs : Tendsto (fun M : ℕ =>
      emMain N s +
      (-s * (s + 1) * (s + 2) *
        ∫ x in (N : ℝ)..(M : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) -
      (M : ℂ) ^ (1 - s) / (s - 1) -
      (1 / 2 : ℂ) * (M : ℂ) ^ (-s) -
      (s / 12) * (M : ℂ) ^ (-s - 1))
      atTop (𝓝 (emMain N s + emRem N s)) := by
    have h1 := (tendsto_const_nhds (x := emMain N s)).add hlim_rem
    have h2 := h1.sub (hM1.div_const (s - 1))
    have h3 := h2.sub (hM2.const_mul (1 / 2 : ℂ))
    have h4 := h3.sub (hM3.const_mul (s / 12))
    simpa using h4
  have heq : (fun M : ℕ => ∑ n ∈ Finset.range (M - 1), ((n + 1 : ℕ) : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun M : ℕ =>
        emMain N s +
        (-s * (s + 1) * (s + 2) *
          ∫ x in (N : ℝ)..(M : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) -
        (M : ℂ) ^ (1 - s) / (s - 1) -
        (1 / 2 : ℂ) * (M : ℂ) ^ (-s) -
        (s / 12) * (M : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop (N + 1)] with M hM
    rw [em_finite_sum hN (by omega) hs1]
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        (∑ k ∈ Finset.Ico N M, (k : ℂ) ^ (-s)) =
        (∑ n ∈ Finset.range (M - 1), ((n + 1 : ℕ) : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) := by
      have hIcc : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hNnot : N ∉ Finset.Ico 1 N := by simp
      have h1 : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) =
          (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) := by
        rw [hIcc, Finset.sum_insert hNnot, add_comm]
      rw [h1, add_right_comm, Finset.sum_Ico_consecutive _ hN (by omega : N ≤ M)]
      congr 1
      have hM1' : M = 1 + (M - 1) := by omega
      conv_lhs => rw [hM1']
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by rw [Nat.add_sub_cancel_left]) fun k _ => ?_
      congr 1; push_cast; ring
    dsimp only [emMain]
    linear_combination -hsum_eq
  exact tendsto_nhds_unique (hlim_lhs.congr' heq) hlim_rhs

private lemma differentiableOn_emRem {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (emRem N) {s : ℂ | 0 < s.re} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_diff : ∀ s₀ : ℂ, 0 < s₀.re →
      DifferentiableAt ℂ
        (fun s : ℂ => ∫ x in Ioi (N : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)) s₀ := by
    intro s₀ hs₀
    let ε : ℝ := s₀.re / 2
    have hε : 0 < ε := half_pos hs₀
    let F : ℂ → ℝ → ℂ := fun s x => (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)
    let F' : ℂ → ℝ → ℂ := fun s x =>
      -((B3 (Int.fract x) : ℂ) * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 3))
    let bound : ℝ → ℝ := fun x => (1 / 120 : ℝ) * x ^ (-(2 : ℝ))
    have hball : Metric.ball s₀ ε ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hε
    have hre_ball : ∀ s ∈ Metric.ball s₀ ε, ε < s.re := fun s hs => by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h3 : -(s.re - s₀.re) ≤ |s.re - s₀.re| := neg_le_abs _
      dsimp only [ε] at h1 h2 h3 ⊢
      linarith
    have hmeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi (N : ℝ))) := by
      filter_upwards [hball] with s hs
      exact (integrableOn_emRem_integrand hN (by linarith [hre_ball s hs])).aestronglyMeasurable
    have hint0 : Integrable (F s₀) (volume.restrict (Ioi (N : ℝ))) :=
      integrableOn_emRem_integrand hN (by linarith)
    have hmeas' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (N : ℝ))) := by
      have h1 : AEStronglyMeasurable (fun x : ℝ => (B3 (Int.fract x) : ℂ))
          (volume.restrict (Ioi (N : ℝ))) :=
        aestronglyMeasurable_B3_fract.mono_measure Measure.restrict_le_self
      have h2 : AEStronglyMeasurable (fun x : ℝ => (Real.log x : ℂ) * (x : ℂ) ^ (-s₀ - 3))
          (volume.restrict (Ioi (N : ℝ))) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro x (hx : (N : ℝ) < x)
        have hxpos : 0 < x := lt_trans hNpos hx
        have hc1 : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) x :=
          Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hxpos.ne')
        have hc2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s₀ - 3)) x :=
          (hasDerivAt_ofReal_cpow_neg hxpos (-s₀ - 3)).continuousAt
        exact (hc1.mul hc2).continuousWithinAt
      have h3 : F' s₀ = fun x => -((B3 (Int.fract x) : ℂ) * ((Real.log x : ℂ) * (x : ℂ) ^ (-s₀ - 3))) := by
        ext x; dsimp only [F']; ring
      rw [h3]
      exact (h1.mul h2).neg
    have hbound_le : ∀ᵐ x ∂(volume.restrict (Ioi (N : ℝ))),
        ∀ s ∈ Metric.ball s₀ ε, ‖F' s x‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (N : ℝ) < x) s hs
      have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hN) hx.le
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hlog_le : |Real.log x| ≤ x := by
        rw [abs_of_nonneg (Real.log_nonneg hx1)]
        linarith [Real.log_le_sub_one_of_pos hxpos]
      have hre_s : ε < s.re := hre_ball s hs
      have hpow_le : x ^ (-s.re - 3) ≤ x ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      dsimp only [F', bound]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, norm_ofReal_cpow hxpos]
      have hre : (-s - 3 : ℂ).re = -s.re - 3 := by simp
      rw [hre]
      calc |B3 (Int.fract x)| * |Real.log x| * x ^ (-s.re - 3)
          ≤ (1 / 120 : ℝ) * x * x ^ (-(3 : ℝ)) := by
            gcongr
            · exact abs_B3_fract_le x
        _ = (1 / 120 : ℝ) * x ^ (-(2 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_one_add' hxpos.le (by norm_num : (1 : ℝ) + (-(3 : ℝ)) ≠ 0)]
            norm_num
    have hbound_int : Integrable bound (volume.restrict (Ioi (N : ℝ))) :=
      (integrableOn_Ioi_rpow_neg hNpos (by norm_num : (1 : ℝ) < 2)).const_mul (1 / 120 : ℝ)
    have hderiv : ∀ᵐ x ∂(volume.restrict (Ioi (N : ℝ))),
        ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (fun z : ℂ => F z x) (F' s x) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (N : ℝ) < x) s _
      have hxpos : 0 < x := lt_trans hNpos hx
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
      have h1 : HasDerivAt (fun z : ℂ => -z - 3) (-1) s := by
        simpa using (hasDerivAt_id s).neg.sub_const (3 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z - 3))
          ((x : ℂ) ^ (-s - 3) * Complex.log (x : ℂ) * (-1)) s :=
        h1.const_cpow (Or.inl hxC)
      have hlogC : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hxpos.le).symm
      rw [hlogC] at h2
      have h3 := h2.const_mul (B3 (Int.fract x) : ℂ)
      refine h3.congr_deriv ?_
      dsimp only [F']; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas hint0 hmeas'
      hbound_le hbound_int hderiv).2.differentiableAt
  intro s (hs : 0 < s.re)
  unfold emRem
  have h1 : DifferentiableAt ℂ (fun z : ℂ => -z * (z + 1) * (z + 2)) s := by fun_prop
  exact (h1.mul (hI_diff s hs)).differentiableWithinAt

private lemma differentiableOn_emMain {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
  intro s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
  have hcpow : ∀ (k : ℕ), 1 ≤ k → ∀ (f : ℂ → ℂ), DifferentiableAt ℂ f s →
      DifferentiableAt ℂ (fun z : ℂ => (k : ℂ) ^ (f z)) s := fun k hk f hf => by
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (hf.hasDerivAt.const_cpow (Or.inl hkC)).differentiableAt
  have hsum : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) s :=
    DifferentiableAt.fun_sum fun n hn =>
      hcpow n (Finset.mem_Icc.mp hn).1 (fun z => -z) (by fun_prop)
  have ht1 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1)) s :=
    (hcpow N hN (fun z => 1 - z) (by fun_prop)).div (by fun_prop) hs1
  have ht2 : DifferentiableAt ℂ (fun z : ℂ => (1 / 2 : ℂ) * (N : ℂ) ^ (-z)) s :=
    (hcpow N hN (fun z => -z) (by fun_prop)).const_mul _
  have ht3 : DifferentiableAt ℂ (fun z : ℂ => (z / 12) * (N : ℂ) ^ (-z - 1)) s :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z / 12) s).mul
      (hcpow N hN (fun z => -z - 1) (by fun_prop))
  exact (((hsum.add ht1).sub ht2).add ht3).differentiableWithinAt

private lemma isOpen_rightHalfPlane_sdiff_one : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

private lemma isPreconnected_rightHalfPlane_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  let S1 : Set ℂ := {s | 0 < s.re ∧ s.re < 1}
  let S2 : Set ℂ := {s | 0 < s.re ∧ 0 < s.im}
  let S3 : Set ℂ := {s | 1 < s.re}
  let S4 : Set ℂ := {s | 0 < s.re ∧ s.im < 0}
  have hS1 : IsPreconnected S1 := (Convex.isPreconnected (by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hx.1, hy.1]
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hx.2, hy.2]))
  have hS2 : IsPreconnected S2 := (Convex.isPreconnected (by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hx.1, hy.1]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hx.2, hy.2]))
  have hS3 : IsPreconnected S3 := (Convex.isPreconnected (by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, S3, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith))
  have hS4 : IsPreconnected S4 := (Convex.isPreconnected (by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hx.1, hy.1]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hx.2, hy.2]))
  have h12 : IsPreconnected (S1 ∪ S2) :=
    hS1.union (⟨1 / 2, 1⟩ : ℂ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hS2
  have h123 : IsPreconnected ((S1 ∪ S2) ∪ S3) :=
    h12.union (⟨2, 1⟩ : ℂ) (Or.inr ⟨by norm_num, by norm_num⟩) (show (1 : ℝ) < (⟨2, 1⟩ : ℂ).re by norm_num) hS3
  have h1234 : IsPreconnected (((S1 ∪ S2) ∪ S3) ∪ S4) :=
    h123.union (⟨2, -1⟩ : ℂ) (Or.inr (show (1 : ℝ) < (⟨2, -1⟩ : ℂ).re by norm_num))
      ⟨by norm_num, by norm_num⟩ hS4
  have heq : (((S1 ∪ S2) ∪ S3) ∪ S4) = {s : ℂ | 0 < s.re} \ {1} := by
    ext s
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, S1, S2, S3, S4]
    constructor
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | h1) | ⟨h1, h2⟩)
      · exact ⟨h1, fun h => by subst h; norm_num at h2⟩
      · exact ⟨h1, fun h => by subst h; norm_num at h2⟩
      · exact ⟨by linarith, fun h => by subst h; norm_num at h1⟩
      · exact ⟨h1, fun h => by subst h; norm_num at h2⟩
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨hre, hlt⟩))
      · have him : s.im ≠ 0 := fun h0 => hne (Complex.ext heq1 h0)
        rcases lt_or_gt_of_ne him with hlt | hgt
        · exact Or.inr ⟨hre, hlt⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hgt⟩))
      · exact Or.inl (Or.inr hgt)
  rwa [← heq]

private lemma riemannZeta_eq_em {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = emMain N s + emRem N s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hU_open : IsOpen U := isOpen_rightHalfPlane_sdiff_one
  have hU_conn : IsPreconnected U := isPreconnected_rightHalfPlane_sdiff_one
  have hf_an : AnalyticOnNhd ℂ riemannZeta U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ (fun z => emMain N z + emRem N z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    exact (differentiableOn_emMain hN).add
      ((differentiableOn_emRem hN).mono Set.sdiff_subset)
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] (fun z => emMain N z + emRem N z) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact riemannZeta_eq_em_of_one_lt_re hN hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_conn h2U hev ⟨hre, hs1⟩

private lemma norm_emRem_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 1 / 2 ≤ s.re) :
    ‖emRem N s‖ ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 300 * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [emRem]
  rw [norm_mul, norm_mul, norm_mul, norm_neg]
  have hint_le : ‖∫ x in Ioi (N : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤
      (1 / 300 : ℝ) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have hdom_int : IntegrableOn (fun x : ℝ => (1 / 120 : ℝ) * x ^ (-(7 / 2 : ℝ)))
        (Ioi (N : ℝ)) volume :=
      (integrableOn_Ioi_rpow_neg hNpos (by norm_num : (1 : ℝ) < 7 / 2)).const_mul (1 / 120 : ℝ)
    have hpt : ∀ᵐ x ∂(volume.restrict (Ioi (N : ℝ))),
        ‖(B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)‖ ≤ (1 / 120 : ℝ) * x ^ (-(7 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : (N : ℝ) < x)
      have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hN) hx.le
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow hxpos]
      have hre' : (-s - 3 : ℂ).re = -s.re - 3 := by simp
      rw [hre']
      refine mul_le_mul (abs_B3_fract_le x) ?_ (Real.rpow_nonneg hxpos.le _) (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h1 := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (integrableOn_emRem_integrand hN (by linarith)).norm hdom_int hpt)
    rw [integral_const_mul, integral_Ioi_rpow_neg hNpos (by norm_num : (1 : ℝ) < 7 / 2)] at h1
    refine h1.trans_eq ?_
    have h1' : (1 : ℝ) - 7 / 2 = -(5 / 2 : ℝ) := by norm_num
    rw [h1']; ring
  calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ *
        ‖∫ x in Ioi (N : ℝ), (B3 (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - 3)‖
      ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ((1 / 300 : ℝ) * (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 300 * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by ring

/- Section 2: Direct Analytic Non-Vanishing on [1/2, 1] × (0, 2] -/

private lemma riemannZeta_ne_zero_of_im_le_two {s : ℂ}
    (hre1 : 1 / 2 ≤ s.re) (hre2 : s.re ≤ 1) (him1 : 0 < s.im) (him2 : s.im ≤ 2) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := fun h => by subst h; norm_num at him1
  have hzeta := riemannZeta_eq_em (N := 1) le_rfl (by linarith) hs1
  have hmul : (s - 1) * riemannZeta s =
      (1 + (s - 1) / 2 + s * (s - 1) / 12) + (s - 1) * emRem 1 s := by
    rw [hzeta, mul_add]
    congr 1
    dsimp only [emMain]
    have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    simp only [Nat.cast_one, Complex.one_cpow]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hs1']
    ring
  have hmain_re : (19 / 48 : ℝ) ≤ (1 + (s - 1) / 2 + s * (s - 1) / 12 : ℂ).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.sub_re,
      Complex.mul_re, Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith
  have hrem_le : ‖(s - 1) * emRem 1 s‖ ≤ 1 / 6 := by
    rw [norm_mul]
    have h1 := norm_emRem_le (N := 1) le_rfl hre1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
    have hns1 : ‖s - 1‖ ^ 2 ≤ 17 / 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith
    have hns0 : ‖s‖ ^ 2 ≤ 5 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    have hns2 : ‖s + 1‖ ^ 2 ≤ 8 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    have hns3 : ‖s + 2‖ ^ 2 ≤ 13 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
      nlinarith
    have hprod_sq : (‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖) ^ 2 ≤ 50 ^ 2 := by
      have : (‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖) ^ 2 =
          ‖s - 1‖ ^ 2 * ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * ‖s + 2‖ ^ 2 := by ring
      rw [this]
      calc ‖s - 1‖ ^ 2 * ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * ‖s + 2‖ ^ 2
          ≤ (17 / 4 : ℝ) * 5 * 8 * 13 := by gcongr
        _ ≤ 50 ^ 2 := by norm_num
    have hprod : ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 50 := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (s - 1)) (norm_nonneg s))
        (norm_nonneg (s + 1))) (norm_nonneg (s + 2))]
    calc ‖s - 1‖ * ‖emRem 1 s‖
        ≤ ‖s - 1‖ * (‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 300) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖) / 300 := by ring
      _ ≤ 50 / 300 := by linarith
      _ = 1 / 6 := by norm_num
  have hre_pos : (0 : ℝ) < ((s - 1) * riemannZeta s).re := by
    rw [hmul, Complex.add_re]
    have habs : |((s - 1) * emRem 1 s).re| ≤ 1 / 6 :=
      (Complex.abs_re_le_norm _).trans hrem_le
    linarith [(neg_le_abs _).trans habs]
  intro h0
  rw [h0, mul_zero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/- Section 3: Derivatives and 1st-Order Centered Taylor Bound for emMain -/

private noncomputable def emMainDeriv (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, -(Real.log n : ℂ) * (n : ℂ) ^ (-s)) +
    (N : ℂ) ^ (1 - s) * (-(Real.log N : ℂ) * (s - 1) - 1) / (s - 1) ^ 2 +
    ((Real.log N : ℂ) / 2) * (N : ℂ) ^ (-s) +
    ((1 - s * (Real.log N : ℂ)) / 12) * (N : ℂ) ^ (-s - 1)

private noncomputable def emMainDeriv2 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ 2 * (n : ℂ) ^ (-s)) +
    (N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) ^ 2 / (s - 1) +
      2 * (Real.log N : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3) -
    ((Real.log N : ℂ) ^ 2 / 2) * (N : ℂ) ^ (-s) +
    ((-2 * (Real.log N : ℂ) + s * (Real.log N : ℂ) ^ 2) / 12) * (N : ℂ) ^ (-s - 1)

private lemma hasDerivAt_nat_cpow {k : ℕ} (hk : 1 ≤ k) {f : ℂ → ℂ} {f' s : ℂ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun z : ℂ => (k : ℂ) ^ (f z)) ((k : ℂ) ^ (f s) * (Real.log k : ℂ) * f') s := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := hf.const_cpow (Or.inl hkC)
  have hlog : Complex.log (k : ℂ) = (Real.log k : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hkpos.le]
  rwa [hlog] at h

private lemma hasDerivAt_emMain {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (emMain N) (emMainDeriv N s) s := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc 1 N, -(Real.log n : ℂ) * (n : ℂ) ^ (-s)) s := by
    refine HasDerivAt.fun_sum fun n hn => ?_
    have h1 := hasDerivAt_nat_cpow (Finset.mem_Icc.mp hn).1 (hasDerivAt_id s).neg
    refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hd_N1ms : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z))
      (-(Real.log N : ℂ) * (N : ℂ) ^ (1 - s)) s := by
    have h1 := hasDerivAt_nat_cpow hN ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
    refine h1.congr_deriv ?_; simp only [Pi.sub_apply, id_eq]; ring
  have ht1 : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1))
      ((N : ℂ) ^ (1 - s) * (-(Real.log N : ℂ) * (s - 1) - 1) / (s - 1) ^ 2) s := by
    have h1 := hd_N1ms.div ((hasDerivAt_id s).sub_const (1 : ℂ)) hs1'
    refine h1.congr_deriv ?_
    simp only [id_eq]; field_simp [hs1']
  have ht2 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) * (N : ℂ) ^ (-z))
      (-((Real.log N : ℂ) / 2) * (N : ℂ) ^ (-s)) s := by
    have h1 := (hasDerivAt_nat_cpow hN (hasDerivAt_id s).neg).const_mul (1 / 2 : ℂ)
    refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have ht3 : HasDerivAt (fun z : ℂ => (z / 12) * (N : ℂ) ^ (-z - 1))
      (((1 - s * (Real.log N : ℂ)) / 12) * (N : ℂ) ^ (-s - 1)) s := by
    have hpow := hasDerivAt_nat_cpow hN ((hasDerivAt_id s).neg.sub_const (1 : ℂ))
    have h1 := ((hasDerivAt_id s).div_const (12 : ℂ)).mul hpow
    refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hall := ((hsum.add ht1).sub ht2).add ht3
  refine hall.congr_deriv ?_
  dsimp only [emMainDeriv]; ring

private lemma hasDerivAt_emMainDeriv {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs1 : s ≠ 1) :
    HasDerivAt (emMainDeriv N) (emMainDeriv2 N s) s := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, -(Real.log n : ℂ) * (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ 2 * (n : ℂ) ^ (-s)) s := by
    refine HasDerivAt.fun_sum fun n hn => ?_
    have h1 := (hasDerivAt_nat_cpow (Finset.mem_Icc.mp hn).1 (hasDerivAt_id s).neg).const_mul
      (-(Real.log n : ℂ))
    refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hd_N1ms : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z))
      (-(Real.log N : ℂ) * (N : ℂ) ^ (1 - s)) s := by
    have h1 := hasDerivAt_nat_cpow hN ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
    refine h1.congr_deriv ?_; simp only [Pi.sub_apply, id_eq]; ring
  have ht1 : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z) * (-(Real.log N : ℂ) * (z - 1) - 1) / (z - 1) ^ 2)
      ((N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) ^ 2 / (s - 1) +
        2 * (Real.log N : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3)) s := by
    have hnum_fac : HasDerivAt (fun z : ℂ => -(Real.log N : ℂ) * (z - 1) - 1) (-(Real.log N : ℂ)) s := by
      have h1 := (((hasDerivAt_id s).sub_const (1 : ℂ)).const_mul (-(Real.log N : ℂ))).sub_const (1 : ℂ)
      refine h1.congr_deriv ?_; ring
    have hnum := hd_N1ms.mul hnum_fac
    have hden : HasDerivAt (fun z : ℂ => (z - 1) ^ 2) (2 * (s - 1)) s := by
      have h1 := (hasDerivAt_pow 2 (s - 1)).comp s ((hasDerivAt_id s).sub_const (1 : ℂ))
      refine h1.congr_deriv ?_; simp
    have hdiv := hnum.div hden (pow_ne_zero 2 hs1')
    refine hdiv.congr_deriv ?_
    simp only [Pi.mul_apply]; field_simp [hs1']; ring
  have ht2 : HasDerivAt (fun z : ℂ => ((Real.log N : ℂ) / 2) * (N : ℂ) ^ (-z))
      (-((Real.log N : ℂ) ^ 2 / 2) * (N : ℂ) ^ (-s)) s := by
    have h1 := (hasDerivAt_nat_cpow hN (hasDerivAt_id s).neg).const_mul ((Real.log N : ℂ) / 2)
    refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have ht3 : HasDerivAt (fun z : ℂ => ((1 - z * (Real.log N : ℂ)) / 12) * (N : ℂ) ^ (-z - 1))
      (((-2 * (Real.log N : ℂ) + s * (Real.log N : ℂ) ^ 2) / 12) * (N : ℂ) ^ (-s - 1)) s := by
    have hlin : HasDerivAt (fun z : ℂ => (1 - z * (Real.log N : ℂ)) / 12) (-(Real.log N : ℂ) / 12) s := by
      have h1 := ((hasDerivAt_const s (1 : ℂ)).sub ((hasDerivAt_id s).mul_const (Real.log N : ℂ))).div_const (12 : ℂ)
      refine h1.congr_deriv ?_; ring
    have hpow := hasDerivAt_nat_cpow hN ((hasDerivAt_id s).neg.sub_const (1 : ℂ))
    have h1 := hlin.mul hpow
    refine h1.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
  have hall := ((hsum.add ht1).add ht2).add ht3
  refine hall.congr_deriv ?_
  dsimp only [emMainDeriv2]; ring

private lemma norm_emMain_taylor_sub_le {N : ℕ} (hN : 1 ≤ N) {s₀ s : ℂ} {M₂ : ℝ}
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (s - s₀) ≠ 1 ∧ ‖emMainDeriv2 N (s₀ + (u : ℂ) * (s - s₀))‖ ≤ M₂) :
    ‖emMain N s - emMain N s₀ - emMainDeriv N s₀ * (s - s₀)‖ ≤ M₂ / 2 * ‖s - s₀‖ ^ 2 := by
  let γ : ℝ → ℂ := fun u => s₀ + (u : ℂ) * (s - s₀)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (s - s₀) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (s - s₀)) (0 + 1 * (s - s₀)) u :=
      (hasDerivAt_const u s₀).add (h1.mul_const (s - s₀))
    simpa [γ] using h2
  have hderiv_diff : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖emMainDeriv N (γ u) - emMainDeriv N s₀‖ ≤ M₂ * u * ‖s - s₀‖ := fun u hu => by
    have hd : ∀ v ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun t : ℝ => emMainDeriv N (γ t)) (emMainDeriv2 N (γ v) * (s - s₀)) v := by
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      exact (hasDerivAt_emMainDeriv hN (hseg v hv01).1).comp v (hγ_deriv v)
    have hcont : ContinuousOn (fun t : ℝ => emMainDeriv2 N (γ t) * (s - s₀)) (uIcc 0 u) := by
      rw [uIcc_of_le hu.1]
      intro v hv
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      have hne : γ v - 1 ≠ 0 := sub_ne_zero.mpr (hseg v hv01).1
      have hγc : ContinuousAt γ v := (hγ_deriv v).continuousAt
      have hcp : ∀ (k : ℕ), 1 ≤ k → ∀ (f : ℂ → ℂ), ContinuousAt f (γ v) →
          ContinuousAt (fun t : ℝ => (k : ℂ) ^ (f (γ t))) v := fun k hk f hf => by
        have hbase : ContinuousAt (fun z : ℂ => (k : ℂ) ^ z) (f (γ v)) :=
          (hasDerivAt_nat_cpow hk (hasDerivAt_id (f (γ v)))).continuousAt
        exact (hbase.comp hf).comp hγc
      have hc1 : ContinuousAt (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
          (Real.log n : ℂ) ^ 2 * (n : ℂ) ^ (-(γ t))) v :=
        tendsto_finsetSum (Finset.Icc 1 N) fun n hn =>
          continuousAt_const.mul (hcp n (Finset.mem_Icc.mp hn).1 (fun z => -z) continuousAt_neg)
      have hc2 : ContinuousAt (fun t : ℝ => (N : ℂ) ^ (1 - γ t) *
          ((Real.log N : ℂ) ^ 2 / (γ t - 1) + 2 * (Real.log N : ℂ) / (γ t - 1) ^ 2 +
            2 / (γ t - 1) ^ 3)) v := by
        have ha := hcp N hN (fun z => 1 - z) (continuousAt_const.sub continuousAt_id)
        have hsub : ContinuousAt (fun t : ℝ => γ t - 1) v := hγc.sub continuousAt_const
        have hb1 : ContinuousAt (fun t : ℝ => (Real.log N : ℂ) ^ 2 / (γ t - 1)) v :=
          continuousAt_const.div hsub hne
        have hb2 : ContinuousAt (fun t : ℝ => 2 * (Real.log N : ℂ) / (γ t - 1) ^ 2) v :=
          continuousAt_const.div (hsub.pow 2) (pow_ne_zero 2 hne)
        have hb3 : ContinuousAt (fun t : ℝ => (2 : ℂ) / (γ t - 1) ^ 3) v :=
          continuousAt_const.div (hsub.pow 3) (pow_ne_zero 3 hne)
        exact ha.mul ((hb1.add hb2).add hb3)
      have hc3 : ContinuousAt (fun t : ℝ => ((Real.log N : ℂ) ^ 2 / 2) * (N : ℂ) ^ (-(γ t))) v :=
        continuousAt_const.mul (hcp N hN (fun z => -z) continuousAt_neg)
      have hc4 : ContinuousAt (fun t : ℝ =>
          ((-2 * (Real.log N : ℂ) + γ t * (Real.log N : ℂ) ^ 2) / 12) *
            (N : ℂ) ^ (-(γ t) - 1)) v := by
        have ha : ContinuousAt (fun t : ℝ => (-2 * (Real.log N : ℂ) + γ t * (Real.log N : ℂ) ^ 2) / 12) v :=
          (continuousAt_const.add (hγc.mul continuousAt_const)).div_const _
        have hb := hcp N hN (fun z => -z - 1) (continuousAt_neg.sub continuousAt_const)
        exact ha.mul hb
      exact ((((hc1.add hc2).sub hc3).add hc4).mul continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    have hγ0 : γ 0 = s₀ := by simp [γ]
    rw [hγ0] at hftc
    rw [← hftc]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun v : ℝ => emMainDeriv2 N (γ v) * (s - s₀))
      (g := fun _ : ℝ => M₂ * ‖s - s₀‖) hu.1
      (Filter.Eventually.of_forall fun v hv => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hseg v ⟨hv.1.le, hv.2.trans hu.2⟩).2 (norm_nonneg _))
      (continuous_const.intervalIntegrable (μ := volume) 0 u)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnorm
    linarith
  let g : ℝ → ℂ := fun u => emMain N (γ u) - emMain N s₀ - emMainDeriv N s₀ * (γ u - s₀)
  have hg_deriv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g ((emMainDeriv N (γ u) - emMainDeriv N s₀) * (s - s₀)) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h1 := (hasDerivAt_emMain hN (hseg u hu).1).comp u (hγ_deriv u)
    have h2 : HasDerivAt (fun t : ℝ => emMainDeriv N s₀ * (γ t - s₀))
        (emMainDeriv N s₀ * (s - s₀)) u :=
      ((hγ_deriv u).sub_const s₀).const_mul (emMainDeriv N s₀)
    have h3 := (h1.sub_const (emMain N s₀)).sub h2
    refine h3.congr_deriv ?_; ring
  have hg_cont : ContinuousOn (fun u : ℝ => (emMainDeriv N (γ u) - emMainDeriv N s₀) * (s - s₀))
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have h1 : ContinuousAt (fun t : ℝ => emMainDeriv N (γ t)) u := by
      simpa [Function.comp_def] using ((hasDerivAt_emMainDeriv hN (hseg u hu).1).comp u (hγ_deriv u)).continuousAt
    exact ((h1.sub continuousAt_const).mul continuousAt_const).continuousWithinAt
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hg1 : g 1 = emMain N s - emMain N s₀ - emMainDeriv N s₀ * (s - s₀) := by simp [g, γ]
  rw [hg0, hg1, sub_zero] at hftc2
  rw [← hftc2]
  have hmono := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun u : ℝ => (emMainDeriv N (γ u) - emMainDeriv N s₀) * (s - s₀))
    (g := fun u : ℝ => M₂ * ‖s - s₀‖ ^ 2 * u) zero_le_one
    (Filter.Eventually.of_forall fun u hu => by
      rw [norm_mul]
      calc ‖emMainDeriv N (γ u) - emMainDeriv N s₀‖ * ‖s - s₀‖
          ≤ (M₂ * u * ‖s - s₀‖) * ‖s - s₀‖ :=
            mul_le_mul_of_nonneg_right (hderiv_diff u ⟨hu.1.le, hu.2⟩) (norm_nonneg _)
        _ = M₂ * ‖s - s₀‖ ^ 2 * u := by ring)
    ((by fun_prop : Continuous fun u : ℝ => M₂ * ‖s - s₀‖ ^ 2 * u).intervalIntegrable (μ := volume) 0 1)
  have hint_u : (∫ u in (0 : ℝ)..1, M₂ * ‖s - s₀‖ ^ 2 * u) = M₂ / 2 * ‖s - s₀‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  rwa [hint_u] at hmono

private lemma norm_emMainDeriv2_le {N : ℕ} (hN : 2 ≤ N) {s : ℂ} {σ₀ t₀ t₁ : ℝ}
    (hσ₀ : 0 < σ₀) (ht₀ : 0 < t₀) (hre1 : σ₀ ≤ s.re) (hre2 : s.re ≤ 1)
    (him1 : t₀ ≤ s.im) (him2 : s.im ≤ t₁) :
    ‖emMainDeriv2 N s‖ ≤
      (∑ n ∈ Finset.Icc 2 N, (Real.log n) ^ 2 * (n : ℝ) ^ (-σ₀)) +
      (N : ℝ) ^ (1 - σ₀) * ((Real.log N) ^ 2 / t₀ + 2 * Real.log N / t₀ ^ 2 + 2 / t₀ ^ 3) +
      (Real.log N) ^ 2 / 2 * (N : ℝ) ^ (-σ₀) +
      ((2 * Real.log N + Real.sqrt (1 + t₁ ^ 2) * (Real.log N) ^ 2) / 12) * (N : ℝ) ^ (-σ₀ - 1) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hsm1 : t₀ ≤ ‖s - 1‖ := by
    have h1 : |s.im| ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simpa using this
    rw [abs_of_pos (lt_of_lt_of_le ht₀ him1)] at h1
    exact him1.trans h1
  have hsm1_pos : 0 < ‖s - 1‖ := lt_of_lt_of_le ht₀ hsm1
  have hNs : ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-σ₀) := by
    rw [← Complex.ofReal_natCast, norm_ofReal_cpow hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
  have hN1ms : ‖(N : ℂ) ^ (1 - s)‖ ≤ (N : ℝ) ^ (1 - σ₀) := by
    rw [← Complex.ofReal_natCast, norm_ofReal_cpow hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
  have hNms1 : ‖(N : ℂ) ^ (-s - 1)‖ ≤ (N : ℝ) ^ (-σ₀ - 1) := by
    rw [← Complex.ofReal_natCast, norm_ofReal_cpow hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
  have hnorm_s : ‖s‖ ≤ Real.sqrt (1 + t₁ ^ 2) := by
    have hsq : ‖s‖ ^ 2 ≤ 1 + t₁ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre_sq : s.re ^ 2 ≤ 1 := by nlinarith
      have him_sq : s.im ^ 2 ≤ t₁ ^ 2 := by nlinarith
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  dsimp only [emMainDeriv2]
  have htri1 : ‖(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ 2 * (n : ℂ) ^ (-s))‖ ≤
      ∑ n ∈ Finset.Icc 2 N, (Real.log n) ^ 2 * (n : ℝ) ^ (-σ₀) := by
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.log_one, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, zero_add]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n)
    have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
      ← Complex.ofReal_natCast, norm_ofReal_cpow hnpos]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by simp; linarith)
  have htri2 : ‖(N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) ^ 2 / (s - 1) +
        2 * (Real.log N : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3)‖ ≤
      (N : ℝ) ^ (1 - σ₀) * ((Real.log N) ^ 2 / t₀ + 2 * Real.log N / t₀ ^ 2 + 2 / t₀ ^ 3) := by
    rw [norm_mul]
    refine mul_le_mul hN1ms ?_ (norm_nonneg _) (Real.rpow_nonneg hNpos.le _)
    have ha : ‖(Real.log N : ℂ) ^ 2 / (s - 1)‖ ≤ (Real.log N) ^ 2 / t₀ := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN]
      exact div_le_div_of_nonneg_left (sq_nonneg _) ht₀ hsm1
    have hb : ‖2 * (Real.log N : ℂ) / (s - 1) ^ 2‖ ≤ 2 * Real.log N / t₀ ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hlogN]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos ht₀ 2)
        (pow_le_pow_left₀ ht₀.le hsm1 2)
    have hc : ‖(2 : ℂ) / (s - 1) ^ 3‖ ≤ 2 / t₀ ^ 3 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ht₀ 3)
        (pow_le_pow_left₀ ht₀.le hsm1 3)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)
  have htri3 : ‖((Real.log N : ℂ) ^ 2 / 2) * (N : ℂ) ^ (-s)‖ ≤
      (Real.log N) ^ 2 / 2 * (N : ℝ) ^ (-σ₀) := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlogN, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hNs (by positivity)
  have htri4 : ‖((-2 * (Real.log N : ℂ) + s * (Real.log N : ℂ) ^ 2) / 12) * (N : ℂ) ^ (-s - 1)‖ ≤
      ((2 * Real.log N + Real.sqrt (1 + t₁ ^ 2) * (Real.log N) ^ 2) / 12) * (N : ℝ) ^ (-σ₀ - 1) := by
    rw [norm_mul, norm_div, Complex.norm_ofNat]
    refine mul_le_mul ?_ hNms1 (norm_nonneg _) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlogN]
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN]
      exact mul_le_mul_of_nonneg_right hnorm_s (sq_nonneg _)
  have hstep1 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ 2 * (n : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) ^ 2 / (s - 1) +
        2 * (Real.log N : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3) -
      ((Real.log N : ℂ) ^ 2 / 2) * (N : ℂ) ^ (-s))
    (((-2 * (Real.log N : ℂ) + s * (Real.log N : ℂ) ^ 2) / 12) * (N : ℂ) ^ (-s - 1))
  have hstep2 := norm_sub_le
    ((∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ 2 * (n : ℂ) ^ (-s)) +
      (N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) ^ 2 / (s - 1) +
        2 * (Real.log N : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3))
    (((Real.log N : ℂ) ^ 2 / 2) * (N : ℂ) ^ (-s))
  have hstep3 := norm_add_le
    (∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) ^ 2 * (n : ℂ) ^ (-s))
    ((N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) ^ 2 / (s - 1) +
      2 * (Real.log N : ℂ) / (s - 1) ^ 2 + 2 / (s - 1) ^ 3))
  linarith

/- Section 4: Certified Fixed-Point Integer Interval Arithmetic and Box Subdivision on [1/2, 1] x [2, 14] -/

private abbrev SC : ℤ := 1048576

private lemma SC_pos_int : (0 : ℤ) < SC := by decide
private lemma SC_pos_real : (0 : ℝ) < (SC : ℝ) := by norm_num [SC]

private def fdiv (a b : ℤ) : ℤ := a / b

private def cdiv (a b : ℤ) : ℤ := -((-a) / b)

private lemma fdiv_mul_le (a : ℤ) {b : ℤ} (hb : 0 < b) : fdiv a b * b ≤ a := by
  unfold fdiv
  have h1 := Int.ediv_mul_add_emod a b
  have h2 := Int.emod_nonneg a (ne_of_gt hb)
  omega

private lemma le_cdiv_mul (a : ℤ) {b : ℤ} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h := fdiv_mul_le (-a) hb
  unfold fdiv at h
  rw [neg_mul]
  omega

private lemma fdiv_div_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((fdiv a b : ℤ) : ℝ) / (SC : ℝ) ≤ (a : ℝ) / ((b : ℝ) * (SC : ℝ)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have hle : ((fdiv a b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast fdiv_mul_le a hb
  rw [div_le_div_iff₀ hS (mul_pos hbR hS)]
  nlinarith

private lemma le_cdiv_div (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / ((b : ℝ) * (SC : ℝ)) ≤ ((cdiv a b : ℤ) : ℝ) / (SC : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have hle : (a : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) * (b : ℝ) := by
    exact_mod_cast le_cdiv_mul a hb
  rw [div_le_div_iff₀ (mul_pos hbR hS) hS]
  nlinarith

private abbrev Iv := ℤ × ℤ

private def InIv (x : ℝ) (iv : Iv) : Prop :=
  (iv.1 : ℝ) / (SC : ℝ) ≤ x ∧ x ≤ (iv.2 : ℝ) / (SC : ℝ)

private abbrev ivPt (a : ℤ) : Iv := (a, a)

private def ivAdd : Iv → Iv → Iv
  | (a1, a2), (b1, b2) => (a1 + b1, a2 + b2)

private def ivSub : Iv → Iv → Iv
  | (a1, a2), (b1, b2) => (a1 - b2, a2 - b1)

private def ivNeg : Iv → Iv
  | (a1, a2) => (-a2, -a1)

private def ivScale (c : ℤ) : Iv → Iv
  | (a1, a2) => if 0 ≤ c then (c * a1, c * a2) else (c * a2, c * a1)

private def ivDivNat : Iv → ℕ → Iv
  | (a1, a2), d => (fdiv a1 (d : ℤ), cdiv a2 (d : ℤ))

private def min2 (x y : ℤ) : ℤ := if x ≤ y then x else y

private def max2 (x y : ℤ) : ℤ := if x ≤ y then y else x

private def ivMul : Iv → Iv → Iv
  | (a1, a2), (b1, b2) =>
    if 0 ≤ a1 then
      if 0 ≤ b1 then (fdiv (a1 * b1) SC, cdiv (a2 * b2) SC)
      else if b2 ≤ 0 then (fdiv (a2 * b1) SC, cdiv (a1 * b2) SC)
      else (fdiv (a2 * b1) SC, cdiv (a2 * b2) SC)
    else if a2 ≤ 0 then
      if 0 ≤ b1 then (fdiv (a1 * b2) SC, cdiv (a2 * b1) SC)
      else if b2 ≤ 0 then (fdiv (a2 * b2) SC, cdiv (a1 * b1) SC)
      else (fdiv (a1 * b2) SC, cdiv (a1 * b1) SC)
    else
      if 0 ≤ b1 then (fdiv (a1 * b2) SC, cdiv (a2 * b2) SC)
      else if b2 ≤ 0 then (fdiv (a2 * b1) SC, cdiv (a1 * b1) SC)
      else (fdiv (min2 (a1 * b2) (a2 * b1)) SC, cdiv (max2 (a1 * b1) (a2 * b2)) SC)

private def ivInvPos : Iv → Iv
  | (a1, a2) => (fdiv (SC * SC) a2, cdiv (SC * SC) a1)

private def ivAbsMax : Iv → ℤ
  | (a1, a2) => max2 (max2 a1 (-a1)) (max2 a2 (-a2))

private lemma InIv_pt (a : ℤ) : InIv ((a : ℝ) / (SC : ℝ)) (ivPt a) :=
  ⟨le_rfl, le_rfl⟩

private lemma InIv_zero : InIv 0 (0, 0) := by
  simp [InIv]

private lemma InIv_one : InIv 1 (SC, SC) := by
  simp [InIv]

private lemma InIv_add {x y : ℝ} {a b : Iv} (hx : InIv x a) (hy : InIv y b) :
    InIv (x + y) (ivAdd a b) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  refine ⟨?_, ?_⟩
  · simp only [ivAdd, Int.cast_add, add_div]; linarith [hx.1, hy.1]
  · simp only [ivAdd, Int.cast_add, add_div]; linarith [hx.2, hy.2]

private lemma InIv_sub {x y : ℝ} {a b : Iv} (hx : InIv x a) (hy : InIv y b) :
    InIv (x - y) (ivSub a b) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  refine ⟨?_, ?_⟩
  · simp only [ivSub, Int.cast_sub, sub_div]; linarith [hx.1, hy.2]
  · simp only [ivSub, Int.cast_sub, sub_div]; linarith [hx.2, hy.1]

private lemma InIv_neg {x : ℝ} {a : Iv} (hx : InIv x a) :
    InIv (-x) (ivNeg a) := by
  rcases a with ⟨a1, a2⟩
  refine ⟨?_, ?_⟩
  · simp only [ivNeg, Int.cast_neg, neg_div]; linarith [hx.2]
  · simp only [ivNeg, Int.cast_neg, neg_div]; linarith [hx.1]

private lemma InIv_scale (c : ℤ) {x : ℝ} {a : Iv} (hx : InIv x a) :
    InIv ((c : ℝ) * x) (ivScale c a) := by
  rcases a with ⟨a1, a2⟩
  unfold ivScale
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx.1 hcR
    · simp only [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx.2 hcR
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c < 0 := lt_of_not_ge hc
      exact_mod_cast le_of_lt this
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_mul, mul_div_assoc]; nlinarith [hx.2]
    · simp only [Int.cast_mul, mul_div_assoc]; nlinarith [hx.1]

private lemma InIv_divNat {x : ℝ} {a : Iv} {d : ℕ} (hd : 0 < d) (hx : InIv x a) :
    InIv (x / (d : ℝ)) (ivDivNat a d) := by
  rcases a with ⟨a1, a2⟩
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨?_, ?_⟩
  · have h1 := fdiv_div_le a1 hdZ
    have h2 : (a1 : ℝ) / ((d : ℝ) * (SC : ℝ)) = ((a1 : ℝ) / (SC : ℝ)) / (d : ℝ) := by
      rw [div_div, mul_comm]
    simp only [ivDivNat, Int.cast_natCast] at h1 ⊢
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right hx.1 hdR.le)
  · have h1 := le_cdiv_div a2 hdZ
    have h2 : (a2 : ℝ) / ((d : ℝ) * (SC : ℝ)) = ((a2 : ℝ) / (SC : ℝ)) / (d : ℝ) := by
      rw [div_div, mul_comm]
    simp only [ivDivNat, Int.cast_natCast] at h1 ⊢
    rw [h2] at h1
    exact (div_le_div_of_nonneg_right hx.2 hdR.le).trans h1

private lemma fdiv_prod_le {x y : ℝ} {p q : ℤ}
    (hle : ((p : ℝ) / SC) * ((q : ℝ) / SC) ≤ x * y) :
    ((fdiv (p * q) SC : ℤ) : ℝ) / (SC : ℝ) ≤ x * y := by
  have h1 := fdiv_div_le (p * q) SC_pos_int
  have h2 : ((p * q : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) = ((p : ℝ) / SC) * ((q : ℝ) / SC) := by
    push_cast; ring
  linarith

private lemma le_cdiv_prod {x y : ℝ} {p q : ℤ}
    (hle : x * y ≤ ((p : ℝ) / SC) * ((q : ℝ) / SC)) :
    x * y ≤ ((cdiv (p * q) SC : ℤ) : ℝ) / (SC : ℝ) := by
  have h1 := le_cdiv_div (p * q) SC_pos_int
  have h2 : ((p * q : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) = ((p : ℝ) / SC) * ((q : ℝ) / SC) := by
    push_cast; ring
  linarith

private lemma InIv_mul_straddle {x y : ℝ} {a1 a2 b1 b2 : ℤ}
    (hx1 : (a1 : ℝ) / SC ≤ x) (hx2 : x ≤ (a2 : ℝ) / SC)
    (hy1 : (b1 : ℝ) / SC ≤ y) (hy2 : y ≤ (b2 : ℝ) / SC)
    (ha1 : a1 ≤ 0) (ha2 : 0 ≤ a2) (hb1 : b1 ≤ 0) (hb2 : 0 ≤ b2) :
    InIv (x * y) (fdiv (min2 (a1 * b2) (a2 * b1)) SC, cdiv (max2 (a1 * b1) (a2 * b2)) SC) := by
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have ha1R : (a1 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha1) hS.le
  have ha2R : (0 : ℝ) ≤ (a2 : ℝ) / SC := div_nonneg (by exact_mod_cast ha2) hS.le
  have hb1R : (b1 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb1) hS.le
  have hb2R : (0 : ℝ) ≤ (b2 : ℝ) / SC := div_nonneg (by exact_mod_cast hb2) hS.le
  have hS2 : (0 : ℝ) < (SC : ℝ) * (SC : ℝ) := mul_pos hS hS
  refine ⟨?_, ?_⟩
  · have h1 := fdiv_div_le (min2 (a1 * b2) (a2 * b1)) SC_pos_int
    have hmin1 : ((min2 (a1 * b2) (a2 * b1) : ℤ) : ℝ) ≤ ((a1 * b2 : ℤ) : ℝ) := by
      unfold min2; split_ifs with h <;> exact_mod_cast (by omega : _ ≤ _)
    have hmin2 : ((min2 (a1 * b2) (a2 * b1) : ℤ) : ℝ) ≤ ((a2 * b1 : ℤ) : ℝ) := by
      unfold min2; split_ifs with h <;> exact_mod_cast (by omega : _ ≤ _)
    have hle1 : ((min2 (a1 * b2) (a2 * b1) : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) ≤
        ((a1 : ℝ) / SC) * ((b2 : ℝ) / SC) := by
      have := div_le_div_of_nonneg_right hmin1 hS2.le
      push_cast at this; linarith [show ((a1 : ℝ) / SC) * ((b2 : ℝ) / SC) = (a1 : ℝ) * b2 / (SC * SC) by ring]
    have hle2 : ((min2 (a1 * b2) (a2 * b1) : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) ≤
        ((a2 : ℝ) / SC) * ((b1 : ℝ) / SC) := by
      have := div_le_div_of_nonneg_right hmin2 hS2.le
      push_cast at this; linarith [show ((a2 : ℝ) / SC) * ((b1 : ℝ) / SC) = (a2 : ℝ) * b1 / (SC * SC) by ring]
    rcases le_total 0 x with hxn | hxn <;> rcases le_total 0 y with hyn | hyn
    · have h0 : ((a1 : ℝ) / SC) * ((b2 : ℝ) / SC) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha1R hb2R
      have hxy : 0 ≤ x * y := mul_nonneg hxn hyn
      linarith
    · have hxy : ((a2 : ℝ) / SC) * ((b1 : ℝ) / SC) ≤ x * y := by nlinarith
      linarith
    · have hxy : ((a1 : ℝ) / SC) * ((b2 : ℝ) / SC) ≤ x * y := by nlinarith
      linarith
    · have h0 : ((a1 : ℝ) / SC) * ((b2 : ℝ) / SC) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha1R hb2R
      have hxy : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos hxn hyn
      linarith
  · have h1 := le_cdiv_div (max2 (a1 * b1) (a2 * b2)) SC_pos_int
    have hmax1 : ((a1 * b1 : ℤ) : ℝ) ≤ ((max2 (a1 * b1) (a2 * b2) : ℤ) : ℝ) := by
      unfold max2; split_ifs with h <;> exact_mod_cast (by omega : _ ≤ _)
    have hmax2 : ((a2 * b2 : ℤ) : ℝ) ≤ ((max2 (a1 * b1) (a2 * b2) : ℤ) : ℝ) := by
      unfold max2; split_ifs with h <;> exact_mod_cast (by omega : _ ≤ _)
    have hge1 : ((a1 : ℝ) / SC) * ((b1 : ℝ) / SC) ≤
        ((max2 (a1 * b1) (a2 * b2) : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) := by
      have := div_le_div_of_nonneg_right hmax1 hS2.le
      push_cast at this; linarith [show ((a1 : ℝ) / SC) * ((b1 : ℝ) / SC) = (a1 : ℝ) * b1 / (SC * SC) by ring]
    have hge2 : ((a2 : ℝ) / SC) * ((b2 : ℝ) / SC) ≤
        ((max2 (a1 * b1) (a2 * b2) : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) := by
      have := div_le_div_of_nonneg_right hmax2 hS2.le
      push_cast at this; linarith [show ((a2 : ℝ) / SC) * ((b2 : ℝ) / SC) = (a2 : ℝ) * b2 / (SC * SC) by ring]
    rcases le_total 0 x with hxn | hxn <;> rcases le_total 0 y with hyn | hyn
    · have hxy : x * y ≤ ((a2 : ℝ) / SC) * ((b2 : ℝ) / SC) := by nlinarith
      linarith
    · have h0 : 0 ≤ ((a2 : ℝ) / SC) * ((b2 : ℝ) / SC) := mul_nonneg ha2R hb2R
      have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxn hyn
      linarith
    · have h0 : 0 ≤ ((a2 : ℝ) / SC) * ((b2 : ℝ) / SC) := mul_nonneg ha2R hb2R
      have hxy : x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxn hyn
      linarith
    · have hxy : x * y ≤ ((a1 : ℝ) / SC) * ((b1 : ℝ) / SC) := by nlinarith
      linarith

private lemma InIv_mul {x y : ℝ} {a b : Iv} (hx : InIv x a) (hy : InIv y b) :
    InIv (x * y) (ivMul a b) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  dsimp only [InIv] at hx1 hx2 hy1 hy2
  unfold ivMul
  dsimp only
  split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' hb1'' hb2''
  · have ha1R : (0 : ℝ) ≤ (a1 : ℝ) / SC := div_nonneg (by exact_mod_cast ha1) hS.le
    have hb1R : (0 : ℝ) ≤ (b1 : ℝ) / SC := div_nonneg (by exact_mod_cast hb1) hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · have ha1R : (0 : ℝ) ≤ (a1 : ℝ) / SC := div_nonneg (by exact_mod_cast ha1) hS.le
    have hb2R : (b2 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb2) hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · have ha1R : (0 : ℝ) ≤ (a1 : ℝ) / SC := div_nonneg (by exact_mod_cast ha1) hS.le
    have hb1R : (b1 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : b1 ≤ 0)) hS.le
    have hb2R : (0 : ℝ) ≤ (b2 : ℝ) / SC := div_nonneg (by exact_mod_cast (by omega : 0 ≤ b2)) hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · have ha2R : (a2 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha2) hS.le
    have hb1R : (0 : ℝ) ≤ (b1 : ℝ) / SC := div_nonneg (by exact_mod_cast hb1') hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · have ha2R : (a2 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha2) hS.le
    have hb2R : (b2 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb2') hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · have ha2R : (a2 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha2) hS.le
    have hb1R : (b1 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : b1 ≤ 0)) hS.le
    have hb2R : (0 : ℝ) ≤ (b2 : ℝ) / SC := div_nonneg (by exact_mod_cast (by omega : 0 ≤ b2)) hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · have ha1R : (a1 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : a1 ≤ 0)) hS.le
    have ha2R : (0 : ℝ) ≤ (a2 : ℝ) / SC := div_nonneg (by exact_mod_cast (by omega : 0 ≤ a2)) hS.le
    have hb1R : (0 : ℝ) ≤ (b1 : ℝ) / SC := div_nonneg (by exact_mod_cast hb1'') hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · have ha1R : (a1 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : a1 ≤ 0)) hS.le
    have ha2R : (0 : ℝ) ≤ (a2 : ℝ) / SC := div_nonneg (by exact_mod_cast (by omega : 0 ≤ a2)) hS.le
    have hb2R : (b2 : ℝ) / SC ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb2'') hS.le
    exact ⟨fdiv_prod_le (by nlinarith), le_cdiv_prod (by nlinarith)⟩
  · exact InIv_mul_straddle hx1 hx2 hy1 hy2 (by omega) (by omega) (by omega) (by omega)

private lemma InIv_invPos {x : ℝ} {a : Iv} (ha : 0 < a.1) (hx : InIv x a) :
    InIv x⁻¹ (ivInvPos a) := by
  rcases a with ⟨a1, a2⟩
  dsimp only at ha
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have ha1R : (0 : ℝ) < (a1 : ℝ) := Int.cast_pos.mpr ha
  have hxpos : 0 < x := lt_of_lt_of_le (div_pos ha1R hS) hx.1
  have ha2R : (0 : ℝ) < (a2 : ℝ) := by
    have : (a1 : ℝ) / SC ≤ (a2 : ℝ) / SC := hx.1.trans hx.2
    have h12 : (a1 : ℝ) ≤ (a2 : ℝ) := by
      rwa [div_le_div_iff_of_pos_right hS] at this
    linarith
  have ha2 : 0 < a2 := by exact_mod_cast ha2R
  refine ⟨?_, ?_⟩
  · have h1 := fdiv_div_le (SC * SC) ha2
    have h2 : ((SC * SC : ℤ) : ℝ) / ((a2 : ℝ) * (SC : ℝ)) = ((a2 : ℝ) / (SC : ℝ))⁻¹ := by
      push_cast; field_simp [ne_of_gt hS, ne_of_gt ha2R]
    rw [h2] at h1
    exact h1.trans (inv_anti₀ hxpos hx.2)
  · have h1 := le_cdiv_div (SC * SC) ha
    have h2 : ((SC * SC : ℤ) : ℝ) / ((a1 : ℝ) * (SC : ℝ)) = ((a1 : ℝ) / (SC : ℝ))⁻¹ := by
      push_cast; field_simp [ne_of_gt hS, ne_of_gt ha1R]
    rw [h2] at h1
    exact (inv_anti₀ (div_pos ha1R hS) hx.1).trans h1

private lemma abs_le_ivAbsMax {x : ℝ} {a : Iv} (hx : InIv x a) :
    |x| ≤ (ivAbsMax a : ℝ) / (SC : ℝ) := by
  rcases a with ⟨a1, a2⟩
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have hbounds : -ivAbsMax (a1, a2) ≤ a1 ∧ a2 ≤ ivAbsMax (a1, a2) := by
    unfold ivAbsMax max2; dsimp only; split_ifs <;> omega
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have : (-(ivAbsMax (a1, a2) : ℝ)) / SC ≤ (a1 : ℝ) / SC := by
      apply div_le_div_of_nonneg_right _ hS.le
      exact_mod_cast hbounds.1
    rw [neg_div] at this; linarith [hx.1]
  · have : (a2 : ℝ) / SC ≤ (ivAbsMax (a1, a2) : ℝ) / SC := by
      apply div_le_div_of_nonneg_right _ hS.le
      exact_mod_cast hbounds.2
    linarith [hx.2]

private lemma InIv_widen {x y : ℝ} {a : Iv} (hx : InIv x a) (hxy : |y - x| ≤ 1 / (SC : ℝ)) :
    InIv y (a.1 - 1, a.2 + 1) := by
  rw [abs_le] at hxy
  refine ⟨?_, ?_⟩
  · simp only [Int.cast_sub, Int.cast_one, sub_div]; linarith [hx.1, hxy.1]
  · simp only [Int.cast_add, Int.cast_one, add_div]; linarith [hx.2, hxy.2]

private abbrev CIv := Iv × Iv

private def InCIv (z : ℂ) (c : CIv) : Prop :=
  InIv z.re c.1 ∧ InIv z.im c.2

private def civAdd (a b : CIv) : CIv := (ivAdd a.1 b.1, ivAdd a.2 b.2)
private def civSub (a b : CIv) : CIv := (ivSub a.1 b.1, ivSub a.2 b.2)
private def civNeg (a : CIv) : CIv := (ivNeg a.1, ivNeg a.2)
private def civMul (a b : CIv) : CIv :=
  (ivSub (ivMul a.1 b.1) (ivMul a.2 b.2), ivAdd (ivMul a.1 b.2) (ivMul a.2 b.1))
private def civScaleReal (r : Iv) (a : CIv) : CIv := (ivMul r a.1, ivMul r a.2)
private def civDivNat (a : CIv) (d : ℕ) : CIv := (ivDivNat a.1 d, ivDivNat a.2 d)

private def civInv (z : CIv) : Option CIv :=
  let den := ivAdd (ivMul z.1 z.1) (ivMul z.2 z.2)
  if 0 < den.1 then
    let invd := ivInvPos den
    some (ivMul z.1 invd, ivMul (ivNeg z.2) invd)
  else none

private lemma InCIv_add {z w : ℂ} {a b : CIv} (hz : InCIv z a) (hw : InCIv w b) :
    InCIv (z + w) (civAdd a b) :=
  ⟨by simpa [civAdd] using InIv_add hz.1 hw.1, by simpa [civAdd] using InIv_add hz.2 hw.2⟩

private lemma InCIv_sub {z w : ℂ} {a b : CIv} (hz : InCIv z a) (hw : InCIv w b) :
    InCIv (z - w) (civSub a b) :=
  ⟨by simpa [civSub] using InIv_sub hz.1 hw.1, by simpa [civSub] using InIv_sub hz.2 hw.2⟩

private lemma InCIv_neg {z : ℂ} {a : CIv} (hz : InCIv z a) :
    InCIv (-z) (civNeg a) :=
  ⟨by simpa [civNeg] using InIv_neg hz.1, by simpa [civNeg] using InIv_neg hz.2⟩

private lemma InCIv_mul {z w : ℂ} {a b : CIv} (hz : InCIv z a) (hw : InCIv w b) :
    InCIv (z * w) (civMul a b) :=
  ⟨by simpa [civMul, Complex.mul_re] using InIv_sub (InIv_mul hz.1 hw.1) (InIv_mul hz.2 hw.2),
   by simpa [civMul, Complex.mul_im] using InIv_add (InIv_mul hz.1 hw.2) (InIv_mul hz.2 hw.1)⟩

private lemma InCIv_scaleReal {r : ℝ} {z : ℂ} {ri : Iv} {a : CIv}
    (hr : InIv r ri) (hz : InCIv z a) :
    InCIv ((r : ℂ) * z) (civScaleReal ri a) :=
  ⟨by simpa [civScaleReal] using InIv_mul hr hz.1, by simpa [civScaleReal] using InIv_mul hr hz.2⟩

private lemma InCIv_divNat {z : ℂ} {a : CIv} {d : ℕ} (hd : 0 < d) (hz : InCIv z a) :
    InCIv (z / (d : ℂ)) (civDivNat a d) := by
  have hdR : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
  rw [hdR]
  refine ⟨?_, ?_⟩
  · simpa [civDivNat, Complex.div_ofReal_re] using InIv_divNat hd hz.1
  · simpa [civDivNat, Complex.div_ofReal_im] using InIv_divNat hd hz.2

private lemma InCIv_inv {z : ℂ} {a b : CIv} (hz : InCIv z a) (hinv : civInv a = some b) :
    InCIv z⁻¹ b := by
  unfold civInv at hinv
  dsimp only at hinv
  split_ifs at hinv with hpos
  · injection hinv with hb
    subst hb
    have hden : InIv (Complex.normSq z) (ivAdd (ivMul a.1 a.1) (ivMul a.2 a.2)) := by
      rw [Complex.normSq_apply]
      exact InIv_add (InIv_mul hz.1 hz.1) (InIv_mul hz.2 hz.2)
    have hinvd := InIv_invPos hpos hden
    refine ⟨?_, ?_⟩
    · simpa [Complex.inv_re, div_eq_mul_inv] using InIv_mul hz.1 hinvd
    · simpa [Complex.inv_im, div_eq_mul_inv] using InIv_mul (InIv_neg hz.2) hinvd

/- Subsection 4B: Certified Bounds for pi and log(1..10) -/

private def piIv : Iv := (3294197, 3294200)
private def halfPiIv : Iv := ivDivNat piIv 2

private lemma pi_inIv : InIv Real.pi piIv := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨?_, ?_⟩ <;> norm_num [piIv, SC] at * <;> linarith

private lemma halfPi_inIv : InIv (Real.pi / 2) halfPiIv :=
  InIv_divNat (by decide) pi_inIv

private lemma geom_sum_rem {u : ℝ} (hu : u ^ 2 ≠ 1) (K : ℕ) :
    1 / (1 - u ^ 2) = (∑ k ∈ Finset.range (K + 1), u ^ (2 * k)) +
      u ^ (2 * K + 2) / (1 - u ^ 2) := by
  have hne : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr hu.symm
  induction K with
  | zero =>
    simp only [Finset.sum_range_one, mul_zero, pow_zero, zero_add]
    field_simp [hne]; ring
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hstep : u ^ (2 * K + 2) / (1 - u ^ 2) =
        u ^ (2 * (K + 1)) + u ^ (2 * (K + 1) + 2) / (1 - u ^ 2) := by
      field_simp [hne]
      have h1 : 2 * (K + 1) = 2 * K + 2 := by omega
      rw [h1, pow_add]; ring
    linarith

private lemma log_ratio_bounds (m K : ℕ) (hm : 2 ≤ m) :
    (∑ k ∈ Finset.range (K + 1), 2 / (((2 * k + 1 : ℕ) : ℝ) * (m : ℝ) ^ (2 * k + 1))) ≤
      Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) ∧
    Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) ≤
      (∑ k ∈ Finset.range (K + 1), 2 / (((2 * k + 1 : ℕ) : ℝ) * (m : ℝ) ^ (2 * k + 1))) +
      2 / (((2 * K + 3 : ℕ) : ℝ) * (m : ℝ) ^ (2 * K + 1) * ((m : ℝ) ^ 2 - 1)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  let x : ℝ := 1 / (m : ℝ)
  have hxpos : 0 < x := by positivity
  have hxle : x ≤ 1 / 2 := by
    dsimp only [x]; rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hu_pos : ∀ u ∈ Icc (0 : ℝ) x, 0 < 1 + u ∧ 0 < 1 - u ∧ 0 < 1 - u ^ 2 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2, hxle], by nlinarith [hu.1, hu.2, hxle]⟩
  have hftc : Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) =
      ∫ u in (0 : ℝ)..x, 2 / (1 - u ^ 2) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ => Real.log (1 + t) - Real.log (1 - t)) (2 / (1 - u ^ 2)) u := by
      intro u hu
      rw [uIcc_of_le hxpos.le] at hu
      have ⟨hp1, hp2, hp3⟩ := hu_pos u hu
      have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u :=
        ((hasDerivAt_id u).const_add (1 : ℝ)).log hp1.ne'
      have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - u)) u :=
        ((hasDerivAt_id u).const_sub (1 : ℝ)).log hp2.ne'
      have h3 := h1.sub h2
      refine h3.congr_deriv ?_
      field_simp [hp1.ne', hp2.ne', hp3.ne']; ring
    have hc : ContinuousOn (fun u : ℝ => 2 / (1 - u ^ 2)) (uIcc 0 x) := by
      rw [uIcc_of_le hxpos.le]
      intro u hu
      exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2))
        (hu_pos u hu).2.2.ne').continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have h0 : Real.log (1 + 0) - Real.log (1 - 0) = 0 := by simp
    have hx_eq : Real.log (1 + x) - Real.log (1 - x) =
        Real.log (((m : ℝ) + 1) / ((m : ℝ) - 1)) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      congr 1; dsimp only [x]; field_simp [hmpos.ne', (by linarith : (m : ℝ) - 1 ≠ 0)]
    linarith
  have hsum_int : (∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.range (K + 1), 2 * u ^ (2 * k)) =
      ∑ k ∈ Finset.range (K + 1), 2 / (((2 * k + 1 : ℕ) : ℝ) * (m : ℝ) ^ (2 * k + 1)) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
      dsimp only [x]; rw [one_div_pow]; push_cast; field_simp [hmpos.ne']
    · intro k _
      exact (continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 x
  have hrem_int : ContinuousOn (fun u : ℝ => 2 * (u ^ (2 * K + 2) / (1 - u ^ 2))) (uIcc 0 x) := by
    rw [uIcc_of_le hxpos.le]
    intro u hu
    exact (continuousAt_const.mul ((continuousAt_id.pow _).div
      (continuousAt_const.sub (continuousAt_id.pow 2)) (hu_pos u hu).2.2.ne')).continuousWithinAt
  have hsplit : (∫ u in (0 : ℝ)..x, 2 / (1 - u ^ 2)) =
      (∫ u in (0 : ℝ)..x, ∑ k ∈ Finset.range (K + 1), 2 * u ^ (2 * k)) +
      (∫ u in (0 : ℝ)..x, 2 * (u ^ (2 * K + 2) / (1 - u ^ 2))) := by
    have hc_sum : Continuous (fun u : ℝ => ∑ k ∈ Finset.range (K + 1), 2 * u ^ (2 * k)) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow _)
    rw [← intervalIntegral.integral_add (hc_sum.intervalIntegrable 0 x) hrem_int.intervalIntegrable]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hxpos.le] at hu
    have hne : u ^ 2 ≠ 1 := by linarith [(hu_pos u hu).2.2]
    have hg := geom_sum_rem hne K
    calc 2 / (1 - u ^ 2) = 2 * (1 / (1 - u ^ 2)) := by ring
      _ = 2 * ((∑ k ∈ Finset.range (K + 1), u ^ (2 * k)) + u ^ (2 * K + 2) / (1 - u ^ 2)) := by
          rw [hg]
      _ = 2 * (∑ k ∈ Finset.range (K + 1), u ^ (2 * k)) + 2 * (u ^ (2 * K + 2) / (1 - u ^ 2)) := by
          ring
      _ = (∑ k ∈ Finset.range (K + 1), 2 * u ^ (2 * k)) + 2 * (u ^ (2 * K + 2) / (1 - u ^ 2)) := by
          rw [Finset.mul_sum]
  have hrem_lo : 0 ≤ ∫ u in (0 : ℝ)..x, 2 * (u ^ (2 * K + 2) / (1 - u ^ 2)) := by
    refine intervalIntegral.integral_nonneg hxpos.le fun u hu => ?_
    have hp := (hu_pos u hu).2.2
    exact mul_nonneg (by norm_num) (div_nonneg (pow_nonneg hu.1 _) hp.le)
  have hrem_hi : (∫ u in (0 : ℝ)..x, 2 * (u ^ (2 * K + 2) / (1 - u ^ 2))) ≤
      2 / (((2 * K + 3 : ℕ) : ℝ) * (m : ℝ) ^ (2 * K + 1) * ((m : ℝ) ^ 2 - 1)) := by
    have hmono : (∫ u in (0 : ℝ)..x, 2 * (u ^ (2 * K + 2) / (1 - u ^ 2))) ≤
        ∫ u in (0 : ℝ)..x, (2 / (1 - x ^ 2)) * u ^ (2 * K + 2) := by
      refine intervalIntegral.integral_mono_on hxpos.le hrem_int.intervalIntegrable
        ((continuous_const.mul (continuous_pow _)).intervalIntegrable 0 x) fun u hu => ?_
      have hp := (hu_pos u hu).2.2
      have hden : 1 - x ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hdiv : u ^ (2 * K + 2) / (1 - u ^ 2) ≤ u ^ (2 * K + 2) / (1 - x ^ 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hu.1 _) h1mx2 hden
      calc 2 * (u ^ (2 * K + 2) / (1 - u ^ 2))
          ≤ 2 * (u ^ (2 * K + 2) / (1 - x ^ 2)) := by linarith
        _ = (2 / (1 - x ^ 2)) * u ^ (2 * K + 2) := by ring
    have heval : (∫ u in (0 : ℝ)..x, (2 / (1 - x ^ 2)) * u ^ (2 * K + 2)) =
        2 / (((2 * K + 3 : ℕ) : ℝ) * (m : ℝ) ^ (2 * K + 1) * ((m : ℝ) ^ 2 - 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hpow : x ^ (2 * K + 2 + 1) = x ^ (2 * K + 1) * x ^ 2 := by rw [← pow_add]
      have h23 : (2 * K + 2 + 1 : ℕ) = 2 * K + 3 := by omega
      rw [hpow]
      dsimp only [x]
      have hm2 : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have h1mx2' : 1 - (1 / (m : ℝ)) ^ 2 = ((m : ℝ) ^ 2 - 1) / (m : ℝ) ^ 2 := by
        field_simp [hmpos.ne']
      rw [h1mx2', one_div_pow, one_div_pow]
      push_cast; field_simp [hmpos.ne', hm2]; ring
    linarith
  rw [hftc, hsplit, hsum_int]
  exact ⟨by linarith, by linarith⟩

private def ivR3 : Iv := (726817, 726818)
private def ivR5 : Iv := (425160, 425161)
private def ivR9 : Iv := (233982, 233983)
private def ivR13 : Iv := (161638, 161639)

private lemma log_2_inIv : InIv (Real.log 2) ivR3 := by
  have h := log_ratio_bounds 3 7 (by omega)
  have h2 : (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [h2] at h
  norm_num [Finset.sum_range_succ, ivR3, SC, InIv] at h ⊢
  exact ⟨by linarith, by linarith⟩

private lemma log_3_div_2_inIv : InIv (Real.log (3 / 2)) ivR5 := by
  have h := log_ratio_bounds 5 5 (by omega)
  have h32 : (((5 : ℕ) : ℝ) + 1) / (((5 : ℕ) : ℝ) - 1) = 3 / 2 := by norm_num
  rw [h32] at h
  norm_num [Finset.sum_range_succ, ivR5, SC, InIv] at h ⊢
  exact ⟨by linarith, by linarith⟩

private lemma log_5_div_4_inIv : InIv (Real.log (5 / 4)) ivR9 := by
  have h := log_ratio_bounds 9 4 (by omega)
  have h54 : (((9 : ℕ) : ℝ) + 1) / (((9 : ℕ) : ℝ) - 1) = 5 / 4 := by norm_num
  rw [h54] at h
  norm_num [Finset.sum_range_succ, ivR9, SC, InIv] at h ⊢
  exact ⟨by linarith, by linarith⟩

private lemma log_7_div_6_inIv : InIv (Real.log (7 / 6)) ivR13 := by
  have h := log_ratio_bounds 13 3 (by omega)
  have h76 : (((13 : ℕ) : ℝ) + 1) / (((13 : ℕ) : ℝ) - 1) = 7 / 6 := by norm_num
  rw [h76] at h
  norm_num [Finset.sum_range_succ, ivR13, SC, InIv] at h ⊢
  exact ⟨by linarith, by linarith⟩

private def ln2Iv : Iv := ivR3
private def ln3Iv : Iv := ivAdd ln2Iv ivR5
private def ln5Iv : Iv := ivAdd (ivScale 2 ln2Iv) ivR9
private def ln7Iv : Iv := ivAdd (ivAdd ln2Iv ln3Iv) ivR13

private def lnTable (n : ℕ) : Iv :=
  match n with
  | 1 => (0, 0)
  | 2 => ln2Iv
  | 3 => ln3Iv
  | 4 => ivScale 2 ln2Iv
  | 5 => ln5Iv
  | 6 => ivAdd ln2Iv ln3Iv
  | 7 => ln7Iv
  | 8 => ivScale 3 ln2Iv
  | 9 => ivScale 2 ln3Iv
  | 10 => ivAdd ln2Iv ln5Iv
  | _ => (0, 0)

private lemma log_3_inIv : InIv (Real.log 3) ln3Iv := by
  have heq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [heq]; exact InIv_add log_2_inIv log_3_div_2_inIv

private lemma log_5_inIv : InIv (Real.log 5) ln5Iv := by
  have heq : Real.log 5 = (2 : ℤ) * Real.log 2 + Real.log (5 / 4) := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : (4 : ℝ) = 2 * 2 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num)]; ring
    push_cast; rw [h4, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [heq]; exact InIv_add (InIv_scale 2 log_2_inIv) log_5_div_4_inIv

private lemma log_7_inIv : InIv (Real.log 7) ln7Iv := by
  have heq : Real.log 7 = (Real.log 2 + Real.log 3) + Real.log (7 / 6) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq]; exact InIv_add (InIv_add log_2_inIv log_3_inIv) log_7_div_6_inIv

private lemma lnTable_inIv {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 10) :
    InIv (Real.log (n : ℝ)) (lnTable n) := by
  interval_cases n
  · simp [lnTable, InIv_zero]
  · exact log_2_inIv
  · exact log_3_inIv
  · have h : Real.log (4 : ℝ) = ((2 : ℤ) : ℝ) * Real.log 2 := by
      have : (4 : ℝ) = 2 * 2 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num)]; push_cast; ring
    simpa [lnTable, ln2Iv, h] using InIv_scale 2 log_2_inIv
  · exact log_5_inIv
  · have h : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
      have : (6 : ℝ) = 2 * 3 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num)]
    simpa [lnTable, ln2Iv, h] using InIv_add log_2_inIv log_3_inIv
  · exact log_7_inIv
  · have h : Real.log (8 : ℝ) = ((3 : ℤ) : ℝ) * Real.log 2 := by
      have : (8 : ℝ) = 2 * (2 * 2) := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      push_cast; ring
    simpa [lnTable, ln2Iv, h] using InIv_scale 3 log_2_inIv
  · have h : Real.log (9 : ℝ) = ((2 : ℤ) : ℝ) * Real.log 3 := by
      have : (9 : ℝ) = 3 * 3 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num)]; push_cast; ring
    simpa [lnTable, h] using InIv_scale 2 log_3_inIv
  · have h : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      have : (10 : ℝ) = 2 * 5 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num)]
    simpa [lnTable, ln2Iv, h] using InIv_add log_2_inIv log_5_inIv

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have hln3 : (1 : ℝ) ≤ Real.log 3 := by
    have h := log_3_inIv.1
    norm_num [ln3Iv, ivAdd, ln2Iv, ivR3, ivR5, SC] at h
    linarith
  calc Real.exp 1 ≤ Real.exp (Real.log 3) := Real.exp_le_exp.mpr hln3
    _ = 3 := Real.exp_log (by norm_num)

/- Subsection 4C: Certified exp, cos, sin, and Complex Powers n^w -/

private noncomputable def expTail (n : ℕ) (r : ℝ) : ℝ :=
  Real.exp r - ∑ j ∈ Finset.range n, r ^ j / (j.factorial : ℝ)

private lemma expTail_zero_at_zero (n : ℕ) : expTail (n + 1) 0 = 0 := by
  unfold expTail
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expTail (n : ℕ) (r : ℝ) :
    HasDerivAt (expTail (n + 1)) (expTail n r) r := by
  unfold expTail
  have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range n, r ^ j / (j.factorial : ℝ)) r := by
    have hfun : (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ)) =
        (fun x : ℝ => (∑ j ∈ Finset.range n, x ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1) := by
      ext x; rw [Finset.sum_range_succ']; simp
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range n, x ^ (j + 1) / ((j + 1).factorial : ℝ))
        (∑ j ∈ Finset.range n, r ^ j / (j.factorial : ℝ)) r := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hd := (hasDerivAt_pow (j + 1) r).div_const ((j + 1).factorial : ℝ)
      refine hd.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hj]; simp
    simpa using h1.add_const (1 : ℝ)
  exact (Real.hasDerivAt_exp r).sub hsum

private lemma abs_expTail_le (n : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    |expTail n r| ≤ Real.exp 1 * |r| ^ n / (n.factorial : ℝ) := by
  induction n generalizing r with
  | zero =>
    simp only [expTail, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, abs_of_pos (Real.exp_pos r)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self r) hr)
  | succ n ih =>
    have hcont : Continuous (expTail n) := by
      unfold expTail
      exact Real.continuous_exp.sub (continuous_finsetSum _ fun j _ =>
        (continuous_pow j).div_const _)
    have hftc : expTail (n + 1) r = ∫ u in (0 : ℝ)..r, expTail n u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hasDerivAt_expTail n u) (hcont.intervalIntegrable (μ := volume) 0 r)
      rw [expTail_zero_at_zero, sub_zero] at h
      exact h.symm
    rw [hftc]
    rcases le_total 0 r with hr0 | hr0
    · have hmono := intervalIntegral.norm_integral_le_of_norm_le
        (f := expTail n) (g := fun u : ℝ => Real.exp 1 * u ^ n / (n.factorial : ℝ)) hr0
        (Filter.Eventually.of_forall fun u hu => by
          rw [Real.norm_eq_abs]
          have hu1 : |u| ≤ 1 := by
            rw [abs_of_nonneg hu.1.le]; exact hu.2.trans (by rwa [abs_of_nonneg hr0] at hr)
          simpa [abs_of_nonneg hu.1.le] using ih hu1)
        (((continuous_const.mul (continuous_pow n)).div_const _).intervalIntegrable (μ := volume) 0 r)
      rw [Real.norm_eq_abs] at hmono
      have heval : (∫ u in (0 : ℝ)..r, Real.exp 1 * u ^ n / (n.factorial : ℝ)) =
          Real.exp 1 * r ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        simp_rw [mul_div_assoc]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul]
        push_cast; field_simp
      rw [heval] at hmono
      rwa [abs_of_nonneg hr0]
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hmono := intervalIntegral.norm_integral_le_of_norm_le
        (f := expTail n) (g := fun u : ℝ => Real.exp 1 * (-u) ^ n / (n.factorial : ℝ)) hr0
        (Filter.Eventually.of_forall fun u hu => by
          rw [Real.norm_eq_abs]
          have hu_le0 : u ≤ 0 := hu.2
          have hu1 : |u| ≤ 1 := by
            rw [abs_of_nonpos hu_le0]
            have : -r ≤ 1 := by rwa [abs_of_nonpos hr0] at hr
            linarith [hu.1]
          simpa [abs_of_nonpos hu_le0] using ih hu1)
        (((continuous_const.mul ((continuous_neg).pow n)).div_const _).intervalIntegrable (μ := volume) r 0)
      rw [Real.norm_eq_abs] at hmono
      have heval : (∫ u in r..(0 : ℝ), Real.exp 1 * (-u) ^ n / (n.factorial : ℝ)) =
          Real.exp 1 * (-r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hderiv : ∀ u ∈ uIcc r (0 : ℝ),
            HasDerivAt (fun t : ℝ => -(Real.exp 1 * (-t) ^ (n + 1) / ((n + 1).factorial : ℝ)))
              (Real.exp 1 * (-u) ^ n / (n.factorial : ℝ)) u := fun u _ => by
          have hd := ((hasDerivAt_pow (n + 1) (-u)).comp u (hasDerivAt_neg u)).const_mul (Real.exp 1)
          have hd2 := (hd.div_const ((n + 1).factorial : ℝ)).neg
          refine hd2.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hn]; simp
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((continuous_const.mul ((continuous_neg).pow n)).div_const _).intervalIntegrable (μ := volume) r 0)
        simpa [zero_pow (Nat.succ_ne_zero _)] using h
      rw [heval] at hmono
      rwa [abs_of_nonpos hr0]

private lemma abs_le_one_of_InIv {r : ℝ} {ri : Iv} (hr : InIv r ri)
    (hlo : -SC ≤ ri.1) (hhi : ri.2 ≤ SC) : |r| ≤ 1 := by
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have h1 : -(SC : ℝ) ≤ (ri.1 : ℝ) := by exact_mod_cast hlo
  have h2 : (ri.2 : ℝ) ≤ (SC : ℝ) := by exact_mod_cast hhi
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have : (-1 : ℝ) ≤ (ri.1 : ℝ) / SC := by
      rw [← div_self hS.ne', ← neg_div]
      exact div_le_div_of_nonneg_right h1 hS.le
    exact this.trans hr.1
  · have : (ri.2 : ℝ) / SC ≤ 1 := by
      rw [← div_self hS.ne']
      exact div_le_div_of_nonneg_right h2 hS.le
    exact hr.2.trans this

private def ivExpSmall (r : Iv) : Iv :=
  let t : Iv := (SC, SC)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 9)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 8)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 7)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 6)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 5)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 4)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 3)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 2)
  let t := ivAdd (SC, SC) (ivDivNat (ivMul r t) 1)
  (t.1 - 1, t.2 + 1)

private lemma InIv_expSmall {r : ℝ} {ri : Iv} (hr : InIv r ri)
    (hlo : -SC ≤ ri.1) (hhi : ri.2 ≤ SC) :
    InIv (Real.exp r) (ivExpSmall ri) := by
  have habs := abs_le_one_of_InIv hr hlo hhi
  let p9 : ℝ := 1
  let p8 : ℝ := 1 + r * p9 / (9 : ℕ)
  let p7 : ℝ := 1 + r * p8 / (8 : ℕ)
  let p6 : ℝ := 1 + r * p7 / (7 : ℕ)
  let p5 : ℝ := 1 + r * p6 / (6 : ℕ)
  let p4 : ℝ := 1 + r * p5 / (5 : ℕ)
  let p3 : ℝ := 1 + r * p4 / (4 : ℕ)
  let p2 : ℝ := 1 + r * p3 / (3 : ℕ)
  let p1 : ℝ := 1 + r * p2 / (2 : ℕ)
  let p0 : ℝ := 1 + r * p1 / (1 : ℕ)
  have hp9 : InIv p9 (SC, SC) := InIv_one
  have hp8 := InIv_add InIv_one (InIv_divNat (d := 9) (by omega) (InIv_mul hr hp9))
  have hp7 := InIv_add InIv_one (InIv_divNat (d := 8) (by omega) (InIv_mul hr hp8))
  have hp6 := InIv_add InIv_one (InIv_divNat (d := 7) (by omega) (InIv_mul hr hp7))
  have hp5 := InIv_add InIv_one (InIv_divNat (d := 6) (by omega) (InIv_mul hr hp6))
  have hp4 := InIv_add InIv_one (InIv_divNat (d := 5) (by omega) (InIv_mul hr hp5))
  have hp3 := InIv_add InIv_one (InIv_divNat (d := 4) (by omega) (InIv_mul hr hp4))
  have hp2 := InIv_add InIv_one (InIv_divNat (d := 3) (by omega) (InIv_mul hr hp3))
  have hp1 := InIv_add InIv_one (InIv_divNat (d := 2) (by omega) (InIv_mul hr hp2))
  have hp0 := InIv_add InIv_one (InIv_divNat (d := 1) (by omega) (InIv_mul hr hp1))
  have hpoly : p0 = ∑ j ∈ Finset.range 10, r ^ j / (j.factorial : ℝ) := by
    dsimp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
    norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  have herr : |Real.exp r - p0| ≤ 1 / (SC : ℝ) := by
    rw [hpoly]
    have ht := abs_expTail_le 10 habs
    unfold expTail at ht
    have hpow : |r| ^ 10 ≤ 1 := by
      calc |r| ^ 10 ≤ 1 ^ 10 := pow_le_pow_left₀ (abs_nonneg r) habs 10
        _ = 1 := one_pow 10
    have he3 := exp_one_le_three
    have hnum : Real.exp 1 * |r| ^ 10 / ((10 : ℕ).factorial : ℝ) ≤ 1 / (SC : ℝ) := by
      have hfac : ((10 : ℕ).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
      rw [hfac]
      have h1 : Real.exp 1 * |r| ^ 10 ≤ 3 := by nlinarith [Real.exp_pos 1]
      norm_num [SC]; linarith
    exact ht.trans hnum
  exact InIv_widen hp0 herr

private def ivExp (x : Iv) : Option Iv :=
  let mid := (x.1 + x.2) / 2
  let k := (mid + 363408) / 726817
  let r := ivSub x (ivScale k ln2Iv)
  if -SC ≤ r.1 ∧ r.2 ≤ SC then
    let er := ivExpSmall r
    if 0 ≤ k then some (ivScale ((2 ^ k.toNat : ℕ) : ℤ) er)
    else some (ivDivNat er (2 ^ (-k).toNat))
  else none

private lemma InIv_exp {x : ℝ} {xi out : Iv} (hx : InIv x xi) (he : ivExp xi = some out) :
    InIv (Real.exp x) out := by
  unfold ivExp at he
  dsimp only at he
  set mid := (xi.1 + xi.2) / 2
  set k := (mid + 363408) / 726817
  set r := ivSub xi (ivScale k ln2Iv)
  split_ifs at he with hr hk
  · injection he with hout
    subst hout
    have hr_in : InIv (x - (k : ℝ) * Real.log 2) r :=
      InIv_sub hx (InIv_scale k log_2_inIv)
    have her := InIv_expSmall hr_in hr.1 hr.2
    have hsplit : Real.exp x = (((2 ^ k.toNat : ℕ) : ℤ) : ℝ) * Real.exp (x - (k : ℝ) * Real.log 2) := by
      have hk_eq : (k : ℝ) = ((k.toNat : ℕ) : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hk).symm
      rw [hk_eq]
      have h2k : ((2 ^ k.toNat : ℕ) : ℝ) = Real.exp ((k.toNat : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        ring_nf
      rw [Int.cast_natCast, h2k, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    exact InIv_scale ((2 ^ k.toNat : ℕ) : ℤ) her
  · injection he with hout
    subst hout
    have hr_in : InIv (x - (k : ℝ) * Real.log 2) r :=
      InIv_sub hx (InIv_scale k log_2_inIv)
    have her := InIv_expSmall hr_in hr.1 hr.2
    have hkneg : 0 ≤ -k := by omega
    have hsplit : Real.exp x = Real.exp (x - (k : ℝ) * Real.log 2) / ((2 ^ (-k).toNat : ℕ) : ℝ) := by
      have hk_eq : -(k : ℝ) = (((-k).toNat : ℕ) : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hkneg).symm
      have h2k : ((2 ^ (-k).toNat : ℕ) : ℝ) = Real.exp (((-k).toNat : ℝ) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        ring_nf
      rw [h2k, ← Real.exp_sub, ← hk_eq]; congr 1; ring
    rw [hsplit]
    exact InIv_divNat (Nat.two_pow_pos _) her

private noncomputable def trigDeriv (k : ℕ) (r : ℝ) : ℝ :=
  match k % 4 with
  | 0 => Real.sin r
  | 1 => Real.cos r
  | 2 => -Real.sin r
  | _ => -Real.cos r

private lemma abs_trigDeriv_le_one (k : ℕ) (r : ℝ) : |trigDeriv k r| ≤ 1 := by
  unfold trigDeriv
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simp only [h]; exact Real.abs_sin_le_one r
  · simp only [h]; exact Real.abs_cos_le_one r
  · simp only [h, abs_neg]; exact Real.abs_sin_le_one r
  · simp only [h, abs_neg]; exact Real.abs_cos_le_one r

private lemma hasDerivAt_trigDeriv (k : ℕ) (r : ℝ) :
    HasDerivAt (trigDeriv k) (trigDeriv (k + 1) r) r := by
  have hm1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  unfold trigDeriv
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · simp only [hm1, h]; exact Real.hasDerivAt_sin r
  · simp only [hm1, h]; exact Real.hasDerivAt_cos r
  · simp only [hm1, h]; exact (Real.hasDerivAt_sin r).neg
  · simp only [hm1, h]
    exact ((Real.hasDerivAt_cos r).neg).congr_deriv (neg_neg _)

private noncomputable def trigTail (n k : ℕ) (r : ℝ) : ℝ :=
  trigDeriv k r - ∑ j ∈ Finset.range n, trigDeriv (k + j) 0 * r ^ j / (j.factorial : ℝ)

private lemma trigTail_zero_at_zero (n k : ℕ) : trigTail (n + 1) k 0 = 0 := by
  unfold trigTail
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_trigTail (n k : ℕ) (r : ℝ) :
    HasDerivAt (trigTail (n + 1) k) (trigTail n (k + 1) r) r := by
  unfold trigTail
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), trigDeriv (k + j) 0 * x ^ j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range n, trigDeriv (k + 1 + j) 0 * r ^ j / (j.factorial : ℝ)) r := by
    have hfun : (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), trigDeriv (k + j) 0 * x ^ j / (j.factorial : ℝ)) =
        (fun x : ℝ => (∑ j ∈ Finset.range n, trigDeriv (k + (j + 1)) 0 * x ^ (j + 1) / ((j + 1).factorial : ℝ)) +
          trigDeriv k 0) := by
      ext x; rw [Finset.sum_range_succ']; simp
    rw [hfun]
    have h1 : HasDerivAt
        (fun x : ℝ => ∑ j ∈ Finset.range n, trigDeriv (k + (j + 1)) 0 * x ^ (j + 1) / ((j + 1).factorial : ℝ))
        (∑ j ∈ Finset.range n, trigDeriv (k + 1 + j) 0 * r ^ j / (j.factorial : ℝ)) r := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hd := ((hasDerivAt_pow (j + 1) r).const_mul (trigDeriv (k + (j + 1)) 0)).div_const
        ((j + 1).factorial : ℝ)
      refine hd.congr_deriv ?_
      rw [show k + (j + 1) = k + 1 + j by omega, Nat.factorial_succ, Nat.cast_mul]
      have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hj]; simp
    simpa using h1.add_const (trigDeriv k 0)
  exact (hasDerivAt_trigDeriv k r).sub hsum

private lemma abs_trigTail_le (n k : ℕ) (r : ℝ) :
    |trigTail n k r| ≤ |r| ^ n / (n.factorial : ℝ) := by
  induction n generalizing k r with
  | zero =>
    simp only [trigTail, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact abs_trigDeriv_le_one k r
  | succ n ih =>
    have hcont : Continuous (trigTail n (k + 1)) := by
      unfold trigTail
      have htd : Continuous (trigDeriv (k + 1)) := by
        unfold trigDeriv
        rcases (by omega : (k + 1) % 4 = 0 ∨ (k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2 ∨ (k + 1) % 4 = 3)
          with h | h | h | h
        · simp only [h]; exact Real.continuous_sin
        · simp only [h]; exact Real.continuous_cos
        · simp only [h]; exact Real.continuous_sin.neg
        · simp only [h]; exact Real.continuous_cos.neg
      exact htd.sub (continuous_finsetSum _ fun j _ =>
        (continuous_const.mul (continuous_pow j)).div_const _)
    have hftc : trigTail (n + 1) k r = ∫ u in (0 : ℝ)..r, trigTail n (k + 1) u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hasDerivAt_trigTail n k u) (hcont.intervalIntegrable (μ := volume) 0 r)
      rw [trigTail_zero_at_zero, sub_zero] at h
      exact h.symm
    rw [hftc]
    rcases le_total 0 r with hr0 | hr0
    · have hmono := intervalIntegral.norm_integral_le_of_norm_le
        (f := trigTail n (k + 1)) (g := fun u : ℝ => u ^ n / (n.factorial : ℝ)) hr0
        (Filter.Eventually.of_forall fun u hu => by
          rw [Real.norm_eq_abs]
          simpa [abs_of_nonneg hu.1.le] using ih (k + 1) u)
        (((continuous_pow n).div_const _).intervalIntegrable (μ := volume) 0 r)
      rw [Real.norm_eq_abs] at hmono
      have heval : (∫ u in (0 : ℝ)..r, u ^ n / (n.factorial : ℝ)) =
          r ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [intervalIntegral.integral_div, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul]
        push_cast; field_simp
      rw [heval] at hmono
      rwa [abs_of_nonneg hr0]
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hmono := intervalIntegral.norm_integral_le_of_norm_le
        (f := trigTail n (k + 1)) (g := fun u : ℝ => (-u) ^ n / (n.factorial : ℝ)) hr0
        (Filter.Eventually.of_forall fun u hu => by
          rw [Real.norm_eq_abs]
          simpa [abs_of_nonpos hu.2] using ih (k + 1) u)
        ((((continuous_neg).pow n).div_const _).intervalIntegrable (μ := volume) r 0)
      rw [Real.norm_eq_abs] at hmono
      have heval : (∫ u in r..(0 : ℝ), (-u) ^ n / (n.factorial : ℝ)) =
          (-r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hderiv : ∀ u ∈ uIcc r (0 : ℝ),
            HasDerivAt (fun t : ℝ => -((-t) ^ (n + 1) / ((n + 1).factorial : ℝ)))
              ((-u) ^ n / (n.factorial : ℝ)) u := fun u _ => by
          have hd := ((hasDerivAt_pow (n + 1) (-u)).comp u (hasDerivAt_neg u)).div_const
            ((n + 1).factorial : ℝ)
          refine hd.neg.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp [hn]; simp
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((((continuous_neg).pow n).div_const _).intervalIntegrable (μ := volume) r 0)
        simpa [zero_pow (Nat.succ_ne_zero _)] using h
      rw [heval] at hmono
      rwa [abs_of_nonpos hr0]

private def ivCosSmall (r : Iv) : Iv :=
  let r2 := ivMul r r
  let t := ivSub (SC, SC) (ivDivNat r2 56)
  let t := ivSub (SC, SC) (ivDivNat (ivMul r2 t) 30)
  let t := ivSub (SC, SC) (ivDivNat (ivMul r2 t) 12)
  let t := ivSub (SC, SC) (ivDivNat (ivMul r2 t) 2)
  (t.1 - 1, t.2 + 1)

private def ivSinSmall (r : Iv) : Iv :=
  let r2 := ivMul r r
  let t := ivSub (SC, SC) (ivDivNat r2 72)
  let t := ivSub (SC, SC) (ivDivNat (ivMul r2 t) 42)
  let t := ivSub (SC, SC) (ivDivNat (ivMul r2 t) 20)
  let t := ivSub (SC, SC) (ivDivNat (ivMul r2 t) 6)
  let s := ivMul r t
  (s.1 - 1, s.2 + 1)

private lemma InIv_cosSmall {r : ℝ} {ri : Iv} (hr : InIv r ri)
    (hlo : -SC ≤ ri.1) (hhi : ri.2 ≤ SC) :
    InIv (Real.cos r) (ivCosSmall ri) := by
  have habs := abs_le_one_of_InIv hr hlo hhi
  let r2 : ℝ := r * r
  let t1 : ℝ := 1 - r2 / (56 : ℕ)
  let t2 : ℝ := 1 - r2 * t1 / (30 : ℕ)
  let t3 : ℝ := 1 - r2 * t2 / (12 : ℕ)
  let t4 : ℝ := 1 - r2 * t3 / (2 : ℕ)
  have hr2 := InIv_mul hr hr
  have ht1 := InIv_sub InIv_one (InIv_divNat (d := 56) (by omega) hr2)
  have ht2 := InIv_sub InIv_one (InIv_divNat (d := 30) (by omega) (InIv_mul hr2 ht1))
  have ht3 := InIv_sub InIv_one (InIv_divNat (d := 12) (by omega) (InIv_mul hr2 ht2))
  have ht4 := InIv_sub InIv_one (InIv_divNat (d := 2) (by omega) (InIv_mul hr2 ht3))
  have hpoly : t4 = ∑ j ∈ Finset.range 10, trigDeriv (1 + j) 0 * r ^ j / (j.factorial : ℝ) := by
    dsimp only [t4, t3, t2, t1, r2]
    norm_num [Finset.sum_range_succ, trigDeriv, Nat.factorial, Real.sin_zero, Real.cos_zero]
    ring
  have herr : |Real.cos r - t4| ≤ 1 / (SC : ℝ) := by
    rw [hpoly]
    have ht := abs_trigTail_le 10 1 r
    have hcos : trigDeriv 1 r = Real.cos r := by simp [trigDeriv]
    unfold trigTail at ht; rw [hcos] at ht
    have hpow : |r| ^ 10 ≤ 1 := by
      calc |r| ^ 10 ≤ 1 ^ 10 := pow_le_pow_left₀ (abs_nonneg r) habs 10
        _ = 1 := one_pow 10
    have hfac : ((10 : ℕ).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [hfac] at ht
    have hnum : (1 : ℝ) / 3628800 ≤ 1 / (SC : ℝ) := by norm_num [SC]
    linarith [div_le_div_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 3628800)]
  exact InIv_widen ht4 herr

private lemma InIv_sinSmall {r : ℝ} {ri : Iv} (hr : InIv r ri)
    (hlo : -SC ≤ ri.1) (hhi : ri.2 ≤ SC) :
    InIv (Real.sin r) (ivSinSmall ri) := by
  have habs := abs_le_one_of_InIv hr hlo hhi
  let r2 : ℝ := r * r
  let t1 : ℝ := 1 - r2 / (72 : ℕ)
  let t2 : ℝ := 1 - r2 * t1 / (42 : ℕ)
  let t3 : ℝ := 1 - r2 * t2 / (20 : ℕ)
  let t4 : ℝ := 1 - r2 * t3 / (6 : ℕ)
  let s : ℝ := r * t4
  have hr2 := InIv_mul hr hr
  have ht1 := InIv_sub InIv_one (InIv_divNat (d := 72) (by omega) hr2)
  have ht2 := InIv_sub InIv_one (InIv_divNat (d := 42) (by omega) (InIv_mul hr2 ht1))
  have ht3 := InIv_sub InIv_one (InIv_divNat (d := 20) (by omega) (InIv_mul hr2 ht2))
  have ht4 := InIv_sub InIv_one (InIv_divNat (d := 6) (by omega) (InIv_mul hr2 ht3))
  have hs := InIv_mul hr ht4
  have hpoly : s = ∑ j ∈ Finset.range 11, trigDeriv (0 + j) 0 * r ^ j / (j.factorial : ℝ) := by
    dsimp only [s, t4, t3, t2, t1, r2]
    norm_num [Finset.sum_range_succ, trigDeriv, Nat.factorial, Real.sin_zero, Real.cos_zero]
    ring
  have herr : |Real.sin r - s| ≤ 1 / (SC : ℝ) := by
    rw [hpoly]
    have ht := abs_trigTail_le 11 0 r
    have hsin : trigDeriv 0 r = Real.sin r := by simp [trigDeriv]
    unfold trigTail at ht; rw [hsin] at ht
    have hpow : |r| ^ 11 ≤ 1 := by
      calc |r| ^ 11 ≤ 1 ^ 11 := pow_le_pow_left₀ (abs_nonneg r) habs 11
        _ = 1 := one_pow 11
    have hfac : ((11 : ℕ).factorial : ℝ) = 39916800 := by norm_num [Nat.factorial]
    rw [hfac] at ht
    have hnum : (1 : ℝ) / 39916800 ≤ 1 / (SC : ℝ) := by norm_num [SC]
    linarith [div_le_div_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 39916800)]
  exact InIv_widen hs herr

private def ivCosSin (y : Iv) : Option (Iv × Iv) :=
  let mid := (y.1 + y.2) / 2
  let q := (mid + 823549) / 1647099
  let r := ivSub y (ivScale q halfPiIv)
  if -SC ≤ r.1 ∧ r.2 ≤ SC then
    let c := ivCosSmall r
    let s := ivSinSmall r
    match q % 4 with
    | 0 => some (c, s)
    | 1 => some (ivNeg s, c)
    | 2 => some (ivNeg c, ivNeg s)
    | _ => some (s, ivNeg c)
  else none

private lemma InIv_cosSin {y : ℝ} {yi : Iv} {out : Iv × Iv}
    (hy : InIv y yi) (hcs : ivCosSin yi = some out) :
    InIv (Real.cos y) out.1 ∧ InIv (Real.sin y) out.2 := by
  unfold ivCosSin at hcs
  dsimp only at hcs
  set mid := (yi.1 + yi.2) / 2
  set q := (mid + 823549) / 1647099
  set r := ivSub yi (ivScale q halfPiIv)
  split_ifs at hcs with hr
  set rv : ℝ := y - (q : ℝ) * (Real.pi / 2)
  have hrv : InIv rv r := InIv_sub hy (InIv_scale q halfPi_inIv)
  have hc := InIv_cosSmall hrv hr.1 hr.2
  have hs := InIv_sinSmall hrv hr.1 hr.2
  have hdiv : q = 4 * (q / 4) + q % 4 := by
    have := Int.ediv_mul_add_emod q 4; omega
  have hmod0 : 0 ≤ q % 4 := Int.emod_nonneg q (by omega)
  have hmod4 : q % 4 < 4 := Int.emod_lt_of_pos q (by omega)
  have hy_eq : y = rv + ((q % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp only [rv]
    have hqR : (q : ℝ) = 4 * ((q / 4 : ℤ) : ℝ) + ((q % 4 : ℤ) : ℝ) := by exact_mod_cast hdiv
    rw [hqR]; ring
  have hcos_red : Real.cos y = Real.cos (rv + ((q % 4 : ℤ) : ℝ) * (Real.pi / 2)) := by
    rw [hy_eq, Real.cos_add_int_mul_two_pi]
  have hsin_red : Real.sin y = Real.sin (rv + ((q % 4 : ℤ) : ℝ) * (Real.pi / 2)) := by
    rw [hy_eq, Real.sin_add_int_mul_two_pi]
  rcases (by omega : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3)
    with hm | hm | hm | hm
  · rw [hm] at hcs hcos_red hsin_red
    injection hcs with hout; subst hout
    simpa [hcos_red, hsin_red] using ⟨hc, hs⟩
  · rw [hm] at hcs hcos_red hsin_red
    injection hcs with hout; subst hout
    simp only [Int.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at hcos_red hsin_red
    rw [hcos_red, hsin_red]; exact ⟨InIv_neg hs, hc⟩
  · rw [hm] at hcs hcos_red hsin_red
    injection hcs with hout; subst hout
    have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    simp only [Int.cast_ofNat, h2, Real.cos_add_pi, Real.sin_add_pi] at hcos_red hsin_red
    rw [hcos_red, hsin_red]; exact ⟨InIv_neg hc, InIv_neg hs⟩
  · rw [hm] at hcs hcos_red hsin_red
    injection hcs with hout; subst hout
    have h3 : rv + (3 : ℝ) * (Real.pi / 2) = (rv + Real.pi) + Real.pi / 2 := by ring
    simp only [Int.cast_ofNat, h3, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_add_pi, Real.sin_add_pi, neg_neg] at hcos_red hsin_red
    rw [hcos_red, hsin_red]; exact ⟨hs, InIv_neg hc⟩

private def civCpowNat (n : ℕ) (w : CIv) : Option CIv :=
  let ln := lnTable n
  match ivExp (ivMul w.1 ln), ivCosSin (ivMul w.2 ln) with
  | some er, some (c, s) => some (ivMul er c, ivMul er s)
  | _, _ => none

private lemma InCIv_cpowNat {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 10) {w : ℂ} {wi out : CIv}
    (hw : InCIv w wi) (hc : civCpowNat n wi = some out) :
    InCIv ((n : ℂ) ^ w) out := by
  unfold civCpowNat at hc
  dsimp only at hc
  cases he : ivExp (ivMul wi.1 (lnTable n)) with
  | none => simp [he] at hc
  | some er =>
    cases hcs : ivCosSin (ivMul wi.2 (lnTable n)) with
    | none => simp [he, hcs] at hc
    | some cs =>
      simp [he, hcs] at hc
      subst hc
      have hln := lnTable_inIv hn1 hn2
      have her := InIv_exp (InIv_mul hw.1 hln) he
      have hcs' := InIv_cosSin (InIv_mul hw.2 hln) hcs
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcpow : (n : ℂ) ^ w = Complex.exp (w * (Real.log (n : ℝ) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
          ← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le, mul_comm]
      have hre : ((n : ℂ) ^ w).re = Real.exp (w.re * Real.log n) * Real.cos (w.im * Real.log n) := by
        rw [hcpow, Complex.exp_re]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, zero_add]
      have him : ((n : ℂ) ^ w).im = Real.exp (w.re * Real.log n) * Real.sin (w.im * Real.log n) := by
        rw [hcpow, Complex.exp_im]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, zero_add]
      exact ⟨by rw [hre]; exact InIv_mul her hcs'.1, by rw [him]; exact InIv_mul her hcs'.2⟩

/- Subsection 4D: Certified EM3 Evaluation, Second-Derivative & Remainder Bounds, and BoxTree -/

private def civEMSumLoop (n : ℕ) (negSc : CIv) : Option (CIv × CIv) :=
  match n with
  | 0 => some (((0, 0), (0, 0)), ((0, 0), (0, 0)))
  | k + 1 =>
    match civEMSumLoop k negSc, civCpowNat (k + 1) negSc with
    | some (zAcc, dAcc), some pw =>
      some (civAdd zAcc pw, civSub dAcc (civScaleReal (lnTable (k + 1)) pw))
    | _, _ => none

private lemma InCIv_emSumLoop {N : ℕ} (hN : N ≤ 10) {s : ℂ} {negSc : CIv} {zAcc dAcc : CIv}
    (hs : InCIv (-s) negSc) (hloop : civEMSumLoop N negSc = some (zAcc, dAcc)) :
    InCIv (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) zAcc ∧
    InCIv (∑ n ∈ Finset.Icc 1 N, -(Real.log n : ℂ) * (n : ℂ) ^ (-s)) dAcc := by
  induction N generalizing zAcc dAcc with
  | zero =>
    simp [civEMSumLoop] at hloop
    obtain ⟨rfl, rfl⟩ := hloop
    simp [InCIv, InIv_zero]
  | succ k ih =>
    unfold civEMSumLoop at hloop
    cases hl : civEMSumLoop k negSc with
    | none => simp [hl] at hloop
    | some acc =>
      cases hp : civCpowNat (k + 1) negSc with
      | none => simp [hl, hp] at hloop
      | some pw =>
        simp [hl, hp] at hloop
        obtain ⟨rfl, rfl⟩ := hloop
        have ⟨hz, hd⟩ := ih (by omega) hl
        have hpw := InCIv_cpowNat (by omega) (by omega) hs hp
        have hln := lnTable_inIv (n := k + 1) (by omega) (by omega)
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        refine ⟨?_, ?_⟩
        · rw [add_comm]; exact InCIv_add hz hpw
        · have hsub : -(Real.log (k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) +
              ∑ n ∈ Finset.Icc 1 k, -(Real.log n : ℂ) * (n : ℂ) ^ (-s) =
              (∑ n ∈ Finset.Icc 1 k, -(Real.log n : ℂ) * (n : ℂ) ^ (-s)) -
              (Real.log (k + 1 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by ring
          rw [hsub]
          exact InCIv_sub hd (InCIv_scaleReal (by simpa using hln) hpw)

private def civEM3AndDeriv (N : ℕ) (sc : CIv) : Option (CIv × CIv) :=
  let negSc := civNeg sc
  let oneC : CIv := ((SC, SC), (0, 0))
  match civEMSumLoop N negSc, civInv (civSub sc oneC),
      civCpowNat N (civSub oneC sc), civCpowNat N negSc,
      civCpowNat N (civSub negSc oneC) with
  | some (zAcc, dAcc), some invSm1, some p1, some p0, some pm1 =>
    let invSm12 := civMul invSm1 invSm1
    let lnN := lnTable N
    let zVal := civAdd (civSub (civAdd zAcc (civMul p1 invSm1)) (civDivNat p0 2))
      (civDivNat (civMul sc pm1) 12)
    let dT1 := civMul p1 (civAdd (civScaleReal lnN invSm1) invSm12)
    let dT2 := civScaleReal (ivDivNat lnN 2) p0
    let dT3 := civDivNat (civMul (civSub oneC (civScaleReal lnN sc)) pm1) 12
    let dVal := civAdd (civAdd (civSub dAcc dT1) dT2) dT3
    some (zVal, dVal)
  | _, _, _, _, _ => none

private lemma InCIv_em3AndDeriv {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 10) {s : ℂ} (hs1 : s ≠ 1)
    {sc zVal dVal : CIv} (hs : InCIv s sc) (he : civEM3AndDeriv N sc = some (zVal, dVal)) :
    InCIv (emMain N s) zVal ∧ InCIv (emMainDeriv N s) dVal := by
  unfold civEM3AndDeriv at he
  dsimp only at he
  have h1c : InCIv (1 : ℂ) ((SC, SC), (0, 0)) := ⟨by simpa using InIv_one, by simpa using InIv_zero⟩
  cases hloop : civEMSumLoop N (civNeg sc) with
  | none => simp [hloop] at he
  | some acc =>
    cases hinv : civInv (civSub sc ((SC, SC), (0, 0))) with
    | none => simp [hloop, hinv] at he
    | some invSm1 =>
      cases hp1 : civCpowNat N (civSub ((SC, SC), (0, 0)) sc) with
      | none => simp [hloop, hinv, hp1] at he
      | some p1 =>
        cases hp0 : civCpowNat N (civNeg sc) with
        | none => simp [hloop, hinv, hp1, hp0] at he
        | some p0 =>
          cases hpm1 : civCpowNat N (civSub (civNeg sc) ((SC, SC), (0, 0))) with
          | none => simp [hloop, hinv, hp1, hp0, hpm1] at he
          | some pm1 =>
            simp [hloop, hinv, hp1, hp0, hpm1] at he
            obtain ⟨rfl, rfl⟩ := he
            have ⟨hzAcc, hdAcc⟩ := InCIv_emSumLoop hN2 (InCIv_neg hs) hloop
            have hinvSm1 := InCIv_inv (InCIv_sub hs h1c) hinv
            have hinvSm12 := InCIv_mul hinvSm1 hinvSm1
            have hP1 := InCIv_cpowNat hN1 hN2 (InCIv_sub h1c hs) hp1
            have hP0 := InCIv_cpowNat hN1 hN2 (InCIv_neg hs) hp0
            have hPm1 := InCIv_cpowNat hN1 hN2 (InCIv_sub (InCIv_neg hs) h1c) hpm1
            have hlnN := lnTable_inIv hN1 hN2
            have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
            refine ⟨?_, ?_⟩
            · have hz_eq : emMain N s =
                  ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) * (s - 1)⁻¹ -
                    (N : ℂ) ^ (-s) / (2 : ℕ)) + (s * (N : ℂ) ^ (-s - 1)) / (12 : ℕ) := by
                dsimp only [emMain]; push_cast; ring
              rw [hz_eq]
              exact InCIv_add (InCIv_sub (InCIv_add hzAcc (InCIv_mul hP1 hinvSm1))
                (InCIv_divNat (d := 2) (by omega) hP0))
                (InCIv_divNat (d := 12) (by omega) (InCIv_mul hs hPm1))
            · have hd_eq : emMainDeriv N s =
                  ((∑ n ∈ Finset.Icc 1 N, -(Real.log n : ℂ) * (n : ℂ) ^ (-s)) -
                    (N : ℂ) ^ (1 - s) * ((Real.log N : ℂ) * (s - 1)⁻¹ + (s - 1)⁻¹ * (s - 1)⁻¹)) +
                    (((Real.log N / (2 : ℕ) : ℝ) : ℂ) * (N : ℂ) ^ (-s)) +
                    ((1 - (Real.log N : ℂ) * s) * (N : ℂ) ^ (-s - 1)) / (12 : ℕ) := by
                dsimp only [emMainDeriv]; push_cast; field_simp [hs1']; ring
              rw [hd_eq]
              exact InCIv_add
                (InCIv_add
                  (InCIv_sub hdAcc (InCIv_mul hP1 (InCIv_add (InCIv_scaleReal hlnN hinvSm1) hinvSm12)))
                  (InCIv_scaleReal (InIv_divNat (d := 2) (by omega) hlnN) hP0))
                (InCIv_divNat (d := 12) (by omega)
                  (InCIv_mul (InCIv_sub h1c (InCIv_scaleReal hlnN hs)) hPm1))

private def m2SumLoop (n : ℕ) (negS0 : Iv) : Option ℤ :=
  match n with
  | 0 => some 0
  | 1 => some 0
  | k + 1 =>
    let ln := lnTable (k + 1)
    match m2SumLoop k negS0, ivExp (ivMul negS0 ln) with
    | some acc, some pw => some (acc + (ivMul (ivMul ln ln) pw).2)
    | _, _ => none

private lemma m2SumLoop_sound {N : ℕ} (hN : N ≤ 10) {s0 : ℤ} {hi : ℤ}
    (hloop : m2SumLoop N (-s0, -s0) = some hi) :
    (∑ n ∈ Finset.Icc 2 N, (Real.log n) ^ 2 * (n : ℝ) ^ (-((s0 : ℝ) / (SC : ℝ)))) ≤
      (hi : ℝ) / (SC : ℝ) := by
  induction N generalizing hi with
  | zero =>
    simp [m2SumLoop] at hloop; subst hloop; simp
  | succ k ih =>
    cases k with
    | zero =>
      simp [m2SumLoop] at hloop; subst hloop; simp
    | succ m =>
      unfold m2SumLoop at hloop
      dsimp only at hloop
      cases hl : m2SumLoop (m + 1) (-s0, -s0) with
      | none => simp [hl] at hloop
      | some acc =>
        cases he : ivExp (ivMul (-s0, -s0) (lnTable (m + 2))) with
        | none => simp [hl, he] at hloop
        | some pw =>
          simp [hl, he] at hloop
          subst hloop
          have hih := ih (by omega) hl
          have hln := lnTable_inIv (n := m + 2) (by omega) (by omega)
          have hns : InIv (-((s0 : ℝ) / (SC : ℝ))) (-s0, -s0) := by
            simpa [neg_div] using InIv_pt (-s0)
          have hpw := InIv_exp (InIv_mul hns hln) he
          have hrpow : ((m + 2 : ℕ) : ℝ) ^ (-((s0 : ℝ) / (SC : ℝ))) =
              Real.exp (-((s0 : ℝ) / (SC : ℝ)) * Real.log ((m + 2 : ℕ) : ℝ)) := by
            rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)), mul_comm]
          have hterm := (InIv_mul (InIv_mul hln hln) hpw).2
          rw [← sq, ← hrpow] at hterm
          have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          simp only [Int.cast_add, add_div]
          linarith

private def m2BoundHi (N : ℕ) (s0 t0 t1 : ℤ) : Option ℤ :=
  let negS0 : Iv := (-s0, -s0)
  let lnN := lnTable N
  let lnN2 := ivMul lnN lnN
  match m2SumLoop N negS0,
      ivExp (ivMul (SC - s0, SC - s0) lnN),
      ivExp (ivMul negS0 lnN),
      ivExp (ivMul (-s0 - SC, -s0 - SC) lnN) with
  | some sumHi, some p1, some p0, some pm1 =>
    let invT0 := ivInvPos (t0, t0)
    let invT02 := ivMul invT0 invT0
    let invT03 := ivMul invT02 invT0
    let t2Inner := ivAdd (ivAdd (ivMul lnN2 invT0) (ivScale 2 (ivMul lnN invT02)))
      (ivScale 2 invT03)
    let term2Hi := (ivMul p1 t2Inner).2
    let term3Hi := (ivMul (ivDivNat lnN2 2) p0).2
    let t4Num := ivAdd (ivScale 2 lnN) (ivMul (t1 + SC, t1 + SC) lnN2)
    let term4Hi := (ivMul (ivDivNat t4Num 12) pm1).2
    some (sumHi + term2Hi + term3Hi + term4Hi)
  | _, _, _, _ => none

private lemma m2BoundHi_sound {N : ℕ} (hN1 : 2 ≤ N) (hN2 : N ≤ 10)
    {s0 t0 t1 hi : ℤ} (hs0 : 0 < s0) (ht0 : 0 < t0) (ht1 : 0 ≤ t1)
    (hm2 : m2BoundHi N s0 t0 t1 = some hi)
    {s : ℂ} (hre1 : (s0 : ℝ) / SC ≤ s.re) (hre2 : s.re ≤ 1)
    (him1 : (t0 : ℝ) / SC ≤ s.im) (him2 : s.im ≤ (t1 : ℝ) / SC) :
    ‖emMainDeriv2 N s‖ ≤ (hi : ℝ) / (SC : ℝ) := by
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have hσ0 : (0 : ℝ) < (s0 : ℝ) / SC := div_pos (Int.cast_pos.mpr hs0) hS
  have ht0R : (0 : ℝ) < (t0 : ℝ) / SC := div_pos (Int.cast_pos.mpr ht0) hS
  have ht1R : (0 : ℝ) ≤ (t1 : ℝ) / SC := div_nonneg (by exact_mod_cast ht1) hS.le
  have hbase := norm_emMainDeriv2_le hN1 hσ0 ht0R hre1 hre2 him1 him2
  unfold m2BoundHi at hm2
  dsimp only at hm2
  cases hsum : m2SumLoop N (-s0, -s0) with
  | none => simp [hsum] at hm2
  | some sumHi =>
    cases hp1 : ivExp (ivMul (SC - s0, SC - s0) (lnTable N)) with
    | none => simp [hsum, hp1] at hm2
    | some p1 =>
      cases hp0 : ivExp (ivMul (-s0, -s0) (lnTable N)) with
      | none => simp [hsum, hp1, hp0] at hm2
      | some p0 =>
        cases hpm1 : ivExp (ivMul (-s0 - SC, -s0 - SC) (lnTable N)) with
        | none => simp [hsum, hp1, hp0, hpm1] at hm2
        | some pm1 =>
          simp [hsum, hp1, hp0, hpm1] at hm2
          subst hm2
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlnN := lnTable_inIv (by omega) hN2
          have hlnN2 : InIv ((Real.log N) ^ 2) (ivMul (lnTable N) (lnTable N)) := by
            simpa [sq] using InIv_mul hlnN hlnN
          have h1ms : InIv (1 - (s0 : ℝ) / SC) (SC - s0, SC - s0) := by
            have : ((SC - s0 : ℤ) : ℝ) / SC = 1 - (s0 : ℝ) / SC := by
              push_cast; ring
            rw [← this]; exact InIv_pt _
          have hns : InIv (-((s0 : ℝ) / SC)) (-s0, -s0) := by
            simpa [neg_div] using InIv_pt (-s0)
          have hns1 : InIv (-((s0 : ℝ) / SC) - 1) (-s0 - SC, -s0 - SC) := by
            have : ((-s0 - SC : ℤ) : ℝ) / SC = -((s0 : ℝ) / SC) - 1 := by
              push_cast; ring
            rw [← this]; exact InIv_pt _
          have hP1 : InIv ((N : ℝ) ^ (1 - (s0 : ℝ) / SC)) p1 := by
            rw [Real.rpow_def_of_pos hNpos, mul_comm]
            exact InIv_exp (InIv_mul h1ms hlnN) hp1
          have hP0 : InIv ((N : ℝ) ^ (-((s0 : ℝ) / SC))) p0 := by
            rw [Real.rpow_def_of_pos hNpos, mul_comm]
            exact InIv_exp (InIv_mul hns hlnN) hp0
          have hPm1 : InIv ((N : ℝ) ^ (-((s0 : ℝ) / SC) - 1)) pm1 := by
            rw [Real.rpow_def_of_pos hNpos, mul_comm]
            exact InIv_exp (InIv_mul hns1 hlnN) hpm1
          have hinvT0 : InIv (((t0 : ℝ) / SC)⁻¹) (ivInvPos (t0, t0)) :=
            InIv_invPos ht0 (InIv_pt t0)
          have hinvT02 := InIv_mul hinvT0 hinvT0
          have hinvT03 := InIv_mul hinvT02 hinvT0
          have ht2_inner : InIv ((Real.log N) ^ 2 / ((t0 : ℝ) / SC) +
              2 * Real.log N / ((t0 : ℝ) / SC) ^ 2 + 2 / ((t0 : ℝ) / SC) ^ 3)
              (ivAdd (ivAdd (ivMul (ivMul (lnTable N) (lnTable N)) (ivInvPos (t0, t0)))
                (ivScale 2 (ivMul (lnTable N) (ivMul (ivInvPos (t0, t0)) (ivInvPos (t0, t0))))))
                (ivScale 2 (ivMul (ivMul (ivInvPos (t0, t0)) (ivInvPos (t0, t0))) (ivInvPos (t0, t0))))) := by
            have heq : (Real.log N) ^ 2 / ((t0 : ℝ) / SC) +
                2 * Real.log N / ((t0 : ℝ) / SC) ^ 2 + 2 / ((t0 : ℝ) / SC) ^ 3 =
                (Real.log N) ^ 2 * ((t0 : ℝ) / SC)⁻¹ +
                ((2 : ℤ) : ℝ) * (Real.log N * (((t0 : ℝ) / SC)⁻¹ * ((t0 : ℝ) / SC)⁻¹)) +
                ((2 : ℤ) : ℝ) * ((((t0 : ℝ) / SC)⁻¹ * ((t0 : ℝ) / SC)⁻¹) * ((t0 : ℝ) / SC)⁻¹) := by
              push_cast; field_simp [ht0R.ne']
            rw [heq]
            exact InIv_add (InIv_add (InIv_mul hlnN2 hinvT0) (InIv_scale 2 (InIv_mul hlnN hinvT02)))
              (InIv_scale 2 hinvT03)
          have hsum_le := m2SumLoop_sound hN2 hsum
          have ht2_le := (InIv_mul hP1 ht2_inner).2
          have ht3_le : (Real.log N) ^ 2 / 2 * (N : ℝ) ^ (-((s0 : ℝ) / SC)) ≤
              ((ivMul (ivDivNat (ivMul (lnTable N) (lnTable N)) 2) p0).2 : ℝ) / SC := by
            simpa using (InIv_mul (InIv_divNat (d := 2) (by omega) hlnN2) hP0).2
          have hsqrt : Real.sqrt (1 + ((t1 : ℝ) / SC) ^ 2) ≤ (t1 : ℝ) / SC + 1 := by
            rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
          have ht4_mono : ((2 * Real.log N + Real.sqrt (1 + ((t1 : ℝ) / SC) ^ 2) * (Real.log N) ^ 2) / 12) *
              (N : ℝ) ^ (-((s0 : ℝ) / SC) - 1) ≤
              ((((2 : ℤ) : ℝ) * Real.log N + ((t1 : ℝ) / SC + 1) * (Real.log N) ^ 2) / (12 : ℕ)) *
              (N : ℝ) ^ (-((s0 : ℝ) / SC) - 1) := by
            push_cast
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            nlinarith [sq_nonneg (Real.log N)]
          have ht1p1 : InIv ((t1 : ℝ) / SC + 1) (t1 + SC, t1 + SC) := by
            have : ((t1 + SC : ℤ) : ℝ) / SC = (t1 : ℝ) / SC + 1 := by
              push_cast; ring
            rw [← this]; exact InIv_pt _
          have ht4_le := ht4_mono.trans
            (InIv_mul (InIv_divNat (d := 12) (by omega)
              (InIv_add (InIv_scale 2 hlnN) (InIv_mul ht1p1 hlnN2))) hPm1).2
          simp only [Int.cast_add, add_div]
          linarith

private def remBoundHi (N : ℕ) (t1 : ℤ) : Option ℤ :=
  let b0 := ivMul (t1 + SC, t1 + SC) (t1 + 2 * SC, t1 + 2 * SC)
  let b1 := ivMul b0 (t1 + 3 * SC, t1 + 3 * SC)
  let b2 := ivDivNat b1 300
  match ivExp (ivDivNat (ivScale (-5) (lnTable N)) 2) with
  | some nPow => some (ivMul b2 nPow).2
  | none => none

private lemma remBoundHi_sound {N : ℕ} (hN1 : 2 ≤ N) (hN2 : N ≤ 10) {t1 hi : ℤ}
    (hrem : remBoundHi N t1 = some hi)
    {s : ℂ} (hre1 : 1 / 2 ≤ s.re) (hre2 : s.re ≤ 1) (him1 : 0 < s.im) (him2 : s.im ≤ (t1 : ℝ) / SC) :
    ‖emRem N s‖ ≤ (hi : ℝ) / (SC : ℝ) := by
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_nn : (0 : ℝ) ≤ (t1 : ℝ) / SC := by linarith
  have hbase := norm_emRem_le (by omega : 1 ≤ N) hre1
  unfold remBoundHi at hrem
  dsimp only at hrem
  cases he : ivExp (ivDivNat (ivScale (-5) (lnTable N)) 2) with
  | none => simp [he] at hrem
  | some nPow =>
    simp [he] at hrem
    subst hrem
    have hns : ‖s‖ ≤ (t1 : ℝ) / SC + 1 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos (by linarith : 0 < s.re), abs_of_pos him1] at h1; linarith
    have hns1 : ‖s + 1‖ ≤ (t1 : ℝ) / SC + 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s + 1)
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at h1
      rw [abs_of_pos (by linarith : 0 < s.re + 1), abs_of_pos him1] at h1; linarith
    have hns2 : ‖s + 2‖ ≤ (t1 : ℝ) / SC + 3 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (s + 2)
      simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero] at h1
      rw [abs_of_pos (by linarith : 0 < s.re + 2), abs_of_pos him1] at h1; linarith
    have hprod_le : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ / 300 * (N : ℝ) ^ (-(5 / 2 : ℝ)) ≤
        (((t1 : ℝ) / SC + 1) * ((t1 : ℝ) / SC + 2) * ((t1 : ℝ) / SC + 3) / (300 : ℕ)) *
          (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h12 : ‖s‖ * ‖s + 1‖ ≤ ((t1 : ℝ) / SC + 1) * ((t1 : ℝ) / SC + 2) :=
        mul_le_mul hns hns1 (norm_nonneg _) (by linarith)
      exact mul_le_mul h12 hns2 (norm_nonneg _) (by positivity)
    have ht1_1 : InIv ((t1 : ℝ) / SC + 1) (t1 + SC, t1 + SC) := by
      have : ((t1 + SC : ℤ) : ℝ) / SC = (t1 : ℝ) / SC + 1 := by
        push_cast; ring
      rw [← this]; exact InIv_pt _
    have ht1_2 : InIv ((t1 : ℝ) / SC + 2) (t1 + 2 * SC, t1 + 2 * SC) := by
      have : ((t1 + 2 * SC : ℤ) : ℝ) / SC = (t1 : ℝ) / SC + 2 := by
        push_cast; ring
      rw [← this]; exact InIv_pt _
    have ht1_3 : InIv ((t1 : ℝ) / SC + 3) (t1 + 3 * SC, t1 + 3 * SC) := by
      have : ((t1 + 3 * SC : ℤ) : ℝ) / SC = (t1 : ℝ) / SC + 3 := by
        push_cast; ring
      rw [← this]; exact InIv_pt _
    have hlnN := lnTable_inIv (by omega) hN2
    have hpow : InIv ((N : ℝ) ^ (-(5 / 2 : ℝ))) nPow := by
      have heq : (N : ℝ) ^ (-(5 / 2 : ℝ)) = Real.exp (((-5 : ℤ) : ℝ) * Real.log N / (2 : ℕ)) := by
        rw [Real.rpow_def_of_pos hNpos]; push_cast; congr 1; ring
      rw [heq]
      exact InIv_exp (InIv_divNat (d := 2) (by omega) (InIv_scale (-5) hlnN)) he
    have hb2 := InIv_divNat (d := 300) (by omega) (InIv_mul (InIv_mul ht1_1 ht1_2) ht1_3)
    exact (hbase.trans hprod_le).trans (InIv_mul hb2 hpow).2

private def ivMinAbs (a : Iv) : ℤ :=
  if 0 < a.1 then a.1 else if a.2 < 0 then -a.2 else 0

private lemma ivMinAbs_nonneg (a : Iv) : 0 ≤ ivMinAbs a := by
  unfold ivMinAbs; split_ifs <;> omega

private lemma ivMinAbs_le_abs {x : ℝ} {a : Iv} (hx : InIv x a) :
    (ivMinAbs a : ℝ) / (SC : ℝ) ≤ |x| := by
  unfold ivMinAbs
  split_ifs with h1 h2
  · have hpos : 0 < (a.1 : ℝ) / SC := div_pos (Int.cast_pos.mpr h1) SC_pos_real
    rw [abs_of_pos (lt_of_lt_of_le hpos hx.1)]; exact hx.1
  · have hneg : (a.2 : ℝ) / SC < 0 := div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h2) SC_pos_real
    rw [abs_of_neg (lt_of_le_of_lt hx.2 hneg)]
    simp only [Int.cast_neg, neg_div]; linarith [hx.2]
  · simp only [Int.cast_zero, zero_div]; exact abs_nonneg x

private def checkBoxInt (s0 s1 t0 t1 : ℤ) (N : ℕ) : Bool :=
  if decide (2 ≤ N ∧ N ≤ 10 ∧ 524288 ≤ s0 ∧ s0 ≤ s1 ∧ s1 ≤ SC ∧ 2097152 ≤ t0 ∧ t0 ≤ t1 ∧ t1 ≤ 14680064) then
    let sm := (s0 + s1) / 2
    let tm := (t0 + t1) / 2
    let ds := max2 (sm - s0) (s1 - sm)
    let dt := max2 (tm - t0) (t1 - tm)
    let r := ds + dt
    match civEM3AndDeriv N ((sm, sm), (tm, tm)), m2BoundHi N s0 t0 t1, remBoundHi N t1 with
    | some (zIv, dIv), some m2Hi, some remHi =>
      let ax := ivMinAbs zIv.1
      let ay := ivMinAbs zIv.2
      let dHi := ivAbsMax dIv.1 + ivAbsMax dIv.2
      let e1 := cdiv (dHi * r) SC
      let r2Hi := cdiv (ds * ds + dt * dt) SC
      let e2 := cdiv (m2Hi * r2Hi) (2 * SC)
      let errHi := e1 + e2 + remHi
      decide (0 ≤ errHi ∧ errHi * errHi < ax * ax + ay * ay)
    | _, _, _ => false
  else false

private lemma midpoint_bounds {a b : ℤ} (hab : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  have h1 := Int.ediv_mul_add_emod (a + b) 2
  have h2 := Int.emod_nonneg (a + b) (by omega : (2 : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos (a + b) (by omega : (0 : ℤ) < 2)
  omega

private lemma norm_sub_bounds_of_box {s0 s1 t0 t1 : ℤ} {s : ℂ}
    (hre1 : (s0 : ℝ) / SC ≤ s.re) (hre2 : s.re ≤ (s1 : ℝ) / SC)
    (him1 : (t0 : ℝ) / SC ≤ s.im) (him2 : s.im ≤ (t1 : ℝ) / SC) :
    let sm := (s0 + s1) / 2
    let tm := (t0 + t1) / 2
    let ds := max2 (sm - s0) (s1 - sm)
    let dt := max2 (tm - t0) (t1 - tm)
    let sc : ℂ := ⟨(sm : ℝ) / SC, (tm : ℝ) / SC⟩
    ‖s - sc‖ ≤ ((ds + dt : ℤ) : ℝ) / SC ∧
    ‖s - sc‖ ^ 2 ≤ ((cdiv (ds * ds + dt * dt) SC : ℤ) : ℝ) / SC := by
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  set sm := (s0 + s1) / 2
  set tm := (t0 + t1) / 2
  set ds := max2 (sm - s0) (s1 - sm)
  set dt := max2 (tm - t0) (t1 - tm)
  set sc : ℂ := ⟨(sm : ℝ) / SC, (tm : ℝ) / SC⟩
  have hds_ge : sm - s0 ≤ ds ∧ s1 - sm ≤ ds := by unfold ds max2; split_ifs <;> omega
  have hdt_ge : tm - t0 ≤ dt ∧ t1 - tm ≤ dt := by unfold dt max2; split_ifs <;> omega
  have hds_abs : |s.re - sc.re| ≤ (ds : ℝ) / SC := by
    dsimp only [sc]
    rw [abs_le]
    have h1R : ((sm : ℝ) - (s0 : ℝ)) / SC ≤ (ds : ℝ) / SC :=
      div_le_div_of_nonneg_right (by exact_mod_cast hds_ge.1) hS.le
    have h2R : ((s1 : ℝ) - (sm : ℝ)) / SC ≤ (ds : ℝ) / SC :=
      div_le_div_of_nonneg_right (by exact_mod_cast hds_ge.2) hS.le
    rw [sub_div] at h1R h2R
    exact ⟨by linarith, by linarith⟩
  have hdt_abs : |s.im - sc.im| ≤ (dt : ℝ) / SC := by
    dsimp only [sc]
    rw [abs_le]
    have h1R : ((tm : ℝ) - (t0 : ℝ)) / SC ≤ (dt : ℝ) / SC :=
      div_le_div_of_nonneg_right (by exact_mod_cast hdt_ge.1) hS.le
    have h2R : ((t1 : ℝ) - (tm : ℝ)) / SC ≤ (dt : ℝ) / SC :=
      div_le_div_of_nonneg_right (by exact_mod_cast hdt_ge.2) hS.le
    rw [sub_div] at h1R h2R
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · have h1 := Complex.norm_le_abs_re_add_abs_im (s - sc)
    simp only [Complex.sub_re, Complex.sub_im] at h1
    change ‖s - sc‖ ≤ ((ds + dt : ℤ) : ℝ) / SC
    simp only [Int.cast_add, add_div]; linarith
  · change ‖s - sc‖ ^ 2 ≤ ((cdiv (ds * ds + dt * dt) SC : ℤ) : ℝ) / SC
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have hsq1 : (s.re - sc.re) * (s.re - sc.re) ≤ ((ds : ℝ) / SC) ^ 2 := by
      rw [← sq, ← sq_abs (s.re - sc.re)]
      exact pow_le_pow_left₀ (abs_nonneg _) hds_abs 2
    have hsq2 : (s.im - sc.im) * (s.im - sc.im) ≤ ((dt : ℝ) / SC) ^ 2 := by
      rw [← sq, ← sq_abs (s.im - sc.im)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdt_abs 2
    have hc := le_cdiv_div (ds * ds + dt * dt) SC_pos_int
    have heq : ((ds * ds + dt * dt : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) =
        ((ds : ℝ) / SC) ^ 2 + ((dt : ℝ) / SC) ^ 2 := by push_cast; ring
    rw [heq] at hc
    linarith

private lemma norm_gt_of_minAbs_gap {z : ℂ} {c : CIv} {errHi : ℤ}
    (hz : InCIv z c) (herr_nn : 0 ≤ errHi)
    (hgap : errHi * errHi < ivMinAbs c.1 * ivMinAbs c.1 + ivMinAbs c.2 * ivMinAbs c.2) :
    (errHi : ℝ) / SC < ‖z‖ := by
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  have hax := ivMinAbs_le_abs hz.1
  have hay := ivMinAbs_le_abs hz.2
  have hax_nn : (0 : ℝ) ≤ (ivMinAbs c.1 : ℝ) / SC :=
    div_nonneg (by exact_mod_cast ivMinAbs_nonneg c.1) hS.le
  have hay_nn : (0 : ℝ) ≤ (ivMinAbs c.2 : ℝ) / SC :=
    div_nonneg (by exact_mod_cast ivMinAbs_nonneg c.2) hS.le
  have herr_nnR : (0 : ℝ) ≤ (errHi : ℝ) / SC :=
    div_nonneg (by exact_mod_cast herr_nn) hS.le
  have hsq1 : ((ivMinAbs c.1 : ℝ) / SC) ^ 2 ≤ z.re * z.re := by
    rw [← sq, ← sq_abs z.re]; exact pow_le_pow_left₀ hax_nn hax 2
  have hsq2 : ((ivMinAbs c.2 : ℝ) / SC) ^ 2 ≤ z.im * z.im := by
    rw [← sq, ← sq_abs z.im]; exact pow_le_pow_left₀ hay_nn hay 2
  have hgapR : ((errHi * errHi : ℤ) : ℝ) <
      ((ivMinAbs c.1 * ivMinAbs c.1 + ivMinAbs c.2 * ivMinAbs c.2 : ℤ) : ℝ) := by
    exact_mod_cast hgap
  have hS2 : (0 : ℝ) < (SC : ℝ) ^ 2 := sq_pos_of_pos hS
  have hdiv_gap : ((errHi : ℝ) / SC) ^ 2 <
      ((ivMinAbs c.1 : ℝ) / SC) ^ 2 + ((ivMinAbs c.2 : ℝ) / SC) ^ 2 := by
    have h1 := div_lt_div_of_pos_right hgapR hS2
    have hL : ((errHi * errHi : ℤ) : ℝ) / (SC : ℝ) ^ 2 = ((errHi : ℝ) / SC) ^ 2 := by push_cast; ring
    have hR : ((ivMinAbs c.1 * ivMinAbs c.1 + ivMinAbs c.2 * ivMinAbs c.2 : ℤ) : ℝ) / (SC : ℝ) ^ 2 =
        ((ivMinAbs c.1 : ℝ) / SC) ^ 2 + ((ivMinAbs c.2 : ℝ) / SC) ^ 2 := by push_cast; ring
    linarith
  have hsq_gap : ((errHi : ℝ) / SC) ^ 2 < ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
  nlinarith [norm_nonneg z]

private lemma checkBoxInt_sound {s0 s1 t0 t1 : ℤ} {N : ℕ}
    (hchk : checkBoxInt s0 s1 t0 t1 N = true)
    {s : ℂ} (hre1 : (s0 : ℝ) / SC ≤ s.re) (hre2 : s.re ≤ (s1 : ℝ) / SC)
    (him1 : (t0 : ℝ) / SC ≤ s.im) (him2 : s.im ≤ (t1 : ℝ) / SC) :
    riemannZeta s ≠ 0 := by
  have hS : (0 : ℝ) < (SC : ℝ) := SC_pos_real
  unfold checkBoxInt at hchk
  dsimp only at hchk
  split_ifs at hchk with hcond
  have ⟨hN1, hN2, hs0_lo, hs01, hs1_hi, ht0_lo, ht01, ht1_hi⟩ := of_decide_eq_true hcond
  set sm := (s0 + s1) / 2
  set tm := (t0 + t1) / 2
  set ds := max2 (sm - s0) (s1 - sm)
  set dt := max2 (tm - t0) (t1 - tm)
  set r := ds + dt
  cases hce : civEM3AndDeriv N ((sm, sm), (tm, tm)) with
  | none => simp [hce] at hchk
  | some zd =>
    cases hm2 : m2BoundHi N s0 t0 t1 with
    | none => simp [hce, hm2] at hchk
    | some m2Hi =>
      cases hrm : remBoundHi N t1 with
      | none => simp [hce, hm2, hrm] at hchk
      | some remHi =>
        simp [hce, hm2, hrm] at hchk
        obtain ⟨herr_nn, hgap⟩ := hchk
        have hs0_half : (1 / 2 : ℝ) ≤ (s0 : ℝ) / SC := by
          have : (524288 : ℝ) ≤ (s0 : ℝ) := by exact_mod_cast hs0_lo
          norm_num [SC]; linarith
        have hs1_one : (s1 : ℝ) / SC ≤ 1 := by
          have : (s1 : ℝ) ≤ (SC : ℝ) := by exact_mod_cast hs1_hi
          rw [div_le_iff₀ hS]; linarith
        have ht0_two : (2 : ℝ) ≤ (t0 : ℝ) / SC := by
          have : (2097152 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast ht0_lo
          norm_num [SC]; linarith
        have hre_half : (1 / 2 : ℝ) ≤ s.re := hs0_half.trans hre1
        have hre_one : s.re ≤ 1 := hre2.trans hs1_one
        have him_pos : 0 < s.im := lt_of_lt_of_le (by linarith) him1
        have hs_ne1 : s ≠ 1 := by intro h; rw [h] at him_pos; simp at him_pos
        let sc : ℂ := ⟨(sm : ℝ) / SC, (tm : ℝ) / SC⟩
        have ⟨hsm_ge, hsm_le⟩ := midpoint_bounds hs01
        have ⟨htm_ge, htm_le⟩ := midpoint_bounds ht01
        have hsc_ne1 : sc ≠ 1 := by
          intro h
          have him : sc.im = 0 := by rw [h]; simp
          have : (2 : ℝ) ≤ (tm : ℝ) / SC := ht0_two.trans
            (div_le_div_of_nonneg_right (by exact_mod_cast htm_ge) hS.le)
          dsimp only [sc] at him; linarith
        have hsc_in : InCIv sc ((sm, sm), (tm, tm)) := ⟨InIv_pt sm, InIv_pt tm⟩
        have ⟨hz_in, hd_in⟩ := InCIv_em3AndDeriv (by omega) hN2 hsc_ne1 hsc_in hce
        have hseg : ∀ u ∈ Icc (0 : ℝ) 1,
            sc + (u : ℂ) * (s - sc) ≠ 1 ∧ ‖emMainDeriv2 N (sc + (u : ℂ) * (s - sc))‖ ≤ (m2Hi : ℝ) / SC := by
          intro u hu
          have hre_u1 : (s0 : ℝ) / SC ≤ (sc + (u : ℂ) * (s - sc)).re := by
            have hsmR : (s0 : ℝ) / SC ≤ (sm : ℝ) / SC :=
              div_le_div_of_nonneg_right (by exact_mod_cast hsm_ge) hS.le
            simp only [sc, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_re, zero_mul, sub_zero]
            nlinarith [hu.1, hu.2]
          have hre_u2 : (sc + (u : ℂ) * (s - sc)).re ≤ 1 := by
            have hsmR : (sm : ℝ) / SC ≤ 1 :=
              (div_le_div_of_nonneg_right (by exact_mod_cast hsm_le) hS.le).trans hs1_one
            simp only [sc, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_re, zero_mul, sub_zero]
            nlinarith [hu.1, hu.2]
          have him_u1 : (t0 : ℝ) / SC ≤ (sc + (u : ℂ) * (s - sc)).im := by
            have htmR : (t0 : ℝ) / SC ≤ (tm : ℝ) / SC :=
              div_le_div_of_nonneg_right (by exact_mod_cast htm_ge) hS.le
            simp only [sc, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_im, zero_mul, add_zero]
            nlinarith [hu.1, hu.2]
          have him_u2 : (sc + (u : ℂ) * (s - sc)).im ≤ (t1 : ℝ) / SC := by
            have htmR : (tm : ℝ) / SC ≤ (t1 : ℝ) / SC :=
              div_le_div_of_nonneg_right (by exact_mod_cast htm_le) hS.le
            simp only [sc, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.sub_im, zero_mul, add_zero]
            nlinarith [hu.1, hu.2]
          refine ⟨?_, m2BoundHi_sound hN1 hN2 (by omega) (by omega) (by omega) hm2 hre_u1 hre_u2 him_u1 him_u2⟩
          intro h; rw [h] at him_u1; simp at him_u1; linarith
        have htaylor := norm_emMain_taylor_sub_le (by omega : 1 ≤ N) hseg
        have hrem_le := remBoundHi_sound hN1 hN2 hrm hre_half hre_one him_pos him2
        have ⟨hdiff_norm, hdiff_sq⟩ := norm_sub_bounds_of_box hre1 hre2 him1 him2
        have hd_norm : ‖emMainDeriv N sc‖ ≤ ((ivAbsMax zd.2.1 + ivAbsMax zd.2.2 : ℤ) : ℝ) / SC := by
          have h1 := Complex.norm_le_abs_re_add_abs_im (emMainDeriv N sc)
          have ha1 := abs_le_ivAbsMax hd_in.1
          have ha2 := abs_le_ivAbsMax hd_in.2
          simp only [Int.cast_add, add_div]; linarith
        have he1_le : ‖emMainDeriv N sc‖ * ‖s - sc‖ ≤
            ((cdiv ((ivAbsMax zd.2.1 + ivAbsMax zd.2.2) * r) SC : ℤ) : ℝ) / SC := by
          have hmul : ‖emMainDeriv N sc‖ * ‖s - sc‖ ≤
              (((ivAbsMax zd.2.1 + ivAbsMax zd.2.2 : ℤ) : ℝ) / SC) * ((r : ℝ) / SC) :=
            mul_le_mul hd_norm hdiff_norm (norm_nonneg _) (le_trans (norm_nonneg _) hd_norm)
          have hc := le_cdiv_div ((ivAbsMax zd.2.1 + ivAbsMax zd.2.2) * r) SC_pos_int
          have heq : (((ivAbsMax zd.2.1 + ivAbsMax zd.2.2) * r : ℤ) : ℝ) / ((SC : ℝ) * (SC : ℝ)) =
              (((ivAbsMax zd.2.1 + ivAbsMax zd.2.2 : ℤ) : ℝ) / SC) * ((r : ℝ) / SC) := by
            push_cast; ring
          rw [heq] at hc; exact hmul.trans hc
        have hm2_nn : (0 : ℝ) ≤ (m2Hi : ℝ) / SC :=
          le_trans (norm_nonneg _) (hseg 0 ⟨le_rfl, zero_le_one⟩).2
        have he2_le : ((m2Hi : ℝ) / SC) / 2 * ‖s - sc‖ ^ 2 ≤
            ((cdiv (m2Hi * cdiv (ds * ds + dt * dt) SC) (2 * SC) : ℤ) : ℝ) / SC := by
          have hmul : ((m2Hi : ℝ) / SC) / 2 * ‖s - sc‖ ^ 2 ≤
              ((m2Hi : ℝ) / SC) / 2 * (((cdiv (ds * ds + dt * dt) SC : ℤ) : ℝ) / SC) :=
            mul_le_mul_of_nonneg_left hdiff_sq (by linarith)
          have hc := le_cdiv_div (m2Hi * cdiv (ds * ds + dt * dt) SC) (by decide : (0 : ℤ) < 2 * SC)
          have heq : ((m2Hi * cdiv (ds * ds + dt * dt) SC : ℤ) : ℝ) /
              (((2 * SC : ℤ) : ℝ) * (SC : ℝ)) =
              ((m2Hi : ℝ) / SC) / 2 * (((cdiv (ds * ds + dt * dt) SC : ℤ) : ℝ) / SC) := by
            push_cast; ring
          rw [heq] at hc; exact hmul.trans hc
        set errHi := cdiv ((ivAbsMax zd.2.1 + ivAbsMax zd.2.2) * r) SC +
          cdiv (m2Hi * cdiv (ds * ds + dt * dt) SC) (2 * SC) + remHi
        have htot : ‖emMain N s - emMain N sc + emRem N s‖ ≤ (errHi : ℝ) / SC := by
          have htri1 : ‖emMain N s - emMain N sc + emRem N s‖ ≤
              ‖emMain N s - emMain N sc‖ + ‖emRem N s‖ := norm_add_le _ _
          have htri2 : ‖emMain N s - emMain N sc‖ ≤
              ‖emMain N s - emMain N sc - emMainDeriv N sc * (s - sc)‖ +
              ‖emMainDeriv N sc * (s - sc)‖ := by
            have := norm_add_le (emMain N s - emMain N sc - emMainDeriv N sc * (s - sc))
              (emMainDeriv N sc * (s - sc))
            simpa using this
          rw [norm_mul] at htri2
          have herr_eq : (errHi : ℝ) / SC =
              ((cdiv ((ivAbsMax zd.2.1 + ivAbsMax zd.2.2) * r) SC : ℤ) : ℝ) / SC +
              ((cdiv (m2Hi * cdiv (ds * ds + dt * dt) SC) (2 * SC) : ℤ) : ℝ) / SC +
              (remHi : ℝ) / SC := by
            dsimp only [errHi]; push_cast; ring
          linarith
        have hz_lb := norm_gt_of_minAbs_gap hz_in herr_nn hgap
        rw [riemannZeta_eq_em (by omega : 1 ≤ N) (by linarith : 0 < s.re) hs_ne1]
        intro hzero
        have heq : emMain N sc = -(emMain N s - emMain N sc + emRem N s) := by
          linear_combination hzero
        have hnorm_eq : ‖emMain N sc‖ = ‖emMain N s - emMain N sc + emRem N s‖ :=
          calc ‖emMain N sc‖ = ‖-(emMain N s - emMain N sc + emRem N s)‖ := congrArg norm heq
            _ = ‖emMain N s - emMain N sc + emRem N s‖ := norm_neg _
        linarith

private inductive BoxTree
  | leaf (N : ℕ)
  | splitS (l r : BoxTree)
  | splitT (l r : BoxTree)

private def BoxTree.check (s0 s1 t0 t1 : ℤ) : BoxTree → Bool
  | .leaf N => checkBoxInt s0 s1 t0 t1 N
  | .splitS l r =>
    let sm := (s0 + s1) / 2
    l.check s0 sm t0 t1 && r.check sm s1 t0 t1
  | .splitT l r =>
    let tm := (t0 + t1) / 2
    l.check s0 s1 t0 tm && r.check s0 s1 tm t1

private lemma BoxTree.sound {tr : BoxTree} {s0 s1 t0 t1 : ℤ}
    (hchk : tr.check s0 s1 t0 t1 = true)
    {s : ℂ} (hre1 : (s0 : ℝ) / SC ≤ s.re) (hre2 : s.re ≤ (s1 : ℝ) / SC)
    (him1 : (t0 : ℝ) / SC ≤ s.im) (him2 : s.im ≤ (t1 : ℝ) / SC) :
    riemannZeta s ≠ 0 := by
  induction tr generalizing s0 s1 t0 t1 with
  | leaf N => exact checkBoxInt_sound hchk hre1 hre2 him1 him2
  | splitS l r ihl ihr =>
    simp only [BoxTree.check, Bool.and_eq_true] at hchk
    rcases le_total s.re (((((s0 + s1) / 2 : ℤ) : ℝ)) / SC) with h | h
    · exact ihl hchk.1 hre1 h him1 him2
    · exact ihr hchk.2 h hre2 him1 him2
  | splitT l r ihl ihr =>
    simp only [BoxTree.check, Bool.and_eq_true] at hchk
    rcases le_total s.im (((((t0 + t1) / 2 : ℤ) : ℝ)) / SC) with h | h
    · exact ihl hchk.1 hre1 hre2 him1 h
    · exact ihr hchk.2 hre1 hre2 h him2

private def tree_2_3h : BoxTree :=
  .splitT (.splitT (.splitS (.leaf 6) (.leaf 6)) (.splitS (.leaf 6) (.leaf 6)))
    (.splitT (.leaf 6) (.leaf 6))

private def tree_3h_5 : BoxTree :=
  .splitT (.splitT (.leaf 6) (.leaf 6)) (.splitT (.leaf 6) (.leaf 6))

private def tree_5_8 : BoxTree :=
  .splitT (.splitT (.splitT (.leaf 6) (.leaf 6)) (.leaf 6))
    (.splitT (.leaf 6) (.leaf 6))

private def tree_8_11 : BoxTree :=
  .splitT (.splitT (.leaf 6) (.leaf 6)) (.splitT (.leaf 6) (.leaf 6))

private def tree_11_13 : BoxTree :=
  .splitT (.splitT (.leaf 6) (.leaf 6)) (.splitT (.leaf 6) (.leaf 6))

private def tree_13_13h : BoxTree :=
  .splitT (.leaf 6) (.splitS (.leaf 6) (.leaf 6))

private def tree_13h_13q : BoxTree :=
  .splitS (.splitT (.leaf 6) (.splitS (.leaf 6) (.leaf 6))) (.leaf 6)

private def tree_13q_14 : BoxTree :=
  .splitS
    (.splitT (.splitS (.leaf 10) (.leaf 10))
      (.splitS (.splitT (.leaf 10) (.splitS (.leaf 10) (.leaf 10))) (.leaf 10)))
    (.splitT (.leaf 6) (.leaf 10))

private theorem tree_2_3h_ok :
    tree_2_3h.check 524288 1048576 2097152 3670016 = true := by decide +kernel

private theorem tree_3h_5_ok :
    tree_3h_5.check 524288 1048576 3670016 5242880 = true := by decide +kernel

private theorem tree_5_8_ok :
    tree_5_8.check 524288 1048576 5242880 8388608 = true := by decide +kernel

private theorem tree_8_11_ok :
    tree_8_11.check 524288 1048576 8388608 11534336 = true := by decide +kernel

private theorem tree_11_13_ok :
    tree_11_13.check 524288 1048576 11534336 13631488 = true := by decide +kernel

private theorem tree_13_13h_ok :
    tree_13_13h.check 524288 1048576 13631488 14155776 = true := by decide +kernel

private theorem tree_13h_13q_ok :
    tree_13h_13q.check 524288 1048576 14155776 14417920 = true := by decide +kernel

private theorem tree_13q_14_ok :
    tree_13q_14.check 524288 1048576 14417920 14680064 = true := by decide +kernel

/- Subsection 4E: Full Box Non-Vanishing Theorem -/

private lemma riemannZeta_ne_zero_of_box {s : ℂ}
    (hre1 : 1 / 2 < s.re) (hre2 : s.re < 1) (him1 : 0 < s.im) (him2 : s.im ≤ 14) :
    riemannZeta s ≠ 0 := by
  have hs0 : ((524288 : ℤ) : ℝ) / SC ≤ s.re := by norm_num [SC]; linarith
  have hs1 : s.re ≤ ((1048576 : ℤ) : ℝ) / SC := by norm_num [SC]; linarith
  by_cases h2 : s.im ≤ 2
  · exact riemannZeta_ne_zero_of_im_le_two hre1.le hre2.le him1 h2
  · by_cases h3h : s.im ≤ 7 / 2
    · exact BoxTree.sound tree_2_3h_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)
    · by_cases h5 : s.im ≤ 5
      · exact BoxTree.sound tree_3h_5_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)
      · by_cases h8 : s.im ≤ 8
        · exact BoxTree.sound tree_5_8_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)
        · by_cases h11 : s.im ≤ 11
          · exact BoxTree.sound tree_8_11_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)
          · by_cases h13 : s.im ≤ 13
            · exact BoxTree.sound tree_11_13_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)
            · by_cases h13h : s.im ≤ 27 / 2
              · exact BoxTree.sound tree_13_13h_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)
              · by_cases h13q : s.im ≤ 55 / 4
                · exact BoxTree.sound tree_13h_13q_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)
                · exact BoxTree.sound tree_13q_14_ok hs0 hs1 (by norm_num [SC]; linarith) (by norm_num [SC]; linarith)

end ERHZeroFreeBoxSub2

theorem omaChildProof1 :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro s _ hre1 hre2 him1 him2
  exact ERHZeroFreeBoxSub2.riemannZeta_ne_zero_of_box hre1 hre2 (by linarith) him2


end

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1.H1 :=
  OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1_H1_R1.main _root_.omaChildProof0 _root_.omaChildProof1
