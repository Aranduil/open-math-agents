import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1

/-
Proof of RiemannZetaValues.irrational_odd.R1.H2.R1.H2.R1.H1.
Mellin integral representation of Dirichlet eta(5):
  sum_{n >= 0} (-1)^n / (n + 1)^5 = (1 / 24) * integral_{0}^{1} (-log u)^4 / (1 + u) du.
Proved directly on Ioo 0 1 via explicit antiderivative of u^n * (-log u)^4
and term-by-term integration (integral_tsum_of_summable_integral_norm).
-/

open MeasureTheory Set Filter Topology

namespace RiemannZetaValuesEta5MellinProof

private lemma tendsto_pow_mul_neg_log_pow_zero (n k : ℕ) :
    Tendsto (fun u : ℝ => u ^ (n + 1) * (-Real.log u) ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (Real.log u⁻¹) ^ k / (1 * u⁻¹ + 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun u : ℝ => u ^ n) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ n)) :=
    (continuous_pow n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun u : ℝ => u ^ n * ((Real.log u⁻¹) ^ k / (1 * u⁻¹ + 0)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ n * 0)) := h2.mul h1
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := ne_of_gt hu.out
  rw [Real.log_inv, one_mul, add_zero, div_inv_eq_mul]
  ring

private noncomputable def F (n : ℕ) (u : ℝ) : ℝ :=
  if u = 0 then 0
  else
    let a : ℝ := (n : ℝ) + 1
    (u ^ (n + 1) / a) *
      ((-Real.log u) ^ 4 + (4 / a) * (-Real.log u) ^ 3 + (12 / a ^ 2) * (-Real.log u) ^ 2 +
        (24 / a ^ 3) * (-Real.log u) + 24 / a ^ 4)

private lemma F_zero (n : ℕ) : F n 0 = 0 := by
  simp [F]

private lemma F_one (n : ℕ) : F n 1 = 24 / ((n : ℝ) + 1) ^ 5 := by
  have ha : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [F, one_ne_zero, ↓reduceIte, one_pow, Real.log_one, neg_zero]
  field_simp [ha]
  ring

private lemma hasDerivAt_F (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (F n) (u ^ n * (-Real.log u) ^ 4) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  let a : ℝ := (n : ℝ) + 1
  have ha' : a ≠ 0 := by positivity
  let G : ℝ → ℝ := fun x =>
    (x ^ (n + 1) / a) *
      ((-Real.log x) ^ 4 + (4 / a) * (-Real.log x) ^ 3 + (12 / a ^ 2) * (-Real.log x) ^ 2 +
        (24 / a ^ 3) * (-Real.log x) + 24 / a ^ 4)
  have hEq : F n =ᶠ[𝓝 u] G := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    simp [F, G, a, ne_of_gt hx.out]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hEq)
  have hlog : HasDerivAt (fun x => -Real.log x) (-(u⁻¹)) u := (Real.hasDerivAt_log hu0).neg
  have hpow : HasDerivAt (fun x => x ^ (n + 1) / a) ((((n + 1 : ℕ) : ℝ) * u ^ n) / a) u := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) u).div_const a
  have h4 := hlog.pow 4
  have h3 := (hlog.pow 3).const_mul (4 / a)
  have h2 := (hlog.pow 2).const_mul (12 / a ^ 2)
  have h1 := hlog.const_mul (24 / a ^ 3)
  have h0 := hasDerivAt_const u (24 / a ^ 4)
  have hpoly := (((h4.add h3).add h2).add h1).add h0
  have hG : HasDerivAt G _ u := hpow.mul hpoly
  have hderiv_eq :
      ((((n + 1 : ℕ) : ℝ) * u ^ n / a) *
        ((-Real.log u) ^ 4 + (4 / a) * (-Real.log u) ^ 3 + (12 / a ^ 2) * (-Real.log u) ^ 2 +
          (24 / a ^ 3) * (-Real.log u) + 24 / a ^ 4) +
      (u ^ (n + 1) / a) *
        (((4 : ℕ) : ℝ) * (-Real.log u) ^ (4 - 1) * -(u⁻¹) +
          (4 / a) * (((3 : ℕ) : ℝ) * (-Real.log u) ^ (3 - 1) * -(u⁻¹)) +
          (12 / a ^ 2) * (((2 : ℕ) : ℝ) * (-Real.log u) ^ (2 - 1) * -(u⁻¹)) +
          (24 / a ^ 3) * -(u⁻¹) + 0)) =
      u ^ n * (-Real.log u) ^ 4 := by
    have hcast : ((n + 1 : ℕ) : ℝ) = a := by simp [a]
    rw [hcast, pow_succ]
    norm_num
    field_simp [ha', hu0]
    ring
  rw [hderiv_eq] at hG
  exact hG

private lemma tendsto_F_zero (n : ℕ) : Tendsto (F n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let a : ℝ := (n : ℝ) + 1
  have ha : a ≠ 0 := by positivity
  have h4 := (tendsto_pow_mul_neg_log_pow_zero n 4).const_mul (1 / a)
  have h3 := (tendsto_pow_mul_neg_log_pow_zero n 3).const_mul (4 / a ^ 2)
  have h2 := (tendsto_pow_mul_neg_log_pow_zero n 2).const_mul (12 / a ^ 3)
  have h1 := (tendsto_pow_mul_neg_log_pow_zero n 1).const_mul (24 / a ^ 4)
  have h0 := (tendsto_pow_mul_neg_log_pow_zero n 0).const_mul (24 / a ^ 5)
  have hsum := (((h4.add h3).add h2).add h1).add h0
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := ne_of_gt hu.out
  simp only [F, hu0, ↓reduceIte]
  change (1 / a) * (u ^ (n + 1) * (-Real.log u) ^ 4) +
      (4 / a ^ 2) * (u ^ (n + 1) * (-Real.log u) ^ 3) +
      (12 / a ^ 3) * (u ^ (n + 1) * (-Real.log u) ^ 2) +
      (24 / a ^ 4) * (u ^ (n + 1) * (-Real.log u) ^ 1) +
      (24 / a ^ 5) * (u ^ (n + 1) * (-Real.log u) ^ 0) =
    (u ^ (n + 1) / a) *
      ((-Real.log u) ^ 4 + (4 / a) * (-Real.log u) ^ 3 + (12 / a ^ 2) * (-Real.log u) ^ 2 +
        (24 / a ^ 3) * (-Real.log u) + 24 / a ^ 4)
  field_simp [ha]

private lemma continuousOn_F (n : ℕ) : ContinuousOn (F n) (Icc (0 : ℝ) 1) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hpos
  · rw [ContinuousWithinAt, F_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hmem⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_F_zero n) ε hε
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simpa [F_zero] using hε
    · exact hmem hxpos hdist
  · exact (hasDerivAt_F n hpos).continuousAt.continuousWithinAt

private lemma integrableOn_term (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * (-Real.log u) ^ 4) (Ioo (0 : ℝ) 1) := by
  have hint_Ioc : IntegrableOn (fun u : ℝ => u ^ n * (-Real.log u) ^ 4) (Ioc (0 : ℝ) 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_F n)
      (fun u hu => hasDerivAt_F n hu.1)
      (fun u hu => mul_nonneg (pow_nonneg hu.1.le n) (by positivity))
  exact hint_Ioc.mono_set Ioo_subset_Ioc_self

private lemma integral_term (n : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ n * (-Real.log u) ^ 4 = 24 / ((n : ℝ) + 1) ^ 5 := by
  have hint_Ioc : IntegrableOn (fun u : ℝ => u ^ n * (-Real.log u) ^ 4) (Ioc (0 : ℝ) 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_F n)
      (fun u hu => hasDerivAt_F n hu.1)
      (fun u hu => mul_nonneg (pow_nonneg hu.1.le n) (by positivity))
  have hint : IntervalIntegrable (fun u : ℝ => u ^ n * (-Real.log u) ^ 4) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hint_Ioc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (continuousOn_F n) (fun u hu => hasDerivAt_F n hu.1) hint, F_one, F_zero, sub_zero]

private lemma summable_zeta5_mul : Summable (fun n : ℕ => (24 : ℝ) / ((n : ℝ) + 1) ^ 5) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 5)⁻¹) :=
    Real.summable_nat_pow_inv.2 (by decide)
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 5)⁻¹) :=
    (summable_nat_add_iff 1).2 h0
  have h2 := h1.mul_left (24 : ℝ)
  refine h2.congr fun n => ?_
  simp [div_eq_mul_inv]

theorem eta5_mellin_identity :
    (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) =
      (1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u) := by
  let g : ℕ → ℝ → ℝ := fun n u => (-1 : ℝ) ^ n * (u ^ n * (-Real.log u) ^ 4)
  have hg_int : ∀ n : ℕ, Integrable (g n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n =>
    (integrableOn_term n).const_mul ((-1 : ℝ) ^ n)
  have hg_norm : ∀ n : ℕ, ∫ u in Ioo (0 : ℝ) 1, ‖g n u‖ = 24 / ((n : ℝ) + 1) ^ 5 := by
    intro n
    have hcongr : EqOn (fun u => ‖g n u‖) (fun u => u ^ n * (-Real.log u) ^ 4) (Ioo (0 : ℝ) 1) := by
      intro u hu
      simp only [g, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
      rw [abs_of_pos hu.1, abs_of_nonpos (Real.log_nonpos hu.1.le hu.2.le)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_term n]
  have hsum_norm : Summable (fun n : ℕ => ∫ u in Ioo (0 : ℝ) 1, ‖g n u‖) := by
    rw [funext hg_norm]
    exact summable_zeta5_mul
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hsum_norm
  have hrhs : ∫ u in Ioo (0 : ℝ) 1, (∑' n : ℕ, g n u) =
      ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hnorm : ‖(-u : ℝ)‖ < 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos hu.1]
      exact hu.2
    have hgeom : (∑' n : ℕ, (-u) ^ n) = (1 - (-u))⁻¹ := tsum_geometric_of_norm_lt_one hnorm
    have hterm : (fun n : ℕ => g n u) = fun n => (-Real.log u) ^ 4 * (-u) ^ n := by
      ext n
      simp only [g]
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hterm, tsum_mul_left, hgeom]
    have h1u : 1 - -u = 1 + u := by ring
    rw [h1u, div_eq_mul_inv]
  have hlhs : (∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, g n u) =
      24 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [g, integral_const_mul, integral_term n]
    ring
  rw [hlhs, hrhs] at hswap
  linarith

end RiemannZetaValuesEta5MellinProof

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1.H1 :=
  RiemannZetaValuesEta5MellinProof.eta5_mellin_identity
