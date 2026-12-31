import OMAStatements.S_mo_225507
import Mathlib
-- Credit: @pankajarm
open Filter MeasureTheory Complex Real Set
open scoped Topology FourierTransform RealInnerProductSpace

namespace X122W2


lemma reg_inv {f : ℝ → ℂ} (hf : Integrable f) {v : ℝ} (h'f : ContinuousAt f v) :
    Tendsto (fun (c : ℝ) ↦ ∫ w : ℝ, cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫) • 𝓕 f w)
      atTop (𝓝 (f v)) := by
  apply (Real.tendsto_integral_gaussian_smul' hf h'f).congr'
  filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
  have J : Integrable (fun w : ℝ ↦ cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using hc) _ _
  have := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner J hf)
  have h3 : ∫ ξ : ℝ, 𝓕 (fun w : ℝ ↦ cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫)) ξ • f ξ
      = ∫ w : ℝ, cexp (- c⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫) • 𝓕 f w := by
    simpa using! this
  rw [← h3]
  congr with w
  have h2 := fourier_gaussian_innerProductSpace' (V := ℝ) (b := (c⁻¹ : ℂ)) (by simpa using hc) v w
  simp only [Complex.ofReal_inv] at h2 ⊢
  rw [h2]
  simp
  ring_nf; simp



lemma four_cont {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

lemma four_bdd (f : ℝ → ℂ) (w : ℝ) : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

lemma pd_aux {n : ℕ} (s c : Fin n → ℝ) (a w : ℝ) :
    ∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) * cexp (- a + 2 * π * I * ((s j - s k) * w)) =
      ((Real.exp (-a) * Complex.normSq (∑ j, (c j : ℂ) * cexp (2 * π * I * (s j * w))) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_exp, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have : cexp (-(a:ℂ) + 2 * π * I * ((s j - s k : ℝ) * w)) =
      cexp (-(a:ℂ)) * (cexp (2 * π * I * (s j * w)) * cexp ((starRingEnd ℂ) (2 * π * I * (s k * w)))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
    ring
  push_cast at this ⊢
  rw [this]; ring

lemma pd {f : ℝ → ℂ} (hf : Integrable f) (hcont : Continuous f)
    (hpos : ∀ w, 0 ≤ (𝓕 f w).re) {n : ℕ} (s c : Fin n → ℝ) :
    0 ≤ (∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) * f (s j - s k)).re := by
  have hT : Tendsto (fun t : ℝ => ∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) *
      ∫ w : ℝ, cexp (- t⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪s j - s k, w⟫) • 𝓕 f w) atTop
      (𝓝 (∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) * f (s j - s k))) := by
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
    exact (reg_inv hf hcont.continuousAt).const_mul _
  have hre := (Complex.continuous_re.tendsto _).comp hT
  refine ge_of_tendsto hre ?_
  filter_upwards [Ioi_mem_atTop 0] with t (ht : 0 < t)
  simp only [Function.comp_apply]
  have hint : ∀ j k, Integrable (fun w : ℝ =>
      cexp (- t⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪s j - s k, w⟫) • 𝓕 f w) := by
    intro j k
    have J : Integrable (fun w : ℝ ↦ cexp (- t⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪s j - s k, w⟫)) :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa using ht) _ _
    exact J.mul_bdd (four_cont hf).aestronglyMeasurable (ae_of_all _ (four_bdd f))
  have hpt : ∀ w : ℝ, ((Real.exp (-(t⁻¹ * w ^ 2)) * Complex.normSq (∑ j, (c j : ℂ) * cexp (2 * π * I * (s j * w))) : ℝ) : ℂ) * 𝓕 f w =
      ∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) *
        (cexp (- t⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪s j - s k, w⟫) • 𝓕 f w) := by
    intro w
    rw [← pd_aux s c (t⁻¹ * w ^ 2) w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    push_cast; ring_nf
  have hI : Integrable (fun w : ℝ => ((Real.exp (-(t⁻¹ * w ^ 2)) * Complex.normSq (∑ j, (c j : ℂ) * cexp (2 * π * I * (s j * w))) : ℝ) : ℂ) * 𝓕 f w) := by
    simp_rw [hpt]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hint j k).const_mul _
  have hsum : ∑ j, ∑ k, ((c j * c k : ℝ) : ℂ) *
      ∫ w : ℝ, cexp (- t⁻¹ * ‖w‖ ^ 2 + 2 * π * I * ⟪s j - s k, w⟫) • 𝓕 f w =
      ∫ w : ℝ, ((Real.exp (-(t⁻¹ * w ^ 2)) * Complex.normSq (∑ j, (c j : ℂ) * cexp (2 * π * I * (s j * w))) : ℝ) : ℂ) * 𝓕 f w := by
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => (hint j k).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => (hint j k).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  rw [hsum, ← RCLike.re_to_complex, ← integral_re hI]
  refine integral_nonneg fun w => ?_
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)) (hpos w)



lemma up_bd (y U : ℝ) (N : ℕ) (hy : 0 ≤ y) (hU : 0 ≤ U)
    (h : 1 ≤ U * ∑ i ∈ Finset.range N, y ^ i / (i.factorial : ℝ)) : Real.exp (-y) ≤ U := by
  have h1 := Real.sum_le_exp_of_nonneg hy N
  rw [Real.exp_neg]
  have hp := Real.exp_pos y
  rw [inv_le_iff_one_le_mul₀' hp]
  calc (1:ℝ) ≤ U * ∑ i ∈ Finset.range N, y ^ i / (i.factorial : ℝ) := h
    _ ≤ U * Real.exp y := by gcongr
    _ = _ := by ring

lemma low_bd (z L : ℝ) (k n : ℕ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hn : 0 < n)
    (hb : 0 ≤ ∑ i ∈ Finset.range n, (-z) ^ i / (i.factorial : ℝ) - z ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)))
    (hL : L ≤ (∑ i ∈ Finset.range n, (-z) ^ i / (i.factorial : ℝ) - z ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) ^ k) :
    L ≤ Real.exp (-(k * z)) := by
  have h := Real.exp_bound (x := -z) (by rw [abs_neg, abs_of_nonneg hz0]; exact hz1) hn
  rw [abs_neg, abs_of_nonneg hz0] at h
  have h2 := (abs_sub_le_iff.mp h).2
  have h3 : ∑ i ∈ Finset.range n, (-z) ^ i / (i.factorial : ℝ) - z ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) ≤ Real.exp (-z) := by linarith
  calc L ≤ _ := hL
    _ ≤ Real.exp (-z) ^ k := pow_le_pow_left₀ hb h3 k
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

lemma pi_lo : (3.14159265358 : ℝ) < π := lt_of_lt_of_le (by norm_num) Real.pi_gt_d20.le
lemma pi_hi : π < (3.14159265359 : ℝ) := lt_of_le_of_lt Real.pi_lt_d20.le (by norm_num)

noncomputable def D (m : ℕ) : ℝ := Real.exp (-(π * (((5:ℝ) ^ m - 4 ^ m) ^ 2 / 20 ^ m)))

lemma D1 : (854635999 / 1000000000 : ℝ) ≤ D 1 := by
  have := low_bd (3926990817 / 25000000000 : ℝ) (854635999 / 1000000000 : ℝ) 1 7 (by norm_num) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine this.trans (Real.exp_le_exp.mpr ?_)
  have := pi_hi
  norm_num; linarith

lemma D2 : D 2 ≤ (211725799 / 400000000 : ℝ) := by
  have := up_bd (636172512349 / 1000000000000 : ℝ) (211725799 / 400000000 : ℝ) 10 (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine le_trans (Real.exp_le_exp.mpr ?_) this
  have := pi_lo
  norm_num; linarith

lemma D3 : (2319500381 / 10000000000 : ℝ) ≤ D 3 := by
  have := low_bd (730616641501 / 1000000000000 : ℝ) (2319500381 / 10000000000 : ℝ) 2 11 (by norm_num) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine this.trans (Real.exp_le_exp.mpr ?_)
  have := pi_hi
  norm_num; linarith

lemma D4 : D 4 ≤ (27603693 / 400000000 : ℝ) := by
  have := up_bd (53470299663 / 20000000000 : ℝ) (27603693 / 400000000 : ℝ) 17 (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine le_trans (Real.exp_le_exp.mpr ?_) this
  have := pi_lo
  norm_num; linarith

lemma D5 : (26239627 / 2000000000 : ℝ) ≤ D 5 := by
  have := low_bd (866726339567 / 1000000000000 : ℝ) (26239627 / 2000000000 : ℝ) 5 11 (by norm_num) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine this.trans (Real.exp_le_exp.mpr ?_)
  have := pi_hi
  norm_num; linarith

lemma D6 : D 6 ≤ (7334611 / 5000000000 : ℝ) := by
  have := up_bd (6524589262739 / 1000000000000 : ℝ) (7334611 / 5000000000 : ℝ) 23 (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine le_trans (Real.exp_le_exp.mpr ?_) this
  have := pi_lo
  norm_num; linarith

lemma D8 : D 8 ≤ (4663 / 2000000000 : ℝ) := by
  have := up_bd (3242309473183 / 250000000000 : ℝ) (4663 / 2000000000 : ℝ) 28 (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num)
  refine le_trans (Real.exp_le_exp.mpr ?_) this
  have := pi_lo
  norm_num; linarith


lemma D0 : D 0 = 1 := by simp [D]

lemma Dnn (m : ℕ) : 0 ≤ D m := (Real.exp_pos _).le

lemma cosh_E (x : ℤ) : Real.exp (-(2 * π) * Real.cosh ((x : ℝ) * Real.log (5 / 4))) =
    Real.exp (-(2 * π)) * D x.natAbs := by
  have hr : (0:ℝ) < Real.log (5/4) := Real.log_pos (by norm_num)
  have h1 : Real.cosh ((x : ℝ) * Real.log (5 / 4)) = Real.cosh (Real.log ((5/4 : ℝ) ^ x.natAbs)) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos hr, Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  rw [h1, Real.cosh_log (by positivity), D, ← Real.exp_add]
  congr 1
  set m := x.natAbs
  have h4 : (0:ℝ) < 4 ^ m := by positivity
  have h5 : (0:ℝ) < 5 ^ m := by positivity
  rw [div_pow, show (20:ℝ) ^ m = 5 ^ m * 4 ^ m by rw [← mul_pow]; norm_num]
  field_simp
  ring

noncomputable def cl (j : ℕ) : ℝ :=
  [-44, 197, -472, 787, -1000, 1000, -787, 472, -197, 44].getD j 0

lemma quad_neg : ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10, cl j * cl k * D ((j : ℤ) - k).natAbs < 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cl]
  norm_num [D0]
  have := D1; have := D2; have := D3; have := D4; have := D5; have := D6; have := D8
  have := Dnn 7; have := Dnn 9
  linarith



lemma cosh_ge (s : ℝ) : s ^ 2 / 4 ≤ Real.cosh s := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg s)
  have h2 := Real.add_one_le_exp (-|s|)
  have h3 : |s| ^ 2 = s ^ 2 := sq_abs s
  nlinarith [abs_nonneg s]

lemma integ_R {a : ℝ} (ha : 0 < a) : Integrable (fun s : ℝ => Real.exp (-a * Real.cosh s)) := by
  refine (integrable_exp_neg_mul_sq (b := a / 4) (by positivity)).mono'
    (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have := cosh_ge s
  nlinarith

lemma integ_Ioi {a : ℝ} (ha : 0 < a) : IntegrableOn (fun s : ℝ => Real.exp (-a * Real.cosh s)) (Ioi 0) :=
  (integ_R ha).integrableOn

/-- the real kernel -/
noncomputable def g (x t : ℝ) : ℝ := ∫ s in Ioi 0, Real.exp (-x * Real.cosh s) * Real.cos (t * s)

lemma integ_g {x : ℝ} (hx : 0 < x) (t : ℝ) {S : Set ℝ} :
    IntegrableOn (fun s : ℝ => Real.exp (-x * Real.cosh s) * Real.cos (t * s)) S := by
  refine ((integ_R hx).mono' (by fun_prop) (ae_of_all _ fun s => ?_)).integrableOn
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

lemma g_cont {x : ℝ} (hx : 0 < x) : Continuous (g x) := by
  unfold g
  refine continuous_of_dominated (bound := fun s => Real.exp (-x * Real.cosh s)) ?_ ?_ (integ_Ioi hx) ?_
  · intro t; exact (Continuous.aestronglyMeasurable (by fun_prop))
  · intro t
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · exact ae_of_all _ fun s => by fun_prop

lemma g_zero_pos {x : ℝ} (hx : 0 < x) : 0 < g x 0 := by
  unfold g
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s => (Real.exp_pos _).le) (integ_Ioi hx)]
  have : Function.support (fun s : ℝ => Real.exp (-x * Real.cosh s)) = univ := by
    ext s; simp [(Real.exp_pos _).ne']
  rw [this, univ_inter]
  simp

noncomputable def fF : ℝ → ℂ := fun s => ((Real.exp (-(2 * π) * Real.cosh s) : ℝ) : ℂ)

lemma fF_integ : Integrable fF := by
  have := integ_R (a := 2 * π) (by positivity)
  exact this.ofReal

lemma fF_cont : Continuous fF := by unfold fF; fun_prop

lemma four_re (w : ℝ) : (𝓕 fF w).re = 2 * g (2 * π) (2 * π * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hI : Integrable (fun v : ℝ => cexp (↑(-2 * π * v * w) * I) • fF v) := by
    refine fF_integ.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [← RCLike.re_to_complex, ← integral_re hI]
  have : ∀ v : ℝ, RCLike.re (cexp (↑(-2 * π * v * w) * I) • fF v) =
      (fun u : ℝ => Real.exp (-(2 * π) * Real.cosh u) * Real.cos (2 * π * w * u)) |v| := by
    intro v
    simp only [fF, smul_eq_mul, RCLike.re_to_complex]
    rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cosh_abs]
    rw [mul_comm]
    congr 1
    rcases abs_cases v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · rw [← Real.cos_neg]; ring_nf
    · ring_nf
  rw [integral_congr_ae (ae_of_all _ this)]
  exact integral_comp_abs (f := fun u : ℝ => Real.exp (-(2 * π) * Real.cosh u) * Real.cos (2 * π * w * u))


lemma g_lower (T : ℝ) (hT : 0 ≤ T) : ∃ x1 : ℝ, 0 < x1 ∧ ∃ m : ℝ, 0 < m ∧
    ∀ t : ℝ, |t| ≤ T → m ≤ g x1 t := by
  set ε : ℝ := 1 / (T + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεT : T * ε ≤ 1 := by rw [hε]; rw [mul_one_div, div_le_one (by linarith)]; linarith
  set C : ℝ := ∫ s in Ioi 0, Real.exp (-1 * Real.cosh s) with hC
  have hC0 : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun s _ => (Real.exp_pos _).le
  set c1 := Real.cosh ε
  set c2 := Real.cosh (ε / 2)
  have hc12 : c2 < c1 := by
    rw [Real.cosh_lt_cosh, abs_of_pos hε0, abs_of_pos (by positivity)]; linarith
  have hc2 : 1 ≤ c2 := Real.one_le_cosh _
  set A : ℝ := 4 * C * Real.exp c1 / ε
  set x1 : ℝ := A / (c1 - c2) + 1 with hx1
  have hA0 : 0 ≤ A := by positivity
  have hx1pos : 1 ≤ x1 := by
    have : 0 ≤ A / (c1 - c2) := div_nonneg hA0 (by linarith)
    linarith
  have key : A < Real.exp (x1 * (c1 - c2)) := by
    have h1 := Real.add_one_le_exp (x1 * (c1 - c2))
    have : A < x1 * (c1 - c2) := by
      rw [hx1, add_mul, div_mul_cancel₀ _ (by linarith)]; nlinarith
    linarith
  refine ⟨x1, by linarith, ε / 4 * Real.exp (-x1 * c2) - Real.exp (-(x1 - 1) * c1) * C, ?_, ?_⟩
  · -- positivity of m
    have e1 : Real.exp (-(x1 - 1) * c1) * C * (4 / ε) * Real.exp (x1 * (c1 - c2))
        = A * Real.exp (-x1 * c2) := by
      have hh : Real.exp (-(x1 - 1) * c1) * Real.exp (x1 * (c1 - c2)) = Real.exp c1 * Real.exp (-x1 * c2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      simp only [A]
      field_simp
      simp only [neg_mul] at hh ⊢
      linear_combination C * hh
    have hE : 0 < Real.exp (-x1 * c2) := Real.exp_pos _
    have hx : 0 < Real.exp (x1 * (c1 - c2)) := Real.exp_pos _
    by_contra hneg
    push Not at hneg
    have : Real.exp (-(x1 - 1) * c1) * C * (4 / ε) ≥ Real.exp (-x1 * c2) := by
      have h4 : 0 < 4 / ε := by positivity
      have hn2 : ε / 4 * Real.exp (-x1 * c2) ≤ Real.exp (-(x1 - 1) * c1) * C := by linarith
      have := mul_le_mul_of_nonneg_right hn2 h4.le
      calc Real.exp (-x1 * c2) = ε / 4 * Real.exp (-x1 * c2) * (4 / ε) := by field_simp
        _ ≤ _ := this
    have h5 := mul_le_mul_of_nonneg_right this hx.le
    rw [e1] at h5
    have := mul_lt_mul_of_pos_left key hE
    nlinarith
  · intro t ht
    have hx1p : 0 < x1 := by linarith
    unfold g
    rw [← Ioc_union_Ioi_eq_Ioi hε0.le, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integ_g hx1p t) (integ_g hx1p t)]
    have P1 : ε / 4 * Real.exp (-x1 * c2) ≤
        ∫ s in Ioc 0 ε, Real.exp (-x1 * Real.cosh s) * Real.cos (t * s) := by
      have i1 : IntegrableOn (fun s : ℝ => 1 / 2 * Real.exp (-x1 * Real.cosh s)) (Ioc 0 ε) :=
        ((integ_R hx1p).const_mul _).integrableOn
      calc ε / 4 * Real.exp (-x1 * c2) = ∫ s in Ioc 0 (ε / 2), 1 / 2 * Real.exp (-x1 * c2) := by
            rw [setIntegral_const]; simp
            rw [max_eq_left (by positivity)]; ring
        _ ≤ ∫ s in Ioc 0 (ε / 2), 1 / 2 * Real.exp (-x1 * Real.cosh s) := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) (i1.mono_set (Ioc_subset_Ioc_right (by linarith)))
              measurableSet_Ioc fun s hs => ?_
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [Real.exp_le_exp]
            have : Real.cosh s ≤ c2 := by
              rw [Real.cosh_le_cosh, abs_of_pos hs.1, abs_of_pos (by positivity)]; exact hs.2
            nlinarith
        _ ≤ ∫ s in Ioc 0 ε, 1 / 2 * Real.exp (-x1 * Real.cosh s) := by
            refine setIntegral_mono_set i1 (ae_of_all _ fun s => by positivity) ?_
            exact (Ioc_subset_Ioc_right (by linarith)).eventuallyLE
        _ ≤ _ := by
            refine setIntegral_mono_on i1 (integ_g hx1p t) measurableSet_Ioc fun s hs => ?_
            rw [mul_comm]
            gcongr
            have hc := Real.one_sub_sq_div_two_le_cos (x := t * s)
            have : |t * s| ≤ 1 := by
              rw [abs_mul, abs_of_pos hs.1]
              calc |t| * s ≤ T * ε := mul_le_mul ht hs.2 hs.1.le hT
                _ ≤ 1 := hεT
            have : (t * s) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (t * s)]
            linarith
    have P2 : -(Real.exp (-(x1 - 1) * c1) * C) ≤
        ∫ s in Ioi ε, Real.exp (-x1 * Real.cosh s) * Real.cos (t * s) := by
      have i2 : IntegrableOn (fun s : ℝ => Real.exp (-(x1 - 1) * c1) * Real.exp (-1 * Real.cosh s)) (Ioi 0) :=
        (integ_Ioi one_pos).const_mul _
      calc -(Real.exp (-(x1 - 1) * c1) * C)
          = ∫ s in Ioi 0, -(Real.exp (-(x1 - 1) * c1) * Real.exp (-1 * Real.cosh s)) := by
            rw [integral_neg, integral_const_mul]
        _ ≤ ∫ s in Ioi ε, -(Real.exp (-(x1 - 1) * c1) * Real.exp (-1 * Real.cosh s)) := by
            rw [integral_neg, integral_neg, neg_le_neg_iff]
            refine setIntegral_mono_set i2 (ae_of_all _ fun s => by positivity) ?_
            exact (Ioi_subset_Ioi hε0.le).eventuallyLE
        _ ≤ _ := by
            refine setIntegral_mono_on (i2.neg.mono_set (Ioi_subset_Ioi hε0.le)) (integ_g hx1p t)
              measurableSet_Ioi fun s hs => ?_
            have hcs : c1 ≤ Real.cosh s := by
              rw [Real.cosh_le_cosh, abs_of_pos hε0, abs_of_pos (hε0.trans hs)]; exact hs.le
            have hb : Real.exp (-x1 * Real.cosh s) ≤ Real.exp (-(x1 - 1) * c1) * Real.exp (-1 * Real.cosh s) := by
              rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
            have hcos := Real.neg_one_le_cos (t * s)
            have hp := Real.exp_pos (-x1 * Real.cosh s)
            nlinarith
    linarith


lemma K_eq (t x : ℝ) : OMA.S_mo_225507.K ((t : ℂ) * I) x = ((g x t : ℝ) : ℂ) := by
  unfold OMA.S_mo_225507.K g
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have : (t : ℂ) * I * (s : ℂ) = ((t * s : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  push_cast; ring_nf

lemma exists_neg : ∃ t1 : ℝ, g (2 * π) t1 < 0 := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ w, 0 ≤ (𝓕 fF w).re := fun w => by
    rw [four_re]; linarith [hcon (2 * π * w)]
  have h := pd fF_integ fF_cont hpos (fun j : Fin 10 => ((j : ℕ) : ℝ) * Real.log (5 / 4))
    (fun j : Fin 10 => cl (j : ℕ))
  have hre : (∑ j : Fin 10, ∑ k : Fin 10, ((cl (j : ℕ) * cl (k : ℕ) : ℝ) : ℂ) *
      fF (((j : ℕ) : ℝ) * Real.log (5 / 4) - ((k : ℕ) : ℝ) * Real.log (5 / 4))).re =
      Real.exp (-(2 * π)) * ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        cl j * cl k * D ((j : ℤ) - k).natAbs := by
    rw [Complex.re_sum, Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => (∑ k : Fin 10, ((cl j * cl (k : ℕ) : ℝ) : ℂ) *
      fF ((j : ℝ) * Real.log (5 / 4) - ((k : ℕ) : ℝ) * Real.log (5 / 4))).re) 10]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => (((cl j * cl k : ℝ) : ℂ) *
      fF ((j : ℝ) * Real.log (5 / 4) - (k : ℝ) * Real.log (5 / 4))).re) 10]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (j : ℝ) * Real.log (5 / 4) - (k : ℝ) * Real.log (5 / 4) =
        (((j : ℤ) - k : ℤ) : ℝ) * Real.log (5 / 4) := by push_cast; ring
    simp only [fF]
    rw [e, Complex.re_ofReal_mul, Complex.ofReal_re, cosh_E]
    ring
  rw [hre] at h
  have := quad_neg
  have := Real.exp_pos (-(2 * π))
  nlinarith

theorem sol : type_of% @OMA.S_mo_225507.main := by
  intro δ hδ0 hδ1
  constructor
  · intro H
    obtain ⟨μ, y, h1, h2, -⟩ := H 0
    linarith
  · intro hδ P
    obtain ⟨t1, ht1⟩ := exists_neg
    set T := |t1|
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      (P.continuous (R := ℝ)).continuousOn
    obtain ⟨x1, hx1, m, hm, hlow⟩ := g_lower T (abs_nonneg _)
    set y0 := x1 / (2 * π)
    have hy0 : 0 < y0 := by positivity
    set G := g (2 * π)
    have hG0 := g_zero_pos (x := 2 * π) (by positivity)
    set η := min (G 0 / 2) (Real.sqrt y0 * m / (|B| + 1))
    have hη : 0 < η := lt_min (by linarith) (by positivity)
    have hηG : η < G 0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hηB : η ≤ Real.sqrt y0 * m / (|B| + 1) := min_le_right _ _
    have hmem : η ∈ uIcc (G 0) (G t1) := by
      rw [mem_uIcc]; right; constructor <;> linarith
    obtain ⟨t, ht, hGt⟩ := intermediate_value_uIcc (g_cont (x := 2 * π) (by positivity)).continuousOn hmem
    have htT : |t| ≤ T := by
      rw [mem_uIcc] at ht
      rw [abs_le]
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩
      · constructor <;> [linarith [abs_nonneg t1]; exact b.trans (le_abs_self t1)]
      · constructor <;> [exact (neg_abs_le t1).trans a; linarith [abs_nonneg t1]]
    refine ⟨(t : ℂ) * I, y0, ?_, ?_, hy0, ?_, ?_⟩
    · simp; linarith
    · simp; linarith
    · rw [K_eq]; exact_mod_cast hGt.symm ▸ hη.ne'
    · have h2 : 2 * π * y0 = x1 := by simp only [y0]; field_simp
      rw [K_eq, K_eq, h2]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have hG : G t = η := hGt
      rw [show g (2 * π) t = G t from rfl, hG, abs_of_pos hη]
      have hl := hlow t htT
      rw [abs_of_pos (hm.trans_le hl)]
      have hPB : P.eval t ≤ B := by
        have := hB t (by rw [mem_Icc, ← abs_le]; exact htT)
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
      have hs : 0 < Real.sqrt y0 := Real.sqrt_pos.mpr hy0
      rw [lt_div_iff₀ hη]
      have h3 : η * (|B| + 1) ≤ Real.sqrt y0 * m := by
        rwa [le_div_iff₀ (by positivity)] at hηB
      have h4 : Real.sqrt y0 * m ≤ Real.sqrt y0 * g x1 t := mul_le_mul_of_nonneg_left hl hs.le
      have him : ((t : ℂ) * I).im = t := by simp
      rw [him]
      have h5 := mul_le_mul_of_nonneg_right hPB hη.le
      nlinarith [le_abs_self B, abs_nonneg B]

end X122W2

theorem OMA.solution : type_of% @OMA.S_mo_225507.main := X122W2.sol
