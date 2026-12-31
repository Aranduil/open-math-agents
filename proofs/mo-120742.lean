import OMAStatements.S_mo_120742

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace OMA_mo_120742

private def frequency (n : ℕ) : ℕ := 16 ^ (n + 1)

private noncomputable def weight (n : ℕ) : ℝ := 4 * (1 / 4) ^ n

private noncomputable def kernel (z : ℂ) : ℂ := (1 + z) / (1 - z)

private noncomputable def term (n : ℕ) (z : ℂ) : ℂ := (weight n : ℂ) * kernel (z ^ frequency n)

/-- A sum of Herglotz kernels of equally spaced point masses at geometric scales. -/
private noncomputable def series (z : ℂ) : ℂ := ∑' n, term n z

private noncomputable def diskMap (z : ℂ) : ℂ := z * Complex.exp (-series z)

private lemma frequency_pos (n : ℕ) : 0 < frequency n := by
  unfold frequency
  positivity

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  unfold weight
  positivity

private lemma weight_summable : Summable weight := by
  unfold weight
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 4)
    (by norm_num : (1 : ℝ) / 4 < 1)).mul_left 4

private lemma pow_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ frequency n‖ ≤ ‖z‖ := by
  rw [norm_pow]
  simpa using pow_le_pow_of_le_one (norm_nonneg z) hz (frequency_pos n)

private lemma kernel_re (z : ℂ) :
    (kernel z).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have h := congrFun (poissonKernel_eq_re_herglotzRieszKernel
    (c := 0) (w := z)) 1
  simpa [kernel, poissonKernel, herglotzRieszKernel] using h.symm

private lemma kernel_bound {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hR : R < 1) :
    ‖kernel z‖ ≤ 2 / (1 - R) := by
  have hd : 1 - R ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one] at this
    linarith
  have hn : ‖1 + z‖ ≤ 2 := by
    calc
      ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 2 := by simp only [norm_one]; linarith
  rw [kernel, norm_div]
  exact div_le_div₀ (by norm_num) hn (by linarith) hd

private lemma term_bound {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hR : R < 1) (n : ℕ) :
    ‖term n z‖ ≤ weight n * (2 / (1 - R)) := by
  rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg n)]
  exact mul_le_mul_of_nonneg_left
    (kernel_bound ((pow_norm_le (hz.trans hR.le) n).trans hz) hR) (weight_nonneg n)

private lemma term_summable {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun n => term n z) :=
  Summable.of_norm_bounded (weight_summable.mul_right (2 / (1 - ‖z‖)))
    (term_bound le_rfl hz)

private lemma series_differentiable : DifferentiableOn ℂ series (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨R, hzR, hR⟩ := exists_between hz'
  have hd : DifferentiableOn ℂ series (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (weight_summable.mul_right (2 / (1 - R))) ?_ Metric.isOpen_ball ?_
    · intro n w hw
      have hw' : ‖w‖ < R := mem_ball_zero_iff.mp hw
      have hn : ‖w ^ frequency n‖ < 1 :=
        (pow_norm_le (hw'.trans hR).le n).trans_lt (hw'.trans hR)
      have hd : 1 - w ^ frequency n ≠ 0 := by
        intro he
        rw [sub_eq_zero.mp he |>.symm, norm_one] at hn
        exact (lt_irrefl _ hn)
      unfold term kernel
      fun_prop
    · exact fun n w hw => term_bound (mem_ball_zero_iff.mp hw).le hR n
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr hzR))).differentiableWithinAt

private lemma term_re_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    0 ≤ (term n z).re := by
  have hp := pow_norm_le hz n
  have : ‖z ^ frequency n‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (z ^ frequency n), hp.trans hz]
  rw [term, Complex.re_ofReal_mul, kernel_re]
  exact mul_nonneg (weight_nonneg n) (div_nonneg (sub_nonneg.mpr this) (sq_nonneg _))

private lemma kernel_re_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 / 3 ≤ (kernel z).re := by
  have hden : 0 < ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one] at this
    linarith
  have hden' : ‖1 - z‖ ≤ 3 / 2 := by
    calc
      ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 3 / 2 := by simp only [norm_one]; linarith
  have ha : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hb : ‖1 - z‖ ^ 2 ≤ 9 / 4 := by nlinarith
  rw [kernel_re, le_div_iff₀ (sq_pos_of_pos hden)]
  linarith

private lemma scale {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ n : ℕ, (1 / 16 : ℝ) ^ (n + 1) ≤ 1 - r ∧ 1 - r ≤ (1 / 16 : ℝ) ^ n := by
  classical
  have hex : ∃ k : ℕ, (1 / 16 : ℝ) ^ k < 1 - r :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  cases hk : Nat.find hex with
  | zero =>
    have h := Nat.find_spec hex
    rw [hk, pow_zero] at h
    linarith
  | succ n =>
    refine ⟨n, ?_, ?_⟩
    · have h := Nat.find_spec hex
      rw [hk] at h
      exact h.le
    · exact le_of_not_gt (Nat.find_min hex (m := n) (by omega))

private lemma power_small {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hn : (1 / 16 : ℝ) ^ (n + 1) ≤ 1 - r) : r ^ frequency n ≤ 1 / 2 := by
  have hN : 0 < (frequency n : ℝ) := by exact_mod_cast frequency_pos n
  have heq : (1 / 16 : ℝ) ^ (n + 1) = (frequency n : ℝ)⁻¹ := by
    simp [frequency, one_div, inv_pow]
  have hmul : 1 ≤ (frequency n : ℝ) * (1 - r) := by
    rw [heq, inv_eq_one_div, div_le_iff₀ hN] at hn
    simpa [mul_comm] using hn
  calc
    r ^ frequency n ≤ Real.exp (-(1 - r)) ^ frequency n := by
      apply pow_le_pow_left₀ hr
      simpa using Real.one_sub_le_exp_neg (1 - r)
    _ = Real.exp (-(↑(frequency n) * (1 - r))) := by
      rw [← Real.exp_nat_mul, mul_neg]
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp 1]

private lemma series_re_lower {z : ℂ} (hz : ‖z‖ < 1) :
    Real.sqrt (1 - ‖z‖ ^ 2) ≤ 2 * (series z).re := by
  obtain ⟨n, hn, hn'⟩ := scale (norm_nonneg z) hz
  have hpow : ‖z ^ frequency n‖ ≤ 1 / 2 := by
    rw [norm_pow]
    exact power_small (norm_nonneg z) hn
  have hterm : weight n / 3 ≤ (term n z).re := by
    rw [term, Complex.re_ofReal_mul, div_eq_mul_inv]
    simpa only [one_div] using
      mul_le_mul_of_nonneg_left (kernel_re_lower hpow) (weight_nonneg n)
  have hs : (term n z).re ≤ (series z).re := by
    rw [series, Complex.re_tsum (term_summable hz)]
    exact ((term_summable hz).map Complex.reCLM Complex.reCLM.continuous).le_tsum n
      (fun j _ => term_re_nonneg hz.le j)
  have hsq : (1 / 16 : ℝ) ^ n = ((1 / 4 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hsqrt : Real.sqrt (1 - ‖z‖ ^ 2) ≤ 2 * (1 / 4 : ℝ) ^ n := by
    apply (Real.sqrt_le_iff).2
    rw [hsq] at hn'
    constructor
    · positivity
    · have h := mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hz.le)
      nlinarith
  have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  unfold weight at hterm
  linarith

private lemma inner_bound {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskMap z‖ ^ 2 ≤ 1 - Real.sqrt (1 - ‖z‖ ^ 2) := by
  let s := Real.sqrt (1 - ‖z‖ ^ 2)
  have hs : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  have hex : 1 + s ≤ Real.exp (2 * (series z).re) := by
    have h := series_re_lower hz
    linarith [Real.add_one_le_exp (2 * (series z).re)]
  rw [diskMap, norm_mul, Complex.norm_exp, Complex.neg_re, mul_pow, ← Real.exp_nat_mul]
  push_cast
  rw [mul_neg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  change ‖z‖ ^ 2 ≤ (1 - s) * Real.exp (2 * (series z).re)
  calc
    ‖z‖ ^ 2 = (1 - s) * (1 + s) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hex (sub_nonneg.mpr hs₁)

private local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma phase_pow (t : ℝ) (N : ℕ) : phase t ^ N = phase ((N : ℝ) * t) := by
  simp [phase, ← Complex.exp_nat_mul, mul_assoc]

private lemma angle_norm_le_chord (t : ℝ) :
    ‖(t : AddCircle (2 * Real.pi))‖ ≤ 2 * ‖1 - phase t‖ := by
  let a := (t : Real.Angle).toReal
  have ha := Real.Angle.toReal_mem_Ioc (t : Real.Angle)
  have ha' : |a| ≤ Real.pi := abs_le.mpr ⟨ha.1.le, ha.2⟩
  have he : phase a = phase t := by
    unfold phase
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.Angle.cos_toReal, Real.Angle.sin_toReal]
    rfl
  have hcoe : (a : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) :=
    Real.Angle.coe_toReal (t : Real.Angle)
  have hanorm : ‖(a : AddCircle (2 * Real.pi))‖ = |a| := by
    apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2
    simpa [abs_of_pos Real.two_pi_pos] using ha'
  have hj := Real.mul_abs_le_abs_sin (x := a / 2)
    (by simpa [abs_div] using (div_le_div_of_nonneg_right ha' (by norm_num : (0 : ℝ) ≤ 2)))
  have hsin : |a| ≤ Real.pi * |Real.sin (a / 2)| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
    have hh := (div_le_iff₀ Real.pi_pos).1 (show |a| / Real.pi ≤ |Real.sin (a / 2)| by
      convert hj using 1
      ring)
    simpa [mul_comm] using hh
  rw [← hcoe, hanorm, ← he, norm_sub_rev, phase, mul_comm (a : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (Real.sin (a / 2)))]

/-- Multiplication by a nonzero integer preserves the circle measure, so the exceptional
sets at the geometric scales have summable measures. -/
private lemma ae_periodic_scale :
    ∀ᵐ t : ℝ, ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n ≤
      ‖frequency n • (t : AddCircle (2 * Real.pi))‖ := by
  let T := 2 * Real.pi
  let E (n : ℕ) : Set (AddCircle T) :=
    (fun x => (frequency n : ℤ) • x) ⁻¹' Metric.ball 0 ((1 / 2 : ℝ) ^ n)
  have hE (n : ℕ) : volume (E n) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
    have hp : (frequency n : ℤ) ≠ 0 := by exact_mod_cast (frequency_pos n).ne'
    change volume ((fun x : AddCircle T => (frequency n : ℤ) • x) ⁻¹'
      Metric.ball 0 ((1 / 2 : ℝ) ^ n)) ≤ _
    rw [(Measure.measurePreserving_zsmul (volume : Measure (AddCircle T)) hp).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact (measure_mono Metric.ball_subset_closedBall).trans
      (by rw [AddCircle.volume_closedBall]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hs : Summable (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)).mul_left 2
  have hae : ∀ᵐ x : AddCircle T, ∀ᶠ n in atTop, x ∉ E n :=
    ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hE))
  have hcover : ⋃ k : ℤ, Ioc (k • T) (k • T + T) = univ := by
    simpa only [add_zsmul, one_zsmul] using iUnion_Ioc_zsmul Real.two_pi_pos
  have hreal : ∀ᵐ t : ℝ, ∀ᶠ n in atTop, (t : AddCircle T) ∉ E n := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hcover,
      ae_restrict_iUnion_eq, eventually_iSup]
    intro k
    exact (AddCircle.measurePreserving_mk T (k • T)).quasiMeasurePreserving.ae hae
  filter_upwards [hreal] with t ht
  filter_upwards [ht] with n hn
  simpa [E, Metric.mem_ball, dist_zero_right, not_lt, natCast_zsmul] using hn

private lemma ae_chord :
    ∀ᵐ t : ℝ, ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n / 2 ≤ ‖1 - phase t ^ frequency n‖ := by
  filter_upwards [ae_periodic_scale] with t ht
  filter_upwards [ht] with n hn
  have h := angle_norm_le_chord ((frequency n : ℝ) * t)
  rw [← nsmul_eq_mul, AddCircle.coe_nsmul, nsmul_eq_mul, ← phase_pow] at h
  linarith

/-- The distance to the pole on a radial segment is at least half the boundary distance. -/
private lemma radial_kernel_bound {u : ℂ} (hu : ‖u‖ = 1) (hu' : u ≠ 1)
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    1 - (s : ℂ) * u ≠ 0 ∧ ‖kernel ((s : ℂ) * u)‖ ≤ 4 / ‖1 - u‖ := by
  have hn : ‖(s : ℂ) * u‖ = s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hu, mul_one]
  have hdiff : ‖(s : ℂ) * u - u‖ = 1 - s := by
    rw [← sub_one_mul, norm_mul, hu, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr hs.2)]
    ring
  have hrev : 1 - s ≤ ‖1 - (s : ℂ) * u‖ := by
    simpa only [norm_one, hn] using norm_sub_norm_le (1 : ℂ) ((s : ℂ) * u)
  have hc : ‖1 - u‖ ≤ 2 * ‖1 - (s : ℂ) * u‖ := by
    calc
      ‖1 - u‖ ≤ ‖1 - (s : ℂ) * u‖ + ‖(s : ℂ) * u - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  have hcpos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu'.symm)
  have hdpos : 0 < ‖1 - (s : ℂ) * u‖ := by linarith
  refine ⟨norm_pos_iff.mp hdpos, ?_⟩
  have hnum : ‖1 + (s : ℂ) * u‖ ≤ 2 := by
    calc
      ‖1 + (s : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * u‖ := norm_add_le _ _
      _ ≤ 2 := by simp only [norm_one, hn]; linarith [hs.2]
  rw [kernel, norm_div, div_le_div_iff₀ hdpos hcpos]
  calc
    ‖1 + (s : ℂ) * u‖ * ‖1 - u‖ ≤ 2 * ‖1 - u‖ :=
      mul_le_mul_of_nonneg_right hnum hcpos.le
    _ ≤ _ := by linarith

private lemma boundary_nonzero {t : ℝ}
    (ht : ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n / 2 ≤ ‖1 - phase t ^ frequency n‖)
    (n : ℕ) : phase t ^ frequency n ≠ 1 := by
  intro hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  let m := max n N
  have hnm : n ≤ m := le_max_left _ _
  have hm := hN m (le_max_right _ _)
  have heq : frequency m = frequency n * 16 ^ (m - n) := by
    unfold frequency
    rw [← pow_add]
    congr 1
    omega
  rw [heq, pow_mul, hn, one_pow, sub_self, norm_zero] at hm
  exact (not_le_of_gt (by positivity)) hm

private lemma series_radial {t : ℝ}
    (ht : ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n / 2 ≤ ‖1 - phase t ^ frequency n‖) :
    Tendsto (fun r : ℝ => series ((r : ℂ) * phase t)) (𝓝[<] 1) (𝓝 (series (phase t))) ∧
      (series (phase t)).re = 0 := by
  let b (n : ℕ) := weight n * (4 / ‖1 - phase t ^ frequency n‖)
  have hb₀ (n : ℕ) : 0 ≤ b n := mul_nonneg (weight_nonneg n) (by positivity)
  have hb : Summable b := by
    apply Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 : ℝ) / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).mul_left 32)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [ht] with n hn
    rw [Real.norm_of_nonneg (hb₀ n)]
    have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hc : 0 < ‖1 - phase t ^ frequency n‖ := by linarith
    calc
      b n ≤ weight n * (4 / ((1 / 2 : ℝ) ^ n / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hn)
          (weight_nonneg n)
      _ = 32 * (1 / 2 : ℝ) ^ n := by
        have hsq : (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) ^ n) := by
          rw [← mul_pow]
          norm_num
        unfold weight
        rw [hsq]
        field_simp
        ring
  have hterm (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      1 - (((r : ℂ) * phase t) ^ frequency n) ≠ 0 ∧
        ‖term n ((r : ℂ) * phase t)‖ ≤ b n := by
    have hrp : r ^ frequency n ∈ Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hr.1 _, pow_le_one₀ hr.1 hr.2⟩
    have hu : ‖phase t ^ frequency n‖ = 1 := by rw [norm_pow, norm_phase, one_pow]
    obtain ⟨hd, hk⟩ := radial_kernel_bound hu (boundary_nonzero ht n) hrp
    rw [Complex.ofReal_pow] at hd hk
    rw [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg n), mul_pow]
    exact ⟨hd, mul_le_mul_of_nonneg_left hk (weight_nonneg n)⟩
  have hs : Summable (fun n => term n (phase t)) := by
    apply hb.of_norm_bounded
    intro n
    simpa only [Complex.ofReal_one, one_mul] using (hterm n (right_mem_Icc.mpr zero_le_one)).2
  constructor
  · change Tendsto (fun r : ℝ => ∑' n, term n ((r : ℂ) * phase t)) _ (𝓝 (∑' n, term n (phase t)))
    refine tendsto_tsum_of_dominated_convergence hb ?_ ?_
    · intro n
      have hd : 1 - phase t ^ frequency n ≠ 0 := sub_ne_zero.mpr (boundary_nonzero ht n).symm
      have hh : ContinuousAt (fun r : ℝ => term n ((r : ℂ) * phase t)) 1 := by
        unfold term kernel
        have hd' : 1 - (((1 : ℝ) : ℂ) * phase t) ^ frequency n ≠ 0 := by simpa using hd
        fun_prop
      simpa only [ContinuousWithinAt, Complex.ofReal_one, one_mul] using
        hh.continuousWithinAt (s := Iio 1)
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr n
      exact (hterm n (Ioo_subset_Icc_self hr)).2
  · rw [series, Complex.re_tsum hs]
    have hzero (n : ℕ) : (term n (phase t)).re = 0 := by
      rw [term, Complex.re_ofReal_mul, kernel_re, norm_pow, norm_phase, one_pow, one_pow,
        sub_self, zero_div, mul_zero]
    simp only [hzero, tsum_zero]

private lemma inner_radial :
    ∀ᵐ t : ℝ, ∃ l : ℂ, ‖l‖ = 1 ∧
      Tendsto (fun r : ℝ => diskMap ((r : ℂ) * phase t)) (𝓝[<] 1) (𝓝 l) := by
  filter_upwards [ae_chord] with t ht
  obtain ⟨hlim, hre⟩ := series_radial ht
  refine ⟨diskMap (phase t), ?_, ?_⟩
  · simp [diskMap, norm_phase, Complex.norm_exp, hre]
  · have hrad : Tendsto (fun r : ℝ => (r : ℂ) * phase t) (𝓝[<] 1) (𝓝 (phase t)) := by
      have hh : ContinuousAt (fun r : ℝ => (r : ℂ) * phase t) 1 := by fun_prop
      simpa only [ContinuousWithinAt, Complex.ofReal_one, one_mul] using
        hh.continuousWithinAt (s := Iio 1)
    exact hrad.mul (Complex.continuous_exp.continuousAt.tendsto.comp hlim.neg)

end OMA_mo_120742

theorem OMA.solution : type_of% @OMA.S_mo_120742.main := by
  open OMA_mo_120742 in
  refine ⟨diskMap, ?_, ⟨1, ?_⟩, inner_radial, by simp [diskMap], ?_⟩
  · exact differentiableOn_id.mul (Complex.differentiable_exp.comp_differentiableOn
      series_differentiable.neg)
  · intro w hw
    have h := inner_bound (mem_ball_zero_iff.mp hw)
    nlinarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2), norm_nonneg (diskMap w)]
  · exact fun w hw => inner_bound (mem_ball_zero_iff.mp hw)
