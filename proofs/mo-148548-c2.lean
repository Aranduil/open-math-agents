import OMAStatements.S_mo_148548_c2

namespace OMA.S_mo_148548_c2_proof

open OMA.S_mo_148548_c2

lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

lemma mem_ball_zero_one_iff {z : ℂ} :
    z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ < 1 := by
  simp [Metric.mem_ball, dist_zero_right]

lemma mid_radius_bounds {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ < (1 + ‖z‖) / 2 ∧ (1 + ‖z‖) / 2 < 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_one_iff.mp hz
  constructor <;> linarith

lemma hasSum_taylorCoeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => taylorCoeff f n * z ^ n) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  have hfun : (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0) =
      (fun n : ℕ => taylorCoeff f n * z ^ n) := by
    ext n
    simp only [taylorCoeff, smul_eq_mul, sub_zero, div_eq_mul_inv]
    ring
  rwa [hfun] at h

lemma summable_norm_taylorCoeff_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => ‖taylorCoeff f n‖ * ρ ^ n) := by
  set r : ℝ := (ρ + 1) / 2
  have hρr : ρ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt hρ0 hρr
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_one_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr1
  have hsum : Summable (fun n : ℕ => taylorCoeff f n * (r : ℂ) ^ n) :=
    (hasSum_taylorCoeff hf hr_mem).summable
  have hlim : Filter.Tendsto (fun n : ℕ => ‖taylorCoeff f n * (r : ℂ) ^ n‖)
      Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  have hq0 : 0 ≤ ρ / r := div_nonneg hρ0 hr0.le
  have hq1 : ρ / r < 1 := (div_lt_one hr0).mpr hρr
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 n))
    (fun n => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
  have hbound : ‖taylorCoeff f n * (r : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
  have hnorm : ‖taylorCoeff f n * (r : ℂ) ^ n‖ = ‖taylorCoeff f n‖ * r ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hmul : ‖taylorCoeff f n‖ * ρ ^ n =
      ‖taylorCoeff f n * (r : ℂ) ^ n‖ * (ρ / r) ^ n := by
    rw [hnorm, div_pow ρ r]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr0.ne'
    calc
      ‖taylorCoeff f n‖ * ρ ^ n = ‖taylorCoeff f n‖ * (r ^ n * ρ ^ n / r ^ n) := by
        rw [mul_div_cancel_left₀ _ hrn]
      _ = ‖taylorCoeff f n‖ * r ^ n * (ρ ^ n / r ^ n) := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hbound (pow_nonneg hq0 n)

lemma circleIntegral_div_pow_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
      circleIntegral (fun w => f w / w ^ (n + 1)) 0 r = taylorCoeff f n := by
  have hcl : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
    hf.mono (Metric.closedBall_subset_ball hr1)
  have hc := hcl.circleIntegral_one_div_sub_center_pow_smul hr0 n
  have hfun : (fun w : ℂ => (1 / (w - 0) ^ (n + 1)) • f w) =
      (fun w : ℂ => f w / w ^ (n + 1)) := by
    ext w
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hfun] at hc
  rw [hc, smul_eq_mul, taylorCoeff]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := two_pi_I_ne_zero
  field_simp [h2pi]

lemma circleMap_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_one_iff, norm_circleMap_zero, abs_of_pos hr0]
  exact hr1

lemma circleMap_ne_zero {r : ℝ} (hr0 : 0 < r) (θ : ℝ) :
    circleMap 0 r θ ≠ 0 := by
  intro h
  have hn : ‖circleMap 0 r θ‖ = r := by
    rw [norm_circleMap_zero, abs_of_pos hr0]
  rw [h, norm_zero] at hn
  linarith

lemma div_circleMap_mem_ball {z : ℂ} {r : ℝ} (hzr : ‖z‖ < r) (θ : ℝ) :
    z / circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  rw [mem_ball_zero_one_iff, norm_div, norm_circleMap_zero, abs_of_pos hr0]
  exact (div_lt_one hr0).mpr hzr

lemma hasSum_circleIntegral_hadamard (d : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => taylorCoeff f (n + d) * taylorCoeff g n * z ^ (n + d))
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
        circleIntegral (fun w => f w * (z / w) ^ d * g (z / w) / w) 0 r) := by
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  set ρ : ℝ := ‖z‖ / r
  have hρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg z) hr0.le
  have hρ1 : ρ < 1 := (div_lt_one hr0).mpr hzr
  have hfc : Continuous (fun θ : ℝ => f (circleMap 0 r θ)) :=
    hf.continuousOn.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_ball hr0 hr1)
  have hdc : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ) := by
    have hEq : (fun θ : ℝ => deriv (circleMap 0 r) θ) =
        (fun θ : ℝ => circleMap 0 r θ * Complex.I) := by
      ext θ; exact deriv_circleMap 0 r θ
    rw [hEq]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hcc : Continuous (fun θ : ℝ => circleMap 0 r θ) := continuous_circleMap 0 r
  have hsum_g : Summable (fun n : ℕ => ‖taylorCoeff g n‖ * ρ ^ n) :=
    summable_norm_taylorCoeff_mul_pow hg hρ0 hρ1
  have hterm : HasSum
      (fun n : ℕ =>
        circleIntegral
          (fun w => f w * (z / w) ^ d * (taylorCoeff g n * (z / w) ^ n) / w) 0 r)
      (circleIntegral (fun w => f w * (z / w) ^ d * g (z / w) / w) 0 r) := by
    simp only [circleIntegral, smul_eq_mul]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ => ‖f (circleMap 0 r θ)‖ * ρ ^ d * (‖taylorCoeff g n‖ * ρ ^ n))
      (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · have hcont : Continuous (fun θ : ℝ =>
          deriv (circleMap 0 r) θ *
            (f (circleMap 0 r θ) * (z / circleMap 0 r θ) ^ d *
              (taylorCoeff g n * (z / circleMap 0 r θ) ^ n) / circleMap 0 r θ)) := by
        refine hdc.mul (Continuous.div ?_ hcc (circleMap_ne_zero hr0))
        refine (hfc.mul ((continuous_const.div hcc (circleMap_ne_zero hr0)).pow d)).mul ?_
        exact continuous_const.mul ((continuous_const.div hcc (circleMap_ne_zero hr0)).pow n)
      exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
      have hnd : ‖deriv (circleMap 0 r) θ‖ = r := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, hnc]
      have hdiv : ‖z / circleMap 0 r θ‖ = ρ := by rw [norm_div, hnc]
      have heq : ‖deriv (circleMap 0 r) θ *
          (f (circleMap 0 r θ) * (z / circleMap 0 r θ) ^ d *
            (taylorCoeff g n * (z / circleMap 0 r θ) ^ n) / circleMap 0 r θ)‖ =
          ‖f (circleMap 0 r θ)‖ * ρ ^ d * (‖taylorCoeff g n‖ * ρ ^ n) := by
        rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
          hnd, hnc, hdiv]
        field_simp [hr0.ne']
      exact heq.le
    · exact Filter.Eventually.of_forall fun θ _ => hsum_g.mul_left _
    · have htsum : (fun θ : ℝ =>
          ∑' n : ℕ, ‖f (circleMap 0 r θ)‖ * ρ ^ d * (‖taylorCoeff g n‖ * ρ ^ n)) =
          (fun θ : ℝ =>
            ‖f (circleMap 0 r θ)‖ * ρ ^ d * ∑' n : ℕ, ‖taylorCoeff g n‖ * ρ ^ n) := by
        ext θ
        exact tsum_mul_left
      rw [htsum]
      exact ((hfc.norm.mul continuous_const).mul continuous_const).intervalIntegrable _ _
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      have hgs : HasSum (fun n : ℕ => taylorCoeff g n * (z / circleMap 0 r θ) ^ n)
          (g (z / circleMap 0 r θ)) :=
        hasSum_taylorCoeff hg (div_circleMap_mem_ball hzr θ)
      have h1 := ((hgs.mul_left (f (circleMap 0 r θ) * (z / circleMap 0 r θ) ^ d)).mul_right
        (circleMap 0 r θ)⁻¹).mul_left (deriv (circleMap 0 r) θ)
      simpa only [div_eq_mul_inv] using h1
  have hscaled := hterm.mul_left ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)
  have hfun : (fun n : ℕ =>
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
        circleIntegral
          (fun w => f w * (z / w) ^ d * (taylorCoeff g n * (z / w) ^ n) / w) 0 r) =
      (fun n : ℕ => taylorCoeff f (n + d) * taylorCoeff g n * z ^ (n + d)) := by
    ext n
    have hcongr : circleIntegral
        (fun w => f w * (z / w) ^ d * (taylorCoeff g n * (z / w) ^ n) / w) 0 r =
        circleIntegral
          (fun w => (taylorCoeff g n * z ^ (n + d)) * (f w / w ^ (n + d + 1))) 0 r := by
      refine circleIntegral.integral_congr hr0.le fun w hw => ?_
      have hw_ne : w ≠ 0 := by
        intro h0
        have hn : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
        rw [h0, norm_zero] at hn
        linarith
      have hpow : (z / w) ^ d * (z / w) ^ n = z ^ (n + d) / w ^ (n + d) := by
        rw [← pow_add, add_comm d n, div_pow]
      calc
        f w * (z / w) ^ d * (taylorCoeff g n * (z / w) ^ n) / w
            = f w * taylorCoeff g n * ((z / w) ^ d * (z / w) ^ n) / w := by ring
        _ = f w * taylorCoeff g n * (z ^ (n + d) / w ^ (n + d)) / w := by rw [hpow]
        _ = (taylorCoeff g n * z ^ (n + d)) * (f w / w ^ (n + d + 1)) := by
              rw [pow_succ]
              field_simp [hw_ne]
    rw [hcongr, circleIntegral.integral_const_mul]
    have hc := circleIntegral_div_pow_succ hf hr0 hr1 (n + d)
    calc
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
          ((taylorCoeff g n * z ^ (n + d)) *
            circleIntegral (fun w => f w / w ^ (n + d + 1)) 0 r)
          = (taylorCoeff g n * z ^ (n + d)) *
              (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
                circleIntegral (fun w => f w / w ^ (n + d + 1)) 0 r) := by ring
      _ = (taylorCoeff g n * z ^ (n + d)) * taylorCoeff f (n + d) := by rw [hc]
      _ = taylorCoeff f (n + d) * taylorCoeff g n * z ^ (n + d) := by ring
  rwa [hfun] at hscaled

lemma hasSum_hadamardStarOp (d : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => taylorCoeff f (n + d) * taylorCoeff g n * z ^ (n + d))
      (hadamardStarOp d f g z) := by
  obtain ⟨h1, h2⟩ := mid_radius_bounds hz
  exact hasSum_circleIntegral_hadamard d hf hg h1 h2

lemma hadamardStarOp_radius_indep (d : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hzr : ‖z‖ < r) (hr1 : r < 1) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
      circleIntegral (fun w => f w * (z / w) ^ d * g (z / w) / w) 0 r =
    hadamardStarOp d f g z :=
  (hasSum_circleIntegral_hadamard d hf hg hzr hr1).unique (hasSum_hadamardStarOp d hf hg hz)

lemma hadamardStarOp_double_circleIntegral (d : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (_hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (hzr : ‖z‖ < r₁ * r₂) :
    (-(4 * (Real.pi : ℂ) ^ 2)⁻¹) *
      circleIntegral
        (fun u => circleIntegral (fun v => f u * (v ^ d * g v) / (u * v - z)) 0 r₂)
        0 r₁ =
    hadamardStarOp d f g z := by
  have hzr₁ : ‖z‖ < r₁ := lt_of_lt_of_le hzr (mul_le_of_le_one_right hr₁0.le hr₂1.le)
  have hgd : DifferentiableOn ℂ (fun v : ℂ => v ^ d * g v) (Metric.closedBall 0 r₂) := by
    refine ((differentiable_id.pow d).differentiableOn.mul hg).mono ?_
    exact Metric.closedBall_subset_ball hr₂1
  have hinner : ∀ u ∈ Metric.sphere (0 : ℂ) r₁,
      circleIntegral (fun v => f u * (v ^ d * g v) / (u * v - z)) 0 r₂ =
      (2 * (Real.pi : ℂ) * Complex.I) * (f u * (z / u) ^ d * g (z / u) / u) := by
    intro u hu
    have hnu : ‖u‖ = r₁ := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnu
      linarith
    have hzu : z / u ∈ Metric.ball (0 : ℂ) r₂ := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, hnu]
      exact (div_lt_iff₀ hr₁0).mpr (by simpa [mul_comm] using hzr)
    have hc := hgd.circleIntegral_sub_inv_smul hzu
    have hrew : (fun v : ℂ => f u * (v ^ d * g v) / (u * v - z)) =
        (fun v : ℂ => (f u / u) * ((v - z / u)⁻¹ • (v ^ d * g v))) := by
      ext v
      have hsub : u * (v - z / u) = u * v - z := by
        rw [mul_sub, mul_div_cancel₀ _ hu_ne]
      rw [smul_eq_mul, ← hsub, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hrew, circleIntegral.integral_const_mul, hc, smul_eq_mul]
    ring
  rw [circleIntegral.integral_congr hr₁0.le hinner, circleIntegral.integral_const_mul]
  have hconst : (-(4 * (Real.pi : ℂ) ^ 2)⁻¹) * (2 * (Real.pi : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := two_pi_I_ne_zero
    have h4pi : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)
    field_simp [hpi, h2pi, h4pi]
    ring_nf
    simp [Complex.I_sq]
  rw [← mul_assoc, hconst]
  exact hadamardStarOp_radius_indep d hf hg hz hzr₁ hr₁1

lemma differentiableOn_hadamardStarOp (d : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (hadamardStarOp d f g) (Metric.ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_one_iff.mp hz
  obtain ⟨ρ, hzρ, hρ1⟩ := exists_between hz1
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg z) hzρ
  obtain ⟨r₁, hρr₁, hr₁1⟩ := exists_between hρ1
  have hr₁0 : 0 < r₁ := lt_trans hρ0 hρr₁
  have hq0 : 0 ≤ ρ / r₁ := div_nonneg hρ0.le hr₁0.le
  have hq1 : ρ / r₁ < 1 := (div_lt_one hr₁0).mpr hρr₁
  have hsum_f : Summable (fun k : ℕ => ‖taylorCoeff f k‖ * r₁ ^ k) :=
    summable_norm_taylorCoeff_mul_pow hf hr₁0.le hr₁1
  have hsum_g : Summable (fun n : ℕ => ‖taylorCoeff g n‖ * (ρ / r₁) ^ n) :=
    summable_norm_taylorCoeff_mul_pow hg hq0 hq1
  set M : ℝ := (∑' k : ℕ, ‖taylorCoeff f k‖ * r₁ ^ k) * (ρ / r₁) ^ d
  have htsum_diff : DifferentiableOn ℂ
      (fun w : ℂ => ∑' n : ℕ, taylorCoeff f (n + d) * taylorCoeff g n * w ^ (n + d))
      (Metric.ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hsum_g.mul_left M)
      (fun n => (differentiable_const _ |>.mul (differentiable_id.pow (n + d))).differentiableOn)
      Metric.isOpen_ball (fun n w hw => ?_)
    have hwρ : ‖w‖ ≤ ρ := (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < ρ).le
    have hf_le : ‖taylorCoeff f (n + d)‖ * r₁ ^ (n + d) ≤
        ∑' k : ℕ, ‖taylorCoeff f k‖ * r₁ ^ k :=
      hsum_f.le_tsum (n + d) (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr₁0.le k))
    have h1 : ‖taylorCoeff f (n + d) * taylorCoeff g n * w ^ (n + d)‖ ≤
        ‖taylorCoeff f (n + d)‖ * ‖taylorCoeff g n‖ * ρ ^ (n + d) := by
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwρ (n + d))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h2 : ‖taylorCoeff f (n + d)‖ * ‖taylorCoeff g n‖ * ρ ^ (n + d) =
        (‖taylorCoeff f (n + d)‖ * r₁ ^ (n + d)) * (ρ / r₁) ^ d *
          (‖taylorCoeff g n‖ * (ρ / r₁) ^ n) := by
      rw [div_pow, div_pow, pow_add r₁ n d, pow_add ρ n d]
      field_simp [hr₁0.ne']
    rw [h2] at h1
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf_le (pow_nonneg hq0 d))
      (mul_nonneg (norm_nonneg _) (pow_nonneg hq0 n))
  have hsub : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball hρ1.le
  have hcongr : DifferentiableOn ℂ (hadamardStarOp d f g) (Metric.ball 0 ρ) := by
    refine htsum_diff.congr fun w hw => ?_
    exact (hasSum_hadamardStarOp d hf hg (hsub hw)).tsum_eq.symm
  have hz_mem : z ∈ Metric.ball (0 : ℂ) ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using hzρ
  exact (hcongr.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)).differentiableWithinAt

lemma circleIntegrable_hadamard_integrand (d : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    CircleIntegrable (fun w => f w * (z / w) ^ d * g (z / w) / w) 0 ((1 + ‖z‖) / 2) := by
  obtain ⟨hzr, hr1⟩ := mid_radius_bounds hz
  have hr0 : 0 < (1 + ‖z‖) / 2 := lt_of_le_of_lt (norm_nonneg z) hzr
  have hsub : Metric.sphere (0 : ℂ) ((1 + ‖z‖) / 2) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_one_iff]
    have hnw : ‖w‖ = (1 + ‖z‖) / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    linarith
  have hw_ne : ∀ w ∈ Metric.sphere (0 : ℂ) ((1 + ‖z‖) / 2), w ≠ 0 := by
    intro w hw h0
    have hnw : ‖w‖ = (1 + ‖z‖) / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [h0, norm_zero] at hnw
    linarith
  have hzw_maps : Set.MapsTo (fun w : ℂ => z / w)
      (Metric.sphere (0 : ℂ) ((1 + ‖z‖) / 2)) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    rw [mem_ball_zero_one_iff, norm_div]
    have hnw : ‖w‖ = (1 + ‖z‖) / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [hnw]
    exact (div_lt_one hr0).mpr hzr
  have hcont_div : ContinuousOn (fun w : ℂ => z / w) (Metric.sphere 0 ((1 + ‖z‖) / 2)) :=
    continuousOn_const.div continuousOn_id hw_ne
  have hcont : ContinuousOn (fun w : ℂ => f w * (z / w) ^ d * g (z / w) / w)
      (Metric.sphere 0 ((1 + ‖z‖) / 2)) := by
    refine (((hf.continuousOn.mono hsub).mul (hcont_div.pow d)).mul
      (hg.continuousOn.comp hcont_div hzw_maps)).div continuousOn_id hw_ne
  exact hcont.circleIntegrable hr0.le

lemma hadamardStarOp_linear_left (d : ℕ) {f₁ f₂ g : ℂ → ℂ} (α β : ℂ)
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardStarOp d (fun w => α * f₁ w + β * f₂ w) g z =
      α * hadamardStarOp d f₁ g z + β * hadamardStarOp d f₂ g z := by
  have hi₁ : CircleIntegrable (fun w => α * f₁ w * (z / w) ^ d * g (z / w) / w) 0
      ((1 + ‖z‖) / 2) :=
    circleIntegrable_hadamard_integrand d (f := fun w => α * f₁ w)
      ((differentiableOn_const α).mul hf₁) hg hz
  have hi₂ : CircleIntegrable (fun w => β * f₂ w * (z / w) ^ d * g (z / w) / w) 0
      ((1 + ‖z‖) / 2) :=
    circleIntegrable_hadamard_integrand d (f := fun w => β * f₂ w)
      ((differentiableOn_const β).mul hf₂) hg hz
  unfold hadamardStarOp
  have hfun : (fun w => (α * f₁ w + β * f₂ w) * (z / w) ^ d * g (z / w) / w) =
      (fun w => α * f₁ w * (z / w) ^ d * g (z / w) / w +
        β * f₂ w * (z / w) ^ d * g (z / w) / w) := by
    ext w; ring
  have h1 : (fun w => α * f₁ w * (z / w) ^ d * g (z / w) / w) =
      (fun w => α * (f₁ w * (z / w) ^ d * g (z / w) / w)) := by
    ext w; ring
  have h2 : (fun w => β * f₂ w * (z / w) ^ d * g (z / w) / w) =
      (fun w => β * (f₂ w * (z / w) ^ d * g (z / w) / w)) := by
    ext w; ring
  rw [hfun, circleIntegral.integral_add hi₁ hi₂, h1, h2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  ring

lemma hadamardStarOp_linear_right (d : ℕ) {f g₁ g₂ : ℂ → ℂ} (α β : ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg₁ : DifferentiableOn ℂ g₁ (Metric.ball 0 1))
    (hg₂ : DifferentiableOn ℂ g₂ (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardStarOp d f (fun w => α * g₁ w + β * g₂ w) z =
      α * hadamardStarOp d f g₁ z + β * hadamardStarOp d f g₂ z := by
  have hi₁ : CircleIntegrable (fun w => f w * (z / w) ^ d * (α * g₁ (z / w)) / w) 0
      ((1 + ‖z‖) / 2) :=
    circleIntegrable_hadamard_integrand d (g := fun w => α * g₁ w)
      hf ((differentiableOn_const α).mul hg₁) hz
  have hi₂ : CircleIntegrable (fun w => f w * (z / w) ^ d * (β * g₂ (z / w)) / w) 0
      ((1 + ‖z‖) / 2) :=
    circleIntegrable_hadamard_integrand d (g := fun w => β * g₂ w)
      hf ((differentiableOn_const β).mul hg₂) hz
  unfold hadamardStarOp
  have hfun : (fun w => f w * (z / w) ^ d * (α * g₁ (z / w) + β * g₂ (z / w)) / w) =
      (fun w => f w * (z / w) ^ d * (α * g₁ (z / w)) / w +
        f w * (z / w) ^ d * (β * g₂ (z / w)) / w) := by
    ext w; ring
  have h1 : (fun w => f w * (z / w) ^ d * (α * g₁ (z / w)) / w) =
      (fun w => α * (f w * (z / w) ^ d * g₁ (z / w) / w)) := by
    ext w; ring
  have h2 : (fun w => f w * (z / w) ^ d * (β * g₂ (z / w)) / w) =
      (fun w => β * (f w * (z / w) ^ d * g₂ (z / w) / w)) := by
    ext w; ring
  rw [hfun, circleIntegral.integral_add hi₁ hi₂, h1, h2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  ring

lemma hasSum_hadamardStarOp_shift (d : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg0 : g 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ => taylorCoeff f (m + d + 1) * taylorCoeff g (m + 1) * z ^ (m + d + 1))
      (hadamardStarOp d f g z) := by
  have h := hasSum_hadamardStarOp d hf hg hz
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ =>
      taylorCoeff f (n + d) * taylorCoeff g n * z ^ (n + d)) 1).mpr h
  have h0 : taylorCoeff g 0 = 0 := by simp [taylorCoeff, hg0]
  simp only [Finset.sum_range_one, zero_add, h0, mul_zero, zero_mul, sub_zero] at hshift
  have hfun : (fun m : ℕ =>
      taylorCoeff f (m + 1 + d) * taylorCoeff g (m + 1) * z ^ (m + 1 + d)) =
      (fun m : ℕ => taylorCoeff f (m + d + 1) * taylorCoeff g (m + 1) * z ^ (m + d + 1)) := by
    ext m
    have hexp : m + 1 + d = m + d + 1 := by omega
    rw [hexp]
  rwa [hfun] at hshift

lemma hasDerivAt_schwarzConj {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (schwarzConj f) (star (deriv f (star z))) z := by
  have hsz : star z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_one_iff, norm_star]
    exact mem_ball_zero_one_iff.mp hz
  have hd : HasDerivAt f (deriv f (star z)) (star z) :=
    (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hsz)).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  have hstar_cont : Continuous (fun w : ℂ => star w) := continuous_star
  have hmap : Filter.Tendsto (fun t : ℂ => star t) (nhdsWithin 0 ({0}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [star_zero] using (hstar_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      exact fun h => ht (by simpa using congrArg star h)
  have hcomp := (hstar_cont.tendsto (deriv f (star z))).comp (hd.comp hmap)
  refine hcomp.congr fun t => ?_
  simp only [Function.comp_apply, smul_eq_mul, schwarzConj, star_mul', star_inv₀,
    star_sub, star_add, star_star]

lemma differentiableOn_schwarzConj {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (schwarzConj f) (Metric.ball 0 1) :=
  fun _ hz => (hasDerivAt_schwarzConj hf hz).differentiableAt.differentiableWithinAt

lemma iteratedDeriv_schwarzConj :
    ∀ (n : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv n (schwarzConj f) z = schwarzConj (iteratedDeriv n f) z
  | 0, _, _, _, _ => by simp [iteratedDeriv_zero]
  | n + 1, f, hf, z, hz => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have heq : Set.EqOn (deriv (schwarzConj f)) (schwarzConj (deriv f)) (Metric.ball 0 1) := by
      intro w hw
      exact (hasDerivAt_schwarzConj hf hw).deriv
    rw [heq.iteratedDeriv_of_isOpen Metric.isOpen_ball n hz]
    exact iteratedDeriv_schwarzConj n (hf.deriv Metric.isOpen_ball) z hz

lemma taylorCoeff_schwarzConj {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeff (schwarzConj f) n = star (taylorCoeff f n) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hid := iteratedDeriv_schwarzConj n hf 0 h0
  simp only [schwarzConj, star_zero] at hid
  simp only [taylorCoeff, hid, star_div₀, star_natCast]

lemma taylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (fun w => c * f w) n = c * taylorCoeff f n := by
  simp only [taylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]

lemma zpow_sub_two_mul_sq (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (lam : ℂ) ^ ((d : ℤ) - 2) * (lam : ℂ) ^ (2 : ℕ) = (lam : ℂ) ^ d := by
  have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  rw [← zpow_natCast (lam : ℂ) 2, ← zpow_add₀ hne]
  have he : ((d : ℤ) - 2) + (2 : ℕ) = (d : ℤ) := by omega
  rw [he, zpow_natCast]

lemma hasSum_scaled_schwarzConj (d : ℕ) {f₀ : ℂ → ℂ} {lam : ℝ}
    (hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1)) (hf₀0 : f₀ 0 = 0) (hlam : 0 < lam)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let f : ℂ → ℂ := fun w => (lam : ℂ) * f₀ w
    HasSum
      (fun m : ℕ =>
        ((lam : ℂ) ^ 2) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
          z ^ (m + d + 1))
      (hadamardStarOp d f (schwarzConj f) z) ∧
    HasSum
      (fun m : ℕ =>
        ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
          z ^ (m + d + 1))
      (((lam : ℂ) ^ ((d : ℤ) - 2)) * hadamardStarOp d f (schwarzConj f) z) := by
  intro f
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (differentiableOn_const (lam : ℂ)).mul hf₀
  have hsf : DifferentiableOn ℂ (schwarzConj f) (Metric.ball 0 1) :=
    differentiableOn_schwarzConj hf
  have hsf0 : schwarzConj f 0 = 0 := by
    simp [f, schwarzConj, hf₀0]
  have hbase := hasSum_hadamardStarOp_shift d hf hsf hsf0 hz
  have hstar_lam : star (lam : ℂ) = (lam : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq : HasSum
      (fun m : ℕ =>
        ((lam : ℂ) ^ 2) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
          z ^ (m + d + 1))
      (hadamardStarOp d f (schwarzConj f) z) := by
    have hfun : (fun m : ℕ =>
        taylorCoeff f (m + d + 1) * taylorCoeff (schwarzConj f) (m + 1) * z ^ (m + d + 1)) =
        (fun m : ℕ =>
          ((lam : ℂ) ^ 2) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
            z ^ (m + d + 1)) := by
      ext m
      rw [taylorCoeff_schwarzConj hf, taylorCoeff_const_mul, taylorCoeff_const_mul,
        star_mul', hstar_lam]
      ring
    rwa [hfun] at hbase
  refine ⟨hsq, ?_⟩
  have hmul := hsq.mul_left ((lam : ℂ) ^ ((d : ℤ) - 2))
  have hfun2 : (fun m : ℕ =>
      ((lam : ℂ) ^ ((d : ℤ) - 2)) *
        (((lam : ℂ) ^ 2) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
          z ^ (m + d + 1))) =
      (fun m : ℕ =>
        ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
          z ^ (m + d + 1)) := by
    ext m
    have hpow := zpow_sub_two_mul_sq d hlam
    calc
      (lam : ℂ) ^ ((d : ℤ) - 2) *
          ((lam : ℂ) ^ 2 * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
            z ^ (m + d + 1))
          = ((lam : ℂ) ^ ((d : ℤ) - 2) * (lam : ℂ) ^ 2) *
              taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) * z ^ (m + d + 1) := by
            ring
      _ = (lam : ℂ) ^ d * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
            z ^ (m + d + 1) := by
            rw [hpow]
  rwa [hfun2] at hmul

lemma taylorCoeff_testPoly (d k : ℕ) :
    taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) k =
      (if k = 1 then 1 else 0) + (if k = d + 1 then 1 else 0) := by
  unfold taylorCoeff
  have hadd : iteratedDeriv k (fun w : ℂ => w + w ^ (d + 1)) 0 =
      iteratedDeriv k (fun w : ℂ => w) 0 + iteratedDeriv k (fun w : ℂ => w ^ (d + 1)) 0 :=
    iteratedDeriv_fun_add contDiffAt_id (contDiffAt_id.pow (d + 1))
  rw [hadd, iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero, add_div]
  congr 1
  · split_ifs with hk
    · subst hk; simp
    · simp
  · split_ifs with hk
    · subst hk
      have hne : ((d + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact div_self hne
    · simp

lemma hasSum_testPoly_series {d : ℕ} (hd : 1 ≤ d) (c z : ℂ) :
    HasSum
      (fun m : ℕ =>
        c * taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (m + d + 1) *
          star (taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (m + 1)) * z ^ (m + d + 1))
      (c * z ^ (d + 1)) := by
  have hsingle : HasSum
      (fun m : ℕ =>
        c * taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (m + d + 1) *
          star (taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (m + 1)) * z ^ (m + d + 1))
      (c * taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (0 + d + 1) *
        star (taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (0 + 1)) * z ^ (0 + d + 1)) := by
    refine hasSum_single 0 fun m hm => ?_
    rw [taylorCoeff_testPoly d (m + d + 1)]
    have h1 : m + d + 1 ≠ 1 := by omega
    have h2 : m + d + 1 ≠ d + 1 := by omega
    rw [if_neg h1, if_neg h2]
    ring
  have hval : c * taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (0 + d + 1) *
      star (taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (0 + 1)) * z ^ (0 + d + 1) =
      c * z ^ (d + 1) := by
    rw [taylorCoeff_testPoly d (0 + d + 1), taylorCoeff_testPoly d (0 + 1)]
    have h1 : 0 + d + 1 ≠ 1 := by omega
    have h2 : 0 + d + 1 = d + 1 := by omega
    have h3 : (0 : ℕ) + 1 ≠ d + 1 := by omega
    rw [if_neg h1, if_pos h2, if_pos (by rfl : (0 : ℕ) + 1 = 1), if_neg h3]
    simp
  rwa [hval] at hsingle

lemma deriv_testPoly_zero {d : ℕ} (hd : 1 ≤ d) :
    deriv (fun w : ℂ => w + w ^ (d + 1)) 0 = 1 := by
  have h1 : HasDerivAt (fun w : ℂ => w) 1 (0 : ℂ) := hasDerivAt_id 0
  have h2 : HasDerivAt (fun w : ℂ => w ^ (d + 1)) ((d + 1 : ℂ) * (0 : ℂ) ^ d) (0 : ℂ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (d + 1) (0 : ℂ))
  have h0 : (0 : ℂ) ^ d = 0 := zero_pow (by omega)
  rw [h0, mul_zero] at h2
  simpa using (h1.add h2).deriv

lemma scaling_obstruction (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≠ 2) :
    ¬ ∃ op : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ),
      (∀ (μ : ℝ), 0 < μ → ∀ (f g : ℂ → ℂ),
        DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        f 0 = 0 → g 0 = 0 →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          op (fun w => (μ : ℂ) * f w) g z = (μ : ℂ) * op f g z ∧
          op f (fun w => (μ : ℂ) * g w) z = (μ : ℂ) * op f g z) ∧
      (∀ (f₀ : ℂ → ℂ) (lam : ℝ),
        DifferentiableOn ℂ f₀ (Metric.ball 0 1) → f₀ 0 = 0 → deriv f₀ 0 = 1 → 0 < lam →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          HasSum
            (fun m : ℕ =>
              ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
                z ^ (m + d + 1))
            (op (fun w => (lam : ℂ) * f₀ w) (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z)) := by
  rintro ⟨op, hhom, hspec⟩
  set f₀ : ℂ → ℂ := fun w => w + w ^ (d + 1)
  have hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1) :=
    (differentiable_id.add (differentiable_id.pow (d + 1))).differentiableOn
  have hf₀0 : f₀ 0 = 0 := by simp [f₀]
  have hderiv0 : deriv f₀ 0 = 1 := deriv_testPoly_zero hd1
  have hsf₀ : DifferentiableOn ℂ (schwarzConj f₀) (Metric.ball 0 1) :=
    differentiableOn_schwarzConj hf₀
  have hsf₀0 : schwarzConj f₀ 0 = 0 := by simp [schwarzConj, hf₀0]
  have h2sf₀ : DifferentiableOn ℂ (fun w => ((2 : ℝ) : ℂ) * schwarzConj f₀ w) (Metric.ball 0 1) :=
    (differentiableOn_const _).mul hsf₀
  have h2sf₀0 : ((2 : ℝ) : ℂ) * schwarzConj f₀ 0 = 0 := by simp [hsf₀0]
  set z : ℂ := (1 / 2 : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_one_iff]
    dsimp [z]
    norm_num
  have h1 := hspec f₀ 1 hf₀ hf₀0 hderiv0 one_pos z hz
  have h1_val : op f₀ (schwarzConj f₀) z = z ^ (d + 1) := by
    have hfun : (fun w : ℂ => ((1 : ℝ) : ℂ) * f₀ w) = f₀ := by
      ext w; simp
    rw [hfun] at h1
    have hpoly := hasSum_testPoly_series hd1 (((1 : ℝ) : ℂ) ^ d) z
    have heq := h1.unique hpoly
    simpa using heq
  have h2 := hspec f₀ 2 hf₀ hf₀0 hderiv0 (by norm_num : (0 : ℝ) < 2) z hz
  have h2_val : op (fun w => ((2 : ℝ) : ℂ) * f₀ w)
      (schwarzConj (fun w => ((2 : ℝ) : ℂ) * f₀ w)) z = (2 : ℂ) ^ d * z ^ (d + 1) := by
    have hpoly := hasSum_testPoly_series hd1 (((2 : ℝ) : ℂ) ^ d) z
    simpa using h2.unique hpoly
  have hschwarz2 : schwarzConj (fun w => ((2 : ℝ) : ℂ) * f₀ w) =
      (fun w => ((2 : ℝ) : ℂ) * schwarzConj f₀ w) := by
    ext w
    simp [schwarzConj]
  have h2_hom : op (fun w => ((2 : ℝ) : ℂ) * f₀ w)
      (schwarzConj (fun w => ((2 : ℝ) : ℂ) * f₀ w)) z =
      (2 : ℂ) * ((2 : ℂ) * op f₀ (schwarzConj f₀) z) := by
    rw [hschwarz2]
    have hL := (hhom 2 (by norm_num : (0 : ℝ) < 2) f₀
      (fun w => ((2 : ℝ) : ℂ) * schwarzConj f₀ w) hf₀ h2sf₀ hf₀0 h2sf₀0 z hz).left
    have hR := (hhom 2 (by norm_num : (0 : ℝ) < 2) f₀ (schwarzConj f₀)
      hf₀ hsf₀ hf₀0 hsf₀0 z hz).right
    rw [hL, hR]
    norm_num
  have hpow_eq : (2 : ℂ) ^ d * z ^ (d + 1) = (4 : ℂ) * z ^ (d + 1) := by
    calc
      (2 : ℂ) ^ d * z ^ (d + 1)
          = op (fun w => ((2 : ℝ) : ℂ) * f₀ w)
              (schwarzConj (fun w => ((2 : ℝ) : ℂ) * f₀ w)) z := h2_val.symm
      _ = (2 : ℂ) * ((2 : ℂ) * op f₀ (schwarzConj f₀) z) := h2_hom
      _ = (2 : ℂ) * ((2 : ℂ) * z ^ (d + 1)) := by rw [h1_val]
      _ = (4 : ℂ) * z ^ (d + 1) := by ring
  have hzp : z ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) (by dsimp [z]; norm_num)
  have h2d : (2 : ℂ) ^ d = (4 : ℂ) := mul_right_cancel₀ hzp hpow_eq
  have hnat : (2 : ℕ) ^ d = (2 : ℕ) ^ 2 := by
    have hcast : (((2 : ℕ) ^ d : ℕ) : ℂ) = (((2 : ℕ) ^ 2 : ℕ) : ℂ) := by
      push_cast
      exact h2d
    exact Nat.cast_injective hcast
  have hd_eq : d = 2 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat
  exact hd2 hd_eq


lemma no_operation_without_normalisation (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≠ 2) :
    ¬ ∃ op : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ),
      ∀ (f₀ : ℂ → ℂ) (lam : ℝ),
        DifferentiableOn ℂ f₀ (Metric.ball 0 1) → f₀ 0 = 0 → 0 < lam →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          HasSum
            (fun m : ℕ =>
              ((lam : ℂ) ^ d) * taylorCoeff f₀ (m + d + 1) * star (taylorCoeff f₀ (m + 1)) *
                z ^ (m + d + 1))
            (op (fun w => (lam : ℂ) * f₀ w) (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z) := by
  rintro ⟨op, hspec⟩
  set f₀ : ℂ → ℂ := fun w => w + w ^ (d + 1) with hf₀def
  have hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1) :=
    (differentiable_id.add (differentiable_id.pow (d + 1))).differentiableOn
  have hf₀0 : f₀ 0 = 0 := by simp [f₀]
  set f₁ : ℂ → ℂ := fun w => ((2 : ℝ) : ℂ) * f₀ w with hf₁def
  have hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1) := (differentiableOn_const _).mul hf₀
  have hf₁0 : f₁ 0 = 0 := by simp [f₁, hf₀0]
  set z : ℂ := (1 / 2 : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_one_iff]
    dsimp [z]
    norm_num
  -- the function 2 f₀ read with lambda = 2 and coefficients of f₀
  have hA := hspec f₀ 2 hf₀ hf₀0 (by norm_num) z hz
  have hA_val : op f₁ (schwarzConj f₁) z = (2 : ℂ) ^ d * z ^ (d + 1) := by
    have hpoly := hasSum_testPoly_series hd1 (((2 : ℝ) : ℂ) ^ d) z
    rw [hf₁def]
    simpa using hA.unique hpoly
  -- the same function read with lambda = 1 and coefficients of 2 f₀
  have hB := hspec f₁ 1 hf₁ hf₁0 one_pos z hz
  have hfun : (fun w : ℂ => ((1 : ℝ) : ℂ) * f₁ w) = f₁ := by
    ext w; simp
  rw [hfun] at hB
  have hterms :
      (fun m : ℕ =>
        ((1 : ℝ) : ℂ) ^ d * taylorCoeff f₁ (m + d + 1) * star (taylorCoeff f₁ (m + 1)) *
          z ^ (m + d + 1)) =
      (fun m : ℕ =>
        (4 : ℂ) * taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (m + d + 1) *
          star (taylorCoeff (fun w : ℂ => w + w ^ (d + 1)) (m + 1)) * z ^ (m + d + 1)) := by
    ext m
    rw [hf₁def, taylorCoeff_const_mul, taylorCoeff_const_mul, star_mul]
    have h2 : star (((2 : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) := Complex.conj_ofReal 2
    rw [h2]
    simp only [Complex.ofReal_one, one_pow, one_mul, hf₀def]
    push_cast
    ring
  rw [hterms] at hB
  have hB_val : op f₁ (schwarzConj f₁) z = (4 : ℂ) * z ^ (d + 1) :=
    hB.unique (hasSum_testPoly_series hd1 4 z)
  have hpow_eq : (2 : ℂ) ^ d * z ^ (d + 1) = (4 : ℂ) * z ^ (d + 1) := by
    rw [← hA_val, hB_val]
  have hzp : z ^ (d + 1) ≠ 0 := pow_ne_zero (d + 1) (by dsimp [z]; norm_num)
  have h2d : (2 : ℂ) ^ d = (4 : ℂ) := mul_right_cancel₀ hzp hpow_eq
  have hnat : (2 : ℕ) ^ d = (2 : ℕ) ^ 2 := by
    have hcast : (((2 : ℕ) ^ d : ℕ) : ℂ) = (((2 : ℕ) ^ 2 : ℕ) : ℂ) := by
      push_cast
      exact h2d
    exact Nat.cast_injective hcast
  exact hd2 (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat)

end OMA.S_mo_148548_c2_proof

open OMA.S_mo_148548_c2 OMA.S_mo_148548_c2_proof in
theorem OMA.solution : type_of% @OMA.S_mo_148548_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d f g hf hg z hz
    refine ⟨?_, ?_, ?_⟩
    · intro r hzr hr1
      exact hadamardStarOp_radius_indep d hf hg hz hzr hr1
    · intro r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 hzr
      exact hadamardStarOp_double_circleIntegral d hf hg hz hr₁0 hr₁1 hr₂0 hr₂1 hzr
    · simp [hadamardStarOp, mul_assoc]
  · intro d f g hf hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact differentiableOn_hadamardStarOp d hf hg
    · intro f₂ α β hf₂ z hz
      exact hadamardStarOp_linear_left d α β hf hf₂ hg hz
    · intro g₂ α β hg₂ z hz
      exact hadamardStarOp_linear_right d α β hf hg hg₂ hz
    · intro hg0 z hz
      exact hasSum_hadamardStarOp_shift d hf hg hg0 hz
  · intro d f₀ lam hf₀ hf₀0 hlam
    dsimp only
    have hf : DifferentiableOn ℂ (fun w => (lam : ℂ) * f₀ w) (Metric.ball 0 1) :=
      (differentiableOn_const (lam : ℂ)).mul hf₀
    refine ⟨differentiableOn_schwarzConj hf, ?_⟩
    intro z hz
    exact hasSum_scaled_schwarzConj d hf₀ hf₀0 hlam hz
  · intro d hd1 hd2
    exact scaling_obstruction d hd1 hd2
  · refine ⟨?_, ?_⟩
    · intro d f₀ lam _hd1 hf₀ hf₀0 hderiv hlam
      dsimp only
      intro z hz
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
      have hdf₀ : DifferentiableAt ℂ f₀ 0 := hf₀.differentiableAt (Metric.isOpen_ball.mem_nhds h0)
      have hderiv_f : deriv (fun w => (lam : ℂ) * f₀ w) 0 = (lam : ℂ) := by
        rw [deriv_const_mul (lam : ℂ) hdf₀, hderiv, mul_one]
      have hsc : scaledStarOp d (fun w => (lam : ℂ) * f₀ w)
          (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z =
          ((lam : ℂ) ^ ((d : ℤ) - 2)) *
            hadamardStarOp d (fun w => (lam : ℂ) * f₀ w)
              (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z := by
        rw [scaledStarOp, hderiv_f]
      rw [hsc]
      exact (hasSum_scaled_schwarzConj d hf₀ hf₀0 hlam hz).right
    · intro d lam hd1 hlam
      dsimp only
      intro z hz
      set f₀ : ℂ → ℂ := fun w => w + w ^ (d + 1)
      have hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1) :=
        (differentiable_id.add (differentiable_id.pow (d + 1))).differentiableOn
      have hf₀0 : f₀ 0 = 0 := by simp [f₀]
      have hderiv0 : deriv f₀ 0 = 1 := deriv_testPoly_zero hd1
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
      have hdf₀ : DifferentiableAt ℂ f₀ 0 := hf₀.differentiableAt (Metric.isOpen_ball.mem_nhds h0)
      have hderiv_f : deriv (fun w => (lam : ℂ) * f₀ w) 0 = (lam : ℂ) := by
        rw [deriv_const_mul (lam : ℂ) hdf₀, hderiv0, mul_one]
      obtain ⟨hsq, hd_sum⟩ := hasSum_scaled_schwarzConj d hf₀ hf₀0 hlam hz
      refine ⟨?_, ?_⟩
      · exact hsq.unique (hasSum_testPoly_series hd1 ((lam : ℂ) ^ 2) z)
      · have hsc : scaledStarOp d (fun w => (lam : ℂ) * f₀ w)
            (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z =
            ((lam : ℂ) ^ ((d : ℤ) - 2)) *
              hadamardStarOp d (fun w => (lam : ℂ) * f₀ w)
                (schwarzConj (fun w => (lam : ℂ) * f₀ w)) z := by
          rw [scaledStarOp, hderiv_f]
        rw [hsc]
        exact hd_sum.unique (hasSum_testPoly_series hd1 ((lam : ℂ) ^ d) z)
  · intro d hd1 hd2
    exact no_operation_without_normalisation d hd1 hd2
