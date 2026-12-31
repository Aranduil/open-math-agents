import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
A coarse zeta bound for the interpolation circles. The expansion below is adapted
from cdev9's proof of mo-192124 via the LTS Wiki. We keep the dependence on
the height quadratic and estimate the two ranges of indices separately.
-/

open Complex MeasureTheory Set Filter Topology

namespace ZetaCircle402

noncomputable def quadError (s : ℂ) (n : ℕ) : ℂ :=
  ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) + (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-s)) / 2 -
    ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + 1), (x : ℂ) ^ (-s)

noncomputable def gfun (s : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) ^ (1 - s)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L654-L656 (via LTS Wiki)
lemma hd_cpow (c : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x :=
  (hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr hx)).hasDerivAt.comp_ofReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L661-L666 (via LTS Wiki)
lemma cont_cpow (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (uIcc a b) := by
  intro x hx
  have hx0 : 0 < x := by
    rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).continuousWithinAt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L669-L713 (via LTS Wiki)
set_option maxHeartbeats 800000 in
lemma trap_kernel (s : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (((b - a) / 2 : ℝ) : ℂ) * ((a : ℂ) ^ (-s) + (b : ℂ) ^ (-s)) - ∫ x in a..b, (x : ℂ) ^ (-s) =
    ∫ x in a..b, (((x - a) * (b - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := by
    intro x hx; rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  let Ψ : ℝ → ℂ := fun x => (((x - a) * (b - x) / 2 : ℝ) : ℂ) * (-s * (x : ℂ) ^ (-s - 1)) -
    ((((a + b) / 2 - x) : ℝ) : ℂ) * (x : ℂ) ^ (-s)
  have hΨ : ∀ x ∈ uIcc a b, HasDerivAt Ψ
      ((((x - a) * (b - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) + (x : ℂ) ^ (-s)) x := by
    intro x hx
    have hx0 := hpos x hx
    have h1 := hd_cpow (-s - 1) x hx0
    have h2 := hd_cpow (-s) x hx0
    have hφ : HasDerivAt (fun y : ℝ => (((y - a) * (b - y) / 2 : ℝ) : ℂ))
        ((((b - x) - (x - a)) / 2 : ℝ) : ℂ) x := by
      have : HasDerivAt (fun y : ℝ => (y - a) * (b - y) / 2) (((b - x) - (x - a)) / 2) x := by
        have := (((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).const_sub b)).div_const 2
        exact this.congr_deriv (by ring)
      exact this.ofReal_comp
    have hφ' : HasDerivAt (fun y : ℝ => ((((a + b) / 2 - y) : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) x := by
      have : HasDerivAt (fun y : ℝ => (a + b) / 2 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub ((a + b) / 2)
      exact this.ofReal_comp
    have := (hφ.mul (h1.const_mul (-s))).sub (hφ'.mul h2)
    refine this.congr_deriv ?_
    rw [show -s - 1 - 1 = -s - 2 by ring]
    push_cast
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ => (((x - a) * (b - x) / 2 : ℝ) : ℂ) *
      (s * (s + 1) * (x : ℂ) ^ (-s - 2))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    · exact continuousOn_const.mul (cont_cpow _ ha hab)
  have hint2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume a b :=
    (cont_cpow _ ha hab).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hFTC
  have hΨb : Ψ b = (((b - a) / 2 : ℝ) : ℂ) * (b : ℂ) ^ (-s) := by
    simp only [Ψ]; push_cast; ring
  have hΨa : Ψ a = -((((b - a) / 2 : ℝ) : ℂ) * (a : ℂ) ^ (-s)) := by
    simp only [Ψ]; push_cast; ring
  rw [hΨb, hΨa] at hFTC
  linear_combination -hFTC

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L715-L735 (via LTS Wiki)
set_option maxHeartbeats 800000 in
lemma trap_bound (s : ℂ) (hs : -1 < s.re) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ x in a..b, (((x - a) * (b - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2))‖ ≤
      ((b - a) * (b - a) / 2 * (‖s‖ * ‖s + 1‖) * a ^ (-s.re - 2)) * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  have hx0 : 0 < x := lt_trans ha hx.1
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos hx0]
  have h1 : |(x - a) * (b - x) / 2| ≤ (b - a) * (b - a) / 2 := by
    rw [abs_of_nonneg (by have := hx.1; have := hx.2; apply div_nonneg _ (by norm_num); nlinarith)]
    have := hx.1; have := hx.2
    gcongr
  have h2 : x ^ (-s - 2).re ≤ a ^ (-s.re - 2) := by
    have : (-s - 2).re = -s.re - 2 := by simp
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos ha hx.1.le (by linarith)
  have h3 : 0 ≤ ‖s‖ * ‖s + 1‖ := by positivity
  calc |(x - a) * (b - x) / 2| * (‖s‖ * ‖s + 1‖ * x ^ (-s - 2).re)
      ≤ (b - a) * (b - a) / 2 * (‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2)) := by
        gcongr
    _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L737-L742 (via LTS Wiki)
lemma integral_closed (s : ℂ) (hs : s ≠ 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (x : ℂ) ^ (-s) = ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
  rw [integral_cpow (Or.inr ⟨?_, ?_⟩)]
  · rw [show -s + 1 = 1 - s by ring]
  · intro h; apply hs; linear_combination -h
  · rw [uIcc_of_le hab]; intro h; exact absurd h.1 (not_le.mpr ha)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L746-L752 (via LTS Wiki)
lemma trap_eq (s : ℂ) (n : ℕ) : quadError s n =
    ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + 1),
      (((x - ((n : ℝ) + 1)) * (((n : ℝ) + 1 + 1) - x) / 2 : ℝ) : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2)) := by
  rw [← trap_kernel s (by positivity) (by linarith)]
  unfold quadError
  rw [show (n : ℝ) + 1 + 1 - ((n : ℝ) + 1) = 1 by ring]
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L754-L774 (via LTS Wiki)
lemma trap_norm (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    ‖quadError s n‖ ≤ (‖s‖ + 1) ^ 2 * ((n : ℝ) + 1) ^ (-(s.re + 2)) := by
  rw [trap_eq]
  refine (trap_bound s hs (by positivity) (by linarith)).trans ?_
  have hp : 0 ≤ ((n : ℝ) + 1) ^ (-s.re - 2) := by positivity
  have h1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by
    refine (norm_add_le _ _).trans ?_; simp
  have h2 : ‖s‖ * ‖s + 1‖ ≤ (‖s‖ + 1) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
  rw [show -(s.re + 2) = -s.re - 2 by ring,
    show ((n : ℝ) + 1 + 1 - ((n : ℝ) + 1)) = 1 by ring, abs_one, mul_one]
  have h3 : 1 * 1 / 2 * (‖s‖ * ‖s + 1‖) ≤ (‖s‖ + 1) ^ 2 := by
    linarith [show 0 ≤ ‖s‖ * ‖s + 1‖ by positivity]
  exact mul_le_mul_of_nonneg_right h3 hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L776-L782 (via LTS Wiki)
lemma trap_closed (s : ℂ) (hs : s ≠ 1) (n : ℕ) : quadError s n =
    (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 -
      (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s) := by
  simp only [quadError]
  rw [integral_closed s hs (by positivity) (by linarith)]
  push_cast
  ring_nf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L802-L804 (via LTS Wiki)
lemma ne_zero_cast (n : ℕ) (c : ℕ) (hc : 0 < c) : ((n : ℂ) + c) ≠ 0 := by
  have : ((n : ℂ) + c) = ((n + c : ℕ) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast (by omega : n + c ≠ 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L840-L843 (via LTS Wiki)
lemma summable_rpow_shift (p : ℝ) (hp : 1 < p) : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine this.congr fun n => ?_
  rw [Real.rpow_neg (by positivity)]; push_cast; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L845-L888 (via LTS Wiki)
set_option maxHeartbeats 800000 in
lemma diffOn_tsum_bound (F : ℕ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hsub : ∀ s ∈ U, -1 < s.re) (hF : ∀ n, DifferentiableOn ℂ (F n) U) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ n, ∀ s ∈ U, ‖F n s‖ ≤ c * (‖s‖ + 1) ^ 2 * ((n : ℝ) + 1) ^ (-(s.re + 2))) :
    DifferentiableOn ℂ (fun s => ∑' n, F n s) U := by
  intro s0 hs0
  have hs0re := hsub s0 hs0
  set δ := min 1 ((s0.re + 1) / 2) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  set V := Metric.ball s0 δ ∩ U with hV
  have hVo : IsOpen V := Metric.isOpen_ball.inter hU
  set q := (s0.re - 1) / 2 with hq
  have hbV : ∀ n, ∀ s ∈ V, ‖F n s‖ ≤ c * (‖s0‖ + 2) ^ 2 * ((n : ℝ) + 1) ^ (-(q + 2)) := by
    intro n s hs
    have hsU := hs.2
    have hsb : ‖s - s0‖ < δ := by
      have := hs.1; rwa [Metric.mem_ball, dist_eq_norm] at this
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ (s0.re + 1) / 2 := min_le_right _ _
    have hn1 : ‖s‖ ≤ ‖s0‖ + 1 := by
      linarith [norm_sub_norm_le s s0]
    have hre : q ≤ s.re := by
      have h := abs_re_le_norm (s - s0)
      rw [sub_re] at h
      have := (abs_le.mp h).1
      rw [hq]; linarith
    refine (hb n s hsU).trans ?_
    have h1 : (‖s‖ + 1) ^ 2 ≤ (‖s0‖ + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((n : ℝ) + 1) ^ (-(s.re + 2)) ≤ ((n : ℝ) + 1) ^ (-(q + 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      · linarith
    have h3 : 0 ≤ ((n : ℝ) + 1) ^ (-(s.re + 2)) := by positivity
    calc c * (‖s‖ + 1) ^ 2 * ((n : ℝ) + 1) ^ (-(s.re + 2))
        ≤ c * (‖s0‖ + 2) ^ 2 * ((n : ℝ) + 1) ^ (-(s.re + 2)) := by gcongr
      _ ≤ c * (‖s0‖ + 2) ^ 2 * ((n : ℝ) + 1) ^ (-(q + 2)) := by gcongr
  have hsum : Summable (fun n : ℕ => c * (‖s0‖ + 2) ^ 2 * ((n : ℝ) + 1) ^ (-(q + 2))) :=
    (summable_rpow_shift (q + 2) (by rw [hq]; linarith)).mul_left _
  have hD := differentiableOn_tsum_of_summable_norm hsum
    (fun n => (hF n).mono inter_subset_right) hVo hbV
  have hmem : V ∈ 𝓝 s0 := hVo.mem_nhds ⟨Metric.mem_ball_self hδpos, hs0⟩
  exact (hD.differentiableAt hmem).differentiableWithinAt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L890-L894 (via LTS Wiki)
lemma summable_of_bound (F : ℕ → ℂ → ℂ) (c : ℝ) (s : ℂ) (hs : -1 < s.re)
    (hb : ∀ n, ‖F n s‖ ≤ c * (‖s‖ + 1) ^ 2 * ((n : ℝ) + 1) ^ (-(s.re + 2))) :
    Summable (fun n => ‖F n s‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb
    ((summable_rpow_shift (s.re + 2) (by linarith)).mul_left _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L896-L897 (via LTS Wiki)
lemma cpow_diff (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun s => c ^ f s) := fun s => (hf s).const_cpow (Or.inl hc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L899-L913 (via LTS Wiki)
lemma trap_diff (n : ℕ) : DifferentiableOn ℂ (fun s => quadError s n) {s | s ≠ 1} := by
  have h1 := ne_zero_cast n 1 one_pos
  have h2 := ne_zero_cast n 2 two_pos
  push_cast at h1 h2
  have hD : DifferentiableOn ℂ (fun s : ℂ => (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 -
      (((n : ℂ) + 2) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (1 - s)) {s | s ≠ 1} := by
    intro s hs
    have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    apply DifferentiableAt.differentiableWithinAt
    have a1 := cpow_diff _ h1 (fun s => -s) (by fun_prop) s
    have a2 := cpow_diff _ h2 (fun s => -s) (by fun_prop) s
    have a3 := cpow_diff _ h2 (fun s => 1 - s) (by fun_prop) s
    have a4 := cpow_diff _ h1 (fun s => 1 - s) (by fun_prop) s
    exact ((a1.add a2).div_const 2).sub ((a3.sub a4).div (by fun_prop) hs')
  exact hD.congr fun s hs => trap_closed s hs n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L931-L940 (via LTS Wiki)
lemma hasSum_p (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) (riemannZeta s) := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    refine this.congr fun n => ?_
    push_cast; rfl
  have e : (fun n : ℕ => ((n : ℂ) + 1) ^ (-s)) = (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    funext n; rw [cpow_neg, one_div]
  rw [e, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact hsum.hasSum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L942-L948 (via LTS Wiki)
lemma tele_hasSum (g : ℕ → ℂ) (hg : Tendsto g atTop (𝓝 0))
    (hs : Summable (fun n => g (n + 1) - g n)) : HasSum (fun n => g (n + 1) - g n) (-g 0) := by
  rw [hs.hasSum_iff_tendsto_nat]
  have : (fun N => ∑ i ∈ Finset.range N, (g (i + 1) - g i)) = (fun N => g N - g 0) := by
    funext N; exact Finset.sum_range_sub g N
  rw [this]
  simpa using hg.sub_const (g 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L950-L960 (via LTS Wiki)
lemma g_tendsto (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun n : ℕ => ‖((n : ℂ) + 1) ^ (1 - s)‖) = (fun n : ℕ => ((n : ℝ) + 1) ^ (-(s.re - 1))) := by
    funext n
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1; simp
  rw [h]
  exact (tendsto_rpow_neg_atTop (by linarith)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L962-L969 (via LTS Wiki)
lemma hasSum_p1 (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((n : ℂ) + 2) ^ (-s)) (riemannZeta s - 1) := by
  have := (hasSum_nat_add_iff' 1).mpr (hasSum_p s hs)
  have e : (fun n : ℕ => (((n + 1 : ℕ) : ℂ) + 1) ^ (-s)) = (fun n : ℕ => ((n : ℂ) + 2) ^ (-s)) := by
    funext n; push_cast; ring_nf
  have e2 : ∑ i ∈ Finset.range 1, ((i : ℂ) + 1) ^ (-s) = 1 := by simp
  rw [e2, e] at this
  exact this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L973-L982 (via LTS Wiki)
lemma tele_eq (s : ℂ) (hs1 : s ≠ 1) (n : ℕ) :
    gfun s (n + 1) - gfun s n =
      (1 - s) * ((((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 - quadError s n) := by
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  rw [trap_closed s hs1 n]
  have e : (((n + 1 : ℕ) : ℂ) + 1) = (n : ℂ) + 2 := by push_cast; ring
  simp only [gfun]
  rw [e]
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L984-L1011 (via LTS Wiki)
set_option maxHeartbeats 800000 in
lemma T_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n => quadError s n) (riemannZeta s - 1 / (s - 1) - 1 / 2) := by
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hs'' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hp := hasSum_p s hs
  have hp1 := hasSum_p1 s hs
  have hT : Summable (fun n => quadError s n) :=
    (summable_of_bound (fun n s => quadError s n) 1 s (by linarith)
      (fun n => by rw [one_mul]; exact trap_norm s (by linarith) n)).of_norm
  have ht_sum : Summable (fun n => gfun s (n + 1) - gfun s n) := by
    have := (((hp.summable.add hp1.summable).div_const 2).sub hT).mul_left (1 - s)
    exact this.congr fun n => (tele_eq s hs1 n).symm
  have ht := tele_hasSum (gfun s) (g_tendsto s hs) ht_sum
  have hg0 : gfun s 0 = 1 := by simp only [gfun, Nat.cast_zero, zero_add, one_cpow]
  rw [hg0] at ht
  have hfin := ((hp.add hp1).div_const 2).sub (ht.div_const (1 - s))
  have hfun : (fun n : ℕ => (((n : ℂ) + 1) ^ (-s) + ((n : ℂ) + 2) ^ (-s)) / 2 -
      (gfun s (n + 1) - gfun s n) / (1 - s)) = (fun n : ℕ => quadError s n) := by
    funext n
    rw [tele_eq s hs1 n, mul_div_cancel_left₀ _ hs']
    ring
  have hval : (riemannZeta s + (riemannZeta s - 1)) / 2 - -1 / (1 - s) =
      riemannZeta s - 1 / (s - 1) - 1 / 2 := by
    rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg, neg_div, neg_neg]
    ring
  rw [hfun, hval] at hfin
  exact hfin

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L1075-L1104 (via LTS Wiki)
set_option maxHeartbeats 800000 in
lemma U_preconn : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) := by
  have cA : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have cB : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have cC : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {s : ℂ | s.im < 0}) :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have cD : IsPreconnected ({s : ℂ | -1 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hAB := cA.union ((2 : ℂ) + Complex.I) (by norm_num) (by norm_num) cB
  have hABC := hAB.union ((2 : ℂ) - Complex.I) (Or.inl (by norm_num)) (by norm_num) cC
  have hABCD := hABC.union Complex.I (Or.inl (Or.inr (by norm_num))) (by norm_num) cD
  convert hABCD using 1
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hre : 1 < s.re
    · exact Or.inl (Or.inl (Or.inl hre))
    · rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨h1, him⟩)
      · refine Or.inr ⟨h1, ?_⟩
        rcases lt_or_eq_of_le (not_lt.mp hre) with h | h
        · exact h
        · exact absurd (Complex.ext (by simpa using h) (by simpa using him)) h2
      · exact Or.inl (Or.inl (Or.inr ⟨h1, him⟩))
  · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · refine ⟨by linarith, ?_⟩; rintro rfl; simp at h
    · refine ⟨h1, ?_⟩; rintro rfl; simp at h2
    · refine ⟨h1, ?_⟩; rintro rfl; simp at h2
    · refine ⟨h1, ?_⟩; rintro rfl; simp at h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L1106-L1113 (via LTS Wiki)
lemma ident (U : Set ℂ) (hU : IsOpen U) (hpc : IsPreconnected U) (h1 : ∀ s ∈ U, s ≠ 1)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) (z0 : ℂ) (hz0 : z0 ∈ U) (V : Set ℂ)
    (hV : V ∈ 𝓝 z0) (heq : ∀ s ∈ V, riemannZeta s = g s) : ∀ s ∈ U, riemannZeta s = g s := by
  have hz : DifferentiableOn ℂ riemannZeta U := fun s hs =>
    (differentiableAt_riemannZeta (h1 s hs)).differentiableWithinAt
  have := (hz.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hpc hz0
    (Filter.eventuallyEq_of_mem hV heq)
  exact fun s hs => this hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L1115-L1116 (via LTS Wiki)
lemma U_open : IsOpen ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L1118-L1119 (via LTS Wiki)
lemma V_nhds : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L1121-L1123 (via LTS Wiki)
lemma two_mem_U : (2 : ℂ) ∈ ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) := by
  refine ⟨by norm_num, ?_⟩
  simp only [mem_compl_iff, mem_singleton_iff]; norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fea620560f09b6337be025d4c7edb0eccec9269e/proofs/mo-192124.lean#L1125-L1140 (via LTS Wiki)
lemma partA_T (s : ℂ) (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, quadError s n := by
  set U := ({s : ℂ | -1 < s.re} ∩ {1}ᶜ) with hU
  have hT : DifferentiableOn ℂ (fun s => ∑' n : ℕ, quadError s n) U :=
    diffOn_tsum_bound (fun n s => quadError s n) U U_open (fun s hs => hs.1)
      (fun n => (trap_diff n).mono (fun s hs => hs.2)) 1 zero_le_one
      (fun n s hs => by rw [one_mul]; exact trap_norm s hs.1 n)
  have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / (s - 1)) U := by
    intro s hs
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop (disch := exact this))
  have hg : DifferentiableOn ℂ (fun s => 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, quadError s n) U :=
    (hinv.add (differentiableOn_const _)).add hT
  refine ident U U_open U_preconn (fun s hs => hs.2) _ hg 2 two_mem_U _ V_nhds ?_ s ⟨hs, hs1⟩
  intro s hs
  rw [(T_hasSum s hs).tsum_eq]; ring

lemma circleBounds (t : ℝ) (ht : 12 ≤ t) (hu : t ≤ 3000175332800) (z : ℂ)
    (hz : z ∈ Metric.sphere (1/2 + (t:ℂ)*I) 1) :
    -(1/2) ≤ z.re ∧ 11 ≤ z.im ∧ ‖z‖ + 1 ≤ 2^42 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hr := abs_le.mp ((abs_re_le_norm _).trans hz.le)
  have hi := abs_le.mp ((abs_im_le_norm _).trans hz.le)
  norm_num [Complex.div_ofNat_re, Complex.div_ofNat_im] at hr hi
  have hn := norm_sub_norm_le z (1/2 + (t:ℂ)*I)
  rw [hz] at hn
  have hc := norm_add_le (1/2 : ℂ) ((t:ℂ)*I)
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t),
    norm_div, norm_one, Complex.norm_ofNat] at hc
  exact ⟨by linarith, by linarith, by linarith⟩

/-- On the initial segment every integrand has size at most a uniform square root. -/
lemma initialPower (s : ℂ) (hs : -(1/2) ≤ s.re) {x : ℝ}
    (hx : 1 ≤ x) (hu : x ≤ 2^42 + 1) : ‖(x : ℂ) ^ (-s)‖ ≤ (2:ℝ)^22 := by
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), neg_re]
  refine (Real.rpow_le_rpow_of_exponent_le hx (by linarith : -s.re ≤ 1 / 2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt (show x ≤ ((2:ℝ)^22)^2 by linarith)).trans
    (Real.sqrt_sq (by positivity)).le

lemma initialTerm (s : ℂ) (hs : -(1/2) ≤ s.re) (n : ℕ) (hn : (n : ℝ) + 1 ≤ 2^42) :
    ‖quadError s n‖ ≤ (2:ℝ)^23 := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hau : a ≤ 2^42 := hn
  have hp := initialPower s hs ha (by linarith)
  have hq := initialPower s hs (show 1 ≤ a+1 by linarith) (by linarith)
  have hr : ‖∫ x in a..a+1, (x : ℂ) ^ (-s)‖ ≤ (2:ℝ)^22 := by
    have h : ∀ x ∈ uIoc a (a+1), ‖(x : ℂ) ^ (-s)‖ ≤ (2:ℝ)^22 := by
      intro x hx
      rw [uIoc_of_le (by linarith : a ≤ a+1)] at hx
      exact initialPower s hs (ha.trans hx.1.le) (hx.2.trans (by linarith))
    simpa only [add_sub_cancel_left, abs_one, mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const h)
  have he : ‖((a : ℂ) ^ (-s) + ((a+1:ℝ) : ℂ) ^ (-s)) / 2‖ ≤ (2:ℝ)^22 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le ((a : ℂ) ^ (-s)) (((a+1:ℝ) : ℂ) ^ (-s))]
  unfold quadError
  exact (norm_sub_le _ _).trans ((add_le_add he hr).trans (by norm_num))

lemma shortSumBound (s : ℂ) (hs : -(1/2) ≤ s.re) (N : ℕ) (hN : (N:ℝ) = 2^42) :
    ‖∑ n ∈ Finset.range N, quadError s n‖ ≤ (2:ℝ)^65 := by
  refine (norm_sum_le_of_le (n := fun _ => (2:ℝ)^23) _ ?_).trans ?_
  · intro n hn
    apply initialTerm s hs
    rw [← hN]
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN]
    norm_num


/-- Compare right endpoints with the integral, including an empty range. -/
lemma pTail (A : ℝ) (hA : 0 < A) (k : ℕ) :
    (∑ i ∈ Finset.range k, (A + ↑(i+1 : ℕ)) ^ (-(3/2) : ℝ)) ≤
      2 * (Real.sqrt A)⁻¹ := by
  have hm : AntitoneOn (fun x : ℝ => x ^ (-(3/2) : ℝ)) (Icc A (A + k)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hA.trans_le hx.1) hxy (by norm_num)
  refine hm.sum_le_integral.trans ?_
  have h0 : (0:ℝ) ∉ uIcc A (A + k) := by
    rw [uIcc_of_le (le_add_of_nonneg_right (Nat.cast_nonneg _))]
    exact fun h => hA.not_ge h.1
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩),
    show -(3/2:ℝ) + 1 = -(1/2:ℝ) by norm_num,
    Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
  have hp : 0 ≤ (A + k) ^ (-(1/2) : ℝ) := by positivity
  linarith

lemma quadSummable (s : ℂ) (hs : -(1/2) ≤ s.re) :
    Summable (fun n => ‖quadError s n‖) :=
  summable_of_bound (fun n z => quadError z n) 1 s (by linarith)
    (fun n => by rw [one_mul]; exact trap_norm s (by linarith) n)

lemma tailTerm (s : ℂ) (hs : -(1/2) ≤ s.re) (hb : ‖s‖ + 1 ≤ 2^42) (N i : ℕ) :
    ‖quadError s (i+N)‖ ≤ (2:ℝ)^84 * ((N:ℝ) + ↑(i+1 : ℕ)) ^ (-(3/2) : ℝ) := by
  refine (trap_norm s (by linarith) (i+N)).trans ?_
  have he : ((i+N:ℕ):ℝ) + 1 = (N:ℝ) + ↑(i+1 : ℕ) := by push_cast; ring
  rw [← he]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact (pow_le_pow_left₀ (by positivity) hb 2).trans (by norm_num)
  · apply Real.rpow_le_rpow_of_exponent_le
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · linarith

lemma remainderBound (s : ℂ) (hs : -(1/2) ≤ s.re) (hb : ‖s‖ + 1 ≤ 2^42)
    (N : ℕ) (hN : (N:ℝ) = 2^42) :
    ‖∑' i : ℕ, quadError s (i+N)‖ ≤ (2:ℝ)^64 := by
  have hsum : Summable (fun i => ‖quadError s (i+N)‖) :=
    (summable_nat_add_iff N).mpr (quadSummable s hs)
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine le_of_tendsto hsum.tendsto_sum_tsum_nat (Eventually.of_forall fun k => ?_)
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ => tailTerm s hs hb N i)).trans ?_
  rw [← Finset.mul_sum]
  have hA : 0 < (N:ℝ) := by rw [hN]; positivity
  refine (mul_le_mul_of_nonneg_left (pTail _ hA k) (by positivity : 0 ≤ (2:ℝ)^84)).trans ?_
  have hroot : Real.sqrt (N:ℝ) = 2^21 := by
    rw [hN, show (2:ℝ)^42 = (2^21)^2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hroot]
  norm_num


lemma boundAt (z : ℂ) (hr : -(1/2) ≤ z.re) (hi : 11 ≤ z.im) (hb : ‖z‖ + 1 ≤ 2^42) :
    ‖riemannZeta z‖ ≤ (2:ℝ)^70 := by
  have hz : z ≠ 1 := by
    rintro rfl
    norm_num at hi
  have hz1 : 1 ≤ ‖z - 1‖ := by
    refine le_trans ?_ (abs_im_le_norm (z - 1))
    rw [sub_im, one_im, sub_zero]
    exact le_trans (by linarith : 1 ≤ z.im) (le_abs_self _)
  have hp : ‖1 / (z - 1) + 1 / 2‖ ≤ (2:ℝ) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, norm_div, norm_one, Complex.norm_ofNat]
    have h : 1 / ‖z - 1‖ ≤ (1:ℝ) := (div_le_self (by norm_num) hz1)
    linarith
  let N : ℕ := 2^42
  have hN : (N:ℝ) = 2^42 := by norm_num [N]
  have hhead := shortSumBound z hr N hN
  have htail := remainderBound z hr hb N hN
  have hs : Summable (quadError z) := (quadSummable z hr).of_norm
  rw [partA_T z (by linarith) hz, ← hs.sum_add_tsum_nat_add N]
  have ht : ‖(∑ n ∈ Finset.range N, quadError z n) + ∑' i, quadError z (i+N)‖ ≤
      (2:ℝ)^65 + 2^64 := (norm_add_le _ _).trans (add_le_add hhead htail)
  exact (norm_add_le _ _).trans ((add_le_add hp ht).trans (by norm_num))

end ZetaCircle402


theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro t ht hu z hz
  obtain ⟨hr, hi, hb⟩ := ZetaCircle402.circleBounds t ht hu z hz
  exact ZetaCircle402.boundAt z hr hi hb
