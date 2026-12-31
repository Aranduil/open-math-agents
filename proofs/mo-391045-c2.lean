import OMAStatements.S_mo_391045_c2

namespace OMA.P_mo_391045_c2

open Real MeasureTheory Filter Topology Set intervalIntegral
open OMA.S_mo_391045_c2

lemma hzero {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) : h 0 = 0 := by
  have h1 := hh 2 0 two_pos
  rw [mul_zero] at h1
  exact eq_zero_of_mul_eq_self_left (Real.one_lt_rpow one_lt_two (by linarith)).ne' h1.symm

lemma hall {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) (x : ℝ) :
    h x = h 1 * (max x 0) ^ p + h (-1) * (max (-x) 0) ^ p := by
  have h0 : (0:ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have := hh (-x) (-1) (neg_pos.2 hx)
    rw [neg_mul_neg, mul_one] at this
    simp [this, hx.le, h0, mul_comm]
  · simp [h0, hzero hp hh]
  · have := hh x 1 hx
    rw [mul_one] at this
    simp [this, hx.le, h0, mul_comm]

lemma h_lip {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) :
    ∃ C : NNReal, LipschitzOnWith C h (Icc (-2) 2) := by
  have c : ContDiff ℝ 1 fun y : ℝ => y ^ p := Real.contDiff_rpow_const_of_le (by simpa)
  obtain ⟨C, hC⟩ := ((contDiff_const.mul (c.comp contDiff_fst)).add
    (contDiff_const.mul (c.comp contDiff_snd))).contDiffOn.exists_lipschitzOnWith
    (s := Icc 0 2 ×ˢ Icc 0 2) one_ne_zero ((convex_Icc _ _).prod (convex_Icc _ _))
    (isCompact_Icc.prod isCompact_Icc)
  rw [funext (hall hp hh)]
  exact ⟨_, hC.comp ((LipschitzWith.id.max_const 0).prodMk
    (LipschitzWith.id.neg.max_const 0)).lipschitzOnWith fun x hx =>
    ⟨⟨le_max_right _ _, max_le hx.2 zero_le_two⟩, le_max_right _ _, max_le (neg_le.1 hx.1) zero_le_two⟩⟩

lemma h_der {p : ℝ} {h : ℝ → ℝ} (hh : PosHomogeneous p h) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt h (p * h x / x) x := by
  have d := (((hasDerivAt_id x).div_const x).rpow_const (p := p) (Or.inl (by simp [hx]))).mul_const (h x)
  refine (d.congr_of_eventuallyEq ?_).congr_deriv (by simp [hx]; ring)
  have : ∀ᶠ y in 𝓝 x, 0 < y / x :=
    (continuousAt_id.div_const x).eventually (lt_mem_nhds (by simp [hx]))
  filter_upwards [this] with y hy
  simpa [hx] using hh (y / x) x hy

lemma euler {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : PosHomogeneous p h) (x : ℝ) :
    x * deriv h x = p * h x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hzero hp hh]
  · rw [(h_der hh hx).deriv, mul_div_cancel₀ _ hx]

lemma cos_ne (θ : ℝ) : ∀ᵐ t : ℝ, cos (t - θ) ≠ 0 := by
  filter_upwards [(countable_range fun k : ℤ => (2 * (k:ℝ) + 1) * π / 2 + θ).ae_notMem volume]
    with t ht h0
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h0
  exact ht ⟨k, (sub_eq_iff_eq_add.1 hk).symm⟩

lemma g_bdd {C : NNReal} {h : ℝ → ℝ} (hC : LipschitzOnWith C h (Icc (-2) 2)) (t : ℝ) :
    |deriv h (cos t)| ≤ C :=
  norm_deriv_le_of_lipschitzOn
    (Icc_mem_nhds (by linarith [neg_one_le_cos t]) (by linarith [cos_le_one t])) hC

/-- the correlation as a function of the angle -/
noncomputable def K (h : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ t in (0:ℝ)..(2 * π), h (cos t) * h (cos (t - θ))

lemma shift {F : ℝ → ℝ} (hF : Function.Periodic F (2 * π)) (θ : ℝ) :
    ∫ t in (0:ℝ)..(2 * π), F (t - θ) = ∫ t in (0:ℝ)..(2 * π), F t := by
  rw [intervalIntegral.integral_comp_sub_right F θ, zero_sub, sub_eq_neg_add]
  simpa using hF.intervalIntegral_add_eq (-θ) 0

lemma K_even (h : ℝ → ℝ) (θ : ℝ) : K h (-θ) = K h θ := by
  unfold K
  rw [← shift (F := fun t => h (cos t) * h (cos (t - -θ)))
    (fun t => by simp [add_right_comm _ (2 * π)]) θ]
  exact intervalIntegral.integral_congr fun t _ => by simp [mul_comm]

lemma K_der {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h) (θ : ℝ) :
    HasDerivAt (K h) (∫ t in (0:ℝ)..(2 * π), h (cos t) * (deriv h (cos (t - θ)) * sin (t - θ))) θ := by
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv h) := measurable_deriv h
  have hf := hC.comp Real.lipschitzWith_cos.lipschitzOnWith (s := univ)
    fun s _ => Icc_subset_Icc (by norm_num) one_le_two (cos_mem_Icc s)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun θ t => h (cos t) * h (cos (t - θ))) (s := univ)
    (bound := fun t => |h (cos t)| * C) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun t _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    have := hf.dist_le_mul (t - x) trivial (t - y) trivial
    rw [dist_sub_left, mul_one] at this
    rw [Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs,
      abs_of_nonneg (by positivity : 0 ≤ |h (cos t)| * (C:ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · filter_upwards [cos_ne θ] with t ht _
    have h1 : HasDerivAt (fun θ => cos (t - θ)) (sin (t - θ)) θ := by
      simpa using ((hasDerivAt_id θ).const_sub t).cos
    exact ((h_der hh ht).differentiableAt.hasDerivAt.comp θ h1).const_mul _

lemma int_bdd {C : ℝ} {F : ℝ → ℝ} (hF : Measurable F) (hb : ∀ t, |F t| ≤ C) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  intervalIntegrable_const.mono_fun' hF.aestronglyMeasurable (Eventually.of_forall hb)

lemma K_der' {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h) (θ : ℝ) :
    HasDerivAt (K h) (-(sin θ * K (deriv h) θ) / (2 * p)) θ := by
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv h) := measurable_deriv h
  have gi : ∀ u : ℝ → ℝ, Measurable u →
      IntervalIntegrable (fun t => deriv h (cos (u t))) volume 0 (2 * π) :=
    fun u _ => int_bdd (by fun_prop) (fun t => g_bdd hC _) _ _
  have d1 := K_der hp hc hh θ
  have d2 : HasDerivAt (K h) (-∫ t in (0:ℝ)..(2 * π), h (cos (t - θ)) * (deriv h (cos t) * sin t)) θ := by
    have h1 := (K_der hp hc hh (-θ)).comp θ (hasDerivAt_neg θ)
    rw [← shift (F := fun t => h (cos t) * (deriv h (cos (t - -θ)) * sin (t - -θ)))
      (fun t => by simp [add_right_comm _ (2 * π)]) θ,
      show K h ∘ Neg.neg = K h from funext (K_even h)] at h1
    simpa using h1
  refine d1.congr_deriv ((eq_div_iff (by positivity)).2 ?_)
  rw [show ∀ A : ℝ, A * (2 * p) = p * (A + A) by intro; ring]
  nth_rewrite 2 [d1.unique d2]
  rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul, K,
    ← neg_mul, ← intervalIntegral.integral_const_mul]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have e1 := euler hp hh (cos t)
    have e2 := euler hp hh (cos (t - θ))
    have : sin θ = sin t * cos (t - θ) - cos t * sin (t - θ) := by rw [← sin_sub, sub_sub_cancel]
    simp only [this]
    linear_combination -(deriv h (cos (t - θ)) * sin (t - θ)) * e1 + (deriv h (cos t) * sin t) * e2
  · exact ((gi (· - θ) (by fun_prop)).mul_continuousOn (by fun_prop)).continuousOn_mul (by fun_prop)
  · exact ((gi id measurable_id).mul_continuousOn (by fun_prop)).continuousOn_mul (by fun_prop)

lemma Kg_cont {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h) :
    Continuous (K (deriv h)) := by
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv h) := measurable_deriv h
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => (C:ℝ) * C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (by fun_prop : Measurable _).aestronglyMeasurable
  · refine Eventually.of_forall fun x => Eventually.of_forall fun t _ => ?_
    rw [norm_mul]
    exact mul_le_mul (g_bdd hC _) (g_bdd hC _) (norm_nonneg _) C.2
  · exact intervalIntegrable_const
  · filter_upwards [cos_ne θ] with t ht _
    refine continuousAt_const.mul (ContinuousAt.comp (f := fun x => cos (t - x)) (g := deriv h) ?_ (by fun_prop))
    refine ((hc.continuousAt.const_mul p).div continuousAt_id ht).congr ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with y hy using (h_der hh hy).deriv.symm

lemma G_int {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h)
    {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt (G h) (G (deriv h) u / (2 * p)) u := by
  have h1 := (K_der' hp hc hh (arccos u)).comp u (Real.hasDerivAt_arccos hu.1.ne' hu.2.ne)
  have h3 : √(1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])).ne'
  refine (h1 : HasDerivAt (G h) _ u).congr_deriv ?_
  change _ = K (deriv h) (arccos u) / (2 * p)
  rw [Real.sin_arccos]
  field_simp

lemma G_main {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    HasDerivWithinAt (G h) (G (deriv h) u / (2 * p)) (Icc (-1) 1) u := by
  have cG : Continuous (G h) :=
    (continuous_iff_continuousAt.mpr fun θ => (K_der hp hc hh θ).continuousAt :
      Continuous (K h)).comp Real.continuous_arccos
  have cg : Continuous fun u => G (deriv h) u / (2 * p) :=
    ((Kg_cont hp hc hh).comp Real.continuous_arccos).div_const _
  have e : EqOn (G h) (fun x => G h (-1) + ∫ y in (-1)..x, G (deriv h) y / (2 * p)) (Icc (-1) 1) :=
    fun x hx => by
      simp only
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 cG.continuousOn
        (fun y hy => G_int hp hc hh ⟨hy.1, hy.2.trans_le hx.2⟩) (cg.intervalIntegrable _ _),
        add_sub_cancel]
  exact ((cg.integral_hasStrictDerivAt _ _).hasDerivAt.const_add _).hasDerivWithinAt.congr e (e hu)

lemma G_dw {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hc : Continuous h) (hh : PosHomogeneous p h)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    derivWithin (G h) (Icc (-1) 1) u = G (deriv h) u / (2 * p) :=
  (G_main hp hc hh hu).derivWithin (uniqueDiffOn_Icc (by norm_num) u hu)

lemma ph_abs {p : ℝ} (c : ℝ) : PosHomogeneous p (fun x => c * |x| ^ p) := by
  intro a x ha
  simp only [abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _)]; ring

/-- `D = ∫ h'(cos t)^2 dt` for `h = |x|^p` -/
lemma D_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < ∫ t in (0:ℝ)..(2 * π), deriv (fun x : ℝ => |x| ^ p) (cos t) ^ 2 := by
  have hh : PosHomogeneous p (fun x : ℝ => |x| ^ p) := by simpa using ph_abs (p := p) 1
  obtain ⟨C, hC⟩ := h_lip hp hh
  have hm : Measurable (deriv (fun x : ℝ => |x| ^ p)) := measurable_deriv _
  have c1 : Continuous fun t : ℝ => (p * |cos t| ^ p) ^ 2 :=
    (continuous_const.mul (continuous_cos.abs.rpow_const fun _ => Or.inr (by linarith))).pow 2
  refine (intervalIntegral.integral_pos (by positivity) c1.continuousOn (fun _ _ => by positivity)
      ⟨0, ⟨le_rfl, by positivity⟩, by simp; nlinarith⟩).trans_le
    (intervalIntegral.integral_mono_on (by positivity) (c1.intervalIntegrable _ _)
    (int_bdd (C := (C:ℝ) ^ 2) (by fun_prop) (fun t => ?_) _ _) fun t _ => ?_)
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (g_bdd hC t) 2
  · rw [← euler hp hh (cos t), mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (cos_sq_le_one t)

lemma surj {p : ℝ} (hp : 1 ≤ p) (z : ℝ) : ∃ h : ℝ → ℝ, Continuous h ∧ PosHomogeneous p h ∧
    ∃ u ∈ Icc (-1:ℝ) 1, G (deriv h) u = z := by
  have hD := D_pos hp
  set D := ∫ t in (0:ℝ)..(2 * π), deriv (fun x : ℝ => |x| ^ p) (cos t) ^ 2 with hDdef
  obtain ⟨c, hs⟩ : ∃ c : ℝ, c ^ 2 * D = |z| :=
    ⟨√(|z| / D), by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have key : ∀ u s : ℝ, (∀ t, deriv (fun x : ℝ => |x| ^ p) (cos (t - arccos u)) =
      s * deriv (fun x : ℝ => |x| ^ p) (cos t)) → G (deriv fun x => c * |x| ^ p) u = s * |z| := by
    intro u s H
    rw [← hs, hDdef, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [deriv_const_mul_field, H]; ring
  refine ⟨fun x => c * |x| ^ p,
    continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by linarith)), ph_abs _, ?_⟩
  rcases le_total 0 z with hz | hz
  · exact ⟨1, by norm_num, (key 1 1 (by simp)).trans (by rw [one_mul, abs_of_nonneg hz])⟩
  · refine ⟨-1, by norm_num, (key (-1) (-1) fun t => ?_).trans (by rw [abs_of_nonpos hz]; ring)⟩
    have := deriv_comp_neg (fun x : ℝ => |x| ^ p) (cos t)
    simp only [abs_neg] at this
    simp [this]

end OMA.P_mo_391045_c2

open OMA.P_mo_391045_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_391045_c2.main := by
  intro p hp
  have hp0 : p ≠ 0 := by linarith
  refine ⟨fun h hc hh u hu => (G_main hp hc hh hu).differentiableWithinAt,
    fun f => ⟨fun H z => ?_, fun hf h hc hh u hu => ?_⟩⟩
  · obtain ⟨h, hc, hh, u, hu, e⟩ := surj hp (2 * p * z)
    have := H h hc hh u hu
    rw [G_dw hp hc hh hu, e, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hp0)] at this
    exact this.symm
  · rw [G_dw hp hc hh hu, hf]
    field_simp
