import OMAStatements.S_mo_334739
import Mathlib

namespace OMA.MO334739

open Filter Topology Set

/-- Grönwall comparison of an exact and an approximate solution along `y ↦ s * y`, `y ∈ [0, X]`. -/
lemma core {X B η F s : ℝ} (hX : 0 ≤ X) (hss : s * s = 1) {u g : ℝ → ℂ} {p : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : ∀ y, HasDerivAt (deriv u) (-(p y) * u y) y)
    (hg : ContDiff ℝ 1 g) (h0 : g 0 = u 0) (h0' : deriv g 0 = deriv u 0)
    (h : ∀ y ∈ Ico 0 X, ∃ b : ℝ, |b| ≤ B ∧ |b - p (s * y)| ≤ η ∧ ‖u (s * y)‖ ≤ F ∧
      ∀ᶠ z in 𝓝[>] y, HasDerivAt (deriv g) (-b * g (s * z)) (s * z)) :
    ‖g (s * X) - u (s * X)‖ ≤ gronwallBound 0 (1 + B) (η * F) X := by
  choose! b hb hbp hF h using h
  have R : ∀ (f : ℝ → ℂ) v y, HasDerivAt f v (s * y) → HasDerivAt (fun y => s • f (s * y)) v y :=
    fun f v y h => ((h.scomp y (hasDerivAt_const_mul s)).const_smul s).congr_deriv
      (by rw [smul_smul, hss, one_smul])
  have hv : Differentiable ℝ (deriv u) := fun y => (hu' y).differentiableAt
  have := hv.continuous
  have := hu.continuous
  have := hg.continuous
  have hgd := hg.differentiable one_ne_zero
  have hgc := hg.continuous_deriv le_rfl
  have hd : ∀ y ∈ Ico 0 X,
      HasDerivWithinAt (fun y => s • deriv g (s * y)) (-(b y) * g (s * y)) (Ici y) y :=
    fun y hy => hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun z hz => (R _ _ _ hz).differentiableAt.differentiableWithinAt)
      (Continuous.continuousWithinAt (by fun_prop)) (h y hy)
      (Tendsto.congr' ((h y hy).mono fun z hz => (R _ _ _ hz).deriv.symm)
        (Continuous.continuousWithinAt (f := fun z => -(b y) * g (s * z)) (by fun_prop)))
  let W : ℝ → ℂ × ℂ := fun y => (g (s * y) - u (s * y), s • deriv g (s * y) - s • deriv u (s * y))
  refine (norm_fst_le (W X)).trans <| (norm_le_gronwallBound_of_norm_deriv_right_le (f := W) (δ := 0)
    (K := 1 + B) (ε := η * F) (a := 0) (b := X) (by simp only [W]; fun_prop)
    (fun y hy => (((hgd _).hasDerivAt.scomp y (hasDerivAt_const_mul s)).sub
      ((hu _).hasDerivAt.scomp y (hasDerivAt_const_mul s))).hasDerivWithinAt.prodMk
      ((hd y hy).sub (R _ _ y (hu' _)).hasDerivWithinAt))
    (by simp [W, h0, h0']) (fun y hy => ?_) X ⟨hX, le_rfl⟩).trans_eq (by rw [sub_zero])
  have := norm_nonneg (W y)
  have := (abs_nonneg _).trans (hb y hy)
  have hη := (abs_nonneg _).trans (hbp y hy)
  refine max_le ((norm_snd_le (W y)).trans ?_) ?_
  · nlinarith [mul_nonneg hη ((norm_nonneg _).trans (hF y hy))]
  · rw [show -(b y : ℂ) * g (s * y) - -(p (s * y)) * u (s * y)
        = -(b y) * (g (s * y) - u (s * y)) - (b y - p (s * y) : ℝ) * u (s * y) by push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exacts [(hb y hy).trans (by linarith), norm_fst_le (W y), hbp y hy, hF y hy]

lemma alg {a : ℝ → ℝ} {ω x : ℝ} {S : Set ℝ} {u : ℝ → ℂ} (h : OMA.S_mo_334739.Solves a ω S u)
    (hx : x ∉ S) (ha : a x ≠ 0) : HasDerivAt (deriv u) (-((ω ^ 2 / a x ^ 2 : ℝ) : ℂ) * u x) x := by
  obtain ⟨v, hv, h⟩ := h x hx
  have : (a x : ℂ) ≠ 0 := mod_cast ha
  convert hv using 1
  push_cast
  field_simp
  linear_combination h

end OMA.MO334739

open Filter Topology Set Metric OMA.MO334739 in
theorem OMA.solution : type_of% @OMA.S_mo_334739.main := by
  intro c ω hc hcpos u U hu hsol hU x
  let p : ℝ → ℝ := fun y => ω ^ 2 / c y ^ 2
  have hpc : Continuous p := continuous_const.div (hc.pow 2) fun y => (pow_pos (hcpos y) 2).ne'
  obtain ⟨s, hs, hx⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * |x| = x := by
    rcases abs_choice x with h | h
    exacts [⟨1, .inl rfl, by simp [h]⟩, ⟨-1, .inr rfl, by simp [h]⟩]
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have hK := isCompact_closedBall (0 : ℝ) (|x| + 1)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hpc.continuousOn
  obtain ⟨F, hF⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun η => gronwallBound 0 (1 + B) (η * F) |x|) (𝓝[>] 0) (𝓝 0) :=
    (((gronwallBound_continuous_ε 0 (1 + B) |x|).comp (continuous_mul_const F)).tendsto' 0 0
      (by simp [gronwallBound_ε0_δ0])).mono_left nhdsWithin_le_nhds
  obtain ⟨η, h1, hη : 0 < η⟩ := ((ht.eventually_lt_const hε).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, hδp⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hpc.continuousOn) η hη
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with Δ ⟨(hΔ : 0 < Δ), hΔδ⟩
  rw [lt_min_iff] at hΔδ
  have key := core (X := |x|) (B := B) (η := η) (F := F) (p := p) (g := U Δ) (abs_nonneg x) hss hu
    (fun y => alg hsol (notMem_empty y) (hcpos y).ne') (hU Δ hΔ).1 (hU Δ hΔ).2.2.1
    (hU Δ hΔ).2.2.2 fun y hy => ?_
  · rw [hx] at key; exact (dist_eq_norm _ _).trans_lt (key.trans_lt h1)
  have h1 : (⌊y / Δ⌋ : ℝ) * Δ ≤ y := (le_div_iff₀ hΔ).1 (Int.floor_le _)
  have h2 : y < (⌊y / Δ⌋ + 1) * Δ := (div_lt_iff₀ hΔ).1 (Int.lt_floor_add_one _)
  obtain ⟨k, hk, hz⟩ : ∃ k : ℤ, |k * Δ - s * y| ≤ Δ ∧
      ∀ z ∈ Ioo y ((⌊y / Δ⌋ + 1) * Δ), s * z ∈ Ioo (k * Δ) ((k + 1) * Δ) := by
    rcases hs with rfl | rfl
    on_goal 1 => refine ⟨⌊y / Δ⌋, ?_⟩
    on_goal 2 => refine ⟨-⌊y / Δ⌋ - 1, ?_⟩
    all_goals
      push_cast
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun z ⟨_, _⟩ => ⟨by linarith, by linarith⟩⟩
  have hsy : |s * y| = y := by rw [abs_mul, hs1, one_mul, abs_of_nonneg hy.1]
  have hyK : s * y ∈ closedBall (0 : ℝ) (|x| + 1) :=
    mem_closedBall_zero_iff.2 (show |s * y| ≤ |x| + 1 by linarith [hy.2])
  have hkK : (k : ℝ) * Δ ∈ closedBall (0 : ℝ) (|x| + 1) :=
    mem_closedBall_zero_iff.2 (show |(k : ℝ) * Δ| ≤ |x| + 1 by
      linarith [hy.2, abs_sub_abs_le_abs_sub ((k : ℝ) * Δ) (s * y)])
  refine ⟨p (k * Δ), hB _ hkK, hδp _ hkK _ hyK (hk.trans hΔδ.1.le), hF _ hyK, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT h2] with z hz'
  have h := hz z hz'
  have hfl : ⌊s * z / Δ⌋ = k :=
    Int.floor_eq_iff.2 ⟨(le_div_iff₀ hΔ).2 h.1.le, (div_lt_iff₀ hΔ).2 h.2⟩
  rw [← hfl]
  refine alg (hU Δ hΔ).2.1 ?_ (hcpos _).ne'
  rintro ⟨j, hj⟩
  exact h.1.ne' (by rw [← hfl, hj, mul_div_cancel_right₀ _ hΔ.ne', Int.floor_intCast])
