import OMAStatements.S_mo_510131_c2
import Mathlib

namespace OMA.P_mo_510131_c2

open OMA.S_mo_510131_c2 Set Topology ContDiff Filter

/-! ### The general theorem -/

theorem general (T X Z : Type) [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : T × X → Z) (t₀ : T) (x₀ : X)
    (h0 : f (t₀, x₀) = 0) (hc : ∀ x, Continuous fun t => f (t, x))
    (hd : ∀ᶠ p in 𝓝 (t₀, x₀), DifferentiableAt ℝ (fun y => f (p.1, y)) p.2)
    (hD : ContinuousAt (fun p : T × X => fderiv ℝ (fun y => f (p.1, y)) p.2) (t₀, x₀))
    (he : ∃ e : X ≃L[ℝ] Z, (e : X →L[ℝ] Z) = fderiv ℝ (fun y => f (t₀, y)) x₀) :
    ∃ V ∈ 𝓝 t₀, ∃ δ > 0, ∃ u : T → X, u t₀ = x₀ ∧ ContinuousOn u V ∧
      ∀ t ∈ V, ‖u t - x₀‖ ≤ δ ∧ f (t, u t) = 0 ∧ ∀ x, ‖x - x₀‖ ≤ δ → f (t, x) = 0 → x = u t := by
  obtain ⟨e, he⟩ := he
  rcases e.subsingleton_or_nnnorm_symm_pos with hs | hN
  · have hz : ∀ z : Z, z = 0 := fun z => by
      rw [← e.apply_symm_apply z, Subsingleton.elim (e.symm z) 0, map_zero]
    exact ⟨univ, univ_mem, 1, one_pos, fun _ => x₀, rfl, continuousOn_const, fun t _ =>
      ⟨by simp, hz _, fun x _ _ => Subsingleton.elim _ _⟩⟩
  set N := ‖(e.symm : Z →L[ℝ] X)‖₊ with hNd
  set c : NNReal := N⁻¹ / 2 with hcd
  have hNi : 0 < N⁻¹ := inv_pos.2 hN
  have hc0 : 0 < c := half_pos hNi
  have hcN : c < N⁻¹ := half_lt_self hNi
  have h1 : ∀ᶠ p in 𝓝 (t₀, x₀), DifferentiableAt ℝ (fun y => f (p.1, y)) p.2 ∧
      ‖fderiv ℝ (fun y => f (p.1, y)) p.2 - e‖ ≤ c := by
    refine hd.and ?_
    have h2 := (Metric.tendsto_nhds.1 hD) c (by exact_mod_cast hc0)
    filter_upwards [h2] with p hp
    rw [dist_eq_norm] at hp
    rw [he]; exact hp.le
  rw [nhds_prod_eq] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff.1 hB
  set δ := r / 2 with hδ
  have hδ0 : 0 < δ := half_pos hr
  have happ : ∀ t, A t → ApproximatesLinearOn (fun y => f (t, y)) (e : X →L[ℝ] Z) (Metric.closedBall x₀ δ) c := by
    intro t ht x hx y hy
    have hm : ∀ z ∈ Metric.closedBall x₀ δ, B z := fun z hz => hrB (by
      rw [Metric.mem_closedBall] at hz; linarith)
    have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := fun y => f (t, y))
      (φ := (e : X →L[ℝ] Z)) (fun z hz => (hAB ht (hm z hz)).1) (fun z hz => (hAB ht (hm z hz)).2)
      (convex_closedBall x₀ δ) hy hx
    exact h3
  set k : ℝ := (N : ℝ)⁻¹ - c with hk
  have hk0 : 0 < k := sub_pos.2 (by exact_mod_cast hcN)
  have hV : ∀ᶠ t in 𝓝 t₀, A t ∧ ‖f (t, x₀)‖ ≤ k * δ := by
    refine hA.and ?_
    have h2 := ((hc x₀).tendsto t₀).norm
    rw [h0, norm_zero] at h2
    filter_upwards [h2.eventually (gt_mem_nhds (mul_pos hk0 hδ0))] with t ht using ht.le
  set V := {t | A t ∧ ‖f (t, x₀)‖ ≤ k * δ} with hVd
  have hex : ∀ t ∈ V, ∃ x, ‖x - x₀‖ ≤ δ ∧ f (t, x) = 0 := by
    intro t ht
    have h2 := (happ t ht.1).surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse hδ0.le
      Subset.rfl
    have h3 : (0 : Z) ∈ Metric.closedBall (f (t, x₀))
        (((e.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - c) * δ) := by
      rw [mem_closedBall_iff_norm, zero_sub, norm_neg]; exact ht.2
    obtain ⟨x, hx, hx0⟩ := h2 h3
    exact ⟨x, by rwa [← mem_closedBall_iff_norm], hx0⟩
  have hinj : ∀ t ∈ V, ∀ x y, ‖x - x₀‖ ≤ δ → ‖y - x₀‖ ≤ δ →
      ‖x - y‖ ≤ ((N⁻¹ - c)⁻¹ : NNReal) * ‖f (t, x) - f (t, y)‖ := by
    intro t ht x y hx hy
    have h2 := (happ t ht.1).antilipschitz (Or.inr hcN)
    have h3 := h2.le_mul_dist ⟨x, mem_closedBall_iff_norm.2 hx⟩ ⟨y, mem_closedBall_iff_norm.2 hy⟩
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at h3
    exact h3
  classical
  let u : T → X := fun t => if ht : t ∈ V then (hex t ht).choose else x₀
  have hu : ∀ t ∈ V, ‖u t - x₀‖ ≤ δ ∧ f (t, u t) = 0 := by
    intro t ht
    simp only [u, dif_pos ht]
    exact (hex t ht).choose_spec
  have huni : ∀ t ∈ V, ∀ x, ‖x - x₀‖ ≤ δ → f (t, x) = 0 → x = u t := by
    intro t ht x hx hfx
    have h2 := hinj t ht x (u t) hx (hu t ht).1
    rw [hfx, (hu t ht).2, sub_zero, norm_zero, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have ht0 : t₀ ∈ V := hV.self_of_nhds
  refine ⟨V, hV, δ, hδ0, u, (huni t₀ ht0 x₀ (by simpa using hδ0.le) h0).symm, ?_, fun t ht =>
    ⟨(hu t ht).1, (hu t ht).2, huni t ht⟩⟩
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun s => ((N⁻¹ - c)⁻¹ : NNReal) * ‖f (s, u t)‖) (𝓝[V] t) (𝓝 0) := by
    have h3 := (((hc (u t)).tendsto t).norm.const_mul (((N⁻¹ - c)⁻¹ : NNReal) : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := V))
    rwa [(hu t ht).2, norm_zero, mul_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h4 := hinj s hs (u s) (u t) (hu s hs).1 (hu t ht).1
  rwa [(hu s hs).2, zero_sub, norm_neg] at h4

/-! ### The interval -/

lemma cont_t {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ × X → Z} {x₀ : X} (h : Hyp f x₀) (x : X) : ContinuousOn (fun t => f (t, x)) (Ico 0 1) := by
  intro t ht
  have hm : MapsTo (fun s : ℝ => (s, x)) (Ico 0 1) (Dom X) := fun s hs => ⟨hs, trivial⟩
  have hcx : ContinuousWithinAt (fun s : ℝ => (s, x)) (Ico 0 1) t := by fun_prop
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    exact ContinuousWithinAt.comp (f := fun s : ℝ => (s, x)) (h.border x).continuousWithinAt hcx hm
  · have h1 : ContinuousAt f (t, x) := (h.smooth.continuousOn).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h0, ht.2⟩, trivial⟩)
    exact (ContinuousAt.comp (f := fun s : ℝ => (s, x)) h1 (by fun_prop)).continuousWithinAt

theorem interval (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (f : ℝ × X → Z) (x₀ : X) (h : Hyp f x₀)
    (hD : ContinuousWithinAt (fun p : ℝ × X => fderiv ℝ (fun y => f (p.1, y)) p.2) (Dom X) (0, x₀)) :
    ∃ ε > 0, ∃ δ > 0, ∃ u : ℝ → X, u 0 = x₀ ∧ ContinuousOn u (Ico 0 ε) ∧
      ∀ t ∈ Ico 0 ε, ‖u t - x₀‖ ≤ δ ∧ f (t, u t) = 0 ∧ ∀ x, ‖x - x₀‖ ≤ δ → f (t, x) = 0 → x = u t := by
  let T := Ico (0 : ℝ) 1
  let t₀ : T := ⟨0, left_mem_Ico.2 one_pos⟩
  let j : T × X → ℝ × X := fun p => (p.1.1, p.2)
  have hj : Continuous j := by fun_prop
  obtain ⟨V, hV, δ, hδ, u, h1, h2, h3⟩ := general T X Z (fun p => f (p.1.1, p.2)) t₀ x₀ h.zero
    (fun x => continuousOn_iff_continuous_domRestrict.1 (cont_t h x))
    (Eventually.of_forall fun p => h.partialD p.1.1 p.1.2 p.2)
    (by
      have : Tendsto j (𝓝 (t₀, x₀)) (𝓝[Dom X] (0, x₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨hj.tendsto _, Eventually.of_forall fun p => ⟨p.1.2, trivial⟩⟩
      exact Tendsto.comp hD this) h.iso
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hm : ∀ t (ht : t ∈ Ico 0 (min ε 1)), (⟨t, ht.1, ht.2.trans_le (min_le_right _ _)⟩ : T) ∈ V := by
    intro t ht
    apply hεV
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_le (min_le_left _ _)
  let w : ℝ → X := fun t => if ht : t ∈ Ico (0 : ℝ) 1 then u ⟨t, ht⟩ else x₀
  have hw : ∀ t (ht : t ∈ Ico (0 : ℝ) 1), w t = u ⟨t, ht⟩ := fun t ht => dif_pos ht
  refine ⟨min ε 1, lt_min hε one_pos, δ, hδ, w, ?_, ?_, ?_⟩
  · rw [hw 0 (by norm_num)]; exact h1
  · rw [continuousOn_iff_continuous_domRestrict]
    have h4 : Continuous fun t : Ico (0 : ℝ) (min ε 1) => u ⟨t.1, t.2.1, t.2.2.trans_le (min_le_right _ _)⟩ :=
      h2.comp_continuous (by fun_prop) fun t => hm t.1 t.2
    refine h4.congr fun t => ?_
    exact (hw t.1 ⟨t.2.1, t.2.2.trans_le (min_le_right _ _)⟩).symm
  · intro t ht
    rw [hw t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩]
    exact h3 _ (hm t ht)

/-! ### One dimension -/

theorem line (f : ℝ × ℝ → ℝ) (x₀ : ℝ) (h : Hyp f x₀) :
    ∃ ε > 0, ∃ u : ℝ → ℝ, u 0 = x₀ ∧ ContinuousWithinAt u (Ici 0) 0 ∧ ∀ t ∈ Ico 0 ε, f (t, u t) = 0 := by
  obtain ⟨e, he⟩ := h.iso
  have hne : fderiv ℝ (fun y => f (0, y)) x₀ ≠ 0 := by
    intro h1
    have h2 : e 1 = 0 := by
      have := DFunLike.congr_fun he 1
      rw [h1] at this; simpa using this
    exact one_ne_zero ((map_eq_zero_iff e e.injective).1 h2)
  have hsm : ∀ δ > 0, ∃ a ∈ Metric.ball x₀ δ, f (0, a) < 0 := by
    intro δ hδ
    by_contra hcon
    push Not at hcon
    refine hne (IsLocalMin.fderiv_eq_zero ?_)
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with y hy
    show f (0, x₀) ≤ f (0, y)
    rw [h.zero]; exact hcon y hy
  have hsp : ∀ δ > 0, ∃ b ∈ Metric.ball x₀ δ, 0 < f (0, b) := by
    intro δ hδ
    by_contra hcon
    push Not at hcon
    refine hne (IsLocalMax.fderiv_eq_zero ?_)
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with y hy
    show f (0, y) ≤ f (0, x₀)
    rw [h.zero]; exact hcon y hy
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hct : ∀ t ∈ Ico (0 : ℝ) 1, Continuous fun y => f (t, y) := fun t ht =>
    continuous_iff_continuousAt.2 fun y => (h.partialD t ht y).continuousAt
  -- for small `t` there is a zero of `f (t, ·)` as close to `x₀` as we like
  have near : ∀ δ > 0, ∃ ε > 0, ε ≤ 1 ∧ ∀ t ∈ Ico 0 ε, ∃ x ∈ Metric.ball x₀ δ, f (t, x) = 0 := by
    intro δ hδ
    obtain ⟨a, haδ, ha⟩ := hsm δ hδ
    obtain ⟨b, hbδ, hb⟩ := hsp δ hδ
    have h1 := (cont_t h a 0 h01).eventually (gt_mem_nhds ha)
    have h2 := (cont_t h b 0 h01).eventually (lt_mem_nhds hb)
    have h3 := h1.and h2
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
    obtain ⟨ε, hε, h3⟩ := h3
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun t ht => ?_⟩
    have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    obtain ⟨h5, h6⟩ := h3 (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_le (min_le_left _ _)) ht1
    obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (hct t ht1).continuousOn
      (Icc_subset_uIcc ⟨h5.le, h6.le⟩ : (0 : ℝ) ∈ uIcc (f (t, a)) (f (t, b)))
    exact ⟨x, (convex_ball x₀ δ).ordConnected.uIcc_subset haδ hbδ hx, hx0⟩
  obtain ⟨ε, hε, hε1, h4⟩ := near 1 one_pos
  -- the zero nearest to `x₀`
  have h7 : ∀ t ∈ Ico 0 ε, ∃ x, f (t, x) = 0 ∧ ∀ y, f (t, y) = 0 → dist x x₀ ≤ dist y x₀ := by
    intro t ht
    have hcl : IsClosed {x | f (t, x) = 0} :=
      isClosed_eq (hct t ⟨ht.1, ht.2.trans_le hε1⟩) continuous_const
    obtain ⟨z, -, hz⟩ := h4 t ht
    obtain ⟨x, hx, hxd⟩ := hcl.exists_infDist_eq_dist ⟨z, hz⟩ x₀
    refine ⟨x, hx, fun y hy => ?_⟩
    rw [dist_comm x, dist_comm y, ← hxd]
    exact Metric.infDist_le_dist_of_mem hy
  classical
  let u : ℝ → ℝ := fun t => if ht : t ∈ Ico 0 ε then (h7 t ht).choose else x₀
  have hu : ∀ t ∈ Ico 0 ε, f (t, u t) = 0 ∧ ∀ y, f (t, y) = 0 → dist (u t) x₀ ≤ dist y x₀ := by
    intro t ht
    simp only [u, dif_pos ht]
    exact (h7 t ht).choose_spec
  have hu0 : u 0 = x₀ := by
    have := (hu 0 ⟨le_rfl, hε⟩).2 x₀ h.zero
    rw [dist_self] at this
    exact dist_le_zero.1 this
  refine ⟨ε, hε, u, hu0, ?_, fun t ht => (hu t ht).1⟩
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  obtain ⟨η, hη, -, h8⟩ := near δ hδ
  refine ⟨min ε η, lt_min hε hη, fun t ht htd => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at htd
  obtain ⟨y, hy, hy0⟩ := h8 t ⟨ht, htd.trans_le (min_le_right _ _)⟩
  rw [hu0]
  exact ((hu t ⟨ht, htd.trans_le (min_le_left _ _)⟩).2 y hy0).trans_lt hy

/-! ### The counterexample -/

abbrev H := lp (fun _ : ℕ => ℝ) 2

def shiftFun (x : ℕ → ℝ) : ℕ → ℝ := fun n => Nat.casesOn n 0 x

lemma shift_mem (x : H) : Memℓp (shiftFun x) 2 := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  rw [← summable_nat_add_iff 1]
  exact h

lemma sq_norm (x : H) : ‖x‖ ^ 2 = ∑' n, x n * x n := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]; rfl

lemma summable_sq (x : H) : Summable fun n => x n * x n := lp.summable_inner (𝕜 := ℝ) x x

def shiftL : H →ₗ[ℝ] H where
  toFun x := ⟨shiftFun x, shift_mem x⟩
  map_add' x y := by
    ext n; cases n with
    | zero => exact (add_zero (0 : ℝ)).symm
    | succ n => rfl
  map_smul' c x := by
    ext n; cases n with
    | zero => simp [shiftFun]
    | succ n => simp [shiftFun]

lemma shiftL_zero (x : H) : (shiftL x) 0 = 0 := rfl
lemma shiftL_succ (x : H) (n : ℕ) : (shiftL x) (n + 1) = x n := rfl

lemma shiftL_norm (x : H) : ‖shiftL x‖ = ‖x‖ := by
  have h : ‖shiftL x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq_norm, sq_norm, (summable_sq (shiftL x)).tsum_eq_zero_add, shiftL_zero, mul_zero, zero_add]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

noncomputable def S : H →L[ℝ] H := (⟨shiftL, shiftL_norm⟩ : H →ₗᵢ[ℝ] H).toContinuousLinearMap

lemma S_norm (x : H) : ‖S x‖ = ‖x‖ := shiftL_norm x

lemma S_fix (x : H) (h : x = S x) : x = 0 := by
  ext n
  induction n with
  | zero => rw [h]; exact shiftL_zero x
  | succ n ih => rw [h]; exact (shiftL_succ x n).trans ih

noncomputable def e₀ : H := lp.single 2 0 1

lemma e_norm : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]

lemma e_S (x : H) : inner ℝ e₀ (S x) = 0 := by
  rw [e₀, lp.inner_single_left]
  show inner ℝ (1 : ℝ) ((shiftL x) 0) = 0
  rw [shiftL_zero, inner_zero_right]

noncomputable def G (p : ℝ × H) : H :=
  p.1 ^ 2 • ((p.1 ^ 4 + ‖p.2‖ ^ 2)⁻¹ • ((p.1 ^ 4 - ‖p.2‖ ^ 2) • e₀ + (2 * p.1 ^ 2) • S p.2))

lemma G_norm (t : ℝ) (ht : t ≠ 0) (x : H) : ‖G (t, x)‖ = t ^ 2 := by
  have h1 : ‖(t ^ 4 - ‖x‖ ^ 2) • e₀ + (2 * t ^ 2) • S x‖ = t ^ 4 + ‖x‖ ^ 2 := by
    have h2 : ‖(t ^ 4 - ‖x‖ ^ 2) • e₀ + (2 * t ^ 2) • S x‖ ^ 2 = (t ^ 4 + ‖x‖ ^ 2) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, e_S, norm_smul, norm_smul, e_norm, S_norm,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [mul_zero, add_zero]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have h3 : 0 < t ^ 4 + ‖x‖ ^ 2 := by positivity
  unfold G
  rw [norm_smul, norm_smul, h1, norm_inv, Real.norm_of_nonneg h3.le, inv_mul_cancel₀ h3.ne', mul_one,
    Real.norm_of_nonneg (by positivity)]

lemma G_le (p : ℝ × H) : ‖G p‖ ≤ p.1 ^ 2 := by
  obtain ⟨t, x⟩ := p
  by_cases ht : t = 0
  · subst ht; simp [G]
  · exact (G_norm t ht x).le

lemma G_border (x : H) : HasFDerivAt G (0 : ℝ × H →L[ℝ] H) (0, x) := by
  refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
  rw [one_mul, Real.norm_of_nonneg (by positivity)]
  refine (G_le p).trans ?_
  have h1 : |p.1| ≤ ‖p - (0, x)‖ := by
    have := norm_fst_le (p - (0, x))
    rwa [Prod.fst_sub, sub_zero, Real.norm_eq_abs] at this
  calc p.1 ^ 2 = |p.1| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma G_smooth (p : ℝ × H) (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ G p := by
  have h3 : p.1 ^ 4 + ‖p.2‖ ^ 2 ≠ 0 := by positivity
  have n2 : ContDiff ℝ ∞ fun p : ℝ × H => ‖p.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × H => (p.1 ^ 4 + ‖p.2‖ ^ 2)⁻¹) p :=
    ((contDiff_fst.pow 4).add n2).contDiffAt.inv h3
  have h5 : ContDiff ℝ ∞ fun p : ℝ × H => (p.1 ^ 4 - ‖p.2‖ ^ 2) • e₀ + (2 * p.1 ^ 2) • S p.2 :=
    (((contDiff_fst.pow 4).sub n2).smul contDiff_const).add
      ((contDiff_const.mul (contDiff_fst.pow 2)).smul (S.contDiff.comp contDiff_snd))
  exact (contDiff_fst.pow 2).contDiffAt.smul (h4.smul h5.contDiffAt)

noncomputable def f (p : ℝ × H) : H := p.2 - G p

lemma f_zero (x : H) : f (0, x) = x := by simp [f, G]

lemma f_smooth (p : ℝ × H) (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ f p := contDiff_snd.contDiffAt.sub (G_smooth p hp)

lemma f_ne (t : ℝ) (ht : t ≠ 0) (x : H) : f (t, x) ≠ 0 := by
  intro h
  have h1 : x = G (t, x) := sub_eq_zero.1 h
  have h2 : ‖x‖ = t ^ 2 := by rw [← G_norm t ht x, ← h1]
  have h3 : ‖x‖ ^ 2 = t ^ 4 := by rw [h2]; ring
  have h4 : x = S x := by
    rw [h1]
    nth_rewrite 2 [← h1]
    unfold G
    simp only [h3, sub_self, zero_smul, zero_add, smul_smul]
    have : t ^ 2 * ((t ^ 4 + t ^ 4)⁻¹ * (2 * t ^ 2)) = 1 := by field_simp; ring
    rw [this, one_smul]
  have h5 := S_fix x h4
  rw [h5, norm_zero] at h2
  exact ht (by simpa using h2.symm)

theorem counter : ∃ f : ℝ × lp (fun _ : ℕ => ℝ) 2 → lp (fun _ : ℕ => ℝ) 2,
      Hyp f 0 ∧ (∀ x, f (0, x) = x) ∧ ContDiffOn ℝ ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, f (t, x) ≠ 0 := by
  have hs : ContDiffOn ℝ ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ) := fun p hp =>
    (f_smooth p hp.1.1.ne').contDiffWithinAt
  have hb : ∀ x, DifferentiableAt ℝ f (0, x) := fun x => differentiableAt_snd.sub (G_border x).differentiableAt
  have h0 : (fun y => f (0, y)) = id := funext f_zero
  refine ⟨f, ⟨f_zero 0, hs.of_le (by exact_mod_cast le_top), ?_, fun x => (hb x).differentiableWithinAt,
    ⟨ContinuousLinearEquiv.refl ℝ H, ?_⟩⟩, f_zero, hs, fun t ht x => f_ne t ht.1.ne' x⟩
  · intro t _ x
    have h1 : DifferentiableAt ℝ f (t, x) := by
      by_cases ht : t = 0
      · subst ht; exact hb x
      · exact (f_smooth (t, x) ht).differentiableAt (by simp)
    exact DifferentiableAt.comp (f := fun y : H => (t, y)) x h1 (by fun_prop)
  · rw [h0, fderiv_id]; rfl

end OMA.P_mo_510131_c2

open OMA.P_mo_510131_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_510131_c2.main :=
  ⟨counter, line, interval, fun T X Z _ _ _ _ _ _ _ f t₀ x₀ => general T X Z f t₀ x₀⟩
