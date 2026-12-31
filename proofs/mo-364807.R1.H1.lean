import OMAReductions.R_mo_364807_R1

open scoped ContDiff InnerProductSpace
open Set Filter Topology MeasureTheory

private lemma contDiff_intervalIntegral_nat
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H] :
    ∀ (m : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (G : H → ℝ → E), ContDiff ℝ ∞ (Function.uncurry G) →
      ContDiff ℝ m (fun x => ∫ t in (0 : ℝ)..1, G x t)
  | 0, E, _, _, _, G, hG => by
    simp only [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG.continuous 0 1
  | m + 1, E, _, _, _, G, hG => by
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    let preInl : (H × ℝ →L[ℝ] E) →L[ℝ] (H →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)
    let G' : H → ℝ → (H →L[ℝ] E) := fun x t => preInl (fderiv ℝ (Function.uncurry G) (x, t))
    have hG' : ContDiff ℝ ∞ (Function.uncurry G') :=
      preInl.contDiff.comp (hG.fderiv_right (by simp))
    have hderiv : ∀ x₀ : H, HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, G x t)
        (∫ t in (0 : ℝ)..1, G' x₀ t) x₀ := by
      intro x₀
      let s : Set H := Metric.closedBall x₀ 1
      have hs : s ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ zero_lt_one
      have hK : IsCompact (s ×ˢ Icc (0 : ℝ) 1) := (isCompact_closedBall x₀ 1).prod isCompact_Icc
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG'.continuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := G) (F' := G') (bound := fun _ => C) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun x =>
          (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      · exact (hG'.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun t ht x hx => ?_
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact Ioc_subset_Icc_self ht
        exact hC (x, t) ⟨hx, ht'⟩
      · refine Eventually.of_forall fun t _ x _ => ?_
        have h1 : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (x, t)) (x, t) :=
          (hG.differentiable (by simp) (x, t)).hasFDerivAt
        have hinl : (ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] ℝ) =
            ContinuousLinearMap.inl ℝ H ℝ := ContinuousLinearMap.ext fun v => by simp
        have h2 : HasFDerivAt (fun y : H => (y, t)) (ContinuousLinearMap.inl ℝ H ℝ) x := by
          rw [← hinl]
          exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
        exact h1.comp x h2
    refine ⟨fun x => (hderiv x).differentiableAt, by simp, ?_⟩
    have hfderiv : fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, G x t) =
        fun x => ∫ t in (0 : ℝ)..1, G' x t :=
      funext fun x => (hderiv x).fderiv
    rw [hfderiv]
    exact contDiff_intervalIntegral_nat m G' hG'

private lemma contDiff_intervalIntegral
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : H → ℝ → E) (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, G x t) := by
  rw [contDiff_infty]
  intro m
  exact contDiff_intervalIntegral_nat m G hG

private lemma contDiff_multilinear_diag
    {X V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) {M : X → (V [×k]→L[ℝ] E)} {g : X → V},
      ContDiff ℝ ∞ M → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ (fun x => M x (fun _ => g x))
  | 0, M, g, hM, _ => by
    have hfun : (fun x => M x (fun _ => g x)) =
        fun x => (continuousMultilinearCurryFin0 ℝ V E) (M x) := by
      ext x
      simp only [continuousMultilinearCurryFin0_apply]
      congr 1
      ext i
      exact Fin.elim0 i
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ V E).toContinuousLinearEquiv.contDiff.comp hM
  | k + 1, M, g, hM, hg => by
    have hM' : ContDiff ℝ ∞ (fun x => (M x).curryLeft) :=
      (IsBoundedLinearMap.contDiff (𝕜 := ℝ) (f := fun m : V [×k + 1]→L[ℝ] E => m.curryLeft)
        { map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl
          bound := ⟨1, zero_lt_one, fun m => by
            rw [one_mul]
            exact le_of_eq (ContinuousMultilinearMap.curryLeft_norm m)⟩ }).comp hM
    have hN : ContDiff ℝ ∞ (fun x => (M x).curryLeft (g x)) := hM'.clm_apply hg
    have hih := contDiff_multilinear_diag k hN hg
    have hfun : (fun x => (M x).curryLeft (g x) (fun _ => g x)) =
        fun x => M x (fun _ => g x) := by
      ext x
      change M x (Fin.cons (g x) (fun _ => g x)) = M x (fun _ => g x)
      congr 1
      ext i
      cases i using Fin.cases <;> rfl
    rwa [hfun] at hih

private lemma contDiff_iteratedDeriv_infty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) {γ : ℝ → E}, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ (iteratedDeriv k γ)
  | 0, γ, hγ => by simpa [iteratedDeriv_zero] using hγ
  | k + 1, γ, hγ => by
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv_infty k hγ)).2

private lemma iteratedDeriv_comp_smul
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} (hf : ContDiff ℝ ∞ f) (v : V) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s : ℝ => f (s • v)) t =
        iteratedFDeriv ℝ k f (t • v) (fun _ => v)
  | 0, t => by
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | k + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ => f (s • v)) =
        fun s : ℝ => iteratedFDeriv ℝ k f (0 + s • v) (fun _ => v) := by
      ext s
      rw [zero_add]
      exact iteratedDeriv_comp_smul hf v k s
    rw [hfun]
    have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hcd : ContDiffAt ℝ (k + 1) f (0 + t • v) := (hf.contDiffAt (x := 0 + t • v)).of_le (by simpa using hle)
    simpa [zero_add] using hcd.deriv_fderiv_add_smul

private lemma iteratedDeriv_inner_const_left
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : F) {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s : ℝ => ⟪c, γ s⟫_ℝ) t = ⟪c, iteratedDeriv k γ t⟫_ℝ
  | 0, t => by
    simp [iteratedDeriv_zero]
  | k + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ => ⟪c, γ s⟫_ℝ) =
        fun s => ⟪c, iteratedDeriv k γ s⟫_ℝ :=
      funext (iteratedDeriv_inner_const_left c hγ k)
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k γ) t :=
      ((contDiff_iteratedDeriv_infty k hγ).differentiable (by simp)) t
    have hd : HasDerivAt (fun s => ⟪c, iteratedDeriv k γ s⟫_ℝ)
        ⟪c, deriv (iteratedDeriv k γ) t⟫_ℝ t := by
      simpa using (hasDerivAt_const t c).inner ℝ hdiff.hasDerivAt
    exact hd.deriv

private lemma second_deriv_nonneg_of_isLocalMin {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hmin : IsLocalMin h 0) :
    0 ≤ deriv (deriv h) 0 := by
  by_contra hlt
  push Not at hlt
  have hd0 : deriv h 0 = 0 := hmin.deriv_eq_zero
  have hd1 : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have hd2 : Continuous (deriv (deriv h)) := (contDiff_infty_iff_deriv.mp hd1).2.continuous
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (deriv h) t < 0 :=
    hd2.continuousAt.eventually (Iio_mem_nhds hlt)
  have hboth : ∀ᶠ t in 𝓝 (0 : ℝ), h 0 ≤ h t ∧ deriv (deriv h) t < 0 :=
    hmin.and hneg
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨δ, hδpos, hδ⟩ := hboth
  set ε := δ / 2
  have hεpos : 0 < ε := by positivity
  have hεlt : ε < δ := half_lt_self hδpos
  have hanti1 : StrictAntiOn (deriv h) (Icc 0 ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε) hd1.continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hxball : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      linarith [hx.2]
    exact (hδ hxball).2
  have hanti0 : StrictAntiOn h (Icc 0 ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε) hh.continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hxmem : x ∈ Icc 0 ε := Ioo_subset_Icc_self hx
    have hlt' : deriv h x < deriv h 0 := hanti1 (left_mem_Icc.mpr hεpos.le) hxmem hx.1
    linarith [hd0]
  have hlt0 : h ε < h 0 := hanti0 (left_mem_Icc.mpr hεpos.le) (right_mem_Icc.mpr hεpos.le) hεpos
  have hεball : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    exact hεlt
  linarith [(hδ hεball).1]

private lemma real_clm_isInvertible_of_ne_zero {f : ℝ →L[ℝ] ℝ} (hf : f 1 ≠ 0) :
    f.IsInvertible := by
  let c := f 1
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t => c * t
      invFun := fun t => c⁻¹ * t
      map_add' := fun x y => mul_add c x y
      map_smul' := fun r x => by simp [smul_eq_mul]; ring
      left_inv := fun t => by simp [c]; field_simp [hf]
      right_inv := fun t => by simp [c]; field_simp [hf]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  refine ⟨e, ?_⟩
  ext
  change c * 1 = f 1
  exact mul_one c

private lemma h1_general
    {V F : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (u : V → F) (a : F) (hu : ContDiff ℝ ∞ u) (ha : 0 < ⟪a, u 0⟫_ℝ)
    (hloc : ∀ᶠ x in 𝓝 (0 : V), ‖u x‖ ^ 2 = 1 + ‖x‖ ^ 2 ∧
      (∀ w, ‖fderiv ℝ u x w‖ = ‖w‖) ∧ ⟪a, u 0⟫_ℝ * ‖u x‖ ≤ ⟪a, u x⟫_ℝ) :
    let L := fderiv ℝ u 0
    ∃ B : V →L[ℝ] V →L[ℝ] F,
      (∀ v, ⟪u 0, L v⟫_ℝ = 0) ∧ (∀ v w, B v w = B w v) ∧
      (∀ v w, ⟪u 0, B v w⟫_ℝ = 0 ∧ ∀ x, ⟪L x, B v w⟫_ℝ = 0) ∧
      (∀ v w, ⟪B v v, B w w⟫_ℝ = ‖B v w‖ ^ 2) ∧
      (∀ v, v ≠ 0 → 0 < ⟪a, B v v⟫_ℝ) ∧
      ∀ v : V, v ≠ 0 → ∃ (c : ℝ) (R : ℝ × V → F), 0 < c ∧
        c ^ 3 * ‖B v v‖ ^ 2 = 3 ∧ R (0, v) = c • B v v ∧
        ContDiffAt ℝ ∞ R (0, v) ∧
        ∀ᶠ z in 𝓝 ((0 : ℝ), v), 0 < z.1 → ∃ r : ℝ, 0 < r ∧
          ⟪u 0, u (r • z.2)⟫_ℝ - 1 = z.1 ^ 3 * r ∧
          R z = (z.1 * r)⁻¹ • (u (r • z.2) - u 0 - r • L z.2) - z.1 ^ 2 • u 0 := by
  dsimp only
  let D1 : V → (V →L[ℝ] F) := fderiv ℝ u
  let D2 : V → (V →L[ℝ] V →L[ℝ] F) := fderiv ℝ D1
  let D3 : V → (V →L[ℝ] V →L[ℝ] V →L[ℝ] F) := fderiv ℝ D2
  let L : V →L[ℝ] F := D1 0
  let B : V →L[ℝ] V →L[ℝ] F := D2 0
  have hD1 : ContDiff ℝ ∞ D1 := hu.fderiv_right (by simp)
  have hD2 : ContDiff ℝ ∞ D2 := hD1.fderiv_right (by simp)
  have h2le : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  -- Basic values at 0
  have hloc0 := hloc.self_of_nhds
  have hu0_sq : ‖u 0‖ ^ 2 = 1 := by simpa using hloc0.1
  have hu0_inner : ⟪u 0, u 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu0_sq]
  -- Polarization of D1 near 0
  have hinner_D1 : ∀ᶠ x in 𝓝 (0 : V), ∀ v w, ⟪D1 x v, D1 x w⟫_ℝ = ⟪v, w⟫_ℝ := by
    filter_upwards [hloc] with x hx v w
    have h1 := hx.2.1 (v + w)
    have h2 := hx.2.1 v
    have h3 := hx.2.1 w
    have hsq1 : ‖D1 x v + D1 x w‖ ^ 2 = ‖v + w‖ ^ 2 := by
      rw [← map_add, h1]
    rw [norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq1
    linarith
  -- Symmetry of D2 globally
  have hD2_symm : ∀ x v w, D2 x v w = D2 x w v := fun x v w =>
    (hu.contDiffAt (x := x)).isSymmSndFDerivAt h2le v w
  -- Differentiate ‖u x‖^2 = 1 + ‖x‖^2 near 0
  have h_u_D1 : ∀ᶠ x in 𝓝 (0 : V), ∀ w, ⟪u x, D1 x w⟫_ℝ = ⟪x, w⟫_ℝ := by
    filter_upwards [hloc.eventually_nhds] with x hx w
    have heq : (fun y => ⟪u y, u y⟫_ℝ) =ᶠ[𝓝 x] (fun y => 1 + ⟪y, y⟫_ℝ) := by
      filter_upwards [hx] with y hy
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy.1]
    have hL : HasFDerivAt (fun y => ⟪u y, u y⟫_ℝ) _ x :=
      (hu.differentiable (by simp) x).hasFDerivAt.inner ℝ (hu.differentiable (by simp) x).hasFDerivAt
    have hR : HasFDerivAt (fun y => (1 : ℝ) + ⟪y, y⟫_ℝ) _ x :=
      (hasFDerivAt_const (1 : ℝ) x).add ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x))
    have huniq := hL.unique (hR.congr_of_eventuallyEq heq)
    have hw := DFunLike.congr_fun huniq w
    simp only [zero_add, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      id_eq] at hw
    change ⟪u x, D1 x w⟫_ℝ + ⟪D1 x w, u x⟫_ℝ = ⟪x, w⟫_ℝ + ⟪w, x⟫_ℝ at hw
    rw [real_inner_comm (u x) (D1 x w), real_inner_comm x w] at hw
    linarith
  have h_u0_L : ∀ v, ⟪u 0, L v⟫_ℝ = 0 := by
    intro v
    have h := h_u_D1.self_of_nhds v
    simpa [L] using h
  -- Differentiate ⟪u x, D1 x w⟫ = ⟪x, w⟫ near 0
  have h_u_D2 : ∀ᶠ x in 𝓝 (0 : V), ∀ v w, ⟪u x, D2 x v w⟫_ℝ = 0 := by
    filter_upwards [h_u_D1.eventually_nhds, hinner_D1] with x hx hnx v w
    have heq : (fun y => ⟪u y, D1 y w⟫_ℝ) =ᶠ[𝓝 x] (fun y => ⟪y, w⟫_ℝ) := by
      filter_upwards [hx] with y hy
      exact hy w
    have hD1w : HasFDerivAt (fun y => D1 y w) ((ContinuousLinearMap.apply ℝ F w).comp (D2 x)) x :=
      (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x (hD1.differentiable (by simp) x).hasFDerivAt
    have hL : HasFDerivAt (fun y => ⟪u y, D1 y w⟫_ℝ) _ x :=
      (hu.differentiable (by simp) x).hasFDerivAt.inner ℝ hD1w
    have hR : HasFDerivAt (fun y => ⟪y, w⟫_ℝ) _ x :=
      (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const w x)
    have huniq := hL.unique (hR.congr_of_eventuallyEq heq)
    have hv := DFunLike.congr_fun huniq v
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply, zero_apply,
      inner_zero_right, zero_add] at hv
    rw [hnx v w] at hv
    linarith
  -- Differentiate ⟪D1 x y, D1 x z⟫ = ⟪y, z⟫ near 0
  have h_D1_D2_sum : ∀ᶠ x in 𝓝 (0 : V), ∀ v y z,
      ⟪D2 x v y, D1 x z⟫_ℝ + ⟪D1 x y, D2 x v z⟫_ℝ = 0 := by
    filter_upwards [hinner_D1.eventually_nhds] with x hx v y z
    have heq : (fun p => ⟪D1 p y, D1 p z⟫_ℝ) =ᶠ[𝓝 x] (fun _ => ⟪y, z⟫_ℝ) := by
      filter_upwards [hx] with p hp
      exact hp y z
    have hD1y : HasFDerivAt (fun p => D1 p y) ((ContinuousLinearMap.apply ℝ F y).comp (D2 x)) x :=
      (ContinuousLinearMap.apply ℝ F y).hasFDerivAt.comp x (hD1.differentiable (by simp) x).hasFDerivAt
    have hD1z : HasFDerivAt (fun p => D1 p z) ((ContinuousLinearMap.apply ℝ F z).comp (D2 x)) x :=
      (ContinuousLinearMap.apply ℝ F z).hasFDerivAt.comp x (hD1.differentiable (by simp) x).hasFDerivAt
    have huniq := (hD1y.inner ℝ hD1z).unique ((hasFDerivAt_const ⟪y, z⟫_ℝ x).congr_of_eventuallyEq heq)
    have hv := DFunLike.congr_fun huniq v
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.apply_apply, zero_apply] at hv
    linarith
  -- Koszul identity: ⟪D1 x z, D2 x v y⟫ = 0 near 0
  have h_D1_D2 : ∀ᶠ x in 𝓝 (0 : V), ∀ z v y, ⟪D1 x z, D2 x v y⟫_ℝ = 0 := by
    filter_upwards [h_D1_D2_sum] with x hx z v y
    have e1 := hx v y z
    have e2 := hx y z v
    have e3 := hx z v y
    rw [hD2_symm x y z, hD2_symm x y v] at e2
    rw [hD2_symm x z v, hD2_symm x z y] at e3
    rw [real_inner_comm (D1 x z) (D2 x v y)] at e1
    rw [real_inner_comm (D1 x v) (D2 x z y), hD2_symm x z y] at e2
    rw [real_inner_comm (D1 x y) (D2 x v z)] at e3
    linarith
  -- Helper for HasFDerivAt of x ↦ D2 x b c at 0
  have hD2_ev : ∀ b c : V,
      HasFDerivAt (fun x => D2 x b c)
        ((ContinuousLinearMap.apply ℝ F c).comp
          ((ContinuousLinearMap.apply ℝ (V →L[ℝ] F) b).comp (D3 0))) 0 := by
    intro b c
    have hD2_d : HasFDerivAt D2 (D3 0) (0 : V) := (hD2.differentiable (by simp) (0 : V)).hasFDerivAt
    have h1 := (hD2_d.clm_apply (hasFDerivAt_const b (0 : V))).clm_apply (hasFDerivAt_const c (0 : V))
    convert h1 using 1
    ext d
    simp
  -- Symmetry of D3 0
  have hD3_symm : ∀ v w, D3 0 v v w = D3 0 w v v := by
    intro v w
    have h12 : D3 0 v w = D3 0 w v := (hD1.contDiffAt (x := 0)).isSymmSndFDerivAt h2le v w
    have hfun : (fun x => D2 x v w) = (fun x => D2 x w v) := funext fun x => hD2_symm x v w
    have hL := hD2_ev v w
    have hR := hD2_ev w v
    rw [← hfun] at hR
    have h23 := DFunLike.congr_fun (hL.unique hR) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h23
    calc D3 0 v v w = D3 0 v w v := h23
      _ = D3 0 w v v := congrArg (fun f => f v) h12
  -- Gauss equation
  have hGauss : ∀ v w, ⟪B v v, B w w⟫_ℝ = ‖B v w‖ ^ 2 := by
    intro v w
    have hdiff_perp : ∀ a b c d : V,
        ⟪D2 0 d a, D2 0 b c⟫_ℝ + ⟪D1 0 a, D3 0 d b c⟫_ℝ = 0 := by
      intro a b c d
      have heq : (fun x => ⟪D1 x a, D2 x b c⟫_ℝ) =ᶠ[𝓝 (0 : V)] (fun _ => (0 : ℝ)) := by
        filter_upwards [h_D1_D2] with x hx
        exact hx a b c
      have hd1 : HasFDerivAt (fun x => D1 x a)
          ((ContinuousLinearMap.apply ℝ F a).comp (D2 0)) (0 : V) :=
        (ContinuousLinearMap.apply ℝ F a).hasFDerivAt.comp (0 : V)
          (hD1.differentiable (by simp) (0 : V)).hasFDerivAt
      have hd2 := hD2_ev b c
      have huniq := (hd1.inner ℝ hd2).unique ((hasFDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq heq)
      have hd' := DFunLike.congr_fun huniq d
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.apply_apply,
        zero_apply] at hd'
      linarith
    have e1 := hdiff_perp w v w v
    have e2 := hdiff_perp w v v w
    rw [hD3_symm v w] at e1
    rw [real_inner_self_eq_norm_sq] at e1
    rw [real_inner_comm (D2 0 v v) (D2 0 w w)] at e2
    change ‖B v w‖ ^ 2 + ⟪D1 0 w, D3 0 w v v⟫_ℝ = 0 at e1
    change ⟪B v v, B w w⟫_ℝ + ⟪D1 0 w, D3 0 w v v⟫_ℝ = 0 at e2
    linarith
  -- Height inequality: ∀ v ≠ 0, 0 < ⟪a, B v v⟫_ℝ
  have hHeight : ∀ v : V, v ≠ 0 → 0 < ⟪a, B v v⟫_ℝ := by
    intro v hv
    let h1 : ℝ → ℝ := fun t => ⟪a, u (t • v)⟫_ℝ
    let q : ℝ → ℝ := fun t => 1 + t ^ 2 * ‖v‖ ^ 2
    let h2 : ℝ → ℝ := fun t => Real.sqrt (q t)
    let h : ℝ → ℝ := fun t => h1 t - ⟪a, u 0⟫_ℝ * h2 t
    have hq_pos : ∀ t : ℝ, 0 < q t := fun t => by dsimp [q]; positivity
    have hq_cd : ContDiff ℝ ∞ q := by
      dsimp [q]
      fun_prop
    have hh2_cd : ContDiff ℝ ∞ h2 := hq_cd.sqrt fun t => (hq_pos t).ne'
    have hh1_cd : ContDiff ℝ ∞ h1 := by
      have hcomp : ContDiff ℝ ∞ (fun t : ℝ => u (t • v)) :=
        hu.comp (contDiff_id.smul contDiff_const)
      exact contDiff_const.inner ℝ hcomp
    have hh_cd : ContDiff ℝ ∞ h := hh1_cd.sub (contDiff_const.mul hh2_cd)
    have hmin : IsLocalMin h 0 := by
      have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      have htend : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : V)) := by
        simpa using hcont.tendsto (0 : ℝ)
      have hpull := htend.eventually hloc
      filter_upwards [hpull] with t ht
      have hh0 : h 0 = 0 := by simp [h, h1, h2, q]
      rw [hh0]
      have hnorm : ‖u (t • v)‖ = h2 t := by
        have hsq : ‖u (t • v)‖ ^ 2 = q t := by
          rw [ht.1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        calc ‖u (t • v)‖ = Real.sqrt (‖u (t • v)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = h2 t := by rw [hsq]
      have hineq := ht.2.2
      rw [hnorm] at hineq
      dsimp [h, h1]
      linarith
    have hd2_nonneg : 0 ≤ deriv (deriv h) 0 := second_deriv_nonneg_of_isLocalMin hh_cd hmin
    have hγ_d1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => u (s • v)) (D1 (t • v) v) t := by
      intro t
      have hsmul : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v
      exact (hu.differentiable (by simp) (t • v)).hasFDerivAt.comp_hasDerivAt t hsmul
    have hγ_d2 : HasDerivAt (fun s : ℝ => D1 (s • v) v) (B v v) 0 := by
      have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hstep : HasFDerivAt (fun x => D1 x v) ((ContinuousLinearMap.apply ℝ F v).comp (D2 0)) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp (0 : V)
          (hD1.differentiable (by simp) (0 : V)).hasFDerivAt
      exact hstep.comp_hasDerivAt 0 hsmul
    have hh1_d1 : deriv h1 = fun t => ⟪a, D1 (t • v) v⟫_ℝ := by
      ext t
      exact ((hasDerivAt_const t a).inner ℝ (hγ_d1 t)).deriv.trans (by simp)
    have hh1_d2 : HasDerivAt (deriv h1) ⟪a, B v v⟫_ℝ 0 := by
      rw [hh1_d1]
      simpa using (hasDerivAt_const (0 : ℝ) a).inner ℝ hγ_d2
    have hq_d1 : ∀ t : ℝ, HasDerivAt q (2 * t * ‖v‖ ^ 2) t := by
      intro t
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa [q] using (hp.mul_const (‖v‖ ^ 2)).const_add 1
    have hh2_d1 : deriv h2 = fun t => (t * ‖v‖ ^ 2) / h2 t := by
      ext t
      have hd := (hq_d1 t).sqrt (hq_pos t).ne'
      rw [hd.deriv]
      dsimp [h2]
      ring
    have hh2_d2 : HasDerivAt (deriv h2) (‖v‖ ^ 2) 0 := by
      rw [hh2_d1]
      have hnum : HasDerivAt (fun t : ℝ => t * ‖v‖ ^ 2) (‖v‖ ^ 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖v‖ ^ 2)
      have hden : HasDerivAt h2 0 0 := by
        have hd := (hq_d1 0).sqrt (hq_pos 0).ne'
        simpa using hd
      have hq0 : h2 0 = 1 := by simp [h2, q]
      have hdiv := hnum.fun_div hden (by rw [hq0]; exact one_ne_zero)
      simpa [hq0] using hdiv
    have hh_d1 : deriv h = fun t => deriv h1 t - ⟪a, u 0⟫_ℝ * deriv h2 t := by
      ext t
      have hd1 := hh1_cd.differentiable (by simp) t |>.hasDerivAt
      have hd2 := hh2_cd.differentiable (by simp) t |>.hasDerivAt
      exact (hd1.sub (hd2.const_mul _)).deriv
    have hh_d2 : deriv (deriv h) 0 = ⟪a, B v v⟫_ℝ - ⟪a, u 0⟫_ℝ * ‖v‖ ^ 2 := by
      rw [hh_d1]
      exact (hh1_d2.sub (hh2_d2.const_mul _)).deriv
    rw [hh_d2] at hd2_nonneg
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith
  -- Fourth-order ray derivatives of f(z) = ⟪u 0, u z⟫
  let f : V → ℝ := fun z => ⟪u 0, u z⟫_ℝ
  have hf : ContDiff ℝ ∞ f := contDiff_const.inner ℝ hu
  have hiter_f : ∀ w : V,
      iteratedFDeriv ℝ 0 f 0 (fun _ => w) = 1 ∧
      iteratedFDeriv ℝ 1 f 0 (fun _ => w) = 0 ∧
      iteratedFDeriv ℝ 2 f 0 (fun _ => w) = 0 ∧
      iteratedFDeriv ℝ 3 f 0 (fun _ => w) = 0 ∧
      iteratedFDeriv ℝ 4 f 0 (fun _ => w) = ‖B w w‖ ^ 2 := by
    intro w
    let γ : ℝ → F := fun s => u (s • w)
    have hγ : ContDiff ℝ ∞ γ := hu.comp (contDiff_id.smul contDiff_const)
    have hγ1 : deriv γ = fun s => D1 (s • w) w := by
      ext s
      have hsmul : HasDerivAt (fun r : ℝ => r • w) w s := by
        simpa using (hasDerivAt_id s).smul_const w
      exact ((hu.differentiable (by simp) (s • w)).hasFDerivAt.comp_hasDerivAt s hsmul).deriv
    have hγ2 : deriv (deriv γ) = fun s => D2 (s • w) w w := by
      rw [hγ1]
      ext s
      have hsmul : HasDerivAt (fun r : ℝ => r • w) w s := by
        simpa using (hasDerivAt_id s).smul_const w
      have hstep : HasFDerivAt (fun x => D1 x w)
          ((ContinuousLinearMap.apply ℝ F w).comp (D2 (s • w))) (s • w) :=
        (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp (s • w)
          (hD1.differentiable (by simp) (s • w)).hasFDerivAt
      exact (hstep.comp_hasDerivAt s hsmul).deriv
    let γ1 := deriv γ
    let γ2 := deriv γ1
    let γ3 := deriv γ2
    let γ4 := deriv γ3
    have hγ1_cd : ContDiff ℝ ∞ γ1 := (contDiff_infty_iff_deriv.mp hγ).2
    have hγ2_cd : ContDiff ℝ ∞ γ2 := (contDiff_infty_iff_deriv.mp hγ1_cd).2
    have hγ3_cd : ContDiff ℝ ∞ γ3 := (contDiff_infty_iff_deriv.mp hγ2_cd).2
    have hcont : Continuous (fun s : ℝ => s • w) := continuous_id.smul continuous_const
    have htend : Tendsto (fun s : ℝ => s • w) (𝓝 (0 : ℝ)) (𝓝 (0 : V)) := by
      simpa using hcont.tendsto (0 : ℝ)
    have he_u_γ2 : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪γ s, γ2 s⟫_ℝ = 0 := by
      filter_upwards [htend.eventually h_u_D2] with s hs
      change ⟪u (s • w), deriv (deriv γ) s⟫_ℝ = 0
      rw [hγ2]
      exact hs w w
    have he_γ1_γ2 : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪γ1 s, γ2 s⟫_ℝ = 0 := by
      filter_upwards [htend.eventually h_D1_D2] with s hs
      change ⟪deriv γ s, deriv (deriv γ) s⟫_ℝ = 0
      rw [hγ2, hγ1]
      exact hs w w w
    have he_u_γ3 : ∀ᶠ s in 𝓝 (0 : ℝ), ⟪γ s, γ3 s⟫_ℝ = 0 := by
      filter_upwards [he_u_γ2.eventually_nhds, he_γ1_γ2] with s hs h12
      have hL := (hγ.differentiable (by simp) s).hasDerivAt.inner ℝ
        (hγ2_cd.differentiable (by simp) s).hasDerivAt
      have hR := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hs
      have huniq := hL.unique hR
      change ⟪γ s, γ3 s⟫_ℝ + ⟪γ1 s, γ2 s⟫_ℝ = 0 at huniq
      linarith
    have h_γ1_γ3_0 : ⟪γ1 0, γ3 0⟫_ℝ = -‖B w w‖ ^ 2 := by
      have hL := (hγ1_cd.differentiable (by simp) 0).hasDerivAt.inner ℝ
        (hγ2_cd.differentiable (by simp) 0).hasDerivAt
      have hR := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he_γ1_γ2
      have huniq := hL.unique hR
      have hγ2_0 : γ2 0 = B w w := by
        change deriv (deriv γ) 0 = B w w
        rw [hγ2]
        simp [B]
      change ⟪γ1 0, γ3 0⟫_ℝ + ⟪γ2 0, γ2 0⟫_ℝ = 0 at huniq
      rw [hγ2_0, real_inner_self_eq_norm_sq] at huniq
      linarith
    have h_u0_γ4 : ⟪u 0, γ4 0⟫_ℝ = ‖B w w‖ ^ 2 := by
      have hL := (hγ.differentiable (by simp) 0).hasDerivAt.inner ℝ
        (hγ3_cd.differentiable (by simp) 0).hasDerivAt
      have hR := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he_u_γ3
      have huniq := hL.unique hR
      have hγ_0 : γ 0 = u 0 := by simp [γ]
      change ⟪γ 0, γ4 0⟫_ℝ + ⟪γ1 0, γ3 0⟫_ℝ = 0 at huniq
      rw [hγ_0, h_γ1_γ3_0] at huniq
      linarith
    have h_u0_γ3 : ⟪u 0, γ3 0⟫_ℝ = 0 := by
      have h0 := he_u_γ3.self_of_nhds
      simpa [γ] using h0
    have h_u0_γ2 : ⟪u 0, γ2 0⟫_ℝ = 0 := by
      have h0 := he_u_γ2.self_of_nhds
      simpa [γ] using h0
    have h_u0_γ1 : ⟪u 0, γ1 0⟫_ℝ = 0 := by
      change ⟪u 0, deriv γ 0⟫_ℝ = 0
      rw [hγ1]
      simpa [L] using h_u0_L w
    have hstep : ∀ k : ℕ, iteratedFDeriv ℝ k f 0 (fun _ => w) = ⟪u 0, iteratedDeriv k γ 0⟫_ℝ := by
      intro k
      have h1 := (iteratedDeriv_comp_smul hf w k 0).symm
      rw [zero_smul] at h1
      rw [h1]
      exact iteratedDeriv_inner_const_left (u 0) hγ k 0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep 0, iteratedDeriv_zero]; simpa [γ] using hu0_inner
    · rw [hstep 1, iteratedDeriv_one]; exact h_u0_γ1
    · rw [hstep 2, iteratedDeriv_succ, iteratedDeriv_one]; exact h_u0_γ2
    · rw [hstep 3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; exact h_u0_γ3
    · rw [hstep 4, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      exact h_u0_γ4
  -- Relate iteratedFDeriv ℝ 2 u 0 (fun _ => w) = B w w
  have hiter_u2 : ∀ w : V, iteratedFDeriv ℝ 2 u 0 (fun _ => w) = B w w := by
    intro w
    have h1 := (iteratedDeriv_comp_smul hu w 2 0).symm
    rw [zero_smul] at h1
    rw [h1, iteratedDeriv_succ, iteratedDeriv_one]
    have hγ1 : deriv (fun s : ℝ => u (s • w)) = fun s => D1 (s • w) w := by
      ext s
      have hsmul : HasDerivAt (fun r : ℝ => r • w) w s := by
        simpa using (hasDerivAt_id s).smul_const w
      exact ((hu.differentiable (by simp) (s • w)).hasFDerivAt.comp_hasDerivAt s hsmul).deriv
    rw [hγ1]
    have hsmul : HasDerivAt (fun r : ℝ => r • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hstep : HasFDerivAt (fun x => D1 x w)
        ((ContinuousLinearMap.apply ℝ F w).comp (D2 0)) ((0 : ℝ) • w) := by
      rw [zero_smul]
      exact (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp (0 : V)
        (hD1.differentiable (by simp) (0 : V)).hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => D1 (s • w) w) (B w w) 0 := by
      exact hstep.comp_hasDerivAt 0 hsmul
    exact hd.deriv
  -- Construct smooth remainder quotients φ and ψ via Taylor integral remainder
  let φ : ℝ × V → ℝ := fun p =>
    (6 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * iteratedFDeriv ℝ 4 f ((t * p.1) • p.2) (fun _ => p.2)
  let ψ : ℝ × V → F := fun p =>
    ∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 u ((t * p.1) • p.2) (fun _ => p.2)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    let G : (ℝ × V) → ℝ → ℝ := fun p t =>
      (1 - t) ^ 3 * iteratedFDeriv ℝ 4 f ((t * p.1) • p.2) (fun _ => p.2)
    have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
      have h1 : ContDiff ℝ ∞ (fun q : (ℝ × V) × ℝ => (1 - q.2) ^ 3) := by fun_prop
      have hle4 : ∞ + (4 : WithTop ℕ∞) ≤ ∞ := by
        change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((4 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top
      have hM : ContDiff ℝ ∞ (fun q : (ℝ × V) × ℝ =>
          iteratedFDeriv ℝ 4 f ((q.2 * q.1.1) • q.1.2)) :=
        (hf.iteratedFDeriv_right hle4).comp
          ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).smul
            (contDiff_snd.comp contDiff_fst))
      have h2 := contDiff_multilinear_diag 4 hM (contDiff_snd.comp contDiff_fst)
      exact h1.mul h2
    exact contDiff_const.mul (contDiff_intervalIntegral G hG)
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    let G : (ℝ × V) → ℝ → F := fun p t =>
      (1 - t) • iteratedFDeriv ℝ 2 u ((t * p.1) • p.2) (fun _ => p.2)
    have hG : ContDiff ℝ ∞ (Function.uncurry G) := by
      have h1 : ContDiff ℝ ∞ (fun q : (ℝ × V) × ℝ => 1 - q.2) := by fun_prop
      have hle2 : ∞ + (2 : WithTop ℕ∞) ≤ ∞ := by
        change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top
      have hM : ContDiff ℝ ∞ (fun q : (ℝ × V) × ℝ =>
          iteratedFDeriv ℝ 2 u ((q.2 * q.1.1) • q.1.2)) :=
        (hu.iteratedFDeriv_right hle2).comp
          ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).smul
            (contDiff_snd.comp contDiff_fst))
      have h2 := contDiff_multilinear_diag 2 hM (contDiff_snd.comp contDiff_fst)
      exact h1.smul h2
    exact contDiff_intervalIntegral G hG
  -- Identities for φ and ψ
  have hφ_eq : ∀ (r : ℝ) (w : V), ⟪u 0, u (r • w)⟫_ℝ - 1 = r ^ 4 * φ (r, w) := by
    intro r w
    have h4le : ((3 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := (0 : V)) (y := r • w) (n := 3)
      (fun t _ => (hf.contDiffAt (x := 0 + t • (r • w))).of_le h4le)
    simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at htay
    have hk := hiter_f w
    have hsmul : ∀ k : ℕ, iteratedFDeriv ℝ k f 0 (fun _ => r • w) =
        r ^ k * iteratedFDeriv ℝ k f 0 (fun _ => w) := by
      intro k
      have hm := (iteratedFDeriv ℝ k f 0).map_smul_univ (fun _ : Fin k => r) (fun _ => w)
      simpa [Finset.prod_const, Finset.card_fin] using hm
    rw [hsmul 0, hsmul 1, hsmul 2, hsmul 3, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1] at htay
    have hint : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 • iteratedFDeriv ℝ 4 f (t • (r • w)) (fun _ => r • w)) =
        r ^ 4 * ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * iteratedFDeriv ℝ 4 f ((t * r) • w) (fun _ => w) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [smul_smul, smul_eq_mul]
      have hm := (iteratedFDeriv ℝ 4 f ((t * r) • w)).map_smul_univ (fun _ : Fin 4 => r) (fun _ => w)
      simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul] at hm
      rw [hm]
      ring
    rw [hint] at htay
    change f (r • w) = _ at htay
    have h3f : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    simp only [Nat.factorial, pow_zero, Nat.cast_one, inv_one, mul_one, mul_zero, smul_eq_mul,
      add_zero] at htay
    change f (r • w) - 1 = r ^ 4 * ((6 : ℝ)⁻¹ * _)
    linarith [htay, h3f]
  have hφ_zero : ∀ w : V, φ (0, w) = ‖B w w‖ ^ 2 / 24 := by
    intro w
    dsimp [φ]
    simp only [mul_zero, zero_smul, (hiter_f w).2.2.2.2]
    rw [intervalIntegral.integral_mul_const]
    have hint : ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 = 1 / 4 := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => -(1 - s) ^ 4 / 4) ((1 - t) ^ 3) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
        have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 4) (4 * (1 - t) ^ 3 * (-1)) t := by
          simpa using h1.fun_pow 4
        have h3 : HasDerivAt (fun s : ℝ => -(1 - s) ^ 4 / 4)
            (-(4 * (1 - t) ^ 3 * (-1)) / 4) t := (h2.fun_neg).div_const 4
        convert h3 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ 3).intervalIntegrable 0 1)]
      norm_num
    rw [hint]
    ring
  have hψ_eq : ∀ (r : ℝ) (w : V), u (r • w) - u 0 - r • L w = r ^ 2 • ψ (r, w) := by
    intro r w
    have h2le' : ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := u) (x := (0 : V)) (y := r • w) (n := 1)
      (fun t _ => (hu.contDiffAt (x := 0 + t • (r • w))).of_le h2le')
    simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial, Nat.succ_eq_add_one, mul_one, Nat.cast_one, inv_one, one_smul,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, pow_one] at htay
    have hLrw : fderiv ℝ u 0 (r • w) = r • L w := by
      change D1 0 (r • w) = r • D1 0 w
      exact map_smul (D1 0) r w
    have hint : (∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 u (t • (r • w)) (fun _ => r • w)) =
        r ^ 2 • ψ (r, w) := by
      dsimp [ψ]
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [smul_smul]
      have hm := (iteratedFDeriv ℝ 2 u ((t * r) • w)).map_smul_univ (fun _ : Fin 2 => r) (fun _ => w)
      simp only [Finset.prod_const, Finset.card_fin] at hm
      rw [hm, smul_smul, smul_smul, mul_comm (1 - t) (r ^ 2)]
    rw [hLrw, hint] at htay
    rw [htay]
    abel
  have hψ_zero : ∀ w : V, ψ (0, w) = (2 : ℝ)⁻¹ • B w w := by
    intro w
    dsimp [ψ]
    simp only [mul_zero, zero_smul, hiter_u2 w]
    rw [intervalIntegral.integral_smul_const]
    have hint : ∫ t in (0 : ℝ)..1, (1 - t) = (2 : ℝ)⁻¹ := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
        intro t _
        have h1 := hasDerivAt_id t
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        have h3 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - 2 * t / 2) t := h1.fun_sub h2
        convert h3 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ => 1 - t).intervalIntegrable 0 1)]
      norm_num
    rw [hint]
  -- Assemble the existential statement with B
  refine ⟨B, h_u0_L, hD2_symm 0, ?_, hGauss, hHeight, ?_⟩
  · intro v w
    exact ⟨h_u_D2.self_of_nhds v w, fun x => h_D1_D2.self_of_nhds x v w⟩
  · intro v hv
    have hBvv_ne : B v v ≠ 0 := by
      intro h0
      have hpos := hHeight v hv
      rw [h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    have hBvv_sq_pos : 0 < ‖B v v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hBvv_ne)
    let d₀ : ℝ := (24 / ‖B v v‖ ^ 2) ^ ((1 : ℝ) / 3)
    have hd₀_pos : 0 < d₀ := Real.rpow_pos_of_pos (by positivity) _
    have hd₀_cube : d₀ ^ 3 = 24 / ‖B v v‖ ^ 2 := by
      dsimp [d₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    let c : ℝ := d₀ / 2
    have hc_pos : 0 < c := by positivity
    have hc_eq : c ^ 3 * ‖B v v‖ ^ 2 = 3 := by
      have h1 : c ^ 3 = d₀ ^ 3 / 8 := by dsimp [c]; ring
      rw [h1, hd₀_cube]
      field_simp [hBvv_sq_pos.ne']
      norm_num
    -- Implicit Function Theorem on Φ ((s, w), d) = d ^ 3 * φ (s * d, w) - 1
    let Φ : (ℝ × V) × ℝ → ℝ := fun p => p.2 ^ 3 * φ (p.1.1 * p.2, p.1.2) - 1
    have hΦ_cd : ContDiff ℝ ∞ Φ := by
      have harg : ContDiff ℝ ∞ (fun p : (ℝ × V) × ℝ => (p.1.1 * p.2, p.1.2)) :=
        ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
          (contDiff_snd.comp contDiff_fst)
      exact ((contDiff_snd.pow 3).mul (hφ_cd.comp harg)).sub contDiff_const
    have hΦ_zero : Φ ((0, v), d₀) = 0 := by
      dsimp [Φ]
      rw [zero_mul, hφ_zero v, hd₀_cube]
      field_simp [hBvv_sq_pos.ne']
      ring
    have hΦ_inv : (fderiv ℝ Φ ((0, v), d₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × V) ℝ).IsInvertible := by
      apply real_clm_isInvertible_of_ne_zero
      have hcomp : HasFDerivAt (fun d : ℝ => Φ ((0, v), d))
          (fderiv ℝ Φ ((0, v), d₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × V) ℝ) d₀ := by
        have h1 := (hΦ_cd.differentiable (by simp) ((0, v), d₀)).hasFDerivAt
        have hinr : (0 : ℝ →L[ℝ] ℝ × V).prod (ContinuousLinearMap.id ℝ ℝ) =
            ContinuousLinearMap.inr ℝ (ℝ × V) ℝ := ContinuousLinearMap.ext fun t => by simp
        have h2 : HasFDerivAt (fun d : ℝ => ((0, v), d))
            (ContinuousLinearMap.inr ℝ (ℝ × V) ℝ) d₀ := by
          rw [← hinr]
          exact (hasFDerivAt_const ((0 : ℝ), v) d₀).prodMk (hasFDerivAt_id d₀)
        exact h1.comp d₀ h2
      have hfun : (fun d : ℝ => Φ ((0, v), d)) = fun d : ℝ => d ^ 3 * φ (0, v) - 1 := by
        ext d
        simp [Φ]
      have hd : HasDerivAt (fun d : ℝ => d ^ 3 * φ (0, v) - 1) (3 * d₀ ^ 2 * φ (0, v)) d₀ := by
        simpa using ((hasDerivAt_pow 3 d₀).mul_const (φ (0, v))).sub_const 1
      rw [hfun] at hcomp
      have hval : (fderiv ℝ Φ ((0, v), d₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × V) ℝ) 1 =
          3 * d₀ ^ 2 * φ (0, v) := by
        simpa using DFunLike.congr_fun (hcomp.unique hd.hasFDerivAt) 1
      rw [hval, hφ_zero v]
      positivity
    let d : ℝ × V → ℝ := hΦ_cd.contDiffAt.implicitFunction (by simp) hΦ_inv
    have hd_self : d (0, v) = d₀ := hΦ_cd.contDiffAt.implicitFunction_apply_self (by simp) hΦ_inv
    have hd_cd : ContDiffAt ℝ ∞ d (0, v) :=
      hΦ_cd.contDiffAt.contDiffAt_implicitFunction (by simp) hΦ_inv
    have hd_eq : ∀ᶠ z in 𝓝 ((0 : ℝ), v), Φ (z, d z) = Φ ((0, v), d₀) :=
      hΦ_cd.contDiffAt.eventually_apply_implicitFunction (by simp) hΦ_inv
    have hd_pos : ∀ᶠ z in 𝓝 ((0 : ℝ), v), 0 < d z := by
      have hcont : ContinuousAt d (0, v) := hd_cd.continuousAt
      exact hcont.eventually (Ioi_mem_nhds (by rw [hd_self]; exact hd₀_pos))
    let R : ℝ × V → F := fun z => d z • ψ (z.1 * d z, z.2) - z.1 ^ 2 • u 0
    have hR_val : R (0, v) = c • B v v := by
      dsimp [R]
      rw [hd_self, zero_mul, hψ_zero v, zero_pow two_ne_zero, zero_smul, sub_zero, smul_smul]
      congr 1
    have hR_cd : ContDiffAt ℝ ∞ R (0, v) := by
      have harg : ContDiffAt ℝ ∞ (fun z : ℝ × V => (z.1 * d z, z.2)) (0, v) :=
        (contDiffAt_fst.mul hd_cd).prodMk contDiffAt_snd
      have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × V => d z • ψ (z.1 * d z, z.2)) (0, v) :=
        hd_cd.smul (hψ_cd.contDiffAt.comp (0, v) harg)
      have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × V => z.1 ^ 2 • u 0) (0, v) :=
        (contDiffAt_fst.pow 2).smul contDiffAt_const
      exact h1.sub h2
    refine ⟨c, R, hc_pos, hc_eq, hR_val, hR_cd, ?_⟩
    filter_upwards [hd_eq, hd_pos] with z hzeq hzpos hz1
    refine ⟨z.1 * d z, mul_pos hz1 hzpos, ?_, ?_⟩
    · have hdz3 : d z ^ 3 * φ (z.1 * d z, z.2) = 1 := by
        rw [hΦ_zero] at hzeq
        dsimp [Φ] at hzeq
        linarith
      rw [hφ_eq (z.1 * d z) z.2]
      calc (z.1 * d z) ^ 4 * φ (z.1 * d z, z.2)
          = z.1 ^ 4 * d z * (d z ^ 3 * φ (z.1 * d z, z.2)) := by ring
        _ = z.1 ^ 4 * d z * 1 := by rw [hdz3]
        _ = z.1 ^ 3 * (z.1 * d z) := by ring
    · rw [hψ_eq (z.1 * d z) z.2, smul_smul]
      have hcoeff : (z.1 * (z.1 * d z))⁻¹ * (z.1 * d z) ^ 2 = d z := by
        field_simp [hz1.ne', hzpos.ne']
      rw [hcoeff]

theorem OMA.solution : OMA.R_mo_364807_R1.H1 := by
  intro n
  dsimp only
  intro u a hu ha hloc
  exact h1_general u a hu ha hloc
