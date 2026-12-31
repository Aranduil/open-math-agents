import OMAStatements.S_mo_452872

/-!
Translate the interaction ball to the origin and solve the integral equation
on a short time interval in the supremum norm. The Picard operator is smooth
and contractive, so its fixed point is smooth in the initial profile.
Equivariance then identifies the periodic lift of the terminal profile with
evaluation of the flow on the smooth translation orbit of the initial profile.
-/

open MeasureTheory Set Filter
open scoped ContDiff NNReal Topology

namespace OMA.S_mo_452872

noncomputable section

private abbrev Profile (d : ℕ) := C(Torus d, ℝ)
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def project (d : ℕ) : Euc d →+ Torus d where
  toFun z i := (z i : AddCircle (1 : ℝ))
  map_zero' := by ext i; rfl
  map_add' z w := by
    funext i
    exact (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_add (z i) (w i)

private theorem project_cont (d : ℕ) : Continuous (project d) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply _ _ i)

private theorem project_quotient (d : ℕ) : Topology.IsQuotientMap (project d) := by
  have ho : IsOpenMap (project d) :=
    (IsOpenMap.piMap (fun _ : Fin d =>
      QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)))
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenMap
  apply ho.isQuotientMap (project_cont d)
  intro x
  choose z hz using fun i : Fin d => QuotientAddGroup.mk_surjective (x i)
  exact ⟨WithLp.toLp 2 z, funext hz⟩

private def shift {d : ℕ} (a : Torus d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] : C(Torus d, F) →L[ℝ] C(Torus d, F) :=
  ContinuousMap.compCLM ℝ F ⟨fun x => a + x, continuous_const.add continuous_id⟩

private lemma shift_apply {d : ℕ} (a : Torus d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : C(Torus d, F)) (x : Torus d) :
    shift a v x = v (a + x) := rfl

private def postcomp {X F G : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) : C(X, F) →L[ℝ] C(X, G) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => L (f x), L.continuous.comp f.continuous⟩
      map_add' := by intro f g; ext x; exact L.map_add _ _
      map_smul' := by intro c f; ext x; exact L.map_smul c _ }
    ‖L‖ (fun f => (ContinuousMap.norm_le _ (by positivity)).2 fun x =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)))

private lemma postcomp_apply {X F G : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : C(X, F)) (x : X) : postcomp L f x = L (f x) := rfl

private def sine {X : Type*} [TopologicalSpace X] [CompactSpace X] (v : C(X, ℝ)) :
    C(X, ℝ) :=
  postcomp Complex.imCLM (NormedSpace.exp (postcomp (Complex.ofRealCLM.smulRight Complex.I) v))

private lemma sine_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (v : C(X, ℝ)) (x : X) : sine v x = Real.sin (v x) := by
  unfold sine
  rw [postcomp_apply]
  let e := ContinuousMap.evalAlgHom ℂ ℂ x
  have he : Continuous e := (ContinuousMap.evalCLM ℂ x).continuous
  rw [show (NormedSpace.exp _ : C(X, ℂ)) x = e (NormedSpace.exp _) from rfl,
    NormedSpace.map_exp e he, ← Complex.exp_eq_exp_ℂ]
  change (Complex.exp ((postcomp (Complex.ofRealCLM.smulRight Complex.I) v) x)).im = _
  rw [postcomp_apply]
  simp [Complex.exp_ofReal_mul_I_im]

private lemma contDiff_sine {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    ContDiff ℝ ∞ (sine (X := X)) := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : C(X, ℂ) → C(X, ℂ)) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : C(X, ℂ) → C(X, ℂ)) univ from
      fun x _ => NormedSpace.exp_analytic x).contDiff
  exact (postcomp Complex.imCLM).contDiff.comp
    (hexp.comp (postcomp (Complex.ofRealCLM.smulRight Complex.I)).contDiff)

/-- Integration against a finite measure in the second variable. -/
private def average {P X : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : C(P × X, ℝ) →L[ℝ] C(P, ℝ) := by
  let sections : C(P × X, ℝ) → C(X, C(P, ℝ)) :=
    fun f => (f.comp ⟨Prod.swap, continuous_swap⟩).curry
  have hInt : ∀ f, Integrable (sections f) μ := fun f =>
    (sections f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A (f : C(P × X, ℝ)) := ∫ x, sections f x ∂μ
  have heval (f : C(P × X, ℝ)) (p : P) : A f p = ∫ x, f (p, x) ∂μ := by
    exact (ContinuousMap.evalCLM ℝ p).integral_comp_comm (hInt f) |>.symm
  refine LinearMap.mkContinuous
    { toFun := A
      map_add' := ?_
      map_smul' := ?_ } (μ.real univ) ?_
  · intro f g
    ext p
    have h (f : C(P × X, ℝ)) : Integrable (fun x => f (p, x)) μ :=
      (ContinuousMap.evalCLM ℝ p).integrable_comp (hInt f)
    simpa only [heval, ContinuousMap.add_apply] using integral_add (h f) (h g)
  · intro c f
    ext p
    simp only [heval, ContinuousMap.smul_apply, RingHom.id_apply, integral_smul]
  · intro f
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro p
    change ‖A f p‖ ≤ _
    rw [heval, mul_comm]
    exact norm_integral_le_of_norm_le_const <| Eventually.of_forall fun x => f.norm_coe_le_norm (p,x)

private lemma average_apply {P X : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(P × X, ℝ)) (p : P) :
    average μ f p = ∫ x, f (p, x) ∂μ := by
  let g : C(X, C(P, ℝ)) := (f.comp ⟨Prod.swap, continuous_swap⟩).curry
  have hg : Integrable g μ := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  exact ((ContinuousMap.evalCLM ℝ p).integral_comp_comm hg).symm

private lemma preimage_ball_add {d : ℕ} (ε : ℝ) (x : Torus d) :
    (fun y : Torus d => x + y) ⁻¹' interactionBall d ε x = interactionBall d ε 0 := by
  ext y
  simp [interactionBall]

private abbrev vol (d : ℕ) : Measure (Torus d) := volume
private abbrev mass (d : ℕ) : ℝ := (vol d).real univ
private abbrev ballVol (d : ℕ) (ε : ℝ) : Measure (Torus d) :=
  (vol d).restrict (interactionBall d ε 0)

private lemma ballVol_le (d : ℕ) (ε : ℝ) :
    (ballVol d ε).real univ ≤ mass d :=
  ENNReal.toReal_mono (by finiteness) (Measure.restrict_le_self univ)

private def displacement {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (move : C(P × X, P)) : C(P, ℝ) →L[ℝ] C(P × X, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ move -
    ContinuousMap.compCLM ℝ ℝ ⟨Prod.fst, continuous_fst⟩

private def force {P : Type*} [TopologicalSpace P] [CompactSpace P] {d : ℕ}
    (move : C(P × Torus d, P)) (ε c : ℝ) (f : C(P, ℝ)) : C(P, ℝ) :=
  c • average (ballVol d ε) (sine (displacement move f))

private lemma force_apply {P : Type*} [TopologicalSpace P] [CompactSpace P] {d : ℕ}
    (move : C(P × Torus d, P)) (ε c : ℝ) (f : C(P, ℝ)) (p : P) :
    force move ε c f p =
      c * ∫ y in interactionBall d ε (0 : Torus d), Real.sin (f (move (p, y)) - f p) := by
  change c * average (ballVol d ε) (sine (displacement move f)) p = _
  rw [average_apply]
  simp only [sine_apply]
  rfl

private lemma contDiff_force {P : Type*} [TopologicalSpace P] [CompactSpace P] {d : ℕ}
    (move : C(P × Torus d, P)) (ε c : ℝ) : ContDiff ℝ ∞ (force move ε c) :=
  ((average (ballVol d ε)).contDiff.comp
    (contDiff_sine.comp (displacement move).contDiff)).const_smul c

private lemma norm_sine_sub (a b : ℝ) :
    ‖Real.sin a - Real.sin b‖ ≤ ‖a - b‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul a b

private lemma norm_sine_sub_sub (a b a' b' : ℝ) :
    ‖Real.sin (a - b) - Real.sin (a' - b')‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
  refine (norm_sine_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact norm_sub_le _ _

private lemma sine_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (r : ℝ) :
    Integrable (fun x => Real.sin (f x - r)) μ :=
  Integrable.of_bound (Real.continuous_sin.comp_aestronglyMeasurable
    (hf.sub aestronglyMeasurable_const)) 1
    (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (_ - r))

private def lipConst (d : ℕ) (c : ℝ) : ℝ≥0 := ⟨2 * ‖c‖ * mass d, by positivity⟩

private lemma force_lipschitz {P : Type*} [TopologicalSpace P] [CompactSpace P] {d : ℕ}
    (move : C(P × Torus d, P)) (ε c : ℝ) :
    LipschitzWith (lipConst d c) (force move ε c) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
  intro p
  simp only [ContinuousMap.sub_apply, force_apply]
  have hi (v : C(P, ℝ)) : Integrable (fun y : Torus d =>
      Real.sin (v (move (p, y)) - v p)) (ballVol d ε) :=
    sine_integrable (v.continuous.comp (move.continuous.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable _
  rw [← mul_sub, norm_mul, ← integral_sub (hi f) (hi g)]
  have he (q : P) : ‖f q - g q‖ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm q
  have hbound : ‖∫ y : Torus d, Real.sin (f (move (p, y)) - f p) -
      Real.sin (g (move (p, y)) - g p) ∂ballVol d ε‖ ≤
        (2 * ‖f - g‖) * (ballVol d ε).real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun y =>
      (norm_sine_sub_sub _ _ _ _).trans (by linarith [he (move (p, y)), he p]))
  calc
    _ ≤ ‖c‖ * ((2 * ‖f - g‖) * (ballVol d ε).real univ) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ ≤ ‖c‖ * ((2 * ‖f - g‖) * mass d) := by
      gcongr
      exact ballVol_le d ε
    _ = _ := by
      change _ = (2 * ‖c‖ * mass d) * ‖f - g‖
      ring

private def addMove (d : ℕ) : C(Torus d × Torus d, Torus d) :=
  ⟨fun p => p.1 + p.2, continuous_fst.add continuous_snd⟩

private lemma force_profile_apply {d : ℕ} (ε c : ℝ) (f : Profile d) (x : Torus d) :
    force (addMove d) ε c f x =
      c * ∫ y in interactionBall d ε x, Real.sin (f y - f x) := by
  rw [force_apply, ← preimage_ball_add ε x]
  congr 1
  exact (measurePreserving_add_left (vol d) x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding (fun y => Real.sin (f y - f x)) _

private abbrev Path (a b : ℝ) (X : Type*) [TopologicalSpace X] := C(Icc a b × X, ℝ)

private def extendPath {a b : ℝ} {X : Type*} [TopologicalSpace X]
    (hab : a ≤ b) (f : Path a b X) (t : ℝ) : C(X, ℝ) :=
  f.curry (projIcc a b hab t)

private lemma extendPath_cont {a b : ℝ} {X : Type*} [TopologicalSpace X]
    (hab : a ≤ b) (f : Path a b X) : Continuous (extendPath hab f) :=
  f.curry.continuous.comp continuous_projIcc

private lemma extendPath_norm_le {a b : ℝ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hab : a ≤ b) (f : Path a b X) (t : ℝ) : ‖extendPath hab f t‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => f.norm_coe_le_norm (_, x)

private def primitive {a b : ℝ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hab : a ≤ b) (f : Path a b X) : C(Icc a b, C(X, ℝ)) :=
  ⟨fun t => ∫ s in a..(t : ℝ), extendPath hab f s,
    (intervalIntegral.continuous_primitive
      (fun r s => (extendPath_cont hab f).intervalIntegrable r s) a).comp continuous_subtype_val⟩

private def timeIntegral {a b : ℝ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyCompactSpace X]
    (hab : a ≤ b) : Path a b X →L[ℝ] Path a b X :=
  LinearMap.mkContinuous
    { toFun := fun f => (primitive hab f).uncurry
      map_add' := by
        intro f g
        ext p
        rcases p with ⟨t, x⟩
        have h (v : Path a b X) : IntervalIntegrable (extendPath hab v) volume a (t : ℝ) :=
          (extendPath_cont hab v).intervalIntegrable a (t : ℝ)
        change (∫ s in a..(t : ℝ), extendPath hab f s + extendPath hab g s) x =
          (∫ s in a..(t : ℝ), extendPath hab f s) x + (∫ s in a..(t : ℝ), extendPath hab g s) x
        rw [intervalIntegral.integral_add (h f) (h g)]
        rfl
      map_smul' := by
        intro r f
        ext p
        rcases p with ⟨t, x⟩
        change (∫ s in a..(t : ℝ), r • extendPath hab f s) x =
          r • (∫ s in a..(t : ℝ), extendPath hab f s) x
        rw [intervalIntegral.integral_smul]
        rfl }
    (b - a) (by
      intro f
      refine (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _))).2 ?_
      rintro ⟨t, x⟩
      change ‖(∫ s in a..(t : ℝ), extendPath hab f s) x‖ ≤ _
      calc
        _ ≤ ‖∫ s in a..(t : ℝ), extendPath hab f s‖ := ContinuousMap.norm_coe_le_norm _ _
        _ ≤ ‖f‖ * |(t : ℝ) - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => extendPath_norm_le hab f s
        _ ≤ _ := by
          rw [abs_of_nonneg (sub_nonneg.mpr t.2.1), mul_comm ‖f‖]
          gcongr
          exact t.2.2)

private lemma timeIntegral_curry {a b : ℝ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyCompactSpace X]
    (hab : a ≤ b) (f : Path a b X) (t : Icc a b) :
    (timeIntegral hab f).curry t = ∫ s in a..(t : ℝ), extendPath hab f s := rfl

private lemma timeIntegral_apply {a b : ℝ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyCompactSpace X]
    (hab : a ≤ b) (f : Path a b X) (t : Icc a b) (x : X) :
    timeIntegral hab f (t, x) = ∫ s in a..(t : ℝ), f (projIcc a b hab s, x) :=
  ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
    ((extendPath_cont hab f).intervalIntegrable a (t : ℝ))).symm

private lemma timeIntegral_norm {a b : ℝ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyCompactSpace X]
    (hab : a ≤ b) : ‖(timeIntegral hab : Path a b X →L[ℝ] Path a b X)‖ ≤ b - a :=
  LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr hab) _

/-- Smooth dependence of the fixed point of a smooth contraction with additive parameter. -/
private theorem smooth_fixed_point {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (A : B → B) (hA : ContDiff ℝ ∞ A)
    {K : ℝ≥0} (hK : K < 1) (hlip : LipschitzWith K A) :
    ∃ S : B → B, ContDiff ℝ ∞ S ∧ (∀ p, S p = p + A (S p)) ∧
      (∀ p x, x = p + A x → S p = x) := by
  let hc (p : B) : ContractingWith K (fun x => p + A x) :=
    ⟨hK, by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa only [dist_add_left] using hlip.dist_le_mul x y⟩
  let S (p : B) := (hc p).fixedPoint _
  have hS (p : B) : p + A (S p) = S p := (hc p).fixedPoint_isFixedPt
  let H (x : B) : B := x - A x
  have hright (p : B) : H (S p) = p := by
    change S p - A (S p) = p
    nth_rw 1 [← hS p]
    exact add_sub_cancel_right p _
  have hleft (x : B) : S (H x) = x := by
    symm
    apply (hc (H x)).fixedPoint_unique
    change x - A x + A x = x
    exact sub_add_cancel _ _
  refine ⟨S, contDiff_iff_contDiffAt.2 (fun p => ?_), fun p => (hS p).symm, ?_⟩
  swap
  · intro p x hx
    symm
    exact (hc p).fixedPoint_unique hx.symm
  let x := S p
  have hH : ContDiffAt ℝ ∞ H x := (contDiff_id.sub hA).contDiffAt
  have hd : ‖fderiv ℝ A x‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ hlip).trans_lt (by exact_mod_cast hK)
  let L : B ≃L[ℝ] B := ContinuousLinearEquiv.ofUnit (Units.oneSub (fderiv ℝ A x) hd)
  have hderiv : HasFDerivAt H (L : B →L[ℝ] B) x := by
    exact (hasFDerivAt_id x).sub
      (((hA.differentiable (by simp)) x).hasFDerivAt)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hlocal := hH.to_localInverse hderiv hn
  rw [← hright p]
  refine hlocal.congr_of_eventuallyEq ?_
  filter_upwards [(hH.hasStrictFDerivAt' hderiv hn).eventually_right_inverse] with y hy
  exact (congrArg S hy).symm.trans (hleft _)

section Translations

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuous_shift (v : C(Torus d, F)) :
    Continuous (fun z : Euc d => shift (project d z) v) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (v.continuous.comp (((project_cont d).comp continuous_fst).add continuous_snd))

private def assembleDerivative : C(Torus d, Euc d →L[ℝ] F) →L[ℝ] Euc d →L[ℝ] C(Torus d, F) := by
  let L : C(Torus d, Euc d →L[ℝ] F) →ₗ[ℝ] Euc d →ₗ[ℝ] C(Torus d, F) :=
    LinearMap.mk₂ ℝ (fun g h => postcomp (ContinuousLinearMap.apply ℝ F h) g)
      (by intro g₁ g₂ h; ext x; rfl)
      (by intro c g h; ext x; rfl)
      (by intro g h₁ h₂; ext x; exact (g x).map_add _ _)
      (by intro c g h; ext x; exact (g x).map_smul _ _)
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(Torus d, Euc d →L[ℝ] F)) (F := Euc d) (G := C(Torus d, F))
    L 1 (fun g h => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (by positivity)).2 fun x =>
    ((g x).le_opNorm h).trans (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg h))

private lemma assembleDerivative_apply (g : C(Torus d, Euc d →L[ℝ] F)) (h : Euc d)
    (x : Torus d) : assembleDerivative g h x = g x h := rfl

/-- A uniform derivative estimate gives the derivative of translation in the supremum norm. -/
private theorem hasFDerivAt_shift (v : C(Torus d, F)) (g : C(Torus d, Euc d →L[ℝ] F))
    (hg : ∀ a : Euc d, HasFDerivAt (fun z => v (project d z)) (g (project d a)) a)
    (a : Euc d) :
    HasFDerivAt (fun z => shift (project d z) v) (assembleDerivative (shift (project d a) g)) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro e he
  have hc : Continuous (fun z : Euc d => ‖shift (project d z) g - shift (project d a) g‖) :=
    ((continuous_shift g).sub continuous_const).norm
  have hec : ContinuousAt (fun _ : Euc d => e) a := continuousAt_const
  have hs : ∀ᶠ z in 𝓝 a, ‖shift (project d z) g - shift (project d a) g‖ < e :=
    hc.continuousAt.eventually_lt hec (by simpa using he)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff_ball.1 hs
  refine Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun h hh => ?_⟩
  have hah : a + h ∈ Metric.ball a δ := by simpa [Metric.mem_ball, dist_eq_norm, add_comm a h] using hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  let err (z : Euc d) := v (project d z + x) - v (project d a + x) - g (project d a + x) (z - a)
  have hder (z : Euc d) : HasFDerivAt err (g (project d z + x) - g (project d a + x)) z := by
    obtain ⟨w, hw⟩ := (project_quotient d).surjective x
    have hz : HasFDerivAt (fun u => v (project d u + x)) (g (project d z + x)) z := by
      simpa only [Function.comp_def, id_eq, map_add, hw, ContinuousLinearMap.comp_id] using
        (hg (z + w)).comp z ((hasFDerivAt_id z).add_const w)
    have hlin : HasFDerivAt (fun u => g (project d a + x) (u - a)) (g (project d a + x)) z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (g (project d a + x)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a)
    exact (hz.sub_const _).sub hlin
  have hb (z : Euc d) (hz : z ∈ Metric.ball a δ) : ‖fderiv ℝ err z‖ ≤ e := by
    rw [(hder z).fderiv]
    exact ((shift (project d z) g - shift (project d a) g).norm_coe_le_norm x).trans
      (hsmall z hz).le
  have hm := (convex_ball a δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hder z).differentiableAt) hb (Metric.mem_ball_self hδ) hah
  simpa only [ContinuousMap.sub_apply, shift_apply, assembleDerivative_apply, ← add_sub_assoc,
    add_sub_cancel_left, err, sub_self, map_zero, sub_zero] using hm

private theorem contDiff_shift_nat (d n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : C(Torus d, F)),
      ContDiff ℝ n (fun z : Euc d => v (project d z)) →
      ContDiff ℝ n (fun z : Euc d => shift (project d z) v) := by
  induction n with
  | zero =>
    intro F _ _ v _
    simpa only [Nat.cast_zero, contDiff_zero] using continuous_shift v
  | succ n ih =>
    intro F _ _ v hv
    let V (z : Euc d) := v (project d z)
    let D := fderiv ℝ V
    have hn : (↑(n + 1) : WithTop ℕ∞) ≠ 0 := by simp
    have hvd (z : Euc d) : HasFDerivAt V (D z) z :=
      (hv.differentiable hn z).hasFDerivAt
    have hd : ContDiff ℝ n D := hv.fderiv_right (by simp)
    let q := project_quotient d
    let l := Function.surjInv q.surjective
    have hl (x : Torus d) : project d (l x) = x := Function.rightInverse_surjInv q.surjective x
    have hD (z w : Euc d) (h : project d z = project d w) : D z = D w := by
      have hzw : (fun a : Euc d => V (a + z)) = fun a => V (a + w) := by
        funext a
        simp only [V, map_add, h]
      have ht (x : Euc d) : HasFDerivAt (fun a : Euc d => V (a + x)) (D x) 0 := by
        have hx : HasFDerivAt V (D x) ((fun a : Euc d => a + x) 0) := by simpa using hvd x
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
          hx.comp 0 ((hasFDerivAt_id (0 : Euc d)).add_const x)
      exact (hzw ▸ ht z).unique (ht w)
    have hcomp (z : Euc d) : D (l (project d z)) = D z := hD _ _ (hl _)
    let g : C(Torus d, Euc d →L[ℝ] F) := ⟨fun x => D (l x),
      q.continuous_iff.2 (by simpa only [Function.comp_def, hcomp] using hd.continuous)⟩
    have hg (z : Euc d) : g (project d z) = D z := hcomp z
    have hder (z : Euc d) :
        HasFDerivAt (fun w => shift (project d w) v)
          (assembleDerivative (shift (project d z) g)) z :=
      hasFDerivAt_shift v g (fun w => hg w ▸ hvd w) z
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hder z).differentiableAt, by simp, ?_⟩
    have heq : fderiv ℝ (fun w => shift (project d w) v) =
        fun z => assembleDerivative (shift (project d z) g) := funext fun z => (hder z).fderiv
    rw [heq]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := C(Torus d, Euc d →L[ℝ] F)) (F := Euc d →L[ℝ] C(Torus d, F))
      (assembleDerivative (d := d) (F := F))).comp
        (ih g (by simpa only [hg] using hd))

private theorem contDiff_shift (v : C(Torus d, F))
    (hv : ContDiff ℝ ∞ (fun z : Euc d => v (project d z))) :
    ContDiff ℝ ∞ (fun z : Euc d => shift (project d z) v) :=
  contDiff_infty.2 fun n => contDiff_shift_nat d n v (contDiff_infty.1 hv n)

end Translations

private def toState (d : ℕ) : Profile d →L[ℝ] State d := ContinuousMap.toLp 1 (vol d) ℝ

private lemma toState_ae {d : ℕ} (f : Profile d) : toState d f =ᵐ[vol d] f :=
  ContinuousMap.coeFn_toLp (vol d) f

private def rawForce {d : ℕ} (ε c : ℝ) (u : Torus d → ℝ) (x : Torus d) : ℝ :=
  c * ∫ y in interactionBall d ε x, Real.sin (u y - u x)

private lemma rawForce_ae {d : ℕ} (ε c : ℝ) {u v : Torus d → ℝ}
    (h : u =ᵐ[vol d] v) :
    rawForce ε c u =ᵐ[vol d] rawForce ε c v := by
  filter_upwards [h] with x hx
  unfold rawForce
  congr 1
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
  rw [hx, hy]

private lemma force_toState {d : ℕ} (ε c : ℝ) (f : Profile d) :
    toState d (force (addMove d) ε c f) =ᵐ[vol d] rawForce ε c (toState d f) := by
  refine (toState_ae _).trans (Filter.EventuallyEq.trans ?_ (rawForce_ae ε c (toState_ae f).symm))
  exact Eventually.of_forall (force_profile_apply ε c f)

private lemma norm_state_sub_eq {d : ℕ} (u v : State d) :
    ‖u - v‖ = ∫ x, ‖u x - v x‖ ∂vol d := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub u v).fun_comp norm)

private lemma rawForce_sub_bound {d : ℕ} (ε c : ℝ) (u v : State d) (x : Torus d) :
    ‖rawForce ε c u x - rawForce ε c v x‖ ≤
      ‖c‖ * (‖u - v‖ + mass d * ‖u x - v x‖) := by
  let s := interactionBall d ε x
  have hi (w : State d) : IntegrableOn (fun y => Real.sin (w y - w x)) s (vol d) :=
    sine_integrable ((L1.integrable_coeFn w).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) _
  have hn : Integrable (fun y => ‖u y - v y‖) (vol d) :=
    ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm
  have hnx : Integrable (fun _ : Torus d => ‖u x - v x‖) (vol d) := integrable_const _
  unfold rawForce
  rw [← mul_sub, norm_mul, ← integral_sub (hi u) (hi v)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ y in s, ‖u y - v y‖ + ‖u x - v x‖ ∂vol d :=
      norm_integral_le_of_norm_le ((hn.add hnx).mono_measure Measure.restrict_le_self)
        (Eventually.of_forall fun y => norm_sine_sub_sub _ _ _ _)
    _ ≤ ∫ y, ‖u y - v y‖ + ‖u x - v x‖ ∂vol d :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun y => add_nonneg (norm_nonneg _) (norm_nonneg _)) (hn.add hnx)
    _ = _ := by rw [integral_add hn hnx, integral_const, smul_eq_mul, norm_state_sub_eq]

private lemma stateForce_sub_bound {d : ℕ} (ε c : ℝ) {u v U V : State d}
    (hU : U =ᵐ[vol d] rawForce ε c u) (hV : V =ᵐ[vol d] rawForce ε c v) :
    ‖U - V‖ ≤ (lipConst d c : ℝ) * ‖u - v‖ := by
  rw [norm_state_sub_eq]
  have hi : Integrable (fun x => ‖u x - v x‖) (vol d) :=
    ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm
  have hconst : Integrable (fun _ : Torus d => ‖u - v‖) (vol d) := integrable_const _
  calc
    _ ≤ ∫ x, ‖c‖ * (‖u - v‖ + mass d * ‖u x - v x‖) ∂vol d := by
      apply integral_mono_ae ((L1.integrable_coeFn U).sub (L1.integrable_coeFn V)).norm
        ((hconst.add (hi.const_mul _)).const_mul _)
      filter_upwards [hU, hV] with x hx hy
      change ‖U x - V x‖ ≤ ‖c‖ * (‖u - v‖ + mass d * ‖u x - v x‖)
      rw [hx, hy]
      exact rawForce_sub_bound ε c u v x
    _ = _ := by
      rw [integral_const_mul, integral_add hconst (hi.const_mul _),
        integral_const, smul_eq_mul, integral_const_mul, ← norm_state_sub_eq]
      change ‖c‖ * (mass d * ‖u - v‖ + mass d * ‖u - v‖) =
        (2 * ‖c‖ * mass d) * ‖u - v‖
      ring

private def pathMove (d : ℕ) (a b : ℝ) :
    C((Icc a b × Torus d) × Torus d, Icc a b × Torus d) :=
  ⟨fun p => (p.1.1, p.1.2 + p.2), (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).add continuous_snd)⟩

private lemma force_curry {d : ℕ} {a b : ℝ} (ε c : ℝ) (f : Path a b (Torus d))
    (t : Icc a b) :
    (force (pathMove d a b) ε c f).curry t = force (addMove d) ε c (f.curry t) := by
  ext x
  rw [ContinuousMap.curry_apply, force_apply, force_apply]
  rfl

private def initialPath (d : ℕ) (a b : ℝ) : Profile d →L[ℝ] Path a b (Torus d) :=
  ContinuousMap.compCLM ℝ ℝ ⟨Prod.snd, continuous_snd⟩

private def pathShift {d : ℕ} {a b : ℝ} (r : Torus d) :
    Path a b (Torus d) →L[ℝ] Path a b (Torus d) :=
  ContinuousMap.compCLM ℝ ℝ
    ⟨fun p => (p.1, r + p.2), continuous_fst.prodMk (continuous_const.add continuous_snd)⟩

private lemma pathShift_apply {d : ℕ} {a b : ℝ} (r : Torus d) (f : Path a b (Torus d))
    (t : Icc a b) (x : Torus d) : pathShift r f (t, x) = f (t, r + x) := rfl

private lemma pathShift_force {d : ℕ} {a b : ℝ} (r : Torus d)
    (ε c : ℝ) (f : Path a b (Torus d)) :
    pathShift r (force (pathMove d a b) ε c f) = force (pathMove d a b) ε c (pathShift r f) := by
  ext ⟨t, x⟩
  rw [pathShift_apply, force_apply, force_apply]
  have h (y : Torus d) : f (pathMove d a b ((t, r + x), y)) =
      pathShift r f (pathMove d a b ((t, x), y)) := by
    change f (t, (r + x) + y) = f (t, r + (x + y))
    rw [add_assoc]
  simp only [h, pathShift_apply]

private lemma pathShift_timeIntegral {d : ℕ} {a b : ℝ} (hab : a ≤ b) (r : Torus d)
    (f : Path a b (Torus d)) :
    pathShift r (timeIntegral hab f) = timeIntegral hab (pathShift r f) := by
  ext ⟨t, x⟩
  rw [pathShift_apply, timeIntegral_apply, timeIntegral_apply]
  rfl

private lemma pathShift_initialPath {d : ℕ} {a b : ℝ} (r : Torus d) (v : Profile d) :
    pathShift r (initialPath d a b v) = initialPath d a b (shift r v) := by
  ext ⟨t,x⟩
  rfl

private theorem short_step {d : ℕ} {ε σ : ℝ} {u : ℝ → State d} (hu : IsSolution d ε σ u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hsmall : (b - a) * (lipConst d (σ * ε ^ (d + 2))⁻¹ : ℝ) < 1)
    (hstart : HasSmoothRepresentative d (u a)) :
    HasSmoothRepresentative d (u b) := by
  classical
  obtain ⟨v₀, hv₀, hrepr⟩ := hstart
  let c := (σ * ε ^ (d + 2))⁻¹
  let F := force (pathMove d a b) ε c
  let A : Path a b (Torus d) → Path a b (Torus d) := timeIntegral hab ∘ F
  let L : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩ * lipConst d c
  have hL : L < 1 := by exact_mod_cast hsmall
  have hAc : ContDiff ℝ ∞ A :=
    (timeIntegral hab : Path a b (Torus d) →L[ℝ] _).contDiff.comp (contDiff_force _ _ _)
  have hAlip : LipschitzWith L A := by
    refine ((timeIntegral hab : Path a b (Torus d) →L[ℝ] _).lipschitz.weaken ?_).comp
      (force_lipschitz _ _ _)
    exact_mod_cast (timeIntegral_norm (X := Torus d) hab)
  obtain ⟨S, hSc, hfixed, hunique⟩ := smooth_fixed_point A hAc hL hAlip
  let f : Path a b (Torus d) := S (initialPath d a b v₀)
  let tb : Icc a b := ⟨b, hab, le_rfl⟩
  have hf : f = initialPath d a b v₀ + timeIntegral hab (F f) := hfixed _
  have htrans (r : Torus d) :
      S (initialPath d a b (shift r v₀)) = pathShift r f := by
    apply hunique
    calc
      pathShift r f = pathShift r (initialPath d a b v₀ + timeIntegral hab (F f)) :=
        congrArg (pathShift r) hf
      _ = initialPath d a b (shift r v₀) + A (pathShift r f) := by
        rw [map_add, pathShift_initialPath, pathShift_timeIntegral]
        change _ + timeIntegral hab (pathShift r (force (pathMove d a b) ε c f)) = _
        rw [pathShift_force]
        rfl
  have hterminal : ContDiff ℝ ∞ (fun z : Euc d => f.curry tb (project d z)) := by
    have hs := (ContinuousMap.evalCLM ℝ (tb, (0 : Torus d))).contDiff.comp
      (hSc.comp ((initialPath d a b).contDiff.comp (contDiff_shift v₀ hv₀)))
    convert hs using 1
    funext z
    change f (tb, project d z) = S (initialPath d a b (shift (project d z) v₀)) (tb, 0)
    rw [htrans, pathShift_apply, add_zero]
  let g : ℝ → Profile d := extendPath hab (F f)
  have hgc : Continuous g := extendPath_cont hab _
  let w (t : ℝ) : Profile d := v₀ + ∫ s in a..t, g s
  have hw (t : Icc a b) : w t = f.curry t := by
    have hh := congrArg (fun q : Path a b (Torus d) => q.curry t) hf
    change f.curry t = v₀ + (timeIntegral hab (F f)).curry t at hh
    rw [timeIntegral_curry] at hh
    exact hh.symm
  have hgv (t : ℝ) (ht : t ∈ Icc a b) : g t = force (addMove d) ε c (w t) := by
    change (F f).curry (projIcc a b hab t) = _
    rw [projIcc_of_mem hab ht, force_curry, ← hw]
  have hwd (t : ℝ) : HasDerivAt w (g t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a t)
      hgc.stronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt).const_add v₀
  have hw₀ : toState d (w a) = u a := by
    apply Lp.ext
    have hwa : w a = v₀ := by simp [w]
    rw [hwa]
    exact (toState_ae _).trans hrepr
  have hex (t : ℝ) : ∃ U : State d, ∀ ht : t ∈ Ici (0 : ℝ),
      HasDerivWithinAt u U (Ici 0) t ∧ U =ᵐ[vol d] rawForce ε c (u t) := by
    by_cases ht : t ∈ Ici (0 : ℝ)
    · obtain ⟨U, hd, hae⟩ := hu.2 t ht
      exact ⟨U, fun _ => ⟨hd, hae⟩⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose U hU using hex
  have hcomp (t : ℝ) : HasDerivAt (fun s => toState d (w s)) (toState d (g t)) t :=
    (toState d).hasFDerivAt.comp_hasDerivAt t (hwd t)
  -- The continuous-profile solution and the given solution agree in L¹ by Grönwall.
  have hdiff : ∀ t ∈ Icc a b, u t - toState d (w t) = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := fun t => U t - toState d (g t)) (K := (lipConst d c : ℝ))
    · exact (hu.1.mono fun _ ht => ha.trans ht.1).sub
        (fun t _ => (hcomp t).continuousAt.continuousWithinAt)
    · intro t ht
      exact ((hU t (ha.trans ht.1)).1.mono fun _ hs => (ha.trans ht.1).trans hs).sub
        (hcomp t).hasDerivWithinAt
    · rw [hw₀, sub_self]
    · intro t ht
      have h' := (hU t (ha.trans ht.1)).2
      have hg' : toState d (g t) =ᵐ[vol d] rawForce ε c (toState d (w t)) := by
        rw [hgv t ⟨ht.1, ht.2.le⟩]
        exact force_toState ε c (w t)
      exact stateForce_sub_bound ε c h' hg'
  have hend : u b = toState d (f.curry tb) := by
    rw [← hw tb]
    exact sub_eq_zero.mp (hdiff b tb.2)
  exact ⟨f.curry tb, hterminal, hend ▸ (toState_ae (f.curry tb)).symm⟩

private theorem preserve_smoothness {d : ℕ} {ε σ : ℝ} {u : ℝ → State d}
    (hu : IsSolution d ε σ u) (h₀ : HasSmoothRepresentative d (u 0))
    {t : ℝ} (ht : 0 ≤ t) : HasSmoothRepresentative d (u t) := by
  let K : ℝ := lipConst d (σ * ε ^ (d + 2))⁻¹
  have hK : 0 ≤ K := NNReal.zero_le_coe
  let δ : ℝ := (K + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hδK : δ * K < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity : 0 < K + 1)]
    linarith
  have hs : ∀ n : ℕ, ∀ s ∈ Icc 0 ((n : ℝ) * δ), HasSmoothRepresentative d (u s) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have he : s = 0 := le_antisymm (by simpa using hs.2) hs.1
      rwa [he]
    | succ n ih =>
      intro s hs
      by_cases h : s ≤ (n : ℝ) * δ
      · exact ih s ⟨hs.1, h⟩
      have ha : 0 ≤ (n : ℝ) * δ := by positivity
      have hd : s - (n : ℝ) * δ ≤ δ := by
        have hh := hs.2
        push_cast at hh
        linarith
      exact short_step hu ha (le_of_not_ge h)
        ((mul_le_mul_of_nonneg_right hd hK).trans_lt hδK)
        (ih _ ⟨ha, le_rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  exact hs n t ⟨ht, (div_le_iff₀ hδ).mp hn.le⟩

end
end OMA.S_mo_452872

theorem OMA.solution : type_of% @OMA.S_mo_452872.main := by
  intro d _ ε σ _ _ u hu h₀ t ht
  exact OMA.S_mo_452872.preserve_smoothness hu h₀ ht
