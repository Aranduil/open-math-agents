import OMAReductions.R_mo_361461_R2_H3_R1_H2_R1

-- Copyright OpenAI, Apache License 2.0, https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2
-- Source: lefttosolve2/open-math-agents, Irrational.algebraicIndependent_e_pi.R1.H2.R1.H3.R1
-- Credit: @laurilehtinen for the Lean 4.33 port. Regrouped and specialized to products of logarithms.

section
namespace OMAFold.N0c02594765aa
open OAI361461.Curves
def H1 : Prop := CurveTopo → CurveComponents
def H2 : Prop := CurveComponents → ProGalois → Cover.FrameSheets
theorem main : H1 → H2 → (CurveTopo → ProGalois → Cover.FrameSheets) :=
  fun h1 h2 hCT hPG => h2 (h1 hCT) hPG
end OMAFold.N0c02594765aa
end
section
section
noncomputable section
namespace OAI361461.FieldDerivation
section
variable {F K E : Type*} [Field F] [Field K] [Field E]
def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]
def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]
end
private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))
section
variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩
variable {y : E}
theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))
theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
open IntermediateField
variable {s : Set E} {D D' : Derivation K E E}
omit [CharZero E] in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy
theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply, sub_eq_zero, h x hx]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, if_neg hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, if_pos hj]
theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]
end
end OAI361461.FieldDerivation
end
end
section
section
noncomputable section
namespace OAI361461.Curves
open Analytic Set Filter Topology
variable {X : Type*} [TopologicalSpace X] {x y z : X}
open Path.Homotopic in
theorem path_class_induction {P : ∀ {x y : X}, πpath x y → Prop}
    (small : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ ⦃y z : X⦄ (p : Path y z),
      (∀ t, p t ∈ U) → P (.mk p))
    (trans : ∀ ⦃x y z⦄ (γ : πpath x y) (δ : πpath y z), P γ → P δ → P (γ.trans δ))
    (γ : πpath x y) : P γ := by
  have eq : P γ = P (.refl x) := by
    refine PathFn.constant (F := fun _ δ => P δ) fun z δ => ?_
    obtain ⟨U, hU, h⟩ := small z
    refine ⟨U, hU, fun _ p hp => propext ⟨?_, fun t => trans _ _ t (h p hp)⟩⟩
    intro t
    simpa using trans _ _ t (h p.symm (fun _ => hp _))
  rw [eq]
  obtain ⟨_, hU, h⟩ := small x
  exact h (Path.refl x) (fun _ => mem_of_mem_nhds hU)
variable [Plots X]
structure Sits (p : Path x y) : Prop where
  smooth (t) : SmoothAt p.extend t
  source : ∀ᶠ t in 𝓝 (0:ℝ), p.extend t = x
  target : ∀ᶠ t in 𝓝 (1:ℝ), p.extend t = y
lemma Sits.trans {p : Path x y} {q : Path y z} (hp : Sits p) (hq : Sits q) :
    Sits (p.trans q) := by
  have d₁ (t : ℝ) : SmoothAt (fun s => 2*s) t :=
    smoothAt_of_contDiff (by fun_prop)
  have d₂ (t : ℝ) : SmoothAt (fun s => 2*s-1) t :=
    smoothAt_of_contDiff (by fun_prop)
  have left {t : ℝ} (ht : t < 1/2) :
      (p.trans q).extend =ᶠ[𝓝 t] (p.extend ∘ fun s => 2*s) :=
    (gt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_le_half q hs.le
  have right {t : ℝ} (ht : 1/2 < t) :
      (p.trans q).extend =ᶠ[𝓝 t] (q.extend ∘ fun s => 2*s-1) :=
    (lt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_half_le q hs.le
  constructor
  · intro t
    rcases lt_trichotomy t (1/2) with ht|rfl|ht
    · exact ((hp.smooth _).comp (d₁ t)).congr (left ht).symm
    · refine (regAt_const (c := y)).congr ?_
      filter_upwards [
        (d₁ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hp.target),
        (d₂ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hq.source)]
        with s h₁ h₂
      rcases le_total s (1/2) with h|h
      · rw [p.extend_trans_of_le_half q h, h₁]
      · rw [p.extend_trans_of_half_le q h, h₂]
    · exact ((hq.smooth _).comp (d₂ t)).congr (right ht).symm
  · exact (left (by norm_num)).trans
      ((d₁ 0).continuousAt.tendsto.eventually (show ∀ᶠ t in _, p.extend t = x by simpa using hp.source))
  · exact (right (by norm_num)).trans
      ((d₂ 1).continuousAt.tendsto.eventually (show ∀ᶠ t in _, q.extend t = z by norm_num; exact hq.target))
open scoped unitInterval
omit [Plots X] in
lemma path_mk_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {s : Set E} (hs : Convex ℝ s) (h : s ⊆ e.target)
    (p q : Path x y) (hp : ∀ t, p t ∈ e.source ∧ e (p t) ∈ s)
    (hq : ∀ t, q t ∈ e.source ∧ e (q t) ∈ s) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  refine Path.Homotopic.Quotient.eq.mpr ⟨{
    toFun := fun z => e.symm (AffineMap.lineMap (e (p z.2)) (e (q z.2)) (z.1 : ℝ))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · refine e.symm.continuousOn.comp_continuous ?_ (fun z =>
      h (hs.lineMap_mem (hp z.2).2 (hq z.2).2 z.1.2))
    have cp : Continuous (fun z : I × I => e (p z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hp z.2).1)
    have : Continuous (fun z : I × I => e (q z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hq z.2).1)
    simp only [AffineMap.lineMap_apply_module']
    exact ((continuous_subtype_val.comp continuous_fst).smul (this.sub cp)).add cp
  · intro t; simp [e.left_inv (hp t).1]
  · intro t; simp [e.left_inv (hq t).1]
  · intro t u hu
    have : q u = p u := by rcases hu with rfl | rfl <;> simp
    simp [this, e.left_inv (hp u).1]
open Real
theorem exists_sits_path [CManifold X] (γ : πpath x y) :
    ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧ Sits p := by
  refine path_class_induction (P := fun {x y} γ => ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧ Sits p) ?_ ?_ γ
  · intro x
    obtain ⟨n, e, hx⟩ := CManifold.exists_dim x
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    refine ⟨_, inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx) (Metric.ball_mem_nhds (e x) hr)), ?_⟩
    intro y z p hp
    have hp' : ∀ t, p t ∈ e.source ∧ e (p t) ∈ Metric.ball (e x) r := hp
    have hy := hp' 0; rw [p.source] at hy
    have hz := hp' 1; rw [p.target] at hz
    let g (t : ℝ) := AffineMap.lineMap (e y) (e z) (smoothTransition (3*t-1))
    have hg (t) : g t ∈ Metric.ball (e x) r :=
      (convex_ball ..).lineMap_mem hy.2 hz.2 ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    let f := e.symm ∘ g
    have df (t) : SmoothAt f t := by
      refine (e.symm.smoothAt (h (hg t))).comp (smoothAt_of_contDiff ?_)
      simp only [g, AffineMap.lineMap_apply_module']
      fun_prop
    have cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    have left (t : ℝ) (ht : t < 1/3) : f t = y := by
      simp [f, g, smoothTransition.zero_of_nonpos (show 3*t-1 ≤ 0 by linarith), e.left_inv hy.1]
    have right (t : ℝ) (ht : 2/3 < t) : f t = z := by
      simp [f, g, smoothTransition.one_of_one_le (show 1 ≤ 3*t-1 by linarith), e.left_inv hz.1]
    let q : Path y z := ⟨⟨_, cont.comp continuous_subtype_val⟩,
      left 0 (by norm_num), right 1 (by norm_num)⟩
    have eq (t : ℝ) : q.extend t = f t := by
      rcases lt_or_ge t 0 with ht | ht
      · rw [q.extend_of_le_zero ht.le, left t (by linarith)]
      rcases lt_or_ge 1 t with ht' | ht'
      · rw [q.extend_of_one_le ht'.le, right t (by linarith)]
      rw [q.extend_apply ⟨ht, ht'⟩]
      rfl
    refine ⟨q, (path_mk_eq_of_convex e.toOpenPartialHomeomorph (convex_ball ..) h p q hp' ?_).symm,
      ⟨fun t => (df t).congr (.of_forall fun u => (eq u).symm), ?_, ?_⟩⟩
    · intro t
      refine ⟨e.map_target (h (hg t)), ?_⟩
      change e (e.symm (g t)) ∈ _
      rw [e.right_inv (h (hg t))]
      exact hg t
    · exact (gt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (left t ht)
    · exact (lt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (right t ht)
  · rintro _ _ _ _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    exact ⟨p.trans q, rfl, hp.trans hq⟩
variable {T : Type*} [TopologicalSpace T]
omit [Plots X] in
lemma BranchAt.continuousAt {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) : ContinuousAt c t := by
  intro U hU
  change ∀ᶠ s in 𝓝 t, c s ∈ U
  filter_upwards [h U hU] with s hs
  obtain ⟨p, hp, -⟩ := hs
  simpa using hp 1
lemma HasPathDerivAt.branch_continuous [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω)
    (h : BranchAt c γ t) :
    ContinuousAt (fun s => F (γ s)) t := by
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (c t)
  obtain ⟨g, hg, d⟩ := d
  have := (d (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
    (f := e ∘ c) ((e.continuousAt he).comp h.continuousAt)
  refine this.congr ?_
  filter_upwards [h.continuousAt.tendsto.eventually (e.eventually_left_inv he), hg.branch h]
    with s e₁ e₂
  exact (congrArg g e₁).trans e₂.symm
lemma iteratedIntegral_continuousAt [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) (l) :
    ContinuousAt (fun s => iteratedIntegral (γ s) l) t :=
  (iteratedIntegral_deriv _ l).branch_continuous h
lemma HasPathDerivAt.branch_real
    {c : ℝ → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω) (h : BranchAt c γ t)
    {p : ℂ → X} {u : ℝ → ℂ} {v : ℂ}
    (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) :
    HasDerivAt (fun s => F (γ s)) (ω p (u t) * v) t := by
  obtain ⟨g, hg, d⟩ := d
  exact ((d eq.self_of_nhds.symm hp).comp t du).congr_of_eventuallyEq <|
    (show _ =ᶠ[𝓝 t] (g ∘ c) from hg.branch h).trans (eq.fun_comp _)
private lemma subdivision_mem {n : ℕ} {t : ℕ → ℝ}
    (ht₀ : t 0 = 0) (ht₁ : t n = 1) (h : ∀ i, i < n → t i < t (i+1)) :
    ∀ i, i ≤ n → t i ∈ Icc 0 1 := by
  have : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (h i hi).le)
  intro i hi
  rw [← ht₀, ← ht₁]
  exact ⟨this (Nat.zero_le _) hi (Nat.zero_le _), this hi self_mem_Iic hi⟩
lemma eq_wordIntegral {α : Type*} (w : α → ℝ → ℂ)
    (F : List α → ℝ → ℂ) (hF : ∀ l, ContinuousOn (F l) (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, F [] t = 1) (h0 : ∀ a l, F (a :: l) 0 = 0)
    {n : ℕ} (t : ℕ → ℝ) (ht₀ : t 0 = 0) (ht₁ : t n = 1)
    (piece : ∀ i, i < n → t i < t (i+1) ∧ ∀ a,
      IntervalIntegrable (w a) MeasureTheory.volume (t i) (t (i+1)) ∧
      ∀ l, ∀ s ∈ Ioo (t i) (t (i+1)), HasDerivAt (F (a :: l)) (w a s * F l s) s)
    (l : List α) :
    EqOn (F l) (wordIntegral w l) (Icc 0 1) := by
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  induction l with
  | nil => simpa only [EqOn, wordIntegral] using hn
  | cons a l ih =>
    let f := fun s => w a s * F l s
    have aux (i) (hi : i ≤ n) : ∀ s ∈ Icc (0:ℝ) (t i),
        IntervalIntegrable f MeasureTheory.volume 0 s ∧
        F (a :: l) s = ∫ u in (0:ℝ)..s, f u := by
      induction i with
      | zero => simp [ht₀, h0]
      | succ i IH =>
        intro s hs
        rcases le_total s (t i) with h | h
        · exact IH (by omega) s ⟨hs.1, h⟩
        have hi' := (mem i (by omega)).1
        have sub := Icc_subset_Icc hi' (hs.2.trans (mem _ hi).2)
        obtain ⟨pre, eq⟩ := IH (by omega) _ ⟨hi', le_rfl⟩
        obtain ⟨integ, der⟩ := (piece i hi).2 a
        have int : IntervalIntegrable f MeasureTheory.volume (t i) s := by
          refine (integ.mono_set ?_).mul_continuousOn ?_
          · rw [uIcc_of_le h, uIcc_of_le (h.trans hs.2)]
            exact Icc_subset_Icc le_rfl hs.2
          · rw [uIcc_of_le h]
            exact (hF l).mono sub
        refine ⟨pre.trans int, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals pre int, ← eq,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
            ((hF (a::l)).mono sub)
            (fun x hx => der l x ⟨hx.1, hx.2.trans_le hs.2⟩) int]
        abel
    intro s hs
    rw [(aux n le_rfl s (by rwa [ht₁])).2, wordIntegral]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun _ ht => congrArg (_ * ·) (ih ⟨ht.1, ht.2.trans hs.2⟩)
omit [Plots X] in
def segmentTo (p : Path x y) (t : ℝ) : πpath (p 0) (p.extend t) :=
  .mk (p.subpath 0 (projIcc (0:ℝ) 1 zero_le_one t))
omit [Plots X] in
lemma branchAt_segmentTo (p : Path x y) (t : ℝ) :
    BranchAt p.extend (segmentTo p) t :=
  (branchAt_subpath p 0 _).comp continuous_projIcc.continuousAt
lemma iteratedIntegral_cast_fun (γ : πpath x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    iteratedIntegral (γ.cast hx hy) = iteratedIntegral γ := by
  subst_vars; simp
lemma iteratedIntegral_segmentTo (p : Path x y) (t : I) :
    iteratedIntegral (segmentTo p t) = iteratedIntegral (.mk (p.subpath 0 t)) := by
  change iteratedIntegral (.mk (p.subpath 0 (projIcc _ _ _ t))) = _
  rw [projIcc_of_mem _ t.2]
@[simp] lemma iteratedIntegral_segmentTo_zero (p : Path x y) :
    iteratedIntegral (segmentTo p 0) = iteratedIntegral (.refl x) := by
  rw [show (0:ℝ) = (0:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_self]
  exact congrArg (fun x => iteratedIntegral (.refl x)) p.source
@[simp] lemma iteratedIntegral_segmentTo_one (p : Path x y) :
    iteratedIntegral (segmentTo p 1) = iteratedIntegral (.mk p) := by
  rw [show (1:ℝ) = (1:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_zero_one]
  exact iteratedIntegral_cast_fun (.mk p) p.source p.target
class CurveCoord : Prop where
  coordinate {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ e : Chart (Sol ι A) ℂ, x ∈ e.source ∧ ∃ a : A, ∀ y ∈ e.source, e y = y a
open KaehlerDifferential
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}
lemma PiecewiseSmooth.of_smoothAt {c : ℝ → Sol ι A} (h : ∀ t, SmoothAt c t) :
    PiecewiseSmooth c := by
  refine ⟨fun t _ => (h t).continuousAt.continuousWithinAt,
    1, fun n => n, by simp, by simp, fun i _ => ⟨by simp, fun a t _ => ?_⟩⟩
  exact (((Sol.regAt_apply _ a).comp (h t)).contDiffAt.of_le (by simp)).contDiffWithinAt
lemma pullCoeff_integrable {c : ℝ → Sol ι A} {s t : ℝ} (hst : s < t)
    (h : ∀ a : A, ContDiffOn ℝ 1 (fun r => c r a) (Icc s t))
    (l : List (A × A)) :
    IntervalIntegrable (pullCoeff c l) MeasureTheory.volume s t := by
  induction l with
  | nil => exact intervalIntegrable_const
  | cons p l ih =>
    have d := (h p.2).continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
    have cont := (h p.1).continuousOn.mul d
    rw [← uIcc_of_le hst.le] at cont
    apply (cont.intervalIntegrable.add ih).congr_uIoo
    rw [uIoo_of_le hst.le, uIcc_of_le hst.le]
    intro r hr
    simp only [Pi.mul_apply, pullCoeff, List.map_cons, List.sum_cons]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
lemma pullCoeff_eval {c : ℝ → Sol ι A} {p : ℂ → Sol ι A} {t : ℝ}
    {u : ℝ → ℂ} {v : ℂ} (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) (l : List (A × A)) :
    pullCoeff c l t = (oneForm ι (omegaExpr k l)).eval p (u t) * v := by
  induction l with
  | nil => simp [pullCoeff, omegaExpr]
  | cons a l ih =>
    have hd : HasDerivAt (fun s => c s a.2) _ t :=
      (((analytic_eval hp a.2).differentiableAt.hasDerivAt).comp t du).congr_of_eventuallyEq
        (eq.fun_comp (fun r => r a.2))
    have he : c t = p (u t) := eq.self_of_nhds
    simp only [pullCoeff, omegaExpr, List.map_cons, List.sum_cons] at ih ⊢
    rw [hd.deriv, ih, he, map_add, OneForm.add_eval, add_mul, oneForm_eval_smul,
      oneForm_eval_D _ hp, mul_assoc]
lemma CurveCoord.curve [CurveCoord] [SmoothCurve k A] :
    IsAnalyticCurve (Sol ι A) :=
  ⟨fun x => by obtain ⟨e, hx, -⟩ := CurveCoord.coordinate x; exact ⟨e, hx⟩⟩
lemma regularWord_branch [CurveCoord] [SmoothCurve k A]
    {c c' : ℝ → Sol ι A} {γ : ∀ t, πpath x (c t)} {t : ℝ}
    (h : BranchAt c γ t)
    (eq : c =ᶠ[𝓝 t] c') (d : ∀ a, DifferentiableAt ℝ (fun s => c' s a) t)
    (w : List (A × A)) (l : List Ω[A⁄k]) :
    HasDerivAt (fun s => regularWord (γ s) (omegaExpr k w :: l))
      (pullCoeff c' w t * regularWord (γ t) l) t := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨e, he, a, ha⟩ := CurveCoord.coordinate (c t)
  have du : DifferentiableAt ℝ (e ∘ c) t := by
    apply (d a).congr_of_eventuallyEq
    filter_upwards [h.continuousAt (e.open_source.mem_nhds he), eq] with s hs eq
    exact (ha _ hs).trans (eq ▸ rfl)
  have hp := e.symm_regAt (e.map_source he)
  have hp' : c =ᶠ[𝓝 t] e.symm ∘ (e ∘ c) :=
    (h.continuousAt.tendsto.eventually (e.eventually_left_inv he)).mono fun _ h => h.symm
  rw [pullCoeff_eval hp du.hasDerivAt (eq.symm.trans hp'), mul_right_comm]
  exact (iteratedIntegral_deriv_cons (γ t) _ _).branch_real h hp du.hasDerivAt hp'
lemma regularWord_eq [CurveCoord] [SmoothCurve k A]
    (p : Path x y) {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
    (h : ∀ t : I, p t = c t) (l : List (List (A × A))) :
    EqOn (fun s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
      (wordIntegral (pullCoeff c) l) (Icc 0 1) := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨n, t, ht₀, ht₁, piece⟩ := hc.2
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  refine eq_wordIntegral _ (fun l s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
    ?_ (fun _ _ => regularWord.nil _) ?_ t ht₀ ht₁ ?_ l
  · exact fun _ s _ => (iteratedIntegral_continuousAt (branchAt_segmentTo p s) _).continuousWithinAt
  · intros; simp [regularWord]
  · intro i hi
    obtain ⟨lt, d⟩ := piece i hi
    refine ⟨lt, fun a => ⟨pullCoeff_integrable lt d a, fun l s hs => ?_⟩⟩
    refine regularWord_branch (branchAt_segmentTo p s) ?_ ?_ a _
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      have : u ∈ I := ⟨(mem i hi.le).1.trans hu.1, hu.2.trans (mem _ hi).2⟩
      exact (p.extend_apply this).trans (h _)
    · exact fun f => ((d f).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
theorem IteratedComparison.assemblyStep [CurveCoord] : IteratedComparison where
  word p _ hc h l := by
    simpa only [regularWord, iteratedIntegral_segmentTo_one] using
      regularWord_eq p hc h l (right_mem_Icc.mpr zero_le_one)
  smooth {k A} _ _ _ _ {ι} _ _ γ := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    obtain ⟨p, hp, h⟩ := exists_sits_path γ
    exact ⟨p, hp, h.smooth, PiecewiseSmooth.of_smoothAt h.smooth⟩
end OAI361461.Curves
end
end
end
section
open KaehlerDifferential TensorProduct Polynomial
namespace OAI361461.Curves
namespace ProjectionProof
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
section
variable {R : Type} [CommRing R]
lemma exists_residue_injective [IsDomain R] [Algebra k R] (f : R →ₐ[k] A)
    (hf : Function.Injective f) :
    ∃ (p : Ideal A) (_ : p.IsPrime),
      Function.Injective ((IsScalarTower.toAlgHom k A p.ResidueField).comp f) := by
  obtain ⟨p, -, hp, h⟩ := Ideal.exists_ideal_comap_le_prime (f := f) ⊥ ⊥
    ((RingHom.injective_iff_ker_eq_bot f).mp hf).le
  refine ⟨p, hp, (RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp fun x hx => h (show f x ∈ p from Ideal.algebraMap_residueField_eq_zero.mp hx))⟩
lemma algebraic_of_D_zero [CharZero k] {x : A} (h : D k A x = 0) :
    IsAlgebraic k x := by
  by_contra hx
  obtain ⟨p, hp, hi⟩ := exists_residue_injective (aeval (R := k) x)
    (transcendental_iff_injective.mp hx)
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let y := (IsScalarTower.toAlgHom k A K) x
  have hd : D k K y = 0 := by
    rw [show y = algebraMap A K x from rfl, ← map_D k k, h, map_zero]
  have ht : Transcendental k y := by
    rwa [transcendental_iff_injective, aeval_algHom]
  refine ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_)
  simpa using congrArg d.liftKaehlerDifferential hd
end
variable (k A) in
lemma rank_one [SmoothCurve k A] (R : Type) [CommRing R] [Nontrivial R]
    [Algebra A R] [Module.Free R (R ⊗[A] Ω[A⁄k])] :
    Module.finrank R (R ⊗[A] Ω[A⁄k]) = 1 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  simpa [Module.rankAtStalk_eq_finrank_of_free, SmoothCurve.rankAtStalk]
    using Module.rankAtStalk_baseChange (R := A) (M := Ω[A⁄k]) p
section
variable [SmoothCurve k A] [CharZero k]
lemma dim_bound {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] A)
    (hf : Function.Injective f) : n ≤ 1 := by
  obtain ⟨p, hp, h⟩ := exists_residue_injective f hf
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let x i := f (MvPolynomial.X i)
  have hi : AlgebraicIndependent k (fun i => algebraMap A K (x i)) := by
    have e : MvPolynomial.aeval (fun i => algebraMap A K (x i)) =
        (IsScalarTower.toAlgHom k A K).comp f := by ext i; rw [MvPolynomial.aeval_X]; rfl
    rwa [AlgebraicIndependent, e]
  have hi' : LinearIndependent K (fun i => (1:K) ⊗ₜ[A] D k A (x i)) := by
    apply LinearIndependent.of_comp (mapBaseChange k A K)
    refine linearIndependent_iff'.mpr fun s g eq i his => ?_
    obtain ⟨d, hd⟩ := FieldDerivation.derivation_of_independent hi
      (fun j => if j = i then 1 else 0)
    simpa [hd, mapBaseChange_tmul, his] using congrArg d.liftKaehlerDifferential eq
  simpa [rank_one k A K] using hi'.fintype_card_le_finrank
variable (k A) in
lemma normalization : ∃ t : A, (aeval (R := k) t).Finite := by
  cases subsingleton_or_nontrivial A
  · exact ⟨0, .of_surjective _ fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨n, f, hf, h⟩ := exists_finite_inj_algHom_of_fg k A
  have hn := dim_bound f hf
  obtain ⟨g, hg⟩ : ∃ g : k[X] →ₐ[k] MvPolynomial (Fin n) k, Function.Surjective g := by
    clear f hf h
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · refine ⟨aeval 0, fun p => ⟨C (p.coeff 0), ?_⟩⟩
      rw [aeval_C]
      exact (MvPolynomial.eq_C_of_isEmpty p).symm
    · exact ⟨(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom,
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective⟩
  refine ⟨f.comp g X, ?_⟩
  rw [aeval_algHom, aeval_X_left, AlgHom.comp_id]
  exact h.comp (.of_surjective _ hg)
end
section
open Submodule Set
lemma generators {t : A} (ht : (aeval (R := k) t).Finite) :
    ∃ B : Finset A, ∀ M : Submodule k A, (B : Set A) ⊆ M →
      (∀ x ∈ M, t * x ∈ M) → M = ⊤ := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  obtain ⟨B, hB⟩ := (Module.Finite.fg_top (R := k[X]) (M := A))
  refine ⟨B, fun M h hm => eq_top_iff.mpr fun x h0 => ?_⟩
  clear h0
  have hx : x ∈ span k[X] (B : Set A) := hB.symm ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem M
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul p x _ hx =>
    rw [Algebra.smul_def]
    change aeval t p * x ∈ M
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
      apply M.smul_mem
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ', mul_assoc]; exact hm _ ih
lemma power_finite {t : A} (ht : (aeval (R := k) t).Finite)
    {W : Submodule k A} (hW : W.FG) :
    ∃ N > 1, ∀ a ∈ W, (aeval (R := k) (t ^ N + a)).Finite := by
  obtain ⟨B, hB⟩ := generators ht
  let r (n : ℕ) := (fun p : ℕ × A => t ^ p.1 * p.2) '' (Iio n ×ˢ (B : Set A))
  let F n := span k (r n)
  have mem {i n : ℕ} {b} (hi : i < n) (hb : b ∈ B) : t ^ i * b ∈ r n :=
    ⟨(i, b), ⟨hi, hb⟩, rfl⟩
  have sub {n} (hn : 0 < n) : (B : Set A) ⊆ r n :=
    fun _ hb => by simpa using mem hn hb
  have mo : Monotone F := fun _ _ h => span_mono (image_mono
    (prod_mono (Iio_subset_Iio h) Subset.rfl))
  have top : ⨆ n, F n = ⊤ := by
    apply hB
    · exact fun _ hb => (le_iSup F 1) (subset_span (sub zero_lt_one hb))
    · change (⨆ n, F n) ≤ comap (LinearMap.mul k A t) (⨆ n, F n)
      refine iSup_le fun n => span_le.mpr ?_
      rintro _ ⟨⟨i, b⟩, ⟨-, hb⟩, rfl⟩
      change t * (t ^ i * b) ∈ (⨆ n, F n)
      rw [← mul_assoc, ← pow_succ']
      exact (le_iSup F _) (subset_span (mem (lt_add_one _) hb))
  have compact := hW.mul (fg_span B.finite_toSet)
  rw [fg_iff_compact, CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at compact
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := compact (range F) (range_nonempty _)
    mo.directed_le.directedOn_range (show _ ≤ ⨆ n, F n by rw [top]; exact le_top)
  let N := n+2
  have hN : 1 < N := by omega
  refine ⟨N, hN, fun a ha => ?_⟩
  let z := t ^ N + a
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun x => ((aeval z).commutes x).symm
  let M := span k[X] (r N)
  have Bsub : (B : Set A) ⊆ M := (sub (by omega)).trans subset_span
  have Fsub : F n ≤ M.restrictScalars k :=
    (mo (show n ≤ N by omega)).trans (span_le.mpr subset_span)
  have stable : M ≤ comap (LinearMap.mul k[X] A t) M := by
    apply span_le.mpr
    rintro _ ⟨⟨i, b⟩, ⟨(hi : i < N), hb⟩, rfl⟩
    change t * (t ^ i * b) ∈ M
    rw [← mul_assoc, ← pow_succ']
    rcases lt_or_eq_of_le (show i+1 ≤ N by omega) with h|h
    · exact subset_span (mem h hb)
    rw [h, show t ^ N = z - a from (add_sub_cancel_right _ _).symm, sub_mul]
    refine sub_mem ?_ (Fsub (hn (mul_mem_mul ha (subset_span hb))))
    rw [← aeval_X (R := k) z]
    change algebraMap k[X] A X * b ∈ M
    rw [← Algebra.smul_def]
    exact M.smul_mem X (Bsub hb)
  have hm : M = ⊤ := by
    apply restrictScalars_injective k
    exact hB (M.restrictScalars k) Bsub fun _ hx => stable hx
  change Module.Finite k[X] A
  constructor
  rw [← hm]
  exact fg_span (((finite_Iio N).prod B.finite_toSet).image _)
variable (k) [SmoothCurve k A]
noncomputable local instance _linst_f8fd_field_1.{_su0} : {R : Type _su0} → [inst : CommRing.{_su0} R] → (I : Ideal.{_su0} R) → [Ideal.IsMaximal.{_su0} I] → Field.{_su0} (HasQuotient.Quotient.{_su0, _su0} R I) := @_root_.Ideal.Quotient.field.{_su0}
lemma finite_quotient (m : Ideal A) [m.IsMaximal] : Module.Finite k (A ⧸ m) :=
  finite_of_finite_type_of_isJacobsonRing k _
lemma normalization_zero [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ t : A, (aeval (R := k) t).Finite ∧ ∀ m ∈ S, t ∈ m.asIdeal := by
  let f : A →ₗ[k] ((m : S) → A ⧸ m.val.asIdeal) :=
    .pi fun _ => (Ideal.Quotient.mkₐ k _).toLinearMap
  have (m : S) : Module.Finite k (A ⧸ m.val.asIdeal) := finite_quotient ..
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := normalization k A
  obtain ⟨N, -, h⟩ := power_finite ht (Module.Finite.fg_top.map g)
  let y := f.rangeRestrict (t^N)
  refine ⟨_, h (-g y) (neg_mem (mem_map_of_mem mem_top)), ?_⟩
  have hz : f (t^N + -g y) = 0 := by
    rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hg y).symm
  exact fun m hm => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz ⟨m, hm⟩)
end
variable (k) in
def Good (x : A) (m : Ideal A) : Prop :=
  ∃ d : Derivation k A A, d x ∉ m
noncomputable local instance _linst_f8fd_field_2.{_su0} : {R : Type _su0} → [inst : CommRing.{_su0} R] → (I : Ideal.{_su0} R) → [Ideal.IsMaximal.{_su0} I] → Field.{_su0} (HasQuotient.Quotient.{_su0, _su0} R I) := @_root_.Ideal.Quotient.field.{_su0}
section
variable (k) [SmoothCurve k A]
variable (A) in
lemma dual_family :
    ∃ (n : ℕ) (w : Fin n → Ω[A⁄k]) (d : Fin n → Derivation k A A),
      ∀ x, D k A x = ∑ i, d i x • w i := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A Ω[A⁄k]
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i => f (Pi.single i 1),
    fun i => ((LinearMap.proj i).comp g).compDer (D k A), fun x => ?_⟩
  change _ = ∑ i, g (D k A x) i • f (Pi.single i 1)
  conv => lhs; rw [← LinearMap.id_apply (R := A) (D k A x), ← hg]
  simp_rw [← map_smul, ← map_sum, LinearMap.comp_apply]
  congr 1
  ext j
  simp [Pi.single_apply]
lemma exists_good (m : Ideal A) [m.IsMaximal] : ∃ x, Good k x m := by
  obtain ⟨n, w, d, h⟩ := dual_family k A
  by_contra! hh
  let K := A ⧸ m
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank K (K ⊗[A] Ω[A⁄k]) by rw [rank_one k A]; exact Nat.zero_lt_one)
  obtain ⟨y, hy⟩ := exists_ne (0 : K ⊗[A] Ω[A⁄k])
  apply hy
  clear hy
  induction y with
  | zero => simp
  | add y z hy hz => rw [hy, hz, add_zero]
  | tmul a v =>
    induction v using omega_induction with
    | add v v' hv hv' => rw [tmul_add, hv, hv', add_zero]
    | term b x =>
      rw [← smul_tmul, h x, tmul_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hz : algebraMap A K (d i x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp fun hn => hh x ⟨d i, hn⟩)
      rw [← smul_tmul, Algebra.smul_def (d i x), hz, zero_mul, zero_tmul]
variable [CharZero k]
lemma exists_good_zero (m : Ideal A) [m.IsMaximal] :
    ∃ x ∈ m, Good k x m := by
  obtain ⟨x, d, hd⟩ := exists_good k m
  let q := Ideal.Quotient.mkₐ k m
  let p := minpoly k (q x)
  have := finite_quotient k m
  have h : aeval (q x) p = 0 := minpoly.aeval ..
  refine ⟨aeval x p, Ideal.Quotient.eq_zero_iff_mem.mp
    (show q _ = 0 by rw [← aeval_algHom_apply]; exact h), d, ?_⟩
  suffices q (d (aeval x p)) ≠ 0 from fun h => this (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [d.map_aeval, smul_eq_mul, map_mul, ← aeval_algHom_apply]
  exact mul_ne_zero ((minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) (q x))).separable
    |>.aeval_derivative_ne_zero h)
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))
lemma simultaneous (S : Set (Ideal A)) [Finite S]
    (hm : ∀ m ∈ S, m.IsMaximal) :
    ∃ x : A, ∀ m ∈ S, x ∈ m ∧ Good k x m := by
  have (m : S) : m.val.IsMaximal := hm _ m.property
  have pair : Pairwise (Function.onFun IsCoprime fun m : S => m.val ^ 2) :=
    fun _ _ h => (Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne h)).pow
  choose y hy using fun m : S => exists_good_zero k m.val
  obtain ⟨x, hx⟩ := (Ideal.quotientInfRingEquivPiQuotient _ pair).surjective
    (fun m => Ideal.Quotient.mk _ (y m))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨x, fun m hm => ?_⟩
  let i : S := ⟨m, hm⟩
  have eq : x - y i ∈ m ^ 2 := Ideal.Quotient.eq.mp (congrFun hx i)
  obtain ⟨h, d, hd⟩ := hy i
  refine ⟨?_, d, fun hx => hd ?_⟩
  · exact sub_add_cancel x (y i) ▸ m.add_mem (Ideal.pow_le_self (by decide) eq) h
  suffices d (x - y i) ∈ m by
    simpa only [map_sub, sub_sub_cancel] using m.sub_mem hx this
  rw [pow_two] at eq
  exact Submodule.mul_induction_on (C := fun z => d z ∈ m) eq
    (fun a ha b hb => d.leibniz a b ▸ m.add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
    (fun a b ha hb => map_add d a b ▸ m.add_mem ha hb)
end
lemma fiber_zero {t : A} (ht : (aeval (R := k) t).Finite) :
    {m : Ideal A | m.IsPrime ∧ t ∈ m}.Finite ∧
    ∀ m : Ideal A, m.IsPrime → t ∈ m → m.IsMaximal := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  let I := RingHom.ker (evalRingHom (0:k))
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun x => ⟨C x, eval_C⟩
  have eq (m : Ideal A) (hm : m.IsPrime) (h : t ∈ m) :
      I = m.comap (algebraMap k[X] A) := by
    apply hI.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    unfold I
    rw [ker_evalRingHom, map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
    show aeval t (X : k[X]) ∈ m
    rwa [aeval_X]
  refine ⟨(Algebra.QuasiFinite.finite_primesOver (S := A) I).subset ?_, fun m hm h =>
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap m (eq m hm h ▸ hI)⟩
  exact fun m h => ⟨h.1, ⟨eq m h.1 h.2⟩⟩
section
variable (k) [SmoothCurve k A] [CharZero k]
lemma pencil (r g : A) :
    ∃ c : k, c ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → r + c • g ∈ m →
      g ∉ m → Good k (r + c • g) m := by
  by_contra! H
  let S := ({0}ᶜ : Set k)
  choose m hm hr hg bad using fun c : S => H c.val c.property
  let R := (c : S) → A ⧸ m c
  let f : A →ₐ[k] R := AlgHom.pi (fun c => Ideal.Quotient.mkₐ k _)
  let z : R := fun c => algebraMap _ _ c.val
  have rel (a b : A) (h : ∀ c : S, a + c.val • b ∈ m c) : f a + z * f b = 0 := by
    funext c
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (h c)
    change Ideal.Quotient.mkₐ k _ (_ + _ • _) = 0 at this
    rw [map_add, map_smul, Algebra.smul_def] at this
    exact this
  obtain ⟨n, w, d, hd⟩ := dual_family k A
  have lin : D k R (f r) + z • D k R (f g) = 0 := by
    rw [← omegaMap_D, ← omegaMap_D, hd r, hd g, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omegaMap_smul, omegaMap_smul, ← mul_smul, ← add_smul, rel, zero_smul]
    intro c
    rw [← Derivation.map_smul, ← map_add]
    exact not_not.mp fun hn => bad c ⟨d i, hn⟩
  have add := congrArg (D k R) (rel _ _ hr)
  rw [map_add, Derivation.leibniz, ← add_assoc, lin, zero_add, map_zero] at add
  let inv : R := fun c => (f g c)⁻¹
  have inv_mul : inv * f g = 1 :=
    funext fun c => inv_mul_cancel₀ (show f g c ≠ 0 from
      fun h => hg c (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have dz : D k R z = 0 := by rw [← one_smul R (D k R z), ← inv_mul, mul_smul, add, smul_zero]
  obtain ⟨p, hp, hp'⟩ := algebraic_of_D_zero dz
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  refine hp (p.eq_zero_of_infinite_isRoot ((show S.Infinite from
    (Set.finite_singleton _).infinite_compl).mono ?_))
  intro x hx
  let c : S := ⟨x, hx⟩
  have hz := congrArg (Pi.evalAlgHom k _ c) hp'
  rw [map_zero, ← aeval_algHom_apply, show Pi.evalAlgHom k _ c z = algebraMap _ _ x from rfl,
    aeval_algebraMap_apply] at hz
  exact (map_eq_zero _).mp hz
lemma finite_simple (S : Finset (MaximalSpectrum A)) :
    ∃ z : A, (aeval (R := k) z).Finite ∧ (∀ m ∈ S, z ∈ m.asIdeal) ∧
      ∀ m : Ideal A, m.IsPrime → z ∈ m → Good k z m := by
  obtain ⟨t, ht, hS⟩ := normalization_zero k S
  obtain ⟨hf, hm⟩ := fiber_zero ht
  have := hf.to_subtype
  obtain ⟨g, hg⟩ := simultaneous k {m : Ideal A | m.IsPrime ∧ t ∈ m}
    (fun m h => hm m h.1 h.2)
  obtain ⟨N, hN, h⟩ := power_finite ht (Submodule.fg_span_singleton g)
  obtain ⟨c, hc, hgen⟩ := pencil k (t^N) g
  have fin := h (c • g) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨_, fin, fun m hM => ?_, fun m hp hz => ?_⟩
  · have ht := hS m hM
    exact add_mem (Ideal.pow_mem_of_mem _ ht _ (by omega))
      (Submodule.smul_of_tower_mem _ _ (hg _ ⟨inferInstance, ht⟩).1)
  · by_cases hmg : g ∈ m
    · have hmt : t ∈ m := hp.mem_of_pow_mem N (by
        simpa using m.sub_mem hz (m.smul_of_tower_mem c hmg))
      obtain ⟨d, hd⟩ := (hg m ⟨hp, hmt⟩).2
      refine ⟨d, fun hz' => hd ?_⟩
      have hdt : d (t^N) ∈ m := by
        rw [d.leibniz_pow, smul_eq_mul]
        exact nsmul_mem (m.mul_mem_right _ (m.pow_mem_of_mem hmt _ (by omega))) N
      rw [map_add, d.map_smul] at hz'
      simpa only [add_sub_cancel_left, inv_smul_smul₀ hc] using
        m.smul_of_tower_mem (c⁻¹) (m.sub_mem hz' hdt)
    · exact hgen m ((fiber_zero fin).2 m hp hz) hz hmg
end
lemma etale_of_mapBaseChange (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T] (h : Function.Bijective (mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  constructor
  · suffices h0 : ∀ x : Ω[T⁄S], x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    obtain ⟨y, rfl⟩ := map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  · suffices h0 : ∀ x : Algebra.H1Cotangent S T, x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    have hz : Algebra.H1Cotangent.δ R S T x = 0 := h.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ..).mpr ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ..).mp hz
    rw [Subsingleton.elim y 0, map_zero]
lemma unit_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (f : M →ₗ[R] R) (x : M) (h : IsUnit (f x)) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun y hy => ?_, fun r => ?_⟩
  · have eq := congrArg f (show e y • x = e x • y by
      apply e.injective; rw [map_smul, map_smul]; exact mul_comm ..)
    rw [map_smul, map_smul, hy, smul_zero, smul_eq_mul] at eq
    apply e.injective
    rw [map_zero]
    exact h.mul_left_eq_zero.mp eq
  · obtain ⟨c, rfl⟩ := h.dvd (a := r)
    exact ⟨c • x, by rw [map_smul]; exact mul_comm ..⟩
section
variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
lemma mem_etale (p : PrimeSpectrum A) (h : Good k (algebraMap k[X] A X) p.asIdeal) :
    p ∈ Algebra.etaleLocus k[X] A := by
  obtain ⟨d, hd⟩ := h
  let R := Localization.AtPrime p.asIdeal
  have : Algebra.FormallyEtale A R := .of_isLocalization p.asIdeal.primeCompl
  have : Algebra.FormallySmooth k R := .comp k A R
  change Algebra.FormallyEtale k[X] R
  apply etale_of_mapBaseChange k k[X] R
  let e := tensorKaehlerEquivOfFormallyEtale k A R
  let φ₀ := ((Algebra.linearMap A R).comp d.liftKaehlerDifferential).liftBaseChange R
  let φ := φ₀.comp e.symm.toLinearMap
  let f := mapBaseChange k k[X] R
  let x := (1:R) ⊗ₜ[k[X]] D k k[X] X
  have hu : IsUnit (φ (f x)) := by
    unfold φ φ₀ e f x
    rw [mapBaseChange_tmul, map_D, one_smul, IsScalarTower.algebraMap_apply k[X] A R,
      LinearMap.comp_apply, LinearEquiv.coe_coe,
      tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    exact IsLocalization.map_units R (⟨_, hd⟩ : p.asIdeal.primeCompl)
  have hφ : Function.Bijective φ := by
    have : Module.Free R (R ⊗[A] Ω[A⁄k]) := Module.free_of_flat_of_isLocalRing
    refine unit_bijective (e.symm.trans (LinearEquiv.ofFinrankEq _ _ ?_)) φ (f x) hu
    rw [rank_one k A R, Module.finrank_self]
  have hf := unit_bijective ((LinearEquiv.baseChange _ R _ _ (polynomialEquiv k)).trans
    (AlgebraTensorModule.rid _ _ _)) (φ.comp f) x hu
  exact ⟨fun _ _ h => hf.1 (congrArg φ h), fun y =>
    (hf.2 (φ y)).imp fun _ h => hφ.1 h⟩
end
section
variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A]
lemma open_etale (h : ∀ m : Ideal A, m.IsPrime → algebraMap k[X] A X ∈ m →
    Good k (algebraMap k[X] A X) m) :
    ∃ L : Line k, L.d.eval 0 ≠ 0 ∧ L.d.eval 1 = 0 ∧ L.d.eval (-1) = 0 ∧
      Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A L.d)) := by
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let bad := PrimeSpectrum.comap (algebraMap k[X] A) '' (Algebra.etaleLocus k[X] A)ᶜ
  have hb : IsClosed bad := PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (Algebra.isIntegral_def.mp inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  let zero : PrimeSpectrum k[X] := ⟨RingHom.ker (evalRingHom 0), RingHom.ker_isPrime _⟩
  have hz : zero ∈ badᶜ := by
    rintro ⟨p, hp, e⟩
    refine hp (mem_etale p (h p.asIdeal p.isPrime ?_))
    change X ∈ (PrimeSpectrum.comap (algebraMap k[X] A) p).asIdeal
    rw [e]
    exact eval_X
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hb.isOpen_compl
  let d := p * (X ^ 2 - 1)
  have hd : d.eval 0 ≠ 0 := by simpa [d] using (show p.eval 0 ≠ 0 from hp)
  suffices he : Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A d)) from
    ⟨⟨d, fun e => hd (by rw [e, eval_zero])⟩, hd, by show d.eval _ = _; simp [d],
      by show d.eval _ = _; simp [d], he⟩
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.mp fun q hq => ?_
  by_contra hn
  have hd' : d ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal := hq
  have hp' : p ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal :=
    fun hm => hd' (Ideal.mul_mem_right _ _ hm)
  exact hsub hp' ⟨q, hn, rfl⟩
end
noncomputable local instance _linst_f8fd_rightAlgebra_3.{_su0, _su1, _su2} : {R : Type _su0} → {A : Type _su1} → {B : Type _su2} → [inst : CommSemiring.{_su0} R] → [inst_1 : Semiring.{_su1} A] → [inst_2 : Algebra.{_su0, _su1} R A] → [inst_3 : CommSemiring.{_su2} B] → [inst_4 : Algebra.{_su0, _su2} R B] → Algebra.{_su2, max _su2 _su1} B (TensorProduct.{_su0, _su1, _su2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_su0, _su1, _su2}
lemma projection [SmoothCurve k A] [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal := by
  obtain ⟨z, hfin, hS, h⟩ := finite_simple k S
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun r => ((aeval z).commutes r).symm
  have : Module.Finite k[X] A := hfin
  have hz : algebraMap k[X] A X = z := aeval_X ..
  obtain ⟨L, h0, h1, h2, het⟩ := open_etale (by simpa only [hz] using h)
    (k := k) (A := A)
  let B := L.R ⊗[k[X]] A
  let s := algebraMap k[X] A L.d
  have : IsLocalization.Away s B := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      IsLocalization.tensorRight (S := A) L.R (Submonoid.powers L.d)
  have : Algebra.Etale k[X] B := .of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) B).restrictScalars k[X])
  have : Algebra.Etale k[X] L.R := .of_isLocalizationAway L.d
  have : Algebra.Etale L.R B := .of_restrictScalars k[X] _ _
  have : IsScalarTower k A B := IsScalarTower.to₁₃₄ k k[X] A B
  let C : Cover L := { carrier := B }
  refine ⟨{ t := z
            finite := hfin
            L := L
            B := C
            alg := inferInstanceAs (Algebra A B)
            tower := inferInstanceAs (IsScalarTower k A B)
            t_map := ?_
            away := inferInstanceAs (IsLocalization.Away s B)
            good := h0
            one := h1
            neg_one := h2 }, hS⟩
  rw [C.t_eq]
  change algebraMap A B z = algebraMap k[X] B X
  exact (congrArg _ hz.symm).trans (IsScalarTower.algebraMap_apply k[X] A B X).symm
end ProjectionProof
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
lemma Projection.notMem (P : Projection k A) {m : Ideal A} [m.IsPrime]
    (h : P.t ∈ m) : P.s ∉ m := by
  let K := m.ResidueField
  let x : Sol (algebraMap k K) A :=
    ⟨algebraMap A K, fun a => (IsScalarTower.algebraMap_apply k A K a).symm⟩
  have hz : P.z x = 0 := Ideal.algebraMap_residueField_eq_zero.mpr h
  exact fun hs => P.ne_zero_of_z hz (Ideal.algebraMap_residueField_eq_zero.mpr hs)
variable (k) [CharZero k] [SmoothCurve k A]
theorem projection_at (S : Finset (PrimeSpectrum A)) :
    ∃ P : Projection k A, ∀ p ∈ S, P.s ∉ p.asIdeal := by
  classical
  have h (p : PrimeSpectrum A) : ∃ m : MaximalSpectrum A, p.asIdeal ≤ m.asIdeal := by
    obtain ⟨m, hm, h⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    exact ⟨⟨m, hm⟩, h⟩
  choose m hm using h
  obtain ⟨P, hP⟩ := ProjectionProof.projection (k := k) (S.image m)
  exact ⟨P, fun p hp hs =>
    P.notMem (hP (m p) (Finset.mem_image_of_mem _ hp)) (hm p hs)⟩
theorem Shrinking.assemblyStep : Shrinking where
  projection _ _ _ _ _ _ _ := ProjectionProof.projection
  inside k A _ _ _ _ _ p hp x hx := by
    let R := Localization.Away x
    let q := p.map (algebraMap A R)
    have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.powers x) _ _ hp (by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hn
        exact hx (hp.mem_of_pow_mem n hn))
    obtain ⟨P, hP⟩ := projection_at k ({⟨q, hq⟩} : Finset (PrimeSpectrum R))
    let : Algebra A P.B := Algebra.compHom P.B (algebraMap A R)
    have : IsScalarTower A R P.B := .of_algebraMap_eq fun _ => rfl
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj x P.s
    have hass : Associated P.s (algebraMap A R z) :=
      ⟨((IsLocalization.Away.algebraMap_isUnit (S := R) x).pow n).unit, hz⟩
    refine ⟨_, P.B, inferInstance, x*z, IsScalarTower.to₁₂₄ k A R P.B,
      IsLocalization.Away.mul_of_associated x z _ hass.symm, dvd_mul_right ..,
      hp.mul_notMem hx ?_⟩
    exact fun h => hP ⟨q, hq⟩ (Finset.mem_singleton_self _) (q.mem_of_dvd
      hass.symm.dvd (Ideal.mem_map_of_mem _ h))
end OAI361461.Curves
end
section
section
noncomputable section
namespace OAI361461
section Points
variable {k A K : Type*} [Field k] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
theorem Sol.exists_over_maximal (ι : k →+* K) (m : Ideal A) [m.IsMaximal] :
    ∃ x : Sol ι A, RingHom.ker x = m := by
  let := ι.toAlgebra
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨Sol.equivAlgHom.symm (f.comp (Ideal.Quotient.mkₐ k m)), ?_⟩
  ext x
  change f (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
theorem Sol.eq_of_forall [IsReduced A] (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b := by
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  suffices a - b ∈ (⊥ : Ideal A) from sub_eq_zero.mp this
  rw [← isJacobsonRing_iff.mp hj ⊥ Ideal.isRadical_bot]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  have : m.IsMaximal := hm.2
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact RingHom.mem_ker.mpr (by rw [map_sub, h x, sub_self])
theorem Sol.coprime_of_forall (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = 0 → x b ≠ 0) : IsCoprime a b := by
  suffices Ideal.span {a, b} = ⊤ from Ideal.mem_span_pair.mp
    ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact h x (hsub (Ideal.subset_span (by simp))) (hsub (Ideal.subset_span (by simp)))
end Points
namespace Curves
section ModuleMV
variable {R M N P Q : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R P] [Module R Q]
open Submonoid
theorem mv_inj {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    {x y} (hf : f x = f y) (hg : g x = g y) : x = y := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hf
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers t) hg
  change s^n • x = s^n • y at hn
  change t^m • x = t^m • y at hm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  rw [← one_smul R x, ← one_smul R y, ← e]
  simp only [add_smul, mul_smul, hn, hm]
theorem mv_surj {s t : R} (h : IsCoprime s t)
    (f : N →ₗ[R] Q) (g : P →ₗ[R] Q)
    [IsLocalizedModule (powers t) f] [IsLocalizedModule (powers s) g]
    (x : Q) : ∃ y z, x = f y + g z := by
  obtain ⟨⟨y, _, m, rfl⟩, hm⟩ := IsLocalizedModule.surj (powers t) f x
  obtain ⟨⟨z, _, n, rfl⟩, hn⟩ := IsLocalizedModule.surj (powers s) g x
  change t^m • x = f y at hm
  change s^n • x = g z at hn
  obtain ⟨a, b, e⟩ := h.symm.pow (m := m) (n := n)
  refine ⟨a • y, b • z, ?_⟩
  rw [map_smul, map_smul, ← hm, ← hn, ← mul_smul, ← mul_smul, ← add_smul, e, one_smul]
private theorem mv_half (s : R)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ (k : ℕ) (z : M), f z = s^k • x ∧ g z = s^k • y := by
  obtain ⟨⟨z, _, n, rfl⟩, hz⟩ := IsLocalizedModule.surj (powers s) f x
  change s^n • x = f z at hz
  have hg : g' (g z) = g' (s^n • y) := by rw [← comm, ← hz, map_smul, map_smul, eq]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hg
  refine ⟨m+n, s^m • z, ?_, ?_⟩
  · rw [map_smul, pow_add, mul_smul, hz]
  · rw [map_smul, pow_add, mul_smul]; exact hm
theorem mv_glue {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    [IsLocalizedModule (powers t) f'] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ z, f z = x ∧ g z = y := by
  obtain ⟨n, z, hx, hy⟩ := mv_half s f g f' g' comm eq
  obtain ⟨m, w, hy', hx'⟩ := mv_half t g f g' f' (fun a => (comm a).symm) eq.symm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  refine ⟨a • z + b • w, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, hx, hx', hy, hy', ← mul_smul, ← add_smul, e, one_smul]
end ModuleMV
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
namespace Projection
structure Pair (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  P : Projection k A
  Q : Projection k A
  coprime : IsCoprime P.s Q.s
  R : Type
  [ring : CommRing R]
  [base : Algebra k R]
  [alg : Algebra A R]
  [left : Algebra P.B R]
  [right : Algebra Q.B R]
  [tower : IsScalarTower k A R]
  [towerLeft : IsScalarTower A P.B R]
  [towerRight : IsScalarTower A Q.B R]
  [locLeft : IsLocalization.Away (algebraMap A P.B Q.s) R]
  [locRight : IsLocalization.Away (algebraMap A Q.B P.s) R]
open TensorProduct
noncomputable local instance _linst_2d36_rightAlgebra_1.{_su0, _su1, _su2} : {R : Type _su0} → {A : Type _su1} → {B : Type _su2} → [inst : CommSemiring.{_su0} R] → [inst_1 : Semiring.{_su1} A] → [inst_2 : Algebra.{_su0, _su1} R A] → [inst_3 : CommSemiring.{_su2} B] → [inst_4 : Algebra.{_su0, _su2} R B] → Algebra.{_su2, max _su2 _su1} B (TensorProduct.{_su0, _su1, _su2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_su0, _su1, _su2}
lemma exists_pair (P Q : Projection k A) (h : IsCoprime P.s Q.s) :
    ∃ T : Pair k A, T.P = P ∧ T.Q = Q :=
  ⟨{ P := P
     Q := Q
     coprime := h
     R := P.B ⊗[A] Q.B
     tower := IsScalarTower.to₁₂₄ k A P.B _
     locLeft := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensor (S := P.B) Q.B (Submonoid.powers Q.s)
     locRight := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensorRight (S := Q.B) P.B (Submonoid.powers P.s) },
    rfl, rfl⟩
namespace Pair
noncomputable instance _inst_2d36_ring_2 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI361461.Curves.Projection.Pair k A) → CommRing.{0} self.R := @_root_.OAI361461.Curves.Projection.Pair.ring
noncomputable instance _inst_2d36_base_3 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI361461.Curves.Projection.Pair k A) → Algebra.{0, 0} k self.R := @_root_.OAI361461.Curves.Projection.Pair.base
noncomputable instance _inst_2d36_alg_4 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI361461.Curves.Projection.Pair k A) → Algebra.{0, 0} A self.R := @_root_.OAI361461.Curves.Projection.Pair.alg
noncomputable instance _inst_2d36_left_5 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI361461.Curves.Projection.Pair k A) → Algebra.{0, 0} self.P.B.carrier self.R := @_root_.OAI361461.Curves.Projection.Pair.left
noncomputable instance _inst_2d36_right_6 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI361461.Curves.Projection.Pair k A) → Algebra.{0, 0} self.Q.B.carrier self.R := @_root_.OAI361461.Curves.Projection.Pair.right
noncomputable instance _inst_2d36_tower_7 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI361461.Curves.Projection.Pair k A), IsScalarTower.{0, 0, 0} k A self.R := @_root_.OAI361461.Curves.Projection.Pair.tower
noncomputable instance _inst_2d36_towerLeft_8 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI361461.Curves.Projection.Pair k A), IsScalarTower.{0, 0, 0} A self.P.B.carrier self.R := @_root_.OAI361461.Curves.Projection.Pair.towerLeft
noncomputable instance _inst_2d36_towerRight_9 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI361461.Curves.Projection.Pair k A), IsScalarTower.{0, 0, 0} A self.Q.B.carrier self.R := @_root_.OAI361461.Curves.Projection.Pair.towerRight
noncomputable instance _inst_2d36_locLeft_10 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI361461.Curves.Projection.Pair k A), IsLocalization.Away.{0, 0} ((Algebra.algebraMap.{0, 0} A self.P.B.carrier) self.Q.s) self.R := @_root_.OAI361461.Curves.Projection.Pair.locLeft
noncomputable instance _inst_2d36_locRight_11 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI361461.Curves.Projection.Pair k A), IsLocalization.Away.{0, 0} ((Algebra.algebraMap.{0, 0} A self.Q.B.carrier) self.P.s) self.R := @_root_.OAI361461.Curves.Projection.Pair.locRight
variable (T : Pair k A)
instance : IsScalarTower k T.P.B T.R := IsScalarTower.to₁₃₄ k A _ _
instance : IsScalarTower k T.Q.B T.R := IsScalarTower.to₁₃₄ k A _ _
instance : SmoothCurve k T.R := by
  have : Algebra.Etale T.P.B T.R :=
    .of_isLocalizationAway (algebraMap A T.P.B T.Q.s)
  exact SmoothCurve.of_etale k T.P.B _
instance : IsLocalization.Away (T.Q.s * T.P.s) T.R :=
  IsLocalization.Away.mul T.P.B _ _ _
lemma ext_funcs {a b : A}
    (h : algebraMap A T.P.B a = algebraMap A T.P.B b)
    (h' : algebraMap A T.Q.B a = algebraMap A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B) h h'
open Submonoid
private instance locFunc {B R : Type} [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (powers s) ((Algebra.linearMap B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _
lemma glue_funcs {p : T.P.B} {q : T.Q.B}
    (h : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q) :
    ∃ a : A, algebraMap A T.P.B a = p ∧ algebraMap A T.Q.B a = q :=
  mv_glue T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B)
    ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A)
    (fun a => (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm.trans
      (IsScalarTower.algebraMap_apply A T.Q.B T.R a)) h
lemma split_funcs (x : T.R) :
    ∃ p q, x = algebraMap T.P.B T.R p + algebraMap T.Q.B T.R q :=
  mv_surj T.coprime ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A) x
end Pair
end Projection
section Pull
variable (k A B R : Type) [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra A B] [Algebra B R] [Algebra A R]
  [IsScalarTower k A B] [IsScalarTower k B R] [IsScalarTower k A R] [IsScalarTower A B R]
noncomputable local instance _linst_2d36_of_commMonoid_12.{_su0, _su1, _su2} : ∀ (A : Type _su0) (B : Type _su1) (G : Type _su2) [inst : CommMonoid.{_su2} G] [inst_1 : SMul.{_su0, _su2} A G] [inst_2 : SMul.{_su1, _su2} B G] [IsScalarTower.{_su0, _su2, _su2} A G G] [IsScalarTower.{_su1, _su2, _su2} B G G], SMulCommClass.{_su0, _su1, _su2} A B G := @_root_.SMulCommClass.of_commMonoid.{_su0, _su1, _su2}
open KaehlerDifferential
abbrev omegaPull : Ω[A⁄k] →ₗ[A] Ω[B⁄k] := KaehlerDifferential.map k k A B
lemma omegaMap_eq_pull (w) : omegaMap (IsScalarTower.toAlgHom k A B) w = omegaPull k A B w := by
  rw [omegaMap, omegaMapTo_toAlgHom]
  rfl
lemma omegaPull_D (a : A) :
    omegaPull k A B (D k A a) = D k B (algebraMap A B a) :=
  map_D k k A B a
lemma omegaPull_tower (w) :
    omegaPull k B R (omegaPull k A B w) = omegaPull k A R w := by
  rw [← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_comp]
  apply congrArg (fun f => omegaMap f w)
  exact AlgHom.ext fun a => (IsScalarTower.algebraMap_apply A B R a).symm
omit [Algebra k A] [IsScalarTower k A B] [IsScalarTower k A R] in
private instance locForm (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (Submonoid.powers s) ((omegaPull k B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _
end Pull
namespace Projection.Pair
variable (T : Projection.Pair k A)
open KaehlerDifferential
lemma ext_forms {a b : Ω[A⁄k]}
    (h : omegaPull k A T.P.B a = omegaPull k A T.P.B b)
    (h' : omegaPull k A T.Q.B a = omegaPull k A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B) h h'
lemma glue_forms {p : Ω[T.P.B⁄k]} {q : Ω[T.Q.B⁄k]}
    (h : omegaPull k T.P.B T.R p = omegaPull k T.Q.B T.R q) :
    ∃ a : Ω[A⁄k], omegaPull k A T.P.B a = p ∧ omegaPull k A T.Q.B a = q :=
  mv_glue T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B)
    ((omegaPull k T.P.B T.R).restrictScalars A) ((omegaPull k T.Q.B T.R).restrictScalars A)
    (fun a => (omegaPull_tower k A T.P.B T.R a).trans
      (omegaPull_tower k A T.Q.B T.R a).symm) h
variable [SmoothCurve k A] (ι : k →+* ℂ)
lemma connected_iff [CurveTopo] :
    ConnectedSpace (Sol ι T.R) ↔ ConnectedSpace (Sol ι A) := by
  refine (CurveTopo.finite (Sol.restrictC A)
    (Sol.isOpenEmbedding_restrict_away T.R (T.Q.s*T.P.s)) ?_).2.1
  have hp := T.P.finite_compl ι
  have hq := T.Q.finite_compl ι
  rw [Sol.range_restrict_away T.P.s] at hp
  rw [Sol.range_restrict_away T.Q.s] at hq
  rw [Sol.coe_restrictC, Sol.range_restrict_away (T.Q.s*T.P.s)]
  refine (hq.union hp).subset ?_
  rw [← Set.compl_inter]
  exact Set.compl_subset_compl.mpr fun x h =>
    show IsUnit (x (T.Q.s*T.P.s)) from map_mul x _ _ ▸ IsUnit.mul h.1 h.2
lemma exists_through (S : Finset (Sol ι A)) :
    ∃ T : Pair k A, ∀ x ∈ S, ∃ y : Sol ι T.R, y.restrict A = x := by
  classical
  have : CharZero k := ι.charZero
  let pt (x : Sol ι A) : PrimeSpectrum A := ⟨RingHom.ker x, RingHom.ker_isPrime _⟩
  obtain ⟨P, hP⟩ := projection_at k (S.image pt)
  have hf := P.finite_compl ι
  rw [Sol.range_restrict_away P.s] at hf
  obtain ⟨Q, hQ⟩ := projection_at k ((S ∪ hf.toFinset).image pt)
  have cop : IsCoprime P.s Q.s := by
    refine Sol.coprime_of_forall ι fun x hx =>
      hQ (pt x) (Finset.mem_image_of_mem pt (Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)))
    exact fun h => (show IsUnit (x P.s) from h).ne_zero hx
  obtain ⟨T, hp, hq⟩ := exists_pair P Q cop
  refine ⟨T, fun x hx => ?_⟩
  change x ∈ Set.range (Sol.restrict A (B := T.R))
  rw [Sol.range_restrict_away (T.Q.s * T.P.s), hp, hq]
  rw [Set.mem_ofPred, map_mul]
  exact IsUnit.mul
    (isUnit_iff_ne_zero.mpr (hQ (pt x) (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    (isUnit_iff_ne_zero.mpr (hP (pt x) (Finset.mem_image_of_mem _ hx)))
end Projection.Pair
open TensorProduct
lemma Cover.reduced {L : Line k} (B : Cover L) : IsReduced B := by
  let K := FractionRing L.R
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[L.R] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[L.R] K ⊗[L.R] B)
    (Module.Flat.tensorProduct_mk_injective ..)
lemma reduced_curve (ι : k →+* ℂ) [SmoothCurve k A] : IsReduced A := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through ι (A := A) ∅
  have := T.P.B.reduced
  have := T.Q.B.reduced
  refine ⟨fun x hx => T.ext_funcs ?_ ?_⟩
  · rw [map_zero]; exact (hx.map _).eq_zero
  · rw [map_zero]; exact (hx.map _).eq_zero
lemma ext_points [SmoothCurve k A] (ι : k →+* ℂ) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b :=
  have := reduced_curve ι (A := A)
  Sol.eq_of_forall ι h
end Curves
end OAI361461
end
end
end
section
section
noncomputable section
open Filter Set Topology
namespace OAI361461.Curves
open Path.Homotopic.Quotient
section Path
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace Y]
private theorem small_subpath {x y : Y} (p : Path x y) (t : I) {s : Set Y} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ z : I × I in 𝓝 (t,t), range (p.subpath z.1 z.2) ⊆ s := by
  have hc : Continuous (fun z : (I × I) × I => p.subpath z.1.1 z.1.2 z.2) :=
    p.subpath_continuous_family.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h : ∀ᶠ z : I × I in 𝓝 (t,t), ∀ u ∈ (univ : Set I), p.subpath z.1 z.2 u ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto ((t,t),u)).eventually (by simpa [Path.subpath_self] using hs)
  simpa only [mem_univ, forall_const, range_subset_iff] using h
theorem path_induction (P : ∀ x y : Y, πpath x y → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ x, ∃ s ∈ 𝓝 x, ∀ y z (p : Path y z), range p ⊆ s → P y z (.mk p)) :
    ∀ x y γ, P x y γ := by
  rintro x y ⟨p⟩
  let R (a b) := P _ _ (.mk (p.subpath a b))
  have tr (a b c) : R a b → R b c → R a c := by
    intro h h'
    have := trans _ _ _ _ _ h h'
    rwa [← mk_trans, eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩] at this
  have near (t) : ∀ᶠ z in 𝓝 t, R t z ∧ R z t := by
    obtain ⟨s,hs,h⟩ := loc (p t)
    have h₀ := small_subpath p t hs
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with z h₁ h₂
    exact ⟨h _ _ _ h₁,h _ _ _ h₂⟩
  have lc : IsLocallyConstant (R 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (near t).mono fun z hz =>
      propext ⟨fun h => tr _ _ _ h hz.2, fun h => tr _ _ _ h hz.1⟩
  have h : R 0 1 := (lc.apply_eq_of_preconnectedSpace 0 1).mp (near 0).self_of_nhds.1
  simp only [R, Path.subpath_zero_one] at h
  have step : ∀ {a b} (hx : a = x) (hy : b = y),
      P a b (.mk (p.cast hx hy)) → P x y (.mk p) := by
    rintro _ _ rfl rfl; exact id
  exact step _ _ h
theorem path_induction_dense [LocallyPathConnectedSpace Y] {f : X → Y} (hf : DenseRange f)
    (P : ∀ x y : X, πpath (f x) (f y) → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ a, ∃ s ∈ 𝓝 a, ∀ x y (p : Path (f x) (f y)), range p ⊆ s → P x y (.mk p)) :
    ∀ x y γ, P x y γ := by
  let R (a b : Y) (γ : πpath a b) :=
    ∃ s ∈ 𝓝 a, ∃ t ∈ 𝓝 b, ∀ x y (p : Path (f x) a) (q : Path b (f y)),
      range p ⊆ s → range q ⊆ t → P x y ((mk p).trans (γ.trans (mk q)))
  have all : ∀ a b γ, R a b γ := by
    apply path_induction
    · rintro a b c γ δ ⟨s,hs,u,hu,hγ⟩ ⟨v,hv,t,ht,hδ⟩
      refine ⟨s,hs,t,ht,fun x z p q hp hq => ?_⟩
      obtain ⟨w,⟨hw,hwc⟩,hsub⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis b).mem_iff.mp (inter_mem hu hv)
      obtain ⟨y,hy⟩ := hf.mem_nhds hw
      obtain ⟨r,hr⟩ := hwc.joinedIn _ (mem_of_mem_nhds hw) _ hy
      have h := trans _ y _ _ _
        (hγ _ _ _ r hp (range_subset_iff.mpr fun i => (hsub (hr i)).1))
        (hδ _ _ r.symm _ (range_subset_iff.mpr fun i => (hsub (hr (unitInterval.symm i))).2) hq)
      simp only [mk_symm, trans_assoc] at h
      rw [← trans_assoc (mk r)] at h
      simpa [trans_assoc γ δ] using h
    · intro x
      obtain ⟨s,hs,h⟩ := loc x
      refine ⟨interior s,interior_mem_nhds.mpr hs,fun a b r hr =>
        ⟨s,mem_interior_iff_mem_nhds.mp (hr r.source_mem_range),
          s,mem_interior_iff_mem_nhds.mp (hr r.target_mem_range),
          fun y z p q hp hq => ?_⟩⟩
      rw [← mk_trans, ← mk_trans]
      apply h
      rw [Path.trans_range, Path.trans_range]
      exact union_subset hp (union_subset (hr.trans interior_subset) hq)
  intro x y γ
  obtain ⟨s,hs,t,ht,h⟩ := all _ _ γ
  simpa using h x y (.refl _) (.refl _)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds hs)
    (range_subset_iff.mpr fun _ => mem_of_mem_nhds ht)
theorem path_class_eq {s : Set Y} (hs : IsSimplyConnected s)
    {x y : Y} {p q : Path x y} (hp : range p ⊆ s) (hq : range q ⊆ s) :
    mk p = mk q := by
  have := hs.simplyConnectedSpace
  lift x to s using hp p.source_mem_range
  lift y to s using hp p.target_mem_range
  let lift (r : Path (x : Y) (y : Y)) (hr : range r ⊆ s) : Path x y :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self _)⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_,continuous_subtype_val⟩)
variable [LocallyPathConnectedSpace Y] [TopologicalSpace X]
theorem paths_surjective_locus (f : C(X,Y)) (hf : DenseRange f)
    (loc : ∀ a, ∃ s ∈ 𝓝 a, IsSimplyConnected s ∧ IsPathConnected (f ⁻¹' s)) :
    ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f) := by
  apply path_induction_dense hf (fun x y δ => ∃ γ : πpath x y, γ.map f = δ)
  · rintro x y z _ _ ⟨⟨p⟩,rfl⟩ ⟨⟨q⟩,rfl⟩
    exact ⟨mk (p.trans q),congrArg mk (p.map_trans q f.continuous)⟩
  · intro a
    obtain ⟨s,hs,hY,hX⟩ := loc a
    refine ⟨s,hs,fun x y p hp => ?_⟩
    obtain ⟨q,hq⟩ := hX.joinedIn x (hp p.source_mem_range) y (hp p.target_mem_range)
    refine ⟨mk q, ?_⟩
    rw [← mk_map]
    exact path_class_eq hY (range_subset_iff.mpr hq) hp
theorem connected_iff_paths (f : C(X,Y)) (hf : DenseRange f)
    (hp : ∀ x y, Function.Surjective (fun γ : πpath x y => γ.map f)) :
    ConnectedSpace X ↔ ConnectedSpace Y := by
  constructor
  · intro h
    rw [connectedSpace_iff_univ, ← hf.closure_range]
    exact (isConnected_range f.continuous).closure
  · intro h
    have := pathConnectedSpace_iff_connectedSpace.mpr h
    have : PathConnectedSpace X := by
      refine ⟨hf.nonempty,fun x y => ?_⟩
      obtain ⟨⟨p⟩,-⟩ := hp x y (.mk (PathConnectedSpace.somePath ..))
      exact ⟨p⟩
    infer_instance
end Path
end OAI361461.Curves
namespace OAI361461.Analytic
variable {X : Type*} [TopologicalSpace X] [Plots X]
section Disk
variable {k : Reg} {E : Type*} [NormedAddCommGroup E] [Plots E] {x : X}
theorem RegChart.exists_disk (e : RegChart k X E) (hx : x ∈ e.source)
    {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ d : RegChart k X E, x ∈ d.source ∧ d.source ⊆ e.source ∩ s ∧
      ⇑d = e ∧ ⇑d.symm = e.symm ∧ ∃ r > 0, d.target = Metric.ball (e x) r := by
  have ht := e.map_source hx
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show e.target ∩ e.symm ⁻¹' s ∈ 𝓝 (e x) from
    inter_mem (e.open_target.mem_nhds ht) ((e.symm.continuousAt ht) (by rwa [e.left_inv hx])))
  refine ⟨(e.symm.restr (Metric.ball (e x) r)).symm,?_,?_,rfl,rfl,r,hr,?_⟩
  · simp [hx, Metric.mem_ball_self hr, Metric.isOpen_ball.interior_eq]
  · simp only [symm_source, restr_target, symm_target, symm_symm, Metric.isOpen_ball.interior_eq]
    rintro y ⟨hy,hy'⟩
    exact ⟨hy,e.left_inv hy ▸ mem_preimage.mp (h hy').2⟩
  · rw [symm_target, restr_source, Metric.isOpen_ball.interior_eq, symm_source]
    exact inter_eq_self_of_subset_right (h.trans inter_subset_left)
variable [NormedSpace ℝ E]
theorem RegChart.disk_homeo (d : RegChart k X E) {c : E} {r : ℝ} (hr : 0 < r)
    (h : d.target = Metric.ball c r) : Nonempty (d.source ≃ₜ E) := by
  let u : OpenPartialHomeomorph E E := .univBall c r
  exact ⟨d.toOpenPartialHomeomorph.toHomeomorphSourceTarget.trans <|
    (Homeomorph.setCongr (h.trans (OpenPartialHomeomorph.univBall_target c hr).symm)).trans <|
    u.toHomeomorphSourceTarget.symm.trans <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r)).trans <|
    Homeomorph.Set.univ _⟩
end Disk
variable {x : X} {n : ℕ}
theorem HasDim.disk (hx : HasDim x n) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ u : Set X, x ∈ u ∧ IsOpen u ∧ u ⊆ s ∧ Nonempty (u ≃ₜ Cn n) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨d,hx,hsub,-,-,r,hr,h⟩ := e.exists_disk hx hs
  exact ⟨_,hx,d.open_source,hsub.trans inter_subset_right,d.disk_homeo hr h⟩
variable [CManifold X]
theorem basis_contractible (x : X) :
    (𝓝 x).HasBasis
      (fun u : Set X => x ∈ u ∧ IsOpen u ∧ ContractibleSpace u) id := by
  constructor
  intro s
  constructor
  · intro hs
    obtain ⟨u,xu,ho,hsub,⟨e⟩⟩ := (hasDim_cdim x).disk hs
    exact ⟨u,⟨xu,ho,e.contractibleSpace⟩,hsub⟩
  · rintro ⟨u,⟨xu,ho,-⟩,hsub⟩
    exact mem_of_superset (ho.mem_nhds xu) hsub
variable (X) in
theorem CManifold.lpc : LocallyPathConnectedSpace X := by
  apply LocallyPathConnectedSpace.of_bases basis_contractible
  rintro x s ⟨-,-,hs⟩
  change IsPathConnected s
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
theorem exists_good_disk (hx : 0 < cdim x) {s t : Set X}
    (hs : s ∈ 𝓝 x) (ht : tᶜ.Countable) :
    ∃ u : Set X, u ∈ 𝓝 x ∧ u ⊆ s ∧ IsSimplyConnected u ∧ IsPathConnected (u ∩ t) := by
  obtain ⟨u,xu,ho,hsub,⟨e⟩⟩ := (hasDim_cdim x).disk hs
  have := e.contractibleSpace
  refine ⟨u,ho.mem_nhds xu,hsub,inferInstanceAs (SimplyConnectedSpace u),?_⟩
  rw [← Subtype.image_preimage_val]
  apply IsPathConnected.image _ continuous_subtype_val
  rw [← e.symm.isPathConnected_preimage, ← compl_compl t, preimage_compl, preimage_compl]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((ht.preimage Subtype.val_injective).preimage e.symm.injective)
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  simp [Cn]
  omega
open Curves
variable {Y : Type*} [TopologicalSpace Y]
theorem paths_removal (hdim : ∀ x : X, 0 < cdim x)
    (f : C(Y,X)) (hf : IsInducing f) (h : (range f)ᶜ.Countable) :
    DenseRange f ∧ (ConnectedSpace Y ↔ ConnectedSpace X) ∧
    ∀ x y, Function.Surjective (fun p : πpath x y => p.map f) := by
  have := CManifold.lpc X
  have hd : DenseRange f := by
    intro x
    refine mem_closure_iff_nhds.mpr fun s hs => ?_
    obtain ⟨u,-,hsub,-,hu⟩ := exists_good_disk (hdim x) hs h
    exact hu.nonempty.mono (inter_subset_inter_left _ hsub)
  have hp := paths_surjective_locus f hd (by
    intro x
    obtain ⟨u,hn,-,hs,hu⟩ := exists_good_disk (hdim x) univ_mem h
    refine ⟨u,hn,hs,?_⟩
    rwa [hf.isPathConnected_iff, image_preimage_eq_inter_range])
  exact ⟨hd,connected_iff_paths f hd hp,hp⟩
end OAI361461.Analytic
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
open Analytic
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
private lemma twice (A B : Type) {C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [Algebra A C] [Algebra B C]
    [IsScalarTower k A B] [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    {ι : k →+* ℂ} (y : Sol ι C) :
    (y.restrict B).restrict A = y.restrict A :=
  Sol.ext fun a => congrArg _ (IsScalarTower.algebraMap_apply A B C a).symm
lemma exists_projection_through [SmoothCurve k A] (ι : k →+* ℂ)
    (S : Finset (Sol ι A)) :
    ∃ P : Projection k A, ∀ x ∈ S, ∃ y : Sol ι P.B, y.restrict A = x := by
  obtain ⟨T,hT⟩ := Projection.Pair.exists_through ι S
  refine ⟨T.P, fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := hT x hx
  exact ⟨y.restrict T.P.B, twice ..⟩
theorem CurveCoord.assemblyStep : CurveCoord where
  coordinate {k A} _ _ _ _ {ι} x := by
    obtain ⟨P,hP⟩ := exists_projection_through ι {x}
    obtain ⟨y,rfl⟩ := hP x (Finset.mem_singleton_self x)
    have : Algebra.Etale A P.B := .of_isLocalizationAway P.s
    have h : HolIsoAt P.z (y.restrict A) := by
      rw [← (Sol.holIsoAt_restrict A y).comp_iff,
        show _ ∘ Sol.restrict A = P.B.z from funext (P.z_restrict)]
      exact P.B.holIsoAt_z ..
    obtain ⟨e,hx,he⟩ := h.exists_chart
    exact ⟨e,hx,P.t,fun z _ => congrFun he z⟩
theorem CurveTopo.assemblyStep [CurveCoord] : CurveTopo where
  chart x := (CurveCoord.curve).charts x
  loc A _ _ _ _ ι := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    exact CManifold.lpc _
  finite {_ A} _ _ _ _ {ι _} _ f hf hfin := by
    have h : PureDim (Sol ι A) 1 := isAnalyticCurve_iff.mp CurveCoord.curve
    have := h.cManifold
    exact paths_removal (fun x => by rw [(h x).cdim_eq]; decide) f hf.isInducing hfin.countable
section Clopen
variable {ι : k →+* ℂ}
private lemma pair_cover (T : Projection.Pair k A) (x : Sol ι A) :
    x ∈ Set.range (Sol.restrict A (B := T.P.B)) ∨ x ∈ Set.range (Sol.restrict A (B := T.Q.B)) := by
  rw [Sol.range_restrict_away T.P.s, Sol.range_restrict_away T.Q.s]
  have h : IsCoprime (x T.P.s) (x T.Q.s) := T.coprime.map x.toRingHom
  by_cases e : x T.Q.s = 0
  · rw [e] at h
    exact .inl (isCoprime_zero_right.mp h)
  · exact .inr (isUnit_iff_ne_zero.mpr e)
lemma clopen_algebraic [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    {S : Set (Sol ι A)} (h : IsClopen S) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ x : Sol ι A, x e ≠ 0 ↔ x ∈ S := by
  classical
  let f (x : Sol ι A) : ℂ := if x ∈ S then 1 else 0
  have localE (P : Projection k A) : ∃ e : P.B, ∀ y : Sol ι P.B, y e = f (y.restrict A) := by
    obtain ⟨e,he,hf⟩ := Cover.Clopen.exists_idempotent P.B ι _ (h.preimage (Sol.continuous_restrict A))
    refine ⟨e, fun y => ?_⟩
    unfold f
    split
    · exact (hf y).mpr ‹_›
    · by_contra hn
      exact ‹y.restrict A ∉ S› ((hf y).mp ((mul_eq_left₀ hn).mp (he.map y)))
  obtain ⟨T,-⟩ := Projection.Pair.exists_through (A := A) ι ∅
  obtain ⟨p,hp⟩ := localE T.P
  obtain ⟨q,hq⟩ := localE T.Q
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    refine ext_points ι fun y => ?_
    rw [← Sol.restrict_apply, ← Sol.restrict_apply, hp, hq, twice, twice]
  obtain ⟨e,hep,heq⟩ := T.glue_funcs eq
  have he (x : Sol ι A) : x e = f x := by
    rcases pair_cover T x with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · rw [Sol.restrict_apply, hep, hp]
    · rw [Sol.restrict_apply, heq, hq]
  refine ⟨e, ext_points ι fun x => ?_, fun x => ?_⟩ <;>
    by_cases hx : x ∈ S <;> simp [he, f, hx]
theorem CurveComponents.assemblyStep [Cover.Clopen] [CurveTopo] : CurveComponents where
  cut {_} _ _ _ {A} _ _ _ {ι} x := by
    have := CurveTopo.loc A ι
    exact clopen_algebraic (S := pathComponent x)
      (by rw [pathComponent_eq_connectedComponent]; exact isClopen_connectedComponent)
end Clopen
open PrimeSpectrum in
lemma connectedSpectrum_iff (R : Type*) [CommRing R] :
    ConnectedSpace (PrimeSpectrum R) ↔
      Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  constructor
  · intro h
    refine ⟨nonempty_iff_nontrivial.mp h.toNonempty, fun e he => ?_⟩
    rcases preconnectedSpace_iff_clopen.mp h.toPreconnectedSpace (basicOpen e)
        (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h'|h'
    · refine .inl (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.zero (SetLike.ext' ?_))
      simpa using h'
    · refine .inr (basicOpen_injOn_isIdempotentElem he IsIdempotentElem.one (SetLike.ext' ?_))
      simpa using h'
  · rintro ⟨hn,h⟩
    refine { toNonempty := nonempty_iff_nontrivial.mpr hn,
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
    rcases h e he with rfl|rfl <;> simp
lemma connected_spectrum_iff_sol [Cover.Clopen] [IsAlgClosed k] [SmoothCurve k A]
    (ι : k →+* ℂ) :
    ConnectedSpace (PrimeSpectrum A) ↔ ConnectedSpace (Sol ι A) := by
  rw [connectedSpectrum_iff]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨m,hm⟩ := Ideal.exists_maximal A
    obtain ⟨x,_⟩ := Sol.exists_over_maximal ι m
    refine { toNonempty := ⟨x⟩
             toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
    obtain ⟨e,he,he'⟩ := clopen_algebraic hS
    rcases h e he with rfl|rfl
    · left; ext y; simp [← he' y]
    · right; ext y; simp [← he' y]
  · intro hc
    obtain ⟨x⟩ := hc.toNonempty
    refine ⟨⟨0,1,fun h => by simpa using congrArg x h⟩, fun e he => ?_⟩
    have hi (y : Sol ι A) (hy : y e ≠ 0) : y e = 1 := (mul_eq_left₀ hy).mp (he.map y)
    have cl : IsClopen {y : Sol ι A | y e ≠ 0} := by
      refine ⟨?_, isOpen_ne_fun (Sol.continuous_apply e) continuous_const⟩
      have eq (y : Sol ι A) : y e ≠ 0 ↔ y e = 1 := ⟨hi y,fun h => h.symm ▸ one_ne_zero⟩
      simp_rw [eq]
      exact isClosed_eq (Sol.continuous_apply e) continuous_const
    rcases isClopen_iff.mp cl with h|h
    · refine .inl (ext_points ι fun y => ?_)
      rw [map_zero]
      simpa using Set.ext_iff.mp h y
    · refine .inr (ext_points ι fun y => ?_)
      rw [map_one]
      exact hi y ((Set.ext_iff.mp h y).mpr trivial)
open TensorProduct
lemma specialize_tensor_ne {B : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    {x y : B ⊗[k] A} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : B →ₐ[k] K, Algebra.TensorProduct.map f (AlgHom.id k A) x ≠ 0 ∧
      Algebra.TensorProduct.map f (AlgHom.id k A) y ≠ 0 := by
  let b := Module.Free.chooseBasis k A
  let β := (b.baseChange B).repr
  have detect {z} (hz : z ≠ 0) : ∃ i, β z i ≠ 0 := by
    by_contra! h
    exact hz (β.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i, hi⟩ := detect hx
  obtain ⟨j, hj⟩ := detect hy
  have : ∃ p : Sol (algebraMap k K) B, p (β x i * β y j) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hi hj) (Sol.eq_of_forall (algebraMap k K) (fun p => by rw [map_zero, h]))
  obtain ⟨p,hp⟩ := this
  let f := Sol.equivAlgHom p
  have eq (z : B ⊗[k] A) (l) :
      f (β z l) =
        (b.baseChange K).repr (Algebra.TensorProduct.map f (AlgHom.id k A) z) l := by
    induction z with
    | zero => simp
    | tmul => simp [β, Module.Basis.baseChange_repr_tmul]
    | add _ _ h g => simp [h,g]
  change f _ ≠ 0 at hp
  rw [map_mul, eq, eq] at hp
  exact ⟨f, fun h => hp (by simp [h]), fun h => hp (by simp [h])⟩
lemma geoConn_iff_of_isAlgClosed (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum (K ⊗[k] A)) := by
  refine ⟨fun h => h K, ?_⟩
  rw [connectedSpectrum_iff]
  rintro ⟨hn,h⟩ L _ _
  rw [connectedSpectrum_iff]
  have : Nontrivial A := (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom.domain_nontrivial
  refine ⟨inferInstance, ?_⟩
  intro t ht
  obtain ⟨B,hB,z,hz⟩ := TensorProduct.Algebra.exists_of_fg t
  have := B.fg_iff_finiteType.mp hB
  let j := Algebra.TensorProduct.map B.val (AlgHom.id k A)
  have inj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap B.val.toLinearMap Subtype.val_injective
  change j z = t at hz
  subst t
  have hz : IsIdempotentElem z := inj (by rw [map_mul]; exact ht)
  by_contra! bad
  have h0 : z ≠ 0 := fun e => bad.1 (by rw [e,map_zero])
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr fun e => bad.2 (by rw [e,map_one])
  obtain ⟨f,hf,hf'⟩ := specialize_tensor_ne K h0 h1
  rw [map_sub,map_one] at hf'
  exact (h _ (hz.map (Algebra.TensorProduct.map f (AlgHom.id k A)))).elim hf (sub_ne_zero.mp hf')
lemma GeoConn.iff_connectedSpace [IsAlgClosed k] :
    GeoConn k A ↔ ConnectedSpace (PrimeSpectrum A) :=
  (geoConn_iff_of_isAlgClosed k).trans (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.lid k A).toRingEquiv).connectedSpace_iff
theorem CurveConn.assemblyStep [Cover.Clopen] : CurveConn where
  iff_connected A _ _ _ _ σ := by
    let := σ.toAlgebra
    rw [geoConn_iff_of_isAlgClosed ℂ, connected_spectrum_iff_sol (RingHom.id ℂ)]
    exact Sol.tensorHomeomorph.connectedSpace_iff
end OAI361461.Curves
end
end
end
section
section
noncomputable section
open Filter Topology Module
namespace OAI361461.Curves.Cover
variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k}
variable (A : Cover L) {ι : k →+* ℂ}
lemma pt_mem_range (p : A.Pt ι) (h : A.z p ∈ Set.range ι) (a : A) :
    p a ∈ Set.range ι := by
  obtain ⟨x,hx⟩ := h
  have hne : L.d.eval₂ (RingHom.id k) x ≠ 0 := by
    apply mt (congrArg ι)
    rw [Polynomial.hom_eval₂, hx, map_zero]
    exact (A.eval_isUnit p).ne_zero
  let g : A.Fiber (RingHom.id k) x → A.Fiber ι (A.z p) :=
    fun q => ⟨q.val.map ι,(congrArg ι q.property).trans hx⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Sol.ext fun b => ι.injective (congrArg (fun q => q.val b) h))
  have hc := (A.card_fiber hne).trans (A.card_fiber (A.eval_isUnit p).ne_zero).symm
  obtain ⟨q,hq⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩).2 ⟨p,rfl⟩
  exact ⟨_,congrArg (fun r => r.val a) hq⟩
lemma algebraize_ground {f : A.Pt ι → ℂ} (h : TameFn A.z f)
    (hf : ∀ p, A.z p ∈ Set.range ι → f p ∈ Set.range ι) :
    ∃ a : A, ∀ p : A.Pt ι, p a = f p := by
  let B := A.map ι
  let e : Change ι A B := A.change ι
  let g : B.Pt (RingHom.id ℂ) ≃ₜ A.Pt ι := e.homeo rfl
  have hz p : A.z (g p) = B.z p := e.z_homeo rfl p
  obtain ⟨b,hb⟩ := B.algebraize (h.comp g.continuous hz)
  have ge p a : g p a = p (e a) := e.homeo_apply rfl p a
  let := ι.toAlgebra
  obtain ⟨r,hr⟩ := (Algebra.linearMap k ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have proj (x : ℂ) (hx : x ∈ Set.range ι) : ι (r x) = x := by
    obtain ⟨y,rfl⟩ := hx
    exact congrArg ι (DFunLike.congr_fun hr y)
  have aux (t : B) : ∃ a : A, ∀ p, A.z (g p) ∈ Set.range ι → g p a = ι (r (p t)) := by
    induction t using e.induction with
    | add t u ih ik =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨c,hc⟩ := ik
      exact ⟨a+c, fun p hp => by simp [ha _ hp,hc _ hp]⟩
    | smul x a =>
      refine ⟨r x • a,fun p hp => ?_⟩
      obtain ⟨y,hy⟩ := A.pt_mem_range (g p) hp a
      rw [Algebra.smul_def, map_mul, Sol.commutes, Algebra.smul_def, map_mul, Sol.commutes,
        ← ge, ← hy, RingHom.id_apply, mul_comm x]
      change _ = ι (r (y • x))
      rw [map_smul, smul_eq_mul, map_mul, mul_comm]
  obtain ⟨a, ha⟩ := aux b
  have he : e a = b := by
    refine B.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective ι.injective)
      fun p hp => ?_
    rw [← hz] at hp
    rw [← ge, ha p hp, hb p]
    exact proj _ (hf _ hp)
  refine ⟨a, fun q => ?_⟩
  obtain ⟨p,rfl⟩ := g.surjective q
  rw [ge, he]
  exact hb p
theorem existsUnique_pull {A B : Cover L} (f : B.Pt ι → A.Pt ι)
    (hf : Continuous f) (hz : ∀ p, A.z (f p) = B.z p) :
    ∃! g : A →ₐ[L.R] B, pull g = f := by
  choose g hg using fun a => B.algebraize_ground ((A.tame_eval ι a).comp hf hz)
    (fun p hp => A.pt_mem_range (f p) ((hz p).symm ▸ hp) a)
  change ∀ a p, p (g a) = f p a at hg
  let G : A →ₐ[L.R] B := {
    toFun := g
    map_one' := B.pt_ext ι fun p => by simp [hg]
    map_mul' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    map_zero' := B.pt_ext ι fun p => by simp [hg]
    map_add' := fun _ _ => B.pt_ext ι fun p => by simp [hg]
    commutes' := fun r => B.pt_ext ι fun p => by
      have e : A.res (f p) = B.res p := L.sol_ext (hz p)
      rw [hg]; exact DFunLike.congr_fun e r }
  have h : pull G = f := funext fun p => Sol.ext fun a => hg a p
  exact ⟨G,h,fun _ e => pull_injective ι (Eq.trans e h.symm)⟩
open MumfordTate.M.RH in
theorem Clopen.assemblyStep : Clopen where
  exists_idempotent A ι S h := by
    classical
    let f (p : A.Pt ι) : ℂ := if p ∈ S then 1 else 0
    have hf : TameFn A.z f := by
      constructor
      · intro s x hs _
        by_cases hx : s x ∈ S
        · exact analyticAt_const.congr ((hs.eventually (h.2.eventually_mem hx)).mono
            fun _ h => (if_pos h).symm)
        · exact analyticAt_const.congr ((hs.eventually (h.1.isOpen_compl.eventually_mem hx)).mono
            fun _ h => (if_neg h).symm)
      · intro s x _
        refine (Moderate.const (1 : ℂ)).of_isBigO (.of_bound 1 (.of_forall fun y => ?_))
        by_cases hy : s y ∈ S <;> simp [f,hy]
    have hr (p : A.Pt ι) : f p ∈ Set.range ι := by
      by_cases hp : p ∈ S
      · exact ⟨1,by simp [f,hp]⟩
      · exact ⟨0,by simp [f,hp]⟩
    obtain ⟨a,ha⟩ := A.algebraize_ground hf (fun p _ => hr p)
    exact ⟨a,A.pt_ext ι fun p => by by_cases hp : p ∈ S <;> simp [ha,f,hp],
      fun p => by simp [ha,f]⟩
end OAI361461.Curves.Cover
namespace OAI361461.Curves
namespace Line
lemma baseEval_ext {L : Line ℂ} {r s : L.R}
    (h : ∀ z, L.baseEval z r = L.baseEval z s) : r = s := by
  refine sub_eq_zero.mp (L.zero_of_eval (RingHom.id ℂ) Set.infinite_univ
    (fun z _ hz => ?_))
  rw [map_sub]
  exact sub_eq_zero.mpr (h ⟨z, mt (L.mem_poles ..).mp hz.ne_zero⟩)
open MumfordTate.M.RH in
lemma unit_of_eval_ne {L : Line ℂ} {r : L.R} (h : ∀ z, L.baseEval z r ≠ 0) :
    IsUnit r := by
  have ht : TameFn Subtype.val (fun z => (L.baseEval z r)⁻¹) := by
    constructor
    · intro s a hs ha
      exact ((L.tame_baseEval r).hol hs ha).inv (h _)
    · intro s a ha
      refine .of_meromorphicAt (L.meromorphicAt_eval (s := L.baseEval ∘ s) ?_ r).inv
      simpa using! ha
  obtain ⟨t,e⟩ := L.rational ht
  exact isUnit_iff_exists_inv.mpr ⟨t,baseEval_ext (fun z => by simp [e,h])⟩
end Line
namespace Realization
variable (L : Line ℂ) {X : Type} [TopologicalSpace X]
structure Model where
  proj : X → L.Base
  fin : FinCovering proj
  sep : Kernel.SeparatorClaim.{0}
namespace Model
variable {L} (m : Model L (X := X))
def A : Type := ↥(tameAlgebra (Subtype.val ∘ m.proj))
instance : CommRing m.A := by unfold A; infer_instance
def ev (x : X) : m.A →+* ℂ where
  toFun a := a.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
lemma ext {a b : m.A} (h : ∀ x, m.ev x a = m.ev x b) : a = b :=
  Subtype.ext (funext h)
instance : Algebra L.R m.A := RingHom.toAlgebra {
  toFun r := ⟨_, (L.tame_baseEval r).comp m.fin.covering.continuous (fun _ => rfl)⟩
  map_one' := m.ext fun x => map_one (L.baseEval (m.proj x))
  map_zero' := m.ext fun x => map_zero (L.baseEval (m.proj x))
  map_add' a b := m.ext fun x => map_add (L.baseEval (m.proj x)) a b
  map_mul' a b := m.ext fun x => map_mul (L.baseEval (m.proj x)) a b }
lemma ev_algebraMap (x : X) (r : L.R) :
    m.ev x (algebraMap L.R m.A r) = L.baseEval (m.proj x) r := rfl
instance (y : L.Base) : Fintype (Pfiber m.proj y) :=
  letI := m.fin.finite y
  Fintype.ofFinite _
open MumfordTate.M.RH in
lemma separates (y : L.Base) [DecidableEq (Pfiber m.proj y)] (i : Pfiber m.proj y) :
    ∃ a : m.A, ∀ j : Pfiber m.proj y, m.ev j.val a = if j = i then 1 else 0 := by
  have hp := m.fin.covering
  let T := Covering.action hp
  obtain ⟨F,hi,hj,hF,d,B,-,hB⟩ := m.sep T.act T.act_refl (fun p q => Equiv.ext (T.act_trans p q)) y i
  let f (x : X) := F (m.proj x) ⟨x,rfl⟩
  have e z (j : Pfiber m.proj z) : f j.val = F z j := by
    obtain ⟨j,hj⟩ := j
    change m.proj j = z at hj
    subst z
    rfl
  have hf : TameFn (Subtype.val ∘ m.proj) f := by
    constructor
    · intro s a hs h
      refine ((hF (m.proj (s a)) ⟨s a,rfl⟩).comp (x := a) (f := (Subtype.val ∘ m.proj) ∘ s) h).congr ?_
      filter_upwards [hs.eventually (hp.eventually_monodromy_direct (s a))] with z hz
      refine (congrArg (fun b => F b ((T.act (direct (m.proj (s a)) b)) ⟨s a,rfl⟩))
        (toU_coe (m.proj (s z)))).trans ?_
      exact (e _ _).symm.trans (congrArg (fun q => f q.val) hz)
    · intro s a h
      refine ((Moderate.const B).mul (((Moderate.const 1).add
        (Moderate.of_meromorphicAt h).norm).pow d)).of_isBigO
        (.of_bound 1 (.of_forall fun z => ?_))
      rw [one_mul]
      exact (hB _ _).trans (le_abs_self _)
  refine ⟨⟨f,hf⟩, fun j => (e _ j).trans ?_⟩
  split_ifs with h
  · rw [h,hi]
  · exact hj _ h
lemma trace_exists :
    ∃ t : m.A →ₗ[L.R] L.R, ∀ a y,
      L.baseEval y (t a) = ∑ x : Pfiber m.proj y, m.ev x.val a := by
  have aux (a : m.A) : ∃ r, ∀ y, L.baseEval y r = ∑ x : Pfiber m.proj y, m.ev x.val a := by
    simpa only [finsum_eq_sum_of_fintype] using!
      L.rational ((show TameFn _ (fun x => m.ev x a) from a.property).trace m.fin)
  choose t ht using aux
  refine ⟨⟨⟨t,?_⟩,?_⟩, ht⟩
  · intro a b
    exact Line.baseEval_ext fun y => by simp [ht, Finset.sum_add_distrib]
  · intro r a
    refine Line.baseEval_ext fun y => ?_
    rw [smul_eq_mul,map_mul,ht,ht, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ev_algebraMap, show m.proj x.val = y from x.property]
    rfl
lemma injection (y : L.Base) :
    ∃ t : m.A →ₗ[L.R] (Pfiber m.proj y → L.R), Function.Injective t := by
  classical
  obtain ⟨t,ht⟩ := m.trace_exists
  choose b hb using m.separates y
  let G := Matrix.of fun i j => t (b i * b j)
  have hG : G.det ≠ 0 := by
    have h : (L.baseEval y).toRingHom.mapMatrix G = 1 := by
      ext i j
      simp [G,ht,hb,Matrix.one_apply]
      simp [eq_comm]
    apply mt (congrArg (L.baseEval y).toRingHom)
    rw [RingHom.map_det, h, Matrix.det_one, map_zero]
    exact one_ne_zero
  let mul (a : m.A) : m.A →ₗ[L.R] m.A :=
    { toFun := fun z => a * z
      map_add' := mul_add a
      map_smul' := fun r z => mul_smul_comm r a z }
  refine ⟨LinearMap.pi (fun i => t.comp (mul (b i))),
    (injective_iff_map_eq_zero _).mpr fun a ha => ?_⟩
  have hk i : t (b i * a) = 0 := congrFun ha i
  have aux (z : L.Base) (hz : L.baseEval z G.det ≠ 0) (x : Pfiber m.proj z) :
      m.ev x.val a = 0 := by
    let e := (Covering.action m.fin.covering).act (direct y z)
    let M := Matrix.of fun i j => m.ev (e j).val (b i)
    have hg : (L.baseEval z).toRingHom.mapMatrix G = M * M.transpose := by
      ext i j
      simp [G,ht, Matrix.mul_apply, M]
      rw [← e.sum_comp]
    change (L.baseEval z).toRingHom G.det ≠ 0 at hz
    rw [RingHom.map_det,hg,Matrix.det_mul] at hz
    obtain ⟨j,rfl⟩ := e.surjective x
    by_contra h
    apply (left_ne_zero_of_mul hz)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun k => m.ev (e k).val a,
      mt (congrFun · j) h, ?_⟩
    funext i
    have h := ht (b i * a) z
    rw [hk, map_zero, ← e.sum_comp] at h
    simp only [map_mul] at h
    exact h.symm
  apply m.ext
  intro x
  obtain ⟨u,hu⟩ := m.separates (m.proj x) ⟨x,rfl⟩
  have h : t (u * a) = 0 := by
    suffices G.det * t (u * a) = 0 from (mul_eq_zero.mp this).resolve_left hG
    refine Line.baseEval_ext fun z => ?_
    rw [map_zero, map_mul, mul_eq_zero, ht]
    refine or_iff_not_imp_left.mpr fun hz => Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, aux z hz i, mul_zero]
  simpa [h,hu] using (ht (u * a) (m.proj x)).symm
instance : Module.Finite L.R m.A :=
  let ⟨t, ht⟩ := m.injection (toU _ 0)
  .of_injective t ht
instance : Module.Free L.R m.A :=
  let ⟨t,ht⟩ := m.injection (toU _ 0)
  Free.of_equiv (LinearEquiv.ofInjective t ht).symm
def pt (y : L.Base) (x : Pfiber m.proj y) :
    Sol (L.baseEval y).toRingHom m.A where
  toRingHom := m.ev x.val
  commutes' r := (m.ev_algebraMap _ _).trans
    (congrArg (fun z => L.baseEval z r) x.property)
lemma splitting (y : L.Base) : Sol.IsSplitting (m.pt y) := by
  classical
  have hi : Function.Injective (m.pt y) := by
    intro x x' h
    obtain ⟨a,ha⟩ := m.separates y x'
    by_contra hne
    have e : m.ev x.val a = m.ev x'.val a := DFunLike.congr_fun h a
    rw [ha,ha,if_neg hne,if_pos rfl] at e
    exact zero_ne_one e
  have := Sol.finite (A := m.A) (L.baseEval y).toRingHom
  let := Fintype.ofFinite (Sol (L.baseEval y).toRingHom m.A)
  refine .of_injective hi (le_antisymm
    ((Fintype.card_le_of_injective _ hi).trans (Sol.card_le _)) ?_)
  obtain ⟨_,ht⟩ := m.injection y
  simpa using LinearMap.finrank_le_finrank_of_injective ht
instance : Algebra.Etale L.R m.A := by
  let b := Module.finBasis L.R m.A
  rw [EtaleTrace.etale_iff_discr b]
  refine Line.unit_of_eval_ne fun y => ?_
  have hs := m.splitting y
  have h := hs.reindex (Fintype.equivFinOfCardEq hs.card).symm
  change (L.baseEval y).toRingHom _ ≠ 0
  rw [h.discr b]
  exact pow_ne_zero _ ((Sol.IsSplitting.iff_isUnit_det b).mp h).ne_zero
lemma realizes :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = m.proj x := by
  let C := Cover.ofRing L m.A
  let f (x : X) : C.Pt (RingHom.id ℂ) := {
    toRingHom := m.ev x
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply ℂ L.R C]
      exact (m.ev_algebraMap x _).trans ((L.baseEval _).commutes _) }
  have hz x : C.z (f x) = m.proj x :=
    (m.ev_algebraMap x _).trans (L.baseEval_t _)
  have hz' : IsLocalHomeomorph (Subtype.val ∘ m.proj) :=
    ((isOpen_U _).isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      m.fin.covering.isLocalHomeomorph
  have hc : Continuous f :=
    (Sol.continuous_iff f).mpr fun a => (show TameFn (Subtype.val ∘ m.proj)
      (fun x => f x a) from (a : m.A).property).continuous hz'
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : m.proj x = m.proj y := Subtype.ext (by rw [← hz, ← hz,h])
      have : (⟨x,e⟩ : Pfiber m.proj (m.proj y)) = ⟨y,rfl⟩ :=
        (m.splitting _).injective (Sol.ext fun a => DFunLike.congr_fun h a)
      exact congrArg Subtype.val this
    · intro q
      let y : L.Base := C.proj _ q
      have r : C.res q = L.baseEval y := L.sol_ext (L.baseEval_t y).symm
      let q' : Sol (L.baseEval y).toRingHom m.A :=
        ⟨q.toRingHom, fun r₀ => DFunLike.congr_fun r r₀⟩
      obtain ⟨x,hx⟩ := (m.splitting y).bijective.2 q'
      exact ⟨x.val, Sol.ext fun a => DFunLike.congr_fun hx a⟩
  rw [← show C.z ∘ f = Subtype.val ∘ m.proj from funext hz] at hz'
  have ho := (hz'.of_comp (C.isLocalHomeomorph_z _) hc).isOpenMap
  exact ⟨C,IsHomeomorph.homeomorph f ⟨hc,ho,hf⟩,hz⟩
end Model
theorem exists_cover_complex (hs : Kernel.SeparatorClaim.{0}) (p : X → L.Base) (hp : FinCovering p) :
    ∃ C : Cover L, ∃ e : X ≃ₜ C.Pt (RingHom.id ℂ), ∀ x, C.z (e x) = p x :=
  Model.realizes ⟨p,hp,hs⟩
end Realization
end OAI361461.Curves
end
end
end
theorem OMAFold.N0c02594765aa.sol_H1 : OMAFold.N0c02594765aa.H1 := by
  intro hCT
  haveI := hCT
  haveI := OAI361461.Curves.Cover.Clopen.assemblyStep
  exact OAI361461.Curves.CurveComponents.assemblyStep
end
section
section
section
namespace OAI361461
open CategoryTheory
universe u v
structure Site where
  Obj : Type u
  [cat : Category.{0} Obj]
  pt : Type u
  ptOver : Obj → pt → Type
  map {U V : Obj} (f : U ⟶ V) (p : pt) : ptOver U p → ptOver V p
  map_id {U : Obj} (p : pt) (x : ptOver U p) : map (𝟙 U) p x = x
  map_comp {U V W : Obj} (f : U ⟶ V) (g : V ⟶ W) (p : pt) (x : ptOver U p) :
    map ((f ≫ g)) p x = map g p (map f p x)
  inhabited (p : pt) : ∃ U, Nonempty (ptOver U p)
  refine_pair {p : pt} {U V : Obj} (x : ptOver U p) (y : ptOver V p) :
    ∃ (W : Obj) (z : ptOver W p) (f : W ⟶ U) (g : W ⟶ V),
      map f p z = x ∧ map g p z = y
  refine_eq {U V : Obj} (f g : U ⟶ V) {p : pt} (x : ptOver U p) :
    map f p x = map g p x →
    ∃ (W : Obj) (z : ptOver W p) (i : W ⟶ U), map i p z = x ∧ (i ≫ f) = (i ≫ g)
noncomputable instance _inst_9602_cat_1.{_su0} : (self : OAI361461.Site.{_su0}) → CategoryTheory.Category.{0, _su0} (OAI361461.Site.Obj.{_su0} self) := @_root_.OAI361461.Site.cat.{_su0}
@[simp] theorem _simp_9602_map_id_2.{_su0} : ∀ (self : OAI361461.Site.{_su0}) {U : OAI361461.Site.Obj.{_su0} self} (p : OAI361461.Site.pt.{_su0} self) (x : OAI361461.Site.ptOver.{_su0} self U p), Eq.{1} (OAI361461.Site.map.{_su0} self (CategoryTheory.CategoryStruct.id.{0, _su0} U) p x) x := @_root_.OAI361461.Site.map_id.{_su0}
@[simp] theorem _simp_9602_map_comp_3.{_su0} : ∀ (self : OAI361461.Site.{_su0}) {U V W : OAI361461.Site.Obj.{_su0} self} (f : Quiver.Hom.{0, _su0} U V) (g : Quiver.Hom.{0, _su0} V W) (p : OAI361461.Site.pt.{_su0} self) (x : OAI361461.Site.ptOver.{_su0} self U p), Eq.{1} (OAI361461.Site.map.{_su0} self (CategoryTheory.CategoryStruct.comp.{0, _su0} f g) p x) (OAI361461.Site.map.{_su0} self g p (OAI361461.Site.map.{_su0} self f p x)) := @_root_.OAI361461.Site.map_comp.{_su0}
abbrev Site.Fam (S : Site) (A : S.pt → Type*) (U : S.Obj) :=
  ∀ p, S.ptOver U p → A p
structure Sheets {S : Site.{u}} (A : S.pt → Type v) where
  Good {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Good s) :
    Good (fun p y => s p (S.map f p y))
  locality {U : S.Obj} {s : S.Fam A U} (h : ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      Good (fun q z => s q (S.map f q z))) : Good s
  exists_good {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Good s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Good s) (ht : Good t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)
namespace Sheets
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
def Global (a : Sheets A) (s : ∀ p, A p) : Prop :=
  ∀ U, a.Good (U := U) (fun p _ => s p)
def Map (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, a.Good s → b.Good (fun p x => f p (s p x))
def Map₂ (a : Sheets A) (b : Sheets B) (c : Sheets C) (f : ∀ p, A p → B p → C p) : Prop :=
  ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄,
    a.Good s → b.Good t → c.Good (fun p x => f p (s p x) (t p x))
structure Hom (a : Sheets A) (b : Sheets B) where
  app : ∀ p, A p → B p
  map : a.Map b app
theorem _root_.OAI361461.Sheets.Hom.ext.{_su0, _su1, _su2} {S : OAI361461.Site.{_su2}} {A : OAI361461.Site.pt.{_su2} S → Type _su0} {B : OAI361461.Site.pt.{_su2} S → Type _su1} {a : OAI361461.Sheets.{_su2, _su0} A} {b : OAI361461.Sheets.{_su2, _su1} B} {x y : OAI361461.Sheets.Hom.{_su0, _su1, _su2} a b} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} x) (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI361461.Sheets.Hom.ext_iff.{_su0, _su1, _su2} {S : OAI361461.Site.{_su2}} {A : OAI361461.Site.pt.{_su2} S → Type _su0} {B : OAI361461.Site.pt.{_su2} S → Type _su1} {a : OAI361461.Sheets.{_su2, _su0} A} {b : OAI361461.Sheets.{_su2, _su1} B} {x y : OAI361461.Sheets.Hom.{_su0, _su1, _su2} a b} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} x) (OAI361461.Sheets.Hom.app.{_su0, _su1, _su2} y) := by cases x; cases y; simp
instance {a : Sheets A} {b : Sheets B} :
    CoeFun (a.Hom b) (fun _ => ∀ p, A p → B p) :=
  ⟨Hom.app⟩
end Sheets
structure Sh (S : Site.{u}) where
  carrier : S.pt → Type v
  sheets : Sheets carrier
variable {S : Site}
instance {S : Site.{u}} : CoeFun (Sh.{u,v} S) (fun _ => S.pt → Type v) :=
  ⟨Sh.carrier⟩
abbrev Sh.Hom (A : Sh S) (B : Sh S) := A.sheets.Hom B.sheets
structure Geom (S : Site) (T : Site) where
  pt : S.pt → T.pt
  overS (U : T.Obj) : Sheets (S := S) (fun p => T.ptOver U (pt p))
  map {U V : T.Obj} (f : U ⟶ V) :
    (overS U).Map (overS V) (fun p => T.map f (pt p))
class Sheets.Additive {A : S.pt → Type*} [∀ p, AddCommGroup (A p)] (a : Sheets A) : Prop where
  zero : a.Global (fun _ => 0)
  add : a.Map₂ a a (fun _ => (· + ·))
  neg : a.Map a (fun _ => (- ·))
instance {T : Site} : CoeFun (Geom S T) (fun _ => S.pt → T.pt) :=
  ⟨Geom.pt⟩
structure AbSh (S : Site.{u}) where
  stalk : S.pt → AddCommGrpCat.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
noncomputable instance _inst_9602_additive_4.{_su0, _su1} : ∀ {S : OAI361461.Site.{_su0}} (self : OAI361461.AbSh.{_su0, _su1} S), OAI361461.Sheets.Additive.{_su1, _su0} (OAI361461.AbSh.sheets.{_su0, _su1} self) := @_root_.OAI361461.AbSh.additive.{_su0, _su1}
abbrev AbSh.toSh (A : AbSh S) : Sh S := ⟨_, A.sheets⟩
structure AbSh.Hom (A : AbSh S) (B : AbSh S) where
  app : ∀ p, A.stalk p →+ B.stalk p
  map : A.sheets.Map B.sheets (fun p => app p)
theorem _root_.OAI361461.AbSh.Hom.ext_iff.{_su0, _su1, _su2} {S : OAI361461.Site.{_su0}} {A : OAI361461.AbSh.{_su0, _su1} S} {B : OAI361461.AbSh.{_su0, _su2} S} {x y : OAI361461.AbSh.Hom.{_su0, _su1, _su2} A B} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y ↔ Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} x) (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} y) := by cases x; cases y; simp
theorem _root_.OAI361461.AbSh.Hom.ext.{_su0, _su1, _su2} {S : OAI361461.Site.{_su0}} {A : OAI361461.AbSh.{_su0, _su1} S} {B : OAI361461.AbSh.{_su0, _su2} S} {x y : OAI361461.AbSh.Hom.{_su0, _su1, _su2} A B} : Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} x) (OAI361461.AbSh.Hom.app.{_su0, _su1, _su2} y) → Eq.{max (max (_su0 + 1) (_su1 + 1)) (_su2 + 1)} x y := by cases x; cases y; intros; simp_all
end OAI361461
end
end
section
section
noncomputable section
universe u
namespace OAI361461
open CategoryTheory
variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}
namespace Sheets
def IsLocal (a : Sheets A) : Prop :=
  ∀ x, ∃ (U : S.Obj) (_ : S.ptOver U x) (e : ∀ y, S.ptOver U y → (A x ≃ A y)),
    ∀ i, a.Good (fun y v => e y v i)
structure Lisse (a : Sheets A) : Prop where
  isLocal : a.IsLocal
  finite (x : S.pt) : Finite (A x)
theorem IsLocal.of_map (ha : a.IsLocal) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.IsLocal := by
  intro x
  obtain ⟨U, u, t, ht⟩ := ha x
  exact ⟨U, u, fun y v => (e x).symm.trans ((t y v).trans (e y)), fun i => he (ht _)⟩
theorem Lisse.of_map (ha : a.Lisse) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.Lisse where
  isLocal := ha.isLocal.of_map e he
  finite x := have := ha.finite x; Finite.of_equiv _ (e x)
structure Frame (a : Sheets A) (U : S.Obj) (I : Type*) where
  equiv (p : S.pt) (x : S.ptOver U p) : I ≃ A p
  good (i : I) : a.Good (fun p x => equiv p x i)
variable {U V : S.Obj} {I : Type*} {J : Type*}
instance : CoeFun (a.Frame U I) (fun _ => ∀ p, S.ptOver U p → (I ≃ A p)) :=
  ⟨Frame.equiv⟩
def Frame.res (e : a.Frame U I) (f : V ⟶ U) : a.Frame V I :=
  ⟨fun p y => e p (S.map f p y), fun i => a.res f (e.good i)⟩
def Frame.relabel (e : a.Frame U I) (f : J ≃ I) : a.Frame U J :=
  ⟨fun p y => f.trans (e p y), fun i => e.good (f i)⟩
theorem IsLocal.frame (ha : a.IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : a.Frame U (A p)), e p x = .refl _ := by
  obtain ⟨U, x, e, he⟩ := ha p
  exact ⟨U, x, Frame.relabel ⟨e, he⟩ (e p x).symm, Equiv.symm_trans_self _⟩
theorem IsLocal.refine_frame (ha : a.IsLocal) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) (e : a.Frame V (A p)),
      S.map f p y = x ∧ e p y = .refl _ := by
  obtain ⟨W, z, d, hd⟩ := ha.frame p
  obtain ⟨V, y, f, g, hy, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, f, d.res g, hy, hd⟩
theorem IsLocal.of_frames
    (h : ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p) (I : Type*), Nonempty (a.Frame U I)) :
    a.IsLocal := by
  intro p
  obtain ⟨U, x, I, ⟨e⟩⟩ := h p
  let d := e.relabel (e p x).symm
  exact ⟨U, x, d, d.good⟩
def reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  locality h := a.locality h
  exists_good {p} i := by
    obtain ⟨U, x, s, hs, eq⟩ := a.exists_good ((e p).symm i)
    exact ⟨U, x, fun q y => e q (s q y), by simpa, by simp [eq]⟩
  local_eq hs ht _ x eq := by
    obtain ⟨V, y, f, hy, h⟩ := a.local_eq hs ht x (by rw [eq])
    exact ⟨V, y, f, hy, fun q z => (e q).symm.injective (h q z)⟩
theorem map_reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p) := by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa
theorem map_reindex_symm (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm) := fun _ _ hs => hs
theorem Lisse.reindex (ha : a.Lisse) (e : ∀ p, A p ≃ B p) : (a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)
theorem IsLocal.reindex (ha : a.IsLocal) (e : ∀ p, A p ≃ B p) : (a.reindex e).IsLocal :=
  ha.of_map e (a.map_reindex e)
end Sheets
namespace Site
structure FTest (S : Site.{u}) where
  size : S.pt → ℕ
  sheets : Sheets (fun p => Fin (size p))
  isLocal : sheets.IsLocal
abbrev FTest.obj (T : FTest S) (p : S.pt) := Fin (T.size p)
theorem FTest.lisse (T : FTest S) : T.sheets.Lisse :=
  ⟨T.isLocal, fun _ => inferInstance⟩
structure FPath (S : Site.{u}) (x y : S.pt) where
  test (T : FTest S) : T.obj x ≃ T.obj y
  natural {T R : FTest S} (f : T.sheets.Hom R.sheets) (i : T.obj x) :
    test R (f x i) = f y (test T i)
end Site
namespace Sheets.Lisse
structure Model (a : Sheets A) where
  test : S.FTest
  equiv (p : S.pt) : A p ≃ test.obj p
  to_map : a.Map test.sheets (fun p => equiv p)
  from_map : test.sheets.Map a (fun p => (equiv p).symm)
theorem nonempty_model (ha : a.Lisse) : Nonempty (Model a) := by
  have := ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e' := fun p => (e p).some
  exact ⟨⟨⟨n, a.reindex e', (ha.reindex e').isLocal⟩, e', a.map_reindex _, a.map_reindex_symm _⟩⟩
def model (ha : a.Lisse) : Model a := ha.nonempty_model.some
end Sheets.Lisse
namespace Site.FPath
variable {x y z w : S.pt}
def tr (g : S.FPath x y) (ha : a.Lisse) : A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)
theorem tr_map (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p} (hf : a.Map b f) (i : A x) :
    g.tr hb (f x i) = f y (g.tr ha i) := by
  let f' : ha.model.test.sheets.Hom hb.model.test.sheets :=
    ⟨fun p j => hb.model.equiv p (f p ((ha.model.equiv p).symm j)),
      fun _ _ hs => hb.model.to_map (hf (ha.model.from_map hs))⟩
  apply (hb.model.equiv y).injective
  simpa [tr, f'] using g.natural f' (ha.model.equiv x i)
theorem tr_hom (g : S.FPath x y) (ha : a.Lisse) (hb : b.Lisse)
    (f : a.Hom b) (i : A x) : g.tr hb (f x i) = f y (g.tr ha i) :=
  g.tr_map ha hb f.map i
theorem tr_test (g : S.FPath x y) (T : FTest S) : g.tr T.lisse = g.test T := by
  ext i
  have h := g.natural (T := T) (R := T.lisse.model.test)
    ⟨fun p => T.lisse.model.equiv p, T.lisse.model.to_map⟩ i
  change g.test _ (T.lisse.model.equiv x i) = T.lisse.model.equiv y _ at h
  simp [tr, h]
theorem test_ext {g h : S.FPath x y} (H : ∀ T, g.test T = h.test T) : g = h := by
  cases g; cases h
  congr; exact funext H
theorem ext {g h : S.FPath x y}
    (H : ∀ {A : S.pt → Type} {a : Sheets A} (ha : a.Lisse), g.tr ha = h.tr ha) :
    g = h := test_ext fun T => by simpa only [tr_test] using H T.lisse
protected def refl (x : S.pt) : S.FPath x x := ⟨fun _ => .refl _, fun _ _ => rfl⟩
protected def trans (g : S.FPath x y) (h : S.FPath y z) : S.FPath x z where
  test T := (g.test T).trans (h.test T)
  natural f i := by simp [natural]
protected def symm (g : S.FPath x y) : S.FPath y x where
  test T := (g.test T).symm
  natural f i := by rw [Equiv.symm_apply_eq, natural, Equiv.apply_symm_apply]
@[simp]
theorem tr_refl (x : S.pt) (ha : a.Lisse) : (FPath.refl x).tr ha = .refl _ := by
  ext; simp [tr, FPath.refl]
@[simp]
theorem tr_trans (g : S.FPath x y) (h : S.FPath y z) (ha : a.Lisse) :
    (g.trans h).tr ha = (g.tr ha).trans (h.tr ha) := by
  ext; simp [tr, FPath.trans]
@[simp]
theorem tr_symm (g : S.FPath x y) (ha : a.Lisse) : g.symm.tr ha = (g.tr ha).symm := rfl
@[simp] theorem refl_trans (g : S.FPath x y) : (FPath.refl x).trans g = g := by apply FPath.ext; simp
@[simp] theorem trans_refl (g : S.FPath x y) : g.trans (.refl y) = g := by apply FPath.ext; simp
@[simp] theorem symm_trans (g : S.FPath x y) : g.symm.trans g = .refl y := by apply FPath.ext; simp
@[simp] theorem trans_symm (g : S.FPath x y) : g.trans g.symm = .refl x := by apply FPath.ext; simp
@[simp] theorem symm_symm (g : S.FPath x y) : g.symm.symm = g := rfl
theorem symm_trans_rev (g : S.FPath x y) (h : S.FPath y z) :
    (g.trans h).symm = h.symm.trans g.symm := rfl
theorem trans_assoc (g : S.FPath x y) (h : S.FPath y z) (k : S.FPath z w) :
    (g.trans h).trans k = g.trans (h.trans k) := rfl
instance : Group (S.FPath x x) where
  mul g h := h.trans g
  one := .refl x
  inv g := g.symm
  mul_assoc _ _ _ := rfl
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := trans_symm
theorem mul_def (g h : S.FPath x x) : g * h = h.trans g := rfl
theorem inv_def (g : S.FPath x x) : g⁻¹ = g.symm := rfl
theorem one_def : (1 : S.FPath x x) = .refl x := rfl
protected def cast (h : x = y) : S.FPath x y := h ▸ .refl _
theorem tr_cast (ha : a.Lisse) (h : x = y) :
    (FPath.cast h).tr ha = Equiv.cast (congrArg A h) := by
  subst y; exact tr_refl x ha
end Site.FPath
namespace Site
def Clopen (S : Site) (P : S.pt → Prop) : Prop :=
  ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → (P p ↔ P q)
def Preconnected (S : Site) : Prop :=
  ∀ ⦃P⦄, S.Clopen P → ∀ p q, (P p ↔ P q)
end Site
end OAI361461
end
end
end
section
section
namespace OAI361461
open CategoryTheory
namespace Site
theorem refine_square (S : Site) {U V W : S.Obj} (f : V ⟶ U) (g : W ⟶ U)
    {p : S.pt} (x : S.ptOver V p) (y : S.ptOver W p) (h : S.map f p x = S.map g p y) :
    ∃ (Z : S.Obj) (z : S.ptOver Z p) (i : Z ⟶ V) (j : Z ⟶ W),
      S.map i p z = x ∧ S.map j p z = y ∧ (i ≫ f) = (j ≫ g) := by
  obtain ⟨Z, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  obtain ⟨Z', z', k, rfl, e⟩ := S.refine_eq ((i ≫ f)) ((j ≫ g)) z (by simpa using h)
  exact ⟨Z', z', (k ≫ i), (k ≫ j), S.map_comp .., S.map_comp .., by simpa using e⟩
end Site
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}
namespace Sheets
lemma Good.congr {s t : S.Fam A U} (hs : a.Good s)
    (h : ∀ p x, s p x = t p x) : a.Good t :=
  (show s = t from funext fun p => funext (h p)) ▸ hs
lemma Good.res {s : S.Fam A U} (hs : a.Good s) (f : V ⟶ U) :
    a.Good (fun p y => s p (S.map f p y)) :=
  a.res f hs
lemma exists_good_over (a : Sheets A) {p : S.pt} (x : S.ptOver U p) (v : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : S.Fam A V, a.Good s ∧ s p y = v := by
  obtain ⟨W, z, t, ht, rfl⟩ := a.exists_good v
  obtain ⟨V, y, i, j, rfl, rfl⟩ := S.refine_pair x z
  exact ⟨V, y, i, rfl, _, ht.res j, rfl⟩
lemma Map.id (a : Sheets A) : a.Map a (fun _ x => x) :=
  fun _ _ h => h
lemma Map.comp {f : ∀ p, A p → B p} {g : ∀ p, B p → C p}
    (hg : b.Map c g) (hf : a.Map b f) : a.Map c (fun p x => g p (f p x)) :=
  fun _ _ h => hg (hf h)
lemma Map.global {f : ∀ p, A p → B p} (hf : a.Map b f) {s : ∀ p, A p} (hs : a.Global s) :
    b.Global (fun p => f p (s p)) :=
  fun U => hf (hs U)
lemma Map.reflect {f : ∀ p, A p → B p} (hf : a.Map b f)
    (hinj : ∀ p, Function.Injective (f p)) {s : S.Fam A U}
    (h : b.Good (fun p x => f p (s p x))) : a.Good s := by
  apply a.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := a.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, e'⟩ := b.local_eq (hf ht) (h.res i) y (congrArg (f p) e)
  refine ⟨W, z, (j ≫ i), S.map_comp .., (ht.res j).congr fun q z' => hinj q ?_⟩
  simpa using e' q z'
lemma ext {a a' : Sheets A} (h : ∀ U (s : S.Fam A U), a.Good s ↔ a'.Good s) :
    a = a' := by
  have e : @a.Good = @a'.Good := funext fun U => funext fun s => propext (h U s)
  cases a
  cases a'
  cases e
  rfl
lemma eq_of_le {a a' : Sheets A} (h : a.Map a' (fun _ x => x)) : a = a' :=
  ext fun _ _ => ⟨fun hs => h hs, fun hs => h.reflect (fun _ => Function.injective_id) hs⟩
def id (a : Sheets A) : a.Hom a := ⟨_, Map.id _⟩
def Hom.comp (g : b.Hom c) (f : a.Hom b) : a.Hom c :=
  ⟨_, g.map.comp f.map⟩
@[simp] lemma id_app (a : Sheets A) (p : S.pt) (x : A p) : a.id p x = x := rfl
@[simp] lemma Hom.comp_app (g : b.Hom c) (f : a.Hom b) (p : S.pt) (x : A p) :
    g.comp f p x = g p (f p x) := rfl
structure Basis (A : S.pt → Type*) where
  Basic {U : S.Obj} (s : S.Fam A U) : Prop
  res {U V : S.Obj} (f : V ⟶ U) {s : S.Fam A U} (hs : Basic s) :
    Basic (fun p y => s p (S.map f p y))
  exists_basic {p : S.pt} (a : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U), Basic s ∧ s p x = a
  local_eq {U : S.Obj} {s t : S.Fam A U} (hs : Basic s) (ht : Basic t)
    {p : S.pt} (x : S.ptOver U p) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      ∀ q z, s q (S.map f q z) = t q (S.map f q z)
namespace Basis
variable (e : Basis A)
def Local (s : S.Fam A U) : Prop :=
  ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U), S.map f p y = x ∧
      e.Basic (fun q z => s q (S.map f q z))
lemma local_of_basic {s : S.Fam A U} (h : e.Basic s) : e.Local s :=
  fun p x => ⟨U, x, 𝟙 U, S.map_id p x, e.res _ h⟩
lemma local_res {s : S.Fam A U} (h : e.Local s) (f : V ⟶ U) :
    e.Local (fun p y => s p (S.map f p y)) := by
  intro p x
  obtain ⟨W, y, g, he, hb⟩ := h p (S.map f p x)
  obtain ⟨Z, z, i, j, hx, _, sq⟩ := S.refine_square f g x y he.symm
  refine ⟨Z, z, i, hx, ?_⟩
  simpa only [← S.map_comp, sq] using e.res j hb
def generate : Sheets A where
  Good := e.Local
  res f _ h := e.local_res h f
  locality h p x := by
    obtain ⟨V, y, i, rfl, h'⟩ := h p x
    obtain ⟨W, z, j, rfl, hb⟩ := h' p y
    exact ⟨W, z, (j ≫ i), S.map_comp .., by simpa using hb⟩
  exists_good v := by
    obtain ⟨U, x, s, hs, h⟩ := e.exists_basic v
    exact ⟨U, x, s, e.local_of_basic hs, h⟩
  local_eq hs ht _ x h := by
    obtain ⟨V, y, i, rfl, hsb⟩ := hs _ x
    obtain ⟨W, z, j, rfl, htb⟩ := e.local_res ht i _ y
    obtain ⟨Z, z', k, rfl, he⟩ := e.local_eq (e.res j hsb) htb z h
    exact ⟨Z, z', (k ≫ j ≫ i), by simp, by simpa using he⟩
lemma good {s : S.Fam A U} (h : e.Basic s) : e.generate.Good s :=
  e.local_of_basic h
lemma map {f : ∀ p, A p → B p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄, e.Basic s → b.Good (fun p x => f p (s p x))) :
    e.generate.Map b f := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, i, h', hb⟩ := hs p x
  exact ⟨V, y, i, h', h hb⟩
lemma map₂ (e' : Basis B) {f : ∀ p, A p → B p → C p}
    (h : ∀ ⦃U⦄ ⦃s : S.Fam A U⦄ ⦃t : S.Fam B U⦄, e.Basic s → e'.Basic t →
      c.Good (fun p x => f p (s p x) (t p x))) :
    e.generate.Map₂ e'.generate c f := by
  intro U s t hs ht
  apply c.locality
  intro p x
  obtain ⟨V, y, i, rfl, hs'⟩ := hs p x
  obtain ⟨W, z, j, rfl, ht'⟩ := (ht.res i) p y
  exact ⟨W, z, (j ≫ i), S.map_comp .., by simpa using h (e.res j hs') ht'⟩
end Basis
end Sheets
namespace Site
def chartBasis (S : Site) (U : S.Obj) : Sheets.Basis (S.ptOver U) where
  Basic {V} s := ∃ f : V ⟶ U, S.map f = s
  res g _ hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨(g ≫ f), funext fun _ => funext fun _ => S.map_comp ..⟩
  exists_basic x := ⟨U, x, S.map (𝟙 U), ⟨𝟙 U, rfl⟩, S.map_id ..⟩
  local_eq hs ht _ x h := by
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨W, y, i, e, hi⟩ := S.refine_eq f g x h
    exact ⟨W, y, i, e, fun q z => by rw [← S.map_comp, ← S.map_comp, hi]⟩
def chart (S : Site) (U : S.Obj) : Sheets (S.ptOver U) :=
  (S.chartBasis U).generate
lemma chart_good (S : Site) {U V : S.Obj} (f : V ⟶ U) : (S.chart U).Good (S.map f) :=
  (S.chartBasis U).good ⟨f, rfl⟩
lemma chart_good_id (S : Site) (U : S.Obj) :
    (S.chart U).Good (U := U) (fun _ x => x) :=
  (S.chart_good (𝟙 U)).congr fun _ _ => S.map_id ..
end Site
namespace Sheets
lemma Good.map {s : S.Fam A U} (hs : a.Good s) : (S.chart U).Map a s :=
  (S.chartBasis U).map (by rintro V _ ⟨f, rfl⟩; exact hs.res f)
lemma Map.good {s : S.Fam A U} (hs : (S.chart U).Map a s) : a.Good s :=
  hs (S.chart_good_id U)
abbrev Sec (a : Sheets A) (U : S.Obj) := (S.chart U).Hom a
def mkSec (a : Sheets A) (s : S.Fam A U) (hs : a.Good s) : a.Sec U :=
  ⟨s, hs.map⟩
@[simp] lemma mkSec_app (s : S.Fam A U) (hs : a.Good s) :
    (a.mkSec s hs).app = s := rfl
lemma Hom.good (s : a.Sec U) : a.Good s :=
  s.map.good
def Hom.res (s : a.Sec U) (i : V ⟶ U) : a.Sec V :=
  a.mkSec _ (s.good.res i)
@[simp] lemma Hom.res_app (s : a.Sec U) (i : V ⟶ U) (p : S.pt) (x : S.ptOver V p) :
    s.res i p x = s p (S.map i p x) := rfl
def constBasis (S : Site) (X : Type*) : Basis (fun _ : S.pt => X) where
  Basic s := ∃ x : X, s = fun _ _ => x
  res _ _ hs := by obtain ⟨x, rfl⟩ := hs; exact ⟨x, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨U, y.some, fun _ _ => x, ⟨x, rfl⟩, rfl⟩
  local_eq hs ht _ x h := by
    obtain ⟨_, rfl⟩ := hs
    obtain ⟨_, rfl⟩ := ht
    exact ⟨_, x, 𝟙 _, S.map_id .., fun _ _ => h⟩
def const (S : Site) (X : Type*) : Sheets (fun _ : S.pt => X) :=
  (constBasis S X).generate
lemma global_const {X : Type*} (S : Site) (x : X) :
    (const S X).Global (fun _ => x) :=
  fun _ => (constBasis S X).good ⟨x, rfl⟩
lemma map_from_const {X : Type*} {f : ∀ p, X → A p}
    (h : ∀ x, a.Global (fun p => f p x)) : (const S X).Map a f :=
  (constBasis S X).map (by rintro U _ ⟨x, rfl⟩; exact h x U)
lemma map_const (S : Site) {X Y : Type*} (f : X → Y) :
    (const S X).Map (const S Y) (fun _ => f) :=
  map_from_const fun _ => global_const S _
lemma map₂_const (S : Site) {X Y Z : Type*} (f : X → Y → Z) :
    (const S X).Map₂ (const S Y) (const S Z) (fun _ => f) :=
  (constBasis S X).map₂ (constBasis S Y) (by
    rintro U _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact global_const S _ U)
abbrev Sections (a : Sheets A) := (const S Unit).Hom a
def mkGlobal (a : Sheets A) (s : ∀ p, A p) (hs : a.Global s) : a.Sections :=
  ⟨fun p _ => s p, map_from_const fun _ => hs⟩
@[simp] lemma mkGlobal_app (s : ∀ p, A p) (hs : a.Global s) (p : S.pt) :
    a.mkGlobal s hs p () = s p := rfl
lemma Hom.isGlobal (s : a.Sections) : a.Global (fun p => s p ()) :=
  s.map.global (global_const S ())
end Sheets
def Sh.const (S : Site) (X : Type*) : Sh S := ⟨_, Sheets.const S X⟩
def Site.yon (S : Site) (U : S.Obj) : Sh S := ⟨_, S.chart U⟩
def Site.yonMap (S : Site) {U V : S.Obj} (i : U ⟶ V) : (S.yon U).Hom (S.yon V) :=
  ⟨_, (S.chart_good i).map⟩
namespace Sheets
instance const_additive (S : Site) (X : Type*) [AddCommGroup X] :
    (const S X).Additive where
  zero := global_const S 0
  add := map₂_const S _
  neg := map_const S _
section
variable [∀ p, AddCommGroup (A p)]
lemma global_zero (a : Sheets A) [ha : a.Additive] : a.Global 0 := ha.zero
lemma good_zero (a : Sheets A) [a.Additive] (U : S.Obj) : a.Good (U := U) 0 :=
  a.global_zero U
variable [ha : a.Additive] {s t : S.Fam A U}
lemma Good.add (hs : a.Good s) (ht : a.Good t) : a.Good (s + t) := ha.add hs ht
lemma Good.neg (hs : a.Good s) : a.Good (-s) := ha.neg hs
lemma Good.sub (hs : a.Good s) (ht : a.Good t) : a.Good (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
lemma Good.nsmul (hs : a.Good s) (n : ℕ) : a.Good (n • s) := by
  induction n with
  | zero => rw [zero_nsmul]; exact a.good_zero U
  | succ n ih => rw [succ_nsmul]; exact ih.add hs
lemma Good.zsmul (hs : a.Good s) (z : ℤ) : a.Good (z • s) := by
  cases z with
  | ofNat n => simpa using hs.nsmul n
  | negSucc n => simpa using (hs.nsmul (n+1)).neg
end
namespace Hom
lemma app_injective : Function.Injective (fun f : a.Hom b => f.app) := by
  intro f g h
  exact Hom.ext h
variable [∀ p, AddCommGroup (B p)] [b.Additive]
instance : Zero (a.Hom b) :=
  ⟨⟨0, fun _ _ _ => b.good_zero _⟩⟩
instance : Add (a.Hom b) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩
instance : Neg (a.Hom b) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩
instance : Sub (a.Hom b) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩
instance : SMul ℕ (a.Hom b) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩
instance : SMul ℤ (a.Hom b) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩
instance : AddCommGroup (a.Hom b) :=
  Function.Injective.addCommGroup app app_injective rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app : (0 : a.Hom b).app = 0 := rfl
@[simp] lemma add_app (f g : a.Hom b) : (f + g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : a.Hom b) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : a.Hom b) : (f - g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : a.Hom b) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : a.Hom b) : (z • f).app = z • f.app := rfl
end Hom
def evalAdd (a : Sheets A) [∀ p, AddCommGroup (B p)] (b : Sheets B) [b.Additive]
    (p : S.pt) (x : A p) : a.Hom b →+ B p where
  toFun f := f p x
  map_zero' := rfl
  map_add' _ _ := rfl
end Sheets
namespace AbSh
abbrev Sec (A : AbSh S) (U : S.Obj) := A.sheets.Sec U
abbrev Sections (A : AbSh S) := A.sheets.Sections
def const (S : Site) (X : Type*) [AddCommGroup X] : AbSh S where
  stalk _ := AddCommGrpCat.of X
  sheets := Sheets.const S X
  additive := Sheets.const_additive S X
end AbSh
end OAI361461
end
end
section
section
namespace OAI361461
open CategoryTheory
namespace Geom
variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}
lemma lift_pair {W : T.Obj}
    (u : (f.overS U).Sec D) (v : (f.overS V).Sec D)
    {p : S.pt} (x : S.ptOver D p)
    (i : W ⟶ U) (j : W ⟶ V) (z : T.ptOver W (f p))
    (hu : u p x = T.map i _ z)
    (hv : v p x = T.map j _ z) :
    ∃ (E : S.Obj) (y : S.ptOver E p) (k : E ⟶ D) (w : (f.overS W).Sec E),
      S.map k p y = x ∧ w p y = z ∧
      (∀ q t, u q (S.map k q t) = T.map i _ (w q t)) ∧
      (∀ q t, v q (S.map k q t) = T.map j _ (w q t)) := by
  obtain ⟨D', x', k, rfl, w, hw, rfl⟩ := (f.overS W).exists_good_over x z
  obtain ⟨E, y, l, rfl, hu'⟩ := (f.overS U).local_eq (u.good.res k) (f.map i hw) x' hu
  obtain ⟨E', y', m, rfl, hv'⟩ := (f.overS V).local_eq ((v.good.res k).res l)
    ((f.map j hw).res l) y hv
  refine ⟨E', y', (m ≫ l ≫ k), (f.overS W).mkSec _ ((hw.res l).res m), by simp, rfl, ?_, ?_⟩
  · intro q t
    simpa using hu' q (S.map m q t)
  · simpa using hv'
def pullBasis (a : Sheets A) : Sheets.Basis (fun p => A (f p)) where
  Basic {D} s :=
    ∃ (U : T.Obj) (u : (f.overS U).Sec D) (t : a.Sec U),
      (fun p x => t (f p) (u p x)) = s
  res i _ hs := by
    obtain ⟨U, u, t, rfl⟩ := hs
    exact ⟨U, u.res i, t, rfl⟩
  exists_basic {p} x := by
    obtain ⟨U, y, t, ht, rfl⟩ := a.exists_good x
    obtain ⟨D, d, u, hu, rfl⟩ := (f.overS U).exists_good y
    exact ⟨D, d, _, ⟨U, Sheets.mkSec _ u hu, Sheets.mkSec _ t ht, rfl⟩, rfl⟩
  local_eq h₁ h₂ p x h := by
    obtain ⟨U, u, s, rfl⟩ := h₁
    obtain ⟨V, v, t, rfl⟩ := h₂
    obtain ⟨W, z, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
    obtain ⟨Z, z', k, rfl, he⟩ := a.local_eq (s.good.res i) (t.good.res j) z (by
      rw [hu, hv]; exact h)
    obtain ⟨E, y, l, w, hy, _, hu', hv'⟩ := f.lift_pair u v x ((k ≫ i)) ((k ≫ j)) z'
      (by simpa using hu.symm) (by simpa using hv.symm)
    refine ⟨E, y, l, hy, fun q t' => ?_⟩
    dsimp only
    rw [hu', hv']
    simpa using he _ (w q t')
def pullSheets (a : Sheets A) : Sheets (fun p => A (f p)) :=
  (f.pullBasis a).generate
lemma pull_good {u : S.Fam (fun p => T.ptOver U (f p)) D} (hu : (f.overS U).Good u)
    {s : T.Fam A U} (hs : a.Good s) : (f.pullSheets a).Good (fun p x => s (f p) (u p x)) :=
  (f.pullBasis a).good ⟨U, Sheets.mkSec _ _ hu, a.mkSec _ hs, rfl⟩
lemma from_pull {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U), (f.overS U).Map z (fun p x => m p (s (f p) x))) :
    (f.pullSheets a).Map z m :=
  (f.pullBasis a).map (by rintro D s ⟨U, u, t, rfl⟩; exact h t u.good)
lemma pull_map {m : ∀ q, A q → B q} (h : a.Map b m) :
    (f.pullSheets a).Map (f.pullSheets b) (fun p => m (f p)) :=
  f.from_pull fun _ s _ _ hu => f.pull_good hu (h s.good)
lemma pull_global {s : ∀ q, A q} (h : a.Global s) :
    (f.pullSheets a).Global (fun p => s (f p)) := by
  intro D
  apply Sheets.locality
  intro p x
  obtain ⟨U, y⟩ := T.inhabited (f p)
  obtain ⟨E, y, i, hi, u, hu, _⟩ := (f.overS U).exists_good_over x y.some
  exact ⟨E, y, i, hi, f.pull_good hu (h U)⟩
lemma from_pull₂ {Z : S.pt → Type*} {z : Sheets Z} {m : ∀ p, A (f p) → B (f p) → Z p}
    (h : ∀ ⦃U⦄ (s : a.Sec U) (t : b.Sec U),
      (f.overS U).Map z (fun p x => m p (s (f p) x) (t (f p) x))) :
    (f.pullSheets a).Map₂ (f.pullSheets b) z m := by
  apply (f.pullBasis a).map₂ (f.pullBasis b)
  rintro D _ _ ⟨U, u, s, rfl⟩ ⟨V, v, t, rfl⟩
  apply Sheets.locality
  intro p x
  obtain ⟨W, y, i, j, hu, hv⟩ := T.refine_pair (u p x) (v p x)
  obtain ⟨E, y', k, w, e, _, hu', hv'⟩ := f.lift_pair u v x i j y hu.symm hv.symm
  refine ⟨E, y', k, e, (h (s.res i) (t.res j) w.good).congr fun q y => ?_⟩
  simp [hu', hv']
lemma pull_map₂ {m : ∀ q, A q → B q → C q} (h : a.Map₂ b c m) :
    (f.pullSheets a).Map₂ (f.pullSheets b) (f.pullSheets c) (fun p => m (f p)) :=
  f.from_pull₂ fun _ s t _ _ hu => f.pull_good hu (h s.good t.good)
lemma pull_chart (U : T.Obj) : f.pullSheets (T.chart U) = f.overS U :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hu => f.pull_good hu (T.chart_good_id U)
lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)
instance pull_additive [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    (f.pullSheets a).Additive where
  zero := f.pull_global ha.zero
  add := f.pull_map₂ ha.add
  neg := f.pull_map ha.neg
def pullHom (s : a.Hom b) : (f.pullSheets a).Hom (f.pullSheets b) :=
  ⟨_, f.pull_map s.map⟩
def pullSec (s : a.Sec U) : (f.overS U).Hom (f.pullSheets a) :=
  ⟨fun p => s (f p), fun _ _ hu => f.pull_good hu s.good⟩
def pullSections (s : a.Sections) : (f.pullSheets a).Sections :=
  Sheets.mkGlobal _ _ (f.pull_global s.isGlobal)
@[simp] lemma pullHom_app (s : a.Hom b) (p : S.pt) : f.pullHom s p = s (f p) := rfl
@[simp] lemma pullSec_app (s : a.Sec U) (p : S.pt) : f.pullSec s p = s (f p) := rfl
@[simp] lemma pullSections_app (s : a.Sections) (p : S.pt) :
    f.pullSections s p () = s (f p) () := rfl
def pullSh (F : Sh T) : Sh S := ⟨_, f.pullSheets F.sheets⟩
def pullAb (F : AbSh T) : AbSh S where
  stalk p := F.stalk (f p)
  sheets := f.pullSheets F.sheets
  additive := f.pull_additive F.sheets
def comp (g : Geom R S) : Geom R T where
  pt p := f (g p)
  overS U := g.pullSheets (f.overS U)
  map i := g.pull_map (f.map i)
def id (S : Site) : Geom S S where
  pt p := p
  overS := S.chart
  map i := (S.chart_good i).map
theorem ext {f g : Geom S T} (h : ∀ p, f p = g p)
    (h' : ∀ U, (f.overS U).Map (g.overS U) (fun p x => h p ▸ x)) :
    f = g := by
  rcases f with ⟨pf, of_, mf⟩
  rcases g with ⟨pg, og, mg⟩
  obtain rfl : pf = pg := funext h
  obtain rfl : of_ = og := funext fun U => Sheets.eq_of_le (h' U)
  rfl
lemma pull_comp (g : Geom R S) (a : Sheets A) :
    (f.comp g).pullSheets a = g.pullSheets (f.pullSheets a) :=
  Sheets.eq_of_le <| (f.comp g).from_pull fun _ s => g.pull_map (f.pullSec s).map
lemma pull_id (a : Sheets A) : (id T).pullSheets a = a :=
  Sheets.eq_of_le <| (id T).from_pull fun _ s => s.map
lemma comp_assoc {Q : Site} (g : Geom R S) (h : Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _
@[simp] lemma comp_id : f.comp (id S) = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change ((id S).pullSheets _).Map _ (fun _ x => x)
  rw [pull_id]
  exact Sheets.Map.id _
@[simp] lemma id_comp : (id T).comp f = f := by
  refine ext (fun _ => rfl) fun U => ?_
  change (f.pullSheets (T.chart U)).Map _ (fun _ x => x)
  rw [pull_chart]
  exact Sheets.Map.id _
lemma comp_pt (g : Geom R S) (p : R.pt) : (f.comp g) p = f (g p) := rfl
lemma id_pt (p : T.pt) : id T p = p := rfl
end Geom
lemma Sheets.Map.pull_trans
    {R : Site} {S : Site} {T : Site}
    {g : Geom S T} {f : Geom R S}
    {A : T.pt → Type*} {a : Sheets A} {B : S.pt → Type*} {b : Sheets B}
    {C : R.pt → Type*} {c : Sheets C}
    {u : ∀ p, A (g p) → B p} {v : ∀ p, B (f p) → C p}
    (hu : (g.pullSheets a).Map b u) (hv : (f.pullSheets b).Map c v) :
    ((g.comp f).pullSheets a).Map c (fun p x => v p (u _ x)) := by
  rw [Geom.pull_comp]
  exact hv.comp (f.pull_map hu)
end OAI361461
end
end
section
section
namespace OAI361461
open CategoryTheory
namespace Site
theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨(f ≫ k), by simpa⟩
variable {S : Site} {p : S.pt} {U V : S.Obj}
abbrev Near (x : S.ptOver U p) (P : ∀ q, S.ptOver U q → Prop) :=
  ∃ (W : S.Obj) (y : S.ptOver W p) (f : W ⟶ U), S.map f p y = x ∧
    ∀ q z, P q (S.map f q z)
namespace Near
variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}
theorem of_forall (h : ∀ q z, P q z) : Near x P :=
  ⟨U, x, 𝟙 _, by simp, fun _ _ => h ..⟩
theorem self (hp : Near x P) : P p x := by
  obtain ⟨_, y, _, rfl, h⟩ := hp
  exact h p y
theorem mono (hp : Near x P) (h : ∀ q z, P q z → Q q z) : Near x Q := by
  obtain ⟨_, _, _, e, hp⟩ := hp
  exact ⟨_, _, _, e, fun q z => h _ _ (hp q z)⟩
theorem of_map (f : V ⟶ U) (y : S.ptOver V p)
    (hp : Near y fun q w => P q (S.map f q w)) : Near (S.map f p y) P := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact ⟨W, z, (g ≫ f), by simp, by simpa⟩
theorem map (f : V ⟶ U) (y : S.ptOver V p) (hp : Near (S.map f p y) P) :
    Near y (fun q w => P q (S.map f q w)) := by
  obtain ⟨W, z, g, e, h⟩ := hp
  obtain ⟨Z, t, i, j, -, ey, he⟩ := S.refine_square _ _ _ _ e
  exact ⟨Z, t, j, ey, fun q w => by dsimp; rw [← map_comp, ← he, map_comp]; exact h ..⟩
theorem and (hp : Near x P) (hq : Near x Q) : Near x (fun q z => P q z ∧ Q q z) := by
  obtain ⟨W, z, g, rfl, h⟩ := hp
  exact of_map g z ((hq.map g z).mono fun q w hw => ⟨h q w, hw⟩)
theorem all {ι : Type*} [Finite ι] {P : ι → ∀ q, S.ptOver U q → Prop}
    (hp : ∀ i, Near x (P i)) : Near x (fun q z => ∀ i, P i q z) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, Near x (fun q z => ∀ i ∈ s, P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih
end Near
end Site
namespace Sheets
variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}
theorem Good.near_eq {p : S.pt} {x : S.ptOver U p} {s t : S.Fam A U}
    (hs : a.Good s) (ht : a.Good t) (e : s p x = t p x) :
    Site.Near x (fun q z => s q z = t q z) :=
  a.local_eq hs ht x e
def prod (a : Sheets A) (b : Sheets B) : Sheets (fun p => A p × B p) where
  Good s := a.Good (fun p x => (s p x).1) ∧ b.Good (fun p x => (s p x).2)
  res f _ h := ⟨h.1.res f, h.2.res f⟩
  locality h := by
    choose V y f e g using h
    exact ⟨a.locality (fun p x => ⟨_, _, _, e p x, (g p x).1⟩),
      b.locality (fun p x => ⟨_, _, _, e p x, (g p x).2⟩)⟩
  exists_good := by
    rintro p ⟨u, v⟩
    obtain ⟨U, x, s, hs, rfl⟩ := a.exists_good u
    obtain ⟨V, y, f, rfl, t, ht, rfl⟩ := b.exists_good_over x v
    exact ⟨V, y, fun q z => (s q (S.map f q z), t q z), ⟨hs.res f, ht⟩, rfl⟩
  local_eq hs ht _ x e :=
    Site.Near.mono ((hs.1.near_eq ht.1 (congrArg Prod.fst e)).and
      (hs.2.near_eq ht.2 (congrArg Prod.snd e))) fun _ _ h => Prod.ext h.1 h.2
theorem Good.pair {s : S.Fam A U} {t : S.Fam B U} (hs : a.Good s) (ht : b.Good t) :
    (a.prod b).Good (fun p x => (s p x, t p x)) := ⟨hs, ht⟩
theorem map_fst (a : Sheets A) (b : Sheets B) : (a.prod b).Map a (fun _ => Prod.fst) :=
  fun _ _ h => h.1
theorem map_snd (a : Sheets A) (b : Sheets B) : (a.prod b).Map b (fun _ => Prod.snd) :=
  fun _ _ h => h.2
theorem Map.pair {f : ∀ p, C p → A p} {g : ∀ p, C p → B p}
    (hf : c.Map a f) (hg : c.Map b g) :
    c.Map (a.prod b) (fun p x => (f p x, g p x)) :=
  fun _ _ h => ⟨hf h, hg h⟩
theorem Map₂.uncurry {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f) :
    (a.prod b).Map c (fun p x => f p x.1 x.2) := fun _ _ h => hf h.1 h.2
theorem Map.curry {f : ∀ p, A p × B p → C p} (hf : (a.prod b).Map c f) :
    a.Map₂ b c (fun p x y => f p (x, y)) := fun _ _ _ hs ht => hf (hs.pair ht)
instance [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}
def pi (d : ∀ i, Sheets (D i)) : Sheets (fun p => ∀ i, D i p) where
  Good s := ∀ i, (d i).Good (fun p x => s p x i)
  res f _ h i := (h i).res f
  locality h i := (d i).locality fun p x => by
    obtain ⟨_, _, _, e, g⟩ := h p x
    exact ⟨_, _, _, e, g i⟩
  exists_good {p} v := by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V, y, f, h⟩ := S.refine_family x
    exact ⟨V, y, fun q z i => s i q (S.map (f i) q z), fun i => (hs i).res _,
      funext fun i => by simp only [h, e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h
theorem map_eval (d : ∀ i, Sheets (D i)) (i) :
    (pi d).Map (d i) (fun _ x => x i) := fun _ _ h => h i
theorem Map.pi {d : ∀ i, Sheets (D i)} {f : ∀ i p, A p → D i p} (hf : ∀ i, a.Map (d i) (f i)) :
    a.Map (pi d) (fun p v i => f i p v) := fun _ _ h i => hf i h
instance {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg
theorem _root_.OAI361461.Geom.pull_prod {R : Site} (f : Geom R S)
    (a : Sheets A) (b : Sheets B) :
    f.pullSheets (a.prod b) = (f.pullSheets a).prod (f.pullSheets b) :=
  eq_of_le ((f.pull_map (map_fst a b)).pair (f.pull_map (map_snd a b)))
theorem _root_.OAI361461.Geom.pull_pi {R : Site} (f : Geom R S)
    (d : ∀ i, Sheets (D i)) :
    f.pullSheets (pi d) = pi (fun i => f.pullSheets (d i)) :=
  eq_of_le (Map.pi fun i => f.pull_map (map_eval d i))
end Sheets
end OAI361461
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory
variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}
namespace Sheets
theorem isLocal_const (S : Site) (I : Type*) : (const S I).IsLocal := by
  intro p
  obtain ⟨U, x⟩ := S.inhabited p
  exact ⟨U, x.some, fun _ _ => .refl I, fun i => global_const S i U⟩
theorem lisse_const (S : Site) (I : Type*) [Finite I] : (const S I).Lisse :=
  ⟨isLocal_const _ _, fun _ => inferInstance⟩
def Frame.prod (e : a.Frame U I) (f : b.Frame U J) : (a.prod b).Frame U (I × J) where
  equiv p x := (e p x).prodCongr (f p x)
  good ij := ⟨e.good ij.1, f.good ij.2⟩
theorem IsLocal.prod (ha : a.IsLocal) (hb : b.IsLocal) : (a.prod b).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame p
    obtain ⟨V, y, g, f, -⟩ := hb.refine_frame x
    exact ⟨V, y, _, ⟨(e.res g).prod f⟩⟩
theorem Lisse.prod (ha : a.Lisse) (hb : b.Lisse) : (a.prod b).Lisse where
  isLocal := ha.isLocal.prod hb.isLocal
  finite p := have := ha.finite p; have := hb.finite p; inferInstance
def Frame.pi {M : ι → Type*} (e : ∀ i, (d i).Frame U (M i)) :
    (pi d).Frame U (∀ i, M i) where
  equiv p x := Equiv.piCongrRight fun i => e i p x
  good m i := (e i).good (m i)
theorem family_frame (hd : ∀ i, (d i).IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : ∀ i, (d i).Frame U (D i p)),
      ∀ i, e i p x = .refl _ := by
  choose V y e he using fun i => (hd i).frame p
  obtain ⟨U, x, f, h⟩ := S.refine_family y
  exact ⟨U, x, fun i => (e i).res (f i), fun i => by simp [Frame.res, h, he]⟩
theorem IsLocal.pi (hd : ∀ i, (d i).IsLocal) : (pi d).IsLocal :=
  of_frames fun p => let ⟨_, x, e, _⟩ := family_frame hd p; ⟨_, x, _, ⟨.pi e⟩⟩
theorem Lisse.pi (hd : ∀ i, (d i).Lisse) : (pi d).Lisse where
  isLocal := IsLocal.pi fun i => (hd i).isLocal
  finite p := have := fun i => (hd i).finite p; inferInstance
def Frame.pull (e : a.Frame U I) (f : Geom R S) {V : R.Obj} (u : (f.overS U).Sec V) :
    (f.pullSheets a).Frame V I where
  equiv p x := e (f p) (u p x)
  good i := f.pull_good u.good (e.good i)
theorem IsLocal.pull (ha : a.IsLocal) (f : Geom R S) : (f.pullSheets a).IsLocal :=
  of_frames fun p => by
    obtain ⟨U, x, e, -⟩ := ha.frame (f p)
    obtain ⟨V, y, u, hu, -⟩ := (f.overS U).exists_good x
    exact ⟨V, y, _, ⟨e.pull f (mkSec _ u hu)⟩⟩
theorem Lisse.pull (ha : a.Lisse) (f : Geom R S) : (f.pullSheets a).Lisse :=
  ⟨ha.isLocal.pull f, fun p => ha.finite (f p)⟩
end Sheets
namespace Site.FPath
variable {p q : S.pt}
open Sheets
theorem tr_prod (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) :
    g.tr (ha.prod hb) = (g.tr ha).prodCongr (g.tr hb) := by
  ext v : 1
  exact Prod.ext (g.tr_map (ha.prod hb) ha (map_fst a b) v).symm
    (g.tr_map (ha.prod hb) hb (map_snd a b) v).symm
theorem tr_pi (g : S.FPath p q) (hd : ∀ i, (d i).Lisse) :
    g.tr (Lisse.pi hd) = Equiv.piCongrRight (fun i => g.tr (hd i)) := by
  ext v i
  exact (g.tr_map (Lisse.pi hd) (hd i) (map_eval d i) v).symm
theorem tr_map₂ (g : S.FPath p q) (ha : a.Lisse) (hb : b.Lisse) (hc : c.Lisse)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (v : A p) (w : B p) :
    g.tr hc (f p v w) = f q (g.tr ha v) (g.tr hb w) := by
  simpa [tr_prod _ ha hb] using g.tr_map (ha.prod hb) hc hf.uncurry (v, w)
variable [∀ p, AddCommGroup (A p)] [hadd : a.Additive] in
def trAdd (g : S.FPath p q) (ha : a.Lisse) : A p ≃+ A q :=
  ⟨g.tr ha, g.tr_map₂ ha ha ha hadd.add⟩
@[simp] theorem trAdd_toEquiv [∀ p, AddCommGroup (A p)] [a.Additive]
    (g : S.FPath p q) (ha : a.Lisse) : (g.trAdd ha).toEquiv = g.tr ha := rfl
theorem tr_congr (g : S.FPath p q) {a' : Sheets A} (e : a = a') (ha : a.Lisse) (ha' : a'.Lisse) :
    g.tr ha = g.tr ha' := by subst a'; rfl
theorem tr_global (g : S.FPath p q) (ha : a.Lisse)
    {s : ∀ r, A r} (hs : a.Global s) : g.tr ha (s p) = s q :=
  g.tr_hom (lisse_const S Unit) ha (mkGlobal a s hs) ()
@[simp]
theorem tr_const (g : S.FPath p q) (I : Type*) [Finite I] :
    g.tr (lisse_const S I) = .refl _ := by
  ext i
  exact g.tr_global _ (global_const S i)
end Site.FPath
namespace Geom
open Site.FPath
variable (f : Geom R S) {p q r : R.pt}
def sendPath (g : R.FPath p q) : S.FPath (f p) (f q) where
  test t := g.tr (t.lisse.pull f)
  natural {_ _} k v := g.tr_hom _ _ (f.pullHom k) v
@[simp]
theorem sendPath_tr (g : R.FPath p q) (ha : a.Lisse) :
    (f.sendPath g).tr ha = g.tr (ha.pull f) := by
  ext v
  apply (ha.model.equiv (f q)).injective
  simp only [Site.FPath.tr, sendPath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact g.tr_map (ha.pull f) (ha.model.test.lisse.pull f) (f.pull_map ha.model.to_map) v
@[simp]
theorem sendPath_refl (p : R.pt) : f.sendPath (.refl p) = .refl _ := by apply Site.FPath.ext; simp
@[simp]
theorem sendPath_symm (g : R.FPath p q) :
    f.sendPath g.symm = (f.sendPath g).symm := by apply Site.FPath.ext; simp
theorem sendPath_trans (g : R.FPath p q) (h : R.FPath q r) :
    f.sendPath (g.trans h) = (f.sendPath g).trans (f.sendPath h) := by apply Site.FPath.ext; simp
theorem sendPath_comp {T : Site} (e : Geom S T) (g : R.FPath p q) :
    (e.comp f).sendPath g = e.sendPath (f.sendPath g) := by
  apply Site.FPath.ext
  intros
  erw [sendPath_tr, sendPath_tr, sendPath_tr]
  exact g.tr_congr (e.pull_comp f _) _ _
theorem sendPath_id (g : R.FPath p q) : (id R).sendPath g = g := by
  apply Site.FPath.ext
  intros
  rw [sendPath_tr]
  exact g.tr_congr (pull_id _) _ _
end Geom
end OAI361461
end
end
end
section
noncomputable section
namespace OAI361461
open CategoryTheory
universe u v
variable {S : Site.{u}} {A : S.pt → Type v}
namespace Site.G
structure Rep (A : S.pt → Type*) (p : S.pt) where
  chart : S.Obj
  family : S.Fam A chart
  pt : S.ptOver chart p
namespace Rep
variable {p : S.pt}
def Common (a b : Rep A p) : Prop :=
  ∃ (U : S.Obj) (x : S.ptOver U p) (i : U ⟶ a.chart) (j : U ⟶ b.chart),
    S.map i p x = a.pt ∧ S.map j p x = b.pt ∧
    ∀ q y, a.family q (S.map i q y) = b.family q (S.map j q y)
instance : Setoid (Rep A p) where
  r := Common
  iseqv := by
    constructor
    · intro a
      exact ⟨a.chart, a.pt, 𝟙 _, 𝟙 _, S.map_id _ _, S.map_id _ _, fun _ _ => rfl⟩
    · rintro a b ⟨U, x, i, j, hi, hj, h⟩
      exact ⟨U, x, j, i, hj, hi, fun q y => (h q y).symm⟩
    · rintro a b c ⟨U, x, i, j, hi, hj, h⟩ ⟨V, y, k, l, hk, hl, h'⟩
      obtain ⟨W, z, f, g, hf, hg⟩ := S.refine_pair x y
      have eq : S.map (f ≫ j) p z = S.map (g ≫ k) p z := by simp [hf, hg, hj, hk]
      obtain ⟨T, t, e, he, heq⟩ := S.refine_eq _ _ _ eq
      refine ⟨T, t, e ≫ f ≫ i, e ≫ g ≫ l, by simp [he, hf, hi], by simp [he, hg, hl], ?_⟩
      intro q w
      simp only [map_comp]
      rw [h, ← h']
      simp only [← map_comp, Category.assoc, heq]
end Rep
end Site.G
namespace Site
def G (A : S.pt → Type v) (p : S.pt) : Type (max u v) :=
  Quotient (α := G.Rep A p) inferInstance
namespace G
variable {p : S.pt} {U V : S.Obj}
variable {B : S.pt → Type*} {C : S.pt → Type*} {D : S.pt → Type*}
def germ (s : S.Fam A U) (x : S.ptOver U p) : G A p :=
  Quotient.mk _ ⟨U, s, x⟩
theorem inductionOn {P : G A p → Prop} (g : G A p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p), P (germ s x)) : P g :=
  Quotient.inductionOn g (fun ⟨_, s, x⟩ => of_germ _ s x)
theorem germ_eq_iff (s : S.Fam A U) (x : S.ptOver U p)
    (t : S.Fam A V) (y : S.ptOver V p) :
    germ s x = germ t y ↔ ∃ (W : S.Obj) (z : S.ptOver W p) (i : W ⟶ U) (j : W ⟶ V),
      S.map i p z = x ∧ S.map j p z = y ∧ ∀ q w, s q (S.map i q w) = t q (S.map j q w) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩
theorem germ_eq (s t : S.Fam A U) (x : S.ptOver U p) :
    germ s x = germ t x ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q w, s q (S.map i q w) = t q (S.map i q w) := by
  rw [germ_eq_iff]
  constructor
  · rintro ⟨W, z, i, j, hi, hj, h⟩
    obtain ⟨V, y, k, hk, e⟩ := S.refine_eq i j z (hi.trans hj.symm)
    refine ⟨V, y, k ≫ i, by rw [map_comp, hk, hi], ?_⟩
    intro q w
    rw [map_comp, h, ← map_comp, ← e, map_comp]
  · rintro ⟨V, y, i, hi, h⟩; exact ⟨V, y, i, i, hi, hi, h⟩
theorem germ_congr {s t : S.Fam A U} {x : S.ptOver U p}
    (h : ∀ q y, s q y = t q y) : germ s x = germ t x :=
  congrArg (germ · x) (funext fun q => funext (h q))
theorem germ_res (s : S.Fam A U) (f : V ⟶ U) (y : S.ptOver V p) :
    germ (A := A) (fun q w => s q (S.map f q w)) y = germ s (S.map f p y) :=
  (germ_eq_iff ..).2 ⟨V, y, 𝟙 _, f, S.map_id .., rfl, by simp⟩
def lift {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : ∀ {U V} (s : S.Fam A U) (i : V ⟶ U) (y : S.ptOver V p),
      f (fun q w => s q (S.map i q w)) y = f s (S.map i p y)) : G A p → α :=
  Quotient.lift (fun a => f a.family a.pt) (by
    rintro a b ⟨W, z, i, j, hi, hj, e⟩
    rw [← hi, ← hj, ← h, ← h]
    exact congrArg (f · z) (funext fun q => funext (e q)))
@[simp] theorem lift_germ {α : Sort*} (f : ∀ {U}, S.Fam A U → S.ptOver U p → α)
    (h : _) (s : S.Fam A U) (x : S.ptOver U p) :
    lift f h (germ s x) = f s x := rfl
theorem inductionOn₂ {P : G A p → G B p → Prop} (a : G A p) (b : G B p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p),
      P (germ s x) (germ t x)) : P a b := by
  induction a using inductionOn with | _ U s x =>
  induction b using inductionOn with | _ V t y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t j z]
  exact of_germ ..
theorem inductionOn₃ {P : G A p → G B p → G C p → Prop}
    (a : G A p) (b : G B p) (c : G C p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (u : S.Fam C U)
      (x : S.ptOver U p), P (germ s x) (germ t x) (germ u x)) : P a b c := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c using inductionOn with | _ V u y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z]
  exact of_germ ..
theorem inductionOn₄ {P : G A p → G B p → G C p → G D p → Prop}
    (a : G A p) (b : G B p) (c : G C p) (d : G D p)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U)
      (u : S.Fam C U) (v : S.Fam D U) (x : S.ptOver U p),
      P (germ s x) (germ t x) (germ u x) (germ v x)) : P a b c d := by
  induction a, b using inductionOn₂ with | _ U s t x =>
  induction c, d using inductionOn₂ with | _ V u v y =>
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [← germ_res s i z, ← germ_res t i z, ← germ_res u j z, ← germ_res v j z]
  exact of_germ ..
def map (f : ∀ q, A q → B q) : G A p → G B p :=
  lift (fun s x => germ (fun q y => f q (s q y)) x)
    (fun s i x => germ_res (fun q y => f q (s q y)) i x)
@[simp] theorem map_germ (f : ∀ q, A q → B q) (s : S.Fam A U) (x : S.ptOver U p) :
    map f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
@[simp] theorem map_id (a : G A p) : map (fun _ x => x) a = a := by
  induction a using inductionOn; rfl
theorem map_map (f : ∀ q, B q → C q) (g : ∀ q, A q → B q) (a : G A p) :
    map f (map g a) = map (fun q x => f q (g q x)) a := by
  induction a using inductionOn; rfl
theorem map_injective {f : ∀ q, A q → B q} (h : ∀ q, Function.Injective (f q)) :
    Function.Injective (map (p := p) f) := by
  intro a b
  induction a, b using inductionOn₂ with | _ U s t x =>
  rw [map_germ, map_germ, germ_eq, germ_eq]
  rintro ⟨V, y, i, hi, e⟩
  exact ⟨V, y, i, hi, fun q z => h q (e q z)⟩
theorem map_surjective {f : ∀ q, A q → B q} (h : ∀ q, Function.Surjective (f q)) :
    Function.Surjective (map (p := p) f) := by
  intro b
  obtain ⟨g, hg⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
  exact ⟨map g b, by rw [map_map]; simp [hg]⟩
def global (s : ∀ q, A q) (p : S.pt) : G A p :=
  germ (fun q _ => s q) (S.inhabited p).choose_spec.some
theorem global_eq_germ (s : ∀ q, A q) (x : S.ptOver U p) :
    global s p = germ (fun q _ => s q) x := by
  obtain ⟨_, _, _, _, hi, hj⟩ := S.refine_pair _ x
  exact (germ_eq_iff ..).2 ⟨_, _, _, _, hi, hj, fun _ _ => rfl⟩
@[simp] theorem map_global (f : ∀ q, A q → B q) (s : ∀ q, A q) (p : S.pt) :
    map f (global s p) = global (fun q => f q (s q)) p := rfl
def unpair : G (fun q => A q × B q) p → (G A p × G B p) :=
  fun g => (map (fun _ => Prod.fst) g, map (fun _ => Prod.snd) g)
def prodEquiv : G (fun q => A q × B q) p ≃ (G A p × G B p) :=
  Equiv.ofBijective unpair <| by
    constructor
    · intro a b
      induction a, b using inductionOn₂ with | _ U s t x =>
      intro h
      simp only [unpair, map_germ, Prod.mk.injEq] at h
      obtain ⟨V, y, i, hi, e⟩ := (germ_eq _ _ _).1 h.1
      rw [← hi, ← germ_res, ← germ_res]
      have h2 := h.2
      rw [← hi, ← germ_res, ← germ_res, germ_eq] at h2
      obtain ⟨W, z, j, hj, d⟩ := h2
      exact (germ_eq ..).2 ⟨W, z, j, hj, fun q w => Prod.ext (e q _) (d q w)⟩
    · rintro ⟨a, b⟩
      induction a, b using inductionOn₂ with | _ U s t x =>
      exact ⟨germ (fun q y => (s q y, t q y)) x, rfl⟩
def pair (a : G A p) (b : G B p) : G (fun q => A q × B q) p :=
  prodEquiv.symm (a, b)
@[simp] theorem pair_germ (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p) :
    pair (germ s x) (germ t x) = germ (fun q y => (s q y, t q y)) x :=
  prodEquiv.symm_apply_eq.mpr rfl
def map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) : G C p :=
  map (fun q x => f q x.1 x.2) (pair a b)
@[simp] theorem map₂_germ (f : ∀ q, A q → B q → C q) (s : S.Fam A U) (t : S.Fam B U)
    (x : S.ptOver U p) :
    map₂ f (germ s x) (germ t x) = germ (fun q y => f q (s q y) (t q y)) x := by
  rw [map₂, pair_germ, map_germ]
@[simp] theorem map₂_global (f : ∀ q, A q → B q → C q) (s : ∀ q, A q) (t : ∀ q, B q) :
    map₂ f (global s p) (global t p) = global (fun q => f q (s q) (t q)) p := by
  simp [global]
theorem map_map₂ (f : ∀ q, A q → B q → C q) (g : ∀ q, C q → D q)
    (a : G A p) (b : G B p) :
    map g (map₂ f a b) = map₂ (fun q x y => g q (f q x y)) a b := by
  induction a, b using inductionOn₂; simp
theorem map₂_map_left (f : ∀ q, C q → B q → D q) (g : ∀ q, A q → C q)
    (a : G A p) (b : G B p) :
    map₂ f (map g a) b = map₂ (fun q x y => f q (g q x) y) a b := by
  induction a, b using inductionOn₂; simp
theorem map₂_map_right (f : ∀ q, A q → C q → D q) (g : ∀ q, B q → C q)
    (a : G A p) (b : G B p) :
    map₂ f a (map g b) = map₂ (fun q x y => f q x (g q y)) a b := by
  induction a, b using inductionOn₂; simp
def extract : G A p → A p :=
  lift (fun s x => s p x) (fun _ _ _ => rfl)
@[simp] theorem extract_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).extract = s p x := rfl
@[simp] theorem extract_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).extract = s p := rfl
def dup : G A p → G (G A) p :=
  lift (fun s x => germ (fun _ y => germ s y) x)
    (by
      intro _ _ s i x
      rw [← germ_res]
      exact germ_congr (fun _ y => germ_res s i y))
@[simp] theorem dup_germ (s : S.Fam A U) (x : S.ptOver U p) :
    (germ s x).dup = germ (fun _ y => germ s y) x := rfl
@[simp] theorem dup_global (s : ∀ q, A q) (p : S.pt) :
    (global s p).dup = global (global s) p := by
  obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
  rw [global_eq_germ _ x, global_eq_germ (global s) x, dup_germ]
  exact germ_congr (fun _ y => (global_eq_germ _ y).symm)
@[simp] theorem extract_dup (a : G A p) : a.dup.extract = a := by
  induction a using inductionOn; rfl
@[simp] theorem map_extract_dup (a : G A p) :
    map (fun _ => extract) a.dup = a := by
  induction a using inductionOn; rfl
theorem dup_dup (a : G A p) : a.dup.dup = map (fun _ => dup) a.dup := by
  induction a using inductionOn; rfl
@[simp] theorem extract_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).extract = f p a.extract := by
  induction a using inductionOn; rfl
theorem dup_map (f : ∀ q, A q → B q) (a : G A p) :
    (map f a).dup = map (fun _ => map f) a.dup := by
  induction a using inductionOn; rfl
@[simp] theorem extract_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).extract = f p a.extract b.extract := by
  induction a, b using inductionOn₂; simp
theorem dup_map₂ (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    (map₂ f a b).dup = map₂ (fun _ => map₂ f) a.dup b.dup := by
  induction a, b using inductionOn₂; simp
def Pred (P : ∀ q, A q → Prop) (a : G A p) : Prop :=
  ∃ y : G (fun q => Subtype (P q)) p, a = map (fun _ => Subtype.val) y
variable {P : ∀ q, A q → Prop} {Q : ∀ q, B q → Prop} {R : ∀ q, C q → Prop}
theorem pred_germ {s : S.Fam A U} (x : S.ptOver U p)
    (h : ∀ q y, P q (s q y)) : Pred P (germ s x) :=
  ⟨germ (fun q y => ⟨s q y, h q y⟩) x, rfl⟩
theorem pred_global {s : ∀ q, A q} (p : S.pt) (h : ∀ q, P q (s q)) :
    Pred P (global s p) := pred_germ _ (fun q _ => h q)
theorem pred_germ_iff (s : S.Fam A U) (x : S.ptOver U p) :
    Pred P (germ s x) ↔ ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z)) := by
  constructor
  · rintro ⟨g, h⟩
    induction g using inductionOn with | _ W t w =>
    rw [map_germ, germ_eq_iff] at h
    obtain ⟨V, y, i, j, hi, _, e⟩ := h
    exact ⟨V, y, i, hi, fun q z => e q z ▸ (t q _).2⟩
  · rintro ⟨V, y, i, rfl, h⟩
    rw [← germ_res]
    exact pred_germ y h
theorem Pred.inductionOn {F : ∀ a : G A p, Pred P a → Prop} (a : G A p) (h : Pred P a)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)), F (germ s x) (pred_germ _ h)) : F a h := by
  obtain ⟨g, rfl⟩ := h
  induction g using G.inductionOn with | _ U s x =>
  exact of_germ U _ x (fun q y => (s q y).2)
theorem Pred.inductionOn₂ {F : ∀ a : G A p, Pred P a → ∀ b : G B p, Pred Q b → Prop}
    (a : G A p) (ha : Pred P a) (b : G B p) (hb : Pred Q b)
    (of_germ : ∀ (U : S.Obj) (s : S.Fam A U) (t : S.Fam B U) (x : S.ptOver U p)
      (h : ∀ q y, P q (s q y)) (h' : ∀ q y, Q q (t q y)),
      F (germ s x) (pred_germ _ h) (germ t x) (pred_germ _ h')) : F a ha b hb := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  exact of_germ U _ _ x (fun q y => (s q y).2) (fun q y => (t q y).2)
theorem Pred.mono {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a)
    (f : ∀ q x, P q x → P' q x) : Pred P' a := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact pred_germ _ (fun q y => f _ _ (hs q y))
theorem Pred.map {a : G A p} (h : Pred P a) {f : ∀ q, A q → B q}
    (hf : ∀ q x, P q x → Q q (f q x)) : Pred Q (map f a) := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [map_germ]
  exact pred_germ _ (fun q y => hf _ _ (hs q y))
theorem Pred.map₂ {a : G A p} (ha : Pred P a) {b : G B p} (hb : Pred Q b)
    {f : ∀ q, A q → B q → C q}
    (hf : ∀ q x y, P q x → Q q y → R q (f q x y)) : Pred R (map₂ f a b) := by
  induction a, ha, b, hb using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
  rw [map₂_germ]
  exact pred_germ _ (fun q y => hf _ _ _ (hs q y) (ht q y))
theorem Pred.extract {a : G A p} (h : Pred P a) : P p a.extract := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  exact hs ..
theorem Pred.dup {a : G A p} (h : Pred P a) :
    Pred (fun _ => Pred P) a.dup := by
  induction a, h using Pred.inductionOn with | _ _ _ _ hs =>
  rw [dup_germ]
  exact pred_germ _ (fun _ _ => pred_germ _ hs)
theorem Pred.and {P' : ∀ q, A q → Prop} {a : G A p} (h : Pred P a) (h' : Pred P' a) :
    Pred (fun q x => P q x ∧ P' q x) a := by
  induction a, h using Pred.inductionOn with | _ U s x hs =>
  obtain ⟨V, y, i, hi, d⟩ := (pred_germ_iff ..).1 h'
  exact (pred_germ_iff ..).2 ⟨V, y, i, hi, fun q z => ⟨hs .., d q z⟩⟩
theorem pred_map_iff (f : ∀ q, A q → B q) (a : G A p) :
    Pred Q (map f a) ↔ Pred (fun q x => Q q (f q x)) a := by
  induction a using inductionOn
  rw [map_germ, pred_germ_iff, pred_germ_iff]
theorem pred_eq_iff (f g : ∀ q, A q → B q) (a : G A p) :
    Pred (fun q x => f q x = g q x) a ↔ map f a = map g a := by
  induction a using inductionOn
  rw [map_germ, map_germ, germ_eq, pred_germ_iff]
def subtypeEquiv (P : ∀ q, A q → Prop) (p : S.pt) :
    G (fun q => Subtype (P q)) p ≃ Subtype (Pred (p := p) P) :=
  Equiv.ofBijective
    (fun a => ⟨map (fun _ => Subtype.val) a, a, rfl⟩)
    ⟨fun _ _ e => map_injective (fun _ => Subtype.val_injective) (congrArg Subtype.val e),
      fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e.symm⟩⟩
structure IsCoaction (f : ∀ p, A p → G A p) : Prop where
  counit (p : S.pt) (a : A p) : (f p a).extract = a
  coassoc (p : S.pt) (a : A p) : (f p a).dup = map f (f p a)
theorem isCoaction_dup (A : S.pt → Type*) :
    IsCoaction (A := G A) (fun _ => dup) := ⟨fun _ => extract_dup, fun _ => dup_dup⟩
end G
end Site
open Site (G)
namespace Sheets
variable {B : S.pt → Type*} {C : S.pt → Type*}
variable {p : S.pt} {U V : S.Obj}
def coact (a : Sheets A) (p : S.pt) (v : A p) : G A p :=
  let h := a.exists_good v
  G.germ h.choose_spec.choose_spec.choose h.choose_spec.choose
theorem coact_repr (a : Sheets A) (p : S.pt) (v : A p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      a.coact p v = G.germ s x ∧ a.Good s ∧ s p x = v :=
  ⟨_, _, _, rfl, (a.exists_good v).choose_spec.choose_spec.choose_spec⟩
theorem coact_good (a : Sheets A) {s : S.Fam A U} (hs : a.Good s) (x : S.ptOver U p) :
    a.coact p (s p x) = G.germ s x := by
  obtain ⟨V, y, t, e, ht, h⟩ := a.coact_repr p (s p x)
  obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
  rw [e, ← G.germ_res t j z, ← G.germ_res s i z, G.germ_eq]
  exact a.local_eq (a.res j ht) (a.res i hs) z h
theorem good_iff_coact (a : Sheets A) (s : S.Fam A U) :
    a.Good s ↔ ∀ p x, a.coact p (s p x) = G.germ s x := by
  refine ⟨fun hs _ => a.coact_good hs, fun h => a.locality ?_⟩
  intro p x
  obtain ⟨V, y, t, e, ht, _⟩ := a.coact_repr p (s p x)
  rw [h, G.germ_eq_iff] at e
  obtain ⟨W, z, i, j, hi, _, hst⟩ := e
  exact ⟨W, z, i, hi, by simp_rw [hst]; exact a.res j ht⟩
@[simp] theorem extract_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).extract = v := by
  obtain ⟨_, _, _, e, _, h⟩ := a.coact_repr p v
  rw [e, G.extract_germ, h]
theorem dup_coact (a : Sheets A) (p : S.pt) (v : A p) :
    (a.coact p v).dup = G.map a.coact (a.coact p v) := by
  obtain ⟨U, x, s, e, hs, _⟩ := a.coact_repr p v
  simp [e, a.coact_good hs]
theorem isCoaction_coact (a : Sheets A) : G.IsCoaction a.coact :=
  ⟨a.extract_coact, a.dup_coact⟩
theorem coact_injective (a : Sheets A) (p : S.pt) : Function.Injective (a.coact p) :=
  Function.LeftInverse.injective (a.extract_coact p)
theorem map_iff_coact (a : Sheets A) (b : Sheets B) (f : ∀ p, A p → B p) :
    a.Map b f ↔ ∀ p v, b.coact p (f p v) = G.map f (a.coact p v) := by
  constructor
  · intro h p v
    obtain ⟨_, _, _, e, hs, rfl⟩ := a.coact_repr p v
    rw [e, G.map_germ]
    exact b.coact_good (h hs) _
  · intro h _ _ hs
    exact (b.good_iff_coact _).2 (by simp [h, a.coact_good hs])
theorem Map.coact {a : Sheets A} {b : Sheets B} {f : ∀ p, A p → B p}
    (h : a.Map b f) (p : S.pt) (v : A p) :
    b.coact p (f p v) = G.map f (a.coact p v) :=
  (a.map_iff_coact b f).1 h _ _
theorem map₂_iff_coact (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (f : ∀ p, A p → B p → C p) :
    a.Map₂ b c f ↔ ∀ p u v, c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) := by
  constructor
  · intro h p u v
    obtain ⟨_, x, s, e, hs, rfl⟩ := a.coact_repr p u
    obtain ⟨_, y, t, d, ht, rfl⟩ := b.coact_repr p v
    obtain ⟨W, z, i, j, rfl, rfl⟩ := S.refine_pair x y
    rw [e, d, ← G.germ_res s i z, ← G.germ_res t j z, G.map₂_germ]
    exact c.coact_good (h (a.res i hs) (b.res j ht)) _
  · intro h _ _ _ hs ht
    exact (c.good_iff_coact _).2 (by simp [h, a.coact_good hs, b.coact_good ht])
theorem Map₂.coact {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {f : ∀ p, A p → B p → C p} (h : a.Map₂ b c f) (p : S.pt) (u : A p) (v : B p) :
    c.coact p (f p u v) = G.map₂ f (a.coact p u) (b.coact p v) :=
  (a.map₂_iff_coact ..).1 h _ _ _
theorem global_iff_coact (a : Sheets A) (f : ∀ p, A p) :
    a.Global f ↔ ∀ p, a.coact p (f p) = G.global f p := by
  constructor
  · intro h p
    unfold G.global
    exact a.coact_good (h _) _
  · intro h U
    exact (a.good_iff_coact _).2 (fun _ x => (h _).trans (G.global_eq_germ f x))
theorem Global.coact {a : Sheets A} {f : ∀ p, A p} (h : a.Global f) (p : S.pt) :
    a.coact p (f p) = G.global f p := (a.global_iff_coact _).1 h p
def ofCoact (f : ∀ p, A p → G A p)
    (hf : ∀ p (a : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      (∀ q y, f q (s q y) = G.germ s y) ∧ s p x = a) : Sheets A where
  Good s := ∀ p x, f p (s p x) = G.germ s x
  res i _ hs p x := (hs p _).trans (G.germ_res _ i x).symm
  locality := by
    intro _ _ h p x
    obtain ⟨_, y, i, rfl, e⟩ := h p x
    exact (e _ _).trans (G.germ_res _ i y)
  exists_good := hf _
  local_eq hs ht _ x h := (G.germ_eq ..).1 (by rw [← hs, ← ht, h])
@[simp] theorem coact_ofCoact (f : ∀ p, A p → G A p) (hf : _) :
    (ofCoact f hf).coact = f := by
  funext p v
  obtain ⟨_, _, _, e, hs, rfl⟩ := (ofCoact f hf).coact_repr p v
  exact e.trans (hs ..).symm
def ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) : Sheets A :=
  ofCoact f (by
    intro p v
    have e := h.coassoc p v
    have d := h.counit p v
    generalize f p v = g at d e
    induction g using G.inductionOn with | _ U s x =>
    rw [G.dup_germ, G.map_germ, G.germ_eq] at e
    obtain ⟨V, y, i, rfl, e⟩ := e
    exact ⟨V, y, fun q z => s q (S.map i q z), fun q z => by rw [G.germ_res, e], d⟩)
@[simp] theorem coact_ofCoalgebra (f : ∀ p, A p → G A p) (h : G.IsCoaction f) :
    (ofCoalgebra f h).coact = f := coact_ofCoact ..
theorem eq_of_coact_eq (a b : Sheets A) (h : a.coact = b.coact) : a = b := by
  have e : @Good _ _ a = @Good _ _ b := by
    funext U s
    rw [good_iff_coact, good_iff_coact, h]
  cases a; cases b; cases e; rfl
end Sheets
namespace Site.G
variable {B : S.pt → Type*} {C : S.pt → Type*}
def sheets (A : S.pt → Type*) : Sheets (G A) :=
  Sheets.ofCoalgebra _ (isCoaction_dup A)
@[simp] theorem coact_sheets (A : S.pt → Type*) :
    (sheets A).coact = fun _ => dup := Sheets.coact_ofCoalgebra _ _
theorem sheets_coact (a : Sheets A) :
    a.Map (sheets A) a.coact :=
  (a.map_iff_coact ..).2 (by rw [coact_sheets]; exact a.dup_coact)
theorem sheets_map (f : ∀ p, A p → B p) :
    (sheets A).Map (sheets B) (fun _ => map f) :=
  ((sheets A).map_iff_coact ..).2 (by simp [dup_map])
theorem sheets_map₂ (f : ∀ p, A p → B p → C p) :
    (sheets A).Map₂ (sheets B) (sheets C) (fun _ => map₂ f) :=
  ((sheets A).map₂_iff_coact ..).2 (by simp [dup_map₂])
theorem sheets_global (f : ∀ p, A p) : (sheets A).Global (global f) :=
  ((sheets A).global_iff_coact _).2 (by simp)
theorem sky_unique (a : Sheets A) (f : ∀ p, A p → G B p) (hf : a.Map (sheets B) f)
    (p : S.pt) (u : A p) :
    map (fun q v => (f q v).extract) (a.coact p u) = f p u := by
  rw [← map_map (fun _ => extract) f, ← hf.coact, coact_sheets, map_extract_dup]
theorem sky_ext {a : Sheets A} {f g : ∀ p, A p → G B p}
    (hf : a.Map (sheets B) f) (hg : a.Map (sheets B) g)
    (h : ∀ p u, (f p u).extract = (g p u).extract) : f = g := by
  funext p u
  rw [← sky_unique a f hf, ← sky_unique a g hg]
  simp_rw [h]
def skyEquiv (a : Sheets A) (B : S.pt → Type*) :
    a.Hom (sheets B) ≃ (∀ p, A p → B p) where
  toFun f p u := (f p u).extract
  invFun f := {
    app := fun p u => map f (a.coact p u)
    map := fun _ _ hs => sheets_map f (sheets_coact a hs) }
  left_inv f := Sheets.Hom.ext (funext fun p => funext fun u =>
    sky_unique a f.app f.map p u)
  right_inv f := funext fun p => funext fun u =>
    show (map f (a.coact p u)).extract = f p u by simp
@[simp] theorem skyEquiv_apply (a : Sheets A) (f : a.Hom (sheets B)) (p) (u) :
    skyEquiv a B f p u = (f p u).extract := rfl
theorem skyEquiv_symm_apply (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    (skyEquiv a B).symm f p u = map f (a.coact p u) := rfl
@[simp] theorem extract_skyEquiv_symm (a : Sheets A) (f : ∀ p, A p → B p) (p) (u) :
    ((skyEquiv a B).symm f p u).extract = f p u := by simp [skyEquiv_symm_apply]
theorem good_sheets {U : S.Obj} (s : S.Fam (G A) U) :
    (sheets A).Good s ↔ ∀ p x, germ (fun q y => (s q y).extract) x = s p x := by
  constructor
  · intro h p x
    rw [← map_germ (fun _ => extract) s, ← (sheets A).coact_good h, coact_sheets,
      map_extract_dup]
  · intro h
    have eq := funext fun p => funext fun x => h p x
    rw [← eq]
    intro p x
    rfl
theorem good_germ {U : S.Obj} (s : S.Fam A U) : (sheets A).Good (fun _ x => germ s x) :=
  fun _ _ => rfl
end Site.G
end OAI361461
end
section
noncomputable section
namespace OAI361461.Site.G
variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}
section
variable [∀ q, One (A q)]
instance : One (G A p) := ⟨global (fun _ => 1) p⟩
@[simp] theorem global_one :
    global (A := A) (fun _ => 1) p = 1 := rfl
theorem germ_one (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 1) x = 1 := (global_eq_germ (fun _ => 1) x).symm
theorem extract_one : (1 : G A p).extract = 1 := rfl
theorem dup_one : (1 : G A p).dup = 1 :=
  dup_global (fun _ => 1) p
end
section
variable [∀ q, Zero (A q)]
instance : Zero (G A p) := ⟨global (fun _ => 0) p⟩
@[simp] theorem global_zero :
    global (A := A) (fun _ => 0) p = 0 := rfl
theorem germ_zero (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => 0) x = 0 := (global_eq_germ (fun _ => 0) x).symm
@[simp] theorem extract_zero : (0 : G A p).extract = 0 := rfl
@[simp] theorem dup_zero : (0 : G A p).dup = 0 :=
  dup_global (fun _ => 0) p
end
section
variable [∀ q, Add (A q)]
instance : Add (G A p) := ⟨map₂ (fun _ => (· + ·))⟩
theorem global_add (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q + t q) p = global s p + global t p :=
  (map₂_global (fun _ => (· + ·)) s t).symm
theorem germ_add (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y + t q y) x = germ s x + germ t x :=
  (map₂_germ (fun _ => (· + ·)) s t x).symm
@[simp] theorem extract_add (a : G A p) (b : G A p) :
    (a + b).extract = a.extract + b.extract :=
  extract_map₂ (fun _ => (· + ·)) a b
@[simp] theorem dup_add (a : G A p) (b : G A p) :
    (a + b).dup = a.dup + b.dup :=
  dup_map₂ (fun _ => (· + ·)) a b
end
section
variable [∀ q, Sub (A q)]
instance : Sub (G A p) := ⟨map₂ (fun _ => (· - ·))⟩
theorem global_sub (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q - t q) p = global s p - global t p :=
  (map₂_global (fun _ => (· - ·)) s t).symm
theorem germ_sub (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y - t q y) x = germ s x - germ t x :=
  (map₂_germ (fun _ => (· - ·)) s t x).symm
@[simp] theorem extract_sub (a : G A p) (b : G A p) :
    (a - b).extract = a.extract - b.extract :=
  extract_map₂ (fun _ => (· - ·)) a b
@[simp] theorem dup_sub (a : G A p) (b : G A p) :
    (a - b).dup = a.dup - b.dup :=
  dup_map₂ (fun _ => (· - ·)) a b
end
section
variable [∀ q, Neg (A q)]
instance : Neg (G A p) := ⟨map (fun _ => (- ·))⟩
theorem global_neg (s : ∀ q, A q) (p : S.pt) :
    global (fun q => -s q) p = -global s p := rfl
theorem germ_neg (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => -s q y) x = -germ s x := rfl
@[simp] theorem extract_neg (a : G A p) :
    (-a).extract = -a.extract :=
  extract_map (fun _ => (- ·)) a
@[simp] theorem dup_neg (a : G A p) :
    (-a).dup = -a.dup :=
  dup_map (fun _ => (- ·)) a
end
instance [∀ q, AddSemigroup (A q)] : AddSemigroup (G A p) where
  add_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, add_assoc]
instance [∀ q, AddCommSemigroup (A q)] : AddCommSemigroup (G A p) where
  add_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_add, ← germ_add]
    exact germ_congr (fun _ _ => add_comm ..)
section
variable [∀ q, SMul ℕ (A q)]
instance : SMul ℕ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩
theorem germ_nsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl
end
section
variable [∀ q, SMul ℤ (A q)]
instance : SMul ℤ (G A p) := ⟨fun n => map (fun _ => (n • ·))⟩
theorem germ_zsmul (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => n • s q y) x = n • germ s x := rfl
end
instance [∀ q, AddZeroClass (A q)] : AddZeroClass (G A p) where
  zero_add a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]; simp
  add_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_add]; simp
instance [∀ q, AddMonoid (A q)] : AddMonoid (G A p) where
  nsmul n a := map (fun _ => (n • ·)) a
  nsmul_zero a := by
    induction a using inductionOn with | _ U s x =>
    change map _ _ = _
    rw [map_germ, ← germ_zero x]; simp
  nsmul_succ n a := by
    induction a using inductionOn
    change map _ _ = map _ _ + _
    simp [map_germ, ← germ_add, add_nsmul, one_nsmul]
instance [∀ q, AddCommMonoid (A q)] : AddCommMonoid (G A p) where
instance [∀ q, SubNegMonoid (A q)] : SubNegMonoid (G A p) where
  zsmul n a := map (fun _ => (n • ·)) a
  sub_eq_add_neg a b := by
    induction a, b using inductionOn₂
    simp [← germ_sub, ← germ_add, ← germ_neg, sub_eq_add_neg]
  zsmul_zero' a := by
    induction a using inductionOn with | _ U s x =>
    change map _ _ = _
    rw [map_germ, ← germ_zero x]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n a := by
    induction a using inductionOn
    change map _ _ = map _ _ + _
    rw [map_germ, map_germ, ← germ_add]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' n a := by
    induction a using inductionOn
    change map _ _ = -map _ _
    rw [map_germ, map_germ, ← germ_neg]
    exact germ_congr (fun _ _ => SubNegMonoid.zsmul_neg' ..)
instance [∀ q, AddGroup (A q)] : AddGroup (G A p) where
  neg_add_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_neg, ← germ_add]; simp
instance [∀ q, AddCommGroup (A q)] : AddCommGroup (G A p) where
section AddMonoidHomDefs
variable [∀ q, AddZeroClass (A q)] [∀ q, AddZeroClass (B q)]
def extractAddHom : G A p →+ A p where
  toFun := extract
  map_zero' := extract_zero
  map_add' := extract_add
@[simp] theorem extractAddHom_apply (a : G A p) : extractAddHom a = a.extract := rfl
def dupAddHom : G A p →+ G (G A) p where
  toFun := dup
  map_zero' := dup_zero
  map_add' := dup_add
@[simp] theorem dupAddHom_apply (a : G A p) : dupAddHom a = a.dup := rfl
def mapAddHom (f : ∀ q, A q →+ B q) : G A p →+ G B p where
  toFun := map (fun q => f q)
  map_zero' := by rw [← global_zero, map_global]; simp
  map_add' a b := by
    induction a, b using inductionOn₂
    simp [← germ_add]
theorem mapAddHom_apply (f : ∀ q, A q →+ B q) (a : G A p) :
    mapAddHom f a = G.map (fun q => f q) a := rfl
@[simp] theorem mapAddHom_germ (f : ∀ q, A q →+ B q) (s : S.Fam A U) (x : S.ptOver U p) :
    mapAddHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end AddMonoidHomDefs
section
variable [∀ q, Mul (A q)]
instance : Mul (G A p) := ⟨map₂ (fun _ => (· * ·))⟩
theorem global_mul (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q * t q) p = global s p * global t p :=
  (map₂_global (fun _ => (· * ·)) s t).symm
theorem germ_mul (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y * t q y) x = germ s x * germ t x :=
  (map₂_germ (fun _ => (· * ·)) s t x).symm
theorem extract_mul (a : G A p) (b : G A p) :
    (a * b).extract = a.extract * b.extract :=
  extract_map₂ (fun _ => (· * ·)) a b
theorem dup_mul (a : G A p) (b : G A p) :
    (a * b).dup = a.dup * b.dup :=
  dup_map₂ (fun _ => (· * ·)) a b
end
section
variable [∀ q, Div (A q)]
instance : Div (G A p) := ⟨map₂ (fun _ => (· / ·))⟩
theorem global_div (s : ∀ q, A q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q / t q) p = global s p / global t p :=
  (map₂_global (fun _ => (· / ·)) s t).symm
theorem germ_div (s : S.Fam A U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y / t q y) x = germ s x / germ t x :=
  (map₂_germ (fun _ => (· / ·)) s t x).symm
theorem extract_div (a : G A p) (b : G A p) :
    (a / b).extract = a.extract / b.extract :=
  extract_map₂ (fun _ => (· / ·)) a b
theorem dup_div (a : G A p) (b : G A p) :
    (a / b).dup = a.dup / b.dup :=
  dup_map₂ (fun _ => (· / ·)) a b
end
section
variable [∀ q, SMul (R q) (A q)]
instance : SMul (G R p) (G A p) := ⟨map₂ (fun _ => (· • ·))⟩
theorem global_smul (s : ∀ q, R q) (t : ∀ q, A q) (p : S.pt) :
    global (fun q => s q • t q) p = global s p • global t p :=
  (map₂_global (fun _ => (· • ·)) s t).symm
theorem germ_smul (s : S.Fam R U) (t : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => s q y • t q y) x = germ s x • germ t x :=
  (map₂_germ (fun _ => (· • ·)) s t x).symm
@[simp] theorem extract_smul (a : G R p) (b : G A p) :
    (a • b).extract = a.extract • b.extract :=
  extract_map₂ (fun _ => (· • ·)) a b
@[simp] theorem dup_smul (a : G R p) (b : G A p) :
    (a • b).dup = a.dup • b.dup :=
  dup_map₂ (fun _ => (· • ·)) a b
end
section
variable [∀ q, Inv (A q)]
instance : Inv (G A p) := ⟨map (fun _ => (·⁻¹))⟩
theorem global_inv (s : ∀ q, A q) (p : S.pt) :
    global (fun q => (s q)⁻¹) p = (global s p)⁻¹ := rfl
theorem germ_inv (s : S.Fam A U) (x : S.ptOver U p) :
    germ (fun q y => (s q y)⁻¹) x = (germ s x)⁻¹ := rfl
theorem extract_inv (a : G A p) :
    (a⁻¹).extract = (a.extract)⁻¹ :=
  extract_map (fun _ => (·⁻¹)) a
theorem dup_inv (a : G A p) :
    (a⁻¹).dup = (a.dup)⁻¹ :=
  dup_map (fun _ => (·⁻¹)) a
end
instance [∀ q, Semigroup (A q)] : Semigroup (G A p) where
  mul_assoc a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, mul_assoc]
instance [∀ q, CommSemigroup (A q)] : CommSemigroup (G A p) where
  mul_comm a b := by
    induction a, b using inductionOn₂
    rw [← germ_mul, ← germ_mul]
    exact germ_congr (fun _ _ => mul_comm ..)
section
variable [∀ q, NPow (A q)]
instance : NPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩
theorem global_npow (s : ∀ q, A q) (p : S.pt) (n : ℕ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl
theorem germ_npow (s : S.Fam A U) (x : S.ptOver U p) (n : ℕ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl
theorem extract_npow (a : G A p) (n : ℕ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a
theorem dup_npow (a : G A p) (n : ℕ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a
end
section
variable [∀ q, ZPow (A q)]
instance : ZPow (G A p) := ⟨fun n => map (fun _ => (· ^ n))⟩
theorem global_zpow (s : ∀ q, A q) (p : S.pt) (n : ℤ) :
    global (fun q => s q ^ n) p = global s p ^ n := rfl
theorem germ_zpow (s : S.Fam A U) (x : S.ptOver U p) (n : ℤ) :
    germ (fun q y => s q y ^ n) x = germ s x ^ n := rfl
theorem extract_zpow (a : G A p) (n : ℤ) :
    (a ^ n).extract = a.extract ^ n :=
  extract_map (fun _ => (· ^ n)) a
theorem dup_zpow (a : G A p) (n : ℤ) :
    (a ^ n).dup = a.dup ^ n :=
  dup_map (fun _ => (· ^ n)) a
end
instance [∀ q, MulOneClass (A q)] : MulOneClass (G A p) where
  one_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
  mul_one a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_mul]
    simp
instance [∀ q, Monoid (A q)] : Monoid (G A p) where
  npow_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_npow, ← germ_one x]
    simp
  npow_succ n a := by
    induction a using inductionOn
    simp [← germ_npow, ← germ_mul, pow_succ]
instance [∀ q, CommMonoid (A q)] : CommMonoid (G A p) where
instance [∀ q, DivInvMonoid (A q)] : DivInvMonoid (G A p) where
  div_eq_mul_inv a b := by
    induction a, b using inductionOn₂
    simp [← germ_div, ← germ_mul, ← germ_inv, div_eq_mul_inv]
  zpow_zero' a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zpow, ← germ_one x]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_zero' _)
  zpow_succ' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_mul]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_succ' ..)
  zpow_neg' n a := by
    induction a using inductionOn
    rw [← germ_zpow, ← germ_zpow, ← germ_inv]
    exact germ_congr (fun _ _ => DivInvMonoid.zpow_neg' ..)
instance [∀ q, Group (A q)] : Group (G A p) where
  inv_mul_cancel a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_inv, ← germ_mul]
    simp
instance [∀ q, CommGroup (A q)] : CommGroup (G A p) where
section
variable [∀ q, NatCast (A q)]
instance : NatCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩
theorem global_natCast (n : ℕ) : global (A := A) (fun q => (n : A q)) p = n := rfl
theorem germ_natCast (n : ℕ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm
@[simp] theorem extract_natCast (n : ℕ) : (n : G A p).extract = n := rfl
@[simp] theorem dup_natCast (n : ℕ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p
end
section
variable [∀ q, IntCast (A q)]
instance : IntCast (G A p) := ⟨fun n => global (fun q => (n : A q)) p⟩
theorem global_intCast (n : ℤ) : global (A := A) (fun q => (n : A q)) p = n := rfl
theorem germ_intCast (n : ℤ) (x : S.ptOver U p) :
    germ (A := A) (fun _ _ => n) x = n :=
  (global_eq_germ (fun q => (n : A q)) x).symm
@[simp] theorem extract_intCast (n : ℤ) : (n : G A p).extract = n := rfl
@[simp] theorem dup_intCast (n : ℤ) : (n : G A p).dup = n :=
  dup_global (fun q => (n : A q)) p
end
instance [∀ q, AddMonoidWithOne (A q)] : AddMonoidWithOne (G A p) where
  natCast_zero := by
    change ((0 : ℕ) : G A p) = 0
    rw [← global_natCast]
    simp
  natCast_succ n := by
    change ((n+1 : ℕ) : G A p) = n + 1
    rw [← global_natCast, ← global_natCast, ← global_one, ← global_add]
    simp
instance [∀ q, AddGroupWithOne (A q)] : AddGroupWithOne (G A p) where
  intCast_ofNat n := by
    change ((n : ℤ) : G A p) = n
    rw [← global_intCast, ← global_natCast]
    simp
  intCast_negSucc n := by
    change ((Int.negSucc n : ℤ) : G A p) = -((n+1 : ℕ) : G A p)
    rw [← global_intCast, ← global_natCast, ← global_neg]
    simp
instance [∀ q, Distrib (A q)] : Distrib (G A p) where
  left_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, left_distrib]
  right_distrib a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_add, right_distrib]
instance [∀ q, MulZeroClass (A q)] : MulZeroClass (G A p) where
  zero_mul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
  mul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_mul]
    simp
instance [∀ q, AddCommMonoidWithOne (A q)] : AddCommMonoidWithOne (G A p) where
instance [∀ q, AddCommGroupWithOne (A q)] : AddCommGroupWithOne (G A p) where
instance [∀ q, MulZeroOneClass (A q)] : MulZeroOneClass (G A p) where
instance [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where
instance [∀ q, NonUnitalNonAssocSemiring (A q)] : NonUnitalNonAssocSemiring (G A p) where
instance [∀ q, NonAssocSemiring (A q)] : NonAssocSemiring (G A p) where
instance [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where
instance [∀ q, Semiring (A q)] : Semiring (G A p) where
instance [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where
instance [∀ q, NonAssocRing (A q)] : NonAssocRing (G A p) where
instance [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where
instance [∀ q, Ring (A q)] : Ring (G A p) where
instance [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where
instance [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where
instance [∀ q, CommRing (A q)] : CommRing (G A p) where
instance [∀ q, Monoid (R q)] [∀ q, MulAction (R q) (A q)] :
    MulAction (G R p) (G A p) where
  one_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_one x, ← germ_smul]
    simp
  mul_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_mul, ← germ_smul, mul_smul]
instance [∀ q, Monoid (R q)] [∀ q, AddMonoid (A q)] [∀ q, DistribMulAction (R q) (A q)] :
    DistribMulAction (G R p) (G A p) where
  smul_zero a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_smul]
    simp
  smul_add a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, smul_add]
instance [∀ q, Semiring (R q)] [∀ q, AddCommMonoid (A q)] [∀ q, Module (R q) (A q)] :
    Module (G R p) (G A p) where
  zero_smul a := by
    induction a using inductionOn with | _ U s x =>
    rw [← germ_zero x, ← germ_zero x, ← germ_smul]
    simp
  add_smul a b c := by
    induction a, b, c using inductionOn₃
    simp [← germ_add, ← germ_smul, add_smul]
section Monoid
variable [∀ q, MulOneClass (A q)] [∀ q, MulOneClass (B q)]
def germMulHom (x : S.ptOver U p) : S.Fam A U →* G A p where
  toFun s := germ s x
  map_one' := germ_one x
  map_mul' _ _ := germ_mul ..
theorem germMulHom_apply (x : S.ptOver U p) (s : S.Fam A U) :
    germMulHom x s = germ s x := rfl
def extractMulHom : G A p →* A p where
  toFun := extract
  map_one' := extract_one
  map_mul' := extract_mul
theorem extractMulHom_apply (a : G A p) :
    extractMulHom a = a.extract := rfl
def dupMulHom : G A p →* G (G A) p where
  toFun := dup
  map_one' := dup_one
  map_mul' := dup_mul
theorem dupMulHom_apply (a : G A p) :
    dupMulHom a = a.dup := rfl
def mapMulHom (f : ∀ q, A q →* B q) : G A p →* G B p where
  toFun := map (fun q => f q)
  map_one' := by rw [← global_one, map_global]; simp
  map_mul' a b := by
    induction a, b using inductionOn₂
    simp [← germ_mul]
theorem mapMulHom_apply (f : ∀ q, A q →* B q) (a : G A p) :
    mapMulHom f a = G.map (fun q => f q) a := rfl
theorem mapMulHom_germ (f : ∀ q, A q →* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapMulHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end Monoid
section Ring
variable [∀ q, Semiring (A q)] [∀ q, Semiring (B q)]
def extractRingHom : G A p →+* A p where
  __ := extractMulHom
  __ := extractAddHom
@[simp] theorem extractRingHom_apply (a : G A p) :
    extractRingHom a = a.extract := rfl
def dupRingHom : G A p →+* G (G A) p where
  __ := dupMulHom
  __ := dupAddHom
@[simp] theorem dupRingHom_apply (a : G A p) :
    dupRingHom a = a.dup := rfl
def mapRingHom (f : ∀ q, A q →+* B q) : G A p →+* G B p where
  __ := mapMulHom (fun q => (f q).toMonoidHom)
  __ := mapAddHom (fun q => (f q).toAddMonoidHom)
theorem mapRingHom_apply (f : ∀ q, A q →+* B q) (a : G A p) :
    mapRingHom f a = G.map (fun q => f q) a := rfl
@[simp] theorem mapRingHom_germ (f : ∀ q, A q →+* B q)
    (s : S.Fam A U) (x : S.ptOver U p) :
    mapRingHom f (germ s x) = germ (fun q y => f q (s q y)) x := rfl
end Ring
def constRingHom (K : Type*) [Semiring K] (p : S.pt) : K →+* G (fun _ => K) p where
  toFun a := global (fun _ => a) p
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := global_mul ..
  map_add' _ _ := global_add ..
theorem constRingHom_apply (K : Type*) [Semiring K] (p : S.pt) (a : K) :
    constRingHom K p a = global (fun _ => a) p := rfl
def constModule (K : Type*) [Semiring K] [∀ q, AddCommMonoid (A q)] [∀ q, Module K (A q)] :
    Module K (G A p) where
  smul k := map (fun _ a => k • a)
  one_smul a := by change map _ _ = _; simp
  mul_smul k l a := by change map _ _ = map _ (map _ _); rw [map_map]; simp [mul_smul]
  smul_zero k := by change map _ _ = _; rw [← global_zero, map_global]; simp
  smul_add k a b := by
    change map _ _ = map _ _ + map _ _
    induction a, b using inductionOn₂
    simp [← germ_add, smul_add]
  add_smul k l a := by
    change map _ _ = map _ _ + map _ _
    induction a using inductionOn
    simp [← germ_add, add_smul]
  zero_smul a := by
    change map _ _ = _
    induction a using inductionOn with | _ U s x =>
    rw [map_germ, ← germ_zero x]
    simp
instance [∀ q, AddCommGroup (A q)] : Sheets.Additive (sheets A) where
  zero := sheets_global (fun _ => 0)
  add := sheets_map₂ (fun _ => (· + ·))
  neg := sheets_map (fun _ => (- ·))
end OAI361461.Site.G
namespace OAI361461.Sheets
open Site (G)
variable {S : Site} {A : S.pt → Type*} [∀ p, AddCommGroup (A p)]
variable (a : Sheets A)
section
variable [ha : a.Additive]
@[simp] theorem coact_zero (p : S.pt) : a.coact p 0 = 0 :=
  ha.zero.coact p
@[simp] theorem coact_add (p : S.pt) (x y : A p) :
    a.coact p (x + y) = a.coact p x + a.coact p y :=
  ha.add.coact ..
@[simp] theorem coact_neg (p : S.pt) (x : A p) :
    a.coact p (-x) = -a.coact p x :=
  ha.neg.coact ..
def coactAddHom (p : S.pt) : A p →+ G A p where
  toFun := a.coact p
  map_zero' := a.coact_zero p
  map_add' := a.coact_add p
@[simp] theorem coactAddHom_apply (p : S.pt) (x : A p) : a.coactAddHom p x = a.coact p x := rfl
@[simp] theorem coact_sub (p : S.pt) (x y : A p) :
    a.coact p (x - y) = a.coact p x - a.coact p y :=
  map_sub (a.coactAddHom p) x y
end
theorem additive_of_coact_add
    (h : ∀ p x y, a.coact p (x+y) = a.coact p x + a.coact p y) :
    a.Additive := by
  have hz (p) : a.coact p 0 = 0 := by simpa using h p 0 0
  exact {
    zero := (global_iff_coact ..).2 hz
    add := (map₂_iff_coact ..).2 h
    neg := (map_iff_coact ..).2 (fun p x => by
      change _ = -a.coact p x
      exact eq_neg_of_add_eq_zero_left (by rw [← h, neg_add_cancel, hz]))
  }
end OAI361461.Sheets
end
section
noncomputable section
namespace OAI361461
open Site (G)
open CategoryTheory
namespace Geom
variable {R : Site} {S : Site} {T : Site}
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable (f : Geom S T)
variable {p : S.pt} {U : T.Obj} {D : S.Obj}
def gMap : G A (f p) → G (fun q => A (f q)) p :=
  G.lift (fun {U} s x => G.map (fun q => s (f q)) ((f.overS U).coact p x)) (by
    intro _ _ _ i y
    rw [(f.map i).coact, G.map_map])
theorem gMap_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gMap (G.germ s x) = G.map (fun q => s (f q)) ((f.overS U).coact p x) := rfl
theorem gMap_germ_good (s : T.Fam A U) {u : S.Fam (fun q => T.ptOver U (f q)) D}
    (hu : (f.overS U).Good u) (x : S.ptOver D p) :
    f.gMap (G.germ s (u p x)) = G.germ (fun q y => s (f q) (u q y)) x := by
  rw [gMap_germ, (f.overS U).coact_good hu, G.map_germ]
@[simp] theorem gMap_global (s : ∀ q, A q) :
    f.gMap (G.global s (f p)) = G.global (fun q => s (f q)) p := by
  obtain ⟨U, ⟨x⟩⟩ := T.inhabited (f p)
  obtain ⟨D, y, u, hu, rfl⟩ := (f.overS U).exists_good x
  rw [G.global_eq_germ s (u p y), gMap_germ_good _ _ hu, ← G.global_eq_germ]
theorem gMap_map (g : ∀ q, A q → B q) (a : G A (f p)) :
    f.gMap (G.map g a) = G.map (fun q => g (f q)) (f.gMap a) := by
  induction a using G.inductionOn
  rw [G.map_germ, gMap_germ, gMap_germ, G.map_map]
theorem gMap_map₂ (g : ∀ q, A q → B q → C q) (a : G A (f p)) (b : G B (f p)) :
    f.gMap (G.map₂ g a b) = G.map₂ (fun q => g (f q)) (f.gMap a) (f.gMap b) := by
  induction a, b using G.inductionOn₂ with | _ U s t x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good x
  simp [f.gMap_germ_good _ hu]
theorem gMap_pred {P : ∀ q, A q → Prop} {a : G A (f p)} (h : G.Pred P a) :
    G.Pred (fun q => P (f q)) (f.gMap a) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨f.gMap y, f.gMap_map ..⟩
@[simp] theorem extract_gMap (a : G A (f p)) : (f.gMap a).extract = a.extract := by
  induction a using G.inductionOn
  simp [gMap_germ]
theorem dup_gMap (a : G A (f p)) :
    (f.gMap a).dup = G.map (fun _ => f.gMap) (f.gMap a.dup) := by
  induction a using G.inductionOn with | _ U s x =>
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good x
  simp [f.gMap_germ_good _ hu]
theorem coact_pull (a : Sheets A) (p : S.pt) (x : A (f p)) :
    (f.pullSheets a).coact p x = f.gMap (a.coact (f p) x) := by
  obtain ⟨U, v, s, e, hs, rfl⟩ := a.coact_repr (f p) x
  rw [e]
  obtain ⟨_, _, u, hu, rfl⟩ := (f.overS U).exists_good v
  rw [f.gMap_germ_good _ hu]
  exact (f.pullSheets a).coact_good (f.pull_good hu hs) _
theorem sheets_gMap :
    (f.pullSheets (G.sheets A)).Map (G.sheets _) (fun _ => f.gMap) :=
  (Sheets.map_iff_coact ..).2 (by simp [f.coact_pull, f.dup_gMap])
theorem id_gMap (q : T.pt) (a : G A q) : (id T).gMap (p := q) a = a := by
  induction a using G.inductionOn with | _ U s x =>
  exact (id T).gMap_germ_good s (T.chart_good_id U) x
theorem comp_gMap (g : Geom R S) (p : R.pt) (a : G A (f (g p))) :
    (f.comp g).gMap (p := p) a = g.gMap (f.gMap a) := by
  induction a using G.inductionOn with | _ U s x =>
  rw [f.gMap_germ, g.gMap_map]
  exact congrArg (G.map (fun q => s (f (g q)))) (g.coact_pull (f.overS U) p x)
theorem gMap_one [∀ q, One (A q)] : f.gMap (p := p) (A := A) 1 = 1 :=
  f.gMap_global (fun _ => 1)
theorem gMap_mul [∀ q, Mul (A q)] (a b : G A (f p)) :
    f.gMap (a*b) = f.gMap a * f.gMap b :=
  f.gMap_map₂ (fun _ => (· * ·)) a b
theorem gMap_inv [∀ q, Inv (A q)] (a : G A (f p)) : f.gMap a⁻¹ = (f.gMap a)⁻¹ :=
  f.gMap_map (fun _ => Inv.inv) a
@[simp] theorem gMap_smul [∀ q, SMul (A q) (B q)] (a : G A (f p)) (b : G B (f p)) :
    f.gMap (a • b) = f.gMap a • f.gMap b :=
  f.gMap_map₂ (fun _ => (· • ·)) a b
variable {X : S.pt → Type*} {Y : S.pt → Type*}
def gOver (m : ∀ p, A (f p) → X p) (a : G A (f p)) : G X p :=
  G.map m (f.gMap a)
variable (m : ∀ p, A (f p) → X p)
theorem gOver_germ (s : T.Fam A U) (x : T.ptOver U (f p)) :
    f.gOver m (G.germ s x) =
    G.map (fun q y => m q (s (f q) y)) ((f.overS U).coact p x) := by
  rw [gOver, gMap_germ, G.map_map]
@[simp] theorem gOver_global (s : ∀ q, A q) :
    f.gOver m (G.global s (f p)) = G.global (fun q => m q (s (f q))) p := by
  simp [gOver]
theorem map_gOver (n : ∀ q, X q → Y q) (a : G A (f p)) :
    G.map n (f.gOver m a) = f.gOver (fun q x => n q (m q x)) a :=
  G.map_map ..
theorem gOver_map (k : ∀ q, B q → A q) (a : G B (f p)) :
    f.gOver m (G.map k a) = f.gOver (fun q x => m q (k (f q) x)) a := by
  simp [gOver, gMap_map, G.map_map]
@[simp] theorem extract_gOver (a : G A (f p)) : (f.gOver m a).extract = m p a.extract := by
  simp [gOver]
theorem dup_gOver (a : G A (f p)) :
    (f.gOver m a).dup = f.gOver (fun _ => f.gOver m) a.dup := by
  rw [gOver, G.dup_map, dup_gMap, G.map_map]; rfl
theorem sheets_gOver :
    (f.pullSheets (G.sheets A)).Map (G.sheets X) (fun _ => f.gOver m) :=
  (G.sheets_map m).comp f.sheets_gMap
theorem map_pull_iff_coact (a : Sheets A) (b : Sheets X) :
    (f.pullSheets a).Map b m ↔
    ∀ p x, b.coact p (m p x) = f.gOver m (a.coact (f p) x) := by
  rw [Sheets.map_iff_coact]
  simp [coact_pull, gOver]
theorem gOver_gOver {Z : R.pt → Type*} (g : Geom R S)
    (n : ∀ q, X (g q) → Z q) (p : R.pt) (a : G A (f (g p))) :
    g.gOver n (f.gOver m a) =
    (f.comp g).gOver (fun q x => n q (m (g q) x)) (p := p) a := by
  unfold gOver
  erw [gMap_map, G.map_map]
  exact congrArg _ (f.comp_gMap g p a).symm
theorem id_gOver (k : ∀ q, A q → B q) (p : T.pt) (a : G A p) :
    (id T).gOver (p := p) (A := A) k a = G.map k a :=
  congrArg _ (id_gMap p a)
theorem gOver_map₂ {Z : S.pt → Type*}
    (u : ∀ p, B (f p) → Y p) (v : ∀ p, C (f p) → Z p)
    (h : ∀ q, A q → B q → C q) (k : ∀ p, X p → Y p → Z p)
    (e : ∀ p x y, v p (h (f p) x y) = k p (m p x) (u p y))
    (a : G A (f p)) (b : G B (f p)) :
    f.gOver v (G.map₂ h a b) = G.map₂ k (f.gOver m a) (f.gOver u b) := by
  simp only [gOver, gMap_map₂, G.map_map₂, G.map₂_map_left, G.map₂_map_right, e]
@[simp] theorem gMap_zero [∀ q, Zero (A q)] : f.gMap (p := p) (A := A) 0 = 0 :=
  f.gMap_global (fun _ => 0)
@[simp] theorem gMap_add [∀ q, Add (A q)] (a b : G A (f p)) :
    f.gMap (a + b) = f.gMap a + f.gMap b :=
  f.gMap_map₂ (fun _ => (· + ·)) a b
@[simp] theorem gMap_neg [∀ q, Neg (A q)] (a : G A (f p)) : f.gMap (-a) = -(f.gMap a) :=
  f.gMap_map (fun _ => Neg.neg) a
def gOverAddHom [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) : G A (f p) →+ G X p where
  toFun := f.gOver (fun p => h p)
  map_zero' := by rw [← G.global_zero, gOver_global]; simp [G.global_zero]
  map_add' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· + ·)) (fun _ => (· + ·)) (fun p x y => map_add (h p) x y)
theorem gOverAddHom_apply [∀ q, AddZeroClass (A q)] [∀ p, AddZeroClass (X p)]
    (h : ∀ p, A (f p) →+ X p) (a : G A (f p)) :
    f.gOverAddHom h a = f.gOver (fun p => h p) a := rfl
def gOverMulHom [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) : G A (f p) →* G X p where
  toFun := f.gOver (fun p => h p)
  map_one' := by rw [← G.global_one, gOver_global]; simp [G.global_one]
  map_mul' := f.gOver_map₂ (fun p => h p) (fun p => h p) (fun p => h p)
    (fun _ => (· * ·)) (fun _ => (· * ·)) (fun p x y => map_mul (h p) x y)
theorem gOverMulHom_apply [∀ q, MulOneClass (A q)] [∀ p, MulOneClass (X p)]
    (h : ∀ p, A (f p) →* X p) (a : G A (f p)) :
    f.gOverMulHom h a = f.gOver (fun p => h p) a := rfl
def gOverRingHom [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) : G A (f p) →+* G X p where
  __ := f.gOverMulHom (fun p => (h p).toMonoidHom)
  __ := f.gOverAddHom (fun p => (h p).toAddMonoidHom)
theorem gOverRingHom_apply [∀ q, Semiring (A q)] [∀ p, Semiring (X p)]
    (h : ∀ p, A (f p) →+* X p) (a : G A (f p)) :
    f.gOverRingHom h a = f.gOver (fun p => h p) a := rfl
end Geom
@[simp] theorem Sheets.coact_const (S : Site) {X : Type*} (p : S.pt) (x : X) :
    (Sheets.const S X).coact p x = G.global (fun _ => x) p :=
  (Sheets.global_const S x).coact p
@[simp] theorem Site.coact_chart (S : Site) {U : S.Obj} (p : S.pt) (x : S.ptOver U p) :
    (S.chart U).coact p x = G.germ (fun _ y => y) x :=
  (S.chart U).coact_good (S.chart_good_id U) x
end OAI361461
end
section
section
noncomputable section
namespace OAI361461.Sheets
open CategoryTheory
variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}
def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))
theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp
def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩
def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))
theorem Open.map_val (hp : a.Open P) : hp.sub.Map a (fun _ => Subtype.val) :=
  fun _ _ h => h
end OAI361461.Sheets
end
end
end
section
section
namespace OAI361461.Sheets
open CategoryTheory
variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}
theorem Map.local_lift (hf : a.Map b f)
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s)
    {p : S.pt} {x : S.ptOver U p} {v : A p} (h : f p v = s p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧ t p y = v ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y h
  exact ⟨W, z, (j ≫ i), S.map_comp .., _, ht.res j, rfl, by simpa using e⟩
theorem Map.local_surj (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {U : S.Obj} {s : S.Fam B U} (hs : b.Good s) {p : S.pt} (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t : S.Fam A V, a.Good t ∧
        ∀ q z, f q (t q z) = s q (S.map i q z) := by
  obtain ⟨v, hv⟩ := hsurj p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, -, e⟩ := hf.local_lift hs hv
  exact ⟨V, y, i, rfl, t, ht, e⟩
theorem Map.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {g : ∀ p, B p → C p} (h : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  exact ⟨V, y, i, rfl, (h ht).congr (fun q z => congrArg (g q) (e q z))⟩
theorem Map₂.of_surjective (hf : a.Map b f) (hsurj : ∀ p, Function.Surjective (f p))
    {f' : ∀ p, A' p → B' p} (hf' : a'.Map b' f') (hsurj' : ∀ p, Function.Surjective (f' p))
    {g : ∀ p, B p → B' p → C p}
    (h : a.Map₂ a' c (fun p x y => g p (f p x) (f' p y))) :
    b.Map₂ b' c g := by
  intro U s s' hs hs'
  refine c.locality fun p x => ?_
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := hf.local_surj hsurj hs x
  obtain ⟨W, z, j, rfl, t', ht', e'⟩ := hf'.local_surj hsurj' (hs'.res i) y
  exact ⟨W, z, (j ≫ i), S.map_comp .., (h (ht.res j) ht').congr (fun q z => by
    simp only [e, e', S.map_comp])⟩
theorem Map.additive_of_surjective [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)]
    [ha : a.Additive] (f : ∀ p, A p →+ B p) (hf : a.Map b (fun p => f p))
    (hsurj : ∀ p, Function.Surjective (f p)) : b.Additive where
  zero U := (hf (ha.zero U)).congr fun _ _ => map_zero _
  add := Map₂.of_surjective hf hsurj hf hsurj
    (fun _ _ _ hs ht => (hf (ha.add hs ht)).congr fun _ _ => map_add _ _ _)
  neg := Map.of_surjective hf hsurj
    (fun _ _ hs => (hf (ha.neg hs)).congr fun _ _ => map_neg _ _)
def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))
theorem Map.kernelPairOpen (hf : a.Map b f) : a.KernelPairOpen f :=
  fun _ _ _ hs ht _ x h => b.local_eq (hf hs) (hf ht) x h
def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x
def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate
theorem map_quotient (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    a.Map (a.quotient f hf hsurj) f :=
  fun _ _ hs => (a.quotientBasis f hf hsurj).good ⟨_, hs, rfl⟩
theorem quotient_eq_of_map (hf : a.KernelPairOpen f)
    (hsurj : ∀ p, Function.Surjective (f p)) (h : a.Map b f) :
    a.quotient f hf hsurj = b :=
  eq_of_le (Map.of_surjective (map_quotient hf hsurj) hsurj h)
end OAI361461.Sheets
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory Topology
variable {S : Site} {p q r : S.pt}
namespace Site
namespace FPath
local instance (a b : ℕ) : TopologicalSpace (Fin a ≃ Fin b) := ⊥
local instance (a b : ℕ) : DiscreteTopology (Fin a ≃ Fin b) := ⟨rfl⟩
abbrev Space (p q : S.pt) := ∀ t : FTest S, t.obj p ≃ t.obj q
structure Condition (S : Site) where
  a : FTest S
  b : FTest S
  f : a.sheets.Hom b.sheets
namespace Condition
def Holds (c : Condition S) (g : Space p q) : Prop :=
  ∀ i, g c.b (c.f p i) = c.f q (g c.a i)
theorem Holds.trans {c : Condition S} {g : Space p q} {h : Space q r}
    (hg : c.Holds g) (hh : c.Holds h) :
    c.Holds (fun t => (g t).trans (h t)) := by
  intro i; unfold Holds at hg hh; simp only [Equiv.trans_apply, hg, hh]
theorem Holds.symm {c : Condition S} {g : Space p q} (hg : c.Holds g) :
    c.Holds (fun t => (g t).symm) := by
  intro i; dsimp; rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]
theorem holds (c : Condition S) (g : S.FPath p q) : c.Holds g.test :=
  g.natural c.f
theorem closed (c : Condition S) : IsClosed {g : Space p q | c.Holds g} :=
  have h : Continuous (fun g : Space p q => (g c.a, g c.b)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  (isClosed_discrete {z : (c.a.obj p ≃ c.a.obj q) × (c.b.obj p ≃ c.b.obj q) |
    ∀ i, z.2 (c.f p i) = c.f q (z.1 i)}).preimage h
end Condition
theorem mem_range_test (g : Space p q) : g ∈ Set.range test ↔ ∀ c : Condition S, c.Holds g := by
  constructor
  · rintro ⟨h, rfl⟩ c; exact c.holds h
  · intro h
    exact ⟨⟨g, fun {t u} f => h ⟨t, u, f⟩⟩, rfl⟩
instance : TopologicalSpace (S.FPath p q) :=
  .induced test inferInstance
theorem closedEmbedding_test : IsClosedEmbedding (test : S.FPath p q → _) :=
  ⟨⟨⟨rfl⟩, fun _ _ e => test_ext (congr_fun e)⟩, by
    rw [show Set.range test = {g : Space p q | ∀ c : Condition S, c.Holds g} from
      Set.ext mem_range_test, Set.ofPred_forall]; exact isClosed_iInter Condition.closed⟩
instance : CompactSpace (S.FPath p q) := closedEmbedding_test.compactSpace
instance : T2Space (S.FPath p q) := closedEmbedding_test.isEmbedding.t2Space
theorem locallyConstant_test (t : FTest S) : IsLocallyConstant (fun g : S.FPath p q => g.test t) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply _).comp closedEmbedding_test.continuous)
theorem continuous_of_test {X : Type*} [TopologicalSpace X] {f : X → S.FPath p q}
    (h : ∀ t, IsLocallyConstant fun x => (f x).test t) : Continuous f :=
  closedEmbedding_test.isInducing.continuous_iff.mpr
    (continuous_pi fun t => (h t).continuous)
theorem locallyConstant_tr {A : S.pt → Type*} {a : Sheets A} (ha : a.Lisse) :
    IsLocallyConstant (fun g : S.FPath p q => g.tr ha) :=
  (locallyConstant_test ha.model.test).comp fun e =>
    (ha.model.equiv p).trans (e.trans (ha.model.equiv q).symm)
theorem continuous_symm : Continuous (FPath.symm : S.FPath p q → _) :=
  continuous_of_test fun t => (locallyConstant_test t).comp Equiv.symm
theorem continuous_trans :
    Continuous (fun z : S.FPath p q × S.FPath q r => z.1.trans z.2) :=
  continuous_of_test fun t =>
    (((locallyConstant_test t).comp_continuous continuous_fst).prodMk
      ((locallyConstant_test t).comp_continuous continuous_snd)).comp fun z => z.1.trans z.2
instance : IsTopologicalGroup (S.FPath p p) where
  continuous_inv := continuous_symm
  continuous_mul := continuous_trans.comp continuous_swap
theorem _root_.OAI361461.Geom.continuous_sendPath {T : Site} (f : Geom S T) :
    Continuous (f.sendPath : S.FPath p q → _) :=
  continuous_of_test fun t => locallyConstant_tr (t.lisse.pull f)
theorem finite_control {U : Set (Space p q)} (ho : IsOpen U)
    (h : ∀ g : S.FPath p q, g.test ∈ U) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) → g ∈ U := by
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    _ Condition.closed (by
      rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_left]
      intro g hg hc
      obtain ⟨k, rfl⟩ := (mem_range_test _).mpr (Set.mem_iInter.mp hc)
      exact hg (h k))
  exact ⟨s, fun g hg => by
    by_contra hn
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hs) hn (Set.mem_iInter₂.mpr hg)⟩
theorem finite_control_test (p q : S.pt) (ts : Finset (FTest S)) :
    ∃ s : Finset (Condition S), ∀ g : Space p q, (∀ c ∈ s, c.Holds g) →
      ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t := by
  refine finite_control (U := {g | ∃ k : S.FPath p q, ∀ t ∈ ts, g t = k.test t})
    ?_ (fun k => ⟨k, fun _ _ => rfl⟩)
  rw [Set.ofPred_exists]
  refine isOpen_iUnion fun k => ?_
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun _ _ =>
    (isOpen_discrete {_}).preimage (continuous_apply _)
open Sheets
theorem nonempty_space (h : S.Preconnected) (p q : S.pt) : Nonempty (Space p q) := by
  refine Classical.nonempty_pi.mpr fun t => ?_
  let P r := Nonempty (t.obj p ≃ t.obj r)
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, e, -⟩ := t.isLocal.frame r
    exact ⟨U, x, fun _ y => ⟨Nonempty.map (·.trans (e _ y)), Nonempty.map (·.trans (e _ y).symm)⟩⟩
  exact (h this p q).mp ⟨.refl _⟩
theorem partial_frames (h : S.Preconnected) (p : S.pt)
    (s : Finset (Condition S)) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (_ : S.ptOver U p) (g : ∀ q, S.ptOver U q → Space p q),
      (∀ q y, ∀ c ∈ s, c.Holds (g q y)) ∧
      (∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => g q y t i)) := by
  classical
  let js := (s.image Condition.a ∪ s.image Condition.b) ∪ ts
  obtain ⟨U, x, e, he⟩ := family_frame (fun t : js => t.val.isLocal) p
  let g (q) (y : S.ptOver U q) : Space p q :=
    fun t => if ht : t ∈ js then e ⟨t, ht⟩ q y else (nonempty_space h p q).some t
  have hg (t : FTest S) (ht : t ∈ js) i :
      t.sheets.Good (fun q y => g q y t i) := by
    simpa only [g, dif_pos ht] using (e ⟨t, ht⟩).good i
  have : Near x (fun q y => ∀ c : s, c.val.Holds (g q y)) := by
    apply Near.all
    rintro ⟨c, hc⟩
    have ha : c.a ∈ js := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    have hb : c.b ∈ js := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
    show Near x (fun q y => ∀ _, _)
    apply Near.all
    intro i
    exact (hg _ hb _).near_eq (c.f.map (hg _ ha i)) (by simp [g, ha, hb, he])
  obtain ⟨V, y, f, -, h'⟩ := this
  exact ⟨V, y, fun q z => g q (S.map f q z), fun q z c hc => h' q z ⟨c, hc⟩,
    fun _ ht i => (hg _ (Finset.mem_union_right _ ht) i).res f⟩
theorem nonempty (h : S.Preconnected) (p q : S.pt) : Nonempty (S.FPath p q) := by
  obtain ⟨s, hs⟩ := finite_control_test p q ∅
  let P r := ∃ g : Space p r, ∀ c ∈ s, c.Holds g
  have : S.Clopen P := fun r => by
    obtain ⟨U, x, g, hg, -⟩ := partial_frames h r s ∅
    exact ⟨U, x, fun u y =>
      ⟨fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc)⟩,
       fun ⟨_, hk⟩ => ⟨_, fun c hc => (hk c hc).trans (hg u y c hc).symm⟩⟩⟩
  obtain ⟨g, hg⟩ := (h this p q).mp ⟨fun _ => .refl _, fun _ _ _ => rfl⟩
  exact (hs g hg).nonempty
theorem frames (h : S.Preconnected) (p : S.pt) (ts : Finset (FTest S)) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (k : ∀ q, S.ptOver U q → S.FPath p q),
      k p x = .refl p ∧
      ∀ t ∈ ts, ∀ i, t.sheets.Good (fun q y => (k q y).test t i) := by
  obtain ⟨s, hs⟩ := finite_control_test p p ts
  obtain ⟨U, x, g, hc, hg⟩ := partial_frames h p s ts
  have (q) (y : S.ptOver U q) : ∃ k : S.FPath p q, ∀ t ∈ ts, k.test t = g q y t := by
    obtain ⟨l⟩ := nonempty h p q
    obtain ⟨k, hk⟩ := hs _ fun c hcs => (hc q y c hcs).trans (c.holds l.symm)
    exact ⟨k.trans l, fun t ht => by
      simp [FPath.trans, ← hk t ht, FPath.symm, Equiv.trans_assoc]⟩
  choose k hk using this
  exact ⟨U, x, fun q y => (k p x).symm.trans (k q y), symm_trans _,
    fun t ht i => (hg t ht ((k p x).symm.test t i)).congr
      (fun q y => by simp [FPath.trans, hk q y t ht])⟩
structure Web (p : S.pt) where
  U : S.Obj
  x : S.ptOver U p
  path (q : S.pt) (y : S.ptOver U q) : S.FPath p q
  here : path p x = .refl p
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
def Web.Frames (w : Web p) (ha : a.Lisse) :=
  ∀ i, a.Good (fun q y => (w.path q y).tr ha i)
theorem Web.frames_of_test (w : Web p) (ha : a.Lisse)
    (hw : ∀ j, ha.model.test.sheets.Good (fun q y => (w.path q y).test ha.model.test j)) :
    w.Frames ha :=
  fun i => ha.model.from_map (hw (ha.model.equiv p i))
theorem frame (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) : ∃ w : Web p, w.Frames ha := by
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem frame_pair (h : S.Preconnected) (p : S.pt) (ha : a.Lisse) (hb : b.Lisse) :
    ∃ w : Web p, w.Frames ha ∧ w.Frames hb := by
  classical
  obtain ⟨U, x, k, e, hk⟩ := frames h p {ha.model.test, hb.model.test}
  exact ⟨⟨U, x, k, e⟩, Web.frames_of_test _ _ (hk _ (by simp)),
    Web.frames_of_test _ _ (hk _ (by simp))⟩
theorem Web.Frames.local_move {w : Web p} {ha : a.Lisse} (hw : w.Frames ha)
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) :
    ∃ (V : S.Obj) (z : S.ptOver V p) (f : V ⟶ w.U) (g : V ⟶ U),
      S.map g p z = y ∧ S.map f p z = w.x ∧
      ∀ q t, (w.path q (S.map f q t)).tr ha (s p y) = s q (S.map g q t) := by
  obtain ⟨V, z, f, g, hz, hz'⟩ := S.refine_pair w.x y
  obtain ⟨W, v, i, rfl, hi⟩ := a.local_eq ((hw (s p y)).res f) (hs.res g) z
    (by simp [hz, hz', w.here])
  exact ⟨W, v, (i ≫ f), (i ≫ g), by simpa, by simpa, by simpa⟩
theorem map_of_tr (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f : ∀ p, A p → B p}
    (hf : ∀ p q (k : S.FPath p q) i, k.tr hb (f p i) = f q (k.tr ha i)) :
    a.Map b f :=
  fun _ s hs => b.locality fun p y => by
    obtain ⟨w, wa, wb⟩ := frame_pair h p ha hb
    obtain ⟨V, z, g, l, hz, -, e⟩ := wa.local_move hs y
    exact ⟨V, z, l, hz, ((wb (f p (s p y))).res g).congr fun q t => by rw [hf, e]⟩
theorem exists_map (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    (f : A p → B p) (hf : ∀ k : S.FPath p p, ∀ i, k.tr hb (f i) = f (k.tr ha i)) :
    ∃ g : ∀ p, A p → B p, a.Map b g ∧ g p = f := by
  let k := fun q => (nonempty h p q).some
  let g q v := (k q).tr hb (f (((k q).tr ha).symm v))
  have e (q) (l : S.FPath p q) (i) : g q (l.tr ha i) = l.tr hb (f i) := by
    apply ((k q).tr hb).symm.injective
    simpa [g] using (hf (l.trans (k q).symm) i).symm
  refine ⟨g, map_of_tr h ha hb fun q r l v => ?_,
    funext fun i => by simpa using e p (.refl _) i⟩
  obtain ⟨i, rfl⟩ := ((k q).tr ha).surjective v
  rw [e]
  simpa using (e r ((k q).trans l) i).symm
theorem map_unique (h : S.Preconnected) (ha : a.Lisse) (hb : b.Lisse)
    {f g : ∀ p, A p → B p} (hf : a.Map b f) (hg : a.Map b g) (hfg : f p = g p) :
    f = g := by
  funext q v
  obtain ⟨k⟩ := nonempty h p q
  obtain ⟨i, rfl⟩ := (k.tr ha).surjective v
  rw [← k.tr_map ha hb hf, hfg, k.tr_map ha hb hg]
theorem global_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {s : ∀ p, A p} (hs : ∀ p q (k : S.FPath p q), k.tr ha (s p) = s q) :
    a.Global s :=
  (map_of_tr h (lisse_const S Unit) ha (f := fun p _ => s p)
    (fun p q k _ => hs p q k)).global (global_const S ())
theorem global_of_fixed (h : S.Preconnected) (ha : a.Lisse)
    (v : A p) (hv : ∀ k : S.FPath p p, k.tr ha v = v) :
    ∃ s, a.Global s ∧ s p = v := by
  obtain ⟨_, hm, he⟩ := exists_map (p := p) h (lisse_const S Unit) ha (fun _ => v) (fun k _ => hv k)
  exact ⟨_, hm.global (global_const S ()), congr_fun he ()⟩
def action (ha : a.Lisse) (p : S.pt) : S.FPath p p →* Equiv.Perm (A p) where
  toFun k := k.tr ha
  map_one' := tr_refl p ha
  map_mul' k l := tr_trans l k ha
theorem locallyConstant_action (ha : a.Lisse) (p : S.pt) : IsLocallyConstant (action ha p) :=
  locallyConstant_tr ha
theorem nhds_basis {U : Set (S.FPath p q)} (k : S.FPath p q) (hU : U ∈ 𝓝 k) :
    ∃ (t : FTest S) (v : t.obj p), ∀ l : S.FPath p q,
      l.tr t.lisse v = k.tr t.lisse v → l ∈ U := by
  obtain ⟨V, hv, ho, hk⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨I, u, hu, hw⟩ := isOpen_pi_iff.mp hw k.test hk
  let J := Σ t : I, t.val.obj p
  let d := fun j : J => j.1.val
  let c := pi fun j => (d j).sheets
  have hc : c.Lisse := Lisse.pi fun j => (d j).lisse
  let v := fun j : J => j.2
  refine ⟨hc.model.test, hc.model.equiv p v, fun l hl => hv (hw fun t ht => ?_)⟩
  rw [tr_map l hc _ hc.model.to_map, tr_map k hc _ hc.model.to_map] at hl
  have e := (hc.model.equiv q).injective hl
  suffices l.test t = k.test t from this.symm ▸ (hu t ht).2
  rw [tr_pi l (fun j => (d j).lisse), tr_pi k (fun j => (d j).lisse)] at e
  ext i : 1
  simpa [d, v, tr_test] using congr_fun e ⟨⟨t, ht⟩, i⟩
theorem near_of_tr (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i))
    {U : S.Obj} {s : S.Fam A U} (hs : a.Good s) (y : S.ptOver U p) (hy : P p (s p y)) :
    Near y (fun q z => P q (s q z)) := by
  obtain ⟨w, hw⟩ := frame h p ha
  obtain ⟨V, v, f, g, ev, -, hh⟩ := hw.local_move hs y
  exact ⟨V, v, g, ev,
    fun q z => by dsimp; exact (hh q z) ▸ hP p q (w.path q _) _ hy⟩
theorem exists_lisse_sub (h : S.Preconnected) (ha : a.Lisse)
    {P : ∀ p, A p → Prop}
    (hP : ∀ p q (k : S.FPath p q) i, P p i → P q (k.tr ha i)) :
    ∃ b : Sheets (fun p => Subtype (P p)), b.Lisse ∧ b.Map a (fun _ => Subtype.val) := by
  have ho : a.Open P := fun _ _ hs _ => near_of_tr h ha hP hs
  have iff (p q) (k : S.FPath p q) (i) : P p i ↔ P q (k.tr ha i) :=
    ⟨hP p q k i, fun hi => by simpa using hP q p k.symm _ hi⟩
  have := ha.finite
  refine ⟨ho.sub, ⟨fun p => ?_, fun _ => inferInstance⟩, ho.map_val⟩
  obtain ⟨w, hw⟩ := frame h p ha
  exact ⟨w.U, w.x, fun q y => ((w.path q y).tr ha).subtypeEquiv (iff p q _),
    fun i => hw i.val⟩
theorem exists_lisse_quotient (h : S.Preconnected) (ha : a.Lisse)
    (f : ∀ p, A p → B p) (hf : ∀ p, Function.Surjective (f p))
    (tr' : ∀ {p q}, S.FPath p q → B p ≃ B q)
    (he : ∀ p q (k : S.FPath p q) i, f q (k.tr ha i) = tr' k (f p i)) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, a.Map b f ∧
      ∀ p q (k : S.FPath p q), k.tr hb = tr' k := by
  have hop : a.KernelPairOpen f := fun _ _ _ hs ht _ y hy =>
    near_of_tr h (ha.prod ha) (P := fun p z => f p z.1 = f p z.2) (by
      intro p q k i hi
      rw [tr_prod k ha ha]
      change f q (k.tr ha _) = f q (k.tr ha _)
      rw [he, he, hi]) (hs.pair ht) y hy
  let b := a.quotient f hop hf
  have hm : a.Map b f := map_quotient hop hf
  have := ha.finite
  have hb : b.Lisse := by
    refine ⟨fun p => ?_, fun q => Finite.of_surjective _ (hf q)⟩
    obtain ⟨w, hw⟩ := frame h p ha
    refine ⟨w.U, w.x, fun q y => tr' (w.path q y), fun i => ?_⟩
    obtain ⟨v, rfl⟩ := hf p i
    exact (hm (hw v)).congr fun q y => he ..
  exact ⟨b, hb, hm, fun p q k => by
    ext v
    obtain ⟨i, rfl⟩ := hf p v
    rw [tr_map k ha hb hm, he]⟩
theorem realize_tr (h : S.Preconnected) (p : S.pt) [Finite (B p)]
    (tr' : ∀ {q r}, S.FPath q r → B q ≃ B r)
    (hid : ∀ q, tr' (.refl q) = .refl _)
    (ht : ∀ q r s (k : S.FPath q r) (l : S.FPath r s),
      tr' (k.trans l) = (tr' k).trans (tr' l))
    (hc : IsLocallyConstant fun k : S.FPath p p => tr' k) :
    ∃ b : Sheets B, ∃ hb : b.Lisse, ∀ q r (k : S.FPath q r), k.tr hb = tr' k := by
  obtain ⟨t, v, hv⟩ := nhds_basis (.refl p) ((hc {Equiv.refl _}).mem_nhds (hid p))
  have key (q) (k l : S.FPath p q) (e : k.tr t.lisse v = l.tr t.lisse v) :
      tr' k = tr' l := by
    have e' : tr' (k.trans l.symm) = Equiv.refl _ := hv _ (by simp [e])
    calc tr' k
        _ = tr' ((k.trans l.symm).trans l) := by simp [trans_assoc]
        _ = tr' l := by rw [ht, e', Equiv.refl_trans]
  let P q (i : t.obj q) := ∃ k : S.FPath p q, k.tr t.lisse v = i
  obtain ⟨o, ho, hm⟩ := exists_lisse_sub h t.lisse (P := P) (by
    rintro q r l i ⟨k, rfl⟩
    exact ⟨k.trans l, by simp⟩)
  choose k hk using (fun q (i : Subtype (P q)) => show ∃ _, _ from i.property)
  let f q (z : Subtype (P q) × B p) := tr' (k q z.1) z.2
  have hf (q) : Function.Surjective (f q) := by
    obtain ⟨l⟩ := nonempty h p q
    let i : Subtype (P q) := ⟨_, l, rfl⟩
    exact fun b => ⟨(i, _), (tr' (k q i)).apply_symm_apply b⟩
  obtain ⟨b, hb, -, e⟩ := exists_lisse_quotient h (ho.prod (lisse_const S (B p))) f hf tr' (by
    intro q r l z
    rw [tr_prod l ho (lisse_const S (B p)), tr_const]
    have : tr' (k r (l.tr ho z.1)) = tr' ((k q z.1).trans l) :=
      key r _ _ (by rw [hk, tr_trans, Equiv.trans_apply, hk]; exact (l.tr_map ho _ hm _).symm)
    rw [ht] at this
    exact DFunLike.congr_fun this z.2)
  exact ⟨b, hb, e⟩
theorem realize (h : S.Preconnected) {I : Type*} [Finite I]
    (act : S.FPath p p →* Equiv.Perm I) (hc : IsLocallyConstant act) :
    ∃ b : Sheets (fun _ : S.pt => I), ∃ hb : b.Lisse, ∀ k : S.FPath p p, k.tr hb = act k := by
  let r q := (nonempty h p q).some
  let l q := (r p).symm.trans (r q)
  let close {q s} (k : S.FPath q s) := (l q).trans (k.trans (l s).symm)
  have ce (k : S.FPath p p) : close k = k := by simp [close, l]; exact trans_refl k
  obtain ⟨b, hb, e⟩ := realize_tr h p (B := fun _ => I) (fun k => act (close k))
    (fun q => by simp [close]; exact map_one act)
    (fun q r s k g => by
      have : close (k.trans g) = close g * close k := by
        simp only [mul_def, close, trans_assoc]
        rw [← trans_assoc (l r).symm, symm_trans, refl_trans]
      rw [this, map_mul]; rfl)
    (by simpa only [ce])
  exact ⟨b, hb, fun k => by rw [e, ce]⟩
theorem mem_closure_of_fixed (h : S.Preconnected) (H : Subgroup (S.FPath p p)) (k : S.FPath p p)
    (hk : ∀ (A : S.pt → Type) (a : Sheets A) (ha : a.Lisse) (v : A p),
      (∀ g ∈ H, g.tr ha v = v) → k.tr ha v = v) :
    k ∈ closure (H : Set (S.FPath p p)) := by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨t, v, hv⟩ := nhds_basis k hU
  let orbit (i : t.obj p) := ∃ l ∈ H, l.tr t.lisse v = i
  let act : S.FPath p p →* Equiv.Perm (t.obj p → Prop) :=
    { toFun := fun g => Equiv.arrowCongr (g.tr t.lisse) (.refl _)
      map_one' := by rw [one_def, tr_refl]; rfl
      map_mul' := by intros; rw [mul_def, tr_trans]; rfl }
  obtain ⟨b, hb, he⟩ := realize h act ((locallyConstant_tr t.lisse).comp
    fun e => Equiv.arrowCongr e (.refl _))
  have iff (g : S.FPath p p) :
      g.tr hb orbit = orbit ↔ ∀ i, orbit i ↔ orbit (g.tr t.lisse i) := by
    rw [he, funext_iff, ← (g.tr t.lisse).forall_congr_right]
    simp [act]
  have inv (g) (hg : g ∈ H) (i) (hi : orbit i) : orbit (tr g t.lisse i) := by
    obtain ⟨l, hl, rfl⟩ := hi
    exact ⟨g * l, H.mul_mem hg hl, by simp [mul_def]⟩
  have e := hk _ b hb orbit (fun g hg => (iff _).mpr fun i =>
    ⟨inv g hg i, fun hi => by simpa [inv_def] using inv _ (H.inv_mem hg) _ hi⟩)
  obtain ⟨g, hg, he⟩ := ((iff _).mp e v).mp ⟨1, H.one_mem, by simp [one_def]⟩
  exact ⟨g, hv g he, hg⟩
end FPath
end Site
end OAI361461
end
end
end
section
section
namespace OAI361461
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {Z : ι → C} {X : C} {P : MorphismProperty C}
structure OverPoint (Z : ι → C) (X : C) where
  idx : ι
  hom : Z idx ⟶ X
structure OverChart (P : MorphismProperty C) (X : C) where
  left : C
  hom : left ⟶ X
  prop : P hom
namespace OverChart
structure Hom (U V : OverChart P X) where
  left : U.left ⟶ V.left
  w : (left ≫ V.hom) = U.hom
theorem _root_.OAI361461.OverChart.Hom.ext.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI361461.OverChart.{_su0} P X} {x y : OAI361461.OverChart.Hom.{_su0} U V} : Eq.{1} (OAI361461.OverChart.Hom.left.{_su0} x) (OAI361461.OverChart.Hom.left.{_su0} y) → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI361461.OverChart.Hom.ext_iff.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI361461.OverChart.{_su0} P X} {x y : OAI361461.OverChart.Hom.{_su0} U V} : Eq.{1} x y ↔ Eq.{1} (OAI361461.OverChart.Hom.left.{_su0} x) (OAI361461.OverChart.Hom.left.{_su0} y) := by cases x; cases y; simp
instance : Category (OverChart P X) where
  Hom := Hom
  id U := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨(f.left ≫ g.left), by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
@[simp] theorem id_left (U : OverChart P X) : Hom.left (𝟙 U) = 𝟙 _ := rfl
@[simp] theorem comp_left {U V W : OverChart P X} (f : U ⟶ V) (g : V ⟶ W) :
    ((f ≫ g)).left = (f.left ≫ g.left) := rfl
theorem ext {U V : OverChart P X} (f g : U ⟶ V) (h : f.left = g.left) : f = g :=
  Hom.ext h
@[simp] theorem _simp_43aa_w_1.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI361461.OverChart.{_su0} P X} (self : OAI361461.OverChart.Hom.{_su0} U V), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverChart.Hom.left.{_su0} self) (OAI361461.OverChart.hom.{_su0} V)) (OAI361461.OverChart.hom.{_su0} U) := @_root_.OAI361461.OverChart.Hom.w.{_su0}
@[simp] theorem Hom.w_assoc.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI361461.OverChart.{_su0} P X} (self : OAI361461.OverChart.Hom.{_su0} U V) {Z : C} (h : Quiver.Hom.{0, _su0} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverChart.Hom.left.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverChart.hom.{_su0} V) h)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverChart.hom.{_su0} U) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverChart.Hom.w]
end OverChart
namespace OverPoint
abbrev push {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) : OverPoint Z Y :=
  ⟨p.idx, (p.hom ≫ f)⟩
@[simp] theorem _root_.OAI361461.OverPoint.push_idx.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} (p : OAI361461.OverPoint.{_su0} Z X) (f : Quiver.Hom.{0, _su0} X Y), Eq.{_su0 + 1} (OAI361461.OverPoint.idx.{_su0} (OAI361461.OverPoint.push.{_su0} p f)) (OAI361461.OverPoint.idx.{_su0} p) := by intros; rfl
@[simp] theorem _root_.OAI361461.OverPoint.push_hom.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} (p : OAI361461.OverPoint.{_su0} Z X) (f : Quiver.Hom.{0, _su0} X Y), Eq.{1} (OAI361461.OverPoint.hom.{_su0} (OAI361461.OverPoint.push.{_su0} p f)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverPoint.hom.{_su0} p) f) := by intros; rfl
@[simp] theorem push_id (p : OverPoint Z X) : p.push (𝟙 _) = p := by
  simp [push]
@[simp] theorem push_comp (p : OverPoint Z X) {Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    p.push ((f ≫ g)) = (p.push f).push g := by
  simp [push]
structure Lift {Y : C} (p : OverPoint Z X) (f : Y ⟶ X) where
  hom : Z p.idx ⟶ Y
  fac : (hom ≫ f) = p.hom
theorem _root_.OAI361461.OverPoint.Lift.ext_iff.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI361461.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} {x y : OAI361461.OverPoint.Lift.{_su0} p f} : Eq.{1} x y ↔ Eq.{1} (OAI361461.OverPoint.Lift.hom.{_su0} x) (OAI361461.OverPoint.Lift.hom.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI361461.OverPoint.Lift.ext.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI361461.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} {x y : OAI361461.OverPoint.Lift.{_su0} p f} : Eq.{1} (OAI361461.OverPoint.Lift.hom.{_su0} x) (OAI361461.OverPoint.Lift.hom.{_su0} y) → Eq.{1} x y := by cases x; cases y; intros; simp_all
@[simp] theorem _simp_43aa_fac_2.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI361461.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} (self : OAI361461.OverPoint.Lift.{_su0} p f), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverPoint.Lift.hom.{_su0} self) f) (OAI361461.OverPoint.hom.{_su0} p) := @_root_.OAI361461.OverPoint.Lift.fac.{_su0}
@[simp] theorem Lift.fac_assoc.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI361461.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} (self : OAI361461.OverPoint.Lift.{_su0} p f) {Z_1 : C} (h : Quiver.Hom.{0, _su0} X Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverPoint.Lift.hom.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0, _su0} f h)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI361461.OverPoint.hom.{_su0} p) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.Lift.fac]
def Lift.res {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom) (f : U ⟶ V) :
    p.Lift V.hom :=
  ⟨(x.hom ≫ f.left), by simp⟩
end OverPoint
variable [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P]
theorem OverPoint.refineEqual {U V : OverChart P X} (f g : U ⟶ V) {p : OverPoint Z X}
    (x : p.Lift U.hom) (h : x.res f = x.res g) :
    ∃ (W : OverChart P X) (z : p.Lift W.hom) (i : W ⟶ U),
      z.res i = x ∧ (i ≫ f) = (i ≫ g) := by
  let d : _ ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  have hd : P d := by
    apply P.of_postcomp (W' := P) d (pullback.fst _ _)
      (MorphismProperty.pullback_fst _ _ V.prop)
    simpa [d, pullback.lift_fst] using P.id_mem V.left
  let a := pullback.lift f.left g.left (f.w.trans g.w.symm)
  let W : OverChart P X :=
    ⟨_, (pullback.fst a d ≫ U.hom),
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hd) U.prop⟩
  let i : W ⟶ U := ⟨pullback.fst a d, rfl⟩
  have hx : (x.hom ≫ a) = (((x.hom ≫ f.left)) ≫ d) := by
    apply pullback.hom_ext
    · simp [a,d, pullback.lift_fst]
    · simp [a,d, pullback.lift_snd]
      exact congrArg OverPoint.Lift.hom h.symm
  refine ⟨W, ⟨pullback.lift _ _ hx,
    by simp [W, pullback.lift_fst_assoc]⟩, i, OverPoint.Lift.ext (pullback.lift_fst ..), OverChart.ext _ _ ?_⟩
  change (pullback.fst a d ≫ f.left) = (_ ≫ g.left)
  trans pullback.snd a d
  · simpa [a,d,pullback.lift_fst] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.fst _ _))
  · symm
    simpa [a,d,pullback.lift_snd] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.snd _ _))
abbrev OverSite (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (Z : ι → C) (X : C) : Site where
  Obj := OverChart P X
  pt := OverPoint Z X
  ptOver U p := p.Lift U.hom
  map f _ x := x.res f
  map_id _ _ := OverPoint.Lift.ext (Category.comp_id _)
  map_comp f g _ _ := OverPoint.Lift.ext (Category.assoc _ f.left g.left).symm
  inhabited p := ⟨⟨X, 𝟙 _, P.id_mem _⟩, ⟨⟨p.hom, Category.comp_id _⟩⟩⟩
  refine_pair {p U V} x y := by
    let W : OverChart P X :=
      ⟨_, (pullback.fst U.hom V.hom ≫ U.hom),
        P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ V.prop) U.prop⟩
    exact ⟨W, ⟨pullback.lift x.hom y.hom (x.fac.trans y.fac.symm), by simp [W, pullback.lift_fst_assoc]⟩,
      ⟨pullback.fst .., rfl⟩, ⟨pullback.snd .., pullback.condition.symm⟩,
      OverPoint.Lift.ext (pullback.lift_fst ..), OverPoint.Lift.ext (pullback.lift_snd ..)⟩
  refine_eq f g _ x h := OverPoint.refineEqual f g x h
end OAI361461
end
end
section
section
noncomputable section
open CategoryTheory
namespace OAI361461.OverPoint
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}
variable (x : OverPoint A X)
theorem push_eq_iff (f g : X ⟶ Y) :
    x.push f = x.push g ↔ (x.hom ≫ f) = (x.hom ≫ g) := by
  simp [push]
abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩
namespace Lift
variable {x} {f : Y ⟶ X} (t : x.Lift f)
abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩
@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac
@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl
@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl
def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change (g ≫ f) = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩
def sigmaEquiv (f : Y ⟶ X) : (Σ x : OverPoint A X, Lift x f) ≃ OverPoint A Y where
  toFun p := p.2.up
  invFun y := ⟨_, y.taut f⟩
  left_inv := by
    rintro ⟨x, t⟩
    induction x, t using Lift.induction with | taut y => rfl
  right_inv _ := rfl
lemma up_injective : Function.Injective (up (x := x) (f := f)) := by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, s⟩) h)
    |>.2 |> eq_of_heq
instance [Mono f] : Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩
def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) : x.Lift i where
  hom := (t.hom ≫ g)
  fac := by rw [Category.assoc, w, t.fac]
@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).hom = (t.hom ≫ g) := rfl
@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).up = t.up.push g := rfl
variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}
def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := (t.hom ≫ i)
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]
@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = (t.hom ≫ i) := rfl
@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl
lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩
def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)
@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl
end Lift
end OAI361461.OverPoint
end
end
end
section
section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry
namespace OAI361461
structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]
noncomputable instance _inst_cf0b_field_1 : (self : OAI361461.EtField) → Field.{0} self.carrier := @_root_.OAI361461.EtField.field
noncomputable instance _inst_cf0b_closed_2 : ∀ (self : OAI361461.EtField), IsAlgClosed.{0} self.carrier := @_root_.OAI361461.EtField.closed
abbrev EtField.sp (k : EtField) := Sp k.carrier
abbrev EtSite (X : Scheme.{0}) := OverSite (@Etale) EtField.sp X
end OAI361461
open OAI361461
namespace AlgebraicGeometry.Scheme
abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X
abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩
abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X
instance (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory
abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩
end AlgebraicGeometry.Scheme
namespace OAI361461
variable {X Y Z : Scheme.{0}}
instance (U : X.EtChart) : Etale U.hom := U.prop
instance {U V : X.EtChart} (f : OverChart.Hom U V) : Etale f.left := by
  have : Etale ((f.left ≫ V.hom)) := f.w.symm ▸ (inferInstance : Etale U.hom)
  exact Etale.of_comp f.left V.hom
namespace OverPoint
variable (x : X.GeomPt)
abbrev Ω := x.idx.carrier
abbrev pt : X.pt x.Ω := ⟨x.hom⟩
def center : X := x.hom default
@[simp] lemma center_push (f : X ⟶ Y) : (x.push f).center = f x.center := rfl
@[simp] lemma hom_apply (t : Sp x.Ω) : x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)
def ofPoint (x : X) : X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    (Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x)⟩
@[simp] lemma center_ofPoint (x : X) : (ofPoint x).center = x := by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)
lemma center_surjective : Function.Surjective (center (X := X)) :=
  fun x => ⟨_, center_ofPoint x⟩
@[simp] lemma Lift.apply_center_up {x : X.GeomPt} {f : Y ⟶ X} (t : x.Lift f) :
    f t.up.center = x.center := congrArg center t.push_up
section
variable (f : Y ⟶ X) [Etale f]
lemma exists_lift_of_center (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨l, h₁, h₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l, h₁⟩, h₂⟩
lemma nonempty_lift_iff : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_, t.apply_center_up⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, _⟩ := x.exists_lift_of_center f y hy
    exact ⟨t⟩
end
theorem isPullback_equalizer_diagonal {C : Type*} [Category* C] {X Y Z : C}
    {f g : X ⟶ Y} {p : Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h : (f ≫ p) = (g ≫ p)) :
    IsPullback (equalizer.ι f g) ((equalizer.ι f g ≫ f))
      (pullback.lift f g h) (pullback.diagonal p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Category.assoc]; erw [pullback.lift_fst, pullback.diagonal_fst]; simp
    · simp only [Category.assoc]; erw [pullback.lift_snd, pullback.diagonal_snd]; simp [equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e : (a ≫ f) = b := by
      have hw := congrArg (· ≫ pullback.fst p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_fst, pullback.diagonal_fst, Category.comp_id] at hw
      exact hw
    have e' : (a ≫ g) = b := by
      have hw := congrArg (· ≫ pullback.snd p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at hw
      exact hw
    exact ⟨equalizer.lift a (e.trans e'.symm), by simp, by simp [e]⟩
lemma isOpenImmersion_equalizer {f g : X ⟶ Y} (p : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h : (f ≫ p) = (g ≫ p)) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance
lemma nonempty_lift_equalizer (x : X.GeomPt) (f g : X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g := by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac, Category.assoc, Category.assoc, equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h, equalizer.lift_ι _ h⟩⟩
lemma hom_ext {f g : X ⟶ Y} (p : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w : (f ≫ p) = (g ≫ p)) (h : ∀ x : X.GeomPt, x.push f = x.push g) : f = g := by
  have := isOpenImmersion_equalizer p w
  have he : IsIso (equalizer.ι f g) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)
end OverPoint
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {P : MorphismProperty C}
variable {ι : Type u} {Z : ι → C} {X Y : C}
namespace OverChart
section
variable (P X)
abbrev toOver : OverChart P X ⥤ P.Over ⊤ X where
  obj U := MorphismProperty.Over.mk _ U.hom U.prop
  map f := MorphismProperty.Over.homMk f.left f.w
  map_id _ := rfl
  map_comp _ _ := rfl
abbrev ofOver : P.Over ⊤ X ⥤ OverChart P X where
  obj U := ⟨U.left, U.hom, U.prop⟩
  map f := ⟨f.left, MorphismProperty.Over.w f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
theorem to_of : toOver P X ⋙ ofOver P X = 𝟭 _ := rfl
theorem of_to : ofOver P X ⋙ toOver P X = 𝟭 _ := rfl
def equivalence : OverChart P X ≌ P.Over ⊤ X where
  functor := toOver P X
  inverse := ofOver P X
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp U := Category.comp_id (𝟙 ((toOver P X).obj U))
end
abbrev unit (P : MorphismProperty C) [P.ContainsIdentities] (X : C) : OverChart P X :=
  ⟨X, 𝟙 X, P.id_mem _⟩
abbrev toUnit [P.ContainsIdentities] (U : OverChart P X) : U ⟶ unit P X :=
  ⟨U.hom, Category.comp_id _⟩
abbrev join [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    OverChart P X :=
  ⟨V.left, (V.hom ≫ U.hom), P.comp_mem _ _ V.prop U.prop⟩
abbrev joinHom [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    U.join V ⟶ U :=
  ⟨V.hom, rfl⟩
theorem Hom.prop [P.HasOfPostcompProperty P] {U V : OverChart P X} (f : U ⟶ V) :
    P f.left :=
  P.of_postcomp f.left V.hom V.prop (f.w.symm ▸ U.prop)
section
variable [HasPullbacks C] [P.IsStableUnderBaseChange]
abbrev pull (U : OverChart P Y) (f : X ⟶ Y) : OverChart P X :=
  ⟨_, pullback.snd U.hom f, MorphismProperty.pullback_snd _ _ U.prop⟩
abbrev fst (U : OverChart P Y) (f : X ⟶ Y) : (U.pull f).left ⟶ U.left :=
  pullback.fst _ _
theorem isPullback (U : OverChart P Y) (f : X ⟶ Y) :
    IsPullback (U.fst f) (U.pull f).hom U.hom f :=
  IsPullback.of_hasPullback _ _
end
theorem factor {U U' : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g : U.left ⟶ V.left} {g' : U'.left ⟶ V.left}
    (h : IsPullback g U.hom V.hom f) (h' : CommSq g' U'.hom V.hom f) :
    ∃ i : U' ⟶ U, (i.left ≫ g) = g' :=
  ⟨⟨h.lift _ _ h'.w, h.lift_snd ..⟩, h.lift_fst ..⟩
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem refine_square_equal {U : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g g' : U.left ⟶ V.left} (h : CommSq g U.hom V.hom f) (h' : CommSq g' U.hom V.hom f)
    {p : OverPoint Z X} (x : p.Lift U.hom) (he : (x.hom ≫ g) = (x.hom ≫ g')) :
    ∃ (W : OverChart P X) (y : p.Lift W.hom) (i : W ⟶ U),
      y.res i = x ∧ (i.left ≫ g) = (i.left ≫ g') := by
  obtain ⟨j, rfl⟩ := factor (V.isPullback f) h
  obtain ⟨j', rfl⟩ := factor (V.isPullback f) h'
  obtain ⟨W, y, i, hy, hi⟩ := OverPoint.refineEqual j j' x <| by
    refine OverPoint.Lift.ext <| (V.isPullback f).hom_ext ?_ (by simp)
    simpa [OverPoint.Lift.res] using he
  exact ⟨W, y, i, hy, by simp [← Category.assoc, ← comp_left, hi]⟩
end OverChart
namespace OverPoint.Lift
theorem cast_up {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} (x : p.Lift f) :
    (h ▸ x : q.Lift f).up = x.up := by
  cases h; rfl
@[simp] theorem res_up {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom)
    (i : U ⟶ V) : (x.res i).up = x.up.push i.left := rfl
theorem eq_cast {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} {x : p.Lift f} {y : q.Lift f}
    (hu : y.up = x.up) :
    y = h ▸ x := by
  cases h; exact up_injective hu
end OverPoint.Lift
namespace OverSite
open OverPoint
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem site_map {U V : OverChart P X} (i : U ⟶ V) (p : OverPoint Z X) :
    (OverSite P Z X).map i p = fun x => x.res i := rfl
def squareBasis (Z : ι → C) (f : X ⟶ Y) (V : OverChart P Y) :
    Sheets.Basis (S := OverSite P Z X) (fun p => (p.push f).Lift V.hom) where
  Basic {U} s := ∃ (g : U.left ⟶ V.left) (w : CommSq g U.hom V.hom f),
    s = fun _ x => x.map w
  res i _ hs := by
    obtain ⟨g, w, rfl⟩ := hs
    exact ⟨(i.left ≫ g), ⟨by rw [Category.assoc, w.w, i.w_assoc]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
  exists_basic y := by
    let h := V.isPullback f
    obtain ⟨x, hx⟩ := (Lift.map_bijective h).surjective y
    exact ⟨V.pull f, x, _, ⟨_, h.toCommSq, rfl⟩, hx⟩
  local_eq hs ht _ x he := by
    obtain ⟨g, w, rfl⟩ := hs
    obtain ⟨g', w', rfl⟩ := ht
    obtain ⟨W, y, i, hy, hi⟩ := OverChart.refine_square_equal w w' x (congrArg Lift.hom he)
    exact ⟨W, y, i, hy, fun q z => Lift.ext <| show CategoryStruct.comp (CategoryStruct.comp _ _) _ = CategoryStruct.comp (CategoryStruct.comp _ _) _ by
      rw [Category.assoc, Category.assoc, hi]⟩
variable (P Z) in
abbrev map (f : X ⟶ Y) :
    Geom (OverSite P Z X) (OverSite P Z Y) where
  pt p := p.push f
  overS V := (squareBasis Z f V).generate
  map {V W} i := by
    apply (squareBasis Z f V).map
    rintro U s ⟨g, w, rfl⟩
    apply (squareBasis Z f W).good
    exact ⟨(g ≫ i.left), ⟨by rw [Category.assoc, i.w, w.w]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
@[simp] theorem map_pt (f : X ⟶ Y) (p : OverPoint Z X) :
    map P Z f p = p.push f := rfl
variable {f : X ⟶ Y} {U : OverChart P X} {V : OverChart P Y} {g : U.left ⟶ V.left}
theorem square_good (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Good (U := U) (fun _ x => x.map w) :=
  (squareBasis ..).good ⟨_, w, rfl⟩
def square (Z : ι → C) (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Sec U :=
  Sheets.mkSec _ _ (square_good w)
@[simp] theorem square_app (w : CommSq g U.hom V.hom f) (p : OverPoint Z X)
    (x : p.Lift U.hom) :
    square Z w p x = x.map w := rfl
theorem triangle_global (g : X ⟶ V.left) (w : (g ≫ V.hom) = f) :
    ((map P Z f).overS V).Global (fun p => ⟨(p.hom ≫ g), by simp [w]⟩) := by
  intro U
  have w' : CommSq ((U.hom ≫ g)) U.hom V.hom f := ⟨by rw [Category.assoc, w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)
theorem taut_global (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)
def taut (Z : ι → C) (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Sections :=
  Sheets.mkGlobal _ _ (taut_global V)
theorem from_over {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃g : U.left ⟶ V.left⦄ (w : CommSq g U.hom V.hom f),
      a.Good (U := U) (fun p x => m p (x.map w))) :
    ((map P Z f).overS V).Map a m :=
  (squareBasis ..).map (by rintro _ _ ⟨_, w, rfl⟩; exact h w)
theorem from_pull {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {B : OverPoint Z Y → Type*} {b : Sheets (S := OverSite P Z Y) B}
    {m : ∀ p : OverPoint Z X, B (p.push f) → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃V : OverChart P Y⦄ ⦃g : U.left ⟶ V.left⦄
      (w : CommSq g U.hom V.hom f) (s : b.Sec V),
      a.Good (U := U) (fun p x => m p (s (p.push f) (x.map w)))) :
    ((map P Z f).pullSheets b).Map a m :=
  (map P Z f).from_pull fun _ s => from_over fun _ _ w => h w s
variable (P Z)
@[simp] theorem map_id :
    map P Z (𝟙 X) = Geom.id (OverSite P Z X) := by
  symm
  refine Geom.ext (fun p => (p.push_id).symm) fun U => Sheets.Good.map ?_
  have w : CommSq (𝟙 _) U.hom U.hom (𝟙 _) := ⟨by simp⟩
  exact (square_good w).congr fun p x => Lift.eq_cast _ <| by
    exact (Lift.up_map ..).trans (push_id _)
theorem map_comp {T : C} (f : X ⟶ Y) (g : Y ⟶ T) :
    map P Z ((f ≫ g)) = (map P Z g).comp (map P Z f) := by
  refine Geom.ext (fun p => p.push_comp f g) fun V => from_over ?_
  intro U h w
  let pb := V.isPullback g
  obtain ⟨k, rfl, hk⟩ := pb.exists_lift h ((U.hom ≫ f)) (by rw [w.w, Category.assoc])
  exact ((map P Z f).pull_good (square_good ⟨hk⟩) (square_good pb.toCommSq)).congr
    fun p x => Lift.eq_cast _ <| by
      rw [Lift.up_map, Lift.up_map, Lift.up_map, push_comp]
variable {P Z}
theorem from_over_pullback {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : IsPullback g U.hom V.hom f)
    (hm : a.Good (U := U) (fun p x => m p (x.map h.toCommSq))) :
    ((map P Z f).overS V).Map a m := by
  apply from_over
  intro U' g' w
  obtain ⟨i, rfl⟩ := OverChart.factor h w
  exact (hm.res i).congr fun p x => congrArg (m p) (Lift.ext (Category.assoc ..))
end OverSite
end OAI361461
end
end
end
section
section
namespace OAI361461
open CategoryTheory
lemma Sheets.map_of_enough_germs {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A p → B p}
    (h : ∀ p (t : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, t, e, ht, hm⟩ := h p (s p x)
  obtain ⟨W, z, i, j, hi, hj⟩ := S.refine_pair x y
  obtain ⟨W', z', k, hk, he⟩ := a.local_eq (ht.res j) (hs.res i) z (by simpa [hi, hj])
  exact ⟨W', z', (k ≫ i), by simp [hk, hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩
lemma Geom.from_pull_enough_germs {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ p (t : A (f p)), ∃ (U : T.Obj) (x : T.ptOver U (f p)) (s : T.Fam A U),
      s (f p) x = t ∧ a.Good s ∧
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a).Map b m := by
  apply Sheets.map_of_enough_germs
  intro p t
  obtain ⟨U, x, s, e, hs, hm⟩ := h p t
  obtain ⟨V, y, u, hu, rfl⟩ := (f.overS U).exists_good x
  exact ⟨V, y, _, e, f.pull_good hu hs, hm hu⟩
lemma Geom.from_pull_generate {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    (a : Sheets.Basis A) {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ {U : T.Obj} (s : T.Fam A U), a.Basic s →
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a.generate).Map b m := by
  apply Geom.from_pull_enough_germs
  intro p t
  obtain ⟨U, x, s, hs, e⟩ := a.exists_basic t
  exact ⟨_, x, s, e, a.good hs, h s hs⟩
end OAI361461
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory AlgebraicGeometry TensorProduct
variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace OverPoint
abbrev ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (Sp R).GeomPt := .of (Sp.map t)
def rv (x : (Sp R).GeomPt) : R →+* x.Ω := Sp.pre x.hom
variable (x : (Sp R).GeomPt)
@[simp] theorem map_rv : Sp.map x.rv = x.hom := Sp.map_pre _
@[simp] theorem rv_ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (ofRing t).rv = t := Sp.pre_map t
theorem rv_push (f : S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f := by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]
def ps : PrimeSpectrum R := x.center
theorem ps_mem_basicOpen (r : R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, ps, center, ← map_rv]
  generalize (default : Sp x.Ω) = p
  let q : PrimeSpectrum x.Ω := p
  change x.rv r ∉ q.asIdeal ↔ _
  have h : q = ⟨⊥, inferInstance⟩ := Subsingleton.elim ..
  rw [h]; rfl
theorem ps_surjective : Function.Surjective (ps (R := R)) := center_surjective
end OverPoint
open OverPoint
theorem rv_ext_idem {s t : R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (h : ∀ x : (Sp R).GeomPt, x.rv s = x.rv t) : s = t := by
  suffices e : (⟨s, hs⟩ : {s : R // IsIdempotentElem s}) = ⟨t, ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x, rfl⟩ := ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)
namespace EtSite
theorem of_clopen {P : X.GeomPt → Prop} (h : (EtSite X).Clopen P) :
    ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s := by
  let s : Set X := {x | P (ofPoint x)}
  have key (x : X.GeomPt) : ∀ᶠ y in nhds x.center, P x ↔ y ∈ s := by
    obtain ⟨U, t, ht⟩ := h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s, And.symm ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x, y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)
theorem preconnected (X : Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected := by
  intro P h
  obtain ⟨s, hs, h⟩ := of_clopen h
  suffices ∀ x y, P x → P y from fun x y => ⟨this x y, this y x⟩
  rintro x y
  rw [h, h]
  intro hx
  rw [hs.eq_univ ⟨_, hx⟩]
  trivial
open scoped Classical in
theorem of_clopen_affine {P : (Sp R).GeomPt → Prop} (h : (EtSite (Sp R)).Clopen P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x.rv e = if P x then 1 else 0 := by
  obtain ⟨s, hs, h⟩ := of_clopen h
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R := R) hs
  refine ⟨e, he, fun x => ?_⟩
  have hh : P x ↔ x.rv e ≠ 0 := (h x).trans <| by
    change x.ps ∈ (s : Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh, H]
end EtSite
namespace Sheets
theorem IsLocal.clopen_eq {S : Site} {M : S.pt → Type*} {a : Sheets M}
    (ha : a.IsLocal) {s t : ∀ x, M x} (hs : a.Global s) (ht : a.Global t) :
    S.Clopen (fun x => s x = t x) := by
  intro x
  obtain ⟨U, y, e, he⟩ := ha.frame x
  have h := ((hs U).near_eq (e.good (s x)) (x := y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x := y) (by simp [he]))
  obtain ⟨V, z, f, -, h⟩ := h
  exact ⟨V, z, fun p w => by dsimp; rw [(h p w).1, (h p w).2, Equiv.apply_eq_iff_eq]⟩
end Sheets
namespace OverPoint
variable [Algebra R S]
def liftSol (x : (Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t := ⟨t.up.rv, fun r => by
    have h : t.up.rv.comp (algebraMap R S) = x.rv := by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp, map_rv, map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u := ⟨Sp.map u.toRingHom, by
    have h : u.toRingHom.comp (algebraMap R S) = x.rv := RingHom.ext u.commutes
    rw [← Sp.map_comp, h, map_rv]⟩
  left_inv t := Lift.ext t.up.map_rv
  right_inv u := Sol.ext (by have := DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)
end OverPoint
variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
namespace Sol
variable {K : Type*} [CommRing K] [IsDomain K] {σ : R →+* K}
theorem pi_bijective : Function.Bijective
    (fun p : (i : I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)) := by
  classical
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h' (a : ∀ i, D i) : u (a i) = v (a j) := by
      have := DFunLike.congr_fun h a; exact this
    obtain rfl : i = j := by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    apply Sol.ext; intro a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f := Pi.evalRingHom D i
    have ker : RingHom.ker f ≤ RingHom.ker u.toRingHom := by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g := f.liftOfSurjective (Function.surjective_eval _) ⟨_, ker⟩
    have hg (a : ∀ i, D i) : g (a i) = u a := by
      have hh : g.comp f = u.toRingHom := RingHom.liftOfSurjective_comp ..
      have := DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i, g, fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩, Sol.ext hg⟩
def ofPi : (Σ i, Sol σ (D i)) ≃ Sol σ (∀ i, D i) :=
  Equiv.ofBijective _ pi_bijective
@[simp]
theorem ofPi_symm_eval (i : I) (u : Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i, u⟩ :=
  ofPi.symm_apply_apply ⟨i, u⟩
end Sol
namespace EtSite
variable [Algebra R S]
theorem etale_iff : Etale (Sp.map (algebraMap R S)) ↔ Algebra.Etale R S :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap
variable [Algebra.Etale R S]
abbrev affine (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    (Sp R).EtChart :=
  ⟨Sp S, Sp.map (algebraMap R S), etale_iff.mpr inferInstance⟩
variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]
def affineMap (f : A →ₐ[R] B) : affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom, by
    change (Sp.map f.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩
theorem liftSol_res {x : (Sp R).GeomPt} (u : x.Lift (affine R B).hom) (f : A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f := by
  have := DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this
theorem sp_etale : Etale (Sp.map (algebraMap R S)) := (affine R S).prop
noncomputable local instance _linst_f303_sp_etale_1 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI361461.EtSite.sp_etale
theorem hasSol [Module.FaithfullyFlat R S] (x : (Sp R).GeomPt) : Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) x.ps)).map x.liftSol
end EtSite
namespace Sheets
open EtSite
noncomputable local instance _linst_f303_sp_etale_2 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI361461.EtSite.sp_etale
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]
def AffGood (a : Sheets M) (s : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x) : Prop :=
  a.Good (U := affine R S) (fun x t => s x (x.liftSol t))
variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}
theorem AffGood.res (hs : a.AffGood s) (f : S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)
open scoped Classical in
theorem AffGood.equalizer (hs : a.AffGood s) (ht : a.AffGood t) (ha : a.IsLocal) :
    ∃ e : S, IsIdempotentElem e ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u e = if s x u = t x u then 1 else 0 := by
  let V := affine R S
  let f := OverSite.map (@Etale) EtField.sp V.hom
  have h {v : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x} (hv : a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e, he, H⟩ := of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e, he, fun x u => ?_⟩
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact H y
variable [∀ i, Algebra.Etale R (D i)]
theorem AffGood.pi {v : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x}
    (h : ∀ i, a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v := by
  apply a.locality
  intro x w
  obtain ⟨⟨i, u⟩, eq⟩ := Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y, rfl⟩ := x.liftSol.surjective u
  refine ⟨_, y, affineMap (Pi.evalAlgHom R D i), x.liftSol.injective
    ((liftSol_res _ _).trans eq), ?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm
theorem AffGood.glue (v : ∀ (i : I) (x : (Sp R).GeomPt), Sol x.rv (D i) → M x)
    (h : ∀ i, a.AffGood (v i)) :
    ∃ w : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x, a.AffGood w ∧
      ∀ i x u, w x (u.comp (Pi.evalAlgHom R D i)) = v i x u := by
  refine ⟨fun x u => (fun p : Σ i, Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u), ?_, ?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]
structure AffFrame (a : Sheets M) (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J : Type*) where
  equiv (x : (Sp R).GeomPt) (u : Sol x.rv S) : J ≃ M x
  good (i : J) : a.AffGood (fun x u => equiv x u i)
variable {J : Type*}
instance : CoeFun (a.AffFrame S J) (fun _ => ∀ x, Sol x.rv S → (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩
def Frame.affine (f : a.Frame (EtSite.affine R S) J) : a.AffFrame S J where
  equiv x u := f x (x.liftSol.symm u)
  good i := (f.good i).congr (fun _ _ => by simp)
def AffFrame.frame (f : a.AffFrame S J) : a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u), f.good⟩
def AffFrame.pi (f : ∀ i, a.AffFrame (D i) J) : a.AffFrame (∀ i, D i) J where
  equiv x u := (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j := AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])
private theorem affine_refinement (U : (Sp R).EtChart) (p : U.left) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C)
      (g : affine R C ⟶ U), p ∈ Set.range g.left := by
  suffices h : ∃ (C : CommRingCat) (f : Spec C ⟶ U.left), Etale f ∧ p ∈ Set.range f by
    obtain ⟨C, f, hf, hp⟩ := h
    let i : Sp C ⟶ U.left := f
    have : Etale i := hf
    let := (Sp.pre ((i ≫ U.hom))).toAlgebra
    have w : (i ≫ U.hom) = Sp.map (algebraMap R C) := (Sp.map_pre _).symm
    have : Algebra.Etale R C := etale_iff.mp (w ▸ inferInstanceAs (Etale ((i ≫ U.hom))))
    exact ⟨C, _, _, this, ⟨i, w⟩, hp⟩
  obtain ⟨i, hi⟩ := U.left.affineCover.exists_eq p
  have : Etale (U.left.affineCover.f i) := by infer_instance
  exact ⟨_, U.left.affineCover.f i, this, hi⟩
theorem IsLocal.affine_frame (ha : a.IsLocal)
    (e : ∀ x, Nonempty (J ≃ M x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S), Nonempty (a.AffFrame S J) := by
  have h (p : Sp R) :
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J) := by
    obtain ⟨x, rfl⟩ := center_surjective p
    obtain ⟨U, u, f, -⟩ := ha.frame x
    obtain ⟨C, _, _, _, g, y, hy⟩ := affine_refinement U u.up.center
    exact ⟨C, _, _, inferInstance, ⟨y, by rw [← g.w, Scheme.Hom.comp_apply, hy,
      Lift.apply_center_up]⟩, ⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i : t, C i, inferInstance, inferInstance, inferInstance, ?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  change Function.Surjective (affine R (∀ i : t, C i)).hom
  intro p
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g := affineMap (Pi.evalAlgHom R (fun i : t => C i) ⟨i, hi⟩)
  exact ⟨g.left y, by rw [← Scheme.Hom.comp_apply, g.w]; exact hy⟩
theorem Lisse.affine_frame (ha : a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (n : ℕ), Nonempty (a.AffFrame S (Fin n)) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sp R))
  let x := ofPoint p
  have := ha.finite x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (M x)
  obtain ⟨S, _, _, _, _, h⟩ := ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S, _, _, _, inferInstance, n, h⟩
variable [Module.FaithfullyFlat R S]
theorem AffFrame.lisse [Finite J] (f : a.AffFrame S J) : a.Lisse where
  isLocal := .of_frames (fun x => ⟨_, x.liftSol.symm (hasSol x).some, _, ⟨f.frame⟩⟩)
  finite x := Finite.of_equiv J (f x (hasSol x).some)
theorem AffFrame.compare {N : (EtSite (Sp R)).pt → Type*} {b : Sheets N}
    (f : a.AffFrame S J) (g : b.AffFrame S J)
    (h : ∀ x u v i j, f x u i = f x v j → g x u i = g x v j) :
    ∃ m : ∀ x, M x ≃ N x, a.Map b (fun x => m x) := by
  let u (x : (Sp R).GeomPt) : Sol x.rv S := (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)), map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i, rfl⟩ := (f x (u x)).surjective w
  exact ⟨_, x.liftSol.symm (u x), _, by simp, f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩
end Sheets
namespace EtSite
def sol (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S := EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)
variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]
theorem affGood_sol : (sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good
theorem map_sol_iff {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
    {f : ∀ x : (Sp R).GeomPt, Sol x.rv A → M x} :
    (sol R A).Map a f ↔ a.AffGood f := by
  refine ⟨fun h => h affGood_sol, fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_, x.liftSol.symm u, _, by simp, affGood_sol, h⟩
theorem map_sol_comp (f : A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)
end EtSite
namespace EtSite
variable [Algebra R A] [Algebra R S]
variable {K : Type*} [CommRing K] {σ τ : R →+* K}
def solCast (h : σ = τ) : Sol σ A ≃ Sol τ A where
  toFun x := x.ofEq h
  invFun x := x.ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl
def solEquiv (e : A ≃ₐ[R] S) : Sol σ S ≃ Sol σ A where
  toFun x := x.comp e.toAlgHom
  invFun x := x.comp e.symm.toAlgHom
  left_inv _ := Sol.ext (by simp)
  right_inv _ := Sol.ext (by simp)
def solPi [IsDomain K] : I ≃ Sol σ (I → R) :=
  Equiv.trans (β := Σ _i : I, Sol σ R)
    { toFun i := ⟨i, σ, fun _ => rfl⟩
      invFun := Sigma.fst
      left_inv _ := rfl
      right_inv := by rintro ⟨i, u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi
def ofSplit [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) (u : Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ := u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))
theorem ofSplit_apply [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S))
    (u : Sol σ S) (i : I) (a) :
    ofSplit e u i a = u (e (1 ⊗ₜ a) i) := rfl
variable [Algebra.Etale R A] [Algebra.Etale R S]
def splitFrame (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) :
    (sol R A).AffFrame S I where
  equiv _ u := ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h : Module.rankAtStalk (R := R) A = (Module.rankAtStalk A p : ℕ) := by
    ext q; simp only [Pi.natCast_apply, Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse
end EtSite
namespace EtSite
variable [Algebra R S]
theorem idem_ext {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u a = u b) : a = b :=
  rv_ext_idem ha hb fun y => h _ (_root_.OAI361461.OverPoint.liftSol _ (y.taut _))
private theorem zero_cover {J : Type*} (e : J → S)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), ∃ i, u (e i) ≠ 0)
    (z : S) (hz : ∀ i, e i * z = 0) : z = 0 := by
  let K := LinearMap.ker (LinearMap.mulRight S z)
  have top : K = ⊤ := by
    by_contra hK
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨y, hy⟩ := ps_surjective ⟨P, inferInstance⟩
    have : ∃ i, y.rv (e i) ≠ 0 := h _ (liftSol _ (y.taut _))
    obtain ⟨i, hi⟩ := this
    rw [← y.ps_mem_basicOpen, hy, PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have : (1 : S) ∈ K := top ▸ trivial
  simpa using (show 1 * z = 0 from this)
end EtSite
end OAI361461
end
end
noncomputable section
namespace OAI361461.Sheets
open AlgebraicGeometry TensorProduct EtSite
open scoped Classical
variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
namespace Descend
open Algebra.TensorProduct (includeLeft includeRight)
structure Witness (τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x) where
  E : D ⊗[R] D
  idem : IsIdempotentElem E
  detect (x : (Sp R).GeomPt) (u : Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp ((includeLeft : D →ₐ[R] D ⊗[R] D))) = τ x (u.comp ((includeRight : D →ₐ[R] D ⊗[R] D))) then 1 else 0
  O : Type
  [ring : CommRing O]
  [algebra : Algebra R O]
  p : D →ₐ[R] O
  q : D →ₐ[R] O
  related (x : (Sp R).GeomPt) (u : Sol x.rv O) : τ x (u.comp p) = τ x (u.comp q)
  comm (z : D) (hz : p z = q z) : E * ((includeLeft : D →ₐ[R] D ⊗[R] D)) z = E * ((includeRight : D →ₐ[R] D ⊗[R] D)) z
variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}
theorem witness [Algebra.Etale R D] (ha : a.IsLocal) (hτ : a.AffGood τ) :
    Nonempty (Witness τ) := by
  have : Algebra.Etale R (D ⊗[R] D) := .comp _ D _
  obtain ⟨E, he, detect⟩ := (hτ.res ((includeLeft : D →ₐ[R] D ⊗[R] D))).equalizer (hτ.res ((includeRight : D →ₐ[R] D ⊗[R] D))) ha
  let g := IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E, he, detect, Localization.Away E, g.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)), g.comp ((includeRight : D →ₐ[R] D ⊗[R] D)), ?_, ?_⟩⟩
  · intro x u
    have h : IsUnit (g E) := IsLocalization.Away.algebraMap_isUnit E
    have h' : (u.comp g) E ≠ 0 := (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (if_neg h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (((includeLeft : D →ₐ[R] D ⊗[R] D)) z) = algebraMap _ _ (((includeRight : D →ₐ[R] D ⊗[R] D)) z) at hz
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n, pow_succ', mul_assoc, mul_assoc, h]
namespace Witness
noncomputable instance _inst_f303_ring_3.{_su0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI361461.Site.pt.{1} (OAI361461.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _su0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI361461.Sol.{0, 0, 0} (OAI361461.OverPoint.rv x) D → M x} → (self : OAI361461.Sheets.Descend.Witness.{_su0} τ) → CommRing.{0} (OAI361461.Sheets.Descend.Witness.O.{_su0} self) := @_root_.OAI361461.Sheets.Descend.Witness.ring.{_su0}
noncomputable instance _inst_f303_algebra_4.{_su0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI361461.Site.pt.{1} (OAI361461.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _su0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI361461.Sol.{0, 0, 0} (OAI361461.OverPoint.rv x) D → M x} → (self : OAI361461.Sheets.Descend.Witness.{_su0} τ) → Algebra.{0, 0} R (OAI361461.Sheets.Descend.Witness.O.{_su0} self) := @_root_.OAI361461.Sheets.Descend.Witness.algebra.{_su0}
variable (W : Witness τ)
abbrev B := W.p.equalizer W.q
def diag (d : D →ₐ[R] S) : S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E
theorem idem_diag (d : D →ₐ[R] S) : IsIdempotentElem (W.diag d) := W.idem.map _
theorem diag_detect (d : D →ₐ[R] S) (x : (Sp R).GeomPt) (u : Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0 := by
  let v := u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁ : v.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)) = (u.comp includeLeft).comp d := by apply Sol.ext; intro _; simp [v]
  have h₂ : v.comp ((includeRight : D →ₐ[R] D ⊗[R] D)) = u.comp includeRight := by apply Sol.ext; intro _; simp [v]
  change v W.E = _
  simpa only [h₁, h₂] using W.detect x v
def inc : S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val
theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S := S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) W.B.val.toLinearMap
    Subtype.val_injective
theorem exists_inc_diag [Module.Flat R S] (d : D →ₐ[R] S) :
    ∃ z, W.inc z = W.diag d := by
  suffices h : Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z, hz⟩ := (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_, h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z, by have hh := congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R := R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f : D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0 := by
    let v := u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁ : v.comp includeLeft = u.comp includeLeft := by apply Sol.ext; intro _; simp [v]
    have h₂ : v.comp includeRight = (u.comp includeRight).comp f := by apply Sol.ext; intro _; simp [v]
    rw [← h₁, ← h₂]
    exact W.diag_detect d x v
  rw [H, H, W.related]
def eval (d : D →ₐ[R] S) : S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..
theorem diag_eval (d : D →ₐ[R] S) (z : S ⊗[R] W.B) :
    W.diag d * includeLeft (S := R) (eval d (W.inc z)) = W.diag d * W.inc z := by
  induction z with
  | zero => simp
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | tmul s b =>
    have h := congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul, map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b : D)) at h
    have h' := congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval, inc, mul_assoc, mul_comm (d b) s] using h'
variable {I : Type} [Finite I]
def splitMap (d : I → D →ₐ[R] S) : S ⊗[R] W.B →ₐ[S] (I → S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))
omit [Finite I] in
theorem splitMap_apply (d : I → D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z) := rfl
variable (d : I → D →ₐ[R] S)
  (hd : ∀ x (u : Sol x.rv S), Function.Bijective (fun i => τ x (u.comp (d i))))
include hd
omit [Finite I] in
theorem splitMap_injective [Module.Flat R S] : Function.Injective (W.splitMap d) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R := R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i, hi⟩ := (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i, by rw [diag_detect, if_pos hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval, ← splitMap_apply, h]
    simp
omit [Finite I] in
theorem eval_diag (i j : I) : eval (d j) (W.diag (d i)) = if i = j then 1 else 0 := by
  apply idem_ext (R := R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v := u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁ : v.comp includeLeft = u := by apply Sol.ext; intro _; simp [v, eval]
  have h₂ : v.comp includeRight = u.comp (d j) := by apply Sol.ext; intro _; simp [v, eval]
  rw [diag_detect, h₁, h₂]
  have eq : τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq, apply_ite u, map_one, map_zero]
theorem splitMap_surjective [Module.Flat R S] : Function.Surjective (W.splitMap d) := by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i, t i • z i, funext fun j => ?_⟩
  simp only [map_sum, map_smul]
  simp [splitMap_apply, h, W.eval_diag d hd]
omit hd
theorem _root_.OAI361461.Sol.exists_tensor_pair {K : Type*} [CommRing K] {σ : R →+* K} (u : Sol σ S) (v : Sol σ D) :
    ∃ z : Sol σ (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v := by
  let := σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w := Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z : Sol (algebraMap R K) (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w, by apply Sol.ext; intro _; simp [w], by apply Sol.ext; intro _; simp [w]⟩
theorem desc {x : (Sp R).GeomPt} {u v : Sol x.rv D} (h : τ x u = τ x v) (b : W.B) :
    u b = v b := by
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair u v
  have he : z W.E = 1 := by rw [W.detect, if_pos h]
  have := congrArg z (W.comm b b.property)
  rw [map_mul, map_mul, he, one_mul, one_mul] at this
  exact this
end Witness
variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]
theorem represent {I : Type} [Finite I] (f : a.AffFrame S I)
    (hτ : a.AffGood τ) (d : I → D →ₐ[R] S)
    (hd : ∀ x u i, τ x (u.comp (d i)) = f x u i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨W⟩ := witness f.lisse.isLocal hτ
  have h (x) (u : Sol x.rv S) : Function.Bijective (fun i => τ x (u.comp (d i))) := by
    simp_rw [hd]; exact (f x u).bijective
  let e := AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have : Algebra.IsFiniteSplit S (S ⊗[R] W.B) := .of_algEquiv e.symm
  have : Module.Finite R W.B := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Algebra.Etale R W.B := .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b : W.B) : splitFrame e x u i b = u (d i b) := by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply, Witness.inc, Witness.eval]
  refine ⟨W.B, _, _, _, inferInstance, f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  apply Sol.ext; intro b
  rw [eval, eval]
  rw [← hd, ← hd] at eq
  exact W.desc eq b
end Descend
theorem Lisse.represent [ConnectedSpace (PrimeSpectrum R)] (ha : a.Lisse) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨S, _, _, _, _, n, ⟨f⟩⟩ := ha.affine_frame
  obtain ⟨τ, hτ, e⟩ := AffGood.glue (D := fun _ => S) _ f.good
  exact Descend.represent f hτ (Pi.evalAlgHom R _) (fun x u i => e i x u)
end OAI361461.Sheets
end
end
section
open CategoryTheory
universe u v w u'
namespace OAI361461
structure Cx where
  E : ℤ → AddCommGrpCat.{u}
  d {i j} (h : i + 1 = j) : E i →+ E j
  d_d {i j k} (h : i + 1 = j) (g : j + 1 = k) (x : E i) : d g (d h x) = 0
structure Cx.Hom (X : Cx.{u}) (Y : Cx.{v}) where
  f (i : ℤ) : X.E i →+ Y.E i
  comm {i j} (h : i + 1 = j) (x : X.E i) : Y.d h (f i x) = f j (X.d h x)
namespace Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
namespace Hom
lemma f_injective : Function.Injective (f : (Cx.Hom (X) (Y)) → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
lemma ext {f g : Cx.Hom (X) (Y)} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  f_injective (funext fun i => AddMonoidHom.ext (h i))
def id (X : Cx) : Cx.Hom (X) (X) where
  f _ := AddMonoidHom.id _
  comm _ _ := rfl
def comp (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) : Cx.Hom (X) (Z) where
  f i := (g.f i).comp (f.f i)
  comm _ _ := by simp [Cx.Hom.comm]
@[simp] lemma id_f (i : ℤ) : (id X).f i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).f i = (g.f i).comp (f.f i) := rfl
@[simp] lemma id_comp (f : Cx.Hom (X) (Y)) : (id Y).comp f = f := rfl
@[simp] lemma comp_id (f : Cx.Hom (X) (Y)) : f.comp (id X) = f := rfl
lemma comp_assoc (h : Cx.Hom (Z) (W)) (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
instance : Zero (Cx.Hom (X) (Y)) := ⟨⟨0, fun _ _ => by simp⟩⟩
instance : Add (Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f + g.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
instance : Neg (Cx.Hom (X) (Y)) := ⟨fun f => ⟨-f.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
instance : Sub (Cx.Hom (X) (Y)) := ⟨fun f g => ⟨f.f - g.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
instance : SMul ℕ (Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
instance : SMul ℤ (Cx.Hom (X) (Y)) := ⟨fun n f => ⟨n • f.f, fun _ _ => by simp [Cx.Hom.comm]⟩⟩
instance : AddCommGroup (Cx.Hom (X) (Y)) :=
  Function.Injective.addCommGroup f f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_f (i : ℤ) : (0 : Cx.Hom (X) (Y)).f i = 0 := rfl
@[simp] lemma add_f (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : Cx.Hom (X) (Y)) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : Cx.Hom (X) (Y)) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : Cx.Hom (X) (Y)) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma comp_zero (g : Cx.Hom (Y) (Z)) : g.comp (0 : Cx.Hom (X) (Y)) = 0 := Hom.ext fun _ _ => by simp
@[simp] lemma zero_comp (f : Cx.Hom (X) (Y)) : (0 : Cx.Hom (Y) (Z)).comp f = 0 := Hom.ext fun _ _ => by simp
lemma add_comp (g h : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) :
    (g + h).comp f = g.comp f + h.comp f := Hom.ext fun _ _ => by simp
lemma comp_add (g : Cx.Hom (Y) (Z)) (f h : Cx.Hom (X) (Y)) :
    g.comp (f + h) = g.comp f + g.comp h := Hom.ext fun _ _ => by simp
end Hom
instance : Category.{u} Cx.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
instance : Preadditive Cx where
  homGroup _ _ := Hom.instAddCommGroup
  add_comp _ _ _ f g h := h.comp_add f g
  comp_add _ _ _ f g h := g.add_comp h f
@[simp] lemma id_f (i : ℤ) : Hom.f (𝟙 X) i = AddMonoidHom.id _ := rfl
@[simp] lemma comp_f {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).f i = (g.f i).comp (f.f i) := rfl
lemma comp_eq {Y Z : Cx.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.CategoryStruct.comp f g = Hom.comp g f := rfl
section
variable {Y : Cx.{u}}
lemma cat_ext {f g : X ⟶ Y} (h : ∀ i x, f.f i x = g.f i x) : f = g :=
  Hom.ext h
@[simp] lemma zero_f (i : ℤ) : (0 : X ⟶ Y).f i = 0 := rfl
@[simp] lemma add_f (f g : X ⟶ Y) (i : ℤ) : (f + g).f i = f.f i + g.f i := rfl
@[simp] lemma neg_f (f : X ⟶ Y) (i : ℤ) : (-f).f i = -f.f i := rfl
@[simp] lemma sub_f (f g : X ⟶ Y) (i : ℤ) : (f - g).f i = f.f i - g.f i := rfl
@[simp] lemma nsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℕ) : (n • f).f i = n • f.f i := rfl
@[simp] lemma zsmul_f (f : X ⟶ Y) (i : ℤ) (n : ℤ) : (n • f).f i = n • f.f i := rfl
end
variable {i j k : ℤ}
def Cycle (X : Cx) (x : X.E i) : Prop := X.d rfl x = 0
def Bdry (X : Cx) (x : X.E i) : Prop :=
  ∃ y, X.d (sub_add_cancel i 1) y = x
lemma cycle_iff (h : i + 1 = j) (x : X.E i) : X.Cycle x ↔ X.d h x = 0 := by subst j; rfl
lemma bdry_iff (h : i + 1 = j) (x : X.E j) : X.Bdry x ↔ ∃ y, X.d h y = x := by
  obtain rfl : i = j - 1 := by omega
  rfl
lemma Cycle.d_zero {x : X.E i} (hx : X.Cycle x) (h : i + 1 = j) : X.d h x = 0 :=
  (cycle_iff h x).mp hx
lemma Bdry.exists_d_eq {x : X.E j} (hx : X.Bdry x) (h : i + 1 = j) : ∃ y, X.d h y = x :=
  (bdry_iff h x).mp hx
lemma Bdry.cycle {x : X.E i} (hx : X.Bdry x) : X.Cycle x := by
  rcases hx with ⟨y, rfl⟩; exact d_d ..
@[simp] lemma bdry_d (h : i + 1 = j) (x : X.E i) : X.Bdry (X.d h x) :=
  (bdry_iff h _).mpr ⟨_, rfl⟩
@[simp] lemma cycle_d (h : i + 1 = j) (x : X.E i) : X.Cycle (X.d h x) :=
  d_d ..
def cycles (X : Cx) (i : ℤ) : AddSubgroup (X.E i) := (X.d rfl).ker
def boundaries (X : Cx) (i : ℤ) : AddSubgroup (X.E i) :=
  (X.d (sub_add_cancel i 1)).range
@[simp] lemma mem_cycles (x : X.E i) : x ∈ X.cycles i ↔ X.Cycle x := Iff.rfl
@[simp] lemma mem_boundaries (x : X.E i) : x ∈ X.boundaries i ↔ X.Bdry x := Iff.rfl
section
variable {x y : X.E i}
@[simp] lemma cycle_zero : X.Cycle (0 : X.E i) := (X.cycles i).zero_mem
@[simp] lemma Cycle.add (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x + y) := (X.cycles i).add_mem hx hy
@[simp] lemma Cycle.sub (hx : X.Cycle x) (hy : X.Cycle y) : X.Cycle (x - y) := (X.cycles i).sub_mem hx hy
@[simp] lemma Cycle.neg (hx : X.Cycle x) : X.Cycle (-x) := (X.cycles i).neg_mem hx
@[simp] lemma Cycle.zsmul (hx : X.Cycle x) (n : ℤ) : X.Cycle (n • x) := (X.cycles i).zsmul_mem hx n
@[simp] lemma bdry_zero : X.Bdry (0 : X.E i) := (X.boundaries i).zero_mem
lemma Bdry.add (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x + y) := (X.boundaries i).add_mem hx hy
lemma Bdry.sub (hx : X.Bdry x) (hy : X.Bdry y) : X.Bdry (x - y) := (X.boundaries i).sub_mem hx hy
lemma Bdry.neg (hx : X.Bdry x) : X.Bdry (-x) := (X.boundaries i).neg_mem hx
lemma Bdry.zsmul (hx : X.Bdry x) (n : ℤ) : X.Bdry (n • x) := (X.boundaries i).zsmul_mem hx n
@[simp] lemma Cycle.map (hx : X.Cycle x) (f : Cx.Hom (X) (Y)) : Y.Cycle (f.f i x) := by
  unfold Cycle; rw [f.comm, hx.d_zero, map_zero]
lemma Bdry.map (hx : X.Bdry x) (f : Cx.Hom (X) (Y)) : Y.Bdry (f.f i x) := by
  obtain ⟨z, rfl⟩ := hx
  rw [← f.comm]
  exact bdry_d ..
end
end Cx
end OAI361461
end
noncomputable section
open CategoryTheory
universe u v w u'
namespace OAI361461.Cx
variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}
namespace HCore
def Ty (X : Cx) (i : ℤ) : Type _ :=
  X.cycles i ⧸ ((X.boundaries i).comap (X.cycles i).subtype)
local instance grp (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) := by
  unfold Ty
  infer_instance
def map (f : Cx.Hom (X) (Y)) (i : ℤ) : Ty X i →+ Ty Y i :=
  QuotientAddGroup.map _ _
    (((f.f i).comp (X.cycles i).subtype).codRestrict (Y.cycles i)
      (fun x => Cycle.map x.2 f))
    (fun _ hx => Bdry.map hx f)
lemma compat (n : ℤ) (a : Ty X i) : map (n • Hom.id X) i a = n • a := by rfl
def reset {A : Type*} [g : AddCommGroup A]
    (f : ℤ → A → A) (eq : ∀ n a, f n a = n • a) : AddCommGroup A :=
  { g with
    zsmul := f
    zsmul_zero' := by
      intro a
      change f 0 a = 0
      rw [eq]
      exact SubNegMonoid.zsmul_zero' a
    zsmul_succ' := by
      intro n a
      change f n.succ a = f n a + a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_succ' n a
    zsmul_neg' := by
      intro n a
      change f (Int.negSucc n) a = -f n.succ a
      rw [eq, eq]
      exact SubNegMonoid.zsmul_neg' n a }
def group (X : Cx) (i : ℤ) : AddCommGroup (Ty X i) :=
  reset (fun n a => map (n • Hom.id X) i a) compat
end HCore
def H (X : Cx) (i : ℤ) : AddCommGrpCat :=
  @AddCommGrpCat.of (HCore.Ty X i) (HCore.group X i)
def cyclesCl (X : Cx) (i : ℤ) : X.cycles i →+ X.H i :=
  QuotientAddGroup.mk' _
def cl (X : Cx) (x : X.E i) : X.H i := by
  classical exact if hx : X.Cycle x then X.cyclesCl i ⟨x, hx⟩ else 0
lemma cl_def {x : X.E i} (hx : X.Cycle x) : X.cl x = X.cyclesCl i ⟨x, hx⟩ := by
  unfold cl; rw [dif_pos hx]
@[simp] lemma cyclesCl_apply (x : X.cycles i) : X.cyclesCl i x = X.cl x.1 := by
  rw [cl_def x.2]
lemma cl_surj (a : X.H i) : ∃ x, X.Cycle x ∧ X.cl x = a := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ a
  exact ⟨x.1, x.2, (cl_def x.2).trans hx⟩
lemma cl_eq_zero {x : X.E i} (hx : X.Cycle x) : X.cl x = 0 ↔ X.Bdry x := by
  rw [cl_def hx]
  exact QuotientAddGroup.eq_zero_iff _
@[simp] lemma cl_zero : X.cl (0 : X.E i) = 0 :=
  (cl_eq_zero cycle_zero).mpr bdry_zero
@[simp] lemma cl_d (h : i + 1 = j) (x : X.E i) :
    X.cl (X.d h x) = 0 := (cl_eq_zero (cycle_d _ _)).mpr (bdry_d _ _)
section
variable {x y : X.E i}
@[simp] lemma cl_add (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x + y) = X.cl x + X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.add hy)]
  exact map_add (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_sub (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x - y) = X.cl x - X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.sub hy)]
  exact map_sub (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩
@[simp] lemma cl_neg (hx : X.Cycle x) : X.cl (-x) = -X.cl x := by
  rw [cl_def hx, cl_def hx.neg]
  exact map_neg (X.cyclesCl i) ⟨x, hx⟩
@[simp] lemma cl_zsmul (n : ℤ) (hx : X.Cycle x) : X.cl (n • x) = n • X.cl x := by
  rw [cl_def hx, cl_def (hx.zsmul n)]
  exact map_zsmul (X.cyclesCl i) n ⟨x, hx⟩
lemma cl_eq_cl (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl x = X.cl y ↔ X.Bdry (x - y) := by
  rw [← sub_eq_zero, ← cl_sub hx hy, cl_eq_zero (hx.sub hy)]
end
section
variable {A : Type*} [AddCommGroup A]
def desc (X : Cx) (f : X.E i → A)
    (add : ∀ x y, X.Cycle x → X.Cycle y → f (x + y) = f x + f y)
    (bd : ∀ x, X.Bdry x → f x = 0) :
    X.H i →+ A :=
  QuotientAddGroup.lift _
    { toFun := fun x => f x.val
      map_zero' := bd _ bdry_zero
      map_add' := fun x y => add _ _ x.prop y.prop }
    (fun _ hx => bd _ hx)
@[simp] lemma desc_cl (f : X.E i → A) (add bd) {x : X.E i} (hx : X.Cycle x) :
    X.desc f add bd (X.cl x) = f x := by
  rw [cl_def hx]; rfl
lemma H_ext {f g : X.H i →+ A} (h : ∀ x, X.Cycle x → f (X.cl x) = g (X.cl x)) :
    f = g := by
  apply AddMonoidHom.ext; intro a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact h x hx
end
namespace Hom
def H (f : Cx.Hom (X) (Y)) (i : ℤ) : X.H i →+ Y.H i :=
  HCore.map f i
@[simp] lemma H_cl (f : Cx.Hom (X) (Y)) {x : X.E i} (hx : X.Cycle x) :
    f.H i (X.cl x) = Y.cl (f.f i x) := by
  rw [cl_def hx, cl_def (hx.map f)]
  rfl
@[simp] lemma id_H (i : ℤ) : (id X).H i = AddMonoidHom.id _ := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma comp_H (g : Cx.Hom (Y) (Z)) (f : Cx.Hom (X) (Y)) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma zero_H (i : ℤ) : (0 : Cx.Hom (X) (Y)).H i = 0 := by
  apply H_ext; intro x hx; simp [hx]
@[simp] lemma add_H (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f + g).H i = f.H i + g.H i := by
  apply H_ext; intro x hx; simp [hx]
def HAdd (X : Cx) (Y : Cx) (i : ℤ) : (Cx.Hom (X) (Y)) →+ (X.H i →+ Y.H i) where
  toFun f := f.H i
  map_zero' := zero_H i
  map_add' f g := add_H f g i
@[simp] lemma HAdd_apply (i : ℤ) (f : Cx.Hom (X) (Y)) : HAdd X Y i f = f.H i := by
  unfold HAdd; rfl
@[simp] lemma sub_H (f g : Cx.Hom (X) (Y)) (i : ℤ) : (f - g).H i = f.H i - g.H i :=
  map_sub (HAdd X Y i) f g
@[simp] lemma neg_H (f : Cx.Hom (X) (Y)) (i : ℤ) : (-f).H i = -f.H i :=
  map_neg (HAdd X Y i) f
end Hom
section
variable {Y Z : Cx.{u}}
@[simp] lemma id_H (i : ℤ) : Hom.H (𝟙 X) i = AddMonoidHom.id _ := Hom.id_H i
@[simp] lemma comp_H (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).H i = (g.H i).comp (f.H i) := Hom.comp_H g f i
@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ Y).H i = 0 := Hom.zero_H i
@[simp] lemma add_H (f g : X ⟶ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := Hom.add_H f g i
@[simp] lemma sub_H (f g : X ⟶ Y) (i : ℤ) : (f - g).H i = f.H i - g.H i := Hom.sub_H f g i
@[simp] lemma neg_H (f : X ⟶ Y) (i : ℤ) : (-f).H i = -f.H i := Hom.neg_H f i
end
def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)
def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)
def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b
def Acyclic (X : Cx) : Prop := ∀ i, Subsingleton (X.H i)
lemma exact_iff : Subsingleton (X.H i) ↔ ∀ x : X.E i, X.Cycle x → X.Bdry x := by
  constructor
  · intro _ x hx
    exact (cl_eq_zero hx).mp (Subsingleton.elim _ _)
  · intro h
    suffices hz : ∀ a : X.H i, a = 0 from
      ⟨fun a b => (hz a).trans (hz b).symm⟩
    intro a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    exact (cl_eq_zero hx).mpr (h x hx)
instance [Subsingleton (X.E i)] : Subsingleton (X.H i) := by
  rw [exact_iff]
  intro x _
  rw [Subsingleton.elim x 0]
  exact bdry_zero
namespace Hom
def Qiso (f : Cx.Hom (X) (Y)) : Prop := ∀ i, Function.Bijective (f.H i)
@[simp] lemma qiso_id : (id X).Qiso := by
  intro i; rw [id_H]; exact Function.bijective_id
lemma Qiso.comp {f : Cx.Hom (X) (Y)} {g : Cx.Hom (Y) (Z)} (hg : g.Qiso) (hf : f.Qiso) :
    (g.comp f).Qiso := by
  intro i; rw [comp_H]; exact (hg i).comp (hf i)
lemma Qiso.cancel_left {f : Cx.Hom (X) (Y)} {g : Cx.Hom (Y) (Z)} (hg : g.Qiso)
    (hc : (g.comp f).Qiso) : f.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff' (hg i) _).mp hc
lemma Qiso.cancel_right {f : Cx.Hom (X) (Y)} {g : Cx.Hom (Y) (Z)} (hf : f.Qiso)
    (hc : (g.comp f).Qiso) : g.Qiso := by
  intro i; specialize hc i; rw [comp_H] at hc
  exact (Function.Bijective.of_comp_iff _ (hf i)).mp hc
lemma H_inj_iff (f : Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Injective (f.H i) ↔
    ∀ x, X.Cycle x → Y.Bdry (f.f i x) → X.Bdry x := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h x hx hfx
    rw [← cl_eq_zero hx]
    apply h
    rw [H_cl _ hx]
    exact (cl_eq_zero (hx.map _)).mpr hfx
  · intro h a
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_zero hx, cl_eq_zero (hx.map _)]
    exact h x hx
lemma H_surj_iff (f : Cx.Hom (X) (Y)) (i : ℤ) :
    Function.Surjective (f.H i) ↔
    ∀ y, Y.Cycle y → ∃ x, X.Cycle x ∧ Y.Bdry (f.f i x - y) := by
  constructor
  · intro h y hy
    obtain ⟨a, ha⟩ := h (Y.cl y)
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy] at ha
    exact ⟨x, hx, ha⟩
  · intro h b
    obtain ⟨y, hy, rfl⟩ := cl_surj b
    obtain ⟨x, hx, he⟩ := h y hy
    refine ⟨X.cl x, ?_⟩
    rw [H_cl _ hx, cl_eq_cl (hx.map _) hy]
    exact he
lemma qiso_of_bijective (f : Cx.Hom (X) (Y)) (h : ∀ i, Function.Bijective (f.f i)) : f.Qiso := by
  intro i
  constructor
  · rw [H_inj_iff]
    rintro x _ ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := (h _).2 z
    exact ⟨w, (h _).1 ((f.comm _ w).symm.trans hz)⟩
  · rw [H_surj_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := (h _).2 y
    refine ⟨x, ?_, by simp⟩
    exact (h _).1 (by rw [← f.comm, hy.d_zero, map_zero])
end Hom
end OAI361461.Cx
end
section
namespace OAI361461
open CategoryTheory
universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}
structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)
instance _inst_CxSh_additive {S : Site.{u}} (A : CxSh.{u,v} S) (i : ℤ) : (A.sheets i).Additive := A.additive i
namespace CxSh
def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩
def d (A : CxSh S) {i j} (h : i+1=j) : (A.term i).Hom (A.term j) :=
  ⟨_, A.d_map h⟩
structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : Cx.Hom (A.stalk p) (B.stalk p)
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)
namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}
def term (f : A.Hom B) (i : ℤ) : (A.term i).Hom (B.term i) :=
  ⟨_, f.map i⟩
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl
 lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)
def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩
@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl
@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl
@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩
instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩
instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩
instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩
instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩
instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩
instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl
def Qiso (f : A.Hom B) : Prop := ∀ p, (f.app p).Qiso
end Hom
end CxSh
def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)
def Geom.pullCxHom (f : Geom S T) {A : CxSh T} {B : CxSh T} (u : A.Hom B) :
    (f.pullCx A).Hom (f.pullCx B) where
  app p := u.app (f p)
  map i := f.pull_map (u.map i)
namespace CxSh
structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : Cx.Hom (A.stalk (base p)) (B.stalk p)
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)
def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i
namespace Arrow
variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}
lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl
lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) i x,
      (f.app p).f i x = (g.app p).f i (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => Cx.Hom.ext (ha p rfl)
  rfl
def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩
def hom (u : A.Arrow B) : (u.base.pullCx A).Hom B :=
  ⟨u.app, u.map⟩
def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)
lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl
lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p : R.pt) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl
@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (Geom.comp_id _) fun _ => .refl _
@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (Geom.id_comp _) fun _ => .refl _
lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  Arrow.ext (Geom.comp_assoc ..).symm fun _ => .refl _
end Arrow
lemma Hom.comp_arrow {A : CxSh S} {B : CxSh S} {C : CxSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _
def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)
end CxSh
namespace Sh
structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app
namespace Piece
variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}
def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩
def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)
def ofMap (i : V.Hom (f.pullSh U)) : Piece f U V :=
  ⟨i.app, i.map⟩
def hom (i : Piece f U V) : V.Hom (f.pullSh U) :=
  ⟨i.app, i.map⟩
def canonical (f : Geom S T) (U : Sh T) : Piece f U (f.pullSh U) :=
  ofMap (Sheets.id _)
def chart {U : T.Obj} (i : V.sheets.Hom (f.overS U)) : Piece f (T.yon U) V :=
  ⟨i.app, by change V.sheets.Map (f.pullSheets (T.chart U)) _; rw [f.pull_chart]; exact i.map⟩
def trans (i : Piece f U V) (j : Piece g V W) : Piece (f.comp g) U W :=
  ⟨fun p x => i.app _ (j.app p x), by rw [Geom.pull_comp]; exact (g.pull_map i.map).comp j.map⟩
def pre (i : Piece f U V) {V' : Sh S} (k : V'.Hom V) : Piece f U V' :=
  ofMap (i.hom.comp k)
def post (i : Piece f U V) {U' : Sh T} (k : U.Hom U') : Piece f U' V :=
  ofMap ((f.pullHom k).comp i.hom)
def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩
 lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl
end Piece
end Sh
namespace CxSh
variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}
def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
    Cx.Hom (A.sectionCx U) (A.stalk p) where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl
lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))
lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s
def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩
namespace Arrow
def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    Cx.Hom (A.sectionCx U) (B.sectionCx V) where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _
lemma eval_onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) :
    (B.sectionEval V p x).comp (u.onSection k) =
    (u.app p).comp (A.sectionEval U _ (k.app p x)) :=
  Cx.Hom.ext fun _ _ => rfl
lemma eval_onSection_f (u : A.Arrow B) (k : Sh.Piece u.base U V) (p : S.pt) (x : V p) (i s) :
    (B.sectionEval V p x).f i ((u.onSection k).f i s) =
    (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s) := rfl
lemma id_onSection :
    (id A).onSection (.id U) = .id _ := rfl
lemma comp_onSection {W : Sh R} {C : CxSh R}
    (v : B.Arrow C) (u : A.Arrow B) (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onSection (k.trans l) = (v.onSection l).comp (u.onSection k) := rfl
lemma onSection_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onSection k = u'.onSection k' := by
  subst u'
  obtain rfl : k = k' := Sh.Piece.ext fun p x => h' p rfl x
  rfl
end Arrow
def res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) :
    Cx.Hom (A.sectionCx U) (A.sectionCx V):=
  (Arrow.id A).onSection (.ofHom i)
lemma res_comp (A : CxSh T) {U : Sh T} {V : Sh T} {W : Sh T}
    (i : V.Hom U) (j : W.Hom V) :
    A.res (i.comp j) = (A.res j).comp (A.res i) := rfl
lemma eval_res (A : CxSh T) {U : Sh T} {V : Sh T} (i : V.Hom U) (p : T.pt) (x : V p) (j s) :
    (A.sectionEval V p x).f j ((A.res i).f j s) =
    (A.sectionEval U p (i p x)).f j s := rfl
namespace Hom
variable {C : CxSh T}
def onSection (f : A.Hom C) (U : Sh T) : Cx.Hom (A.sectionCx U) (C.sectionCx U):=
  f.arrow.onSection (.id _)
lemma id_onSection (U : Sh T) : (id A).onSection U = .id _ := rfl
lemma comp_onSection {D : CxSh T} (g : C.Hom D) (f : A.Hom C) (U : Sh T) :
    (g.comp f).onSection U = (g.onSection U).comp (f.onSection U) := rfl
lemma eval_onSection (f : A.Hom C) (U : Sh T) (p : T.pt) (x : U p) (j s) :
    (C.sectionEval U p x).f j ((f.onSection U).f j s) =
    (f.app p).f j ((A.sectionEval U p x).f j s) := rfl
end Hom
abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)
noncomputable def presheaf (A : CxSh S) : S.Objᵒᵖ ⥤ Cx where
  obj U := A.sectionCx (S.yon U.unop)
  map i := A.res (S.yonMap i.unop)
  map_id U := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (𝟙 _) p x)).f j s = _
    erw [S.map_id]
    rfl
  map_comp {U _ _} i k := Cx.Hom.ext fun j s => section_ext fun p x => by
    change (A.sectionEval (S.yon U.unop) p (S.map (k.unop ≫ i.unop) p x)).f j s = _
    erw [S.map_comp]
    rfl
def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _
def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)
end CxSh
end OAI361461
end
section
open CategoryTheory
namespace OAI361461
universe u v
structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)
variable {J I : Type*} [Category* J] [Category* I]
namespace Sites
structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
namespace Map
lemma ext {α β : S.Map T} (h : ∀ i, α.app i = β.app i) : α = β := by cases α; cases β; cases (funext h); rfl
def id (S : Sites J) : S.Map S where
  app _ := .id _
  naturality _ := by simp [Sites.map_id]
def comp (β : T.Map R) (α : S.Map T) : S.Map R where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← Geom.comp_assoc, β.naturality, Geom.comp_assoc, α.naturality, ← Geom.comp_assoc]
@[simp] lemma id_app (i) : (id S).app i = .id _ := rfl
@[simp] lemma comp_app (β : T.Map R) (α : S.Map T) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : S.Map T) : (id T).comp α = α := ext fun i => by simp
@[simp] lemma comp_id (α : S.Map T) : α.comp (id S) = α := ext fun i => by simp
lemma comp_assoc (γ : R.Map Q) (β : T.Map R) (α : S.Map T) :
    (γ.comp β).comp α = γ.comp (β.comp α) := ext fun i => Geom.comp_assoc ..
end Map
def pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]
lemma pre_obj (S : Sites J) (F : I ⥤ J) (i) : (S.pre F).obj i = S.obj (F.obj i) := rfl
lemma pre_map (S : Sites J) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (S.pre F).map f = S.map (F.map f) := rfl
def Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Map.pre_app (α : S.Map T) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
def preMap (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) : (S.pre F).Map (S.pre G) where
  app i := S.map (η.app i)
  naturality f := by dsimp [pre_map]; exact (S.map_comp (η.app _) (G.map f)).symm.trans ((congrArg S.map (η.naturality f).symm).trans (S.map_comp (F.map f) (η.app _)))
lemma preMap_app (S : Sites J) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (S.preMap η).app i = S.map (η.app i) := rfl
@[simp] lemma preMap_id (S : Sites J) (F : I ⥤ J) :
    S.preMap (𝟙 F) = .id _ := Map.ext fun i => S.map_id _
lemma preMap_comp (S : Sites J) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    S.preMap (η ≫ θ) = (S.preMap θ).comp (S.preMap η) := Map.ext fun i => S.map_comp _ _
end Sites
open CxSh.Arrow (ofHom)
structure Coeffs (S : Sites.{u} J) where
  obj (i : J) : CxSh.{u,v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : ((S.map f).pullCx (obj j)).Hom (obj i)
  move_id (i : J) : ofHom _ (move (𝟙 i)) = .id _
  move_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    ofHom _ (move (f ≫ g)) = (ofHom _ (move f)).comp (ofHom _ (move g))
namespace Coeffs
variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}
def atPt (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    Cx.Hom ((A.obj j).stalk (S.map f p)) ((A.obj i).stalk p):=
  (A.move f).app p
def map (A : Coeffs S) {i j} (f : i ⟶ j) : (A.obj j).Arrow (A.obj i) where
  base := S.map f
  app := A.atPt f
  map := (A.move f).map
lemma map_base (A : Coeffs S) {i j} (f : i ⟶ j) :
    (A.map f).base = S.map f := rfl
lemma map_app (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.map f).app p = A.atPt f p := rfl
@[simp] lemma map_id (A : Coeffs S) (i) : A.map (𝟙 i) = .id _ := A.move_id i
lemma map_comp (A : Coeffs S) {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    A.map (f ≫ g) = (A.map f).comp (A.map g) :=
  A.move_comp ..
structure Arrow (A : Coeffs S) (B : Coeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (B.map f).comp (app j) = (app i).comp (A.map f)
namespace Arrow
variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R} {D : Coeffs Q}
lemma ext {α β : A.Arrow B} (h : ∀ i, α.app i = β.app i) : α = β := by cases α; cases β; cases (funext h); rfl
def base (α : A.Arrow B) : T.Map S where
  app i := (α.app i).base
  naturality f := congrArg CxSh.Arrow.base (α.naturality f).symm
lemma base_app (α : A.Arrow B) (i) : α.base.app i = (α.app i).base := rfl
def id (A : Coeffs S) : A.Arrow A where
  app i := .id _
  naturality _ := by simp
def comp (β : B.Arrow C) (α : A.Arrow B) : A.Arrow C where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← CxSh.Arrow.comp_assoc, β.naturality, CxSh.Arrow.comp_assoc, α.naturality,
      ← CxSh.Arrow.comp_assoc]
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Arrow C) (α : A.Arrow B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_base : (id A).base = .id _ := rfl
@[simp] lemma comp_base (β : B.Arrow C) (α : A.Arrow B) :
    (β.comp α).base = α.base.comp β.base := rfl
@[simp] lemma id_comp (α : A.Arrow B) : (id B).comp α = α := ext fun i => by simp
@[simp] lemma comp_id (α : A.Arrow B) : α.comp (id A) = α := ext fun i => by simp
lemma comp_assoc (γ : C.Arrow D) (β : B.Arrow C) (α : A.Arrow B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := ext fun i => CxSh.Arrow.comp_assoc ..
end Arrow
structure Hom (A : Coeffs S) (B : Coeffs S) where
  app (i : J) : (A.obj i).Hom (B.obj i)
  commute {i j : J} (f : i ⟶ j) (p : (S.obj i).pt) :
    (B.atPt f p).comp ((app j).app (S.map f p)) =
      ((app i).app p).comp (A.atPt f p)
namespace Hom
variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S} {D : Coeffs S}
lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e; cases e; rfl
 lemma ext {α β : A.Hom B} (h : ∀ i, α.app i = β.app i) : α = β :=
  app_injective (funext h)
lemma naturality (α : A.Hom B) {i j : J} (f : i ⟶ j) :
    (B.map f).comp (α.app j).arrow = (α.app i).arrow.comp (A.map f) :=
  CxSh.Arrow.ext ((Geom.id_comp (S.map f)).trans (Geom.comp_id _).symm) fun p =>
    heq_of_eq (α.commute f p)
def arrow (α : A.Hom B) : A.Arrow B where
  app i := (α.app i).arrow
  naturality f := α.naturality f
@[simp] lemma arrow_app (α : A.Hom B) (i) : α.arrow.app i = (α.app i).arrow := rfl
@[simp] lemma arrow_base (α : A.Hom B) : α.arrow.base = .id _ := rfl
def id (A : Coeffs S) : A.Hom A where
  app _ := .id _
  commute _ _ := rfl
def comp (β : B.Hom C) (α : A.Hom B) : A.Hom C where
  app i := (β.app i).comp (α.app i)
  commute f p := by
    rw [CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, β.commute,
      Cx.Hom.comp_assoc, α.commute]
    rfl
@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl
@[simp] lemma comp_app (β : B.Hom C) (α : A.Hom B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl
@[simp] lemma comp_arrow (β : B.Hom C) (α : A.Hom B) :
    (β.comp α).arrow = β.arrow.comp α.arrow := Arrow.ext fun i => CxSh.Hom.comp_arrow ..
@[simp] lemma id_comp (α : A.Hom B) : (id B).comp α = α := rfl
@[simp] lemma comp_id (α : A.Hom B) : α.comp (id A) = α := rfl
lemma comp_assoc (γ : C.Hom D) (β : B.Hom C) (α : A.Hom B) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl
lemma commute_apply (α : A.Hom B) {i j : J} (f : i ⟶ j) (p) (k : ℤ) (x) :
    (B.atPt f p).f k (((α.app j).app (S.map f p)).f k x) =
      ((α.app i).app p).f k ((A.atPt f p).f k x) :=
  congrArg (fun g => g.f k x) (α.commute f p)
instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩
instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
instance : SMul ℤ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => Cx.Hom.ext fun _ _ => by simp [commute_apply]⟩⟩
instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] lemma zero_app (i) : (0 : A.Hom B).app i = 0 := rfl
@[simp] lemma add_app (α β : A.Hom B) (i) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : A.Hom B) (i) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : A.Hom B) (i) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
def Qiso (α : A.Hom B) : Prop := ∀ i, (α.app i).Qiso
end Hom
def pre (A : Coeffs S) (F : I ⥤ J) : Coeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move f := A.move (F.map f)
  move_id i := by
    change A.map (F.map (𝟙 i)) = .id _
    rw [F.map_id, A.map_id]
  move_comp f g := by
    change A.map (F.map (f ≫ g)) = _
    rw [F.map_comp]; exact A.map_comp ..
lemma pre_obj (A : Coeffs S) (F : I ⥤ J) (i) : (A.pre F).obj i = A.obj (F.obj i) := rfl
lemma pre_map (A : Coeffs S) (F : I ⥤ J) {i j} (f : i ⟶ j) :
    (A.pre F).map f = A.map (F.map f) := rfl
def Arrow.pre {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (A.pre F).Arrow (B.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)
lemma Arrow.pre_app {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Arrow.pre_base {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B) (F : I ⥤ J) :
    (α.pre F).base = α.base.pre F := rfl
def Hom.pre {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (A.pre F).Hom (B.pre F) where
  app i := α.app (F.obj i)
  commute f := α.commute (F.map f)
lemma Hom.pre_app {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) (i) :
    (α.pre F).app i = α.app (F.obj i) := rfl
@[simp] lemma Hom.pre_arrow {A : Coeffs S} {B : Coeffs S} (α : A.Hom B) (F : I ⥤ J) :
    (α.pre F).arrow = α.arrow.pre F := rfl
def preMap (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.pre G).Arrow (A.pre F) where
  app i := A.map (η.app i)
  naturality f := by dsimp [pre_map]; exact (A.map_comp (F.map f) (η.app _)).symm.trans ((congrArg A.map (η.naturality f)).trans (A.map_comp (η.app _) (G.map f)))
lemma preMap_app (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.map (η.app i) := rfl
@[simp] lemma preMap_base (A : Coeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    (A.preMap η).base = S.preMap η := rfl
@[simp] lemma preMap_id (A : Coeffs S) (F : I ⥤ J) :
    A.preMap (𝟙 F) = .id _ := Arrow.ext fun i => A.map_id _
lemma preMap_comp (A : Coeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (θ : G ⟶ H) :
    A.preMap (η ≫ θ) = (A.preMap η).comp (A.preMap θ) := Arrow.ext fun i => A.map_comp ..
lemma Arrow.pre_naturality {A : Coeffs S} {B : Coeffs T} (α : A.Arrow B)
    {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).comp (α.pre G) = (α.pre F).comp (A.preMap η) := Arrow.ext fun i => α.naturality _
def const (S : Sites J) (X : Cx) : Coeffs S where
  obj i := .const (S.obj i) X
  move f := (CxSh.Arrow.const (S.map f) (.id X)).hom
  move_id i := CxSh.Arrow.ext (S.map_id i) fun _ => .refl _
  move_comp f g := CxSh.Arrow.ext (S.map_comp f g) fun _ => .refl _
lemma const_obj (S : Sites J) (X : Cx) (i) :
    (const S X).obj i = .const (S.obj i) X := rfl
lemma const_map (S : Sites J) (X : Cx) {i j} (f : i ⟶ j) :
    (const S X).map f = .const (S.map f) (.id _) := rfl
def Arrow.const (g : T.Map S) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (const S X).Arrow (const T Y) where
  app i := .const (g.app i) u
  naturality f := CxSh.Arrow.ext (g.naturality f).symm fun _ => .refl _
@[simp] lemma Arrow.const_base (g : T.Map S) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (Arrow.const g u).base = g := rfl
lemma Arrow.const_app (g : T.Map S) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) (i) :
    (Arrow.const g u).app i = .const (g.app i) u := rfl
@[simp] lemma Arrow.const_id (S : Sites J) (X : Cx) :
    Arrow.const (.id S) (.id X) = Arrow.id _ := rfl
lemma Arrow.const_comp (g : T.Map S) (h : R.Map T)
    {X : Cx} {Y : Cx} {Z : Cx} (u : Cx.Hom (X) (Y)) (v : Cx.Hom (Y) (Z)) :
    Arrow.const (g.comp h) (v.comp u) = (Arrow.const h v).comp (Arrow.const g u) := rfl
def Hom.const (S : Sites J) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (const S X).Hom (const S Y) where
  app _ := ⟨fun _ => u, fun k => Sheets.map_const _ (u.f k)⟩
  commute _ _ := rfl
@[simp] lemma Hom.const_arrow (S : Sites J) {X : Cx} {Y : Cx} (u : Cx.Hom (X) (Y)) :
    (Hom.const S u).arrow = Arrow.const (.id S) u := rfl
@[simp] lemma Hom.const_id (S : Sites J) (X : Cx) :
    Hom.const S (.id X) = Hom.id _ := rfl
lemma Hom.const_comp (S : Sites J) {X : Cx} {Y : Cx} {Z : Cx}
    (v : Cx.Hom (Y) (Z)) (u : Cx.Hom (X) (Y)) :
    Hom.const S (v.comp u) = (Hom.const S v).comp (Hom.const S u) := rfl
end Coeffs
end OAI361461
end
section
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace OAI361461
variable {X Y Z : Scheme.{0}}
namespace EtSite
abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f
@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  OverSite.map_id _ _
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map ((f ≫ g)) = (map g).comp (map f) :=
  OverSite.map_comp _ _ f g
@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl
end EtSite
end OAI361461
end
end
end
section
section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section
namespace OAI361461
variable {X Y Z : Scheme.{0}} {R : Type} [CommRing R]
lemma spMap_inj {S : Type} [CommRing S] : Function.Injective (Sp.map (A := R) (B := S)) :=
  Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map
lemma isOpenImmersion_of_section (f : Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s : X ⟶ Y) (hs : (s ≫ f) = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W' := P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)
lemma section_rigidity (f : Y ⟶ X) (s : X ⟶ Y) [IsOpenImmersion s]
    (hs : (s ≫ f) = 𝟙 _) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) :
    (((g ≫ f)) ≫ s) = g := by
  rw [← IsOpenImmersion.lift_fac s g h, Category.assoc _ _ f, hs, Category.comp_id]
structure IsStrictCenter (a : X) : Prop where
  section_through : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y), f y = a →
    ∃ s : X ⟶ Y, (s ≫ f) = 𝟙 _ ∧ s a = y
namespace IsStrictCenter
variable {a : X} (ha : IsStrictCenter a)
include ha
lemma isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : a ∈ Set.range f) : IsIso f := by
  obtain ⟨y, h⟩ := h
  obtain ⟨s, hs, -⟩ := ha.section_through f y h
  exact ⟨s, (cancel_mono f).mp (by simp [hs]), hs⟩
lemma eq_top (U : X.Opens) (h : a ∈ U) : U = ⊤ := by
  have := ha.isIso U.ι ⟨⟨a, h⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := U.ι.surjective x
  exact t.property
lemma specializes (x : X) : x ⤳ a := by
  rw [specializes_iff_forall_open]
  intro s hs h
  change x ∈ (⟨s, hs⟩ : X.Opens)
  rw [ha.eq_top ⟨s, hs⟩ h]
  trivial
lemma isClosed : IsClosed ({a} : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx
  exact ((ha.specializes x).antisymm (specializes_iff_mem_closure.mpr hx)).eq
lemma hom_ext {u v : X ⟶ Y} (f : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal f)]
    (h : (u ≫ f) = (v ≫ f)) {T : Scheme.{0}} (p : T ⟶ X)
    (hp : a ∈ Set.range p) (h' : (p ≫ u) = (p ≫ v)) :
    u = v := by
  obtain ⟨t, ht⟩ := hp
  have := OverPoint.isOpenImmersion_equalizer f h
  have := ha.isIso (equalizer.ι u v)
    ⟨equalizer.lift p h' t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, ht]⟩
  exact (cancel_epi _).mp (equalizer.condition u v)
lemma eq_of_center {u v : X ⟶ Y} (f : Y ⟶ X) [IsOpenImmersion (pullback.diagonal f)]
    (hu : (u ≫ f) = 𝟙 _) (hv : (v ≫ f) = 𝟙 _) (h : u a = v a) :
    u = v := by
  have := isOpenImmersion_of_section f v hv
  have H := ha.eq_top (u ⁻¹ᵁ v.opensRange) ⟨a, h.symm⟩
  have w : Set.range u ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    change x ∈ u ⁻¹ᵁ v.opensRange
    rw [H]
    trivial
  simpa [hu] using (section_rigidity f v hv u w).symm
variable {K : Type} [Field K]
lemma section_with (f : Y ⟶ X) [Etale f] (p : Sp K ⟶ Y) (hp : f (p default) = a) :
    ∃ s : X ⟶ Y, (s ≫ f) = 𝟙 _ ∧ (((p ≫ f)) ≫ s) = p := by
  obtain ⟨s, h₁, h₂⟩ := ha.section_through f _ hp
  have := isOpenImmersion_of_section f s h₁
  refine ⟨s, h₁, section_rigidity f s h₁ p ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t default]
  exact ⟨a, h₂⟩
lemma exists_lift (f : Y ⟶ Z) [Etale f] (g : X ⟶ Z)
    (p : Sp K ⟶ Y) (q : Sp K ⟶ X) (hq : q default = a)
    (h : (p ≫ f) = (q ≫ g)) :
    ∃ l : X ⟶ Y, (l ≫ f) = g ∧ (q ≫ l) = p := by
  let t := pullback.lift p q h
  have ht : (t ≫ pullback.snd f g) = q := pullback.lift_snd ..
  obtain ⟨s, h₁, h₂⟩ := ha.section_with (pullback.snd f g) t
    (by rw [← Scheme.Hom.comp_apply, ht, hq])
  refine ⟨(s ≫ pullback.fst _ _), ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp]
  · rw [← Category.assoc, ← ht, h₂]
    exact pullback.lift_fst ..
lemma of_iso (e : X ⟶ Y) [IsIso e] : IsStrictCenter (e a) := by
  constructor
  intro Z f _ z hz
  obtain ⟨s, h₁, h₂⟩ := ha.section_through ((f ≫ inv e)) z
    (by rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  refine ⟨(inv e ≫ s), ?_, ?_⟩
  · apply (cancel_mono (inv e)).mp
    simp [h₁]
  · rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, h₂]
end IsStrictCenter
namespace Hensel
variable [HenselianLocalRing R]
open IsLocalRing
lemma affine_smooth_section {A : Type} [CommRing A]
    (f : Sp A ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ Sp A) (h : (p ≫ f) = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ Sp A, (s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p := by
  obtain ⟨f, rfl⟩ : ∃ f', Sp.map f' = f := ⟨_, Sp.map_pre _⟩
  obtain ⟨p, rfl⟩ : ∃ p', Sp.map p' = p := ⟨_, Sp.map_pre _⟩
  let := f.toAlgebra
  have : Algebra.Smooth R A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (Sp.map f) from inferInstance)
  rw [← Sp.map_comp] at h
  obtain ⟨g, hg⟩ := smooth_lift (R := R) (A := R)
    { p with commutes' := DFunLike.congr_fun (spMap_inj h) }
  refine ⟨Sp.map g.toRingHom, ?_, ?_⟩
  · rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg _ (RingHom.ext g.commutes)
  · rw [← Sp.map_comp]
    exact congrArg _ (RingHom.ext hg)
lemma smooth_section (f : X ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ X) (h : (p ≫ f) = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ X, (s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p := by
  obtain ⟨A, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := p default) (U := ⊤) trivial
  have w : Set.range p ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t default]
  obtain ⟨s, hs₁, hs₂⟩ := affine_smooth_section ((j ≫ f)) (IsOpenImmersion.lift j p w)
    (by rw [IsOpenImmersion.lift_fac_assoc, h])
  exact ⟨(s ≫ j), by rw [Category.assoc, hs₁], by
    rw [← Category.assoc, hs₂, IsOpenImmersion.lift_fac]⟩
lemma exists_lift (f : X ⟶ Y) [Smooth f] (g : Sp R ⟶ Y)
    (p : Sp (ResidueField R) ⟶ X)
    (h : (p ≫ f) = (Sp.map (residue R) ≫ g)) :
    ∃ l : Sp R ⟶ X, (l ≫ f) = g ∧ (Sp.map (residue R) ≫ l) = p := by
  obtain ⟨s, h₁, h₂⟩ := smooth_section (pullback.snd f g) (pullback.lift _ _ h)
    (pullback.lift_snd ..)
  exact ⟨(s ≫ pullback.fst _ _), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp], by
    rw [← Category.assoc, h₂, pullback.lift_fst]⟩
end Hensel
lemma spMap_field_closed [IsLocalRing R] {K : Type} [Field K] (f : R →+* K)
    [IsLocalHom f] (x : Sp K) :
    Sp.map f x = closedPoint R := by
  rw [Subsingleton.elim x (closedPoint K)]
  exact comap_closedPoint f
lemma isStrictCenter_closedPoint (R : Type) [CommRing R] [StrictHenselian R] :
    IsStrictCenter (X := Sp R) (closedPoint R) where
  section_through f _ y hy := by
    obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (Sp.map (residue R)) y
      (hy.trans (spMap_field_closed ..).symm)
    obtain ⟨s, h₁, h₂⟩ := Hensel.smooth_section f p hp₁
    exact ⟨s, h₁, by rw [← h₂, Scheme.Hom.comp_apply, spMap_field_closed] at hp₂; exact hp₂⟩
lemma isStrictCenter_field {K : Type} [Field K] [IsSepClosed K] (a : Sp K) :
    IsStrictCenter a := by
  rw [Subsingleton.elim a (closedPoint K)]
  exact isStrictCenter_closedPoint _
open Polynomial
open scoped Polynomial
namespace StrictHenselian
lemma of_lift_simple [IsLocalRing R] {K : Type*} [Field K] [IsSepClosed K]
    (v : R →+* K) [IsLocalHom v]
    (h : ∀ p : R[X], p.Monic → ∀ a : K, p.eval₂ v a = 0 →
      p.derivative.eval₂ v a ≠ 0 → ∃ r : R, p.IsRoot r ∧ v r = a) :
    StrictHenselian R := by
  let f := ResidueField.lift v
  have he : f.comp (residue R) = v := by ext; simp [f]
  have he₁ (p : R[X]) (a : ResidueField R) : p.eval₂ v (f a) = f (aeval a p) := by
    rw [← he, aeval_def, ResidueField.algebraMap_eq]
    rw [← eval₂_map, eval₂_at_apply, Polynomial.eval_map]
  have : HenselianLocalRing R := by
    apply ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mpr
    intro p hp a ha ha'
    obtain ⟨r, hr, hr'⟩ := h p hp (f a) (by rw [he₁, ha, map_zero])
      (by rw [he₁, _root_.map_ne_zero]; exact ha')
    exact ⟨r, hr, f.injective ((DFunLike.congr_fun he r).trans hr')⟩
  refine ⟨IsSepClosed.of_exists_root _ fun p hm hi hs => ?_⟩
  obtain ⟨a, ha⟩ := IsSepClosed.exists_eval₂_eq_zero f p hi.degree_pos.ne' hs
  have ha' : p.derivative.eval₂ f a ≠ 0 := by
    have := IsCoprime.map hs (eval₂RingHom f a)
    change IsCoprime (p.eval₂ f a) (p.derivative.eval₂ f a) at this
    intro h0; simp [ha, h0] at this
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue R) (p.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)) hm
  rw [derivative_map] at ha'
  rw [eval₂_map, he] at ha ha'
  obtain ⟨r, hr, -⟩ := h q hq a ha ha'
  exact ⟨residue R r, by rw [Polynomial.eval_map, eval₂_at_apply, hr, map_zero]⟩
end StrictHenselian
namespace Hensel
variable {A : Type} [CommRing A] {K : Type} [Field K]
def EtaleLifting (i : A →+* R) (v : R →+* K) : Prop :=
  ∀ {B : Type} [CommRing B] (f : A →+* B), RingHom.Etale f →
    ∀ g : B →+* K, g.comp f = v.comp i →
      ∃ u : B →+* R, u.comp f = i ∧ v.comp u = g
namespace EtaleLifting
variable {i : A →+* R} {v : R →+* K} (h : EtaleLifting i v)
lemma of_scheme
    (h : ∀ {Y : Scheme.{0}} (f : Y ⟶ Sp A) [Etale f]
      (g : Sp K ⟶ Y), (g ≫ f) = (Sp.map v ≫ Sp.map i) →
        ∃ u : Sp R ⟶ Y, (u ≫ f) = Sp.map i ∧ (Sp.map v ≫ u) = g) :
    EtaleLifting i v := by
  intro B _ f hf g he
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr hf
  obtain ⟨u, h₁, h₂⟩ := h (Sp.map f) (Sp.map g)
    (by rw [← Sp.map_comp, he, Sp.map_comp])
  exact ⟨Sp.pre u, spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₁]),
    spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₂])⟩
include h
lemma isUnit (a : A) (ha : IsUnit (v (i a))) : IsUnit (i a) := by
  obtain ⟨u, hu, -⟩ := h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g := v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u
lemma lift_simple (p : A[X]) (hp : p.Monic) (a : K)
    (ha : p.eval₂ (v.comp i) a = 0)
    (ha' : p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r : R, (p.map i).IsRoot r ∧ v r = a := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let := (v.comp i).toAlgebra
  let g := P.lift a ⟨ha, isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u, h₁, h₂⟩ := h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X, ?_, (DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let := i.toAlgebra
  let f : P.Ring →ₐ[A] R := { u with commutes' := DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact (P.hasMap_X.map f).1
end EtaleLifting
end Hensel
lemma isLocalRing_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : IsLocalRing R := by
  have := f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f, ← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)
lemma StrictHenselian.of_approx {K : Type} [Field K] [IsSepClosed K]
    (v : R →+* K)
    (h : ∀ s : Set R, s.Finite →
      ∃ (A : Type) (_ : CommRing A) (i : A →+* R),
        Hensel.EtaleLifting i v ∧ s ⊆ Set.range i) :
    IsLocalHom v ∧ StrictHenselian R := by
  have : IsLocalHom v := by
    constructor
    intro x
    obtain ⟨A, _, i, hi, hx⟩ := h _ (Set.finite_singleton x)
    obtain ⟨a, rfl⟩ := hx (Set.mem_singleton x)
    exact hi.isUnit a
  have := isLocalRing_of_local v
  refine ⟨inferInstance, of_lift_simple v ?_⟩
  intro p hp a ha ha'
  obtain ⟨A, _, i, hi, hr⟩ := h _ (p.support.finite_toSet.image p.coeff)
  have hl : p ∈ lifts i := by
    apply p.lifts_iff_coeff_lifts.mpr
    intro n
    by_cases hn : p.coeff n = 0
    · exact ⟨0, (map_zero i).trans hn.symm⟩
    · exact hr ⟨n, mem_support_iff.mpr hn, rfl⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  rw [derivative_map] at ha'
  rw [eval₂_map] at ha ha'
  exact hi.lift_simple q hq a ha ha'
lemma strict_of_center {a : Sp R} (ha : IsStrictCenter a) :
    StrictHenselian R := by
  obtain ⟨x, rfl⟩ := OverPoint.center_surjective a
  apply (StrictHenselian.of_approx (Sp.pre x.hom) ?_).2
  intro s _
  refine ⟨R, inferInstance, RingHom.id _, Hensel.EtaleLifting.of_scheme ?_, fun r _ => ⟨r, rfl⟩⟩
  intro Y f _ g hg
  exact ha.exists_lift _ _ _ _ (by rw [Sp.map_pre]; rfl) hg
lemma IsStrictCenter.unique {a b : X} (ha : IsStrictCenter a) (hb : IsStrictCenter b) :
    a = b :=
  ((hb.specializes a).antisymm (ha.specializes b)).eq
theorem isStrictCenter_iff (a : X) :
    IsStrictCenter a ↔ ∃ (R : Type) (_ : CommRing R) (_ : StrictHenselian R)
      (e : Sp R ≅ X), e.hom (closedPoint R) = a := by
  constructor
  · intro ha
    obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := a) (U := ⊤) trivial
    have := ha.isIso j hj
    have := strict_of_center (ha.of_iso (inv j))
    exact ⟨R, _, this, asIso j,
      ((isStrictCenter_closedPoint R).of_iso j).unique ha⟩
  · rintro ⟨R, _, _, e, rfl⟩
    exact (isStrictCenter_closedPoint R).of_iso e.hom
end OAI361461
end
end
end
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI361461.OverPoint
variable {X Y : Scheme.{0}}
structure AffineBasis (x : X.GeomPt) where
  Idx : Type
  [order : Preorder Idx]
  [directed : IsDirectedOrder Idx]
  [nonempty : Nonempty Idx]
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  pt (i : Idx) : x.Lift (map i)
  trans {i j : Idx} (h : i ≤ j) : Sp (ring j) ⟶ Sp (ring i)
  trans_id (i : Idx) : trans (le_refl i) = 𝟙 _
  trans_comp {i j k : Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (trans h₂ ≫ trans h₁) = trans (h₁.trans h₂)
  trans_map {i j : Idx} (h : i ≤ j) : (trans h ≫ map i) = map j
  pt_trans {i j : Idx} (h : i ≤ j) : ((pt j).hom ≫ trans h) = (pt i).hom
  dominates (i : Idx) {Y : Scheme.{0}} (f : Y ⟶ Sp (ring i)) [Etale f]
    (t : (pt i).up.Lift f) :
    ∃ j, ∃ h : i ≤ j, ∃ g : Sp (ring j) ⟶ Y, (g ≫ f) = trans h ∧ ((pt j).hom ≫ g) = t.hom
namespace AffineBasis
noncomputable instance _inst_2dc2_order_1 : {X : AlgebraicGeometry.Scheme.{0}} → {x : X.GeomPt} → (self : OAI361461.OverPoint.AffineBasis x) → Preorder.{0} self.Idx := @_root_.OAI361461.OverPoint.AffineBasis.order
noncomputable instance _inst_2dc2_directed_2 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x), IsDirectedOrder.{0} self.Idx := @_root_.OAI361461.OverPoint.AffineBasis.directed
noncomputable instance _inst_2dc2_nonempty_3 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x), Nonempty.{1} self.Idx := @_root_.OAI361461.OverPoint.AffineBasis.nonempty
noncomputable instance _inst_2dc2_cr_4 : {X : AlgebraicGeometry.Scheme.{0}} → {x : X.GeomPt} → (self : OAI361461.OverPoint.AffineBasis x) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI361461.OverPoint.AffineBasis.cr
noncomputable instance _inst_2dc2_et_5 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI361461.OverPoint.AffineBasis.et
@[simp] theorem _simp_trans_id {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) (i : self.Idx) : self.trans (le_refl i) = 𝟙 _ := self.trans_id i
@[simp] theorem _simp_trans_comp {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) {i j k : self.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) : (self.trans h₂ ≫ self.trans h₁) = self.trans (h₁.trans h₂) := self.trans_comp h₁ h₂
@[simp] theorem trans_comp_assoc {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) {i j k : self.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) {Z : AlgebraicGeometry.Scheme.{0}} (h : AlgebraicGeometry.Sp (self.ring i) ⟶ Z) : (self.trans h₂ ≫ ((self.trans h₁ ≫ h))) = (self.trans (h₁.trans h₂) ≫ h) := by rw [← CategoryTheory.Category.assoc, self.trans_comp h₁ h₂]
@[simp] theorem _simp_2dc2_trans_map_8 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) (self.map i)) (self.map j) := @_root_.OAI361461.OverPoint.AffineBasis.trans_map
@[simp] theorem trans_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.map i) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.map j) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.AffineBasis.trans_map]
@[simp] theorem _simp_2dc2_pt_trans_9 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.hom.{1} (self.pt j)) (self.trans h)) (OAI361461.OverPoint.Lift.hom.{1} (self.pt i)) := @_root_.OAI361461.OverPoint.AffineBasis.pt_trans
@[simp] theorem pt_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI361461.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} (self.ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.hom.{1} (self.pt j)) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.hom.{1} (self.pt i)) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.AffineBasis.pt_trans]
variable {x : X.GeomPt} (B : x.AffineBasis)
lemma exists_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ i, ∃ g : Sp (B.ring i) ⟶ Y, (g ≫ f) = B.map i ∧ ((B.pt i).hom ≫ g) = t.hom := by
  obtain ⟨i⟩ := B.nonempty
  let p := pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j, h, g, hg₁, hg₂⟩ := B.dominates i (pullback.fst (B.map i) f)
    ⟨p, pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j, (g ≫ pullback.snd _ _), ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, trans_map]
  · rw [← Category.assoc, hg₂]; exact pullback.lift_snd ..
end AffineBasis
structure SmallAtlas (X : Scheme.{0}) where
  Idx : Type
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  covers {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y) :
    ∃ i, ∃ g : Sp (ring i) ⟶ Y, IsOpenImmersion g ∧ (g ≫ f) = map i ∧ y ∈ Set.range g
noncomputable instance _inst_2dc2_cr_10 : {X : AlgebraicGeometry.Scheme.{0}} → (self : OAI361461.OverPoint.SmallAtlas X) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI361461.OverPoint.SmallAtlas.cr
noncomputable instance _inst_2dc2_et_11 : ∀ {X : AlgebraicGeometry.Scheme.{0}} (self : OAI361461.OverPoint.SmallAtlas X) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI361461.OverPoint.SmallAtlas.et
instance : Nonempty (SmallAtlas X) := by
  let e := equivSmallModel.{0} X.AffineEtale
  let R (i) := (e.inverse.obj i).left.unop
  refine ⟨{
    Idx := SmallModel.{0} X.AffineEtale
    ring := fun i => R i
    map := fun i => (e.inverse.obj i).hom
    et := fun i => (e.inverse.obj i).prop
    covers := ?_
  }⟩
  intro Y f _ y
  obtain ⟨A, g, hg, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
  let U := Scheme.AffineEtale.mk ((g ≫ f))
  let i := e.functor.obj U
  let h := (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l : Sp (R i) ⟶ Spec A := h.hom.left
  have : IsIso l := CategoryTheory.Functor.map_isIso (CategoryTheory.Over.forget X) h.hom
  refine ⟨i, (l ≫ g), inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b, hb⟩ := l.surjective a
    exact ⟨b, show g (l b) = _ by rw [hb, ha]⟩
namespace SmallAtlas
variable (A : SmallAtlas X) (x : X.GeomPt)
structure Nbhd where
  i : A.Idx
  pt : x.Lift (A.map i)
namespace Nbhd
variable {A x}
abbrev sp (N : A.Nbhd x) := Sp (A.ring N.i)
abbrev map (N : A.Nbhd x) : N.sp ⟶ X := A.map N.i
structure Hom (M N : A.Nbhd x) where
  left : M.sp ⟶ N.sp
  w : (left ≫ N.map) = M.map
  fac : (M.pt.hom ≫ left) = N.pt.hom
theorem _root_.OAI361461.OverPoint.SmallAtlas.Nbhd.Hom.ext {X : AlgebraicGeometry.Scheme.{0}} {A : OAI361461.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N} : Eq.{1} x_1.left y.left → Eq.{1} x_1 y := by cases x_1; cases y; intros; simp_all
theorem _root_.OAI361461.OverPoint.SmallAtlas.Nbhd.Hom.ext_iff {X : AlgebraicGeometry.Scheme.{0}} {A : OAI361461.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N} : Eq.{1} x_1 y ↔ Eq.{1} x_1.left y.left := by cases x_1; cases y; simp
@[simp] theorem _simp_2dc2_w_12 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI361461.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left N.map) M.map := @_root_.OAI361461.OverPoint.SmallAtlas.Nbhd.Hom.w
@[simp] theorem Hom.w_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI361461.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left (CategoryTheory.CategoryStruct.comp.{0, 1} N.map h)) (CategoryTheory.CategoryStruct.comp.{0, 1} M.map h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.SmallAtlas.Nbhd.Hom.w]
@[simp] theorem _simp_2dc2_fac_13 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI361461.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.hom.{1} M.pt) self.left) (OAI361461.OverPoint.Lift.hom.{1} N.pt) := @_root_.OAI361461.OverPoint.SmallAtlas.Nbhd.Hom.fac
@[simp] theorem Hom.fac_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI361461.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} N.sp Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.hom.{1} M.pt) (CategoryTheory.CategoryStruct.comp.{0, 1} self.left h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.hom.{1} N.pt) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.SmallAtlas.Nbhd.Hom.fac]
instance : SmallCategory (A.Nbhd x) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨(f.left ≫ g.left), by simp, by simp⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
variable (A)
private lemma factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ N : A.Nbhd x, ∃ g : N.sp ⟶ Y, (g ≫ f) = N.map ∧ (N.pt.hom ≫ g) = t.hom := by
  obtain ⟨i, g, hg, h, ht⟩ := A.covers f t.up.center
  obtain ⟨s⟩ := (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i, s.hom, by rw [← h, s.fac_assoc]; exact t.fac⟩, g, h, s.fac⟩
variable {A}
private lemma factor' (N : A.Nbhd x) {f : Y ⟶ N.sp} [Etale f] (t : N.pt.up.Lift f) :
    ∃ M : A.Nbhd x, ∃ u : M ⟶ N, ∃ g : M.sp ⟶ Y,
      (g ≫ f) = u.left ∧ (M.pt.hom ≫ g) = t.hom := by
  obtain ⟨M, g, h₁, h₂⟩ := factor A (x := x) (f := (f ≫ N.map))
    ⟨t.hom, by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M, ⟨(g ≫ f), by rwa [Category.assoc], ?_⟩, g, rfl, h₂⟩
  rw [← Category.assoc, h₂]; exact t.fac
instance : IsCofiltered (A.Nbhd x) where
  nonempty := by
    obtain ⟨N, -⟩ := factor A (x := x) (f := 𝟙 X) ⟨x.hom, Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N := by
    let p := pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T, u, g, h₁, h₂⟩ := factor' M (f := pullback.fst M.map N.map)
      ⟨p, pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T, u, ⟨(g ≫ pullback.snd _ _), ?_, ?_⟩, trivial⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁, u.w]
    · rw [← Category.assoc, h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v := by
    have := isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩ := (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T, a, g, h, -⟩ := factor' M t
    refine ⟨T, a, Hom.ext ?_⟩
    change (a.left ≫ u.left) = (a.left ≫ v.left)
    rw [← h, Category.assoc, Category.assoc, equalizer.condition]
private lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, (v ≫ f) = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F ((F.map p ≫ g ≫ f)) (F.map q)
  exact ⟨k, (t ≫ q), (F.map t ≫ F.map p ≫ g), by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩
open Opposite
variable (A x) in
include A in
private theorem basis_exists : Nonempty (AffineBasis x) := by
  obtain ⟨I, _, _, _, G, _⟩ := IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F := G.leftOp
  have : F.Initial := by unfold F; infer_instance
  refine ⟨{
    Idx := I
    ring := fun i => A.ring (F.obj (op i)).i
    map := fun i => (F.obj (op i)).map
    pt := fun i => (F.obj (op i)).pt
    trans := fun h => (F.map (homOfLE h).op).left
    trans_id := fun i => congrArg Hom.left (F.map_id _)
    trans_comp := ?_
    trans_map := fun _ => Hom.w _
    pt_trans := fun _ => Hom.fac _
    dominates := ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M, u, g, h₁, h₂⟩ := factor' (F.obj (op i)) t
    obtain ⟨k, p, q, h⟩ := factors_initial F u
    refine ⟨k.unop, leOfHom p.unop, (q.left ≫ g), ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc, h₂]
end Nbhd
end SmallAtlas
instance (x : X.GeomPt) : Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty : SmallAtlas X) x
def basis (x : X.GeomPt) : AffineBasis x := Classical.ofNonempty
end OAI361461.OverPoint
end
end
end
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    ((f ≫ g)).appTop z = f.appTop (g.appTop z) := rfl
lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl
namespace Sp
@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r
@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x
def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))
lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl
lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = (X.toSpecΓ ≫ map f) := rfl
@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl
@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]
@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]
lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj ((f ≫ g)) r = f.appTop (adj g r) := rfl
@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj ((f ≫ map g)) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]
@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm
lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]
end Sp
namespace Scheme.pt
def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom
lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl
lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _
@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)
lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl
@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl
@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]
@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]
variable [IsLocalRing A]
@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)
lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']
lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _
lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]
lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _
end Scheme.pt
lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]
lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]
lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]
namespace Scheme.Hom
def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom
@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl
@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl
@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    ((f ≫ g)).unitMap u = f.unitMap (g.unitMap u) := rfl
end Scheme.Hom
namespace Scheme.pt
def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom
@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl
@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)
lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl
end Scheme.pt
end AlgebraicGeometry
end
end
end
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI361461.OverPoint
variable {X Y Z : Scheme.{0}} (x : X.GeomPt)
section
abbrev Idx := x.basis.Idx
abbrev stage (i : x.Idx) : X.EtChart := .of (x.basis.map i)
def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)
@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _
lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)
lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])
end
private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)
def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)
section
def O : Type := x.locRing
instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)
abbrev loc := Sp x.O
end
def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i
section
@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm
lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩
lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩
lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩
def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)
@[simp]
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    (x.proj j ≫ x.basis.trans h) = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))
lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), (p j ≫ x.basis.trans e) = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, (f ≫ x.proj i) = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]
lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, (f ≫ x.proj i) = (g ≫ x.proj i)) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]
def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  (x.proj i ≫ x.basis.map i)
@[simp]
lemma proj_map (i : x.Idx) :
    (x.proj i ≫ x.basis.map i) = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = (x.proj j ≫ x.basis.map j)
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]
lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, (Sp.map v ≫ x.proj i) = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩
def val : x.O →+* x.Ω := x.val_exists.choose
lemma val_proj (i : x.Idx) : (Sp.map x.val ≫ x.proj i) = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i
lemma val_locMap : (Sp.map x.val ≫ x.locMap) = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]
def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩
abbrev locPt : x.loc.GeomPt := x.locLift.up
lemma locPt_hom : x.locPt.hom = Sp.map x.val := rfl
@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up
@[simp]
lemma locPt_locMap : (x.locPt.hom ≫ x.locMap) = x.hom := x.val_locMap
@[simp]
lemma locPt_proj (i : x.Idx) : (x.locPt.hom ≫ x.proj i) = (x.basis.pt i).hom := x.val_proj i
lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = (Sp.map x.val ≫ x.proj i) at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨(x.proj j ≫ g), by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩
private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩
instance : StrictHenselian x.O := x.strict_aux.2
instance : IsLocalHom x.val := x.strict_aux.1
@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _
lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _
end
end OAI361461.OverPoint
section
namespace OAI361461
variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]
class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : (a ≫ f) = (p ≫ g)) :
    ∃ l : T ⟶ X, (l ≫ f) = g ∧ (p ≫ l) = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : (u ≫ f) = (v ≫ f)) (e : (p ≫ u) = (p ≫ v)) : u = v
namespace StrictUniqueLift
lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : (a ≫ f) = (p ≫ g)) :
    ∃ l : T ⟶ X, (l ≫ f) = g ∧ (p ≫ l) = a := existsLift p h g a w
lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : (u ≫ f) = (v ≫ f)) (e : (p ≫ u) = (p ≫ v)) : u = v := homExt p h w e
instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift ((f ≫ g)) where
  existsLift p h k a w := by
    obtain ⟨b, hb, h'⟩ := exists_lift g p h k ((a ≫ f)) (by rwa [Category.assoc])
    obtain ⟨l, hl, h''⟩ := exists_lift f p h b a h'.symm
    exact ⟨l, by rw [← Category.assoc, hl, hb], h''⟩
  homExt p h u v w e := by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc, ← Category.assoc, e]
lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift ((f ≫ g))] : StrictUniqueLift f where
  existsLift p h k a w := by
    obtain ⟨l, hl, e⟩ := exists_lift ((f ≫ g)) p h ((k ≫ g)) a
      (by rw [← Category.assoc, w, Category.assoc])
    exact ⟨l, ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc, e, w]), e⟩
  homExt p h _ _ w e := ext ((f ≫ g)) p h
    (by rw [← Category.assoc, ← Category.assoc, w]) e
lemma base_change {S : Scheme.{0}} {i : X ⟶ Y} {j : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (H : IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w := by
    obtain ⟨b, hb, e⟩ := exists_lift f p h ((k ≫ g)) ((a ≫ i))
      (by rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    obtain ⟨l, h₁, h₂⟩ := H.exists_lift b k hb
    exact ⟨l, h₂, H.hom_ext (by rw [Category.assoc, h₁, e])
      (by rw [Category.assoc, h₂, w])⟩
  homExt p h _ _ w e := H.hom_ext (ext f p h
    (by rw [Category.assoc, Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    (by rw [← Category.assoc, ← Category.assoc, e])) w
end StrictUniqueLift
namespace OverPoint
variable (x : X.GeomPt)
instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g ((a ≫ x.proj i)) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])
lemma factor_loc (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    (g : T ⟶ X) (m : Sp K ⟶ Sp x.Ω) (w : (m ≫ x.hom) = (p ≫ g)) :
    ∃ l : T ⟶ x.loc, (l ≫ x.locMap) = g ∧ (p ≫ l) = (m ≫ x.locPt.hom) :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])
lemma loc_ext (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    {u v : T ⟶ x.loc} (w : (u ≫ x.locMap) = (v ≫ x.locMap)) (e : (p ≫ u) = (p ≫ v)) :
    u = v := StrictUniqueLift.ext _ p h w e
lemma locMap_isIso (h : IsStrictCenter x.center) : IsIso x.locMap := by
  obtain ⟨s, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s, x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_, h₁⟩
  rw [← Category.assoc, x.locPt_locMap, h₂, Category.comp_id]
lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : (u ≫ f) = (v ≫ f)) (e : (x.locPt.hom ≫ u) = (x.locPt.hom ≫ v)) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e
namespace Lift
variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
lemma span_exists : ∃ l : x.loc ⟶ Y, (l ≫ f) = x.locMap ∧ (x.locPt.hom ≫ l) = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
def span : x.loc ⟶ Y := t.span_exists.choose
@[simp] lemma span_fac : (t.span ≫ f) = x.locMap :=
  t.span_exists.choose_spec.1
@[simp] lemma span_fac_assoc {W : Scheme.{0}} (h : X ⟶ W) : (t.span ≫ ((f ≫ h))) = (x.locMap ≫ h) := by rw [← Category.assoc, t.span_fac]
@[simp] lemma locPt_span : (x.locPt.hom ≫ t.span) = t.hom :=
  t.span_exists.choose_spec.2
@[simp] lemma locPt_span_assoc {W : Scheme.{0}} (h : Y ⟶ W) : (x.locPt.hom ≫ ((t.span ≫ h))) = (t.hom ≫ h) := by rw [← Category.assoc, t.locPt_span]
lemma eq_span (u : x.loc ⟶ Y) (w : (u ≫ f) = x.locMap)
    (e : (x.locPt.hom ≫ u) = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])
lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : (g ≫ f') = f) :
    (t.post g w).span = (t.span ≫ g) := by
  symm
  exact eq_span _ _ (by simp [w]) (by rw [← Category.assoc, t.locPt_span]; rfl)
lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩
instance : StrictUniqueLift t.span := by
  have : StrictUniqueLift ((t.span ≫ f)) := by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f
end Lift
@[simp]
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = (t.span ≫ i.left) := t.span_post i.left i.w
@[simp] lemma span_proj (i : x.Idx) : (x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm
@[simp] lemma span_locLift : x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm
variable (f : X ⟶ Y)
lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    (l ≫ (x.push f).locMap) = (x.locMap ≫ f) ∧
    (x.locPt.hom ≫ l) = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose
@[simp]
lemma mapLoc_locMap :
    (x.mapLoc f ≫ (x.push f).locMap) = (x.locMap ≫ f) :=
  (x.mapLoc_exists f).choose_spec.1
@[simp]
lemma locPt_mapLoc :
    (x.locPt.hom ≫ x.mapLoc f) = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2
@[simp] lemma locPt_mapLoc_assoc {W : Scheme.{0}} (h : (x.push f).loc ⟶ W) : (x.locPt.hom ≫ ((x.mapLoc f ≫ h))) = ((x.push f).locPt.hom ≫ h) := by rw [← Category.assoc, x.locPt_mapLoc f]
@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)
def mapLocTo (y : Y.GeomPt) (h : x.push f = y) : x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f
@[simp]
lemma mapLocTo_locMap (y : Y.GeomPt) (h : x.push f = y) :
    (x.mapLocTo f y h ≫ y.locMap) = (x.locMap ≫ f) := by
  subst y; exact mapLoc_locMap ..
@[simp] lemma mapLocTo_locMap_assoc (y : Y.GeomPt) (h : x.push f = y) {W : Scheme.{0}} (u : Y ⟶ W) :
    (x.mapLocTo f y h ≫ ((y.locMap ≫ u))) = (x.locMap ≫ ((f ≫ u))) := by
  rw [← Category.assoc, x.mapLocTo_locMap f y h, Category.assoc]
@[simp] lemma push_mapLocTo (y : Y.GeomPt) (h : x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt := by
  subst y; exact push_mapLoc ..
lemma mapLocTo_rfl : x.mapLocTo f _ rfl = x.mapLoc f := rfl
@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))
lemma mapLocTo_comp (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) :
    (x.mapLocTo f y h ≫ y.mapLocTo g z k) =
      x.mapLocTo ((f ≫ g)) z (by rw [push_comp, h, k]) :=
  x.ext_loc z.locMap (by rw [Category.assoc, mapLocTo_locMap, mapLocTo_locMap_assoc, mapLocTo_locMap])
    ((push_eq_iff ..).mp (by rw [push_comp, push_mapLocTo, push_mapLocTo, push_mapLocTo]))
lemma mapLoc_comp (g : Y ⟶ Z) :
    x.mapLoc ((f ≫ g)) = (x.mapLoc f ≫ (x.push f).mapLoc g) :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm
lemma mapLoc_id : x.mapLoc (𝟙 _) = 𝟙 x.loc := x.mapLocTo_id
lemma span_map {i : Z ⟶ T} {u : Z ⟶ X} {v : T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w : CommSq i u v f) (t : x.Lift u) :
    (x.mapLoc f ≫ (t.map w).span) = (t.span ≫ i) := by
  apply x.ext_loc v
  · rw [Category.assoc, Lift.span_fac, mapLoc_locMap, Category.assoc, w.w,
      Lift.span_fac_assoc]
  · rw [locPt_mapLoc_assoc, Lift.locPt_span, Lift.locPt_span_assoc, Lift.hom_map]
section
variable [StrictUniqueLift f]
@[simp]
lemma mapLoc_span : (x.mapLoc f ≫ (x.taut f).span) = x.locMap :=
  x.ext_loc f (by rw [Category.assoc, Lift.span_fac, mapLoc_locMap]) (by rw [← Category.assoc, x.locPt_mapLoc, Lift.locPt_span]; exact x.locPt_locMap.symm)
instance : IsIso (x.mapLoc f) := by
  obtain ⟨g, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by rw [Lift.locPt_span]; exact x.locPt_locMap)
  exact ⟨g,
    x.ext_loc x.locMap (by rw [Category.assoc, h₁, mapLoc_span, Category.id_comp]) (by rw [← Category.assoc, x.locPt_mapLoc, h₂, Category.comp_id]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc, mapLoc_locMap, ← Category.assoc, h₁, Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc, h₂, x.locPt_mapLoc, Category.comp_id])⟩
instance (y : Y.GeomPt) (h : x.push f = y) : IsIso (x.mapLocTo f y h) := by
  subst y
  rw [mapLocTo_rfl]
  infer_instance
end
variable {x f}
namespace Lift
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
abbrev down : t.up.loc ⟶ x.loc := t.up.mapLocTo f x t.push_up
@[simp]
lemma down_span : (t.down ≫ t.span) = t.up.locMap := by
  induction x, t using Lift.induction with
  | taut y => exact y.mapLoc_span f
omit [StrictUniqueLift f] in
@[simp]
lemma locPt_down : (t.up.locPt.hom ≫ t.down) = x.locPt.hom := by
  induction x, t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f
end Lift
variable (x f)
def mapO : (x.push f).O →+* x.O := Sp.pre (x.mapLoc f)
@[simp] lemma spMap_mapO : Sp.map (x.mapO f) = x.mapLoc f := Sp.map_pre _
@[simp] lemma val_mapO (a : (x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp, spMap_mapO]; exact x.locPt_mapLoc f)) a
instance : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)
lemma mapO_id : x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))
lemma mapO_comp (g : Y ⟶ Z) :
    x.mapO ((f ≫ g)) = (x.mapO f).comp ((x.push f).mapO g) := by
  have h : Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      (x.mapLoc f ≫ (x.push f).mapLoc g) := by
    rw [Sp.map_comp, spMap_mapO, spMap_mapO]
  exact spMap_inj ((x.spMap_mapO ((f ≫ g))).trans ((x.mapLoc_comp f g).trans h.symm))
lemma bijective_pre {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A)
    [IsIso g] : Function.Bijective (Sp.pre g) := by
  have l : (Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r : (Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g := Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_, DFunLike.congr_fun r b⟩⟩
lemma bijective_mapO [StrictUniqueLift f] : Function.Bijective (x.mapO f) :=
  bijective_pre _
def locPoint : X.pt x.O := ⟨x.locMap⟩
@[simp]
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt
lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.mapLoc_locMap f)
def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint
instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance
lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..
lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl) := by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map, ptOs_ofOs, locPoint_mapO]
  rw [← x.ptOs_ofOs, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map]
  rfl
def germ : Γ(X, ⊤) →+* x.O := x.locPoint.evalΓ
lemma germ_def (s : Γ(X, ⊤)) : x.germ s = Sp.global.symm (x.locMap.appTop s) := rfl
lemma ofOs_germOs_top (s : Γ(X, ⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..
lemma germ_naturality (s : Γ(Y, ⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, locPoint_mapO]
  rfl
lemma val_locPoint : x.locPoint.map x.val = x.pt := Scheme.pt.ext x.val_locMap
lemma val_germ (s : Γ(X, ⊤)) : x.val (x.germ s) = x.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, val_locPoint]
lemma germ_isUnit (s : Γ(X, ⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s := by
  rw [← x.support_locPoint, Scheme.pt.support_basicOpen_iff_evalΓ, germ]
end OverPoint
end OAI361461
@[simp] theorem _root_.OAI361461.OverPoint.locPt_locMap_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.hom.{1} (OAI361461.OverPoint.locPt x)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.locMap x) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.hom.{1} x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.locPt_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI361461.OverPoint.Lift.down_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI361461.StrictUniqueLift f] (t : OAI361461.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} t.down (CategoryTheory.CategoryStruct.comp.{0, 1} t.span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.up.{1} t).locMap h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.Lift.down_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI361461.OverPoint.mapLoc_locMap_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.push.{1} x f).locMap h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0, 1} f h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.mapLoc_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI361461.OverPoint.proj_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {i j : OAI361461.OverPoint.Idx x} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} ((OAI361461.OverPoint.basis x).ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.proj x j) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI361461.OverPoint.basis x).trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.proj x i) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.proj_trans]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI361461.OverPoint.mapLocTo_comp_assoc {X Y Z : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt) (h : x.push f = y) (k : y.push g = z) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h_1 : z.loc ⟶ Z_1) : (x.mapLocTo f y h ≫ ((y.mapLocTo g z k ≫ h_1))) = (x.mapLocTo ((f ≫ g)) z (by subst y z; rfl) ≫ h_1) := by rw [← CategoryTheory.Category.assoc, _root_.OAI361461.OverPoint.mapLocTo_comp]
@[simp] theorem _root_.OAI361461.OverPoint.mapLoc_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) [inst : OAI361461.StrictUniqueLift f] {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.taut.{1} x f).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.locMap x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.mapLoc_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI361461.OverPoint.proj_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : OAI361461.OverPoint.Idx x) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.proj x i) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI361461.OverPoint.basis x).map i) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.locMap x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.proj_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI361461.OverPoint.locPt_proj_assoc {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : x.Idx) {Z : AlgebraicGeometry.Scheme.{0}} (h : AlgebraicGeometry.Sp (x.basis.ring i) ⟶ Z) : (x.locPt.hom ≫ ((x.proj i ≫ h))) = ((x.basis.pt i).hom ≫ h) := by rw [← CategoryTheory.Category.assoc, x.locPt_proj i]
@[simp] theorem _root_.OAI361461.OverPoint.Lift.locPt_down_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} (t : OAI361461.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI361461.OverPoint.loc x) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.hom.{1} (OAI361461.OverPoint.Lift.up.{1} t).locPt) (CategoryTheory.CategoryStruct.comp.{0, 1} t.down h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.hom.{1} (OAI361461.OverPoint.locPt x)) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.Lift.locPt_down]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI361461.OverPoint.span_map_assoc : ∀ {X Y Z T : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {i : Quiver.Hom.{0, 1} Z T} {u : Quiver.Hom.{0, 1} Z X} {v : Quiver.Hom.{0, 1} T Y} [inst : OAI361461.StrictUniqueLift u] [inst_1 : OAI361461.StrictUniqueLift v] (w : CategoryTheory.CommSq.{0, 1} i u v f) (t : OAI361461.OverPoint.Lift.{1} x u) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} T Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.map.{1} t w).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} i h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.span_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI361461.OverPoint.span_res_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {U V : X.EtChart} (t : OAI361461.OverPoint.Lift.{1} x (OAI361461.OverChart.hom.{1} U)) (i : Quiver.Hom.{0, 1} U V) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI361461.OverChart.left.{1} V) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.res.{1} t i).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverChart.Hom.left.{1} i) h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.span_res]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI361461.OverPoint.Lift.span_post_assoc : ∀ {X Y Z : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI361461.StrictUniqueLift f] (t : OAI361461.OverPoint.Lift.{1} x f) (g : Quiver.Hom.{0, 1} Y Z) {f' : Quiver.Hom.{0, 1} Z X} [inst_1 : OAI361461.StrictUniqueLift f'] (w : Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} g f') f) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Z Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI361461.OverPoint.Lift.post.{1} t g w).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} g h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI361461.OverPoint.Lift.span_post]; try rw [CategoryTheory.Category.assoc]
end
end
end
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI361461.OverPoint
variable {X Y : Scheme.{0}} (x : X.GeomPt)
instance {i j : x.Idx} (h : i ≤ j) : Etale (x.basis.trans h) := by
  have : Etale ((x.basis.trans h ≫ x.basis.map i)) := by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)
lemma flat_stageMap {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).Flat := by
  have : Flat (Sp.map (x.stageMap i j h)) := by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this
private lemma spread_rel (i : x.Idx) {ι : Type} [Fintype ι]
    (f : ι → x.basis.ring i) (v : ι → x.O)
    (h : ∑ n, x.ofStage i (f n) * v n = 0) :
    ∃ k, ∃ e : i ≤ k, ∃ w : ι → x.basis.ring k,
      (∀ n, x.ofStage k (w n) = v n) ∧
      ∑ n, x.stageMap i k e (f n) * w n = 0 := by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j, hj⟩ := ((Set.finite_range l).insert i).bddAbove
  have e : i ≤ j := hj (Set.mem_insert _ _)
  have e' (n) : l n ≤ j := hj (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  let b (n) := x.stageMap _ _ (e' n) (a n)
  have hv (n) : x.ofStage j (b n) = v n := by simpa [b] using ha n
  have h' : x.ofStage j (∑ n, x.stageMap _ _ e (f n) * b n) = x.ofStage j 0 := by
    simpa [hv]
  obtain ⟨k, d, hk⟩ := x.ofStage_eq h'
  refine ⟨k, e.trans d, fun n => x.stageMap _ _ d (b n), by simp [hv], ?_⟩
  rw [← x.stageMap_comp]
  simpa using hk
lemma flat_ofStage (i : x.Idx) : (x.ofStage i).Flat := by
  let := (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k, e, w, hv, hw⟩ := x.spread_rel i f v h
  let := (x.stageMap _ _ e).toAlgebra
  obtain ⟨m, a, u, h₁, h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R := x.basis.ring i) (M := x.basis.ring k)).mp
      (x.flat_stageMap e) (f := f) (x := w) hw
  refine ⟨m, a, fun j => x.ofStage k (u j), fun n => ?_, h₂⟩
  rw [← hv n, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul, ofStage_stageMap]
instance (i : x.Idx) : Flat (x.proj i) := Flat.SpecMap_iff.mpr (x.flat_ofStage i)
instance : Flat x.locMap := by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance
lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom := by
  have w : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc, w, e])⟩)
lemma faithfullyFlat_ofOs : x.ofOs.FaithfullyFlat := by
  have h : Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let := x.ofOs.toAlgebra
  have : Module.Flat (X.Os x.center) x.O := Flat.SpecMap_iff.mp h
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
lemma ofOs_injective : Function.Injective x.ofOs := x.faithfullyFlat_ofOs.injective
lemma germ_eq_iff (s t : Γ(X, ⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t := by
  rw [← x.ofOs_injective.eq_iff, x.ofOs_germOs_top, x.ofOs_germOs_top]
lemma ext_germ {s t : Γ(X, ⊤)} (h : ∀ x : X.GeomPt, x.germ s = x.germ t) : s = t := by
  apply X.germOs_ext
  intro y _
  obtain ⟨x, rfl⟩ := center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)
lemma fpqc_ofOs : Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs
lemma ext_locMap {f g : X ⟶ Y}
    (h : ∀ x : X.GeomPt, (x.locMap ≫ f) = (x.locMap ≫ g)) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x, rfl⟩ := center_surjective y
  obtain ⟨_, _⟩ := x.fpqc_ofOs
  have := Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs), Scheme.pt.hom_pt, Scheme.pt.hom_pt,
    ← Category.assoc, ← Category.assoc, e]
  exact h x
lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center} := by
  have w : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have := x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp, (Sp.map x.ofOs).surjective.range_eq, Set.image_univ]
  exact Scheme.range_fromSpecStalk
section
variable (f : Y ⟶ X) [StrictUniqueLift f]
lemma exists_lift_strict (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x.hom) y default h
  obtain ⟨p, rfl⟩ := center_surjective p
  let a := (p.hom ≫ pullback.fst f x.hom)
  let b := (p.hom ≫ pullback.snd f x.hom)
  obtain ⟨l, w, e⟩ := StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a, b, pullback.condition])
  refine ⟨⟨l, w⟩, ?_⟩
  change l default = _
  rw [Subsingleton.elim (default : Sp x.Ω) (b default), ← Scheme.Hom.comp_apply, e]
  exact hp
lemma nonempty_lift_strict : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_, t.apply_center_up⟩, fun ⟨y, hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩
end
lemma nonempty_lift_locMap (y : X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center := by
  rw [nonempty_lift_strict, range_locMap]
  rfl
end OAI361461.OverPoint
end
end
end
section
namespace OAI361461
universe u v w
variable {S : Site}
structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)
instance _inst_RingSh_commRing {S : Site.{u}} (R : RingSh.{u,v} S) (p : S.pt) : CommRing (R.stalk p) := R.instCommRing p
instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩
structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)
instance _inst_ModSh_addCommGroup {S : Site.{u}} {R : RingSh.{u,v} S} (M : ModSh.{u,v,w} R) (p : S.pt) : AddCommGroup (M.stalk p) := M.instAddCommGroup p
instance _inst_ModSh_module {S : Site.{u}} {R : RingSh.{u,v} S} (M : ModSh.{u,v,w} R) (p : S.pt) : Module (R.stalk p) (M.stalk p) := M.instModule p
instance {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩
namespace RingSh
variable (R : RingSh S)
abbrev Fam := S.Fam R
abbrev Raw := ∀ p, R p
abbrev Good {U : S.Obj} := R.sheets.Good (U := U)
instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg
abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul
end RingSh
variable {R : RingSh S}
namespace ModSh
variable (M : ModSh R)
abbrev Fam := S.Fam M
abbrev Raw := ∀ p, M p
abbrev Good {U : S.Obj} := M.sheets.Good (U := U)
instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg
abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance
abbrev toSh : Sh S := ⟨_, M.sheets⟩
end ModSh
abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
abbrev RingSh.toSh (R : RingSh S) := R.self.toSh
structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
namespace RingSh.Hom
variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}
lemma ext {f g : M.Hom N} (h : ∀ p x, f.stalk p x = g.stalk p x) : f = g := by cases f; cases g; congr 1; funext p; exact RingHom.ext (h p)
instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩
def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl
def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := ext fun _ _ => rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := ext fun _ _ => rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := ext fun _ _ => rfl
abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end RingSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}
lemma ext {f g : M.Hom N} (h : ∀ p x, f.stalk p x = g.stalk p x) : f = g := by cases f; cases g; congr 1; funext p; exact LinearMap.ext (h p)
instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩
def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h
@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl
def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)
@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl
@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := ext fun _ _ => rfl
@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := ext fun _ _ => rfl
theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := ext fun _ _ => rfl
abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good
abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good
def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _
@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl
end ModSh.Hom
namespace ModSh.Hom
variable {M : ModSh R} {N : ModSh R}
def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)
instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩
instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩
instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩
instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩
instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩
instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩
instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun f g h ↦ by cases f; cases g; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl
def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl
end ModSh.Hom
structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)
structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)
structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)
instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩
instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩
instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩
end OAI361461
end
section
namespace OAI361461
variable {S : Site}
variable {D : S.pt → Type*} {d : Sheets D}
namespace Sheets
variable {A : S.pt → Type*} {B : S.pt → Type*}
class HasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) : Prop where
  one : a.Global 1
  mul : a.Map₂ a a (fun _ ↦ (· * ·))
class HasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B) : Prop where
  smul : a.Map₂ b b (fun _ ↦ (· • ·))
instance [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩
variable {a : Sheets A} {b : Sheets B} {U : S.Obj}
section
variable [∀ p, SMul (A p) (B p)] [hs : a.HasSMul b]
lemma Good.smul {s : S.Fam A U} {t : S.Fam B U}
    (h : a.Good s) (h' : b.Good t) : b.Good (s • t) :=
  hs.smul h h'
lemma Global.smul {s : ∀ p, A p} {t : ∀ p, B p}
    (h : a.Global s) (h' : b.Global t) : b.Global (s • t) :=
  fun V ↦ hs.smul (h V) (h' V)
instance : SMul (d.Hom a) (d.Hom b) :=
  ⟨fun f g ↦ ⟨f.app • g.app, fun _ _ h ↦ hs.smul (f.map h) (g.map h)⟩⟩
@[simp] lemma Hom.smul_app (f : d.Hom a) (g : d.Hom b) :
    (f • g).app = f.app • g.app := rfl
end
section
variable [∀ p, One (A p)] [∀ p, Mul (A p)]
lemma global_one (a : Sheets A) [hm : a.HasMul] : a.Global 1 := hm.one
lemma good_one (a : Sheets A) [a.HasMul] (U : S.Obj) : a.Good (U := U) 1 :=
  a.global_one U
variable [hm : a.HasMul]
lemma Good.mul {s t : S.Fam A U} (h : a.Good s) (h' : a.Good t) : a.Good (s * t) :=
  hm.mul h h'
lemma Global.mul {s t} (h : a.Global s) (h' : a.Global t) : a.Global (s * t) :=
  fun V ↦ hm.mul (h V) (h' V)
instance : One (d.Hom a) := ⟨⟨1, fun _ _ _ ↦ a.good_one _⟩⟩
instance : Mul (d.Hom a) :=
  ⟨fun f g ↦ ⟨f.app * g.app, fun _ _ h ↦ (f.map h).mul (g.map h)⟩⟩
@[simp] lemma Hom.one_app : (1 : d.Hom a).app = 1 := rfl
@[simp] lemma Hom.mul_app (f g : d.Hom a) : (f * g).app = f.app * g.app := rfl
end
section
variable [∀ p, CommRing (A p)]
lemma Good.pow [a.HasMul] {s : S.Fam A U} (h : a.Good s) (n : ℕ) : a.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact a.good_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h
instance [a.HasMul] : Pow (d.Hom a) ℕ :=
  ⟨fun f n ↦ ⟨f.app ^ n, fun _ _ h ↦ (f.map h).pow n⟩⟩
lemma good_natCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℕ) :
    a.Good (U := U) n := by
  simpa only [nsmul_eq_mul, mul_one] using (a.good_one U).nsmul n
lemma good_intCast (a : Sheets A) [a.Additive] [a.HasMul] (U : S.Obj) (n : ℤ) :
    a.Good (U := U) n := by
  simpa only [zsmul_eq_mul, mul_one] using (a.good_one U).zsmul n
@[simp] lemma Hom.pow_app [a.HasMul] (f : d.Hom a) (n : ℕ) : (f^n).app = f.app ^ n := rfl
variable [a.Additive] [a.HasMul]
instance : NatCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_natCast _ n⟩⟩
instance : IntCast (d.Hom a) := ⟨fun n ↦ ⟨n, fun _ _ _ ↦ a.good_intCast _ n⟩⟩
instance : CommRing (d.Hom a) := by
  apply Function.Injective.commRing Hom.app Hom.app_injective <;> intros <;> rfl
@[simp] lemma Hom.natCast_app (n : ℕ) : (n : d.Hom a).app = n := rfl
@[simp] lemma Hom.intCast_app (n : ℤ) : (n : d.Hom a).app = n := rfl
variable [∀ p, AddCommGroup (B p)] [∀ p, Module (A p) (B p)] [b.Additive] [a.HasSMul b]
instance : Module (d.Hom a) (d.Hom b) where
  one_smul f := Sheets.Hom.ext (one_smul (∀ p, D p → A p) f.app)
  mul_smul f g h := Hom.ext (mul_smul f.app g.app h.app)
  smul_zero f := Hom.ext (smul_zero f.app)
  smul_add f g h := Hom.ext (smul_add f.app g.app h.app)
  add_smul f g h := Hom.ext (add_smul f.app g.app h.app)
  zero_smul f := Hom.ext (zero_smul (∀ p, D p → A p) f.app)
end
end Sheets
variable {R : RingSh S}
instance (R : RingSh S) : R.sheets.HasMul where
  one _ := R.good_one
  mul _ _ _ := R.good_mul
instance (M : ModSh R) : R.sheets.HasSMul M.sheets where
  smul _ _ _ := M.good_smul
abbrev RingSh.Over (R : RingSh S) (d : Sheets D) := d.Hom R.sheets
abbrev RingSh.Sec (R : RingSh S) := R.sheets.Sec
abbrev RingSh.Sections (R : RingSh S) := R.sheets.Sections
abbrev ModSh.Over (M : ModSh R) (d : Sheets D) := d.Hom M.sheets
abbrev ModSh.Sec (M : ModSh R) := M.sheets.Sec
abbrev ModSh.Sections (M : ModSh R) := M.sheets.Sections
variable {U V : S.Obj} {E : S.pt → Type*} {e : Sheets E}
open CategoryTheory
namespace RingSh
variable (R)
def eval (d : Sheets D) (p : S.pt) (x : D p) : R.Over d →+* R p where
  toFun s := s p x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) : R.Sec U →+* R p :=
  R.eval _ p x
def pre (f : e.Hom d) : R.Over d →+* R.Over e where
  toFun s := s.comp f
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
def res (i : V ⟶ U) : R.Sec U →+* R.Sec V :=
  R.pre (S.yonMap i)
variable {R} {T : RingSh S}
def Hom.over (f : R.Hom T) (d : Sheets D) : R.Over d →+* T.Over d where
  toFun s := f.toSheets.comp s
  map_one' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_one (f _))
  map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero (f _))
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (f _) _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_mul (f _) _ _)
def Hom.sec (f : R.Hom T) (U : S.Obj) : R.Sec U →+* T.Sec U := f.over _
def Hom.sections (f : R.Hom T) : R.Sections →+* T.Sections := f.over _
end RingSh
namespace ModSh
variable (M : ModSh R)
def eval (d : Sheets D) (p : S.pt) (x : D p) :
    M.Over d →ₛₗ[R.eval d p x] M p where
  toFun s := s p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev germ (U : S.Obj) (p : S.pt) (x : S.ptOver U p) :
    M.Sec U →ₛₗ[R.germ U p x] M p :=
  M.eval _ p x
def pre (f : e.Hom d) : M.Over d →ₛₗ[R.pre f] M.Over e where
  toFun s := s.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def res (i : V ⟶ U) : M.Sec U →ₛₗ[R.res i] M.Sec V :=
  M.pre (S.yonMap i)
variable {M} {N : ModSh R}
def Hom.over (f : M.Hom N) (d : Sheets D) : M.Over d →ₗ[R.Over d] N.Over d where
  toFun s := f.toSheets.comp s
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (f _) _ _)
  map_smul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_smul (f _) _ _)
def Hom.sec (f : M.Hom N) (U : S.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U :=
  f.over _
def Hom.sections (f : M.Hom N) : M.Sections →ₗ[R.Sections] N.Sections :=
  f.over _
end ModSh
namespace RingSh
variable (M : RingSh S)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : RingSh S}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end RingSh
namespace ModSh
variable (M : ModSh R)
@[simp] lemma eval_apply (p : S.pt) (x : D p) (s : M.Over d) :
    M.eval d p x s = s p x := rfl
lemma germ_apply (p : S.pt) (x : S.ptOver U p) (s : M.Sec U) :
    M.germ U p x s = s p x := rfl
@[simp] lemma pre_apply (f : e.Hom d) (s : M.Over d) (p : S.pt) (x : E p) :
    M.pre f s p x = s p (f p x) := rfl
@[simp] lemma res_apply (i : V ⟶ U) (s : M.Sec U) (p : S.pt) (x : S.ptOver V p) :
    M.res i s p x = s p (S.map i p x) := rfl
variable {M} {N : ModSh R}
@[simp] lemma Hom.over_apply (f : M.Hom N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.over d s p x = f p (s p x) := rfl
@[simp] lemma Hom.sec_apply (f : M.Hom N) (s : M.Sec U) (p : S.pt) (x : S.ptOver U p) :
    f.sec U s p x = f p (s p x) := rfl
@[simp] lemma Hom.sections_apply (f : M.Hom N) (s : M.Sections) (p : S.pt) (x : Unit) :
    f.sections s p x = f p (s p x) := rfl
end ModSh
instance (S : Site) (K : Type*) [CommRing K] : (Sheets.const S K).HasMul where
  one := Sheets.global_const S 1
  mul := Sheets.map₂_const S _
instance (S : Site) (K : Type*) (L : Type*) [SMul K L] :
    (Sheets.const S K).HasSMul (Sheets.const S L) where
  smul := Sheets.map₂_const S _
def RingSh.const (S : Site) (K : Type*) [CommRing K] : RingSh S where
  stalk _ := K
  sheets := Sheets.const S K
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := Sheets.good_one _ _
  good_mul := Sheets.Good.mul
def ModSh.const (S : Site) (K : Type*) [CommRing K]
    (L : Type*) [AddCommGroup L] [Module K L] :
    ModSh (RingSh.const S K) where
  stalk _ := L
  instModule _ := ‹Module K L›
  sheets := Sheets.const S L
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h h' ↦ Sheets.map₂_const S (fun (x : K) (y : L) ↦ x • y) h h'
namespace RingSh.Equiv
variable {M : RingSh S} {N : RingSh S} {P : RingSh S}
def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toRingHom
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toRingHom := rfl
def refl (M : RingSh S) : M.Equiv M where
  stalk _ := RingEquiv.refl _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = RingEquiv.refl _ := rfl
def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := RingEquiv.ofBijective (f p) (h p)
  good := f.good
def overS (f : M.Equiv N) (d : Sheets D) : M.Over d ≃+* N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃+* N.Sec U :=
  f.overS _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.overS d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.overS d).symm s p x = (f p).symm (s p x) := rfl
end RingSh.Equiv
namespace ModSh.Equiv
variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
def toHom (f : M.Equiv N) : M.Hom N where
  stalk p := (f p).toLinearMap
  good := f.good
@[simp] lemma toHom_stalk (f : M.Equiv N) (p : S.pt) : f.toHom p = (f p).toLinearMap := rfl
def refl (M : ModSh R) : M.Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good _ _ h := h
@[simp] lemma refl_stalk (p : S.pt) : refl M p = LinearEquiv.refl _ _ := rfl
def trans (f : M.Equiv N) (g : N.Equiv P) : M.Equiv P where
  stalk p := (f p).trans (g p)
  good _ _ h := g.good (f.good h)
@[simp] lemma trans_stalk (f : M.Equiv N) (g : N.Equiv P) (p : S.pt) :
    f.trans g p = (f p).trans (g p) := rfl
def symm (f : M.Equiv N) : N.Equiv M where
  stalk p := (f p).symm
  good _ _ h := f.good.reflect (fun p ↦ (f p).injective)
    (h.congr fun p _ ↦ ((f p).apply_symm_apply _).symm)
@[simp] lemma symm_stalk (f : M.Equiv N) (p : S.pt) : f.symm p = (f p).symm := rfl
@[simp] lemma symm_symm (f : M.Equiv N) : f.symm.symm = f := rfl
noncomputable def ofBijective (f : M.Hom N) (h : ∀ p, Function.Bijective (f p)) :
    M.Equiv N where
  stalk p := LinearEquiv.ofBijective (f p) (h p)
  good := f.good
def overS (f : M.Equiv N) (d : Sheets D) : M.Over d ≃ₗ[R.Over d] N.Over d where
  __ := f.toHom.over d
  invFun := f.symm.toHom.over d
  left_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).symm_apply_apply _)
  right_inv _ := Sheets.Hom.ext (funext fun p ↦ funext fun _ ↦ (f p).apply_symm_apply _)
abbrev sec (f : M.Equiv N) (U : S.Obj) : M.Sec U ≃ₗ[R.Sec U] N.Sec U :=
  f.overS _
@[simp] lemma over_apply (f : M.Equiv N) (s : M.Over d) (p : S.pt) (x : D p) :
    f.overS d s p x = f p (s p x) := rfl
@[simp] lemma over_symm_apply (f : M.Equiv N) (s : N.Over d) (p : S.pt) (x : D p) :
    (f.overS d).symm s p x = (f p).symm (s p x) := rfl
end ModSh.Equiv
end OAI361461
end
section
noncomputable section
namespace OAI361461
variable {X : Site} {Y : Site} {Z : Site}
namespace Geom
variable (f : Geom X Y) {A : Y.pt → Type*} {B : Y.pt → Type*}
theorem pull_hasMul [∀ p, One (A p)] [∀ p, Mul (A p)] (a : Sheets A) [ha : a.HasMul] :
    (f.pullSheets a).HasMul where
  one := f.pull_global ha.one
  mul := f.pull_map₂ ha.mul
theorem pull_hasSMul [∀ p, SMul (A p) (B p)] (a : Sheets A) (b : Sheets B)
    [h : a.HasSMul b] :
    (f.pullSheets a).HasSMul (f.pullSheets b) where
  smul := f.pull_map₂ h.smul
def pullRing (R : RingSh Y) : RingSh X where
  stalk p := R (f p)
  sheets := f.pullSheets R.sheets
  good_zero := f.pull_global R.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive R.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive R.sheets).neg h
  good_one := f.pull_global R.sheets.global_one _
  good_mul := fun h h' ↦ (f.pull_hasMul R.sheets).mul h h'
def pullMod {R : RingSh Y} (M : ModSh R) : ModSh (f.pullRing R) where
  stalk p := M (f p)
  instModule p := M.instModule (f p)
  sheets := f.pullSheets M.sheets
  good_zero := f.pull_global M.sheets.global_zero _
  good_add := fun h h' ↦ (f.pull_additive M.sheets).add h h'
  good_neg := fun h ↦ (f.pull_additive M.sheets).neg h
  good_smul := fun h h' ↦ (f.pull_hasSMul R.sheets M.sheets).smul h h'
end Geom
variable {f : Geom X Y} {g : Geom Y Z}
structure RingSh.Map (f : Geom X Y) (S : RingSh Y) (R : RingSh X) where
  stalk (p : X.pt) : S (f p) →+* R p
  good : (f.pullSheets S.sheets).Map R.sheets (fun p ↦ stalk p)
variable {R : RingSh X} {S : RingSh Y} {T : RingSh Z}
structure ModSh.Map (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) where
  stalk (p : X.pt) : N (f p) →ₛₗ[φ.stalk p] M p
  good : (f.pullSheets N.sheets).Map M.sheets (fun p ↦ stalk p)
namespace RingSh.Map
instance : CoeFun (Map f S R) (fun _ ↦ ∀ p, S (f p) →+* R p) := ⟨stalk⟩
variable (φ : Map f S R)
abbrev toHom : (f.pullRing S).Hom R where
  stalk := φ
  good := φ.good
abbrev ofHom (h : (f.pullRing S).Hom R) : Map f S R where
  stalk := h
  good := h.good
def rawMap : S.Raw →+* R.Raw where
  toFun s p := φ p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (φ p) _ _
  map_mul' _ _ := funext fun p ↦ map_mul (φ p) _ _
  map_zero' := funext fun p ↦ map_zero (φ p)
  map_one' := funext fun p ↦ map_one (φ p)
lemma rawMap_apply (s : S.Raw) (p : X.pt) : φ.rawMap s p = φ p (s (f p)) := rfl
def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) : S q →+* R p :=
  h ▸ φ p
lemma stalk'_rfl (p : X.pt) : φ.stalk' p _ rfl = φ p := rfl
lemma rawMap_apply' (s : S.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    φ.rawMap s p = φ.stalk' p q h (s q) := by
  subst q; rfl
lemma ext {φ ψ : Map f S R} (h : ∀ p v, φ.stalk p v = ψ.stalk p v) : φ = ψ := by cases φ; cases ψ; congr 1; funext p; exact RingHom.ext (h p)
lemma ext_raw {φ ψ : Map f S R} (h : ∀ s, φ.rawMap s = ψ.rawMap s) : φ = ψ := by
  classical
  apply ext; intro p v
  let s := Function.update (0 : S.Raw) (f p) v
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
def comp (ψ : Map g T S) : Map (g.comp f) T R where
  stalk p := (φ p).comp (ψ (f p))
  good := ψ.good.pull_trans φ.good
lemma comp_stalk (ψ : Map g T S) (p : X.pt) :
    φ.comp ψ p = (φ p).comp (ψ (f p)) := rfl
@[simp] lemma comp_rawMap_apply (ψ : Map g T S) (s : T.Raw) :
    (φ.comp ψ).rawMap s = φ.rawMap (ψ.rawMap s) := rfl
def castBase {f' : Geom X Y} (e : f = f') : Map f' S R := e ▸ φ
@[simp] lemma castBase_rawMap {f' : Geom X Y} (e : f = f') :
    (φ.castBase e).rawMap = φ.rawMap := by
  subst f'; rfl
def ofId {T : RingSh X} (h : T.Hom R) : Map (Geom.id X) T R where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
def toId {T : RingSh X} (h : Map (Geom.id X) T R) : T.Hom R where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
def id (R : RingSh X) : Map (Geom.id X) R R := ofId (Hom.id R)
@[simp] lemma id_rawMap : (id R).rawMap = RingHom.id R.Raw := rfl
def pull (f : Geom X Y) (S : RingSh Y) : Map f S (f.pullRing S) :=
  ofHom (Hom.id _)
end RingSh.Map
variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}
namespace ModSh.Map
instance : CoeFun (Map φ N M) (fun _ ↦ ∀ p, N (f p) →ₛₗ[φ p] M p) := ⟨stalk⟩
variable (u : Map φ N M)
def rawMap : N.Raw →ₛₗ[φ.rawMap] M.Raw where
  toFun s p := u p (s (f p))
  map_add' _ _ := funext fun p ↦ map_add (u p) _ _
  map_smul' _ _ := funext fun p ↦ (u p).map_smulₛₗ _ _
lemma rawMap_apply (s : N.Raw) (p : X.pt) : u.rawMap s p = u p (s (f p)) := rfl
def stalk' (p : X.pt) (q : Y.pt) (h : f p = q) :
    N q →ₛₗ[φ.stalk' p q h] M p := by
  subst q; exact u p
lemma stalk'_rfl (p : X.pt) : u.stalk' p _ rfl = u p := rfl
lemma rawMap_apply' (s : N.Raw) (p : X.pt) (q : Y.pt) (h : f p = q) :
    u.rawMap s p = u.stalk' p q h (s q) := by
  subst q; rfl
lemma ext {u v : Map φ N M} (h : ∀ p w, u.stalk p w = v.stalk p w) : u = v := by cases u; cases v; congr 1; funext p; exact LinearMap.ext (h p)
lemma ext_raw {u v : Map φ N M} (h : ∀ s, u.rawMap s = v.rawMap s) : u = v := by
  classical
  apply ext; intro p w
  let s := Function.update (0 : N.Raw) (f p) w
  simpa only [rawMap_apply, s, Function.update_self] using congrFun (h s) p
def comp (v : Map ψ P N) : Map (φ.comp ψ) P M where
  stalk p := by
    letI : RingHomCompTriple (ψ (f p)) (φ p) ((φ p).comp (ψ (f p))) := ⟨rfl⟩
    exact (LinearMap.comp (σ₁₃ := (φ p).comp (ψ (f p))) (u p) (v (f p)) :
      P (g (f p)) →ₛₗ[(φ p).comp (ψ (f p))] M p)
  good := v.good.pull_trans u.good
lemma comp_stalk_apply (v : Map ψ P N) (p : X.pt) (s : P (g (f p))) :
    u.comp v p s = u p (v (f p) s) := rfl
@[simp] lemma comp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.comp v).rawMap s = u.rawMap (v.rawMap s) := rfl
def castBase {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) : Map φ' N M := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact u
@[simp] lemma castBase_rawMap_apply {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) (s : N.Raw) :
    (u.castBase φ' e h).rawMap s = u.rawMap s := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl
def compAs (v : Map ψ P N) {g' : Geom X Z} (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) :
    Map χ P M :=
  (u.comp v).castBase χ e h
@[simp] lemma compAs_rawMap_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s)) (s : P.Raw) :
    (u.compAs v χ e h).rawMap s = u.rawMap (v.rawMap s) :=
  (u.comp v).castBase_rawMap_apply χ e h s
lemma stalk'_eq_of_rawMap {f' : Geom X Y} {φ' : RingSh.Map f' S R}
    (u' : Map φ' N M) (h : ∀ s, u.rawMap s = u'.rawMap s)
    (p : X.pt) (q : Y.pt) (e : f p = q) (e' : f' p = q) (s : N q) :
    u.stalk' p q e s = u'.stalk' p q e' s := by
  classical
  let t := Function.update (0 : N.Raw) q s
  have H := congrFun (h t) p
  rw [u.rawMap_apply' _ _ _ e, u'.rawMap_apply' _ _ _ e'] at H
  simpa only [t, Function.update_self] using H
lemma comp_stalk'_apply (v : Map ψ P N) (p : X.pt) (q : Y.pt) (r : Z.pt)
    (e : f p = q) (e' : g q = r) (s : P r) :
    (u.comp v).stalk' p r ((congrArg g e).trans e') s =
      u.stalk' p q e (v.stalk' q r e' s) := by
  subst q r; rfl
lemma compAs_stalk'_apply (v : Map ψ P N) {g' : Geom X Z}
    (χ : RingSh.Map g' T R) (e : g.comp f = g')
    (h : ∀ s, χ.rawMap s = φ.rawMap (ψ.rawMap s))
    (p : X.pt) (q : Y.pt) (r : Z.pt) (e₁ : f p = q) (e₂ : g q = r) (s : P r) :
    (u.compAs v χ e h).stalk' p r (by rw [← e, Geom.comp_pt, e₁, e₂]) s =
      u.stalk' p q e₁ (v.stalk' q r e₂ s) := by
  rw [← u.comp_stalk'_apply]
  exact stalk'_eq_of_rawMap _ _ (u.compAs_rawMap_apply v χ e h) _ _ _ _ _
def precomp {N' : ModSh S} (h : N'.Hom N) : Map φ N' M where
  stalk p := (u p).comp (h (f p))
  good := u.good.comp (f.pull_map h.good)
def postcomp {M' : ModSh R} (h : M.Hom M') : Map φ N M' where
  stalk p := (h p).comp (u p)
  good := h.good.comp u.good
@[simp] lemma precomp_stalk {N' : ModSh S} (h : N'.Hom N) (p : X.pt) :
    u.precomp h p = (u p).comp (h (f p)) := rfl
@[simp] lemma postcomp_stalk {M' : ModSh R} (h : M.Hom M') (p : X.pt) :
    u.postcomp h p = (h p).comp (u p) := rfl
@[simp] lemma precomp_rawMap_apply {N' : ModSh S} (h : N'.Hom N) (s : N'.Raw) :
    (u.precomp h).rawMap s = u.rawMap (h.rawMap s) := rfl
@[simp] lemma postcomp_rawMap_apply {M' : ModSh R} (h : M.Hom M') (s : N.Raw) :
    (u.postcomp h).rawMap s = h.rawMap (u.rawMap s) := rfl
def pull (f : Geom X Y) (N : ModSh S) :
    Map (RingSh.Map.pull f S) N (f.pullMod N) where
  stalk p := (LinearMap.id : N (f p) →ₗ[S (f p)] N (f p))
  good := Sheets.Map.id _
variable {M' : ModSh R}
def ofId (h : M.Hom M') : Map (RingSh.Map.id R) M M' where
  stalk := h
  good := by rw [Geom.pull_id]; exact h.good
def toId (h : Map (RingSh.Map.id R) M M') : M.Hom M' where
  stalk := h
  good := by
    have he := h.good
    rw [Geom.pull_id] at he
    exact he
def id (M : ModSh R) : Map (RingSh.Map.id R) M M := ofId (Hom.id M)
@[simp] lemma id_rawMap_apply (s : M.Raw) : (id M).rawMap s = s := rfl
end ModSh.Map
section Sections
variable {D : X.pt → Type*} {E : Y.pt → Type*}
  {d : Sheets D} {e : Sheets E}
namespace RingSh.Map
variable (φ)
def overS (h : d.Hom (f.pullSheets e)) : S.Over e →+* R.Over d where
  toFun s := {
    app p x := φ p (s (f p) (h p x))
    map := φ.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (φ _) _ _)
  map_mul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_mul (φ _) _ _)
  map_one' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_one (φ _))
  map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero (φ _))
def sections : S.Sections →+* R.Sections :=
  φ.overS {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : S.Over e) (p : X.pt) (x : D p) :
    φ.overS h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : S.Sections) (p : X.pt) (x : Unit) :
    φ.sections s p x = φ p (s (f p) x) := rfl
end RingSh.Map
namespace ModSh.Map
variable (u : Map φ N M)
def overS (h : d.Hom (f.pullSheets e)) :
    N.Over e →ₛₗ[φ.overS h] M.Over d where
  toFun s := {
    app p x := u p (s (f p) (h p x))
    map := u.good.comp ((f.pull_map s.map).comp h.map) }
  map_add' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => map_add (u _) _ _)
  map_smul' _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => LinearMap.map_smulₛₗ (u _) _ _)
def sections : N.Sections →ₛₗ[φ.sections] M.Sections :=
  u.overS (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := Sheets.map_from_const fun _ ↦ f.pull_global (Sheets.global_const Y ()) }
@[simp] lemma over_apply (h : d.Hom (f.pullSheets e)) (s : N.Over e) (p : X.pt) (x : D p) :
    u.overS h s p x = u p (s (f p) (h p x)) := rfl
@[simp] lemma sections_apply (s : N.Sections) (p : X.pt) (x : Unit) :
    u.sections s p x = u p (s (f p) x) := rfl
end ModSh.Map
variable {U : X.Obj} {V : Y.Obj}
abbrev RingSh.Map.sec (φ : RingSh.Map f S R) (h : (f.overS V).Sec U) :
    S.Sec V →+* R.Sec U :=
  φ.overS {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
abbrev ModSh.Map.sec (u : ModSh.Map φ N M) (h : (f.overS V).Sec U) :
    N.Sec V →ₛₗ[φ.sec h] M.Sec U :=
  u.overS {
    app := h
    map := by rw [Geom.pull_chart]; exact h.map }
@[simp] lemma RingSh.Map.sec_apply (φ : RingSh.Map f S R) (h : (f.overS V).Sec U)
    (s : S.Sec V) (p : X.pt) (x : X.ptOver U p) :
    φ.sec h s p x = φ p (s (f p) (h p x)) := rfl
@[simp] lemma ModSh.Map.sec_apply (u : ModSh.Map φ N M) (h : (f.overS V).Sec U)
    (s : N.Sec V) (p : X.pt) (x : X.ptOver U p) :
    u.sec h s p x = u p (s (f p) (h p x)) := rfl
end Sections
end OAI361461
end
section
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI361461
open OverPoint
variable {X Y Z : Scheme.{0}}
namespace EtSite
variable {U V W : X.EtChart} {ι : Type*}
lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), (a ≫ f i) = (b ≫ f j) →
      (a.left ≫ g i) = (b.left ≫ g j)) :
    ∃ l : U.left ⟶ Y, ∀ i, ((f i).left ≫ l) = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : (p ≫ (f i).left) = (q ≫ (f j).left) := pullback.condition
  have e : (p ≫ g i) = (q ≫ g j) := hg i j (.of ((p ≫ (V i).hom))) ⟨p, rfl⟩
    ⟨q, show (q ≫ (V j).hom) = (p ≫ (V i).hom) by
      simpa [(f i).w, (f j).w] using congrArg (fun x => CategoryStruct.comp x U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (fun x => CategoryStruct.comp (pullback.lift a b h) x) e
lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), (t.span ≫ a) = (t.span ≫ b)) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]
lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = (v.span ≫ g)) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = (t.span ≫ g) := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = (i.2.span ≫ l)
  rw [← hu i, hg, span_res, Category.assoc, hl]
lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : (g ≫ V.hom) = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩
lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]
def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩
@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl
variable {D : Y.EtChart} {f : X ⟶ Y}
lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).overS D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨(i.left ≫ D.fst f), ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))
lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]
lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).overS D).Global s ↔ ∃ g : X ⟶ D.left, (g ≫ D.hom) = f ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩
lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, (g ≫ V.hom) = 𝟙 X ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨(U.hom ≫ g), by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)
end EtSite
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461
open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace EtSite
abbrev spMap (σ : R →+* S) := map (Sp.map σ)
variable {σ : R →+* S} [Algebra R A]
def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm
@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl
noncomputable local instance _linst_fe69_sp_etale_1 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI361461.EtSite.sp_etale
theorem triangle (s : Sol σ A) :
    (Sp.map s.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)
theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : (g ≫ Sp.map (algebraMap R A)) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩
theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = (x.hom ≫ Sp.map s.toRingHom) := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]
variable [Algebra.Etale R A]
theorem ev_ext (s t : Sol σ A) (h : ∀ x, ev x s = ev x t) : s = t := by
  have hh : Sp.map s.toRingHom = Sp.map t.toRingHom := by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff, ← hom_ev, ← hom_ev, h]
  have he := DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he
theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..
theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩
variable [Algebra R B]
def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩
theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y
theorem hom_ext (f g : A →ₐ[R] B)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), u.comp f = u.comp g) : f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))
theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩
omit [Algebra.Etale R A] in
def evalSelf (x : (Sp R).GeomPt) : Sol x.rv R := ⟨x.rv, fun _ => rfl⟩
theorem global_evalSelf : (sol R R).Global evalSelf := by
  have hu (x : (Sp R).GeomPt) (u : Sol x.rv R) : u = evalSelf x := Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_, _, _, e, s, hs, -⟩ := (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_, _, _, e, hs.congr (fun y _ => hu y _)⟩
theorem global_sol {s : ∀ x : (Sp R).GeomPt, Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f : A →ₐ[R] R, ∀ x, (evalSelf x).comp f = s x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := of_map (B := R) (f := fun x _ => s x) fun _ _ _ => h _
    exact ⟨f, fun x => hf x _⟩
  · rintro ⟨f, hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf
end EtSite
namespace EtSite
variable [Algebra R A]
def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)
@[simp]
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl
theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f) := by
  have w : CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have := DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this
variable [Algebra R S]
def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)
@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl
theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))
end EtSite
namespace Geom
variable {S T : Site}
def sendLoop (f : Geom S T) (x : S.pt) : S.FPath x x →* T.FPath (f x) (f x) where
  toFun := f.sendPath
  map_one' := f.sendPath_refl x
  map_mul' _ _ := f.sendPath_trans _ _
theorem continuous_sendLoop (f : Geom S T) (x : S.pt) : Continuous (f.sendLoop x) :=
  f.continuous_sendPath
end Geom
abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y
namespace Site.FPath
open EtSite
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol
theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol
@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol
@[simp]
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol
@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol
theorem trSol_ev (g : EtPath u v) (s : Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)
theorem trSol_evalSelf (g : EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf
theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s
variable [ConnectedSpace (PrimeSpectrum S)]
theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g : EtPath u v) (s : Sol u.rv B) (f : Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s
theorem trSol_tensor [Algebra R S] (g : EtPath u v) (s : Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s
end Site.FPath
namespace EtSite
open Site
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}
theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _
theorem path_nonempty (x y : (Sp R).GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y
theorem realize {I : Type*} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem fixed (s : Sol x.rv A) (h : ∀ g : EtPath x x, g.trSol s = s) :
    ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s := by
  obtain ⟨t, ht, e⟩ := FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f, hf⟩ := global_sol.mp ht
  exact ⟨f, (hf x).trans e⟩
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩
theorem faithful (f g : A →ₐ[R] B) (h : ∀ s : Sol x.rv B, s.comp f = s.comp g) :
    f = g := by
  have := FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)
theorem full_iso (e : Sol x.rv B ≃ Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (e s) = e (g.trSol s)) :
    ∃ m : A ≃ₐ[R] B, ∀ s, s.comp m.toAlgHom = e s := by
  obtain ⟨f, hf⟩ := full e h
  obtain ⟨g, hg⟩ := full e.symm fun k s =>
    e.injective (by rw [← h, e.apply_symm_apply, e.apply_symm_apply])
  have fg : f.comp g = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg, hf, e.symm_apply_apply]
  have gf : g.comp f = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf, hg, e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf, hf⟩
theorem mem_closure (H : Subgroup (EtPath x x)) (k : EtPath x x)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) → k.trSol s = s) :
    k ∈ closure (H : Set (EtPath x x)) := by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  have eq (g : EtPath x x) : g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq, hv g hg]
theorem dense (H : Subgroup (EtPath x x))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) →
        ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s) :
    Dense (H : Set (EtPath x x)) := fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f, rfl⟩ := h A s hs
  rw [k.trSol_comp, k.trSol_evalSelf]
variable [ConnectedSpace (PrimeSpectrum S)]
theorem pull_fixed {σ : R →+* S} (y : (Sp S).GeomPt)
    (s : Sol (spMap σ y).rv A)
    (h : ∀ g : EtPath y y, ((spMap σ).sendPath g).trSol s = s) :
    ∃ t, ev y t = s := by
  simp only [FPath.trSol, Geom.sendPath_tr] at h
  obtain ⟨r, hr, rfl⟩ := FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t, ht⟩ := of_global hr
  exact ⟨t, ht y⟩
variable [Algebra R S]
theorem send_surjective (R : Type) [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
    [IsIntegrallyClosedIn R S] (y : (Sp S).GeomPt) :
    Function.Surjective ((spMap (algebraMap R S)).sendLoop y) := by
  intro k
  let H := (spMap (algebraMap R S)).sendLoop y
  change k ∈ Set.range H
  apply (isCompact_range ((spMap (algebraMap R S)).continuous_sendLoop y)).isClosed.closure_subset
  refine dense ((spMap (algebraMap R S)).sendLoop y).range ?_ k
  intro A _ _ _ _ s h
  obtain ⟨t, rfl⟩ := pull_fixed (σ := algebraMap R S) y s fun g => h _ ⟨g, rfl⟩
  let := t.toRingHom.toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun r => (t.commutes r).symm
  refine ⟨IsIntegralClosure.lift R R S, Sol.ext fun a => ?_⟩
  change (y.push (Sp.map (algebraMap R S))).rv (IsIntegralClosure.lift R R S a) = y.rv (t a)
  rw [rv_push, RingHom.comp_apply, IsIntegralClosure.algebraMap_lift]
  rfl
private theorem factor {G H I : Type*} [Group G] [Group H] [Group I]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hc : Continuous f) (hs : Function.Surjective f)
    (g : G →* I) (hg : IsLocallyConstant g) (hk : f.ker ≤ g.ker) :
    ∃ h : H →* I, IsLocallyConstant h ∧ ∀ x, h (f x) = g x := by
  let h := f.liftOfSurjective hs ⟨g, hk⟩
  have hf : h.comp f = g := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨h, fun s => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.mp ?_,
    DFunLike.congr_fun hf⟩
  change IsOpen ((h.comp f) ⁻¹' s)
  rw [hf]
  exact hg s
theorem descend [IsIntegrallyClosedIn R S] (y : (EtSite (Sp S)).pt)
    (C : Type) [CommRing C] [Algebra S C] [Algebra.Etale S C] [Module.Finite S C]
    (h : ∀ g : EtPath y y,
      (spMap (algebraMap R S)).sendPath g = 1 → g.trSol (A := C) = .refl _) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B),
      Nonempty (S ⊗[R] B ≃ₐ[S] C) := by
  have l : (sol S C).Lisse := lisse_sol
  have := l.finite y
  obtain ⟨act, hc, ha⟩ := factor _ (Geom.continuous_sendLoop ..)
    (send_surjective R y) _ (FPath.locallyConstant_action l y) (fun g hg => h g hg)
  obtain ⟨B, _, _, _, _, e, he⟩ := realize act hc
  let e' := e.trans (tensor R B y).symm
  have eq (g : EtPath y y) (s) : g.trSol (e' s) = e' (g.trSol s) := by
    apply (tensor R B y).injective
    rw [← g.trSol_tensor]
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply, he]
    rw [show (spMap _).sendPath g = (spMap _).sendLoop y g from rfl, ha]
    rfl
  obtain ⟨m, _⟩ := full_iso e' eq
  exact ⟨B, _, _, inferInstance, inferInstance, ⟨m⟩⟩
end EtSite
namespace EtSite
open scoped Classical
open Site
variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)
theorem transfer_idem {I : Type*} [Fintype I] (b : Module.Basis I R A)
    (P : Sol x.rv A → Sol x.rv B → Prop)
    (h : ∀ (g : EtPath x x) s t, P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c : I → B, IsIdempotentElem (∑ i, c i ⊗ₜ[R] b i) ∧
      ∀ y (g : EtPath x y) s t,
        ∑ i, g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0 := by
  have : Algebra.Etale R (B ⊗[R] A) := .comp _ B _
  have : Module.Finite R (B ⊗[R] A) := .trans B _
  obtain ⟨J, hJ, e⟩ := invariant_idem (fun z : Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp, ← g.trSol_comp]; exact h ..)
  let c := fun i => (b.baseChange B).repr J i
  have Jc : ∑ i, c i ⊗ₜ[R] b i = J := by
    simpa [c, smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c, by rw [Jc]; exact hJ, fun y g s t => ?_⟩
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair t s
  rw [← e y g z, g.trSol_comp, g.trSol_comp, ← Jc]
  simp [← map_mul]
end EtSite
structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)
theorem _root_.OAI361461.EtRoot.ext {R : Type} {inst : CommRing.{0} R} {x y : OAI361461.EtRoot R} : Eq.{1} x.n y.n → Eq.{1} x.t y.t → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI361461.EtRoot.ext_iff {R : Type} {inst : CommRing.{0} R} {x y : OAI361461.EtRoot R} : Eq.{1} x y ↔ Eq.{1} x.n y.n ∧ Eq.{1} x.t y.t := by cases x; cases y; simp
namespace EtRoot
open Polynomial EtSite
theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f,
    add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm
variable (P : EtRoot R)
def poly : R[X] := X ^ P.n - C P.t
theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne
theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit
abbrev Alg := AdjoinRoot P.poly
instance : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable
instance : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis
def root : P.Alg := AdjoinRoot.root P.poly
theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h
def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩
@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..
def equiv (σ : R →+* S) : Sol σ P.Alg ≃ {z : S // z ^ P.n = σ P.t} where
  toFun s := ⟨s P.root, by rw [← map_pow, root_pow, Sol.commutes]⟩
  invFun z := P.lift σ z z.property
  left_inv s := by
    let u := P.lift σ (s P.root) (by rw [← map_pow, root_pow, Sol.commutes])
    have : u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z := Subtype.ext (P.lift_root ..)
abbrev Roots (x : (EtSite (Sp R)).pt) := {z : x.Ω // z ^ P.n = x.rv P.t}
def base (σ : R →+* S) : EtRoot S :=
  ⟨P.n, P.ne, σ P.t, P.t_unit.map σ, by rw [← map_natCast σ]; exact P.n_unit.map σ⟩
variable [ConnectedSpace (PrimeSpectrum R)] {x y z : (EtSite (Sp R)).pt}
def tr (g : EtPath x y) : P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))
@[simp] theorem tr_refl : P.tr (.refl x) = .refl _ := by ext; simp [tr]
@[simp] theorem tr_trans (g : EtPath x y) (k : EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k) := by ext; simp [tr]
theorem locallyConstant_tr : IsLocallyConstant (P.tr (x := x) (y := y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))
def Moves (g : EtPath x y) (u : x.Ω) (v : y.Ω) : Prop :=
  ∃ s : Sol x.rv P.Alg, u = s P.root ∧ v = g.trSol s P.root
theorem moves_tr (g : EtPath x y) (u : P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u, (P.lift_root _ _ u.2).symm, rfl⟩
variable {P} {g : EtPath x y} {u : x.Ω} {v : y.Ω}
theorem Moves.unique (h : P.Moves g u v) {v'} (h' : P.Moves g u v') : v = v' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨s', e, rfl⟩ := h'
  obtain rfl : s = s' := (P.equiv _).injective (Subtype.ext e)
  rfl
theorem Moves.eq_tr (h : P.Moves g u v) {t : P.Roots x} (ht : t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)
theorem moves_of_sol (P : EtRoot R) (g : EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol x.rv A) (a : A) (h : a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a) := by
  let f := Sol.equivAlgHom (P.lift _ a h)
  have e : f P.root = a := P.lift_root _ _ h
  exact ⟨s.comp f, by rw [Sol.comp_apply, e], by rw [g.trSol_comp, Sol.comp_apply, e]⟩
theorem Moves.pow (h : P.Moves g u v) (Q : EtRoot R) (k : ℕ)
    (hn : P.n = Q.n * k) (ht : P.t = Q.t) :
    Q.Moves g (u^k) (v^k) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [← map_pow, ← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul', ← hn, root_pow, ht])
theorem Moves.mul {Q : EtRoot R} (h : P.Moves g u v) {u' v'} (h' : Q.Moves g u' v')
    (L : EtRoot R) (hn : P.n = L.n) (hn' : Q.n = L.n) (ht : P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v') := by
  have : Algebra.Etale R (P.Alg ⊗[R] Q.Alg) := .comp _ P.Alg _
  have : Module.Finite R (P.Alg ⊗[R] Q.Alg) := .trans P.Alg _
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair s t
  rw [g.trSol_comp, g.trSol_comp, Sol.comp_apply, Sol.comp_apply, Sol.comp_apply,
    Sol.comp_apply, ← map_mul, ← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow, ← map_pow, ← map_pow, ← hn, P.root_pow, hn, ← hn', Q.root_pow,
      AlgHom.commutes, AlgHom.commutes, ← map_mul, ht])
theorem Moves.eq_refl {u v : x.Ω} (h : P.Moves (.refl x) u v) : u = v := by
  obtain ⟨s, rfl, rfl⟩ := h
  simp
variable (P) {x' y' : (EtSite (Sp S)).pt}
theorem moves_ev (σ : R →+* S) (g : EtPath x' y') (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h), by rw [ev_apply, lift_root], by rw [g.trSol_ev, ev_apply, lift_root]⟩
theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ : R →+* S) (g : EtPath x' y')
    {u v} (h : (P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v := by
  let Q := P.base σ
  let f := P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e : f P.root = Q.root := P.lift_root _ _ Q.root_pow
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨res f _ s, by rw [res_apply, e], by rw [g.trSol_res, res_apply, e]⟩
end EtRoot
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461
open TensorProduct Set Filter Topology
namespace Sol
variable {R A B K K' : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommRing K']
  [Algebra R A] [Algebra R B] {ι : R →+* K}
def tensorLift (a : Sol ι A) (b : Sol ι B) : Sol ι (A ⊗[R] B) :=
  letI := ι.toAlgebra
  equivAlgHom.symm (Algebra.TensorProduct.lift
    (equivAlgHom a) (equivAlgHom b) (fun _ _ => .all _ _))
@[simp] theorem tensorLift_tmul (a : Sol ι A) (b : Sol ι B) (x : A) (y : B) :
    tensorLift a b (x ⊗ₜ[R] y) = a x * b y := by
  let := ι.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) _ _
@[simp] theorem tensorLift_comp_left (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeLeft = a := by
  apply Sol.ext; intro x; simp
@[simp] theorem tensorLift_comp_right (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeRight = b := by
  apply Sol.ext; intro x; simp
theorem tensor_ext {a b : Sol ι (A ⊗[R] B)}
    (hl : a.comp Algebra.TensorProduct.includeLeft = b.comp Algebra.TensorProduct.includeLeft)
    (hr : a.comp Algebra.TensorProduct.includeRight = b.comp Algebra.TensorProduct.includeRight) :
    a = b :=
  letI := ι.toAlgebra
  equivAlgHom.injective <| Algebra.TensorProduct.ext
    (congrArg equivAlgHom hl) (congrArg equivAlgHom hr)
theorem tensorLift_map_apply (σ : K →+* K') {ι' : R →+* K'}
    {a : Sol ι A} {b : Sol ι B}
    {a' : Sol ι' A} {b' : Sol ι' B}
    (ha : ∀ z, σ (a z) = a' z) (hb : ∀ z, σ (b z) = b' z)
    (z : A ⊗[R] B) : σ (a.tensorLift b z) = a'.tensorLift b' z := by
  induction z with
  | zero => simp
  | tmul x y => simp [ha, hb]
  | add u v hu hv => simp only [map_add, hu, hv]
end Sol
namespace Curves
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}
namespace FinEt
instance [SmoothCurve k A] (B : FinEt k A) : SmoothCurve k B :=
  SmoothCurve.of_etale k A B
abbrev tensor (B D : FinEt k A) : FinEt k A where
  carrier := B ⊗[A] D
  etale := Algebra.Etale.comp A B _
theorem tr_tensorLift (B D : FinEt k A) (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber x) :
    (B.tensor D).tr p (u.tensorLift v) = (B.tr p u).tensorLift (D.tr p v) := by
  apply Sol.tensor_ext
  · rw [← tr_comp, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
  · rw [← tr_comp, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right]
theorem tr_tensorLift_eq_iff (B D : FinEt k A) (p : ProPath x y)
    (u : B.Fiber x) (v : D.Fiber x) (u' : B.Fiber y) (v' : D.Fiber y) :
    (B.tensor D).tr p (u.tensorLift v) = u'.tensorLift v' ↔
      B.tr p u = u' ∧ D.tr p v = v' := by
  rw [tr_tensorLift]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeLeft) h,
      by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeRight) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl
theorem exists_tr_iff (B : FinEt k A) (u : B.Fiber x) (v : B.Fiber y) :
    (∃ p, B.tr p u = v) ↔ Joined (B.point u) (B.point v) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨q, _⟩ := (B.tr_eq_iff ..).mp h
    exact q.joined
  · intro h
    let q : ProPath (B.point u) (B.point v) := ⟨h, 1⟩
    exact ⟨(q.map (B.proj ι)).cast (B.proj_point u).symm (B.proj_point v).symm,
      (B.tr_eq_iff ..).mpr ⟨q, by
        erw [ProPath.cast_cast]
        rfl⟩⟩
end FinEt
theorem ProPath.exists_for_rel (hxy : Joined x y)
    (r : (B : FinEt k A) → B.Fiber x → B.Fiber y → Prop)
    (hj : ∀ B u v, r B u v → Joined (B.point u) (B.point v))
    (ht : ∀ B D u v w z, r B u v → r D w z → r (B.tensor D) (u.tensorLift w) (v.tensorLift z)) :
    ∃ p, ∀ B u v, r B u v → B.tr p u = v := by
  let I := (B : FinEt k A) × (u : B.Fiber x) × {v : B.Fiber y // r B u v}
  rcases isEmpty_or_nonempty I with h|h
  · exact ⟨⟨hxy, 1⟩, fun B u v h' => (h.false ⟨B, u, v, h'⟩).elim⟩
  let t (i : I) := {p | i.1.tr p i.2.1 = i.2.2.val}
  have hc i : IsClosed (t i) := ((i.1.lc _ _ _).isClopen_fiber _).isClosed
  have hn i : (t i).Nonempty := (i.1.exists_tr_iff ..).mpr (hj _ _ _ i.2.2.property)
  have hd : Directed (· ⊇ ·) t := by
    rintro ⟨B, u, v, hr⟩ ⟨D, w, z, hr'⟩
    refine ⟨⟨_, _, _, ht B D u v w z hr hr'⟩, fun p hp => ?_, fun p hp => ?_⟩
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).1
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).2
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun i => (hc i).isCompact) hc
  exact ⟨p, fun B u v h => mem_iInter.mp hp ⟨B, u, v, h⟩⟩
theorem idempotent_eq_of_joined (h : Joined x y) (a : A) (ha : IsIdempotentElem a) :
    x a = y a := by
  let f (x : Sol ι A) : ({0, 1} : Set ℂ) :=
    ⟨x a, IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map x)⟩
  let p := h.somePath.map (f := f) ((Sol.continuous_apply _).subtype_mk _)
  exact congrArg Subtype.val ((isPreconnected_range p.continuous).subsingleton
    ⟨0, p.source⟩ ⟨1, p.target⟩)
variable [CurveComponents]
theorem joined_iff_idempotent [IsAlgClosed k] [SmoothCurve k A] :
    Joined x y ↔ ∀ a, IsIdempotentElem a → x a = y a := by
  have : CharZero k := ι.charZero
  refine ⟨fun h => idempotent_eq_of_joined h, fun h => ?_⟩
  obtain ⟨a, ha, h'⟩ := CurveComponents.cut x
  exact (h' y).mp ((h a ha) ▸ ((h' x).mpr (.refl x)))
theorem joined_iff_tensor_idempotent [SmoothCurve k A]
    {L : Type} [Field L] [IsAlgClosed L] [Algebra k L] (j : L →+* ℂ)
    {x y : Sol (j.comp (algebraMap k L)) A} :
    Joined x y ↔ ∀ a : L ⊗[k] A, IsIdempotentElem a → x.extendTensor a = y.extendTensor a := by
  let e : Sol j (L ⊗[k] A) ≃ₜ _ := Sol.tensorHomeomorph
  rw [← joined_iff_idempotent]
  change Joined x y ↔ Joined (e.symm x) (e.symm y)
  exact ⟨fun h => ⟨h.somePath.map e.symm.continuous⟩,
    fun h => by simpa using (show Joined _ _ from ⟨h.somePath.map e.continuous⟩)⟩
theorem joined_conj [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (h : Joined x y) : Joined x' y' := by
  let := ι.toAlgebra
  have he : ι' = (σ : ℂ →+* ℂ).comp (algebraMap k ℂ) :=
    RingHom.ext (fun a => (hx.base a).symm)
  subst ι'
  have key (x : Sol ι A) (x' : Sol ((σ : ℂ →+* ℂ).comp (algebraMap k ℂ)) A)
      (hx : Sol.Conj σ x x') (a : ℂ ⊗[k] A) :
      σ (x.extendTensor (σ := RingHom.id ℂ) a) = x'.extendTensor a := by
    induction a with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp [hx b]
  refine (joined_iff_tensor_idempotent _).mpr (fun a ha => ?_)
  rw [← key x x' hx, ← key y y' hy]
  exact congrArg σ ((joined_iff_tensor_idempotent (RingHom.id ℂ)).mp h a ha)
theorem ProPath.exists_galRel [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃ p' : ProPath x' y', GalRel σ p p' := by
  let r (B : FinEt k A) (u' : B.Fiber x') (v' : B.Fiber y') :=
    ∃ u : B.Fiber x, Sol.Conj σ u u' ∧ Sol.Conj σ (B.tr p u) v'
  obtain ⟨p', hp'⟩ := ProPath.exists_for_rel (joined_conj hx hy p.joined) r (by
      rintro B u' v' ⟨u, hu, hv⟩
      exact joined_conj (σ := σ) hu hv ((B.exists_tr_iff ..).mp ⟨p, rfl⟩))
    (by
      rintro B D u' v' w' z' ⟨u, hu, hv⟩ ⟨w, hw, hz⟩
      refine ⟨u.tensorLift w, Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hu hw, ?_⟩
      rw [FinEt.tr_tensorLift]
      exact Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hv hz)
  refine ⟨p', hx, hy, fun B u u' hu => ?_⟩
  rw [hp' B u' _ ⟨u, hu, Sol.Conj.conj σ hy _⟩]
  exact .conj σ hy _
omit [CurveComponents] in
abbrev FinEt.trivial (k A : Type) [Field k] [CommRing A] [Algebra k A] : FinEt k A where
  carrier := A
set_option maxHeartbeats 800000 in
theorem ProPath.exists_tr_of_natural [IsAlgClosed k] [SmoothCurve k A]
    (f : (B : FinEt k A) → B.Fiber x → B.Fiber y)
    (hn : ∀ (B D : FinEt k A) (g : D.carrier →ₐ[A] B.carrier) (u : B.Fiber x),
      f D (u.comp g) = (f B u).comp g) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) u, B.tr p u = f B u := by
  have : CharZero k := ι.charZero
  have hj (B : FinEt k A) (u : B.Fiber x) : Joined (B.point u) (B.point (f B u)) := by
    obtain ⟨r, hr, h⟩ := CurveComponents.cut (B.point u)
    have hu : IsUnit (u.toRingHom r) := isUnit_iff_ne_zero.mpr ((h _).mpr (.refl _))
    let D : FinEt k A :=
      { carrier := Localization.Away r
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem r hr) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift r hu,
      fun a => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes a)⟩
    apply (h _).mp
    rw [show u = v.comp i from Sol.ext fun a => (IsLocalization.Away.lift_eq r hu a).symm, hn]
    exact ((IsLocalization.Away.algebraMap_isUnit r).map (f D v)).ne_zero
  have hxy : Joined x y := by
    let B := FinEt.trivial k A
    let u : B.Fiber x := ⟨x.toRingHom, fun _ => rfl⟩
    exact ⟨((hj B u).somePath.map (B.proj ι).continuous).cast
      (B.proj_point u).symm (B.proj_point _).symm⟩
  obtain ⟨p, hp⟩ := exists_for_rel hxy (fun B u v => f B u = v)
    (by rintro B u _ rfl; exact hj B u)
    (by
      rintro B D u _ v _ rfl rfl
      apply Sol.tensor_ext
      · rw [← hn _ B, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
      · rw [← hn _ D, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right])
  exact ⟨p, fun B u => hp B u _ rfl⟩
section
variable {L M D : Type} [Field L] [CommRing M] [Nontrivial M] [CommRing D]
theorem joined_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    Joined x y := by
  let := j.toAlgebra
  obtain rfl : ι = l.comp (algebraMap k L) := RingHom.ext fun z => (hι z).symm
  let ψ : Sol (d.comp (algebraMap k L)) A := ⟨φ, hφ⟩
  have key (x : Sol (l.comp (algebraMap k L)) A) (s : D →+* M)
      (hs : ∀ z, s (d z) = ρ z)
      (hx : ∀ a, ∃ z, x a = l z ∧ s (ψ a) = ρ z)
      (b : L ⊗[k] A) :
      ∃ z, x.extendTensor b = l z ∧ s (ψ.extendTensor b) = ρ z := by
    induction b with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨u, hu, hu'⟩ := ha
      obtain ⟨v, hv, hv'⟩ := hb
      exact ⟨u+v, by simp [hu, hv, hu', hv']⟩
    | tmul z a =>
      obtain ⟨u, hu, hu'⟩ := hx a
      exact ⟨z*u, by simp [hu, hu', hs]⟩
  refine (joined_iff_tensor_idempotent l).mpr fun b hb => ?_
  obtain ⟨u, hu, hu'⟩ := key x s hs hx b
  obtain ⟨v, hv, hv'⟩ := key y t ht hy b
  rw [hu, hv, ρ.injective (hu'.symm.trans ((hid _ (hb.map _)).trans hv'))]
omit [CurveComponents] [Nontrivial M] in
private theorem tensor_match {B E : FinEt k A} {φ : A →+* D}
    {l : L →+* ℂ} {ρ : L →+* M} {s : D →+* M}
    (u : B.Fiber x) (v : E.Fiber x) (f : Sol φ B) (g : Sol φ E)
    (hf : ∀ b, ∃ z, u b = l z ∧ s (f b) = ρ z)
    (hg : ∀ b, ∃ z, v b = l z ∧ s (g b) = ρ z)
    (a : B ⊗[A] E) :
    ∃ z, u.tensorLift v a = l z ∧ s (f.tensorLift g a) = ρ z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨z, h, h'⟩ := h₁
    obtain ⟨w, e, e'⟩ := h₂
    exact ⟨z+w, by simp [h, e, h', e']⟩
  | tmul b c =>
    obtain ⟨z, h, h'⟩ := hf b
    obtain ⟨w, e, e'⟩ := hg c
    exact ⟨z*w, by simp [h, e, h', e']⟩
theorem ProPath.exists_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) (w : Sol φ B) (u : B.Fiber x) (v : B.Fiber y),
      (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) →
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z) →
      B.tr p u = v := by
  have hxy := joined_of_specialization j d l ρ s t hs ht hι hid φ hφ hx hy
  obtain ⟨p, hp⟩ := exists_for_rel hxy
    (fun B u v => ∃ w : Sol φ B, (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) ∧
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z))
    (by
      rintro B u v ⟨w, hu, hv⟩
      exact joined_of_specialization j d l ρ s t hs ht hι hid w.toRingHom
        (fun z => by rw [IsScalarTower.algebraMap_apply k A B]; exact (w.commutes _).trans (hφ _))
        hu hv)
    (by
      rintro B E u v u' v' ⟨f, hu, hv⟩ ⟨g, hu', hv'⟩
      exact ⟨f.tensorLift g, tensor_match u u' f g hu hu', tensor_match v v' f g hv hv'⟩)
  exact ⟨p, fun B w u v hu hv => hp B u v ⟨w, hu, hv⟩⟩
end
end Curves
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves.ArithmeticBridge
open Set Function Topology
open scoped TensorProduct
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
section Descent
variable [Algebra k ℂ]
private def twist (σ : Gal(ℂ/k)) : ℂ ⊗[k] A →ₐ[k] ℂ ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (.id k A)
private lemma twist_mul (σ τ : Gal(ℂ/k)) (z : ℂ ⊗[k] A) :
    twist σ (twist τ z) = twist (σ*τ) z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, map_add, map_add, h, g]
  | tmul => simp [twist]
private lemma twist_one (z : ℂ ⊗[k] A) : twist 1 z = z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, h, g]
  | tmul => simp [twist]
private lemma descend (z : ℂ ⊗[k] A) (h : ∀ σ, twist σ z = z) :
    ∃ a : A, (1:ℂ) ⊗ₜ[k] a = z := by
  have := (algebraMap k ℂ).charZero
  let b := Module.Free.chooseBasis k A
  let d := b.baseChange ℂ
  have hb (i) (σ : Gal(ℂ/k)) (w : ℂ ⊗[k] A) :
      σ (d.repr w i) = d.repr (twist σ w) i := by
    induction w with
    | zero => simp
    | add _ _ e g => simp only [map_add, Finsupp.add_apply, e, g]
    | tmul => simp [d, twist]; rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
  change z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[k] ℂ ⊗[k] A).range
  rw [← d.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨r, e⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff k (d.repr z i)).mp
    (fun σ => by rw [hb, h]))
  rw [← e, algebraMap_smul]
  rw [show d i = (1:ℂ) ⊗ₜ[k] b i by simp [d]]
  refine ⟨r • b i, ?_⟩
  simp
private def satIdeal (e : ℂ ⊗[k] A) : Ideal (ℂ ⊗[k] A) :=
  Ideal.span (range fun σ => twist σ e)
private lemma saturated [Algebra.FiniteType k A] (e : ℂ ⊗[k] A) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ 1 ⊗ₜ a ∈ satIdeal e ∧ (1 ⊗ₜ a) * e = e := by
  have mem (σ) : twist σ e ∈ satIdeal e := Ideal.subset_span ⟨_, rfl⟩
  have h : satIdeal e ≤ satIdeal e * satIdeal e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change twist σ e ∈ satIdeal e * satIdeal e
    exact (he.map (twist σ)).eq ▸ Ideal.mul_mem_mul (mem σ) (mem σ)
  have := Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨r, hr, g⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian _) h
  simp only [smul_eq_mul] at g
  have t (σ) : twist σ r ∈ satIdeal e := by
    have : satIdeal e ≤ Ideal.comap (twist σ) (satIdeal e) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨τ, rfl⟩
      change twist σ (twist τ e) ∈ satIdeal e
      rw [twist_mul]
      exact mem _
    exact this hr
  obtain ⟨a, rfl⟩ := descend r (fun σ => by
    have := congrArg (twist σ) (g _ (t σ⁻¹))
    rwa [map_mul, twist_mul, mul_inv_cancel, twist_one, mul_comm, g _ (t σ)] at this)
  refine ⟨a, ?_, hr, g _ (by simpa only [twist_one] using mem 1)⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k ℂ).injective
  rw [map_mul]
  exact g _ hr
end Descent
variable {ι : k →+* ℂ}
lemma conjugate_joined [SmoothCurve k A] [CurveComponents]
    (x y : Sol ι A)
    (h : ∀ a, IsIdempotentElem a → x a = y a) :
    ∃ (σ : Gal(ℂ/ℚ)) (z : Sol ι A), Sol.Conj σ x z ∧ Joined z y := by
  let := ι.toAlgebra
  let f : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol ι A := Sol.tensorHomeomorph
  have tm (w) (c : ℂ) (a : A) : f.symm w (c ⊗ₜ a) = c * w a :=
    w.extendTensor_tmul (σ:=RingHom.id ℂ) c a
  obtain ⟨e, he, cut⟩ := CurveComponents.cut (f.symm y)
  obtain ⟨a, ha, ma, g⟩ := saturated e he
  have h₁ : f.symm y e ≠ 0 := (cut _).mpr (.refl _)
  have h₂ : f.symm x (1 ⊗ₜ a) ≠ 0 := by
    rw [tm, h a ha, ← tm]
    exact left_ne_zero_of_mul (by rw [← map_mul, g]; exact h₁)
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(ℂ/k), f.symm x (twist τ e) ≠ 0 := by
    by_contra! k
    have : satIdeal e ≤ RingHom.ker (f.symm x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨τ, rfl⟩; exact k τ)
    exact h₂ (this ma)
  have := ι.charZero
  let σ : Gal(ℂ/ℚ) := τ.symm.restrictScalars ℚ
  let z := Sol.conj σ (fun a => τ.symm.commutes a : ∀ a, σ (ι a) = ι a) x
  have tw (b) : f.symm x (twist τ b) = τ (f.symm z b) := by
    induction b with
    | zero => simp
    | add _ _ h g => simp only [map_add, h, g]
    | tmul c d =>
      have : τ (z d) = x d := τ.apply_symm_apply _
      simp [twist, tm, this]
  rw [tw, map_ne_zero_iff _ τ.injective] at hτ
  refine ⟨σ, z, fun _ => rfl, ?_⟩
  have j : Joined (f (f.symm z)) (f (f.symm y)) :=
    ⟨((cut _).mp hτ).symm.somePath.map f.continuous⟩
  simpa using j
variable (x : Sol ι A)
structure Actions (G : Type*) [TopologicalSpace G] where
  act (B : FinEt k A) : G → Equiv.Perm (B.Fiber x)
  lc (B) (u) : IsLocallyConstant (fun g => act B g u)
  natural {B D} (f : D.carrier →ₐ[A] B.carrier) (g : G) (u : B.Fiber x) :
    act D g (u.comp f) = (act B g u).comp f
namespace Actions
variable {x} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r : Actions x G)
set_option maxHeartbeats 800000 in
lemma preserves_idempotent (B : FinEt k A) (g : G) (u : B.Fiber x)
    (a : B) (ha : IsIdempotentElem a) :
    u a = r.act B g u a := by
  have nz (a : B) (ha : IsIdempotentElem a) (h : u a ≠ 0) :
      r.act B g u a ≠ 0 := by
    have hu : IsUnit (u.toRingHom a) := isUnit_iff_ne_zero.mpr h
    let D : FinEt k A :=
      { carrier := Localization.Away a
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem a ha) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift a hu,
      fun b => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes b)⟩
    rw [show u = v.comp i from Sol.ext fun b => (IsLocalization.Away.lift_eq a hu b).symm,
      r.natural]
    exact ((IsLocalization.Away.algebraMap_isUnit a).map (r.act D g v)).ne_zero
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map u) with h|h
  · have n := nz _ ha.one_sub (by simp [h])
    rw [map_sub, map_one, sub_ne_zero] at n
    exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_right (Ne.symm n)).symm
  · exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_left
      (nz a ha (by simp [h]))).symm
def Complete : Prop :=
  ∀ (B : FinEt k A) (u v : B.Fiber x),
    (∀ a, IsIdempotentElem a → u a = v a) → ∃ g : G, r.act B g u = v
lemma exists_match [CompactSpace G] (c : r.Complete)
    (s : Actions x H) (h : H) : ∃ g : G, ∀ B, r.act B g = s.act B h := by
  let I := (B : FinEt k A) × B.Fiber x
  have : Nonempty I := ⟨FinEt.trivial k A, x.toRingHom, fun _ => rfl⟩
  let t (i : I) := {g | r.act i.1 g i.2 = s.act i.1 h i.2}
  have cn i : (t i).Nonempty := c _ _ _ (s.preserves_idempotent _ h _)
  have cl i : IsClosed (t i) := ((r.lc _ _).isClopen_fiber _).isClosed
  have d : Directed (· ⊇ ·) t := by
    have sub {B D : FinEt k A} (f : D →ₐ[A] B) (u : B.Fiber x) (v : D.Fiber x)
        (e : u.comp f = v) : t ⟨B, u⟩ ⊆ t ⟨D, v⟩ := by
      intro g (m : r.act B g u = s.act B h u)
      change r.act D g v = s.act D h v
      rw [← e, r.natural, s.natural, m]
    rintro ⟨B, u⟩ ⟨D, v⟩
    exact ⟨⟨B.tensor D, u.tensorLift v⟩,
      sub _ _ _ (Sol.tensorLift_comp_left u v),
      sub _ _ _ (Sol.tensorLift_comp_right u v)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d cn (fun i => (cl i).isCompact) cl
  exact ⟨g, fun B => Equiv.ext fun u => mem_iInter.mp hg ⟨B, u⟩⟩
end Actions
section Et
abbrev point := OverPoint.ofRing x.toRingHom
abbrev Γ := EtPath (point x) (point x)
def cmp (B : FinEt k A) : Sol (point x).rv B ≃ B.Fiber x :=
  EtSite.solCast (OverPoint.rv_ofRing _)
variable [ConnectedSpace (PrimeSpectrum A)]
open Site.FPath
def perm (B : FinEt k A) : Γ x →* Equiv.Perm (B.Fiber x) :=
  MonoidHom.mk' (fun g => (cmp x B).symm.trans (g.trSol.trans (cmp x B))) (by
    intro g h
    change (cmp x B).symm.trans ((h.trans g).trSol.trans _) = _
    rw [trSol_trans]
    ext; rfl)
lemma lc_perm (B : FinEt k A) : IsLocallyConstant (perm x B) :=
  locallyConstant_trSol.comp
    (fun e => (cmp x B).symm.trans (e.trans (cmp x B)))
def et : Actions x (Γ x) where
  act B := perm x B
  lc B u := (lc_perm x B).comp (fun e => e u)
  natural {B D} f g u := congrArg (cmp x D) (trSol_comp g ((cmp x B).symm u) f)
lemma et_complete : (et x).Complete := by
  intro B u v h
  let P w := ∃ g, perm x B g u = w
  have inv (g) (w) : P w → P (perm x B g w) := by
    rintro ⟨k, rfl⟩
    exact ⟨g*k, by rw [map_mul]; rfl⟩
  have iff (g) (w) : P (perm x B g w) ↔ P w :=
    ⟨fun a => by simpa using inv g⁻¹ _ a, inv g w⟩
  obtain ⟨a, ha, d⟩ := EtSite.invariant_idem (x:=point x) (fun s => P (cmp x B s))
    (fun g s => iff g (cmp x B s))
  have k (w) : P w ↔ w a = 1 := by
    have e := d _ (.refl _) ((cmp x B).symm w)
    rw [trSol_refl, Equiv.refl_apply, Equiv.apply_symm_apply] at e
    change w a = _ at e
    rw [e]
    simp
  change P v
  rw [k, ← h a ha, ← k]
  exact ⟨1, by simp⟩
lemma full (B D : FinEt k A) (f : B.Fiber x → D.Fiber x)
    (hf : ∀ g u, perm x D g (f u) = f (perm x B g u)) :
    ∃ φ : D →ₐ[A] B, ∀ u : B.Fiber x, u.comp φ = f u := by
  obtain ⟨φ, h⟩ := EtSite.full (x:=point x)
    (fun s => (cmp x D).symm (f (cmp x B s)))
    (fun g s => congrArg (cmp x D).symm (hf g (cmp x B s)))
  exact ⟨φ, fun u => congrArg (cmp x D) (h ((cmp x B).symm u))⟩
lemma realize {I : Type} [Finite I] (r : Γ x →* Equiv.Perm I) (hc : IsLocallyConstant r) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ I), ∀ g u, e (perm x B g u) = r g (e u) := by
  obtain ⟨E, _, _, _, _, e, h⟩ := EtSite.realize (x:=point x) r hc
  let : Algebra k E := Algebra.compHom E (algebraMap k A)
  let : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := FinEt.of k A E
  refine ⟨B, (e.trans (cmp x B)).symm, fun g u => ?_⟩
  change e.symm (g.trSol _) = r g (e.symm ((cmp x B).symm u))
  erw [Equiv.symm_apply_eq, ← h, Equiv.apply_symm_apply]
end Et
section Pairs
structure Pair where
  σ : Gal(ℂ/ℚ)
  fix : Sol.Conj σ x x
  p : ProPath x x
namespace Pair
variable {x}
def key (g : Pair x) : GQ × ProPath x x := (galRes g.σ, g.p)
instance : TopologicalSpace (Pair x) := .induced key inferInstance
lemma inducing : IsInducing (key (x:=x)) := ⟨rfl⟩
lemma continuous_p : Continuous (p (x:=x)) := inducing.continuous.snd
lemma continuous_σ : Continuous (galRes ∘ σ (x:=x)) := inducing.continuous.fst
lemma compact (hx : x.Algebraic) : CompactSpace (Pair x) := by
  let q (a : A) : qbar := ⟨x a, hx a⟩
  have e : range (key (x:=x)) = ⋂ a, {z | z.1 (q a) = q a} := by
    ext ⟨s, p⟩
    obtain ⟨σ, rfl⟩ := galRes_surjective s
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g, m⟩ a
      rw [← show galRes g.σ = galRes σ from congrArg Prod.fst m]
      exact Subtype.ext ((coe_galRes ..).trans (g.fix a))
    · intro h
      exact ⟨⟨σ, fun a => (coe_galRes σ (q a)).symm.trans (congrArg Subtype.val (h a)), p⟩, rfl⟩
  constructor
  rw [inducing.isCompact_iff, image_univ, e]
  refine (isClosed_iInter fun a => ?_).isCompact
  have lc : IsLocallyConstant (fun s : GQ => s (q a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _))
  exact ((lc.isClopen_fiber _).isClosed.preimage continuous_fst)
def move (g : Pair x) (B : FinEt k A) : Equiv.Perm (B.Fiber x) :=
  (Sol.conj g.σ g.fix).trans (B.tr g.p)
def family (hx : x.Algebraic) : Actions x (Pair x) where
  act B g := g.move B
  lc B u := by
    have c := (B.algebraic hx u).continuous_conj σ continuous_σ (fun g => g.fix)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have j : ∀ᶠ g' in 𝓝 g, Sol.conj g'.σ g'.fix u = Sol.conj g.σ g.fix u :=
      c.tendsto g ((isOpen_discrete {Sol.conj g.σ g.fix u}).mem_nhds rfl)
    filter_upwards [j,
      (continuous_p.tendsto g).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (B.lc _ _ (Sol.conj g.σ g.fix u)) g.p)]
      with g' h h'
    change B.tr g'.p (Sol.conj g'.σ g'.fix u) = _
    rw [h]
    exact h'
  natural f g u := FinEt.tr_comp f g.p (Sol.conj g.σ g.fix u)
lemma complete [SmoothCurve k A] [CurveComponents]
    (a : Sol (RingHom.id k) A) (hx : (a.extend ι).Algebraic) : (family hx).Complete := by
  intro B u v h
  obtain ⟨σ, z, c, j⟩ := conjugate_joined (B.point u) (B.point v) h
  have ha := a.conj_extend c.base
  rw [show z = B.point (Sol.conj σ ha u) from Sol.ext (fun b => (c b).symm)] at j
  obtain ⟨p, hp⟩ := (B.exists_tr_iff _ _).mpr j
  exact ⟨⟨σ, ha, p⟩, hp⟩
lemma sigma_eq (g h : Pair x) (e : ∀ B, g.move B = h.move B) : galRes g.σ = galRes h.σ := by
  have := ι.charZero
  let := ι.toAlgebra
  refine AlgEquiv.ext (fun z => Subtype.ext ?_)
  rw [coe_galRes, coe_galRes]
  have hz : IsIntegral k (z:ℂ) :=
    ((mem_algebraicClosure_iff.mp z.property).isIntegral.tower_top)
  let L := IntermediateField.adjoin k ({(z:ℂ)} : Set ℂ)
  have : Module.Finite k L := IntermediateField.adjoin.finiteDimensional hz
  have : Algebra.Etale k L :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let B : FinEt k A := { carrier := A ⊗[k] L }
  let w : Sol ι (A ⊗[k] L) := x.tensorLift (Sol.equivAlgHom.symm L.val)
  let u : B.Fiber x := ⟨w.toRingHom, fun b => by
    change w (b ⊗ₜ 1) = x b
    simp [w]⟩
  let z' : L := ⟨_, IntermediateField.subset_adjoin k _ rfl⟩
  let r : L →ₐ[k] B := Algebra.TensorProduct.includeRight
  let f : Sol ι B → Sol ι L := fun s => s.comp r
  have fc : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  have : Finite (Sol ι L) := Finite.of_equiv (L →ₐ[k] ℂ) Sol.equivAlgHom.symm
  have mv (d : Pair x) : d.move B u (r z') = d.σ z := by
    have j : Joined (B.point (Sol.conj d.σ d.fix u)) (B.point (d.move B u)) :=
      (B.exists_tr_iff ..).mp ⟨d.p, rfl⟩
    have eq := (isPreconnected_range (j.somePath.map fc).continuous).subsingleton
      ⟨0, (j.somePath.map fc).source⟩ ⟨1, (j.somePath.map fc).target⟩
    have : w (r z') = z := by
      change w (1 ⊗ₜ z') = _
      rw [show w = _ from rfl, Sol.tensorLift_tmul, map_one, one_mul]
      rfl
    exact (DFunLike.congr_fun eq.symm z').trans (congrArg d.σ this)
  rw [← mv, ← mv, e]
variable [ProGalois] [SmoothCurve k A]
lemma p_eq (hx : x.Algebraic) (g h : Pair x) (e : ∀ B, g.move B = h.move B) : g.p = h.p := by
  apply ProPath.finite_ext
  intro B v
  obtain ⟨u, rfl⟩ := (Sol.conj g.σ g.fix).surjective v
  change g.move B u = _
  rw [e, (show Sol.conj g.σ g.fix u = Sol.conj h.σ h.fix u from
    (Sol.Conj.of_galRes_eq (B.algebraic hx _) (.conj h.σ h.fix u) (sigma_eq g h e)).conj_eq)]
  rfl
def mul (g h : Pair x) : Pair x :=
  ⟨g.σ*h.σ, h.fix.trans g.fix, (ProPath.gal g.σ g.fix g.fix h.p).trans g.p⟩
lemma move_mul (g h : Pair x) (B) : (g.mul h).move B = g.move B * h.move B := by
  ext1 u
  change B.tr ((ProPath.gal g.σ g.fix g.fix h.p).trans g.p)
      (Sol.conj g.σ g.fix (Sol.conj h.σ h.fix u)) =
    B.tr g.p (Sol.conj g.σ g.fix (B.tr h.p _))
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
end Pair
variable [ConnectedSpace (PrimeSpectrum A)] {x}
def Match (g : Pair x) (γ : Γ x) : Prop := ∀ B, g.move B = perm x B γ
lemma Pair.exists_match (hx : x.Algebraic) (g : Pair x) : ∃ γ, Match g γ := by
  obtain ⟨γ, e⟩ := (et x).exists_match (et_complete x) (Pair.family hx) g
  exact ⟨γ, fun B => (e B).symm⟩
variable [SmoothCurve k A] [CurveComponents] [NumberField k]
  (a : Sol (RingHom.id k) A)
lemma exists_match (γ : Γ (a.extend ι)) : ∃ g, Match g γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  exact (Pair.family hx).exists_match (Pair.complete a hx) (et _) γ
variable [ProGalois]
lemma descend_pair {H : Type} [Group H]
    (f : Pair (a.extend ι) → H) (c : IsLocallyConstant f)
    (mul : ∀ g h, f (g.mul h) = f g * f h)
    (ext : ∀ g h, galRes g.σ = galRes h.σ → g.p = h.p → f g = f h) :
    ∃ r : Γ (a.extend ι) →* H, IsLocallyConstant r ∧ ∀ g γ, Match g γ → f g = r γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  choose p hp using exists_match (ι:=ι) a
  have eq g γ (m : Match g γ) : f g = f (p γ) :=
    have e B := (m B).trans (hp γ B).symm
    ext _ _ (Pair.sigma_eq _ _ e) (Pair.p_eq hx _ _ e)
  refine ⟨MonoidHom.mk' (f ∘ p) ?_, ?_, eq⟩
  · intro γ δ
    simp only [comp_apply]
    rw [← mul, eq ((p γ).mul (p δ)) (γ*δ) (by intro B; rw [Pair.move_mul, hp γ B, hp δ B, map_mul])]
  · change IsLocallyConstant (f ∘ p)
    have cl : IsClosed {z : Pair (a.extend ι) × Γ (a.extend ι) | Match z.1 z.2} := by
      simp only [Match, Equiv.ext_iff, ofPred_forall]
      refine isClosed_iInter fun B => isClosed_iInter fun u => isClosed_eq ?_ ?_
      · exact ((Pair.family hx).lc B u).continuous.comp continuous_fst
      · exact ((lc_perm _ B).comp (fun e => e u)).continuous.comp continuous_snd
    intro s
    rw [← isClosed_compl_iff, ← preimage_compl]
    have e : (f ∘ p) ⁻¹' sᶜ = Prod.snd '' ({z | Match z.1 z.2} ∩ Prod.fst ⁻¹' (f ⁻¹' sᶜ)) :=
      Subset.antisymm (fun γ h => ⟨(p γ, γ), ⟨hp γ, h⟩, rfl⟩) (by
        rintro _ ⟨⟨g, γ⟩, ⟨m, n⟩, rfl⟩
        change f (p γ) ∈ sᶜ
        rw [← eq g γ m]
        exact n)
    rw [e]
    have k : IsClosed (f ⁻¹' sᶜ) := (c s).isClosed_compl
    exact ((cl.inter (k.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
end Pairs
lemma perm_as_tr [CurveComponents] [IsAlgClosed k] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] (γ : Γ x) :
    ∃ p : ProPath x x, ∀ B, perm x B γ = B.tr p := by
  obtain ⟨p, h⟩ := ProPath.exists_tr_of_natural (x:=x) (y:=x)
    (fun B => perm x B γ) (fun _ _ f u => (et x).natural f γ u)
  exact ⟨p, fun B => Equiv.ext (fun u => (h B u).symm)⟩
end OAI361461.Curves.ArithmeticBridge
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves.FiniteLabels
open Set Function Topology Matrix
open ArithmeticBridge Series
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {ι ι' ι'' : k →+* ℂ}
structure Arrow (x : Sol ι A) (y : Sol ι' A) where
  σ : Gal(ℂ/ℚ)
  mid : Sol ι' A
  conj : Sol.Conj σ x mid
  p : ProPath mid y
variable {x : Sol ι A} {y : Sol ι' A} {z : Sol ι'' A}
def Arrow.act (f : Arrow x y) (B : FinEt k A) : B.Fiber x ≃ B.Fiber y :=
  (Sol.conj f.σ f.conj).trans (B.tr f.p)
variable {α : Type} [Finite α] [DecidableEq α]
abbrev GroupMat (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) :=
  GL (Word α n) (ZMod m)
variable (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    (b'' : PathBasis (Sol ι'' A) α)
def mat (f : Arrow x y) : GroupMat α n m :=
  labelGL (b'.proLabel (ZMod m) n f.p) *
    GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) x (a.extend ι') f.mid f.σ)
variable [SmoothCurve k A] [ProGalois]
def thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) : Arrow x z :=
  ⟨_, w, f.conj.trans hw, (ProPath.gal g.σ hw g.conj f.p).trans g.p⟩
lemma act_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) (B) (u : B.Fiber x) :
    (thenArrow f g w hw).act B u = g.act B (f.act B u) := by
  change B.tr ((ProPath.gal g.σ hw g.conj f.p).trans g.p)
      (Sol.conj g.σ hw (Sol.conj f.σ f.conj u)) = _
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
  rfl
lemma mat_thenArrow (f : Arrow x y) (g : Arrow y z)
    (w : Sol ι'' A) (hw : Sol.Conj g.σ f.mid w) :
    mat a n m b b'' (thenArrow f g w hw) = mat a n m b' b'' g * mat a n m b b' f := by
  have e := a.conj_extend g.conj.base
  have tr := b'.mod_galMatrix_transport n b'' m e (ProPath.galRel g.σ hw g.conj f.p)
  simp only [mat, thenArrow, PathBasis.proLabel_trans]
  rw [b.galMatrix_mul n b' b'' (a.conj_extend f.conj.base) f.conj e hw,
    map_mul, map_mul, mul_assoc, ← mul_assoc _ _ (GeneralLinearGroup.map _ (b.galMatrix ..)), ← tr]
  simp only [mul_assoc]
variable [NumberField k]
omit [ProGalois] in
lemma conjugate (ι ι' : k →+* ℂ) : ∃ σ : Gal(ℂ/ℚ), ∀ t, σ (ι t) = ι' t := by
  let i : k →ₐ[ℚ] ℂ := ⟨ι, by simp⟩
  let j : k →ₐ[ℚ] ℂ := ⟨ι', by simp⟩
  let e : k ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  obtain ⟨σ, h⟩ := Fields.exists_extend (j.comp e.symm.toAlgHom)
    (.inl (by erw [← e.trdeg_eq, trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  exact ⟨σ, fun t => (h (e t)).trans (congrArg j (e.symm_apply_apply _))⟩
omit [ProGalois] [Finite α] [DecidableEq α] [SmoothCurve k A] in
include b' in
lemma arrow_nonempty : Nonempty (Arrow x y) := by
  obtain ⟨σ, h⟩ := conjugate ι ι'
  exact ⟨σ, Sol.conj σ h x, Sol.Conj.conj σ h x, .of (b'.refPath _ _)⟩
def loop (g : Pair x) : Arrow x x := ⟨g.σ, x, g.fix, g.p⟩
variable [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
lemma etRep :
    ∃ r : Γ (a.extend ι) →* GroupMat α n m, IsLocallyConstant r ∧
      ∀ g γ, Match g γ → mat a n m b b (loop g) = r γ := by
  apply descend_pair
  · unfold mat loop
    have hx := a.algebraic_extend ι
    have gp := b.continuous_galMatrix n b hx hx (fun g => g.fix) (fun g => g.fix) Pair.continuous_σ
    intro s
    apply IsOpen.preimage _ (isOpen_discrete s)
    apply Continuous.mul
    · exact continuous_of_discreteTopology.comp (b.continuous_proLabel.comp Pair.continuous_p)
    · apply PathBasis.embedding_units.continuous_iff.mpr
      exact (Units.continuous_val.comp gp).matrix_map (ZHat.continuous_mod m)
  · intro g h
    exact mat_thenArrow a n m b b b (loop h) (loop g) _ g.fix
  · intro g h e hp
    have hx := a.algebraic_extend ι
    simp only [mat, loop, b.galMatrix_ext n b hx hx g.fix g.fix e, hp]
variable {X J : Type}
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois]
  [ConnectedSpace (PrimeSpectrum A)] in
lemma restrict_perm [Finite J] (i : J ↪ X) (p : Equiv.Perm X)
    (h : ∀ j, p (i j) ∈ range i) :
    ∃ e : Equiv.Perm J, ∀ j, i (e j) = p (i j) := by
  choose f hf using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro a b he; apply i.injective; apply p.injective; rw [← hf, ← hf, he])), hf⟩
omit [NumberField k] [SmoothCurve k A] [CurveComponents] [ProGalois] in
lemma realize_sub [Finite J] (i : J ↪ X) (r : Γ x →* Equiv.Perm X)
    (hc : IsLocallyConstant r) (h : ∀ γ j, r γ (i j) ∈ range i) :
    ∃ (B : FinEt k A) (e : B.Fiber x ≃ J),
      ∀ γ u, i (e (perm x B γ u)) = r γ (i (e u)) := by
  choose p hp using fun γ => restrict_perm i (r γ) (h γ)
  let d : Γ x →* Equiv.Perm J := MonoidHom.mk' p (by
    intro γ δ
    exact Equiv.ext fun j => i.injective (by rw [hp, Equiv.Perm.mul_apply, hp, hp, map_mul]; rfl))
  have lc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_eventually_eq] at *
    intro γ
    filter_upwards [hc γ] with δ h
    exact Equiv.ext fun j => i.injective (by rw [hp, hp, h])
  obtain ⟨B, e, m⟩ := realize x d lc
  exact ⟨B, e, fun γ u => by rw [m]; exact hp γ _⟩
def Stable (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X) : Prop :=
  ∀ {ι ι'} (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol ι' A) α)
    {x : Sol ι A} {y : Sol ι' A} (f : Arrow x y) (j : J),
    r (mat a n m b b' f) (i j) ∈ range i
lemma label_base [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r) :
    ∃ (B : FinEt k A) (e : B.Fiber (a.extend ι) ≃ J),
      ∀ f : Arrow (a.extend ι) (a.extend ι), ∀ u,
        i (e (f.act B u)) = r (mat a n m b b f) (i (e u)) := by
  obtain ⟨d, lc, hd⟩ := etRep a n m b
  obtain ⟨B, e, g⟩ := realize_sub i (r.comp d) (lc.comp r) (by
    intro γ j
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [MonoidHom.comp_apply, ← hd p γ hp]
    exact h b b _ j)
  refine ⟨B, e, ?_⟩
  rintro ⟨σ, w, t, p⟩ u
  have e' : w = a.extend ι := Sol.ext (fun z => (t z).symm.trans (a.conj_extend t.base z))
  subst w
  let q : Pair (a.extend ι) := ⟨σ, t, p⟩
  obtain ⟨γ, hm⟩ := Pair.exists_match (a.algebraic_extend ι) q
  change i (e (q.move B u)) = r (mat a n m b b (loop q)) _
  rw [hd q γ hm, hm B]
  exact g _ _
lemma labels [Finite J] (i : J ↪ X) (r : GroupMat α n m →* Equiv.Perm X)
    (h : Stable a n m i r)
    (b₀ : PathBasis (Sol ι A) α) :
    ∃ (B : FinEt k A) (e : ∀ {s} (_ : PathBasis (Sol s A) α) (x : Sol s A), B.Fiber x ≃ J),
      ∀ {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
        {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u),
        i (e b' y (f.act B u)) = r (mat a n m b b' f) (i (e b x u)) := by
  obtain ⟨B, d, hd⟩ := label_base a n m b₀ i r h
  have step {s} (b : PathBasis (Sol s A) α) (x : Sol s A) :
      ∃ e : B.Fiber x ≃ J, ∀ f : Arrow (a.extend ι) x, ∀ u,
        i (e (f.act B u)) = r (mat a n m b₀ b f) (i (d u)) := by
    obtain ⟨g⟩ : Nonempty (Arrow x (a.extend ι)) := arrow_nonempty b₀
    obtain ⟨p, hp⟩ := restrict_perm i _ (h b b₀ g)
    refine ⟨(g.act B).trans (d.trans p.symm), fun f u => ?_⟩
    apply (r (mat a n m b b₀ g)).injective
    have k := hd (thenArrow f g _ (Sol.Conj.conj _ g.conj.base _)) u
    rw [mat_thenArrow a n m b₀ b b₀, act_thenArrow, map_mul] at k
    rwa [← hp, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  choose e he using fun {s} => @step s
  refine ⟨B, e, ?_⟩
  intro s t b b' x y f u
  obtain ⟨g⟩ : Nonempty (Arrow (a.extend ι) x) := arrow_nonempty b
  obtain ⟨u, rfl⟩ := (g.act B).surjective u
  have k := he b' y (thenArrow g f _ (Sol.Conj.conj _ f.conj.base _)) u
  rw [act_thenArrow, mat_thenArrow a n m b₀ b b', map_mul] at k
  rw [he b x]
  exact k
structure FrameTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ GroupMat α n m
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    label b' y (f.act B u) = mat a n m b b' f * label b x u
include b in
lemma exists_frameTag : ∃ B, Nonempty (FrameTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (GroupMat α n m)
  obtain ⟨B, e, h⟩ := labels a n m (Embedding.refl _) r
    (by intro _ _ _ _ _ _ _ _; exact ⟨_, rfl⟩) b
  exact ⟨B, ⟨e, @h⟩⟩
structure PathTag (a : Sol (RingHom.id k) A)
    (α : Type) [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] (B : FinEt k A) where
  label {s} (c : PathBasis (Sol s A) α) (x : Sol s A) : B.Fiber x ≃ magnusImage (ZMod m) α n
  rule {s t} (b : PathBasis (Sol s A) α) (b' : PathBasis (Sol t A) α)
      {x : Sol s A} {y : Sol t A} (f : Arrow x y) (u) :
    (label b' y (f.act B u)).val.coeff = (mat a n m b b' f).val *ᵥ (label b x u).val.coeff
include b in
lemma exists_pathTag : ∃ B, Nonempty (PathTag a α n m B) := by
  let r := MulAction.toPermHom (GroupMat α n m) (Word α n → ZMod m)
  let i : magnusImage (ZMod m) α n ↪ (Word α n → ZMod m) :=
    ⟨fun j => j.val.coeff, fun _ _ h => Subtype.ext (coeff_injective h)⟩
  have st : Stable a n m i r := by
    intro s t d d' x y f j
    obtain ⟨p, rfl⟩ := d.proLabel_surjective (x:=a.extend s) (y:=x) j
    have c := a.conj_extend f.conj.base
    refine ⟨d'.proLabel _ _ ((ProPath.gal _ c f.conj p).trans f.p), ?_⟩
    change (d'.proBetti (ZMod m) n _).coeff = (mat a n m d d' f).val *ᵥ (d.proBetti _ _ p).coeff
    rw [d'.proBetti_trans, mat, Units.val_mul, ← mulVec_mulVec,
      d.mod_galMatrix_proBetti n d' m (ProPath.galRel _ c f.conj p), labelGL_val, leftMatrix_mulVec]
    rfl
  obtain ⟨B, e, h⟩ := labels a n m i r st b
  exact ⟨B, ⟨e, @h⟩⟩
omit [NumberField k] [ConnectedSpace (PrimeSpectrum A)] [CurveComponents]
namespace PathTag
variable {a n m} {B : FinEt k A}
    (T : PathTag a α n m B)
lemma tr {z : Sol ι A} (p : ProPath x z) (u) :
    T.label b z (B.tr p u) = b.proLabel (ZMod m) n p * T.label b x u := by
  have h := T.rule b b ⟨1, x, .one _, p⟩ u
  simp only [mat, PathBasis.galMatrix_one, map_one, mul_one, labelGL_val, leftMatrix_mulVec] at h
  exact Subtype.ext (coeff_injective h)
omit [SmoothCurve k A] [ProGalois] in
lemma conj {σ : Gal(ℂ/ℚ)} {u : B.Fiber x} {v : B.Fiber y} (c : Sol.Conj σ u v) :
    (T.label b' y v).val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') y σ)).val *ᵥ
          (T.label b x u).val.coeff := by
  have h := T.rule b b' ⟨σ, y, c.base, .refl y⟩ u
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rwa [c.conj_eq] at h
end PathTag
namespace FrameTag
variable {a n m} {B : FinEt k A}
    (T : FrameTag a α n m B)
def tag (u : Sol ι B) : GroupMat α n m :=
  T.label b (B.proj ι u) (B.fiberEquiv _ ⟨u, rfl⟩)
omit [SmoothCurve k A] [ProGalois] in
lemma bijective : Bijective fun u => (B.proj ι u, T.tag b u) := by
  have aux (x) (u) (h : B.proj ι u = x) :
      T.tag b u = T.label b x (B.fiberEquiv _ ⟨u, h⟩) := by
    subst x
    rfl
  constructor
  · intro u v h
    have hu : B.proj ι u = B.proj ι v := congrArg Prod.fst h
    have k : T.tag b u = T.tag b v := congrArg Prod.snd h
    rw [aux _ u hu, aux _ v rfl] at k
    exact congrArg Subtype.val ((B.fiberEquiv _).injective ((T.label b _).injective k))
  · rintro ⟨x, g⟩
    obtain ⟨u, rfl⟩ := (T.label b x).surjective g
    obtain ⟨⟨w, h⟩, rfl⟩ := (B.fiberEquiv _).surjective u
    exact ⟨w, Prod.ext h (aux _ _ h)⟩
lemma tag_tr {u v : Sol ι B} (p : ProPath u v) :
    T.tag b v = labelGL (b.proLabel (ZMod m) n (p.map (B.proj ι))) * T.tag b u := by
  have h := T.rule b b ⟨1, _, .one _, p.map (B.proj ι)⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [mat, b.galMatrix_one, map_one, mul_one] at h
  have e : (Arrow.mk 1 _ (.one (B.proj ι u)) (p.map (B.proj ι))).act B
      (B.fiberEquiv _ ⟨u, rfl⟩) = B.fiberEquiv _ ⟨v, rfl⟩ :=
    (B.tr_eq_iff _ (B.fiberEquiv _ ⟨u, rfl⟩) _).mpr ⟨p, rfl⟩
  rw [e] at h
  exact h
omit [SmoothCurve k A] [ProGalois] in
lemma tag_conj {σ : Gal(ℂ/ℚ)} {u : Sol ι B} {v : Sol ι' B}
    (c : Sol.Conj σ u v) :
    T.tag b' v = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (B.proj ι u) (a.extend ι') (B.proj ι' v) σ) * T.tag b u := by
  have c' : Sol.Conj σ (B.fiberEquiv _ ⟨u, rfl⟩) (B.fiberEquiv _ ⟨v, rfl⟩) := c
  have h := T.rule b b' ⟨_, _, c'.base, .refl _⟩ (B.fiberEquiv _ ⟨u, rfl⟩)
  simp only [Arrow.act, Equiv.trans_apply, B.tr_refl, Equiv.refl_apply,
    mat, b'.proLabel_refl, map_one, one_mul] at h
  rw [c'.conj_eq] at h
  exact h
end FrameTag
end OAI361461.Curves.FiniteLabels
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves.FiniteLabels
open ArithmeticBridge Function Series
variable {k : Type} [Field k] {ι : k →+* ℂ} {L : Line k}
def coverOf (B : FinEt k L.R) : Cover L := by
  letI := Algebra.compHom B (algebraMap (Polynomial k) L.R)
  exact { carrier := B, towerPoly := .of_algebraMap_eq fun _ => rfl }
section Split
variable (x : Sol ι L.R)
abbrev F (E : Cover L) := E.asFinEt.Fiber x
local instance finiteF (E : Cover L) : Finite (F x E) :=
  Finite.of_equiv _ (E.fiberOfSol x).symm
abbrev action (E : Cover L) : Γ x →* Equiv.Perm (F x E) :=
  perm x E.asFinEt
lemma splits (E T : Cover L) (f : F x T → Equiv.Perm (F x E))
    (h : ∀ γ u i, action x E γ (f u i) = f (action x T γ u) i) :
    E.SplitBy T := by
  let := Fintype.ofFinite (F x E)
  choose g hg using fun i =>
    full x T.asFinEt E.asFinEt (fun u => f u i) (fun γ u => h γ u i)
  apply Cover.SplitBy.of_fiber g _ (L.eval_isUnit x).ne_zero
  · intro t
    obtain ⟨u, rfl⟩ := (T.fiberOfSol x).surjective t
    intro i j e
    have : u.comp (g i) = u.comp (g j) := (E.fiberOfSol x).injective e
    rw [hg, hg] at this
    exact (f u).injective this
  · rw [← Nat.card_eq_fintype_card]
    exact E.card_asFinEt_fiber x
lemma regular {G : Type} [Group G] (T : Cover L) (e : F x T ≃ G)
    (h : ∀ γ, ∃ g : G, ∀ u, e (action x T γ u) = g * e u) :
    T.Regular := by
  constructor
  · refine splits x T T (fun u => e.trans ((Equiv.mulLeft (e u)).trans e.symm)) ?_
    intro γ u i
    obtain ⟨g, hg⟩ := h γ
    apply e.injective
    simp [hg]
  · have : Nonempty (F x T) := ⟨e.symm 1⟩
    exact (T.card_asFinEt_fiber x).symm.trans_ne (Nat.card_pos (α:=F x T)).ne'
lemma closure_exists (E : Cover L) :
    ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧ T.deg = Nat.card (action x E).range := by
  let G := (action x E).range
  let π := (action x E).rangeRestrict
  have lc : IsLocallyConstant π := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (lc_perm x E.asFinEt) γ] with δ h
    exact Subtype.ext h
  let r := MulAction.toPermHom G G
  obtain ⟨B, e, h⟩ := realize x (r.comp π) (lc.comp r)
  let T := coverOf B
  change F x T ≃ G at e
  change ∀ γ u, e (action x T γ u) = π γ * e u at h
  refine ⟨T, regular x T e (fun γ => ⟨_, h γ⟩), splits x E T (fun u => (e u).val) ?_,
    (T.card_asFinEt_fiber x).symm.trans (Nat.card_congr e)⟩
  intro γ u i
  rw [h]
  rfl
end Split
noncomputable local instance _linst_43f3_finiteF_1 : ∀ {k : Type} [inst : Field.{0} k] {ι : RingHom.{0, 0} k ℂ} {L : OAI361461.Curves.Line k} (x : OAI361461.Sol.{0, 0, 0} ι L.R) (E : OAI361461.Curves.Cover L), Finite.{1} (OAI361461.Curves.FiniteLabels.F x E) := @_root_.OAI361461.Curves.FiniteLabels.finiteF
section Wreath
variable (x : Sol ι L.R)
lemma wreath {G : Type} [Group G] [Finite G]
    (A E : Cover L) (π : A →ₐ[L.R] E) (tag : E.Pt ι → G)
    (bij : Bijective fun u => (Cover.pull π u, tag u))
    (act : ∀ g, ∃ φ : E →ₐ[L.R] E, ∀ u : E.Pt ι,
      Cover.pull π (Cover.pull φ u) = Cover.pull π u ∧ tag (Cover.pull φ u) = tag u * g) :
    Nat.card (action x E).range ≤ A.deg.factorial * Nat.card G ^ A.deg := by
  let p : F x E → F x A := fun u => u.comp π
  let t : F x E → G := fun u => tag (E.asFinEt.point u)
  have pt (T : Cover L) : Injective (T.asFinEt.point (x:=x)) := by
    intro u v e
    exact (T.asFinEt.fiberEquiv x).symm.injective (Subtype.ext e)
  have ext (u v : F x E) (h : p u = p v) (k : t u = t v) : u = v := by
    have eq : E.asFinEt.point u = E.asFinEt.point v :=
      bij.1 (Prod.ext (congrArg A.asFinEt.point h) k)
    exact pt _ eq
  have h₀ (i : F x A) : ∃ u, p u = i ∧ t u = 1 := by
    obtain ⟨w, hw⟩ := bij.2 (A.asFinEt.point i, 1)
    have e : Cover.pull π w = A.asFinEt.point i := congrArg Prod.fst hw
    refine ⟨⟨w.toRingHom, fun b => ?_⟩, pt _ e, congrArg Prod.snd hw⟩
    rw [← π.commutes]
    exact (DFunLike.congr_fun e _).trans (i.commutes b)
  choose u₀ pu tu using h₀
  choose γ hy using fun g : (action x E).range => g.property
  let r g := (action x A (γ g), fun i => t (g.val (u₀ i)))
  have inj : Injective r := by
    intro g h e
    have rr (i) : g.val (u₀ i) = h.val (u₀ i) := by
      refine ext _ _ ?_ (congrFun (congrArg Prod.snd e) i)
      rw [← hy, ← hy]
      change ((et x).act E.asFinEt _ _).comp π = ((et x).act E.asFinEt _ _).comp π
      rw [← (et x).natural (D:=A.asFinEt), ← (et x).natural (D:=A.asFinEt)]
      exact DFunLike.congr_fun (congrArg Prod.fst e) _
    apply Subtype.ext
    refine Equiv.ext fun v => ?_
    obtain ⟨φ, hφ⟩ := act (t v)
    let w := u₀ (p v)
    have hw : w.comp φ = v := by
      have f := hφ (E.asFinEt.point w)
      have wt : t w = 1 := tu _
      exact ext _ _ ((pt A (a₁:=p (w.comp φ)) (a₂:=p w) f.1).trans (pu _))
        (f.2.trans (show t w * t v = t v by rw [wt, one_mul]))
    rw [← hw, ← hy, ← hy]
    change (et x).act E.asFinEt _ _ = (et x).act E.asFinEt _ _
    rw [(et x).natural (B:=E.asFinEt), (et x).natural (B:=E.asFinEt)]
    change (action x E _ w).comp φ = (action x E _ w).comp φ
    rw [hy, hy, rr]
  have perm : Nat.card (Equiv.Perm (F x A)) = (Nat.card (F x A)).factorial := by
    classical
    let := Fintype.ofFinite (F x A)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.card_eq_fintype_card]
  simpa [perm, Nat.card_prod, Nat.card_fun, A.card_asFinEt_fiber x] using
    Nat.card_le_card_of_injective r inj
end Wreath
variable {α : Type} [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
lemma card_mat : Nat.card (GroupMat α n m) ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  have h := Nat.card_le_card_of_injective (Units.val : GroupMat α n m → _)
    (fun _ _ => Units.ext)
  change _ ≤ Nat.card (Word α n → Word α n → ZMod m) at h
  simpa [Nat.card_fun, ← pow_mul, pow_two] using h
variable [NumberField k] [CurveComponents]
lemma PathTag.split {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B) (b : PathBasis (Sol ι L.R) α) :
    ∃ T : Cover L, T.Regular ∧ (coverOf B).SplitBy T ∧
      T.deg ≤ m ^ (Nat.card (Word α n) ^ 2) := by
  let x := a.extend ι
  obtain ⟨T, h, r, d⟩ := closure_exists x (coverOf B)
  refine ⟨T, h, r, d.trans_le (le_trans ?_ card_mat)⟩
  change Nat.card (perm x B).range ≤ _
  choose γ hy using fun g : (perm x B).range => g.property
  choose p hp using fun g => exists_match a (γ g)
  refine Nat.card_le_card_of_injective (fun g => mat a n m b b (loop (p g))) ?_
  intro g h e
  refine Subtype.ext (Equiv.ext fun u => (s.label b x).injective
    (Subtype.ext (coeff_injective ?_)))
  rw [← hy, ← hy, ← hp g B, ← hp h B]
  beta_reduce at e
  exact (s.rule b b (loop (p g)) u).trans (by rw [e]; exact (s.rule b b (loop (p h)) u).symm)
namespace FrameTag
variable {A : Type} [CommRing A] [Algebra k A] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] {a : Sol (RingHom.id k) A}
    {B : FinEt k A}
lemma shift (s : FrameTag a α n m B) (b : PathBasis (Sol ι A) α)
    (g : GroupMat α n m) :
    ∃ φ : B →ₐ[A] B, ∀ y u, s.label b y (u.comp φ) = s.label b y u * g := by
  let x := a.extend ι
  let l := s.label b x
  let f := fun u => l.symm (l u * g)
  have hf u : s.label b x (f u) = l u * g := l.apply_symm_apply _
  obtain ⟨φ, hφ⟩ := full x B B f (by
    intro γ u
    obtain ⟨p, hp⟩ := exists_match a γ
    rw [← hp B]
    change (loop p).act B (f u) = f ((loop p).act B u)
    apply (s.label b x).injective
    rw [s.rule, hf, hf]
    unfold l
    rw [s.rule, mul_assoc])
  refine ⟨φ, fun y u => ?_⟩
  let p : ProPath x y := .of (b.refPath _ _)
  let q : Arrow x y := ⟨1, x, .one x, p⟩
  obtain ⟨u, rfl⟩ := (B.tr p).surjective u
  rw [← FinEt.tr_comp]
  change s.label b y (q.act B (u.comp φ)) = s.label b y (q.act B u) * g
  rw [s.rule, s.rule, hφ, hf, ← mul_assoc]
end FrameTag
omit [Finite α] [DecidableEq α] [NumberField k] [CurveComponents] in
private lemma connected_spectrum (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (x : A.Pt ι) : ConnectedSpace (PrimeSpectrum A) := by
  refine { toNonempty := PrimeSpectrum.nonempty_iff_nontrivial.mpr
             x.toRingHom.domain_nontrivial
           toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr (fun S hS => ?_) }
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h|h
  · have : e = 0 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_zero]
    simp [this]
  · have : e = 1 := A.pt_ext ι fun y => by rw [idempotent_eq_of_joined (b.joined y x) e he, h, map_one]
    simp [this]
variable [ProGalois]
lemma frameSheet (A : Cover L) (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) :
    Nonempty (A.FrameSheet a α n m) := by
  have := connected_spectrum A b (a.extend ι)
  obtain ⟨B, ⟨s⟩⟩ := exists_frameTag a n m b
  let := Algebra.compHom B (algebraMap L.R A)
  let : IsScalarTower L.R A B := .of_algebraMap_eq fun _ => rfl
  let : IsScalarTower k L.R B := .of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply k A B x).trans (by
      rw [IsScalarTower.algebraMap_apply k L.R A x]; rfl)
  let D : FinEt k L.R := {
    carrier := B
    etale := .comp _ A _
    finite := .trans A _
  }
  let E := coverOf D
  let π : A →ₐ[L.R] E := IsScalarTower.toAlgHom L.R A B
  refine ⟨{
    E := E
    proj := π
    tag c := s.tag c
    bijective c := s.bijective c
    tag_tr c := fun p => s.tag_tr c p
    tag_conj c d := fun h => s.tag_conj c d h
    split := ?_
  }⟩
  let x := A.res (a.extend ι)
  obtain ⟨T, r, h, d⟩ := closure_exists x E
  refine ⟨T, r, h, d.trans_le ((wreath x A E π (s.tag b) (s.bijective b) ?_).trans ?_)⟩
  · intro g
    obtain ⟨φ, hφ⟩ := s.shift b g
    refine ⟨(φ.restrictScalars L.R : B →ₐ[L.R] B), fun u => ?_⟩
    let u : Sol ι B := u
    let v := u.comp (φ.restrictScalars k)
    have e : B.proj ι v = B.proj ι u := Sol.ext fun a => congrArg _ (φ.commutes a)
    refine ⟨e, ?_⟩
    have aux (y) (hy : B.proj ι v = y) :
        s.tag b v = s.label b y (B.fiberEquiv _ ⟨v, hy⟩) := by
      subst y
      rfl
    exact (aux _ e).trans (hφ _ (B.fiberEquiv _ ⟨u, rfl⟩))
  · rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_mat _)
namespace PathTag
variable {a : Sol (RingHom.id k) L.R} {B : FinEt k L.R}
    (s : PathTag a α n m B)
include s
omit [NumberField k] in
lemma regular_at {K : Type} [Field K] [IsAlgClosed K]
    (σ : k →+* K) (τ : K →+* ℂ)
    (b : PathBasis (Sol (τ.comp σ) L.R) α) :
    ((coverOf B).map σ).Regular := by
  let M := L.map σ
  let E : Cover M := (coverOf B).map σ
  let d := (coverOf B).change σ
  let φ := d.line.hom
  let f : C(Sol τ M.R, Sol (τ.comp σ) L.R) :=
    ⟨d.line.isChange.sol τ, (Sol.continuous_iff _).mpr (fun t => Sol.continuous_apply (φ t))⟩
  let x : Sol τ M.R := (d.line.isChange.sol τ).symm (a.extend _)
  let e : F x E ≃ B.Fiber (f x) := d.isChangeR.sol x.toRingHom
  refine regular x E (e.trans (s.label b (f x))) ?_
  intro γ
  obtain ⟨p, h⟩ := perm_as_tr x γ
  refine ⟨b.proLabel (ZMod m) n (p.map f), fun u => ?_⟩
  rw [action, h E.asFinEt, Equiv.trans_apply, Equiv.trans_apply, ← s.tr]
  exact congrArg _ (Sol.ext fun z => (E.asFinEt.tr_natural B f φ (fun _ _ => rfl)
    d.toRingHom d.map_L p u (e u) (fun _ => rfl) z).symm)
omit [NumberField k] in
lemma regular_all (b : PathBasis (Sol ι L.R) α)
    {K : Type} [Field K] [IsAlgClosed K] (σ : k →+* K) :
    ((coverOf B).map σ).Regular := by
  let σ₀ := algebraMap k (AlgebraicClosure k)
  have r : ((coverOf B).map σ₀).Regular := by
    let := ι.toAlgebra
    let τ : AlgebraicClosure k →ₐ[k] ℂ := IsAlgClosed.lift
    exact s.regular_at σ₀ τ.toRingHom
      ((show ι = τ.toRingHom.comp σ₀ from RingHom.ext (fun z => (τ.commutes z).symm)) ▸ b)
  let := σ.toAlgebra
  let τ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  have c : σ = τ.toRingHom.comp σ₀ := RingHom.ext (fun z => (τ.commutes z).symm)
  let d : Line.Change τ.toRingHom (L.map σ₀) (L.map σ) := by
    rw [c, ← L.map_map]
    exact Line.change ..
  let f := ((coverOf B).map σ₀).changeTo d
  let g := (f.comp ((coverOf B).change σ₀)).ofEq c.symm
  exact (r.change f).change (.ofEquiv (g.compare ((coverOf B).change σ)))
end PathTag
lemma pathSheet (b : PathBasis (Sol ι L.R) α) (a : Sol (RingHom.id k) L.R) :
    Nonempty (L.PathSheet a α n m) := by
  obtain ⟨B, ⟨s⟩⟩ := exists_pathTag a n m b
  exact ⟨{
    E := coverOf B
    label c := s.label c
    label_tr c := fun p u => s.tr c p u
    label_conj c d := fun h => s.conj c d h
    regular σ := s.regular_all b σ
    split := s.split b
  }⟩
end OAI361461.Curves.FiniteLabels
namespace OAI361461.Curves
theorem Cover.FrameSheets.assemblyStep [CurveComponents] [ProGalois] :
    Cover.FrameSheets where
  nonempty b a _ _ := FiniteLabels.frameSheet _ b a
theorem Line.PathSheets.assemblyStep [CurveComponents] [ProGalois] :
    Line.PathSheets where
  nonempty b a _ _ := FiniteLabels.pathSheet b a
end OAI361461.Curves
end
end
end
theorem OMAFold.N0c02594765aa.sol_H2 : OMAFold.N0c02594765aa.H2 := by
  intro hCC hPG
  haveI := hCC; haveI := hPG
  exact OAI361461.Curves.Cover.FrameSheets.assemblyStep
end
section
section
section
noncomputable section
namespace OAI361461.Arith
open Real NumberField
variable {ι : Type*}
private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]
variable (K : Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _
theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]
theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dif_pos ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]
theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)
theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))
end OAI361461.Arith
end
end
end
section
section
noncomputable section
namespace OAI361461
open TensorProduct
universe u v w
variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
public structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x
namespace IsBC
variable {σ : R →+* S} {f : M → N}
section Algebra
variable [alg : Algebra R S]
theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩
public def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (h.exists_equiv rfl).choose
theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x :=
  (h.exists_equiv rfl).choose_spec x
@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := by
  rw [← h.equiv_apply, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
theorem equiv_symm_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv.symm (f x) = 1 ⊗ₜ[R] x := by
  rw [← h.equiv_apply, LinearEquiv.symm_apply_apply]
variable [Module R N] [IsScalarTower R S N]
theorem isBaseChange {f : M →ₗ[R] N} (h : IsBC (algebraMap R S) f) :
    IsBaseChange S f :=
  IsBaseChange.of_equiv _ h.equiv_apply
theorem _root_.IsBaseChange.isBC {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))
theorem iff_isBaseChange (f : M →ₗ[R] N) :
    IsBC (algebraMap R S) f ↔ IsBaseChange S f :=
  ⟨isBaseChange, IsBaseChange.isBC⟩
end Algebra
protected theorem map_add (h : IsBC σ f) (x y : M) : f (x + y) = f x + f y := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, ← he y, tmul_add, map_add]
protected theorem map_smul (h : IsBC σ f) (r : R) (x : M) :
    f (r • x) = σ r • f x := by
  let := σ.toAlgebra
  obtain ⟨e, he⟩ := h.exists_equiv rfl
  rw [← he, ← he x, tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl
public def linearMap (h : IsBC σ f) : M →ₛₗ[σ] N where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul
@[simp] theorem linearMap_apply (h : IsBC σ f) (x : M) : h.linearMap x = f x := rfl
protected theorem map_zero (h : IsBC σ f) : f 0 = 0 := map_zero h.linearMap
theorem induction (h : IsBC σ f) (motive : N → Prop)
    (smul : ∀ (s : S) x, motive (s • f x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (y : N) : motive y := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R S) f := h
  obtain ⟨z, rfl⟩ := h'.equiv.surjective y
  induction z with
  | zero => simpa using smul 0 0
  | tmul s x => rw [equiv_tmul]; exact smul s x
  | add _ _ ih jh => rw [map_add]; exact add _ _ ih jh
theorem span_range (h : IsBC σ f) :
    Submodule.span S (Set.range f) = ⊤ := by
  refine top_unique (fun y hy => ?_)
  clear hy
  induction y using h.induction with
  | smul s x => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv
theorem ext {P : Type*} [AddCommMonoid P] [Module T P]
    {τ : S →+* T} (h : IsBC σ f) {u v : N →ₛₗ[τ] P}
    (hEq : ∀ x, u (f x) = v (f x)) : u = v := by
  ext y
  induction y using h.induction with
  | smul => rw [u.map_smulₛₗ, v.map_smulₛₗ, hEq]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh]
section Lift
variable {P : Type*} [AddCommMonoid P] [Module S P]
theorem exists_lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    ∃ u : N →ₗ[S] P, ∀ x, u (f x) = g x := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  let := Module.compHom P σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  have : IsScalarTower R S P := IsScalarTower.of_compHom R S P
  let f' : M →ₗ[R] N := ⟨⟨f, h.map_add⟩, h.map_smul⟩
  let g' : M →ₗ[R] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  have bc : IsBaseChange S f' := isBaseChange (f := f') h
  exact ⟨bc.lift g', bc.lift_eq g'⟩
public def lift (h : IsBC σ f) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  (h.exists_lift g).choose
@[simp] theorem lift_apply (h : IsBC σ f) (g : M →ₛₗ[σ] P) (x : M) :
    h.lift g (f x) = g x :=
  (h.exists_lift g).choose_spec x
end Lift
section LiftSemi
variable {P : Type*} [AddCommMonoid P] [Module T P]
theorem exists_liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) :
    ∃ u : N →ₛₗ[τ] P, ∀ x, u (f x) = g x := by
  let := Module.compHom P τ
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, g.map_smulₛₗ⟩
  obtain ⟨u, hu⟩ := h.exists_lift g'
  exact ⟨⟨⟨u, map_add u⟩, u.map_smulₛₗ⟩, hu⟩
public def liftₛₗ (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) : N →ₛₗ[τ] P :=
  (h.exists_liftₛₗ τ g).choose
@[simp] theorem liftₛₗ_apply (h : IsBC σ f) (τ : S →+* T) (g : M →ₛₗ[τ.comp σ] P) (x : M) :
    h.liftₛₗ τ g (f x) = g x :=
  (h.exists_liftₛₗ τ g).choose_spec x
end LiftSemi
theorem of_lift_unique {S : Type u} [CommSemiring S] {σ : R →+* S}
    {M : Type v} [AddCommMonoid M] [Module R M]
    {N : Type w} [AddCommMonoid N] [Module S N] (f : M →ₛₗ[σ] N)
    (h : ∀ (P : Type (max u v w)) [AddCommMonoid P] [Module S P] (g : M →ₛₗ[σ] P),
      ∃! u : N →ₗ[S] P, ∀ x, u (f x) = g x) :
    IsBC σ f := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let f' : M →ₗ[R] N := ⟨⟨f, map_add f⟩, f.map_smulₛₗ⟩
  change IsBC (algebraMap R S) f'
  apply IsBaseChange.isBC
  apply IsBaseChange.of_lift_unique
  intro P _ _ _ _ g
  let g' : M →ₛₗ[σ] P := ⟨⟨g, map_add g⟩, fun r x =>
    (g.map_smul r x).trans (IsScalarTower.algebraMap_smul S _ _).symm⟩
  obtain ⟨u, hu, huniq⟩ := h P g'
  exact ⟨u, LinearMap.ext hu, fun _ e => huniq _ (DFunLike.congr_fun e)⟩
theorem congr {g : M → N} {τ : R →+* S} (h : IsBC σ f) (e : σ = τ)
    (he : ∀ x, f x = g x) : IsBC τ g := by
  rw [← e, ← funext he]
  exact h
section Comp
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {τ : S →+* T}
theorem comp {g : N → P} (hg : IsBC τ g) (hf : IsBC σ f) :
    IsBC (τ.comp σ) (fun x => g (f x)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  let F : M →ₛₗ[τ.comp σ] P := hg.linearMap.comp hf.linearMap
  apply of_lift_unique F
  intro Q _ _ k
  obtain ⟨a, ha⟩ := hf.exists_liftₛₗ τ k
  obtain ⟨b, hb⟩ := hg.exists_lift a
  refine ⟨b, fun x => (hb (f x)).trans (ha x), fun c hc => ?_⟩
  refine hg.ext fun y => ?_
  have eq : c.comp hg.linearMap = a := hf.ext fun x => (hc x).trans (ha x).symm
  exact (DFunLike.congr_fun eq y).trans (hb y).symm
theorem of_comp (hf : IsBC σ f) (g : N →ₛₗ[τ] P)
    (h : IsBC (τ.comp σ) (fun x => g (f x))) : IsBC τ g := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  apply of_lift_unique
  intro Q _ _ k
  obtain ⟨a, ha⟩ := h.exists_lift (k.comp hf.linearMap)
  have e : a.comp g = k := hf.ext ha
  refine ⟨a, DFunLike.congr_fun e, fun b hb => ?_⟩
  exact h.ext fun x => (hb (f x)).trans (ha x).symm
theorem comp_iff (hf : IsBC σ f) (g : N →ₛₗ[τ] P) :
    IsBC (τ.comp σ) (fun x => g (f x)) ↔ IsBC τ g :=
  ⟨of_comp hf g, fun h => h.comp hf⟩
end Comp
theorem ringHom (σ : R →+* S) : IsBC σ σ := by
  let := σ.toAlgebra
  exact (IsBaseChange.linearMap R S).isBC
theorem tensor (R S M : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] :
    IsBC (algebraMap R S) (TensorProduct.mk R S M 1) :=
  (TensorProduct.isBaseChange R M S).isBC
theorem surjective (h : IsBC σ f) (hσ : Function.Surjective σ) :
    Function.Surjective f := by
  intro y
  induction y using h.induction with
  | smul s x => obtain ⟨r, rfl⟩ := hσ s; exact ⟨_, h.map_smul r x⟩
  | add _ _ ih jh =>
    obtain ⟨x, rfl⟩ := ih
    obtain ⟨y, rfl⟩ := jh
    exact ⟨_, h.map_add x y⟩
theorem bijective (h : IsBC σ f) (hσ : Function.Bijective σ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective σ hσ
  let τ := e.symm.toRingHom
  let g : M →ₛₗ[τ.comp σ] M := ⟨⟨id, fun _ _ => rfl⟩, fun r x =>
    congrArg (· • x) (e.symm_apply_apply r).symm⟩
  obtain ⟨u, hu⟩ := h.exists_liftₛₗ τ g
  have hu' : Function.LeftInverse u f := hu
  exact ⟨hu'.injective, h.surjective hσ.2⟩
theorem of_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Surjective σ)
    (hf : Function.Bijective f) : IsBC σ f := by
  apply of_lift_unique
  intro P _ _ g
  let e := Equiv.ofBijective f hf
  let u : N → P := fun y => g (e.symm y)
  have hu (x : M) : u (f x) = g x := congrArg g (e.symm_apply_apply x)
  let U : N →ₗ[S] P := {
    toFun := u
    map_add' := by
      rintro x y
      obtain ⟨x, rfl⟩ := hf.2 x
      obtain ⟨y, rfl⟩ := hf.2 y
      rw [← map_add, hu, hu, hu, map_add]
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hσ s
      obtain ⟨x, rfl⟩ := hf.2 y
      change u (σ r • f x) = σ r • u (f x)
      rw [← f.map_smulₛₗ, hu, hu, g.map_smulₛₗ]
  }
  refine ⟨U, hu, fun v hv => LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact (hv x).trans (hu x).symm
theorem iff_bijective (f : M →ₛₗ[σ] N) (hσ : Function.Bijective σ) :
    IsBC σ f ↔ Function.Bijective f :=
  ⟨fun h => h.bijective hσ, of_bijective f hσ.2⟩
theorem iff_bijective_id {P : Type*} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P) :
    IsBC (RingHom.id R) f ↔ Function.Bijective f :=
  iff_bijective _ Function.bijective_id
protected theorem id :
    IsBC (RingHom.id R) (fun x : M => x) :=
  (iff_bijective_id LinearMap.id).mpr Function.bijective_id
theorem of_linearEquiv {P : Type*} [AddCommMonoid P] [Module R P] (e : M ≃ₗ[R] P) :
    IsBC (RingHom.id R) e :=
  (iff_bijective_id e.toLinearMap).mpr e.bijective
theorem iff_lift_bijective {P : Type*} [AddCommMonoid P] [Module S P]
    (h : IsBC σ f) (g : M →ₛₗ[σ] P) :
    IsBC σ g ↔ Function.Bijective (h.lift g) := by
  rw [← iff_bijective_id, ← h.comp_iff]
  simp
section LiftEquiv
variable {P : Type*} [AddCommMonoid P] [Module S P] {g : M → P}
public def liftEquiv (h : IsBC σ f) (h' : IsBC σ g) : N ≃ₗ[S] P :=
  LinearEquiv.ofBijective _ ((h.iff_lift_bijective h'.linearMap).mp h')
@[simp] theorem liftEquiv_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    h.liftEquiv h' (f x) = g x :=
  h.lift_apply _ _
@[simp] theorem liftEquiv_symm_apply (h : IsBC σ f) (h' : IsBC σ g) (x : M) :
    (h.liftEquiv h').symm (g x) = f x := by
  rw [← h.liftEquiv_apply h' x, LinearEquiv.symm_apply_apply]
end LiftEquiv
end IsBC
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461.IsBC
open Function TensorProduct
variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]
section Algebra
variable [Algebra R S]
private def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f
private theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f
private theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x
end Algebra
variable {σ : R →+* S}
section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)
theorem five (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (sq₃ : ∀ x, g₃ (i₃ x) = i₄ (f₃ x)) (sq₄ : ∀ x, g₄ (i₄ x) = i₅ (f₄ x))
    (u₁ : Exact f₁ f₂) (u₂ : Exact f₂ f₃) (u₃ : Exact f₃ f₄)
    (v₁ : Exact g₁ g₂) (v₂ : Exact g₂ g₃) (v₃ : Exact g₃ g₄)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₄ : IsBC σ i₄) (bc₅ : IsBC σ i₅) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) (f₃.baseChange S) (f₄.baseChange S) g₁ g₂ g₃ g₄
    (extend i₁) (extend i₂) (extend i₃) (extend i₄) (extend i₅)
    (extend_square sq₁) (extend_square sq₂) (extend_square sq₃) (extend_square sq₄)
    (Module.Flat.lTensor_exact S u₁)
    (Module.Flat.lTensor_exact S u₂)
    (Module.Flat.lTensor_exact S u₃) v₁ v₂ v₃
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂) ((iff_extend i₄).mp bc₄)
    ((iff_extend i₅).mp bc₅).1
theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv
theorem of_left_exact (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (iu : Injective f₁) (v : Exact g₁ g₂) (iv : Injective g₁)
    (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃) :
    IsBC σ i₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₁).mpr
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (Module.Flat.lTensor_exact S u) v
    ((iff_extend i₂).mp bc₂) ((iff_extend i₃).mp bc₃).1
    (Module.Flat.lTensor_preserves_injective_linearMap f₁ iu) iv
end
section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃)
variable {i₁ : M₁ → N₁} {i₂ : M₂ → N₂} {i₃ : M₃ → N₃}
theorem map_exact_or
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (h : Surjective f₂ ∨ σ.Flat) :
    Exact g₁ g₂ := by
  let := σ.toAlgebra
  apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend bc₁.linearMap) (extend bc₂.linearMap) (extend bc₃.linearMap)
    (extend_square sq₁) (extend_square sq₂)
    ((iff_extend bc₁.linearMap).mp bc₁).2
    ((iff_extend bc₂.linearMap).mp bc₂)
    ((iff_extend bc₃.linearMap).mp bc₃).1).mp
  rcases h with hs | hσ
  · exact lTensor_exact S u hs
  · have : Module.Flat R S := hσ
    exact Module.Flat.lTensor_exact S u
theorem map_surjective (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Surjective f₁) :
    Surjective g₁ := by
  intro y
  induction y using bc₂.induction with
  | smul s x =>
    obtain ⟨x, rfl⟩ := h x
    exact ⟨s • i₁ x, by rw [map_smul, sq]⟩
  | add _ _ ih jh =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := jh
    exact ⟨_, map_add g₁ a b⟩
theorem map_injective (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Injective f₁) (hσ : σ.Flat) :
    Injective g₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  have sq' := extend_square (i₁ := bc₁.linearMap) (i₂ := bc₂.linearMap) (f₁ := f₁)
    (g₁ := g₁) sq
  intro x y hxy
  obtain ⟨x, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 x
  obtain ⟨y, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 y
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, sq'] at hxy
  apply congrArg
  exact Module.Flat.lTensor_preserves_injective_linearMap f₁ h
    (((iff_extend bc₂.linearMap).mp bc₂).1 hxy)
end
section Basis
variable {ι : Type*} {i : M₁ → N₁}
public def basis (h : IsBC σ i) (b : Module.Basis ι R M₁) : Module.Basis ι S N₁ :=
  letI := σ.toAlgebra
  (b.baseChange S).map (equiv (show IsBC (algebraMap R S) i from h))
@[simp] theorem basis_apply (h : IsBC σ i) (b : Module.Basis ι R M₁) (j : ι) :
    h.basis b j = i (b j) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  change (b.baseChange S).map H.equiv j = _
  simp
theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective
theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]
theorem span (h : IsBC σ i) (b : ι → M₁)
    (hb : Submodule.span R (Set.range b) = ⊤) :
    Submodule.span S (Set.range (fun j => i (b j))) = ⊤ := by
  let L := Submodule.span S (Set.range (fun j => i (b j)))
  have : (⊤ : Submodule R M₁) ≤ L.comap h.linearMap := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨j, rfl⟩)
  apply top_unique
  rw [← h.span_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact this (show x ∈ (⊤ : Submodule R M₁) from trivial)
theorem finite [Module.Finite R M₁] (h : IsBC σ i) : Module.Finite S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Finite.equiv H.equiv
theorem flat [Module.Flat R M₁] (h : IsBC σ i) : Module.Flat S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Flat.of_linearEquiv H.equiv.symm
theorem pi [Finite ι] {M N : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module S (N j)]
    {f : ∀ j, M j → N j} (h : ∀ j, IsBC σ (f j)) :
    IsBC σ (fun (x : ∀ j, M j) j => f j (x j)) := by
  classical
  let := Fintype.ofFinite ι
  let := σ.toAlgebra
  have H : ∀ j, IsBC (algebraMap R S) (f j) := h
  apply of_equiv ((piRight R S S M).trans (LinearEquiv.piCongrRight (fun j => (H j).equiv)))
  intro x
  ext j
  simp [piRight_apply]
theorem prod {i' : M₂ → N₂} (h : IsBC σ i) (h' : IsBC σ i') :
    IsBC σ (fun x : M₁ × M₂ => (i x.1, i' x.2)) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  have H' : IsBC (algebraMap R S) i' := h'
  apply of_equiv ((prodRight R S S M₁ M₂).trans (H.equiv.prodCongr H'.equiv))
  intro x
  simp
theorem of_subsingleton [Subsingleton M₁] [Subsingleton N₁] (σ : R →+* S) (i : M₁ → N₁) :
    IsBC σ i := by
  let := σ.toAlgebra
  exact of_equiv (LinearEquiv.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩)
    (fun _ => Subsingleton.elim _ _)
end Basis
end OAI361461.IsBC
end
end
end
section
section
noncomputable section
namespace Submodule
variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {P : Type*} [AddCommMonoid P] [Module T P]
variable {σ : R →+* S} {τ : S →+* T}
public def spanMap (f : M →ₛₗ[σ] N) (p : Submodule R M) : Submodule S N :=
  span S (f '' p)
lemma mem_spanMap_of_mem (f : M →ₛₗ[σ] N) {p : Submodule R M} {x} (hx : x ∈ p) :
    f x ∈ p.spanMap f :=
  subset_span ⟨x, hx, rfl⟩
lemma spanMap_le_iff_le_comap {f : M →ₛₗ[σ] N} {p : Submodule R M} {q : Submodule S N} :
    p.spanMap f ≤ q ↔ p ≤ q.comap f :=
  span_le.trans Set.image_subset_iff
lemma gc_spanMap_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (spanMap f) (comap f) :=
  fun _ _ => spanMap_le_iff_le_comap
variable (f : M →ₛₗ[σ] N)
lemma spanMap_eq_map [RingHomSurjective σ] (p : Submodule R M) :
    p.spanMap f = p.map f :=
  eq_of_forall_ge_iff fun _ => by rw [spanMap_le_iff_le_comap, map_le_iff_le_comap]
lemma spanMap_id (p : Submodule R M) : p.spanMap LinearMap.id = p := by
  rw [spanMap_eq_map, map_id]
lemma spanMap_mono : Monotone (spanMap f) :=
  (gc_spanMap_comap f).monotone_l
@[simp]
lemma spanMap_bot : spanMap f ⊥ = ⊥ :=
  (gc_spanMap_comap f).l_bot
lemma spanMap_sup (p q : Submodule R M) :
    (p ⊔ q).spanMap f = p.spanMap f ⊔ q.spanMap f :=
  (gc_spanMap_comap f).l_sup
lemma spanMap_iSup {ι : Sort*} (p : ι → Submodule R M) :
    (⨆ i, p i).spanMap f = ⨆ i, (p i).spanMap f :=
  (gc_spanMap_comap f).l_iSup
lemma spanMap_top :
    spanMap f ⊤ = span S (Set.range f) := by
  exact congrArg (span S) (Set.image_univ (f := f))
lemma spanMap_span (s : Set M) :
    (span R s).spanMap f = span S (f '' s) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, span_le, span_le, Set.image_subset_iff]; rfl
lemma spanMap_span_range {ι : Sort*} (v : ι → M) :
    (span R (Set.range v)).spanMap f = span S (Set.range (f ∘ v)) := by
  rw [spanMap_span, Set.range_comp]
lemma spanMap_spanMap {ρ : R →+* T} [RingHomCompTriple σ τ ρ] (g : N →ₛₗ[τ] P)
    (p : Submodule R M) :
    (p.spanMap f).spanMap g = p.spanMap (g.comp f) :=
  eq_of_forall_ge_iff fun _ => by
    rw [spanMap_le_iff_le_comap, spanMap_le_iff_le_comap, spanMap_le_iff_le_comap]
    rfl
variable {f}
lemma spanMap_map
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' →ₛₗ[σ] N'} {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'}
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule R M) :
    (p.map a).spanMap g = (p.spanMap f).map a' := by
  rw [← spanMap_eq_map, ← spanMap_eq_map a', spanMap_spanMap, spanMap_spanMap]
  rw [show a'.comp f = g.comp a from LinearMap.ext hs]
end Submodule
namespace OAI361461.IsBC
open Function Submodule
open scoped TensorProduct
section
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {N : Type*} [AddCommMonoid N] [Module S N]
variable {σ : R →+* S} {f : M →ₛₗ[σ] N}
lemma spanMap_top (h : IsBC σ f) :
    Submodule.spanMap f ⊤ = ⊤ := by
  rw [Submodule.spanMap_top, h.span_range]
variable [Algebra R S] {f : M → N}
lemma _root_.Submodule.baseChange_eq_spanMap (p : Submodule R M) :
    p.baseChange S = p.spanMap (IsBC.tensor R S M).linearMap :=
  baseChange_eq_span S p
lemma map_baseChange (h : IsBC (algebraMap R S) f) (p : Submodule R M) :
    (p.baseChange S).map h.equiv.toLinearMap = p.spanMap h.linearMap := by
  rw [baseChange_eq_spanMap, ← spanMap_eq_map, spanMap_spanMap]
  congr 1
  exact LinearMap.ext h.equiv_apply
public def extract (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) : N →+ M :=
  let g := (TensorProduct.lid R M).toLinearMap.comp (l.rTensor M)
  g.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom
lemma extract_smul_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (s : S) (x : M) :
    h.extract l (s • f x) = l s • x := by
  change (TensorProduct.lid R M) ((l.rTensor M) (h.equiv.symm (s • f x))) = _
  rw [← h.equiv_tmul, LinearEquiv.symm_apply_apply]
  rfl
lemma extract_apply_apply (h : IsBC (algebraMap R S) f) (l : S →ₗ[R] R) (x : M) :
    h.extract l (f x) = l 1 • x := by
  simpa only [one_smul] using h.extract_smul_apply l 1 x
lemma sum_extract (h : IsBC (algebraMap R S) f)
    {ι : Type*} (b : Module.Basis ι R S) (y : N) :
    ∃ t : Finset ι, ∀ u : Finset ι, t ⊆ u →
      (∑ i ∈ u, b i • f (h.extract (b.coord i) y)) = y := by
  classical
  induction y using h.induction with
  | smul s x =>
    refine ⟨(b.repr s).support, fun u hu => ?_⟩
    simp only [extract_smul_apply, h.map_smul, smul_smul, ← Algebra.commutes,
      ← Algebra.smul_def,
      ← Finset.sum_smul]
    have hs : (∑ i ∈ (b.repr s).support, (b.coord i s) • b i) = s :=
      b.linearCombination_repr s
    rw [← Finset.sum_subset hu, hs]
    intro i _ hi
    change (b.repr s i) • b i = 0
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  | add y z ih jh =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := jh
    refine ⟨t ∪ t', fun u hu => ?_⟩
    obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hu
    simp only [_root_.map_add, h.map_add, smul_add, Finset.sum_add_distrib, ht u h₁, ht' u h₂]
lemma extract_natural (h : IsBC (algebraMap R S) f)
    {M' : Type*} [AddCommMonoid M'] [Module R M']
    {N' : Type*} [AddCommMonoid N'] [Module S N']
    {g : M' → N'} (h' : IsBC (algebraMap R S) g)
    {a : M →ₗ[R] M'} {a' : N →ₗ[S] N'} (hs : ∀ x, a' (f x) = g (a x))
    (l : S →ₗ[R] R) (y : N) :
    h'.extract l (a' y) = a (h.extract l y) := by
  induction y using h.induction with
  | smul s x => rw [_root_.map_smul, hs, extract_smul_apply, extract_smul_apply,
      _root_.map_smul]
  | add _ _ ih jh => simp only [_root_.map_add, ih, jh]
variable {f : M →ₛₗ[algebraMap R S] N}
lemma extract_mem (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} (hy : y ∈ p.spanMap f)
    (l : S →ₗ[R] R) :
    h.extract l y ∈ p := by
  suffices ∀ s : S, h.extract l (s • y) ∈ p from (one_smul S y ▸ this 1)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    intro s
    rw [extract_smul_apply]
    exact p.smul_mem _ hx
  | zero => simp
  | add _ _ _ _ ih jh =>
    intro s
    rw [smul_add, _root_.map_add]
    exact p.add_mem (ih s) (jh s)
  | smul _ _ _ ih =>
    intro s
    rw [smul_smul]
    exact ih _
lemma mem_spanMap_iff [Module.Free R S] (h : IsBC (algebraMap R S) f)
    {p : Submodule R M} {y : N} :
    y ∈ p.spanMap f ↔ ∀ l : S →ₗ[R] R, h.extract l y ∈ p := by
  refine ⟨fun hy => h.extract_mem hy, fun hx => ?_⟩
  obtain ⟨t, ht⟩ := h.sum_extract (Module.Free.chooseBasis R S) y
  rw [← ht t le_rfl]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mem_spanMap_of_mem _ (hx _))
end
section
variable {K L : Type*} [Field K] [Field L]
variable {M : Type*} [AddCommGroup M] [Module K M]
variable {N : Type*} [AddCommGroup N] [Module L N]
variable {σ : K →+* L} {f : M →ₛₗ[σ] N}
lemma apply_mem_spanMap_iff (h : IsBC σ f) {p : Submodule K M} {x : M} :
    f x ∈ p.spanMap f ↔ x ∈ p := by
  refine ⟨fun hx => ?_, mem_spanMap_of_mem f⟩
  let := σ.toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have ex := h.extract_mem hx l
  rwa [extract_apply_apply, hl, one_smul] at ex
lemma comap_spanMap (h : IsBC σ f) (p : Submodule K M) :
    (p.spanMap f).comap f = p := by
  ext; rw [mem_comap, h.apply_mem_spanMap_iff]
lemma spanMap_injective (h : IsBC σ f) : Injective (spanMap f) :=
  LeftInverse.injective h.comap_spanMap
lemma spanMap_le_spanMap_iff (h : IsBC σ f) {p q : Submodule K M} :
    p.spanMap f ≤ q.spanMap f ↔ p ≤ q := by
  rw [spanMap_le_iff_le_comap, h.comap_spanMap]
lemma field_injective {f : M → N} (h : IsBC σ f) : Injective f := by
  have h' : IsBC σ h.linearMap := h
  rw [show f = (h.linearMap : M → N) from rfl, injective_iff_map_eq_zero]
  intro x hx
  rw [← mem_bot K, ← h'.apply_mem_spanMap_iff, hx]
  exact Submodule.zero_mem _
lemma spanMap_inf (h : IsBC σ f) (p q : Submodule K M) :
    (p ⊓ q).spanMap f = p.spanMap f ⊓ q.spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_inf, forall_and]
lemma spanMap_iInf (h : IsBC σ f) {ι : Sort*} (p : ι → Submodule K M) :
    (⨅ i, p i).spanMap f = ⨅ i, (p i).spanMap f := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, mem_iInf]
  exact forall_comm
variable {M' : Type*} [AddCommGroup M'] [Module K M']
variable {N' : Type*} [AddCommGroup N'] [Module L N']
variable {g : M' →ₛₗ[σ] N'}
variable {a : M →ₗ[K] M'} {a' : N →ₗ[L] N'}
lemma spanMap_comap (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) (p : Submodule K M') :
    (p.comap a).spanMap f = (p.spanMap g).comap a' := by
  let := σ.toAlgebra
  ext
  simp only [h.mem_spanMap_iff, h'.mem_spanMap_iff, mem_comap,
    h.extract_natural h' hs]
lemma spanMap_range (h : IsBC σ f)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.range a).spanMap g = LinearMap.range a' := by
  rw [← Submodule.map_top, spanMap_map hs, h.spanMap_top, Submodule.map_top]
lemma spanMap_ker (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    (LinearMap.ker a).spanMap f = LinearMap.ker a' := by
  rw [← comap_bot, h.spanMap_comap h' hs, spanMap_bot, comap_bot]
lemma restrict_iff_spanMap (h : IsBC σ f) {p : Submodule K M} {q : Submodule L N}
    (hf : ∀ x ∈ p, f x ∈ q) :
    IsBC σ (f.restrict hf) ↔ p.spanMap f = q := by
  constructor
  · intro h'
    simpa only [range_subtype] using
      h'.spanMap_range (g := f) (a := p.subtype) (a' := q.subtype) (fun _ => rfl)
  rintro rfl
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := p))
  apply of_lift_unique
  intro P _ _ g
  let u := (h.lift (g.comp r)).comp (p.spanMap f).subtype
  have hu (x : p) : u (f.restrict hf x) = g x := by
    change h.lift (g.comp r) (f x) = _
    rw [lift_apply]
    change g ((r.comp p.subtype) x) = _
    rw [hr]
    rfl
  refine ⟨u, hu, fun v hv => ?_⟩
  ext ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (hv ⟨x, hx⟩).trans (hu ⟨x, hx⟩).symm
  | zero => exact (_root_.map_zero v).trans (_root_.map_zero u).symm
  | add x y hx hy ih jh =>
    change v (⟨x, hx⟩ + ⟨y, hy⟩) = u (⟨x, hx⟩ + ⟨y, hy⟩)
    simp [ih, jh]
  | smul s x hx ih =>
    change v (s • ⟨x, hx⟩) = u (s • ⟨x, hx⟩)
    simp [ih]
lemma restrict_spanMap (h : IsBC σ f) (p : Submodule K M) :
    IsBC σ (f.restrict (p := p) (fun _ => mem_spanMap_of_mem f)) :=
  (h.restrict_iff_spanMap _).mpr rfl
lemma apply_mem_span_image_iff {f : M → N} (h : IsBC σ f) {x} {s : Set M} :
    f x ∈ Submodule.span L (f '' s) ↔ x ∈ Submodule.span K s := by
  rw [show f = (h.linearMap : M → N) from rfl, ← spanMap_span]
  exact (show IsBC σ h.linearMap from h).apply_mem_spanMap_iff
lemma linearIndependent_comp_iff {f : M → N} (h : IsBC σ f)
    {ι : Type*} (v : ι → M) :
    LinearIndependent L (f ∘ v) ↔ LinearIndependent K v := by
  rw [linearIndependent_iff_notMem_span, linearIndependent_iff_notMem_span]
  refine forall_congr' fun i => not_congr ?_
  rw [Set.image_comp, comp_apply, h.apply_mem_span_image_iff]
lemma map_injective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Injective a' ↔ Injective a := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ← h.spanMap_injective.eq_iff,
    h.spanMap_ker h' hs, spanMap_bot]
lemma map_surjective_iff (h : IsBC σ f) (h' : IsBC σ g)
    (hs : ∀ x, a' (f x) = g (a x)) :
    Surjective a' ↔ Surjective a := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, ← h'.spanMap_injective.eq_iff,
    h.spanMap_range hs, h'.spanMap_top]
end
end OAI361461.IsBC
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
  {a : A} {n : ℤ}
open LaurentSeries
lemma cancel_order {K : Type} [Field K] {s t : K⸨X⸩} (hs : s ≠ 0)
    {n m : ℤ} (h : HasOrder (s*t) n) (h' : s.order + m ≤ n) :
    HasOrder t m := by
  by_cases ht : t = 0
  · simp [ht, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero ht]
  rw [hasOrder_iff_of_ne_zero (mul_ne_zero hs ht), HahnSeries.order_mul hs ht] at h
  exact le_of_add_le_add_left (h'.trans h)
theorem reg_of_smul {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d)
    (ha : f • a ∈ A.reg) : a ∈ A.reg := by
  let ι := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,h⟩ := A.exists_unwinds ι (some y)
  refine ⟨e,h,fun p => ?_⟩
  have hz : f.eval₂ ι y ≠ 0 := by
    have hh : IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y) := hf.map (eval₂RingHom ι y)
    rw [hy, isCoprime_zero_right] at hh
    exact hh.ne_zero
  have ho := p.hasOrder_some ha
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at ho
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp hne) ho ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero (by simpa [IsRoot, eval_map] using hz)]
  simp
omit [CharZero k] in
theorem smul_W_iff {f : k[X]} (hf : f ≠ 0) (ha : a ∈ A.reg) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  constructor
  · intro h
    refine mem_W_iff.mpr ⟨ha, fun K _ ι e p => ?_⟩
    have ho := p.hasOrder_none h
    rw [Branch.smul] at ho
    exact cancel_order (mt (L.subst_poly_eq_zero ..).mp hf) ho
      (by rw [Line.order_subst_none]; exact le_of_eq (by ring))
  · intro h
    simpa using smul_mem_W ((L.algebraMap_mem_Bdd (p := f)).mpr (fun _ => le_rfl)) h
theorem smul_coprime_W_iff {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) :=
  ⟨fun h => (smul_W_iff hne (reg_of_smul hne hf h.1)).mp h,
   fun h => (smul_W_iff hne h.1).mpr h⟩
theorem X_sub_C_W_iff {x : k} (hx : L.d.eval x ≠ 0) :
    (X - C x) • a ∈ A.W n ↔ a ∈ A.W (n-1) := by
  rw [smul_coprime_W_iff (X_sub_C_ne_zero _)
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
    natDegree_X_sub_C, Int.ofNat_one]
variable {I : Type}
section
variable (b : Basis I L.R A) (wt : I → ℕ)
  (hb : ∀ i, b i ∈ A.W (wt i))
  (h : ∀ n (a : A), a ∈ A.W n → ∀ i, b.repr a i ∈ L.Bdd (n-wt i))
public def Frame.ofBasis : A.Frame I where
  toBasis := b
  wt := wt
  mem_reg_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a
    constructor
    · intro ha i
      obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
      exact ⟨_,L.algebraMap_poly (h _ a hn i)⟩
    · intro ha
      rw [← b.sum_repr a]
      refine A.reg.sum_mem fun i _ => ?_
      obtain ⟨p,hp⟩ := ha i
      rw [← hp, IsScalarTower.algebraMap_smul]
      exact A.reg.smul_mem (hb i).1 _
  mem_W_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a n
    refine ⟨h _ _, fun ha => ?_⟩
    rw [← b.sum_repr a]
    exact (A.W n).sum_mem fun i _ => by simpa using smul_mem_W (ha i) (hb i)
@[simp] theorem Frame.ofBasis_toBasis : (Frame.ofBasis b wt hb h).toBasis = b := rfl
@[simp] theorem Frame.ofBasis_wt : (Frame.ofBasis b wt hb h).wt = wt := rfl
end
variable [Fintype I]
theorem frame_of_generation (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ n (a : A), a ∈ A.W n →
      ∃ c : I → L.R, (∀ i, c i ∈ L.Bdd (n-wt i)) ∧ ∑ i, c i • g i = a) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  have hs : ⊤ ≤ Submodule.span L.R (Set.range g) := by
    intro a _
    obtain ⟨m,ha⟩ := exists_d_pow_smul_reg a
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
    obtain ⟨c,_,hc⟩ := h _ _ hn
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, _root_.map_pow] at hc
    rw [← Submodule.smul_mem_iff_of_isUnit _ (L.d_unit.pow m), ← hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := basisOfTopLeSpanOfCardEqFinrank g hs hcard
  have hb : ⇑b = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  rw [← hb] at hg h ⊢
  refine ⟨Frame.ofBasis b wt hg ?_, fun _ => rfl, rfl⟩
  intro n a ha i
  obtain ⟨c,hc,rfl⟩ := h n a ha
  classical
  simpa [Finsupp.single_apply] using hc i
theorem frame_of_specialization {x : k} (hx : L.d.eval x ≠ 0)
    (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ (n : ℕ) (a : A), a ∈ A.W n →
      ∃ c : I → k, (∀ i, n < wt i → c i = 0) ∧
        ∃ b : A, a - ∑ i, c i • g i = (X - C x) • b) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  refine frame_of_generation g wt hcard hg ?_
  intro n
  induction n using (measure (fun n : ℤ => (n+1).toNat)).wf.induction with
  | h n ih =>
    intro a ha
    rcases lt_or_ge n 0 with hn|hn
    · rw [A.W_neg hn, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
    lift n to ℕ using hn
    obtain ⟨c,hc,b,hb⟩ := h n a ha
    have hb' : b ∈ A.W ((n:ℤ)-1) := by
      rw [← X_sub_C_W_iff hx, ← hb]
      refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
      rcases le_or_gt (wt i) n with hi|hi
      · exact (A.W n).smul_mem _ (A.W_mono (Int.ofNat_le.mpr hi) (hg i))
      · simp [hc i hi]
    have lt : ((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat := by omega
    obtain ⟨d,hd,hd'⟩ := ih ((n:ℤ)-1) lt b hb'
    refine ⟨fun i => algebraMap k[X] L.R (X-C x) * d i + algebraMap k L.R (c i), fun i => ?_, ?_⟩
    · apply Submodule.add_mem
      · have hf : algebraMap k[X] L.R (X-C x) ∈ L.Bdd 1 := by simp [-map_sub]
        convert L.mul_mem_Bdd hf (hd i) using 2
        omega
      · rcases le_or_gt (wt i) n with hi|hi
        · rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq]
          simp [hi]
        · simp [hc i hi]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, IsScalarTower.algebraMap_smul]
      rw [← Finset.smul_sum, hd', ← hb, sub_add_cancel]
end OAI361461.Curves.Cover
namespace OAI361461
open Module
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype I]
theorem exists_basis_weighted (s : ℕ → Set V)
    (hs : Submodule.span k (⋃ n, s n) = ⊤)
    (hI : Fintype.card I = finrank k V) :
    ∃ (b : Basis I k V) (w : I → ℕ), (∀ i, b i ∈ s (w i)) ∧
      ∀ n, ∀ x ∈ s n, ∀ i, n < w i → b.repr x i = 0 := by
  classical
  have hex : ∃ N, ∃ (b : Basis I k V) (w : I → ℕ),
      (∀ i, b i ∈ s (w i)) ∧ ∑ i, w i = N := by
    obtain ⟨t,ht,hsp,hli⟩ := exists_linearIndependent k (⋃ n, s n)
    let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite t
    let e : I ≃ t := Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
    choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
    exact ⟨_,b.reindex e.symm,w, by simpa [b], rfl⟩
  obtain ⟨b,w,hb,hw⟩ := Nat.find_spec hex
  refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
  by_contra hne
  have : Nonempty I := ⟨i⟩
  have hli := b.linearIndependent.update i x
    ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hne, by simp⟩
  have hlt : ∑ j, Function.update w i n j < ∑ j, w j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa⟩
    by_cases hj : j = i
    · simpa [hj] using hi.le
    · simp [hj]
  rw [hw] at hlt
  refine Nat.find_min hex hlt ⟨Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank hI).ge, Function.update w i n, fun j => ?_, rfl⟩
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hb j
end OAI361461
namespace OAI361461.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
namespace Eval
variable {x : k} (hx : L.d.eval x ≠ 0)
public def point : Sol (RingHom.id k) L.R :=
  L.eval _ _ hx.isUnit
theorem point_poly (f : k[X]) :
    point hx (algebraMap k[X] L.R f) = f.eval x := by
  erw [point, Line.sol_poly, Line.eval_t]
  rfl
theorem dvd_of_point {r : L.R} (h : point hx r = 0) :
    algebraMap k[X] L.R (X - C x) ∣ r := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  have hd : X - C x ∣ f :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, ← point_poly hx, ← hf, _root_.map_mul, h, zero_mul])
  rw [← (L.d_unit.pow n).dvd_mul_right, hf]
  exact _root_.map_dvd _ hd
public def eval : A →ₗ[k] (Fin A.deg → k) where
  toFun a i := point hx (A.basis.repr a i)
  map_add' a b := funext fun i => by simp
  map_smul' r a := funext fun i => by
    simp only [← IsScalarTower.algebraMap_smul (R := k) L.R r a, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    simp
theorem eval_poly_smul (f : k[X]) (a : A) :
    eval A hx (f • a) = f.eval x • eval A hx a := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  funext i
  change point hx (A.basis.repr (_ • a) i) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.map_mul, point_poly]
  rfl
theorem surj : Function.Surjective (eval A hx) := by
  intro v
  exact ⟨∑ i, algebraMap k L.R (v i) • A.basis i, funext fun j => by
    change point hx (A.basis.repr (∑ i, algebraMap k L.R (v i) • A.basis i) j) = _
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp [Finsupp.single_apply, apply_ite (point hx)]⟩
theorem kernel {a : A} (h : eval A hx a = 0) :
    ∃ b : A, a = (X - C x) • b := by
  choose r hr using fun i => dvd_of_point hx (r := A.basis.repr a i) (congrFun h i)
  exact ⟨∑ i, r i • A.basis i, by
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Finset.smul_sum]
    simp_rw [← mul_smul, ← hr]
    rw [Basis.sum_repr]⟩
variable [CharZero k]
theorem exists_lift (v : Fin A.deg → k) :
    ∃ n : ℕ, ∃ a ∈ A.W n, eval A hx a = v := by
  obtain ⟨a,ha⟩ := surj A hx v
  obtain ⟨m,hm⟩ := exists_d_pow_smul_reg a
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hm
  exact ⟨n,_, (A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn, by
    rw [map_smul, eval_poly_smul, ha, eval_pow, inv_smul_smul₀ (pow_ne_zero _ hx)]⟩
end Eval
variable [CharZero k]
theorem exists_frame_mem (s : ℕ → Set A)
    (hs : ∀ n : ℕ, Submodule.span k (s n) = A.W n) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, F i ∈ s (F.wt i) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n, E '' s n) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨n,a,ha,rfl⟩ := Eval.exists_lift A hx v
    apply Submodule.span_mono (Set.subset_iUnion _ n)
    rw [← Submodule.map_span, hs]
    exact ⟨a,ha,rfl⟩
  obtain ⟨b,w,hb,hmin⟩ := exists_basis_weighted (I := Fin A.deg) _ hall (by simp)
  choose g hg hg' using hb
  have hw (i) : g i ∈ A.W (w i) := by
    rw [← hs]
    exact Submodule.subset_span (hg i)
  obtain ⟨F,hF,hwt⟩ := frame_of_specialization hx g w (by simp) hw (by
    intro n a ha
    refine ⟨b.repr (E a), fun i hi => ?_, Eval.kernel A hx ?_⟩
    · have hk : A.W n ≤ LinearMap.ker (b.coord i ∘ₗ E) := by
        rw [← hs, Submodule.span_le]
        exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
      exact hk ha
    · change E _ = _
      simp [hg'])
  exact ⟨F,by simpa only [hF,hwt]⟩
theorem exists_frame : Nonempty (A.Frame (Fin A.deg)) :=
  (A.exists_frame_mem (fun n => A.W n) (by simp)).nonempty
public def frame : A.Frame (Fin A.deg) := A.exists_frame.some
theorem finite_W (n : ℤ) : Module.Finite k (A.W n) :=
  A.frame.finite_W n
theorem finrank_W_le (n : ℤ) :
    finrank k (A.W n) ≤ (n+1).toNat * A.deg := by
  rw [A.frame.finrank_W n, mul_comm]
  exact (Finset.sum_le_sum (g := fun _ => (n+1).toNat) fun i _ => by omega).trans_eq
    (by simp)
end OAI361461.Curves.Cover
namespace OAI361461
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}
theorem exists_basis_pivot (f : I → Dual K V)
    (h : ∀ x : V, (∀ i, f i x = 0) → x = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → I),
      ∀ x j, b.repr x j = f (p j) x := by
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨d,w,hd,-⟩ := exists_basis_weighted (k := K) (I := Fin (finrank K V))
    (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
  choose p hp using hd
  refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hp]
  rfl
theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  obtain ⟨b,p,hp⟩ := exists_basis_pivot f h
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩ s i
  obtain ⟨y,hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y, ← hy, ← hp]
    simp [Finsupp.single_apply]
  rw [hy,this]
end OAI361461
namespace OAI361461
open scoped TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {f : A →+* B}
theorem IsChange.isBC (h : IsChange σ f) : IsBC σ f := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)
theorem IsBC.isChange (h : IsBC σ f) : IsChange σ f := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) f at h
  have hm (x y : S ⊗[R] A) : h.equiv (x*y) = h.equiv x * h.equiv y := by
    induction x with
    | zero => simp
    | add => simp [add_mul, *]
    | tmul s a =>
      induction y with
      | zero => simp
      | add => simp [mul_add, *]
      | tmul => simp [Algebra.smul_def, mul_mul_mul_comm]
  let e : S ⊗[R] A ≃ₐ[S] B := AlgEquiv.ofLinearEquiv h.equiv
    (show h.equiv (1 ⊗ₜ[R] 1) = 1 by simp) hm
  exact .of_tensorEquiv e h.equiv_apply
end OAI361461
namespace OAI361461.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}
theorem Line.Change.of_factor
    (u : Change σ L M) (v : Change τ L N)
    (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ M N :=
  ⟨by rw [u.d, Polynomial.map_map, h, v.d]⟩
namespace Cover.Change
variable {A : Cover L} {B : Cover M} {D : Cover N}
  (u : Change σ A B)
public def ofFactor (v : Change τ A D) (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ B D :=
  let g := B.changeTo (u.line.of_factor v.line ρ h)
  (ofEquiv (((g.comp u).ofEq h).compare v)).comp g
@[simp] theorem ofFactor_apply (v : Change τ A D) (ρ : K →+* E) (h) (a : A) :
    u.ofFactor v ρ h (u a) = v a :=
  compare_apply ..
public def kBasis {I : Type*} (b : Basis I k A) : Basis I K B := u.isChange.basis b
@[simp] theorem kBasis_apply {I : Type*} (b : Basis I k A) (i : I) :
    u.kBasis b i = u (b i) := u.isChange.basis_apply ..
theorem kBasis_repr {I : Type*} (b : Basis I k A) (a : A) (i : I) :
    (u.kBasis b).repr (u a) i = σ (b.repr a i) := u.isChange.basis_repr ..
theorem ofFactor_repr {I : Type*} (b : Basis I k A)
    (v : Change τ A D) (ρ : K →+* E) (h) (z : B) (i : I) :
    (v.kBasis b).repr (u.ofFactor v ρ h z) i = ρ ((u.kBasis b).repr z i) := by
  have he : (u.ofFactor v ρ h).kBasis (u.kBasis b) = v.kBasis b :=
    DFunLike.ext _ _ (by simp)
  rw [← he, kBasis_repr]
theorem mem_range_iff {I : Type*} (b : Basis I k A) (z : B) :
    z ∈ Set.range u ↔ ∀ i, (u.kBasis b).repr z i ∈ Set.range σ := by
  constructor
  · rintro ⟨a,rfl⟩ i; exact ⟨_,(u.kBasis_repr b a i).symm⟩
  · intro h
    choose c hc using h
    let d := (u.kBasis b).repr z
    refine ⟨∑ i ∈ d.support, c i • b i, ?_⟩
    simp only [map_sum, u.smul, hc, ← u.kBasis_apply]
    exact (u.kBasis b).linearCombination_repr z
variable [CharZero k] (n : ℤ)
theorem span_W_of_closed [IsAlgClosed K] :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let := σ.toAlgebra
  have := charZero_of_injective_ringHom σ.injective
  have := B.finite_W n
  let b := Basis.ofVectorSpace k A
  let c := u.kBasis b
  let g (s : K ≃ₐ[k] K) : K →+* K := s.toAlgHom.toRingHom
  let f := fun i => (c.coord i) ∘ₗ (B.W n).subtype
  have h := span_fixed_coordinates g f (fun x hx =>
    Subtype.ext (c.repr.injective (by ext i; simpa [f] using hx i))) (by
      intro s x
      let v := u.ofFactor u (g s) (DFunLike.ext _ _ s.commutes)
      exact ⟨⟨v x.val, v.W_iff.mpr x.property⟩, fun i => (u.ofFactor_repr ..).symm⟩)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact u.W_iff.mpr hx
  rw [← Submodule.map_subtype_top (B.W n), ← h, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := (u.mem_range_iff b x).mpr
    fun i => (Fields.fixed_iff k _).mp fun s => hx s i
  exact ⟨a, u.W_iff.mp (ha.symm ▸ x.property), ha⟩
omit [CharZero k] in
theorem isBC : IsBC σ u := u.isChange.isBC
theorem span_W :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let v := B.change (algebraMap K (AlgebraicClosure K))
  have := charZero_of_injective_ringHom σ.injective
  ext b
  rw [← v.isBC.apply_mem_span_image_iff, ← Set.image_comp]
  change _ ∈ Submodule.span _ ((v.comp u) '' _) ↔ _
  rw [(v.comp u).span_W_of_closed, v.W_iff]
public def WMap : A.W n →ₛₗ[σ] B.W n :=
  u.isBC.linearMap.restrict fun _ h => u.W_iff.mpr h
@[simp] theorem WMap_apply (a : A.W n) : (u.WMap n a : B) = u a := rfl
theorem isBC_W : IsBC σ (u.WMap n) :=
  ((show IsBC σ u.isBC.linearMap from u.isBC).restrict_iff_spanMap
    (fun _ h => u.W_iff.mpr h)).mpr (u.span_W n)
public def frame {I : Type} (F : A.Frame I) : B.Frame I :=
  haveI := charZero_of_injective_ringHom σ.injective
  .ofBasis (u.basis F.toBasis) F.wt
    (fun i => by rw [u.basis_apply, u.W_iff]; exact F.mem_W _)
    (by
      intro m z hz i
      rw [← u.span_W m] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,ha,rfl⟩ := hx
        rw [u.basis_repr]
        obtain ⟨p,hp,he⟩ := L.mem_Bdd.mp (F.mem_W_iff.mp ha i)
        rw [← he, u.line.hom_poly, M.algebraMap_mem_Bdd, natDegree_map]
        exact fun h => hp fun hz => h (by simp [hz])
      | zero => simp
      | add => simp only [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ ‹_› ‹_›
      | smul c x _ ih =>
        rw [← IsScalarTower.algebraMap_smul M.R c x, map_smul, Finsupp.smul_apply,
          IsScalarTower.algebraMap_smul]
        exact Submodule.smul_mem _ _ ih)
variable {I : Type} (F : A.Frame I)
@[simp] theorem frame_toBasis : (u.frame F).toBasis = u.basis F.toBasis := rfl
@[simp] theorem frame_apply (i : I) : u.frame F i = u (F i) := u.basis_apply ..
@[simp] theorem frame_wt : (u.frame F).wt = F.wt := rfl
theorem frame_repr (a : A) (i : I) :
    (u.frame F).repr (u a) i = u.line.hom (F.repr a i) :=
  u.basis_repr ..
theorem frame_coordPoly {a : A} (ha : a ∈ A.reg) (i : I) :
    (u.frame F).coordPoly i (u a) = (F.coordPoly i a).map σ := by
  apply M.injective
  rw [(u.frame F).algebraMap_coordPoly (u.reg_iff.mpr ha), u.frame_repr, ← u.line.hom_poly,
    F.algebraMap_coordPoly ha]
theorem WBasis_frame (s : F.WIdx n) :
    (u.frame F).WBasis n s = u.WMap n (F.WBasis n s) := by
  apply Subtype.ext
  erw [Frame.WBasis_apply, WMap_apply, Frame.WBasis_apply]
  simp
theorem WBasis_frame_repr (a : A.W n) (s : F.WIdx n) :
    ((u.frame F).WBasis n).repr (u.WMap n a) s = σ ((F.WBasis n).repr a s) := by
  calc
    _ = ((u.frame F).coordPoly s.1 (u (a : A))).coeff s.2 :=
      (u.frame F).WBasis_repr n (u.WMap n a) s
    _ = ((F.coordPoly s.1 a).map σ).coeff s.2 :=
      congrArg (fun q : Polynomial K => q.coeff s.2) (u.frame_coordPoly F a.property.1 s.1)
    _ = _ := by rw [Polynomial.coeff_map, F.WBasis_repr]
include u in
theorem finrank_W :
    finrank K (B.W n) = finrank k (A.W n) := by
  rw [(u.frame A.frame).finrank_W, A.frame.finrank_W, frame_wt]
public def regHom : A.reg →+* B.reg where
  toFun a := ⟨u a,u.reg_iff.mpr a.2⟩
  map_zero' := Subtype.ext (map_zero u)
  map_one' := Subtype.ext (map_one u)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)
@[simp] theorem regHom_apply (a : A.reg) :
    (u.regHom a : B) = u a := rfl
theorem isChange_reg_poly :
    IsChange (mapRingHom σ) u.regHom :=
  IsChange.of_basis A.frame.regBasis (u.frame A.frame).regBasis
    (fun p => Subtype.ext (u.map_poly p))
    (fun _ => Subtype.ext (by simp))
theorem isChange_reg : IsChange σ u.regHom := by
  have h : IsChange σ (mapRingHom σ) :=
    .of_basis (Polynomial.basisMonomials k) (Polynomial.basisMonomials K) (by simp) (by simp)
  exact h.vertical u.isChange_reg_poly
end Cover.Change
namespace Cover
open LaurentSeries
variable {A : Cover L} {a : A}
theorem divide_reg {f : k[X]} (hf : IsUnit (algebraMap k[X] L.R f))
    (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (f.map σ) : ℤ) * e)) :
    ∃ b ∈ A.reg, f • b = a := by
  have hu : IsUnit (algebraMap k[X] A f) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    exact hf.map _
  obtain ⟨b,hb⟩ := hu.dvd (a := a)
  refine ⟨b, reg_of_branch hd (fun y hy => ?_), (Algebra.smul_def ..).trans hb.symm⟩
  obtain ⟨e,he,ho⟩ := h y hy
  refine ⟨e,he,fun p => ?_⟩
  specialize ho p
  rw [hb, IsScalarTower.algebraMap_apply k[X] L.R A, _root_.map_mul,
    p.algebraMap_apply] at ho
  exact cancel_order (hf.map _ |>.ne_zero) ho (by rw [Line.order_subst_some, add_zero])
variable [CharZero k]
theorem divide_d {n : ℤ} (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (L.d.map σ) : ℤ) * e))
    {e : ℕ+} (he : A.Unwinds σ none e)
    (hi : ∀ p : A.Branch σ none e, HasOrder (p.val a) (-n * e)) :
    ∃ b ∈ A.W (n - L.d.natDegree), L.d • b = a := by
  obtain ⟨b,hb,rfl⟩ := divide_reg L.d_unit hd h
  exact ⟨b,(smul_W_iff L.ne hb).mp (he.mem_W_iff.mpr ⟨A.reg.smul_mem hb _, hi⟩),rfl⟩
variable [IsAlgClosed k] {x : k} {e : ℕ+}
theorem divide_at_puncture (hx : L.d.eval x = 0) (he : A.Unwinds (.id k) (some x) e)
    (ha : a ∈ A.reg) (h : ∀ p : A.Branch (.id k) (some x) e, HasOrder (p.val a) e) :
    ∃ b ∈ A.reg, (X-C x) • b = a := by
  have hu : IsUnit (algebraMap k[X] L.R (X-C x)) :=
    isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.d_unit
  refine divide_reg (σ := RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
  classical
  rw [Polynomial.map_id, rootMultiplicity_X_sub_C]
  split
  · subst y
    exact ⟨e,he,by simpa using h⟩
  · obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) (some y)
    exact ⟨d,hd,fun p => by simpa using p.hasOrder_some ha⟩
end Cover
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]
theorem IsSplitting.eval₂_tracePoly {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (F : A.Frame ι) {u : A} (hu : u ∈ A.reg) :
    (A.tracePoly u).eval₂ σ z = ∑ i, (x i).1 u := by
  rw [← h.trace, ← F.eval₂_tracePoly _ hu]
  simp
variable {K : Type} [Field K] {M : Line K} {B : Cover M} {τ : k →+* K}
theorem Change.tracePoly (e : Change τ A B) (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) : B.tracePoly (e u) = (A.tracePoly u).map τ := by
  change M.poly (Algebra.trace M.R B (e u)) = _
  rw [e.trace, ← F.algebraMap_tracePoly hu, e.line.hom_poly, M.poly_algebraMap]
theorem Frame.zero_of_tracePoly (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (h : ∀ i, A.tracePoly (u * F i) = 0) :
    u = 0 := by
  apply (A.traceDual F.toBasis).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply, ← (A.dual F.toBasis).symm.trace,
    ← F.algebraMap_tracePoly (A.reg.mul_mem hu (F.mem_reg i)), h, map_zero]
end Cover
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace DiskEstimates
open Polynomial Filter
open scoped Topology
section
variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]
theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩
end
theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim
public def Averaging (K : Type*) [NormedField K] : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 0 < ‖(n : K)‖ ∧
    ∀ (M : ℝ) (f : ℕ → K), (∀ j, ‖f j‖ ≤ M) →
      ‖∑ j ∈ Finset.range n, f j‖ ≤ M * ‖(n : K)‖
theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)
theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])
theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs
section
variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]
theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)
theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i
end
section
variable {K : Type*} [NormedField K]
theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]
end
end DiskEstimates
namespace Line
open DiskEstimates Polynomial
variable {k : Type} [Field k] (L : Line k) (ι : k →+* ℂ)
theorem inv_norm_eval_d_le {R : ℝ} (hR : 0 < R) (t : ℂ)
    (h : ∀ a ∈ L.poles ι, 1/R ≤ dist t a) :
    ‖L.d.eval₂ ι t‖⁻¹ ≤ ‖ι L.d.leadingCoeff‖⁻¹ * R^L.d.natDegree := by
  have hb := norm_eval_ge (IsAlgClosed.splits (L.d.map ι))
    (show 0 ≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
  rw [eval_map, leadingCoeff_map, natDegree_map] at hb
  have hl : 0 < ‖ι L.d.leadingCoeff‖ :=
    norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le (by positivity) hb
theorem exists_growth_bound (x : L.R) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : Sol ι L.R,
      ‖p L.t‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (p L.t) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨m,f,hf⟩ := IsLocalization.Away.surj L.d x
  let g := f.map ι
  obtain ⟨M,hM⟩ := (g.finite_range_coeff.image norm).bddAbove
  have hc (i) : ‖g.coeff i‖ ≤ M := hM ⟨_,⟨i,rfl⟩,rfl⟩
  have hM0 := (norm_nonneg _).trans (hc 0)
  refine ⟨(g.natDegree+1 : ℝ)*M * (‖ι L.d.leadingCoeff‖⁻¹)^m,
    g.natDegree + L.d.natDegree * m, by positivity, fun R hR p hp h => ?_⟩
  have hx := congrArg p hf
  rw [_root_.map_mul, _root_.map_pow, L.sol_poly, L.sol_poly, ← eval_map (p := f)] at hx
  have hd := (L.eval_isUnit p).ne_zero
  calc
    ‖p x‖ = ‖g.eval (p L.t)‖ * (‖L.d.eval₂ ι (p L.t)‖⁻¹) ^ m := by
      rw [show g = f.map ι from rfl, ← hx, norm_mul, norm_pow, inv_pow,
          mul_inv_cancel_right₀ (pow_ne_zero m (norm_ne_zero_iff.mpr hd))]
    _ ≤ ((g.natDegree+1 : ℝ)*(M*R^g.natDegree)) *
        (‖ι L.d.leadingCoeff‖⁻¹ * R ^ L.d.natDegree) ^ m := by
      have hr0 : 0 < R := by linarith
      exact mul_le_mul
        (norm_eval_le le_rfl zero_lt_one (by simpa) (p L.t) hR (by simpa))
        (pow_le_pow_left₀ (by positivity) (L.inv_norm_eval_d_le ι hr0 _ h) _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring
end Line
open Polynomial
theorem DiskEstimates.norm_le_of_monic_root {K : Type*} [NormedField K]
    {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ M) :
    ‖z‖ ≤ M + 1 := by
  let m : NNReal := ⟨M,hM⟩
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hp.ne_zero).le.trans
    (show p.cauchyBound ≤ m + 1 by
      rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
      exact add_le_add (Finset.sup_le fun _ hi => h _ (Finset.mem_range.mp hi)) le_rfl))
namespace Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
theorem exists_growth_bound (x : A) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨f,hf,hx⟩ := Algebra.IsIntegral.isIntegral (R := L.R) x
  choose c n hc h using L.exists_growth_bound ι
  obtain ⟨C,hC⟩ := (f.finite_range_coeff.image c).bddAbove
  obtain ⟨N,hN⟩ := (f.finite_range_coeff.image n).bddAbove
  have hC0 : 0 ≤ C := (hc _).trans (hC ⟨_,⟨0,rfl⟩,rfl⟩)
  refine ⟨C+1,N, by positivity, fun R hR p hp hd => ?_⟩
  let g := p.toRingHom.comp (algebraMap L.R A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  rw [add_mul,one_mul]
  have hr0 : 0 ≤ R := by linarith
  refine (DiskEstimates.norm_le_of_monic_root (M := C*R^N) (hf.map g)
    hz (by positivity) ?_).trans (add_le_add le_rfl (one_le_pow₀ hR))
  intro i _
  rw [coeff_map]
  exact (h _ R hR (A.res p) hp hd).trans (mul_le_mul (hC ⟨_,⟨i,rfl⟩,rfl⟩)
    (pow_le_pow_right₀ hR (hN ⟨_,⟨i,rfl⟩,rfl⟩)) (by positivity) hC0)
open Filter
theorem exists_growth (x : A) :
    ∃ n : ℕ, ∀ᶠ (R : ℝ) in atTop, ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ R^n := by
  obtain ⟨C,n,hC,h⟩ := A.exists_growth_bound ι x
  refine ⟨n+1, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with R hr hR p hp hd
  rw [pow_succ']
  exact (h R hR p hp hd).trans (mul_le_mul_of_nonneg_right hr (pow_nonneg (hC.trans hr) n))
end Cover
end OAI361461.Curves
end
end
end
section
namespace OAI361461.Curves.Cover
open DiskEstimates
open Polynomial hiding taylor
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
namespace Growth
variable {x : A}
theorem degree {n : ℕ} (hx : x ∈ A.W n) (m : ℕ) :
    (A.tracePoly (x^m)).natDegree ≤ n*m := by
  by_cases h : A.tracePoly (x^m) = 0
  · simp [h]
  have hp (i : ℕ) : x^i ∈ A.W (n*i) := by
    induction i with
    | zero => simpa using A.one_mem_W
    | succ i ih => simpa [pow_succ, mul_add] using mul_mem_W ih hx
  obtain ⟨F⟩ := A.exists_frame
  exact_mod_cast F.tracePoly_degree (hp m) h
variable {Ω : Type} [NontriviallyNormedField Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {r : ℝ}
theorem eval (hx : x ∈ A.reg) (m : ℕ) {z : Ω} (hz : L.d.eval₂ ι z ≠ 0) :
    (A.tracePoly (x^m)).eval₂ ι z = ∑ p : A.Fiber ι z, (p.val x)^m := by
  obtain ⟨F⟩ := A.exists_frame
  simpa using (A.isSplitting hz).eval₂_tracePoly F (A.reg.pow_mem hx m)
theorem growth_of_coeff {n : ℕ} (hx : x ∈ A.W n) (hr : 0 < r)
    {M C : ℝ} (hM : 0 ≤ M)
    (h : ∀ m i, ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s)
    (p : A.Pt ι) (hp : ‖A.z p - c‖ ≤ r * s) :
    ‖p x‖ ≤ M * s^n := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  refine norm_le_of_power_sum_polynomials
    (x := fun q : A.Fiber ι (A.z p) => q.val x) _ ?_ ?_ hr hM h hs hp ⟨p,rfl⟩
  · intro m
    rw [natDegree_taylor, natDegree_map]
    exact degree hx m
  · intro m
    rw [taylor_eval, sub_add_cancel, eval_map, eval hx.1 m (A.eval_isUnit p).ne_zero]
public def SumLoss (A : Cover L) (ι : k →+* Ω) (C : ℝ) : Prop :=
  ∀ {z : Ω}, L.d.eval₂ ι z ≠ 0 → ∀ {M : ℝ}, 0 ≤ M →
    ∀ f : A.Fiber ι z → Ω, (∀ p, ‖f p‖ ≤ M) → ‖∑ p, f p‖ ≤ C*M
variable {C : ℝ} (av : Averaging Ω) (hs : SumLoss A ι C)
include av hs
theorem coeff_est (hx : x ∈ A.reg) (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M)
    (h : A.spectralAt ι c r x ≤ M) (m i : ℕ) :
    ‖(Polynomial.taylor c ((A.tracePoly (x^m)).map ι)).coeff i‖ * r^i ≤ C * M^m := by
  refine norm_coeff_mul_pow_le av _ hr (fun t ht => ?_) i
  rw [taylor_eval]
  have hS := finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := ι) L.ne)
  have ht' : t + c ∈ Metric.ball c r := by simpa [dist_eq_norm] using ht
  refine norm_eval_le_of_exclusions Metric.isOpen_ball _ hS ?_ ht'
  intro z hz hd
  have hd : L.d.eval₂ ι z ≠ 0 := by
    rw [← eval_map]
    exact hd
  rw [eval_map, eval hx m hd]
  refine hs hd (pow_nonneg hM m) _ fun p => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_spectralAt hx p.val (by rw [p.property, ← dist_eq_norm]; exact le_of_lt hz)).trans h) m
theorem bounds : A.SpectralBounds ι C where
  growthAt hx _ _ hr p :=
    growth_of_coeff hx hr (spectralAt_nonneg ..)
      (coeff_est av hs hx.1 hr (spectralAt_nonneg ..) le_rfl)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
  testAt hx _ _ hr _ hM := by
    refine ⟨coeff_est av hs hx hr hM, fun h => spectralAt_le hM ?_⟩
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    intro p hp
    simpa using growth_of_coeff hn hr hM h (s := 1) le_rfl p (by simpa)
  posAt {x} hx hne c _ hr := by
    contrapose! hne
    apply A.pt_ext ι
    intro p
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
    have h := growth_of_coeff hn hr le_rfl (coeff_est av hs hx hr le_rfl hne)
      (le_max_left ..) p ((div_le_iff₀' hr).mp (le_max_right ..))
    simpa using h
end Growth
theorem spectralBounds_complex (A : Cover L) (ι : k →+* ℂ) :
    A.SpectralBounds ι A.deg := by
  refine Growth.bounds complex_averaging ?_
  intro z hz M _ f h
  simpa [A.card_fiber hz] using norm_sum_le_of_le Finset.univ (fun p _ => h p)
variable {Ω : Type} [NontriviallyNormedField Ω]
theorem spectralBounds_ultra [IsAlgClosed Ω] [IsUltrametricDist Ω]
    (A : Cover L) (ι : k →+* Ω) :
    A.SpectralBounds ι 1 := by
  refine Growth.bounds (ultra_averaging _) ?_
  intro z _ M hm f h
  rw [one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm (fun p _ => h p)
section Leading
open LaurentSeries
variable {K : Type} [Field K] {ρ : k →+* K} {σ : K →+* Ω}
omit [CharZero k] in
theorem growth_subst (z : Option K) (e : ℕ+) (f : k[X]) {b : ℝ}
    (h : ∀ i, ‖(Polynomial.taylor (σ (z.getD 0)) (f.map (σ.comp ρ))).coeff i‖ ≤ b)
    (j : ℤ) :
    ‖σ ((L.subst ρ z e (algebraMap k[X] L.R f)).coeff j)‖ ≤ b := by
  have hb := (norm_nonneg _).trans (h 0)
  cases z with
  | none =>
    by_cases hj : ∃ n : ℕ, j = -(n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_none]
      simpa using h n
    · rw [L.coeff_subst_none_ne _ _ _ (not_exists.mp hj)]
      simpa
  | some z =>
    by_cases hj : ∃ n : ℕ, j = (n : ℤ) * e
    · obtain ⟨n,rfl⟩ := hj
      rw [L.coeff_subst_some, ← coeff_map, map_taylor, Polynomial.map_map]
      exact h n
    · rw [L.coeff_subst_some_ne _ _ _ _ (not_exists.mp hj)]
      simpa
theorem coeff_pow0 {x : K⸨X⸩} {j : ℤ} (h : HasOrder x j) (m : ℕ) :
    (x^m).coeff (m*j) = x.coeff j ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      (h.pow m).coeff_mul_add h, ih, pow_succ]
theorem Unwinds.initial_bound {z : Option K} {e : ℕ+} (h : A.Unwinds ρ z e)
    {loss : ℝ} (hs : A.SpectralBounds (σ.comp ρ) loss)
    {x : A} (hx : x ∈ A.reg) {j : ℤ}
    (hj : ∀ p : A.Branch ρ z e, HasOrder (p.val x) j)
    (p : A.Branch ρ z e) :
    ‖σ ((p.val x).coeff j)‖ ≤ A.spectralAt (σ.comp ρ) (σ (z.getD 0)) 1 x := by
  have : CharZero Ω := charZero_of_injective_ringHom (σ.comp ρ).injective
  refine le_of_norm_power_sums
    (x := fun q : A.Branch ρ z e => σ ((q.val x).coeff j)) (b := loss)
    (spectralAt_nonneg ..) ?_ p
  intro m
  obtain ⟨F⟩ := A.exists_frame
  have hb := (hs.testAt hx (c := σ (z.getD 0)) zero_lt_one (spectralAt_nonneg ..)).mp le_rfl m
  simp only [one_pow, mul_one] at hb
  have hb := growth_subst (L := L) z e _ hb (m*j)
  rw [F.algebraMap_tracePoly (A.reg.pow_mem hx m), Line.subst,
      h.isSplitting.trace, HahnSeries.coeff_sum, map_sum] at hb
  simpa only [_root_.map_pow, coeff_pow0 (hj _)] using hb
end Leading
section
variable {E : Type} [NormedField E]
public structure ReadsDisk (ι : k →+* Ω) (c : Ω) (r : ℝ)
    (τ : k →+* E) (z : E) : Prop where
  pos : 0 < r
  eval (f : k[X]) {M : ℝ} :
    ‖f.eval₂ τ z‖ ≤ M ↔
      ∀ i, ‖(Polynomial.taylor c (f.map ι)).coeff i‖ * r^i ≤ M
namespace ReadsDisk
variable {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
omit [CharZero k] in
theorem standard [IsUltrametricDist Ω] {z : Ω} (hz : IsGauss ι z) :
    ReadsDisk ι 0 1 ι z where
  pos := zero_lt_one
  eval f := by simp [hz.norm_eval_le_iff]
omit [CharZero k] in
theorem scaled [IsUltrametricDist E] {σ : Ω →+* E}
    (hσ : ∀ a, ‖σ a‖ = ‖a‖) (hz : IsGauss σ z)
    (c : Ω) {s : Ω} (hs : 0 < ‖s‖) :
    ReadsDisk ι c ‖s‖ (σ.comp ι) (σ c + σ s * z) where
  pos := hs
  eval f := by
    have he : ((Polynomial.taylor c (f.map ι)).comp (C s * X)).eval₂ σ z =
        f.eval₂ (σ.comp ι) (σ c + σ s * z) := by
      rw [taylor_apply, eval₂_comp, eval₂_comp, eval₂_map]
      simp [add_comm]
    intro M
    rw [← he, hz.norm_eval_le_iff]
    simp only [comp_C_mul_X_coeff, hσ, norm_mul, norm_pow]
omit [CharZero k] in
theorem ne (h : ReadsDisk ι c r τ z) {f : k[X]} (hf : f ≠ 0) :
    f.eval₂ τ z ≠ 0 := by
  intro he
  have hc := (h.eval f).mp (show ‖_‖ ≤ 0 by simp [he])
  have : Polynomial.taylor c (f.map ι) = 0 := by
    ext i
    specialize hc i
    rw [← zero_mul (r^i), mul_le_mul_iff_left₀ (pow_pos h.pos i)] at hc
    simpa using hc
  exact hf (by simpa [taylor_eq_zero] using this)
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
theorem spectral_split [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {I : Type} [Fintype I] {p : I → A.Fiber τ z} (hp : A.IsSplitting p)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ i, ‖(p i).val x‖ ≤ M := by
  obtain ⟨F⟩ := A.exists_frame
  rw [(A.spectralBounds_ultra ι).testAt hx h.pos hM]
  simp_rw [← h.eval, hp.eval₂_tracePoly F (A.reg.pow_mem hx _), _root_.map_pow]
  have : CharZero E := charZero_of_injective_ringHom τ.injective
  constructor
  · exact fun ht => le_of_norm_power_sums hM ht
  · intro hm m
    rw [one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM m) ?_
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm i) m
theorem spectral [IsAlgClosed E] [IsUltrametricDist E] (h : ReadsDisk ι c r τ z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c r x ≤ M ↔ ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M :=
  h.spectral_split (A.isSplitting (h.ne L.ne)) hx hM
omit [CharZero k] in
theorem norm_const (h : ReadsDisk ι c r τ z)
    (f : k[X]) {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → f.eval₂ ι w ≠ 0)
    {w : Ω} (hw : ‖w - c‖ ≤ r) :
    ‖f.eval₂ ι w‖ = ‖f.eval₂ τ z‖ := by
  simp_rw [← eval_map] at hd
  have hs := IsAlgClosed.splits (f.map ι)
  rw [← eval_map, norm_eval_eq hs hd (hw.trans_lt hr)]
  apply le_antisymm
  · simpa [taylor_coeff_zero] using (h.eval f).mp le_rfl 0
  · refine (h.eval f).mpr (norm_coeff_mul_pow_le (ultra_averaging _) _ h.pos ?_)
    intro t ht
    rw [taylor_eval, norm_eval_eq hs hd (by simpa using ht.trans hr)]
end ReadsDisk
omit [CharZero k] in
theorem norm_pow_poly_smul {τ : k →+* E} (p : A.Pt τ)
    (f : k[X]) (n : ℕ) (x : A) :
    ‖p (f^n • x)‖ = ‖f.eval₂ τ (A.z p)‖^n * ‖p x‖ := by
  rw [Algebra.smul_def, _root_.map_mul, _root_.map_pow, _root_.map_pow, norm_mul, norm_pow,
    IsScalarTower.algebraMap_apply k[X] L.R A]
  congr 3
  exact L.sol_poly (A.res p) f
variable [IsAlgClosed Ω] [IsUltrametricDist Ω]
theorem ReadsDisk.bound_iff [IsAlgClosed E] [IsUltrametricDist E]
    {ι : k →+* Ω} {c : Ω} {r : ℝ} {τ : k →+* E} {z : E}
    (h : ReadsDisk ι c r τ z)
    {R : ℝ} (hr : r < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
    (x : A) {M : ℝ} (hM : 0 ≤ M) :
    (∀ p : A.Pt ι, ‖A.z p - c‖ ≤ r → ‖p x‖ ≤ M) ↔
      ∀ p : A.Fiber τ z, ‖p.val x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hn0 : 0 < ‖L.d.eval₂ τ z‖^n :=
    pow_pos (norm_pos_iff.mpr (h.ne L.ne)) n
  trans A.spectralAt ι c r (L.d^n • x) ≤ ‖L.d.eval₂ τ z‖^n * M
  · constructor
    · intro hm
      refine spectralAt_le (mul_nonneg hn0.le hM) (fun p hp => ?_)
      rw [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0]
      exact hm p hp
    · intro hm p hp
      have hb := (le_spectralAt hn p hp).trans hm
      rwa [norm_pow_poly_smul, h.norm_const L.d hr hd hp, mul_le_mul_iff_right₀ hn0] at hb
  · rw [h.spectral hn (mul_nonneg hn0.le hM)]
    refine forall_congr' fun p => ?_
    rw [norm_pow_poly_smul, p.property, mul_le_mul_iff_right₀ hn0]
theorem gauss_iff {ι : k →+* Ω} {z : Ω} (hz : IsGauss ι z)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral ι x ≤ M ↔ ∀ p : A.Fiber ι z, ‖p.val x‖ ≤ M :=
  (ReadsDisk.standard hz).spectral hx hM
end
end OAI361461.Curves.Cover
end
namespace OMAFold.Nb06da92e88e0
open OAI361461.Curves
def H1 : Prop := Cover.WindowKit
def H2 : Prop := Cover.WindowKit → RCost.DetCost ∧ Cover.HasTransferQual
theorem main : H1 → H2 → (Cover.WindowKit ∧ RCost.DetCost ∧ Cover.HasTransferQual) :=
  fun h1 h2 => ⟨h1, h2 h1⟩
end OMAFold.Nb06da92e88e0
end
section
section
section
noncomputable section
namespace OAI361461
open Filter
open scoped Topology
theorem hasSum_translate_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {x y : K} {a b : ℕ → K} (hy : ‖y‖ ≤ ‖x‖)
    (hb : ∀ i, HasSum (fun j => j.choose i * x ^ (j - i) * a j) (b i)) (r : K) :
    HasSum (fun i => b i * y^i) r ↔ HasSum (fun j => a j * (x+y)^j) r := by
  let f : ℕ × ℕ → K := fun (i, j) => j.choose i * x ^ (j - i) * a j * y^i
  have hf : Summable f := by
    have hm : Tendsto (fun t : ℕ × ℕ => max t.1 t.2) cofinite atTop := by
      apply tendsto_atTop.mpr
      intro n
      apply Filter.eventually_cofinite.mpr
      exact ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset fun t h =>
        max_lt_iff.mp (lt_of_not_ge h)
    have ht : Tendsto (fun j => ‖x ^ j * a j‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      simpa using (hb 0).summable.tendsto_atTop_zero
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    refine squeeze_zero_norm' (Filter.Eventually.of_forall ?_) (ht.comp hm)
    rintro ⟨i,j⟩
    rcases le_or_gt i j with hij | hij
    · simp only [f, Function.comp_apply, max_eq_right hij, norm_mul, norm_pow]
      calc
        _ ≤ 1 * ‖x‖^(j-i) * ‖a j‖ * ‖x‖^i := by
          gcongr
          exact IsUltrametricDist.norm_natCast_le_one K _
        _ = _ := by
          rw [one_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hij]
    · simp [f, Nat.choose_eq_zero_of_lt hij]
      positivity
  have h₁ : HasSum (fun i => b i * y^i) (∑' t, f t) :=
    hf.hasSum.prod_fiberwise fun i => (hb i).mul_right _
  have h₂ : HasSum (fun j => a j * (x+y)^j) (∑' t, f t) := by
    apply ((Equiv.prodComm _ _).hasSum_iff.mpr hf.hasSum).prod_fiberwise
    intro j
    have e : a j * (x+y)^j = ∑ i ∈ Finset.range (j+1), f (i,j) := by
      rw [add_comm, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [f]
      ring
    rw [e]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hij : j < i := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hi))
    show f (i,j) = 0
    simp [f, Nat.choose_eq_zero_of_lt hij]
  exact ⟨fun h => h.unique h₁ ▸ h₂, fun h => h.unique h₂ ▸ h₁⟩
namespace Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
theorem hasse_hasse [CharZero k] (i j : ℕ) (a : A) :
    A.hasse i (A.hasse j a) = (i+j).choose j * A.hasse (i+j) a := by
  have e := Function.iterate_add_apply (A.δ : A → A) i j a
  rw [iterate_δ, iterate_δ, iterate_δ, ← nsmul_eq_mul j.factorial, map_nsmul, nsmul_eq_mul] at e
  apply smul_right_injective A (show (i.factorial : k) * j.factorial ≠ 0 by simp [Nat.factorial_ne_zero])
  beta_reduce
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, map_natCast]
  rw [← Nat.add_choose_mul_factorial_mul_factorial] at e
  push_cast at e
  linear_combination -e
open PowerSeries
variable {Ω : Type} [NormedField Ω] {ι : k →+* Ω} {x y z : Ω}
def DiskMatch (p : A.Fiber ι x) (q : A.Fiber ι y) : Prop :=
  ∀ a : A, HasSum (fun i => coeff i (A.taylor p.val a) * (y-x)^i) (q.val a)
variable {A} {p : A.Fiber ι x} {q : A.Fiber ι y} {r : A.Fiber ι z}
namespace DiskMatch
theorem unique {q' : A.Fiber ι y} (h : A.DiskMatch p q) (h' : A.DiskMatch p q') : q = q' :=
  Subtype.ext (Sol.ext fun a => (h a).unique (h' a))
theorem refl (p : A.Fiber ι x) : A.DiskMatch p p := by
  intro a
  simpa [coeff_taylor] using hasSum_single
    (f := fun i => coeff i (A.taylor p.val a) * (x-x)^i) 0 (fun i hi => by simp [hi])
theorem pull (h : A.DiskMatch p q) {B : Cover L} (f : B →ₐ[L.R] A) :
    B.DiskMatch (pullFiber f p) (pullFiber f q) := by
  intro a
  simpa only [coeff_taylor, hasse_hom, pullFiber_apply] using h (f a)
theorem coeff_shift [CharZero k] (h : A.DiskMatch p q) (a : A) (i : ℕ) :
    HasSum (fun j => j.choose i * (y-x)^(j-i) * coeff j (A.taylor p.val a))
      (coeff i (A.taylor q.val a)) := by
  simp only [coeff_taylor]
  let f := fun j : ℕ => j.choose i * (y-x)^(j-i) * p.val (A.hasse j a)
  have hf : HasSum (fun n => f (n+i)) (q.val (A.hasse i a)) := by
    simpa only [f, Nat.add_sub_cancel, coeff_taylor, hasse_hasse,
      map_mul, map_natCast, mul_right_comm] using h (A.hasse i a)
  have hz : ∑ j ∈ Finset.range i, f j = 0 := Finset.sum_eq_zero fun j hj => by
    simp [f, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)]
  simpa only [hz, add_zero] using (hasSum_nat_add_iff i).mp hf
variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]
private theorem iff_of_le (h : A.DiskMatch p q) (hle : ‖z-y‖ ≤ ‖y-x‖) :
    A.DiskMatch q r ↔ A.DiskMatch p r := by
  unfold DiskMatch
  apply forall_congr'
  intro a
  simpa only [show y-x+(z-y)=z-x by abel] using
    hasSum_translate_iff hle (h.coeff_shift a) (r.val a)
theorem symm (h : A.DiskMatch p q) : A.DiskMatch q p :=
  (h.iff_of_le (norm_sub_rev x y).le).mpr (refl p)
theorem trans (h : A.DiskMatch p q) (h' : A.DiskMatch q r) : A.DiskMatch p r := by
  rcases le_total ‖z-y‖ ‖y-x‖ with hle | hle
  · exact (h.iff_of_le hle).mp h'
  · have : ‖x-y‖ ≤ ‖y-z‖ := by rw [norm_sub_rev x y, norm_sub_rev y z]; exact hle
    exact ((h'.symm.iff_of_le this).mp h.symm).symm
end DiskMatch
variable {K : Type} [Field K] {ρ : k →+* K}
def IsDiskEquiv (A : Cover L) (σ : K →+* Ω) {x y : K}
    (e : A.Fiber ρ x ≃ A.Fiber ρ y) : Prop :=
  ∀ p, A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ (e p))
def DiskConnected (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x y : K) : Prop :=
  ∃ e : A.Fiber ρ x ≃ A.Fiber ρ y, A.IsDiskEquiv σ e
section
variable {σ : K →+* Ω} {x y z : K}
variable {e e' : A.Fiber ρ x ≃ A.Fiber ρ y}
namespace IsDiskEquiv
theorem iff (he : A.IsDiskEquiv σ e) {p : A.Fiber ρ x} {q : A.Fiber ρ y} :
    A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ q) ↔ e p = q :=
  ⟨fun h => A.injective_pushFiber σ ((he p).unique h), by rintro rfl; exact he p⟩
theorem unique (he : A.IsDiskEquiv σ e) (he' : A.IsDiskEquiv σ e') : e = e' :=
  Equiv.ext fun p => he.iff.mp (he' p)
theorem pull {B : Cover L} {eB : B.Fiber ρ x ≃ B.Fiber ρ y}
    (he : A.IsDiskEquiv σ e) (heB : B.IsDiskEquiv σ eB)
    (f : B →ₐ[L.R] A) (p : A.Fiber ρ x) :
    eB (pullFiber f p) = pullFiber f (e p) :=
  heB.iff.mp ((he p).pull f)
theorem refl (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x : K) :
    A.IsDiskEquiv σ (Equiv.refl (A.Fiber ρ x)) :=
  fun _ => DiskMatch.refl _
variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]
theorem symm (he : A.IsDiskEquiv σ e) : A.IsDiskEquiv σ e.symm := by
  intro q
  simpa using (he (e.symm q)).symm
theorem trans (he : A.IsDiskEquiv σ e) {e₂ : A.Fiber ρ y ≃ A.Fiber ρ z}
    (he₂ : A.IsDiskEquiv σ e₂) : A.IsDiskEquiv σ (e.trans e₂) :=
  fun p => (he p).trans (he₂ (e p))
end IsDiskEquiv
namespace DiskConnected
def equiv (h : A.DiskConnected ρ σ x y) : A.Fiber ρ x ≃ A.Fiber ρ y :=
  h.choose
theorem isDiskEquiv (h : A.DiskConnected ρ σ x y) : A.IsDiskEquiv σ h.equiv :=
  h.choose_spec
theorem refl (A : Cover L) (ρ : k →+* K) (σ : K →+* Ω) (x : K) :
    A.DiskConnected ρ σ x x :=
  ⟨_, IsDiskEquiv.refl A ρ σ x⟩
theorem equiv_self (h : A.DiskConnected ρ σ x x) : h.equiv = .refl _ :=
  h.isDiskEquiv.unique (.refl A ρ σ x)
variable [CharZero k] [IsUltrametricDist Ω] [CompleteSpace Ω]
theorem symm (h : A.DiskConnected ρ σ x y) : A.DiskConnected ρ σ y x :=
  ⟨_, h.isDiskEquiv.symm⟩
theorem trans (h : A.DiskConnected ρ σ x y) (h' : A.DiskConnected ρ σ y z) :
    A.DiskConnected ρ σ x z :=
  ⟨_, h.isDiskEquiv.trans h'.isDiskEquiv⟩
theorem equiv_symm (h : A.DiskConnected ρ σ x y) :
    h.equiv.symm = h.symm.equiv :=
  h.isDiskEquiv.symm.unique h.symm.isDiskEquiv
theorem equiv_trans (h : A.DiskConnected ρ σ x y) (h' : A.DiskConnected ρ σ y z) :
    h.equiv.trans h'.equiv = (h.trans h').equiv :=
  (h.isDiskEquiv.trans h'.isDiskEquiv).unique (h.trans h').isDiskEquiv
end DiskConnected
end
theorem DiskMatch.naturality {k' : Type} [Field k'] {L' : Line k'} {B : Cover L'} {ι' : k' →+* Ω}
    {p' : B.Fiber ι' x} {q' : B.Fiber ι' y} (h : B.DiskMatch p' q')
    (τ : k →+* k') (f : A →+* B)
    (hc : ∀ c, f (algebraMap k A c) = algebraMap k' B (τ c)) (ht : f A.t = B.t)
    (hp : ∀ a, p'.val (f a) = p.val a) (hq : ∀ a, q'.val (f a) = q.val a) :
    A.DiskMatch p q := by
  intro a
  simpa only [coeff_taylor, hasse_naturality A B τ f hc ht, hp, hq] using h (f a)
theorem DiskMatch.change {k' : Type} [Field k'] {L' : Line k'} {B : Cover L'} {ι' : k' →+* Ω}
    {p' : B.Fiber ι' x} {q' : B.Fiber ι' y} (h : B.DiskMatch p' q')
    {τ : k →+* k'} (f : Change τ A B) :
    A.DiskMatch (f.fiber ι' x p') (f.fiber ι' y q') :=
  h.naturality τ _ f.map_base f.map_t (fun _ => rfl) (fun _ => rfl)
class DiskKit : Prop where
  connected {k : Type} [Field k] [CharZero k] {L : Line k}
      {K : Type} [Field K] [IsAlgClosed K]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
      [IsAlgClosed Ω] [CharZero Ω]
      {A : Cover L} {ρ : k →+* K} {T : Cover (L.map ρ)} {σ : K →+* Ω}
      (hs : (A.map ρ).SplitBy T) (hT : T.Regular) (hg : ‖(T.deg : Ω)‖ = 1)
      {x y : K} {R : ℝ} (h : ‖σ y - σ x‖ < R)
      (hd : ∀ z, ‖z - σ x‖ < R → L.d.eval₂ (σ.comp ρ) z ≠ 0) :
    A.DiskConnected ρ σ x y
end Curves.Cover
end OAI361461
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves.Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
variable {K : Type} [Field K] (ι : k →+* K) (x : K) (E : Type) [Field E] [Algebra K E]
abbrev FiberOver :=
  A.Fiber ((algebraMap K E).comp ι) (algebraMap K E x)
def fiberField : IntermediateField K E :=
  IntermediateField.adjoin K {c | ∃ (p : A.FiberOver ι x E) (a : A), p.val a = c}
theorem fiberField_le_iff (M : IntermediateField K E) :
    A.fiberField ι x E ≤ M ↔ ∀ (p : A.FiberOver ι x E) (a : A), p.val a ∈ M := by
  rw [fiberField, IntermediateField.adjoin_le_iff]
  exact ⟨fun h p a => h ⟨p, a, rfl⟩, by rintro h _ ⟨p, a, rfl⟩; exact h p a⟩
variable {A ι x E}
theorem mem_fiberField (p : A.FiberOver ι x E) (a : A) :
    p.val a ∈ A.fiberField ι x E :=
  (A.fiberField_le_iff ι x E _).mp le_rfl p a
variable {E' : Type} [Field E'] [Algebra K E']
def pushFiberOver (σ : E →ₐ[K] E') (p : A.FiberOver ι x E) : A.FiberOver ι x E' :=
  ⟨⟨σ.toRingHom.comp p.val.toRingHom, fun r => by simp⟩,
    (congrArg σ p.property).trans (σ.commutes _)⟩
@[simp]
theorem pushFiberOver_apply (σ : E →ₐ[K] E') (p : A.FiberOver ι x E) (a : A) :
    (pushFiberOver σ p).val a = σ (p.val a) :=
  rfl
variable (A ι x)
theorem bijective_pushFiberOver [IsAlgClosed E] (σ : E →ₐ[K] E') :
    Function.Bijective (pushFiberOver σ : A.FiberOver ι x E → _) := by
  have h : σ.toRingHom.comp ((algebraMap K E).comp ι) = (algebraMap K E').comp ι :=
    DFunLike.ext _ _ fun _ => σ.commutes _
  let e := A.mapFiberOf σ.toRingHom h (σ.commutes x)
  have he : ∀ p, pushFiberOver σ p = e p := fun _ =>
    Subtype.ext (Sol.ext fun _ => (A.mapFiberOf_apply ..).symm)
  rw [funext he]
  exact e.bijective
theorem map_fiberField_le (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ ≤ A.fiberField ι x E' := by
  rw [IntermediateField.map_le_iff_le_comap, fiberField_le_iff]
  exact fun p a => mem_fiberField (pushFiberOver σ p) a
theorem map_fiberField [IsAlgClosed E] (σ : E →ₐ[K] E') :
    (A.fiberField ι x E).map σ = A.fiberField ι x E' := by
  refine (A.map_fiberField_le ι x σ).antisymm ?_
  rw [fiberField_le_iff]
  intro p a
  obtain ⟨p, rfl⟩ := (A.bijective_pushFiberOver ι x σ).2 p
  exact ⟨_, mem_fiberField p a, rfl⟩
variable (E)
instance normal_fiberField [IsAlgClosed E] : Normal K (A.fiberField ι x E) := by
  let σ : AlgebraicClosure K →ₐ[K] E := IsAlgClosed.lift
  have h : Normal K (A.fiberField ι x (AlgebraicClosure K)) :=
    IntermediateField.normal_iff_forall_map_le.mpr fun _ => A.map_fiberField_le ι x _
  rw [← A.map_fiberField ι x σ]
  exact Normal.of_algEquiv ((A.fiberField ι x (AlgebraicClosure K)).equivMap σ)
instance isGalois_fiberField [IsAlgClosed E] [CharZero K] :
    IsGalois K (A.fiberField ι x E) := by
  exact .mk
section Action
variable {A ι x E}
def lowerFiberOver (p : A.FiberOver ι x E) :
    A.FiberOver ι x (A.fiberField ι x E) :=
  ⟨⟨p.val.toRingHom.codRestrict (A.fiberField ι x E) (mem_fiberField p),
      fun a => Subtype.ext (p.val.commutes a)⟩,
    Subtype.ext p.property⟩
@[simp]
theorem lowerFiberOver_apply (p : A.FiberOver ι x E) (a : A) :
    ((lowerFiberOver p).val a : E) = p.val a :=
  rfl
@[simp]
theorem push_lowerFiberOver (p : A.FiberOver ι x E) :
    pushFiberOver ((A.fiberField ι x E)).val (lowerFiberOver p) = p :=
  rfl
variable (A ι x E)
abbrev fiberAction : MulAction ((A.fiberField ι x E) ≃ₐ[K] (A.fiberField ι x E)) (A.FiberOver ι x E) where
  smul σ p := pushFiberOver (((A.fiberField ι x E)).val.comp σ.toAlgHom) (lowerFiberOver p)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def fiberPerm : ((A.fiberField ι x E) ≃ₐ[K] (A.fiberField ι x E)) →* Equiv.Perm (A.FiberOver ι x E) :=
  letI := fiberAction A ι x E
  MulAction.toPermHom _ _
variable {A ι x E}
theorem fiberPerm_apply (σ : (A.fiberField ι x E) ≃ₐ[K] (A.fiberField ι x E)) (p : A.FiberOver ι x E) (a : A) :
    (A.fiberPerm ι x E σ p).val a = (σ ((lowerFiberOver p).val a) : E) :=
  rfl
variable (A ι x E)
theorem fiberPerm_injective : Function.Injective (A.fiberPerm ι x E) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.adjoin_algHom_ext
  rintro _ ⟨p, a, rfl⟩
  exact Subtype.ext <| congrArg (fun π : Equiv.Perm (A.FiberOver ι x E) => (π p).val a) h
instance finiteDimensional_fiberField [IsAlgClosed E] [CharZero K] :
    FiniteDimensional K (A.fiberField ι x E) := by
  have : Finite ((A.fiberField ι x E) ≃ₐ[K] (A.fiberField ι x E)) := Finite.of_injective _ (A.fiberPerm_injective ι x E)
  exact IsGalois.finiteDimensional_of_finite ..
end Action
theorem finrank_fiberField_dvd_factorial [IsAlgClosed E] [CharZero K] :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg.factorial := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  refine (Subgroup.card_dvd_of_injective _ (A.fiberPerm_injective ι x E)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  exact Nat.factorial_dvd_factorial (A.card_fiber_le ..)
theorem card_fiberOver [IsAlgClosed E] (hx : L.d.eval₂ ι x ≠ 0) :
    Fintype.card (A.FiberOver ι x E) = A.deg :=
  A.card_fiber (by rw [← Polynomial.hom_eval₂]; simpa using hx)
private theorem dvd_of_free (G X : Type*) [Group G] [MulAction G X]
    (h : ∀ x : X, ∀ g g' : G, g • x = g' • x → g = g') :
    Nat.card G ∣ Nat.card X := by
  let s := MulAction.orbitRel G X
  let f : G × Quotient s → X := fun (g, q) => g • q.out
  have hf (g : G) (q : Quotient s) : Quotient.mk s (f (g, q)) = q :=
    Eq.trans (Quotient.sound (show s (f (g, q)) q.out from ⟨g, rfl⟩)) (Quotient.out_eq q)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨g, q⟩ ⟨g', q'⟩ e
      have hq : q = q' := (hf g q).symm.trans ((congrArg (Quotient.mk s) e).trans (hf _ _))
      subst q'
      exact Prod.ext (h _ _ _ e) rfl
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm
      exact ⟨(g, Quotient.mk s x), hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod]
  exact dvd_mul_right _ _
variable {A} {T : Cover L}
theorem fiberPerm_pull
    (f : A →ₐ[L.R] A)
    (σ : A.fiberField ι x E ≃ₐ[K] A.fiberField ι x E) (p : A.FiberOver ι x E) :
    A.fiberPerm ι x E σ (pullFiber f p) =
      pullFiber f (A.fiberPerm ι x E σ p) :=
  rfl
variable [IsAlgClosed E]
theorem Regular.finrank_fiberField_dvd [CharZero K]
    (h : A.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ A.deg := by
  rw [← IsGalois.card_aut_eq_finrank, ← A.card_fiberOver ι x E hx, ← Nat.card_eq_fintype_card]
  let := A.fiberAction ι x E
  refine dvd_of_free _ _ ?_
  intro p σ τ he
  change A.fiberPerm ι x E σ p = A.fiberPerm ι x E τ p at he
  apply A.fiberPerm_injective
  apply Equiv.ext
  intro q
  obtain ⟨f, hf⟩ := h.1
  obtain ⟨i, rfl⟩ := (hf p).2 q
  rw [fiberPerm_pull, fiberPerm_pull, he]
variable {ι x E}
theorem SplitBy.fiberField_le_adjoin
    (hs : A.SplitBy T) (p : T.FiberOver ι x E) :
    A.fiberField ι x E ≤ IntermediateField.adjoin K (Set.range p.val) := by
  rw [fiberField_le_iff]
  intro q a
  obtain ⟨f, hf⟩ := hs
  obtain ⟨i, rfl⟩ := (hf p).2 q
  exact IntermediateField.subset_adjoin K _ ⟨f i a, rfl⟩
theorem Regular.fiberField_eq
    (h : A.Regular) (p : A.FiberOver ι x E) :
    A.fiberField ι x E = IntermediateField.adjoin K (Set.range p.val) := by
  refine (h.1.fiberField_le_adjoin p).antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨a, rfl⟩
  exact mem_fiberField p a
variable (ι x E)
theorem SplitBy.fiberField_le
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    A.fiberField ι x E ≤ T.fiberField ι x E := by
  have hp : Nonempty (T.FiberOver ι x E) := by
    rw [← Fintype.card_pos_iff, T.card_fiberOver ι x E hx]
    exact Nat.pos_of_ne_zero hT.2
  obtain ⟨p⟩ := hp
  rw [hT.fiberField_eq p]
  exact hs.fiberField_le_adjoin p
theorem SplitBy.finrank_fiberField_dvd [CharZero K]
    (hs : A.SplitBy T) (hT : T.Regular) (hx : L.d.eval₂ ι x ≠ 0) :
    Module.finrank K (A.fiberField ι x E) ∣ T.deg :=
  (IntermediateField.finrank_dvd_of_le_right (hs.fiberField_le ι x E hT hx)).trans
    (hT.finrank_fiberField_dvd ι x E hx)
end OAI361461.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI361461.Ultrametric
open Module
def DiscreteValues (V : Type*) [Norm V] : Prop :=
  ∀ d : ℝ, 0 < d → ∃ r > d, ∀ x : V, ‖x‖ < r → ‖x‖ ≤ d
lemma DiscreteValues.of_zpow {V : Type*} [NormedAddCommGroup V] {r : ℝ}
    (hr : 1 < r) (h : ∀ x : V, x ≠ 0 → ∃ n : ℤ, ‖x‖ = r ^ n) :
    DiscreteValues V := by
  intro d hd
  obtain ⟨n, hn₁, hn₂⟩ := exists_mem_Ico_zpow hd hr
  refine ⟨_, hn₂, fun x hx => ?_⟩
  by_cases hz : x = 0
  · simpa [hz] using hd.le
  obtain ⟨m, hm⟩ := h x hz
  rw [hm] at hx ⊢
  have hmn : m < n + 1 := (zpow_right_strictMono₀ hr).lt_iff_lt.mp hx
  exact le_trans ((zpow_right_strictMono₀ hr).monotone (by omega : m ≤ n)) hn₁
variable {K V : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
private theorem extend_one {P : Submodule K V} (ht : P ≠ ⊤) (hc : IsClosed (P : Set V))
    (c : ℝ) (hc₁ : 1 ≤ c) (hd : c = 1 → DiscreteValues P) :
    ∃ y : V, y ≠ 0 ∧ ∀ z ∈ P, ∀ a : K,
      max ‖a • y‖ ‖z‖ ≤ c * ‖a • y + z‖ := by
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ P := by
    by_contra! h
    exact ht (top_unique fun x _ => h x)
  let d := Metric.infDist x (P : Set V)
  have hne : (P : Set V).Nonempty := ⟨_, P.zero_mem⟩
  have hpos : 0 < d := (Metric.infDist_pos_iff_notMem_closure hne).mp (by rw [hc.closure_eq]; exact hx)
  obtain ⟨w, hwP, hw⟩ : ∃ w ∈ P, dist x w ≤ c * d := by
    rcases hc₁.eq_or_lt with rfl | h
    · obtain ⟨r, hr, hr'⟩ := hd rfl d hpos
      obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp hr
      refine ⟨w, hwP, ?_⟩
      rw [one_mul]
      by_contra! h
      obtain ⟨u, huP, hu⟩ := (Metric.infDist_lt_iff hne).mp h
      have hw' : dist u w < r :=
        (IsUltrametricDist.dist_triangle_max u x w).trans_lt
          (max_lt (by rw [dist_comm]; exact hu.trans hw) hw)
      have hs : dist u w ≤ d := by
        rw [dist_eq_norm] at hw' ⊢
        exact hr' ⟨_, P.sub_mem huP hwP⟩ hw'
      exact lt_irrefl _ ((IsUltrametricDist.dist_triangle_max x u w).trans_lt
        (max_lt hu (hs.trans_lt h)))
    · obtain ⟨w, hwP, hw⟩ := (Metric.infDist_lt_iff hne).mp (show d < c * d from lt_mul_of_one_lt_left hpos h)
      exact ⟨_, hwP, hw.le⟩
  refine ⟨x - w, sub_ne_zero.mpr (by rintro rfl; contradiction), ?_⟩
  intro z hz a
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  have hb : ‖a • (x - w)‖ ≤ c * ‖a • (x - w) + z‖ := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_smul, norm_zero]; exact mul_nonneg hc₀ (norm_nonneg _)
    rw [norm_smul, ← dist_eq_norm, show a • (x - w) + z = a • (x - (w - a⁻¹ • z)) by
         rw [← sub_add, smul_add, smul_inv_smul₀ ha],
        norm_smul, mul_left_comm c, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_dist_of_mem (show _ ∈ (P : Set V) from P.sub_mem hwP (P.smul_mem _ hz))) hc₀))
      (norm_nonneg _)
  refine max_le hb ?_
  have h := IsUltrametricDist.norm_add_le_max (-(a • (x - w))) (a • (x - w) + z)
  rw [neg_add_cancel_left, norm_neg] at h
  exact h.trans (max_le hb (le_mul_of_one_le_left (norm_nonneg _) hc₁))
variable {ι : Type*} [Fintype ι]
def IsFrame (K : Type*) [NontriviallyNormedField K] [NormedSpace K V] (e : ι → V) (c : ℝ) : Prop :=
  (∀ i, e i ≠ 0) ∧ ∀ (a : ι → K) (i : ι),
    ‖a i • e i‖ ≤ c * ‖∑ j, a j • e j‖
variable {e : ι → V} {c : ℝ}
omit [IsUltrametricDist V] in
theorem IsFrame.linearIndependent (h : IsFrame K e c) : LinearIndependent K e := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  simpa [ha, h.1] using h.2 a i
theorem IsFrame.discrete (h : IsFrame K e 1) (hd : DiscreteValues K) :
    DiscreteValues (Submodule.span K (Set.range e)) := by
  intro d hp
  have he i : 0 < ‖e i‖ := norm_pos_iff.mpr (h.1 i)
  choose r hr hr' using fun i => hd _ (div_pos hp (he i))
  obtain ⟨y, hy, hy'⟩ : ∃ y > d, ∀ i, y ≤ r i * ‖e i‖ := by
    cases isEmpty_or_nonempty ι
    · exact ⟨d + 1, lt_add_one d, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => r i * ‖e i‖
      exact ⟨_, (div_lt_iff₀ (he i)).mp (hr i), hi⟩
  refine ⟨_, hy, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  change ‖∑ i, a i • e i‖ < y → ‖∑ i, a i • e i‖ ≤ d
  intro hx'
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp.le
  intro i _
  have hbound := h.2 a i
  rw [norm_smul, one_mul] at hbound
  rw [norm_smul, ← le_div_iff₀ (he i)]
  apply hr'
  apply lt_of_mul_lt_mul_right _ (he i).le
  exact hbound.trans_lt (hx'.trans_le (hy' i))
theorem exists_frame [CompleteSpace K] [FiniteDimensional K V] {n : ℕ} (hn : n ≤ finrank K V)
    (hc : 1 ≤ c) (hd : c = 1 → DiscreteValues K) :
    ∃ e : Fin n → V, IsFrame K e c := by
  induction n generalizing c with
  | zero => exact ⟨0, isEmptyElim, fun _ => isEmptyElim⟩
  | succ n ih =>
    have hroot := Real.one_le_sqrt.mpr hc
    have hmul := Real.mul_self_sqrt (zero_le_one.trans hc)
    have hd' : √c = 1 → DiscreteValues K :=
      fun h => hd (by rw [← hmul, h, one_mul])
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hn) hroot hd'
    let P := Submodule.span K (Set.range e)
    have ht : P ≠ ⊤ := by
      have : finrank K P = n := (finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _)
      intro h
      rw [h, finrank_top] at this
      omega
    have hdP : √c = 1 → DiscreteValues P := by
      intro h
      rw [h] at he
      exact he.discrete (hd' h)
    obtain ⟨y, hy, hy'⟩ := extend_one ht P.closed_of_finiteDimensional _ hroot hdP
    refine ⟨Fin.cons y e, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using he.1 i
    · intro a i
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      let b := fun j : Fin n => a j.succ
      have hz : (∑ j, b j • e j) ∈ P :=
        (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨b, rfl⟩
      obtain ⟨h1, h2⟩ := max_le_iff.mp (hy' _ hz (a 0))
      rw [← hmul, mul_assoc]
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact h1.trans (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hroot)
      | succ j =>
        rw [Fin.cons_succ]
        exact (he.2 b j).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
variable (K V)
theorem exists_basis [CompleteSpace K] [FiniteDimensional K V] (hc : 1 ≤ c)
    (hd : c = 1 → DiscreteValues K) :
    ∃ e : Basis (Fin (finrank K V)) K V, IsFrame K e c := by
  obtain ⟨e, he⟩ := exists_frame (K := K) (V := V) le_rfl hc hd
  have htop := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card he.linearIndependent).trans (Fintype.card_fin _))
  refine ⟨Basis.mk he.linearIndependent htop.ge, ?_⟩
  rwa [Basis.coe_mk]
theorem exists_basis_normalized [CompleteSpace K] [FiniteDimensional K V]
    (hc : 1 ≤ c) (hd : c = 1 → DiscreteValues K) {t : K} (ht : 1 < ‖t‖) :
    ∃ e : Basis (Fin (finrank K V)) K V,
      IsFrame K e c ∧ ∀ i, 1 / ‖t‖ ≤ ‖e i‖ ∧ ‖e i‖ ≤ 1 := by
  obtain ⟨e, he⟩ := exists_basis K V hc hd
  choose d hd h1 h2 _ using fun i => rescale_to_shell ht zero_lt_one (he.1 i)
  let b := e.unitsSMul (fun i => Units.mk0 _ (hd i))
  have hb i : b i = d i • e i := Basis.unitsSMul_apply i
  refine ⟨b, ⟨b.ne_zero, ?_⟩, ?_⟩
  · intro a i
    simp only [hb, smul_smul]
    exact he.2 (fun j => a j * d j) i
  · intro i
    rw [hb]
    exact ⟨h2 i, (h1 i).le⟩
variable {K V} {b : Basis ι K V}
omit [IsUltrametricDist V] in
theorem IsFrame.repr_bound (h : IsFrame K b c) (v : V) (i : ι) :
    ‖b.repr v i‖ * ‖b i‖ ≤ c * ‖v‖ := by
  have hv := h.2 (b.repr v) i
  rwa [norm_smul, b.sum_repr] at hv
end OAI361461.Ultrametric
end
end
end
section
section
noncomputable section
namespace OAI361461.Ultrametric
open Module
open scoped Classical
section Dual
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {ι : Type*} [Fintype ι]
variable [DecidableEq ι]
theorem repr_eq_trace (b : Basis ι K L) (x : L) (i : ι) :
    b.repr x i = Algebra.trace K L (b.traceDual i * x) := by
  have h := b.traceDual.traceDual_repr_apply x i
  rw [b.traceDual_traceDual] at h
  rw [mul_comm]
  exact h
variable {C : Type*} [Field C] [Algebra K C] [IsAlgClosed C]
theorem traceDual_diagonal (b : Basis ι K L) (τ σ : L →ₐ[K] C) :
    ∑ i, τ (b i) * σ (b.traceDual i) = if σ = τ then 1 else 0 := by
  apply sub_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp (linearIndependent_algHom_toLinearMap K L C)
    (fun g => (∑ i, τ (b i) * g (b.traceDual i)) - if g = τ then 1 else 0) ?_ σ
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ i, τ (b.repr x i • b i) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum, ← map_mul, ← trace_eq_sum_embeddings]
      rw [repr_eq_trace, map_smul, Algebra.smul_def, mul_comm (τ _)]
    _ = _ := by rw [← map_sum, b.sum_repr]; simp
omit [DecidableEq ι] in
theorem sum_trace_of_diagonal (b d : ι → L) (τ : L →ₐ[K] C)
    (h : ∀ σ : L →ₐ[K] C, ∑ i, τ (b i) * σ (d i) = if σ = τ then 1 else 0) (x : L) :
    ∑ i, Algebra.trace K L (d i * x) • b i = x := by
  apply (show Function.Injective τ from τ.injective)
  calc
    _ = ∑ i, τ (b i) * ∑ σ : L →ₐ[K] C, σ (d i * x) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Algebra.smul_def, mul_comm, trace_eq_sum_embeddings]
    _ = τ x := by
      simp only [Finset.mul_sum, map_mul, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, h]
      simp
theorem sum_mul_traceDual (b : Basis ι K L) :
    ∑ i, b i * b.traceDual i = 1 := by
  let τ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply (show Function.Injective τ from τ.injective)
  simp only [map_sum, map_mul, map_one, traceDual_diagonal, ite_true]
end Dual
section Gap
variable (K L : Type*) [Field K] [NormedField L] [Algebra K L]
def traceGap : ℝ :=
  sInf (norm '' {x | Algebra.trace K L x = 1})
private theorem traceGap_bddBelow : BddBelow (norm '' {x | Algebra.trace K L x = 1}) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _⟩
theorem traceGap_le {x : L} (hx : Algebra.trace K L x = 1) :
    traceGap K L ≤ ‖x‖ :=
  csInf_le (traceGap_bddBelow K L) ⟨x, hx, rfl⟩
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
theorem le_traceGap {r : ℝ} (h : ∀ x : L, Algebra.trace K L x = 1 → r ≤ ‖x‖) :
    r ≤ traceGap K L := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective K L 1
  refine le_csInf ⟨‖x‖, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy
theorem traceGap_nonneg : 0 ≤ traceGap K L :=
  le_traceGap _ _ fun _ _ => norm_nonneg _
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem traceGap_le_traceDual (b : Basis ι K L) (i : ι) :
    traceGap K L ≤ ‖b i‖ * ‖b.traceDual i‖ := by
  rw [← norm_mul]
  exact traceGap_le _ _ (by rw [b.trace_mul_traceDual, if_pos rfl])
end Gap
section Norm
variable (K L : Type*) [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
theorem traceGap_mul_norm_trace_le (x : L) :
    traceGap K L * ‖Algebra.trace K L x‖ ≤ ‖x‖ := by
  by_cases e : Algebra.trace K L x = 0
  · simp [e]
  rw [← le_div_iff₀ (norm_pos_iff.mpr e), div_eq_inv_mul, ← norm_inv, ← norm_smul]
  exact traceGap_le _ _ (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e])
theorem traceGap_mul_norm_finrank_le_one :
    traceGap K L * ‖(finrank K L : K)‖ ≤ 1 := by
  have h := traceGap_mul_norm_trace_le K L (algebraMap K L 1)
  rwa [Algebra.trace_algebraMap, map_one, norm_one, nsmul_one] at h
variable {K L}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L] {b : Basis ι K L}
theorem IsFrame.mul_traceDual_le {c : ℝ} (h : IsFrame K b c) (hc : 0 < c) (i : ι) :
    ‖b i‖ * ‖b.traceDual i‖ ≤ c * traceGap K L := by
  rw [← div_le_iff₀' hc]
  apply le_traceGap
  intro x hx
  rw [div_le_iff₀' hc, ← le_div_iff₀ (norm_pos_iff.mpr (b.traceDual.ne_zero i))]
  have hy := h.repr_bound (x / b.traceDual i) i
  rwa [repr_eq_trace, mul_div_cancel₀ _ (b.traceDual.ne_zero i), hx, norm_one, one_mul,
    norm_div, ← mul_div_assoc] at hy
theorem IsFrame.mul_traceDual_eq (h : IsFrame K b 1) (i : ι) :
    ‖b i‖ * ‖b.traceDual i‖ = traceGap K L :=
  le_antisymm (by simpa using h.mul_traceDual_le zero_lt_one i) (traceGap_le_traceDual _ _ b i)
variable (K L)
private theorem le_of_slack {a b : ℝ} (h : ∀ c : ℝ, 1 < c → a ≤ c * b) : a ≤ b := by
  have he : a ≤ 1 * b := by
    apply ge_of_tendsto (f := fun c => c * b) (x := nhdsWithin (1 : ℝ) (Set.Ioi 1))
    · exact (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
    · exact Filter.eventually_of_mem self_mem_nhdsWithin h
  simpa using he
theorem one_le_traceGap [CompleteSpace K] [IsUltrametricDist L] : 1 ≤ traceGap K L := by
  apply le_of_slack
  intro c hc
  obtain ⟨e, he⟩ := exists_basis K L hc.le (by intro h; exact (hc.ne' h).elim)
  have hc₀ := zero_lt_one.trans hc
  rw [← norm_one (α := L), ← sum_mul_traceDual e]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hc₀.le (traceGap_nonneg _ _))
  intro i _
  rw [norm_mul]
  exact he.mul_traceDual_le hc₀ i
end Norm
section BC
structure Compositum (K L K' L' : Type*)
    [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
    [NontriviallyNormedField K'] [NormedField L'] [NormedAlgebra K' L'] where
  base : K →+* K'
  map : L →+* L'
  commutes (x : K) : map (algebraMap K L x) = algebraMap K' L' (base x)
  norm_map (x : L) : ‖map x‖ = ‖x‖
  generates : IntermediateField.adjoin K' (Set.range map) = ⊤
namespace Compositum
variable {K L K' L' : Type*}
  [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  [NontriviallyNormedField K'] [NormedField L'] [NormedAlgebra K' L']
  (S : Compositum K L K' L')
theorem norm_base (x : K) : ‖S.base x‖ = ‖x‖ := by
  rw [← norm_algebraMap' L', ← S.commutes, S.norm_map, norm_algebraMap']
theorem map_smul (x : K) (y : L) : S.map (x • y) = S.base x • S.map y := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, S.commutes]
theorem hom_ext {C : Type*} [Field C] [Algebra K' C] {τ σ : L' →ₐ[K'] C}
    (h : ∀ x, τ (S.map x) = σ (S.map x)) : τ = σ := by
  apply AlgHom.ext
  intro x
  have hx := S.generates.ge (IntermediateField.mem_top (x := x))
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact h _
  | algebraMap => rw [τ.commutes, σ.commutes]
  | add _ _ _ _ h1 h2 => rw [_root_.map_add, _root_.map_add, h1, h2]
  | inv _ _ h => rw [map_inv₀, map_inv₀, h]
  | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]
variable [FiniteDimensional K L] [FiniteDimensional K' L']
  [Algebra.IsSeparable K L] [Algebra.IsSeparable K' L']
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem trace_sum (b : Basis ι K L) (x : L') :
    ∑ i, Algebra.trace K' L' (S.map (b.traceDual i) * x) • S.map (b i) = x := by
  let τ : L' →ₐ[K'] AlgebraicClosure K' := IsAlgClosed.lift
  refine sum_trace_of_diagonal (fun i => S.map (b i)) (fun i => S.map (b.traceDual i)) τ ?_ x
  intro σ
  let : Algebra K (AlgebraicClosure K') :=
    ((algebraMap K' (AlgebraicClosure K')).comp S.base).toAlgebra
  let pull (g : L' →ₐ[K'] AlgebraicClosure K') : L →ₐ[K] AlgebraicClosure K' :=
    { g.toRingHom.comp S.map with
      commutes' := fun x => by
        change g (S.map _) = _
        rw [S.commutes, g.commutes]
        rfl }
  change ∑ i, pull τ (b i) * pull σ (b.traceDual i) = _
  have hinj : pull σ = pull τ ↔ σ = τ :=
    ⟨fun h => S.hom_ext (DFunLike.congr_fun h), congrArg _⟩
  rw [traceDual_diagonal]
  simp only [hinj]
theorem surjective_linearCombination (b : Basis ι K L) :
    Function.Surjective (Fintype.linearCombination K' (fun i => S.map (b i))) := fun x =>
  ⟨fun i => Algebra.trace K' L' (S.map (b.traceDual i) * x),
    by rw [Fintype.linearCombination_apply]; exact S.trace_sum b x⟩
include S in
theorem finrank_le : finrank K' L' ≤ finrank K L := by
  simpa only [finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective (S.surjective_linearCombination (finBasis K L))
omit [FiniteDimensional K' L'] [Algebra.IsSeparable K' L'] in
private theorem trace_cost {b : Basis ι K L} {c : ℝ} (hb : IsFrame K b c) (hc : 0 < c)
    (x : L') (i : ι) :
    traceGap K' L' * ‖Algebra.trace K' L' (S.map (b.traceDual i) * x) • S.map (b i)‖ ≤
      c * traceGap K L * ‖x‖ := by
  rw [norm_smul, S.norm_map, ← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right (traceGap_mul_norm_trace_le K' L' _) (norm_nonneg _))
  rw [norm_mul, S.norm_map, mul_comm _ ‖b i‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb.mul_traceDual_le hc i) (norm_nonneg _)
theorem stable_frame {b : Basis ι K L} {c : ℝ} (hb : IsFrame K b c) (hc : 0 < c)
    (hr : finrank K' L' = finrank K L) (a : ι → K') (i : ι) :
    traceGap K' L' * (‖a i‖ * ‖b i‖) ≤
      c * traceGap K L * ‖∑ j, a j • S.map (b j)‖ := by
  let x := ∑ j, a j • S.map (b j)
  have he : (fun j => Algebra.trace K' L' (S.map (b.traceDual j) * x)) = a := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hr, finrank_eq_card_basis b, finrank_fintype_fun_eq_card])).mpr
        (S.surjective_linearCombination b)
    rw [Fintype.linearCombination_apply, S.trace_sum b x, Fintype.linearCombination_apply]
  have h := S.trace_cost hb hc x i
  rwa [congrFun he i, norm_smul, S.norm_map] at h
include S in
theorem traceGap_le [CompleteSpace K] [IsUltrametricDist L] [IsUltrametricDist L'] :
    traceGap K' L' ≤ traceGap K L := by
  apply le_of_slack
  intro c hc
  obtain ⟨b, hb⟩ := exists_basis K L hc.le (by intro h; exact (hc.ne' h).elim)
  have : Nonempty (Fin (finrank K L)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ
    (fun i => Algebra.trace K' L' (S.map (b.traceDual i) * 1) • S.map (b i))
  rw [S.trace_sum, norm_one] at hi
  have h := S.trace_cost hb (zero_lt_one.trans hc) 1 i
  rw [norm_one, mul_one (c * _)] at h
  exact le_trans (le_mul_of_one_le_right (traceGap_nonneg _ _) hi) h
end Compositum
end BC
end OAI361461.Ultrametric
end
end
end
section
section
namespace OAI361461.Ultrametric
open Module PowerSeries
variable {K L : Type*} [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem sum_repr_mul_traceDual (b : Basis ι K L) (x : L) (j : ι) :
    ∑ i, (b.repr (x * b i) j) • b.traceDual i = x * b.traceDual j := by
  convert b.traceDual.sum_repr (x * b.traceDual j) using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_eq_trace, repr_eq_trace, b.traceDual_traceDual]
  congr 2
  ring
private theorem defect_eq (b : Basis ι K L) (D : L →+ L) (x : L) :
    D x =
      ∑ i, ((D x * b i + x * D (b i) - D (x * b i)) +
        ∑ j, (D ((b.repr (x * b i) j) • b j) - (b.repr (x * b i) j) • D (b j)))
        * b.traceDual i := by
  simp_rw [Finset.sum_sub_distrib, ← map_sum, b.sum_repr,
    ← add_sub_assoc, sub_add_cancel]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_mul_traceDual, mul_one]
  rw [eq_sub_iff_add_eq, add_right_inj]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [smul_mul_assoc, ← mul_smul_comm _ (D (b j)), ← Finset.mul_sum,
    sum_repr_mul_traceDual]
  ring
end
variable [CompleteSpace K] [IsUltrametricDist L]
open Filter Topology
theorem derivation_bound (D : L →+ L) {M : ℝ} (hM : 0 ≤ M)
    (d : ∀ x y, ‖D x * y + x * D y - D (x * y)‖ ≤ M * (‖x‖ * ‖y‖))
    (hd : ∀ a, ‖D (algebraMap K L a)‖ ≤ M * ‖a‖)
    (x : L) :
    ‖D x‖ ≤ M * ‖x‖ * traceGap K L := by
  have s (a : K) (y : L) : ‖D (a • y) - a • D y‖ ≤ M * (‖a‖ * ‖y‖) := by
    simp only [Algebra.smul_def]
    set z := algebraMap K L a
    rw [show _ - z * D y =
        D z * y - (D z * y + z * D y - D (z * y)) by ring]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hd a) (norm_nonneg _)
    · simpa only [norm_neg, z, norm_algebraMap'] using d z y
  rw [← one_mul (M * _), ← one_mul (traceGap _ _)]
  refine ge_of_tendsto (show Tendsto (fun c => c * (M * ‖x‖) * (c * traceGap K L))
    (𝓝[>] (1 : ℝ)) (𝓝 _) from
    (continuousWithinAt_id.mul continuousWithinAt_const).mul
      (continuousWithinAt_id.mul continuousWithinAt_const)) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 1 < c)
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨b,hb⟩ := exists_basis K L hc.le (fun e => (hc.ne' e).elim)
  have := traceGap_nonneg K L
  rw [defect_eq b D x]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb.mul_traceDual_le hc0 i) (by positivity))
  rw [← mul_assoc _ ‖b i‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [mul_assoc, mul_assoc]
    exact (d ..).trans (le_mul_of_one_le_left (by positivity) hc.le)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by positivity) (fun j _ => (s ..).trans ?_)
    rw [mul_left_comm c M, mul_assoc, mul_assoc, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (hb.repr_bound _ j) hM
theorem coeff_bound_of_base (f : L →+* L⟦X⟧)
    (hf : ∀ x, constantCoeff (f x) = x)
    (hd : ∀ (n : ℕ) a, ‖coeff n (f (algebraMap K L a))‖ ≤ ‖a‖)
    (n : ℕ) (x : L) :
    ‖coeff n (f x)‖ ≤ ‖x‖ * traceGap K L ^ (2 * n - 1) := by
  have hG := one_le_traceGap K L
  set G := traceGap K L
  have hGp : 0 ≤ G := zero_le_one.trans hG
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hf]
    rw [show 2*n-1 = 2*n-2+1 by omega, pow_succ, ← mul_assoc, mul_comm ‖x‖]
    let D := (coeff (R := L) n).toAddMonoidHom.comp f.toAddMonoidHom
    refine derivation_bound D (by positivity) ?_
      (fun a => (hd n a).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hG))) x
    intro a b
    change ‖coeff n (f a) * b + a * coeff n (f b) - coeff n (f (a*b))‖ ≤ _
    rw [norm_sub_rev, map_mul]
    have h : coeff n (f a * f b) - (coeff n (f a) * b + a * coeff n (f b)) =
        coeff n ((f a - C a) * (f b - C b)) := by
      simp [mul_sub, sub_mul, coeff_C, hn]
      ring
    rw [h, coeff_mul]
    have hn0 : 0 ≤ G ^ (2*n-2) * (‖a‖ * ‖b‖) := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn0 ?_
    rintro ⟨i,j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    change i + j = n at hij
    by_cases hi : i = 0
    · simpa [hi,hf] using hn0
    by_cases hj : j = 0
    · simpa [hj,hf] using hn0
    simp only [map_sub, coeff_C, hi, hj, ite_false, sub_zero]
    rw [norm_mul]
    refine (mul_le_mul (ih i (by omega) a) (ih j (by omega) b)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add,
      show 2*i-1+(2*j-1) = 2*n-2 by omega, mul_comm]
theorem lift_norm (t : K →+* K⟦X⟧)
    (ht : ∀ x, constantCoeff (t x) = x)
    (hd : ∀ (n : ℕ) x, ‖coeff n (t x)‖ ≤ ‖x‖)
    {g : ℕ} (hg : finrank K L ∣ g) :
    ∃ f : L →+* L⟦X⟧, (∀ x, constantCoeff (f x) = x) ∧
      (∀ a, f (algebraMap K L a) = map (algebraMap K L) (t a)) ∧
      (∀ (n : ℕ) x, ‖coeff n (f x)‖ * (‖(g : L)‖ ^ 2)^n ≤ ‖x‖) := by
  have := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨f,he,hf⟩ := Curves.Taylor.exists_lift
    ((PowerSeries.map (algebraMap K L)).comp t) (.id L) (fun a => by
      rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, ht]; rfl)
  refine ⟨f,hf,he, fun n x => ?_⟩
  have hb := coeff_bound_of_base (K := K) f hf
    (by simpa only [he, RingHom.comp_apply, coeff_map, norm_algebraMap']) n x
  have hG := traceGap_nonneg K L
  have hg' : traceGap K L * ‖(g : L)‖ ≤ 1 := by
    obtain ⟨m,rfl⟩ := hg
    rw [Nat.cast_mul, norm_mul, ← mul_assoc]
    have hm : traceGap K L * ‖(finrank K L : L)‖ ≤ 1 := by
      simpa only [← map_natCast (algebraMap K L), norm_algebraMap'] using
        traceGap_mul_norm_finrank_le_one K L
    exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans
      (IsUltrametricDist.norm_natCast_le_one ..)
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_traceGap K L) (Nat.sub_le _ _)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  rw [← pow_mul, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hg')
end OAI361461.Ultrametric
namespace OAI361461.IsGauss
open PowerSeries
open scoped Polynomial
variable {k K : Type*} [Field k] [NormedField K] [IsUltrametricDist K]
  {ι : k →+* K} {z : K}
private theorem taylor_bound (hz : IsGauss ι z) (p : k[X]) (n : ℕ) :
    ‖(Polynomial.taylor z (p.map ι)).coeff n‖ ≤ ‖p.eval₂ ι z‖ := by
  rw [Polynomial.taylor_coeff]
  refine Gauss.norm_eval_le (ι := .id K) hz.norm_eq_one.le _ fun i => ?_
  rw [RingHom.id_apply, Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ..)).trans (hz.norm_coeff_le ..)
private theorem quot_bound (x y : K⟦X⟧) (hy : constantCoeff y ≠ 0)
    (h : ∀ i, ‖coeff i y‖ ≤ ‖constantCoeff y‖)
    {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i, ‖coeff i (x * y)‖ ≤ M * ‖constantCoeff y‖) (i : ℕ) :
    ‖coeff i x‖ ≤ M := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy), ← norm_mul, ← coeff_mul_C]
    have he : x * C (constantCoeff y) = x * y + x * (C (constantCoeff y) - y) := by ring
    rw [he, map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hx i) ?_)
    rw [coeff_mul]
    have hb : 0 ≤ M * ‖constantCoeff y‖ := by positivity
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb ?_
    rintro ⟨a,b⟩ hab
    have hn : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h0 : b = 0
    · simpa [h0] using hb
    rw [norm_mul]
    refine mul_le_mul (ih a (by omega)) ?_ (norm_nonneg _) hM
    simpa [coeff_C,h0] using h b
open scoped nonZeroDivisors
private theorem exists_rat (hz : IsGauss ι z) :
    ∃ f : RatFunc k →+* K⟦X⟧,
      (∀ p : k[X], f (algebraMap _ _ p) = (Polynomial.taylor z (p.map ι) : K[X])) ∧
      (∀ a, constantCoeff (f a) = hz.evalRat a) ∧
      (∀ a i, ‖coeff i (f a)‖ ≤ ‖hz.evalRat a‖) := by
  let g := Polynomial.coeToPowerSeries.ringHom.comp
    ((Polynomial.taylorAlgHom z).toRingHom.comp (Polynomial.mapRingHom ι))
  have hg (p : k[X]) : constantCoeff (g p) = p.eval₂ ι z := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (Polynomial.taylor z (p.map ι) : K⟦X⟧) = _
    rw [Polynomial.coeff_coe, Polynomial.taylor_coeff_zero, Polynomial.eval_map]
  have hu (p : k[X]⁰) : IsUnit (g p) := by
    rw [isUnit_iff_constantCoeff, hg]
    exact ((map_ne_zero_iff _ hz.eval_injective).mpr (nonZeroDivisors.ne_zero p.prop)).isUnit
  let f : RatFunc k →+* K⟦X⟧ := IsLocalization.lift hu
  have hf (p : k[X]) : f (algebraMap _ _ p) = g p := IsLocalization.lift_eq _ _
  have he : constantCoeff.comp f = hz.evalRat := by
    apply IsLocalization.ringHom_ext k[X]⁰
    exact RingHom.ext fun p => by simp [hf,hg]
  refine ⟨f,hf,DFunLike.congr_fun he,fun a => ?_⟩
  have hb (p : k[X]) (i : ℕ) : ‖coeff i (g p)‖ ≤ ‖constantCoeff (g p)‖ := by
    rw [hg]
    change ‖coeff i (Polynomial.taylor z (p.map ι) : K⟦X⟧)‖ ≤ _
    rw [Polynomial.coeff_coe]
    exact taylor_bound hz p i
  obtain ⟨⟨p,q⟩,h⟩ := IsLocalization.surj k[X]⁰ a
  refine quot_bound (f a) (g q) ((hu q).map _).ne_zero (hb q) (norm_nonneg _) (fun i => ?_)
  rw [← he, RingHom.comp_apply _ f, ← norm_mul, ← map_mul, ← hf q, ← map_mul, h, hf]
  exact hb p i
variable [CompleteSpace K]
open PowerSeries.WithPiTopology
omit [IsUltrametricDist K] in
private theorem extendBounded {σ : k →+* K} (hd : DenseRange σ)
    (f : k →+* K⟦X⟧) (hb : ∀ a i, ‖coeff i (f a)‖ ≤ ‖σ a‖) :
    ∃ g : K →+* K⟦X⟧, Continuous g ∧ ∀ a, g (σ a) = f a := by
  let := NormedField.induced k K σ σ.injective
  have hu := (AddMonoidHomClass.isometry_of_norm σ (fun _ => rfl)).isUniformInducing
  have hc : UniformContinuous f := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, tendsto_iff_coeff_tendsto]
    intro i
    rw [map_zero]
    apply squeeze_zero_norm (fun a => hb a i)
    change Filter.Tendsto (fun a => ‖a‖) _ _
    simpa using (continuous_norm.tendsto (0 : k))
  exact ⟨IsDenseInducing.extendRingHom hu hd hc,
    (uniformContinuous_uniformly_extend hu hd hc).continuous,
    (hu.isDenseInducing hd).extend_eq hc.continuous⟩
theorem exists_taylor (hz : IsGauss ι z) (hd : DenseRange hz.evalRat) :
    ∃ g : K →+* K⟦X⟧, (∀ a, constantCoeff (g a) = a) ∧
      (∀ n a, ‖coeff n (g a)‖ ≤ ‖a‖) ∧
      (∀ c, g (ι c) = C (ι c)) ∧ g z = C z + X := by
  obtain ⟨f,hp,hf,hb⟩ := exists_rat hz
  obtain ⟨g,hc,hg⟩ := extendBounded hd f hb
  have hp' (p : k[X]) :
      g (p.eval₂ ι z) = (Polynomial.taylor z (p.map ι) : K[X]) := by
    rw [← hz.evalRat_polynomial, hg, hp]
  refine ⟨g,fun a => hd.induction_on a ?_ ?_, fun n a => hd.induction_on a ?_ ?_,
    fun c => by simpa using hp' (Polynomial.C c),
    by simpa [add_comm] using hp' Polynomial.X⟩
  · exact isClosed_eq ((continuous_constantCoeff _).comp hc) continuous_id
  · intro a
    rw [hg, hf]
  · exact isClosed_le ((continuous_coeff _ n).comp hc).norm continuous_norm
  · intro a
    rw [hg]
    exact hb a n
end OAI361461.IsGauss
end
end
section
section
noncomputable section
universe u
namespace OAI361461.Gauss
open Topology UniformSpace
variable {k : Type u} [Field k]
theorem exists_completion (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K), (∀ a, ‖ι a‖ = v a) ∧ DenseRange ι := by
  let := v.toNormedField
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv
  let : NontriviallyNormedField (Completion k) :=
    { non_trivial := by
        obtain ⟨a, ha⟩ := hnt
        exact ⟨a, by rwa [Completion.norm_coe]⟩ }
  exact ⟨Completion k, inferInstance, IsUltrametricDist.of_normedAlgebra k,
    inferInstance, algebraMap _ _, Completion.norm_coe, Completion.denseRange_coe⟩
abbrev normedAlgebra {K L : Type*} [NormedField K] [NormedField L]
    (j : K →+* L) (hj : ∀ a, ‖j a‖ = ‖a‖) : NormedAlgebra K L :=
  letI := j.toAlgebra
  { norm_smul_le := fun a x ↦ le_of_eq (by
      change ‖j a * x‖ = _
      rw [norm_mul, hj]) }
theorem exists_closure (K : Type u) [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : NormedAlgebra K Ω),
      Dense {x : Ω | IsAlgebraic K x} := by
  let A := AlgebraicClosure K
  let := spectralNorm.normedField K A
  let := spectralNorm.normedAlgebra K A
  have := IsUltrametricDist.of_normedAlgebra K (L := A)
  have hnt : ∃ a : A, 1 < ‖a‖ := by
    obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨algebraMap K A a, by rwa [norm_algebraMap']⟩
  obtain ⟨Ω, n, ult, cp, j, hj, hd⟩ := exists_completion
    (NormedField.toAbsoluteValue A) IsUltrametricDist.norm_add_le_max hnt
  change ∀ a, ‖j a‖ = ‖a‖ at hj
  let := normedAlgebra (j.comp (algebraMap K A))
    (fun a ↦ (hj _).trans (norm_algebraMap' A a))
  let := j.toAlgebra
  have := (RingHom.charZero_iff (algebraMap K Ω).injective).mp inferInstance
  refine ⟨Ω, n, ult, cp, IsAlgClosed.of_denseRange (K := A) hd, inferInstance, Dense.mono ?_ hd⟩
  rintro _ ⟨a, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) a).algHom
    ({ j with commutes' := fun _ ↦ rfl } : A →ₐ[K] Ω)
theorem exists_algClosed_of_nontrivial [CharZero k] (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (hnt : ∃ a, 1 < v a) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨K, _, _, _, j, hj, _⟩ := exists_completion v hv hnt
  have := (RingHom.charZero_iff j.injective).mp inferInstance
  obtain ⟨Ω, n, ult, cp, ac, alg, _⟩ := exists_closure K
  exact ⟨Ω, n, ult, cp, ac, (algebraMap K Ω).comp j,
    fun a ↦ (norm_algebraMap' Ω _).trans (hj a)⟩
variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
theorem gaussAbs_nontrivial (hnt : ∃ a, 1 < v a) : ∃ f, 1 < gaussAbs v hv f := by
  obtain ⟨a, ha⟩ := hnt
  exact ⟨RatFunc.C a, by rwa [gaussAbs_C]⟩
include hv in
theorem exists_completedGauss (hnt : ∃ a, 1 < v a) :
    ∃ (K : Type u) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (ι : k →+* K) (x : K) (hx : IsGauss ι x),
      (∀ a, ‖ι a‖ = v a) ∧ DenseRange hx.evalRat := by
  obtain ⟨K, n, ult, cp, j, hj, hd⟩ := exists_completion
    (gaussAbs v hv) (nonarch_gaussAbs v hv) (gaussAbs_nontrivial v hv hnt)
  refine ⟨K, n, ult, cp, _, _, IsGauss.of_evalRat v hv j hj,
    fun a ↦ (hj _).trans (gaussAbs_C v hv a), ?_⟩
  rwa [IsGauss.evalRat_eq]
open Polynomial in
include hv in
theorem exists_rat_abs {r : ℝ} (hr : 0 < r) :
    ∃ w : AbsoluteValue (RatFunc k) ℝ, IsNonarchimedean w ∧
      (∀ a, w (RatFunc.C a) = v a) ∧ w RatFunc.X = r := by
  let := gaussNorm_isAbsoluteValue hv hr
  let g := IsAbsoluteValue.toAbsoluteValue (gaussNorm v r)
  have hg : IsNonarchimedean g := isNonarchimedean_gaussNorm v hv hr.le
  refine ⟨fracAbs g hg (RatFunc k), nonarch_fracAbs g hg (RatFunc k), fun a ↦ ?_, ?_⟩
  · rw [← RatFunc.algebraMap_C, fracAbs_algebraMap]
    exact gaussNorm_C v r a
  · rw [← RatFunc.algebraMap_X, fracAbs_algebraMap]
    change gaussNorm v r X = r
    rw [← monomial_one_one_eq_X, gaussNorm_monomial]
    simp
include hv in
theorem exists_algClosed [CharZero k] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω), ∀ a, ‖ι a‖ = v a := by
  obtain ⟨w, hw, he, hx⟩ := exists_rat_abs v hv zero_lt_two
  obtain ⟨Ω, n, ult, cp, ac, j, hj⟩ := exists_algClosed_of_nontrivial w hw
    ⟨RatFunc.X, one_lt_two.trans_eq hx.symm⟩
  exact ⟨Ω, n, ult, cp, ac, j.comp RatFunc.C, fun a ↦ (hj _).trans (he a)⟩
include hv in
theorem exists_isGauss [CharZero k] :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (ι : k →+* Ω) (x : Ω),
      (∀ a, ‖ι a‖ = v a) ∧ IsGauss ι x := by
  obtain ⟨Ω, n, ult, cp, ac, j, hj⟩ := exists_algClosed (gaussAbs v hv) (nonarch_gaussAbs v hv)
  exact ⟨Ω, n, ult, cp, ac, j.comp RatFunc.C, j RatFunc.X,
    fun a ↦ (hj _).trans (gaussAbs_C v hv a), IsGauss.of_evalRat v hv j hj⟩
theorem exists_iso_extension {R K Ω : Type*} [Ring R] [NormedRing K] [NormedRing Ω]
    [CompleteSpace Ω] (i : R →+* K) (hd : DenseRange i) (j : R →+* Ω)
    (h : ∀ a, ‖j a‖ = ‖i a‖) :
    ∃ φ : K →+* Ω, (∀ b, ‖φ b‖ = ‖b‖) ∧ ∀ a, φ (i a) = j a := by
  let := PseudoMetricSpace.induced i inferInstance
  have hi := (show Isometry i from fun _ _ ↦ rfl).isUniformInducing
  have hj : UniformContinuous j := by
    apply Isometry.uniformContinuous
    refine Isometry.of_dist_eq fun a b ↦ ?_
    change dist _ _ = dist (i a) (i b)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, h]
  let φ := IsDenseInducing.extendRingHom hi hd hj
  have he : ∀ a, φ (i a) = j a :=
    (hi.isDenseInducing hd).extend_eq hj.continuous
  have hc : Continuous φ := (uniformContinuous_uniformly_extend hi hd hj).continuous
  exact ⟨φ, fun b ↦ hd.induction_on b (isClosed_eq hc.norm continuous_norm)
    (fun a ↦ by rw [he, h]), he⟩
end OAI361461.Gauss
namespace OAI361461.IsGauss
variable {k K Ω : Type*} [Field k] [NormedField K] [NormedField Ω]
variable {ι : k →+* K} {x : K} {j : k →+* Ω} {y : Ω}
variable (hx : IsGauss ι x) (hd : DenseRange hx.evalRat)
include hd in
theorem ext {φ ψ : K →+* Ω} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ a, φ (ι a) = ψ (ι a)) (hX : φ x = ψ x) : φ = ψ := by
  apply DFunLike.coe_injective
  refine hd.equalizer hφ hψ (congrArg DFunLike.coe
    (show φ.comp hx.evalRat = ψ.comp hx.evalRat from ?_))
  exact Gauss.rat_ext (by simpa using h) (by simpa using hX)
variable [IsUltrametricDist K] [IsUltrametricDist Ω] [CompleteSpace Ω]
include hd in
theorem exists_subst (hy : IsGauss j y) (h : ∀ a, ‖j a‖ = ‖ι a‖) :
    ∃ φ : K →+* Ω, (∀ b, ‖φ b‖ = ‖b‖) ∧ (∀ a, φ (ι a) = j a) ∧ φ x = y := by
  obtain ⟨φ, hφ, he⟩ := Gauss.exists_iso_extension _ hd hy.evalRat fun f ↦
    (hy.norm_evalRat (Gauss.pullAbs ι) Gauss.nonarch_pullAbs h f).trans
      (hx.norm_evalRat _ _ (fun _ ↦ rfl) f).symm
  exact ⟨φ, hφ, fun a ↦ by simpa using he (RatFunc.C a), by simpa using he RatFunc.X⟩
end OAI361461.IsGauss
namespace OAI361461.Gauss
variable {L : Type*} [Field L]
private structure GraphStep (s : Set (L × ℝ)) (x y : L) (a b : ℝ) : Prop where
  unique : x = y → a = b
  nonneg : 0 ≤ a
  zero : a = 0 ↔ x = 0
  neg : (-x, a) ∈ s
  inv : (x⁻¹, a⁻¹) ∈ s
  mul : (x * y, a * b) ∈ s
  add : ∃ c ≤ max a b, (x + y, c) ∈ s
private structure IsGraph (s : Set (L × ℝ)) : Prop where
  zero : (0, 0) ∈ s
  one : (1, 1) ∈ s
  step {x y : L} {a b : ℝ} : (x, a) ∈ s → (y, b) ∈ s → GraphStep s x y a b
private theorem isGraph_range {K : Type*} [Field K] (j : K →+* L)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    IsGraph (Set.range fun x ↦ (j x, v x)) := by
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
  rintro _ _ _ _ ⟨x, h⟩ ⟨y, h'⟩
  cases h; cases h'
  exact ⟨fun e ↦ congrArg v (j.injective e), v.nonneg x, by simp,
    ⟨-x, by simp⟩, ⟨x⁻¹, by simp⟩, ⟨x * y, by simp⟩, _, hv x y, x + y, by simp⟩
private theorem IsGraph.maximal {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ t, s ⊆ t ∧ Maximal IsGraph t := by
  refine zorn_subset_nonempty {t | IsGraph t} ?_ s h
  rintro C hC hch ⟨u, hu⟩
  change ∀ ⦃t⦄, t ∈ C → IsGraph t at hC
  refine ⟨⋃₀ C, ⟨⟨u, hu, (hC hu).zero⟩, ⟨u, hu, (hC hu).one⟩, ?_⟩,
    fun _ ht ↦ Set.subset_sUnion_of_mem ht⟩
  rintro x y a b ⟨r, hr, hx⟩ ⟨r', hr', hy⟩
  obtain ⟨t, ht, hrt, hr't⟩ := hch.directedOn r hr r' hr'
  obtain ⟨he, hn, hz, hn', hi, hm, c, hc, hp⟩ := (hC ht).step (hrt hx) (hr't hy)
  exact ⟨he, hn, hz, ⟨t, ht, hn'⟩, ⟨t, ht, hi⟩, ⟨t, ht, hm⟩, c, hc, t, ht, hp⟩
private theorem IsGraph.range {s : Set (L × ℝ)} (h : IsGraph s) :
    ∃ (K : Subfield L) (v : AbsoluteValue K ℝ),
      IsNonarchimedean v ∧ s = Set.range (fun x : K ↦ ((x : L), v x)) := by
  let K : Subfield L := {
    carrier := {x | ∃ a, (x, a) ∈ s}
    zero_mem' := ⟨_, h.zero⟩
    one_mem' := ⟨_, h.one⟩
    mul_mem' := by rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact ⟨_, (h.step hx hy).mul⟩
    neg_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).neg⟩
    inv_mem' := by rintro _ ⟨_, hx⟩; exact ⟨_, (h.step hx hx).inv⟩
    add_mem' := by
      rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩
      obtain ⟨c, _, hc⟩ := (h.step hx hy).add
      exact ⟨c, hc⟩ }
  choose f hf using show ∀ x : K, ∃ a, ((x : L), a) ∈ s from fun x ↦ x.2
  have st (x y : K) := h.step (hf x) (hf y)
  have he (x : K) {a : ℝ} (ha : ((x : L), a) ∈ s) : f x = a :=
    (h.step (hf x) ha).unique rfl
  have hn (x : K) := (st x x).nonneg
  have hadd : IsNonarchimedean f := by
    intro x y
    obtain ⟨c, hc, hp⟩ := (st x y).add
    rwa [he (x + y) hp]
  let v : AbsoluteValue K ℝ := {
    toFun := f
    map_mul' x y := he _ (st x y).mul
    nonneg' := hn
    eq_zero' x := by simpa using (st x x).zero
    add_le' x y := (hadd x y).trans (max_le_add_of_nonneg (hn x) (hn y)) }
  refine ⟨K, v, hadd, Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr hf)⟩
  rintro ⟨x, a⟩ ha
  exact ⟨⟨x, a, ha⟩, Prod.ext rfl (he _ ha)⟩
open Polynomial in
private theorem IsGraph.isAlgebraic (K : Subfield L) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v)
    (hmax : Maximal IsGraph (Set.range fun x : K ↦ ((x : L), v x))) :
    Algebra.IsAlgebraic K L := by
  constructor
  intro x
  by_contra hx
  have hinj : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let j : RatFunc K →+* L := IsFractionRing.lift hinj
  have he (p : K[X]) : j (algebraMap _ _ p) = aeval x p :=
    IsFractionRing.lift_algebraMap hinj p
  have hs : Set.range (fun y : K ↦ ((y : L), v y)) ⊆
      Set.range (fun f ↦ (j f, gaussAbs v hv f)) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨RatFunc.C y, ?_⟩
    dsimp only
    rw [gaussAbs_C, ← RatFunc.algebraMap_C, he, aeval_C]
    rfl
  obtain ⟨y, hy⟩ := hmax.2 (isGraph_range j _ (nonarch_gaussAbs v hv)) hs
    (Set.mem_range_self RatFunc.X)
  have hyx : (y : L) = j RatFunc.X := congrArg Prod.fst hy
  rw [← RatFunc.algebraMap_X, he, aeval_X] at hyx
  exact hx (hyx ▸ isAlgebraic_algebraMap y)
theorem exists_abs_extension {R : Type*} [CommRing R] (i : R →+* L)
    (hi : Function.Injective i) (v : AbsoluteValue R ℝ) (hv : IsNonarchimedean v)
    [CharZero L] :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (i a) = v a := by
  have : IsDomain R := hi.isDomain i
  let F := FractionRing R
  obtain ⟨s, hs, hmax⟩ := (isGraph_range (IsFractionRing.lift hi) _ (nonarch_fracAbs v hv F)).maximal
  obtain ⟨K, u, hu, rfl⟩ := hmax.1.range
  have := IsGraph.isAlgebraic K u hu hmax
  obtain ⟨Ω, _, _, _, _, j, hj⟩ := exists_algClosed u hu
  let := j.toAlgebra
  let J : L →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨pullAbs J.toRingHom, nonarch_pullAbs, fun a ↦ ?_⟩
  change ‖J (i a)‖ = v a
  obtain ⟨x, hx⟩ := hs (Set.mem_range_self (algebraMap R F a))
  dsimp only at hx
  rw [IsFractionRing.lift_algebraMap, fracAbs_algebraMap] at hx
  obtain ⟨hxa, huv⟩ := Prod.mk.inj hx
  rw [← show algebraMap K L x = i a from hxa, J.commutes]
  exact (hj x).trans huv
end OAI361461.Gauss
namespace OAI361461.IsGauss
open Polynomial Topology
variable {k Ω : Type*} [Field k] [NormedField Ω] {ι : k →+* Ω} {x : Ω}
variable (hx : IsGauss ι x)
include hx in
theorem norm_component_sum_le (s : Finset ℕ) (a : ℕ → Ω)
    (ha : ∀ i, a i ∈ closure (Set.range ι)) {i : ℕ} (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j * x ^ j‖ := by
  have : a ∈ closure (Set.univ.pi fun _ ↦ Set.range ι) := by
    rw [closure_pi_set]
    exact fun i _ ↦ ha i
  refine closure_minimal (t := {a : ℕ → Ω | ‖a i‖ ≤ ‖∑ j ∈ s, a j * x ^ j‖})
    ?_ (isClosed_le (continuous_apply i).norm
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const).norm) this
  intro c hc
  choose b hb using fun j ↦ hc j trivial
  show ‖c i‖ ≤ _
  simpa [finsetSum_coeff, coeff_monomial, eval₂_finsetSum, eval₂_monomial, hi, hb] using
    hx.norm_coeff_le (∑ j ∈ s, monomial j (b j)) i
include hx in
theorem extend_closure {k' : Type*} [Field k'] (j : k' →+* Ω)
    (h : ∀ a, j a ∈ closure (Set.range ι)) : IsGauss j x := by
  refine ⟨hx.norm_eq_one, fun f i ↦ ?_⟩
  rcases le_or_gt i f.natDegree with hi | hi
  · rw [eval₂_eq_sum_range]
    exact hx.norm_component_sum_le _ _ (fun _ ↦ h _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · simp [coeff_eq_zero_of_natDegree_lt hi]
def closedField : Subfield Ω :=
  hx.evalRat.fieldRange.topologicalClosure
theorem mem_closedField {a : Ω} :
    a ∈ hx.closedField ↔ a ∈ closure (Set.range hx.evalRat) := Iff.rfl
theorem isClosed_closedField : IsClosed (hx.closedField : Set Ω) :=
  Subfield.isClosed_topologicalClosure _
instance [CompleteSpace Ω] : CompleteSpace hx.closedField :=
  hx.isClosed_closedField.completeSpace_coe
theorem evalRat_mem (f : RatFunc k) : hx.evalRat f ∈ hx.closedField :=
  hx.mem_closedField.mpr (subset_closure (Set.mem_range_self _))
theorem const_mem (a : k) : ι a ∈ hx.closedField :=
  hx.evalRat_C a ▸ hx.evalRat_mem (RatFunc.C a)
theorem var_mem : x ∈ hx.closedField := by simpa using hx.evalRat_mem RatFunc.X
theorem closedField_le (S : Subfield Ω) (hs : IsClosed (S : Set Ω))
    (hc : ∀ a, ι a ∈ S) (hv : x ∈ S) : hx.closedField ≤ S := by
  refine closure_minimal ?_ hs
  have hp (p : k[X]) : p.eval₂ ι x ∈ S := by
    rw [eval₂_eq_sum_range]
    exact S.sum_mem fun i _ ↦ S.mul_mem (hc _) (S.pow_mem hv _)
  rintro _ ⟨f, rfl⟩
  show hx.evalRat f ∈ S
  rw [← f.num_div_denom, map_div₀, evalRat_polynomial, evalRat_polynomial]
  exact S.div_mem (hp _) (hp _)
def evalClosed : RatFunc k →+* hx.closedField :=
  hx.evalRat.codRestrict _ hx.evalRat_mem
@[simp] theorem coe_evalClosed (f : RatFunc k) : (hx.evalClosed f : Ω) = hx.evalRat f := rfl
theorem dense_evalClosed : DenseRange hx.evalClosed := by
  intro a
  refine closure_subtype.mpr (closure_mono ?_ (hx.mem_closedField.mp a.2))
  rintro _ ⟨f, rfl⟩
  exact ⟨_, Set.mem_range_self f, rfl⟩
variable [IsUltrametricDist Ω]
include hx in
theorem norm_eval_eq_coeff (p : k[X]) :
    ∃ i, ‖p.eval₂ ι x‖ = ‖ι (p.coeff i)‖ := by
  obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm (Gauss.pullAbs ι) 1
  rw [hx.norm_eval p (Gauss.pullAbs ι) (fun _ ↦ rfl), hi, one_pow, mul_one]
  exact ⟨i, rfl⟩
theorem norm_eq_const {a : Ω} (ha : a ∈ hx.closedField) : ∃ c, ‖a‖ = ‖ι c‖ := by
  by_cases hz : a = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (hx.mem_closedField.mp ha)
    ‖a‖ (norm_pos_iff.mpr hz)
  rw [dist_eq_norm, sub_eq_add_neg] at hf
  have he := IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left hf)
  rw [he, norm_neg, ← f.num_div_denom, map_div₀, norm_div, evalRat_polynomial, evalRat_polynomial]
  obtain ⟨i, hi⟩ := hx.norm_eval_eq_coeff f.num
  obtain ⟨j, hj⟩ := hx.norm_eval_eq_coeff f.denom
  exact ⟨_ / _, by rw [hi, hj, map_div₀, norm_div]⟩
variable {n : ℕ} (hn : 0 < n)
theorem norm_component_smul_le (g : Fin n → (hx.pow hn).closedField) (i : Fin n) :
    ‖g i‖ ≤ ‖∑ j, g j • (x ^ (j : ℕ))‖ :=
  hx.norm_component_le hn (fun j ↦ g j) (fun j ↦ (g j).2) i
theorem linearIndependent_pow :
    LinearIndependent (hx.pow hn).closedField (fun i : Fin n ↦ x ^ (i : ℕ)) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  simpa only [hg, norm_zero, norm_le_zero_iff] using hx.norm_component_smul_le hn g i
open IntermediateField
theorem finrank_pow [CompleteSpace Ω] (hd : DenseRange hx.evalRat) :
    Module.finrank (hx.pow hn).closedField Ω = n := by
  let K := (hx.pow hn).closedField
  let y : K := ⟨_, (hx.pow hn).var_mem⟩
  let S := (↥K)⟮x⟯
  have hm := monic_X_pow_sub_C y hn.ne'
  have hp : aeval x (X ^ n - C y) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl
  have hi : IsIntegral (↥K) x := ⟨_, hm, hp⟩
  have hc : IsClosed (S : Set Ω) := by
    by_cases h : ∃ z : Ω, 1 < ‖z‖
    · obtain ⟨z, hz⟩ := h
      obtain ⟨a, ha⟩ := hx.norm_eq_const (hx.mem_closedField.mpr (hd z))
      let : NontriviallyNormedField (↥K) :=
        { non_trivial := ⟨⟨_, (hx.pow hn).const_mem a⟩, hz.trans_eq ha⟩ }
      have : FiniteDimensional (↥K) S.toSubmodule := adjoin.finiteDimensional hi
      exact S.toSubmodule.closed_of_finiteDimensional
    · push Not at h
      have : DiscreteTopology Ω := by
        refine DiscreteTopology.of_forall_le_dist zero_lt_one fun a b hab ↦ ?_
        show 1 ≤ dist a b
        rw [dist_eq_norm]
        simpa [inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hab))] using h (a - b)⁻¹
      exact isClosed_discrete _
  have hS : S = ⊤ := by
    have hle : hx.closedField ≤ S.toSubfield := hx.closedField_le _ hc
      (fun a ↦ S.algebraMap_mem ⟨_, (hx.pow hn).const_mem a⟩)
      (mem_adjoin_simple_self _ _)
    exact top_unique fun z _ ↦ hle (hx.mem_closedField.mpr (hd z))
  have hr : Module.finrank (↥K) Ω = (minpoly (↥K) x).natDegree := by
    unfold S at hS
    rw [← adjoin.finrank hi, hS, finrank_top']
  have := Module.finite_of_finrank_pos (hr.symm ▸ minpoly.natDegree_pos hi :
    0 < Module.finrank (↥K) Ω)
  apply le_antisymm
  · exact hr.trans_le ((natDegree_le_natDegree (minpoly.min _ _ hm hp)).trans_eq
      natDegree_X_pow_sub_C)
  · simpa using (hx.linearIndependent_pow hn).fintype_card_le_finrank
end OAI361461.IsGauss
end
end
end
section
section
noncomputable section
namespace OAI361461
universe u
open scoped LaurentSeries Polynomial PowerSeries
open HahnSeries
variable {k : Type u} [Field k]
def LaurentBounded (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : Prop :=
  ∃ R, ∀ i, v (s.coeff i) ≤ R
def laurentNorm (v : AbsoluteValue k ℝ) (s : k⸨X⸩) : ℝ :=
  ⨆ i, v (s.coeff i)
variable {v : AbsoluteValue k ℝ} {s t : k⸨X⸩}
theorem laurentBounded_iff :
    LaurentBounded v s ↔ BddAbove (Set.range fun i ↦ v (s.coeff i)) :=
  by simp [LaurentBounded, BddAbove, upperBounds, Set.Nonempty]
theorem LaurentBounded.le (h : LaurentBounded v s) (i : ℤ) :
    v (s.coeff i) ≤ laurentNorm v s :=
  le_ciSup (laurentBounded_iff.mp h) i
theorem LaurentBounded.nonneg (h : LaurentBounded v s) : 0 ≤ laurentNorm v s :=
  (v.nonneg _).trans (h.le 0)
theorem LaurentBounded.norm_le_iff (h : LaurentBounded v s) {R : ℝ} :
    laurentNorm v s ≤ R ↔ ∀ i, v (s.coeff i) ≤ R :=
  ⟨fun hR i ↦ (h.le i).trans hR, ciSup_le⟩
namespace Gauss
variable (v)
theorem le_single (i j : ℤ) (a : k) :
    v ((single i a).coeff j) ≤ v a := by
  rw [coeff_single]
  split
  · exact le_rfl
  · rw [map_zero]
    exact v.nonneg _
end Gauss
namespace LaurentBounded
variable (v)
theorem single (i : ℤ) (a : k) : LaurentBounded v (HahnSeries.single i a) :=
  ⟨_, fun j ↦ Gauss.le_single v i j a⟩
theorem C (a : k) : LaurentBounded v (HahnSeries.C a) := single v 0 a
theorem algebraMap (a : k) : LaurentBounded v (algebraMap k k⸨X⸩ a) := C v a
theorem zero : LaurentBounded v 0 := by simpa using C v 0
theorem one : LaurentBounded v 1 := C v 1
end LaurentBounded
@[simp] theorem laurentNorm_single (i : ℤ) (a : k) :
    laurentNorm v (single i a) = v a := by
  refine le_antisymm (ciSup_le fun j ↦ Gauss.le_single v i j a) ?_
  simpa using (LaurentBounded.single v i a).le i
@[simp] theorem laurentNorm_zero : laurentNorm v 0 = 0 := by simp [laurentNorm]
theorem LaurentBounded.norm_zero_iff (h : LaurentBounded v s) :
    laurentNorm v s = 0 ↔ s = 0 := by
  constructor
  · intro hz
    ext i
    exact v.eq_zero.mp (le_antisymm ((h.le i).trans_eq hz) (v.nonneg _))
  · rintro rfl; exact laurentNorm_zero
theorem laurentBounded_single_mul_iff (n : ℤ) :
    LaurentBounded v (single n 1 * s) ↔ LaurentBounded v s := by
  simp only [LaurentBounded, coeff_single_mul, one_mul]
  exact exists_congr fun _ ↦
    ⟨fun h i ↦ by simpa only [add_sub_cancel_right] using h (i + n), fun h i ↦ h _⟩
theorem laurentNorm_single_mul (n : ℤ) :
    laurentNorm v (single n 1 * s) = laurentNorm v s := by
  simp only [laurentNorm, coeff_single_mul, one_mul]
  exact (Equiv.subRight n).surjective.iSup_comp (fun i ↦ v (s.coeff i))
theorem coeff_coe_le_iff (f : k⟦X⟧) {R : ℝ} :
    (∀ i : ℤ, v ((f : k⸨X⸩).coeff i) ≤ R) ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  constructor
  · intro h n
    simpa only [LaurentSeries.coeff_coe_powerSeries] using h n
  · intro h i
    rw [PowerSeries.coeff_coe]
    split
    · rw [map_zero]; exact (v.nonneg _).trans (h 0)
    · exact h _
theorem laurentBounded_coe_iff (f : k⟦X⟧) :
    LaurentBounded v (f : k⸨X⸩) ↔ ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R :=
  exists_congr fun _ ↦ coeff_coe_le_iff f
theorem LaurentBounded.norm_coe (f : k⟦X⟧) (h : LaurentBounded v (f : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) = PowerSeries.gaussNorm v 1 f := by
  simp only [PowerSeries.gaussNorm_eq, one_pow, mul_one]
  have hb : BddAbove (Set.range fun n ↦ v (PowerSeries.coeff n f)) := by
    obtain ⟨R, hR⟩ := (laurentBounded_coe_iff f).mp h
    exact ⟨R, Set.forall_mem_range.mpr hR⟩
  exact eq_of_forall_ge_iff fun _ ↦ by rw [h.norm_le_iff, ciSup_le_iff hb, coeff_coe_le_iff]
namespace Gauss
theorem abs_sum_le (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → k)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i ∈ s, v (f i) ≤ R) :
    v (∑ i ∈ s, f i) ≤ R := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem coeff_mul_le (hv : IsNonarchimedean v) {R S : ℝ}
    (h : ∀ i, v (s.coeff i) ≤ R) (g : ∀ i, v (t.coeff i) ≤ S) (i : ℤ) :
    v ((s * t).coeff i) ≤ R * S := by
  have hR := (v.nonneg _).trans (h 0)
  rw [HahnSeries.coeff_mul]
  apply abs_sum_le hv _ _ (mul_nonneg hR ((v.nonneg _).trans (g 0)))
  intro j _
  rw [map_mul]
  exact mul_le_mul (h _) (g _) (v.nonneg _) hR
end Gauss
namespace LaurentBounded
theorem neg (h : LaurentBounded v s) : LaurentBounded v (-s) := by
  simpa [LaurentBounded] using h
theorem add (h : LaurentBounded v s) (g : LaurentBounded v t) :
    LaurentBounded v (s + t) :=
  ⟨laurentNorm v s + laurentNorm v t,
    fun i ↦ by rw [coeff_add]; exact (v.add_le _ _).trans (add_le_add (h.le i) (g.le i))⟩
theorem sub (h : LaurentBounded v s) (g : LaurentBounded v t) :
    LaurentBounded v (s - t) := by rw [sub_eq_add_neg]; exact h.add g.neg
theorem mul (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    LaurentBounded v (s * t) :=
  ⟨_, Gauss.coeff_mul_le hv h.le g.le⟩
theorem norm_add (h : LaurentBounded v s) (g : LaurentBounded v t) (hv : IsNonarchimedean v) :
    laurentNorm v (s + t) ≤ max (laurentNorm v s) (laurentNorm v t) := by
  refine ciSup_le fun i ↦ ?_
  rw [coeff_add]
  exact (hv _ _).trans (max_le_max (h.le i) (g.le i))
end LaurentBounded
namespace Gauss
open PowerSeries Filter Topology
variable {f g : k⟦X⟧} {R S T : ℝ}
private theorem trunc_norm_le (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (n : ℕ) :
    Polynomial.gaussNorm v 1 (trunc n f) ≤ R := by
  refine (gaussNorm_le_iff v).mpr fun i ↦ ?_
  rw [coeff_trunc]
  split
  · exact hf _
  · rw [map_zero]; exact (v.nonneg _).trans (hf i)
theorem powerSeries_cross (hv : IsNonarchimedean v)
    (hf : ∀ n, v (PowerSeries.coeff n f) ≤ R) (hg : ∀ n, v (PowerSeries.coeff n g) ≤ S)
    (h : ∀ n, v (PowerSeries.coeff n (f * g)) ≤ T) (i j : ℕ) :
    v (PowerSeries.coeff i f) * v (PowerSeries.coeff j g) ≤ T := by
  suffices ∀ r : ℝ, 0 < r → r < 1 →
      v (PowerSeries.coeff i f) * r ^ i * (v (PowerSeries.coeff j g) * r ^ j) ≤ T by
    have idt : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [one_pow, mul_one] using le_of_tendsto
      (((idt.pow i).const_mul _).mul ((idt.pow j).const_mul _))
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).mono (fun r hr ↦ this r hr.1 hr.2))
  intro r hr hr1
  have hT := (v.nonneg _).trans (h 0)
  have hR := (v.nonneg _).trans (hf 0)
  have hRS := mul_nonneg hR ((v.nonneg _).trans (hg 0))
  have ht : Tendsto (fun n : ℕ ↦ max T (R * S * r ^ n)) atTop (𝓝 T) := by
    simpa only [mul_zero, max_eq_left hT] using
      (tendsto_const_nhds (x := T)).max
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (R * S))
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  have hf' := (trunc n f).le_gaussNorm v hr.le i
  have hg' := (trunc n g).le_gaussNorm v hr.le j
  rw [coeff_trunc, if_pos hi] at hf'
  rw [coeff_trunc, if_pos hj] at hg'
  apply le_trans (mul_le_mul hf' hg'
    (mul_nonneg (v.nonneg _) (pow_nonneg hr.le _)) (Polynomial.gaussNorm_nonneg _ _ hr.le))
  rw [← Polynomial.gaussNorm_mul hv hr]
  obtain ⟨d, hd⟩ := (trunc n f * trunc n g).exists_eq_gaussNorm v r
  rw [hd]
  rcases lt_or_ge d n with hlo | hhi
  · apply le_max_of_le_left
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul,
      ← coeff_mul_eq_coeff_trunc_mul_trunc _ _ hlo]
    exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hr.le hr1.le)).trans (h d)
  · apply le_max_of_le_right
    refine mul_le_mul ((gaussNorm_le_iff v).mp ?_ d)
      (pow_le_pow_of_le_one hr.le hr1.le hhi) (pow_nonneg hr.le _) hRS
    rw [Polynomial.gaussNorm_mul hv zero_lt_one]
    exact mul_le_mul (trunc_norm_le hf _) (trunc_norm_le hg _)
      (Polynomial.gaussNorm_nonneg _ _ zero_le_one) hR
private theorem le_mul_coe (hv : IsNonarchimedean v)
    (hf : LaurentBounded v (f : k⸨X⸩)) (hg : LaurentBounded v (g : k⸨X⸩)) :
    laurentNorm v (f : k⸨X⸩) * laurentNorm v (g : k⸨X⸩) ≤
      laurentNorm v ((f : k⸨X⸩) * (g : k⸨X⸩)) := by
  have h := (hf.mul hg hv).le
  rw [← PowerSeries.coe_mul] at h ⊢
  have hfg := (coeff_coe_le_iff _).mp h
  have hf' := (coeff_coe_le_iff _).mp hf.le
  have hg' := (coeff_coe_le_iff _).mp hg.le
  rw [hg.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.mul_iSup_of_nonneg hf.nonneg]
  refine ciSup_le fun j ↦ ?_
  rw [hf.norm_coe, PowerSeries.gaussNorm_eq]
  simp only [one_pow, mul_one]
  rw [Real.iSup_mul_of_nonneg (v.nonneg _)]
  exact ciSup_le fun i ↦ powerSeries_cross hv hf' hg' hfg i j
end Gauss
theorem LaurentBounded.norm_mul (h : LaurentBounded v s) (g : LaurentBounded v t)
    (hv : IsNonarchimedean v) :
    laurentNorm v (s * t) = laurentNorm v s * laurentNorm v t := by
  refine le_antisymm (ciSup_le (Gauss.coeff_mul_le hv h.le g.le)) ?_
  obtain ⟨a, ha⟩ := (LaurentSeries.hasOrder_order s).exists_single_mul_eq
  obtain ⟨b, hb⟩ := (LaurentSeries.hasOrder_order t).exists_single_mul_eq
  rw [← ha, laurentBounded_single_mul_iff] at h
  rw [← hb, laurentBounded_single_mul_iff] at g
  rw [← ha, ← hb, laurentNorm_single_mul, laurentNorm_single_mul,
    mul_mul_mul_comm, single_mul_single, mul_one, laurentNorm_single_mul]
  exact Gauss.le_mul_coe hv h g
namespace Gauss
variable (v) (hv : IsNonarchimedean v)
def boundedLaurent : Subalgebra k k⸨X⸩ where
  carrier := {s | LaurentBounded v s}
  algebraMap_mem' := LaurentBounded.algebraMap v
  add_mem' := LaurentBounded.add
  mul_mem' h g := LaurentBounded.mul h g hv
theorem mem_boundedLaurent : s ∈ boundedLaurent v hv ↔ LaurentBounded v s := Iff.rfl
def boundedAbs : AbsoluteValue (boundedLaurent v hv) ℝ where
  toFun s := laurentNorm v s
  map_mul' s t := LaurentBounded.norm_mul s.prop t.prop hv
  nonneg' s := LaurentBounded.nonneg s.prop
  eq_zero' s := (LaurentBounded.norm_zero_iff s.prop).trans
    (show (s : k⸨X⸩) = 0 ↔ s = 0 by simp)
  add_le' s t := (LaurentBounded.norm_add s.prop t.prop hv).trans
    (max_le_add_of_nonneg (LaurentBounded.nonneg s.prop) (LaurentBounded.nonneg t.prop))
theorem boundedAbs_nonarch : IsNonarchimedean (boundedAbs v hv) :=
  fun s t ↦ LaurentBounded.norm_add s.prop t.prop hv
end Gauss
variable {Ω : Type*} [NormedField Ω]
def IsLaurentGauss (v : AbsoluteValue k ℝ) (σ : k⸨X⸩ →+* Ω) : Prop :=
  ∀ ⦃s⦄, LaurentBounded v s → ‖σ s‖ = laurentNorm v s
theorem Gauss.exists_laurent [CharZero k] (v : AbsoluteValue k ℝ)
    (hv : IsNonarchimedean v) :
    ∃ (Ω : Type u) (_ : NontriviallyNormedField Ω) (_ : IsUltrametricDist Ω)
      (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (σ : k⸨X⸩ →+* Ω),
      IsLaurentGauss v σ := by
  obtain ⟨w, hw, he⟩ := Gauss.exists_abs_extension (Gauss.boundedLaurent v hv).val.toRingHom
    Subtype.val_injective _ (Gauss.boundedAbs_nonarch v hv)
  obtain ⟨Ω, n, u, c, a, σ, hσ⟩ := Gauss.exists_algClosed w hw
  exact ⟨Ω, n, u, c, a, σ, fun s hs ↦ (hσ s).trans (he ⟨s, hs⟩)⟩
theorem Gauss.laurent_X :
    algebraMap k[X] k⸨X⸩ Polynomial.X = single 1 1 := by
  change ofPowerSeries ℤ k ((Polynomial.X : k[X]) : k⟦X⟧) = _
  rw [Polynomial.coe_X, PowerSeries.coe_X]
theorem Gauss.map_laurent_poly {R : Type*} [CommSemiring R]
    (σ : k⸨X⸩ →+* R) (p : k[X]) :
    σ (algebraMap k[X] k⸨X⸩ p) =
      p.eval₂ (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  suffices σ.comp (algebraMap k[X] k⸨X⸩) =
    Polynomial.eval₂RingHom (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1))
    from DFunLike.congr_fun this p
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp
  · rw [RingHom.comp_apply, Gauss.laurent_X]
    simp
theorem laurentBounded_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    LaurentBounded v (algebraMap k[X] k⸨X⸩ p) := by
  refine (laurentBounded_coe_iff (p : k⟦X⟧)).mpr ⟨p.gaussNorm v 1, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _
theorem laurentNorm_poly (v : AbsoluteValue k ℝ) (p : k[X]) :
    laurentNorm v (algebraMap k[X] k⸨X⸩ p) = p.gaussNorm v 1 :=
  (LaurentBounded.norm_coe (p : k⟦X⟧) (laurentBounded_poly v p)).trans
    (p.gaussNorm_coe_powerSeries v zero_le_one)
namespace IsLaurentGauss
variable {σ : k⸨X⸩ →+* Ω} (h : IsLaurentGauss v σ)
include h
theorem norm_le_iff (hs : LaurentBounded v s) {R : ℝ} :
    ‖σ s‖ ≤ R ↔ ∀ i, v (s.coeff i) ≤ R := by rw [h hs, hs.norm_le_iff]
theorem norm_le {R : ℝ} (hs : ∀ i, v (s.coeff i) ≤ R) : ‖σ s‖ ≤ R :=
  (h.norm_le_iff ⟨_, hs⟩).mpr hs
theorem coeff_le (hs : LaurentBounded v s) (i : ℤ) : v (s.coeff i) ≤ ‖σ s‖ :=
  (h.norm_le_iff hs).mp le_rfl i
theorem norm_coe_le_iff (f : k⟦X⟧) (hf : ∃ R, ∀ n, v (PowerSeries.coeff n f) ≤ R) {R : ℝ} :
    ‖σ (f : k⸨X⸩)‖ ≤ R ↔ ∀ n, v (PowerSeries.coeff n f) ≤ R := by
  rw [h.norm_le_iff ((laurentBounded_coe_iff f).mpr hf), coeff_coe_le_iff]
theorem norm_single (i : ℤ) (a : k) : ‖σ (single i a)‖ = v a := by
  rw [h (LaurentBounded.single _ _ _), laurentNorm_single]
theorem norm_C (a : k) : ‖σ (C a)‖ = v a := h.norm_single 0 a
theorem norm_algebraMap (a : k) : ‖σ (algebraMap k k⸨X⸩ a)‖ = v a := h.norm_C a
theorem norm_poly (p : k[X]) :
    ‖σ (algebraMap k[X] k⸨X⸩ p)‖ = p.gaussNorm v 1 := by
  rw [h (laurentBounded_poly _ _), laurentNorm_poly]
theorem isGauss : IsGauss (σ.comp (algebraMap k k⸨X⸩)) (σ (single 1 1)) := by
  refine ⟨by rw [h.norm_single, map_one], fun f i ↦ ?_⟩
  rw [RingHom.comp_apply, h.norm_algebraMap, ← Gauss.map_laurent_poly, h.norm_poly]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl _
theorem map {Ω' : Type*} [NormedField Ω'] (φ : Ω →+* Ω')
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) : IsLaurentGauss v (φ.comp σ) :=
  fun _ hs ↦ (hφ _).trans (h hs)
end IsLaurentGauss
section Change
variable {k' : Type*} [Field k'] {w : AbsoluteValue k' ℝ}
variable (φ : k⸨X⸩ →+* k'⸨X⸩)
variable (he : ∀ (s : k⸨X⸩) (R : ℝ),
  (∀ i, w ((φ s).coeff i) ≤ R) ↔ ∀ i, v (s.coeff i) ≤ R)
include he in
theorem laurentBounded_map_iff :
    LaurentBounded w (φ s) ↔ LaurentBounded v s :=
  exists_congr (he s)
include he in
theorem IsLaurentGauss.comp {σ : k'⸨X⸩ →+* Ω} (h : IsLaurentGauss w σ) :
    IsLaurentGauss v (σ.comp φ) :=
  fun s hs ↦ eq_of_forall_ge_iff fun _ ↦ by
    rw [RingHom.comp_apply, h.norm_le_iff ((laurentBounded_map_iff φ he).mpr hs), he,
      hs.norm_le_iff]
open LaurentSeries
theorem IsLaurentGauss.restrict {σ : k'⸨X⸩ →+* Ω} (h : IsLaurentGauss w σ)
    (j : k →+* k') (hj : ∀ a, w (j a) = v a) :
    IsLaurentGauss v (σ.comp (mapHom j)) :=
  h.comp _ (fun s R ↦ by simp only [coeff_mapHom, hj])
theorem laurentBounded_mapHom_iff (j : k →+* k') (hj : ∀ a, w (j a) = v a) :
    LaurentBounded w (mapHom j s) ↔ LaurentBounded v s := by
  simp only [LaurentBounded, coeff_mapHom, hj]
theorem Gauss.expand_le_iff (e : ℕ+) (s : k⸨X⸩) (R : ℝ) :
    (∀ i, v ((expand e s).coeff i) ≤ R) ↔ ∀ i, v (s.coeff i) ≤ R := by
  constructor
  · intro h i
    simpa using h (e * i)
  · intro h i
    rw [coeff_expand]
    split
    · exact h _
    · rw [map_zero]; exact (v.nonneg _).trans (h 0)
theorem laurentBounded_expand_iff (e : ℕ+) :
    LaurentBounded v (expand e s) ↔ LaurentBounded v s :=
  exists_congr (Gauss.expand_le_iff e s)
variable {σ : k⸨X⸩ →+* Ω}
theorem IsLaurentGauss.expand (h : IsLaurentGauss v σ) (e : ℕ+) :
    IsLaurentGauss v (σ.comp (expand e).toRingHom) :=
  h.comp _ (Gauss.expand_le_iff e)
theorem Gauss.coeff_rescale_le (u : kˣ) (hu : v u ≤ 1) {n : ℤ} (hn : HasOrder s n)
    {R : ℝ} (h : ∀ i, v (s.coeff i) ≤ R) (i : ℤ) :
    v ((rescale u s).coeff i) ≤ v u ^ n * R := by
  rw [coeff_rescale, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀]
  have hp : 0 < v u := v.pos u.ne_zero
  rcases lt_or_ge i n with hi | hi
  · rw [hn.coeff_eq_zero hi, map_zero, mul_zero]
    exact mul_nonneg (zpow_nonneg hp.le _) ((v.nonneg _).trans (h 0))
  · exact mul_le_mul (zpow_le_zpow_right_of_le_one₀ hp hu hi) (h i)
      (v.nonneg _) (zpow_nonneg hp.le _)
theorem LaurentBounded.rescale (h : LaurentBounded v s) (u : kˣ) (hu : v u ≤ 1) :
    LaurentBounded v (rescale u s) :=
  ⟨_, Gauss.coeff_rescale_le u hu (hasOrder_order s) h.le⟩
theorem IsLaurentGauss.rescale (h : IsLaurentGauss v σ) (u : kˣ) (hu : v u = 1) :
    IsLaurentGauss v (σ.comp (rescale u).toRingHom) := by
  apply h.comp
  intro s R
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_rescale,
    map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hu, one_zpow, one_mul]
end Change
end OAI361461
end
end
end
section
namespace OAI361461.Curves.Cover
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
open PowerSeries
namespace UltraDisk
section
noncomputable local instance _linst_75e7_etale_poly_1 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI361461.Curves.Line k} (A : OAI361461.Curves.Cover L), Algebra.Etale.{0, 0} (Polynomial.{0} k) A.carrier := @_root_.OAI361461.Curves.Cover.etale_poly
open scoped Polynomial
variable {F : Type} [Field F]
@[local simp] theorem rescale_C0 (s a : F) : rescale s (C a) = C a := by
  ext i
  by_cases h : i = 0 <;> simp [coeff_rescale, coeff_C, h]
@[local simp] theorem rescale_zero (s : F) (f : F⟦X⟧) :
    constantCoeff (rescale s f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul]
theorem rescale_id {τ : k →+* F} {y : F} (p : A.Fiber τ y)
    (t : F →+* F⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
    (hk : ∀ c, t (τ c) = C (τ c))
    {s : F} (hy : t y = C y + C s * X)
    (i : ℕ) (x : A) :
    coeff i (t (p.val x)) = s ^ i * p.val (A.hasse i x) := by
  rw [← coeff_taylor, ← coeff_rescale]
  suffices t.comp p.val.toRingHom = (rescale s).comp (A.taylor p.val).toRingHom from
    congrArg _ (DFunLike.congr_fun this x)
  refine Taylor.ext k[X] ?_ (fun _ => by simp [ht])
  apply DFunLike.congr_fun (f := (t.comp p.val.toRingHom).comp (algebraMap k[X] A))
    (g := ((rescale s).comp (A.taylor p.val).toRingHom).comp (algebraMap k[X] A))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [hk]
  · simp only [RingHom.comp_apply, ← t_eq, Sol.coe_toRingHom]
    have h : p.val A.t = y := p.property
    rw [h, hy, taylor_t, p.property]
    simp [rescale_X]
end
variable {g : ℕ} (hg : A.SplittingBudget g)
section Field
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  {τ : k →+* K} {s y : K}
  (t : K →+* K⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
  (hb : ∀ i a, ‖coeff i (t a)‖ ≤ ‖a‖)
  (hk : ∀ c, t (τ c) = C (τ c))
  (hy : t y = C y + C s * X)
include ht hb hk hy
theorem field_aux
    {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
    [FiniteDimensional K F] (d : Module.finrank K F ∣ g)
    (p : A.FiberOver τ y F) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  obtain ⟨f,hf,he,h⟩ := Ultrametric.lift_norm t ht hb d
  have b := h i (p.val x)
  rw [rescale_id p f hf _ (s := algebraMap K F s)] at b
  · simpa only [mul_pow, norm_mul, norm_pow, norm_algebraMap',
      ← map_natCast (algebraMap K F) g, mul_comm, mul_left_comm, mul_assoc] using b
  · simp [he,hy]
  · intro c
    rw [RingHom.comp_apply, he, hk]
    simp
include hg in
theorem field_bound (hd : L.d.eval₂ τ y ≠ 0)
    {E : Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E] [IsAlgClosed E]
    (p : A.FiberOver τ y E) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  have d : Module.finrank K (A.fiberField τ y E) ∣ g := by
    rcases hg with ⟨T,h,hT,rfl⟩ | rfl
    · exact h.finrank_fiberField_dvd τ y E hT hd
    · exact A.finrank_fiberField_dvd_factorial ..
  exact field_aux t ht hb hk hy d (lowerFiberOver p) i x
end Field
variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
open DiskEstimates
include hg hd
include hR in
theorem cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * (R * ‖(g : Ω)‖ ^ 2) ^ i ≤ M := by
  rw [coeff_taylor]
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne_zero)
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul
      ((Filter.tendsto_id.mul_const _).pow _)) tendsto_const_nhds
  apply (frequently_norm Ω hR).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  obtain ⟨K,_,_,_,σ,z,hz,hσ,hden⟩ := Gauss.exists_completedGauss
    (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs (NormedField.exists_one_lt_norm Ω)
  change ∀ a, ‖σ a‖ = ‖a‖ at hσ
  let y := σ c + σ s * z
  have hk := ReadsDisk.scaled (ι := ι) hσ hz c hs
  have : CharZero K := charZero_of_injective_ringHom σ.injective
  obtain ⟨E,_,_,_,_,_,-⟩ := Gauss.exists_closure K
  have he : ReadsDisk ι c ‖s‖ ((algebraMap K E).comp (σ.comp ι)) (algebraMap K E y) := by
    rw [show y = _ from rfl, map_add, map_mul]
    exact ReadsDisk.scaled (by simp [hσ]) (hz.map _ (norm_algebraMap' E)) c hs
  have ht : 0 < (‖s‖ * ‖(g : Ω)‖ ^ 2) ^ i := by positivity
  refine (le_div_iff₀ ht).mp
    ((he.bound_iff hs' hd _ (div_nonneg hM ht.le)).mpr ?_ p.val (by simp [p.property]))
  intro q
  rw [le_div_iff₀ ht]
  refine le_trans ?_ ((he.bound_iff hs' hd _ hM).mp
    (fun p hp => h p (hp.trans_lt hs')) q)
  obtain ⟨t,h0,hb,hk',hz'⟩ := hz.exists_taylor hden
  rw [← hσ s, ← hσ (g : Ω), map_natCast]
  apply field_bound hg t h0 hb (fun a => hk' (ι a)) _ (hk.ne L.ne) q
  simp only [map_add, map_mul, hk', hz']
  ring
include hR
open scoped LaurentSeries
theorem exact_iff {s : Ω} (hs : 0 < ‖s‖) (hr : ‖s‖ ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c ‖s‖ x ≤ M ↔
      ∀ (p : A.Fiber ι c) (i : ℕ), ‖coeff i (A.taylor p.val x)‖ * ‖s‖ ^ i ≤ M := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  obtain ⟨E,_,_,_,_,σ,hσ⟩ :=
    Gauss.exists_laurent (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs
  let f := σ.comp (HahnSeries.ofPowerSeries ℤ Ω)
  let τ := σ.comp (algebraMap Ω Ω⸨X⸩)
  let y := σ (HahnSeries.single 1 1)
  have hX : f X = y := by simp [f,y,HahnSeries.ofPowerSeries_X]
  have hC (a : Ω) : f (C a) = τ a := by
    dsimp only [f, RingHom.comp_apply]
    rw [HahnSeries.ofPowerSeries_C]
    rfl
  have hy : IsGauss τ y := hσ.isGauss
  have read := ReadsDisk.scaled (ι := ι) hσ.norm_algebraMap hy c hs
  let lift (p : A.Fiber ι c) : A.Fiber (τ.comp ι) (τ c + τ s * y) :=
    ⟨⟨f.comp ((rescale s).comp (A.taylor p.val).toRingHom), by simp [rescale_C0,hC]⟩,
      by
        change f (rescale s (A.taylor p.val A.t)) = _
        simp [p.property,rescale_C0,rescale_X,hC,hX]⟩
  have inj : Function.Injective f := σ.injective.comp HahnSeries.ofPowerSeries_injective
  have hlift : A.IsSplitting lift := by
    refine .of_injective (read.ne L.ne) ?_ (A.card_fiber (hd _ (by simpa)))
    intro p q h
    refine Subtype.ext (DFunLike.ext _ _ (fun a => ?_))
    have he : rescale s (A.taylor p.val a) = rescale s (A.taylor q.val a) :=
      inj (DFunLike.congr_fun (congrArg Subtype.val h) a)
    simpa [rescale_zero] using congrArg constantCoeff he
  rw [read.spectral_split hlift hx hM]
  refine forall_congr' fun p => ?_
  have hb (i : ℕ) :
      ‖coeff i (rescale s (A.taylor p.val x))‖ ≤ A.spectralAt ι c R x := by
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm]
    refine le_trans ?_ (cauchy hg hR hd (spectralAt_nonneg ..)
      (fun p hp => le_spectralAt hx p hp.le) p i)
    gcongr
  simpa [coeff_rescale, mul_comm] using!
    hσ.norm_coe_le_iff (rescale s (A.taylor p.val x)) ⟨_,hb⟩ (R := M)
theorem coeff_le {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ A.spectralAt ι c S x := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (Filter.tendsto_id.pow i)) tendsto_const_nhds
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  exact (exact_iff hg hR hd hs (hs'.le.trans hle) hx
    (spectralAt_nonneg ..)).mp (spectralAt_mono hx hs'.le) p i
theorem window {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ M) :
    A.spectralAt ι c S x ≤ M := by
  rw [← show M * (S/S)^n = M by simp [hS.ne']]
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div Filter.tendsto_id hS.ne').pow n))
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  let q := S / ‖s‖
  have hq : 1 < q := (one_lt_div hs).mpr hs'
  have hqp := zero_lt_one.trans hq
  let m := A.spectralAt ι c ‖s‖ x
  have radial : A.spectralAt ι c S x ≤ m * q ^ n :=
    (A.spectralBounds_ultra ι).radial hx c hs hs'.le
  suffices m ≤ M from radial.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hqp.le _))
  have hm : m ≤ max M (m / q) := by
    refine (exact_iff hg hR hd hs (hs'.le.trans hle) hx.1
      (hM.trans (le_max_left ..))).mpr ?_
    intro p i
    by_cases hi : i ≤ n
    · refine le_max_of_le_left (le_trans ?_ (h p i hi))
      gcongr
    · refine le_max_of_le_right ((le_div_iff₀ hqp).mpr ?_)
      rw [← mul_le_mul_iff_left₀ (pow_pos hqp n), mul_assoc, ← pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
        (show n+1 ≤ i by omega)) (by positivity))
      rw [mul_assoc, ← mul_pow, show ‖s‖ * q = S from mul_div_cancel₀ _ hs.ne']
      exact (coeff_le hg hR hd hS hle hx.1 p i).trans radial
  by_contra! ht
  exact not_lt_of_ge hm (max_lt ht
    ((div_lt_iff₀ hqp).mpr (lt_mul_of_one_lt_right (hM.trans_lt ht) hq)))
end UltraDisk
theorem ultraDiskBounds
    [CharZero k]
    {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
    {c : Ω} {R : ℝ} (hR : 0 < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1) := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hg0 := norm_pos_iff.mpr (Nat.cast_ne_zero (R := Ω) |>.mpr hg.ne_zero)
  have hS := mul_pos hR (pow_pos hg0 2)
  exact
    { cauchy := UltraDisk.cauchy hg hR hd
      coeff_le := UltraDisk.coeff_le hg hR hd hS le_rfl
      window := fun hx _ hM h => (UltraDisk.window hg hR hd hS le_rfl hx hM h).trans
        (one_mul _).symm.le }
section
variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
include hR hd
omit [CharZero k] in
theorem exists_bound_ultra (x : A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hc := hd c (by simpa)
  have hpos := pow_pos (norm_pos_iff.mpr hc) n
  refine ⟨A.spectralAt ι c R (L.d^n • x) / ‖L.d.eval₂ ι c‖ ^ n,
    div_nonneg (spectralAt_nonneg ..) hpos.le, fun p hp => ?_⟩
  rw [le_div_iff₀' hpos]
  simp_rw [← Polynomial.eval_map] at hd
  rw [← Polynomial.eval_map,
    ← DiskEstimates.norm_eval_eq (IsAlgClosed.splits _) hd hp,
    Polynomial.eval_map, ← norm_pow_poly_smul]
  exact le_spectralAt hn p hp.le
variable {g : ℕ} (hg : A.SplittingBudget g)
include hg
theorem exists_diskMatch [CompleteSpace Ω]
    (p : A.Fiber ι c) {y : Ω} (hy : ‖y - c‖ < R * ‖(g : Ω)‖ ^ 2) :
    ∃ q : A.Fiber ι y, A.DiskMatch p q := by
  let P := (rescale (y-c)).comp (A.taylor p.val).toRingHom
  have hc (a : k) : P (algebraMap k A a) = C (ι a) := by
    simp [P,UltraDisk.rescale_C0]
  have hi (x : A) (i : ℕ) :
      coeff i (P x) = coeff i (A.taylor p.val x) * (y-c)^i := by
    simp [P, coeff_rescale, mul_comm]
  have sum (x : A) : Summable (fun i => ‖coeff i (P x)‖) := by
    obtain ⟨M,hM,h⟩ := exists_bound_ultra hR hd x
    have hpos := (norm_nonneg _).trans_lt hy
    refine ((summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg _) hpos.le) ((div_lt_one hpos).mpr hy)).mul_left M).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_
    intro i
    rw [hi, norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_comm M,
      mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hpos i)).mpr
      ((A.ultraDiskBounds ι hg hR hd).cauchy hM h p i)) (by positivity)
  let q : A.Pt ι :=
    { toFun := fun x => ∑' i, coeff i (P x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add]
        exact (sum x).of_norm.tsum_add (sum y).of_norm
      map_one' := by simp [coeff_one]
      map_mul' := fun x y => by
        simp_rw [map_mul, coeff_mul]
        exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (sum x) (sum y)).symm
      commutes' := fun a => by simp [hc,coeff_C] }
  have zq : A.z q = y := by
    change ∑' i, coeff i (P A.t) = y
    rw [tsum_eq_sum (s := {0,1})]
    · simp [hi,p.property]
    · intro i h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [hi,coeff_C,coeff_X,h]
  refine ⟨⟨q,zq⟩,fun a => ?_⟩
  simp_rw [← hi]
  exact (sum a).of_norm.hasSum
end
theorem DiskKit.assemblyStep : DiskKit := by
  constructor
  intro k _ _ L K _ _ Ω _ _ _ _ _ A ρ T σ hs hT hg x y R hy hd
  have hR : 0 < R := (norm_nonneg _).trans_lt hy
  have : CharZero K := charZero_of_injective_ringHom ρ.injective
  let u := A.change ρ
  have hd' (z : Ω) (hz : ‖z - σ x‖ < R) : (L.map ρ).d.eval₂ σ z ≠ 0 := by
    rw [u.line.eval₂_d]
    exact hd z hz
  have matchOne (p : A.Fiber ρ x) :
      ∃ q : A.Fiber ρ y, A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ q) := by
    obtain ⟨r, hr⟩ := exists_diskMatch hR hd' (hs.budget hT)
      ((u.fiber σ _).symm (A.pushFiber σ p)) (y := σ y) (by simpa [hg] using hy)
    obtain ⟨q,hq⟩ := (A.bijective_pushFiber σ).2 (u.fiber σ _ r)
    refine ⟨q,?_⟩
    rw [hq]
    simpa using hr.change u
  choose f hf using matchOne
  have hinj : Function.Injective f := by
    intro p q h
    have e := (hf p).symm
    rw [h] at e
    exact A.injective_pushFiber σ (e.unique (hf q).symm)
  have card (z : K) (hz : ‖σ z - σ x‖ < R) : Fintype.card (A.Fiber ρ z) = A.deg := by
    apply A.card_fiber
    have h := hd _ hz
    rw [← Polynomial.hom_eval₂] at h
    simpa using h
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, (card x (by simpa)).trans (card y hy).symm⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩
end OAI361461.Curves.Cover
end
section
namespace OAI361461.Curves.Cover
open Metric Filter PowerSeries
open scoped Topology
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
    {ι : k →+* ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ z, ‖z - c‖ < R → L.d.eval₂ ι z ≠ 0)
include hR hd
private theorem diskBranch {z : ℂ} (hz : z ∈ ball c R)
    (p : A.Pt ι) (hp : A.z p = z) :
    ∃ s : ℂ → A.Pt ι,
      s z = p ∧ (∀ w ∈ ball c R, A.z (s w) = w) ∧
      ∀ x : A, DifferentiableOn ℂ (fun w => s w x) (ball c R) ∧
        taylorSeries c (fun w => s w x) = A.taylor (s c) x := by
  classical
  let f : C(ball c R, U (L.poles ι)) :=
    ⟨fun w => ⟨w.1, mt (L.mem_poles ..).mp (hd _ (mem_ball_iff_norm.mp w.2))⟩, by fun_prop⟩
  let := (convex_ball c R).contractibleSpace ⟨_, hz⟩
  let := (convex_ball c R).locallyPathConnectedSpace
  obtain ⟨F, hp', hF⟩ := ((A.isCoveringMap ι).existsUnique_continuousMap_lifts
    f ⟨z, hz⟩ p (Subtype.ext hp)).exists
  let s (w : ℂ) := if h : w ∈ ball c R then F ⟨w,h⟩ else p
  have he : (ball c R).domRestrict s = F := by
    funext w; exact dif_pos w.2
  have hcont : ContinuousOn s (ball c R) := by
    rw [continuousOn_iff_continuous_domRestrict, he]
    exact F.continuous
  have hs (w) (hw : w ∈ ball c R) : A.z (s w) = w := by
    simp only [s, dif_pos hw]
    exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
  have hn (w) (hw : w ∈ ball c R) : A.z ∘ s =ᶠ[𝓝 w] id :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) (fun v hv => hs v hv)
  have ha (x : A) : AnalyticOnNhd ℂ (fun w => s w x) (ball c R) := fun w hw =>
    A.analyticAt_eval (hcont.continuousAt (isOpen_ball.mem_nhds hw))
      (analyticAt_id.congr (hn w hw).symm) x
  have hc := mem_ball_self (x:=c) hR
  exact ⟨s, by simpa only [s, dif_pos hz], hs, fun x => ⟨(ha x).differentiableOn,
    A.taylorSeries_eq_taylor (p := s) (hn c hc) (fun x => ha x _ hc) x⟩⟩
private theorem cauchy_complex {x : A} {M : ℝ}
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ M := by
  obtain ⟨s,hsc,hs,ha⟩ := diskBranch hR hd (mem_ball_self hR) p.val p.property
  rw [← hsc, ← (ha x).2]
  have ht : Tendsto (fun r => r ^ i) (𝓝[<] R) (𝓝 (R ^ i)) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.pow i)
  refine le_of_tendsto (tendsto_const_nhds.mul ht) ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  rw [← le_div_iff₀ (pow_pos hr.1 i)]
  refine norm_coeff_taylorSeries_le hr.1 (DifferentiableOn.diffContOnCl
    ((ha x).1.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr.2)))) ?_ i
  intro z hz
  have hz' := closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)
  exact h (s z) (by rw [hs z hz']; exact mem_ball_iff_norm.mp hz')
private theorem coeff_le_complex {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.1 x)‖ * R ^ i ≤ A.spectralAt ι c R x :=
  cauchy_complex hR hd (fun q hq => le_spectralAt hx q hq.le) p i
private theorem disk_complex [CharZero k] :
    A.DiskBounds ι c R R (R / 4) (fun n => 2 * (n+1 : ℝ)) := by
  refine ⟨fun _ => cauchy_complex hR hd, coeff_le_complex hR hd, ?_⟩
  intro n x hx M hM hj
  let S := A.spectralAt ι c (R/4) x
  have hS : 0 ≤ S := spectralAt_nonneg ..
  suffices S ≤ S / 3 + (n+1 : ℝ) * M by
    change S ≤ _
    linarith
  have h4 : R / 4 < R := by linarith
  have hg := (A.spectralBounds_complex ι).radial hx c (by positivity) h4.le
  rw [show R / (R/4) = 4 by field_simp] at hg
  refine spectralAt_le (by positivity) fun p hp => ?_
  have hz := mem_ball_iff_norm.mpr (hp.trans_lt h4)
  obtain ⟨s,hsp,hs,ha⟩ := diskBranch hR hd hz p rfl
  have ht := hasSum_taylorSeries (ha x).1 hz
  rw [(ha x).2, hsp] at ht
  let q : A.Fiber ι c := ⟨s c, hs c (mem_ball_self hR)⟩
  let f (i : ℕ) := coeff i (A.taylor q.1 x) * (A.z p - c)^i
  change HasSum f (p x) at ht
  have hf (i : ℕ) : ‖f i‖ ≤ ‖coeff i (A.taylor q.1 x)‖ * (R/4)^i := by
    simp only [f, norm_mul, norm_pow]
    gcongr
  refine (norm_le_norm_sub_add (p x) (∑ i ∈ Finset.range (n+1), f i)).trans
    (add_le_add ?_ ?_)
  ·
    have high (i : ℕ) : ‖f (i + (n+1))‖ ≤ S / 4 * (1/4)^i := by
      refine (hf _).trans ?_
      rw [div_pow, ← mul_div_assoc]
      have hb := (coeff_le_complex hR hd hx.1 q (i + (n+1))).trans hg
      refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
      change S * 4^n / _ ≤ _
      apply le_of_eq
      rw [pow_add, pow_succ, div_pow, one_pow]; field_simp
    have geom : HasSum (fun i => S / 4 * (1/4)^i) (S/3) := by
      convert! (hasSum_geometric_of_lt_one (r := 1/4) (by norm_num)
        (by norm_num)).mul_left (S/4) using 1
      ring
    exact ((hasSum_nat_add_iff' (n+1)).mpr ht).norm_le_of_bounded geom high
  · simpa using norm_sum_le_of_le (Finset.range (n+1))
      (fun i hi => (hf i).trans (hj q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
omit hR hd
theorem SpectralKit.assemblyStep : SpectralKit where
  complex := spectralBounds_complex
  finite := spectralBounds_ultra
  gauss := gauss_iff
  diskComplex _ _ _ _ hr h := disk_complex hr h
  diskFinite := ultraDiskBounds
end OAI361461.Curves.Cover
end
section
noncomputable section
namespace OAI361461.Curves.Cover.WindowProof
open Arith Real
variable {L : Line qbar} {g : ℕ} {c : qbar} {v : Emb qbar} {E : ℝ}
structure Enough (L : Line qbar) (g : ℕ) (c : qbar) (v : Emb qbar) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  arch : v.base = none → 4 ≤ exp E
  center : v.abv c ≤ exp E
  puncture : ∀ w ∈ L.d.roots, v.abv w ≤ exp E
  gap : ∀ w ∈ L.d.roots, exp (-E) ≤ v.abv (c - w)
  lead : exp (-E) ≤ v.abv L.d.leadingCoeff
  degree : exp (-E) ≤ v.abv g
def K (L : Line qbar) : ℝ := 7 + 2 * L.d.natDegree
lemma K_ge (L : Line qbar) : 7 ≤ K L := by unfold K; simp
namespace Enough
variable (h : Enough L g c v E)
include h
theorem scale (x : ℝ) (hx : x ≤ 7) : x * E ≤ K L * E :=
  mul_le_mul_of_nonneg_right (hx.trans (K_ge L)) h.nonneg
theorem loss_nonneg : 0 ≤ K L * E :=
  (zero_mul E).symm.le.trans (h.scale 0 (by norm_num))
theorem add (x y : closureAt v.base) :
    ‖x + y‖ ≤ exp E * max ‖x‖ ‖y‖ := by
  by_cases hv : v.base = none
  · exact (norm_add_le ..).trans (((add_le_add (le_max_left ..) (le_max_right ..)).trans_eq
      (two_mul _).symm).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 4).trans (h.arch hv)) (by positivity)))
  · have := closureAt.isUltrametricDist hv
    exact (IsUltrametricDist.norm_add_le_max ..).trans (le_mul_of_one_le_left
      (by positivity) (one_le_exp h.nonneg))
theorem close (t : qbar) (ht : v.abv t ≤ exp E)
    {z : closureAt v.base} (hz : ‖z - v.hom t‖ ≤ 1) :
    ‖z‖ ≤ exp (2*E) := by
  rw [two_mul, exp_add, ← sub_add_cancel z (v.hom t)]
  exact (h.add ..).trans (mul_le_mul_of_nonneg_left
    (max_le (hz.trans (one_le_exp h.nonneg)) ht) (exp_nonneg _))
theorem radius : exp (-(2*E)) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) h.nonneg))
open Polynomial in
theorem lower {z : closureAt v.base} (hz : ‖z - v.hom c‖ < exp (-(2*E))) :
    exp (-(K L * E)) ≤ ‖L.d.eval₂ v.hom z‖ := by
  have gap (w) (hw : w ∈ (L.d.map v.hom).roots) : exp (-(2*E)) ≤ dist z w := by
    rw [(IsAlgClosed.splits _).roots_map] at hw
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
    rw [dist_eq_norm]
    by_contra! he
    refine not_lt_of_ge (h.gap _ hu) ?_
    rw [← Emb.norm_hom, _root_.map_sub, ← sub_add_sub_cancel (v.hom c) z (v.hom u),
      show -E = E + -(2*E) by ring, exp_add]
    refine (h.add ..).trans_lt (mul_lt_mul_of_pos_left (max_lt ?_ he) (exp_pos _))
    rwa [norm_sub_rev]
  have hb := DiskEstimates.norm_eval_ge (IsAlgClosed.splits _) (exp_nonneg _) gap
  rw [eval_map, natDegree_map, leadingCoeff_map] at hb
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.lead
    (pow_nonneg (exp_nonneg _) _)).trans hb)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  unfold K; linarith only [h.nonneg]
variable {A : Cover L}
theorem disk [SpectralKit] (hg : A.SplittingBudget g) :
    ∃ S W loss,
      A.DiskBounds v.hom (v.hom c) (exp (-(2*E))) S W loss ∧
      exp (-(4*E)) ≤ W ∧ W ≤ 1 ∧ W ≤ S ∧
      ∀ n : ℕ, loss n ≤ exp ((n+1:ℝ)*E) := by
  have hd : ∀ z, ‖z - v.hom c‖ < exp (-(2*E)) → L.d.eval₂ v.hom z ≠ 0 :=
    fun _ hz => norm_pos_iff.mp ((exp_pos _).trans_le (h.lower hz))
  by_cases hv : v.base = none
  · have ha := h.arch hv
    obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    refine ⟨_, _, _, SpectralKit.diskComplex A σ (exp_pos _) hd, ?_,
      by linarith only [h.radius], by linarith [exp_pos (-(2*E))], fun n => ?_⟩
    · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      refine (mul_le_mul_of_nonneg_left ha (exp_nonneg _)).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith only [h.nonneg]
    · rw [add_mul, one_mul, add_comm _ E, exp_add, exp_nat_mul]
      have h2 : 2 ≤ exp E := by linarith only [ha]
      exact mul_le_mul h2
        ((show (n:ℝ)+1 ≤ 2^n by exact_mod_cast Nat.lt_two_pow_self).trans
          (pow_le_pow_left₀ (by norm_num) h2 n)) (by positivity) (exp_nonneg _)
  · have := closureAt.isUltrametricDist hv
    refine ⟨_, _, _, SpectralKit.diskFinite A v.hom hg (exp_pos _) hd, ?_, ?_, le_rfl,
      fun n => one_le_exp (mul_nonneg (by positivity) h.nonneg)⟩
    · have hm := h.degree
      rw [← Emb.norm_hom, map_natCast] at hm
      rw [show -(4*E) = -(2*E) + (-E + -E) by ring, exp_add, exp_add, ← sq]
      gcongr
    · exact (mul_le_of_le_one_left (by positivity) h.radius).trans (pow_le_one₀ (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one _ _))
variable {B : ℝ} (hs : A.SpectralBounds v.hom B)
include hs
theorem growth {n : ℕ} {x : A} (hx : x ∈ A.W n)
    {t : qbar} (ht : v.abv t ≤ exp E) (p : A.Pt v.hom)
    (hp : ‖A.z p - v.hom t‖ ≤ 1) :
    ‖p x‖ ≤ exp (((n : ℝ)+1) * (K L * E)) * A.spectral v.hom x := by
  rw [mul_comm]
  refine (hs.growth hx p).trans (mul_le_mul_of_nonneg_left ?_ (spectral_nonneg ..))
  refine (pow_le_pow_left₀ (by positivity)
    (max_le (one_le_exp h.loss_nonneg)
      ((h.close t ht hp).trans (exp_le_exp.mpr (h.scale 2 (by norm_num))))) n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) h.loss_nonneg
omit h hs in
lemma pay {l a x s y : ℝ} {i : ℕ} (hx : 0 ≤ x) (hs' : exp (-l) ≤ s)
    (hb : s ^ i * x ≤ exp (a * l) * y) :
    x ≤ exp ((a + i) * l) * y := by
  rw [add_comm a, add_mul, exp_add, mul_assoc, ← inv_mul_le_iff₀ (exp_pos _),
    ← exp_neg, ← mul_neg, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hs' i) hx).trans hb
open PowerSeries
omit h hs in
theorem abv_coeff (p : A.Fiber (.id _) c) (x : A) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) =
      ‖coeff i (A.taylor (A.pushFiber v.hom p).val x)‖ := by
  rw [coeff_taylor, coeff_taylor]
  rfl
theorem window' [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  obtain ⟨S,W,loss,d,lo,up,ws,loss_le⟩ := h.disk hg
  have pos := (exp_pos _).trans_le lo
  refine ⟨h.loss_nonneg, ?_, ?_, ?_⟩
  · intro n r x hx p i
    rw [abv_coeff, show (n:ℝ)+i+r+1 = n+1+r+i by ring]
    refine pay (norm_nonneg _) ((exp_le_exp.mpr (neg_le_neg
      (h.scale 4 (by norm_num)))).trans (lo.trans ws)) ?_
    rw [mul_comm]
    refine d.cauchy (mul_nonneg (exp_nonneg _) (spectral_nonneg ..)) (fun q hq => ?_)
      (A.pushFiber v.hom p) i
    refine pay (norm_nonneg _) (h.lower hq) ?_
    rw [← norm_pow_poly_smul]
    exact h.growth hs hx h.center q (hq.le.trans h.radius)
  · intro n x hx M hM hj
    have ht : A.spectralAt v.hom (v.hom c) W x ≤ loss n * M := by
      refine d.window hx hM fun p i hi => ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ pos.le up)).trans ?_
      obtain ⟨q,rfl⟩ := (A.bijective_pushFiber (ι:=.id _) v.hom).2 p
      exact (abv_coeff q x i).symm.le.trans (hj (q, ⟨i, by omega⟩))
    refine (hs.compare hx (c := v.hom c) pos (s := exp (6*E))
      (one_le_exp (mul_nonneg (by norm_num) h.nonneg)) ?_).trans ?_
    · intro z hz
      rw [sub_zero] at hz
      refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (exp_nonneg (6*E)))
      rw [← exp_add, show 6*E + -(4*E) = E+E by ring, exp_add, sub_eq_add_neg]
      refine (h.add ..).trans (mul_le_mul_of_nonneg_left
        (max_le (hz.trans (one_le_exp h.nonneg)) ?_) (exp_nonneg _))
      rw [norm_neg]
      exact h.center
    · rw [mul_comm, ← exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_right (loss_le _) hM)) (exp_nonneg _)).trans ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hM
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.scale 7 le_rfl) (by positivity))
      linarith only [h.nonneg]
  · intro n x hx z hz e he j hj p
    refine (he.initial_bound (σ := v.hom) hs hx.1 hj p).trans
      (spectralAt_le (mul_nonneg (exp_nonneg _) (spectral_nonneg ..))
        (h.growth hs hx (t := z.getD 0) ?_))
    cases z with
    | none => simpa using exp_nonneg E
    | some w => exact h.puncture w ((Polynomial.mem_roots L.ne).mpr (hz w rfl))
omit hs
theorem window [SpectralKit] (hg : A.SplittingBudget g) :
    A.Window c v (K L * E) := by
  by_cases hv : v.base = none
  · obtain ⟨base,σ⟩ := v
    change base = none at hv
    subst base
    exact h.window' (SpectralKit.complex A σ) hg
  · have := closureAt.isUltrametricDist hv
    exact h.window' (SpectralKit.finite ..) hg
end Enough
lemma floor_inv {x : qbar} (hx : x ≠ 0) (h : v.abv x⁻¹ ≤ exp E) :
    exp (-E) ≤ v.abv x := by
  rw [exp_neg]
  rw [map_inv₀] at h
  simpa using (inv_anti₀ (inv_pos.mpr (v.abv.pos hx)) h)
theorem degreeCost (g : ℕ) :
    ∃ f : Emb qbar → ℝ,
      Emb.Budget f (log (g + 2)) ∧ (∀ v, v.base = none → f v ≤ 0) ∧
      (g ≠ 0 → ∀ v, exp (-(f v)) ≤ v.abv g) := by
  let d (_ : Unit) := (g : qbar)⁻¹
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range d)).mono ?_, ?_, ?_⟩
  · change height _ ≤ _
    have h := height_intCast qbar (g:ℤ)
    simp only [Int.cast_natCast, Int.norm_natCast] at h
    rw [height_inv, h]
    exact log_le_log (by positivity) (max_le (by linarith) (by linarith))
  · intro v hv
    refine v.logsAff_le le_rfl fun _ => ?_
    have h : v.abv g = (g : ℝ) := by
      simpa using v.abv_intCast_of_base hv (g:ℤ)
    dsimp [d]
    rw [map_inv₀, h, exp_zero]
    cases g
    · norm_num
    · exact inv_le_one_of_one_le₀ (by simp)
  · exact fun hg v => floor_inv (by exact_mod_cast hg)
      (v.abv_le_exp_logsAff (Set.finite_range d) ())
theorem fixedCost (L : Line qbar) (Z : Finset qbar) :
    ∃ (b : ℝ) (f : Emb qbar → ℝ), 0 ≤ b ∧ Emb.Budget f b ∧
      (∀ v, v.base = none → f v ≤ b) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ (g : ℕ) v E, f v ≤ E → exp (-E) ≤ v.abv g →
        Enough L g c v E := by
  classical
  let P := L.d.roots.toFinset
  let d : Z ⊕ P ⊕ (Z × P) ⊕ Unit → qbar := Sum.elim Subtype.val
    (Sum.elim Subtype.val (Sum.elim
      (fun p => (p.1.val - p.2.val)⁻¹) (fun _ => L.d.leadingCoeff⁻¹)))
  have hd := Set.finite_range d
  have a : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hb := (Emb.budget_logsAff hd).add (Emb.budget_arch a)
  obtain ⟨s, _, hs⟩ := hb.light
  refine ⟨max _ (s none), _, le_max_of_le_left (add_nonneg (affineHeight_nonneg d) a),
    hb.mono (le_max_left ..), ?_, ?_⟩
  · exact fun v hv => le_max_of_le_right (((le_abs_self _).trans (hs v)).trans_eq
      (congrArg s hv))
  intro c hc hz g v E he hdeg
  have h (i) : v.abv (d i) ≤ exp E :=
    (v.abv_le_exp_logsAff hd i).trans (exp_le_exp.mpr
      ((le_add_of_nonneg_right (v.arch_nonneg a)).trans he))
  refine ⟨(hb.nonneg v).trans he, ?_, h (.inl ⟨c,hc⟩), fun w hw =>
    h (.inr (.inl ⟨w,Multiset.mem_toFinset.mpr hw⟩)), ?_, ?_, hdeg⟩
  · intro hv
    rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]
    simpa [Emb.arch,hv] using (le_add_of_nonneg_left (v.logsAff_nonneg hd)).trans he
  · intro w hw
    have ne : c ≠ w := fun e => hz (e.symm ▸ (Polynomial.mem_roots L.ne).mp hw)
    exact floor_inv (sub_ne_zero.mpr ne)
      (h (.inr (.inr (.inl (⟨c,hc⟩,⟨w,Multiset.mem_toFinset.mpr hw⟩)))))
  · exact floor_inv (Polynomial.leadingCoeff_ne_zero.mpr L.ne)
      (h (.inr (.inr (.inr ()))))
end OAI361461.Curves.Cover.WindowProof
namespace OAI361461.Curves.Cover
open WindowProof Real
theorem WindowKit.assemblyStep [SpectralKit] : WindowKit := by
  constructor
  intro L Z
  obtain ⟨b,f,b0,hf,fa,h⟩ := fixedCost L Z
  have K1 := (by norm_num : (1:ℝ) ≤ 7).trans (K_ge L)
  have K0 := zero_le_one.trans K1
  refine ⟨K L * (2*b+1), one_le_mul_of_one_le_of_one_le K1 (by linarith), fun g => ?_⟩
  obtain ⟨d,hd,da,dg⟩ := degreeCost g
  refine ⟨_, ((hf.add hd).mul K0).mono ?_, ?_, ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ K0
    have l : (1:ℝ) - (2:ℝ)⁻¹ ≤ log (g+2) :=
      (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans
        (log_le_log (by norm_num) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left l b0]
  · intro v hv
    exact mul_le_mul_of_nonneg_left
      ((add_le_add (fa v hv) (da v hv)).trans (by linarith)) K0
  · intro c hc hz A hg v
    exact (h c hc hz g v _ (le_add_of_nonneg_right (hd.nonneg v))
      ((exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left
        (hf.nonneg v)))).trans (dg hg.ne_zero v))).window hg
end OAI361461.Curves.Cover
end
end
section
open OAI361461.Curves.Cover
theorem OMAFold.Nb06da92e88e0.sol_H1 : OMAFold.Nb06da92e88e0.H1 := by
  haveI := SpectralKit.assemblyStep
  exact WindowKit.assemblyStep
end
end
section
section
section
noncomputable section
namespace OAI361461.Arith.Emb
open Real
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
namespace Budget
variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}
lemma mean_le (h : Budget f a) : mean K f ≤ a := h.cost
lemma cost_nonneg (h : Budget f a) : 0 ≤ a :=
  (mean_nonneg h.light h.nonneg).trans h.mean_le
lemma of_le (h : Budget f a) (hn : ∀ v, 0 ≤ g v) (hle : ∀ v, g v ≤ f v) :
    Budget g a :=
  let hl := h.light.of_nonneg_of_le hn hle
  ⟨hl, hn, (mean_mono hl h.light hle).trans h.mean_le⟩
lemma zero : Budget (fun _ : Emb K => 0) 0 :=
  ⟨light_zero, fun _ => le_rfl, (map_zero (mean K)).le⟩
lemma arch (ha : 0 ≤ a) : Budget (fun v : Emb K => v.arch a) a :=
  budget_arch ha
lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb
lemma sub_log (h : Budget f a) {y : K} (hy : ∀ v : Emb K, v.abv y ≤ exp (f v)) :
    Budget (fun v => f v - log (v.abv y)) a := by
  refine ⟨h.light.sub (light_log y), fun v => sub_nonneg.mpr ?_, ?_⟩
  · by_cases hz : y = 0
    · simpa [hz] using h.nonneg v
    · exact (log_le_iff_le_exp (v.abv.pos hz)).mpr (hy v)
  · rw [mean_sub, product_formula, sub_zero]
    exact h.mean_le
lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx
lemma affineHeight_le (h : Budget f a) {x : ι → K}
    (hx : ∀ v : Emb K, ∀ i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx
lemma height_le (h : Budget f a) {x : K} (hx : ∀ v : Emb K, v.abv x ≤ exp (f v)) :
    height x ≤ a :=
  h.affineHeight_le fun v _ => hx v
end Budget
end OAI361461.Arith.Emb
end
end
end
section
section
noncomputable section
open scoped LaurentSeries Polynomial
open Module TensorProduct
namespace OAI361461.Curves
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
instance cuspAlgebra : Algebra L.R k⸨X⸩ :=
  let h : IsUnit (algebraMap k[X] k⸨X⸩ L.d) :=
    ((map_ne_zero_iff _ (Polynomial.algebraMap_hahnSeries_injective ℤ)).mpr L.ne).isUnit
  (IsLocalization.Away.lift L.d h).toAlgebra
theorem cusp_poly (f : k[X]) :
    algebraMap L.R k⸨X⸩ (algebraMap k[X] L.R f) = algebraMap k[X] k⸨X⸩ f :=
  IsLocalization.Away.lift_eq ..
theorem cusp_t :
    algebraMap L.R k⸨X⸩ L.t = HahnSeries.single 1 (1:k) := by
  rw [t, cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X]
theorem cusp_const (a : k) :
    algebraMap L.R k⸨X⸩ (algebraMap k L.R a) = HahnSeries.C a := by
  rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq,
    cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C,
    HahnSeries.ofPowerSeries_C]
theorem cusp_injective : Function.Injective (algebraMap L.R k⸨X⸩) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  obtain ⟨⟨f,s⟩, h⟩ := IsLocalization.surj (Submonoid.powers L.d) a
  change a * algebraMap _ _ s.val = algebraMap _ _ f at h
  have : algebraMap k[X] k⸨X⸩ f = 0 := by
    rw [← cusp_poly L, ← h, map_mul, ha, zero_mul]
  have hf : f = 0 := Polynomial.algebraMap_hahnSeries_injective ℤ (by simpa using this)
  rw [hf, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (IsLocalization.map_units L.R s).ne_zero
end Line
namespace Cover
variable {L : Line k}
abbrev Cusp (A : Cover L) := k⸨X⸩ ⊗[L.R] A
variable (A : Cover L)
def cusp : A →ₐ[L.R] A.Cusp := Algebra.TensorProduct.includeRight
variable {A}
variable {ι : Type*}
namespace Cusp
def coord (s : A.Cusp) (b : Basis ι L.R A) (i : ι) : k⸨X⸩ :=
  (b.baseChange k⸨X⸩).repr s i
theorem sum_tmul_coord [Fintype ι] (s : A.Cusp) (b : Basis ι L.R A) :
    ∑ i, s.coord b i ⊗ₜ[L.R] b i = s := by
  simpa [coord, TensorProduct.smul_tmul'] using (b.baseChange k⸨X⸩).sum_repr s
def mulMat [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A) :
    A.Cusp →ₐ[k⸨X⸩] Matrix ι ι k⸨X⸩ :=
  Algebra.leftMulMatrix (b.baseChange k⸨X⸩)
theorem mulMat_apply [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A)
    (s : A.Cusp) (i j : ι) :
    mulMat b s i j = coord (s * A.cusp (b j)) b i := by
  rw [mulMat, Algebra.leftMulMatrix_eq_repr_mul, Basis.baseChange_apply]
  rfl
section
variable {R : Type*} [CommRing R] (f : k⸨X⸩ →+* R) (g : A →+* R)
def eval
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k))) :
    A.Cusp →+* R :=
  let sol : Sol (f.comp HahnSeries.C) A := ⟨g, hc⟩
  let rel : Sol (f.comp (algebraMap L.R k⸨X⸩)) A :=
    ⟨g, by
      let y : Sol (f.comp HahnSeries.C) L.R :=
        ⟨f.comp (algebraMap L.R k⸨X⸩), fun c => by simp [Line.cusp_const]⟩
      have : A.res sol = y := by
        refine L.sol_ext ?_
        change g A.t = f _
        rw [L.cusp_t, ht]
      intro r
      exact DFunLike.congr_fun this r⟩
  Sol.extendTensor rel |>.toRingHom
@[simp] theorem eval_tmul
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k)))
    (s : k⸨X⸩) (a : A) :
    eval f g hc ht (s ⊗ₜ[L.R] a) = f s * g a := by
  simp only [eval, Sol.coe_toRingHom, Sol.extendTensor_tmul]
  rfl
end
end Cusp
end Cover
end OAI361461.Curves
namespace LaurentSeries
def HasDenom {k : Type} [Field k] (s : k⸨X⸩) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ ((d:k) * s.coeff i)
end LaurentSeries
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves.Cover
open HahnSeries LaurentSeries
namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}
private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]
variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred
theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)
theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero
end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}
theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame
variable (F : A.Frame I) {x : Option K} {e : ℕ+}
def shift (x : Option K) (i : I) : ℤ :=
  match x with
  | some _ => 0
  | none => F.wt i
def localEntry (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (F.shift x i * e) 1 * p.val (F i)
theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)
theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp
def localDual (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (-(F.shift x i * e)) 1 * p.val (A.traceDual F.toBasis i)
theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]
private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed
variable [CharZero k] [IsAlgClosed k] [Fintype I]
private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [_root_.map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _
omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))
private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh
end Closed
variable [CharZero k]
theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]
theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i
theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))
theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega
theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))
theorem d_traceDual_W (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.W ((L.d.natDegree : ℤ)+1-F.wt i) :=
  Cover.mem_W_iff.mpr ⟨F.d_traceDual_reg i,
    fun _ _ _ _ p => (F.d_traceDual_none p i).mono (by omega)⟩
theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))
variable [Fintype I]
omit [CharZero k] [Fintype I] in
theorem local_inner [DecidableEq I] (he : A.Unwinds ι x e) (i j : I) :
    ∑ p : A.Branch ι x e, F.localEntry p i * F.localDual p j =
      if i = j then 1 else 0 := by
  simp only [localEntry,localDual]
  simp_rw [mul_mul_mul_comm (single _ _) _ (single _ _)]
  rw [← Finset.mul_sum, he.isSplitting.coord]
  split
  · subst j
    rw [single_mul_single, add_neg_cancel,mul_one,mul_one]
    rfl
  · rw [mul_zero]
omit [CharZero k] in
theorem recover_local_coordinates (he : A.Unwinds ι x e)
    (v : I → K⸨X⸩) (j : I) :
    ∑ p : A.Branch ι x e, (∑ i, v i * F.localEntry p i) * F.localDual p j =
      v j := by
  classical
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, F.local_inner he]
  simp
theorem local_order_iff (he : A.Unwinds ι x e) (v : I → K⸨X⸩) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (∑ i, expand e (v i) * F.localEntry p i) (e*n)) ↔
      (∀ i, HasOrder (v i) n) := by
  refine ⟨fun h i => ?_, fun h p => ?_⟩
  · rw [← sub_add_cancel n 1]
    apply hasOrder_of_expand_strict (d := e)
    rw [← F.recover_local_coordinates he (fun j => expand e (v j)) i]
    exact hasOrder_sum fun p _ =>
      ((h p).mul (F.bound_localDual p i)).mono (le_of_eq (by ring))
  · exact hasOrder_sum fun i _ =>
      (((h i).expand e).mul (F.regular_localEntry p i)).mono (by simp)
theorem branch_order_iff (he : A.Unwinds ι x e) (a : A) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) (e*n)) ↔
      (∀ i, HasOrder (L.subst ι x 1 (F.repr a i)) (n + F.shift x i)) := by
  let v (i) := single (-(F.shift x i)) 1 * L.subst ι x 1 (F.repr a i)
  have h (p : A.Branch ι x e) :
      ∑ i, expand e (v i) * F.localEntry p i = p.val a := by
    conv_rhs => rw [← F.toBasis.sum_repr a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localEntry, Branch.smul]
    dsimp [v]
    rw [map_mul, expand_single, L.expand_subst, mul_one,
      mul_mul_mul_comm, single_mul_single, mul_neg, mul_comm (e:ℤ),
      neg_add_cancel, mul_one,
      show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul]
  simp_rw [← h]
  rw [F.local_order_iff he]
  simp only [v, hasOrder_single_one_mul_iff, sub_neg_eq_add]
end Frame
open TensorProduct Module
variable {e : ℕ+}
namespace Cusp
def overfield (ι : k →+* K) (e : ℕ+) : k⸨X⸩ →+* K⸨X⸩ :=
  (expand e).toRingHom.comp (mapHom ι)
@[simp] theorem overfield_apply (v : k⸨X⸩) :
    overfield ι e v = expand e (mapHom ι v) := rfl
def evalBranch (p : A.Branch ι (some 0) e) : Sol (overfield ι e) A.Cusp :=
  ⟨eval (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]), fun v => by
    rw [Algebra.TensorProduct.algebraMap_apply, eval_tmul]
    simp⟩
theorem evalBranch_tmul (p : A.Branch ι (some 0) e) (v : k⸨X⸩) (a : A) :
    evalBranch p (v ⊗ₜ[L.R] a) = overfield ι e v * p.val a :=
  eval_tmul (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]) v a
@[simp] theorem evalBranch_cusp (p : A.Branch ι (some 0) e) (a : A) :
    evalBranch p (A.cusp a) = p.val a := by
  change evalBranch p (1 ⊗ₜ[L.R] a) = _
  rw [evalBranch_tmul, map_one, one_mul]
theorem splitting (he : A.Unwinds ι (some 0) e) :
    Sol.IsSplitting (fun p : A.Branch ι (some 0) e => evalBranch p) :=
  .of_basis (A.basis.baseChange k⸨X⸩) (he.isSplitting.basis A.basis)
    (fun i p => by
      simp [evalBranch_tmul]
      exact he.isSplitting.basis_apply A.basis i p)
theorem evalBranch_coord [Fintype I] (b : Basis I L.R A)
    (p : A.Branch ι (some 0) e) (v : A.Cusp) :
    evalBranch p v =
      ∑ i, expand e (mapHom ι (v.coord b i)) * p.val (b i) := by
  conv_lhs => rw [← v.sum_tmul_coord b, map_sum]
  simp [evalBranch_tmul]
end Cusp
namespace Frame
variable [CharZero k] (F : A.Frame I)
theorem order_cusp_iff (he : A.Unwinds ι (some 0) e) (v : A.Cusp) (n : ℤ) :
    (∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n)) ↔
      ∀ i, HasOrder (v.coord F.toBasis i) n := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  simp_rw [Cusp.evalBranch_coord F.toBasis]
  simpa [localEntry, shift, hasOrder_mapHom_iff ι.injective] using
    F.local_order_iff he (fun i => mapHom ι (v.coord F.toBasis i)) (n := n)
theorem mulMat_order [Fintype I] [DecidableEq I]
    (he : A.Unwinds ι (some 0) e) {v : A.Cusp} {n : ℤ}
    (h : ∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n))
    (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) n := by
  rw [Cusp.mulMat_apply]
  refine (F.order_cusp_iff he _ n).mp (fun p => ?_) i
  rw [map_mul, Cusp.evalBranch_cusp]
  exact ((h p).mul (p.hasOrder_some (F.mem_reg j))).mono (by omega)
theorem mulMat_idempotent [Fintype I] [DecidableEq I]
    {v : A.Cusp} (h : IsIdempotentElem v) (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) (some 0)
  refine F.mulMat_order he (fun p => ?_) i j
  rw [mul_zero]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map (Cusp.evalBranch p)) with h|h
  · rw [h]; exact hasOrder_zero _
  · rw [h]; exact hasOrder_one
end Frame
end OAI361461.Curves.Cover
namespace LaurentSeries
open HahnSeries
variable {R : Type*} [CommRing R]
def euler : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R
theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl
@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]
@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]
@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp
theorem HasOrder.euler {s : R⸨X⸩} {i : ℤ} (h : HasOrder s i) : HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj => by simp [h.coeff_eq_zero hj]
theorem hasOrder_euler_iff [CharZero R] [IsDomain R] {s : R⸨X⸩} {i : ℤ} (hi : i ≤ 0) :
    HasOrder (euler s) i ↔ HasOrder s i := by
  refine ⟨fun h => hasOrder_iff.mpr fun j hj => ?_, HasOrder.euler⟩
  have h' := h.coeff_eq_zero hj
  simpa [(hj.trans_le hi).ne] using h'
theorem euler_mul (s t : R⸨X⸩) : euler (s*t) = euler s*t + s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler, coeff_add, hs.coeff_mul ht, hs.euler.coeff_mul ht, hs.coeff_mul ht.euler,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_euler, coeff_euler, Int.cast_sub]
  ring
theorem derivative_leibniz (s t : R⸨X⸩) :
    derivative R (s*t) = derivative R s*t + s*derivative R t := by
  apply (isUnit_single_one 1).mul_right_inj.mp
  rw [mul_add, ← mul_assoc, mul_left_comm _ s]
  exact euler_mul s t
end LaurentSeries
namespace OAI361461.Curves.Cover
open HahnSeries LaurentSeries
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {x : Option K} {e : ℕ+}
theorem Branch.euler_apply (p : A.Branch ι x e) (a : A) :
    euler (p.val a) = p.val (A.δ a) * euler (Line.coord x e) := by
  simpa only [p.t] using A.derivation_at p.val (fun b => euler (p.val b)) (by simp)
    (by intros; simp only [map_mul, euler_mul]; ring)
    (by simp) a
private theorem order_mul_iff {s t : K⸨X⸩} (hs : s ≠ 0) (n : ℤ) :
    HasOrder (s*t) n ↔ HasOrder t (n-s.order) := by
  refine ⟨fun h => cancel_order hs h (by omega), fun h => ?_⟩
  exact ((hasOrder_order s).mul h).mono (by omega)
variable [CharZero K] {a : A} {q : k[X]}
private theorem coord_euler (x : Option K) (e : ℕ+) :
    euler (Line.coord x e) ≠ 0 ∧
      (euler (Line.coord x e)).order = x.elim (-(e:ℤ)) (fun _ => e) := by
  cases x <;> simp [order_single]
theorem Branch.order_smul_delta_some {y : K} (p : A.Branch ι (some y) e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a))
      (n + ((rootMultiplicity y (q.map ι) : ℤ)-1)*e) ↔
        HasOrder (euler (p.val a)) n := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_some, Option.elim_some]
  ring_nf
theorem Branch.order_smul_delta_none (p : A.Branch ι none e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a)) (-(n+q.natDegree-1)*e) ↔
      HasOrder (euler (p.val a)) (-n*e) := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_none, Option.elim_none]
  ring_nf
variable {n : ℤ}
theorem smul_delta_mem [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → q.eval₂ ι y = 0)
    (ha : a ∈ A.W n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) := by
  have := ι.charZero
  obtain ⟨e,he⟩ := A.exists_unwinds ι none
  refine he.mem_W_iff.mpr ⟨?_,
    fun p => (p.order_smul_delta_none hq _).mpr (p.hasOrder_none ha).euler⟩
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  have m := (rootMultiplicity_pos (p := q.map ι) (Polynomial.map_ne_zero hq)).mpr
    (by rw [IsRoot, eval_map]; exact hz y hy)
  exact ⟨e,he,fun p =>
    ((p.order_smul_delta_some hq _).mpr (p.hasOrder_some ha.1).euler).mono (by
      rw [zero_add]; exact mul_nonneg (by omega) (by positivity))⟩
theorem d_delta_mem [CharZero k] (ha : a ∈ A.W n) :
    L.d • A.δ a ∈ A.W (n+L.d.natDegree-1) :=
  smul_delta_mem (ι := algebraMap k (AlgebraicClosure k)) L.ne (by simp) ha
theorem smul_delta_mem_iff [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → rootMultiplicity y (q.map ι) = 1)
    (hn : 0 ≤ n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) ↔ a ∈ A.W n := by
  have := ι.charZero
  constructor
  · intro h
    obtain ⟨e,he⟩ := A.exists_unwinds ι none
    refine he.mem_W_iff.mpr ⟨?_,fun p =>
      (hasOrder_euler_iff (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))).mp
        ((p.order_smul_delta_none hq n).mp (p.hasOrder_none h))⟩
    refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
    obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
    refine ⟨e,he,fun p =>
      (hasOrder_euler_iff le_rfl).mp ((p.order_smul_delta_some hq 0).mp ?_)⟩
    simpa [hz y hy] using p.hasOrder_some h.1
  · refine smul_delta_mem (ι := ι) hq fun y hy => ?_
    rw [← eval_map]
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hq)).mp (by rw [hz y hy]; decide)
variable [CharZero k] (A)
open Module
theorem finrank_W_sub {m n : ℤ} (hm : L.d.natDegree ≤ m+1) (hn : L.d.natDegree ≤ n+1) :
    (finrank k (A.W m) : ℤ) - finrank k (A.W n) = A.deg * (m-n) := by
  rw [A.frame.finrank_W m, A.frame.finrank_W n, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have he : (A.deg : ℤ) * (m-n) = ∑ _ : Fin A.deg, (m-n) := by simp [mul_sub]
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := A.frame.wt_le i
  omega
variable [IsAlgClosed k] [Nontrivial A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
theorem irregularity_le (S : Finset k) (hS : ∀ y, y ∈ S ↔ L.d.eval y = 0)
    (f : A →ₗ[k] V) (hf : ∀ a, f a = 0 → ∃ b, A.δ b = a) :
    1 + A.deg * ((S.card : ℤ) - 1) ≤ finrank k V := by
  classical
  let q := ∏ y ∈ S, (X - Polynomial.C y)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hc : q.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
  have hu : IsUnit (algebraMap k[X] A q) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    refine IsUnit.map _ ?_
    unfold q
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun y hy => isUnit_of_dvd_unit
      (_root_.map_dvd _ (dvd_iff_isRoot.mpr ((hS y).mp hy))) L.d_unit
  have hz : ∀ y, L.d.eval₂ (.id k) y = 0 → rootMultiplicity y (q.map (.id k)) = 1 := by
    intro y hy
    rw [Polynomial.map_id, ← count_roots, roots_prod_X_sub_C]
    exact Multiset.count_eq_one_of_mem S.2 ((hS y).mpr hy)
  let n : ℤ := L.d.natDegree
  let m := n + q.natDegree - 1
  have hn : 0 ≤ n := by omega
  let d : A.W n →ₗ[k] A.W m :=
    (LinearMap.mulLeft k (algebraMap k[X] A q) ∘ₗ A.δ.toLinearMap).restrict
      (fun a ha => by
        change algebraMap k[X] A q * A.δ a ∈ _
        rw [← Algebra.smul_def]
        exact (smul_delta_mem_iff hq hz hn).mpr ha)
  have hker : d.ker ≠ ⊥ := by
    let x : A.W n := ⟨1,A.W_mono hn A.one_mem_W⟩
    have hx : x ∈ d.ker := LinearMap.mem_ker.mpr (Subtype.ext (by
      change _ * A.δ 1 = 0
      simp))
    intro he
    rw [he, Submodule.mem_bot] at hx
    exact one_ne_zero (congrArg (fun x : A.W n => (x:A)) hx)
  let g := (hu.unit⁻¹ : Aˣ)
  let p : A.W m →ₗ[k] V := f ∘ₗ LinearMap.mulLeft k (g:A) ∘ₗ (A.W m).subtype
  have hp : p.ker ≤ d.range := by
    intro a ha
    obtain ⟨b,hb⟩ := hf ((g:A) * a) ha
    have he : algebraMap k[X] A q * A.δ b = a := by
      rw [hb, ← mul_assoc, ← hu.unit_spec]
      simp [g]
    exact ⟨⟨b,(smul_delta_mem_iff hq hz hn).mp (by rw [Algebra.smul_def, he]; exact a.2)⟩,
      Subtype.ext he⟩
  have := A.finite_W n
  have := A.finite_W m
  rw [show (S.card : ℤ)-1 = m-n by omega, ← A.finrank_W_sub (by omega) (by omega),
    ← p.finrank_range_add_finrank_ker, ← d.finrank_range_add_finrank_ker]
  have h1 := Submodule.finrank_mono hp
  have h2 := p.range.finrank_le
  have h3 : finrank k d.ker ≠ 0 := fun h => hker (Submodule.finrank_eq_zero.mp h)
  omega
end OAI361461.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI361461.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {ι : Type*}
instance : Laws (Emb K) where
  light_arch c := by simp only [arch_emb]; exact Emb.light_arch c
  light_log := Emb.light_log
  light_of_le hg := Emb.light.mono hg
  light_add hf hg := Emb.light.add hf hg
  light_mul c _ hf := Emb.light.const_mul hf c
  mean_arch c := by simp only [arch_emb]; exact Emb.mean_arch c
  product_formula := Emb.product_formula
  mean_mono hf hg := Emb.mean_mono hf hg
  mean_add _ _ := Emb.mean_add ..
  mean_mul _ _ _ := Emb.mean_const_mul ..
lemma log_sup_emb (v : Emb K) (x : ι → K) : log (sup v x) = v.logs x := rfl
lemma height_sup_emb {x : ι → K} (hx : (Set.range x).Finite) :
    height (sup (P := Emb K)) x = projectiveHeight x :=
  Emb.mean_logs hx
lemma height_sup_emb_finite [Finite ι] (x : ι → K) :
    height (sup (P := Emb K)) x = projectiveHeight x :=
  height_sup_emb (Set.finite_range _)
lemma height_test_emb [Finite ι] {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] (ι → K)) (x : V) :
    height (fun v : Emb K => test v f) x = projectiveHeight (f x) :=
  height_sup_emb_finite _
lemma height_affine_emb {x : ι → K} (hx : (Set.range x).Finite) :
    height (sup (P := Emb K)) (fun o => Option.elim o 1 x) = affineHeight x :=
  Emb.mean_logsAff hx
end OAI361461.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI361461.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}
lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := if_pos h
lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := if_neg h
@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]
lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_neg (v : P) (a : ℝ) : arch v (-a) = - arch v a := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_sub (v : P) (a b : ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg, arch_add, arch_neg, ← sub_eq_add_neg]
lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)
export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)
section
variable [Laws P] {f g : P → ℝ}
lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)
lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h
lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg
lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf
lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩
lemma Light.max (hf : Light f) (hg : Light g) : Light fun v => max (f v) (g v) := by
  refine light_squeeze hf (hf.abs.add hg.abs) (fun _ => le_max_left ..) fun v => ?_
  exact max_le
    ((le_abs_self _).trans <| le_add_of_nonneg_right (abs_nonneg _))
    ((le_abs_self _).trans <| le_add_of_nonneg_left (abs_nonneg _))
lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)
lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)
lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf
lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]
end
structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m
theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩
section
variable [Laws P] {f g : P → ℝ} {a b : ℝ}
theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h
theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩
theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩
theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩
theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩
theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩
theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light
lemma mean_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) :
    mean (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, mean (f i) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).eq
lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v
theorem isSeminorm_zero (v : P) : IsSeminorm v (fun _ : V => 0) where
  nonneg _ := le_rfl
  add_le := by simp
  smul := by simp
  nonarch _ _ _ := le_max_left ..
variable {v : P}
namespace IsSeminorm
variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg
theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0
theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x
theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)
theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _
theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc
theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)
theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h
theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)
end IsSeminorm
theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc
theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)
theorem submodule (S : Submodule K V) : IsGauge v (fun x : S => g x) :=
  hg.comp S.subtype_injective
theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)
end IsGauge
namespace Good
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩
theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x
theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx
theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero
theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)
theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective
variable [Laws P]
theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
theorem scale {E : P → ℝ} (hE : Light E) :
    Good (fun v x => exp (E v) * g v x) := by
  refine hg.of_compare (fun v => (hg.seminorm v).scale (exp_pos _).le) hE.neg hE
    (fun v x => ?_) (fun _ _ => le_rfl)
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x
theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean
theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]
theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)
theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))
theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)
theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i
theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)
theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩
theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩
theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)
theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc
theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _
theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies
theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies
@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x
theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i
theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h
theorem test_nonneg (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : 0 ≤ test v f x :=
  sup_nonneg v (f x)
theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f
theorem isGauge_test [Finite ι] (v : P) {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : IsGauge v (test v f) :=
  (isGauge_sup v).comp hf
theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf
theorem height_sup_nonneg [Laws P] [Finite ι] (x : ι → K) :
    0 ≤ height (sup (P := P)) x := by
  by_cases hx : x = 0
  · rw [hx, good_sup.height_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  have := (good_sup (P := P)).neg_le_height (x := x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this
theorem height_test_nonneg [Laws P] [Finite ι] (f : V →ₗ[K] (ι → K)) (x : V) :
    0 ≤ height (fun v : P => test v f) x :=
  height_sup_nonneg (f x)
theorem isGauge_repr [Finite ι] (v : P) (b : Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (isGauge_sup v).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]
theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)
theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))
theorem isGauge_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) (c : ℝ) (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) : IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)
theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)
theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩
theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord
theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord
theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le
theorem IsGauge.bound_map [FiniteDimensional K V]
    {g : V → ℝ} {h : W → ℝ} (hg : IsGauge v g) (hh : IsSeminorm v h) (f : V →ₗ[K] W) :
    ∃ c : ℝ, ∀ x, h (f x) ≤ exp c * g x := by
  let b := Module.finBasis K V
  obtain ⟨c, hc⟩ := exists_exp_upper (fun i => h (f (b i)))
  obtain ⟨d, hd⟩ := hg.lower_basis b
  exact ⟨_, (hh.comp f).compare_basis hg.toIsSeminorm b hc hd⟩
theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩
end OAI361461.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI361461.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}
def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)
@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl
theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]
section
variable {L : Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]
theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl
private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α : AbsoluteValue L ℝ}
theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1
theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))
end
theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h
theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}
theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H
theorem tests_le_logDet (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)
theorem det_tests_le (hα : IsSeminorm v α) (f : ι → V →ₗ[K] L)
    (hf : ∀ x i, α (f i x) ≤ g x) (b : Basis ι K V) :
    α (evalMatrix f b).det ≤
      exp (logDet v g b + finrank K V * arch v (log (finrank K V))) := by
  by_cases hd : (evalMatrix f b).det = 0
  · rw [hd, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (α.pos hd), ← sub_le_iff_le_add]
  simpa using tests_le_logDet (g := g) hα f (fun _ => 0) (by simpa) b hd
end
section
variable {g : V → ℝ}
theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a
theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)
theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H
@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩
theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a
theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..
theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)
end IsGauge
end
section
variable (v : P) (g : V → ℝ) (h : W → ℝ)
theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring
theorem frameCost_map (f : V ≃ₗ[K] W) (b a : Basis ι K V) :
    frameCost v h (b.map f) (a.map f) = frameCost v (fun x => h (f x)) b a := by
  unfold frameCost
  rw [Basis.det_map, show f.symm ∘ (a.map f) = ⇑a from funext (by simp)]
  simp
theorem logDet_map (f : V ≃ₗ[K] W) (b : Basis ι K V) :
    logDet v h (b.map f) = logDet v (fun x => h (f x)) b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.map f) :=
    fun a => ⟨a.map f.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_map v h f b)
variable [Fintype κ] [DecidableEq κ]
theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp
theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)
end
theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)
section
variable {g h : V → ℝ}
lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf
theorem logDet_mono (hle : ∀ x, g x ≤ h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b := by
  simpa using hg.logDet_le_add (h := h) 0 (by simpa) b
theorem logDet_scale (c : ℝ) (b : Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c := by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le, sub_eq_add_neg, ← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) b
end IsGauge
end
namespace Good
variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg
theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b
theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dif_pos this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]
theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩
omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)
variable [FiniteDimensional K V]
theorem cost_le_add (hh : Good h) {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v x ≤ exp (E v) * h v x) : cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)
theorem cost_mono (hh : Good h) (hle : ∀ v x, g v x ≤ h v x) : cost g ≤ cost h :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    (hh.hasMean_logDet (Module.finBasis K V)) (fun v => (hg.isGauge v).logDet_mono (hle v) _)
theorem cost_scale {E : P → ℝ} (hE : Light E) :
    cost (fun v x => exp (E v) * g v x) = cost g + finrank K V * mean E := by
  let b := Module.finBasis K V
  rw [(hg.scale hE).cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_scale (E v) b]
  exact ((hg.hasMean_logDet b).add (hE.hasMean.const_mul _)).eq
theorem cost_equiv (f : W ≃ₗ[K] V) :
    cost (fun v x => g v (f x)) = cost g := by
  have := f.symm.finiteDimensional
  let b := Module.finBasis K W
  have h : Good (fun v x => g v (f x)) := hg.comp (f := f.toLinearMap) f.injective
  rw [h.cost_eq b, hg.cost_eq (b.map f)]
  simp_rw [logDet_map]
theorem cost_le_of_equiv {h : P → W → ℝ} (hh : Good h) (f : W ≃ₗ[K] V)
    {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v (f x) ≤ exp (E v) * h v x) :
    cost g ≤ cost h + finrank K V * mean E := by
  rw [← hg.cost_equiv f, ← f.finrank_eq]
  have := f.symm.finiteDimensional
  exact (hg.comp (f := f.toLinearMap) f.injective).cost_le_add hh hE hle
theorem cost_eq_of_equiv {h : P → W → ℝ} (f : W ≃ₗ[K] V)
    (heq : ∀ v x, g v (f x) = h v x) : cost g = cost h := by
  rw [← hg.cost_equiv f, show (fun v x => g v (f x)) = h from funext fun v => funext (heq v)]
end Good
theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]
theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]
theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring
theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl
theorem cost_abv [Laws P] : cost (fun v : P => abv v) = 0 :=
  (good_abv.cost_line (by simp) (one_ne_zero (α := K))).trans (product_formula 1)
theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)
theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h
omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P := P) (ι := ι)) ≤ 0 := by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero
omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P := P) (ι := ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup
open Function (update)
theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]
theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩
theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e
def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem auerbach {b a : Basis ι K V} {ε : ℝ}
    (h : frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε := by
  intro x i
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  by_cases hd : a.repr x i = 0
  · rw [hd, map_zero, zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a', -, e⟩ := frame_update v g b a hd
  have h' := hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp, exp_add, exp_add, exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)), exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'
theorem exists_auerbach [FiniteDimensional K V] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin (finrank K V)) K V, Auerbach v g a ε := by
  obtain ⟨a, ha⟩ := exists_frame v g (Module.finBasis K V) hε
  exact ⟨a, hg.auerbach ha⟩
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl
end IsGauge
omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g : V → ℝ} {a : Basis ι K V} {ε : ℝ}
    (h : Auerbach v g a ε) (hg : IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x := by
  rw [exp_sub, exp_log (hg.pos (a.ne_zero _)), div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i
end OAI361461.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI361461.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}
open Function (Surjective)
section
variable {p : V →ₗ[K] W} {g : V → ℝ}
theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)
namespace IsSeminorm
variable (hg : IsSeminorm v g)
include hg
theorem quotient_le (p : V →ₗ[K] W) (x) : quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩
theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))
end IsSeminorm
theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x
theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩
theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x
end
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
private theorem ratio_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) (x) : abv v (f x) / g x ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  exact (div_le_iff₀ (hg.pos hx)).mpr (h x)
private theorem ratio_bdd (f : V →ₗ[K] K) :
    BddAbove (Set.range fun x => abv v (f x) / g x) := by
  obtain ⟨c, hc⟩ := hg.bound_exp f
  exact ⟨exp c, by rintro _ ⟨x, rfl⟩; exact hg.ratio_le (exp_pos _).le hc x⟩
theorem dual_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) : dual v g f ≤ C :=
  ciSup_le (hg.ratio_le hC h)
theorem apply_le_dual (f : V →ₗ[K] K) (x) :
    abv v (f x) ≤ dual v g f * g x := by
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  exact (div_le_iff₀ (hg.pos hx)).mp (le_ciSup (hg.ratio_bdd f) x)
theorem dual_seminorm : IsSeminorm v (dual v g) := by
  refine isSeminorm_iSup (fun x => ?_) hg.ratio_bdd
  simp_rw [div_eq_inv_mul]
  exact ((isSeminorm_abv v).comp (Module.Dual.eval K V x)).scale
    (inv_nonneg.mpr (hg.nonneg _))
theorem dual_nonneg (f) : 0 ≤ dual v g f := hg.dual_seminorm.nonneg f
theorem dual [FiniteDimensional K V] : IsGauge v (dual v g) := by
  refine ⟨hg.dual_seminorm, fun f => ?_⟩
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
  exact ⟨g x, fun l => (hg.apply_le_dual l x).trans_eq (mul_comm ..)⟩
end IsGauge
theorem Good.dual [FiniteDimensional K V] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => dual v (g v)) := by
  refine ⟨fun v => (hg.isGauge v).dual_seminorm, fun l => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.lower l
    exact ⟨E, hE, fun v => (hg.isGauge v).dual_le (exp_pos _).le (h v)⟩
  · obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
    obtain ⟨E, hE, h⟩ := hg.upper x
    refine ⟨E, hE, fun v l => ((hg.isGauge v).apply_le_dual l x).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h v) ((hg.isGauge v).dual_nonneg _)
section
variable {g : V → ℝ} {h : W → ℝ}
private abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}
private lemma tensor_eq : tensor v g h = fun z => ⨆ r : Candidates v g h, r.val z := by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r, h₁, h₂, ha⟩; exact ⟨⟨r,h₁,h₂⟩, ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩, ha⟩; exact ⟨r,h₁,h₂,ha⟩
private lemma tensor_bdd (z : V ⊗[K] W) :
    BddAbove (Set.range (fun r : Candidates v g h => r.val z)) := by
  induction z with
  | zero => exact ⟨0, by rintro _ ⟨r, rfl⟩; exact r.2.1.map_zero.le⟩
  | tmul x y => exact ⟨g x * h y, by rintro _ ⟨r, rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
theorem isSeminorm_tensor (v : P) (g : V → ℝ) (h : W → ℝ) : IsSeminorm v (tensor v g h) := by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd
theorem tensor_nonneg (v : P) (g : V → ℝ) (h : W → ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _
namespace IsSeminorm
theorem tensor_tmul_le (hg : IsSeminorm v g) (hh : IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y := by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
theorem le_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    (hb : ∀ x y, r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z := by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩
theorem le_mul_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z := by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z with
    | zero => simp [hr.map_zero]
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
theorem map_le_mul_tensor
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V ⊗[K] W →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z
variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
theorem tensor_map_le {g' : V' → ℝ} {h' : W' → ℝ}
    (hg' : IsSeminorm v g') (hh' : IsSeminorm v h')
    {f : V →ₗ[K] V'} {l : W →ₗ[K] W'} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ x, g' (f x) ≤ C * g x)
    (hl : ∀ y, h' (l y) ≤ D * h y) (z) :
    tensor v g' h' (TensorProduct.map f l z) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_tensor ..).map_le_mul_tensor _ (mul_nonneg hC hD) (fun x y => ?_) z
  rw [TensorProduct.map_tmul, mul_mul_mul_comm C D]
  exact (hg'.tensor_tmul_le hh' ..).trans
    (mul_le_mul (hf _) (hl _) (hh'.nonneg _) ((hg'.nonneg _).trans (hf _)))
end IsSeminorm
variable {ι κ : Type*}
theorem tensor_repr_le (b : Basis ι K V) (c : Basis κ K W)
    {i : ι} {j : κ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, abv v (b.repr x i) ≤ C * g x)
    (hc : ∀ y, abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_comm (c.repr y j), map_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
theorem IsGauge.tensor [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : IsGauge v g) (hh : IsGauge v h) : IsGauge v (tensor v g h) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨d, hd⟩ := hg.lower_basis b
  obtain ⟨e, he⟩ := hh.lower_basis c
  apply isGauge_of_basis (isSeminorm_tensor ..) (b.tensorProduct c) (d + e)
  rintro z ⟨i, j⟩
  rw [exp_add]
  exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
    (fun x => hd x i) (fun y => he y j) z
end
theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) :
    Good (fun v => tensor v (g v) (h v)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨D, hD, hd⟩ := hg.lower_basis b
  obtain ⟨E, hE, he⟩ := hh.lower_basis c
  obtain ⟨B, hB, hb⟩ := hg.upper_finite b
  obtain ⟨F, hF, hf⟩ := hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i, j⟩
    rw [exp_add, Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i, j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z
def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]
@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]
theorem evalLeft_right (f : V →ₗ[K] K) (l : W →ₗ[K] K) (z : V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z) := by
  induction z with
  | zero => simp
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem sum_evalLeft {ι : Type*} [Fintype ι] (b : Basis ι K V) (z : V ⊗[K] W) :
    ∑ i, (b i ⊗ₜ evalLeft (b.coord i) z) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalLeft_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
theorem sum_evalRight {ι : Type*} [Fintype ι] (b : Basis ι K W) (z : V ⊗[K] W) :
    ∑ i, (evalRight (b.coord i) z ⊗ₜ b i) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalRight_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
variable {g : V → ℝ} {h : W → ℝ}
theorem IsSeminorm.evalLeft_le (hh : IsSeminorm v h) (f : V →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, abv v (f x) ≤ C * g x) (z) :
    h (evalLeft f z) ≤ C * tensor v g h z := by
  refine hh.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalLeft_tmul, hh.smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) (hh.nonneg _)
theorem IsSeminorm.evalRight_le (hg : IsSeminorm v g) (f : W →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z := by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul, hg.smul, mul_comm (g x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
theorem map_le_tensor_quotient
    (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p : V →ₗ[K] V'} {q : W →ₗ[K] W'}
    (hp : Surjective p) (hq : Surjective q)
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V' ⊗[K] W' →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z := by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'), ← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y
end OAI361461.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI361461.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}
section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)
theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}
theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'
private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca
theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem cost_exact_le (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)
theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)
theorem cost_submodule_quotient_le (S : Submodule K V) :
    cost g ≤ cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ) :=
  hg.cost_exact_le (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
variable {h : P → W → ℝ} {r : P → U → ℝ} {E F : P → ℝ}
theorem le_cost_exact_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, r v x ≤ exp (E v) * g v (i x))
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  have hf' (v) (z) : h v z ≤ exp (F v) * Gauge.quotient (g v) p z := by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip
theorem cost_exact_le_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v (i x) ≤ exp (E v) * r v x)
    (hf : ∀ v z, Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip
theorem le_cost_of_surjective
    (hh : Good h) (hp : Surjective p) (hF : Light F)
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost (fun v (x : LinearMap.ker p) => g v x) + cost h
      ≤ cost g + finrank K (LinearMap.ker p) * log (finrank K V) + finrank K W * mean F := by
  simpa only [mean_zero, zero_add] using hg.le_cost_exact_of_bound
    (hg.submodule (LinearMap.ker p)) hh (LinearMap.ker p).subtype_injective hp
    (LinearMap.exact_subtype_ker_map p) light_zero hF (by simp) hf
end Good
variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}
private lemma nonbot_map {p : W →ₗ[K] V} (hp : Injective p)
    {S : Submodule K W} (hS : S ≠ ⊥) : S.map p ≠ ⊥ := by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace Detect
variable (d : Detect g E)
include d
theorem comp {p : W →ₗ[K] V} (hp : Injective p) : Detect (fun v x => g v (p x)) E := by
  intro S hS
  obtain ⟨f, ⟨_, ⟨x,hx,rfl⟩, hf⟩, hb⟩ := d _ (nonbot_map hp hS)
  exact ⟨f.comp p, ⟨x,hx,hf⟩, fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
theorem submodule (S : Submodule K V) : Detect (fun v (x : S) => g v x) E :=
  d.comp S.subtype_injective
theorem of_bound {h : P → V → ℝ}
    (hb : ∀ v x, g v x ≤ exp (F v) * h v x) : Detect h (fun v => E v + F v) := by
  intro S hS
  obtain ⟨f, hf, hb'⟩ := d S hS
  refine ⟨f,hf,fun v x hx => (hb' v x hx).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ..) (exp_pos _).le
theorem neg_le_height [Laws P] (hg : Good g) (hE : Light E) {x : V} (hx : x ≠ 0) :
    - mean E ≤ height g x := by
  obtain ⟨f, ⟨y,hy,hyf⟩, hf⟩ := d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne : f x ≠ 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul, h, smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end Detect
theorem detect_test [Finite ι] {f : V →ₗ[K] (ι → K)} (hf : Injective f) :
    Detect (fun v => test v f) (fun _ : P => 0) := by
  intro S hS
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨i, hi⟩ : ∃ i, f x i ≠ 0 := by simpa [funext_iff] using ((map_ne_zero_iff f hf).mpr hx0)
  exact ⟨(LinearMap.proj i).comp f, ⟨x,hx,hi⟩, fun v y _ => by
    rw [exp_zero, one_mul]; exact le_test v f y i⟩
namespace Detect
variable [FiniteDimensional K V]
theorem exists_line [Nontrivial V] (d : Detect g E) :
    ∃ S : Submodule K V, finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E := by
  let P' (S : Submodule K V) := ∀ T : Submodule K V, ¬ T ≤ S →
    ∃ f : V →ₗ[K] K, S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v, ∀ x ∈ T, abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S, ⟨hS, hP⟩, hmin⟩ := (measure (fun S : Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤, top_ne_bot, fun _ h => (h le_top).elim⟩
  refine ⟨S, le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS), ?_⟩
  · obtain ⟨f, ⟨x,hx,hxf⟩, hf⟩ := d S hS
    let R := S ⊓ LinearMap.ker f
    have hRS : R < S := lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot : R = ⊥ := by
      by_contra hn
      refine hmin R ⟨hn, ?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht : T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h), fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩ := hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin : Injective (f.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy' : y.val ∈ R := ⟨y.prop, hy⟩
      rw [hbot, Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn : ¬ T.comap S.mkQ ≤ S := by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      have hx : x ∈ LinearMap.ker S.mkQ := by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩ := hP _ hn
    refine ⟨S.liftQ f hS, ?_, ?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy
open scoped QuotientGroup
private theorem bound_aux [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E)
    (N : ℕ) (hN : finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g := by
  induction n : finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton, ← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩ := d.exists_line
    have hr := S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq := ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have hx' := (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he := hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx, hS, Nat.cast_one, one_mul] at he
    have hl := Real.log_le_log (by exact_mod_cast Module.finrank_pos (R := K) (M := V))
      (Nat.cast_le (α := ℝ) |>.mpr hN)
    rw [← n, ← hr, Nat.cast_add, Nat.cast_one]
    linear_combination hq + hx' + he + hl
theorem le_cost [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl
end Detect
lemma le_of_le_all_exp_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ε, 0 < ε → x ≤ exp ε * y) : x ≤ y := by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h' := h 1 one_pos
    rw [← e, mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl := le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g : V → ℝ} {h : W → ℝ} (hg : IsSeminorm v g) (hh : IsGauge v h)
    (f : V →ₗ[K] K) {C : ℝ} (hC : 0 ≤ C)
    (z : V ⊗[K] W) (hf : ∀ l : W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z) := by
  have h0 := mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply, evalLeft_right]
  have hi := hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi, mul_left_comm, mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb := hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub, exp_log hi, div_mul_eq_mul_div] at hb
theorem Detect.tensor [FiniteDimensional K W] (d : Detect g E) (d' : Detect h F)
    (hg : Good g) (hh : Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))) := by
  intro S hS
  let T := ⨆ l : W →ₗ[K] K, S.map (evalRight l)
  have hT' (l : W →ₗ[K] K) (z) (hz : z ∈ S) : evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l : W →ₗ[K] K) : evalRight l z = 0 := by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩ := d _ hT
  have hn : S.map (evalLeft f) ≠ ⊥ := by
    intro he
    have ht : T ≤ LinearMap.ker f := by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0 : evalLeft f z = 0 := by
        have : evalLeft f z ∈ S.map (evalLeft f) := ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker, ← evalLeft_right, h0, map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩ := d' _ hn
  refine ⟨l.comp (evalLeft f), ⟨z,hz,hzl⟩, fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy' := evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add, exp_add]
  ring
variable [Fintype ι] [DecidableEq ι]
def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t
theorem IsGauge.framed {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    Framed v g b (logDet v g b) := by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have : Nonempty (Basis ι K V) := ⟨b⟩
    exact ⟨b,0, isEmptyElim, fun _ => isEmptyElim, by simp [logDet, frameCost]⟩
  obtain ⟨a, ha⟩ := exists_frame v g b hε
  let c := (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn' := zero_lt_one.trans_le hn
  have hc0 := sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc : 0 ≤ c := div_nonneg hc0 hn'.le
  have hc' : c ≤ ε := (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a, fun i => log (g (a i)) - c, fun i => ?_, fun x i => ?_, ?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne', frameCost]
    ring
theorem IsGauge.logDet_of_framed {g : V → ℝ} (hg : IsGauge v g)
    {b : Basis ι K V} {t} (h : Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)) := by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩ := h ε hε
    have h' := hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩ := h ε hε
    have h' := le_logDet_of_repr (g := g) (v := v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he
theorem Good.cost_of_framed [Laws P] (hg : Good g) {b : Basis ι K V}
    {T : P → ℝ} {t} (hm : HasMean T t)
    (h : ∀ v, Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V) := by
  have h' v := (hg.isGauge v).logDet_of_framed (h v)
  have hc := hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
theorem det_tensorProduct (b a : Basis ι K V) (c d : Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl
theorem Framed.tensor {g : V → ℝ} {h : W → ℝ}
    {b : Basis ι K V} {c : Basis κ K W}
    {s t} (hs : Framed v g b s) (ht : Framed v h c t)
    (hg : IsSeminorm v g) (hh : IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t) := by
  intro ε hε
  obtain ⟨a, u, ha, hr, rfl⟩ := hs _ (half_pos hε)
  obtain ⟨d, w, hd, hd', rfl⟩ := ht _ (half_pos hε)
  refine ⟨a.tensorProduct d, fun i => u i.1 + w i.2, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring, exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring, exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct, map_mul, map_pow, map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow, log_pow, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : Good g) (hh : Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))
theorem det_dualBasis (b a : Basis ι K V) :
    b.dualBasis.det a.dualBasis = (b.det a)⁻¹ := by
  have hi := Basis.det_mul_det b a b
  rw [Basis.det_self] at hi
  rw [← eq_inv_of_mul_eq_one_right hi, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_transpose (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.dualBasis_repr]
theorem Framed.dual {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsGauge v g) :
    Framed v (dual v g) b.dualBasis (-t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨a.dualBasis, fun i => - w i, fun i => ?_, fun f i => ?_, ?_⟩
  · rw [← sub_eq_add_neg]
    exact hg.dual_le (exp_pos _).le (fun x => by simpa using hr x i)
  · rw [Basis.dualBasis_repr, sub_neg_eq_add, mul_comm]
    exact (hg.apply_le_dual f (a i)).trans
      (mul_le_mul_of_nonneg_left (ha i) (hg.dual_nonneg _))
  · rw [Finset.sum_neg_distrib, det_dualBasis, map_inv₀, log_inv]
    ring
theorem Good.cost_dual [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.dual v (g v)) ≤ - cost g ∧
    - cost g ≤ cost (fun v => Gauge.dual v (g v)) + finrank K V * log (finrank K V) := by
  let b := Module.finBasis K V
  have h := hg.dual.cost_of_framed (hg.hasMean_logDet b).neg
    (fun v => ((hg.isGauge v).framed b).dual (hg.isGauge v))
  rwa [show finrank K (V →ₗ[K] K) = _ from Subspace.dual_finrank_eq] at h
theorem det_pi_basis (b a : Basis ι K V) :
    (Pi.basis (fun _ : κ => b)).det (Pi.basis (fun _ : κ => a)) =
      b.det a ^ Fintype.card κ := by
  let e := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he : (Pi.basis (fun _ : κ => b)).toMatrix (Pi.basis (fun _ : κ => a)) =
      (Matrix.blockDiagonal (fun _ : κ => b.toMatrix a)).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l) : κ → V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Matrix.blockDiagonal_apply_eq, Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, map_zero, Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply, he, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, Basis.det_apply]
theorem Framed.copies {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _ : κ => b)) (Fintype.card κ * t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨Pi.basis (fun _ : κ => a), fun i => w i.2, fun i => ?_, fun x i => ?_, ?_⟩
  · rw [Pi.basis_apply, hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis, map_pow, log_pow, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]
omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.copies (ι := κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι := κ) (g v)) +
      finrank K (κ → V) * log (finrank K (κ → V)) := by
  let b := Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))
end OAI361461.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI361461.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}
def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
  ∀ i, ∃ j, ∀ x, f x j = b.repr x i
variable [Fintype I] [DecidableEq I]
private theorem basis_exchange (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (i : I) (j : J) (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V,
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  let t (k : I) := (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k : I) := b k - t k • b i
  have ho (k) (hk : k ≠ i) (l) : b.repr (A l) k = b.repr (b l) k := by
    simp [A, Finsupp.single_apply, Ne.symm hk]
  have hd : b.det A = (f (b i) j)⁻¹ := by
    have hm : b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i) := by
      ext k l
      rw [Matrix.updateRow_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply, hm, ← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one, A, t]
    field_simp; ring
  obtain ⟨a, ha⟩ := exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a, ?_, ?_, by rw [ha, hd], fun k => by simp [ha, A, t]⟩
  · have he : (LinearMap.proj j).comp f = a.coord i := by
      apply a.ext
      intro k
      rw [Basis.coord_apply, Basis.repr_self_apply, ha]
      simp [A, t, div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he : b.coord k = a.coord k := by
      apply a.ext
      intro l
      rw [Basis.coord_apply, Basis.coord_apply, a.repr_self_apply, ha,
        ho _ hk, b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x
variable {f : V →ₗ[K] (J → K)} {b : Basis I K V}
theorem Pivot.exchange (hb : Pivot f b) {i : I} {j : J} (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V, Pivot f a ∧
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  obtain ⟨a, ha, ho, hm⟩ := basis_exchange b f i j h
  refine ⟨a, fun k => ?_, ha, ho, hm⟩
  by_cases hk : k = i
  · subst k; exact ⟨_, ha⟩
  · obtain ⟨l, hl⟩ := hb k
    exact ⟨l, fun x => (hl x).trans (ho k hk x)⟩
omit [DecidableEq I] in
theorem exists_pivot (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a := by
  suffices ∀ s : Finset I, ∃ a : Basis I K V, ∀ i ∈ s, ∃ j, ∀ x, f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b', hb⟩ := ih
    have : ∃ j, f (b' i) j ≠ 0 := by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j, h⟩ := this
    obtain ⟨a, ha, ho, -⟩ := basis_exchange b' f i j h
    refine ⟨a, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_, ha⟩
    obtain ⟨l, hl⟩ := hb k hk
    exact ⟨l, fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩
omit [DecidableEq I] in
theorem finite_pivot [Finite J] : Set.Finite {b : Basis I K V | Pivot f b} := by
  let T := {b : Basis I K V // Pivot f b}
  choose j hj using (fun b : T => b.property)
  have hin : Function.Injective j := by
    intro b c h
    have he (x) (i) : b.val.repr x i = c.val.repr x i := by rw [← hj, ← hj, h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply, he, c.val.repr_self_apply])
  exact Finite.of_injective _ hin
omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α : AbsoluteValue K ℝ)
    (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i j, α (f (a i) j) ≤ 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun a : Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a, ha, fun i j => ?_⟩
  by_cases h : f (a i) j = 0
  · rw [h, map_zero]; exact zero_le_one
  obtain ⟨c, hc, -, -, hd, -⟩ := ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c, hd, map_mul, map_inv₀, ← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)
theorem exists_retraction [Finite J] [DecidableEq J] (α : AbsoluteValue K ℝ)
    (f : V →ₗ[K] (J → K)) (hf : Function.Injective f) :
    ∃ p : (J → K) →ₗ[K] V, (∀ x, p (f x) = x) ∧
      (∀ j i, α (f (p (Pi.single j 1)) i) ≤ 1) ∧
      (∀ j i, α ((Pi.single j (1 : K) : J → K) i - f (p (Pi.single j 1)) i) ≤ 1) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_small α (Module.finBasis K V) hf
  choose j hj using ha
  have hin : Function.Injective j := by
    intro i k h
    by_contra hik
    have he := hj i (a i)
    rw [h, hj, Basis.repr_self_apply, Basis.repr_self_apply, if_neg hik, if_pos rfl] at he
    exact zero_ne_one he
  let p : (J → K) →ₗ[K] V := a.equivFun.symm.toLinearMap.comp
    (LinearMap.pi (fun i => LinearMap.proj (φ := fun _ => K) (j i)))
  have hp x i : a.repr (p x) i = x (j i) := by
    rw [← Basis.equivFun_apply]
    change a.equivFun (a.equivFun.symm (fun k => x (j k))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hr x : p (f x) = x := a.ext_elem (fun i => by rw [hp, hj])
  refine ⟨p, hr, ?_⟩
  rw [← forall_and]
  intro k
  rw [← forall_and]
  intro l
  by_cases h : k ∈ Set.range j
  · obtain ⟨i, rfl⟩ := h
    have he : p (Pi.single (j i) 1) = a i := by
      apply a.ext_elem
      intro m
      rw [hp, Basis.repr_self_apply]
      by_cases him : i = m
      · simp [him]
      rw [Pi.single_eq_of_ne (hin.ne (Ne.symm him)), if_neg him]
    rw [he]
    refine ⟨hs i l, ?_⟩
    by_cases hl : l = j i
    · rw [hl, Pi.single_eq_same, hj, Basis.repr_self_apply, if_pos rfl, sub_self, map_zero]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne hl, zero_sub, α.map_neg]
      exact hs ..
  · have he : p (Pi.single k 1) = 0 := by
      apply a.ext_elem
      intro i
      rw [hp, Pi.single_eq_of_ne (show j i ≠ k from fun e => h ⟨i,e⟩)]
      simp
    rw [he, map_zero, Pi.zero_apply, map_zero, sub_zero]
    refine ⟨zero_le_one, ?_⟩
    by_cases hl : l = k
    · simp [hl]
    rw [Pi.single_eq_of_ne hl, map_zero]
    exact zero_le_one
omit [DecidableEq I] in
theorem exists_pivot_with {S : Type*} [Finite S]
    (b : Basis I K V) (hf : Function.Injective f)
    (t : S → J) (ht : Function.Surjective (fun x s => f x (t s))) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ s, ∃ i, ∀ x, f x (t s) = a.repr x i := by
  cases nonempty_fintype S
  suffices ∀ u : Finset S, ∃ a : Basis I K V, Pivot f a ∧
      ∀ s ∈ u, ∃ i, ∀ x, f x (t s) = a.repr x i by simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using exists_pivot b hf
  | insert s u hs ih =>
    obtain ⟨a, ha, ho⟩ := ih
    obtain ⟨x, hx⟩ := ht (Pi.single s 1)
    have : ∃ i, a.repr x i ≠ 0 ∧ f (a i) (t s) ≠ 0 := by
      by_contra! hn
      have h := congrFun hx s
      dsimp only at h
      rw [← a.sum_repr x, map_sum, Finset.sum_apply, Pi.single_eq_same] at h
      exact zero_ne_one ((Finset.sum_eq_zero (by
        intro i _
        rw [map_smul, Pi.smul_apply]
        by_cases he : a.repr x i = 0
        · rw [he, zero_smul]
        · rw [hn i he, smul_zero])).symm.trans h)
    obtain ⟨i, hi, hn⟩ := this
    obtain ⟨a', ha', he, ho', -⟩ := ha.exchange hn
    refine ⟨a', ha', fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨_, he⟩
    obtain ⟨k, hk⟩ := ho r hr
    have ne : k ≠ i := by
      rintro rfl
      apply hi
      rw [← hk]
      exact (congrFun hx r).trans (Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
    exact ⟨k, fun y => (hk y).trans (ho' k ne y)⟩
omit [Fintype I] [DecidableEq I] in
theorem Pivot.le_test [Finite J] (hb : Pivot f b) (v : P) (x : V) (i) :
    abv v (b.repr x i) ≤ test v f x := by
  obtain ⟨j, hj⟩ := hb i
  rw [← hj]
  exact Gauge.le_test ..
omit [Fintype I] [DecidableEq I] in
theorem Pivot.injective (hb : Pivot f b) : Function.Injective f := by
  intro x y h
  apply b.ext_elem
  intro i
  obtain ⟨j, hj⟩ := hb i
  rw [← hj, ← hj, h]
variable [Finite J]
theorem Pivot.logDet_lower (hb : Pivot f b) (v : P) :
    0 ≤ logDet v (test v f) b + finrank K V * arch v (log (finrank K V)) := by
  have h := le_logDet_of_repr_const (v := v) (g := test v f) b 0
    (fun x i => by rw [exp_zero, one_mul]; exact hb.le_test ..)
  linear_combination h
theorem Pivot.entry_le (hb : Pivot f b) (v : P) (i j) :
    abv v (f (b i) j) ≤
      exp (logDet v (test v f) b + finrank K V * arch v (log (finrank K V))) := by
  by_cases h : f (b i) j = 0
  · rw [h, map_zero]; exact (exp_pos _).le
  obtain ⟨c, hc, -, -, hd, -⟩ := hb.exchange h
  have h' := hc.logDet_lower v
  rw [(isGauge_test v hb.injective).logDet_change b c, hd, map_inv₀, log_inv] at h'
  rw [← log_le_iff_le_exp ((abv v).pos h)]
  linear_combination h'
omit [DecidableEq I] in
theorem exists_pivot_unit (v : P) (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i, test v f (a i) ≤ 1 := by
  obtain ⟨a, ha, hs⟩ := exists_pivot_small (abv v) b hf
  exact ⟨a, ha, fun i => test_le zero_le_one (hs i)⟩
omit [DecidableEq I] in
theorem Pivot.exists_height_bound [Laws P] (hb : Pivot f b) :
    ∃ E : P → ℝ,
      HasMean E (cost (fun v : P => test v f) + finrank K V * log (finrank K V)) ∧
      (∀ v, 0 ≤ E v) ∧ ∀ v i j, abv v (f (b i) j) ≤ exp (E v) := by
  exact ⟨_, ((good_test hb.injective).hasMean_logDet b).add
    ((hasMean_arch _).const_mul _), hb.logDet_lower, hb.entry_le⟩
theorem cost_test_lower [Laws P] (hf : Function.Injective f) :
    0 ≤ cost (fun v : P => test v f) + finrank K V * log (finrank K V) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨b, hb⟩ := exists_pivot (Module.finBasis K V) hf
  obtain ⟨E, he, h0, -⟩ := hb.exists_height_bound (P := P)
  exact hasMean_zero.le he h0
theorem tensor_test_le (hf : Function.Injective f) {v : P} {h : W → ℝ}
    (hh : IsSeminorm v h) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ j, h (evalLeft ((LinearMap.proj j).comp f) z) ≤ C) :
    tensor v (test v f) h z ≤ exp (arch v (log (finrank K V))) * C := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_unit v (Module.finBasis K V) hf
  conv_lhs => rw [← sum_evalLeft a z]
  conv_rhs => rw [Module.finrank_eq_card_basis a]
  apply (isSeminorm_tensor ..).sum_bound' hC
  intro i
  refine ((isSeminorm_test v f).tensor_tmul_le hh ..).trans ?_
  obtain ⟨j, hj⟩ := ha i
  rw [← show (LinearMap.proj j).comp f = a.coord i from LinearMap.ext hj]
  exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)
variable {L : Type*} [Finite L]
theorem tensor_test_test_le (hf : Function.Injective f) (g : W →ₗ[K] (L → K))
    (t : J → L → V ⊗[K] W →ₗ[K] K)
    (ht : ∀ j k x y, t j k (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C) (hz : ∀ j k, abv v (t j k z) ≤ C) :
    tensor v (test v f) (test v g) z ≤ exp (arch v (log (finrank K V))) * C := by
  refine tensor_test_le hf (isSeminorm_test ..) z hC (fun j => test_le hC fun k => ?_)
  have h (u : V ⊗[K] W) : g (evalLeft ((LinearMap.proj j).comp f) u) k = t j k u := by
    induction u with
    | zero => simp
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hz ..
theorem le_tensor_test_test (f : V →ₗ[K] (J → K)) (g : W →ₗ[K] (L → K))
    (t : V ⊗[K] W →ₗ[K] K) (j : J) (k : L)
    (ht : ∀ x y, t (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) :
    abv v (t z) ≤ tensor v (test v f) (test v g) z := by
  refine ((isSeminorm_abv v).comp t).le_tensor (fun x y => ?_) z
  rw [ht, map_mul]
  exact mul_le_mul (le_test ..) (le_test ..) ((abv v).nonneg _) (test_nonneg ..)
end OAI361461.Arith.Gauge
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace Cover
open scoped Polynomial
open PowerSeries
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : Type}
variable {R : Type} [CommRing R] {σ : k →+* R} {z : R}
variable {I : Type} [Fintype I]
def fiberTaylor (p : A.Fiber σ z) : A.Fiber (C.comp σ) (C z + X) :=
  ⟨A.taylor p.1, by change A.taylor p.1 A.t = _; rw [A.taylor_t, p.2]⟩
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
include h
variable [Nontrivial R]
theorem taylor : A.IsSplitting (fun i => fiberTaylor (x i)) := by
  classical
  have hz : IsUnit (L.d.eval₂ (C.comp σ) (C z + X)) := by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, ← RingHom.comp_assoc]
    simpa using h.good
  let b := (Module.finBasisOfFinrankEq L.R A h.card.symm).reindex (Fintype.equivFin I).symm
  rw [iff_isUnit_det b hz, isUnit_iff_constantCoeff, RingHom.map_det]
  convert (iff_isUnit_det b h.good).mp h using 2
  ext i j
  exact A.constantCoeff_taylor _ _
end IsSplitting
theorem coe_taylor_map (f : k[X]) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) = f.eval₂ (C.comp σ) (C z + X) := by
  suffices Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.taylorAlgHom z).toRingHom.comp
      (Polynomial.mapRingHom σ)) = Polynomial.eval₂RingHom (C.comp σ) (C z + X) from
    DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext <;> simp [add_comm]
namespace IsSplitting
variable {x : I → A.Fiber σ z} (h : A.IsSplitting x)
variable [Nontrivial R]
include h
theorem tracePoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) :
    (Polynomial.taylor z ((A.tracePoly u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  rw [coe_taylor_map]
  exact h.taylor.eval₂_tracePoly F hu
theorem trace_taylor_poly {u : A} {f : k[X]}
    (hf : algebraMap k[X] L.R f = Algebra.trace L.R A u) :
    (Polynomial.taylor z (f.map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u := by
  have := h.taylor.trace u
  rw [← hf, L.sol_poly, L.eval_t, ← coe_taylor_map] at this
  exact this
theorem coordPoly_taylor (F : A.Frame ι)
    {u : A} (hu : u ∈ A.reg) (j : ι) :
    (Polynomial.taylor z ((F.coordPoly j u).map σ) : R⟦X⟧) =
      ∑ i, A.taylor (x i).1 u * A.taylor (x i).1 (A.traceDual F.toBasis j) := by
  simp_rw [← map_mul]
  apply h.trace_taylor_poly
  rw [A.trace_traceDual, F.algebraMap_coordPoly hu]
end IsSplitting
end Cover
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
variable {m n : ℤ} {u : A}
section scalar
variable (A)
def Wpoly (m n : ℤ) (f : k[X]) (hf : f.natDegree + m ≤ n) :
    A.W m →ₗ[k] A.W n where
  toFun u := ⟨algebraMap k[X] A f * (u : A), A.W_mono hf <|
    mul_mem_W (A.polynomial_mem_W (fun _ => le_rfl)) u.property⟩
  map_add' _ _ := Subtype.ext (mul_add ..)
  map_smul' _ _ := Subtype.ext (mul_smul_comm ..)
@[simp] theorem Wpoly_val {f : k[X]} (hf : f.natDegree + m ≤ n)
    (u : A.W m) :
    (A.Wpoly m n f hf u : A) = algebraMap k[X] A f * (u : A) := rfl
theorem mul_poly_injective {f : k[X]} (hne : f ≠ 0) :
    Function.Injective ((algebraMap k[X] A f) * ·) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A]
  simp_rw [← Algebra.smul_def]
  exact smul_right_injective A ((map_ne_zero_iff _ L.injective).mpr hne)
theorem Wpoly_injective {f : k[X]} (hf : f.natDegree + m ≤ n)
    (hne : f ≠ 0) :
    Function.Injective (A.Wpoly m n f hf) :=
  fun _ _ h => Subtype.ext <| A.mul_poly_injective hne (congrArg Subtype.val h)
def Wshift (c : k) (l : ℕ) (hlt : l + m ≤ n) : A.W m →ₗ[k] A.W n :=
  A.Wpoly m n ((X - C c)^l) (by simpa using hlt)
theorem algebraMap_shift (c : k) (l : ℕ) :
    algebraMap k[X] A ((X - C c)^l) =
      (A.t - algebraMap k A c)^l := by
  rw [map_pow, map_sub, ← t_eq, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
theorem shift_mem (c : k) (l : ℕ) :
    (A.t - algebraMap k A c)^l ∈ A.W l := by
  rw [← A.algebraMap_shift]
  exact A.polynomial_mem_W (fun _ => by simp)
@[simp] theorem Wshift_val (c : k) (l : ℕ) (hlt : l + m ≤ n)
    (u : A.W m) :
    (A.Wshift c l hlt u : A) = (A.t - algebraMap k A c)^l * (u : A) := by
  rw [Wshift, Wpoly_val, algebraMap_shift]
theorem Wshift_injective (c : k) (l : ℕ) (hlt : l + m ≤ n) :
    Function.Injective (A.Wshift c l hlt) :=
  A.Wpoly_injective _ (pow_ne_zero l (X_sub_C_ne_zero _))
end scalar
def Wjets (A : Cover L) (m : ℤ) (c : k) (l : ℕ) :
    A.W m →ₗ[k] (A.Fiber (.id k) c × Fin l → k) :=
  A.jets c l ∘ₗ (A.W m).subtype
theorem Wjets_apply (c : k) (l : ℕ) (x : A.W m) :
    A.Wjets m c l x = A.jets c l x := rfl
variable {ι : Type} {c : k} {l : ℕ}
theorem jets_shift_zero (c : k) (l : ℕ) (u : A) :
    A.jets c l ((A.t - algebraMap k A c)^l * u) = 0 := by
  ext i
  rw [jets_shift, if_neg (not_le.mpr i.2.isLt)]
  rfl
namespace Frame
variable (F : A.Frame ι) (hs : A.IsSplitting (fun p : A.Fiber (.id k) c => p))
include hs
theorem dvd_coordPoly_of_jets_zero (hu : u ∈ A.reg) (hz : A.jets c l u = 0) (i : ι) :
    (X - C c)^l ∣ F.coordPoly i u := by
  have hd : PowerSeries.X ^ l ∣ (Polynomial.taylor c (F.coordPoly i u) : PowerSeries k) := by
    rw [← Polynomial.map_id (p := F.coordPoly i u), hs.coordPoly_taylor F hu]
    exact Finset.dvd_sum (fun p _ => dvd_mul_of_dvd_left
      (PowerSeries.X_pow_dvd_iff.mpr ((A.jets_zero_iff ..).mp hz p)) _)
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  simpa [taylor_apply] using PowerSeries.X_pow_dvd_iff.mp hd
include F
theorem jets_zero_iff (hu : u ∈ A.W m) :
    A.jets c l u = 0 ↔
      ∃ v ∈ A.W (m - l), u = (A.t - algebraMap k A c)^l * v := by
  constructor
  · intro hz
    have := F.finiteIndex
    let := Fintype.ofFinite ι
    choose f hf using F.dvd_coordPoly_of_jets_zero hs hu.1 hz
    let v := ∑ i, f i • F i
    have hv : v ∈ A.reg :=
      A.reg.sum_mem (fun i _ => A.reg.smul_mem (F.mem_reg i) _)
    have h : algebraMap k[X] A ((X - C c)^l) * v = u := by
      simp only [v, ← Algebra.smul_def, Finset.smul_sum, smul_smul, ← hf]
      exact F.sum_coordPoly hu.1
    refine ⟨v, ?_, (A.algebraMap_shift c l ▸ h.symm)⟩
    have := (F.mul_mem_W_iff (pow_ne_zero l (X_sub_C_ne_zero c)) hv).mp (h.symm ▸ hu)
    simpa using this
  · rintro ⟨v, _, rfl⟩; exact jets_shift_zero ..
theorem zero_of_jets_zero (hlt : m < l) (hu : u ∈ A.W m) (hz : A.jets c l u = 0) :
    u = 0 := by
  obtain ⟨v, hv, rfl⟩ := (F.jets_zero_iff hs hu).mp hz
  rw [F.W_neg (by omega), Submodule.mem_bot] at hv
  rw [hv, mul_zero]
theorem Wjets_injective (hlt : m < l) :
    Function.Injective (A.Wjets m c l) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    Subtype.ext (F.zero_of_jets_zero hs hlt x.property hx)
theorem ker_Wjets (he : l + n = m) :
    LinearMap.ker (A.Wjets m c l) =
      LinearMap.range (A.Wshift c l he.le) := by
  ext x : 1
  rw [LinearMap.mem_ker, Wjets_apply, F.jets_zero_iff hs x.property,
    show m - l = n by omega, LinearMap.mem_range]
  simp only [Subtype.ext_iff, Wshift_val, Subtype.exists]
  simp [eq_comm]
theorem finrank_range_Wjets (m : ℤ) (l : ℕ) :
    finrank k (LinearMap.range (A.Wjets m c l)) + finrank k (A.W (m - l)) =
      finrank k (A.W m) := by
  have := F.finite_W m
  have := (A.Wjets m c l).finrank_range_add_finrank_ker
  rwa [F.ker_Wjets hs (n := m - l) (by omega),
    LinearMap.finrank_range_of_inj (A.Wshift_injective ..)] at this
omit hs in
theorem finrank_add_deg (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    finrank k (A.W (m - l)) + A.deg * l = finrank k (A.W m) := by
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  have e : A.deg * l = ∑ _i : ι, l := by
    simp [deg, finrank_eq_card_basis F.toBasis]
  rw [F.finrank_W, F.finrank_W, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize hlt i
  omega
theorem Wjets_surjective (hlt : ∀ i, (F.wt i : ℤ) + l ≤ m + 1) :
    Function.Surjective (A.Wjets m c l) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hs.card]
  have := F.finrank_add_deg hlt
  have := F.finrank_range_Wjets hs m l
  omega
omit hs in
theorem finrank_W_le (m : ℤ) :
    finrank k (A.W m) ≤ A.deg * (m + 1).toNat := by
  have := F.finiteIndex
  let := Fintype.ofFinite ι
  rw [F.finrank_W, deg, finrank_eq_card_basis F.toBasis]
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show (m - F.wt i + 1).toNat ≤ (m + 1).toNat by omega))
end Frame
end Cover
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
abbrev D (L : Line k) := L.d.natDegree + 1
abbrev Sheet (A : Cover L) (c : k) := A.Fiber (.id k) c
abbrev J (A : Cover L) (c : k) (l : ℕ) := Sheet A c × Fin l
abbrev Ordinary (A : Cover L) (c : k) :=
  A.IsSplitting (fun p : Sheet A c => p)
theorem D_pos (L : Line k) : 0 < D L := Nat.succ_pos _
def Framed (A : Cover L) : Prop :=
  ∃ F : A.Frame (Fin A.deg), (∀ i, F.wt i ≤ D L) ∧
    ∀ i, L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ))
def jet (p : Sheet A c) (i : ℕ) : A →ₗ[k] k where
  toFun f := coeff i (A.taylor p.val f)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [taylor_smul]
theorem jet_apply (p : Sheet A c) (i : ℕ) (f : A) :
    jet p i f = coeff i (A.taylor p.val f) := rfl
theorem jet_shift (p : Sheet A c) (i j : ℕ) (f : A) :
    jet p i ((A.t - algebraMap k A c)^j * f) =
      if j ≤ i then jet p (i-j) f else 0 := by
  simp only [jet_apply, map_mul, map_pow, A.fiber_taylor_sub, coeff_X_pow_mul']
def tail (c : k) (l j : ℕ) (f : A) : J A c l → k :=
  fun i => jet i.1 (j + i.2.val) f
structure Witness (g : A) : Prop where
  clear : L.d • g ∈ A.W (D L)
  test {f : A} {n : ℤ} (hf : f ∈ A.W n) :
    Algebra.trace L.R A (f * g) ∈ L.Bdd n
section Formula
variable {ι : Type} [Fintype ι] (F : A.Frame ι) (r : ι → k[X])
theorem witness_sum (hd : ∀ i,
      L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ)))
    (hr : ∀ i, (r i).natDegree ≤ F.wt i) :
    Witness (∑ i, r i • A.traceDual F.toBasis i) where
  clear := by
    rw [Finset.smul_sum]
    refine (A.W _).sum_mem (fun i _ => ?_)
    rw [smul_comm, Algebra.smul_def]
    exact A.W_mono (show F.wt i + (D L - (F.wt i : ℤ)) ≤ D L by omega)
      (mul_mem_W (A.polynomial_mem_W (fun _ => by exact_mod_cast hr i)) (hd i))
  test {f n} hf := by
    rw [Finset.mul_sum, map_sum]
    refine (L.Bdd _).sum_mem (fun i _ => ?_)
    rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (R := k[X]) L.R,
      map_smul, smul_eq_mul, trace_traceDual]
    exact L.Bdd_mono (show F.wt i + (n - F.wt i) ≤ n by omega)
      (L.mul_mem_Bdd
        (L.algebraMap_mem_Bdd.mpr (fun _ => by exact_mod_cast hr i))
        (F.mem_W_iff.mp hf i))
private theorem reconstruct (hs : Ordinary A c)
    (z : Sheet A c → k⟦X⟧) (p : Sheet A c) :
    ∑ i, (∑ q : Sheet A c, z q * A.taylor q.1 (F i)) *
      A.taylor p.1 (A.traceDual F.toBasis i) = z p := by
  classical
  have h (q : Sheet A c) :
      ∑ i, A.taylor q.1 (F i) * A.taylor p.1 (A.traceDual F.toBasis i) =
        if q = p then 1 else 0 :=
    hs.taylor.dot F.toBasis q p
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp
end Formula
theorem witnesses (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} {z : Sheet A c → k⟦X⟧}
    (h : ∀ f ∈ A.W (m - 1 : ℤ),
      coeff m (∑ p, z p * A.taylor p.1 f) = 0) :
    ∃ g : A, Witness g ∧ ∀ p i, i ≤ m → jet p i g = coeff i (z p) := by
  obtain ⟨F, _, hd⟩ := hF
  let b (i : Fin A.deg) := ∑ p, z p * A.taylor p.1 (F i)
  let r (i : Fin A.deg) := Polynomial.taylor (-c) (trunc (m+1) (b i))
  refine ⟨_, witness_sum F r hd ?_, ?_⟩
  · intro i
    rw [Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_trunc]
    split
    · have e := h _ (A.W_mono (by omega)
        (mul_mem_W (A.shift_mem c (m-n)) (F.mem_W i)))
      simp_rw [map_mul, map_pow, A.fiber_taylor_sub,
        mul_left_comm (z _) (X ^ _), ← Finset.mul_sum] at e
      rwa [coeff_X_pow_mul', if_pos (by omega), show m-(m-n) = n by omega] at e
    · rfl
  · intro p j hj
    rw [← reconstruct F hs z p, jet_apply, ← sub_eq_zero, ← map_sub]
    refine (X_pow_dvd_iff (n := m+1)).mp ?_ j (by omega)
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, ← sub_mul, fiber_taylor_poly]
    apply dvd_mul_of_dvd_left
    change X ^ (m+1) ∣ (Polynomial.taylor c (r i) : k⟦X⟧) - b i
    refine X_pow_dvd_iff.mpr (fun k hk => ?_)
    simp [r, Polynomial.taylor_taylor, coeff_trunc, hk]
theorem Witness.zero_coeff (hs : Ordinary A c) {g : A} (hg : Witness g)
    {f : A} {n : ℕ} (hf : f ∈ A.W (n - 1 : ℤ)) :
    coeff n (∑ p : Sheet A c, A.taylor p.1 f * A.taylor p.1 g) = 0 := by
  obtain ⟨r, hr, e⟩ := L.mem_Bdd.mp (hg.test hf)
  simp_rw [← map_mul]
  rw [← hs.trace_taylor_poly e, Polynomial.map_id, Polynomial.coeff_coe]
  by_cases hz : r = 0
  · simp [hz]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  specialize hr hz
  omega
def row (c : k) (m : ℕ) (g : A) : J A c (m+1) → k :=
  fun i => jet i.1 (m-i.2.val) g
private theorem coeff_mul_split (f g : k⟦X⟧) (m j : ℕ) :
    coeff (j+m) (f*g) =
      (∑ i : Fin j, coeff (j+m-i.val) g * coeff i.val f) +
        (∑ i : Fin (m+1), coeff (m-i.val) g * coeff (j+i.val) f) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (j+m).succ = j+(m+1) from rfl, Finset.sum_range_add _ j (m+1), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm, show ∀ i, j+m-(j+i) = m-i by omega]
theorem Witness.pair (hs : Ordinary A c) {g : A} (hg : Witness g)
    {m j : ℕ} {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) :
    row c m g ⬝ᵥ tail c (m+1) j f =
      -∑ i : J A c j, jet i.1 (j + m - i.2.val) g * A.jets c j f i := by
  have h := hg.zero_coeff hs (n := j + m)
    (A.W_mono (by omega) hf)
  simp_rw [map_sum, coeff_mul_split, Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h
theorem witness_row (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} (r : J A c (m+1) → k)
    (h : ∀ f ∈ A.W (m - 1 : ℤ), r ⬝ᵥ A.jets c (m+1) f = 0) :
    ∃ g : A, Witness g ∧ row c m g = r := by
  let z (p : Sheet A c) :=
    mk (fun n => r (p, ⟨m-n, by omega⟩))
  have hz (p : Sheet A c) (i : Fin (m+1)) :
      coeff (m-i.val) (z p) = r (p, i) := by
    rw [coeff_mk]
    congr
    omega
  obtain ⟨g, hg, e⟩ := witnesses hs hF (m := m) (z := z) (by
    intro f hf
    rw [map_sum, ← h f hf, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm]
    simpa [hz, jets_apply] using coeff_mul_split (A.taylor p.1 f) (z p) m 0)
  refine ⟨g, hg, ?_⟩
  funext ⟨p, i⟩
  exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)
end RCost
end OAI361461.Curves
namespace OAI361461.Curves
namespace RCost
open Cover PowerSeries
variable {k : Type} [Field k]
structure Carry (α : AbsoluteValue k ℝ) (N : ℕ) (r : ℝ) : Prop where
  one : 1 ≤ r
  size : IsNonarchimedean α ∨ (N : ℝ) ≤ r
variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}
namespace Carry
variable (h : Carry α N r)
include h
theorem nonneg : 0 ≤ r := zero_le_one.trans h.one
theorem mono {N' : ℕ} {r' : ℝ} (hN : N' ≤ N) (hr : r ≤ r') :
    Carry α N' r' :=
  ⟨h.one.trans hr, h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩
theorem sum {ι : Type*} {s : Finset ι} {f : ι → k} (hs : s.card ≤ N)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, α (f i) ≤ M) :
    α (∑ i ∈ s, f i) ≤ r*M := by
  rcases h.size with hv | hN
  · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
    rcases Finset.eq_empty_or_nonempty s with rfl | ht
    · simpa using hM
    exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
  · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM
theorem add {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x + y) ≤ r*M := by
  simpa using h.sum (f := ![x,y]) (s := Finset.univ) (by simpa using hN)
    ((α.nonneg _).trans hx) (by intro i _; fin_cases i <;> assumption)
theorem sub {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x - y) ≤ r*M := by
  rw [sub_eq_add_neg]
  exact h.add hN hx (by rwa [α.map_neg])
end Carry
def ShortPS (α : AbsoluteValue k ℝ) (l : ℕ) (f : k⟦X⟧) (M : ℝ) : Prop :=
  ∀ i, i < l → α (coeff i f) ≤ M
variable {l : ℕ}
namespace ShortPS
theorem mono {l' : ℕ} {M' : ℝ} {f : k⟦X⟧} (hf : ShortPS α l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortPS α l' f M' :=
  fun i hi => (hf i (hi.trans_le hl)).trans hM
theorem one : ShortPS α l 1 1 := by
  intro i hi
  rw [coeff_one]
  split <;> simp
theorem mul {f g : k⟦X⟧} {m : ℝ}
    (hf : ShortPS α l f m) (hg : ShortPS α l g M) (h : Carry α N r) (hl : l ≤ N) :
    ShortPS α l (f*g) (r*(m*M)) := by
  intro i hi
  have hm := (α.nonneg _).trans (hf i hi)
  have hM := (α.nonneg _).trans (hg i hi)
  rw [coeff_mul]
  apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
  rintro ⟨a,b⟩ hab
  have : a+b = i := by simpa using hab
  rw [map_mul]
  exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm
end ShortPS
variable {L : Line k} {A : Cover L} {c : k} {f : A}
def ShortJet (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (f : A) (M : ℝ) : Prop :=
  ∀ p : Sheet A c, ∀ i, i < l → α (jet p i f) ≤ M
namespace ShortJet
theorem mono {l' : ℕ} {M' : ℝ} (hf : ShortJet α c l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortJet α c l' f M' :=
  fun p i hi => (hf p i (hi.trans_le hl)).trans hM
theorem jets (hf : ShortJet α c l f M) (i : J A c l) :
    α (A.jets c l f i) ≤ M :=
  hf i.1 _ i.2.isLt
theorem of_jets (hf : ∀ i, α (A.jets c l f i) ≤ M) : ShortJet α c l f M :=
  fun p i hi => hf (p, ⟨i, hi⟩)
theorem of_row {m : ℕ} (hf : ∀ i, α (row c m f i) ≤ M) : ShortJet α c (m+1) f M := by
  intro p i hi
  rw [← show m - (m-i) = i by omega]
  exact hf (p, ⟨m-i, by omega⟩)
theorem ps (hf : ShortJet α c l f M) (p : Sheet A c) :
    ShortPS α l (A.taylor p.1 f) M :=
  hf p
theorem shift {l' : ℕ} (hf : ShortJet α c l f M) (hM : 0 ≤ M) (j : ℕ)
    (hl : l' ≤ j + l) :
    ShortJet α c l' ((A.t - algebraMap k A c)^j * f) M := by
  intro p i hi
  rw [jet_shift]
  split
  · exact hf p _ (by omega)
  · simpa
theorem of_shift {l' : ℕ} {j : ℕ}
    (hf : ShortJet α c l ((A.t - algebraMap k A c)^j * f) M)
    (hl : j + l' ≤ l) : ShortJet α c l' f M := by
  intro p i hi
  simpa [jet_shift] using hf p (i+j) (by omega)
end ShortJet
def boundary (L : Line k) (c a : k) : k⟦X⟧ :=
  C a * (Polynomial.taylor c L.d : k⟦X⟧)
theorem taylor_boundary (p : Sheet A c) (a : k) (f : A) :
    A.taylor p.1 (a • L.d • f) = boundary L c a * A.taylor p.1 f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    taylor_algebraMap, fiber_taylor_poly, RingHom.id_apply, ← mul_assoc]
  rfl
structure Boundary (α : AbsoluteValue k ℝ) (L : Line k) (c a : k) (l : ℕ)
    (r : ℝ) : Prop where
  unit : IsUnit (boundary L c a)
  short : ShortPS α l (boundary L c a) r
  inv : ShortPS α l (boundary L c a)⁻¹ r
namespace Boundary
variable {a : k} (hb : Boundary α L c a l r)
include hb
theorem mono {l' : ℕ} {r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    Boundary α L c a l' r' :=
  ⟨hb.unit, hb.short.mono hl hr, hb.inv.mono hl hr⟩
theorem forward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l f M) :
    ShortJet α c l (a • L.d • f) (r*(r*M)) := by
  intro p i hi
  rw [jet_apply, taylor_boundary]
  exact hb.short.mul (hf.ps p) h hl i hi
theorem backward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l (a • L.d • f) M) :
    ShortJet α c l f (r*(r*M)) := by
  intro p i hi
  have := hb.inv.mul (hf.ps p) h hl i hi
  rwa [taylor_boundary, ← mul_assoc, PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
    one_mul] at this
end Boundary
structure Local (α : AbsoluteValue k ℝ) (A : Cover L) (c : k)
    (l : ℕ) (r : ℝ) : Prop where
  ord : Ordinary A c
  frame : Framed A
  carry : Carry α (l*(A.deg+1)) r
  boundary : ∃ a, Boundary α L c a l r
  grow {n : ℕ} (hn : n < l) {f : A} (hf : f ∈ A.W n) {M : ℝ}
    (hM : 0 ≤ M) (hs : ShortJet α c (n+1) f M) :
    ShortJet α c l f (r*M)
namespace Local
variable (h : Local α A c l r)
include h
theorem one : 1 ≤ r := h.carry.one
theorem nonneg : 0 ≤ r := h.carry.nonneg
theorem carry_l : Carry α l r :=
  h.carry.mono (by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl
theorem carry_j {j : ℕ} (hj : j ≤ l) :
    Carry α (Fintype.card (J A c j)) r := by
  refine h.carry.mono ?_ le_rfl
  rw [Fintype.card_prod, Fintype.card_fin, h.ord.card, Nat.mul_comm]
  exact Nat.mul_le_mul hj (by omega)
theorem witness (hl : D L < l) {g : A} (hg : Witness g) (hM : 0 ≤ M)
    (hs : ShortJet α c (D L + 1) g M) :
    ShortJet α c l g (r^5*M) := by
  obtain ⟨a, hb⟩ := h.boundary
  have := (hb.mono hl le_rfl).forward h.carry_l hl hs
  have hr := h.nonneg
  have := h.grow hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
  exact (hb.backward h.carry_l le_rfl this).mono le_rfl (by apply le_of_eq; ring)
theorem dual_tail {m j : ℕ} (hm : D L ≤ m) (hl : j + m < l)
    (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    {t : J A c (m+1) → k}
    (ht : ∀ x ∈ A.W (m-1 : ℤ), t ⬝ᵥ A.jets c (m+1) x = 0)
    (hb : ∀ i, α (t i) ≤ 1) :
    α (t ⬝ᵥ tail c (m+1) j f) ≤ r^6*M := by
  obtain ⟨g, hg, rfl⟩ := witness_row h.ord h.frame t ht
  have hgs : ShortJet α c l g (r^5) := by
    simpa only [mul_one] using h.witness (by omega) hg zero_le_one
      ((ShortJet.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
  rw [hg.pair h.ord hf, α.map_neg, show r^6*M = r*(r^5*M) by ring]
  have hr := h.nonneg
  refine (h.carry_j (j := j) (by omega)).sum (by simp) (by positivity)
    (fun i _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hgs _ _ (by omega)) (hs.jets i) (α.nonneg _) (by positivity)
end Local
end RCost
end OAI361461.Curves
namespace OAI361461.Curves
namespace RCost
open PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {α : AbsoluteValue k ℝ} {l : ℕ} {r : ℝ}
private theorem geometric_coeff (a : k) (n : ℕ) :
    coeff n (1 - C a * X)⁻¹ = a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (coeff (n+1))
      (PowerSeries.mul_inv_cancel (1 - C a * X) (by simp)).symm
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih] at h
    rw [pow_succ', ← sub_eq_zero, ← h]
    simp [coeff_one]
private theorem geometric_short (hr : 1 ≤ r) (a : k) (ha : α a ≤ r) :
    ShortPS α l (1 - C a * X) (r ^ l) ∧
      ShortPS α l (1 - C a * X)⁻¹ (r ^ l) := by
  constructor
  · intro i hi
    rw [map_sub, coeff_one, coeff_C_mul, coeff_X]
    have h : 1 ≤ r^l := one_le_pow₀ hr
    have h' := ha.trans (le_self_pow₀ hr (by omega : l ≠ 0))
    rcases i with _|_|i
    · simpa
    · simpa [α.map_neg]
    · simpa using zero_le_one.trans h
  · intro i hi
    rw [geometric_coeff, map_pow]
    exact (pow_le_pow_left₀ (α.nonneg _) ha _).trans (pow_le_pow_right₀ hr hi.le)
private def normPoly (c : k) (p : k[X]) : k⟦X⟧ :=
  C (p.eval c)⁻¹ * (Polynomial.taylor c p : k⟦X⟧)
private theorem normPoly_mul (c : k) (p q : k[X]) :
    normPoly c (p*q) = normPoly c p * normPoly c q := by
  simp [normPoly, Polynomial.taylor_mul]
  ring
private theorem normPoly_of_constant (c : k) {p : k[X]} (hp : p.natDegree = 0)
    (hne : p.eval c ≠ 0) : normPoly c p = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at hne ⊢
  simp only [Polynomial.eval_C] at hne
  simp [normPoly, ← map_mul, hne]
private theorem normPoly_linear (c a : k) (hne : a - c ≠ 0) :
    normPoly c (Polynomial.X - Polynomial.C a) = 1 - C (a - c)⁻¹ * X := by
  have h : C (a - c)⁻¹ * (C a - C c) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
  simp [normPoly]
  rw [← neg_sub a c, inv_neg, map_neg]
  linear_combination h
private theorem normPoly_short [IsAlgClosed k] (h : Carry α l r)
    (c : k) (p : k[X]) (hd : ∀ a, α (a - c) < r⁻¹ → p.eval a ≠ 0) :
    ShortPS α l (normPoly c p) (r ^ ((l+1)*p.natDegree)) ∧
      ShortPS α l (normPoly c p)⁻¹ (r ^ ((l+1)*p.natDegree)) := by
  have hr : 0 < r := zero_lt_one.trans_le h.one
  generalize he : p.natDegree = n
  induction n generalizing p with
  | zero =>
    rw [normPoly_of_constant _ he (hd c (by simpa)), show (1 : k⟦X⟧)⁻¹ = 1 by
      simp,
      Nat.mul_zero, pow_zero]
    exact ⟨ShortPS.one, ShortPS.one⟩
  | succ n ih =>
    have hp : p ≠ 0 := by rintro rfl; simp at he
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp, he]
      positivity)
    have hge : r⁻¹ ≤ α (a-c) := not_lt.mp (fun he => hd a he ha)
    have hne : a - c ≠ 0 := by intro e; simp [e] at hge; linarith
    have hle : α (a-c)⁻¹ ≤ r := by
      rw [map_inv₀]
      simpa using one_div_le_one_div_of_le (by positivity) hge
    obtain ⟨hab, hai⟩ := geometric_short (l := l) h.one _ hle
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
      Polynomial.natDegree_X_sub_C] at he
    simp_rw [Polynomial.eval_mul] at hd
    obtain ⟨hqb, hqi⟩ := ih q (fun b hb => right_ne_zero_of_mul (hd b hb)) (by omega)
    rw [normPoly_mul, normPoly_linear _ _ hne, PowerSeries.mul_inv_rev,
      Nat.mul_add, Nat.mul_one, pow_add, pow_succ]
    exact ⟨(hab.mul hqb h le_rfl).mono le_rfl (by apply le_of_eq; ring),
      (hqi.mul hai h le_rfl).mono le_rfl (by apply le_of_eq; ring)⟩
theorem boundary_unit {L : Line k} {c a : k} (hc : L.d.eval c ≠ 0) (ha : a ≠ 0) :
    IsUnit (boundary L c a) := by
  rw [isUnit_iff_constantCoeff, boundary, map_mul, ← coeff_zero_eq_constantCoeff_apply
    (φ := (Polynomial.taylor c L.d : k⟦X⟧)), Polynomial.coeff_coe, Polynomial.taylor_coeff_zero]
  simpa using (mul_ne_zero ha hc).isUnit
theorem boundary_of_disk [IsAlgClosed k] {L : Line k} {c : k}
    (h : Carry α l r) (hd : ∀ a, α (a - c) < r⁻¹ → L.d.eval a ≠ 0) :
    Boundary α L c (L.d.eval c)⁻¹ l (r ^ ((l+1)*L.d.natDegree)) := by
  have hc := hd c (by simpa using zero_lt_one.trans_le h.one)
  obtain ⟨hb, hi⟩ := normPoly_short h c L.d hd
  exact ⟨boundary_unit hc (inv_ne_zero hc), hb, hi⟩
end RCost
end OAI361461.Curves
namespace OAI361461.Curves.RCost
open Cover
open scoped Classical
section Retraction
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
structure Retraction (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k)) where
  back : (I → k) →ₗ[k] V
  left : ∀ x, back (f x) = x
  bound : ∀ j i, α (f (back (Pi.single j 1)) i) ≤ 1
  diff : ∀ j i, α ((Pi.single j 1 : I → k) i - f (back (Pi.single j 1)) i) ≤ 1
namespace Retraction
theorem exists_of_injective [Finite I] (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k))
    (hf : Function.Injective f) : Nonempty (Retraction α f) := by
  obtain ⟨p, hp, hb, hd⟩ := Arith.Gauge.exists_retraction α f hf
  exact ⟨p, hp, hb, hd⟩
variable {α : AbsoluteValue k ℝ} {f : V →ₗ[k] (I → k)} (p : Retraction α f)
def mat (i j : I) : k :=
  f (p.back (Pi.single j 1)) i
def diffMat (i j : I) : k :=
  (Pi.single j 1 : I → k) i - p.mat i j
variable [Fintype I]
theorem mul (x : I → k) (i : I) :
    p.mat i ⬝ᵥ x = f (p.back x) i := by
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j (1:k) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp [Finset.sum_apply, mat, dotProduct, mul_comm]
theorem diff_mul (x : I → k) (i : I) :
    p.diffMat i ⬝ᵥ x = x i - f (p.back x) i := by
  rw [← p.mul]
  simp [diffMat, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
theorem kill (x : V) (i : I) :
    p.diffMat i ⬝ᵥ f x = 0 := by
  rw [p.diff_mul, p.left, sub_self]
theorem error_le {x y : I → k} {r M : ℝ}
    (h : Carry α (Fintype.card I) r) (hM : 0 ≤ M)
    (hy : ∀ i, α (x i - y i) ≤ M) (i : I) :
    α (f (p.back x) i - f (p.back y) i) ≤ r*M := by
  rw [← p.mul, ← p.mul, ← dotProduct_sub, dotProduct]
  apply h.sum (by simp) hM
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)
end Retraction
end Retraction
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
abbrev window (A : Cover L) (c : k) (m : ℕ) :
    A.W (m-1 : ℤ) →ₗ[k] (J A c (m+1) → k) :=
  A.Wjets (m-1 : ℤ) c (m+1)
theorem Framed.window_injective (hF : Framed A) (hs : Ordinary A c) (m : ℕ) :
    Function.Injective (window A c m) := by
  obtain ⟨F, _⟩ := hF
  exact F.Wjets_injective hs (by omega)
namespace Local
variable {α : AbsoluteValue k ℝ} {l m j : ℕ} {r M : ℝ}
variable (h : Local α A c l r)
include h
theorem tail_error (p : Retraction α (window A c m)) (hm : D L ≤ m) (hl : j + m < l)
    {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    (i : J A c (m+1)) :
    α (tail c (m+1) j f i - window A c m (p.back (tail c (m+1) j f)) i) ≤ r^6*M := by
  rw [← p.diff_mul]
  exact h.dual_tail hm hl hf hM hs (fun x hx => p.kill ⟨x, hx⟩ i) (fun k => p.diff k i)
private theorem lift_core (p : Retraction α (window A c m))
    (hm : D L ≤ m) (hl : j + m < l)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W (m - 1 + (j : ℤ)), A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨F, hw, _⟩ := h.frame
  obtain ⟨f, he⟩ := F.Wjets_surjective (m := m - 1 + (j : ℤ)) h.ord
    (by intro i; have := hw i; omega) y
  rw [Wjets_apply] at he
  have hs : ShortJet α c j (f : A) M := ShortJet.of_jets (by rwa [he])
  let g := p.back (tail c (m+1) j (f : A))
  let x := (f : A) - (A.t - algebraMap k A c)^j * (g : A)
  have hx : x ∈ A.W (m - 1 + (j : ℤ)) :=
    Submodule.sub_mem _ f.property (A.W_mono (by omega)
      (mul_mem_W (A.shift_mem c j) g.property))
  have he' : A.jets c j x = y := by
    simp [x, jets_shift_zero, he]
  refine ⟨x, hx, he', ?_⟩
  rw [show r^7*M = r*(r^6*M) by ring]
  refine h.grow hl (A.W_mono (by omega) hx) (by have := h.nonneg; positivity) ?_
  intro q i hi
  dsimp [x]
  rw [map_sub, jet_shift]
  split
  · have := h.tail_error p hm hl f.property hM hs (q, ⟨i-j, by omega⟩)
    change α (jet q (j + (i-j)) f - jet q (i-j) g) ≤ _ at this
    rwa [show j + (i-j) = i by omega] at this
  · rw [sub_zero]
    exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))
theorem retraction (m : ℕ) : Nonempty (Retraction α (window A c m)) :=
  Retraction.exists_of_injective α _ (h.frame.window_injective h.ord m)
theorem lift {n : ℤ} (hl : j + D L < l)
    (hn : L.d.natDegree + (j : ℤ) ≤ n)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W n, A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨p⟩ := h.retraction (D L)
  obtain ⟨x, hx, hxx⟩ := h.lift_core p le_rfl hl y hM hy
  exact ⟨x, A.W_mono (by unfold D; omega) hx, hxx⟩
end Local
end OAI361461.Curves.RCost
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace RCost.Short
open Cover
open scoped TensorProduct
variable {k : Type} [Field k] {L : Line k} {A T : Cover L} {c : k} {b : ℕ}
def column (A : Cover L) (b : ℕ) (q : Sheet T c) (j : ℕ) :
    TW A T b →ₗ[k] A.W b :=
  (TensorProduct.rid k _).toLinearMap.comp <|
    TensorProduct.map LinearMap.id ((jet q j).comp (T.W b).subtype)
def bi (p : Sheet A c) (q : Sheet T c) (i j : ℕ) :
    TW A T b →ₗ[k] k :=
  (jet p i).comp ((A.W b).subtype.comp (column A b q j))
section
variable (p : Sheet A c) (q : Sheet T c)
theorem bi_eq_column (i j : ℕ) (z : TW A T b) :
    bi p q i j z = jet p i (column A b q j z) := rfl
theorem bi_tmul (i j : ℕ) (x : A.W b) (y : T.W b) :
    bi p q i j (x ⊗ₜ y) = jet p i x * jet q j y := by
  simp [bi, column, mul_comm]
def flip (z : TW A T b) : TW T A b :=
  TensorProduct.comm k _ _ z
theorem bi_flip (i j : ℕ) (z : TW A T b) :
    bi q p j i (flip z) = bi p q i j z := by
  unfold flip
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul => simp [bi_tmul, mul_comm]
  | add _ _ ih ih' => simp [ih, ih']
theorem bi_diff (i j : ℕ) (w : TW A T b) :
    bi p q i j (diff A T c b w) =
      (if 1 ≤ i then bi p q (i-1) j w else 0) -
      (if 1 ≤ j then bi p q i (j-1) w else 0) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul =>
    simp only [diff_tmul, map_sub, bi_tmul, up_apply, raise, shift_apply, centered, jet_shift]
    split_ifs <;> simp
  | add _ _ ih ih' =>
    simp only [map_add, ih, ih']
    split_ifs <;> abel
theorem bi_zero_of_diff {w : TW A T b} (hw : diff A T c b w = 0) (i j : ℕ) :
    bi p q i j w = 0 := by
  have h (i j : ℕ) := bi_diff p q (i+1) j w
  simp [hw] at h
  induction j generalizing i with
  | zero => simpa using (h i 0).symm
  | succ j ih => simpa [ih] using (h i (j+1)).symm
def db (z : TW A T b) (n : ℕ) : k :=
  ∑ j ∈ Finset.range (n+1), bi p q (n-j) j z
def part (z : TW A T b) (i j : ℕ) : k :=
  ∑ v ∈ Finset.range (j+1), bi p q (i+j+1-v) v z
theorem db_flip (z : TW A T b) (n : ℕ) :
    db q p (flip z) n = db p q z n := by
  unfold db
  simp_rw [bi_flip]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [show n+1-1-v = n-v by omega, show n-(n-v)=v by omega]
theorem part_add_flip (z : TW A T b) (i j : ℕ) :
    part p q z i j + part q p (flip z) j i = db p q z (i+j+1) := by
  unfold part db
  rw [show i+j+1+1 = (j+1)+(i+1) by omega, Finset.sum_range_add _ (j+1) (i+1)]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [bi_flip]
  congr 2 <;> omega
theorem part_succ (z : TW A T b) (i j : ℕ) :
    bi p q (i+1) (j+1) z = part p q z i (j+1) - part p q z (i+1) j := by
  rw [part, Finset.sum_range_succ, part,
    show i+(j+1)+1 - (j+1) = i+1 by omega,
    show i+(j+1) = i+1+j by omega, add_sub_cancel_left]
theorem part_zero (z : TW A T b) (i : ℕ) :
    bi p q (i+1) 0 z = part p q z i 0 := by simp [part]
theorem part_last (z : TW A T b) (j : ℕ) :
    bi p q 0 (j+1) z = db p q z (j+1) - part p q z 0 j := by
  rw [db, Finset.sum_range_succ, part, zero_add, Nat.sub_self, add_sub_cancel_left]
def stack (z : TW A T b) (j : ℕ) : A :=
  ∑ v ∈ Finset.range (j+1), centered A c ^ v * (column A b q v z : A)
theorem stack_mem (z : TW A T b) (j : ℕ) :
    stack q z j ∈ A.W (b - 1 + ((j+1 : ℕ) : ℤ)) := by
  refine (A.W _).sum_mem (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  exact A.W_mono (by omega)
    (mul_mem_W (A.shift_mem c v) (column A b q v z).property)
theorem jet_stack_head (z : TW A T b) (j : ℕ) {n : ℕ} (hn : n < j+1) :
    jet p n (stack q z j) = db p q z n := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, db]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v; simp; omega
theorem jet_stack_tail (z : TW A T b) (i j : ℕ) :
    jet p (j+1+i) (stack q z j) = part p q z i j := by
  simp only [stack, map_sum, centered, jet_shift, ← bi_eq_column, part]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.mem_range] at hv
  rw [if_pos (by omega), show j+1+i=i+j+1 by omega]
end
section Diagonal
variable {I : Type} (f : I → A →ₐ[L.R] T)
theorem jet_diag (z : TW A T b) (q : Sheet T c) (s : I) (n : ℕ) :
    jet q n (diag f b z s) = db (pullFiber (f s) q) q z n := by
  induction z using TensorProduct.induction_on with
  | zero => simp [db]
  | add _ _ ih ih' =>
    simp only [map_add, Pi.add_apply, Submodule.coe_add, ih, ih', db,
      Finset.sum_add_distrib]
  | tmul x y =>
    rw [diag_tmul, jet_apply, map_mul, ← A.taylor_pull, mul_comm,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [bi_tmul]
    exact mul_comm ..
variable {f} {α : AbsoluteValue k ℝ} {l : ℕ} {M : ℝ}
def DiagSmall (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (z : TW A T b) (M : ℝ) : Prop :=
  ∀ (p : Sheet A c) (q : Sheet T c) n, n < l → α (db p q z n) ≤ M
theorem DiagSmall.flip' {z : TW A T b} (h : DiagSmall α c l z M) :
    DiagSmall α c l (flip z) M := by
  intro q p n hn
  rw [db_flip]
  exact h p q n hn
theorem diagSmall_of_splits [IsAlgClosed k] (hf : Cover.Splits f)
    {z : TW A T b} (h : ∀ s, ShortJet α c l (diag f b z s : T) M) :
    DiagSmall α c l z M := by
  intro p q n hn
  obtain ⟨s, hs⟩ := (hf q).surjective p
  change pullFiber _ _ = _ at hs
  rw [← hs, ← jet_diag]
  exact h s q n hn
end Diagonal
abbrev testLow (A : Cover L) (c : k) (b : ℕ) :=
  A.Wjets b c (b+1+1)
section Estimate
variable {α : AbsoluteValue k ℝ} {l : ℕ} {r M : ℝ}
theorem exists_retLow (hA : Local α A c l r) (b : ℕ) :
    Nonempty (Retraction α (testLow A c b)) := by
  have := hA.retraction (b+1)
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
def table (z : TW A T b) (p : J A c (b+1)) (q : J T c (b+1)) :=
  part p.1 q.1 z p.2 q.2
theorem column_error (hA : Local α A c l r) (hm : D L ≤ b) (hl : b+b+1 < l)
    {z : TW A T b} (hM : 0 ≤ M) (hz : DiagSmall α c l z M)
    (p : Retraction α (window A c b)) (i : J A c (b+1)) (j : J T c (b+1)) :
    α (table z i j - window A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have et : tail c (b+1) (j.2.val+1) (stack j.1 z j.2) = (table z · j) :=
    funext fun _ => jet_stack_tail ..
  have := hA.tail_error p hm (by omega) (stack_mem j.1 z j.2) hM
    (fun q n hn => by rw [jet_stack_head _ _ _ _ hn]; exact hz q j.1 n (by omega)) i
  rwa [et] at this
theorem column_error' (hA : Local α A c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∀ (p : Retraction α (testLow A c b)) i j,
    α (table z i j - testLow A c b (p.back (table z · j)) i) ≤ r^6*M := by
  have := column_error hA hm hl hM hz
  rwa [window, show ((b+1 : ℕ) : ℤ) - 1 = b by omega] at this
open scoped Classical
def byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b) : TW A T b :=
  letI : DecidableEq (J A c (b+1+1)) := fun _ _ => Classical.propDecidable _
  ∑ i, p.back (Pi.single i 1) ⊗ₜ x i
theorem bi_byRows (p : Retraction α (testLow A c b)) (x : J A c (b+1+1) → T.W b)
    (i : J A c (b+1+1)) (j : J T c (b+1+1)) :
    bi i.1 j.1 i.2 j.2 (byRows p x) =
      testLow A c b (p.back (fun u => testLow T c b (x u) j)) i := by
  rw [byRows, map_sum, ← p.mul]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [bi_tmul]
  rfl
theorem rows_exist (hT : Local α T c l r) (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) (i : J A c (b+1+1)) :
    ∃ x : T.W b, ∀ j, α (table z i j - testLow T c b x j) ≤ r^7*M := by
  obtain ⟨p⟩ := exists_retLow hT b
  refine ⟨-p.back (table (flip z) · i), fun j => ?_⟩
  have hh := column_error' hT hm hl hM hz.flip' p j i
  have e : table z i j + table (flip z) j i = db i.1 j.1 z (i.2.val+j.2.val+1) :=
    part_add_flip ..
  rw [map_neg, Pi.neg_apply, eq_sub_of_add_eq e, sub_neg_eq_add,
    show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel, show r^7*M = r*(r^6*M) by ring]
  exact hT.carry_l.sub (by omega) ((hz _ _ _ (by omega)).trans
    (le_mul_of_one_le_left hM (one_le_pow₀ hT.one))) hh
theorem close_table (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1)
    (hl : b+1+(b+1)+1 < l) {z : TW A T (b+1)} (hM : 0 ≤ M)
    (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (i : J A c (b+1+1)) (j : J T c (b+1+1)),
      α (table z i j - bi i.1 j.1 i.2 j.2 w) ≤ r^9*M := by
  choose x hx using rows_exist hT hm hl hM hz
  obtain ⟨p⟩ := exists_retLow hA b
  refine ⟨byRows p x, fun i j => ?_⟩
  let y := (table z · j)
  let y' := fun u => testLow T c b (x u) j
  have hr := hA.nonneg
  have hh : α (testLow A c b (p.back y) i - testLow A c b (p.back y') i) ≤ r^8*M := by
    rw [show r^8*M = r*(r^7*M) by ring]
    exact p.error_le (hA.carry_j (by omega)) (by positivity) (fun i => hx i j) _
  rw [bi_byRows, ← sub_add_sub_cancel (table z i j) (testLow A c b (p.back y) i),
    show r^9*M = r*(r^8*M) by ring]
  exact hA.carry_l.add (by omega) ((column_error' hA hm hl hM hz p i j).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.one (by decide)) hM)) hh
theorem division (hA : Local α A c l r) (hT : Local α T c l r)
    (hm : D L ≤ b+1) (hl : b+1+(b+1)+1 < l)
    {z : TW A T (b+1)} (hM : 0 ≤ M) (hz : DiagSmall α c l z M) :
    ∃ w : TW A T b, ∀ (p : Sheet A c) (q : Sheet T c) i j,
      i ≤ b+1 → j ≤ b+1 →
      α (bi p q i j (z - diff A T c b w)) ≤ r^10*M := by
  obtain ⟨w,hw⟩ := close_table hA hT hm hl hM hz
  refine ⟨w, fun p q i j hi hj => ?_⟩
  have hp (u v : ℕ) (hu : u ≤ b+1) (hv : v ≤ b+1) :
      α (part p q z u v - bi p q u v w) ≤ r^9*M :=
    hw (p, ⟨u, by omega⟩) (q, ⟨v, by omega⟩)
  have hd (n : ℕ) (hn : n < l) : α (db p q z n) ≤ r^9*M :=
    (hz p q n hn).trans (le_mul_of_one_le_left hM (one_le_pow₀ hA.one))
  have hm' := le_mul_of_one_le_left
    (mul_nonneg (pow_nonneg hA.nonneg 9) hM) hA.one
  rw [map_sub, bi_diff, show r^10*M = r*(r^9*M) by ring]
  cases i <;> cases j <;> simp
  · simpa [db] using (hd 0 (by omega)).trans hm'
  · rw [part_last, show ∀ a b c : k, a-b+c = a-(b-c) by intros; abel]
    exact hA.carry_l.sub (by omega) (hd _ (by omega)) (hp _ _ hi (by omega))
  · rw [part_zero]
    exact (hp _ _ (by omega) hj).trans hm'
  · rw [part_succ, sub_sub_sub_comm]
    exact hA.carry_l.sub (by omega) (hp _ _ (by omega) hj) (hp _ _ hi (by omega))
end Estimate
open Arith.Gauge
variable {P : Type} [System P k]
abbrev len (L : Line k) := top L + 2
structure Station (v : P) (A : Cover L) (c : k) (r : ℝ) : Prop
    extends Local (abv v) A c (len L) r where
  bdry : Boundary (abv v) L c 1 (len L) r
  size : ∀ m : ℕ, m ≤ twistCap L * (A.deg + 1) →
    Real.exp (arch v (Real.log m)) ≤ r
def jetGauge (A : Cover L) (c : k) (n l : ℕ) (v : P) : A.W n → ℝ :=
  test v (A.Wjets n c l)
abbrev gw (A : Cover L) (c : k) (n : ℕ) (v : P) :=
  jetGauge A c n (n+1) v
abbrev gtw (A T : Cover L) (c : k) (n : ℕ) (v : P) : TW A T n → ℝ :=
  tensor v (gw A c n v) (gw T c n v)
abbrev gh (A : Cover L) (c : k) (v : P) : H A → ℝ :=
  quotient (gw A c (B L) v) (toH A)
variable {I : Type}
def gi (f : I → A →ₐ[L.R] T) (c : k) (v : P) (z : Image f) : ℝ :=
  copies (gw T c (top L) v) z.val
variable {f : I → A →ₐ[L.R] T}
abbrev Contains.ge (hc : Contains f) (c : k) (v : P) : hc.Edge → ℝ :=
  quotient (gi f c v) hc.toEdge
variable {n l : ℕ} {v : P}
theorem gw_semi : IsSeminorm v (gw A c n v) := isSeminorm_test ..
theorem short_jetGauge (c : k) (l : ℕ) (v : P) (x : A.W n) :
    ShortJet (abv v) c l x.val (jetGauge A c n l v x) :=
  ShortJet.of_jets (fun i => le_test v (A.Wjets n c l) x i)
theorem short_gw (c : k) (v : P) (x : A.W n) :
    ShortJet (abv v) c (n+1) x.val (gw A c n v x) :=
  short_jetGauge c _ v x
theorem jetGauge_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c l x.val M) :
    jetGauge A c n l v x ≤ M :=
  test_le hM hx.jets
theorem gw_le {x : A.W n} {M : ℝ} (hM : 0 ≤ M)
    (hx : ShortJet (abv v) c (n+1) x.val M) :
    gw A c n v x ≤ M := jetGauge_le hM hx
theorem jets_inj [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Function.Injective (A.Wjets n c l) := by
  obtain ⟨F, _⟩ := Frameable.exists_good (A := A)
  exact F.Wjets_injective hA (by omega)
section Good
variable (P) [Laws P]
theorem jetGauge_good [Frameable A] (hA : Ordinary A c) (hl : n < l) :
    Good (P := P) (jetGauge A c n l) :=
  good_test (jets_inj hA hl)
theorem gw_good [Frameable A] (hA : Ordinary A c) (n : ℕ) :
    Good (P := P) (gw A c n) :=
  jetGauge_good P hA (by omega)
theorem gh_good [Frameable A] (hA : Ordinary A c) :
    Good (P := P) (gh A c) :=
  (gw_good P hA _).quotient (toH_surjective _)
theorem gtw_good [Frameable A] [Frameable T] (hA : Ordinary A c)
    (hT : Ordinary T c) (n : ℕ) :
    Good (P := P) (gtw A T c n) :=
  (gw_good P hA n).tensor (gw_good P hT n)
variable [Frameable T] [Finite I]
theorem gi_good (f : I → A →ₐ[L.R] T) (hT : Ordinary T c) :
    Good (P := P) (gi f c) :=
  (gw_good P hT _).copies.submodule (Image f)
theorem Contains.ge_good (hc : Contains f) (hT : Ordinary T c) :
    Good (P := P) (hc.ge c) :=
  (gi_good P f hT).quotient hc.toEdge_surjective
end Good
theorem gw_shift (v : P) {j m : ℕ} (he : j + m = n) (x : A.W m) :
    gw A c n v (A.Wshift c j (by omega) x) = gw A c m v x := by
  apply le_antisymm
  · refine gw_le (gw_semi.nonneg _) ?_
    rw [Wshift_val]
    exact (short_gw c v x).shift (gw_semi.nonneg _) _ (by omega)
  · refine gw_le (gw_semi.nonneg _) ?_
    have := short_gw c v (n := n) (A.Wshift c j (by omega) x)
    rw [Wshift_val] at this
    exact this.of_shift (by omega)
theorem gw_jets (v : P) {j : ℕ} (hj : j ≤ n+1) (x : A.W n) :
    Arith.Gauge.sup v (A.Wjets n c j x) ≤ gw A c n v x :=
  jetGauge_le (gw_semi.nonneg _) ((short_gw c v x).mono hj le_rfl)
namespace Station
variable {r : ℝ} (hA : Station v A c r)
include hA
theorem expand (hn : n < len L) (x : A.W n) :
    ShortJet (abv v) c (len L) x.val (r*gw A c n v x) :=
  hA.grow hn x.property (gw_semi.nonneg _) (short_gw c v x)
theorem gw_long (hn : n < len L) (hl : l ≤ len L) (x : A.W n) :
    jetGauge A c n l v x ≤ r*gw A c n v x :=
  jetGauge_le (mul_nonneg hA.nonneg (gw_semi.nonneg _)) ((hA.expand hn x).mono hl le_rfl)
theorem jets_lift (hn : n < len L) {j : ℕ} (hj : j + D L ≤ n)
    (y : J A c j → k) :
    ∃ x : A.W n, A.Wjets n c j x = y ∧
      gw A c n v x ≤ r^7*Arith.Gauge.sup v y := by
  obtain ⟨x, hx, he, hs⟩ := hA.lift (lt_of_le_of_lt hj hn)
    (n := n) (by unfold D at hj; omega) y (sup_nonneg v y)
    (Arith.Gauge.le_sup v y)
  exact ⟨⟨x, hx⟩, he, gw_le
    (mul_nonneg (pow_nonneg hA.nonneg _) (sup_nonneg ..)) (hs.mono hn le_rfl)⟩
theorem punct_le {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c n v (mulPunct A h x) ≤ r^3 * gw A c m v x := by
  have ht := hA.bdry.forward hA.carry_l le_rfl (hA.expand (by omega) x)
  rw [one_smul, Algebra.smul_def] at ht
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact ht.mono hn (le_of_eq (by ring))
theorem le_punct {m : ℕ} (h : m + D L ≤ n) (hn : n < len L) (x : A.W m) :
    gw A c m v x ≤ r^3 * gw A c n v (mulPunct A h x) := by
  have ht : ShortJet (abv v) c (len L) ((1:k) • L.d • x.val)
      (r*gw A c n v (mulPunct A h x)) := by
    rw [one_smul, Algebra.smul_def]
    exact hA.expand hn (mulPunct A h x)
  refine gw_le (mul_nonneg (pow_nonneg hA.nonneg _) (gw_semi.nonneg _)) ?_
  exact (hA.bdry.backward hA.carry_l le_rfl ht).mono (by omega)
    (le_of_eq (by ring))
omit hA in
theorem bulk_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (x : I → T.W (mid L)) :
    gi f c v (hc.bulk x) ≤ r^3 * copies (gw T c (mid L) v) x := by
  have hr := pow_nonneg hT.nonneg 3
  refine copies_le (mul_nonneg hr (gw_semi.copies.nonneg x)) (fun i => ?_)
  rw [hc.bulk_apply]
  exact (hT.punct_le _ (show top L < len L by unfold len; omega) _).trans
    (mul_le_mul_of_nonneg_left (le_copies _ _ i) hr)
theorem onto_tmul (hT : Station v T c r) (f : I → A →ₐ[L.R] T)
    (x : A.W (B L)) (y : T.W (B L)) :
    gi f c v (onto f (x ⊗ₜ y)) ≤
      r^3 * (gw A c (B L) v x * gw T c (B L) v y) := by
  have hr := mul_nonneg (pow_nonneg hA.nonneg 3)
    (mul_nonneg ((gw_semi (c := c) (v := v)).nonneg x)
      ((gw_semi (c := c) (v := v)).nonneg y))
  refine copies_le hr (fun i => gw_le hr (fun q n hn => ?_))
  change abv v (jet q n (diag f _ (x ⊗ₜ y) i)) ≤ _
  rw [diag_tmul, jet_apply, map_mul, ← taylor_pull]
  have hl : B L < len L := by unfold len top; omega
  exact (((hA.expand hl x).ps (pullFiber (f i) q)).mul ((hT.expand hl y).ps q)
    hA.carry_l le_rfl n (by unfold len; omega)).trans (le_of_eq (by ring))
theorem descent_le [Finite I] (hT : Station v T c r) (hc : Contains f)
    (e : H A ⊗[k] H T →ₗ[k] hc.Edge)
    (he : ∀ x y, e (toH A x ⊗ₜ toH T y) = hc.toEdge (onto f (x ⊗ₜ y)))
    (z : H A ⊗[k] H T) :
    hc.ge c v (e z) ≤ r^3 * tensor v (gh A c v) (gh T c v) z := by
  have hg : IsSeminorm v (gi f c v) :=
    gw_semi.copies.comp (Image f).subtype
  refine map_le_tensor_quotient gw_semi gw_semi (toH_surjective A)
    (toH_surjective T) (hg.quotient hc.toEdge_surjective) e (pow_nonneg hA.nonneg _)
    (fun x y => ?_) z
  rw [he]
  exact (hg.quotient_le _ _).trans (hA.onto_tmul hT f ..)
theorem sub_le {V : Type} [AddCommGroup V] [Module k V] {g : V → ℝ}
    (hg : IsSeminorm v g) {x y : V} {M : ℝ} (hx : g x ≤ M) (hy : g y ≤ M) :
    g (x-y) ≤ r*M := by
  have hM := (hg.nonneg x).trans hx
  have := hg.sum_bound' (f := ![x,-y]) hM (by
    intro i
    fin_cases i <;> simpa [hg.map_neg])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hA.size 2 ?_) hM)
  · simpa [sub_eq_add_neg]
  · rw [Nat.mul_add, Nat.mul_one]; unfold twistCap D; omega
theorem up_le (hn : n+1 < len L) (x : A.W n) :
    gw A c (n+1) v (up A n x) ≤ r*gw A c n v x :=
  gw_le (mul_nonneg hA.nonneg (gw_semi.nonneg _))
    ((hA.expand (by omega) x).mono hn le_rfl)
omit hA in
theorem raise_eq (c : k) (v : P) (x : A.W n) :
    gw A c (n+1) v (raise A c n x) = gw A c n v x := by
  have e : raise A c n x = A.Wshift c 1 (by omega) x := by
    ext; rw [raise, shift_apply, Wshift_val]
  rw [e, gw_shift _ (by omega)]
theorem diff_le (hT : Station v T c r) (hn : n+1 < len L)
    (w : TW A T n) :
    gtw A T c (n+1) v (diff A T c n w) ≤ r^2 * gtw A T c n v w := by
  have hg : IsSeminorm v (gtw A T c (n+1) v) := isSeminorm_tensor ..
  refine hg.map_le_mul_tensor _ (sq_nonneg r) (fun x y => ?_) w
  rw [diff_tmul, sq, mul_assoc]
  apply hA.sub_le hg
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (hT.up_le hn y) (gw_semi.nonneg x)
  · refine (gw_semi.tensor_tmul_le gw_semi _ _).trans ?_
    rw [raise_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA.up_le hn x) (gw_semi.nonneg y)
theorem gtw_le [Frameable A] (hn : n < twistCap L)
    {z : TW A T n} {M : ℝ} (hM : 0 ≤ M)
    (hz : ∀ (p : Sheet A c) (q : Sheet T c) i j, i ≤ n → j ≤ n →
      abv v (bi p q i j z) ≤ M) :
    gtw A T c n v z ≤ r*M := by
  refine (tensor_test_test_le (jets_inj hA.ord (lt_add_one n)) (T.Wjets n c (n+1))
    (fun i j => bi i.1 j.1 i.2 j.2) (fun i j x y => bi_tmul _ _ _ _ x y)
    v z hM (fun i j => hz _ _ _ _ (by omega) (by omega))).trans ?_
  refine mul_le_mul_of_nonneg_right (hA.size _ ((dim_bound A hn).trans ?_)) hM
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
section Strict
variable [IsAlgClosed k] [Finite I] [Frameable A]
variable (hT : Station v T c r) (hf : Cover.Splits f)
include hT hf
theorem approx (z : TW A T (B L)) :
    ∃ w : TW A T (pred L),
      gtw A T c (B L) v (z - diff A T c (pred L) w)
      ≤ r^12 * gi f c v (onto f z) := by
  have hi : IsSeminorm v (gi f c v) := gw_semi.copies.comp (Image f).subtype
  have hm := mul_nonneg hA.nonneg (hi.nonneg (onto f z))
  have hz : DiagSmall (abv v) c (len L) z (r * gi f c v (onto f z)) := by
    refine diagSmall_of_splits hf (fun s => ?_)
    have htop : top L < len L := by unfold len; omega
    exact (hT.expand htop _).mono le_rfl (mul_le_mul_of_nonneg_left
      (le_copies _ (diag f (B L) z) s) hA.nonneg)
  obtain ⟨w, hw⟩ := division (b := pred L) hA.toLocal hT.toLocal
    (by change D L ≤ B L; unfold B; omega)
    (by change top L + 1 < top L + 2; omega) hm hz
  have hl : B L < twistCap L := by unfold B twistCap D; omega
  exact ⟨w, (hA.gtw_le hl (mul_nonneg (pow_nonneg hA.nonneg _) hm) hw).trans
    (le_of_eq (by ring))⟩
omit hA hT hf [IsAlgClosed k] [Finite I] [Frameable A] in
theorem onto_diff (w : TW A T (pred L)) :
    onto f (diff A T c (pred L) w) = 0 :=
  Subtype.ext (diag_diff ..)
theorem onto_lift (y : Image f) :
    ∃ x, onto f x = y ∧
      gtw A T c (B L) v x ≤ r^12 * gi f c v y := by
  have hs : Function.Surjective (onto f) := LinearMap.surjective_rangeRestrict _
  obtain ⟨z,rfl⟩ := hs y
  obtain ⟨w, hw⟩ := hA.approx hT hf z
  exact ⟨_, by rw [map_sub, onto_diff, sub_zero], hw⟩
variable [Laws P] [Frameable T]
omit hf [IsAlgClosed k] [Finite I] in
theorem diff_injective :
    Function.Injective (diff A T c (pred L)) := by
  refine (injective_iff_map_eq_zero _).mpr (fun w hw => ?_)
  have hg := (gtw_good P hA.ord hT.ord (pred L)).isGauge v
  apply (hg.zero_iff _).mp
  refine le_antisymm ?_ (hg.nonneg _)
  simpa using hA.gtw_le (n := pred L) (z := w)
    (by unfold pred twistCap D; omega) (le_refl 0) (by
      intros; rw [bi_zero_of_diff _ _ hw, map_zero])
theorem ker_onto :
    LinearMap.ker (onto f) = LinearMap.range (diff A T c (pred L)) := by
  ext z : 1
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := hA.approx hT hf z
    rw [hz, (gi_good P f hT.ord).map_zero, mul_zero] at hw
    have hg := (gtw_good P hA.ord hT.ord (B L)).isGauge v
    exact ⟨w, (sub_eq_zero.mp ((hg.zero_iff _).mp (le_antisymm hw (hg.nonneg _)))).symm⟩
  · rintro ⟨w,rfl⟩; exact onto_diff w
end Strict
end Station
end RCost.Short
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace Cover
class LiftKit : Prop where
  complex {L : Line ℂ} (A : Cover L) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
      (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0)
      (y : A.Fiber (.id ℂ) z → ℂ) (hy : ∀ p, ‖y p‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + 1),
      (∀ p : A.Fiber (.id ℂ) z, p.val x = y p) ∧
      A.spectral (.id ℂ) x ≤
        (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) ^
          (64 * (L.d.natDegree + 3)^2)
  finite {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {L : Line k} (A : Cover L) (ι : k →+* Ω)
      {g : ℕ} (hg : A.SplittingBudget g) (hu : ‖(g : Ω)‖ = 1)
      {c : k} (hc : ‖ι c‖ ≤ 1) (hd : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0)
      (j : ℕ) (y : A.Fiber (.id k) c × Fin j → k) (hy : ∀ i, ‖ι (y i)‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + j), A.jets c j x = y ∧ A.spectral ι x ≤ 1
end Cover
end OAI361461.Curves
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace RCost
open Cover
variable {L : Line ℂ} {A : Cover L} {B R : ℝ} {z : ℂ}
abbrev cw (L : Line ℂ) := L.d.natDegree + 3
structure ComplexDisk (A : Cover L) (B : ℝ) (z : ℂ) : Prop where
  one : 1 ≤ B
  large : 2 * (cw L : ℝ) * (A.deg + 1) ≤ B
  center : 1 + ‖z‖ ≤ B
  good : ∀ w, ‖w - z‖ < 4*B⁻¹ → L.d.eval w ≠ 0
namespace ComplexDisk
theorem make (A : Cover L) (hR : 1 ≤ R) (hz : ‖z‖ ≤ R)
    (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0) :
    ComplexDisk A (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) z := by
  have hl : 4 ≤ 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) := by
    calc
      _ ≤ 64 * (L.d.natDegree + 2 : ℝ) * 1 := by linarith
      _ ≤ _ := by gcongr; linarith
  have hp : 0 < R := by linarith
  have hl' := mul_le_mul_of_nonneg_right hl hp.le
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hR)
    unfold cw
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro w hw
    refine hd _ (hw.trans_le ?_)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ hp]
    exact hl'
variable (h : ComplexDisk A B z)
include h
theorem pos : 0 < B := zero_lt_one.trans_le h.one
theorem good_small (w : ℂ) (hw : ‖w-z‖ < B⁻¹) : L.d.eval w ≠ 0 :=
  h.good w (hw.trans_le (le_mul_of_one_le_left (inv_nonneg.mpr h.pos.le) (by norm_num)))
theorem carry : Carry (NormedField.toAbsoluteValue ℂ) (cw L*(A.deg+1)) B := by
  refine ⟨h.one, Or.inr (le_trans ?_ h.large)⟩
  push_cast
  gcongr
  linarith
variable [SpectralKit] {n : ℕ} {f : A} {M : ℝ}
theorem window (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectralAt (.id ℂ) z B⁻¹ f ≤ B*M := by
  have hp := h.pos
  have hw := SpectralKit.diskComplex A (.id ℂ) (by positivity) h.good
  rw [show 4 * B⁻¹ / 4 = B⁻¹ by ring] at hw
  refine (hw.window hf hM (fun p i hi => ?_)).trans ?_
  · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ h.one))).trans (hs p i (by omega))
  · apply mul_le_mul_of_nonneg_right _ hM
    refine le_trans ?_ h.large
    have hi : (n:ℝ) + 1 ≤ cw L := by exact_mod_cast hn
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2))
      (show (1:ℝ) ≤ A.deg + 1 by linarith) zero_le_one (by positivity)
theorem spectral (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    A.spectral (.id ℂ) f ≤ B^(cw L ^ 2)*M := by
  have hp := h.pos
  refine ((SpectralKit.complex A (.id ℂ)).compare (c := z) (r := B⁻¹) (s := B^2)
    hf (by positivity) (one_le_pow₀ h.one) ?_).trans ?_
  · intro w hw
    rw [sq, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    exact (norm_sub_le ..).trans ((add_le_add_left (by simpa using hw) _).trans h.center)
  · calc
      _ ≤ (B*M)*(B^2)^n := mul_le_mul_of_nonneg_right (h.window hn hf hM hs) (by positivity)
      _ = B^(2*n+1)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h.one (by nlinarith)) hM
theorem growth (hn : n < cw L) (hf : f ∈ A.W n)
    (hM : 0 ≤ M) (hs : ShortJet (NormedField.toAbsoluteValue ℂ) z (n+1) f M) :
    ShortJet (NormedField.toAbsoluteValue ℂ) z (cw L) f (B^(cw L ^ 2)*M) := by
  have hp := h.pos
  intro p i hi
  have hh := ((SpectralKit.diskComplex A (.id ℂ) (by positivity)
    h.good_small).coeff_le hf.1 p i).trans (h.window hn hf hM hs)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    show (B*M)*B^i = B^(i+1)*M by ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one (by nlinarith)) hM)
theorem toLocal (hF : Framed A) :
    Local (NormedField.toAbsoluteValue ℂ) A z (cw L) (B^(cw L ^ 2)) where
  ord := A.isSplitting (h.good_small z (by simpa using h.pos))
  frame := hF
  carry := h.carry.mono le_rfl (le_self_pow₀ h.one (by unfold cw; positivity))
  boundary := ⟨_, (boundary_of_disk
    (h.carry.mono (show cw L ≤ _ by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl)
    h.good_small).mono le_rfl (pow_le_pow_right₀ h.one (by unfold cw; nlinarith))⟩
  grow hn _ hf _ hM hs := h.growth hn hf hM hs
end ComplexDisk
end RCost
end OAI361461.Curves
namespace OAI361461.Curves.RCost
open Cover
variable {k : Type} [Field k] [IsAlgClosed k] {L : Line k} {A : Cover L}
variable {Ω : Type} [NontriviallyNormedField Ω] {ι : k →+* Ω} {c : k}
def abv (ι : k →+* Ω) : AbsoluteValue k ℝ :=
  (NormedField.toAbsoluteValue Ω).comp ι.injective
variable {l : ℕ} {M : ℝ}
theorem short_abv {f : A} :
    ShortJet (abv ι) c l f M ↔
      ∀ p : A.Fiber ι (ι c), ∀ i, i < l →
        ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M := by
  change _ ↔ ∀ p : A.Fiber (ι.comp (.id k)) (ι c), ∀ i, i < l →
    ‖PowerSeries.coeff i (A.taylor p.1 f)‖ ≤ M
  rw [← (A.mapFiber ι).forall_congr_right]
  simp only [mapFiber_val, taylor_map, PowerSeries.coeff_map]
  rfl
variable [IsUltrametricDist Ω]
structure UnitDisk (A : Cover L) (ι : k →+* Ω) (c : k) : Prop where
  center : ‖ι c‖ ≤ 1
  good : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0
  bounds : A.DiskBounds ι (ι c) 1 1 1 (fun _ => 1)
omit [IsAlgClosed k] in
theorem carry_ultra (ι : k →+* Ω) (l : ℕ) :
    Carry (abv ι) l 1 := by
  refine ⟨le_rfl, Or.inl (fun x y => ?_)⟩
  change ‖ι (x+y)‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..
namespace UnitDisk
variable (h : UnitDisk A ι c) {n : ℕ} {f : A}
include h
omit [IsAlgClosed k] [IsUltrametricDist Ω] in
theorem ok (a : k) (ha : abv ι (a-c) < 1) : L.d.eval a ≠ 0 := by
  have hg := h.good (ι a) (by rw [← map_sub]; exact ha)
  rwa [Polynomial.eval₂_at_apply, map_ne_zero_iff ι ι.injective] at hg
omit [IsUltrametricDist Ω] in
theorem spectralAt (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectralAt ι (ι c) 1 f ≤ M := by
  simpa only [one_mul] using h.bounds.window hf hM
    (fun p i hi => by simpa using short_abv.mp hs p i (by omega))
theorem spectral (hf : f ∈ A.W n) (hM : 0 ≤ M)
    (hs : ShortJet (abv ι) c (n+1) f M) :
    A.spectral ι f ≤ M := by
  refine spectral_le hM (fun p hp => le_trans (le_spectralAt hf.1 p ?_) (h.spectralAt hf hM hs))
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp (by simpa using h.center))
theorem toLocal (hF : Framed A) (l : ℕ) :
    Local (abv ι) A c l 1 where
  ord := A.isSplitting (h.ok c (by simp))
  frame := hF
  carry := carry_ultra ..
  boundary := ⟨_, (boundary_of_disk (carry_ultra ι l)
    (by simpa only [inv_one] using h.ok)).mono le_rfl (by simp)⟩
  grow := by
    intro n _ f hf M hM hs
    refine short_abv.mpr (fun p i _ => ?_)
    simpa using (h.bounds.coeff_le hf.1 p i).trans (h.spectralAt hf hM hs)
end UnitDisk
end OAI361461.Curves.RCost
namespace OAI361461.Curves.RCost
open Cover
theorem liftKit [SpectralKit] (framed : ∀ {k : Type} [Field k] [CharZero k]
    {L : Line k} (A : Cover L), Framed A) :
    LiftKit where
  complex {L} A {R} hR {z} hz hd y hy := by
    let B := 64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R
    have h : ComplexDisk A B z := .make A hR hz hd
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A)).lift (j := 1)
      (by unfold cw D; omega) le_rfl (fun i => y i.1) zero_le_one (fun i => hy _)
    simp only [Nat.cast_one] at hx
    refine ⟨x, hx, fun p => ?_, ?_⟩
    · exact (A.coeff_zero_taylor p.1 x).symm.trans (congrFun he (p,0))
    · have hx' : x ∈ A.W (D L) := by simpa [D]
      have hn : D L < cw L := by unfold D cw; omega
      have hp := h.pos
      refine (h.spectral hn hx' ?_ (hs.mono hn le_rfl)).trans ?_
      · positivity
      · change _ ≤ B^(64 * cw L ^ 2)
        rw [mul_one, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ h.one (by omega)
  finite {k} _ _ _ {Ω} _ _ _ {L} A ι {g} hg hu {c} hc hd j y hy := by
    have h : UnitDisk A ι c :=
      ⟨hc, hd, by simpa [hu] using SpectralKit.diskFinite A ι hg zero_lt_one hd⟩
    obtain ⟨x, hx, he, hs⟩ := (h.toLocal (framed A) (j + D L + 1)).lift
      (Nat.lt_succ_self (j + D L)) le_rfl y zero_le_one hy
    refine ⟨x, hx, he, ?_⟩
    apply h.spectral (n := L.d.natDegree + j) (by simpa) zero_le_one
    exact hs.mono (by unfold D; omega) (by simp)
end OAI361461.Curves.RCost
end
end
end
section
section
noncomputable section
namespace OAI361461.Curves
namespace RCost
open Cover
section
variable {k : Type} [Field k] [CharZero k] {L : Line k} (A : Cover L)
theorem framed : Framed A := by
  refine ⟨A.frame, fun i => (A.frame.wt_le i).trans (Nat.le_succ _), fun i => ?_⟩
  simpa [D] using A.frame.d_traceDual_W i
namespace Short
scoped instance : Frameable A := by
  obtain ⟨F,hw,hd⟩ := framed A
  exact ⟨F,hw,fun i => by simpa only [Algebra.smul_def] using hd i⟩
end Short
end
theorem assemblyStepLift [SpectralKit] : LiftKit := liftKit framed
namespace Short
open LaurentSeries Arith Arith.Gauge
variable {L : Line qbar} {A : Cover L} {c : qbar}
def threshold (L : Line qbar) (e : ℕ+) : Option qbar → ℤ
  | none => -(pred L : ℤ) * e
  | some z => Polynomial.rootMultiplicity z L.d * (e : ℤ)
variable {z : Option qbar} {e : ℕ+} {j : ℤ}
theorem order_mulLow (x : A.W (D L)) (p : A.Branch (.id _) z e) :
    HasOrder (p.val (mulLow A x)) (threshold L e z) := by
  rw [mulLow, mulPunct_apply]
  cases z with
  | none =>
    apply p.hasOrder_none
    refine A.W_mono (show (L.d.natDegree : ℤ) + D L ≤ pred L by unfold pred; omega)
      (mul_mem_W (A.polynomial_mem_W fun _ => le_rfl) x.property)
  | some z =>
    rw [map_mul, punct, IsScalarTower.algebraMap_apply (Polynomial qbar) L.R A,
      p.algebraMap_apply]
    simpa [threshold, Line.order_subst_some] using
      (hasOrder_order (L.subst (.id _) (some z) e (algebraMap _ L.R L.d))).mul
        (p.hasOrder_some x.property.1)
theorem zero_H {x : A.W (B L)}
    (h : ∀ z : Option qbar, (∀ w ∈ z, L.d.eval w = 0) →
      ∀ e, A.Unwinds (.id _) z e → ∀ p : A.Branch (.id _) z e,
        HasOrder (p.val x) (threshold L e z)) :
    toH A x = 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (.id _) none
  obtain ⟨y,hy,hx⟩ := divide_d (n := pred L) (a := x.val) (IsAlgClosed.splits _)
    (fun z hz => by
      obtain ⟨e,he⟩ := A.exists_unwinds (.id _) (some z)
      exact ⟨e,he,by simpa [threshold] using h (some z) (by simpa using hz) e he⟩)
    he (h none (by simp) e he)
  rw [toH, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨⟨y,by simpa [pred] using hy⟩, Subtype.ext ((Algebra.smul_def ..).symm.trans hx)⟩
def testH (hj : j < threshold L e z) (p : A.Branch (.id _) z e) :
    H A →ₗ[qbar] qbar :=
  Submodule.liftQ _
    { toFun := fun x => (p.val x).coeff j
      map_add' := by intro x y; rw [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := by
        intro r x
        rw [Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul, p.val.commutes]
        change (algebraMap _ _ r * p.val x).coeff j = _
        rw [← Algebra.smul_def, HahnSeries.coeff_smul, RingHom.id_apply] }
    (by
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (hasOrder_iff.mp (order_mulLow x p) j hj))
abbrev Place := Emb qbar
open Real
theorem detect {loss E : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (2 * B L + 2 : ℝ) * loss v ≤ E v) :
    Detect (gh A c) E := by
  intro S hS
  obtain ⟨x0,hx0,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨x,rfl⟩ := toH_surjective A x0
  have := mt (zero_H (x := x)) hne
  simp only [hasOrder_iff] at this
  push Not at this
  obtain ⟨z,hz,e,he,p0,j0,hj0,hc⟩ := this
  let P (j : ℤ) := ∃ p : A.Branch (.id _) z e,
    ∃ x, toH A x ∈ S ∧ (p.val x).coeff j ≠ 0
  have hb : ∃ b, ∀ j, P j → b ≤ j := by
    cases z with
    | none =>
      exact ⟨- (B L : ℤ) * e, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_none y.property) j hj)⟩
    | some z =>
      exact ⟨0, fun j ⟨p,y,_,hy⟩ => le_of_not_gt fun hj =>
        hy (hasOrder_iff.mp (p.hasOrder_some y.property.1) j hj)⟩
  have hp0 : P j0 := ⟨p0,x,hx0,hc⟩
  obtain ⟨j,⟨p,y,hy,hc'⟩,min⟩ := Int.exists_least_of_bdd hb ⟨j0,hp0⟩
  refine ⟨testH ((min j0 hp0).trans_lt hj0) p, ⟨_,hy,hc'⟩, fun v a ha => ?_⟩
  apply le_mul_quotient (toH_surjective A) (exp_nonneg _)
  rintro b rfl
  have hm := (gw_semi (c := c) (v := v)).nonneg b
  refine ((h v).leading (j := j) b.property hm (short_gw c v b).jets hz he ?_ p).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl v)) hm)
  exact fun q => hasOrder_iff.mpr fun i hi => by
    by_contra hn
    exact hi.not_ge (min i ⟨q,b,ha,hn⟩)
abbrev wide (A : Cover L) := twistCap L * (A.deg+1)
theorem cap_lt_wide (A : Cover L) : cap A < wide A := by
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by unfold twistCap D; omega)
structure Book (E : Place → ℝ) (n : ℕ) : Prop where
  light : Light E
  arch_le (v) : arch v (log (n+1)) ≤ E v
variable {E : Place → ℝ} {n : ℕ}
namespace Book
variable (h : Book E n)
include h
theorem nonneg (v) : 0 ≤ E v :=
  (arch_nonneg v (log_nonneg (show 1 ≤ (n:ℝ)+1 by simp))).trans (h.arch_le v)
theorem mono {m : ℕ} (hm : m ≤ n) : Book E m :=
  ⟨h.light, fun v => le_trans (arch_mono _ (log_le_log (by positivity) (by gcongr))) (h.arch_le v)⟩
theorem arch_lt (v) {m : ℕ} (hm : m ≤ n+1) : arch v (log m) ≤ E v := by
  rcases m.eq_zero_or_pos with rfl|hp
  · simpa using h.nonneg v
  exact le_trans (arch_mono _ (log_le_log (by positivity) (by exact_mod_cast hm))) (h.arch_le v)
theorem mean_nonneg : 0 ≤ mean E := Gauge.mean_nonneg h.light h.nonneg
theorem log_le : log (n+1) ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) h.light h.arch_le
end Book
structure Deck (A : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A) where
  ord : Ordinary A c
  station (v) : Station v A c (exp (E v))
  detect : Detect (gh A c) E
theorem fixed (hc : L.d.eval c ≠ 0) :
    ∃ F : Place → ℝ, Light F ∧ (∀ v, 0 ≤ F v) ∧
      ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (F v)) := by
  let d := boundary L c 1
  let x (i : Bool × Fin (len L)) := PowerSeries.coeff i.2.val (if i.1 then d else d⁻¹)
  have hx := Emb.budget_logsAff (Set.finite_range x)
  refine ⟨_, hx.light, hx.nonneg, fun v => ⟨?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · simpa [boundary, PowerSeries.isUnit_iff_constantCoeff, Polynomial.taylor_coeff_zero] using hc
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (true, ⟨i,hi⟩)
  · exact v.abv_le_exp_logsAff (Set.finite_range x) (false, ⟨i,hi⟩)
theorem makeDeck (hc : L.d.eval c ≠ 0) (b : Book E (wide A))
    (hf : ∀ v, Boundary (Gauge.abv v) L c 1 (len L) (exp (E v)))
    {loss : Place → ℝ} (h : ∀ v, A.Window c v (loss v))
    (hl : ∀ v, (3 * len L) * loss v ≤ E v) :
    Deck A c E := by
  have ord := A.isSplitting (τ := .id _) hc
  refine ⟨b.mono (cap_lt_wide A).le, ord, fun v => {
    ord
    frame := framed A
    carry := ?_
    boundary := ⟨_,hf v⟩
    grow := ?_
    bdry := hf v
    size := fun m hm => exp_le_exp.mpr (b.arch_lt v (Nat.le_succ_of_le hm))
  }, detect h ?_⟩
  · refine ⟨one_le_exp (b.nonneg v), ?_⟩
    by_cases hv : IsArch v
    · right
      have hv' := b.arch_le v
      rw [arch_eq hv] at hv'
      refine le_trans ?_ ((log_le_iff_le_exp (by positivity)).mp hv')
      norm_cast
      apply Nat.le_succ_of_le
      exact Nat.mul_le_mul_right _ (by unfold len top B twistCap D; omega)
    · exact Or.inl (System.nonarch v hv)
  · intro n hn x hx M hm hs
    refine ShortJet.of_jets (fun i => ((h v).extend hx hm hs.jets _ i).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_trans
        (mul_le_mul_of_nonneg_right ?_ (h v).nonneg) (hl v))) hm))
    exact_mod_cast show 2*n+len L+1 ≤ 3*len L by omega
  · exact fun v => le_trans (mul_le_mul_of_nonneg_right (by unfold len top; push_cast; linarith)
      (h v).nonneg) (hl v)
structure Joint (A T : Cover L) (c : qbar) (E : Place → ℝ) : Prop
    extends Book E (cap A * cap T) where
  lhs : Deck A c E
  rhs : Deck T c E
theorem log_wide (A T : Cover L) :
    log (↑(wide A * wide T) + 1) ≤
      2 * log (twistCap L + 1) + 2 * log (A.deg + T.deg + 2) := by
  let s := (twistCap L : ℝ) + 1
  let r := (A.deg : ℝ) + T.deg + 2
  have ha : (wide A : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ht : (wide T : ℝ) + 1 ≤ s*r := by
    unfold wide s r; push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs : 0 < s := by unfold s; positivity
  have hr : 0 < r := by unfold r; positivity
  rw [← mul_add, ← log_mul hs.ne' hr.ne', two_mul, ← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) (le_trans ?_ (mul_le_mul ha ht (by positivity) (by positivity)))
  push_cast; nlinarith
theorem exists_joint [WindowKit] (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ E, Joint A T c E ∧ mean E ≤ C * log (A.deg + T.deg + 2) := by
  obtain ⟨F,hF,hF0,hFv⟩ := fixed hc
  obtain ⟨C,hC,win⟩ := WindowKit.bound L c hc
  let K := (3 : ℝ) * len L
  have hK : 0 ≤ K := by unfold K; positivity
  let a := mean F + 2 * log (twistCap L + 1)
  have ha : 0 ≤ a := add_nonneg (mean_nonneg hF hF0)
    (mul_nonneg (by norm_num) (log_nonneg (le_add_of_nonneg_left (by positivity))))
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2 + a / log 2 + K*C, by
    have := div_nonneg ha h2.le
    have := mul_nonneg hK (zero_le_one.trans hC)
    linarith, fun A T hA hT => ?_⟩
  obtain ⟨loss,b,_,hw⟩ := win T.deg
  let W := wide A * wide T
  let s := log (W+1)
  have hs (v : Place) : 0 ≤ arch v s := arch_nonneg v (log_nonneg (by simp))
  let E (v : Place) := F v + K * loss v + arch v s
  have hkl := Light.const_mul K (show Light loss from b.light)
  have boo : Book E W :=
    ⟨(hF.add hkl).add (light_arch s), fun v => le_add_of_nonneg_left
      (add_nonneg (hF0 v) (mul_nonneg hK (b.nonneg v)))⟩
  have deck (S : Cover L) (hS : S.SplitBy T) (hle : wide S ≤ W) :
      Deck S c E := by
    refine makeDeck hc (boo.mono hle) (fun v => (hFv v).mono le_rfl
      (exp_le_exp.mpr ((le_add_of_nonneg_right (mul_nonneg hK (b.nonneg v))).trans
        (le_add_of_nonneg_right (hs v))))) (hw (hS.budget hT))
      (fun v => (le_add_of_nonneg_left (hF0 v)).trans (le_add_of_nonneg_right (hs v)))
  have pos (S : Cover L) : 1 ≤ wide S := (cap_lt_wide S).trans_le' (Nat.zero_le _)
  refine ⟨E, ⟨boo.mono (Nat.mul_le_mul (cap_lt_wide A).le (cap_lt_wide T).le),
    deck A hA (Nat.le_mul_of_pos_right _ (pos T)),
    deck T hT.left (Nat.le_mul_of_pos_left _ (pos A))⟩, ?_⟩
  let z := log (A.deg + T.deg + 2)
  have hz : a ≤ a / log 2 * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (le_add_of_nonneg_left (by positivity))) ha
  have hl : mean loss ≤ C*z :=
    b.cost.trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by simp)) (zero_le_one.trans hC))
  unfold E
  rw [mean_add (hF.add hkl) (light_arch s), mean_arch, mean_add hF hkl, mean_mul _ (show Light loss from b.light)]
  unfold s W
  unfold a z at *
  linear_combination hz + K * hl + log_wide A T
open Module Function
open scoped TensorProduct
abbrev rankOf (V : Type) [AddCommGroup V] [Module qbar V] := finrank qbar V
def err (E : Place → ℝ) (n : ℕ) := n * mean E
abbrev costOf {V : Type} [AddCommGroup V] [Module qbar V]
    (v : Place → V → ℝ) := cost v
namespace Book
variable (b : Book E n)
include b
theorem err_nonneg : 0 ≤ err E n := mul_nonneg (by positivity) b.mean_nonneg
theorem scaled {m : ℕ} (hm : m ≤ n) {p x : ℝ} (hp : 0 ≤ p) (hx : x ≤ p * mean E) :
    m * x ≤ p * err E n := by
  unfold err
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg hp b.mean_nonneg))
theorem scale_exp {m : ℕ} (hm : m ≤ n) (p : ℕ) :
    m * mean (fun v => (p : ℝ)*E v) ≤ p * err E n := by
  rw [mean_mul _ b.light]
  exact b.scaled hm (by positivity) le_rfl
theorem log_small {m : ℕ} (hm : m ≤ n) : log m ≤ mean E :=
  (mean_arch _).symm.trans_le <| mean_mono (light_arch _) b.light
    (fun v => b.arch_lt v (Nat.le_succ_of_le hm))
theorem sized {m : ℕ} (hm : m ≤ n) {x : ℝ} (hx : x ≤ mean E) :
    m*x ≤ err E n := by simpa using b.scaled hm zero_le_one (by simpa using hx)
variable {U V W : Type} [AddCommGroup U] [Module qbar U]
  [AddCommGroup V] [Module qbar V] [FiniteDimensional qbar V]
  [AddCommGroup W] [Module qbar W]
  {i : U →ₗ[qbar] V} {j : V →ₗ[qbar] W}
  {f : Place → U → ℝ} {g : Place → V → ℝ} {h : Place → W → ℝ}
section
variable (d : rankOf V ≤ n) (hf : Good f) (hg : Good g) (hh : Good h)
  (hi : Function.Injective i) (hj : Surjective j) (he : LinearMap.ker j = LinearMap.range i)
  (p q : ℕ)
include d hf hg hh hi hj he
theorem middle_le
    (hp : ∀ v x, g v (i x) ≤ exp (E v)^p * f v x)
    (hq : ∀ v y, quotient (g v) j y ≤ exp (E v)^q * h v y) :
    cost g ≤ cost f + cost h + (p+q : ℝ)*err E n := by
  refine (hg.cost_exact_le_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  linear_combination
    b.scale_exp ((LinearMap.finrank_le_finrank_of_injective hi).trans d) p +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
theorem le_middle
    (hp : ∀ v x, f v x ≤ exp (E v)^p * g v (i x))
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^q * g v y) :
    cost f + cost h ≤ cost g + (p+q+1 : ℝ)*err E n := by
  refine (hg.le_cost_exact_of_bound hf hh hi hj (LinearMap.exact_iff.mpr he)
    (b.light.const_mul (p : ℝ)) (b.light.const_mul (q : ℝ))
    (by simpa only [exp_nat_mul]) (by simpa only [exp_nat_mul])).trans ?_
  have di := (LinearMap.finrank_le_finrank_of_injective hi).trans d
  linear_combination
    b.scale_exp di p + b.sized di (b.log_small d) +
    b.scale_exp ((LinearMap.finrank_le_finrank_of_surjective hj).trans d) q
end
theorem detected (d : rankOf V ≤ n) (hg : Good g) (hh : Good h)
    (hj : Surjective j)
    (hq : ∀ v y, h v (j y) ≤ exp (E v)^3 * g v y)
    {D : Place → ℝ} (det : Detect g D) (bd : Light D) (hd : mean D ≤ 3 * mean E) :
    cost h ≤ cost g + 8 * err E n := by
  let S := LinearMap.ker j
  have hs := hg.submodule S
  have h1 := b.le_middle d hs hg hh S.subtype_injective hj
    (Submodule.range_subtype _).symm 0 3 (by simp) hq
  have ds := S.finrank_le.trans d
  push_cast at h1
  linear_combination h1 + (det.submodule S).le_cost hs bd +
    b.scaled ds (by norm_num) hd + b.sized ds (b.log_small ds)
end Book
theorem swap_err {d m n : ℕ} (hd : d ≤ m) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E n) :
    d*x ≤ p*err E (m*n) := by
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold err
  rw [Nat.cast_mul, mul_left_comm, ← mul_assoc (d:ℝ)]
  gcongr
theorem swap_err' {d m n : ℕ} (hd : d ≤ n) (h : 0 ≤ mean E) {x p : ℝ}
    (hp : 0 ≤ p) (hx : x ≤ p * err E m) :
    d*x ≤ p*err E (m*n) :=
  Nat.mul_comm n m ▸ swap_err hd h hp hx
theorem len_twist (L : Line qbar) : len L ≤ twistCap L := by
  unfold len top B twistCap D
  omega
abbrev wc (A : Cover L) (c : qbar) (n : ℕ) := costOf (gw A c n)
abbrev base (A : Cover L) (c : qbar) := wc A c (D L)
namespace Deck
variable (a : Deck A c E)
include a
theorem good (n) : Good (P := Place) (gw A c n) := gw_good Place a.ord n
theorem hgood : Good (P := Place) (gh A c) := gh_good Place a.ord
theorem transport (hn : D L ≤ n) (hl : n < len L) :
    wc A c n - base A c ≤ 7 * err E (cap A) ∧
    base A c - wc A c n ≤ 2 * err E (cap A) := by
  let j := n - D L
  have e : j + D L = n := Nat.sub_add_cancel hn
  have ez : (j : ℤ) + D L = n := by omega
  have hi := A.Wshift_injective c j ez.le
  have he := A.frame.ker_Wjets a.ord ez
  have hj : Surjective (A.Wjets n c j) := A.frame.Wjets_surjective a.ord fun i => by
    have := A.frame.wt_le i
    unfold D at e; omega
  have dn := dim_bound A (hl.trans_le (len_twist L))
  have dj := (LinearMap.finrank_le_finrank_of_surjective hj).trans dn
  rw [finrank_fintype_fun_eq_card] at dj
  unfold base wc costOf
  constructor
  · have h := a.middle_le dn (a.good _) (a.good _) good_sup hi hj he 0 7
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v y => by
        obtain ⟨x,rfl,hx⟩ := (a.station v).jets_lift hl e.le y
        exact (gw_semi.quotient_le _ _).trans hx)
    simp only [Nat.cast_zero, Nat.cast_ofNat] at h
    linear_combination h + cost_sup_le_zero (P := Place) (ι := J A c j)
  · have h := a.le_middle dn (a.good _) (a.good _) good_sup hi hj he 0 0
      (fun v x => by rw [pow_zero, one_mul, gw_shift v e])
      (fun v x => by rw [pow_zero, one_mul]; exact gw_jets v (by omega) x)
    simp only [Nat.cast_zero] at h
    linear_combination h + le_cost_sup (P := Place) (ι := J A c j) + a.sized dj (a.log_small dj)
theorem longer (hn : D L ≤ n) (hl : n < len L) {l : ℕ}
    (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ base A c + 8 * err E (cap A) := by
  refine ((jetGauge_good Place a.ord hl₁).cost_le_add (a.good _) a.light
    (fun v => (a.station v).gw_long hl hl₂)).trans ?_
  linear_combination (a.transport hn hl).1 +
    a.sized (dim_bound A (hl.trans_le (len_twist L))) le_rfl
end Deck
theorem b_len (L : Line qbar) : B L < len L := by unfold len top; omega
theorem d_b (L : Line qbar) : D L ≤ B L := Nat.le_add_right ..
theorem b_cap (L : Line qbar) : B L < twistCap L := (b_len L).trans_le (len_twist L)
theorem Deck.boundary_cost (a : Deck A c E) :
    costOf (gh A c) ≤ 11 * err E (cap A) := by
  have h := a.le_middle (dim_bound A (b_cap L)) (a.good (D L)) (a.good _) a.hgood
    (mulPunct_injective A le_rfl) (toH_surjective A) (Submodule.ker_mkQ _) 3 0
    (fun v => (a.station v).le_punct _ (b_len L))
    (fun v x => by rw [pow_zero, one_mul]; exact gw_semi.quotient_le _ _)
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  linear_combination h + (a.transport (d_b L) (b_len L)).1
namespace Joint
variable {T : Cover L} {f : Fin A.deg → A →ₐ[L.R] T}
variable (b : Joint A T c E)
include b
theorem igood (f : Fin A.deg → A →ₐ[L.R] T) : Good (P := Place) (gi f c) :=
  gi_good Place f b.rhs.ord
theorem egood (hc : Contains f) : Good (P := Place) (hc.ge c) :=
  hc.ge_good Place b.rhs.ord
theorem edge_cost (hc : Contains f) :
    costOf (hc.ge c) ≤ 30 * err E (cap A * cap T) := by
  obtain ⟨e,s,he⟩ := hc.edge_descent
  have ha := b.lhs.hgood
  have ht := b.rhs.hgood
  have d := b.lhs.detect.tensor b.rhs.detect ha ht
  refine (b.detected (dim_H_tensor A T) (ha.tensor ht) (b.egood hc) s
    (fun v => (b.lhs.station v).descent_le (b.rhs.station v) hc e he)
    d ((b.light.add b.light).add (light_arch _)) ?_).trans ?_
  · rw [mean_add (b.light.add b.light) (light_arch _), mean_add b.light b.light, mean_arch]
    linear_combination b.rhs.log_small (dim_H T)
  · linear_combination (ha.cost_tensor ht).1 +
      swap_err' (dim_H T) b.mean_nonneg (by norm_num) b.lhs.boundary_cost +
      swap_err (dim_H A) b.mean_nonneg (by norm_num) b.rhs.boundary_cost
theorem image_cost (hc : Contains f) :
    costOf (gi f c) ≤ A.deg * base T c + 40 * err E (cap A * cap T) := by
  have gm := b.rhs.good (mid L)
  have h := b.middle_le (dim_image f) gm.copies (b.igood f) (b.egood hc)
    hc.bulk_injective hc.toEdge_surjective (Submodule.ker_mkQ _) 3 0
    (fun v => Station.bulk_le (b.rhs.station v) hc)
    (fun v z => by rw [pow_zero, one_mul])
  simp only [Nat.cast_ofNat, Nat.cast_zero] at h
  have hh := (gm.cost_copies (κ := Fin A.deg)).1
  rw [Fintype.card_fin] at hh
  have t := (b.rhs.transport (n := mid L) (Nat.le_add_left ..)
    (by unfold mid len top B; omega)).1
  have hd : A.deg ≤ cap A := Nat.le_mul_of_pos_left _ (by unfold twistCap D; omega)
  linear_combination h + hh + b.edge_cost hc + swap_err hd b.mean_nonneg (by norm_num) t
theorem tw_good (n : ℕ) : Good (P := Place) (gtw A T c n) :=
  gtw_good Place b.lhs.ord b.rhs.ord n
theorem along (hf : Splits f) :
    costOf (gtw A T c (B L)) ≤
      costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T) := by
  let u := Classical.ofNonempty (α := Place)
  have h := b.middle_le (dim_TW A T (b_cap L)) (b.tw_good (pred L)) (b.tw_good (B L)) (b.igood f)
    ((b.lhs.station u).diff_injective (b.rhs.station u))
    (show Surjective (onto f) from LinearMap.surjective_rangeRestrict _)
    ((b.lhs.station u).ker_onto (b.rhs.station u) hf) 2 12
    (fun v => (b.lhs.station v).diff_le (b.rhs.station v) (b_len L))
    (fun v y => by
      obtain ⟨x,rfl,hx⟩ := (b.lhs.station v).onto_lift (b.rhs.station v) hf y
      exact (((b.tw_good (B L)).seminorm v).quotient_le _ _).trans hx)
  simp only [Nat.cast_ofNat] at h
  linear_combination h + b.image_cost (contains f hf)
def term (A T : Cover L) (c : qbar) (n : ℕ) :=
  rankOf (T.W n) * base A c + rankOf (A.W n) * base T c
theorem approx_term (hn : D L ≤ n) (hl : n < len L) :
    costOf (gtw A T c n) - term A T c n ≤ 14 * err E (cap A * cap T) ∧
    term A T c n - costOf (gtw A T c n) ≤ 5 * err E (cap A * cap T) := by
  have a := b.lhs.transport hn hl
  have t := b.rhs.transport hn hl
  have l := hl.trans_le (len_twist L)
  have d := dim_TW A T l
  have h := (b.lhs.good n).cost_tensor (b.rhs.good n)
  unfold term
  constructor
  · linear_combination h.1 +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.1 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.1
  · linear_combination h.2 + b.sized d (b.log_small d) +
      swap_err' (dim_bound T l) b.mean_nonneg (by norm_num) a.2 +
      swap_err (dim_bound A l) b.mean_nonneg (by norm_num) t.2
theorem diagonal (hf : Splits f) :
    T.deg * base A c ≤ 73 * err E (cap A * cap T) := by
  have hp : D L ≤ pred L := Nat.le_add_right ..
  have jump (A : Cover L) : rankOf (A.W (B L)) = rankOf (A.W (pred L)) + A.deg := by
    have := dim_jump A (pred L) 1 hp
    rw [one_mul] at this
    exact this
  have e : term A T c (B L) - term A T c (pred L) =
      T.deg * base A c + A.deg * base T c := by
    rw [term, term, jump, jump]
    simp only [Nat.cast_add]
    ring
  linear_combination b.along hf + (b.approx_term (d_b L) (b_len L)).2 +
    (b.approx_term hp ((Nat.lt_succ_self _).trans (b_len L))).1 - e
end Joint
theorem joint_bound {T : Cover L} (b : Joint A T c E) (hf : A.SplitBy T) (hT : T.Regular)
    (hn : D L ≤ n) (hl : n < len L) {l : ℕ} (hl₁ : n < l) (hl₂ : l ≤ len L) :
    jetCost A c n l ≤ ((73 * twistCap L + 8) * twistCap L) * A.deg * mean E := by
  obtain ⟨f,hf⟩ := hf
  have d := b.diagonal hf
  have t := b.lhs.longer hn hl hl₁ hl₂
  have ht : 0 < (T.deg : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT.right
  unfold err cap at d t
  simp only [Nat.cast_mul] at d t ⊢
  apply le_of_mul_le_mul_left _ ht
  linear_combination d + (T.deg : ℝ) * t
theorem assemblyStepHeight [WindowKit] : DetCost where
  spec L c hc := by
    obtain ⟨C,hC,h⟩ := exists_joint hc
    let K := ((73 : ℝ) * twistCap L + 8) * twistCap L
    have ht : 1 ≤ (twistCap L : ℝ) := by
      exact_mod_cast show 1 ≤ twistCap L by unfold twistCap D; omega
    have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) ht
    refine ⟨K*C, one_le_mul_of_one_le_of_one_le hk hC, ?_⟩
    intro A T hf hT n hn hn' l hl hl'
    obtain ⟨E,b,hE⟩ := h A T hf hT
    have e : len L = 4 * (L.d.natDegree + 1) + 2 := by unfold len top B D; omega
    refine (joint_bound b hf hT hn (by omega) hl (by omega)).trans ?_
    have hk' : 0 ≤ K := zero_le_one.trans hk
    change K * _ * _ ≤ _
    linear_combination (K * A.deg) * hE
end Short
end RCost
end OAI361461.Curves
end
end
end
section
noncomputable section
namespace OAI361461.Arith.Echelon
open Function Module Real
open scoped Classical
variable {K V J S T : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]
section
variable (key : J → S) (f : V →ₗ[K] J → K)
def poles : Set J :=
  {j | ∃ x : V, f x j ≠ 0 ∧ ∀ i, key i < key j → f x i = 0}
def select : V →ₗ[K] poles key f → K where
  toFun x j := f x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
variable {key f} [Fintype J]
theorem vanishes {x : V} {Z : Set J}
    (h : ∀ j ∈ Z, ∀ i, key i < key j → i ∈ Z)
    (hp : ∀ j ∈ poles key f, j ∈ Z → f x j = 0) :
    ∀ j ∈ Z, f x j = 0 := by
  by_contra! hn
  let bad := Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩ := bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩ := Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))
theorem bijective (hk : Injective key) (hf : Injective f) :
    Bijective (select key f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key := key) (Z := Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z : Finset (poles key f), ∃ x, ∀ i ∈ Z, f x i = v i by
    obtain ⟨x,hx⟩ := this Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j : poles key f) => key j.val) with
  | empty => exact ⟨0, by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,hy'⟩ := j.property
    refine ⟨x + ((v j - f x j) / f y j) • y, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy, add_sub_cancel]
    · have ne : key i ≠ key j := fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne), mul_zero, add_zero, hx i hi]
variable (hk : Injective key) (hf : Injective f)
def eqv : V ≃ₗ[K] poles key f → K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)
def interpolate : (J → K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)
theorem interp_at (w : J → K) (i : poles key f) :
    f (interpolate hk hf w) i = w i :=
  congrFun ((eqv hk hf).apply_symm_apply (fun j => w j)) i
theorem interp_eq (x : V) : interpolate hk hf (f x) = x :=
  (eqv hk hf).symm_apply_apply x
include hk hf in
theorem card : Fintype.card (poles key f) = finrank K V :=
  (finrank_eq_card_basis (Basis.ofEquivFun (eqv hk hf))).symm
theorem compatible {key' : J → S} (hk' : Injective key')
    (e : Equiv.Perm J) (he : ∀ j, key' (e j) = key j)
    (σ : K →+* K) (hσ : ∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j))
    (w : J → K) (hw : ∀ j, σ (w j) = w (e j)) (j : J) :
    σ (f (interpolate hk hf w) j) = f (interpolate hk' hf w) (e j) := by
  have hm : Set.MapsTo e (poles key f) (poles key' f) := by
    rintro i ⟨x,ne,hx⟩
    obtain ⟨y,hy⟩ := hσ x
    refine ⟨y, by simpa [← hy], fun j hj => ?_⟩
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [← hy, hx j (by simpa [he] using hj), map_zero]
  have hb := (Fintype.bijective_iff_injective_and_card (Set.MapsTo.restrict _ _ _ hm)).mpr
    ⟨fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      (card hk hf).trans (card hk' hf).symm⟩
  obtain ⟨y,hy⟩ := hσ (interpolate hk hf w)
  suffices y = interpolate hk' hf w from this ▸ hy j
  apply (eqv hk' hf).injective
  funext i
  change f y i = f _ i
  rw [interp_at]
  obtain ⟨i,rfl⟩ := hb.2 i
  change f y (e i) = w (e i)
  rw [← hy, interp_at, hw]
theorem bounds [CharZero K] [Algebra.IsAlgebraic ℚ K] {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N) :
    ∃ l, Emb.Budget l (N + (N + N*N)) ∧
      ∀ (v : Emb K) (w : J → K) (b : ℝ),
        (∀ j, v.abv (w j) ≤ exp b) →
        ∀ j, v.abv (f (interpolate hk hf w) j) ≤ exp (l v + b) := by
  let a := Basis.ofEquivFun (eqv hk hf)
  have hr (i) (x) : a.repr x i = f x i := Basis.ofEquivFun_repr_apply ..
  have p : Gauge.Pivot f a := fun i => ⟨i, fun x => (hr i x).symm⟩
  obtain ⟨u,m,nn,hu⟩ := p.exists_height_bound (P := Emb K)
  have hn := (Nat.cast_nonneg _).trans hd
  have bu : Emb.Budget u (N + N*N) :=
    ⟨m.1,nn,m.2.le.trans (add_le_add hc (mul_le_mul_of_nonneg
      hd ((log_le_self (by positivity)).trans hd) (by positivity) hn))⟩
  refine ⟨_,(Emb.budget_arch hn).add bu, fun v w b hw j => ?_⟩
  rw [← a.sum_repr (interpolate hk hf w), map_sum, Finset.sum_apply, add_assoc]
  refine v.abv_sum_le_of_card ?_ fun i _ => ?_
  · rw [Finset.card_univ, card hk hf]; linarith [add_one_le_exp N]
  rw [map_smul, Pi.smul_apply, hr, interp_at, smul_eq_mul, mul_comm]
  exact v.abv_mul_le (hu v i j) (hw i)
end
def expense (N : ℝ) := N + (N + N * (N + (N + N*N)))
theorem exists_projection [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] [Fintype T] [Nonempty T]
    (key : T → J → S) (hk : ∀ t, Injective (key t))
    (f : V →ₗ[K] J → K) (hf : Injective f) {N : ℝ}
    (hc : Gauge.cost (fun v : Emb K => Gauge.test v f) ≤ N)
    (hd : (finrank K V : ℝ) ≤ N)
    (ht : (Fintype.card T : ℝ) ≤ N) :
    ∃ P : (J → K) →ₗ[K] (J → K),
      (∀ w, ∃ x, f x = P w) ∧
      (∀ x, P (f x) = f x) ∧
      (∀ Z : Set J, (∀ t, ∀ j ∈ Z, ∀ i, key t i < key t j → i ∈ Z) →
        ∀ w : J → K, (∀ j ∈ Z, w j = 0) → ∀ j ∈ Z, P w j = 0) ∧
      (∀ (e : Equiv.Perm J) (s : Equiv.Perm T), (∀ t j, key (s t) (e j) = key t j) →
        ∀ σ : K →+* K, (∀ x, ∃ y, ∀ j, σ (f x j) = f y (e j)) →
          ∀ w : J → K, (∀ j, σ (w j) = w (e j)) → ∀ j, σ (P w j) = P w (e j)) ∧
      ∃ l, Emb.Budget l (expense N) ∧
        ∀ (v : Emb K) (w : J → K) (b : ℝ),
          (∀ j, v.abv (w j) ≤ exp b) → ∀ j, v.abv (P w j) ≤ exp (l v + b) := by
  let g := (Fintype.card T : K)
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let F := g⁻¹ • (∑ t, interpolate (hk t) hf)
  let P := f ∘ₗ F
  have app (w j) :
      P w j = g⁻¹ * ∑ t, f (interpolate (hk t) hf w) j := by
    simp [P,F,Finset.sum_apply]
  refine ⟨P, fun w => ⟨F w,rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    funext j
    simp_rw [app, interp_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hg _
  · intro Z hz w hw j hj
    rw [app, Finset.sum_eq_zero, mul_zero]
    intro t _
    exact vanishes (hz t) (fun i hi hi' =>
      (interp_at _ _ w ⟨i,hi⟩).trans (hw i hi')) j hj
  · intro e s he σ hσ w hw j
    rw [app, app, map_mul, map_inv₀, map_sum, show σ g = g by simp [g]]
    congr 1
    exact Fintype.sum_equiv s _ _ fun t =>
      compatible (hk t) hf (hk (s t)) e (he t) σ hσ w hw j
  choose u bu hu using (fun t => bounds (hk t) hf hc hd)
  have hone : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have hn : 0 ≤ N := zero_le_one.trans (hone.trans ht)
  let y (_ : Unit) := g⁻¹
  have hy : affineHeight y ≤ N := by
    change height _ ≤ _
    rw [height_inv]
    have h := height_intCast K (Fintype.card T : ℤ)
    rw [Int.cast_natCast, Int.norm_natCast, max_eq_right hone] at h
    exact h.le.trans ((log_le_self (by positivity)).trans ht)
  have fin := Set.finite_range y
  have bs := Emb.Budget.sum (s := Finset.univ) (fun t _ => bu t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bs
  refine ⟨_, ((Emb.budget_logsAff fin).mono hy).add ((Emb.budget_arch hn).add
    (bs.mono (mul_le_mul_of_nonneg_right ht (by positivity)))), fun v w b hw j => ?_⟩
  rw [app, add_assoc]
  refine v.abv_mul_le (v.abv_le_exp_logsAff fin ()) ?_
  rw [add_assoc]
  refine v.abv_sum_le_of_card (by rw [Finset.card_univ]; linarith [add_one_le_exp N])
    fun t h => (hu t v w b hw j).trans ?_
  exact exp_le_exp.mpr (add_le_add_left
    (Finset.single_le_sum (f := fun t => u t v) (fun a _ => (bu a).nonneg v) h) b)
end OAI361461.Arith.Echelon
end
end
section
section
namespace OAI361461.Curves.Cover.Change
variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)
@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a
@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a
section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}
theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]
end
variable {R : Type} [CommRing R] {ι' : k' →+* R}
@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _
theorem taylor_pt_symm (p : A.Pt (ι'.comp σ)) (a : A) :
    B.taylor ((e.pt ι').symm p) (e a) = A.taylor p a := by
  simp
end OAI361461.Curves.Cover.Change
end
end
section
noncomputable section
namespace OAI361461.Curves.Cover.Economy
open Arith Real
variable {M : Line qbar} {B : Cover M} {c : qbar} {D : ℕ}
abbrev Slot (B : Cover M) (c : qbar) := B.Fiber (.id qbar) c
abbrev Vec (B : Cover M) (c : qbar) := Slot B c → qbar
abbrev Idx (B : Cover M) (c : qbar) (D : ℕ) := Slot B c × Fin (D+1)
abbrev Jet (B : Cover M) (c : qbar) (D : ℕ) := Idx B c D → qbar
def val (c : qbar) : B →ₗ[qbar] Vec B c where
  toFun x p := p.val x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Sol.map_smul]
abbrev j (c : qbar) (D : ℕ) : B →ₗ[qbar] Jet B c D := B.jets c (D+1)
def head : Jet B c D →ₗ[qbar] Vec B c := LinearMap.pi fun p => LinearMap.proj (p,0)
theorem head_j (x : B) : head (j c D x) = val c x := by
  funext p
  change B.jets c _ x (p,0) = p.val x
  simp [jets_apply]
structure Symm (B : Cover M) (c : qbar) where
  σ : qbar →+* qbar
  e : Equiv.Perm (Slot B c)
namespace Symm
variable (s : Symm B c)
def idx (D : ℕ) : Equiv.Perm (Idx B c D) := s.e.prodCongr (Equiv.refl _)
def fixed (x : Vec B c) := ∀ p, s.σ (x p) = x (s.e p)
def preserved (x : Jet B c D) := ∀ i, s.σ (x i) = x (s.idx D i)
def preserves (P : Jet B c D →ₗ[qbar] Jet B c D) :=
  ∀ w, s.preserved w → s.preserved (P w)
end Symm
def cheap (v : Emb qbar) (b : ℝ) {I : Type} (x : I → qbar) :=
  ∀ i, v.abv (x i) ≤ exp b
theorem cheap.mono {v : Emb qbar} {a b : ℝ} {I : Type} {x : I → qbar}
    (h : cheap v a x) (hab : a ≤ b) : cheap v b x :=
  fun i => (h i).trans (exp_le_exp.mpr hab)
section Combining
abbrev Proj (B : Cover M) (c : qbar) (D : ℕ) :=
  Jet B c (2*D) →ₗ[qbar] Jet B c (2*D)
structure Good (P : Proj B c D) (l : Emb qbar → ℝ) : Prop where
  ok : M.d.eval c ≠ 0
  nonneg : ∀ v, 0 ≤ l v
  image w : ∃ x ∈ B.W D, j c (2*D) x = P w
  id {x} : x ∈ B.W D → P (j c (2*D) x) = j c (2*D) x
  tri (k : ℕ) (u w : Jet B c (2*D)) :
    (∀ i : Idx B c (2*D), i.2.val < k → u i = w i) →
    ∀ i : Idx B c (2*D), i.2.val < k → P u i = P w i
  cost v b w : cheap v b w → cheap v (l v + b) (P w)
abbrev Lift (B : Cover M) (c : qbar) (D : ℕ) :=
  Vec B c →ₗ[qbar] Jet B c D
structure Partial (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ)
    (H : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W m, j c D x = H w
  lead {x} : x ∈ B.W m → head (H (val c x)) = val c x
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (H w)
  cost v b w : cheap v b w → cheap v (l v + b) (H w)
def inject (k : ℕ) : Vec B c →ₗ[qbar] Jet B c D where
  toFun w i := if i.2.val = k then w i.1 else 0
  map_add' _ _ := by funext i; by_cases h : i.2.val = k <;> simp [h]
  map_smul' _ _ := by ext; simp
variable {P : Proj B c D} {l : Emb qbar → ℝ} (h : Good P l)
include h
theorem partial_lift {m : ℕ} (hm : m ≤ D) :
    ∃ H, Partial P m l H := by
  let k := D-m
  let e (i : Idx B c D) : Idx B c (2*D) := (i.1, ⟨k+i.2, by omega⟩)
  refine ⟨LinearMap.pi (fun i => (LinearMap.proj (e i)).comp (P.comp (inject k))),
    ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨y,hy,eq⟩ := h.image (inject k w)
    have hz : B.jets c k y = 0 := by
      funext i
      change j c (2*D) y (i.1, ⟨i.2,by omega⟩) = 0
      rw [eq, h.tri k (inject k w) 0 (fun u hu => if_neg hu.ne), map_zero]
      rfl
      exact i.2.2
    obtain ⟨x,hx,rfl⟩ := (B.frame.jets_zero_iff (B.isSplitting h.ok) hy).mp hz
    rw [show (D : ℤ)-k = m by omega] at hx
    refine ⟨x,hx,funext fun i => ?_⟩
    change _ = P (inject k w) (e i)
    rw [← eq]
    dsimp only [j]
    rw [jets_shift]
    simp [e, jets_apply]
  · intro x hx
    let y := (B.t-algebraMap qbar B c)^k * x
    have hy : y ∈ B.W D :=
      B.W_mono (by omega : (k:ℤ)+m ≤ D) (mul_mem_W (B.shift_mem c k) hx)
    have hs : ∀ i : Idx B c (2*D), i.2.val < k+1 →
        inject k (val c x) i = j c (2*D) y i := by
      rintro ⟨p,n⟩ hn
      dsimp only [j,y]
      rw [jets_shift]
      change (if n.val = k then p.val x else 0) = if k ≤ n.val then _ else _
      change n.val < k+1 at hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | hi
      · rw [if_neg hl.ne, if_neg (not_le.mpr hl)]
      · rw [if_pos hi, if_pos hi.ge]
        simp [jets_apply, hi]
    funext p
    change P (inject k (val c x)) (e (p,0)) = _
    have hi : (e (p,0)).2.val < k+1 := by simp [e]
    rw [h.tri _ _ _ hs _ hi, h.id hy, ← hs _ hi]
    exact if_pos (by simp [e])
  · intro s hp w hw i
    refine hp (inject k w) ?_ (e i)
    intro u
    change s.σ (if u.2.val = k then w u.1 else 0) =
      if u.2.val = k then w (s.e u.1) else 0
    split
    · exact hw _
    · exact map_zero _
  · intro v b w hw i
    refine h.cost _ _ (inject k w) ?_ (e i)
    intro u
    change v.abv (if u.2.val = k then w u.1 else 0) ≤ _
    split
    · exact hw _
    · rw [map_zero]; exact exp_nonneg _
def running (l : Emb qbar → ℝ) (m : ℕ) (v : Emb qbar) :=
  m * (l v + 2*v.arch (log 2))
structure Fit (P : Proj B c D) (m : ℕ) (l : Emb qbar → ℝ) (J : Lift B c D) : Prop where
  image w : ∃ x ∈ B.W ((m : ℤ) - 1), j c D x = J w
  filtered (i : ℕ) (hi : i < m) (x : B) (hx : x ∈ B.W i) :
    head (J (val c x)) = val c x ∧ ∃ y ∈ B.W i, j c D y = J (val c x)
  fixed (s : Symm B c) : s.preserves P → ∀ w, s.fixed w → s.preserved (J w)
  cost v w : cheap v 0 w → cheap v (running l m v) (J w)
theorem fit (m : ℕ) (hm : m ≤ D+1) : ∃ J, Fit P m l J := by
  induction m with
  | zero =>
    refine ⟨0, fun w => ⟨0, Submodule.zero_mem _, by simp⟩, fun i hi => by omega, ?_, ?_⟩
    · exact fun s _ w _ i => map_zero _
    · intro v w _ i; simp; exact (exp_pos _).le
  | succ m ih =>
    obtain ⟨J,hJ⟩ := ih (by omega)
    obtain ⟨H,hH⟩ := partial_lift h (by omega : m ≤ D)
    let F := J + H.comp (LinearMap.id - head.comp J)
    have app (w) : F w = J w + H (w - head (J w)) := rfl
    have step (w) : ∃ x ∈ B.W m, j c D x = J w := by
      obtain ⟨x,hx,e⟩ := hJ.image w
      exact ⟨x, B.W_mono (by omega) hx, e⟩
    have img (w) : ∃ x ∈ B.W m, j c D x = F w := by
      obtain ⟨x,hx,e⟩ := step w
      obtain ⟨y,hy,e'⟩ := hH.image (w - head (J w))
      exact ⟨x+y, (B.W _).add_mem hx hy, by rw [map_add,e,e',app]⟩
    refine ⟨F, by simpa using img, ?_, ?_, ?_⟩
    · intro i hi x hx
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
      · have hs := hJ.filtered _ hi' x hx
        rw [app, hs.1, sub_self, map_zero, add_zero]
        exact hs
      · refine ⟨?_, img _⟩
        obtain ⟨y,hy,e⟩ := step (val c x)
        rw [app, ← e, map_add, head_j, ← map_sub, hH.lead ((B.W _).sub_mem hx hy),
          map_sub, add_sub_cancel]
    · intro s hp w hw i
      have u := hJ.fixed s hp w hw
      rw [app, Pi.add_apply, Pi.add_apply, map_add, u i]
      congr 1
      refine hH.fixed s hp _ ?_ i
      intro p
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, hw p]
      exact congrArg (_ - ·) (u (p,0))
    · intro v w hw i
      have u := hJ.cost v w hw
      have t := v.arch_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      have := h.nonneg v
      have hw' := hw.mono (by unfold running; positivity : 0 ≤ running l m v)
      have diff : cheap v (v.arch (log 2) + running l m v) (w - head (J w)) :=
        fun p => v.abv_sub_le (hw' p) (u (p,0))
      rw [app, Pi.add_apply, show running l (m+1) v =
        v.arch (log 2) + (l v + (v.arch (log 2) + running l m v)) by
          unfold running; push_cast; ring]
      exact v.abv_add_le (u.mono (by linarith) i) (hH.cost _ _ _ diff i)
end Combining
variable {k : Type} [Field k] {L : Line k} {A T : Cover L}
  {ρ : k →+* qbar} (u : Change ρ A B)
abbrev Fix (ρ : k →+* qbar) :=
  {σ : qbar →+* qbar // σ.comp ρ = ρ}
section Galois
theorem rational [CharZero k] {x : qbar} (h : ∀ σ : Fix ρ, σ.val x = x) :
    ∃ a, ρ a = x := by
  let := ρ.toAlgebra
  have : Algebra.IsAlgebraic k qbar := .tower_top (K := ℚ) k
  have : Normal k qbar := ⟨fun _ => IsAlgClosed.splits _⟩
  have : IsGalois k qbar := ⟨⟩
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) x).mpr fun σ =>
    h ⟨σ.toAlgHom.toRingHom, RingHom.ext (fun a => σ.commutes a)⟩
variable (a : k) (σ : Fix ρ)
def labels : Slot B (ρ a) ≃ A.Fiber ρ (ρ a) := u.fiber (.id _) (ρ a)
def act (A : Cover L) : Equiv.Perm (A.Fiber ρ (ρ a)) :=
  A.mapFiberOf σ.val σ.property (RingHom.congr_fun σ.property a)
theorem act_apply (p : A.Fiber ρ (ρ a)) (x : A) :
    (act a σ A p).val x = σ.val (p.val x) := mapFiberOf_apply ..
def action : Symm B (ρ a) where
  σ := σ.val
  e := labels u a |>.trans (act a σ A) |>.trans (labels u a).symm
theorem action_e (p : Slot B (ρ a)) :
    labels u a ((action u a σ).e p) = act a σ A (labels u a p) :=
  Equiv.apply_symm_apply ..
theorem fixed_val (x : A) : (action u a σ).fixed (val (ρ a) (u x)) := by
  intro p
  change σ.val ((labels u a p).val x) = (labels u a _).val x
  rw [action_e, act_apply]
variable [CharZero k] (m : ℕ)
def basis : Module.Basis (A.frame.WIdx m) qbar (B.W m) :=
  (u.frame A.frame).WBasis m
theorem basis_image (i) : basis u m i = u.WMap m (A.frame.WBasis m i) :=
  u.WBasis_frame ..
abbrev wj (c : qbar) (m D : ℕ) : B.W m →ₗ[qbar] Jet B c D :=
  B.Wjets m c (D+1)
theorem preserved_basis (i) : (action u a σ).preserved
    (wj (ρ a) m D (basis u m i)) := by
  intro z
  rw [basis_image]
  change σ.val (B.jets _ _ (u _) z) = B.jets _ _ (u _) ((action u a σ).idx D z)
  simp only [jets_apply, coeff_taylor, Change.hasse_map]
  exact fixed_val u a σ _ z.1
theorem moved (x : B.W m) :
    ∃ y : B.W m,
      (∀ z, σ.val (wj (ρ a) m D x z) = wj (ρ a) m D y ((action u a σ).idx D z)) ∧
      ∀ i, σ.val ((basis u m).repr x i) = (basis u m).repr y i := by
  let b := basis u m
  let y := b.equivFun.symm (fun i => σ.val (b.repr x i))
  have yc (i) : σ.val (b.repr x i) = b.repr y i :=
    congrFun (b.equivFun.apply_symm_apply (fun i => σ.val (b.repr x i))).symm i
  refine ⟨y, fun z => ?_, yc⟩
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr y]
  rw [map_sum, Finset.sum_apply, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, yc, show σ.val (wj _ _ _ (b i) z) = _ from preserved_basis u a σ m i z]
theorem wj_inj (hc : M.d.eval c ≠ 0) (hm : m ≤ D) :
    Function.Injective (wj (B := B) c m D) :=
  B.frame.Wjets_injective (B.isSplitting hc) (by omega)
theorem descend (hc : M.d.eval (ρ a) ≠ 0) (hm : m ≤ D)
    (x : B.W m)
    (h : ∀ σ, (action u a σ).preserved (wj (ρ a) m D x)) :
    ∃ x' ∈ A.W m, u x' = x := by
  have fixed (i) (σ : Fix ρ) :
      σ.val ((basis u m).repr x i) = (basis u m).repr x i := by
    obtain ⟨y, hy, yc⟩ := moved (D := D) u a σ m x
    have e : x = y := (wj_inj m hc hm) (by
      funext z
      obtain ⟨z,rfl⟩ := ((action u a σ).idx D).surjective z
      exact (h σ z).symm.trans (hy z))
    rw [yc, ← e]
  choose s hs using (fun i => rational (fixed i))
  let x' := ∑ i, s i • A.frame.WBasis m i
  have e : u.WMap m x' = x := by
    simp only [x', map_sum, LinearMap.map_smulₛₗ, hs, ← basis_image]
    exact (basis u m).sum_repr x
  exact ⟨_, x'.property, congrArg Subtype.val e⟩
end Galois
variable (a : k)
section Extract
variable [CharZero k]
theorem choose_frame {P : Proj B (ρ a) D} {l : Emb qbar → ℝ} {J : Lift B (ρ a) D}
    (hc : M.d.eval (ρ a) ≠ 0) (hD : M.d.natDegree ≤ D)
    (hp : ∀ σ, (action u a σ).preserves P) (hj : Fit P (D+1) l J) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, j (ρ a) D (u (F i)) = J (val (ρ a) (u (F i))) := by
  let S (n : ℕ) := {x : A | x ∈ A.W n ∧ (n ≤ D → val (ρ a) (u x) ≠ 0 →
    j (ρ a) D (u x) = J (val (ρ a) (u x)))}
  have span (n) : Submodule.span k (S n) = A.W n := by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) fun x hx => ?_
    by_cases hn : n ≤ D
    swap
    · exact Submodule.subset_span ⟨hx, fun h => (hn h).elim⟩
    obtain ⟨lead,y,hy,eq⟩ := hj.filtered n (by omega) (u x) (u.W_iff.mpr hx)
    have inv (σ) : (action u a σ).preserved (j (ρ a) D y) := by
      rw [eq]
      exact hj.fixed _ (hp σ) _ (fixed_val u a σ x)
    obtain ⟨z,hz,hzy⟩ := descend u a n hc hn ⟨y,hy⟩ inv
    change u z = y at hzy
    subst y
    rw [← eq, head_j] at lead
    have h1 : z ∈ S n := ⟨hz,fun _ _ => by rw [eq,lead]⟩
    have h2 : x-z ∈ S n := ⟨(A.W _).sub_mem hx hz,fun _ h =>
      (h (by rw [map_sub,map_sub,lead,sub_self])).elim⟩
    rw [← sub_add_cancel x z]
    exact Submodule.add_mem _ (Submodule.subset_span h2) (Submodule.subset_span h1)
  obtain ⟨F,hF⟩ := A.exists_frame_mem S span
  refine ⟨F, fun i => (hF i).2 (((u.frame F).wt_le i).trans hD) ?_⟩
  let b := (B.isSplitting hc).basis (u.frame F).toBasis
  have e : b i = val (ρ a) (u (F i)) := by
    funext p
    change b i p = p.val _
    simp only [b,IsSplitting.basis_apply]
    rw [Change.frame_apply]
  rw [← e]
  exact b.ne_zero i
end Extract
variable [CharZero k]
theorem project (hs : A.SplitBy T) (hT : T.Regular)
    (hc : M.d.eval (ρ a) ≠ 0)
    {N : ℝ} (cost : RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim : (Module.finrank qbar (B.W D) : ℝ) ≤ N)
    (deg : (T.deg : ℝ) ≤ N) :
    ∃ (P : Proj B (ρ a) D), ∃ l,
      Good P l ∧ (∀ σ, (action u a σ).preserves P) ∧ Emb.Budget l (Echelon.expense N) := by
  obtain ⟨f,hf⟩ := hs
  have ha : L.d.eval₂ ρ (ρ a) ≠ 0 :=
    (u.line.eval₂_d (.id _) _).symm.trans_ne hc
  have : Nonempty (T.Fiber ρ (ρ a)) :=
    Fintype.card_pos_iff.mp (by rw [T.card_fiber ha]; exact Nat.pos_of_ne_zero hT.2)
  let enum (t : T.Fiber ρ (ρ a)) : Fin A.deg ≃ A.Fiber ρ (ρ a) :=
    Equiv.ofBijective _ (hf t)
  let label t := (labels u a).trans (enum t).symm
  let key t (z : Idx B (ρ a) (2*D)) := toLex (z.2.val, label t z.1)
  have hk (t) : Function.Injective (key t) := by
    intro i j e
    obtain ⟨a,b⟩ := Prod.mk.inj (toLex.injective e)
    exact Prod.ext ((label t).injective b) (Fin.ext a)
  obtain ⟨P,img,retr,tri,fixed,l,b,cheap⟩ := Echelon.exists_projection key hk
    (wj (ρ a) D (2*D)) (wj_inj D hc (by omega)) cost dim
    (by rwa [T.card_fiber ha])
  refine ⟨P,l,⟨hc,b.nonneg, fun w => ?_, fun hx => retr ⟨_,hx⟩, ?_, fun v b w => cheap v w b⟩, ?_,b⟩
  · obtain ⟨x,hx⟩ := img w
    exact ⟨x,x.property,hx⟩
  · intro m v w h i hi
    rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    refine tri {i | i.2.val < m} ?_ _ (fun j hj => sub_eq_zero.mpr (h j hj)) i hi
    intro t j hj i hij
    rcases Prod.Lex.toLex_lt_toLex.mp hij with hij | ⟨hij,_⟩
    · exact lt_trans hij hj
    · exact lt_of_eq_of_lt hij hj
  · intro σ
    refine fixed ((action u a σ).idx _) (act a σ T) ?_ σ.val ?_
    · have h (t p) : label (act a σ T t) ((action u a σ).e p) = label t p := by
        dsimp only [label]
        rw [Equiv.trans_apply, action_e, Equiv.trans_apply]
        obtain ⟨i,he⟩ := (enum t).surjective (labels u a p)
        rw [← he, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
        apply Subtype.ext
        refine Sol.ext fun x => ?_
        rw [act_apply]
        exact (act_apply a σ t (f i x)).symm
      intro t i
      exact congrArg (fun x => toLex (i.2.val,x)) (h t i.1)
    · intro x
      obtain ⟨y,hy,_⟩ := moved (D:=2*D) u a σ D x
      exact ⟨y,hy⟩
theorem economical (hs : A.SplitBy T) (hT : T.Regular)
    (hc : M.d.eval (ρ a) ≠ 0) (hD : M.d.natDegree ≤ D)
    {N : ℝ} (cost : RCost.jetCost B (ρ a) D (2*D+1) ≤ N)
    (dim : (Module.finrank qbar (B.W D) : ℝ) ≤ N)
    (deg : (T.deg : ℝ) ≤ N) :
    ∃ F : A.Frame (Fin A.deg), ∃ l,
      Emb.Budget l ((D+1) * (Echelon.expense N + 2 * log 2)) ∧
      ∀ (v : Emb qbar) (b : Fin A.deg → qbar),
        let x := ∑ i, b i • u (F i)
        (∀ p : B.Fiber (.id _) (ρ a), v.abv (p.val x) ≤ 1) →
        ∀ j, v.abv (B.jets (ρ a) (D+1) x j) ≤ exp (l v) := by
  obtain ⟨P,l,h,p,b⟩ := project u a hs hT hc cost dim deg
  obtain ⟨J,hj⟩ := fit h _ le_rfl
  obtain ⟨F,hF⟩ := choose_frame u a hc hD p hj
  refine ⟨F,running l (D+1),?_,?_⟩
  · rw [← Nat.cast_add_one]
    exact (b.add ((Emb.budget_arch (log_nonneg (by norm_num))).mul
      (by norm_num))).mul (Nat.cast_nonneg _)
  · intro v b x hx
    change cheap _ _ (j (ρ a) D x)
    have e : j (ρ a) D x = J (val (ρ a) x) := by
      simp only [x, map_sum, map_smul, hF]
    rw [e]
    exact hj.cost v _ (fun p => (hx p).trans (exp_zero).ge)
end OAI361461.Curves.Cover.Economy
end
end
section
section
noncomputable section
namespace OAI361461.Arith
open IntermediateField
variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}
def conjugateTuples (x : ι → K) : Set (ι → K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
def conjugateRanges (x : ι → K) : Set (Set K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))
lemma conjugateRanges_eq (x : ι → K) :
    conjugateRanges x = Set.range '' conjugateTuples x :=
  Set.range_comp Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
def allConjugates (x : ι → K) (p : Gal(K/ℚ) × ι) : K :=
  p.1 (x p.2)
lemma range_allConjugates (x : ι → K) :
    Set.range (allConjugates x) = ⋃₀ conjugateRanges x := by
  ext
  constructor
  · rintro ⟨⟨g, i⟩, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, i, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, i, rfl⟩
    exact ⟨(g, i), rfl⟩
lemma mem_fixingSubgroup_jointField (x : ι → K) (g : Gal(K/ℚ)) :
    g ∈ (jointField x).fixingSubgroup ↔ ∀ i, g (x i) = x i := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h i ↦ h _ (mem_jointField x i), fun h y hy ↦ ?_⟩
  have he : g.toAlgHom.comp (jointField x).val = (jointField x).val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    exact h i
  exact DFunLike.congr_fun he ⟨y, hy⟩
lemma fixingSubgroup_jointField (x : ι → K) :
    (jointField x).fixingSubgroup = MulAction.stabilizer Gal(K/ℚ) x := by
  ext
  rw [mem_fixingSubgroup_jointField, MulAction.mem_stabilizer_iff, funext_iff]
  rfl
open scoped Pointwise in
lemma ncard_conjugateRanges_le (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) :
    (conjugateRanges x).ncard ≤ H.index := by
  have horb : conjugateRanges x = MulAction.orbit Gal(K/ℚ) (Set.range x) := by
    apply congrArg Set.range
    exact funext fun g ↦ Set.range_comp g x
  rw [horb, ← MulAction.index_stabilizer]
  apply Subgroup.index_antitone
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  show (g : Gal(K/ℚ)) '' Set.range x = _
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h g hg i
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, h _ (H.inv_mem hg) i, g.apply_symm_apply _⟩
variable [Normal ℚ K]
lemma ncard_conjugateTuples (x : ι → K) :
    (conjugateTuples x).ncard = jointDegree x := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index, fixingSubgroup_jointField,
    MulAction.index_stabilizer]
  rfl
lemma finite_conjugateTuples (hx : (Set.range x).Finite) : (conjugateTuples x).Finite :=
  Set.finite_of_ncard_pos (by rw [ncard_conjugateTuples]; exact jointDegree_pos hx)
lemma jointDegree_le_index (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) = x i) :
    jointDegree x ≤ H.index := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index]
  exact Subgroup.index_antitone (fun _ hg ↦ (mem_fixingSubgroup_jointField ..).mpr (h _ hg))
lemma finite_conjugateRanges (hx : (Set.range x).Finite) : (conjugateRanges x).Finite := by
  rw [conjugateRanges_eq]
  exact (finite_conjugateTuples hx).image _
lemma ncard_conjugateRanges_le_jointDegree (hx : (Set.range x).Finite) :
    (conjugateRanges x).ncard ≤ jointDegree x := by
  rw [conjugateRanges_eq, ← ncard_conjugateTuples]
  exact Set.ncard_image_le (finite_conjugateTuples hx)
lemma finiteRange_allConjugates (hx : (Set.range x).Finite) :
    (Set.range (allConjugates x)).Finite := by
  rw [range_allConjugates]
  refine (finite_conjugateRanges hx).sUnion ?_
  rintro _ ⟨g, rfl⟩
  exact finiteRange_map hx g
lemma affineHeight_allConjugates (hx : (Set.range x).Finite) :
    affineHeight (allConjugates x) ≤ (conjugateRanges x).ncard * affineHeight x := by
  classical
  let := (finite_conjugateRanges hx).fintype
  choose g hg using (fun s : conjugateRanges x ↦
    show ∃ g : Gal(K/ℚ), Set.range (fun i ↦ g (x i)) = s.val from s.property)
  calc
    _ ≤ ∑ s, affineHeight (fun i ↦ g s (x i)) := by
      refine affineHeight_le_sum_of_cover (fun s _ ↦ finiteRange_map hx (g s)) ?_
      rintro ⟨f, i⟩
      refine ⟨⟨_, f, rfl⟩, Finset.mem_univ _, ?_⟩
      rw [hg]
      exact ⟨i, rfl⟩
    _ = _ := by simp [affineHeight_map]
namespace Emb
lemma exists_comap_eq (v w : Emb K) (h : v.base = w.base) :
    ∃ g : Gal(K/ℚ), v.comap (g : K →+* K) = w := by
  rcases v with ⟨p, κ⟩
  rcases w with ⟨q, σ⟩
  change p = q at h
  subst q
  let := κ.toAlgebra
  exact ⟨σ.toRatAlgHom.restrictNormal' K, congrArg (mk p)
    (RingHom.ext (σ.toRatAlgHom.restrictNormal_commutes K))⟩
lemma logsAff_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) :
    v.logsAff x ≤ (conjugateRanges x).ncard * affineHeight x := by
  have hf := finiteRange_allConjugates hx
  have h (w : Emb K) (hw : w.base = v.base) : v.logsAff x ≤ w.logsAff (allConjugates x) := by
    obtain ⟨g, rfl⟩ := exists_comap_eq w v hw
    exact logsAff_le _ (w.logsAff_nonneg hf) fun i ↦ w.abv_le_exp_logsAff hf (g, i)
  refine le_trans ?_ (affineHeight_allConjugates hx)
  rw [← mean_logsAff hf]
  refine le_trans ?_ (contribution_le_mean v.base (light_logsAff hf)
    (fun w ↦ w.logsAff_nonneg hf))
  obtain ⟨b, hb⟩ := (light_logsAff hf).bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (fun σ ↦ ⟨h ⟨_, σ⟩ rfl,
    (le_abs_self _).trans (hb ⟨_, σ⟩)⟩)).1
lemma abv_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp ((conjugateRanges x).ncard * affineHeight x) :=
  (v.abv_le_exp_logsAff hx i).trans (Real.exp_le_exp.mpr (v.logsAff_le_conjugateRanges hx))
end Emb
lemma Emb.abv_le_index (v : Emb K) (hx : (Set.range x).Finite)
    (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (H.index * affineHeight x) :=
  (v.abv_le_conjugateRanges hx i).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_conjugateRanges_le H h))
      (affineHeight_nonneg _)))
section Complex
lemma Emb.abv_le_numberField (v : Emb qbar) {x : ι → qbar} (hx : (Set.range x).Finite)
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (h : ∀ g ∈ GK k, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (Module.finrank ℚ k * affineHeight x) := by
  rw [← index_GK]
  exact v.abv_le_index hx (GK k) h i
lemma norm_galois_le_numberField {x : ι → qbar} (hx : (Set.range x).Finite)
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (h : ∀ g ∈ GK k, ∀ i, g (x i) ∈ Set.range x) (σ : GQ) (i : ι) :
    ‖(σ (x i) : ℂ)‖ ≤ Real.exp (Module.finrank ℚ k * affineHeight x) :=
  Emb.abv_le_numberField ⟨none, qbar.val.toRingHom.comp σ⟩ hx k h i
end Complex
end OAI361461.Arith
end
end
end
section
noncomputable section
namespace OAI361461.Curves.Cover.TransferProof
open Arith Real PowerSeries
open scoped Classical
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
abbrev Frames (A : Cover L) := A.Frame (Fin A.deg)
def mk (F : Frames A) : A.Transfer where
  u b i := if b then A.traceDual F.toBasis i else F i
  dual ι _ hx b i j := by
    cases b
    · exact (A.isSplitting hx).coord F.toBasis i j
    · simpa [mul_comm, eq_comm] using (A.isSplitting hx).coord F.toBasis j i
variable {ρ : k →+* qbar} {c : qbar}
abbrev degree (M : Line qbar) := M.d.natDegree + 1
def factor (M : Line qbar) (c : qbar) : PowerSeries qbar := Polynomial.taylor c M.d
def core (T : A.Transfer) (b : Bool) (p q : A.Fiber ρ c) : PowerSeries qbar :=
  factor (L.map ρ) c ^ b.toNat * T.series b p.val q.val
def seed (T : A.Transfer) (ρ : k →+* qbar) (c : qbar) :
    Bool × A.Fiber ρ c × A.Fiber ρ c × Fin (degree (L.map ρ)+1) → qbar :=
  fun (b,p,q,i) => coeff i (core T b p q)
theorem inverse (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0) (p r : A.Fiber ρ c) :
    (∑ q, core (mk F) false p q * core (mk F) true r q) =
      if p = r then factor (L.map ρ) c else 0 := by
  simp only [core, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
    show ∀ x y, x * (factor (L.map ρ) c * y) = _ from fun x y => mul_left_comm .., ← Finset.mul_sum]
  let X (b) := Matrix.of fun (s : A.Fiber ρ c) i => A.taylor s.val ((mk F).u b i)
  let E (b) := (mk F).evalMat b ρ c
  let Y b := (E b).map C
  have e : (E true).transpose * E false = 1 := (mk F).transpose_mul_evalMat true hc
  have y : (Y true).transpose * Y false = 1 := by
    change (E true).transpose.map C * (E false).map C = 1
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have x : X false * (X true).transpose = 1 :=
    (A.isSplitting hc).taylor.matrix_mul F.toBasis
  change _ * ((X false * (Y true).transpose) *
    (X true * (Y false).transpose).transpose) p r = _
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Y false), y, Matrix.one_mul, x, Matrix.one_apply]
  simp
theorem recurrence (F : Frames A) (hc : L.d.eval₂ ρ c ≠ 0)
    (v : Emb qbar) {a : ℝ} (ha : 0 ≤ a) (D : ℕ)
    (hf : ∀ i, i ≤ D → v.abv (coeff i (factor (L.map ρ) c)) ≤ exp a)
    (h : ∀ p q : A.Fiber ρ c, ∀ i, i ≤ D →
      v.abv (coeff i (core (mk F) false p q)) ≤ exp a)
    (b : Bool) (r p : A.Fiber ρ c) (i : ℕ) (hi : i ≤ D) :
    v.abv (coeff i (core (mk F) b r p)) ≤
      Real.exp ((D+1) * (v.arch (log 2 + ((D+1) + A.deg)) + a)) := by
  let s := v.arch (log 2 + ((D+1) + A.deg)) + a
  have has : a ≤ s :=
    le_add_of_nonneg_left (v.arch_nonneg (add_nonneg (log_nonneg (by norm_num)) (by positivity)))
  have hs := ha.trans has
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hi) 1) hs))
  cases b
  · exact (h r p i hi).trans (exp_le_exp.mpr
      (has.trans (le_mul_of_one_le_left hs (by simp))))
  induction i using Nat.strong_induction_on generalizing p with
  | h i ih =>
    have e := congrArg (coeff i) (inverse F hc p r)
    simp_rw [map_sum, coeff_mul] at e
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (a := (0,i)) (by simp)] at e
    have lead (q : A.Fiber ρ c) :
        coeff 0 (core (mk F) false p q) = if p=q then 1 else 0 := by
      simp [core, Transfer.K_same]
    simp only [lead, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
    rw [eq_sub_of_add_eq e, show (i+1:ℝ)*s =
      v.arch (log 2) + (v.arch (D+1) + (v.arch A.deg + (a + i * s))) by
        rw [add_mul, one_mul]; dsimp only [s]; rw [Emb.arch_add, Emb.arch_add]; ring]
    refine v.abv_sub_le ?_ (v.abv_sum_le_of_card ?_ ?_)
    · split
      · refine (hf i hi).trans (exp_le_exp.mpr ?_)
        linarith only [v.arch_nonneg (show 0 ≤ (D:ℝ)+1 by positivity),
          v.arch_nonneg (Nat.cast_nonneg A.deg),
          mul_nonneg (Nat.cast_nonneg i) hs]
      · rw [map_zero, map_zero]; positivity
    · simp; linarith only [show (i:ℝ) ≤ D by exact_mod_cast hi, add_one_le_exp ((D:ℝ)+1)]
    · rintro ⟨j,k⟩ hjk
      obtain ⟨ne,sum⟩ := Finset.mem_erase.mp hjk
      simp at sum ne
      have hk : k < i := by omega
      refine v.abv_sum_le_of_card (by rw [Finset.card_univ, A.card_fiber hc]
                                      linarith [add_one_le_exp A.deg]) fun q _ =>
        v.abv_mul_le (h _ _ _ (by omega)) ((ih k hk q (by omega)).trans
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hs)))
def col (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  ∑ i, q (T.u (!b) i) • A.change ρ (T.u b i)
def cleared (T : A.Transfer) (b : Bool) (q : A.Pt ρ) : A.map ρ :=
  (L.map ρ).d ^ b.toNat • col T b q
theorem series_eq (T : A.Transfer) (b : Bool) (q : A.Pt ρ)
    (p : (A.map ρ).Pt (.id qbar)) :
    (A.map ρ).taylor p (col T b q) =
      T.series b ((A.change ρ).pt (.id _) p) q := by
  simp [col, Transfer.series, taylor_smul, smul_eq_C_mul, mul_comm]
theorem core_eq (T : A.Transfer) (b : Bool) (q : A.Fiber ρ c)
    (p : (A.map ρ).Fiber (.id qbar) c) :
    (A.map ρ).taylor p.val (cleared T b q.val) =
      core T b ((A.change ρ).fiber (.id _) c p) q := by
  rw [cleared, Algebra.smul_def, map_pow, map_mul, map_pow,
    fiber_taylor_poly, series_eq]; rfl
theorem membership [CharZero k] (F : Frames A) (b : Bool) (q : A.Pt ρ) :
    cleared (mk F) b q ∈ (A.map ρ).W (degree (L.map ρ)) := by
  let u := A.change ρ
  rw [cleared, col, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_comm]
  refine Submodule.smul_mem _ _ ?_
  cases b
  · simp only [Bool.toNat_false, pow_zero, one_smul]
    change u (F i) ∈ _
    rw [← u.frame_apply]
    refine (A.map ρ).W_mono ?_ ((u.frame F).mem_W i)
    have := (u.frame F).wt_le i
    unfold degree; omega
  · have h := (u.frame F).d_traceDual_W i
    rw [u.frame_toBasis, u.traceDual, u.basis_apply] at h
    rw [Bool.toNat_true, pow_one]
    exact (A.map ρ).W_mono (by unfold degree; omega) h
def fk (M : Line qbar) (c : qbar) (i : Fin (degree M+1)) :=
  coeff i.val (factor M c)
def primary (M : Line qbar) (c : qbar) (N : ℝ) : ℝ :=
  let d : ℝ := degree M + 1
  d * (log 2 + (d + N) +
    (d * (Echelon.expense N + 2 * log 2) + affineHeight (fk M c)))
theorem cheap_seed [CharZero k] {T : Cover L} (hs : A.SplitBy T) (hT : T.Regular)
    (a : k) (ha : L.d.eval₂ ρ (ρ a) ≠ 0)
    {N : ℝ}
    (cost : RCost.jetCost (A.map ρ) (ρ a) (degree (L.map ρ)) (2*degree (L.map ρ)+1) ≤ N)
    (dim : (Module.finrank qbar ((A.map ρ).W (degree (L.map ρ))) : ℝ) ≤ N)
    (da : (A.deg : ℝ) ≤ N) (dt : (T.deg : ℝ) ≤ N) :
    ∃ F : Frames A, affineHeight (seed (mk F) ρ (ρ a)) ≤ primary (L.map ρ) (ρ a) N := by
  let M := L.map ρ
  let c := ρ a
  let d := degree M
  have hc : M.d.eval c ≠ 0 := (Polynomial.eval_map _ _).trans_ne ha
  obtain ⟨F,l,bl,hl⟩ := Economy.economical (A.change ρ) a hs hT hc (Nat.le_succ _) cost dim dt
  have fin := Set.finite_range (fk M c)
  have arch := Emb.budget_arch (K := qbar)
    (show 0 ≤ log 2 + (((d : ℝ)+1) + A.deg) from
      add_nonneg (log_nonneg (by norm_num)) (by positivity))
  refine ⟨F, ((arch.add (bl.add (Emb.budget_logsAff fin))).mul
    (by positivity : 0 ≤ (d : ℝ)+1)).mono ?_ |>.aff ?_⟩
  · dsimp [primary]; gcongr
  rintro v ⟨b,r,p,i⟩
  have nl := bl.nonneg v
  have na := v.logsAff_nonneg fin
  refine recurrence F ha v (add_nonneg nl na) d ?_ ?_ b r p _ (Nat.le_of_lt_succ i.isLt)
  · exact fun n hn => (v.abv_le_exp_logsAff fin ⟨n, Nat.lt_succ_of_le hn⟩).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left nl))
  · intro p q n hn
    obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) c).surjective p
    rw [← core_eq, cleared, Bool.toNat_false, pow_zero, one_smul]
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right na))
    refine hl v _ ?_ (p, ⟨n,Nat.lt_succ_of_le hn⟩)
    intro s
    change v.abv (s.val (col (mk F) false q.val)) ≤ 1
    rw [← (A.map ρ).constantCoeff_taylor, series_eq, Transfer.constantCoeff_series]
    change v.abv ((mk F).K false ((A.change ρ).fiber (.id _) c s).val q.val) ≤ _
    rw [Transfer.K_same]
    split <;> simp
variable [NumberField k]
def bill (F : Frames A) (ρ : k →+* qbar) (a : k) :=
  affineHeight (seed (mk F) ρ (ρ a))
theorem orbit (F : Frames A) (a : k) (v : Emb qbar) (i) :
    v.abv (seed (mk F) ρ (ρ a) i) ≤ exp ((Module.finrank ℚ k : ℝ) * bill F ρ a) := by
  let E := ρ.toRatAlgHom.fieldRange
  have he : Module.finrank ℚ k = E.fixingSubgroup.index :=
    ρ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq.trans
      E.finrank_eq_fixingSubgroup_index
  have : E.fixingSubgroup.FiniteIndex := ⟨by rw [← he]; exact Module.finrank_pos.ne'⟩
  rw [he]
  refine v.abv_le_index (Set.finite_range _) _ ?_ i
  rintro g hg ⟨b,p,q,j⟩
  let σ := g.toAlgHom.toRingHom
  have fix (x) : σ (ρ x) = ρ x :=
    (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ ⟨x,rfl⟩
  have comp : σ.comp ρ = ρ := RingHom.ext fix
  let e := A.mapFiberOf σ comp (fix a)
  refine ⟨⟨b,e p,e q,j⟩,?_⟩
  dsimp only [seed]
  change _ = σ _
  have fm : PowerSeries.map σ (factor (L.map ρ) (ρ a)) = factor (L.map ρ) (ρ a) := by
    ext n : 1
    simp only [factor, coeff_map, Polynomial.coeff_coe]
    change σ ((Polynomial.taylor _ (L.d.map ρ)).coeff _) = _
    rw [← Polynomial.coeff_map, Polynomial.map_taylor, fix, Polynomial.map_map, comp]
    rfl
  rw [← coeff_map]
  unfold core
  rw [map_mul (PowerSeries.map σ), map_pow (PowerSeries.map σ), fm,
    Transfer.map_series_of _ σ b _ _ (e p).val (e q).val]
    <;> exact fun _ => (mapFiberOf_apply ..).symm
variable (F : Frames A) (ρ) (a : k)
theorem norm_bound {v : Emb qbar} {l : ℝ} (wa : (A.map ρ).Window (ρ a) v l)
    {m : ℝ} (h : ∀ i, v.abv (seed (mk F) ρ (ρ a) i) ≤ exp m)
    (b : Bool) (q : A.Fiber ρ (ρ a)) :
    (A.map ρ).spectral v.hom (cleared (mk F) b q.val) ≤
      Real.exp ((degree (L.map ρ)+1) * l + m) := by
  rw [exp_add]
  refine wa.bound (membership F b _) (exp_nonneg _) ?_
  rintro ⟨p,j⟩
  rw [jets_apply, core_eq]
  exact h ⟨b,_,q,j⟩
theorem height_bound (Z : Finset qbar) {l : Emb qbar → ℝ} {H : ℝ}
    (bud : Emb.Budget l H)
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (w : ∀ x ∈ Z, (L.map ρ).d.eval x ≠ 0 → ∀ v, (A.map ρ).Window x v (l v))
    (m : ℕ) :
    affineHeight ((mk F).coeffs ρ a Z m) ≤
      (2*degree (L.map ρ)+3+m)*H + bill F ρ a := by
  have fin := Set.finite_range (seed (mk F) ρ (ρ a))
  refine ((bud.mul (by positivity : 0 ≤ 2*(degree (L.map ρ) : ℝ)+3+m)).add
    (Emb.budget_logsAff fin)).aff ?_
  rintro v ⟨⟨x,p⟩,q,b,i⟩
  obtain ⟨p,rfl⟩ := ((A.change ρ).fiber (.id _) x.val).surjective p
  have ord := ((A.map ρ).eval_isUnit p.val).ne_zero
  rw [p.property] at ord
  change v.abv (coeff _ ((mk F).series b ((A.change ρ).pt _ p.val) q.val)) ≤ _
  rw [← series_eq]
  refine ((w _ x.property ord v).clearing (membership F b q.val) p i).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_bound ρ F a (wa v)
    (v.abv_le_exp_logsAff fin) b q) (exp_nonneg _)).trans ?_
  rw [← exp_add, exp_le_exp, ← add_assoc, ← add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (bud.nonneg v)) le_rfl
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  cases b <;> simp <;> linarith
def front (L : Line k) : ℝ :=
  let x := L.d.leadingCoeff⁻¹
  (minpoly ℚ x).natDegree * height x
lemma front_nonneg : 0 ≤ front L :=
  mul_nonneg (Nat.cast_nonneg _) (height_nonneg _)
theorem arch_bound {l : Emb qbar → ℝ} {C : ℝ}
    (wa : ∀ v, (A.map ρ).Window (ρ a) v (l v))
    (wl : ∀ v, v.base = none → l v ≤ C)
    (ι : k →+* ℂ) (b : Bool) (p : A.Pt ι) (q : A.Fiber ι (ι a))
    {R : ℝ} (hR : 0 ≤ R)
    (hp : ‖A.z p‖ ≤ exp R)
    (hd : ∀ z ∈ L.poles ι, exp (-R) ≤ ‖A.z p - z‖) :
    ‖(mk F).K b p q.val‖ ≤
      exp (front L + (degree (L.map ρ)+1)*C + Module.finrank ℚ k * bill F ρ a +
        (degree (L.map ρ)+(L.d.natDegree : ℝ)) * R) := by
  have den : (‖L.d.eval₂ ι (A.z p)‖^b.toNat)⁻¹ ≤ exp (front L + L.d.natDegree * R) := by
    cases b
    · simp only [Bool.toNat_false, pow_zero, inv_one]
      exact one_le_exp (add_nonneg front_nonneg (by positivity))
    · rw [Bool.toNat_true, pow_one, exp_add, exp_nat_mul]
      refine (L.inv_norm_eval_d_le ι (exp_pos R) _
        (by simpa [dist_eq_norm, exp_neg] using hd)).trans ?_
      rw [← norm_inv, ← map_inv₀]
      exact mul_le_mul_of_nonneg_right (norm_map_le ..) (by positivity)
  have ne := norm_ne_zero_iff.mpr (A.eval_isUnit p).ne_zero
  rw [← inv_mul_cancel_left₀ (pow_ne_zero b.toNat ne) ‖(mk F).K b p q.val‖]
  obtain ⟨σ,rfl⟩ := Emb.exists_comp_eq ρ ι
  obtain ⟨q,rfl⟩ := (A.mapFiber (ι := ρ) (x := ρ a) σ).surjective q
  obtain ⟨p,rfl⟩ := ((A.change ρ).pt σ).surjective p
  have eq : (mk F).K b ((A.change ρ).pt σ p) (A.mapFiber σ q).val =
      p (col (mk F) b q.val) := by
    simp [Transfer.K,col,Sol.map_smul,mul_comm]
  refine (mul_le_mul_of_nonneg_right den (by positivity)).trans ?_
  rw [eq, Change.z_pt, ← (A.change ρ).line.eval₂_d, ← norm_pow_poly_smul]
  let v : Emb qbar := ⟨none,σ⟩
  have y := ((A.map ρ).spectralBounds_complex σ).growth (membership F b q.val) p
  rw [Change.z_pt] at hp
  have z := y.trans (mul_le_mul (norm_bound ρ F a (wa v) (orbit F a v) b q)
    (pow_le_pow_left₀ (by positivity) (max_le (one_le_exp hR) hp) _) (by positivity)
    (exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left z (exp_nonneg _)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (wl v rfl)
    (show 0 ≤ (degree (L.map ρ):ℝ) + 1 by positivity)]
def Poly (f : ℝ → ℝ) := ∃ n : ℕ, ∀ x, 2 ≤ x → |f x| ≤ x^n
namespace Poly
variable {f g : ℝ → ℝ}
theorem const (a : ℝ) : Poly (fun _ => a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt |a| (by norm_num : (1:ℝ) < 2)
  exact ⟨n, fun _ h => hn.le.trans (pow_le_pow_left₀ (by norm_num) h _)⟩
theorem id : Poly (fun x => x) :=
  ⟨1, fun x hx => by rw [pow_one, abs_of_pos (by linarith)]⟩
theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n+1, fun x hx => ?_⟩
  have h : 1 ≤ x := by linarith
  rw [pow_succ']
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx
    (pow_nonneg (zero_le_one.trans h) (m+n))))
  rw [two_mul]
  exact add_le_add ((hm x hx).trans (pow_le_pow_right₀ h (by omega)))
    ((hn x hx).trans (pow_le_pow_right₀ h (by omega)))
theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨m+n, fun x hx => ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul (hm x hx) (hn x hx) (abs_nonneg _) (pow_nonneg (by linarith) _)
end Poly
def size (A T : Cover L) := A.deg + (T.deg : ℝ) + 2
lemma seed_poly [RCost.DetCost] (ha : L.d.eval₂ ρ (ρ a) ≠ 0) :
    ∃ f, Poly f ∧ ∀ A T : Cover L, A.SplitBy T → T.Regular →
      ∃ F : Frames A, bill F ρ a ≤ f (size A T) := by
  obtain ⟨C,hC,h⟩ := RCost.DetCost.spec (L.map ρ) (ρ a)
    ((Polynomial.eval_map _ _).trans_ne ha)
  let D := degree (L.map ρ)
  let N (x : ℝ) := C * x * x + x * (D+1)
  have pn : Poly N := ((Poly.const C).mul Poly.id |>.mul Poly.id).add
    (Poly.id.mul (Poly.const _))
  refine ⟨fun x => primary (L.map ρ) (ρ a) (N x), ?_, ?_⟩
  · dsimp only [primary, Echelon.expense]
    repeat' first | exact pn | exact Poly.const _ | apply Poly.add | apply Poly.mul
  intro A T hs hT
  specialize h _ _ (hs.map ρ) (hT.map ρ) D le_rfl (by unfold D degree; omega)
    (2*D+1) (by omega) (by unfold D degree; omega)
  rw [(A.change ρ).deg, (T.change ρ).deg] at h
  have hd := (A.map ρ).frame.finrank_W_le D
  rw [(A.change ρ).deg, show ((D : ℤ)+1).toNat = D+1 by omega] at hd
  let x := size A T
  have da : (A.deg : ℝ) ≤ x := by unfold x size; linarith
  have dt : (T.deg : ℝ) ≤ x := by unfold x size; linarith
  have hx : 1 ≤ x := by unfold x size; linarith
  have x0 := zero_le_one.trans hx
  have C0 := zero_le_one.trans hC
  have dim : x * (D+1) ≤ N x := le_add_of_nonneg_left (by positivity)
  have xn : x ≤ N x := (le_mul_of_one_le_right x0 (by simp : (1:ℝ) ≤ D+1)).trans dim
  refine cheap_seed hs hT a ha ?_ ?_ (da.trans xn) (dt.trans xn)
  · exact h.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left da C0) (log_le_self x0) (log_nonneg hx)
      (mul_nonneg C0 x0)).trans (le_add_of_nonneg_right (by positivity)))
  · exact le_trans (by exact_mod_cast hd)
      ((mul_le_mul_of_nonneg_right da (by positivity : (0:ℝ) ≤ D+1)).trans dim)
end OAI361461.Curves.Cover.TransferProof
namespace OAI361461.Curves.Cover
open TransferProof Arith Real
theorem HasTransferQuant.assemblyStep [WindowKit] [RCost.DetCost] :
    HasTransferQuant := by
  classical
  intro k _ _ L ρ a ha Z
  have ha' : L.d.eval₂ ρ (ρ a) ≠ 0 := by simpa using ha
  obtain ⟨f,pf,cheap⟩ := seed_poly ρ a ha'
  obtain ⟨C,hC,w⟩ := WindowKit.family (L.map ρ) (insert (ρ a) Z)
  let D : ℝ := degree (L.map ρ)
  let arch (x) := front L + (D+1)*C + Module.finrank ℚ k * f x
  let fee (x) := (2*D+3) * (C*x) + f x
  let H x := 1 + arch x + fee x
  have poly : TransferProof.Poly H :=
    TransferProof.Poly.add (TransferProof.Poly.add (TransferProof.Poly.const 1) (TransferProof.Poly.add (TransferProof.Poly.const (front L + (D+1)*C)) (TransferProof.Poly.mul (TransferProof.Poly.const (Module.finrank ℚ k : ℝ)) pf))) (TransferProof.Poly.add (TransferProof.Poly.mul (TransferProof.Poly.const (2*D+3)) (TransferProof.Poly.mul (TransferProof.Poly.const C) TransferProof.Poly.id)) pf)
  obtain ⟨n,p⟩ := poly
  obtain ⟨t,ht⟩ := exists_nat_gt (max C (D+L.d.natDegree))
  let b := n+t
  have hb : max C (D+L.d.natDegree) ≤ b := ht.le.trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  obtain ⟨cb,db⟩ := max_le_iff.mp hb
  refine ⟨b, by exact_mod_cast hC.trans cb, ?_⟩
  intro A T hs hT
  let x := size A T
  have x2 : 2 ≤ x := by unfold x size; linarith
  have x1 : 1 ≤ x := by linarith
  have x0 := zero_le_one.trans x1
  obtain ⟨F,hF⟩ := cheap _ _ hs hT
  have f0 : 0 ≤ f x := (affineHeight_nonneg _).trans hF
  have budget := (hs.map ρ).budget (hT.map ρ)
  rw [(T.change ρ).deg] at budget
  obtain ⟨l,cost,loss,win⟩ := w T.deg
  have C0 := zero_le_one.trans hC
  have cost' := cost.mono (mul_le_mul_of_nonneg_left (show log (T.deg+2) ≤ log x by
    apply log_le_log (by positivity); unfold x size; linarith) C0)
  have wa := win (ρ a) (Finset.mem_insert_self ..)
    ((Polynomial.eval_map _ _).trans_ne ha') budget
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have fL : 0 ≤ front L := front_nonneg
  have h1 : 0 ≤ arch x := by unfold arch; positivity
  have h2 : 0 ≤ fee x := by unfold fee; positivity
  refine ⟨H x, by unfold H; linarith,
    fun _ => (le_abs_self _).trans ((p _ x2).trans (pow_le_pow_right₀ x1 (Nat.le_add_right ..))),
    TransferProof.mk F, ?_, ?_⟩
  · intro m
    refine (height_bound ρ F a Z cost' wa (fun y hy hz =>
      win y (Finset.mem_insert_of_mem hy) hz budget) m).trans ?_
    rw [add_mul, add_right_comm]
    refine add_le_add ?_ ?_
    · refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (log_le_self x0) C0) (by positivity)) hF).trans ?_
      exact le_add_of_nonneg_left (add_nonneg zero_le_one h1)
    · rw [← mul_assoc, mul_comm _ C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (Nat.cast_nonneg _))
        (log_nonneg x1)
  · intro ι side p q R hR hp hd
    refine (arch_bound ρ F a wa loss ι side p q hR hp hd).trans (exp_le_exp.mpr
      (add_le_add ?_ (mul_le_mul_of_nonneg_right db hR)))
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hF (by positivity)) _).trans ?_
    change arch x ≤ 1 + arch x + fee x
    linarith only [h2]
theorem HasTransferQual.assemblyStep (h : HasTransferQuant) : HasTransferQual :=
  HasTransfer.mono h (fun _ => trivial)
end OAI361461.Curves.Cover
end
end
section
open OAI361461.Curves
theorem OMAFold.Nb06da92e88e0.sol_H2 : OMAFold.Nb06da92e88e0.H2 := by
  intro hWK
  haveI := hWK
  haveI hDC : RCost.DetCost := RCost.Short.assemblyStepHeight
  haveI hQuant : Cover.HasTransferQuant := Cover.HasTransferQuant.assemblyStep
  exact ⟨hDC, Cover.HasTransferQual.assemblyStep hQuant⟩
end
end


theorem OMA.solution : OMA.R_mo_361461_R2_H3_R1_H2_R1.H1 := 
  ⟨OMAFold.N0c02594765aa.main OMAFold.N0c02594765aa.sol_H1 OMAFold.N0c02594765aa.sol_H2,
    OMAFold.Nb06da92e88e0.main OMAFold.Nb06da92e88e0.sol_H1 OMAFold.Nb06da92e88e0.sol_H2⟩
