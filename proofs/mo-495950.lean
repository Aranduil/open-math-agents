import OMAStatements.S_mo_495950

/-
反例取四次曲面族 wxyz = (x−ty)(x−y/t)(x−2y)(x−y/2) + z⁴，考察二次上同调。
在 z = 0 上选取斜率为 t 和 1/t 的两条直线。它们分别给出光滑真测试循环，
但绕参数原点扫过的三维链使它们的差在总空间中成为边界。

下面先构造可在光滑测试源上比较的 Chern 上链，再证明上述边界关系和曲面族的
代数性质。最后用两组射影坐标和参数对数构造沿回路不变的类。两条直线上的
边界绕数符号相反，因而这个类不能从总空间拉回。
-/

noncomputable section
namespace OMA.CycleTest
open Filter Set Topology Metric

section AnalyticChart

private theorem implicit_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E × ℂ → ℂ} {x : E} {z d : ℂ}
    (hf : AnalyticAt ℂ f (x,z)) (hz : f (x,z) = 0)
    (h : HasDerivAt (fun t => f (x,t)) d z) (hd : d ≠ 0) :
    ∃ r : E → ℂ, AnalyticAt ℂ r x ∧ r x = z ∧
      (∀ᶠ y in 𝓝 x, f (y,r y) = 0) ∧ ∀ᶠ y in 𝓝 (x,z), f y = 0 → r y.1 = y.2 := by
  let G (a : E × ℂ) := (a.1, f a)
  have hG : AnalyticAt ℂ G (x,z) := analyticAt_fst.prod hf
  let L := (ContinuousLinearMap.fst ℂ E ℂ).prod (fderiv ℂ f (x,z))
  have hL : HasFDerivAt G L (x,z) :=
    hasFDerivAt_fst.prodMk hf.hasStrictFDerivAt.hasFDerivAt
  have hR := (hf.hasStrictFDerivAt.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right x z)).unique h.hasFDerivAt
  have hin : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v,a⟩ hp
    have hv : v = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hp)
    subst v
    have he : fderiv ℂ f (x,z) (0,a) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hp)
    have hv := DFunLike.congr_fun hR a
    change fderiv ℂ f (x,z) (0,a) = a * d at hv
    rw [hv] at he
    simp [((mul_eq_zero.mp he).resolve_right hd)]
  let i := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩).toContinuousLinearEquiv
  have heq : fderiv ℂ G (x,z) = i.toContinuousLinearMap := hL.fderiv
  have hG' : HasStrictFDerivAt G i.toContinuousLinearMap (x,z) := heq ▸ hG.hasStrictFDerivAt
  let e := hG'.toOpenPartialHomeomorph G
  have hs : (x,z) ∈ e.source := hG'.mem_toOpenPartialHomeomorph_source
  have he : e (x,z) = (x,0) := Prod.ext rfl hz
  have ht : (x,(0 : ℂ)) ∈ e.target := he ▸ e.map_source hs
  have ha : AnalyticAt ℂ e.symm (x,0) := he ▸ e.analyticAt_symm' hs hG heq
  let r (y : E) := (e.symm (y,0)).2
  refine ⟨r, analyticAt_snd.comp (f := fun y => e.symm (y,0))
    (ha.comp (f := fun y => (y,0)) (analyticAt_id.prod analyticAt_const)), ?_, ?_, ?_⟩
  · exact congrArg Prod.snd (he ▸ e.left_inv hs : e.symm (x,0) = (x,z))
  · have hc : Continuous (fun y : E => (y,(0 : ℂ))) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with y hy
    have hy' : G (e.symm (y,0)) = (y,0) := e.right_inv hy
    have he' : (e.symm (y,0)).1 = y := congrArg Prod.fst hy'
    have he'' : f (e.symm (y,0)) = 0 := congrArg Prod.snd hy'
    exact (congrArg f (show (y,r y) = e.symm (y,0) from Prod.ext he'.symm rfl)).trans he''
  · filter_upwards [e.open_source.mem_nhds hs] with y hy hy'
    have he' : e y = (y.1,0) := Prod.ext rfl hy'
    exact congrArg Prod.snd (he' ▸ e.left_inv hy : e.symm (y.1,0) = y)

variable {n : ℕ}
private abbrev Coords (n : ℕ) := Fin n → ℂ
private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

private lemma eval_an (m : Poly n) (x : Coords n) :
    AnalyticAt ℂ (fun u => MvPolynomial.eval u m) x := by
  induction m using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ha.mul ((ContinuousLinearMap.proj i : Coords n →L[ℂ] ℂ).analyticAt x)

open Polynomial

private def pol (p : Polynomial (Poly n)) (w : Coords n × ℂ) :=
  p.eval₂ (MvPolynomial.eval w.1) w.2

private lemma pol_an (p : Polynomial (Poly n)) (x : Coords n × ℂ) :
    AnalyticAt ℂ (pol p) x := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [show pol (a + b) = pol a + pol b by ext1 w; simp only [pol,eval₂_add,Pi.add_apply]]
    exact ha.add hb
  | monomial i a =>
    rw [show pol (monomial i a) = fun w => MvPolynomial.eval w.1 a * w.2 ^ i by
      ext1 w; simp only [pol,eval₂_monomial]]
    exact ((eval_an a x.1).comp (f := Prod.fst) analyticAt_fst).mul (analyticAt_snd.pow i)

private lemma pol_deriv (p : Polynomial (Poly n)) (x : Coords n) (z : ℂ) :
    HasDerivAt (fun t => pol p (x,t)) (pol (derivative p) (x,z)) z := by
  simpa only [pol,eval₂_eq_eval_map,derivative_map] using
    (p.map (MvPolynomial.eval x)).hasDerivAt z

variable {B : Type} [CommRing B] [Algebra ℂ B]
variable [Algebra (Poly n) B] [IsScalarTower ℂ (Poly n) B]
private def uv (n : ℕ) [Algebra (Poly n) B] (φ : B →+* ℂ) : Coords n :=
  fun i => φ (algebraMap (Poly n) B (MvPolynomial.X i))

private def OverC (φ : B →+* ℂ) := ∀ z, φ (algebraMap ℂ B z) = z

private lemma eu {φ : B →+* ℂ} (h : OverC φ) :
    φ.comp (algebraMap (Poly n) B) = MvPolynomial.eval (uv n φ) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,MvPolynomial.eval_C]
    change φ (algebraMap _ _ (algebraMap ℂ (Poly n) r)) = _
    rw [← IsScalarTower.algebraMap_apply]
    exact h r
  · intro i
    rw [MvPolynomial.eval_X]
    rfl

variable (P : StandardEtalePresentation (Poly n) B)
private def xy (P : StandardEtalePresentation (Poly n) B) (φ : B →+* ℂ) :=
  (uv n φ,φ P.x)

private lemma pol_map {φ : B →+* ℂ} (h : OverC φ) (p : Polynomial (Poly n)) :
    φ (aeval P.x p) = pol p (xy P φ) := by
  rw [aeval_def,hom_eval₂,eu h]
  rfl

private lemma xy_prop {φ : B →+* ℂ} (h : OverC φ) :
    pol P.f (xy P φ) = 0 ∧ pol P.g (xy P φ) ≠ 0 ∧ pol (derivative P.f) (xy P φ) ≠ 0 := by
  rw [← pol_map P h, ← pol_map P h, ← pol_map P h, P.hasMap.1, map_zero]
  exact ⟨rfl,(P.hasMap.2.map φ).ne_zero,(P.hasMap.isUnit_derivative_f.map φ).ne_zero⟩

private lemma val_eq {φ : B →+* ℂ} (h : OverC φ) {b : B} {p : Polynomial (Poly n)} {j : ℕ}
    (he : b * (aeval P.x P.g)^j = aeval P.x p) :
    φ b = pol p (xy P φ) / pol P.g (xy P φ) ^ j := by
  rw [eq_div_iff (pow_ne_zero j (xy_prop P h).2.1)]
  simpa only [map_mul,map_pow,pol_map P h] using congrArg φ he

private lemma xy_inj {φ ψ : B →+* ℂ} (h : OverC φ) (h' : OverC ψ)
    (he : xy P φ = xy P ψ) : φ = ψ := by
  apply RingHom.ext
  intro b
  obtain ⟨p,j,hb⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x b
  rw [val_eq P h hb,val_eq P h' hb,he]

private lemma xy_sur (w : Coords n × ℂ) (hf : pol P.f w = 0) (hg : pol P.g w ≠ 0) :
    ∃ φ : B →+* ℂ, OverC φ ∧ xy P φ = w := by
  let := (MvPolynomial.eval w.1).toAlgebra
  have hm : P.P.HasMap w.2 := ⟨hf, isUnit_iff_ne_zero.mpr hg⟩
  let φ := (P.P.lift w.2 hm).comp P.equivRing.toAlgHom
  have he (v : Poly n) : φ (algebraMap (Poly n) B v) = MvPolynomial.eval w.1 v :=
    φ.commutes v
  refine ⟨φ.toRingHom, ?_, Prod.ext ?_ ?_⟩
  · intro z
    rw [IsScalarTower.algebraMap_apply ℂ (Poly n) B]
    exact (he _).trans (MvPolynomial.eval_C z)
  · funext i
    exact (he _).trans (MvPolynomial.eval_X i)
  · change φ P.x = w.2
    simp [φ]

variable {T : Type} [TopologicalSpace T]

private theorem etale_chart (η : T → B →+* ℂ) (t : T)
    (hη : ∀ᶠ y in 𝓝 t, ∀ a, ContinuousAt (fun t => η t a) y)
    (he : ∀ᶠ y in 𝓝 t, OverC (η y)) (P : StandardEtalePresentation (Poly n) B) :
    ∃ c : T → Coords n, (∀ᶠ y in 𝓝 t, ContinuousAt c y) ∧ ∃ ψ : Coords n → B →+* ℂ,
      (∀ᶠ v in 𝓝 (c t), ∀ a : B, AnalyticAt ℂ (fun u => ψ u a) v) ∧
      (∀ᶠ u in 𝓝 (c t), OverC (ψ u)) ∧ (∀ᶠ y in 𝓝 t, ψ (c y) = η y) := by
  classical
  let c := fun y => uv n (η y)
  have hc' : ∀ᶠ y in 𝓝 t, ContinuousAt c y :=
    hη.mono fun _ hy => continuousAt_pi.mpr fun i => hy _
  have hc := hc'.self_of_nhds
  let w := xy P (η t)
  obtain ⟨hf,hg,hd⟩ := xy_prop P he.self_of_nhds
  obtain ⟨r,hr,hrz,hrf,hru⟩ :=
    implicit_root (pol_an P.f w) hf (pol_deriv P.f w.1 w.2) hd
  let e : Coords n → Coords n × ℂ := fun u => (u,r u)
  have ha : AnalyticAt ℂ e (c t) := analyticAt_id.prod hr
  have hw : e (c t) = w := Prod.ext rfl hrz
  have hn : pol P.g (e (c t)) ≠ 0 := hw.symm ▸ hg
  have hne := ((pol_an P.g _).comp (f := e) ha).continuousAt.eventually_ne hn
  have hx : ∀ᶠ u in 𝓝 (c t), ∃ φ : B →+* ℂ, OverC φ ∧ xy P φ = e u := by
    filter_upwards [hne,hrf] with u hu hu'
    exact xy_sur P (e u) hu' hu
  have hp : ∃ ψ : Coords n → B →+* ℂ,
      ∀ᶠ u in 𝓝 (c t), OverC (ψ u) ∧ xy P (ψ u) = e u := by
    let S (u : Coords n) := ∃ φ : B →+* ℂ, OverC φ ∧ xy P φ = e u
    refine ⟨fun u => if h : S u then h.choose else η t, ?_⟩
    filter_upwards [hx] with u hu
    rw [dif_pos (show S u from hu)]
    exact hu.choose_spec
  obtain ⟨ψ,hψ⟩ := hp
  refine ⟨c,hc',ψ,?_,?_,?_⟩
  · filter_upwards [ha.eventually_analyticAt, hne, eventually_eventually_nhds.mpr hψ]
      with v hv hv' hu' a
    obtain ⟨p,j,hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
    have hh := ((pol_an p _).comp (f := e) hv).div
      (((pol_an P.g _).comp (f := e) hv).pow j) (pow_ne_zero j hv')
    apply hh.congr
    filter_upwards [hu'] with u hu
    rw [val_eq P hu.1 hp,hu.2]; rfl
  · exact hψ.mono fun _ h => h.1
  · have hxy : ContinuousAt (fun y => xy P (η y)) t := hc.prodMk (hη.self_of_nhds P.x)
    filter_upwards [he, hc.eventually hψ, hxy.eventually hru] with y hy hy' hru'
    apply xy_inj P hy'.1 hy
    rw [hy'.2]
    exact Prod.ext rfl (hru' (xy_prop P hy).1)


/-- 对光滑仿射代数，连续变化的复点在局部经过一个解析参数化。 -/
private theorem smooth_chart [Algebra.Smooth ℂ B] (η : T → B →+* ℂ) (t : T)
    (hη : ∀ᶠ y in 𝓝 t, ∀ a, ContinuousAt (fun t => η t a) y)
    (he : ∀ᶠ y in 𝓝 t, OverC (η y)) :
    ∃ (n : ℕ) (c : T → Coords n), (∀ᶠ y in 𝓝 t, ContinuousAt c y) ∧ ∃ ψ : Coords n → B →+* ℂ,
      (∀ᶠ v in 𝓝 (c t), ∀ a : B, AnalyticAt ℂ (fun u => ψ u a) v) ∧
      (∀ᶠ u in 𝓝 (c t), OverC (ψ u)) ∧ (∀ᶠ y in 𝓝 t, ψ (c y) = η y) := by
  classical
  let p := RingHom.ker (η t)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  have hsp : Algebra.IsSmoothAt ℂ p := by
    unfold Algebra.IsSmoothAt Localization.AtPrime
    infer_instance
  obtain ⟨d,hd,m,a,hs,hs'⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ℂ) (p := p)
  let A := Localization.Away d
  have hd' : η t d ≠ 0 := hd
  have hn : ∀ᶠ y in 𝓝 t, IsUnit (η y d) :=
    ((hη.self_of_nhds d).eventually_ne hd').mono fun _ h => isUnit_iff_ne_zero.mpr h
  let ρ : T → A →+* ℂ := fun y => if h : IsUnit (η y d)
    then IsLocalization.Away.lift d (g := η y) h
    else IsLocalization.Away.lift d (g := η t) hn.self_of_nhds
  have hρ : ∀ᶠ y in 𝓝 t, ∀ b, ρ y (algebraMap B A b) = η y b := by
    filter_upwards [hn] with y hy b
    unfold ρ
    rw [dif_pos hy]
    exact IsLocalization.Away.lift_eq d hy b
  have hc : ∀ᶠ y in 𝓝 t, ∀ s : A, ContinuousAt (fun y => ρ y s) y := by
    filter_upwards [hη,hn,eventually_eventually_nhds.mpr hρ,eventually_eventually_nhds.mpr hn]
      with x hx hn' hρ' hn'' s
    obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj d s
    apply ((hx b).div ((hx d).pow k) (pow_ne_zero k hn'.ne_zero)).congr
    filter_upwards [hρ',hn''] with y hy hyn
    change η y b / η y d ^ k = ρ y s
    rw [eq_comm,eq_div_iff (pow_ne_zero k hyn.ne_zero)]
    simpa only [map_mul,map_pow,hy] using congrArg (ρ y) hb
  have ho : ∀ᶠ y in 𝓝 t, OverC (ρ y) := by
    filter_upwards [hρ,he] with y hy hy' z
    rw [IsScalarTower.algebraMap_apply ℂ B A,hy,hy' z]
  let P : StandardEtalePresentation (Poly m) A := Nonempty.some inferInstance
  obtain ⟨c,hc',ψ,hψ,ho',he'⟩ := etale_chart ρ t hc ho P
  refine ⟨m,c,hc',fun u => (ψ u).comp (algebraMap B A),hψ.mono (fun _ hu b => hu _),?_,?_⟩
  · filter_upwards [ho'] with u hu z
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    exact hu z
  · filter_upwards [hρ,he'] with y hy hy'
    rw [hy']
    exact RingHom.ext hy

open CategoryTheory AlgebraicGeometry OMA.S_mo_495950

private abbrev basePt : Base := (⊥ : PrimeSpectrum ℂ)
private abbrev cIso := Scheme.ΓSpecIso (CommRingCat.of ℂ)

def ptEval {Y : Scheme.{0}} (u : Base ⟶ Y) : Γ(Y,⊤) →+* ℂ :=
  (u.appTop ≫ cIso.hom).hom

theorem ptEval_comp {Y Z : Scheme.{0}} (u : Base ⟶ Y) (v : Y ⟶ Z) (a : Γ(Z,⊤)) :
    ptEval (u ≫ v) a = ptEval u (v.appTop a) := by
  unfold ptEval
  rw [Scheme.Hom.comp_appTop]
  rfl

variable {X S : Space}
def basicPts (U : X.left.Opens) (a : Γ(U.toScheme,⊤)) (D : Set ℂ) : Set (Pt X) :=
  {x | ∃ y : Base ⟶ U.toScheme, y ≫ U.ι = x.mor ∧ ptEval y a ∈ D}

lemma open_basicPts (U : X.left.Opens) (hU : IsAffineOpen U)
    (a : Γ(U.toScheme,⊤)) {D : Set ℂ} (hD : IsOpen D) : IsOpen (basicPts (X := X) U a D) := by
  exact TopologicalSpace.GenerateOpen.basic _ ⟨U,hU,a,D,hD,rfl⟩

def inOpen (X : Space) (U : X.left.Opens) : Set (Pt X) :=
  {x | ∃ y : Base ⟶ U.toScheme, y ≫ U.ι = x.mor}

lemma inside {U : X.left.Opens} {x : Pt X} :
    x ∈ inOpen X U ↔ x.mor basePt ∈ U := by
  constructor
  · rintro ⟨y,hy⟩
    rw [← hy]
    exact (y basePt).property
  · intro hx
    have h : range x.mor ⊆ range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t,rfl⟩
      rwa [Subsingleton.elim t basePt]
    exact ⟨_,IsOpenImmersion.lift_fac U.ι x.mor h⟩

lemma open_inOpen (X : Space) (U : X.left.Opens) (hU : IsAffineOpen U) :
    IsOpen (inOpen X U) := by
  have h : inOpen X U = basicPts (X := X) U 0 univ := by
    ext x
    simp [inOpen,basicPts]
  rw [h]
  exact open_basicPts _ hU _ isOpen_univ

lemma onPoints_continuous (f : X ⟶ S) : Continuous (onPoints f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U,hU,a,D,hD,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y,hy,ha⟩
  change y ≫ U.ι = x.mor ≫ f.left at hy
  have hx : x.mor basePt ∈ f.left ⁻¹ᵁ U := by
    change (x.mor ≫ f.left) basePt ∈ U
    rw [← hy]
    exact (y basePt).property
  obtain ⟨V,hV,hxV,hle⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨z,hz⟩ := (inside (x := x) (U := V)).mpr hxV
  have hm : range (V.ι ≫ f.left) ⊆ range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p,rfl⟩
    exact hle p.property
  let k := IsOpenImmersion.lift U.ι (V.ι ≫ f.left) hm
  have hk : k ≫ U.ι = V.ι ≫ f.left := IsOpenImmersion.lift_fac _ _ _
  have he : z ≫ k = y := by
    rw [← cancel_mono U.ι,Category.assoc,hk,hy,← Category.assoc,hz]
  refine mem_of_superset ((open_basicPts (X := X) _ hV (k.appTop a) hD).mem_nhds
    (x := x) ⟨z,hz,?_⟩) ?_
  · rw [← ptEval_comp,he]
    exact ha
  · rintro w ⟨v,hv,hva⟩
    exact ⟨v ≫ k, by rw [Category.assoc,hk,← Category.assoc,hv]; rfl,
      show ptEval (v ≫ k) a ∈ D from (ptEval_comp v k a).symm ▸ hva⟩

private def liftTo (U : X.left.Opens) (x : inOpen X U) : Base ⟶ U.toScheme :=
  x.property.choose

private lemma liftTo_comp (U : X.left.Opens) (x : inOpen X U) :
    liftTo U x ≫ U.ι = x.val.mor := x.property.choose_spec

private lemma liftTo_continuous (U : X.left.Opens) (hU : IsAffineOpen U)
    (a : Γ(U.toScheme,⊤)) :
    Continuous (fun x : inOpen X U => ptEval (liftTo U x) a) := by
  apply continuous_def.mpr
  intro D hD
  have he : (fun x : inOpen X U => ptEval (liftTo U x) a) ⁻¹' D =
      Subtype.val ⁻¹' basicPts (X := X) U a D := by
    ext x
    constructor
    · exact fun h => ⟨_,liftTo_comp U x,h⟩
    · rintro ⟨y,hy,h⟩
      have hh : y = liftTo U x := (cancel_mono U.ι).mp (hy.trans (liftTo_comp U x).symm)
      rw [hh] at h; exact h
  rw [he]
  exact (open_basicPts _ hU a hD).preimage continuous_subtype_val

def scalarPt {Y : Scheme.{0}} (q : Y ⟶ Base) : ℂ →+* Γ(Y,⊤) :=
  (cIso.inv ≫ q.appTop).hom

private theorem smooth_affine_pt {Z : Space} (hZ : Smooth Z.hom)
    (U : Z.left.Opens) (hU : IsAffineOpen U) (x : inOpen Z U) :
    ∃ (n : ℕ) (c : inOpen Z U → Coords n), (∀ᶠ y in 𝓝 x, ContinuousAt c y) ∧
      ∃ ψ : Coords n → Γ(U.toScheme,⊤) →+* ℂ,
      (∀ᶠ v in 𝓝 (c x), ∀ a, AnalyticAt ℂ (fun u => ψ u a) v) ∧
      (∀ᶠ u in 𝓝 (c x), ∀ z, ψ u (scalarPt (U.ι ≫ Z.hom) z) = z) ∧
      (∀ᶠ y in 𝓝 x, ψ (c y) = ptEval (liftTo U y)) := by
  let q := U.ι ≫ Z.hom
  have : IsAffine U.toScheme := hU
  have hq : Smooth q := by unfold q; infer_instance
  have h1 : RingHom.Smooth cIso.inv.hom :=
    RingHom.Smooth.of_bijective ((ConcreteCategory.isIso_iff_bijective cIso.inv).mp inferInstance)
  have h2 : RingHom.Smooth q.appTop.hom := HasRingHomProperty.appTop @Smooth q hq
  let := (scalarPt q).toAlgebra
  have : Algebra.Smooth ℂ Γ(U.toScheme,⊤) := (h1.comp h2).toAlgebra
  apply smooth_chart (fun y => ptEval (liftTo U y)) x
    (Eventually.of_forall fun y a => (liftTo_continuous U hU a).continuousAt)
  apply Eventually.of_forall
  intro y z
  have he : liftTo U y ≫ q = 𝟙 _ := by
    rw [show q = U.ι ≫ Z.hom from rfl,← Category.assoc,liftTo_comp,y.val.overBase]
  change (cIso.inv ≫ q.appTop ≫ (liftTo U y).appTop ≫ cIso.hom) z = z
  rw [← Category.assoc q.appTop, ← Scheme.Hom.comp_appTop, he, Scheme.Hom.id_appTop,
    Category.id_comp, Iso.inv_hom_id]
  rfl


lemma ptEval_ne {Y : Scheme.{0}} (u : Base ⟶ Y) (a : Γ(Y,⊤)) :
    u basePt ∈ Y.basicOpen a ↔ ptEval u a ≠ 0 := by
  change basePt ∈ u ⁻¹ᵁ Y.basicOpen a ↔ _
  rw [u.preimage_basicOpen_top,basicOpen_eq_of_affine']
  rfl

private lemma basic_factor {Y : Scheme.{0}} (a : Γ(Y,⊤)) (u : Base ⟶ Y)
    (h : ptEval u a ≠ 0) : ∃ v : Base ⟶ (Y.basicOpen a).toScheme,
      v ≫ (Y.basicOpen a).ι = u := by
  have hs : range u ⊆ range (Y.basicOpen a).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t basePt]
    exact (ptEval_ne u a).mpr h
  exact ⟨_,IsOpenImmersion.lift_fac _ _ hs⟩

private theorem local_form {Y : Scheme.{0}} [IsAffine Y] (a : Γ(Y,⊤))
    (b : Γ((Y.basicOpen a).toScheme,⊤)) :
    ∃ (k : ℕ) (d : Γ(Y,⊤)), ∀ (u : Base ⟶ Y)
      (v : Base ⟶ (Y.basicOpen a).toScheme), v ≫ (Y.basicOpen a).ι = u →
      ptEval u a ≠ 0 → ptEval v b = ptEval u d / ptEval u a ^ k := by
  obtain ⟨k,d,hd⟩ := IsLocalization.Away.surj a b
  refine ⟨k,d,?_⟩
  rintro _ v rfl h
  rw [eq_div_iff (pow_ne_zero k h),ptEval_comp,ptEval_comp]
  rw [← map_pow,← map_mul, (show b * (Y.basicOpen a).ι.appTop a ^ k =
    (Y.basicOpen a).ι.appTop d from hd)]

/-- 判定一族复点的连续性，只需在任一包含像点的仿射坐标中验证。 -/
theorem continuousAt_affine_open {Y Z : Scheme.{0}} [IsAffine Y] (o : X.left ⟶ Z)
    [IsOpenImmersion o] (g : Y ⟶ Z)
    (p : T → Pt X) (v : T → (Base ⟶ Y)) (x : T)
    (hp : ∀ᶠ t in 𝓝 x, v t ≫ g = (p t).mor ≫ o)
    (hv : ∀ a, ContinuousAt (fun t => ptEval (v t) a) x) : ContinuousAt p x := by
  apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨U,hU,b,D,hD,rfl⟩ ⟨y,hy,hy'⟩
  let m := U.ι ≫ o
  have hx : v x basePt ∈ g ⁻¹ᵁ m.opensRange := by
    change (v x ≫ g) basePt ∈ Set.range m
    rw [hp.self_of_nhds,← hy]
    exact ⟨y basePt,rfl⟩
  obtain ⟨a,hle,ha⟩ := (isAffineOpen_top Y).exists_basicOpen_le
    (V := g ⁻¹ᵁ m.opensRange) ⟨v x basePt,hx⟩ trivial
  let i := (Y.basicOpen a).ι
  have hi : range (i ≫ g) ⊆ range m := by
    rintro _ ⟨q,rfl⟩
    exact hle q.property
  let k := IsOpenImmersion.lift m (i ≫ g) hi
  have hk : k ≫ m = i ≫ g := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨n,d,he⟩ := local_form a (k.appTop b)
  have hn := (ptEval_ne (v x) a).mp ha
  obtain ⟨w,hw⟩ := basic_factor a (v x) hn
  have hw' : w ≫ k = y := by
    rw [← cancel_mono m,Category.assoc,hk,← Category.assoc,hw,hp.self_of_nhds,← hy,Category.assoc]
  have hm : ptEval (v x) d / ptEval (v x) a ^ n ∈ D := by
    rw [← he _ w hw hn, ← ptEval_comp,hw']
    exact hy'
  have hc := (hv d).div ((hv a).pow n) (pow_ne_zero n hn)
  filter_upwards [hp, (hv a).eventually_ne hn,hc.preimage_mem_nhds (hD.mem_nhds hm)]
    with t ht htn htd
  obtain ⟨w',hw''⟩ := basic_factor a (v t) htn
  refine ⟨w' ≫ k,?_,?_⟩
  · rw [← cancel_mono o,Category.assoc]; change w' ≫ k ≫ m = _
    rw [hk,← Category.assoc,hw'',ht]
  · change ptEval (w' ≫ k) b ∈ D
    rw [ptEval_comp, he _ _ hw'' htn]
    exact htd

theorem continuousAt_affine {Y : Scheme.{0}} [IsAffine Y] (g : Y ⟶ X.left)
    (p : T → Pt X) (v : T → (Base ⟶ Y)) (x : T)
    (hp : ∀ᶠ t in 𝓝 x, v t ≫ g = (p t).mor)
    (hv : ∀ a, ContinuousAt (fun t => ptEval (v t) a) x) : ContinuousAt p x := by
  apply continuousAt_affine_open (𝟙 X.left) g p v x _ hv
  simpa only [Category.comp_id] using hp

def realizes (Y : Scheme.{0}) [IsAffine Y] (φ : Γ(Y,⊤) →+* ℂ) : Base ⟶ Y :=
  Spec.map (CommRingCat.ofHom φ) ≫ Y.isoSpec.inv

lemma realizes_eval {Y : Scheme.{0}} [IsAffine Y] (φ : Γ(Y,⊤) →+* ℂ) :
    ptEval (realizes Y φ) = φ := by
  let r : Γ(Y,⊤) ⟶ CommRingCat.of ℂ := CommRingCat.ofHom φ
  have he : (realizes Y φ).appTop ≫ cIso.hom = r := by
    change (Spec.map r ≫ Y.isoSpec.inv).appTop ≫ (Scheme.ΓSpecIso _).hom = r
    rw [Scheme.Hom.comp_appTop,Category.assoc, Scheme.ΓSpecIso_naturality,← Category.assoc,
      ← Scheme.toSpecΓ_appTop]
    change (Y.isoSpec.inv.appTop ≫ Y.isoSpec.hom.appTop) ≫ r = r
    rw [← Scheme.Hom.comp_appTop,Iso.hom_inv_id,Scheme.Hom.id_appTop,Category.id_comp]
  exact congrArg CommRingCat.Hom.hom he

lemma ptEval_inj {Y : Scheme.{0}} [IsAffine Y] : Function.Injective (ptEval (Y := Y)) := by
  intro u v he
  apply ext_of_isAffine
  rw [← cancel_mono cIso.hom]
  exact CommRingCat.hom_ext he

private lemma overPt {Y : Scheme.{0}} (q : Y ⟶ Base) (v : Base ⟶ Y)
    (h : ∀ z, ptEval v (scalarPt q z) = z) : v ≫ q = 𝟙 _ := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop,← cancel_epi cIso.inv,
    ← cancel_mono cIso.hom,Category.comp_id,Iso.inv_hom_id]
  exact CommRingCat.hom_ext (RingHom.ext h)


def Parametrized {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : T → V) (x : T) : Prop :=
  ∃ (n : ℕ) (c : T → Fin n → ℂ) (p : (Fin n → ℂ) → T),
    (∀ᶠ y in 𝓝 x, ContinuousAt c y ∧ p (c y) = y) ∧
    (∀ᶠ u in 𝓝 (c x), ContinuousAt p u) ∧ AnalyticAt ℂ (F ∘ p) (c x)

def RegularTriple (Z : Space) (F : Pt Z → ℂ × ℂ × ℂ) (x : Pt Z) : Prop :=
  ∃ (U : Z.left.Opens), IsAffineOpen U ∧ x ∈ inOpen Z U ∧
    ∃ a b d : Γ(U.toScheme,⊤), ∀ᶠ y in 𝓝 x, ∀ v : Base ⟶ U.toScheme, v ≫ U.ι = y.mor →
      F y = (ptEval v a,ptEval v b,ptEval v d)

private lemma pt_ext {Z : Space} {x y : Pt Z} (h : x.mor = y.mor) : x = y := by
  cases x; cases y; congr

set_option maxHeartbeats 600000 in
theorem regularTriple_parametrized {Z : Space} (hZ : Smooth Z.hom)
    {F : Pt Z → ℂ × ℂ × ℂ} {x : Pt Z} (h : RegularTriple Z F x) :
    Parametrized F x := by
  classical
  obtain ⟨U,hU,hx,a,b,d,hF⟩ := h
  have : IsAffine U.toScheme := hU
  let y : inOpen Z U := ⟨x,hx⟩
  obtain ⟨n,c,hc,ψ,ha,ho,he⟩ := smooth_affine_pt hZ U hU y
  let v (u : Coords n) := realizes U.toScheme (ψ u)
  have hp : ∀ᶠ u in 𝓝 (c y), v u ≫ U.ι ≫ Z.hom = 𝟙 _ := by
    filter_upwards [ho] with u hu
    apply overPt
    unfold v
    rw [realizes_eval]
    exact hu
  let p : Coords n → Pt Z := fun u =>
    if h' : v u ≫ U.ι ≫ Z.hom = 𝟙 _ then ⟨v u ≫ U.ι, by rw [Category.assoc,h']⟩ else x
  have hp' : ∀ᶠ u in 𝓝 (c y), v u ≫ U.ι = (p u).mor := by
    filter_upwards [hp] with u hu
    simp only [p,dif_pos hu]
  have hcp : ∀ᶠ u in 𝓝 (c y), ContinuousAt p u := by
    filter_upwards [ha,eventually_eventually_nhds.mpr hp'] with u hu hu'
    apply continuousAt_affine U.ι p v u hu'
    intro s
    simp only [v,realizes_eval]
    exact (hu s).continuousAt
  have inv : ∀ᶠ t in 𝓝 y, p (c t) = t.val := by
    filter_upwards [he,hc.self_of_nhds.eventually hp'] with t ht ht'
    apply pt_ext
    rw [← ht']
    have eq : v (c t) = liftTo U t := by
      apply ptEval_inj
      rw [show v (c t) = realizes _ _ from rfl,realizes_eval,ht]
    rw [eq,liftTo_comp]
  let k (z : Pt Z) := if h : z ∈ inOpen Z U then c ⟨z,h⟩ else c y
  have hk (z : inOpen Z U) : k z.val = c z := dif_pos z.property
  refine ⟨n,k,p,?_,?_,?_⟩
  · have hv : ∀ᶠ t in 𝓝 y, ContinuousAt k t.val ∧ p (k t.val) = t.val := by
      filter_upwards [hc,inv] with t ht ht'
      rw [hk]
      refine ⟨ContinuousWithinAt.continuousAt ?_ ((open_inOpen Z U hU).mem_nhds t.property), ht'⟩
      apply (continuousWithinAt_iff_continuousAt_domRestrict k t.property).mpr
      exact ht.congr (Eventually.of_forall fun z => (hk z).symm)
    have hm := (open_inOpen Z U hU).isOpenEmbedding_subtypeVal.map_nhds_eq y
    rw [show x = y.val from rfl, ← hm]
    exact hv
  · rw [show x = y.val from rfl,hk]
    exact hcp
  · rw [show x = y.val from rfl,hk]
    apply ((ha.self_of_nhds a).prod ((ha.self_of_nhds b).prod (ha.self_of_nhds d))).congr
    have hF' : ∀ᶠ u in 𝓝 (c y), ∀ w : Base ⟶ U.toScheme, w ≫ U.ι = (p u).mor →
        F (p u) = (ptEval w a,ptEval w b,ptEval w d) := by
      have hh : Tendsto p (𝓝 (c y)) (𝓝 x) := by        simpa only [inv.self_of_nhds] using (show Tendsto p (𝓝 (c y)) (𝓝 (p (c y))) from hcp.self_of_nhds)
      exact hh.eventually hF
    filter_upwards [hF',hp'] with u hu hu'
    rw [Function.comp_apply,hu (v u) hu']
    simp [v,realizes_eval]

end AnalyticChart
end OMA.CycleTest
end

noncomputable section
namespace OMA.CycleTest
open Filter Set Topology Metric
open scoped unitInterval

section LogLift
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

private def detour (a : ℝ) (t : I) : ℂ :=
  t.val + (a * t.val * (1-t.val) : ℝ) * Complex.I

private lemma detour_mem {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (t : I) :
    detour a t ∈ closedBall (0 : ℂ) 2 := by
  have ht := t.property
  rw [mem_closedBall, dist_zero_right]
  refine (norm_add_le _ _).trans ?_
  have hp : 0 ≤ a * t.val * (1-t.val) :=
    mul_nonneg (mul_nonneg ha.1.le ht.1) (sub_nonneg.mpr ht.2)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg hp]
  have h1 := mul_le_one₀ ha.2.le ht.1 ht.2
  linarith [ht.2,mul_le_one₀ h1 (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1)]

private lemma avoid_zero {F : ℂ → V} (h : AnalyticOnNhd ℂ F (ball 0 3))
    (h₀ : F 0 ≠ 0) (h₁ : F 1 ≠ 0) :
    ∃ p : I → ℂ, Continuous p ∧ p 0 = 0 ∧ p 1 = 1 ∧
      ∀ t, p t ∈ ball (0 : ℂ) 3 ∧ F (p t) ≠ 0 := by
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) (show (2:ℝ) < 3 by norm_num)
  have hco := (h.mono hsub).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_closedBall
  have hd := hco.resolve_left (fun hz => h₀ (hz (mem_closedBall_self (by norm_num))))
  have hf := (isCompact_closedBall (0 : ℂ) 2).finite_sdiff_of_mem_codiscreteWithin hd
  obtain ⟨a, ha, hx⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finite
    (hf.image fun z => z.im / (z.re * (1 - z.re)))
  refine ⟨detour a, by unfold detour; fun_prop, by simp [detour], by simp [detour],
    fun t => ⟨hsub (detour_mem ha t), ?_⟩⟩
  by_cases h0 : t.val = 0
  · simpa [detour,h0] using h₀
  by_cases h1 : t.val = 1
  · simpa [detour,h1] using h₁
  intro he
  apply hx
  refine ⟨detour a t, ⟨detour_mem ha t, fun hne => hne he⟩, ?_⟩
  simp only [detour, Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.mul_I_im, Complex.mul_I_re, neg_zero, zero_add, add_zero]
  have h2 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp

private abbrev Disk := ball (0 : ℂ) 3

private theorem disk_log {F : ℂ → V} {b : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Disk)
    (hf : F 0 ≠ 0) (hb : ∀ t ∈ Disk, F t ≠ 0 → ContinuousAt b t ∧ b t ≠ 0)
    (hd : ∀ t ∈ Disk, F t = 0 → ∀ g : ℂ → V, ContinuousAt g t → g t ≠ 0 →
      (∀ᶠ u in 𝓝[≠] t, ∃ c : ℂ, c ≠ 0 ∧ F u = c • g u) →
      ∃ w : ℂ, w ≠ 0 ∧ Tendsto b (𝓝[≠] t) (𝓝 w)) :
    ∃ L : ℂ → ℂ, ContinuousOn L Disk ∧ L 0 = Complex.log (b 0) ∧
      ∀ t ∈ Disk, F t ≠ 0 → Complex.exp (L t) = b t := by
  classical
  have h0 : (0 : ℂ) ∈ Disk := mem_ball_self (by norm_num)
  have hpre : IsPreconnected Disk := isPreconnected_ball
  have hnot (t : ℂ) (ht : t ∈ Disk) : ¬∀ᶠ u in 𝓝 t, F u = 0 :=
    fun he => hf (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre ht he h0)
  have hn (t : ℂ) (ht : t ∈ Disk) : ∀ᶠ u in 𝓝[≠] t, F u ≠ 0 :=
    (hF t ht).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hnot t ht)
  let B (t : ℂ) := limUnder (𝓝[≠] t) b
  have eq (t : ℂ) (ht : t ∈ Disk) (h : F t ≠ 0) : B t = b t :=
    (continuousAt_iff_punctured_nhds.mp (hb t ht h).1).limUnder_eq
  have cont (t : ℂ) (ht : t ∈ Disk) : B t ≠ 0 ∧ ContinuousAt B t := by
    obtain ⟨w, hw, hl⟩ : ∃ w : ℂ, w ≠ 0 ∧ Tendsto b (𝓝[≠] t) (𝓝 w) := by
      by_cases h : F t = 0
      · obtain ⟨n, g, hg, hgt, he⟩ :=
          (hF t ht).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (hnot t ht)
        refine hd t ht h g hg.continuousAt hgt ?_
        filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu'
        exact ⟨_, pow_ne_zero n (sub_ne_zero.mpr hu'), hu⟩
      · exact ⟨_, (hb t ht h).2, continuousAt_iff_punctured_nhds.mp (hb t ht h).1⟩
    rw [continuousAt_iff_punctured_nhds, show B t = w from hl.limUnder_eq]
    refine ⟨hw, hl.congr' ?_⟩
    filter_upwards [hn t ht, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with u hu hu'
    exact (eq u hu' hu).symm
  let : ContractibleSpace Disk := contractibleSpace_ball (by norm_num)
  let : LocallyPathConnectedSpace Disk := (convex_ball (0 : ℂ) 3).locallyPathConnectedSpace
  let f : C(Disk,ℂ) := ⟨Disk.domRestrict B,
    (show ContinuousOn B Disk from fun t ht => (cont t ht).2.continuousWithinAt).domRestrict⟩
  have he : Complex.exp (Complex.log (b 0)) = f ⟨0,h0⟩ :=
    (Complex.exp_log (hb _ h0 hf).2).trans (eq _ h0 hf).symm
  obtain ⟨l,⟨hl,hl'⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f he (fun t => (cont t.val t.property).1)
  let L (t : ℂ) := if h : t ∈ Disk then l ⟨t,h⟩ else 0
  refine ⟨L, continuousOn_iff_continuous_domRestrict.mpr ?_, by simpa only [L, dif_pos h0] using hl, ?_⟩
  · have e : Disk.domRestrict L = l := funext fun t => dif_pos t.property
    rw [e]; exact l.continuous
  · intro t ht h
    unfold L
    rw [dif_pos ht]
    exact (congrFun hl' ⟨t,ht⟩).trans (eq t ht h)

private theorem log_along {T : Type} [TopologicalSpace T] (x : T)
    (b L : T → I → ℂ) (hb : ∀ t : I, ContinuousAt (fun p : T × I => b p.1 p.2) (x,t))
    (hL : ∀ y : T, Continuous (L y)) (h₀ : ∀ y, L y 0 = L x 0)
    (he : ∀ t : I, ∀ᶠ p : T × I in 𝓝 (x,t), Complex.exp (L p.1 p.2) = b p.1 p.2) :
    ContinuousAt (fun y => L y 1) x := by

  let q := fun (y : T) (t : I) => Complex.exp (L y t) / Complex.exp (L x t)
  have eq (t : I) : q x t = 1 := div_self (Complex.exp_ne_zero _)
  have hq (t : I) : ContinuousAt (fun p : T × I => q p.1 p.2) (x,t) := by
    have H : ContinuousAt (fun p : T × I => Complex.exp (L p.1 p.2)) (x,t) :=
      (hb t).congr ((he t).mono fun _ h => h.symm)
    exact H.div (by fun_prop) (Complex.exp_ne_zero _)
  have hall : ∀ᶠ y in 𝓝 x, ∀ t ∈ (univ : Set I), q y t ∈ Complex.slitPlane := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    exact (hq t).eventually (Complex.isOpen_slitPlane.mem_nhds
      (by change q x t ∈ _; rw [eq]; exact Complex.one_mem_slitPlane))
  have hq1 : ContinuousAt (fun y => q y 1) x :=
    (hq 1).comp (f := fun y => (y,(1 : I))) (continuousAt_id.prodMk continuousAt_const)
  have hc : ContinuousAt (fun y => Complex.log (q y 1) + L x 1) x :=
    (hq1.clog (by rw [eq]; exact Complex.one_mem_slitPlane)).add continuousAt_const
  apply hc.congr
  filter_upwards [hall] with y hy
  let l := fun t => Complex.log (q y t) + L x t
  have hl : Continuous l := by
    apply Continuous.add _ (hL x)
    apply Continuous.clog _ (fun t => hy t trivial)
    exact ((hL y).cexp).div ((hL x).cexp) (fun _ => Complex.exp_ne_zero _)
  have heq : l = L y := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq hl (hL y) ?comp 0 ?zero
    case zero => simp only [l, q, h₀ y, div_self (Complex.exp_ne_zero _), Complex.log_one, zero_add]
    case comp =>
      funext t
      apply Subtype.ext
      change Complex.exp (l t) = Complex.exp (L y t)
      dsimp only [l]
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero
        (hy t trivial)), div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  exact congrFun heq 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- 在解析映射的非零集上取对数。只需在沿复直线越过零点时，方向上的函数有非零极限。 -/
theorem local_log {F : E → V} {b : E → ℂ} {W : Set E} (hW : IsOpen W)
    (hF : AnalyticOnNhd ℂ F W) (hb : ∀ t ∈ W, F t ≠ 0 → ContinuousAt b t ∧ b t ≠ 0)
    (hd : ∀ x : ℂ → E, ∀ t : ℂ, x t ∈ W → F (x t) = 0 → ContinuousAt x t →
      ∀ g : ℂ → V, ContinuousAt g t → g t ≠ 0 →
      (∀ᶠ u in 𝓝[≠] t, ∃ c : ℂ, c ≠ 0 ∧ F (x u) = c • g u) →
      ∃ w : ℂ, w ≠ 0 ∧ Tendsto (b ∘ x) (𝓝[≠] t) (𝓝 w))
    (x : E) (hx : x ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ W ∧ ∃ l : E → ℂ, ∀ y ∈ ball x r, F y ≠ 0 →
      ContinuousAt l y ∧ Complex.exp (l y) = b y := by
  classical
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hW _ hx
  let r := ε / 8
  have hr : 0 < r := by unfold r; positivity
  have hs : ball x r ⊆ W := (ball_subset_ball (by unfold r; linarith : r ≤ ε)).trans hsub
  refine ⟨r,hr,hs,?_⟩
  by_cases hp : ∃ p ∈ ball x r, F p ≠ 0
  case neg => exact ⟨fun _ => 0, fun p h h' => (hp ⟨p,h,h'⟩).elim⟩
  obtain ⟨p,hp,hfp⟩ := hp
  let B := ball x r
  let u (y : B) (t : ℂ) := p + t • (y.val - p)
  have hu (y : B) : MapsTo (u y) Disk W := by
    intro t ht
    apply hsub
    have hy := mem_ball.mp y.property
    have ht' : ‖t‖ < 3 := by simpa [Disk] using ht
    have hs' : ‖y.val - p‖ < r + r := by
      rw [← dist_eq_norm]
      exact (dist_triangle _ x _).trans_lt (add_lt_add hy (mem_ball'.mp hp))
    rw [mem_ball, dist_eq_norm, show u y t - x = (p-x) + t • (y.val - p) by unfold u; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, ← dist_eq_norm]
    have hm := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ht'.le hs' (norm_nonneg _) (by norm_num)
    have he := mem_ball.mp hp
    unfold r at he hm
    linarith
  have ha (y : B) : AnalyticOnNhd ℂ (F ∘ u y) Disk :=
    hF.comp (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (hu y)
  have h0 (y : B) : u y 0 = p := by simp [u]
  have h1 (y : B) : u y 1 = y.val := by simp [u]
  have he (y : B) : (F ∘ u y) 0 ≠ 0 := by rwa [Function.comp_apply,h0]
  have hc (y : B) : Continuous (u y) := by unfold u; fun_prop
  choose L hL hL0 hLe using fun y : B => disk_log (b := b ∘ u y) (ha y) (he y)
    (fun t ht ht' => ⟨(hb _ (hu y ht) ht').1.comp (hc y).continuousAt,
      (hb _ (hu y ht) ht').2⟩)
    (fun t ht ht' => hd _ t (hu y ht) ht' (hc y).continuousAt)
  let l (y : E) := if h : y ∈ B then L ⟨y,h⟩ 1 else 0
  have el (y : B) : l y = L y 1 := dif_pos y.property
  refine ⟨l, fun y hy hn => ?_⟩
  let z : B := ⟨y,hy⟩
  have hz : (F ∘ u z) 1 ≠ 0 := by rw [Function.comp_apply,h1]; exact hn
  obtain ⟨p',hp',hp0,hp1,hq⟩ := avoid_zero (ha z) (he z) hz
  have hq1 (t : I) : p' t ∈ Disk := (hq t).1
  let v (q : B × I) := u q.1 (p' q.2)
  have hv : Continuous v := by unfold v u; fun_prop
  have H : ContinuousAt (fun a : B => L a (p' 1)) z := by
    refine log_along z (fun a => b ∘ u a ∘ p') (fun a => L a ∘ p') ?_ ?_ ?_ ?_
    · exact fun t => (hb _ (hu z (hq1 t)) (hq t).2).1.comp (f := v) (x := (z,t)) hv.continuousAt
    · exact fun a => (hL a).comp_continuous hp' hq1
    · intro a
      simp only [Function.comp_apply,hp0,hL0,h0]
    · intro t
      have hn' : ∀ᶠ q : B × I in 𝓝 (z,t), F (v q) ≠ 0 :=
        ((hF _ (hu z (hq1 t))).continuousAt.comp (f := v) (x := (z,t)) hv.continuousAt).eventually_ne (hq t).2
      exact hn'.mono fun q h => hLe q.1 _ (hq1 q.2) h
  rw [hp1] at H
  refine ⟨?_,?_⟩
  · apply ContinuousWithinAt.continuousAt _ (isOpen_ball.mem_nhds hy)
    apply (continuousWithinAt_iff_continuousAt_domRestrict l hy).mpr
    exact H.congr (Eventually.of_forall fun a => (el a).symm)
  · change Complex.exp (l z.val) = _
    rw [el, hLe z 1 (by simp [Disk]) hz, Function.comp_apply, h1]

variable {T : Type} [TopologicalSpace T] {F : T → V} {b : T → ℂ} {x : T}

/-- 在解析坐标的非零集上，沿任意有极限方向的弧，函数有非零极限。 -/
def Directional (F : T → V) (b : T → ℂ) (x : T) :=
  ∀ᶠ y in 𝓝 x, (F y ≠ 0 → ContinuousAt b y ∧ b y ≠ 0) ∧
    (F y = 0 → ∀ (u : ℂ → T) (t : ℂ), u t = y → ContinuousAt u t →
      ∀ g : ℂ → V, ContinuousAt g t → g t ≠ 0 →
      (∀ᶠ z in 𝓝[≠] t, ∃ c : ℂ, c ≠ 0 ∧ F (u z) = c • g z) →
      ∃ w : ℂ, w ≠ 0 ∧ Tendsto (b ∘ u) (𝓝[≠] t) (𝓝 w))

def LogNear (F : T → V) (b l : T → ℂ) (x : T) :=
  ∀ᶠ y in 𝓝 x, F y ≠ 0 → ContinuousAt l y ∧ Complex.exp (l y) = b y

theorem exists_log_near [CompleteSpace V] (h : Parametrized F x) (hd : Directional F b x) :
    ∃ l, LogNear F b l x := by
  obtain ⟨n,c,p,hc,hp,ha⟩ := h
  have ht : Tendsto p (𝓝 (c x)) (𝓝 x) := by
    simpa only [hc.self_of_nhds.2] using
      (show Tendsto p (𝓝 (c x)) (𝓝 (p (c x))) from hp.self_of_nhds)
  obtain ⟨W,hW,hw,hx⟩ := _root_.mem_nhds_iff.mp
    ((ha.eventually_analyticAt.and hp).and (ht.eventually hd))
  obtain ⟨r,hr,_,l,hL⟩ :=
    local_log (F := F ∘ p) (b := b ∘ p) hw (fun y hy => (hW hy).1.1)
      (fun y hy hn => ⟨((hW hy).2.1 hn).1.comp (hW hy).1.2, ((hW hy).2.1 hn).2⟩)
      (fun u t hu h0 hut g hg hg0 he =>
        (hW hu).2.2 h0 (p ∘ u) t rfl ((hW hu).1.2.comp hut) g hg hg0 he)
      (c x) hx
  refine ⟨l ∘ c,?_⟩
  unfold LogNear
  filter_upwards [hc,hc.self_of_nhds.1.preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hy' hn
  have he := hL (c y) hy' (by rwa [Function.comp_apply,hy.2])
  exact ⟨he.1.comp hy.1,he.2.trans (congrArg b hy.2)⟩

private lemma analytic_join {f : E → V} {a u v : E} {r : ℝ}
    (ha : AnalyticOnNhd ℂ f (ball a r)) (hu : u ∈ ball a (r/8)) (hv : v ∈ ball a (r/8))
    (h1 : f u ≠ 0) (h2 : f v ≠ 0) :
    ∃ γ : I → E, Continuous γ ∧ γ 0 = u ∧ γ 1 = v ∧
      ∀ t, γ t ∈ ball a r ∧ f (γ t) ≠ 0 := by
  let m : ℂ → E := fun z => u + z • (v - u)
  have h₀ : m 0 = u := by simp [m]
  have h₁ : m 1 = v := by simp [m]
  have hm : MapsTo m Disk (ball a r) := by
    intro t ht
    have ht' : ‖t‖ < 3 := by simpa [Disk] using ht
    have hs : ‖v - u‖ < r/8 + r/8 := by
      rw [← dist_eq_norm]
      exact (dist_triangle _ a _).trans_lt (add_lt_add (mem_ball.mp hv) (mem_ball'.mp hu))
    rw [mem_ball, dist_eq_norm, show m t - a = (u-a) + t • (v - u) by unfold m; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, ← dist_eq_norm]
    have hm := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ht'.le hs (norm_nonneg _) (by norm_num)
    linarith [mem_ball.mp hu, (show 0 ≤ dist u a from dist_nonneg)]
  have hc : AnalyticOnNhd ℂ (f ∘ m) Disk :=
    ha.comp (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) hm
  obtain ⟨p,hp,hp0,hp1,hp'⟩ := avoid_zero hc (by rwa [Function.comp_apply,h₀])
    (by rwa [Function.comp_apply,h₁])
  exact ⟨m ∘ p, (show Continuous m by unfold m; fun_prop).comp hp,
    by rwa [Function.comp_apply,hp0], by rwa [Function.comp_apply,hp1],
    fun t => ⟨hm (hp' t).1,(hp' t).2⟩⟩

theorem log_near_diff [CompleteSpace V] (h : Parametrized F x) {l l' : T → ℂ}
    (hl : LogNear F b l x) (hl' : LogNear F b l' x) :
    ∃ d : ℂ, Complex.exp d = 1 ∧ ∀ᶠ y in 𝓝 x, F y ≠ 0 → l y - l' y = d := by
  obtain ⟨n,c,p,hc,hp,ha⟩ := h
  have ht : Tendsto p (𝓝 (c x)) (𝓝 x) := by
    simpa only [hc.self_of_nhds.2] using
      (show Tendsto p (𝓝 (c x)) (𝓝 (p (c x))) from hp.self_of_nhds)
  let k := fun u => l (p u) - l' (p u)
  have H : ∀ᶠ u in 𝓝 (c x), AnalyticAt ℂ (F ∘ p) u ∧
      (F (p u) ≠ 0 → ContinuousAt k u ∧ Complex.exp (k u) = 1) := by
    filter_upwards [ha.eventually_analyticAt,hp,ht.eventually hl,ht.eventually hl']
      with u hu hu' h₁ h₂
    refine ⟨hu,fun hn => ⟨((h₁ hn).1.comp hu').sub ((h₂ hn).1.comp hu'),?_⟩⟩
    dsimp only [k]
    rw [Complex.exp_sub,(h₁ hn).2,← (h₂ hn).2,div_self (Complex.exp_ne_zero _)]
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp H
  by_cases he : ∃ u ∈ ball (c x) (r/8), F (p u) ≠ 0
  · obtain ⟨u,hu,hn⟩ := he
    refine ⟨k u, ((hR (ball_subset_ball (by linarith : r/8 ≤ r) hu)).2 hn).2,?_⟩
    filter_upwards [hc,hc.self_of_nhds.1.preimage_mem_nhds
      (ball_mem_nhds _ (show 0 < r/8 by positivity))] with y hy hy' hn'
    obtain ⟨γ,hγ,h0,h1,hg⟩ := analytic_join (f := F ∘ p) (fun _ h => (hR h).1)
      hu (v := c y) hy' hn (by rwa [Function.comp_apply,hy.2])
    have hK (t : I) := (hR (hg t).1).2 (hg t).2
    have hkc : Continuous (k ∘ γ) := continuous_iff_continuousAt.mpr fun t =>
      (hK t).1.comp hγ.continuousAt
    have ee := Complex.isCoveringMap_exp.const_of_comp hkc
      (fun a b => Subtype.ext ((hK a).2.trans (hK b).2.symm)) 1 0
    simpa only [Function.comp_apply,h0,h1,k,hy.2] using ee
  · refine ⟨0,Complex.exp_zero,?_⟩
    filter_upwards [hc,hc.self_of_nhds.1.preimage_mem_nhds
      (ball_mem_nhds _ (show 0 < r/8 by positivity))] with y hy hy' hn'
    exact (he ⟨c y,hy',by rwa [hy.2]⟩).elim

/-- 光滑测试源上，局部对数存在，且任意两个局部对数在穿孔邻域之差为常数。 -/
theorem smooth_test_log {Z : OMA.S_mo_495950.Space} (hZ : AlgebraicGeometry.Smooth Z.hom)
    {F : OMA.S_mo_495950.Pt Z → ℂ × ℂ × ℂ} {x : OMA.S_mo_495950.Pt Z}
    {b : OMA.S_mo_495950.Pt Z → ℂ} (hf : RegularTriple Z F x) (hb : Directional F b x) :
    (∃ l, LogNear F b l x) ∧ ∀ l l', LogNear F b l x → LogNear F b l' x →
      ∃ d : ℂ, Complex.exp d = 1 ∧ ∀ᶠ y in 𝓝 x, F y ≠ 0 → l y - l' y = d := by
  have hp := regularTriple_parametrized hZ hf
  exact ⟨exists_log_near hp hb,fun _ _ => log_near_diff hp⟩
end LogLift
end OMA.CycleTest
end

noncomputable section
namespace OMA.CycleTest
open Set Topology Filter OMA.S_mo_495950
open scoped unitInterval

section Frames
variable {V T : Type} [TopologicalSpace V] [TopologicalSpace T] {r : Bool}

/-- 两种坐标变换，分别要求差或其指数连续。 -/
def Reg (r : Bool) (a : T → ℂ) (x : T) :=
  if r then ContinuousAt (Complex.exp ∘ a) x else ContinuousAt a x

lemma Reg.add {a b : T → ℂ} {x : T} (ha : Reg r a x) (hb : Reg r b x) :
    Reg r (fun y => a y + b y) x := by
  cases r
  · exact ContinuousAt.add ha hb
  · change ContinuousAt (fun y => Complex.exp (a y + b y)) x
    simp only [Complex.exp_add]
    exact ContinuousAt.mul (f := Complex.exp ∘ a) (g := Complex.exp ∘ b) ha hb

lemma Reg.sub {a b : T → ℂ} {x : T} (ha : Reg r a x) (hb : Reg r b x) :
    Reg r (fun y => a y - b y) x := by
  cases r
  · exact ContinuousAt.sub ha hb
  · change ContinuousAt (fun y => Complex.exp (a y - b y)) x
    simp only [Complex.exp_sub]
    exact ContinuousAt.div (f := Complex.exp ∘ a) (g := Complex.exp ∘ b) ha hb (Complex.exp_ne_zero _)

lemma Reg.congr {a b : T → ℂ} {x : T} (ha : Reg r a x) (he : a =ᶠ[𝓝 x] b) :
    Reg r b x := by
  cases r
  · exact ContinuousAt.congr ha he
  · exact ContinuousAt.congr (f := Complex.exp ∘ a) ha (he.fun_comp Complex.exp)

lemma Reg.comp {a : V → ℂ} {p : T → V} {x : T} (ha : Reg r a (p x))
    (hp : ContinuousAt p x) : Reg r (a ∘ p) x := by
  cases r
  · exact ContinuousAt.comp ha hp
  · exact ContinuousAt.comp (g := Complex.exp ∘ a) ha hp

structure Charts (r : Bool) (V : Type) [TopologicalSpace V] where
  U : V → Set V
  e : V → V → ℂ
  mem : ∀ x, x ∈ U x
  op : ∀ x, IsOpen (U x)
  reg : ∀ i j x, x ∈ U i → x ∈ U j → Reg r (fun y => e i y - e j y) x

namespace Charts

def Frame (A : Charts r V) (p : T → V) (s : T → ℂ) :=
  ∀ x i, p x ∈ A.U i → Reg r (fun y => s y - A.e i (p y)) x

variable {A : Charts r V} {p q : T → V} {s t : T → ℂ}
lemma Frame.comp {W : Type} [TopologicalSpace W] (h : A.Frame p s) {u : W → T}
    (hu : Continuous u) : A.Frame (p ∘ u) (s ∘ u) :=
  fun x i hi => (h (u x) i hi).comp (p := u) hu.continuousAt

lemma Frame.diff (hs : A.Frame p s) (ht : A.Frame p t) (x : T) :
    Reg r (fun y => s y - t y) x := by
  apply ((hs x _ (A.mem _)).sub (ht x _ (A.mem _))).congr
  exact Eventually.of_forall fun y => sub_sub_sub_cancel_right _ _ _

lemma Frame.move (hs : A.Frame p s) (hq : Continuous q) (i : V)
    (h : ∀ x, (p x ∈ A.U i ∧ q x ∈ A.U i) ∨ p =ᶠ[𝓝 x] q) :
    A.Frame q (fun x => s x - A.e i (p x) + A.e i (q x)) := by
  intro x j hj
  rcases h x with ⟨hp,hq'⟩|he
  · have H := (A.reg i j (q x) hq' hj).comp (p := q) hq.continuousAt
    exact ((hs x i hp).add H).congr (Eventually.of_forall fun y => (add_sub_assoc _ _ _).symm)
  · apply (hs x j (by rwa [he.self_of_nhds])).congr
    filter_upwards [he] with y hy
    rw [hy,sub_add_cancel]

private lemma bump {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (x : T) {U : Set T} (hu : U ∈ 𝓝 x) :
    ∃ b : C(T,I), (∀ᶠ y in 𝓝 x, b y = 1) ∧ ∀ y ∉ U, ∀ᶠ z in 𝓝 y, b z = 0 := by
  obtain ⟨W,hw,hw',hs⟩ := exists_mem_nhds_isClosed_subset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hu))
  obtain ⟨f,hf,_,ht,hg⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hw'.isCompact isOpen_interior hs
  refine ⟨⟨fun y => ⟨f y,hg y⟩,by fun_prop⟩,?_,?_⟩
  · filter_upwards [hw] with y hy
    exact Subtype.ext (hf hy)
  · intro y hy
    have h : y ∈ (tsupport f)ᶜ := fun hh => hy (interior_subset (ht hh))
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with z hz
    exact Subtype.ext (show f z = 0 from image_eq_zero_of_notMem_tsupport hz)

variable [CompactSpace T] [T2Space T] (A : Charts r V) (H : I × T → V)

private theorem cover_at (hH : Continuous H) (a : I) :
    ∃ J : Set I, IsOpen J ∧ a ∈ J ∧ ∀ x : T,
      ∃ (i : V) (b : C(T,I)), (∀ᶠ y in 𝓝 x, b y = 1) ∧
        ∀ y, (∀ t ∈ J, H (t,y) ∈ A.U i) ∨ ∀ᶠ z in 𝓝 y, b z = 0 := by
  classical
  choose J W hJ hJa hW hWx he using fun x : T => mem_nhds_prod_iff'.mp
    ((A.op (H (a,x))).preimage hH |>.mem_nhds (x := (a,x)) (A.mem _))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => mem_iUnion.mpr ⟨x,hWx x⟩)
  refine ⟨⋂ x ∈ s, J x, isOpen_biInter_finset (fun x _ => hJ x),
    mem_iInter₂.mpr (fun x _ => hJa x),?_⟩
  intro x
  obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨b,hb,hb'⟩ := bump x ((hW u).mem_nhds hxu)
  refine ⟨H (a,u),b,hb,fun y => ?_⟩
  by_cases hy : y ∈ W u
  · exact Or.inl fun t ht => he u (show (t,y) ∈ J u ×ˢ W u from ⟨mem_iInter₂.mp ht u hu,hy⟩)
  · exact Or.inr (hb' y hy)

omit [T2Space T] in
private theorem extend_segment (hH : Continuous H) {a b : I} (hab : a ≤ b)
    (cover : ∀ x : T, ∃ (i : V) (f : C(T,I)), (∀ᶠ y in 𝓝 x, f y = 1) ∧
        ∀ y, (∀ t ∈ Icc a b, H (t,y) ∈ A.U i) ∨ ∀ᶠ z in 𝓝 y, f z = 0)
    (ha : ∃ s, A.Frame (fun x => H (a,x)) s) : ∃ s, A.Frame (fun x => H (b,x)) s := by
  classical
  choose i f hf he using cover
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior {y | f x y = 1})
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hf x)⟩)
  have h (d : Finset T) : ∃ t : C(T,I), (∀ y, t y ∈ Icc a b) ∧
      (∀ x ∈ d, ∀ y, f x y = 1 → t y = b) ∧ ∃ g, A.Frame (fun y => H (t y,y)) g := by
    induction d using Finset.induction_on with
    | empty => exact ⟨.const _ a, fun _ => ⟨le_rfl,hab⟩, by simp, ha⟩
    | @insert x d _ ih =>
      obtain ⟨t,ht,hb,g,hg⟩ := ih
      let u : C(T,I) := ⟨fun y => min b (max (t y) (f x y)),by fun_prop⟩
      have htu (y) : t y ≤ u y := le_min (ht y).2 (le_max_left _ _)
      have hu (y) : u y ∈ Icc a b := ⟨(ht y).1.trans (htu y),min_le_left _ _⟩
      refine ⟨u,hu,?_,_,hg.move (q := fun y => H (u y,y)) (by fun_prop) (i x) ?_⟩
      · intro j hj y hy
        apply le_antisymm (hu y).2
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_min le_rfl (le_trans (by rw [hy]; exact le_top) (le_max_right _ _))
        · exact (hb j hj y hy).symm.le.trans (htu y)
      · intro y
        rcases he x y with ho|ho
        · exact Or.inl ⟨ho _ (ht y),ho _ (hu y)⟩
        right
        filter_upwards [ho] with z hz
        have hu' : u z = t z := by
          change min b (max (t z) (f x z)) = _
          rw [hz, max_eq_left (show (0:I) ≤ t z from bot_le),min_eq_right (ht z).2]
        rw [hu']
  obtain ⟨t,_,ht,hg⟩ := h s
  have heq : (fun y => H (t y,y)) = (fun y => H (b,y)) := by
    funext y
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    rw [ht x hx y (interior_subset (s := {z | f x z = 1}) hxy)]
  rwa [heq] at hg

theorem extend (hH : Continuous H) (ha : ∃ s, A.Frame (fun x => H (0,x)) s) :
    ∃ s, A.Frame (fun x => H (1,x)) s := by
  choose J ho hm hc using cover_at A H hH
  obtain ⟨t,h0,hmono,⟨N,hN⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun a _ => mem_iUnion.mpr ⟨a,hm a⟩)
  have h (k : ℕ) : ∃ s, A.Frame (fun x => H (t k,x)) s := by
    induction k with
    | zero => rwa [h0]
    | succ k ih =>
      obtain ⟨u,hu⟩ := hsub k
      apply extend_segment A H hH (hmono k.le_succ) _ ih
      intro x
      obtain ⟨i,b,hb,he⟩ := hc u x
      exact ⟨i,b,hb,fun y => (he y).imp_left fun h z hz => h z (hu hz)⟩
  simpa only [hN N le_rfl] using h N

theorem frame_exists [ContractibleSpace T] (f : T → V) (hf : Continuous f) :
    ∃ s, A.Frame f s := by
  obtain ⟨z,⟨h⟩⟩ := (contractible_iff_id_nullhomotopic T).mp inferInstance
  let H : I × T → V := f ∘ h.symm
  have he : (fun x => H (1,x)) = f := by ext1 x; simp [H]
  rw [← he]
  apply extend A H (hf.comp h.symm.continuous)
  refine ⟨fun _ => 0, ?_⟩
  intro x i hi
  simp only [H,Function.comp_apply,ContinuousMap.Homotopy.symm_apply,
    unitInterval.symm_zero,h.apply_one,ContinuousMap.const_apply]
  cases r <;> exact continuousAt_const
end Charts
end Frames

section Winding
abbrev Simplex (n : ℕ) := stdSimplex ℝ (Fin (n+1))
variable {n : ℕ} {V : Type} [TopologicalSpace V]

local instance ctSimplex (n : ℕ) : ContractibleSpace (Simplex n) :=
  (convex_stdSimplex ℝ _).contractibleSpace ⟨_,single_mem_stdSimplex ℝ (0 : Fin (n+1))⟩
local instance lpSimplex (n : ℕ) : LocallyPathConnectedSpace (Simplex n) :=
  (convex_stdSimplex ℝ _).locallyPathConnectedSpace

def Phase {T : Type} [TopologicalSpace T] (f : T → ℂ) := Continuous (Complex.exp ∘ f)
lemma Phase.sub {T : Type} [TopologicalSpace T] {f g : T → ℂ} (hf : Phase f) (hg : Phase g) :
    Phase (f - g) := by
  simp only [Phase, Function.comp_def,Pi.sub_apply,Complex.exp_sub] at *
  exact hf.div hg fun _ => Complex.exp_ne_zero _
lemma Phase.comp {T U : Type} [TopologicalSpace T] [TopologicalSpace U] {f : T → ℂ}
    (hf : Phase f) {g : U → T} (hg : Continuous g) : Phase (f ∘ g) := Continuous.comp (g := Complex.exp ∘ f) hf hg

private theorem lift_phase {a : Simplex n → ℂ} (h : Phase a) :
    ∃ l : Simplex n → ℂ, Continuous l ∧ ∀ t, Complex.exp (l t) = Complex.exp (a t) := by
  let f : C(Simplex n,ℂ) := ⟨_,h⟩
  let x := stdSimplex.vertex (S := ℝ) (0 : Fin (n+1))
  obtain ⟨l,⟨_,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (show Complex.exp (a x) = f x from rfl) (fun _ => Complex.exp_ne_zero _)
  exact ⟨l,l.continuous, fun t => congrFun hl t⟩

private def ends (s : Simplex 1 → ℂ) := s (stdSimplex.vertex 1) - s (stdSimplex.vertex 0)

private def correction (s : Simplex 1 → ℂ) : ℂ := by
  classical
  exact if h : Phase s then ends s - ends (lift_phase h).choose else 0

private lemma correction_eq {s l : Simplex 1 → ℂ} (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t) = Complex.exp (s t)) :
    correction s = ends s - ends l := by
  have h : Phase s := (hl.cexp).congr (fun t => he t)
  have hp := (lift_phase h).choose_spec
  have eq : ∀ t, Complex.exp ((lift_phase h).choose t - l t) = 1 := by
    intro t
    rw [Complex.exp_sub,hp.2,he,div_self (Complex.exp_ne_zero _)]
  have ed := Complex.isCoveringMap_exp.const_of_comp (hp.1.sub hl)
    (fun x y => Subtype.ext ((eq x).trans (eq y).symm)) (stdSimplex.vertex 1) (stdSimplex.vertex 0)
  simp only [Pi.sub_apply] at ed
  rw [correction,dif_pos h]
  unfold ends
  linear_combination -ed

private lemma correction_sub {s t : Simplex 1 → ℂ} (hs : Phase s) (ht : Phase t) :
    correction (s-t) = correction s - correction t := by
  obtain ⟨l,hl,he⟩ := lift_phase hs
  obtain ⟨m,hm,hf⟩ := lift_phase ht
  rw [correction_eq hl he,correction_eq hm hf,correction_eq (hl.sub hm)
    (s := s-t) (fun x => by simp only [Pi.sub_apply,Complex.exp_sub,he,hf])]
  simp only [ends,Pi.sub_apply]
  abel

private lemma correction_ct {s : Simplex 1 → ℂ} (hs : Continuous s) :
    correction s = 0 := by rw [correction_eq hs (fun _ => rfl),sub_self]

abbrev face (j : Fin (n+2)) : Simplex n → Simplex (n+1) :=
  stdSimplex.map j.succAbove

private lemma ct_face (j : Fin (n+2)) : Continuous (face j) := stdSimplex.continuous_map _

private lemma correction_triangle {s : Simplex 2 → ℂ} (hs : Phase s) :
    correction (s ∘ face 0) - correction (s ∘ face 1) + correction (s ∘ face 2) = 0 := by
  obtain ⟨l,hl,he⟩ := lift_phase hs
  have e (j : Fin 3) : correction (s ∘ face j) = ends (s ∘ face j) - ends (l ∘ face j) :=
    correction_eq (hl.comp (ct_face j)) (fun t => he _)
  rw [e,e,e]
  simp only [ends,Function.comp_apply,face,stdSimplex.map_vertex]
  change (s (stdSimplex.vertex 2) - s (stdSimplex.vertex 1) -
    (l (stdSimplex.vertex 2) - l (stdSimplex.vertex 1))) -
    (s (stdSimplex.vertex 2) - s (stdSimplex.vertex 0) -
    (l (stdSimplex.vertex 2) - l (stdSimplex.vertex 0))) +
    (s (stdSimplex.vertex 1) - s (stdSimplex.vertex 0) -
    (l (stdSimplex.vertex 1) - l (stdSimplex.vertex 0))) = 0
  abel

namespace Charts
variable {r : Bool} {A : Charts r V}
def chosen (A : Charts r V) (τ : Cell V n) : Simplex n → ℂ := by
  classical
  exact if h : Continuous τ then (A.frame_exists τ h).choose else 0

lemma chosen_frame {τ : Cell V n} (hτ : Continuous τ) : A.Frame τ (A.chosen τ) := by
  rw [chosen,dif_pos hτ]
  exact (A.frame_exists τ hτ).choose_spec

lemma phase_diff {T : Type} [TopologicalSpace T] {A : Charts true V} {p : T → V}
    {s t : T → ℂ} (hs : A.Frame p s) (ht : A.Frame p t) :
    Phase (s - t) := continuous_iff_continuousAt.mpr fun x => hs.diff ht x

variable (B : Charts true V)
def part (τ : Cell V 2) (s : Simplex 2 → ℂ) (j : Fin 3) :=
  correction (B.chosen (τ ∘ face j) - s ∘ face j)
def curvature (τ : Cell V 2) : ℂ :=
  B.part τ (B.chosen τ) 0 - B.part τ (B.chosen τ) 1 + B.part τ (B.chosen τ) 2

lemma curvature_eq {τ : Cell V 2} (hτ : Continuous τ) {s : Simplex 2 → ℂ} (hs : B.Frame τ s) :
    B.curvature τ = B.part τ s 0 - B.part τ s 1 + B.part τ s 2 := by
  have hh := phase_diff (B.chosen_frame hτ) hs
  have hd (i : Fin 3) : B.part τ s i - B.part τ (B.chosen τ) i =
      correction ((B.chosen τ - s) ∘ face i) := by
    have hi := B.chosen_frame (hτ.comp (ct_face i))
    unfold part
    rw [← correction_sub (phase_diff hi (hs.comp (ct_face i)))
      (phase_diff hi ((B.chosen_frame hτ).comp (ct_face i))),sub_sub_sub_cancel_left]
    rfl
  have hz := correction_triangle hh
  rw [← hd, ← hd, ← hd] at hz
  unfold curvature
  linear_combination -hz

def chern (m : ℂ →ₗ[ℚ] ℚ) : Cochain V 2 := fun τ => m (B.curvature τ)

theorem chern_closed (m : ℂ →ₗ[ℚ] ℚ) : Closed (B.chern m) := by
  intro τ hτ
  let e (g : Simplex 1 → Simplex 3) := correction (B.chosen (τ ∘ g) - B.chosen τ ∘ g)
  let d (i : Fin 4) (j : Fin 3) := face i ∘ face j
  have h (i : Fin 4) : B.chern m (τ ∘ face i) =
      m (e (d i 0)) - m (e (d i 1)) + m (e (d i 2)) := by
    rw [chern, B.curvature_eq (hτ.comp (ct_face i)) ((B.chosen_frame hτ).comp (ct_face i)),
      map_add,map_sub]
    rfl
  have dc (i k : Fin 4) (j l : Fin 3) (hp : i.succAbove ∘ j.succAbove =
      k.succAbove ∘ l.succAbove) : d i j = d k l := by
    funext x
    simp only [d, face, Function.comp_apply,stdSimplex.map_comp_apply,hp]
  unfold delta
  rw [Fin.sum_univ_four]
  simp only [h]
  rw [dc 0 1 0 0 (by funext x; fin_cases x <;> rfl),
      dc 0 2 1 0 (by funext x; fin_cases x <;> rfl),
      dc 0 3 2 0 (by funext x; fin_cases x <;> rfl),
      dc 1 2 1 1 (by funext x; fin_cases x <;> rfl),
      dc 1 3 2 1 (by funext x; fin_cases x <;> rfl),
      dc 2 3 2 2 (by funext x; fin_cases x <;> rfl)]
  norm_num
  ring

variable {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
variable {B} {C : Charts true W} {p : Z → V} {q : Z → W}

/-- 两套指数坐标相除后的过渡函数若有相容的加法提升，其二次上链之差是边界。 -/
theorem chern_boundary (hp : Continuous p) (hq : Continuous q)
    (K : Charts false Z)
    (h : ∀ z i j k, p z ∈ B.U i → q z ∈ C.U j → z ∈ K.U k →
      Reg true (fun y => B.e i (p y) - C.e j (q y) - K.e k y) z)
    (m : ℂ →ₗ[ℚ] ℚ) :
    Boundary 2 (fun τ : Cell Z 2 => B.chern m (p ∘ τ) - C.chern m (q ∘ τ)) := by
  let d {n : ℕ} (τ : Cell Z n) := B.chosen (p ∘ τ) - C.chosen (q ∘ τ) - K.chosen τ
  have hd {n : ℕ} (τ : Cell Z n) (hτ : Continuous τ) : Phase (d τ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h1 := B.chosen_frame (hp.comp hτ) x _ (B.mem _)
    have h2 := C.chosen_frame (hq.comp hτ) x _ (C.mem _)
    have h3 : ContinuousAt (fun y => K.chosen τ y - K.e (τ x) (τ y)) x :=
      K.chosen_frame hτ x _ (K.mem _)
    have h3' : Reg true (fun y => K.chosen τ y - K.e (τ x) (τ y)) x := h3.cexp
    have h4 := (h (τ x) _ _ _ (B.mem _) (C.mem _) (K.mem _)).comp (p := τ) hτ.continuousAt
    change Reg true (d τ) x
    apply (((h1.sub h2).sub h3').add h4).congr
    filter_upwards with y
    simp only [d,Pi.sub_apply,Function.comp_apply]
    abel
  refine ⟨fun τ => m (correction (d τ)),?_⟩
  intro τ hτ
  have hh (i : Fin 3) : B.part (p ∘ τ) (B.chosen (p ∘ τ)) i -
      C.part (q ∘ τ) (C.chosen (q ∘ τ)) i =
      correction (d (τ ∘ face i)) - correction ((d τ) ∘ face i) := by
    let g := face i
    have hg : Continuous g := ct_face i
    have hu := phase_diff (B.chosen_frame ((hp.comp hτ).comp hg))
      ((B.chosen_frame (hp.comp hτ)).comp hg)
    have hv := phase_diff (C.chosen_frame ((hq.comp hτ).comp hg))
      ((C.chosen_frame (hq.comp hτ)).comp hg)
    have hw : Continuous (K.chosen (τ ∘ g) - K.chosen τ ∘ g) :=
      continuous_iff_continuousAt.mpr fun x =>
        (K.chosen_frame (hτ.comp hg)).diff ((K.chosen_frame hτ).comp hg) x
    unfold part
    rw [← correction_sub (hd _ (hτ.comp (ct_face i))) ((hd τ hτ).comp (ct_face i))]
    have he : d (τ ∘ g) - d τ ∘ g =
        (B.chosen ((p ∘ τ) ∘ g) - B.chosen (p ∘ τ) ∘ g) -
        (C.chosen ((q ∘ τ) ∘ g) - C.chosen (q ∘ τ) ∘ g) -
        (K.chosen (τ ∘ g) - K.chosen τ ∘ g) := by
      funext y
      simp only [d,Pi.sub_apply,Function.comp_apply,Function.comp_assoc]
      abel
    rw [he,correction_sub (hu.sub hv) (show Phase _ from hw.cexp),correction_ct hw,
      sub_zero,correction_sub hu hv]
  have heq : B.curvature (p ∘ τ) - C.curvature (q ∘ τ) =
      correction (d (τ ∘ face 0)) - correction (d (τ ∘ face 1)) + correction (d (τ ∘ face 2)) := by
    unfold curvature
    linear_combination hh 0 - hh 1 + hh 2 - correction_triangle (hd τ hτ)
  simp only [chern, ← map_sub,heq,delta]
  rw [map_add,map_sub,Fin.sum_univ_three]
  norm_num [face]
  ring
end Charts
end Winding
end OMA.CycleTest
end
noncomputable section
namespace OMA.CycleTest
open Set Topology Filter OMA.S_mo_495950

section Descent
open scoped Classical
variable {T E : Type} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {F : T → E} {b : T → ℂ} {x : T}

private lemma nonzero_near (h : Parametrized F x) (hn : ∃ᶠ y in 𝓝 x, F y ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ᶠ z in 𝓝 y, F z ≠ 0 := by
  obtain ⟨n,c,p,hc,hp,ha⟩ := h
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hp)
  have hh := hc.and (hc.self_of_nhds.1.preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  filter_upwards [hh] with y hy
  by_contra he
  have he' : ∀ᶠ z in 𝓝 (p (c y)), F z = 0 := by
    rw [hy.1.2]
    simpa only [not_frequently,not_ne_iff] using he
  have ha' : AnalyticOnNhd ℂ (F ∘ p) (Metric.ball (c x) r) := fun _ h => (hR h).1
  have hall := ha'.eqOn_zero_of_preconnected_of_eventuallyEq_zero Metric.isPreconnected_ball hy.2
    ((hR hy.2).2.eventually he')
  obtain ⟨z,hz,hz'⟩ := (hn.and_eventually hh).exists
  exact hz ((congrArg F hz'.1.2.symm).trans (hall hz'.2))

private lemma adjust_logs (hop : IsOpen {t | F t ≠ 0})
    (ha : ∀ x, F x = 0 → Parametrized F x) (hd : ∀ x, F x = 0 → Directional F b x) :
    ∃ K : Charts false T, ∀ i,
       (F i ≠ 0 → K.U i ⊆ {t | F t ≠ 0} ∧ K.e i = 0) ∧
       (F i = 0 → ∀ y ∈ K.U i, Complex.exp (K.e i y) = if F y = 0 then 1 else b y) := by
  classical
  have hl (i : T) : ∃ l, F i = 0 → LogNear F b l i := by
    by_cases hi : F i = 0
    · obtain ⟨l,h⟩ := exists_log_near (ha i hi) (hd i hi)
      exact ⟨l,fun _ => h⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose l hl using hl
  let U (i : T) := if F i = 0 then {y | LogNear F b (l i) y} else {y | F y ≠ 0}
  have hU (i : T) : IsOpen (U i) := by
    unfold U
    split
    · exact isOpen_setOfPred_eventually_nhds
    · exact hop
  have hm (i : T) : i ∈ U i := by
    unfold U
    split_ifs with h
    · exact hl i h
    · exact h
  have hdif (i y : T) (hy : y ∈ U i) (hz : F y = 0) : LogNear F b (l i) y := by
    unfold U at hy
    split_ifs at hy
    · exact hy
    · exact (hy hz).elim
  have hg (i y : T) : ∃ d : ℂ, Complex.exp d = 1 ∧
      ((∀ᶠ z in 𝓝 y, F z = 0) → d = 0) ∧
      (y ∈ U i → F y = 0 → ∀ᶠ z in 𝓝 y, F z ≠ 0 → l i z - l y z = d) := by
    by_cases h0 : ∀ᶠ z in 𝓝 y, F z = 0
    · exact ⟨0,Complex.exp_zero,fun _ => rfl,fun _ _ => h0.mono fun _ h hn => (hn h).elim⟩
    by_cases h : y ∈ U i ∧ F y = 0
    · obtain ⟨d,hd',he⟩ := log_near_diff (ha y h.2) (hdif i y h.1 h.2) (hl y h.2)
      exact ⟨d,hd',fun h' => (h0 h').elim,fun _ _ => he⟩
    · exact ⟨0,Complex.exp_zero,fun _ => rfl,fun h' h'' => (h ⟨h',h''⟩).elim⟩
  choose d hd' hzero he using hg
  let e (i y : T) := if F i = 0 then (if F y = 0 then d i y else l i y) else 0
  have hcont (i y : T) (hy : y ∈ U i) (hn : F y ≠ 0) : ContinuousAt (e i) y := by
    by_cases hi : F i = 0
    · have hx : LogNear F b (l i) y := by simpa only [U,if_pos hi,mem_ofPred] using hy
      apply (hx.self_of_nhds hn).1.congr
      filter_upwards [hop.mem_nhds hn] with z hz
      exact (show l i z = e i z by simp [e,hi,show F z ≠ 0 from hz])
    · simp only [e,if_neg hi]
      exact continuousAt_const
  have reg (i j y : T) (hi : y ∈ U i) (hj : y ∈ U j) :
      ContinuousAt (fun z => e i z - e j z) y := by
    by_cases hy : F y = 0
    case neg => exact (hcont i y hi hy).sub (hcont j y hj hy)
    have hi' : F i = 0 := by by_contra h; simp [U,h,hy] at hi
    have hj' : F j = 0 := by by_contra h; simp [U,h,hy] at hj
    by_cases hn : ∃ᶠ z in 𝓝 y, F z ≠ 0
    case neg =>
      have hw : ∀ᶠ z in 𝓝 y, F z = 0 := by simpa only [not_frequently,not_ne_iff] using hn
      apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [eventually_eventually_nhds.mpr hw] with z hz
      simp [e,hi',hj',hz.self_of_nhds,hzero _ _ hz]
    obtain ⟨c,_,hc⟩ := log_near_diff (ha y hy) (hdif _ _ hi hy) (hdif _ _ hj hy)
    apply (continuousAt_const (y := c)).congr
    filter_upwards [nonzero_near (ha y hy) hn,(hU i).mem_nhds hi,
      (hU j).mem_nhds hj,eventually_eventually_nhds.mpr hc] with z hz hzi hzj hzc
    by_cases h : F z = 0
    · obtain ⟨w,hw,hwc,hwi,hwj⟩ :=
        (hz.and_eventually (hzc.and ((he i z hzi h).and (he j z hzj h)))).exists
      simp only [e,if_pos hi',if_pos hj',if_pos h]
      rw [← hwi hw,← hwj hw,sub_sub_sub_cancel_right,hwc hw]
    · simp only [e,if_pos hi',if_pos hj',if_neg h,hzc.self_of_nhds h]
  refine ⟨⟨U,e,hm,hU,reg⟩,fun i => ⟨?_,?_⟩⟩
  · intro hi
    exact ⟨by simp [U,hi],by funext y; simp [e,hi]⟩
  · intro hi y hy
    change y ∈ U i at hy
    have hx : LogNear F b (l i) y := by simpa only [U,if_pos hi,mem_ofPred] using hy
    change Complex.exp (e i y) = _
    by_cases h : F y = 0
    · simp [e,hi,h,hd']
    · simpa [e,hi,h] using (hx.self_of_nhds h).2


variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    {B : Charts true V} {C : Charts true W} {p : T → V} {q : T → W}

theorem chern_compare (hp : Continuous p) (hq : Continuous q)
    (hop : IsOpen {t | F t ≠ 0}) (ha : ∀ x, F x = 0 → Parametrized F x)
    (hd : ∀ x, F x = 0 → Directional F b x)
    (h0 : ∀ z, F z ≠ 0 → Reg true (fun y => B.e (p z) (p y) - C.e (q z) (q y)) z)
    (h1 : ∀ z, F z = 0 → ∀ᶠ y in 𝓝 z,
      Complex.exp (B.e (p z) (p y) - C.e (q z) (q y)) = if F y = 0 then 1 else b y)
    (m : ℂ →ₗ[ℚ] ℚ) :
    Boundary 2 (fun τ : Cell T 2 => B.chern m (p ∘ τ) - C.chern m (q ∘ τ)) := by
  obtain ⟨K,hK⟩ := adjust_logs hop ha hd
  apply Charts.chern_boundary hp hq K _ m
  intro z i j k hi hj hk
  have h' : Reg true (fun y => B.e (p z) (p y) - C.e (q z) (q y) - K.e k y) z := by
    by_cases hz : F z = 0
    · have hh : F k = 0 := by
        by_contra hn
        exact ((hK k).1 hn).1 hk hz
      change ContinuousAt (fun y => Complex.exp _) z
      apply (continuousAt_const (y := (1 : ℂ))).congr
      filter_upwards [h1 z hz,(K.op k).mem_nhds hk] with y hy hyk
      rw [Complex.exp_sub,hy,← (hK k).2 hh y hyk,div_self (Complex.exp_ne_zero _)]
    · have hkc : ContinuousAt (K.e k) z := by
        have hc : ContinuousAt (fun y => K.e k y - K.e z y) z := K.reg _ _ _ hk (K.mem _)
        simpa only [((hK z).1 hz).2, Pi.zero_apply,sub_zero] using hc
      exact (h0 z hz).sub (show Reg true (K.e k) z from hkc.cexp)
  have h2 := (B.reg i (p z) (p z) hi (B.mem _)).comp (p := p) hp.continuousAt
  have h3 := (C.reg j (q z) (q z) hj (C.mem _)).comp (p := q) hq.continuousAt
  apply (h'.add (h2.sub h3)).congr
  filter_upwards with y
  simp only [Function.comp_apply]
  abel
end Descent

section Comparison
open AlgebraicGeometry CategoryTheory
variable {X S : Space} {f : X ⟶ S} {s : Pt S} {γ : C(unitInterval,Pt S)}
    {B : Charts true (Fiber f s)} {C : Charts true (Along f γ)}

/-- 相容条件仅涉及纤维上的局部函数和顶点坐标，无需计算任意测试空间的同调。 -/
def CompatibleAt (B : Charts true (Fiber f s)) (C : Charts true (Along f γ))
    (t : unitInterval) (ht : γ t = s) (F : Fiber f s → ℂ × ℂ × ℂ)
    (b : Fiber f s → ℂ) : Prop :=
  let q := EndMap f t ht
  IsOpen {z | F z ≠ 0} ∧
  (∀ z, F z = 0 → Directional F b z) ∧
  (∀ z, F z ≠ 0 → Reg true (fun y => B.e z y - C.e (q z) (q y)) z) ∧
  (∀ z, F z = 0 → ∀ᶠ y in 𝓝 z, Complex.exp (B.e z y - C.e (q z) (q y)) =
     if F y = 0 then 1 else b y)

def RegularOnFiber (f : X ⟶ S) (s : Pt S) (F : Fiber f s → ℂ × ℂ × ℂ) : Prop :=
  ∀ y, F y = 0 → ∃ (U : X.left.Opens), IsAffineOpen U ∧ y.val ∈ inOpen X U ∧
    ∃ a b d : Γ(U.toScheme,⊤), ∀ᶠ v in 𝓝 y, ∀ w : Base ⟶ U.toScheme,
      w ≫ U.ι = v.val.mor → F v = (ptEval w a,ptEval w b,ptEval w d)

theorem test_regular {Z : Space} (g : Z ⟶ X) (p : Pt Z → Fiber f s)
    (hp : ∀ z, (p z).val = onPoints g z) (hc : Continuous p)
    {F : Fiber f s → ℂ × ℂ × ℂ} (hf : RegularOnFiber f s F)
    (z : Pt Z) (hz : (F ∘ p) z = 0) : RegularTriple Z (F ∘ p) z := by
  obtain ⟨U,hU,hy,a,b,d,hw⟩ := hf (p z) hz
  rw [hp,inside] at hy
  change z.mor basePt ∈ g.left ⁻¹ᵁ U at hy
  obtain ⟨V,hV,hzV,hle⟩ := exists_isAffineOpen_mem_and_subset hy
  have hm : range (V.ι ≫ g.left) ⊆ range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q,rfl⟩
    exact hle q.property
  let k := IsOpenImmersion.lift U.ι (V.ι ≫ g.left) hm
  have hk : k ≫ U.ι = V.ι ≫ g.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨V,hV,inside.mpr hzV,k.appTop a,k.appTop b,k.appTop d,?_⟩
  filter_upwards [(hc.tendsto z).eventually hw] with y hy v hv
  have he : (v ≫ k) ≫ U.ι = (p y).val.mor := by
    rw [Category.assoc,hk,← Category.assoc,hv,hp]
    rfl
  simpa only [Function.comp_apply,ptEval_comp] using hy _ he

theorem same_top_chern {t : unitInterval} {ht : γ t = s} {F : Fiber f s → ℂ × ℂ × ℂ}
    {b : Fiber f s → ℂ} (hf : RegularOnFiber f s F) (h : CompatibleAt B C t ht F b)
    (m : ℂ →ₗ[ℚ] ℚ) : SameTop f s (B.chern m)
    (fun τ => C.chern m (EndMap f t ht ∘ τ)) := by
  intro Z hZ _ g _ h'
  let p : Pt Z → Fiber f s := fun z => ⟨onPoints g z,h' z⟩
  have hp : Continuous p := (onPoints_continuous g).subtype_mk _
  let q := EndMap f t ht
  have hq : Continuous q := by unfold q EndMap; fun_prop
  obtain ⟨ho,hd,h0,h1⟩ := h
  apply chern_compare (F := F ∘ p) (b := b ∘ p) (B := B) (C := C) hp (hq.comp hp)
    (ho.preimage hp) (fun z hz => regularTriple_parametrized hZ
      (test_regular g p (fun _ => rfl) hp hf z hz)) _ _ _ m
  · intro z hz
    unfold Directional
    filter_upwards [(hp.tendsto z).eventually (hd _ hz)] with y hy
    exact ⟨fun hn => ⟨(hy.1 hn).1.comp hp.continuousAt,(hy.1 hn).2⟩,
      fun h0 u a e hu => hy.2 h0 (p ∘ u) a (congrArg p e) (hp.continuousAt.comp hu)⟩
  · exact fun z hz => (h0 _ hz).comp (p := p) hp.continuousAt
  · intro z hz
    filter_upwards [(hp.tendsto z).eventually (h1 _ hz)] with y hy
    by_cases he : F (p y) = 0
    · simpa only [q,Function.comp_apply,if_pos he] using hy
    · simpa only [q,Function.comp_apply,if_neg he] using hy
theorem fixed_chern {U : Set (Pt S)} {F : Fiber f s → ℂ × ℂ × ℂ}
    (hf : RegularOnFiber f s F)
    (hc : ∀ (γ : C(unitInterval, Pt S)), range γ ⊆ U →
      ∀ (e₀ : γ 0 = s) (e₁ : γ 1 = s), ∃ (A : Charts true (Along f γ)) (b₀ b₁ : Fiber f s → ℂ),
        CompatibleAt B A 0 e₀ F b₀ ∧ CompatibleAt B A 1 e₁ F b₁)
    (m : ℂ →ₗ[ℚ] ℚ) : Fixed f U s (B.chern m) := by
  intro γ hγ e₀ e₁
  obtain ⟨A,_,_,h₀,h₁⟩ := hc γ hγ e₀ e₁
  exact ⟨A.chern m,A.chern_closed m,same_top_chern hf h₀ m,same_top_chern hf h₁ m⟩

end Comparison
end OMA.CycleTest
end

open CategoryTheory AlgebraicGeometry OMA.S_mo_495950

noncomputable section
namespace OMA.CycleTest

variable {D E : Type} [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]

private theorem factor (p : D →ₗ[ℚ] E) (l : D →ₗ[ℚ] ℚ)
    (h : LinearMap.ker p ≤ LinearMap.ker l) :
    ∃ m : E →ₗ[ℚ] ℚ, ∀ x, m (p x) = l x := by
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨m, hm⟩ := (l.comp s).exists_extend
  refine ⟨m, fun x => ?_⟩
  have he : p (s (p.rangeRestrict x)) = p x :=
    congrArg Subtype.val (DFunLike.congr_fun hs (p.rangeRestrict x))
  have hd : s (p.rangeRestrict x) - x ∈ LinearMap.ker p := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have hl := h hd
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hl
  exact (DFunLike.congr_fun hm (p.rangeRestrict x)).trans hl

private theorem extend_mod (p : D →ₗ[ℚ] E) (l : D →ₗ[ℚ] ℚ)
    (A : Submodule ℚ D) (B : Submodule ℚ E)
    (h : ∀ x ∈ A, p x ∈ B → l x = 0) :
    ∃ m : E →ₗ[ℚ] ℚ, B ≤ LinearMap.ker m ∧ ∀ x ∈ A, m (p x) = l x := by
  obtain ⟨m, hm⟩ := factor (B.mkQ.comp (p.comp A.subtype)) (l.comp A.subtype)
    (by
      intro x hx
      apply h _ x.2
      change B.mkQ (p x.val) = 0 at hx
      exact (Submodule.Quotient.mk_eq_zero B).mp hx)
  refine ⟨m.comp B.mkQ, ?_, fun x hx => hm ⟨x,hx⟩⟩
  intro x hx
  change m (B.mkQ x) = 0
  rw [show B.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hx, map_zero]

abbrev Chains (V : Type) (n : ℕ) := Cell V n →₀ ℚ
abbrev SC (V : Type) [TopologicalSpace V] (n : ℕ) :=
  {σ : Cell V n // Continuous σ} →₀ ℚ

variable {V W : Type} {n : ℕ}

def pair (a : Cochain V n) : Chains V n →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ a

def coeff (l : Chains V n →ₗ[ℚ] ℚ) : Cochain V n :=
  fun σ => l (Finsupp.single σ 1)

@[simp] theorem pair_coeff (l : Chains V n →ₗ[ℚ] ℚ) : pair (coeff l) = l := by
  apply Finsupp.lhom_ext
  intro σ r
  simpa [pair, coeff] using (l.map_smul r (Finsupp.single σ 1)).symm

def push (n : ℕ) (u : V → W) : Chains V n →ₗ[ℚ] Chains W n :=
  Finsupp.lmapDomain ℚ ℚ (fun σ => u ∘ σ)

theorem pull_pair (u : V → W) (a : Cochain W n) :
    pair (fun σ : Cell V n => a (u ∘ σ)) = (pair a).comp (push n u) := by
  apply Finsupp.lhom_ext
  intro σ r
  simp [pair, push]

theorem push_comp {T : Type} (u : V → W) (v : W → T) :
    (push n v).comp (push n u) = push n (v ∘ u) := by
  apply Finsupp.lhom_ext
  intro σ r
  simp [push, Function.comp_assoc]

variable [TopologicalSpace V]

def inc (V : Type) [TopologicalSpace V] (n : ℕ) : SC V n →ₗ[ℚ] Chains V n :=
  Finsupp.lmapDomain ℚ ℚ Subtype.val

def bd (V : Type) [TopologicalSpace V] (n : ℕ) : SC V (n+1) →ₗ[ℚ] Chains V n :=
  Finsupp.linearCombination ℚ fun σ =>
    ∑ j : Fin (n+2), Finsupp.single (σ.val ∘ stdSimplex.map j.succAbove) ((-1 : ℚ)^j.val)

abbrev bounds (V : Type) [TopologicalSpace V] (n : ℕ) := LinearMap.range (bd V n)

theorem pair_bd (a : Cochain V n) (σ : {σ : Cell V (n+1) // Continuous σ}) (r : ℚ) :
    pair a (bd V n (Finsupp.single σ r)) = r * delta a σ.val := by
  simp [bd, pair, delta, map_sum]

theorem closed_iff (a : Cochain V n) :
    Closed a ↔ bounds V n ≤ LinearMap.ker (pair a) := by
  constructor
  · intro h
    have he : (pair a).comp (bd V n) = 0 := by
      apply Finsupp.lhom_ext
      intro σ r
      simp only [LinearMap.comp_apply, pair_bd, h σ.val σ.property, mul_zero,
        LinearMap.zero_apply]
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun he x
  · intro h σ hσ
    have e := LinearMap.mem_ker.mp (h (LinearMap.mem_range_self (bd V n)
      (Finsupp.single ⟨σ,hσ⟩ 1)))
    simpa only [pair_bd, one_mul] using e

theorem boundary_iff (a : Cochain V (n+1)) :
    Boundary (n+1) a ↔
      ∀ z : SC V (n+1), bd V n z = 0 → pair a (inc V (n+1) z) = 0 := by
  rw [Boundary]
  constructor
  · rintro ⟨b,h⟩
    have he : (pair a).comp (inc V (n+1)) = (pair b).comp (bd V n) := by
      apply Finsupp.lhom_ext
      intro σ r
      simp only [LinearMap.comp_apply, pair_bd]
      simp [inc, pair, h σ.val σ.property]
    intro z hz
    change ((pair a).comp (inc V (n+1))) z = 0
    rw [he, LinearMap.comp_apply, hz, map_zero]
  · intro h
    obtain ⟨m,hm⟩ := factor (bd V n) ((pair a).comp (inc V (n+1))) (fun z hz => h z hz)
    refine ⟨coeff m, fun σ hσ => ?_⟩
    have he := hm (Finsupp.single ⟨σ,hσ⟩ 1)
    rw [← pair_coeff m, pair_bd, one_mul] at he
    simpa [pair, inc] using he.symm

variable {X S : Space} (f : X ⟶ S) (s : Pt S)

def tests (n : ℕ) : Submodule ℚ (Chains (Fiber f s) (n+1)) :=
  Submodule.span ℚ {x | ∃ (Z : Space), Smooth Z.hom ∧ IsProper Z.hom ∧
    ∃ g : Z ⟶ X, g.left ≫ f.left = Z.hom ≫ s.mor ∧
      ∃ (h : ∀ z : Pt Z, onPoints f (onPoints g z) = s) (z : SC (Pt Z) (n+1)),
        bd (Pt Z) n z = 0 ∧
          push (n+1) (fun w => (⟨onPoints g w, h w⟩ : Fiber f s)) (inc (Pt Z) (n+1) z) = x}

omit [TopologicalSpace V] in
private theorem eval_diff (u : V → W) (a b : Cochain W n) (x : Chains V n) :
    pair (fun σ : Cell V n => a (u ∘ σ) - b (u ∘ σ)) x =
      pair a (push n u x) - pair b (push n u x) := by
  have eq : pair (fun σ : Cell V n => a (u ∘ σ) - b (u ∘ σ)) =
      (pair a - pair b).comp (push n u) := by
    apply Finsupp.lhom_ext
    intro σ r
    simp [pair, push, mul_sub]
  rw [eq]
  rfl

theorem same_iff (a b : Cochain (Fiber f s) (n+1)) :
    SameTop f s a b ↔ ∀ x ∈ tests f s n, pair a x = pair b x := by
  constructor
  · intro h
    suffices hs : tests f s n ≤ LinearMap.ker (pair a - pair b) from
      fun x hx => sub_eq_zero.mp (LinearMap.mem_ker.mp (hs hx))
    apply Submodule.span_le.mpr
    rintro _ ⟨Z,hZ,hP,g,hg,hw,z,hz,rfl⟩
    have e := (boundary_iff _).mp (h Z hZ hP g hg hw) z hz
    rw [eval_diff] at e
    exact e
  · intro h Z hZ hP g hg hw
    apply (boundary_iff _).mpr
    intro z hz
    rw [eval_diff, sub_eq_zero]
    exact h _ (Submodule.subset_span ⟨Z,hZ,hP,g,hg,hw,z,hz,rfl⟩)

def fiberInc {U : Set (Pt S)} (hs : s ∈ U) : Fiber f s → Above f U :=
  fun x => ⟨x.val, x.property.symm ▸ hs⟩

theorem total_iff {U : Set (Pt S)} (hs : s ∈ U) (a : Cochain (Fiber f s) (n+1)) :
    ComesFromTotal f U s hs a ↔ ∀ x ∈ tests f s n,
      push (n+1) (fiberInc f s hs) x ∈ bounds (Above f U) (n+1) → pair a x = 0 := by
  constructor
  · rintro ⟨b,hb,h⟩ x hx hp
    rw [(same_iff f s _ _).mp h x hx, pull_pair]
    exact (closed_iff b).mp hb hp
  · intro h
    obtain ⟨m,hm,he⟩ := extend_mod _ _ _ _ h
    refine ⟨coeff m, (closed_iff _).mpr (by rwa [pair_coeff]), (same_iff f s _ _).mpr ?_⟩
    intro x hx
    rw [pull_pair, pair_coeff]
    exact (he x hx).symm

open Set
open scoped unitInterval

section Prism

variable [TopologicalSpace W] (H : I × V → W)

private def tile {k : ℕ} (τ : Cell V n) (p : Fin (k+1) → Fin 2 × Fin (n+1)) : Cell W k :=
  fun x => H (stdSimplexHomeomorphUnitInterval (stdSimplex.map (Prod.fst ∘ p) x),
    τ (stdSimplex.map (Prod.snd ∘ p) x))

omit [TopologicalSpace V] [TopologicalSpace W] in
private theorem tile_face {k : ℕ} (τ : Cell V n) (p : Fin (k+2) → Fin 2 × Fin (n+1))
    (j : Fin (k+2)) :
    tile H τ p ∘ stdSimplex.map j.succAbove = tile H τ (p ∘ j.succAbove) := by
  funext x
  simp only [tile, Function.comp_apply, stdSimplex.map_comp_apply, Function.comp_assoc]

private def tri (a : Cochain W 2) (τ : Cell V n) (x y z : Fin 2 × Fin (n+1)) :=
  a (tile H τ ![x,y,z])

private theorem four (hH : Continuous H) (a : Cochain W 2) (ha : Closed a)
    (τ : Cell V 2) (hτ : Continuous τ) (x y z w : Fin 2 × Fin 3) :
    tri H a τ y z w - tri H a τ x z w + tri H a τ x y w - tri H a τ x y z = 0 := by
  let p := ![x,y,z,w]
  have h := ha (tile H τ p)
    (hH.comp ((stdSimplexHomeomorphUnitInterval.continuous.comp
      (stdSimplex.continuous_map _)).prodMk (hτ.comp (stdSimplex.continuous_map _))))
  have e0 : p ∘ (0 : Fin 4).succAbove = ![y,z,w] := by funext i; fin_cases i <;> rfl
  have e1 : p ∘ (1 : Fin 4).succAbove = ![x,z,w] := by funext i; fin_cases i <;> rfl
  have e2 : p ∘ (2 : Fin 4).succAbove = ![x,y,w] := by funext i; fin_cases i <;> rfl
  have e3 : p ∘ (3 : Fin 4).succAbove = ![x,y,z] := by funext i; fin_cases i <;> rfl
  unfold delta at h
  rw [Fin.sum_univ_four] at h
  simp only [tile_face, e0, e1, e2, e3] at h
  norm_num at h
  unfold tri
  linear_combination h

omit [TopologicalSpace V] [TopologicalSpace W] in
private theorem tri_edge (a : Cochain W 2) (τ : Cell V 2) (j : Fin 3)
    (x y z : Fin 2 × Fin 2) :
    tri H a (τ ∘ stdSimplex.map j.succAbove) x y z =
      tri H a τ (x.1,j.succAbove x.2) (y.1,j.succAbove y.2) (z.1,j.succAbove z.2) := by
  unfold tri
  apply congrArg a
  have t : Prod.fst ∘ ![x,y,z] = Prod.fst ∘
      ![(x.1,j.succAbove x.2),(y.1,j.succAbove y.2),(z.1,j.succAbove z.2)] := by
    funext i; fin_cases i <;> rfl
  have u : j.succAbove ∘ (Prod.snd ∘ ![x,y,z]) = Prod.snd ∘
      ![(x.1,j.succAbove x.2),(y.1,j.succAbove y.2),(z.1,j.succAbove z.2)] := by
    funext i; fin_cases i <;> rfl
  funext r
  simp only [tile, Function.comp_apply, stdSimplex.map_comp_apply, t, u]

omit [TopologicalSpace V] [TopologicalSpace W] in
private theorem tri_const (a : Cochain W 2) (τ : Cell V 2) (j : Fin 2) :
    tri H a τ (j,0) (j,1) (j,2) = a (fun r => H (if j = 0 then 0 else 1, τ r)) := by
  unfold tri
  apply congrArg a
  let p : Fin 3 → Fin 2 × Fin 3 := ![(j,0),(j,1),(j,2)]
  have t : Prod.fst ∘ p = fun _ => j := by funext i; fin_cases i <;> rfl
  have u : Prod.snd ∘ p = id := by funext i; fin_cases i <;> rfl
  change tile H τ p = _
  funext r
  simp only [tile, t, u, stdSimplex.map_id_apply]
  suffices ht : stdSimplexHomeomorphUnitInterval (stdSimplex.map (fun _ => j) r) =
      if j = 0 then 0 else 1 by rw [ht]
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (fun _ => j) r.val 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases j <;> simp [r.property.2]

private def strip (a : Cochain W 2) : Cochain V 1 := fun τ =>
  tri H a τ (0,0) (1,0) (1,1) - tri H a τ (0,0) (0,1) (1,1)

set_option maxHeartbeats 800000 in
private theorem strip_eq_delta (hH : Continuous H) (a : Cochain W 2) (ha : Closed a)
    (τ : Cell V 2) (hτ : Continuous τ) :
    a ((fun v => H (1,v)) ∘ τ) - a ((fun v => H (0,v)) ∘ τ) = delta (strip H a) τ := by
  have h0 := four H hH a ha τ hτ (0,0) (1,0) (1,1) (1,2)
  have h1 := four H hH a ha τ hτ (0,0) (0,1) (1,1) (1,2)
  have h2 := four H hH a ha τ hτ (0,0) (0,1) (0,2) (1,2)
  rw [tri_const] at h0 h2
  unfold delta
  rw [Fin.sum_univ_three]
  simp only [strip, tri_edge]
  norm_num at h0 h2 ⊢
  simp only [Function.comp_def, show (2 : Fin 3).succAbove 0 = 0 from rfl,
    show (2 : Fin 3).succAbove 1 = 1 from rfl]
  linear_combination h0 - h1 + h2

theorem prism (hH : Continuous H) (a : Cochain W 2) (ha : Closed a) :
    Boundary 2 (fun τ : Cell V 2 =>
      a ((fun v => H (1,v)) ∘ τ) - a ((fun v => H (0,v)) ∘ τ)) := by
  exact ⟨strip H a, strip_eq_delta H hH a ha⟩

end Prism

section Square

abbrev Sq := I × I

private def unitEdge : Cell I 1 := stdSimplexHomeomorphUnitInterval

private def sqTri (i j : Fin 3 → Fin 2) : Cell Sq 2 :=
  fun x => (unitEdge (stdSimplex.map i x), unitEdge (stdSimplex.map j x))

private def lo : Cell Sq 2 := sqTri ![0,1,1] ![0,0,1]
private def hi : Cell Sq 2 := sqTri ![0,0,1] ![0,1,1]

private lemma ct_sqTri (i j : Fin 3 → Fin 2) : Continuous (sqTri i j) :=
  (stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map i)).prodMk
    (stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map j))

private lemma faceSq (i j : Fin 3 → Fin 2) (k : Fin 3) :
    sqTri i j ∘ stdSimplex.map k.succAbove =
      fun x => (unitEdge (stdSimplex.map (i ∘ k.succAbove) x),
                unitEdge (stdSimplex.map (j ∘ k.succAbove) x)) := by
  funext x
  simp only [sqTri, Function.comp_apply, stdSimplex.map_comp_apply]

private lemma edge_const (j : Fin 2) (x : stdSimplex ℝ (Fin 2)) :
    unitEdge (stdSimplex.map (fun _ => j) x) = if j = 0 then 0 else 1 := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (fun _ => j) x.val 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases j <;> simp [x.property.2]

private def vert (a : I) : Cell Sq 1 := fun x => (a,unitEdge x)
private def horiz (b : I) : Cell Sq 1 := fun x => (unitEdge x,b)

private lemma edges (b : Cochain Sq 1) :
    delta b lo - delta b hi = b (vert 1) - b (vert 0) - b (horiz 1) + b (horiz 0) := by
  have h1 : ![(0:Fin 2),1,1] ∘ (0:Fin 3).succAbove = fun _ => 1 := by
    funext i; fin_cases i <;> rfl
  have h2 : ![(0:Fin 2),0,1] ∘ (2:Fin 3).succAbove = fun _ => 0 := by
    funext i; fin_cases i <;> rfl
  have h3 : ![(0:Fin 2),1,1] ∘ (1:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  have h4 : ![(0:Fin 2),0,1] ∘ (1:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  have h5 : ![(0:Fin 2),1,1] ∘ (2:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  have h6 : ![(0:Fin 2),0,1] ∘ (0:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  unfold delta
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  unfold lo hi
  rw [faceSq, faceSq, faceSq, faceSq, faceSq, faceSq]
  simp only [h1,h2,h3,h4,h5,h6,edge_const,stdSimplex.map_id_apply]
  unfold vert horiz
  norm_num
  ring

def sheet (F : Sq → V) : Chains V 2 :=
  Finsupp.single (F ∘ lo) 1 - Finsupp.single (F ∘ hi) 1

omit [TopologicalSpace V] in
lemma push_sheet (u : V → W) (F : Sq → V) : push 2 u (sheet F) = sheet (u ∘ F) := by
  unfold sheet
  rw [map_sub]
  simp [push,Function.comp_assoc]

omit [TopologicalSpace V] in
lemma eval_sheet (F : Sq → V) (a : Cochain V 2) :
    pair a (sheet F) = a (F ∘ lo) - a (F ∘ hi) := by simp [sheet,pair]

omit [TopologicalSpace V] in
private lemma strip_eq (H G : I × Sq → V) (a : Cochain V 2) (τ₀ τ : Cell Sq 1)
    (e : ∀ t x, H (t,τ₀ x) = G (t,τ x)) : strip H a τ₀ = strip G a τ := by
  have eq (p : Fin 3 → Fin 2 × Fin 2) : tile H τ₀ p = tile G τ p := funext fun _ => e _ _
  simp only [strip,tri,eq]

private lemma sheet_prism (H : I × Sq → V) (hc : Continuous H)
    (a : Cochain V 2) (ha : Closed a) :
    pair a (sheet (fun x => H (1,x))) - pair a (sheet (fun x => H (0,x))) =
    strip H a (vert 1) - strip H a (vert 0) - strip H a (horiz 1) + strip H a (horiz 0) := by
  have he := edges (strip H a)
  rw [← strip_eq_delta H hc a ha lo (ct_sqTri _ _),
      ← strip_eq_delta H hc a ha hi (ct_sqTri _ _)] at he
  rw [eval_sheet,eval_sheet]
  linear_combination he

lemma paired_sheets (H G : I × Sq → V) (hc : Continuous H) (gc : Continuous G)
    (a : Cochain V 2) (ha : Closed a)
    (h0 : ∀ t v, H (t,0,v) = G (t,0,v))
    (h1 : ∀ t v, H (t,1,v) = G (t,1,v))
    (hv : (∀ t v, H (t,v,0) = G (t,v,0) ∧ H (t,v,1) = G (t,v,1)) ∨
          (∀ t v, H (t,v,0) = H (t,v,1) ∧ G (t,v,0) = G (t,v,1))) :
    pair a (sheet (fun x => H (0,x)) - sheet (fun x => G (0,x))) =
    pair a (sheet (fun x => H (1,x)) - sheet (fun x => G (1,x))) := by
  have he := sheet_prism H hc a ha
  have ge := sheet_prism G gc a ha
  rw [strip_eq H G a (vert 0) (vert 0) (fun t x => h0 t (unitEdge x)),
      strip_eq H G a (vert 1) (vert 1) (fun t x => h1 t (unitEdge x))] at he
  rw [map_sub,map_sub]
  rcases hv with hv|hv
  · rw [strip_eq H G a (horiz 0) (horiz 0) (fun t x => (hv t (unitEdge x)).1),
        strip_eq H G a (horiz 1) (horiz 1) (fun t x => (hv t (unitEdge x)).2)] at he
    linear_combination ge - he
  · rw [strip_eq H H a (horiz 0) (horiz 1) (fun t x => (hv t (unitEdge x)).1)] at he
    rw [strip_eq G G a (horiz 0) (horiz 1) (fun t x => (hv t (unitEdge x)).2)] at ge
    linear_combination ge - he

end Square


theorem push_bound [TopologicalSpace W] {u : V → W} (hu : Continuous u)
    {x : Chains V n} (hx : x ∈ bounds V n) : push n u x ∈ bounds W n := by
  by_contra hn
  obtain ⟨l,hl,hb⟩ := Submodule.exists_le_ker_of_notMem hn
  have hc : Closed (coeff l) := (closed_iff _).mpr (by rwa [pair_coeff])
  have hp : Closed (fun τ : Cell V n => coeff l (u ∘ τ)) :=
    fun τ hτ => hc _ (hu.comp hτ)
  have h := LinearMap.mem_ker.mp ((closed_iff _).mp hp hx)
  rw [pull_pair, pair_coeff] at h
  exact hl h

section Quartic

variable {K : Type} [Field K] [CharZero K]

def Good (t : K) : Prop :=
  t ≠ 0 ∧ t ≠ t⁻¹ ∧ t ≠ 2 ∧ t ≠ 2⁻¹ ∧ t⁻¹ ≠ 2 ∧ t⁻¹ ≠ 2⁻¹

def quartic (t x y z w : K) : K :=
  w*x*y*z - ((x-t*y)*(x-t⁻¹*y)*(x-2*y)*(x-2⁻¹*y) + z^4)

def derivX (t x y z w : K) : K :=
  w*y*z - ((x-t⁻¹*y)*(x-2*y)*(x-2⁻¹*y) + (x-t*y)*(x-2*y)*(x-2⁻¹*y)
    + (x-t*y)*(x-t⁻¹*y)*(x-2⁻¹*y) + (x-t*y)*(x-t⁻¹*y)*(x-2*y))

lemma restrictions (t : K) (h : Good t) (x y z w : K) :
    quartic t 0 y z w = -(y^4+z^4) ∧ quartic t x 0 z w = -(x^4+z^4) ∧
    (quartic t x y 0 w = 0 ↔ x = t*y ∨ x = t⁻¹*y ∨ x = 2*y ∨ x = 2⁻¹*y) := by
  have ht := h.1
  unfold quartic
  refine ⟨by field_simp; ring, by ring, ?_⟩
  simp only [mul_zero, zero_pow (by decide : 4 ≠ 0), add_zero, zero_sub, neg_eq_zero,
    mul_eq_zero, sub_eq_zero, or_assoc]

lemma vertex_only (t : K) (ht : Good t) (x y z w : K)
    (he : quartic t x y z w = 0) (hw : x*y*z = 0) (hz : w*x*y - 4*z^3 = 0)
    (hx : derivX t x y z w = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hz0 : z = 0 := by
    rcases mul_eq_zero.mp hw with h|h
    · rw [mul_assoc w x y,h,mul_zero,zero_sub,neg_eq_zero] at hz
      exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
        ((mul_eq_zero.mp hz).resolve_left (by norm_num))
    · exact h
  subst z
  have hxy := (restrictions t ht x y 0 w).2.2.mp he
  by_cases h : y = 0
  · simp only [h, mul_zero, or_self] at hxy
    exact ⟨hxy,h,rfl⟩
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := ht
  have ne (a b : K) (hab : a ≠ b) : a*y - b*y ≠ 0 :=
    sub_ne_zero.mpr fun eq => hab (mul_right_cancel₀ h eq)
  rcases hxy with rfl|rfl|rfl|rfl <;>
    simp [derivX, ne _ _ h1, ne _ _ h1.symm, ne _ _ h2, ne _ _ h2.symm, ne _ _ h3,
      ne _ _ h3.symm, ne _ _ h4, ne _ _ h4.symm, ne _ _ h5, ne _ _ h5.symm,
      ne 2 (2⁻¹) (by norm_num), ne (2⁻¹) 2 (by norm_num)] at hx

lemma good_small {t : ℂ} (hp : 0 < ‖t‖) (hb : ‖t‖ < 1/2) : Good t := by
  have hi : 2 < ‖t⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ (by norm_num) hp]
    linarith
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  have hh : ‖(2:ℂ)⁻¹‖ = 1/2 := by rw [norm_inv,h2,one_div]
  refine ⟨norm_pos_iff.mp hp, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have e := congrArg (fun z : ℂ => ‖z‖) h <;> linarith

lemma small_radius {A : Set ℂ} (hA : Aᶜ.Finite) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ t : ℂ, ‖t‖ = r → t ∈ A := by
  obtain ⟨r,h,h'⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1/2)).exists_notMem_finite
    (hA.image (fun z => ‖z‖))
  exact ⟨r,h.1,h.2,fun t ht => by by_contra hh; exact h' ⟨t,hh,ht⟩⟩

end Quartic

/- 用两个正方形同伦拼出三维链。镜像交换两条直线，公共侧面在相减时抵消。 -/
section Sweep
open scoped ComplexConjugate

private def denom (v : ℝ) : ℂ := v - Complex.I * (1 - (v:ℂ)*(v:ℂ))
private def speed (r v : ℝ) : ℂ := 2*r / denom v
private def loopT (r v : ℝ) : ℂ := -(r:ℂ) + v * speed r v

private lemma dn (v : ℝ) : denom v ≠ 0 := by
  intro h
  have hv := congrArg Complex.re h
  simp [denom] at hv
  subst v
  simp [denom] at h

private lemma loop_norm {r : ℝ} (hr : 0 < r) (v : ℝ) : ‖loopT r v‖ = r := by
  have e : loopT r v = r * conj (denom v) / denom v := by
    unfold loopT speed
    have h := dn v
    field_simp
    simp [denom,hr.ne']
    ring
  rw [e,norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (dn v))]

private lemma loop_ends (r : ℝ) : loopT r (-1) = loopT r 1 := by
  simp [loopT,speed,denom,div_neg]

private lemma ct_loop (r : ℝ) : Continuous (loopT r) := by
  unfold loopT speed
  have : Continuous denom := by unfold denom; fun_prop
  fun_prop (disch := exact fun v => dn _)

private def amp (r p a : ℝ) : ℝ := r + p * (a-r)
private def lead (r p a v : ℝ) : ℂ := (a:ℂ) - r + v * speed r (p*v)

private lemma amplification {r : ℝ} (hr : 0 < r) (hb : r < 1/2) (p a : I) :
    0 ≤ amp r p a ∧ amp r p a ≤ 1 ∧ (amp r p a = 0 → a.val = 0) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr p.property.2) hr.le
  have h₂ := mul_nonneg p.property.1 a.property.1
  have h₃ := mul_nonneg (sub_nonneg.mpr p.property.2) (show 0 ≤ 1-r by linarith)
  have h₄ := mul_nonneg p.property.1 (sub_nonneg.mpr a.property.2)
  unfold amp
  refine ⟨by linarith,by linarith,fun h => ?_⟩
  have he : (1-p.val)*r = 0 := by linarith
  have ep := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hr.ne')
  rw [← ep] at h
  linarith

private lemma split_lead (r p a v : ℝ) :
    (amp r p a : ℂ) + loopT r (p*v) = p * lead r p a v := by
  unfold amp loopT lead
  push_cast
  ring

private lemma lead_zero {r : ℝ} (hr : 0 < r) (hb : r < 1/2) (p a : I) (v : ℝ)
    (he : lead r p a v = 0) : a.val = r ∧ v = 0 := by
  by_cases h : p.val = 0
  · have hq : speed r 0 = 2*r*Complex.I := by simp [speed,denom,div_eq_mul_inv,Complex.inv_I]
    unfold lead at he
    rw [h,zero_mul,hq] at he
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp [mul_eq_zero,hr.ne'] at h1 h2
    exact ⟨by linarith, by simpa [hr.ne'] using h2⟩
  have eq := split_lead r p a v
  rw [he,mul_zero] at eq
  have en := congrArg norm (eq_neg_of_add_eq_zero_left eq)
  rw [norm_neg,loop_norm hr,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (amplification hr hb p a).1] at en
  have ha : a.val = r := sub_eq_zero.mp ((mul_eq_zero.mp
    (show p.val * (a.val-r) = 0 by unfold amp at en; linarith)).resolve_left h)
  unfold lead at he
  rw [ha,sub_self,zero_add] at he
  have hs : speed r (p.val*v) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hr.ne')) (dn _)
  exact ⟨ha,Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hs)⟩

private def bump (a v : ℝ) : ℝ := a*(1-a)*(1-v*v)
private def posV (b : I) : ℝ := 2*b.val-1

abbrev Raw := ℂ × ℂ × ℂ × ℂ × ℂ

def Fits (r : ℝ) (x : Raw) : Prop :=
  ‖x.1‖ = r ∧ quartic x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = 0 ∧
    (x.2.1 ≠ 0 ∨ x.2.2.1 ≠ 0 ∨ x.2.2.2.2 ≠ 0)

abbrev Patch (r : ℝ) := {x : Raw // Fits r x}

private def graphPt (t a b z f g : ℂ) : Raw := (t,-a*f,b*f,z*f,g)
private def rhs (t a b z : ℂ) :=
  (a+t*b)*(a+t⁻¹*b)*(a+2*b)*(a+2⁻¹*b)+z^4

private lemma fit_graph {r : ℝ} {t a b z f g : ℂ} (hn : ‖t‖ = r)
    (he : (-a)*b*z*g = f * rhs t a b z)
    (hne : b*f ≠ 0 ∨ g ≠ 0) : Fits r (graphPt t a b z f g) := by
  refine ⟨hn,?_,Or.inr hne⟩
  change quartic t (-a*f) (b*f) (z*f) g = 0
  unfold quartic
  unfold rhs at he
  linear_combination f^3 * he

private def tailQ (t a : ℂ) := (a+t⁻¹)*(a+2)*(a+2⁻¹)
private def startG (r p a v : ℝ) : ℂ :=
  lead r p a v * tailQ (loopT r (p*v)) (amp r p a) + (p:ℂ)^3 * (bump a v:ℂ)^4
private def start (r p a v : ℝ) : Raw :=
  graphPt (loopT r (p*v)) (amp r p a) 1 (p*bump a v)
    (-(amp r p a:ℂ)*bump a v) (startG r p a v)

private lemma start_splits (r p a v : ℝ) :
    rhs (loopT r (p*v)) (amp r p a) 1 (p*bump a v) = p * startG r p a v := by
  unfold rhs startG tailQ
  simp only [mul_one, split_lead]
  ring

private lemma nonzero_tail {r x : ℝ} {t : ℂ} (hr : 0 < r) (hb : r < 1/2)
    (hn : ‖t‖ = r) (hx : 0 ≤ x) (hx' : x ≤ 1) : tailQ t x ≠ 0 := by
  have h : (x:ℂ) + t⁻¹ ≠ 0 := by
    intro he
    have eq := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg,norm_inv,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at eq
    have h2 : 2 < r⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hr]; linarith
    linarith
  unfold tailQ
  refine mul_ne_zero (mul_ne_zero h ?_) ?_
  · exact_mod_cast (show x+2 ≠ 0 by linarith)
  · intro e
    have h := congrArg Complex.re e
    norm_num [inv_eq_one_div] at h
    linarith

private lemma fit_start {r : ℝ} (hr : 0 < r) (hb : r < 1/2) (p a : I) (v : ℝ) :
    Fits r (start r p a v) := by
  apply fit_graph (loop_norm hr _)
  · rw [start_splits]
    ring
  obtain ⟨hn,hx,he⟩ := amplification hr hb p a
  by_cases h : bump a v = 0
  · right
    unfold startG
    rw [h]
    simp only [Complex.ofReal_zero, zero_pow (by decide : 4 ≠ 0),mul_zero,add_zero]
    refine mul_ne_zero (fun hl => ?_) (nonzero_tail hr hb (loop_norm hr _) hn hx)
    obtain ⟨ha,hv⟩ := lead_zero hr hb p a v hl
    rw [ha,hv] at h
    exact (show 0 < bump r 0 by unfold bump; norm_num; exact mul_pos hr (by linarith)).ne' h
  · left
    have hn' : amp r p a ≠ 0 := fun e => h (by simp [bump,he e])
    simp [hn',h]

private def lastZ (p a v : ℝ) : ℝ := (1-p)*bump a v + p
private def finish (r p a v : ℝ) : Raw :=
  let u := ((1-p:ℝ):ℂ)
  let z := (lastZ p a v : ℂ)
  graphPt (loopT r v) (a*u) u z (-(a*u)*u*z) (rhs (loopT r v) (a*u) u z)

private lemma fit_finish {r : ℝ} (hr : 0 < r) (hb : r < 1/2) (p a : I) (v : ℝ) :
    Fits r (finish r p a v) := by
  apply fit_graph (loop_norm hr _)
  · rfl
  by_cases h : 1 - p.val = 0
  · right
    simp [sub_eq_zero.mp h |>.symm,rhs,lastZ]
  by_cases ha : a.val = 0
  · right
    have nt : loopT r v ≠ 0 := norm_pos_iff.mp (by rwa [loop_norm hr])
    simp only [ha,Complex.ofReal_zero,zero_mul,rhs,zero_add]
    let u := 1-p.val
    let z := lastZ p 0 v
    have eq : loopT r v * (u:ℂ) * ((loopT r v)⁻¹ * u) * (2*u) * (2⁻¹*u) + (z:ℂ)^4 =
        ((u^4+z^4:ℝ):ℂ) := by push_cast; field_simp
    rw [eq]
    have hu : u ≠ 0 := h
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  by_cases hz : lastZ p a v = 0
  · right
    have ht := nonzero_tail hr hb (loop_norm hr v) a.property.1 a.property.2
    have hh : (a.val:ℂ) + loopT r v ≠ 0 := by
      intro he
      have hc := split_lead r 1 a v
      rw [one_mul, show amp r 1 a = a.val by unfold amp;ring, he, Complex.ofReal_one,
        one_mul] at hc
      obtain ⟨h1,h2⟩ := lead_zero hr hb 1 a v hc.symm
      rw [h1,h2] at hz
      have hp := p.property.1
      have hps : 0 < 1-p.val := lt_of_le_of_ne (sub_nonneg.mpr p.property.2) (Ne.symm h)
      have h3 : 0 < 1-r := by linarith
      have h4 : 0 < bump r 0 := by unfold bump; norm_num; positivity
      exact (show 0 < lastZ p r 0 by unfold lastZ; positivity).ne' hz
    rw [hz,Complex.ofReal_zero]
    have eq : ∀ u : ℂ, rhs (loopT r v) (a.val*u) u 0 =
        u^4 * ((a.val:ℂ) + loopT r v) * tailQ (loopT r v) a.val := by
      intro u; unfold rhs tailQ; ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h)) hh) ht
  · left
    simp only [ne_eq,mul_eq_zero,neg_eq_zero,Complex.ofReal_eq_zero]
    tauto

private lemma join_phases (r a v : ℝ) : start r 1 a v = finish r 0 a v := by
  have he := start_splits r 1 a v
  have h : amp r 1 a = a := by unfold amp; ring
  simp only [one_mul,h,Complex.ofReal_one] at he
  simp [start,finish,lastZ,h,he]


variable {r : ℝ} (hr : 0 < r) (hb : r < 1/2)

private def firstH (hr : 0 < r) (hb : r < 1/2) : I × Sq → Patch r :=
  fun x => ⟨start r x.1 x.2.1 (posV x.2.2),fit_start hr hb _ _ _⟩

private def lastH (hr : 0 < r) (hb : r < 1/2) : I × Sq → Patch r :=
  fun x => ⟨finish r x.1 x.2.1 (posV x.2.2),fit_finish hr hb _ _ _⟩

private lemma nz_loop (hr : 0 < r) (v : ℝ) : loopT r v ≠ 0 :=
  norm_pos_iff.mp ((loop_norm hr v).symm ▸ hr)

private lemma ct_speed (r : ℝ) : Continuous (speed r) := by
  unfold speed
  have : Continuous denom := by unfold denom; fun_prop
  fun_prop (disch := exact fun v => dn _)


set_option maxHeartbeats 800000 in
private lemma ct_first : Continuous (firstH hr hb) := by
  apply Continuous.subtype_mk
  unfold start graphPt startG lead tailQ amp posV bump
  have hl := ct_loop r
  have hs := ct_speed r
  fun_prop (disch := exact fun _ => nz_loop hr _)

set_option maxHeartbeats 800000 in
private lemma ct_last : Continuous (lastH hr hb) := by
  apply Continuous.subtype_mk
  unfold finish graphPt rhs lastZ posV bump
  have hl := ct_loop r
  have hs := ct_speed r
  fun_prop (disch := exact fun _ => nz_loop hr _)

private def mirrorFixed (q : Patch r) : Prop := q.val.2.1 = -q.val.2.2.1

private lemma start_edge (p : I) (a b : I) (h : a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) :
    mirrorFixed (firstH hr hb (p,a,b)) := by
  have he : bump a (posV b) = 0 := by
    rcases h with h|h|h|h <;> simp [bump,posV,h]
    norm_num
  simp [mirrorFixed,firstH,start,graphPt,he]

private lemma last_edge (p a b : I) (h : a = 0 ∨ a = 1 ∨ p = 1) :
    mirrorFixed (lastH hr hb (p,a,b)) := by
  rcases h with h|h|h <;> simp [mirrorFixed,lastH,finish,graphPt,h]
  ring

private lemma last_periodic (p a : I) :
    lastH hr hb (p,a,0) = lastH hr hb (p,a,1) := by
  apply Subtype.ext
  have h1 : posV 1 = 1 := by norm_num [posV]
  have h0 : posV 0 = -1 := by norm_num [posV]
  simp [lastH,finish,h0,h1,loop_ends,lastZ,bump]

def lineDisk (hr : 0 < r) (hb : r < 1/2) (q : Sq) : Patch r := firstH hr hb (0,q)

lemma lineDisk_continuous : Continuous (lineDisk hr hb) :=
  (ct_first hr hb).comp (continuous_const.prodMk continuous_id)

lemma lineDisk_param (q : Sq) : (lineDisk hr hb q).val.1 = -(r:ℂ) := by
  simp [lineDisk,firstH,start,graphPt,loopT]

lemma lineDisk_line (q : Sq) :
    let p := (lineDisk hr hb q).val
    p.2.1 = -(r:ℂ) * p.2.2.1 ∧ p.2.2.2.1 = 0 := by
  simp [lineDisk,firstH,start,graphPt,amp]

theorem swept_disks (m n : Patch r → V) (hm : Continuous m) (hn : Continuous n)
    (he : ∀ q : Patch r, q.val.2.1 = -q.val.2.2.1 → m q = n q) :
    sheet (m ∘ lineDisk hr hb) - sheet (n ∘ lineDisk hr hb) ∈ bounds V 2 := by
  by_contra h
  obtain ⟨l,hl,hd⟩ := Submodule.exists_le_ker_of_notMem h
  have hc : Closed (coeff l) := (closed_iff _).mpr (by rwa [pair_coeff])
  have h1 := paired_sheets (m ∘ firstH hr hb) (n ∘ firstH hr hb)
    (hm.comp (ct_first hr hb)) (hn.comp (ct_first hr hb)) _ hc
    (fun p b => he _ (start_edge hr hb p 0 b (by simp)))
    (fun p b => he _ (start_edge hr hb p 1 b (by simp)))
    (.inl fun p a => ⟨he _ (start_edge hr hb p a 0 (by simp)),
      he _ (start_edge hr hb p a 1 (by simp))⟩)
  have h2 := paired_sheets (m ∘ lastH hr hb) (n ∘ lastH hr hb)
    (hm.comp (ct_last hr hb)) (hn.comp (ct_last hr hb)) _ hc
    (fun p b => he _ (last_edge hr hb p 0 b (by simp)))
    (fun p b => he _ (last_edge hr hb p 1 b (by simp)))
    (.inr fun p a => ⟨congrArg m (last_periodic hr hb p a),congrArg n (last_periodic hr hb p a)⟩)
  have e : ∀ x, firstH hr hb (1,x) = lastH hr hb (0,x) :=
    fun x => Subtype.ext (join_phases r x.1 (posV x.2))
  have e1 : (fun x => m (lastH hr hb (1,x))) = (fun x => n (lastH hr hb (1,x))) :=
    funext fun x => he _ (last_edge hr hb 1 x.1 x.2 (by simp))
  simp only [Function.comp_apply, pair_coeff, e, e1, sub_self, map_zero] at h1 h2
  exact hl (h1.trans h2)


private lemma quartic_mirror (t x y z w : ℂ) (ht : t ≠ 0) :
    quartic t (-y) (-x) z w = quartic t x y z w := by
  unfold quartic
  field_simp
  ring

def mirror (hr : 0 < r) (q : Patch r) : Patch r :=
  ⟨(q.val.1,-q.val.2.2.1,-q.val.2.1,q.val.2.2.2.1,q.val.2.2.2.2),
    q.property.1,(quartic_mirror _ _ _ _ _ (norm_pos_iff.mp
      (q.property.1.symm ▸ hr))).trans q.property.2.1,by
      simp only [neg_ne_zero]
      have := q.property.2.2
      tauto⟩

lemma mirror_continuous : Continuous (mirror hr) := by
  unfold mirror
  fun_prop

lemma mirror_fixed (q : Patch r) (h : q.val.2.1 = -q.val.2.2.1) : q = mirror hr q := by
  rcases q with ⟨⟨t,x,y,z,w⟩,hp⟩
  apply Subtype.ext
  change x = -y at h
  change (t,x,y,z,w) = (t,-y,-x,z,w)
  simp [h]

def diskDiff (hr : 0 < r) (hb : r < 1/2) : Chains (Patch r) 2 :=
  sheet (lineDisk hr hb) - sheet (mirror hr ∘ lineDisk hr hb)

theorem sweep_boundary : diskDiff hr hb ∈ bounds (Patch r) 2 :=
  swept_disks hr hb id (mirror hr) continuous_id (mirror_continuous hr) (mirror_fixed hr)


end Sweep

section Parameter

abbrev ALine := Spec (CommRingCat.of (Polynomial ℂ))
abbrev structureMap : ALine ⟶ Base :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

def excluded : Polynomial ℂ :=
  let u := Polynomial.X (R := ℂ)
  u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1)

lemma away_iff (t : ℂ) : excluded.eval t ≠ 0 ↔ Good t := by
  simp only [excluded, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat, ne_eq, mul_eq_zero,
    not_or, sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,hm⟩,h2⟩,hd⟩
    refine ⟨h0,fun e => ?_, h2, fun e => hd (by rw [e]; norm_num), fun e => hd ?_,
      fun e => h2 (inv_injective e)⟩
    · have eq : (t-1)*(t+1) = 0 := by
        have he : t*t = 1 := by nth_rw 2 [e]; exact mul_inv_cancel₀ h0
        linear_combination he
      rcases mul_eq_zero.mp eq with h|h
      · exact h1 (sub_eq_zero.mp h)
      · exact hm (eq_neg_of_add_eq_zero_left h)
    · rw [← e, inv_mul_cancel₀ h0]
  · rintro ⟨h0,he,h2,hi,_,_⟩
    refine ⟨⟨⟨⟨h0,fun e => he (by rw [e,inv_one])⟩,fun e => he (by rw [e];norm_num)⟩,
      h2⟩, fun e => hi ?_⟩
    linear_combination e/2

def parameterOpen : ALine.Opens := PrimeSpectrum.basicOpen excluded
abbrev parameterSpace : Space := Over.mk (parameterOpen.ι ≫ structureMap)

def evalPoint (t : ℂ) : Base ⟶ ALine := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))

lemma eval_mem (t : ℂ) (q : Polynomial ℂ) (x : Base) :
    evalPoint t x ∈ PrimeSpectrum.basicOpen q ↔ q.eval t ≠ 0 := by
  have ex : x = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [ex]
  change Polynomial.evalRingHom t q ∉ (⊥ : Ideal ℂ) ↔ _
  rw [Ideal.mem_bot]
  rfl

def atGood (t : ℂ) (ht : Good t) : Pt parameterSpace := by
  have h : range (evalPoint t) ⊆ range parameterOpen.ι := by
    rw [parameterOpen.range_ι]
    rintro _ ⟨x,rfl⟩
    exact (eval_mem t excluded x).mpr ((away_iff t).mpr ht)
  refine ⟨IsOpenImmersion.lift parameterOpen.ι (evalPoint t) h, ?_⟩
  change _ ≫ (parameterOpen.ι ≫ structureMap) = _
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  unfold evalPoint structureMap
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext z
  exact Polynomial.eval_C

lemma atGood_comp {t : ℂ} (ht : Good t) : (atGood t ht).mor ≫ parameterOpen.ι = evalPoint t :=
  IsOpenImmersion.lift_fac _ _ _

lemma good_third : Good (1/3 : ℂ) := by norm_num [Good]

theorem parameter_smooth : Smooth parameterSpace.hom := by
  have h : Smooth structureMap := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℂ (Polynomial ℂ) from ⟨inferInstance,inferInstance⟩)
  change Smooth (parameterOpen.ι ≫ structureMap)
  infer_instance

theorem parameter_variety : Variety parameterSpace := by
  have : Nonempty parameterSpace.left := ⟨(atGood _ good_third).mor (⊥ : PrimeSpectrum ℂ)⟩
  have : IsAffine parameterSpace.left := IsAffineOpen.Spec_basicOpen
    (R := CommRingCat.of (Polynomial ℂ)) excluded
  have : Smooth parameterSpace.hom := parameter_smooth
  refine ⟨isIntegral_of_isOpenImmersion parameterOpen.ι, ?_, ?_, inferInstance⟩
  · change IsSeparated (parameterOpen.ι ≫ structureMap)
    infer_instance
  · change QuasiCompact (parameterOpen.ι ≫ structureMap)
    infer_instance

theorem cofinite_param (U : Set (Pt parameterSpace)) (hne : U.Nonempty) (ho : ZariskiOpen U) :
    {t | ∃ ht : Good t, atGood t ht ∈ U}ᶜ.Finite := by
  classical
  obtain ⟨W,rfl⟩ := ho
  obtain ⟨s,t,ht⟩ := hne
  let i : W.toScheme ⟶ ALine := W.ι ≫ parameterOpen.ι
  let b : Base := (⊥ : PrimeSpectrum ℂ)
  have h : i (t b) ∈ range i := ⟨_,rfl⟩
  obtain ⟨_,⟨_,⟨q,rfl⟩,rfl⟩,hq,hsub⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    h i.isOpenEmbedding.isOpen_range
  have hq0 : q ≠ 0 := by
    intro e
    exact (PrimeSpectrum.mem_basicOpen q _).mp hq (by rw [e];exact Ideal.zero_mem _)
  have hD : excluded ≠ 0 := fun e => (away_iff _).mpr good_third (by rw [e];simp)
  refine ((Polynomial.finite_setOfPred_isRoot hD).union
    (Polynomial.finite_setOfPred_isRoot hq0)).subset ?_
  intro a ha
  by_contra hbad
  have ha' := not_or.mp hbad
  have hgood := (away_iff a).mp ha'.1
  have hl : range (evalPoint a) ⊆ range i := by
    rintro _ ⟨x,rfl⟩
    exact hsub ((eval_mem a q x).mpr ha'.2)
  apply ha
  refine ⟨hgood, IsOpenImmersion.lift i _ hl, ?_⟩
  rw [← cancel_mono parameterOpen.ι, Category.assoc]
  change IsOpenImmersion.lift i _ hl ≫ i = (atGood a hgood).mor ≫ _
  rw [IsOpenImmersion.lift_fac, atGood_comp]

end Parameter

end OMA.CycleTest
namespace OMA.CycleTest
open Set
section Normality
open scoped nonZeroDivisors

private lemma divide_integral {B L : Type} [CommRing B] [IsDomain B] [Field L]
    [Algebra B L] [IsFractionRing B L] {d : B}
    (hd : (Ideal.span {d}).IsRadical) {x : L} (hx : _root_.IsIntegral B x)
    {b : B} (hb : x * algebraMap B L d = algebraMap B L b) : d ∣ b := by
  let C := integralClosure B L
  rw [← Ideal.mem_span_singleton]
  apply hd
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP,hprim⟩
  obtain ⟨Q,_,_,hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal C) (by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
      (FaithfulSMul.algebraMap_injective B C)]
    exact bot_le)
  have hmem : algebraMap B C d ∈ Q := by
    rw [← Ideal.mem_comap, hQ]
    exact hP (Ideal.subset_span (Set.mem_singleton d))
  have he : algebraMap B C b = (⟨x,hx⟩ : C) * algebraMap B C d := Subtype.ext hb.symm
  rw [← hQ, Ideal.mem_comap, he]
  exact Q.mul_mem_left _ hmem

lemma normal_of_away {B : Type} [CommRing B] [IsDomain B] {d : B}
    (hn : d ≠ 0) (hd : (Ideal.span {d}).IsRadical)
    (h : IsIntegrallyClosed (Localization.Away d)) : IsIntegrallyClosed B := by
  let L := FractionRing B
  let S := Localization.Away d
  let g : S →+* L := IsLocalization.map L (T := B⁰) (RingHom.id B)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  let := g.toAlgebra
  have : IsScalarTower B S L := IsScalarTower.of_algebraMap_eq fun b =>
    (IsLocalization.map_eq (S := S) (Q := L) (T := B⁰) (g := RingHom.id B)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hn) b).symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers d) S L
  apply (isIntegrallyClosed_iff L).mpr
  intro x hx
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff L).mp h (hx.tower_top (A := S))
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj d y
  have hclear : ∃ b : B, x * algebraMap B L d ^ n = algebraMap B L b := by
    refine ⟨b,?_⟩
    have he := congrArg (algebraMap S L) hb
    rwa [map_mul,hy,map_pow,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply] at he
  clear b hb
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := hclear
    exact ⟨b,by simpa using hb.symm⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := hclear
    rw [pow_succ,← mul_assoc] at hb
    obtain ⟨c,rfl⟩ := divide_integral hd (hx.mul (isIntegral_algebraMap.pow n)) hb
    apply ih
    use c
    rw [mul_comm d c,map_mul] at hb
    exact mul_right_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hn) hb

end Normality

/- 先反演 xyz，再利用 (xyz) 是根理想，把整闭性传回整个齐次坐标环。 -/
namespace Cone
open MvPolynomial
open scoped nonZeroDivisors
variable {K : Type} [Field K]
abbrev A (K : Type) [Field K] := MvPolynomial (Fin 4) K
abbrev x (K : Type) [Field K] (i : Fin 4) : A K := X i
def D (K : Type) [Field K] := x K 0 * x K 1 * x K 2
def lin (a : K) : A K := X 0 - C a * X 1
def G (t : K) := lin t * lin t⁻¹ * lin 2 * lin (2⁻¹) + X 2 ^ 4
def eqn (t : K) : A K := D K * X 3 - G t
def kill (i : Fin 4) : A K →+* A K :=
  eval₂Hom (C : K →+* A K) (fun j => if j = i then 0 else X j)

@[simp] lemma kill_X (i j : Fin 4) : kill i (x K j) = if j = i then 0 else X j := by
  simp [kill,x]

@[simp] lemma kill_C (i : Fin 4) (a : K) : kill i (C a) = C a := by simp [kill]


lemma x_dvd (i : Fin 4) (p : A K) : X i ∣ p ↔ kill i p = 0 := by
  constructor
  · rintro ⟨q,rfl⟩
    simp [kill]
  · intro h
    suffices hh : X i ∣ p - kill i p by simpa [h] using hh
    clear h
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add ha hb
    | mul_X a j ha =>
      rw [map_mul,kill_X]
      by_cases h : j = i
      · simp [h]
      · rw [if_neg h,← sub_mul]
        exact dvd_mul_of_dvd_left ha _

lemma irrlin (a : K) : Irreducible (lin a) := by
  have h : (0 : Fin 4) ∉ (C (-a) * x K 1).vars := fun he =>
    (by simpa [x] using (vars_mul _ _ he))
  have he := irreducible_mul_X_add (1 : A K) (C (-a) * X 1) 0 one_ne_zero
    (by simp) h isRelPrime_one_left
  simpa [lin,sub_eq_add_neg] using he

lemma rellin (a b : K) (h : a ≠ b) : IsRelPrime (lin a) (lin b) := by
  apply (irrlin a).isRelPrime_iff_not_dvd.mpr
  intro he
  have hd := map_dvd (eval ![a,1,0,0]) he
  simp [lin,sub_eq_zero,h] at hd

lemma relx (i j : Fin 4) (h : i ≠ j) : IsRelPrime (x K i) (x K j) := by
  apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rw [x_dvd,kill_X,if_neg h.symm]
  exact X_ne_zero _

variable [CharZero K]
lemma sf_sum (i j : Fin 4) (h : i ≠ j) : Squarefree (x K i ^ 4 + x K j ^ 4) := by
  have h4 : IsUnit (4 : A K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (4:K) ≠ 0)).map (C : K →+* A K)
  intro a ha
  have hd (k : Fin 4) : a ∣ pderiv k (x K i ^ 4 + x K j ^ 4) := by
    obtain ⟨b,hb⟩ := ha
    rw [hb,pderiv_mul,pderiv_mul,add_mul]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h' (i j : Fin 4) (h : i ≠ j) : pderiv i (x K i ^ 4 + x K j ^ 4) = 4 * X i ^ 3 := by
    simp [map_add,x,pderiv_X_of_ne h.symm]
  have hi := hd i
  have hj := hd j
  rw [h' i j h,h4.dvd_mul_left] at hi
  rw [add_comm,h' j i h.symm,h4.dvd_mul_left] at hj
  exact ((relx (K := K) i j h).pow (m := 3) (n := 3)) hi hj

lemma sf_lin {t : K} (ht : Good t) : Squarefree (lin t * lin t⁻¹ * lin 2 * lin (2⁻¹)) := by
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := ht
  have h6 : (2:K) ≠ 2⁻¹ := by norm_num
  have s (a : K) := (irrlin a).squarefree
  exact squarefree_mul_iff.mpr ⟨((rellin _ _ h3).mul_left (rellin _ _ h5)).mul_left
    (rellin _ _ h6),squarefree_mul_iff.mpr ⟨(rellin _ _ h2).mul_left (rellin _ _ h4),
      squarefree_mul_iff.mpr ⟨rellin _ _ h1,s _,s _⟩,s _⟩,s _⟩

lemma cut0 {t : K} (ht : Good t) : kill 0 (G t) = X 1 ^ 4 + X 2 ^ 4 := by
  have h := ht.1
  have ht' : (C t : A K) * C t⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h,map_one]
  have h2 : (C (2:K) : A K) * C (2⁻¹:K) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  simp only [G,lin,map_add,map_pow,map_mul,map_sub,kill_C,kill_X]
  simp only [show (2:Fin 4) ≠ 0 by decide,one_ne_zero,if_true,if_false]
  linear_combination (C (2:K) * C (2⁻¹:K) * X 1 ^ 4) * ht' + (X 1 ^ 4) * h2

omit [CharZero K] in lemma cut1 (t : K) : kill 1 (G t) = X 0 ^ 4 + X 2 ^ 4 := by
  simp only [G,lin,map_add,map_pow,map_mul,map_sub,kill_C,kill_X]
  simp only [show (2:Fin 4) ≠ 1 by decide,zero_ne_one,if_true,if_false,mul_zero,sub_zero]
  ring

omit [CharZero K] in lemma cut2 (t : K) : kill 2 (G t) = lin t * lin t⁻¹ * lin 2 * lin (2⁻¹) := by
  simp only [G,lin,map_add,map_pow,map_mul,map_sub,kill_C,kill_X]
  simp only [show (0:Fin 4) ≠ 2 by decide,show (1:Fin 4) ≠ 2 by decide,if_true,if_false,
    add_zero,zero_pow (by decide : 4 ≠ 0)]

lemma sf_cut {t : K} (ht : Good t) {i : Fin 4} (hi : i ≠ 3) : Squarefree (kill i (G t)) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl
  · rw [cut0 ht]; exact sf_sum _ _ (by decide)
  · rw [cut1]; exact sf_sum _ _ (by decide)
  · rw [cut2]; exact sf_lin ht


omit [CharZero K] in lemma D_ne : D K ≠ 0 := by simp [D,x,X_ne_zero]

lemma relD {t : K} (ht : Good t) : IsRelPrime (D K) (G t) := by
  have h (i : Fin 4) (hi : i ≠ 3) : IsRelPrime (x K i) (G t) := by
    apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
    rw [x_dvd]
    exact (sf_cut ht hi).ne_zero
  exact ((h 0 (by decide)).mul_left (h 1 (by decide))).mul_left (h 2 (by decide))

lemma prime_eqn {t : K} (ht : Good t) : Prime (eqn t) := by
  have mul {a b : A K} (ha : 3 ∉ a.vars) (hb : 3 ∉ b.vars) : 3 ∉ (a*b).vars :=
    fun h => (Finset.mem_union.mp (vars_mul _ _ h)).elim ha hb
  have hx (i : Fin 4) (hi : (3 : Fin 4) ≠ i) : 3 ∉ (x K i).vars := by simp [x,hi]
  have h0 := hx 0 (by decide)
  have h1 := hx 1 (by decide)
  have h2 := hx 2 (by decide)
  have hl (s : K) : 3 ∉ (lin s).vars := fun h =>
    (Finset.mem_union.mp (vars_sub_subset _ h)).elim h0 (mul (by simp) h1)
  have hg : 3 ∉ (-(G t)).vars := by
    rw [vars_neg]
    exact fun h => (Finset.mem_union.mp (vars_add_subset _ _ h)).elim
      (mul (mul (mul (hl _) (hl _)) (hl _)) (hl _)) (fun h => h2 (vars_pow _ _ h))
  rw [eqn,sub_eq_add_neg]
  exact (irreducible_mul_X_add _ _ _ D_ne (mul (mul h0 h1) h2) hg
    (fun _ ha hb => relD ht ha (dvd_neg.mp hb))).prime

def I (t : K) : Ideal (A K) := Ideal.span {eqn t}
abbrev B (t : K) := A K ⧸ I t
abbrev q (t : K) := Ideal.Quotient.mk (I t)

lemma domain {t : K} (ht : Good t) : IsDomain (B t) := by
  have : (I t).IsPrime := (Ideal.span_singleton_prime (prime_eqn ht).ne_zero).mpr (prime_eqn ht)
  infer_instance

omit [CharZero K] in lemma kill_kill (i : Fin 4) (a : A K) : kill i (kill i a) = kill i a := by
  suffices hh : (kill i).comp (kill i) = (kill i : A K →+* A K) from DFunLike.congr_fun hh a
  apply MvPolynomial.ringHom_ext
  · intro c; simp
  · intro j; simp only [RingHom.comp_apply,kill_X]; split <;> simp_all only [map_zero,kill_X,if_false]

omit [CharZero K] in lemma step {t : K} {d p u v : A K} {i : Fin 4}
    (e : p = d*u + G t*v) (h : kill i (G t) ∣ kill i p)
    (hr : IsRelPrime (kill i (G t)) (kill i d)) :
    ∃ u' v', p = d * x K i * u' + G t * v' := by
  rw [e,map_add,map_mul,map_mul] at h
  obtain ⟨a,ha⟩ := hr.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right _ _)).mp h)
  have hd : x K i ∣ u - G t * kill i a := by
    have he := congrArg (kill i) ha
    rw [map_mul,kill_kill,kill_kill] at he
    rw [x_dvd,map_sub,map_mul,kill_kill,← he,sub_self]
  obtain ⟨u',hu⟩ := hd
  exact ⟨u',v+d*kill i a,by rw [e]; linear_combination d * hu⟩

lemma radical {t : K} (ht : Good t) : IsRadical (q t (D K)) := by
  intro n b hb
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a,ha⟩ := hb
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : eqn t ∣ p^n - D K*v := by
    rw [← Ideal.mem_span_singleton]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_pow,map_mul,sub_eq_zero]
    exact ha
  obtain ⟨w,hw⟩ := h
  have hd (i : Fin 4) (hi : i ≠ 3) : kill i (G t) ∣ kill i p := by
    apply (sf_cut ht hi).isRadical n
    have hD : kill i (D K) = 0 := by
      have hh : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hh with rfl | rfl | rfl <;> simp [D,kill,x]
    have he := congrArg (kill i) hw
    simp only [eqn,map_sub,map_pow,map_mul,hD,zero_mul,sub_zero,zero_sub,neg_mul] at he
    exact ⟨-kill i w, by rw [mul_neg,he]⟩
  have step0 := step (d := 1) (u := p) (v := 0) (by simp) (hd 0 (by decide))
    (by rw [map_one]; exact isRelPrime_one_right)
  obtain ⟨u₁,v₁,e₁⟩ := step0
  rw [one_mul] at e₁
  obtain ⟨u₂,v₂,e₂⟩ := step e₁ (hd 1 (by decide)) (by
    rw [cut1,kill_X,if_neg (by decide : (0:Fin 4) ≠ 1)]
    apply IsRelPrime.symm
    apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
    rw [x_dvd,map_add,map_pow,map_pow,kill_X,kill_X,if_pos rfl,if_neg (by decide : (2:Fin 4) ≠ 0)]
    simp [X_ne_zero])
  obtain ⟨u₃,v₃,e₃⟩ := step e₂ (hd 2 (by decide)) (by
    rw [map_mul,kill_X,kill_X,if_neg (by decide : (0:Fin 4) ≠ 2),if_neg (by decide : (1:Fin 4) ≠ 2)]
    have he : kill 2 (G t) = G t - X 2 ^ 4 := by rw [cut2,G,add_sub_cancel_right]
    rw [he]
    apply IsRelPrime.symm
    apply IsRelPrime.mul_left <;> apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr <;>
      rw [x_dvd,map_sub,map_pow,kill_X]
    · rw [cut0 ht,if_neg (by decide : (2 : Fin 4) ≠ 0),add_sub_cancel_right]
      exact pow_ne_zero _ (X_ne_zero _)
    · rw [cut1,if_neg (by decide : (2 : Fin 4) ≠ 1),add_sub_cancel_right]
      exact pow_ne_zero _ (X_ne_zero _))
  have hh : q t (eqn t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [eqn,map_sub,map_mul,sub_eq_zero] at hh
  use q t u₃ + q t (X 3) * q t v₃
  change q t p = _
  rw [show p = D K*u₃ + G t*v₃ from e₃,map_add,map_mul,map_mul,← hh,mul_add,mul_assoc]


lemma normal_retract {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] (i : R →+* S) (r : S →+* R) (hr : ∀ a : R, r (i a) = a) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  have hi : Function.Injective i := Function.LeftInverse.injective hr
  have : IsDomain R := hi.isDomain i
  refine ⟨this,(isIntegrallyClosed_iff (FractionRing R)).mpr ?_⟩
  intro a ha
  let k := (algebraMap S (FractionRing S)).comp i
  have hk : Function.Injective k := (IsFractionRing.injective S _).comp hi
  let f : FractionRing R →+* FractionRing S := IsFractionRing.lift hk
  have hf (x : R) : f (algebraMap R _ x) = algebraMap S _ (i x) :=
    IsFractionRing.lift_algebraMap hk x
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff (FractionRing S)).mp
    (inferInstance : IsIntegrallyClosed S)
    (_root_.IsIntegral.map_of_comp_eq i f (RingHom.ext fun x => (hf x).symm) ha)
  obtain ⟨u,v,hv,e⟩ := IsFractionRing.div_surjective R a
  have hv' : algebraMap R (FractionRing R) v ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.ne_zero hv)
  have h : y * i v = i u := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul,hy,← hf,← hf,← map_mul,← e,div_mul_cancel₀ _ hv']
  use r y
  rw [← e,eq_div_iff hv',← map_mul]
  apply congrArg
  simpa only [map_mul,hr] using congrArg r h

omit [CharZero K] in
lemma x_ne (t : K) (i : Fin 4) : q t (X i) ≠ 0 := by
  intro h
  obtain ⟨u,hu⟩ : eqn t ∣ X i := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hh (g : Fin 4 → K) (he : eval g (eqn t) = 0) : g i = 0 := by
    simpa only [eval_X,map_mul,he,zero_mul] using congrArg (eval g) hu
  by_cases hi : i = 3
  · subst i
    exact one_ne_zero (hh ![0,0,0,1] (by simp [eqn,G,lin,D,x]))
  let g : Fin 4 → K := ![1,1,1,eval ![1,1,1,0] (G t)]
  have he : eval g (eqn t) = 0 := by simp [eqn,D,x,G,lin,g]
  have h' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h' with rfl | rfl | rfl <;> exact one_ne_zero (hh g he)

abbrev L (K : Type) [Field K] := Localization.Away (D K)
abbrev al (K : Type) [Field K] := algebraMap (A K) (L K)
abbrev M (t : K) := Localization.Away (q t (D K))
abbrev bl (t : K) := algebraMap (B t) (M t)
open IsLocalization.Away

def replaceW (t : K) : A K →+* L K := eval₂Hom ((al K).comp C)
  (fun i => if i = 3 then al K (G t) * invSelf (D K) else al K (X i))

omit [CharZero K] in
lemma replaceW_X (t : K) (i : Fin 4) (hi : i ≠ 3) :
    replaceW t (X i) = al K (X i) := by simp [replaceW,hi]
omit [CharZero K] in
lemma replaceW_D (t : K) : replaceW t (D K) = al K (D K) := by
  simp only [D,x,map_mul,replaceW_X _ _ (by decide : (0:Fin 4) ≠ 3),
    replaceW_X _ _ (by decide : (1:Fin 4) ≠ 3),replaceW_X _ _ (by decide : (2:Fin 4) ≠ 3)]
omit [CharZero K] in
lemma replaceW_G (t : K) : replaceW t (G t) = al K (G t) := by
    simp only [G,lin,map_add,map_pow,map_mul,map_sub,replaceW,RingHom.comp_apply,
      eval₂Hom_C,eval₂Hom_X',if_neg (by decide : (0:Fin 4) ≠ 3),
      if_neg (by decide : (1:Fin 4) ≠ 3),if_neg (by decide : (2:Fin 4) ≠ 3)]

omit [CharZero K] in
lemma replaceW_eq (t : K) : replaceW t (eqn t) = 0 := by
  rw [eqn,map_sub,map_mul,replaceW_G,replaceW_D,sub_eq_zero,replaceW,eval₂Hom_X',if_pos rfl,
    mul_left_comm,mul_invSelf,mul_one]

def secB (t : K) : B t →+* L K := Ideal.Quotient.lift (I t) (replaceW t) (by
  intro a ha
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [map_mul,replaceW_eq,zero_mul])

omit [CharZero K] in
lemma normal_away (t : K) : IsIntegrallyClosed (M t) := by
  have : IsDomain (L K) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (D_ne (K := K)))
  have : IsIntegrallyClosed (L K) := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (D_ne (K := K)))
  have hd : IsUnit (secB t (q t (D K))) := by
    change IsUnit (replaceW t (D K))
    rw [replaceW_D]
    exact algebraMap_isUnit _
  let m : M t →+* L K := lift (q t (D K)) hd
  have he : IsUnit (((bl t).comp (q t)) (D K)) := algebraMap_isUnit (q t (D K))
  let r : L K →+* M t := lift (D K) he
  have hr (p : A K) : r (al K p) = bl t (q t p) := lift_eq _ he _
  refine (normal_retract m r (fun a => DFunLike.congr_fun
    (show r.comp m = RingHom.id _ from ?_) a)).2
  apply IsLocalization.ringHom_ext (Submonoid.powers (q t (D K)))
  apply Ideal.Quotient.ringHom_ext
  have hm (p : A K) : m (bl t (q t p)) = replaceW t p :=
    lift_eq _ hd _
  apply MvPolynomial.ringHom_ext
  · intro a
    change r (m (bl t (q t (C a)))) = bl t (q t (C a))
    rw [hm,replaceW,eval₂Hom_C,RingHom.comp_apply,hr]
  · intro i
    change r (m (bl t (q t (X i)))) = bl t (q t (X i))
    rw [hm]
    by_cases hi : i = 3
    · subst i
      have hq : q t (eqn t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [eqn,map_sub,map_mul,sub_eq_zero] at hq
      apply he.mul_left_cancel
      change bl t (q t (D K)) * _ = bl t (q t (D K)) * _
      rw [← map_mul,hq,← hr,← hr,← map_mul r]
      exact congrArg r (sub_eq_zero.mp (by
        simpa only [eqn,map_sub,map_mul,replaceW_D t,replaceW_G] using replaceW_eq t))
    · rw [replaceW_X t i hi,hr]

theorem normal {t : K} (ht : Good t) : IsIntegrallyClosed (B t) := by
  have := domain ht
  apply normal_of_away _ (isRadical_iff_span_singleton.mp (radical ht)) (normal_away t)
  rw [D,map_mul,map_mul]
  exact mul_ne_zero (mul_ne_zero (x_ne _ _) (x_ne _ _)) (x_ne _ _)
end Cone


local instance homogeneousGrading (J T : Type) [CommRing T] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule J T) :=
  MvPolynomial.gradedAlgebra (σ := J) (R := T)

namespace PChart
open MvPolynomial HomogeneousLocalization
variable {J T S : Type} [CommRing T] [CommRing S]
abbrev gr (J T : Type) [CommRing T] := homogeneousSubmodule J T
abbrev P (J T : Type) [CommRing T] := Proj (gr J T)
abbrev RC (T : Type) [CommRing T] (i : J) := Away (gr J T) (X i)
abbrev LC (T : Type) [CommRing T] (i : J) := Localization.Away (X i : MvPolynomial J T)
lemma hxv (T : Type) [CommRing T] (i : J) : X i ∈ gr J T 1 := isHomogeneous_X T i
def ι (T : Type) [CommRing T] (i : J) : Spec (CommRingCat.of (RC T i)) ⟶ P J T :=
  Proj.awayι (gr J T) _ (hxv T i) (by decide)
instance (i : J) : IsOpenImmersion (ι T i) := by unfold ι; infer_instance

def c0 (J : Type) (T : Type) [CommRing T] : T →+* gr J T 0 :=
  (GradedRing.projZeroRingHom' (gr J T)).comp MvPolynomial.C

lemma c0_val (a : T) : (c0 J T a).val = C a := by
  let c : gr J T 0 := ⟨C a,isHomogeneous_C _ _⟩
  exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe (gr J T) c)

def proj (J T : Type) [CommRing T] : P J T ⟶ Spec (CommRingCat.of T) :=
  Proj.toSpecZero (gr J T) ≫ Spec.map (CommRingCat.ofHom (c0 J T))

def coef (T : Type) [CommRing T] (i : J) : T →+* RC T i :=
  (fromZeroRingHom (gr J T) _).comp (c0 J T)

lemma i_proj (i : J) : ι T i ≫ proj J T = Spec.map (CommRingCat.ofHom (coef T i)) := by
  rw [ι,proj,← Category.assoc,Proj.awayι_toSpecZero,← Spec.map_comp]
  rfl

lemma cover (J T : Type) [CommRing T] : ⨆ i : J, (ι T i).opensRange = ⊤ := by
  simp only [ι,Proj.opensRange_awayι]
  apply Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1,hxv T i⟩)
  refine eq_top_iff.mpr fun p htop => ?_
  clear htop
  induction p using MvPolynomial.induction_on with
  | C a => exact (c0_val (J := J) a) ▸
      (Algebra.adjoin (gr J T 0) (Set.range (X : J → MvPolynomial J T))).algebraMap_mem (c0 J T a)
  | add _ _ h k => exact add_mem h k
  | mul_X _ i h => exact mul_mem h (Algebra.subset_adjoin (Set.mem_range_self i))

def ratio (T : Type) [CommRing T] (i j : J) : RC T i :=
  Away.mk (gr J T) (hxv T i) 1 (X j)
    (by rw [one_smul]; exact isHomogeneous_X _ _)

def affine (T : Type) [CommRing T] (i : J) : MvPolynomial J T →+* RC T i :=
  eval₂Hom (coef T i) (ratio T i)

lemma rescale {p : MvPolynomial J T} {n : ℕ} (hp : IsHomogeneous p n)
    (f g : MvPolynomial J T →+* S) (a : S)
    (h : ∀ t, f (C t) = g (C t)) (hx : ∀ j, f (X j) = a * g (X j)) :
    f p = a^n * g p := by
  have ef (e : MvPolynomial J T →+* S) :
      e = eval₂Hom (e.comp C) (fun j => e (X j)) :=
    MvPolynomial.ringHom_ext (by simp) (by simp)
  rw [ef f,ef g]
  change eval₂ _ _ p = a^n * eval₂ _ _ p
  rw [eval₂_eq,eval₂_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  simp only [RingHom.comp_apply,h,hx,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support hd]
  ring

abbrev inc (T : Type) [CommRing T] (i : J) := algebraMap (RC T i) (LC T i)
abbrev loc (T : Type) [CommRing T] (i : J) := algebraMap (MvPolynomial J T) (LC T i)

lemma inc_coef (i : J) (a : T) : inc T i (coef T i a) = loc T i (C a) := by
  change loc T i (c0 J T a).val = _
  rw [c0_val]

lemma mk_mul (i : J) (n : ℕ) (p : MvPolynomial J T) (hp : p ∈ gr J T (n • (1:ℕ))) :
    inc T i (Away.mk (gr J T) (hxv T i) n p hp) * loc T i (X i)^n = loc T i p := by
  rw [← map_pow,inc,HomogeneousLocalization.algebraMap_apply,Away.val_mk,Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_spec _ _ _

lemma inc_ratio (i j : J) :
    inc T i (ratio T i j) * loc T i (X i) = loc T i (X j) := by
  simpa only [pow_one,ratio] using mk_mul i 1 (X j : MvPolynomial J T)
    (by rw [one_smul]; exact isHomogeneous_X _ _)

lemma affine_surjective (i : J) : Function.Surjective (affine T i) := by
  intro x
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective (gr J T) (hxv T i) x
  use p
  apply val_injective
  change inc T i (affine T i p) = inc T i (Away.mk (gr J T) (hxv T i) n p hp)
  apply ((IsLocalization.Away.algebraMap_isUnit (S := LC T i) (X i : MvPolynomial J T)).pow n).mul_right_cancel
  change inc T i (affine T i p) * loc T i (X i)^n = inc T i _ * loc T i (X i)^n
  rw [mk_mul,mul_comm]
  have hp' : IsHomogeneous p n := by rw [smul_eq_mul,mul_one] at hp; exact hp
  exact (rescale hp' (loc T i) ((inc T i).comp (affine T i)) (loc T i (X i))
    (fun t => by rw [RingHom.comp_apply,affine,eval₂Hom_C,inc_coef])
    (fun j => by rw [RingHom.comp_apply,affine,eval₂Hom_X',mul_comm,inc_ratio])).symm

lemma hom_ext {i : J} {f g : RC T i →+* S}
    (h : ∀ t, f (coef T i t) = g (coef T i t))
    (hx : ∀ j, f (ratio T i j) = g (ratio T i j)) : f = g := by
  have he : f.comp (affine T i) = g.comp (affine T i) := by
    apply MvPolynomial.ringHom_ext
    · intro t; simp only [RingHom.comp_apply,affine,eval₂Hom_C,h]
    · intro j; simp only [RingHom.comp_apply,affine,eval₂Hom_X',hx]
  ext x
  obtain ⟨p,rfl⟩ := affine_surjective i x
  exact DFunLike.congr_fun he p

lemma ratio_self (i : J) : ratio T i i = 1 := by
  apply val_injective
  change inc T i (ratio T i i) = inc T i 1
  rw [map_one]
  apply (IsLocalization.Away.algebraMap_isUnit (S := LC T i) (X i : MvPolynomial J T)).mul_right_cancel
  exact (inc_ratio i i).trans (one_mul _).symm


def value {x : MvPolynomial J T} (g : MvPolynomial J T →+* S)
    (h : IsUnit (g x)) : Away (gr J T) x →+* S :=
  (IsLocalization.Away.lift x h).comp
    (algebraMap (Away (gr J T) x) (Localization.Away x))

lemma value_coef (i : J) (g : MvPolynomial J T →+* S)
    (h : IsUnit (g (X i))) (a : T) : value g h (coef T i a) = g (C a) := by
  change IsLocalization.Away.lift (X i) h (inc T i (coef T i a)) = _
  rw [inc_coef]
  exact IsLocalization.Away.lift_eq _ _ _

lemma value_ratio (i : J) (g : MvPolynomial J T →+* S)
    (h : IsUnit (g (X i))) (j : J) : value g h (ratio T i j) * g (X i) = g (X j) := by
  have he := congrArg (IsLocalization.Away.lift (S := LC T i) (X i) h) (inc_ratio i j)
  rw [map_mul] at he
  simp only [loc,IsLocalization.Away.lift_eq] at he
  exact he

lemma value_away {x y z : MvPolynomial J T} (g : MvPolynomial J T →+* S)
    (h : IsUnit (g x)) (hz : IsUnit (g z)) {n : ℕ} (hy : y ∈ gr J T n) (e : z = x*y) :
    (value g hz).comp (awayMap (gr J T) hy e) = value g h := by
  ext a
  simp only [value,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_awayMap]
  rw [← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (Submonoid.powers x)
  apply RingHom.ext; intro p
  simp [Localization.awayLift,IsLocalization.Away.lift_eq]

def point (i : J) (g : MvPolynomial J T →+* S) (h : IsUnit (g (X i))) :
    Spec (CommRingCat.of S) ⟶ P J T :=
  Spec.map (CommRingCat.ofHom (value g h)) ≫ ι T i

lemma point_change {i j : J} (g : MvPolynomial J T →+* S)
    (hi : IsUnit (g (X i))) (hj : IsUnit (g (X j))) : point i g hi = point j g hj := by
  have hz : IsUnit (g (X i * X j)) := by rw [map_mul]; exact hi.mul hj
  unfold point ι
  rw [← value_away g hi hz (hxv T j) rfl,
    ← value_away g hj hz (hxv T i) (mul_comm _ _),
    CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]

lemma point_proj (i : J) (g : MvPolynomial J T →+* S) (h : IsUnit (g (X i))) :
    point i g h ≫ proj J T = Spec.map (CommRingCat.ofHom (g.comp C)) := by
  rw [point,Category.assoc,i_proj,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun e : T →+* S => Spec.map (CommRingCat.ofHom e))
    (RingHom.ext (value_coef i g h))

lemma value_mk {i : J} (g : MvPolynomial J T →+* S)
    (h : IsUnit (g (X i))) (n : ℕ) (p : MvPolynomial J T) (hp : p ∈ gr J T (n • (1:ℕ))) :
    value g h (Away.mk (gr J T) (hxv T i) n p hp) * g (X i)^n = g p := by
  have he := congrArg (IsLocalization.Away.lift (S := LC T i) (X i) h) (mk_mul i n p hp)
  simp only [map_mul,map_pow,loc,IsLocalization.Away.lift_eq] at he
  exact he

end PChart


namespace PChart
open CategoryTheory.Limits MvPolynomial HomogeneousLocalization
variable {J T S : Type} [CommRing T] [CommRing S]

lemma ratio_cross (T : Type) [CommRing T] (i j k : J) :
    awayMap (gr J T) (hxv T i) (mul_comm (X i) (X j)) (ratio T j k) *
    awayMap (gr J T) (hxv T j) (f := X i) rfl (ratio T i j) =
    awayMap (gr J T) (hxv T j) (f := X i) rfl (ratio T i k) := by
  let d := (X i * X j : MvPolynomial J T)
  let g := algebraMap (MvPolynomial J T) (Localization.Away d)
  have hd : IsUnit (g d) := IsLocalization.Away.algebraMap_isUnit _
  have hi : IsUnit (g (X i)) := isUnit_of_dvd_unit (map_dvd g (dvd_mul_right _ _)) hd
  have hj : IsUnit (g (X j)) := isUnit_of_dvd_unit (map_dvd g (dvd_mul_left _ _)) hd
  have hv (a : Away (gr J T) d) : value g hd a = a.val := by
    have h : IsLocalization.Away.lift (S := Localization.Away d) d hd = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      apply RingHom.ext; intro b; exact IsLocalization.Away.lift_eq (S := Localization.Away d) (g := g) d hd b
    rw [value,RingHom.comp_apply,h]; rfl
  apply val_injective
  rw [← hv,← hv,map_mul,← RingHom.comp_apply (value g hd),← RingHom.comp_apply (value g hd),← RingHom.comp_apply (value g hd),
    value_away g hj hd,value_away g hi hd]
  apply hi.mul_right_cancel
  rw [mul_assoc,value_ratio,value_ratio,value_ratio]

lemma overlap {i j : J} (f : RC T i →+* S) (g : RC T j →+* S)
    (he : Spec.map (CommRingCat.ofHom f) ≫ ι T i =
      Spec.map (CommRingCat.ofHom g) ≫ ι T j) (k : J) :
    g (ratio T j k) * f (ratio T i j) = f (ratio T i k) := by
  unfold ι at he
  let e := Proj.pullbackAwayιIso (gr J T) (hxv T i) (by decide)
    (hxv T j) (by decide) rfl
  let h := pullback.lift _ _ he ≫ e.hom
  let a := Spec.preimage h
  let m := awayMap (gr J T) (hxv T i) (mul_comm (X i) (X j))
  let n := awayMap (gr J T) (hxv T j) (f := X i) rfl
  have hm : a.hom.comp m = g := by
    have H : Spec.map (CommRingCat.ofHom m ≫ a) = Spec.map (CommRingCat.ofHom g) := by
      rw [Spec.map_comp,show Spec.map a = h from Spec.map_preimage _]
      unfold h e m
      rw [Category.assoc,Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right,pullback.lift_snd]
    exact congrArg (fun u => u.hom) (Spec.map_injective H)
  have hn : a.hom.comp n = f := by
    have H : Spec.map (CommRingCat.ofHom n ≫ a) = Spec.map (CommRingCat.ofHom f) := by
      rw [Spec.map_comp,show Spec.map a = h from Spec.map_preimage _]
      unfold h e n
      rw [Category.assoc,Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left,pullback.lift_fst]
    exact congrArg (fun u => u.hom) (Spec.map_injective H)
  have h' := congrArg a.hom (ratio_cross T i j k)
  rw [map_mul] at h'
  rw [← hm,← hn]
  exact h'
end PChart


namespace PChart
open MvPolynomial
variable {J R A B L : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing L]

lemma point_comp (i : J) (f : MvPolynomial J R →+* A) (hi : IsUnit (f (X i))) (a : A →+* L) :
    Spec.map (CommRingCat.ofHom a) ≫ point i f hi =
      point i (a.comp f) (hi.map a) := by
  rw [point,point,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have he : a.comp (value f hi) = value (a.comp f) (hi.map a) := by
    apply PChart.hom_ext
    · intro t; rw [RingHom.comp_apply,value_coef,value_coef]; rfl
    · intro j
      apply (show IsUnit ((a.comp f) (X i)) from hi.map a).mul_right_cancel
      rw [value_ratio,RingHom.comp_apply,RingHom.comp_apply,← map_mul,value_ratio]; rfl
  rw [he]

lemma point_scale {i j : J} {f g : MvPolynomial J R →+* L}
    (hi : IsUnit (f (X i))) (hj : IsUnit (g (X j))) (hc : ∀ a, f (C a) = g (C a))
    {u : L} (hv : ∀ k, f (X k) = g (X k) * u) : point i f hi = point j g hj := by
  have hg : IsUnit (g (X i)) :=
    isUnit_of_dvd_unit (show g (X i) ∣ f (X i) from ⟨u,hv _⟩) hi
  rw [← point_change g hg hj]
  have e : value f hi = value g hg := by
    apply PChart.hom_ext
    · intro a; rw [value_coef,value_coef,hc]
    · intro k; apply hi.mul_right_cancel
      rw [value_ratio,hv i,← mul_assoc,value_ratio,hv k]
  rw [point,point,e]

end PChart

section Family

abbrev R := Polynomial ℂ
abbrev A := MvPolynomial (Fin 4) R
abbrev Gr := MvPolynomial.homogeneousSubmodule (Fin 4) R
abbrev P3 := Proj Gr

def constHom : R →+* Gr 0 := (GradedRing.projZeroRingHom' Gr).comp MvPolynomial.C

lemma constHom_apply (x : R) : (constHom x).val = MvPolynomial.C x := by
  let c : Gr 0 := ⟨MvPolynomial.C x, MvPolynomial.isHomogeneous_C _ _⟩
  exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe Gr c)

lemma constHom_bijective : Function.Bijective constHom := by
  constructor
  · intro x y e
    apply MvPolynomial.C_injective (Fin 4) R
    rw [← constHom_apply, ← constHom_apply, e]
  · intro a
    refine ⟨MvPolynomial.coeff 0 a.val, Subtype.ext ?_⟩
    rw [constHom_apply, ← MvPolynomial.homogeneousComponent_zero]
    exact MvPolynomial.homogeneousComponent_eq_self a.property

abbrev incl0 : CommRingCat.of R ⟶ CommRingCat.of (Gr 0) := CommRingCat.ofHom constHom

def pi3 : P3 ⟶ ALine := Proj.toSpecZero Gr ≫ Spec.map (incl0)

lemma proper_pi3 : IsProper pi3 := by
  have : Algebra.FiniteType (Gr 0) A := by
    classical
    let v := Finset.univ.image (MvPolynomial.X : Fin 4 → A)
    refine ⟨v, eq_top_iff.mpr fun p hp => ?_⟩
    clear hp
    induction p using MvPolynomial.induction_on with
    | C x => exact (constHom_apply x) ▸
        (Algebra.adjoin (Gr 0) (v : Set A)).algebraMap_mem (constHom x)
    | add _ _ h k => exact add_mem h k
    | mul_X _ i h =>
      exact mul_mem h (Algebra.subset_adjoin (show MvPolynomial.X i ∈ v by simp [v]))
  have : IsIso (incl0) :=
    (ConcreteCategory.isIso_iff_bijective (incl0)).mpr constHom_bijective
  unfold pi3
  infer_instance

lemma image_integral {Y T : Scheme} [IsIntegral T] (g : T ⟶ Y) [QuasiCompact g] :
    IsIntegral g.image := by
  constructor
  · exact ⟨g.toImage (Classical.arbitrary T)⟩
  intro U hU
  obtain ⟨p,hp⟩ := g.toImage.denseRange.exists_mem_open U.isOpen (by simpa using hU)
  have : Nonempty (g.toImage ⁻¹ᵁ U) := ⟨⟨p,hp⟩⟩
  have hi : Function.Injective (g.toImage.app U) :=
    TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
      (F := g.image.sheaf) g.toImage.c U (fun x _ => g.stalkFunctor_toImage_injective x)
  exact Function.Injective.isDomain (g.toImage.app U).hom hi

private lemma on_affine_charts {X Y : Scheme.{0}} [IsAffine Y]
    (P : MorphismProperty Scheme.{0}) {Q} [HasRingHomProperty P Q]
    (f : X ⟶ Y) (c : X.AffineOpenCover) (h : ∀ i, P (c.f i ≫ f)) : P f := by
  have : ∀ i, IsAffine (c.openCover.X i) := fun i => inferInstanceAs (IsAffine (Spec (c.X i)))
  apply HasRingHomProperty.of_source_openCover (P := P) c.openCover
  intro i
  exact (HasRingHomProperty.iff_of_isAffine (P := P) (f := c.openCover.f i ≫ f)).mp (h i)

lemma flat_to_line {Y : Scheme} [IsIntegral Y] (g : Y ⟶ ALine) [IsDominant g] :
    Flat g := by
  apply on_affine_charts @Flat g Y.affineOpenCover
  intro i
  let B := Y.affineOpenCover.X i
  let h : Spec B ⟶ Y := Y.affineOpenCover.f i
  let e := Spec.preimage (h ≫ g)
  change Flat (h ≫ g)
  rw [← Spec.map_preimage (h ≫ g), Flat.SpecMap_iff]
  change e.hom.Flat
  let := e.hom.toAlgebra
  rw [← e.hom.algebraMap_toAlgebra, RingHom.flat_algebraMap_iff]
  rcases subsingleton_or_nontrivial B with ht | ht
  · have : Module.Free R B := Module.Free.of_subsingleton R B
    exact inferInstanceAs (Module.Flat R B)
  have hh : IsDominant h := ⟨h.isOpenEmbedding.isOpen_range.dense (range_nonempty _)⟩
  have hb : IsIntegral (Spec B) := isIntegral_of_isOpenImmersion h
  have hd : IsDominant (Spec.map e) := by
    unfold e
    rw [Spec.map_preimage]
    infer_instance
  have hi : Function.Injective e.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have hk := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical e.hom).mp
      (Spec.map e).denseRange
    simpa using hk
  have hd' : IsDomain B := (affine_isIntegral_iff _).mp hb
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  exact inferInstanceAs (Module.Flat R B)

abbrev K₀ := FractionRing A
abbrev η := Spec (CommRingCat.of K₀)
def scalar : R →+* K₀ := (algebraMap A K₀).comp MvPolynomial.C

lemma scalar_inj : Function.Injective scalar :=
  (IsFractionRing.injective A K₀).comp (MvPolynomial.C_injective _ _)

namespace Generic
open MvPolynomial
open PChart
def N {T : Type} [CommRing T] (t x y z : T) :=
  (x-t*y)*(t*x-y)*(x-2*y)*(2*x-y) + 2*t*z^4
def den {T : Type} [CommRing T] (t x y z : T) := 2*t*x*y*z
def H {T : Type} [CommRing T] (t x y z w : T) := den t x y z * w - N t x y z
abbrev u : A := C Polynomial.X
def d : A := den u (X 0) (X 1) (X 2)
def num : A := N u (X 0) (X 1) (X 2)
def p : A := H u (X 0) (X 1) (X 2) (X 3)
def v : Fin 4 → A := ![d * X 0,d * X 1,d * X 2,num]
def coords : A →+* A := eval₂Hom C v
def gp : A →+* K₀ := (algebraMap A K₀).comp coords

lemma d_ne : d ≠ 0 := by simp [d,den,u,X_ne_zero,Polynomial.X_ne_zero]
lemma num_ne : num ≠ 0 := by
  intro h
  have e := congrArg (eval ![(1:R),0,0,0]) h
  simp [num,N] at e

lemma v_ne (i : Fin 4) : v i ≠ 0 := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [v,d_ne,num_ne,X_ne_zero]

lemma unit (i : Fin 4) : IsUnit (gp (X i)) := by
  rw [isUnit_iff_ne_zero,gp,RingHom.comp_apply,coords,eval₂Hom_X']
  exact mt IsFractionRing.to_map_eq_zero_iff.mp (v_ne _)

lemma hom {T : Type} [CommRing T] (t a x y z w : T) :
    H t (a*x) (a*y) (a*z) (a*w) = a^4 * H t x y z w := by
  unfold H den N; ring

lemma map_p {T : Type} [CommRing T] (g : A →+* T) :
    g p = H (g u) (g (X 0)) (g (X 1)) (g (X 2)) (g (X 3)) := by
  simp [p,H,N,den,map_ofNat]

lemma gp_p : gp p = 0 := by
  suffices hh : coords p = 0 by simp [gp,hh]
  rw [map_p]
  simp only [coords,u,eval₂Hom_C,eval₂Hom_X',v,Matrix.cons_val_zero,Matrix.cons_val_one]
  change H u (d*X 0) (d*X 1) (d*X 2) num = 0
  unfold H den N d num
  unfold den N
  ring

abbrev ge (i : Fin 4) := value gp (unit i)
end Generic

def genericPoint : η ⟶ P3 := PChart.point 0 Generic.gp (Generic.unit 0)
def projection : genericPoint.image ⟶ ALine := genericPoint.imageι ≫ pi3

lemma generic_i (i : Fin 4) :
    genericPoint = Spec.map (CommRingCat.ofHom (Generic.ge i)) ≫ PChart.ι R i :=
  PChart.point_change _ _ _

lemma generic_comp : genericPoint ≫ pi3 = Spec.map (CommRingCat.ofHom scalar) := by
  have hc : Generic.gp.comp MvPolynomial.C = scalar := by
    apply RingHom.ext; intro r
    simp [Generic.gp,Generic.coords,scalar]
  change PChart.point 0 Generic.gp _ ≫ PChart.proj (Fin 4) R = _
  rw [PChart.point_proj,hc]

lemma proj_dom : IsDominant projection := by
  have h : IsDominant (genericPoint.toImage ≫ projection) := by
    rw [projection, ← Category.assoc, Scheme.Hom.toImage_imageι, generic_comp]
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical scalar).mpr
    rw [(RingHom.injective_iff_ker_eq_bot scalar).mp scalar_inj]
    exact bot_le
  exact IsDominant.of_comp genericPoint.toImage _

lemma proj_int : IsIntegral genericPoint.image := by
  have : QuasiCompact genericPoint := ⟨fun _ _ _ => Set.Subsingleton.isCompact
    Set.subsingleton_of_subsingleton⟩
  exact image_integral genericPoint

lemma proj_proper : IsProper projection := by
  have := proper_pi3
  unfold projection
  infer_instance

abbrev total : Space :=
  Over.mk ((projection ∣_ parameterOpen) ≫ parameterSpace.hom)

def family : total ⟶ parameterSpace := Over.homMk (projection ∣_ parameterOpen) rfl

lemma family_proper : IsProper family.left := by
  have := proj_proper
  exact inferInstanceAs (IsProper (projection ∣_ parameterOpen))

lemma family_flat : Flat family.left := by
  have := proj_int
  have := proj_dom
  have := flat_to_line projection
  exact inferInstanceAs (Flat (projection ∣_ parameterOpen))

lemma family_variety : Variety total := by
  have := proj_int
  have := proj_dom
  have := family_proper
  obtain ⟨_,hs,hq,hl⟩ := parameter_variety
  have hp : (parameterOpen : Set ALine).Nonempty :=
    ⟨_, (eval_mem _ excluded (⊥ : PrimeSpectrum ℂ)).mpr ((away_iff _).mpr good_third)⟩
  obtain ⟨x,hx⟩ := projection.denseRange.exists_mem_open parameterOpen.isOpen hp
  have : Nonempty total.left := ⟨⟨x,hx⟩⟩
  refine ⟨isIntegral_of_isOpenImmersion (projection ⁻¹ᵁ parameterOpen).ι, ?_⟩
  rw [← Over.w family]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end Family

namespace Generic
open CategoryTheory.Limits MvPolynomial PChart

lemma chart_aux {T L : Type} [CommRing T] [Field L] {Z : Scheme.{0}}
    {Y : Scheme.{0}} (m : Y ⟶ Z) [IsClosedImmersion m] [IsIntegral Y]
    (g : Spec (CommRingCat.of L) ⟶ Y) [IsDominant g]
    (j : Spec (CommRingCat.of T) ⟶ Z) [IsOpenImmersion j]
    (f : T →+* L) (e : g ≫ m = Spec.map (CommRingCat.ofHom f) ≫ j) :
    ∃ k : Spec (CommRingCat.of (T ⧸ RingHom.ker f)) ⟶ Y,
    IsOpenImmersion k ∧ Set.range k = m ⁻¹' Set.range j ∧
    k ≫ m = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker f))) ≫ j := by
  obtain ⟨I,iso,he⟩ := IsClosedImmersion.Spec_iff.mp
    (inferInstance : IsClosedImmersion (pullback.snd m j))
  let k := iso.inv ≫ pullback.fst m j
  have hk : k ≫ m = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ j := by
    unfold k; rw [Category.assoc,pullback.condition,he,Category.assoc,iso.inv_hom_id_assoc]
  let u := pullback.lift g (Spec.map (CommRingCat.ofHom f)) e ≫ iso.hom
  have hu : u ≫ k = g := by
    unfold u k
    rw [Category.assoc,iso.hom_inv_id_assoc]
    exact pullback.lift_fst _ _ _
  let l := Spec.preimage u
  have hl : Spec.map l = u := Spec.map_preimage _
  have hdom : IsDominant (Spec.map l ≫ k) := by rw [hl,hu]; infer_instance
  have : IsDominant (Spec.map l) := IsDominant.of_comp_of_isOpenImmersion _ k
  have : Nonempty (Spec (CommRingCat.of (T ⧸ I))) := ⟨u (⊥ : PrimeSpectrum L)⟩
  have : IsDomain (T ⧸ I) := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion k)
  have hinj : Function.Injective l.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical l.hom).mp
      (Spec.map l).denseRange
    simpa using h
  have hf : l.hom.comp (Ideal.Quotient.mk I) = f := by
    have eq : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ l) =
        Spec.map (CommRingCat.ofHom f) := by
      rw [Spec.map_comp,hl,← cancel_mono j,Category.assoc,← hk,← Category.assoc,hu,e]
    exact congrArg (fun a => a.hom) (Spec.map_injective eq)
  have hI : RingHom.ker f = I := by
    rw [← hf,RingHom.ker_comp_of_injective _ hinj,Ideal.mk_ker]
  rw [hI]
  refine ⟨k,inferInstance,?_,hk⟩
  change Set.range (pullback.fst m j ∘ iso.inv) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr iso.inv.surjective,Set.image_univ,
    IsOpenImmersion.range_pullbackFst]
  rfl

abbrev AC (i : Fin 4) := RC R i ⧸ RingHom.ker (ge i)
abbrev q (i : Fin 4) := Ideal.Quotient.mk (RingHom.ker (ge i))
abbrev base (i : Fin 4) := (q i).comp (coef R i)
abbrev y (i j : Fin 4) := q i (ratio R i j)

lemma chart (i : Fin 4) :
    ∃ k : Spec (CommRingCat.of (AC i)) ⟶ genericPoint.image,
    IsOpenImmersion k ∧ Set.range k = genericPoint.imageι ⁻¹' Set.range (ι R i) ∧
    k ≫ genericPoint.imageι = Spec.map (CommRingCat.ofHom (q i)) ≫ ι R i := by
  have := proj_int
  have : QuasiCompact genericPoint := ⟨fun _ _ _ => Set.Subsingleton.isCompact
    Set.subsingleton_of_subsingleton⟩
  exact chart_aux genericPoint.imageι genericPoint.toImage (ι R i) (ge i)
    (genericPoint.toImage_imageι.trans (generic_i i))

def j (i : Fin 4) := (chart i).choose
instance (i : Fin 4) : IsOpenImmersion (j i) := (chart i).choose_spec.1
lemma range_j (i : Fin 4) : Set.range (j i) = genericPoint.imageι ⁻¹' Set.range (ι R i) :=
  (chart i).choose_spec.2.1
lemma j_eq (i : Fin 4) : j i ≫ genericPoint.imageι =
    Spec.map (CommRingCat.ofHom (q i)) ≫ ι R i := (chart i).choose_spec.2.2
lemma j_base (i : Fin 4) : j i ≫ projection = Spec.map (CommRingCat.ofHom (base i)) := by
  change j i ≫ genericPoint.imageι ≫ proj (Fin 4) R = _
  rw [← Category.assoc,j_eq,Category.assoc,i_proj,← Spec.map_comp]
  rfl
lemma j_cover (a : genericPoint.image) : ∃ i, a ∈ Set.range (j i) := by
  have h : genericPoint.imageι a ∈ ⨆ i : Fin 4, (ι R i).opensRange := by rw [cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨i,by rw [range_j]; exact hi⟩


lemma g_eq (i : Fin 4) :
    H (base i Polynomial.X) (y i 0) (y i 1) (y i 2) (y i 3) = 0 := by
  let l := (ge i).kerLift
  apply (ge i).kerLift_injective
  change l _ = l 0
  have hy (j : Fin 4) : gp (X i) * l (y i j) = gp (X j) := by
    rw [mul_comm]
    exact value_ratio i gp (unit i) _
  have hb : l (base i Polynomial.X) = gp u := value_coef i gp (unit i) _
  have hh : H (gp u) (gp (X 0)) (gp (X 1)) (gp (X 2)) (gp (X 3)) = 0 :=
    (map_p gp).symm.trans gp_p
  simp only [H,N,den,map_mul,map_sub,map_add,map_pow,map_ofNat,map_zero,hb]
  apply ((unit i).pow 4).mul_left_cancel
  change gp (X i)^4 * H _ _ _ _ _ = _
  rw [← hom,hy,hy,hy,hy,hh,mul_zero]

lemma extAC {i : Fin 4} {T : Type} [CommRing T] {f g : AC i →+* T}
    (h : ∀ a, f (base i a) = g (base i a))
    (hx : ∀ j, f (y i j) = g (y i j)) : f = g :=
  Ideal.Quotient.ringHom_ext (PChart.hom_ext h hx)

lemma coord_change {T : Type} [CommRing T] (g : A →+* T) (hp : g p = 0)
    (j : Fin 4) : (g.comp coords) (X j) = g d * g (X j) := by
  rw [RingHom.comp_apply,coords,eval₂Hom_X']
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact map_mul g _ _
  · exact map_mul g _ _
  · exact map_mul g _ _
  · change g (d*X 3 - num) = 0 at hp
    rw [map_sub,map_mul,sub_eq_zero] at hp
    exact hp.symm

lemma descend {i : Fin 4} {T : Type} [CommRing T] [IsDomain T] (g : A →+* T)
    (hi : IsUnit (g (X i))) (hd : g d ≠ 0) (hp : g p = 0) :
    ∃ l : AC i →+* T, (∀ a, l (base i a) = g (C a)) ∧
      ∀ j, l (y i j) * g (X i) = g (X j) := by
  have h : ∀ z ∈ RingHom.ker (ge i), value g hi z = 0 := by
    intro z hz
    obtain ⟨n,s,hs,rfl⟩ := HomogeneousLocalization.Away.mk_surjective (gr (Fin 4) R) (hxv R i) z
    have he := value_mk gp (unit i) n s hs
    rw [show value gp (unit i) _ = 0 from hz,zero_mul] at he
    have hc : coords s = 0 := IsFractionRing.to_map_eq_zero_iff.mp he.symm
    have hn : IsHomogeneous s n := by rw [smul_eq_mul,mul_one] at hs; exact hs
    have hq := rescale hn (g.comp coords) g (g d)
      (fun a => by rw [RingHom.comp_apply,coords,eval₂Hom_C]) (coord_change g hp)
    rw [RingHom.comp_apply,hc,map_zero] at hq
    have hs0 := (mul_eq_zero.mp hq.symm).resolve_left (pow_ne_zero _ hd)
    apply (hi.pow n).mul_right_cancel
    rw [zero_mul,value_mk,hs0]
  exact ⟨Ideal.Quotient.lift _ _ h,value_coef i g hi,value_ratio i g hi⟩

variable {K : Type} [Field K] [CharZero K]

lemma H_cone {t : K} (ht : Good t) {L : Type} [CommRing L] (f : Cone.A K →+* L) :
    H (f (C t)) (f (X 0)) (f (X 1)) (f (X 2)) (f (X 3)) = 0 ↔ f (Cone.eqn t) = 0 := by
  have h0 : C t * C t⁻¹ = (1 : Cone.A K) := by rw [← map_mul,mul_inv_cancel₀ ht.1,map_one]
  have h2 : (2 : Cone.A K) * C (2⁻¹:K) = 1 := by
    rw [← map_ofNat (C : K →+* Cone.A K) 2,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  have e : H (C t) (X 0) (X 1) (X 2) (X 3) = C (2*t) * Cone.eqn t := by
    have e0 : (C t : Cone.A K) * (X 0 - C t⁻¹ * X 1) = C t * X 0 - X 1 := by
      rw [mul_sub,← mul_assoc,h0,one_mul]
    have e2 : (2 : Cone.A K) * (X 0 - C (2⁻¹:K) * X 1) = 2 * X 0 - X 1 := by
      rw [mul_sub,← mul_assoc,h2,one_mul]
    simp only [H,den,N,Cone.eqn,Cone.D,Cone.x,Cone.G,Cone.lin,map_mul,map_ofNat]
    rw [← e0,← e2]
    ring
  have hh := congrArg f e
  simp only [H,den,N,map_mul,map_add,map_sub,map_pow,map_ofNat] at hh
  have hu := ((isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num : (2:K) ≠ 0) ht.1)).map
    (C : K →+* Cone.A K)).map f
  have he : H (f (C t)) (f (X 0)) (f (X 1)) (f (X 2)) (f (X 3)) =
      f (C (2*t)) * f (Cone.eqn t) := by
    simpa only [H,den,N,map_mul,map_ofNat] using hh
  rw [he]; constructor
  · intro h; exact hu.mul_left_cancel (h.trans (mul_zero _).symm)
  · intro h; rw [h,mul_zero]

abbrev Loc (t : K) (i : Fin 4) := Localization.Away (Cone.q t (X i))
abbrev toLoc (t : K) (i : Fin 4) : Cone.A K →+* Loc t i :=
  (algebraMap (Cone.B t) _).comp (Cone.q t)
abbrev scal (t : K) (i : Fin 4) := (toLoc t i).comp C

omit [CharZero K] in lemma toLoc_unit (t : K) (i : Fin 4) : IsUnit (toLoc t i (X i)) :=
  IsLocalization.Away.algebraMap_isUnit (Cone.q t (X i))

lemma chart_toLoc (i : Fin 4) (s : R →+* K) (ht : Good (s Polynomial.X)) :
    let t := s Polynomial.X
    ∃ l : AC i →+* Loc t i, (∀ a, l (base i a) = scal t i (s a)) ∧
      ∀ j, l (y i j) * toLoc t i (X i) = toLoc t i (X j) := by
  let t := s Polynomial.X
  have := Cone.domain ht
  have hn := powers_le_nonZeroDivisors_of_noZeroDivisors (Cone.x_ne t i)
  have : IsDomain (Loc t i) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hn
  let g : A →+* Loc t i := (toLoc t i).comp (MvPolynomial.map s)
  have gx (j : Fin 4) : g (X j) = toLoc t i (X j) := by simp [g]
  have ga (a : R) : g (C a) = scal t i (s a) := by simp [g,scal]
  have gp' : g p = 0 := by
    rw [map_p,u,ga,gx,gx,gx,gx]
    apply (H_cone ht (toLoc t i)).mpr
    have he : Cone.q t (Cone.eqn t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [toLoc,RingHom.comp_apply,he,map_zero]
  have gd : g d ≠ 0 := by
    have h (j : Fin 4) : g (X j) ≠ 0 := by
      rw [gx,toLoc,RingHom.comp_apply,map_ne_zero_iff _ (IsLocalization.injective _ hn)]
      exact Cone.x_ne _ _
    rw [d,den,map_mul,map_mul,map_mul,← map_ofNat (C : R →+* A) 2]
    change g (C 2 * C Polynomial.X) * g (X 0) * g (X 1) * g (X 2) ≠ 0
    rw [← map_mul C,ga,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      ((map_ne_zero (scal t i)).mpr (mul_ne_zero (by norm_num) ht.1)) (h _)) (h _)) (h _)
  obtain ⟨l,hl,hx⟩ := descend (i := i) g (by rw [gx]; exact toLoc_unit _ i) gd gp'
  exact ⟨l,fun a => (hl a).trans (ga a),by simpa only [gx] using hx⟩

lemma loc_toChart {T : Type} [CommRing T] (i : Fin 4) (s : R →+* K)
    (ht : Good (s Polynomial.X)) (f : AC i →+* T) (k : K →+* T)
    (h : ∀ a, f (base i a) = k (s a)) :
    let t := s Polynomial.X
    ∃ r : Loc t i →+* T, (∀ a, r (scal t i a) = k a) ∧
      ∀ j, r (toLoc t i (X j)) = f (y i j) := by
  let t := s Polynomial.X
  let b := eval₂Hom k (fun j => f (y i j))
  have hb : b (Cone.eqn t) = 0 := by
    apply (H_cone ht b).mp
    have e := congrArg f (g_eq i)
    simp only [H,den,N,map_mul,map_add,map_sub,map_pow,map_ofNat,map_zero,h] at e
    simpa only [H,den,N,b,eval₂Hom_C,eval₂Hom_X'] using e
  let r₀ : Cone.B t →+* T := Ideal.Quotient.lift _ b (by
    intro x hx
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,hb,zero_mul])
  have hx (j : Fin 4) : r₀ (Cone.q t (X j)) = f (y i j) := eval₂Hom_X' _ _ _
  have hu : IsUnit (r₀ (Cone.q t (X i))) := by
    rw [hx,y,ratio_self,map_one,map_one]; exact isUnit_one
  let r : Loc t i →+* T := IsLocalization.Away.lift _ hu
  have hr (z : Cone.A K) : r (toLoc t i z) = b z := IsLocalization.Away.lift_eq _ hu _
  exact ⟨r,fun a => (hr _).trans (eval₂Hom_C _ _ _),fun j => (hr _).trans (hx j)⟩

abbrev Psh (i : Fin 4) (s : R →+* K) :=
  pushout (CommRingCat.ofHom (base i)) (CommRingCat.ofHom s)

lemma normal_pushout {A₁ A₂ A₃ L : Type} [CommRing A₁] [CommRing A₂] [CommRing A₃]
    [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    (a : A₁ →+* A₂) (b : A₁ →+* A₃) (l : A₂ →+* L) (c : A₃ →+* L)
    (hl : ∀ x, l (a x) = c (b x))
    (H : ∀ {T : Type} [CommRing T] (f : A₂ →+* T) (k : A₃ →+* T),
      (∀ x, f (a x) = k (b x)) → ∃ r : L →+* T, r.comp l = f ∧ r.comp c = k) :
    let P := pushout (CommRingCat.ofHom a) (CommRingCat.ofHom b)
    IsDomain P ∧ IsIntegrallyClosed P := by
  let A := CommRingCat.ofHom a
  let B := CommRingCat.ofHom b
  let f := (pushout.inl A B).hom
  let k := (pushout.inr A B).hom
  have he (x : A₁) : f (a x) = k (b x) :=
    ConcreteCategory.congr_hom (pushout.condition (f := A) (g := B)) x
  obtain ⟨r,hf,hk⟩ := H f k he
  let m : pushout A B ⟶ CommRingCat.of L := pushout.desc
    (CommRingCat.ofHom l) (CommRingCat.ofHom c) (CommRingCat.hom_ext (RingHom.ext hl))
  apply Cone.normal_retract m.hom r
  have h : m ≫ CommRingCat.ofHom r = 𝟙 (pushout A B) := by
    apply pushout.hom_ext
    · rw [← Category.assoc]; simp only [m,pushout.inl_desc,Category.comp_id]
      exact CommRingCat.hom_ext hf
    · rw [← Category.assoc]; simp only [m,pushout.inr_desc,Category.comp_id]
      exact CommRingCat.hom_ext hk
  exact fun x => ConcreteCategory.congr_hom h x


lemma push_normal (i : Fin 4) (s : R →+* K) (ht : Good (s Polynomial.X)) :
    IsDomain (Psh i s) ∧ IsIntegrallyClosed (Psh i s) := by
  let t := s Polynomial.X
  have := Cone.domain ht
  have := Cone.normal ht
  have hn := powers_le_nonZeroDivisors_of_noZeroDivisors (Cone.x_ne t i)
  have : IsDomain (Loc t i) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hn
  have : IsIntegrallyClosed (Loc t i) := isIntegrallyClosed_of_isLocalization _ _ hn
  obtain ⟨l,hl,hx⟩ := chart_toLoc i s ht
  apply normal_pushout (base i) s l (scal t i) hl
  intro T _ f k he
  obtain ⟨r,hr,hy⟩ := loc_toChart i s ht f k he
  have hf : r.comp l = f := by
    apply extAC
    · intro x; rw [RingHom.comp_apply,hl,hr,he]
    · intro j
      have e := congrArg r (hx j)
      rw [map_mul,hy,hy,show y i i = q i (ratio R i i) from rfl,ratio_self,map_one,map_one,mul_one] at e
      exact e
  exact ⟨r,hf,RingHom.ext hr⟩


lemma good_of_away (s : R →+* K) (h : s excluded ≠ 0) : Good (s Polynomial.X) := by
  simp only [excluded,map_mul,map_sub,map_add,map_one,map_ofNat,ne_eq,mul_eq_zero,
    not_or,sub_eq_zero,add_eq_zero_iff_eq_neg] at h
  obtain ⟨⟨⟨⟨h0,h1⟩,hm⟩,h2⟩,hd⟩ := h
  refine ⟨h0,fun e => ?_,h2,fun e => hd (by rw [e];norm_num),fun e => hd ?_,
    fun e => h2 (inv_injective e)⟩
  · have eq : (s Polynomial.X-1)*(s Polynomial.X+1) = 0 := by
      have he : s Polynomial.X*s Polynomial.X = 1 := by nth_rw 2 [e]; exact mul_inv_cancel₀ h0
      linear_combination he
    rcases mul_eq_zero.mp eq with h|h
    · exact h1 (sub_eq_zero.mp h)
    · exact hm (eq_neg_of_add_eq_zero_left h)
  · rw [← e,inv_mul_cancel₀ h0]

omit [CharZero K] in
lemma away (a : Spec (CommRingCat.of K) ⟶ parameterSpace.left) (s : R →+* K)
    (e : Spec.map (CommRingCat.ofHom s) = a ≫ parameterOpen.ι) : s excluded ≠ 0 := by
  let x := (⊥ : PrimeSpectrum K)
  have hx : Spec.map (CommRingCat.ofHom s) x ∈ parameterOpen := by
    rw [e]; exact (a x).property
  change s excluded ∉ (⊥ : Ideal K) at hx
  rwa [Ideal.mem_bot] at hx

lemma chart_stalk {T : CommRingCat.{0}} {Y : Scheme.{0}} (u : Spec T ⟶ Y)
    [IsOpenImmersion u] (h : IsDomain T ∧ IsIntegrallyClosed T) {x : Y} (hx : x ∈ Set.range u) :
    IsDomain (Y.presheaf.stalk x) ∧ IsIntegrallyClosed (Y.presheaf.stalk x) := by
  let U := u.opensRange
  have hU := isAffineOpen_opensRange u
  have : IsDomain T := h.1
  have : IsIntegrallyClosed T := h.2
  let e := ((Scheme.ΓSpecIso T).symm ≪≫ IsOpenImmersion.ΓIsoTop u).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Y,U) := e.symm.injective.isDomain e.symm
  have : IsIntegrallyClosed Γ(Y,U) := IsIntegrallyClosed.of_equiv e
  let := Y.presheaf.algebra_section_stalk (U := U) ⟨x,hx⟩
  have := hU.isLocalization_stalk ⟨x,hx⟩
  let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  exact ⟨IsLocalization.isDomain_of_atPrime _ P,
    isIntegrallyClosed_of_isLocalization _ P.primeCompl P.primeCompl_le_nonZeroDivisors⟩

lemma stalk_of_pullback {F Y Z W : Scheme.{0}} {T : CommRingCat.{0}}
    {a : F ⟶ Y} {b : F ⟶ Z} {c : Y ⟶ W} {d : Z ⟶ W}
    (h : IsPullback a b c d) {V : Scheme.{0}} (i : V ⟶ Y) [IsOpenImmersion i]
    {p : Spec T ⟶ V} {q : Spec T ⟶ Z} (h' : IsPullback p q (i ≫ c) d)
    (hn : IsDomain T ∧ IsIntegrallyClosed T) (x : F) (hx : a x ∈ Set.range i) :
    IsDomain (F.presheaf.stalk x) ∧ IsIntegrallyClosed (F.presheaf.stalk x) := by
  let e := (h'.of_bot' h).isoPullback
  apply chart_stalk (e.hom ≫ pullback.snd i a) hn
  change x ∈ Set.range (pullback.snd i a ∘ e.hom)
  rw [Set.range_comp,Set.range_eq_univ.mpr e.hom.surjective,Set.image_univ,
    IsOpenImmersion.range_pullbackSnd]
  exact hx

lemma normal_at {F : Scheme.{0}} {a : F ⟶ genericPoint.image} {b : F ⟶ Spec (CommRingCat.of K)}
    (s : R →+* K) (hs : s excluded ≠ 0)
    (h : IsPullback a b projection (Spec.map (CommRingCat.ofHom s))) (x : F) :
    IsDomain (F.presheaf.stalk x) ∧ IsIntegrallyClosed (F.presheaf.stalk x) := by
  obtain ⟨i,hi⟩ := j_cover (a x)
  have he := isPullback_SpecMap_pushout (CommRingCat.ofHom (base i)) (CommRingCat.ofHom s)
  rw [← j_base] at he
  exact stalk_of_pullback h (j i) he (push_normal i s (good_of_away s hs)) x hi

theorem family_normal : NormalFibers family := by
  intro L _ _ a
  let s := (Spec.preimage (a ≫ parameterOpen.ι)).hom
  have e : Spec.map (CommRingCat.ofHom s) = a ≫ parameterOpen.ι := Spec.map_preimage _
  have : CharZero L := charZero_of_injective_ringHom (s.comp Polynomial.C).injective
  have h := (IsPullback.of_hasPullback family.left a).paste_horiz
    (isPullback_morphismRestrict projection parameterOpen).flip
  rw [← e] at h
  exact normal_at s (away a s e) h

end Generic

namespace Generic
open MvPolynomial PChart

lemma specialize {T : Type} [CommRing T] (t : ℂ) (ht : Good t) (k : ℂ →+* T)
    (v : Fin 4 → T) (hv : H (k t) (v 0) (v 1) (v 2) (v 3) = 0)
    {i : Fin 4} (hi : IsUnit (v i)) :
    ∃ l : AC i →+* T, (∀ a, l (base i a) = k (a.eval t)) ∧
      ∀ j, l (y i j) * v i = v j := by
  let b := eval₂Hom k v
  have hb : b (Cone.eqn t) = 0 := by
    apply (H_cone ht b).mp
    simp only [b,eval₂Hom_C,eval₂Hom_X',hv]
  let r₀ : Cone.B t →+* T := Ideal.Quotient.lift _ b (by
    intro x hx
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,hb,zero_mul])
  have hu : IsUnit (r₀ (Cone.q t (X i))) := by
    change IsUnit (eval₂Hom k v (X i)); rwa [eval₂Hom_X']
  let r : Loc t i →+* T := IsLocalization.Away.lift _ hu
  have hr (z : Cone.A ℂ) : r (toLoc t i z) = b z := IsLocalization.Away.lift_eq _ hu _
  have rx (j : Fin 4) : r (toLoc t i (X j)) = v j := (hr _).trans (eval₂Hom_X' _ _ _)
  have gen : ∃ l : AC i →+* Loc t i, (∀ a, l (base i a) = scal t i (a.eval t)) ∧
      ∀ j, l (y i j) * toLoc t i (X i) = toLoc t i (X j) := by
    have h : (Polynomial.evalRingHom t) Polynomial.X = t := Polynomial.eval_X
    have hh := chart_toLoc i (Polynomial.evalRingHom t) (h.symm ▸ ht)
    dsimp only at hh
    rw [h] at hh
    exact hh
  obtain ⟨l,hl,hx⟩ := gen
  refine ⟨r.comp l,?_,?_⟩
  · intro a; rw [RingHom.comp_apply,hl,scal,RingHom.comp_apply,hr]; exact eval₂Hom_C _ _ _
  · intro j; rw [RingHom.comp_apply,← rx i,← map_mul,hx,rx]

def dataMap {T : Type} [CommRing T] (t : ℂ) (k : ℂ →+* T) (v : Fin 4 → T) : A →+* T :=
  eval₂Hom (k.comp (Polynomial.evalRingHom t)) v

lemma data_unit {T : Type} [CommRing T] {t : ℂ} {k : ℂ →+* T} {v : Fin 4 → T}
    {i : Fin 4} (hi : IsUnit (v i)) : IsUnit (dataMap t k v (X i)) := by
  rwa [dataMap,eval₂Hom_X']

lemma specialize_point {T : Type} [CommRing T] (t : ℂ) (ht : Good t) (k : ℂ →+* T)
    (v : Fin 4 → T) (hv : H (k t) (v 0) (v 1) (v 2) (v 3) = 0)
    {i : Fin 4} (hi : IsUnit (v i)) :
    ∃ g : Spec (CommRingCat.of T) ⟶ genericPoint.image,
      g ≫ genericPoint.imageι = point i (dataMap t k v) (data_unit hi) := by
  obtain ⟨l,hl,hx⟩ := specialize t ht k v hv hi
  refine ⟨Spec.map (CommRingCat.ofHom l) ≫ j i,?_⟩
  rw [Category.assoc,j_eq,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : l.comp (q i) = value (dataMap t k v) (data_unit hi) := by
    apply PChart.hom_ext
    · intro a; rw [value_coef,dataMap,eval₂Hom_C]; exact hl a
    · intro j
      apply hi.mul_right_cancel
      have hh := value_ratio i (dataMap t k v) (data_unit hi) j
      simp only [show ∀ a, dataMap t k v (X a) = v a from fun a => eval₂Hom_X' _ _ _] at hh
      exact (hx j).trans hh.symm
  rw [e]; rfl

end Generic

section Specialization
variable {r : ℝ} (hr : 0 < r) (hb : r < 1/2)

def central : Pt parameterSpace :=
  atGood (-(r:ℂ)) (good_small (by simpa [abs_of_pos hr] using hr)
    (by simpa [abs_of_pos hr] using hb))

def patchParam (q : Patch r) : Pt parameterSpace :=
  atGood q.val.1 (good_small (q.property.1.symm ▸ hr) (q.property.1.symm ▸ hb))

structure CoordinatesOnCircle (hr : 0 < r) (hb : r < 1/2) where
  proj : C(Patch r,Pt total)
  onBase : ∀ q, onPoints family (proj q) = patchParam hr hb q

lemma atGood_eq {t u : ℂ} {ht : Good t} {hu : Good u} (e : t = u) :
    atGood t ht = atGood u hu := by subst u; rfl

def fiberDisk (c : CoordinatesOnCircle hr hb) (j : Patch r → Patch r)
    (hj : ∀ q, (j q).val.1 = q.val.1) (x : Sq) : Fiber family (central hr hb) := by
  refine ⟨c.proj (j (lineDisk hr hb x)),?_⟩
  rw [c.onBase]
  exact atGood_eq ((hj _).trans (lineDisk_param hr hb x))

def lineOne (c : CoordinatesOnCircle hr hb) :=
  sheet (fiberDisk hr hb c id (fun _ => rfl))

def lineTwo (c : CoordinatesOnCircle hr hb) :=
  sheet (fiberDisk hr hb c (mirror hr) (fun _ => rfl))

theorem swept_lines (c : CoordinatesOnCircle hr hb) (U : Set (Pt parameterSpace))
    (h : ∀ q : Patch r, patchParam hr hb q ∈ U) (hs : central hr hb ∈ U) :
    push 2 (fiberInc family (central hr hb) hs) (lineOne hr hb c - lineTwo hr hb c)
      ∈ bounds (Above family U) 2 := by
  let g : Patch r → Above family U := fun q =>
    ⟨c.proj q, (c.onBase q).symm ▸ h q⟩
  have hg : Continuous g := c.proj.continuous.subtype_mk _
  have he := push_bound hg (sweep_boundary hr hb)
  rw [diskDiff,map_sub,push_sheet,push_sheet] at he
  rw [lineOne,lineTwo,map_sub,push_sheet,push_sheet]
  exact he

end Specialization
namespace Generic
open PChart Filter Topology
open MvPolynomial

lemma spec_eval {T : Type} [CommRing T] (l : T →+* ℂ)
    (a : Γ(Spec (CommRingCat.of T),⊤)) :
    ptEval (Spec.map (CommRingCat.ofHom l)) a =
      l ((Scheme.ΓSpecIso (CommRingCat.of T)).hom a) := by
  unfold ptEval
  rw [show cIso = Scheme.ΓSpecIso (CommRingCat.of ℂ) from rfl,Scheme.ΓSpecIso_naturality]
  rfl

lemma eval_cont {V : Type} [TopologicalSpace V] {x : V} {i : Fin 4}
    {l : V → AC i →+* ℂ}
    (h : ∀ a, ContinuousAt (fun z => l z (base i a)) x)
    (h' : ∀ j, ContinuousAt (fun z => l z (y i j)) x) (a : AC i) :
    ContinuousAt (fun z => l z a) x := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p,rfl⟩ := affine_surjective i b
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [affine,eval₂Hom_C]
    exact h a
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a j ha =>
    simp only [map_mul]
    apply ha.mul
    simp only [affine,eval₂Hom_X']
    exact h' j

abbrev emb : total.left ⟶ genericPoint.image := (projection ⁻¹ᵁ parameterOpen).ι
abbrev ambient : total.left ⟶ P3 := emb ≫ genericPoint.imageι
lemma emb_comp : emb ≫ projection = family.left ≫ parameterOpen.ι :=
  (isPullback_morphismRestrict projection parameterOpen).w.symm

abbrev vec {r : ℝ} (z : Patch r) : Fin 4 → ℂ :=
  ![z.val.2.1,z.val.2.2.1,z.val.2.2.2.1,z.val.2.2.2.2]
lemma vec_cont (r : ℝ) (i : Fin 4) : Continuous (fun z : Patch r => vec z i) := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [vec] <;> fun_prop
lemma vec_ne {r : ℝ} (z : Patch r) : ∃ i, IsUnit (vec z i) := by
  rcases z.property.2.2 with h|h|h
  · exact ⟨0,isUnit_iff_ne_zero.mpr h⟩
  · exact ⟨1,isUnit_iff_ne_zero.mpr h⟩
  · exact ⟨3,isUnit_iff_ne_zero.mpr h⟩

lemma H_quartic {t : ℂ} (ht : Good t) (x y z w : ℂ) :
    H t x y z w = 0 ↔ quartic t x y z w = 0 := by
  have h : H t x y z w = 2*t*quartic t x y z w := by
    have h0 := ht.1
    unfold H den N quartic
    field_simp
  rw [h,mul_eq_zero,or_iff_right (mul_ne_zero (by norm_num) ht.1)]

lemma data_proj {t : ℂ} {v : Fin 4 → ℂ} {i : Fin 4} (hi : IsUnit (v i)) :
    point i (dataMap t (RingHom.id ℂ) v) (data_unit hi) ≫ pi3 = evalPoint t := by
  change _ ≫ proj (Fin 4) R = _
  rw [point_proj]
  have e : (dataMap t (RingHom.id ℂ) v).comp C = Polynomial.evalRingHom t := by
    apply RingHom.ext; intro a; simp [dataMap]
  rw [e]; rfl

lemma point_lift (t : ℂ) (ht : Good t) (v : Fin 4 → ℂ)
    (hv : H t (v 0) (v 1) (v 2) (v 3) = 0) {i : Fin 4} (hi : IsUnit (v i)) :
    ∃ x : Pt total, onPoints family x = atGood t ht ∧
      x.mor ≫ ambient = point i (dataMap t (RingHom.id ℂ) v) (data_unit hi) := by
  obtain ⟨g,hg⟩ := specialize_point t ht (RingHom.id ℂ) v hv hi
  have eg : g ≫ projection = (atGood t ht).mor ≫ parameterOpen.ι := by
    rw [projection,← Category.assoc,hg,data_proj hi,atGood_comp]
  let sq := isPullback_morphismRestrict projection parameterOpen
  let m : Base ⟶ total.left := sq.lift (atGood t ht).mor g eg.symm
  have em : m ≫ family.left = (atGood t ht).mor := sq.lift_fst _ _ _
  have em' : m ≫ emb = g := sq.lift_snd _ _ _
  have eb : m ≫ total.hom = 𝟙 _ := by
    rw [← Over.w family,← Category.assoc,em,(atGood t ht).overBase]
  refine ⟨⟨m,eb⟩,?_,?_⟩
  · exact (show Function.Injective (Pt.mor (X := parameterSpace)) from by
      rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl) em
  · change m ≫ emb ≫ genericPoint.imageι = _
    rw [← Category.assoc,em',hg]

variable {r : ℝ} (hr : 0 < r) (hb : r < 1/2)
include hr hb in
lemma patch_good (z : Patch r) : Good z.val.1 :=
  good_small (z.property.1.symm ▸ hr) (z.property.1.symm ▸ hb)

include hr hb in
lemma patch_eq (z : Patch r) :
    H z.val.1 (vec z 0) (vec z 1) (vec z 2) (vec z 3) = 0 :=
  (H_quartic (patch_good hr hb z) _ _ _ _).mpr z.property.2.1

def liftPatch (z : Patch r) : Pt total :=
  (point_lift z.val.1 (patch_good hr hb z) (vec z) (patch_eq hr hb z) (vec_ne z).choose_spec).choose

lemma liftPatch_onBase (z : Patch r) : onPoints family (liftPatch hr hb z) = patchParam hr hb z :=
  (point_lift z.val.1 (patch_good hr hb z) (vec z) (patch_eq hr hb z)
    (vec_ne z).choose_spec).choose_spec.1

lemma liftPatch_eq (z : Patch r) (i : Fin 4) (hi : IsUnit (vec z i)) :
    (liftPatch hr hb z).mor ≫ ambient =
      point i (dataMap z.val.1 (RingHom.id ℂ) (vec z)) (data_unit hi) :=
  (point_lift z.val.1 (patch_good hr hb z) (vec z) (patch_eq hr hb z)
    (vec_ne z).choose_spec).choose_spec.2.trans (point_change _ _ _)


lemma liftPatch_continuous : Continuous (liftPatch hr hb) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := vec_ne x
  have hex (z : Patch r) (hz : IsUnit (vec z i)) :
      ∃ l : AC i →+* ℂ, (∀ a, l (base i a) = a.eval z.val.1) ∧
        ∀ j, l (y i j) * vec z i = vec z j :=
    specialize z.val.1 (patch_good hr hb z) (RingHom.id ℂ) (vec z) (patch_eq hr hb z) hz
  let l (z : Patch r) := if h : IsUnit (vec z i) then (hex z h).choose else (hex x hi).choose
  have hh (z : Patch r) (hz : IsUnit (vec z i)) :
      (∀ a, l z (base i a) = a.eval z.val.1) ∧ ∀ j, l z (y i j) * vec z i = vec z j := by
    unfold l; rw [dif_pos hz]; exact (hex z hz).choose_spec
  have hN : ∀ᶠ z in 𝓝 x, IsUnit (vec z i) :=
    ((vec_cont r i).continuousAt.eventually_ne hi.ne_zero).mono
      (fun _ h => isUnit_iff_ne_zero.mpr h)
  apply continuousAt_affine_open emb (j i) (liftPatch hr hb)
    (fun z => Spec.map (CommRingCat.ofHom (l z))) x
  · filter_upwards [hN] with z hz
    rw [← cancel_mono genericPoint.imageι,Category.assoc,Category.assoc]
    change _ = (liftPatch hr hb z).mor ≫ ambient
    rw [liftPatch_eq hr hb z i hz,j_eq,← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
    let g := dataMap z.val.1 (RingHom.id ℂ) (vec z)
    have he : (l z).comp (q i) = value g (data_unit hz) := by
      apply PChart.hom_ext
      · intro a; rw [value_coef]; unfold g dataMap; rw [eval₂Hom_C]; exact (hh z hz).1 a
      · intro j
        apply hz.mul_right_cancel
        have hv := value_ratio i g (data_unit hz) j
        simp only [show ∀ a, g (X a) = vec z a from fun a => eval₂Hom_X' _ _ _] at hv
        exact ((hh z hz).2 j).trans hv.symm
    rw [he]; rfl
  · intro a
    simp only [spec_eval]
    apply eval_cont
    · intro p
      have hc : Continuous (fun z : Patch r => p.eval z.val.1) :=
        p.continuous.comp (continuous_fst.comp continuous_subtype_val)
      exact hc.continuousAt.congr (hN.mono fun z hz => ((hh z hz).1 p).symm)
    · intro j
      have hc := (vec_cont r j).continuousAt.div (vec_cont r i).continuousAt hi.ne_zero
      exact hc.congr (hN.mono fun z hz => ((eq_div_iff hz.ne_zero).mpr ((hh z hz).2 j)).symm)

def coordinates : CoordinatesOnCircle hr hb :=
  ⟨⟨liftPatch hr hb,liftPatch_continuous hr hb⟩,liftPatch_onBase hr hb⟩

end Generic


namespace Generic
open PChart Filter Topology MvPolynomial

lemma local_spec {V : Space} {Y : Scheme.{0}} {T : Type} [CommRing T]
    (g : V.left ⟶ Y) (i : Spec (CommRingCat.of T) ⟶ Y) [IsOpenImmersion i]
    (x : Pt V) (h : g (x.mor basePt) ∈ Set.range i) :
    ∃ (U : V.left.Opens), IsAffineOpen U ∧ x ∈ inOpen V U ∧
      ∃ (f : Pt V → T →+* ℂ) (a : T → Γ(U.toScheme,⊤)),
      (∀ d, ContinuousAt (fun z => f z d) x) ∧
      ∀ᶠ z in 𝓝 x, Spec.map (CommRingCat.ofHom (f z)) ≫ i = z.mor ≫ g ∧
      ∀ w : Base ⟶ U.toScheme, w ≫ U.ι = z.mor → ∀ d, ptEval w (a d) = f z d := by
  classical
  obtain ⟨U,hU,hx,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x.mor basePt ∈ g ⁻¹ᵁ i.opensRange from h)
  have H : Set.range (U.ι ≫ g) ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩; exact hsub z.property
  let k := IsOpenImmersion.lift i _ H
  have hk := IsOpenImmersion.lift_fac i _ H
  have hh : x ∈ inOpen V U := inside.mpr hx
  let w (z : Pt V) := if e : z ∈ inOpen V U then liftTo U (X := V) ⟨z,e⟩ else liftTo U (X := V) ⟨x,hh⟩
  let f (z : Pt V) := (Spec.preimage (w z ≫ k)).hom
  let a (d : T) := k.appTop ((Scheme.ΓSpecIso (CommRingCat.of T)).inv d)
  have ef (z : Pt V) : Spec.map (CommRingCat.ofHom (f z)) = w z ≫ k := Spec.map_preimage _
  have ev (z : Pt V) (d : T) : ptEval (w z) (a d) = f z d := by
    unfold a
    rw [← ptEval_comp,← ef,spec_eval]
    simp
  have hw (z : Pt V) (hz : z ∈ inOpen V U) : w z ≫ U.ι = z.mor := by
    unfold w; rw [dif_pos hz]; exact liftTo_comp U (X := V) ⟨z,hz⟩
  refine ⟨U,hU,hh,f,a,?_,?_⟩
  · intro d
    apply continuousAt_def.mpr
    intro D hD
    obtain ⟨B,hBD,hB,hb⟩ := mem_nhds_iff.mp hD
    have hmem : x ∈ basicPts (X := V) U (a d) B := ⟨w x,hw x hh,by rw [ev]; exact hb⟩
    filter_upwards [(open_basicPts _ hU _ hB).mem_nhds hmem] with z hz
    obtain ⟨v,hv,hv'⟩ := hz
    have e : v = w z := (cancel_mono U.ι).mp (hv.trans (hw z ⟨v,hv⟩).symm)
    rw [e,ev] at hv'
    exact hBD hv'
  · filter_upwards [(open_inOpen V U hU).mem_nhds hh] with z hz
    constructor
    · rw [ef,Category.assoc,show k ≫ i = _ from hk,← Category.assoc,hw z hz]
    · intro u hu
      have e : u = w z := (cancel_mono U.ι).mp (hu.trans (hw z hz).symm)
      rw [e]; exact ev z

def parMap (s : Pt parameterSpace) : R →+* ℂ :=
  (Spec.preimage (s.mor ≫ parameterOpen.ι)).hom
def par (s : Pt parameterSpace) : ℂ := parMap s Polynomial.X
lemma spec_parMap (s : Pt parameterSpace) :
    Spec.map (CommRingCat.ofHom (parMap s)) = s.mor ≫ parameterOpen.ι :=
  Spec.map_preimage _

lemma par_good (s : Pt parameterSpace) : Good (par s) :=
  good_of_away (parMap s) (away s.mor _ (spec_parMap s))

lemma spec_hom_inj {B D : Type} [CommRing B] [CommRing D] {f g : B →+* D}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g :=
  congrArg (fun e => e.hom) (Spec.map_injective h)

lemma par_cont : Continuous par := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨_,_,_,f,_,hc,hf⟩ := local_spec (V := parameterSpace) parameterOpen.ι
    (𝟙 ALine) s ⟨_,rfl⟩
  apply (hc Polynomial.X).congr
  filter_upwards [hf] with z hz
  have e : f z = parMap z := spec_hom_inj (by rw [spec_parMap,← hz.1,Category.comp_id])
  rw [e]; rfl

lemma atGood_par (t : ℂ) (ht : Good t) : par (atGood t ht) = t := by
  have e : parMap (atGood t ht) = Polynomial.evalRingHom t :=
    spec_hom_inj ((spec_parMap _).trans (atGood_comp ht))
  rw [par,e]; exact Polynomial.eval_X

end Generic


namespace Generic
open PChart Filter Topology MvPolynomial

abbrev Vec := Fin 4 → ℂ
def Rep (x : Pt total) (v : Vec) : Prop :=
  ∃ (i : Fin 4) (f : RC R i →+* ℂ),
    Spec.map (CommRingCat.ofHom f) ≫ ι R i = x.mor ≫ ambient ∧
    v i ≠ 0 ∧ ∀ k, f (ratio R i k) * v i = v k

lemma Rep.nonzero {x : Pt total} {v : Vec} (h : Rep x v) : v ≠ 0 := by
  obtain ⟨i,_,_,hi,_⟩ := h
  exact fun e => hi (congrFun e i)

lemma Rep.scale {x : Pt total} {v w : Vec} (h : Rep x v) (h' : Rep x w) :
    ∃ c : ℂ, c ≠ 0 ∧ v = c • w := by
  obtain ⟨i,f,hf,hi,hv⟩ := h
  obtain ⟨j,g,hg,hj,hw⟩ := h'
  have he (k : Fin 4) : g (ratio R j k) * v j = v k := by
    rw [← hv j,← mul_assoc,overlap f g (hf.trans hg.symm),hv]
  have hne : v j ≠ 0 := by
    intro e
    apply hi
    rw [← he i,e,mul_zero]
  refine ⟨v j / w j,div_ne_zero hne hj,?_⟩
  ext1 k
  rw [Pi.smul_apply,smul_eq_mul,← he k,← hw k]
  field_simp

lemma patch_rep {r : ℝ} (hr : 0 < r) (hb : r < 1/2) (z : Patch r) :
    Rep (liftPatch hr hb z) (vec z) := by
  obtain ⟨i,hi⟩ := vec_ne z
  let g := dataMap z.val.1 (RingHom.id ℂ) (vec z)
  refine ⟨i,value g (data_unit hi),(liftPatch_eq hr hb z i hi).symm,hi.ne_zero,?_⟩
  intro j
  have e := value_ratio i g (data_unit hi) j
  simp only [show ∀ a, g (X a) = vec z a from fun a => eval₂Hom_X' _ _ _] at e
  exact e

abbrev τ (x : Pt total) := par (onPoints family x)

lemma from_chart {x : Pt total} {i : Fin 4} {f : AC i →+* ℂ}
    (he : Spec.map (CommRingCat.ofHom f) ≫ j i = x.mor ≫ emb) :
    Rep x (fun k => f (y i k)) ∧
    quartic (τ x) (f (y i 0)) (f (y i 1)) (f (y i 2)) (f (y i 3)) = 0 := by
  constructor
  · refine ⟨i,f.comp (q i),?_,?_,?_⟩
    · unfold ambient
      rw [← Category.assoc,← he,Category.assoc,j_eq,← Category.assoc,← Spec.map_comp]
      rfl
    · change f (y i i) ≠ 0; rw [y,ratio_self,map_one,map_one]; exact one_ne_zero
    · intro k
      change f (y i k) * f (y i i) = _
      rw [show y i i = 1 from by rw [y,ratio_self,map_one],map_one,mul_one]
  · have hb : f.comp (base i) = parMap (onPoints family x) := by
      apply spec_hom_inj
      rw [CommRingCat.ofHom_comp,Spec.map_comp,← j_base,← Category.assoc,he,Category.assoc,
        emb_comp,spec_parMap]
      rfl
    apply (H_quartic (par_good _) _ _ _ _).mp
    unfold par
    rw [← hb,RingHom.comp_apply]
    have h := congrArg f (g_eq i)
    simpa only [H,N,den,map_add,map_mul,map_sub,map_pow,map_zero,map_ofNat] using h

lemma local_rep (x : Pt total) :
    ∃ (U : total.left.Opens), IsAffineOpen U ∧ x ∈ inOpen total U ∧
    ∃ (v : Pt total → Vec) (a : Fin 4 → Γ(U.toScheme,⊤)) (i : Fin 4),
      ContinuousAt v x ∧ ∀ᶠ z in 𝓝 x, Rep z (v z) ∧ v z i = 1 ∧
      quartic (τ z) (v z 0) (v z 1) (v z 2) (v z 3) = 0 ∧
      ∀ w : Base ⟶ U.toScheme, w ≫ U.ι = z.mor → ∀ k, ptEval w (a k) = v z k := by
  obtain ⟨i,hi⟩ := j_cover (emb (x.mor basePt))
  obtain ⟨U,hU,hx,f,a,hc,hf⟩ := local_spec emb (j i) x hi
  refine ⟨U,hU,hx,fun z k => f z (y i k),fun k => a (y i k),i,
    continuousAt_pi.mpr (fun k => hc _),?_⟩
  filter_upwards [hf] with z hz
  have h := from_chart hz.1
  exact ⟨h.1,by rw [y,ratio_self,map_one,map_one],h.2,fun w hw k => hz.2 w hw _⟩

lemma has_rep (x : Pt total) : ∃ v, Rep x v ∧ quartic (τ x) (v 0) (v 1) (v 2) (v 3) = 0 := by
  obtain ⟨_,_,_,v,_,_,_,h⟩ := local_rep x
  exact ⟨v x,h.self_of_nhds.1,h.self_of_nhds.2.2.1⟩

def repVec (x : Pt total) : Vec := (has_rep x).choose
lemma repVec_rep (x : Pt total) : Rep x (repVec x) := (has_rep x).choose_spec.1
lemma repVec_eq (x : Pt total) :
    quartic (τ x) (repVec x 0) (repVec x 1) (repVec x 2) (repVec x 3) = 0 :=
  (has_rep x).choose_spec.2

abbrev Triple := ℂ × ℂ × ℂ
def tri (v : Vec) : Triple := (v 0,v 1,v 2)
def affineTri (v : Vec) : Triple := if v 3 ≠ 0 then (v 3)⁻¹ • tri v else tri v
lemma affineTri_zero (v : Vec) : affineTri v = 0 ↔ tri v = 0 := by
  unfold affineTri; split
  · rename_i h; simp [h]
  · rfl

lemma affineTri_eq {x : Pt total} {v : Vec} (h : Rep x v) (hv : v 3 = 1) :
    affineTri (repVec x) = tri v := by
  obtain ⟨c,hc,e⟩ := (repVec_rep x).scale h
  rw [e,affineTri,Pi.smul_apply,smul_eq_mul,hv,mul_one,if_pos hc,
    show tri (c • v) = c • tri v from rfl,inv_smul_smul₀ hc]

lemma zeros {x : Pt total} {v : Vec} (h : Rep x v) :
    affineTri (repVec x) = 0 ↔ tri v = 0 := by
  obtain ⟨c,hc,e⟩ := (repVec_rep x).scale h
  rw [affineTri_zero,e,show tri (c • v) = c • tri v from rfl,smul_eq_zero,or_iff_right hc]

lemma index_three {v : Vec} (h : tri v = 0) {i : Fin 4} (hi : v i = 1) : i = 3 := by
  simp only [tri,Prod.mk_eq_zero] at h
  by_contra hn
  have h' : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h' with rfl|rfl|rfl <;> simp_all

def F (s : Pt parameterSpace) (z : Fiber family s) := affineTri (repVec z.val)

theorem regular (s : Pt parameterSpace) : RegularOnFiber family s (F s) := by
  intro z hz
  obtain ⟨U,hU,hzU,v,a,i,_,h⟩ := local_rep z.val
  have e := h.self_of_nhds
  have hi := index_three ((zeros e.1).mp hz) e.2.1
  subst i
  refine ⟨U,hU,hzU,a 0,a 1,a 2,?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  intro w hw
  exact (affineTri_eq hy.1 hy.2.1).trans
    (Prod.ext (hy.2.2.2 w hw 0).symm (Prod.ext (hy.2.2.2 w hw 1).symm (hy.2.2.2 w hw 2).symm))

end Generic


namespace Line
open PChart MvPolynomial CategoryTheory.Limits

abbrev J := Fin 2
abbrev Z : Space := Over.mk (proj J ℂ)
abbrev RingChart (i : J) := RC ℂ i
abbrev U (i : J) := Spec (CommRingCat.of (RingChart i))

lemma proper : IsProper Z.hom := by
  have bij : Function.Bijective (c0 J ℂ) := by
    constructor
    · intro x y e
      apply MvPolynomial.C_injective J ℂ
      rw [← c0_val,← c0_val,e]
    · intro a
      refine ⟨MvPolynomial.coeff 0 a.val,Subtype.ext ?_⟩
      rw [c0_val,← MvPolynomial.homogeneousComponent_zero]
      exact MvPolynomial.homogeneousComponent_eq_self a.property
  have : Algebra.FiniteType (gr J ℂ 0) (MvPolynomial J ℂ) := by
    classical
    let v := Finset.univ.image (X : J → MvPolynomial J ℂ)
    refine ⟨v,eq_top_iff.mpr fun p hp => ?_⟩
    clear hp
    induction p using MvPolynomial.induction_on with
    | C x => exact (c0_val (J := J) x) ▸
        (Algebra.adjoin (gr J ℂ 0) (v : Set (MvPolynomial J ℂ))).algebraMap_mem (c0 J ℂ x)
    | add _ _ h k => exact add_mem h k
    | mul_X _ i h => exact mul_mem h (Algebra.subset_adjoin (show X i ∈ v by simp [v]))
  have : IsIso (CommRingCat.ofHom (c0 J ℂ)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr bij
  change IsProper (Proj.toSpecZero (gr J ℂ) ≫ Spec.map (CommRingCat.ofHom (c0 J ℂ)))
  infer_instance

lemma cov (x : P J ℂ) : ∃ i : J, x ∈ Set.range (ι ℂ i) := by
  have h : x ∈ ⨆ i : J, (ι ℂ i).opensRange := by rw [cover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp h

def ac : (P J ℂ).AffineOpenCover where
  I₀ := J
  X i := CommRingCat.of (RingChart i)
  f i := ι ℂ i
  idx x := (cov x).choose
  covers x := (cov x).choose_spec

lemma poly_chart (i : J) : ∃ f : R →+* RingChart i,
    Function.Bijective f ∧ f.comp Polynomial.C = coef ℂ i := by
  obtain ⟨j,hj⟩ : ∃ j : J, j ≠ i := exists_ne i
  let f := Polynomial.eval₂RingHom (coef ℂ i) (ratio ℂ i j)
  let v (k : J) : R := if k=i then 1 else Polynomial.X
  let g := eval₂Hom (Polynomial.C : ℂ →+* R) v
  have hu : IsUnit (g (X i)) := by simp [g,v]
  let l := value g hu
  have lc (a : ℂ) : l (coef ℂ i a) = Polynomial.C a := by
    rw [show l = value g hu from rfl,value_coef]; exact eval₂Hom_C _ _ _
  have lx : l (ratio ℂ i j) = Polynomial.X := by
    have he := value_ratio i g hu j
    rw [show g (X i) = 1 by simp [g,v],show g (X j) = Polynomial.X by simp [g,v,hj],mul_one] at he
    exact he
  have fc (a : ℂ) : f (Polynomial.C a) = coef ℂ i a := by simp [f]
  have fx : f Polynomial.X = ratio ℂ i j := by simp [f]
  have h1 : l.comp f = RingHom.id R := by
    apply Polynomial.ringHom_ext
    · intro a; rw [RingHom.comp_apply,fc,lc]; rfl
    · rw [RingHom.comp_apply,fx,lx]; rfl
  have h2 : f.comp l = RingHom.id (RingChart i) := by
    apply PChart.hom_ext
    · intro a; rw [RingHom.comp_apply,lc,fc]; rfl
    · intro k
      have h : k=i ∨ k=j := by unfold J at *; omega
      rcases h with rfl | rfl
      · rw [ratio_self,map_one,map_one]
      · rw [RingHom.comp_apply,lx,fx]; rfl
  exact ⟨f,⟨Function.LeftInverse.injective (g := l) (fun p => DFunLike.congr_fun h1 p),
    fun a => ⟨l a,DFunLike.congr_fun h2 a⟩⟩,RingHom.ext fc⟩

lemma smooth : Smooth Z.hom := by
  apply on_affine_charts @Smooth (proj J ℂ) ac
  change ∀ i : J, Smooth (ι ℂ i ≫ proj J ℂ)
  intro i
  rw [i_proj]
  obtain ⟨f,hf,hc⟩ := poly_chart i
  have : IsIso (CommRingCat.ofHom f) := (ConcreteCategory.isIso_iff_bijective _).mpr hf
  have : Smooth structureMap := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℂ R from ⟨inferInstance,inferInstance⟩)
  rw [← hc,CommRingCat.ofHom_comp,Spec.map_comp]
  change Smooth (Spec.map (CommRingCat.ofHom f) ≫ structureMap)
  infer_instance

lemma glue {Y : Scheme.{0}} (m : ∀ i : J, U i ⟶ Y)
    (h : ∀ i j : J, ∀ (B : Type) [CommRing B] (f : RingChart i →+* B) (g : RingChart j →+* B),
      Spec.map (CommRingCat.ofHom f) ≫ ι ℂ i = Spec.map (CommRingCat.ofHom g) ≫ ι ℂ j →
      Spec.map (CommRingCat.ofHom f) ≫ m i = Spec.map (CommRingCat.ofHom g) ≫ m j) :
    ∃ u : P J ℂ ⟶ Y, ∀ i : J, ι ℂ i ≫ u = m i := by
  have hv (i j : J) : pullback.fst (ι ℂ i) (ι ℂ j) ≫ m i =
      pullback.snd (ι ℂ i) (ι ℂ j) ≫ m j := by
    let e : pullback (ι ℂ i) (ι ℂ j) ≅ _ :=
      Proj.pullbackAwayιIso (gr J ℂ) (hxv ℂ i) (by decide) (hxv ℂ j) (by decide) rfl
    rw [← cancel_epi e.inv,← Category.assoc,← Category.assoc]
    rw [← Spec.map_preimage (e.inv ≫ pullback.fst _ _),← Spec.map_preimage (e.inv ≫ pullback.snd _ _)]
    apply h i j _ (Spec.preimage (e.inv ≫ pullback.fst _ _)).hom
      (Spec.preimage (e.inv ≫ pullback.snd _ _)).hom
    rw [CommRingCat.ofHom_hom,CommRingCat.ofHom_hom,Spec.map_preimage,Spec.map_preimage,
      Category.assoc,Category.assoc,pullback.condition]
  exact ⟨ac.openCover.glueMorphisms m hv,ac.openCover.ι_glueMorphisms m hv⟩

lemma hom_ext {Y : Scheme.{0}} (f g : P J ℂ ⟶ Y)
    (h : ∀ i : J, ι ℂ i ≫ f = ι ℂ i ≫ g) : f = g := ac.openCover.hom_ext _ _ h

end Line


namespace Line
open PChart MvPolynomial CategoryTheory.Limits Filter Topology

abbrev ld {T : Type} [CommRing T] (k : ℂ →+* T) (a : ℂ) (u : J → T) : Fin 4 → T :=
  ![k a * u 0, u 0, 0, u 1]

def idx (i : J) : Fin 4 := if i = 0 then 1 else 3

lemma idx_eq {T : Type} [CommRing T] (k : ℂ →+* T) (a : ℂ) (u : J → T) (i : J) :
    ld k a u (idx i) = u i := by
  have h : i=0 ∨ i=1 := by unfold J at *; omega
  rcases h with rfl|rfl <;> rfl

lemma ld_eq {T : Type} [CommRing T] (k : ℂ →+* T) {t a : ℂ}
    (ht : Good t) (ha : a=t ∨ a=t⁻¹) (u : J → T) :
    let v := ld k a u
    Generic.H (k t) (v 0) (v 1) (v 2) (v 3) = 0 := by
  rcases ha with rfl|rfl
  · simp [Generic.H,Generic.den,Generic.N,ld]
  · have he : k t * (k t⁻¹ * u 0) = u 0 := by
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ht.1,map_one,one_mul]
    simp [Generic.H,Generic.den,Generic.N,ld,he]

abbrev lv (a : ℂ) (i : J) := ld (coef ℂ i) a (ratio ℂ i)
abbrev lm (t a : ℂ) (i : J) := Generic.dataMap t (coef ℂ i) (lv a i)
lemma lu (a : ℂ) (i : J) : IsUnit (lv a i (idx i)) := by
  rw [lv,idx_eq,ratio_self]; exact isUnit_one

abbrev localMap (t a : ℂ) (i : J) := point (idx i) (lm t a i) (Generic.data_unit (lu _ _))

lemma lm_comp (t a : ℂ) (i : J) :
    localMap t a i ≫ pi3 = ι ℂ i ≫ proj J ℂ ≫ evalPoint t := by
  change point _ _ _ ≫ proj (Fin 4) R = _
  have e : (lm t a i).comp C = (coef ℂ i).comp (Polynomial.evalRingHom t) :=
    RingHom.ext fun x => eval₂Hom_C _ _ _
  rw [point_proj,e,← Category.assoc,i_proj,CommRingCat.ofHom_comp,Spec.map_comp]
  rfl

lemma lm_agree (t a : ℂ) (i j : J) (T : Type) [CommRing T]
    (f : RingChart i →+* T) (g : RingChart j →+* T)
    (he : Spec.map (CommRingCat.ofHom f) ≫ ι ℂ i = Spec.map (CommRingCat.ofHom g) ≫ ι ℂ j) :
    Spec.map (CommRingCat.ofHom f) ≫ localMap t a i =
      Spec.map (CommRingCat.ofHom g) ≫ localMap t a j := by
  have ec : f.comp (coef ℂ i) = g.comp (coef ℂ j) := by
    apply Generic.spec_hom_inj
    rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
      ← i_proj,← i_proj,← Category.assoc,← Category.assoc,he]
  have hc (b : ℂ) : f (coef ℂ i b) = g (coef ℂ j b) := DFunLike.congr_fun ec b
  rw [localMap,localMap,point_comp,point_comp]
  apply point_scale _ _ _ (u := f (ratio ℂ i j))
  · intro k
    simp only [RingHom.comp_apply,lm,Generic.dataMap,eval₂Hom_X']
    have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hk with rfl|rfl|rfl|rfl
    · change f (coef ℂ i a * ratio ℂ i 0) = g (coef ℂ j a * ratio ℂ j 0) * _
      rw [map_mul,map_mul,hc,mul_assoc,overlap f g he]
    · exact (overlap f g he 0).symm
    · change f 0 = g 0 * _; rw [map_zero,map_zero,zero_mul]
    · exact (overlap f g he 1).symm
  · intro b
    simp only [RingHom.comp_apply,lm,Generic.dataMap,eval₂Hom_C,hc]

lemma exists_map {t a : ℂ} (ht : Good t) (ha : a = t ∨ a = t⁻¹) :
    ∃ g : Z ⟶ total, g.left ≫ family.left = Z.hom ≫ (atGood t ht).mor ∧
      ∀ i : J, ι ℂ i ≫ g.left ≫ Generic.ambient = localMap t a i := by
  have he (i : J) : ∃ m : U i ⟶ genericPoint.image, m ≫ genericPoint.imageι = localMap t a i :=
    Generic.specialize_point t ht (coef ℂ i) _ (ld_eq _ ht ha _) (lu _ _)
  let m (i : J) := (he i).choose
  have hm (i : J) : m i ≫ genericPoint.imageι = localMap t a i := (he i).choose_spec
  obtain ⟨u,hu⟩ := glue m (by
    intro i j T _ f g h
    rw [← cancel_mono genericPoint.imageι,Category.assoc,Category.assoc,hm,hm]
    exact lm_agree _ _ _ _ _ _ _ h)
  have hb : proj J ℂ ≫ (atGood t ht).mor ≫ parameterOpen.ι = u ≫ projection := by
    rw [atGood_comp]
    apply hom_ext; intro i
    rw [← Category.assoc (ι ℂ i) u,hu,projection,← Category.assoc (m i),hm,lm_comp]
  let sq := isPullback_morphismRestrict projection parameterOpen
  let p : Z.left ⟶ total.left := sq.lift (proj J ℂ ≫ (atGood t ht).mor) u
    ((Category.assoc _ _ _).trans hb)
  have hp : p ≫ family.left = Z.hom ≫ (atGood t ht).mor := sq.lift_fst _ _ _
  have hp' : p ≫ Generic.emb = u := sq.lift_snd _ _ _
  have hp'' : p ≫ total.hom = Z.hom := by
    rw [← Over.w family,← Category.assoc,hp,Category.assoc,(atGood t ht).overBase,Category.comp_id]
  refine ⟨Over.homMk p hp'',hp,?_⟩
  intro i
  change ι ℂ i ≫ p ≫ Generic.emb ≫ genericPoint.imageι = _
  rw [← Category.assoc p,hp',← Category.assoc,hu,hm]
end Line


namespace Line
open PChart MvPolynomial Filter Topology

abbrev zmap (v : J → ℂ) := eval v
lemma zu {v : J → ℂ} {i : J} (hi : v i ≠ 0) : IsUnit (zmap v (X i)) := by
  rwa [zmap,eval_X,isUnit_iff_ne_zero]

def pt (v : J → ℂ) (h : ∃ i, v i ≠ 0) : Pt Z where
  mor := point h.choose (zmap v) (zu h.choose_spec)
  overBase := by
    change _ ≫ proj J ℂ = _
    have e : (zmap v).comp C = RingHom.id ℂ := RingHom.ext fun x => eval_C x
    rw [point_proj,e]
    exact Spec.map_id _

lemma pt_eq {v : J → ℂ} (h : ∃ i, v i ≠ 0) {i : J} (hi : v i ≠ 0) :
    (pt v h).mor = point i (zmap v) (zu hi) := point_change _ _ _

lemma pt_same {v w : J → ℂ} {hv : ∃ i, v i ≠ 0} {hw : ∃ i, w i ≠ 0}
    {c : ℂ} (h : ∀ i, v i = w i * c) : pt v hv = pt w hw := by
  suffices e : (pt v hv).mor = (pt w hw).mor by
    exact (show Function.Injective (Pt.mor (X := Z)) from by
      rintro ⟨_,_⟩ ⟨_,_⟩ eq; cases eq; rfl) e
  apply point_scale (u := c)
  · intro a; simp [zmap]
  · intro i; simp [zmap,h]

lemma pt_cont {V : Type} [TopologicalSpace V] (v : V → J → ℂ)
    (hn : ∀ x, ∃ i, v x i ≠ 0) (hc : Continuous v) :
    Continuous (fun x => pt (v x) (hn x)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := hn x
  let l (z : V) : RingChart i →+* ℂ := if h : v z i ≠ 0 then value (zmap (v z)) (zu h)
    else value (zmap (v x)) (zu hi)
  have hv (j : J) := (continuous_apply j).comp hc
  have hh : ∀ᶠ z in 𝓝 x, v z i ≠ 0 := (hv i).continuousAt.eventually_ne hi
  apply continuousAt_affine (ι ℂ i) _ (fun z => Spec.map (CommRingCat.ofHom (l z))) x
  · filter_upwards [hh] with z hz
    rw [pt_eq _ hz]; unfold l; rw [dif_pos hz]; rfl
  intro a
  simp only [Generic.spec_eval]
  obtain ⟨p,hp⟩ := affine_surjective i ((Scheme.ΓSpecIso (CommRingCat.of (RingChart i))).hom a)
  rw [← hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    apply (continuousAt_const (y := a)).congr
    filter_upwards [hh] with z hz
    unfold l; rw [dif_pos hz,affine,eval₂Hom_C,value_coef,eval_C]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul]
    apply hp.mul
    apply ((hv j).continuousAt.div (hv i).continuousAt hi).congr
    filter_upwards [hh] with z hz
    have he := value_ratio i (zmap (v z)) (zu hz) j
    simp only [zmap,eval_X] at he
    unfold l; rw [dif_pos hz,affine,eval₂Hom_X']
    exact ((eq_div_iff hz).mpr he).symm

lemma on_line {t a : ℂ} {g : Z ⟶ total}
    (hg : ∀ i : J, ι ℂ i ≫ g.left ≫ Generic.ambient = localMap t a i)
    {v : J → ℂ} (hv : ∃ i, v i ≠ 0) :
    let w := ld (RingHom.id ℂ) a v
    let f := Generic.dataMap t (RingHom.id ℂ) w
    ∀ (k : Fin 4) (hk : IsUnit (f (X k))),
    (onPoints g (pt v hv)).mor ≫ Generic.ambient = point k f hk := by
  intro w f k hk
  obtain ⟨i,hi⟩ := hv
  let l := value (zmap v) (zu hi)
  have hc (b : ℂ) : l (coef ℂ i b) = b :=
    (value_coef _ _ (zu hi) _).trans (eval_C b)
  have hy (j : J) : l (ratio ℂ i j) * v i = v j := by
    simpa only [zmap,eval_X] using value_ratio i (zmap v) (zu hi) j
  change ((pt v _).mor ≫ g.left) ≫ Generic.ambient = _
  rw [pt_eq _ hi,point,Category.assoc,Category.assoc,hg,localMap,point_comp]
  symm
  refine point_scale _ _ ?_ (u := v i) ?_
  · intro b
    change f (C b) = l (lm t a i (C b))
    unfold f lm Generic.dataMap
    rw [eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,hc]; rfl
  · intro j
    change f (X j) = l (lm t a i (X j)) * v i
    unfold f lm Generic.dataMap
    rw [eval₂Hom_X',eval₂Hom_X']
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hj with rfl|rfl|rfl|rfl
    · change a * v 0 = l (coef ℂ i a * ratio ℂ i 0) * _
      rw [map_mul,hc,mul_assoc,hy]
    · exact (hy 0).symm
    · change 0 = l 0 * _; rw [map_zero,zero_mul]
    · exact (hy 1).symm

end Line


section DiskTest
open scoped unitInterval
def Sides {V : Type} (x : Sq → V) := ∀ a : I, x (1,a) = x (0,a) ∧ x (a,1) = x (a,0)

lemma sheet_closed {V : Type} [TopologicalSpace V] (x : Sq → V) (hx : Continuous x)
    (hs : Sides x) : ∃ c : SC V 2, bd V 1 c = 0 ∧ inc V 2 c = sheet x := by
  let a : {w : Cell V 2 // Continuous w} := ⟨x ∘ lo,hx.comp (ct_sqTri _ _)⟩
  let b : {w : Cell V 2 // Continuous w} := ⟨x ∘ hi,hx.comp (ct_sqTri _ _)⟩
  let c : SC V 2 := Finsupp.single a 1 - Finsupp.single b 1
  refine ⟨c,?_,by unfold c; rw [map_sub]; simp [inc,sheet,a,b]⟩
  have he (f : Cochain V 1) : pair f (bd V 1 c) = 0 := by
    have ep (u : Cell Sq 2) :
        delta f (x ∘ u) = delta (fun p : Cell Sq 1 => f (x ∘ p)) u := by
      simp only [delta,Function.comp_assoc]
    have hv : x ∘ vert 1 = x ∘ vert 0 := funext fun z => (hs (unitEdge z)).1
    have hh : x ∘ horiz 1 = x ∘ horiz 0 := funext fun z => (hs (unitEdge z)).2
    unfold c; rw [map_sub,map_sub,pair_bd,pair_bd,one_mul,one_mul]
    change delta f (x ∘ lo) - delta f (x ∘ hi) = 0
    rw [ep,ep,edges,hv,hh]; ring
  ext p
  let l : Chains V 1 →ₗ[ℚ] ℚ := Finsupp.lapply p
  have hh := he (coeff l)
  rw [pair_coeff] at hh
  exact hh

namespace Line
open Generic Filter Topology
lemma mor_inj {V : Space} : Function.Injective (Pt.mor (X := V)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl

lemma patch_test {r : ℝ} (hr : 0 < r) (hb : r < 1/2) {a : ℂ}
    (ha : a = -(r:ℂ) ∨ a = (-(r:ℂ))⁻¹)
    (u : Sq → Patch r) (t : ∀ p, (u p).val.1 = -(r:ℂ))
    (h : ∀ p, vec (u p) 0 = a * vec (u p) 1 ∧ vec (u p) 2 = 0)
    (hc : Continuous u)
    (hB : ∀ b : I, vec (u (0,b)) 1 = 0 ∧ vec (u (1,b)) 1 = 0 ∧
      vec (u (b,0)) 1 = 0 ∧ vec (u (b,1)) 1 = 0)
    (x : Sq → Fiber family (central hr hb)) (hx : ∀ p, (x p).val = liftPatch hr hb (u p)) :
    sheet x ∈ tests family (central hr hb) 1 := by
  let v (p : Sq) : J → ℂ := ![vec (u p) 1,vec (u p) 3]
  have he (p : Sq) : vec (u p) = ld (RingHom.id ℂ) a (v p) := by
    funext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl|rfl|rfl|rfl
    · exact (h p).1
    · rfl
    · exact (h p).2
    · rfl
  have hn (p : Sq) : ∃ i, v p i ≠ 0 := by
    by_contra! h0
    obtain ⟨k,hk⟩ := vec_ne (u p)
    rw [he] at hk
    have hv : ld (RingHom.id ℂ) a (v p) = 0 := by
      funext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl|rfl|rfl|rfl <;> simp [ld,h0]
    rw [hv] at hk; exact hk.ne_zero rfl
  let z (p : Sq) := pt (v p) (hn p)
  have hz : Continuous z := by
    apply pt_cont
    apply continuous_pi; intro j
    have hj : j=0 ∨ j=1 := by unfold J at *; omega
    rcases hj with rfl|rfl
    · exact (vec_cont r 1).comp hc
    · exact (vec_cont r 3).comp hc
  have hs (p q : Sq) (hp : vec (u p) 1 = 0) (hq : vec (u q) 1 = 0) : z p = z q := by
    have nz : v q 1 ≠ 0 := by
      obtain ⟨j,hj⟩ := hn q
      have hj' : j=0 ∨ j=1 := by unfold J at *; omega
      rcases hj' with rfl|rfl
      · exact (hj hq).elim
      · exact hj
    apply pt_same (c := v p 1 / v q 1)
    intro j
    have hj : j=0 ∨ j=1 := by unfold J at *; omega
    rcases hj with rfl|rfl
    · change vec (u p) 1 = vec (u q) 1 * _; rw [hp,hq,zero_mul]
    · field_simp
  obtain ⟨c,hc',he'⟩ := sheet_closed z hz (fun b =>
    ⟨hs _ _ (hB b).2.1 (hB b).1,hs _ _ (hB b).2.2.2 (hB b).2.2.1⟩)
  have ht : Good (-(r:ℂ)) := good_small (by simpa [abs_of_pos hr] using hr)
    (by simpa [abs_of_pos hr] using hb)
  obtain ⟨g,hg,hg'⟩ := exists_map ht ha
  have hg0 (b : Pt Z) : onPoints family (onPoints g b) = central hr hb := by
    apply mor_inj
    change (b.mor ≫ g.left) ≫ family.left = _
    rw [Category.assoc,hg,← Category.assoc,b.overBase,Category.id_comp]; rfl
  apply Submodule.subset_span
  refine ⟨Z,smooth,proper,g,hg,hg0,c,hc',?_⟩
  rw [he',push_sheet]
  apply congrArg sheet; funext p; apply Subtype.ext
  change onPoints g (z p) = (x p).val
  rw [hx]
  apply mor_inj
  rw [← cancel_mono ambient]
  obtain ⟨k,hk⟩ := vec_ne (u p)
  rw [liftPatch_eq hr hb _ k hk]
  have hh (v' : Vec) (t' : ℂ) (hv : v' = ld (RingHom.id ℂ) a (v p)) (ht' : t' = -(r:ℂ))
      (hn' : IsUnit (dataMap t' (RingHom.id ℂ) v' (MvPolynomial.X k))) :
      (onPoints g (z p)).mor ≫ ambient = PChart.point k (dataMap t' (RingHom.id ℂ) v') hn' := by
    subst v' t'; exact on_line hg' (hn p) k hn'
  exact hh _ _ (he p) (t p) (data_unit hk)
end Line
end DiskTest


section TwoLines
open Generic Line
open scoped unitInterval
variable {r : ℝ} (hr : 0 < r) (hb : r < 1/2)

abbrev L₁ := lineOne hr hb (coordinates hr hb)
abbrev L₂ := lineTwo hr hb (coordinates hr hb)
abbrev S₀ := central hr hb
abbrev D₁ := fiberDisk hr hb (coordinates hr hb) id (fun _ => rfl)
abbrev D₂ := fiberDisk hr hb (coordinates hr hb) (mirror hr) (fun _ => rfl)

lemma edge_zero (a b : I) (h : a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) :
    vec (lineDisk hr hb (a,b)) 1 = 0 := by
  have he : bump a (posV b) = 0 := by
    rcases h with h|h|h|h <;> simp [bump,posV,h]
    norm_num
  simp [vec,lineDisk,firstH,start,graphPt,he]

lemma first_test : L₁ hr hb ∈ tests family (S₀ hr hb) 1 := by
  apply patch_test hr hb (Or.inl rfl) (lineDisk hr hb) (lineDisk_param hr hb)
    (lineDisk_line hr hb) (lineDisk_continuous hr hb) _ (D₁ hr hb) (fun _ => rfl)
  intro b
  exact ⟨edge_zero hr hb _ _ (by simp),edge_zero hr hb _ _ (by simp),
    edge_zero hr hb _ _ (by simp),edge_zero hr hb _ _ (by simp)⟩

lemma second_test : L₂ hr hb ∈ tests family (S₀ hr hb) 1 := by
  let u := mirror hr ∘ lineDisk hr hb
  have h (p : Sq) : vec (u p) 0 = (-(r:ℂ))⁻¹ * vec (u p) 1 ∧ vec (u p) 2 = 0 := by
    obtain ⟨he,hz⟩ := lineDisk_line hr hb p
    refine ⟨?_,hz⟩
    change -(lineDisk hr hb p).val.2.2.1 = (-(r:ℂ))⁻¹ * -(lineDisk hr hb p).val.2.1
    rw [he,mul_neg,inv_mul_cancel_left₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))]
  have hB (a b : I) (he : a=0 ∨ a=1 ∨ b=0 ∨ b=1) : vec (u (a,b)) 1 = 0 := by
    change -(lineDisk hr hb (a,b)).val.2.1 = 0
    have hz : (lineDisk hr hb (a,b)).val.2.2.1 = 0 := edge_zero hr hb _ _ he
    rw [(lineDisk_line hr hb (a,b)).1,hz,mul_zero,neg_zero]
  apply patch_test hr hb (Or.inr rfl) u (lineDisk_param hr hb) h
    ((mirror_continuous hr).comp (lineDisk_continuous hr hb)) _ (D₂ hr hb) (fun _ => rfl)
  intro b
  exact ⟨hB _ _ (by simp),hB _ _ (by simp),hB _ _ (by simp),hB _ _ (by simp)⟩

theorem disproof_of_winding
    (h : ∀ r : ℝ, ∀ hr : 0 < r, ∀ hb : r < 1/2,
      ∃ a : Cochain (Fiber family (S₀ hr hb)) 2,
        Closed a ∧ Fixed family Set.univ (S₀ hr hb) a ∧ pair a (L₁ hr hb) ≠ pair a (L₂ hr hb)) :
    ¬ (type_of% @OMA.S_mo_495950.main) := by
  intro H
  obtain ⟨U,hU,ho,_,hF⟩ := H total parameterSpace family_variety parameter_variety
    parameter_smooth family family_flat family_proper Generic.family_normal 2
  obtain ⟨r,hr,hb,hc⟩ := small_radius (cofinite_param U hU ho)
  have hs : central hr hb ∈ U := (hc (-(r:ℂ)) (by simp [abs_of_pos hr])).choose_spec
  have hm : ∀ q : Patch r, patchParam hr hb q ∈ U :=
    fun q => (hc q.val.1 q.property.1).choose_spec
  obtain ⟨a,ha,hfix,hne⟩ := h r hr hb
  have ht := (hF _ hs a ha).mpr (fun γ _ => hfix γ (Set.subset_univ _))
  have he := (total_iff family _ hs a).mp ht _
    ((tests family _ 1).sub_mem (first_test hr hb) (second_test hr hb))
    (swept_lines hr hb (coordinates hr hb) U hm hs)
  exact hne (sub_eq_zero.mp (by rw [← map_sub];exact he))
end TwoLines


/- 对 t 和 1/t 分别使用射影坐标 [x−ty : z] 及其备用表达式。
对第一组取复共轭后作张量积。顶点附近另取一个依赖参数对数的非零线性泛函。 -/
namespace Pencil
open Generic Filter Set Topology
open scoped ComplexConjugate

abbrev Pair := ℂ × ℂ
abbrev Ix := Bool × Bool
abbrev Mat := Ix → ℂ
def entry (p : Pair) (i : Bool) : ℂ := if i then p.2 else p.1
def tensor (p q : Pair) : Mat := fun ij => conj (entry p ij.1) * entry q ij.2
def vol (z : ℂ) (M : Mat) : ℂ := z * M (false,false) + M (true,true)
def Proportional {E : Type} [SMul ℂ E] (v w : E) := ∃ c : ℂ, c ≠ 0 ∧ v = c • w

variable {E : Type} [AddCommGroup E] [Module ℂ E] {v w u : E}
lemma Proportional.refl (v : E) : Proportional v v := ⟨1,one_ne_zero,(one_smul _ _).symm⟩
lemma Proportional.symm (h : Proportional v w) : Proportional w v := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨_,inv_ne_zero hc,(inv_smul_smul₀ hc _).symm⟩
lemma Proportional.trans (h : Proportional u v) (h' : Proportional v w) :
    Proportional u w := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨_,mul_ne_zero ha hb,(mul_smul _ _ _).symm⟩
lemma Proportional.ne (h : Proportional u v) (hv : v ≠ 0) : u ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  exact smul_ne_zero hc hv

lemma tensor_ne {p q : Pair} (hp : p ≠ 0) (hq : q ≠ 0) : tensor p q ≠ 0 := by
  have h (p : Pair) (h : p ≠ 0) : ∃ i, entry p i ≠ 0 := by
    by_contra! he
    exact h (Prod.ext (he false) (he true))
  obtain ⟨i,hi⟩ := h p hp
  obtain ⟨j,hj⟩ := h q hq
  exact fun e => mul_ne_zero (by simpa using hi : conj (entry p i) ≠ 0)
    hj (congrFun e (i,j))

lemma tensor_prop {p p' q q' : Pair} (hp : Proportional p p') (hq : Proportional q q') :
    Proportional (tensor p q) (tensor p' q') := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  refine ⟨conj a*b,mul_ne_zero (by simpa using ha) hb,?_⟩
  funext ⟨i,j⟩
  cases i <;> cases j <;> simp [tensor,entry,smul_eq_mul] <;> ring

lemma vol_smul (z c : ℂ) (m : Mat) : vol z (c • m) = c * vol z m := by
  simp [vol,smul_eq_mul];ring

lemma pair_prop {p q : Pair} (hp : p ≠ 0) (hq : q ≠ 0) (he : p.1*q.2 = p.2*q.1) :
    Proportional p q := by
  suffices h : ∃ c : ℂ, p = c • q by
    obtain ⟨c,hc⟩ := h
    exact ⟨c,fun e => hp (hc.trans (by rw [e,zero_smul])),hc⟩
  by_cases h : q.1 = 0
  · have hn : q.2 ≠ 0 := fun e => hq (Prod.ext h e)
    rw [h,mul_zero] at he
    exact ⟨p.2/q.2,Prod.ext (by simp [h,(mul_eq_zero.mp he).resolve_right hn])
      (div_mul_cancel₀ _ hn).symm⟩
  refine ⟨p.1/q.1,Prod.ext (div_mul_cancel₀ _ h).symm ?_⟩
  change p.2 = p.1/q.1*q.2
  rw [div_mul_eq_mul_div,eq_div_iff h,he]

def mainPair (t : ℂ) (v : Vec) : Pair := (v 0 - t*v 1,v 2)
def tail (t x y : ℂ) := (x-t⁻¹*y)*(x-2*y)*(x-2⁻¹*y)
def auxPair (t : ℂ) (v : Vec) : Pair :=
  (v 3*v 0*v 1-v 2^3,tail t (v 0) (v 1))
def pen (t : ℂ) (v : Vec) : Pair := if mainPair t v = 0 then auxPair t v else mainPair t v
def penMat (t : ℂ) (v : Vec) : Mat := tensor (pen t v) (pen t⁻¹ v)

lemma alt_ne {t : ℂ} {v : Vec} (ht : Good t) (hv : Generic.tri v ≠ 0) (h : mainPair t v = 0) :
    auxPair t v ≠ 0 := by
  have hx : v 0 = t * v 1 := sub_eq_zero.mp (congrArg Prod.fst h)
  have hz : v 2 = 0 := congrArg Prod.snd h
  have hy : v 1 ≠ 0 := fun e => hv (by simp [Generic.tri,hx,e,hz])
  obtain ⟨_,h1,h2,h3,_⟩ := ht
  have hh : tail t (v 0) (v 1) ≠ 0 := by
    simp only [tail,hx,← sub_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) hy)
      (mul_ne_zero (sub_ne_zero.mpr h2) hy)) (mul_ne_zero (sub_ne_zero.mpr h3) hy)
  exact fun e => hh (congrArg Prod.snd e)

lemma inv_good {t : ℂ} (ht : Good t) : Good t⁻¹ := by
  unfold Good; rw [inv_inv]
  obtain ⟨a,b,c,d,e,f⟩ := ht
  exact ⟨inv_ne_zero a,b.symm,e,f,c,d⟩

lemma pen_ne {t : ℂ} {v : Vec} (ht : Good t) (hv : Generic.tri v ≠ 0) : pen t v ≠ 0 := by
  unfold pen; split
  · exact alt_ne ht hv ‹_›
  · assumption

lemma penMat_ne {t : ℂ} {v : Vec} (ht : Good t) (hv : Generic.tri v ≠ 0) : penMat t v ≠ 0 :=
  tensor_ne (pen_ne ht hv) (pen_ne (inv_good ht) hv)

lemma pen_alt {t : ℂ} {v : Vec} (hq : quartic t (v 0) (v 1) (v 2) (v 3) = 0)
    (ha : auxPair t v ≠ 0) : Proportional (auxPair t v) (pen t v) := by
  unfold pen; split
  · exact .refl _
  · apply pair_prop ha ‹_›
    simp only [auxPair,mainPair,tail]
    unfold quartic at hq
    linear_combination hq

lemma pen_smul (t : ℂ) (v : Vec) {c : ℂ} (hc : c ≠ 0) :
    Proportional (pen t (c • v)) (pen t v) := by
  have he : mainPair t (c • v) = c • mainPair t v := by
    ext <;> simp [mainPair,smul_eq_mul]; ring
  unfold pen; simp only [he,smul_eq_zero,or_iff_right hc]; split
  · refine ⟨c^3,pow_ne_zero _ hc,?_⟩
    ext <;> simp [auxPair,tail,smul_eq_mul] <;> ring
  · exact ⟨c,hc,rfl⟩

lemma penMat_prop (t : ℂ) {v w : Vec} (h : Proportional v w) :
    Proportional (penMat t v) (penMat t w) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact tensor_prop (pen_smul _ _ hc) (pen_smul _ _ hc)


def psi (p : Triple) := ‖p.2.1‖ / max (‖p.1‖+‖p.2.1‖) ‖p.2.2‖
def ph (l : ℂ) (p : Triple) := Complex.exp (psi p * (l - conj l))

lemma psi_smul {c : ℂ} (hc : c ≠ 0) (p : Triple) : psi (c • p) = psi p := by
  simp only [psi,Prod.smul_fst,Prod.smul_snd,norm_smul,← mul_add,
    ← mul_max_of_nonneg _ _ (norm_nonneg c)]
  rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

lemma ph_smul {c : ℂ} (hc : c ≠ 0) (l : ℂ) (p : Triple) : ph l (c • p) = ph l p := by
  rw [ph,psi_smul hc];rfl

lemma ph_cont {l : ℂ} {p : Triple} (hp : p ≠ 0) :
    ContinuousAt (fun z : ℂ × Triple => ph z.1 z.2) (l,p) := by
  have h : max (‖p.1‖ + ‖p.2.1‖) ‖p.2.2‖ ≠ 0 := by
    intro e
    have h1 := (max_le_iff.mp e.le)
    exact hp (Prod.ext (norm_le_zero_iff.mp (by linarith [h1.1,norm_nonneg p.2.1]))
      (Prod.ext (norm_le_zero_iff.mp (by linarith [h1.1,norm_nonneg p.1]))
        (norm_le_zero_iff.mp h1.2)))
  unfold ph psi; fun_prop (disch := exact h)

lemma ph_norm (l : ℂ) (p : Triple) : ‖ph l p‖ = 1 := by
  simp [ph,Complex.norm_exp]

def pack (p : Triple) : Vec := ![p.1,p.2.1,p.2.2,1]

def plain (t : ℂ) (p : Triple) := mainPair t (pack p)
def second (t c : ℂ) (p : Triple) : Pair :=
  (p.1*p.2.1 - c*p.2.2^3, c * tail t p.1 p.2.1)

lemma positive_pair (x z : ℂ) (h : x ≠ 0 ∨ z ≠ 0) :
    conj x*x + conj z*z ≠ 0 := by
  rw [Complex.conj_mul',Complex.conj_mul']
  norm_cast
  rcases h with hx|hz <;> positivity

lemma boundary_main {t l : ℂ} {p : Triple} (ht : t ≠ 0) (hl : Complex.exp l = t)
    (hp : p ≠ 0) (h : p.1 * p.2.1 = 0) :
    vol (ph l p) (tensor (plain t p) (plain t⁻¹ p)) ≠ 0 := by
  obtain ⟨x,y,z⟩ := p
  change x*y = 0 at h
  change ph l (x,y,z) * (conj (x-t*y)*(x-t⁻¹*y)) + conj z*z ≠ 0
  rcases (mul_eq_zero.mp h).symm with rfl | rfl
  · have e : ph l (x,0,z) = 1 := by simp [ph,psi]
    rw [e,mul_zero,mul_zero,sub_zero,one_mul]
    apply positive_pair
    by_contra! h; exact hp (by simp [h.1,h.2])
  · rw [zero_sub,zero_sub,map_neg,neg_mul_neg,map_mul]
    by_cases h : ‖z‖ ≤ ‖y‖
    · have hy : y ≠ 0 := by
        intro e
        rw [e,norm_zero,norm_le_zero_iff] at h
        exact hp (by simp [e,h])
      have he : psi (0,y,z) = 1 := by
        simp only [psi,norm_zero,zero_add,max_eq_left h,div_self (norm_ne_zero_iff.mpr hy)]
      have he' : ph l (0,y,z) * (conj t * conj y * (t⁻¹*y)) = conj y*y := by
        rw [ph,he,Complex.ofReal_one,one_mul,Complex.exp_sub,Complex.exp_conj,hl]
        have hn : conj t ≠ 0 := by simpa using ht
        field_simp
      rw [he']
      exact positive_pair _ _ (Or.inl hy)
    · intro e
      have hn := congrArg norm (eq_neg_of_add_eq_zero_left e)
      rw [norm_neg,norm_mul,ph_norm,one_mul,norm_mul,norm_mul,Complex.norm_conj,
        Complex.norm_conj,norm_mul,norm_inv,norm_mul,Complex.norm_conj] at hn
      have he : ‖y‖*‖y‖ = ‖z‖*‖z‖ := by
        rw [← hn]; have hh := norm_ne_zero_iff.mpr ht; field_simp
      nlinarith [norm_nonneg y,norm_nonneg z]

lemma boundary_second {p : Triple} (h : p.1*p.2.1 ≠ 0) (l t : ℂ) :
    vol (ph l p) (tensor (second t 0 p) (second t⁻¹ 0 p)) ≠ 0 := by
  simp only [vol,tensor,entry,second,zero_mul,sub_zero,if_true,if_false,
    Bool.false_eq_true,map_zero,mul_zero,add_zero]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by simpa using h) h)


def law (t : ℂ) (v : Vec) := quartic t (v 0) (v 1) (v 2) (v 3) = 0

lemma inv_law {t : ℂ} {v : Vec} (h : law t v) : law t⁻¹ v := by
  unfold law quartic at *
  rw [inv_inv,mul_comm (v 0 - t⁻¹ * v 1)]
  exact h

def model (b : Bool) (t c : ℂ) (p : Triple) : Pair :=
  if b then second t c p else plain t p

def modelMat (b : Bool) (t c : ℂ) (p : Triple) : Mat :=
  tensor (model b t c p) (model b t⁻¹ c p)

lemma model_prop (b : Bool) {t c : ℂ} {p : Triple} (hc : c ≠ 0)
    (hq : law t (pack (c • p))) (hn : model b t c p ≠ 0) :
    Proportional (model b t c p) (pen t (pack (c • p))) := by
  cases b
  · have h : mainPair t (pack (c • p)) = c • model false t c p := by
      ext <;> simp [mainPair,pack,model,plain,smul_eq_mul]; ring
    rw [pen,if_neg (show mainPair t (pack (c • p)) ≠ 0 from by rw [h]; exact smul_ne_zero hc hn),h]
    exact (Proportional.symm ⟨_,hc,rfl⟩)
  · have h : auxPair t (pack (c • p)) = c^2 • model true t c p := by
      ext <;> simp [auxPair,pack,model,second,tail,smul_eq_mul] <;> ring
    have e : Proportional (auxPair t (pack (c • p))) (model true t c p) :=
      ⟨_,pow_ne_zero _ hc,h⟩
    exact e.symm.trans (pen_alt hq (e.ne hn))

lemma modelMat_prop (b : Bool) {t c : ℂ} {p : Triple} (hc : c ≠ 0)
    (hq : law t (pack (c • p))) (hn : modelMat b t c p ≠ 0) :
    Proportional (modelMat b t c p) (penMat t (pack (c • p))) := by
  refine tensor_prop (model_prop b hc hq ?_) (model_prop b hc (inv_law hq) ?_)
  · intro h; apply hn; funext k; simp [modelMat,tensor,h,entry]
  · intro h; apply hn; funext k; simp [modelMat,tensor,h,entry]

lemma exists_model {p : Triple} (hp : p ≠ 0) :
    ∃ b : Bool, ∀ {l t : ℂ}, Complex.exp l = t →
      vol (ph l p) (modelMat b t 0 p) ≠ 0 := by
  by_cases h : p.1*p.2.1 = 0
  · exact ⟨false,fun {l t} e => boundary_main (e ▸ Complex.exp_ne_zero l) e hp h⟩
  · exact ⟨true,fun {l t} _ => boundary_second h _ _⟩

lemma contour {α : Type} {F : Filter α} {l c : α → ℂ} {p : α → Triple}
    {z : ℂ} {v : Triple} (hl : Tendsto l F (𝓝 z)) (hc : Tendsto c F (𝓝 0))
    (hp : Tendsto p F (𝓝 v)) (hv : v ≠ 0) (b : Bool) :
    Tendsto (fun a => vol (ph (l a) (p a)) (modelMat b (Complex.exp (l a)) (c a) (p a)))
      F (𝓝 (vol (ph z v) (modelMat b (Complex.exp z) 0 v))) := by
  let g (s : ℂ × ℂ × Triple) := modelMat b (Complex.exp s.1) s.2.1 s.2.2
  have hm (f : ℂ × ℂ × Triple → ℂ) (h : Continuous f) (hn : ∀ s, f s ≠ 0) :
      Continuous (fun s => model b (f s) s.2.1 s.2.2) := by
    cases b
    · simp [model,plain,mainPair,pack]; constructor <;> fun_prop
    · simp [model,second,tail]; constructor <;> fun_prop (disch := exact hn)
  have he := hm (fun s => Complex.exp s.1) (by fun_prop) (fun _ => Complex.exp_ne_zero _)
  have hi := hm (fun s => (Complex.exp s.1)⁻¹)
    (by fun_prop (disch := exact fun _ => Complex.exp_ne_zero _)) (fun _ => inv_ne_zero (Complex.exp_ne_zero _))
  have h (k : Ix) : Continuous (fun s => g s k) := by
    have H {P : ℂ × ℂ × Triple → Pair} (h : Continuous P) (i : Bool) :
        Continuous (fun s => entry (P s) i) := by
      cases i; exact h.fst; exact h.snd
    exact (continuous_star.comp (H he k.1)).mul (H hi k.2)
  have hg (k : Ix) := ((h k).tendsto (z,0,v)).comp (hl.prodMk_nhds (hc.prodMk_nhds hp))
  have hph := (ph_cont (l := z) hv).tendsto.comp (hl.prodMk_nhds hp)
  exact (hph.mul (hg (false,false))).add (hg (true,true))

lemma vol_ne {m n : Mat} {z : ℂ} (h : Proportional m n) (hn : vol z m ≠ 0) :
    vol z n ≠ 0 := by
  obtain ⟨c,_,rfl⟩ := h
  rw [vol_smul] at hn
  exact right_ne_zero_of_mul hn

lemma vol_ratio {m n : Mat} (x y : ℂ) (h : Proportional m n) :
    vol x m / vol y m = vol x n / vol y n := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [vol_smul,vol_smul,mul_div_mul_left _ _ hc]

def weight (l : ℂ) (p : Triple) := vol (ph l p) (penMat (Complex.exp l) (pack p))

lemma nonvanish {l : ℂ} :
    ∀ᶠ a in 𝓝 (l,(0 : Triple)), a.2 ≠ 0 → law (Complex.exp a.1) (pack a.2) →
      weight a.1 a.2 ≠ 0 := by
  by_contra h
  push Not at h
  let B : Set (ℂ × Triple) :=
    {a | a.2 ≠ 0 ∧ law (Complex.exp a.1) (pack a.2) ∧ weight a.1 a.2 = 0}
  have hh : (l,(0:Triple)) ∈ closure B := mem_closure_iff_frequently.mpr h
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hh
  let y (n : ℕ) := (z n).2
  let a (n : ℕ) := (z n).1
  let c (n : ℕ) := (‖y n‖ : ℂ)
  let p (n : ℕ) := (c n)⁻¹ • y n
  have hy (n : ℕ) : y n ≠ 0 := (hz n).1
  have he (n : ℕ) : c n ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hy n))
  have hs (n : ℕ) : p n ∈ Metric.sphere (0:Triple) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp [p,c,norm_smul,hy]
  obtain ⟨v,hv,u,hu,hp⟩ := (isCompact_sphere (0:Triple) 1).tendsto_subseq hs
  have hn : v ≠ 0 := by intro e; simp [e] at hv
  obtain ⟨b,hb⟩ := exists_model hn
  have ha : Tendsto a atTop (𝓝 l) := (continuous_fst.tendsto _).comp ht
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [Function.comp_def,c] using (Complex.continuous_ofReal.tendsto _).comp
      (show Tendsto y atTop (𝓝 0) from (continuous_snd.tendsto _).comp ht).norm
  have H := contour (ha.comp hu.tendsto_atTop) (hc.comp hu.tendsto_atTop) hp hn b
  obtain ⟨m,hm⟩ := (H.eventually_ne (hb (l := l) rfl)).exists
  let n := u m
  have hneq : vol (ph (a n) (p n)) (modelMat b (Complex.exp (a n)) (c n) (p n)) ≠ 0 := hm
  have hM : modelMat b (Complex.exp (a n)) (c n) (p n) ≠ 0 := by
    intro e; exact hneq (by rw [e];simp [vol])
  have e : c n • p n = y n := smul_inv_smul₀ (he n) _
  have hq : law (Complex.exp (a n)) (pack (c n • p n)) := by rw [e]; exact (hz n).2.1
  have hv' := vol_ne (modelMat_prop b (he n) hq hM) hneq
  rw [e,show ph (a n) (p n) = ph (a n) (y n) from ph_smul (inv_ne_zero (he n)) _ _] at hv'
  exact hv' (hz n).2.2


lemma dir_weight {α : Type} {D : Filter α} {p g : α → Triple} {v : Triple}
    {l m : ℂ} (he : Complex.exp m = Complex.exp l) (hp : Tendsto p D (𝓝 0))
    (hg : Tendsto g D (𝓝 v)) (hv : v ≠ 0)
    (hd : ∀ᶠ a in D, ∃ c : ℂ, c ≠ 0 ∧ p a = c • g a)
    (hq : ∀ᶠ a in D, law (Complex.exp l) (pack (p a))) :
    ∃ w : ℂ, w ≠ 0 ∧ Tendsto (fun a => weight l (p a) / weight m (p a)) D (𝓝 w) := by
  classical
  let c (a : α) := if h : ∃ r : ℂ, r ≠ 0 ∧ p a = r • g a then h.choose else 0
  have hc : ∀ᶠ a in D, c a ≠ 0 ∧ p a = c a • g a := by
    filter_upwards [hd] with a ha
    unfold c; rw [dif_pos ha];exact ha.choose_spec
  have h0 : Tendsto c D (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := hp.norm.div hg.norm (norm_ne_zero_iff.mpr hv)
    rw [norm_zero,zero_div] at h
    apply h.congr'
    filter_upwards [hc,hg.eventually_ne hv] with a ha hga
    rw [Pi.div_apply,ha.2,norm_smul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hga)]
  obtain ⟨b,hb⟩ := exists_model hv
  have H (k : ℂ) (hk : Complex.exp k = Complex.exp l) :
      Tendsto (fun a => vol (ph k (g a)) (modelMat b (Complex.exp l) (c a) (g a)))
        D (𝓝 (vol (ph k v) (modelMat b (Complex.exp l) 0 v))) := by
    rw [← hk]
    exact contour tendsto_const_nhds h0 hg hv b
  have hn := hb (l := l) rfl
  have hm := hb he
  refine ⟨_,div_ne_zero hn hm,((H l rfl).div (H m he) hm).congr' ?_⟩
  filter_upwards [hc,hq,(H l rfl).eventually_ne hn] with a ha hqa hna
  have hM : modelMat b (Complex.exp l) (c a) (g a) ≠ 0 := by
    intro eq; exact hna (by rw [eq]; simp [vol])
  rw [ha.2] at hqa
  have hh := modelMat_prop b ha.1 hqa hM
  simp only [weight,ha.2,ph_smul ha.1,he]
  exact vol_ratio _ _ hh


lemma main_select {t : ℂ} {v : Vec} (h : mainPair t v ≠ 0) :
    Proportional (mainPair t v) (pen t v) := by rw [pen,if_neg h]; exact .refl _

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
lemma pen_local {f : V → Vec} {l : V → ℂ} {x : V}
    (hf : ContinuousAt f x) (hl : ContinuousAt l x) (ht : Good (l x))
    (hx : Generic.tri (f x) ≠ 0) (hq : ∀ᶠ z in 𝓝 x, law (l z) (f z)) :
    ∃ p : V → Pair, ContinuousAt p x ∧ ∀ᶠ z in 𝓝 x, Proportional (p z) (pen (l z) (f z)) := by
  have h1 := continuousAt_pi.mp hf (1 : Fin 4)
  have h0 := continuousAt_pi.mp hf (0 : Fin 4)
  have h2 := continuousAt_pi.mp hf (2 : Fin 4)
  have h3 := continuousAt_pi.mp hf (3 : Fin 4)
  by_cases he : mainPair (l x) (f x) = 0
  · have h : ContinuousAt (fun z => auxPair (l z) (f z)) x := by
      exact (((h3.mul h0).mul h1).sub (h2.pow 3)).prodMk
        (((h0.sub ((hl.inv₀ ht.1).mul h1)).mul (h0.sub (continuousAt_const.mul h1))).mul
          (h0.sub (continuousAt_const.mul h1)))
    refine ⟨_,h,?_⟩
    filter_upwards [hq,h.eventually_ne (alt_ne ht hx he)] with z hz hz'
    exact pen_alt hz hz'
  · have h : ContinuousAt (fun z => mainPair (l z) (f z)) x := (h0.sub (hl.mul h1)).prodMk h2
    exact ⟨_,h,(h.eventually_ne he).mono fun _ h' => main_select h'⟩

lemma mat_local {f : V → Vec} {l : V → ℂ} {x : V}
    (hf : ContinuousAt f x) (hl : ContinuousAt l x) (ht : Good (l x))
    (hx : Generic.tri (f x) ≠ 0) (hq : ∀ᶠ z in 𝓝 x, law (l z) (f z)) :
    ∃ p : V → Mat, ContinuousAt p x ∧ ∀ᶠ z in 𝓝 x, Proportional (p z) (penMat (l z) (f z)) := by
  obtain ⟨p,hp,ep⟩ := pen_local hf hl ht hx hq
  obtain ⟨q,hq,eq⟩ := pen_local hf (hl.inv₀ ht.1) (inv_good ht) hx
    (hq.mono fun _ h => inv_law h)
  refine ⟨fun z => tensor (p z) (q z),?_,?_⟩
  · apply continuousAt_pi.mpr
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [tensor,entry] <;> fun_prop
  · filter_upwards [ep,eq] with z ha hb
    exact tensor_prop ha hb

def readout (z : ℂ) (m : Mat) (i : Option Ix) : ℂ :=
  match i with
  | some k => m k
  | none => vol z m

lemma readout_smul (z c : ℂ) (m : Mat) (i : Option Ix) :
    readout z (c • m) i = c * readout z m i := by
  cases i
  · exact vol_smul _ _ _
  · rfl

lemma readout_cont {z : V → ℂ} {m : V → Mat} {x : V}
    (hz : ContinuousAt z x) (hm : ContinuousAt m x) (i : Option Ix) :
    ContinuousAt (fun y => readout (z y) (m y) i) x := by
  cases i
  · exact (hz.mul (continuousAt_pi.mp hm (false,false))).add (continuousAt_pi.mp hm (true,true))
  · exact continuousAt_pi.mp hm _

lemma readout_ne {m n : Mat} (h : Proportional m n) (z : ℂ) (i : Option Ix) :
    readout z m i ≠ 0 ↔ readout z n i ≠ 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [readout_smul,mul_ne_zero_iff,and_iff_right hc]

lemma readout_ratio {m n : Mat} (h : Proportional m n) (x y : ℂ) (i j : Option Ix) :
    readout x m i / readout y m j = readout x n i / readout y n j := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [readout_smul,readout_smul,mul_div_mul_left _ _ hc]

structure Gauge (V : Type) [TopologicalSpace V] where
  M : V → Mat
  β : V → ℂ
  away : IsOpen {x | M x ≠ 0}
  bcont : ∀ x, M x ≠ 0 → ContinuousAt β x
  localM : ∀ x, M x ≠ 0 → ∃ p : V → Mat, ContinuousAt p x ∧
    ∀ᶠ y in 𝓝 x, Proportional (p y) (M y)
  near : ∀ x, M x = 0 → ∀ᶠ y in 𝓝 x, M y ≠ 0 → vol (β y) (M y) ≠ 0

namespace Gauge
variable (G : Gauge V)
open scoped Classical

def pick (m : Mat) : Option Ix :=
  if h : m = 0 then none else some (Classical.choose (show ∃ i, m i ≠ 0 from
    not_forall.mp (fun e => h (funext e))))

lemma pick_zero : pick 0 = none := by simp [pick]
lemma pick_ne {m : Mat} (h : m ≠ 0) : ∃ k, pick m = some k ∧ m k ≠ 0 := by
  unfold pick;rw [dif_neg h]
  exact ⟨_,rfl,Classical.choose_spec (show ∃ i, m i ≠ 0 from not_forall.mp (fun e => h (funext e)))⟩

def val (i : Option Ix) (x : V) : ℂ :=
  if G.M x = 0 ∧ i = none then 1 else readout (G.β x) (G.M x) i

lemma val_ne {x : V} (hx : G.M x ≠ 0) (i : Option Ix) :
    G.val i x = readout (G.β x) (G.M x) i := by simp [val,hx]
lemma val_zero {x : V} (hx : G.M x = 0) : G.val none x = 1 := by simp [val,hx]
lemma val_only {x : V} {i : Option Ix} (hx : G.M x = 0) (h : G.val i x ≠ 0) : i = none := by
  cases i
  · rfl
  · simp [val,hx,readout] at h

lemma val_pick (x : V) : G.val (pick (G.M x)) x ≠ 0 := by
  by_cases h : G.M x = 0
  · rw [h,pick_zero,G.val_zero h]; exact one_ne_zero
  obtain ⟨k,hk,e⟩ := pick_ne h
  rw [hk,G.val_ne h]; exact e

lemma eventual {x : V} (hx : G.M x ≠ 0) : ∀ᶠ y in 𝓝 x, G.M y ≠ 0 := G.away.mem_nhds hx

lemma op (i : Option Ix) : IsOpen {x | G.val i x ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  change G.val i x ≠ 0 at h
  by_cases hx : G.M x = 0
  · obtain rfl := G.val_only hx h
    filter_upwards [G.near x hx] with y hy
    by_cases he : G.M y = 0
    · rw [G.val_zero he]; exact one_ne_zero
    rw [G.val_ne he]; exact hy he
  obtain ⟨p,hp,e⟩ := G.localM x hx
  rw [G.val_ne hx,← readout_ne e.self_of_nhds] at h
  have hd := (readout_cont (G.bcont x hx) hp i).eventually_ne h
  filter_upwards [G.eventual hx,e,hd] with y hy ey dy
  rw [G.val_ne hy]
  exact (readout_ne ey _ _).mp dy

lemma ratio_cont (i j : Option Ix) (x : V) (hi : G.val i x ≠ 0) (hj : G.val j x ≠ 0) :
    ContinuousAt (fun y => G.val i y / G.val j y) x := by
  by_cases hx : G.M x = 0
  · rw [G.val_only hx hi,G.val_only hx hj]
    apply (continuousAt_const (y := (1:ℂ))).congr
    filter_upwards [(G.op none).mem_nhds (show G.val none x ≠ 0 by rw [G.val_zero hx];exact one_ne_zero)]
      with y hy
    exact (div_self hy).symm
  obtain ⟨p,hp,e⟩ := G.localM x hx
  rw [G.val_ne hx,← readout_ne e.self_of_nhds] at hj
  have h := readout_cont (G.bcont x hx) hp
  apply ((h i).div (h j) hj).congr
  filter_upwards [G.eventual hx,e] with y hy ey
  rw [G.val_ne hy,G.val_ne hy,Pi.div_apply,readout_ratio ey]

def charts : Charts true V where
  U i := {y | G.val (pick (G.M i)) y ≠ 0}
  e i y := Complex.log (G.val (pick (G.M i)) y)
  mem := G.val_pick
  op _ := G.op _
  reg i j x hi hj := by
    apply (show ContinuousAt (fun y => G.val (pick (G.M i)) y / G.val (pick (G.M j)) y) x
      from G.ratio_cont _ _ x hi hj).congr
    filter_upwards [(G.op _).mem_nhds hi,(G.op _).mem_nhds hj] with y hy h'y
    simp only [Function.comp_apply,Complex.exp_sub,Complex.exp_log (show G.val _ y ≠ 0 from hy),
      Complex.exp_log (show G.val _ y ≠ 0 from h'y)]

lemma exp_e {x y : V} (h : y ∈ G.charts.U x) :
    Complex.exp (G.charts.e x y) = G.val (pick (G.M x)) y := Complex.exp_log h

end Gauge


namespace Gauge
variable (G : Gauge V)
open scoped Classical

lemma disk_frame {p : W → V} {A : W → Mat} {z : W → ℂ}
    (hp : Continuous p) (hA : Continuous A) (hz : Continuous z)
    (he : ∀ t, G.M (p t) ≠ 0 → Proportional (G.M (p t)) (A t) ∧ G.β (p t) = z t)
    (h0 : ∀ t, G.M (p t) = 0 → vol (z t) (A t) ≠ 0) :
    ∃ s : W → ℂ, G.charts.Frame p s ∧
      ∀ t, G.M (p t) = 0 → Complex.exp (s t) = (vol (z t) (A t))⁻¹ := by
  have H (t : W) : ∃ c : ℂ, c ≠ 0 ∧ (G.M (p t) = 0 → c = (vol (z t) (A t))⁻¹) ∧
      ∀ i, G.val i (p t) ≠ 0 → G.val i (p t) = c * readout (z t) (A t) i := by
    by_cases h : G.M (p t) = 0
    · refine ⟨_,inv_ne_zero (h0 t h),fun _ => rfl,fun i hi => ?_⟩
      rw [G.val_only h hi,G.val_zero h,readout,inv_mul_cancel₀ (h0 t h)]
    · obtain ⟨⟨c,hc,e⟩,eb⟩ := he t h
      refine ⟨_,hc,fun hh => (h hh).elim,fun i _ => ?_⟩
      rw [G.val_ne h i,e,eb,readout_smul]
  choose c hc e ec using H
  refine ⟨fun t => Complex.log (c t),?_,fun t h => (Complex.exp_log (hc t)).trans (e t h)⟩
  intro t i hi
  let j := pick (G.M i)
  have hn (u : W) (hu : p u ∈ G.charts.U i) : readout (z u) (A u) j ≠ 0 := by
    have h : G.val j (p u) ≠ 0 := hu
    rw [ec u j h] at h
    exact right_ne_zero_of_mul h
  change ContinuousAt (fun u => Complex.exp (Complex.log (c u) - G.charts.e i (p u))) t
  apply ((readout_cont hz.continuousAt hA.continuousAt j).inv₀ (hn t hi)).congr
  filter_upwards [hp.continuousAt.preimage_mem_nhds ((G.charts.op i).mem_nhds hi)] with u hu
  rw [Complex.exp_sub,Complex.exp_log (hc u),G.exp_e hu,ec u _ hu]
  change _ = c u / (c u * readout (z u) (A u) j)
  rw [div_mul_eq_div_div,div_self (hc u),one_div]
  rfl
end Gauge

end Pencil

namespace Pencil
open Generic Filter Set Topology OMA.S_mo_495950
open scoped unitInterval ComplexConjugate

def matrix (x : Pt total) := penMat (τ x) (repVec x)
def vertexCoord (x : Pt total) := affineTri (repVec x)

lemma tri_cont : Continuous Generic.tri := by unfold Generic.tri;fun_prop

lemma mat_rep {x : Pt total} {v : Vec} (h : Rep x v) :
    Proportional (matrix x) (penMat (τ x) v) :=
  penMat_prop _ ((repVec_rep x).scale h)

lemma ph_rep {x : Pt total} {v : Vec} (h : Rep x v) (l : ℂ) :
    ph l (Generic.tri (repVec x)) = ph l (Generic.tri v) := by
  obtain ⟨c,hc,e⟩ := (repVec_rep x).scale h
  rw [e]; exact ph_smul hc l (Generic.tri v)

lemma mat_zero (x : Pt total) : matrix x = 0 ↔ vertexCoord x = 0 := by
  rw [vertexCoord,affineTri_zero]
  constructor
  · exact fun h => Classical.byContradiction fun hv => penMat_ne (par_good (onPoints family x)) hv h
  · intro h
    simp only [Generic.tri,Prod.mk_eq_zero] at h
    funext k
    simp [matrix,penMat,tensor,pen,mainPair,auxPair,entry,tail,h.1,h.2.1,h.2.2]

lemma away_open : IsOpen {x | matrix x ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨_,_,_,v,_,_,hv,h⟩ := local_rep x
  have he : Generic.tri (v x) ≠ 0 :=
    mt (fun e => (mat_zero _).mpr ((zeros h.self_of_nhds.1).mpr e)) hx
  filter_upwards [h,(tri_cont.continuousAt.comp hv).eventually_ne he] with y hy hy'
  exact fun e => hy' ((zeros hy.1).mp ((mat_zero _).mp e))

lemma vertex_local {x : Pt total} (h : vertexCoord x = 0) :
    ContinuousAt vertexCoord x ∧ ∀ᶠ y in 𝓝 x, Rep y (pack (vertexCoord y)) ∧
      law (τ y) (pack (vertexCoord y)) := by
  obtain ⟨_,_,_,v,_,i,hv,he⟩ := local_rep x
  have hx := he.self_of_nhds
  have hi := index_three ((zeros hx.1).mp h) hx.2.1
  subst i
  constructor
  · apply (tri_cont.continuousAt.comp hv).congr
    exact he.mono fun y hy => (affineTri_eq hy.1 hy.2.1).symm
  · filter_upwards [he] with y hy
    have eq : pack (vertexCoord y) = v y := by
      rw [vertexCoord,affineTri_eq hy.1 hy.2.1]
      funext j
      have H : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases H with rfl|rfl|rfl|rfl
      · rfl
      · rfl
      · rfl
      · exact hy.2.1.symm
    rw [eq]
    exact ⟨hy.1,hy.2.2.1⟩

variable {V : Type} [TopologicalSpace V] {p : V → Pt total} {l : V → ℂ}

lemma mat_local_pt {x : Pt total} (hx : matrix x ≠ 0) :
    ∃ m : Pt total → Mat, ContinuousAt m x ∧ ∀ᶠ y in 𝓝 x, Proportional (m y) (matrix y) := by
  obtain ⟨_,_,_,v,_,_,hv,h⟩ := local_rep x
  have he : Generic.tri (v x) ≠ 0 :=
    mt (fun e => (mat_zero _).mpr ((zeros h.self_of_nhds.1).mpr e)) hx
  have ht : Continuous τ := par_cont.comp (onPoints_continuous family)
  obtain ⟨m,hm,em⟩ := mat_local hv ht.continuousAt (par_good _) he (h.mono fun _ hy => hy.2.2.1)
  exact ⟨_,hm,(em.and h).mono fun _ hy => hy.1.trans (mat_rep hy.2.1).symm⟩

def factorPhase (l : ℂ) (x : Pt total) := ph l (Generic.tri (repVec x))

lemma phase_cont (hp : Continuous p) (hl : Continuous l) (x : V) (hx : matrix (p x) ≠ 0) :
    ContinuousAt (fun y => factorPhase (l y) (p y)) x := by
  obtain ⟨_,_,_,v,_,_,hv,h⟩ := local_rep (p x)
  have he : Generic.tri (v (p x)) ≠ 0 :=
    mt (fun e => (mat_zero _).mpr ((zeros h.self_of_nhds.1).mpr e)) hx
  apply ((ph_cont (l := l x) he).comp (f := fun y => (l y, Generic.tri (v (p y)))) (x := x)
    (hl.continuousAt.prodMk (tri_cont.continuousAt.comp (hv.comp hp.continuousAt)))).congr
  filter_upwards [hp.continuousAt.eventually h] with y hy
  exact (ph_rep hy.1 _).symm

def gauge (hp : Continuous p) (hl : Continuous l) (hel : ∀ x, Complex.exp (l x) = τ (p x)) :
    Gauge V where
  M x := matrix (p x)
  β x := factorPhase (l x) (p x)
  away := away_open.preimage hp
  bcont := phase_cont hp hl
  localM x hx := by
    obtain ⟨m,hm,em⟩ := mat_local_pt hx
    exact ⟨m ∘ p,hm.comp hp.continuousAt,hp.continuousAt.eventually em⟩
  near x hx := by
    have hz := (mat_zero _).mp hx
    obtain ⟨hc,he⟩ := vertex_local hz
    have ht : Tendsto (fun y => (l y,vertexCoord (p y))) (𝓝 x) (𝓝 (l x,(0:Triple))) := by
      rw [← hz];exact (hl.continuousAt).prodMk (hc.comp hp.continuousAt)
    filter_upwards [ht.eventually nonvanish,hp.continuousAt.eventually he] with y hy hy'
    intro hn
    have hq : law (Complex.exp (l y)) (pack (vertexCoord (p y))) := by rw [hel];exact hy'.2
    have hw : weight (l y) (vertexCoord (p y)) ≠ 0 :=
      hy (mt (mat_zero _).mpr hn) hq
    rw [weight,hel] at hw
    change vol (ph (l y) (Generic.tri (repVec (p y)))) (matrix (p y)) ≠ 0
    rw [ph_rep hy'.1]
    exact vol_ne (mat_rep hy'.1).symm hw


def fiberGauge (s : Pt parameterSpace) (l : ℂ) (h : Complex.exp l = par s) :
    Gauge (Fiber family s) :=
  gauge (p := Subtype.val) (l := fun _ => l) continuous_subtype_val continuous_const
    (fun y => by rw [τ,y.property,h])

def link (l m : ℂ) (x : Pt total) :=
  vol (factorPhase l x) (matrix x) / vol (factorPhase m x) (matrix x)

lemma link_limit (s : Pt parameterSpace) (l m : ℂ)
    (hl : Complex.exp l = par s) (hm : Complex.exp m = par s)
    (y : Fiber family s) (hy : F s y = 0)
    (u : ℂ → Fiber family s) (t : ℂ) (he : u t = y) (hu : ContinuousAt u t)
    (g : ℂ → Triple) (hg : ContinuousAt g t) (hv : g t ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] t, ∃ c : ℂ, c ≠ 0 ∧ F s (u z) = c • g z) :
    ∃ w : ℂ, w ≠ 0 ∧ Tendsto (fun z => link l m (u z).val) (𝓝[≠] t) (𝓝 w) := by
  subst y
  obtain ⟨hc,hq⟩ := vertex_local (x := (u t).val) hy
  have cont := continuous_subtype_val.continuousAt.comp hu
  have hn : Tendsto (fun z => F s (u z)) (𝓝[≠] t) (𝓝 0) := by
    rw [← hy];exact ((hc.comp continuous_subtype_val.continuousAt).comp hu).continuousWithinAt
  have h' := (cont.continuousWithinAt (s := {t}ᶜ)).tendsto.eventually hq
  have ht (z : ℂ) : τ (u z).val = par s := by rw [τ,(u z).property]
  have hq' : ∀ᶠ z in 𝓝[≠] t, law (Complex.exp l) (pack (F s (u z))) := by
    filter_upwards [h'] with z hz
    rw [hl,← ht z]; exact hz.2
  obtain ⟨w,hw,hw'⟩ := dir_weight (hm.trans hl.symm) hn hg.continuousWithinAt hv h hq'
  refine ⟨w,hw,hw'.congr' ?_⟩
  filter_upwards [h'] with z hz
  have hr : Rep (u z).val (pack (vertexCoord (u z).val)) := hz.1
  change weight l (vertexCoord (u z).val) / weight m (vertexCoord (u z).val) = _
  rw [weight,weight,hl,hm,← ht z,link,factorPhase,factorPhase,ph_rep hr l,ph_rep hr m]
  exact (vol_ratio _ _ (mat_rep hr)).symm

lemma link_dir (s : Pt parameterSpace) (l m : ℂ)
    (hl : Complex.exp l = par s) (hm : Complex.exp m = par s)
    (x : Fiber family s) (hx : F s x = 0) :
    Directional (F s) (fun z => link l m z.val) x := by
  have hz := (mat_zero x.val).mpr hx
  have H (b : ℂ) (hb : Complex.exp b = par s) :
      ∀ᶠ y in 𝓝 x, F s y ≠ 0 → vol (factorPhase b y.val) (matrix y.val) ≠ 0 :=
    ((fiberGauge s b hb).near x hz).mono fun y h hn => h (mt (mat_zero y.val).mp hn)
  filter_upwards [H l hl,H m hm] with y hy hy'
  refine ⟨?_,link_limit s l m hl hm y⟩
  intro he
  have hn := mt (mat_zero y.val).mp he
  obtain ⟨p,hp,hq⟩ := mat_local_pt hn
  let a : Fiber family s → Mat := fun z => p z.val
  have ha : ContinuousAt a y := hp.comp continuous_subtype_val.continuousAt
  have hc (b : ℂ) : ContinuousAt (fun z : Fiber family s => vol (factorPhase b z.val) (a z)) y :=
    readout_cont (phase_cont continuous_subtype_val (continuous_const (y := b)) y hn) ha none
  refine ⟨?_,div_ne_zero (hy he) (hy' he)⟩
  have hm' : vol (factorPhase m y.val) (a y) ≠ 0 := vol_ne hq.self_of_nhds.symm (hy' he)
  apply ((hc l).div (hc m) hm').congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually hq] with z hz
  exact vol_ratio _ _ hz

def alongGauge (γ : C(unitInterval,Pt parameterSpace)) (l : C(unitInterval,ℂ))
    (hl : ∀ t, Complex.exp (l t) = par (γ t)) : Gauge (Along family γ) :=
  gauge (p := fun z => z.val.2) (l := fun z => l z.val.1)
    (by fun_prop) (by fun_prop) (fun z => by rw [hl,τ,z.property])

lemma compat {γ : C(unitInterval,Pt parameterSpace)} {s : Pt parameterSpace} {a : ℂ}
    (ha : Complex.exp a = par s) (l : C(unitInterval,ℂ))
    (hl : ∀ t, Complex.exp (l t) = par (γ t)) (t : unitInterval) (ht : γ t = s) :
    CompatibleAt (fiberGauge s a ha).charts (alongGauge γ l hl).charts t ht (F s)
      (fun z => link a (l t) z.val) := by
  have hb : Complex.exp (l t) = par s := by rw [hl,ht]
  let A := fiberGauge s a ha
  let B := alongGauge γ l hl
  let q := EndMap family t ht
  have hq : Continuous q := by unfold q EndMap;fun_prop
  refine ⟨?_,link_dir s a (l t) ha hb,?_,?_⟩
  · convert away_open.preimage (continuous_subtype_val (p := fun z => onPoints family z = s)) using 1
    ext z; exact not_congr (mat_zero z.val).symm
  · intro z hz
    obtain ⟨k,hk,_⟩ := Gauge.pick_ne (mt (mat_zero z.val).mp hz)
    apply (show Reg true (fun _ : Fiber family s => (0:ℂ)) z from
      by change ContinuousAt (fun _ => Complex.exp 0) z; exact continuousAt_const).congr
    filter_upwards [A.eventual (x := z) (mt (mat_zero z.val).mp hz)] with y hy
    change 0 = Complex.log (A.val (Gauge.pick (matrix z.val)) y) -
      Complex.log (B.val (Gauge.pick (matrix z.val)) (q y))
    rw [hk,A.val_ne hy,B.val_ne (x := q y) hy]
    exact (sub_self _).symm
  · intro z hz
    have he : matrix z.val = 0 := (mat_zero z.val).mpr hz
    filter_upwards [(A.charts.op z).mem_nhds (A.charts.mem z),
      hq.continuousAt.preimage_mem_nhds ((B.charts.op (q z)).mem_nhds (B.charts.mem (q z)))]
      with y hy hy'
    rw [Complex.exp_sub,A.exp_e hy,B.exp_e hy']
    change A.val (Gauge.pick (matrix z.val)) y / B.val (Gauge.pick (matrix z.val)) (q y) = _
    rw [he,Gauge.pick_zero]
    split
    · rename_i h
      have hm := (mat_zero y.val).mpr h
      rw [A.val_zero hm,B.val_zero (x := q y) hm,div_one]
    · rename_i h
      have hm := mt (mat_zero y.val).mp h
      rw [A.val_ne hm,B.val_ne (x := q y) hm]; rfl

theorem invariant (s : Pt parameterSpace) (a : ℂ) (ha : Complex.exp a = par s)
    (m : ℂ →ₗ[ℚ] ℚ) : Fixed family Set.univ s ((fiberGauge s a ha).charts.chern m) := by
  apply fixed_chern (regular s) _ m
  intro γ _ e₀ e₁
  let f : C(unitInterval,ℂ) := ⟨fun t => par (γ t),par_cont.comp γ.continuous⟩
  have hf : Complex.exp a = f 0 := by change _ = par (γ 0);rw [e₀,ha]
  let : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
  let : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨l,⟨_,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f hf
    (fun t => (par_good _).1)
  have he (t : unitInterval) : Complex.exp (l t) = par (γ t) := congrFun hl t
  exact ⟨_,_,_,compat ha l he _ e₀,compat ha l he _ e₁⟩

end Pencil

/- 沿左边取 log (−w)，其余三边取 log w。相邻边的端点项仅在两个左角留下差值。 -/
namespace Winding
open scoped unitInterval ComplexConjugate
open Filter Topology

variable {V : Type} [TopologicalSpace V] (B : Charts true V) (p : Sq → V) (s : Sq → ℂ)

def term (e : Cell Sq 1) := correction (B.chosen (p ∘ e) - s ∘ e)

lemma value (hp : Continuous p) (hs : B.Frame p s) :
    B.curvature (p ∘ lo) - B.curvature (p ∘ hi) =
      term B p s (vert 1) - term B p s (vert 0) -
      term B p s (horiz 1) + term B p s (horiz 0) := by
  have hL : Continuous lo := ct_sqTri _ _
  have hH : Continuous hi := ct_sqTri _ _
  rw [B.curvature_eq (hp.comp hL) (hs.comp hL), B.curvature_eq (hp.comp hH) (hs.comp hH)]
  change term B p s (lo ∘ face 0) - term B p s (lo ∘ face 1) + term B p s (lo ∘ face 2) -
    (term B p s (hi ∘ face 0) - term B p s (hi ∘ face 1) + term B p s (hi ∘ face 2)) = _
  have h1 : ![(0:Fin 2),1,1] ∘ (0:Fin 3).succAbove = fun _ => 1 := by
    funext i; fin_cases i <;> rfl
  have h2 : ![(0:Fin 2),0,1] ∘ (2:Fin 3).succAbove = fun _ => 0 := by
    funext i; fin_cases i <;> rfl
  have h3 : ![(0:Fin 2),1,1] ∘ (1:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  have h4 : ![(0:Fin 2),0,1] ∘ (1:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  have h5 : ![(0:Fin 2),1,1] ∘ (2:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  have h6 : ![(0:Fin 2),0,1] ∘ (0:Fin 3).succAbove = id := by
    funext i; fin_cases i <;> rfl
  unfold lo hi face
  rw [faceSq,faceSq,faceSq,faceSq,faceSq,faceSq]
  simp only [h1,h2,h3,h4,h5,h6,edge_const,stdSimplex.map_id_apply]
  unfold vert horiz
  norm_num
  ring

lemma term_diff (hp : Continuous p) (hs : B.Frame p s)
    (e f : Cell Sq 1) (he : Continuous e) (hf : Continuous f) (h : p ∘ e = p ∘ f) :
    term B p s e - term B p s f = correction (s ∘ f - s ∘ e) := by
  unfold term
  rw [← correction_sub (Charts.phase_diff (B.chosen_frame (hp.comp he)) (hs.comp he))
    (Charts.phase_diff (B.chosen_frame (hp.comp hf)) (hs.comp hf)),h,
    sub_sub_sub_cancel_left]

def changeLog (x y : ℂ) :=
  Complex.log (-y) - Complex.log (-x) - Complex.log y + Complex.log x

def Rim (p : Sq) : Prop := p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1

lemma along_edge {s w : Sq → ℂ} {c : ℂ} (hc : c ≠ 0) (hw : Continuous w)
    (hs : ∀ x, Rim x → Complex.exp (s x) = c / w x)
    (e : Cell Sq 1) (he : Continuous e) (hr : ∀ t, Rim (e t))
    (a : ℂ) (ha : a ≠ 0) (hw' : ∀ t, a * w (e t) ∈ Complex.slitPlane) :
    correction (s ∘ e) = ends (s ∘ e) + ends (fun t => Complex.log (a * w (e t))) ∧
    Phase (s ∘ e) := by
  let l (t : Simplex 1) := Complex.log (c*a) - Complex.log (a * w (e t))
  have hl : Continuous l := continuous_const.sub
    ((continuous_const.mul (hw.comp he)).clog hw')
  have H (t) : Complex.exp (l t) = Complex.exp ((s ∘ e) t) := by
    have hn : a * w (e t) ≠ 0 := Complex.slitPlane_ne_zero (hw' t)
    unfold l; rw [Complex.exp_sub,Complex.exp_log (mul_ne_zero hc ha),Complex.exp_log hn,
      Function.comp_apply,hs _ (hr t),mul_comm c,mul_div_mul_left _ _ ha]
  exact ⟨(correction_eq hl H).trans (by unfold ends l; abel),hl.cexp.congr H⟩

lemma formula (hp : Continuous p) (hs : B.Frame p s) (hside : Sides p)
    (c : ℂ) (hc : c ≠ 0) (w : Sq → ℂ) (hw : Continuous w)
    (expS : ∀ x, Rim x → Complex.exp (s x) = c / w x)
    (h0 : ∀ y, (w (0,y)).re < 0) (h1 : ∀ y, 0 < (w (1,y)).re)
    (h2 : ∀ x, (w (x,0)).im ≠ 0) (h3 : ∀ x, (w (x,1)).im ≠ 0) :
    B.curvature (p ∘ lo) - B.curvature (p ∘ hi) = changeLog (w (0,0)) (w (0,1)) := by
  have hv (a : I) : Continuous (vert a) :=
    continuous_const.prodMk stdSimplexHomeomorphUnitInterval.continuous
  have hh (a : I) : Continuous (horiz a) :=
    stdSimplexHomeomorphUnitInterval.continuous.prodMk continuous_const
  have hv' : p ∘ vert 1 = p ∘ vert 0 := funext fun z => (hside (unitEdge z)).1
  have hh' : p ∘ horiz 1 = p ∘ horiz 0 := funext fun z => (hside (unitEdge z)).2
  have v0 := along_edge hc hw expS _ (hv 0) (fun _ => Or.inl rfl) (-1) (by norm_num) (fun t => by
    simp only [neg_mul,one_mul]
    exact Or.inl (by rw [Complex.neg_re]; exact neg_pos.mpr (h0 _)))
  have v1 := along_edge hc hw expS _ (hv 1) (fun _ => Or.inr (Or.inl rfl)) 1 one_ne_zero
    (fun _ => by rw [one_mul]; exact Or.inl (h1 _))
  have e0 := along_edge hc hw expS _ (hh 0) (fun _ => Or.inr (Or.inr (Or.inl rfl))) 1 one_ne_zero
    (fun _ => by rw [one_mul]; exact Or.inr (h2 _))
  have e1 := along_edge hc hw expS _ (hh 1) (fun _ => Or.inr (Or.inr (Or.inr rfl))) 1 one_ne_zero
    (fun _ => by rw [one_mul]; exact Or.inr (h3 _))
  rw [value B p s hp hs,(show ∀ a b c : ℂ, a-b+c=a-(b-c) from by intros;abel),
    term_diff B p s hp hs _ _ (hv 1) (hv 0) hv',
    term_diff B p s hp hs _ _ (hh 1) (hh 0) hh',
    correction_sub v0.2 v1.2,correction_sub e0.2 e1.2,v0.1,v1.1,e0.1,e1.1]
  have hE0 : unitEdge (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = 0 := rfl
  have hE1 : unitEdge (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = 1 := rfl
  simp only [ends,Function.comp_apply,vert,horiz,hE0,hE1,changeLog,one_mul,neg_mul]
  abel

lemma sign {x y : ℂ} (hx : x.im < 0) (hy : 0 < y.im) :
    (changeLog x y).im < 0 := by
  have h1 := Complex.arg_neg_iff.mpr hx
  have h2 := Complex.arg_neg_iff.mpr (show (-y).im < 0 by simp [hy])
  have h3 : 0 ≤ (-x).arg := not_lt.mp (mt Complex.arg_neg_iff.mp (by simp [hx.le]))
  have h4 : 0 ≤ y.arg := not_lt.mp (mt Complex.arg_neg_iff.mp (not_lt.mpr hy.le))
  simp only [changeLog,Complex.add_im,Complex.sub_im,Complex.log_im];linarith
end Winding


namespace Pencil
open Generic Winding Filter Topology
open scoped unitInterval ComplexConjugate

def axis (a : ℂ) (v : Vec) := v 0 = a*v 1 ∧ v 2 = 0

def linePair (a : ℂ) (v : Vec) : Pair :=
  (a * v 3, ((a-a⁻¹)*(a-2)*(a-2⁻¹)) * v 1)

def lineMat (b : Bool) (a : ℂ) (v : Vec) :=
  if b then tensor (linePair a v) (1,0) else tensor (1,0) (linePair a v)

def flipScalar (b : Bool) (z : ℂ) := if b then conj z else z

lemma lineMat_vol (b : Bool) (a z : ℂ) (v : Vec) :
    vol z (lineMat b a v) = z * flipScalar b a * flipScalar b (v 3) := by
  cases b <;> simp [vol,lineMat,tensor,entry,linePair,flipScalar,mul_assoc]

lemma lineMat_cont {a : ℂ} {v : Sq → Vec} (hc : Continuous v) (b : Bool) :
    Continuous (fun x => lineMat b a (v x)) := by
  have hc' : Continuous (fun x => linePair a (v x)) := by unfold linePair;fun_prop
  apply continuous_pi
  rintro ⟨i,j⟩
  cases b <;> cases i <;> cases j <;> simp [lineMat,tensor,entry] <;> fun_prop

lemma on_pen {a : ℂ} {v : Vec} (h : axis a v) (hv : v 1 ≠ 0) :
    Proportional (pen a v) (linePair a v) := by
  obtain ⟨hx,hz⟩ := h
  have he : mainPair a v = 0 := by simp [mainPair,hx,hz]
  rw [pen,if_pos he]
  refine ⟨_,pow_ne_zero 2 hv,?_⟩
  ext <;> simp [auxPair,tail,linePair,hx,hz,smul_eq_mul] <;> ring

lemma off_pen {a : ℂ} {v : Vec} (ha : Good a) (h : axis a v) (hv : v 1 ≠ 0) :
    Proportional (pen a⁻¹ v) ((1,0) : Pair) := by
  obtain ⟨hx,hz⟩ := h
  have he : mainPair a⁻¹ v = ((a-a⁻¹)*v 1,0) := by simp [mainPair,hx,hz,sub_mul]
  have hn := mul_ne_zero (sub_ne_zero.mpr ha.2.1) hv
  rw [pen,if_neg (show mainPair a⁻¹ v ≠ 0 from by rw [he]; simp [hn]),he]
  exact ⟨_,hn,by simp [smul_eq_mul]⟩

def slope (b : Bool) (t : ℂ) := if b then t else t⁻¹
lemma line_prop {t : ℂ} {v : Vec} (ht : Good t) {b : Bool} (h : axis (slope b t) v)
    (hv : v 1 ≠ 0) : Proportional (penMat t v) (lineMat b (slope b t) v) := by
  cases b
  · have he := off_pen (inv_good ht) h hv
    rw [inv_inv] at he
    exact tensor_prop he (on_pen h hv)
  · exact tensor_prop (on_pen h hv) (off_pen ht h hv)

lemma zero_axis {s : Pt parameterSpace} {x : Fiber family s} {v : Vec} {a : ℂ}
    (h : Rep x.val v) (ha : axis a v) : matrix x.val = 0 ↔ v 1 = 0 := by
  rw [mat_zero,vertexCoord,zeros h]
  obtain ⟨hx,hz⟩ := ha
  simp [Generic.tri,hx,hz]; aesop

lemma ph_axis {x : Pt total} {v : Vec} {a : ℂ} (h : Rep x v) (ha : axis a v)
    (hv : v 1 ≠ 0) (l : ℂ) : factorPhase l x = ph l (a,1,0) := by
  rw [factorPhase,ph_rep h]
  have he : Generic.tri v = v 1 • ((a,1,0) : Triple) := by
    obtain ⟨hx,hz⟩ := ha
    simp [Generic.tri,hx,hz,smul_eq_mul,mul_comm]
  rw [he,ph_smul hv]


lemma pt_vertex {x y : Pt total} {v w : Vec} (hx : Rep x v) (hy : Rep y w)
    (h : Generic.tri v = 0) (h' : Generic.tri w = 0)
    (hb : onPoints family x = onPoints family y) : x = y := by
  obtain ⟨i,f,ef,hi,hf⟩ := hx
  obtain ⟨j,g,eg,hj,hg⟩ := hy
  have h3 (u : Vec) (k : Fin 4) (hu : Generic.tri u = 0) (hk : u k ≠ 0) : k = 3 := by
    simp only [Generic.tri,Prod.mk_eq_zero] at hu
    by_contra hn
    have hc : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hc with rfl|rfl|rfl <;> simp_all
  obtain rfl := h3 v i h hi
  obtain rfl := h3 w j h' hj
  have H (z : Pt total) (l : PChart.RC R (3:Fin 4) →+* ℂ)
      (he : AlgebraicGeometry.Spec.map (CommRingCat.ofHom l) ≫ PChart.ι R (3:Fin 4) = z.mor ≫ ambient) :
      l.comp (PChart.coef R 3) = parMap (onPoints family z) := by
    apply spec_hom_inj
    rw [CommRingCat.ofHom_comp,AlgebraicGeometry.Spec.map_comp,← PChart.i_proj,← Category.assoc,he]
    change (z.mor ≫ emb ≫ genericPoint.imageι) ≫ pi3 = _
    rw [Category.assoc,Category.assoc]
    change z.mor ≫ emb ≫ projection = _
    rw [emb_comp,spec_parMap]
    rfl
  have eq : f = g := by
    apply PChart.hom_ext
    · have ec := (H x f ef).trans ((congrArg parMap hb).trans (H y g eg).symm)
      exact fun a => DFunLike.congr_fun ec a
    · intro k
      by_cases ek : k = 3
      · subst k; rw [PChart.ratio_self,map_one,map_one]
      have hk : v k = 0 := Classical.byContradiction (fun hne => ek (h3 v k h hne))
      have hk' : w k = 0 := Classical.byContradiction (fun hne => ek (h3 w k h' hne))
      exact ((mul_eq_zero.mp ((hf k).trans hk)).resolve_right hi).trans
        ((mul_eq_zero.mp ((hg k).trans hk')).resolve_right hj).symm
  apply Line.mor_inj
  rw [← cancel_mono ambient,← ef,← eg,eq]


lemma disk_value {s : Pt parameterSpace} {l : ℂ} (hl : Complex.exp l = par s)
    {p : Sq → Fiber family s} (hp : Continuous p) {v : Sq → Vec} (hv : Continuous v)
    (hrep : ∀ q, Rep (p q).val (v q)) (b : Bool)
    (ha : ∀ q, axis (slope b (par s)) (v q))
    (hr : ∀ q, Rim q → v q 1 = 0)
    (K : ℂ) (hK : K ≠ 0) (w : Sq → ℂ) (hw : Continuous w)
    (he : ∀ q, flipScalar b (v q 3) = w q * K)
    (h0 : ∀ y, (w (0,y)).re < 0) (h1 : ∀ y, 0 < (w (1,y)).re)
    (h2 : ∀ x, (w (x,0)).im ≠ 0) (h3 : ∀ x, (w (x,1)).im ≠ 0) :
    let B := (fiberGauge s l hl).charts
    B.curvature (p ∘ lo) - B.curvature (p ∘ hi) = changeLog (w (0,0)) (w (0,1)) := by
  let a := slope b (par s)
  let G := fiberGauge s l hl
  let z := ph l (a,1,0)
  let A (q : Sq) := lineMat b a (v q)
  have hA : Continuous A := lineMat_cont hv _
  have hne (x : ℂ) (hx : x ≠ 0) : flipScalar b x ≠ 0 := by
    cases b <;> simp [flipScalar,hx]
  have han : a ≠ 0 := by
    have h := (par_good s).1
    cases b <;> simp [a,slope,h]
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hq (q : Sq) : G.M (p q) = 0 ↔ v q 1 = 0 := zero_axis (hrep q) (ha q)
  have hT (q : Sq) : τ (p q).val = par s := by rw [τ,(p q).property]
  have H (q : Sq) (hn : G.M (p q) ≠ 0) :
      Proportional (G.M (p q)) (A q) ∧ G.β (p q) = z := by
    have hy := mt (hq q).mpr hn
    have hm := mat_rep (hrep q)
    rw [hT] at hm
    exact ⟨hm.trans (line_prop (par_good s) (ha q) hy),ph_axis (hrep q) (ha q) hy l⟩
  have hZ (q : Sq) (hn : G.M (p q) = 0) : vol z (A q) ≠ 0 := by
    have ht : Generic.tri (v q) = 0 := (zeros (hrep q)).mp ((mat_zero _).mp hn)
    have hw' : v q 3 ≠ 0 := by
      intro h
      apply (hrep q).nonzero
      simp only [Generic.tri,Prod.mk_eq_zero] at ht
      funext j
      have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
      rcases hj with rfl|rfl|rfl|rfl
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2
      · exact h
    rw [show A q = lineMat b a (v q) from rfl,lineMat_vol]
    exact mul_ne_zero (mul_ne_zero hz (hne _ han)) (hne _ hw')
  obtain ⟨u,hu,heu⟩ := G.disk_frame (z := fun _ => z) hp hA continuous_const H hZ
  have heq (x y : Sq) (hx : Rim x) (hy : Rim y) : p x = p y := by
    have ht (q : Sq) (h : Rim q) : Generic.tri (v q) = 0 :=
      (zeros (hrep q)).mp ((mat_zero _).mp ((hq q).mpr (hr q h)))
    exact Subtype.ext (pt_vertex (hrep _) (hrep _) (ht _ hx) (ht _ hy)
      ((p x).property.trans (p y).property.symm))
  have hside : Sides p := fun y => ⟨heq _ _ (by simp [Rim]) (by simp [Rim]),
    heq _ _ (by simp [Rim]) (by simp [Rim])⟩
  have hC := mul_ne_zero (mul_ne_zero hz (hne _ han)) hK
  apply Winding.formula G.charts p u hp hu hside _ (inv_ne_zero hC) w hw _ h0 h1 h2 h3
  intro q h
  rw [heu q ((hq q).mpr (hr q h)),show A q = lineMat b a (v q) from rfl,lineMat_vol,he,
    div_eq_mul_inv,← mul_inv]
  ring

def omegaPoint (r : ℝ) (p : Sq) : ℂ :=
  (p.1.val : ℂ) - r + posV p.2 * (2 * (r:ℂ) * Complex.I)

lemma omega_cont (r : ℝ) : Continuous (omegaPoint r) := by
  unfold omegaPoint posV;fun_prop

lemma omega_re (r : ℝ) (p : Sq) : (omegaPoint r p).re = p.1.val - r := by
  simp [omegaPoint]
lemma omega_im (r : ℝ) (p : Sq) : (omegaPoint r p).im = posV p.2 * (2*r) := by
  simp [omegaPoint]
lemma omega_bot {r : ℝ} (hr : 0 < r) (x : I) : (omegaPoint r (x,0)).im < 0 := by
  rw [omega_im]; simp [posV,hr]
lemma omega_top {r : ℝ} (hr : 0 < r) (x : I) : 0 < (omegaPoint r (x,1)).im := by
  rw [omega_im]; norm_num [posV,hr]

variable {r : ℝ} (hr : 0 < r) (hb : r < 1/2)

lemma disk_w (q : Sq) : vec (lineDisk hr hb q) 3 =
    omegaPoint r q * tailQ (-(r:ℂ)) r := by
  have hq : speed r 0 = 2*r*Complex.I := by simp [speed,denom,div_eq_mul_inv,Complex.inv_I]
  simp [vec,lineDisk,firstH,start,graphPt,startG,lead,amp,loopT,hq,omegaPoint]

include hr hb in lemma disk_tail : tailQ (-(r:ℂ)) r ≠ 0 :=
  nonzero_tail hr hb (by simp [abs_of_pos hr]) hr.le (by linarith)

lemma ct_D₁ : Continuous (D₁ hr hb) :=
  Continuous.subtype_mk ((coordinates hr hb).proj.continuous.comp (lineDisk_continuous hr hb)) _
lemma ct_D₂ : Continuous (D₂ hr hb) :=
  Continuous.subtype_mk ((coordinates hr hb).proj.continuous.comp
    ((mirror_continuous hr).comp (lineDisk_continuous hr hb))) _

lemma par0 : par (S₀ hr hb) = -(r:ℂ) := atGood_par _ _

lemma vec_map_cont {u : Sq → Patch r} (hu : Continuous u) :
    Continuous (fun x => vec (u x)) := continuous_pi fun i => (vec_cont r i).comp hu

lemma val₁ {l : ℂ} (hl : Complex.exp l = par (S₀ hr hb)) :
    let B := (fiberGauge _ l hl).charts
    B.curvature (D₁ hr hb ∘ lo) - B.curvature (D₁ hr hb ∘ hi) =
      changeLog (conj (omegaPoint r (0,0))) (conj (omegaPoint r (0,1))) := by
  refine disk_value hl (ct_D₁ hr hb) (vec_map_cont (lineDisk_continuous hr hb))
    (fun q => patch_rep hr hb (lineDisk hr hb q)) true ?_ ?_
    (conj (tailQ (-(r:ℂ)) r)) (by simpa using disk_tail hr hb)
    (fun q => conj (omegaPoint r q)) (by have := omega_cont r; fun_prop)
    ?_ ?_ ?_ ?_ ?_
  · intro q; rw [par0]; exact lineDisk_line hr hb q
  · rintro ⟨x,y⟩ h; exact edge_zero hr hb x y h
  · intro q; simp only [flipScalar,if_true,disk_w,map_mul]
  · intro y; simp [omega_re,hr]
  · intro y; simp [omega_re];linarith
  · intro x; simpa using (omega_bot hr x).ne
  · intro x; simpa using (omega_top hr x).ne'

lemma val₂ {l : ℂ} (hl : Complex.exp l = par (S₀ hr hb)) :
    let B := (fiberGauge _ l hl).charts
    B.curvature (D₂ hr hb ∘ lo) - B.curvature (D₂ hr hb ∘ hi) =
      changeLog (omegaPoint r (0,0)) (omegaPoint r (0,1)) := by
  let u := mirror hr ∘ lineDisk hr hb
  refine disk_value hl (ct_D₂ hr hb) (vec_map_cont
    ((mirror_continuous hr).comp (lineDisk_continuous hr hb)))
    (fun q => patch_rep hr hb (u q)) false ?_ ?_
    (tailQ (-(r:ℂ)) r) (disk_tail hr hb) (omegaPoint r) (omega_cont r)
    (disk_w hr hb) ?_ ?_ (fun x => (omega_bot hr x).ne) (fun x => (omega_top hr x).ne')
  · intro p
    obtain ⟨he,hz⟩ := lineDisk_line hr hb p
    rw [par0]
    refine ⟨?_,hz⟩
    change -(lineDisk hr hb p).val.2.2.1 = (-(r:ℂ))⁻¹ * -(lineDisk hr hb p).val.2.1
    rw [he,mul_neg,inv_mul_cancel_left₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))]
  · rintro ⟨x,y⟩ h
    change -(lineDisk hr hb (x,y)).val.2.1 = 0
    have hz : (lineDisk hr hb (x,y)).val.2.2.1 = 0 := edge_zero hr hb _ _ h
    rw [(lineDisk_line hr hb (x,y)).1,hz,mul_zero,neg_zero]
  · intro y; simp [omega_re,hr]
  · intro y; simp [omega_re]; linarith

theorem obstruction :
    ∃ a : Cochain (Fiber family (S₀ hr hb)) 2,
      Closed a ∧ Fixed family Set.univ (S₀ hr hb) a ∧ pair a (L₁ hr hb) ≠ pair a (L₂ hr hb) := by
  let s := S₀ hr hb
  let l := Complex.log (par s)
  have hl : Complex.exp l = par s := Complex.exp_log (par_good _).1
  let u := omegaPoint r (0,0)
  let v := omegaPoint r (0,1)
  have hn : changeLog (conj u) (conj v) ≠ changeLog u v := by
    have h : (changeLog (conj v) (conj u)).im < 0 :=
      Winding.sign (by rw [Complex.conj_im];exact neg_neg_of_pos (omega_top hr 0))
        (by rw [Complex.conj_im];exact neg_pos.mpr (omega_bot hr 0))
    have h' : (changeLog u v).im < 0 := Winding.sign (omega_bot hr 0) (omega_top hr 0)
    have e : changeLog (conj v) (conj u) = -changeLog (conj u) (conj v) := by
      unfold changeLog;abel
    intro eq
    rw [e,eq,Complex.neg_im] at h
    linarith
  obtain ⟨m,hm⟩ := Module.Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr hn)
  let B := (fiberGauge s l hl).charts
  refine ⟨B.chern m,B.chern_closed m,invariant s l hl m,?_⟩
  change pair _ (sheet (D₁ hr hb)) ≠ pair _ (sheet (D₂ hr hb))
  rw [eval_sheet,eval_sheet]
  unfold Charts.chern
  rw [← map_sub,← map_sub]
  have e1 := val₁ hr hb hl
  have e2 := val₂ hr hb hl
  change B.curvature _ - B.curvature _ = _ at e1 e2
  rw [e1,e2]
  intro e
  rw [map_sub,sub_eq_zero.mpr e] at hm
  exact zero_ne_one hm

end Pencil


end OMA.CycleTest
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495950.main) :=
  OMA.CycleTest.disproof_of_winding (fun _ hr hb => OMA.CycleTest.Pencil.obstruction hr hb)
