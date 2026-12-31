import OMAStatements.S_mo_264844
section PartRepdim

open OMA.S_mo_264844

namespace Helper3

open CategoryTheory

section GlDim

variable {R : Type} [Ring R]

/-- `GlDimLE R d` says that every module has projective dimension at most `d`. -/
lemma glDimLE_iff {d : ℕ} :
    GlDimLE R d ↔ ∀ X : ModuleCat.{0} R, HasProjectiveDimensionLT X (d + 1) := by
  have : EnoughInjectives (ModuleCat.{0} R) := ModuleCat.enoughInjectives.{0, 0} R
  constructor
  · intro h X
    exact hasProjectiveDimensionLT_of_enoughInjectives X (d + 1) (h X)
  · intro h X Y
    have := h X
    exact HasProjectiveDimensionLT.subsingleton X (d + 1) (d + 1) le_rfl Y

lemma glDimLE_mono {d e : ℕ} (hde : d ≤ e) (h : GlDimLE R d) : GlDimLE R e := by
  rw [glDimLE_iff] at h ⊢
  intro X
  have := h X
  exact hasProjectiveDimensionLT_of_ge X (d + 1) (e + 1) (by omega)

lemma repDimLE_mono {d e : ℕ} (hde : d ≤ e) (h : RepDimLE R d) : RepDimLE R e := by
  obtain ⟨M, h1, h2, h3, h4⟩ := h
  exact ⟨M, h1, h2, h3, glDimLE_mono hde h4⟩

/-- Baer's criterion in terms of `Ext`. -/
lemma injective_of_ext_one (Y : ModuleCat.{0} R)
    (h : ∀ I : Ideal R, Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ I)) Y 1)) :
    Injective Y := by
  have hB : Module.Baer R Y := by
    intro I g
    have hS : (ModuleCat.shortComplexOfCompEqZero (Submodule.subtype I) (Submodule.mkQ I)
        (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ I)
        Subtype.val_injective (Submodule.mkQ_surjective I)
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (Y := Y)
      (Abelian.Ext.mk₀ (ModuleCat.ofHom g)) (n₁ := 1) rfl ((h I).elim _ _)
    obtain ⟨g', rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₂
    rw [Abelian.Ext.mk₀_comp_mk₀] at hx₂
    have h3 := (Abelian.Ext.mk₀_bijective _ _).1 hx₂
    exact ⟨g'.hom, fun x mem => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h3) ⟨x, mem⟩⟩
  have := hB.injective
  exact Module.injective_object_of_injective_module R Y

lemma injDim_of_ext_quotient (d : ℕ) : ∀ Y : ModuleCat.{0} R,
    (∀ I : Ideal R, Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ I)) Y (d + 1))) →
      HasInjectiveDimensionLT Y (d + 1) := by
  have : EnoughInjectives (ModuleCat.{0} R) := ModuleCat.enoughInjectives.{0, 0} R
  induction d with
  | zero =>
    intro Y h
    have := injective_of_ext_one Y h
    exact inferInstanceAs (HasInjectiveDimensionLT Y 1)
  | succ d ih =>
    intro Y h
    let S : ShortComplex (ModuleCat.{0} R) :=
      ShortComplex.mk (Injective.ι Y) (Limits.cokernel.π (Injective.ι Y))
        (Limits.cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel _
        mono_f := inferInstanceAs (Mono (Injective.ι Y))
        epi_g := inferInstanceAs (Epi (Limits.cokernel.π (Injective.ι Y))) }
    have hJ : Injective S.X₂ := inferInstanceAs (Injective (Injective.under Y))
    refine (hS.hasInjectiveDimensionLT_X₃_iff d hJ).1 (ih S.X₃ fun I => ?_)
    refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨x₂, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS a rfl ((h I).elim _ _)
    rw [Abelian.Ext.eq_zero_of_injective x₂, Abelian.Ext.zero_comp]

/-- Auslander's theorem: the global dimension is detected on cyclic modules. -/
theorem glDimLE_of_ext_quotient {d : ℕ}
    (h : ∀ (I : Ideal R) (Y : ModuleCat.{0} R),
      Subsingleton (Abelian.Ext.{0} (ModuleCat.of R (R ⧸ I)) Y (d + 1))) :
    GlDimLE R d := by
  intro X Y
  have := injDim_of_ext_quotient d Y fun I => h I Y
  exact HasInjectiveDimensionLT.subsingleton Y (d + 1) (d + 1) le_rfl X

theorem glDimLE_of_projDim_quotient {d : ℕ}
    (h : ∀ I : Ideal R, HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ I)) (d + 1)) :
    GlDimLE R d :=
  glDimLE_of_ext_quotient fun I Y => by
    have := h I
    exact HasProjectiveDimensionLT.subsingleton _ (d + 1) (d + 1) le_rfl Y

/-- Second syzygies: a kernel of a map between projectives over a ring of global dimension
at most `n + 2` has projective dimension at most `n`. -/
lemma projDim_kernel {n : ℕ} (h : GlDimLE R (n + 2)) {K P₀ P₁ : Type}
    [AddCommGroup K] [Module R K] [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
    [Module.Projective R P₀] [Module.Projective R P₁]
    (j : K →ₗ[R] P₀) (g : P₀ →ₗ[R] P₁) (hj : Function.Injective j) (hex : Function.Exact j g) :
    HasProjectiveDimensionLT (ModuleCat.of R K) (n + 1) := by
  rw [glDimLE_iff] at h
  have e₂ := LinearMap.exact_subtype_mkQ (LinearMap.range g)
  have hS₂ : (ModuleCat.shortComplexOfCompEqZero _ _ e₂.linearMap_comp_eq_zero).ShortExact :=
    ModuleCat.shortComplex_shortExact _ e₂ Subtype.val_injective (Submodule.mkQ_surjective _)
  have e₁ : Function.Exact j g.rangeRestrict := fun x => by
    rw [← hex x]
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  have hS₁ : (ModuleCat.shortComplexOfCompEqZero _ _ e₁.linearMap_comp_eq_zero).ShortExact :=
    ModuleCat.shortComplex_shortExact _ e₁ hj g.surjective_rangeRestrict
  have p₀ : Projective (ModuleCat.of R P₀) := (IsProjective.iff_projective P₀).1 inferInstance
  have p₁ : Projective (ModuleCat.of R P₁) := (IsProjective.iff_projective P₁).1 inferInstance
  have t₁ := (hS₂.hasProjectiveDimensionLT_X₃_iff (n + 1) p₁).1 (h _)
  exact (hS₁.hasProjectiveDimensionLT_X₃_iff n p₀).1 t₁

/-- The converse direction, for a single module with a projective presentation. -/
lemma projDim_cokernel {n : ℕ} {K P₀ P₁ : Type}
    [AddCommGroup K] [Module R K] [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
    [Module.Projective R P₀] [Module.Projective R P₁]
    (j : K →ₗ[R] P₀) (g : P₀ →ₗ[R] P₁) (hj : Function.Injective j) (hex : Function.Exact j g)
    (h : HasProjectiveDimensionLT (ModuleCat.of R K) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of R (P₁ ⧸ LinearMap.range g)) (n + 3) := by
  have e₂ := LinearMap.exact_subtype_mkQ (LinearMap.range g)
  have hS₂ : (ModuleCat.shortComplexOfCompEqZero _ _ e₂.linearMap_comp_eq_zero).ShortExact :=
    ModuleCat.shortComplex_shortExact _ e₂ Subtype.val_injective (Submodule.mkQ_surjective _)
  have e₁ : Function.Exact j g.rangeRestrict := fun x => by
    rw [← hex x]
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  have hS₁ : (ModuleCat.shortComplexOfCompEqZero _ _ e₁.linearMap_comp_eq_zero).ShortExact :=
    ModuleCat.shortComplex_shortExact _ e₁ hj g.surjective_rangeRestrict
  have p₀ : Projective (ModuleCat.of R P₀) := (IsProjective.iff_projective P₀).1 inferInstance
  have p₁ : Projective (ModuleCat.of R P₁) := (IsProjective.iff_projective P₁).1 inferInstance
  exact (hS₂.hasProjectiveDimensionLT_X₃_iff (n + 1) p₁).2
    ((hS₁.hasProjectiveDimensionLT_X₃_iff n p₀).2 h)

end GlDim

section Cores

variable {A : Type} [Ring A]

/-- `X` is a direct summand of a finite power of `M`. -/
def InAdd (M X : ModuleCat.{0} A) : Prop :=
  ∃ k : ℕ, ∃ i : X →ₗ[A] (Fin k → M), ∃ p : (Fin k → M) →ₗ[A] X, p ∘ₗ i = LinearMap.id

/-- `X` has a coresolution `0 → X → M₀ → ⋯ → M_n → 0` with terms in `add M` that stays exact
under `Hom(-, M)`. -/
def MCores (M : ModuleCat.{0} A) : ℕ → ModuleCat.{0} A → Prop
  | 0, X => InAdd M X
  | n + 1, X => ∃ k : ℕ, ∃ f : X →ₗ[A] (Fin k → M), Function.Injective f ∧
      (∀ g : X →ₗ[A] M, ∃ h : (Fin k → M) →ₗ[A] M, h ∘ₗ f = g) ∧
        MCores M n (ModuleCat.of A ((Fin k → M) ⧸ LinearMap.range f))

lemma projective_fin_pow {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    [Module.Projective R P] (k : ℕ) : Module.Projective R (Fin k → P) :=
  Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin k => P))

section FiniteDimensional

variable (K : Type) [Field K] [Algebra K A]

lemma finite_hom {M X : Type} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [SMulCommClass A K M] [Module.Finite K M] [AddCommGroup X] [Module A X] [Module.Finite A X] :
    Module.Finite K (X →ₗ[A] M) := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := A) (M := X)
  let ev : (X →ₗ[A] M) →ₗ[K] (Fin n → M) :=
    { toFun := fun φ i => φ (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Injective ev :=
    fun φ ψ h => LinearMap.ext_on_range hx fun i => congrFun h i
  exact Module.Finite.of_injective ev hev

end FiniteDimensional

end Cores

section Duality

/-- For a right `E`-module `X` over `K`, the dual `Hom_K(X, K)` is a left `E`-module. -/
instance dualModule {K E X : Type} [Field K] [Ring E] [AddCommGroup X] [Module Eᵐᵒᵖ X]
    [Module K X] [SMulCommClass Eᵐᵒᵖ K X] : Module E (X →ₗ[K] K) where
  smul e φ :=
    { toFun := fun x => φ (MulOpposite.op e • x)
      map_add' := fun x y => by rw [smul_add, map_add]
      map_smul' := fun k x => by rw [smul_comm, map_smul]; rfl }
  one_smul φ := LinearMap.ext fun x => congrArg φ (one_smul Eᵐᵒᵖ x)
  mul_smul a b φ := LinearMap.ext fun x =>
    congrArg φ (mul_smul (MulOpposite.op b) (MulOpposite.op a) x)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b φ := LinearMap.ext fun x =>
    (congrArg φ (add_smul (MulOpposite.op a) (MulOpposite.op b) x)).trans (map_add φ _ _)
  zero_smul φ := LinearMap.ext fun x =>
    (congrArg φ (zero_smul Eᵐᵒᵖ x)).trans (map_zero φ)

lemma factor_surj {R V X W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup X]
    [Module R X] [AddCommGroup W] [Module R W] (p : V →ₗ[R] X) (hp : Function.Surjective p)
    (θ : V →ₗ[R] W) (h : ∀ v, p v = 0 → θ v = 0) : ∃ ψ : X →ₗ[R] W, ψ ∘ₗ p = θ := by
  have hker : LinearMap.ker p ≤ LinearMap.ker θ := fun v hv => h v hv
  refine ⟨(LinearMap.ker p).liftQ θ hker ∘ₗ
    (p.quotKerEquivOfSurjective hp).symm.toLinearMap, LinearMap.ext fun y => ?_⟩
  change (LinearMap.ker p).liftQ θ hker ((p.quotKerEquivOfSurjective hp).symm (p y)) = θ y
  have h2 : (p.quotKerEquivOfSurjective hp).symm (p y) = (LinearMap.ker p).mkQ y := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [h2]
  rfl

variable {K E : Type} [Field K] [Ring E] [Algebra K E]

lemma smul_eq_mk (hκ : ∀ k : K, k • (1 : Eᵐᵒᵖ) = MulOpposite.op (algebraMap K E k))
    {X : Type} [AddCommGroup X] [Module Eᵐᵒᵖ X] [Module K X]
    [IsScalarTower K Eᵐᵒᵖ X] (k : K) (x : X) :
    MulOpposite.op (algebraMap K E k) • x = k • x := by
  rw [← hκ, smul_assoc, one_smul]

/-- The dual of a map of right modules. -/
def dmap {X Y : Type} [AddCommGroup X] [Module Eᵐᵒᵖ X] [Module K X]
    [IsScalarTower K Eᵐᵒᵖ X] [SMulCommClass Eᵐᵒᵖ K X]
    [AddCommGroup Y] [Module Eᵐᵒᵖ Y] [Module K Y]
    [IsScalarTower K Eᵐᵒᵖ Y] [SMulCommClass Eᵐᵒᵖ K Y]
    (u : X →ₗ[Eᵐᵒᵖ] Y) : (Y →ₗ[K] K) →ₗ[E] (X →ₗ[K] K) where
  toFun φ := φ ∘ₗ u.restrictScalars K
  map_add' _ _ := rfl
  map_smul' e φ := LinearMap.ext fun x => congrArg φ (u.map_smul (MulOpposite.op e) x).symm

lemma injective_dual_free
    (hκ : ∀ k : K, k • (1 : Eᵐᵒᵖ) = MulOpposite.op (algebraMap K E k)) (n : ℕ) :
    Module.Injective E ((Fin n → Eᵐᵒᵖ) →ₗ[K] K) := by
  constructor
  intro Y Y' _ _ _ _ i hi g
  let _ : Module K Y := Module.compHom Y (algebraMap K E)
  let _ : Module K Y' := Module.compHom Y' (algebraMap K E)
  let iK : Y →ₗ[K] Y' :=
    { toFun := i, map_add' := i.map_add, map_smul' := fun k y => i.map_smul (algebraMap K E k) y }
  obtain ⟨r, hr⟩ := iK.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hr' : ∀ y, r (i y) = y := fun y => LinearMap.congr_fun hr y
  let l : Fin n → (Y →ₗ[K] K) := fun j =>
    { toFun := fun y => g y (Pi.single j 1)
      map_add' := fun y z => by rw [map_add]; rfl
      map_smul' := fun k y => by
        have h1 : g (k • y) = algebraMap K E k • g y := g.map_smul (algebraMap K E k) y
        rw [h1]
        change g y (MulOpposite.op (algebraMap K E k) • Pi.single j 1) = _
        rw [smul_eq_mk hκ, map_smul]
        rfl }
  have hsymm : ∀ (e : E) (a : Eᵐᵒᵖ),
      MulOpposite.unop (MulOpposite.op e * a) = MulOpposite.unop a * e := fun _ _ => rfl
  let g' : Y' →ₗ[E] ((Fin n → Eᵐᵒᵖ) →ₗ[K] K) :=
    { toFun := fun y =>
        { toFun := fun f => ∑ j, l j (r (MulOpposite.unop (f j) • y))
          map_add' := fun f f' => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : MulOpposite.unop ((f + f') j) =
              MulOpposite.unop (f j) + MulOpposite.unop (f' j) := rfl
            rw [h1, add_smul, map_add, map_add]
          map_smul' := fun k f => by
            rw [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : (k • f) j = MulOpposite.op (algebraMap K E k) * f j :=
              (smul_eq_mk hκ k (f j)).symm
            rw [h1, hsymm, ← Algebra.commutes, mul_smul]
            have h2 : r (algebraMap K E k • MulOpposite.unop (f j) • y) =
              k • r (MulOpposite.unop (f j) • y) := r.map_smul k _
            rw [h2, map_smul] }
      map_add' := fun y z => LinearMap.ext fun f => by
        change ∑ j, l j (r (MulOpposite.unop (f j) • (y + z))) =
          ∑ j, l j (r (MulOpposite.unop (f j) • y)) + ∑ j, l j (r (MulOpposite.unop (f j) • z))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_add, map_add, map_add]
      map_smul' := fun e y => LinearMap.ext fun f => by
        change ∑ j, l j (r (MulOpposite.unop (f j) • e • y)) =
          ∑ j, l j (r (MulOpposite.unop (MulOpposite.op e * f j) • y))
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsymm, mul_smul] }
  refine ⟨g', fun y => LinearMap.ext fun f => ?_⟩
  change ∑ j, l j (r (MulOpposite.unop (f j) • i y)) = g y f
  have h1 : ∀ j, l j (r (MulOpposite.unop (f j) • i y)) = g y (Pi.single j (f j)) := by
    intro j
    rw [← i.map_smul, hr']
    change g (MulOpposite.unop (f j) • y) (Pi.single j 1) = _
    rw [g.map_smul]
    change g y (f j • Pi.single j 1) = _
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, Finset.univ_sum_single]

lemma projective_of_injective_dual
    (hκ : ∀ k : K, k • (1 : Eᵐᵒᵖ) = MulOpposite.op (algebraMap K E k))
    [Module.Finite K Eᵐᵒᵖ] {X : Type} [AddCommGroup X] [Module Eᵐᵒᵖ X]
    [Module K X] [IsScalarTower K Eᵐᵒᵖ X] [SMulCommClass Eᵐᵒᵖ K X]
    [Module.Finite K X] [hI : Module.Injective E (X →ₗ[K] K)] {n : ℕ}
    (p : (Fin n → Eᵐᵒᵖ) →ₗ[Eᵐᵒᵖ] X) (hp : Function.Surjective p) :
    Module.Projective Eᵐᵒᵖ X := by
  have hinj : Function.Injective (dmap (K := K) p) := fun φ ψ h => LinearMap.ext fun x => by
    obtain ⟨f, rfl⟩ := hp x
    exact LinearMap.congr_fun h f
  obtain ⟨r, hr⟩ := hI.out (dmap (K := K) p) hinj LinearMap.id
  have hr' : ∀ (k : K) (φ : (Fin n → Eᵐᵒᵖ) →ₗ[K] K), r (k • φ) = k • r φ := by
    intro k φ
    have h1 : k • φ = algebraMap K E k • φ := LinearMap.ext fun f => by
      change k • φ f = φ (MulOpposite.op (algebraMap K E k) • f)
      rw [smul_eq_mk hκ, map_smul]
    rw [h1, map_smul]
    refine LinearMap.ext fun x => ?_
    change r φ (MulOpposite.op (algebraMap K E k) • x) = k • r φ x
    rw [smul_eq_mk hκ, map_smul]
  let t : X → Module.Dual K (Module.Dual K (Fin n → Eᵐᵒᵖ)) := fun x =>
    { toFun := fun φ => r φ x
      map_add' := fun φ ψ => by rw [map_add]; rfl
      map_smul' := fun k φ => by rw [hr']; rfl }
  let s : X → (Fin n → Eᵐᵒᵖ) := fun x => (Module.evalEquiv K _).symm (t x)
  have hs : ∀ (φ : (Fin n → Eᵐᵒᵖ) →ₗ[K] K) (x : X), φ (s x) = r φ x := fun φ x =>
    Module.apply_evalEquiv_symm_apply K _ φ (t x)
  have sep : ∀ {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] {u v : V},
      (∀ φ : V →ₗ[K] K, φ u = φ v) → u = v := fun h =>
    (Module.evalEquiv K _).injective (LinearMap.ext h)
  let s' : X →ₗ[Eᵐᵒᵖ] (Fin n → Eᵐᵒᵖ) :=
    { toFun := s
      map_add' := fun x y => sep fun φ => by rw [map_add, hs, hs, hs, map_add]
      map_smul' := fun a x => sep fun φ => by
        rw [hs]
        change (MulOpposite.unop a • r φ) x = (MulOpposite.unop a • φ) (s x)
        rw [hs, map_smul] }
  refine Module.Projective.of_split s' p (LinearMap.ext fun x => sep fun ψ => ?_)
  change (dmap (K := K) p ψ) (s x) = ψ x
  rw [hs, hr]
  rfl

lemma projDim_of_injDim_dual
    (hκ : ∀ k : K, k • (1 : Eᵐᵒᵖ) = MulOpposite.op (algebraMap K E k))
    [Module.Finite K Eᵐᵒᵖ] (n : ℕ) : ∀ (X : Type) [AddCommGroup X]
    [Module Eᵐᵒᵖ X] [Module K X] [IsScalarTower K Eᵐᵒᵖ X]
    [SMulCommClass Eᵐᵒᵖ K X] [Module.Finite K X],
    HasInjectiveDimensionLT (ModuleCat.of E (X →ₗ[K] K)) (n + 1) →
      HasProjectiveDimensionLT (ModuleCat.of Eᵐᵒᵖ X) (n + 1) := by
  induction n with
  | zero =>
    intro X _ _ _ _ _ _ h
    have h1 : Injective (ModuleCat.of E (X →ₗ[K] K)) :=
      injective_iff_hasInjectiveDimensionLT_one.2 h
    have h2 : Module.Injective E (X →ₗ[K] K) := Module.injective_module_of_injective_object _ _
    have : Module.Finite Eᵐᵒᵖ X := Module.Finite.of_restrictScalars_finite K _ _
    obtain ⟨a, p, hp⟩ := Module.Finite.exists_fin' Eᵐᵒᵖ X
    have h3 := projective_of_injective_dual hκ p hp
    have h4 : Projective (ModuleCat.of Eᵐᵒᵖ X) := (IsProjective.iff_projective _).1 h3
    exact inferInstanceAs (HasProjectiveDimensionLT (ModuleCat.of Eᵐᵒᵖ X) 1)
  | succ n ih =>
    intro X _ _ _ _ _ _ h
    have : Module.Finite Eᵐᵒᵖ X := Module.Finite.of_restrictScalars_finite K _ _
    obtain ⟨a, p, hp⟩ := Module.Finite.exists_fin' Eᵐᵒᵖ X
    let ι := (LinearMap.ker p).subtype
    have : Module.Finite K (LinearMap.ker p) :=
      Module.Finite.of_injective (ι.restrictScalars K) Subtype.val_injective
    have hS := LinearMap.shortExact_shortComplexKer hp
    have hex : Function.Exact (dmap (K := K) p) (dmap (K := K) ι) := by
      intro θ
      constructor
      · intro hθ
        obtain ⟨ψ, hψ⟩ := factor_surj (p.restrictScalars K) hp θ
          fun v hv => LinearMap.congr_fun hθ ⟨v, hv⟩
        exact ⟨ψ, hψ⟩
      · rintro ⟨ψ, rfl⟩
        refine LinearMap.ext fun z => ?_
        change ψ (p z.1) = 0
        rw [LinearMap.mem_ker.1 z.2, map_zero]
    have hinj : Function.Injective (dmap (K := K) p) := fun φ ψ h => LinearMap.ext fun x => by
      obtain ⟨f, rfl⟩ := hp x
      exact LinearMap.congr_fun h f
    have hsurj : Function.Surjective (dmap (K := K) ι) := by
      intro φ
      obtain ⟨r, hr⟩ := (ι.restrictScalars K).exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 Subtype.val_injective)
      exact ⟨φ ∘ₗ r, LinearMap.ext fun z => congrArg φ (LinearMap.congr_fun hr z)⟩
    have hT : (ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero).ShortExact :=
      ModuleCat.shortComplex_shortExact _ hex hinj hsurj
    have h5 := injective_dual_free hκ a
    have h6 : Injective (ModuleCat.of E ((Fin a → Eᵐᵒᵖ) →ₗ[K] K)) :=
      Module.injective_object_of_injective_module _ _
    have h7 := ih (LinearMap.ker p) ((hT.hasInjectiveDimensionLT_X₃_iff n h6).2 h)
    have h8 : Projective (ModuleCat.of Eᵐᵒᵖ (Fin a → Eᵐᵒᵖ)) :=
      (IsProjective.iff_projective _).1 inferInstance
    exact (hS.hasProjectiveDimensionLT_X₃_iff n h8).2 h7

end Duality

/-- The global dimension of a finite dimensional algebra is left-right symmetric. -/
theorem glDimLE_op (K : Type) {E : Type} [Field K] [Ring E] [Algebra K E] [Module.Finite K E]
    {d : ℕ} (h : GlDimLE E d) : GlDimLE Eᵐᵒᵖ d := by
  let κ : K →+* Eᵐᵒᵖ := algebraMap K Eᵐᵒᵖ
  have hcomm : ∀ (k : K) (a : Eᵐᵒᵖ), κ k * a = a * κ k := fun k a => Algebra.commutes k a
  have hκ : ∀ k : K, k • (1 : Eᵐᵒᵖ) = MulOpposite.op (algebraMap K E k) :=
    fun k => (Algebra.algebraMap_eq_smul_one k).symm
  have i3 : Module.Finite K Eᵐᵒᵖ :=
    Module.Finite.of_surjective (MulOpposite.opLinearEquiv K : E ≃ₗ[K] Eᵐᵒᵖ).toLinearMap
      (MulOpposite.opLinearEquiv K : E ≃ₗ[K] Eᵐᵒᵖ).surjective
  have main : ∀ (X : Type) [AddCommGroup X] [Module Eᵐᵒᵖ X]
      [Module.Finite Eᵐᵒᵖ X],
      HasProjectiveDimensionLT (ModuleCat.of Eᵐᵒᵖ X) (d + 1) := by
    intro X _ _ _
    let _ : Module K X := Module.compHom X κ
    have j1 : IsScalarTower K Eᵐᵒᵖ X := ⟨fun k a x => by
      change (k • a) • x = κ k • a • x
      rw [Algebra.smul_def, mul_smul]⟩
    have j2 : SMulCommClass Eᵐᵒᵖ K X := ⟨fun a k x => by
      change a • κ k • x = κ k • a • x
      rw [← mul_smul, ← mul_smul, hcomm]⟩
    have j3 : Module.Finite K X := Module.Finite.trans Eᵐᵒᵖ X
    exact projDim_of_injDim_dual hκ d X
      (hasInjectiveDimensionLT_of_enoughProjectives _ (d + 1) fun Y => h Y _)
  exact glDimLE_of_projDim_quotient fun I => main (Eᵐᵒᵖ ⧸ I)

section Right

variable {A : Type} [Ring A]

/-- `Hom(M, X)` as a right module over `End M`. -/
instance homRight {M X : Type} [AddCommGroup M] [Module A M] [AddCommGroup X] [Module A X] :
    Module (Module.End A M)ᵐᵒᵖ (M →ₗ[A] X) where
  smul c φ := φ ∘ₗ (MulOpposite.unop c : M →ₗ[A] M)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := LinearMap.comp_add _ _ _
  zero_smul _ := LinearMap.comp_zero _

/-- `X` has a resolution `0 → M_n → ⋯ → M₀ → X → 0` with terms in `add M` that stays exact
under `Hom(M, -)`. -/
def MRes (M : ModuleCat.{0} A) : ℕ → ModuleCat.{0} A → Prop
  | 0, X => InAdd M X
  | n + 1, X => ∃ k : ℕ, ∃ f : (Fin k → M) →ₗ[A] X, Function.Surjective f ∧
      (∀ g : M →ₗ[A] X, ∃ h : M →ₗ[A] (Fin k → M), f ∘ₗ h = g) ∧
        MRes M n (ModuleCat.of A (LinearMap.ker f))

variable {M : ModuleCat.{0} A} {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y]
  [Module A Y]

/-- Composition with `u` as a map `Hom(M, X) → Hom(M, Y)` of right `End M`-modules. -/
def post (M : ModuleCat.{0} A) (u : X →ₗ[A] Y) :
    (M →ₗ[A] X) →ₗ[(Module.End A M)ᵐᵒᵖ] (M →ₗ[A] Y) where
  toFun φ := u ∘ₗ φ
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := rfl

lemma projective_homRight_pow (k : ℕ) :
    Module.Projective (Module.End A M)ᵐᵒᵖ (M →ₗ[A] (Fin k → M)) := by
  let i : (M →ₗ[A] (Fin k → M)) →ₗ[(Module.End A M)ᵐᵒᵖ] (Fin k → (Module.End A M)ᵐᵒᵖ) :=
    { toFun := fun φ j => MulOpposite.op ((LinearMap.proj j : (Fin k → M) →ₗ[A] M) ∘ₗ φ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let s : (Fin k → (Module.End A M)ᵐᵒᵖ) →ₗ[(Module.End A M)ᵐᵒᵖ] (M →ₗ[A] (Fin k → M)) :=
    { toFun := fun c => LinearMap.pi fun j => (MulOpposite.unop (c j) : M →ₗ[A] M)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_split i s (LinearMap.ext fun _ => rfl)
end Right

lemma glDimLE_of_ringEquiv {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) {d : ℕ}
    (h : GlDimLE R d) : GlDimLE S d := by
  rw [glDimLE_iff] at h ⊢
  intro X
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  let _ : Module R X := Module.compHom X (e : R →+* S)
  have : HasProjectiveDimensionLE (ModuleCat.of R X) d := h _
  let e' : ModuleCat.of R X ≃ₛₗ[(e : R →+* S)] X :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e e' d

theorem glDimLE_op_iff (K : Type) {E : Type} [Field K] [Ring E] [Algebra K E]
    [Module.Finite K E] {d : ℕ} : GlDimLE Eᵐᵒᵖ d ↔ GlDimLE E d := by
  have : Module.Finite K Eᵐᵒᵖ :=
    Module.Finite.of_surjective (MulOpposite.opLinearEquiv K : E ≃ₗ[K] Eᵐᵒᵖ).toLinearMap
      (MulOpposite.opLinearEquiv K : E ≃ₗ[K] Eᵐᵒᵖ).surjective
  exact ⟨fun h => glDimLE_of_ringEquiv (RingEquiv.opOp E).symm (glDimLE_op K h), glDimLE_op K⟩

end Helper3

end PartRepdim
section PartDerived
open OMA.S_mo_264844

namespace H2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

section General

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

/-- If both composites are equivalences, so is the functor. -/
theorem isEquivalence_of_comp {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (F : D₁ ⥤ D₂) (G : D₂ ⥤ D₁) (h : (F ⋙ G).IsEquivalence) (h' : (G ⋙ F).IsEquivalence) :
    F.IsEquivalence := by
  have h1 : F.Faithful := Functor.Faithful.of_comp F G
  have h2 : G.Faithful := Functor.Faithful.of_comp G F
  have h3 : F.Full := ⟨fun {X Y} f => by
    obtain ⟨k, hk⟩ := (F ⋙ G).map_surjective (G.map f)
    exact ⟨k, G.map_injective hk⟩⟩
  have h4 : F.EssSurj :=
    ⟨fun Y => ⟨G.obj ((G ⋙ F).objPreimage Y), ⟨(G ⋙ F).objObjPreimageIso Y⟩⟩⟩
  exact {}

/-- A natural quasi-isomorphism becomes a natural isomorphism in the derived category. -/
noncomputable def isoOfNatQuasiIso {J : Type*} [Category* J] {H H' : J ⥤ CochainComplex C₁ ℤ}
    (τ : H ⟶ H') (hτ : ∀ X, QuasiIso (τ.app X)) : H ⋙ Q ≅ H' ⋙ Q :=
  NatIso.ofComponents (fun X => haveI := hτ X; asIso (Q.map (τ.app X))) (fun f => by
    simp only [Functor.comp_map, asIso_hom, ← Functor.map_comp, NatTrans.naturality])

omit [HasDerivedCategory.{w₁} C₁] in
/-- Criterion for the image of a mapping cone triangle to be distinguished. -/
theorem cone_distinguished_of_comparison
    (Φ : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ) [Φ.CommShift ℤ]
    {X Y : CochainComplex C₁ ℤ} (f : X ⟶ Y)
    (e : CochainComplex.mappingCone (Φ.map f) ⟶ Φ.obj (CochainComplex.mappingCone f))
    (he : QuasiIso e)
    (h₂ : CochainComplex.mappingCone.inr (Φ.map f) ≫ e =
      Φ.map (CochainComplex.mappingCone.inr f))
    (h₃ : e ≫ Φ.map (CochainComplex.mappingCone.triangle f).mor₃ ≫
        (Φ.commShiftIso (1 : ℤ)).hom.app X =
      (CochainComplex.mappingCone.triangle (Φ.map f)).mor₃) :
    (Φ ⋙ Q).mapTriangle.obj (CochainComplex.mappingCone.triangle f) ∈
      distTriang (DerivedCategory C₂) := by
  have he' : IsIso (Q.map e) := (isIso_Q_map_iff_quasiIso C₂ e).2 he
  let e' : Q.obj (CochainComplex.mappingCone (Φ.map f)) ≅
    Q.obj (Φ.obj (CochainComplex.mappingCone f)) := asIso (Q.map e)
  refine isomorphic_distinguished _ (mappingCone_triangle_distinguished (Φ.map f)) _
    (Iso.symm (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e' ?_ ?_ ?_))
  · change Q.map (Φ.map f) ≫ 𝟙 _ = 𝟙 _ ≫ Q.map (Φ.map f)
    rw [Category.id_comp, Category.comp_id]
  · change Q.map (CochainComplex.mappingCone.inr (Φ.map f)) ≫ Q.map e =
      𝟙 _ ≫ Q.map (Φ.map (CochainComplex.mappingCone.inr f))
    rw [Category.id_comp, ← Q.map_comp, h₂]
  · change (Q.map (CochainComplex.mappingCone.triangle (Φ.map f)).mor₃ ≫
        (Q.commShiftIso (1 : ℤ)).hom.app (Φ.obj X)) ≫ ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map (𝟙 (Q.obj (Φ.obj X)))) =
      Q.map e ≫ Q.map (Φ.map (CochainComplex.mappingCone.triangle f).mor₃) ≫
        ((Φ ⋙ Q).commShiftIso (1 : ℤ)).hom.app X
    rw [Functor.commShiftIso_comp_hom_app, CategoryTheory.Functor.map_id]
    refine (Category.comp_id _).trans ?_
    rw [← h₃]
    have key : ∀ {P R S T : CochainComplex C₂ ℤ} {U : DerivedCategory C₂} (a : P ⟶ R) (b : R ⟶ S)
        (c : S ⟶ T) (t : Q.obj T ⟶ U),
        Q.map (a ≫ b ≫ c) ≫ t = Q.map a ≫ Q.map b ≫ Q.map c ≫ t := by
      intros
      simp only [Functor.map_comp, Category.assoc]
    exact key _ _ _ _

/-- General criterion: a functor on complexes which preserves quasi-isomorphisms, commutes with
the shift, sends cone triangles to distinguished triangles, and has an inverse up to shift
and natural isomorphism in the derived category, induces a triangulated equivalence. -/
theorem exists_triangulated_equivalence
    (Φ : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ) [Φ.CommShift ℤ]
    (Ψ : CochainComplex C₂ ℤ ⥤ CochainComplex C₁ ℤ)
    (hΦ : ∀ ⦃X Y : CochainComplex C₁ ℤ⦄ (f : X ⟶ Y), QuasiIso f → QuasiIso (Φ.map f))
    (hΨ : ∀ ⦃X Y : CochainComplex C₂ ℤ⦄ (f : X ⟶ Y), QuasiIso f → QuasiIso (Ψ.map f))
    (hcone : ∀ ⦃X Y : CochainComplex C₁ ℤ⦄ (f : X ⟶ Y),
      (Φ ⋙ Q).mapTriangle.obj (CochainComplex.mappingCone.triangle f) ∈
        distTriang (DerivedCategory C₂))
    (n m : ℤ)
    (α : Φ ⋙ Ψ ⋙ Q ≅ shiftFunctor (CochainComplex C₁ ℤ) n ⋙ Q)
    (β : Ψ ⋙ Φ ⋙ Q ≅ shiftFunctor (CochainComplex C₂ ℤ) m ⋙ Q) :
    ∃ (F : DerivedCategory C₁ ⥤ DerivedCategory C₂) (_ : F.CommShift ℤ),
      F.IsTriangulated ∧ F.IsEquivalence := by
  let W₁ := HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)
  let W₂ := HomologicalComplex.quasiIso C₂ (ComplexShape.up ℤ)
  have hF : W₁.IsInvertedBy (Φ ⋙ Q) := fun X Y f hf => by
    have := hΦ f hf
    exact inferInstanceAs (IsIso (Q.map (Φ.map f)))
  have hG : W₂.IsInvertedBy (Ψ ⋙ Q) := fun X Y f hf => by
    have := hΨ f hf
    exact inferInstanceAs (IsIso (Q.map (Ψ.map f)))
  let F : DerivedCategory C₁ ⥤ DerivedCategory C₂ := Localization.lift (Φ ⋙ Q) hF Q
  let G : DerivedCategory C₂ ⥤ DerivedCategory C₁ := Localization.lift (Ψ ⋙ Q) hG Q
  let iF : Q ⋙ F ≅ Φ ⋙ Q := Localization.Lifting.iso Q W₁ (Φ ⋙ Q) F
  let iG : Q ⋙ G ≅ Ψ ⋙ Q := Localization.Lifting.iso Q W₂ (Ψ ⋙ Q) G
  let : F.CommShift ℤ := Functor.commShiftOfLocalization Q W₁ ℤ (Φ ⋙ Q) F
  have : NatTrans.CommShift iF.hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization Q W₁ ℤ (Φ ⋙ Q) F
  refine ⟨F, inferInstance, ⟨fun T hT => ?_⟩, ?_⟩
  · obtain ⟨X, Y, f, ⟨e⟩⟩ := (mem_distTriang_iff T).1 hT
    exact isomorphic_distinguished _ (hcone f) _
      (F.mapTriangle.mapIso e ≪≫ (Functor.mapTriangleCompIso Q F).symm.app _ ≪≫
        (Functor.mapTriangleIso iF).app _)
  · have e₁ : F ⋙ G ≅ shiftFunctor (DerivedCategory C₁) n :=
      Localization.liftNatIso Q W₁ (Q ⋙ F ⋙ G) (Q ⋙ shiftFunctor (DerivedCategory C₁) n) _ _
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight iF G ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ iG ≪≫ α ≪≫ Q.commShiftIso n)
    have e₂ : G ⋙ F ≅ shiftFunctor (DerivedCategory C₂) m :=
      Localization.liftNatIso Q W₂ (Q ⋙ G ⋙ F) (Q ⋙ shiftFunctor (DerivedCategory C₂) m) _ _
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight iG F ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ iF ≪≫ β ≪≫ Q.commShiftIso m)
    exact isEquivalence_of_comp F G (Functor.isEquivalence_of_iso e₁.symm)
      (Functor.isEquivalence_of_iso e₂.symm)

/-- An equivalence of abelian categories induces an equivalence of derived categories. -/
theorem mapDerivedCategory_isEquivalence (E : C₁ ≌ C₂) [E.functor.Additive]
    [E.inverse.Additive] : E.functor.mapDerivedCategory.IsEquivalence := by
  let E' := E.mapHomologicalComplex (ComplexShape.up ℤ)
  exact Localization.isEquivalence Q (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    Q (HomologicalComplex.quasiIso C₂ (ComplexShape.up ℤ))
    (E.functor.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) E.functor.mapDerivedCategory
    (E.inverse.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) E.inverse.mapDerivedCategory
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.inverse.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E'.unitIso.symm Q ≪≫
      Functor.leftUnitor Q)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.functor.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E'.counitIso Q ≪≫
      Functor.leftUnitor Q)

section Cone

variable {F₁ F₂ : C₁ ⥤ C₂} [F₁.Additive] [F₂.Additive] (θ : F₁ ⟶ F₂)

/-- The functor on complexes sending `M` to the mapping cone of `θ_M : F₁ M ⟶ F₂ M`. -/
noncomputable def coneFunctor : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ where
  obj M := CochainComplex.mappingCone
    ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)
  map {M N} f := CochainComplex.mappingCone.map _ _
    ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).naturality f).symm
  map_id M := by
    simp only [CategoryTheory.Functor.map_id]
    exact CochainComplex.mappingCone.map_id _
  map_comp f g := by
    simp only [Functor.map_comp]
    exact CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

omit [HasDerivedCategory.{w₁} C₁] in
theorem coneFunctor_quasiIso [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
    ⦃M N : CochainComplex C₁ ℤ⦄ (f : M ⟶ N) (hf : QuasiIso f) :
    QuasiIso ((coneFunctor θ).map f) := by
  rw [← isIso_Q_map_iff_quasiIso]
  let t := Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap
    ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)
    ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app N)
    ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).naturality f).symm)
  have h1 : IsIso t.hom₁ :=
    inferInstanceAs (IsIso (Q.map ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map f)))
  have h2 : IsIso t.hom₂ :=
    inferInstanceAs (IsIso (Q.map ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map f)))
  exact isIso₃_of_isIso₁₂ t (mappingCone_triangle_distinguished _)
    (mappingCone_triangle_distinguished _) h1 h2

open CochainComplex in
omit [HasDerivedCategory.{w₂} C₂] in
theorem inl_map {K₁ L₁ K₂ L₂ : CochainComplex C₂ ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (p q : ℤ) (h : p + (-1) = q) :
    (mappingCone.inl φ₁).v p q h ≫ (mappingCone.map φ₁ φ₂ a b comm).f q =
      a.f p ≫ (mappingCone.inl φ₂).v p q h := by
  simp [mappingCone.map]

open CochainComplex in
omit [HasDerivedCategory.{w₂} C₂] in
theorem inr_map {K₁ L₁ K₂ L₂ : CochainComplex C₂ ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (q : ℤ) :
    (mappingCone.inr φ₁).f q ≫ (mappingCone.map φ₁ φ₂ a b comm).f q =
      b.f q ≫ (mappingCone.inr φ₂).f q := by
  simp [mappingCone.map]

open CochainComplex in
/-- Isomorphic morphisms have isomorphic cones. -/
noncomputable def coneMapIso {K₁ L₁ K₂ L₂ : CochainComplex C₂ ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ≅ K₂) (b : L₁ ≅ L₂) (comm : φ₁ ≫ b.hom = a.hom ≫ φ₂) :
    mappingCone φ₁ ≅ mappingCone φ₂ where
  hom := mappingCone.map φ₁ φ₂ a.hom b.hom comm
  inv := mappingCone.map φ₂ φ₁ a.inv b.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, comm, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.hom_inv_id]
    exact mappingCone.map_id _
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [Iso.inv_hom_id]
    exact mappingCone.map_id _

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem cone_comm {M N : CochainComplex C₁ ℤ} (f : M ⟶ N) :
    (NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M ≫
        (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map f =
      (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
        (NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app N :=
  ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).naturality f).symm

open CochainComplex in
omit [HasDerivedCategory.{w₂} C₂] in
theorem inl_shiftIso_inv {K L : CochainComplex C₂ ℤ} (φ : K ⟶ L) (n p q : ℤ) (h : p + (-1) = q) :
    (mappingCone.inl ((CategoryTheory.shiftFunctor _ n).map φ)).v p q h ≫ (mappingCone.shiftIso φ n).inv.f q =
      (n.negOnePow • (mappingCone.inl φ).v (p + n) (q + n) (by lia) :) := by
  simp only [mappingCone.shiftIso, mappingCone.inl_v_desc_f]
  rw [HomComplex.Cochain.units_smul_v]
  exact congrArg (fun t => n.negOnePow • t) (HomComplex.Cochain.shift_v' _ n p q h)

open CochainComplex in
omit [HasDerivedCategory.{w₂} C₂] in
theorem inr_shiftIso_inv {K L : CochainComplex C₂ ℤ} (φ : K ⟶ L) (n q : ℤ) :
    (mappingCone.inr ((CategoryTheory.shiftFunctor _ n).map φ)).f q ≫ (mappingCone.shiftIso φ n).inv.f q =
      ((mappingCone.inr φ).f (q + n) :) := by
  simp only [mappingCone.shiftIso, mappingCone.inr_f_desc_f]
  rfl

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem coneShift_comm (n : ℤ) (M : CochainComplex C₁ ℤ) :
    (NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app (M⟦n⟧) ≫
        (((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app M).hom =
      (((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app M).hom ≫
        ((CategoryTheory.shiftFunctor _ n).map ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)) := by
  ext i
  exact (Category.comp_id _).trans (Category.id_comp _).symm

open CochainComplex in
/-- The cone functor commutes with the shift by `n`, on objects. -/
noncomputable def coneShiftApp (n : ℤ) (M : CochainComplex C₁ ℤ) :
    (coneFunctor θ).obj (M⟦n⟧) ≅ ((coneFunctor θ).obj M)⟦n⟧ :=
  coneMapIso _ (((CategoryTheory.shiftFunctor _ n).map ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)))
    (((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app M)
    (((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).app M)
    (coneShift_comm θ n M) ≪≫
    (mappingCone.shiftIso _ n).symm

open CochainComplex in
omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem inl_coneShiftApp (n : ℤ) (M : CochainComplex C₁ ℤ) (p q : ℤ) (h : p + (-1) = q) :
    (mappingCone.inl ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app (M⟦n⟧))).v p q h ≫
      (coneShiftApp θ n M).hom.f q =
    (n.negOnePow • (mappingCone.inl
      ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).v (p + n) (q + n)
        (by lia) :) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t => t ≫ _) 
    ((inl_map _ _ _ _ (coneShift_comm θ n M) p q h).trans (Category.id_comp _))).trans ?_
  exact inl_shiftIso_inv _ n p q h

open CochainComplex in
omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem inr_coneShiftApp (n : ℤ) (M : CochainComplex C₁ ℤ) (q : ℤ) :
    (mappingCone.inr ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app (M⟦n⟧))).f q ≫
      (coneShiftApp θ n M).hom.f q =
    ((mappingCone.inr
      ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).f (q + n) :) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t => t ≫ _) 
    ((inr_map _ _ _ _ (coneShift_comm θ n M) q).trans (Category.id_comp _))).trans ?_
  exact inr_shiftIso_inv _ n q

omit [HasDerivedCategory.{w₂} C₂] in
theorem sq_aux {A A' B B' D D' : C₂} (u : ℤˣ) (i : A ⟶ B) (g : B ⟶ B') (s' : B' ⟶ D')
    (x : A ⟶ A') (i' : A' ⟶ B') (j' : A' ⟶ D') (s : B ⟶ D) (j : A ⟶ D) (t : D ⟶ D')
    (l1 : i ≫ g = x ≫ i') (l2 : i' ≫ s' = u • j') (r1 : i ≫ s = u • j) (r2 : j ≫ t = x ≫ j') :
    i ≫ g ≫ s' = i ≫ s ≫ t := by
  rw [← Category.assoc, l1, Category.assoc, l2, ← Category.assoc, r1, Linear.units_smul_comp, r2,
    Linear.comp_units_smul]

omit [HasDerivedCategory.{w₂} C₂] in
theorem add_aux {A A' B B₂ B₁ B₀ E : C₂} (u v w : ℤˣ) (hw : w = u * v) (i : A ⟶ B) (S : B ⟶ E)
    (j : A ⟶ E) (g : B ⟶ B₂) (s₂ : B₂ ⟶ B₁) (s₁ : B₁ ⟶ B₀) (ε : B₀ ⟶ E) (x : A ⟶ A')
    (i₂ : A' ⟶ B₂) (i₁ : A' ⟶ B₁) (i₀ : A' ⟶ B₀) (h : i ≫ S = w • j) (h₂ : i ≫ g = x ≫ i₂)
    (h₁ : i₂ ≫ s₂ = v • i₁) (h₀ : i₁ ≫ s₁ = u • i₀) (hε : x ≫ i₀ ≫ ε = j) :
    i ≫ S = i ≫ g ≫ s₂ ≫ s₁ ≫ ε := by
  rw [h, ← Category.assoc i g, h₂, Category.assoc, ← Category.assoc i₂, h₁,
    Linear.units_smul_comp, ← Category.assoc i₁, h₀, Linear.units_smul_comp, smul_smul,
    Linear.comp_units_smul, hε, hw, mul_comm]

omit [HasDerivedCategory.{w₂} C₂] in
theorem zero_aux {A A' B B₀ E : C₂} (w : ℤˣ) (hw : w = 1) (i : A ⟶ B) (S : B ⟶ E)
    (j : A ⟶ E) (g : B ⟶ B₀) (ε : B₀ ⟶ E) (x : A ⟶ A') (i₀ : A' ⟶ B₀) (h : i ≫ S = w • j)
    (h₂ : i ≫ g = x ≫ i₀) (hε : x ≫ i₀ ≫ ε = j) : i ≫ S = i ≫ g ≫ ε := by
  rw [h, ← Category.assoc i g, h₂, Category.assoc, hε, hw, one_smul]

open CochainComplex in
omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem inl_eq (M : CochainComplex C₁ ℤ) {p p' q q' : ℤ} (hp : p = p') (hq : q' = q)
    (h : p + (-1) = q) (h' : p' + (-1) = q') :
    F₁.map (M.XIsoOfEq hp).hom ≫
      (mappingCone.inl ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).v p' q' h' ≫
      ((mappingCone ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).XIsoOfEq
        hq).hom =
    (mappingCone.inl ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).v p q h := by
  subst hp hq
  simp
  exact Category.comp_id _

open CochainComplex in
omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem inr_eq (M : CochainComplex C₁ ℤ) {q q' : ℤ} (hq : q = q') :
    F₂.map (M.XIsoOfEq hq).hom ≫
      (mappingCone.inr ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).f q' ≫
      ((mappingCone ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).XIsoOfEq
        hq.symm).hom =
    (mappingCone.inr ((NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M)).f q := by
  subst hq
  simp
  exact Category.comp_id _

/-- The cone functor commutes with the shift by `n`. -/
noncomputable def coneShiftIso (n : ℤ) :
    shiftFunctor (CochainComplex C₁ ℤ) n ⋙ coneFunctor θ ≅
      coneFunctor θ ⋙ shiftFunctor (CochainComplex C₂ ℤ) n :=
  NatIso.ofComponents (coneShiftApp θ n) (fun {M N} f => by
    apply HomologicalComplex.hom_ext
    intro i
    apply CochainComplex.mappingCone.ext_from _ (i + 1) i rfl
    · have l1 := inl_map _ _ _ _ (cone_comm θ ((CategoryTheory.shiftFunctor _ n).map f)) (i + 1) i (by lia)
      have l2 := inl_coneShiftApp θ n N (i + 1) i (by lia)
      have r1 := inl_coneShiftApp θ n M (i + 1) i (by lia)
      have r2 := inl_map _ _ _ _ (cone_comm θ f) (i + 1 + n) (i + n) (by lia)
      exact sq_aux n.negOnePow _ _ _ _ _ _ _ _ _ l1 l2 r1 r2
    · have l1 := inr_map _ _ _ _ (cone_comm θ ((CategoryTheory.shiftFunctor _ n).map f)) i
      have l2 := (inr_coneShiftApp θ n N i).trans (one_smul ℤˣ _).symm
      have r1 := (inr_coneShiftApp θ n M i).trans (one_smul ℤˣ _).symm
      have r2 := inr_map _ _ _ _ (cone_comm θ f) (i + n)
      exact sq_aux 1 _ _ _ _ _ _ _ _ _ l1 l2 r1 r2)

noncomputable instance coneFunctorCommShift : (coneFunctor θ).CommShift ℤ where
  commShiftIso := coneShiftIso θ
  commShiftIso_zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    rw [Functor.CommShift.isoZero_hom_app]
    apply HomologicalComplex.hom_ext
    intro i
    apply CochainComplex.mappingCone.ext_from _ (i + 1) i rfl
    · have h := inl_coneShiftApp θ 0 M (i + 1) i (by lia)
      have h₂ := inl_map _ _ _ _
        (cone_comm θ ((shiftFunctorZero (CochainComplex C₁ ℤ) ℤ).hom.app M)) (i + 1) i (by lia)
      have hε := inl_eq θ M (p := i + 1 + 0) (p' := i + 1) (q := i + 0) (q' := i)
        (by lia) (by lia) (by lia) (by lia)
      exact zero_aux (0 : ℤ).negOnePow Int.negOnePow_zero _ _ _ _ _ _ _ h h₂ hε
    · have h := (inr_coneShiftApp θ 0 M i).trans (one_smul ℤˣ _).symm
      have h₂ := inr_map _ _ _ _
        (cone_comm θ ((shiftFunctorZero (CochainComplex C₁ ℤ) ℤ).hom.app M)) i
      have hε := inr_eq θ M (q := i + 0) (q' := i) (by lia)
      exact zero_aux 1 rfl _ _ _ _ _ _ _ h h₂ hε
  commShiftIso_add := fun a b => by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    rw [Functor.CommShift.isoAdd_hom_app]
    apply HomologicalComplex.hom_ext
    intro i
    apply CochainComplex.mappingCone.ext_from _ (i + 1) i rfl
    · have h := inl_coneShiftApp θ (a + b) M (i + 1) i (by lia)
      have h₂ := inl_map _ _ _ _
        (cone_comm θ ((shiftFunctorAdd (CochainComplex C₁ ℤ) a b).hom.app M)) (i + 1) i (by lia)
      have h₁ := inl_coneShiftApp θ b (M⟦a⟧) (i + 1) i (by lia)
      have h₀ := inl_coneShiftApp θ a M (i + 1 + b) (i + b) (by lia)
      have hε := inl_eq θ M (p := i + 1 + (a + b)) (p' := i + 1 + b + a) (q := i + (a + b))
        (q' := i + b + a) (by lia) (by lia) (by lia) (by lia)
      exact add_aux a.negOnePow b.negOnePow (a + b).negOnePow (Int.negOnePow_add a b)
        _ _ _ _ _ _ _ _ _ _ _ h h₂ h₁ h₀ hε
    · have h := (inr_coneShiftApp θ (a + b) M i).trans (one_smul ℤˣ _).symm
      have h₂ := inr_map _ _ _ _
        (cone_comm θ ((shiftFunctorAdd (CochainComplex C₁ ℤ) a b).hom.app M)) i
      have h₁ := (inr_coneShiftApp θ b (M⟦a⟧) i).trans (one_smul ℤˣ _).symm
      have h₀ := (inr_coneShiftApp θ a M (i + b)).trans (one_smul ℤˣ _).symm
      have hε := inr_eq θ M (q := i + (a + b)) (q' := i + b + a) (by lia)
      exact add_aux 1 1 1 rfl _ _ _ _ _ _ _ _ _ _ _ h h₂ h₁ h₀ hε

section Comparison

open CochainComplex

variable {X Y : CochainComplex C₁ ℤ} (f : X ⟶ Y)

/-- `θ` evaluated on a complex. -/
noncomputable abbrev tm (M : CochainComplex C₁ ℤ) :
    (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶
      (F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj M :=
  (NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app M

/-- The image of the tautological cochain `inl f` under the cone functor. -/
noncomputable def coneInl :
    HomComplex.Cochain (mappingCone (tm θ X)) (mappingCone (tm θ (mappingCone f))) (-1) :=
  HomComplex.Cochain.mk fun p q hpq =>
    (mappingCone.fst (tm θ X)).1.v p (p + 1) rfl ≫
        (-(F₁.map ((mappingCone.inl f).v (p + 1) p (by lia)))) ≫
          (mappingCone.inl (tm θ (mappingCone f))).v p q hpq +
      (mappingCone.snd (tm θ X)).v p p (add_zero p) ≫ F₂.map ((mappingCone.inl f).v p q hpq) ≫
        (mappingCone.inr (tm θ (mappingCone f))).f q

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem inl_coneInl (p q r : ℤ) (hr : r = p + 1) (hpq : p + (-1) = q) :
    (mappingCone.inl (tm θ X)).v r p (by lia) ≫ (coneInl θ f).v p q hpq =
      -(F₁.map ((mappingCone.inl f).v r p (by lia)) ≫
        (mappingCone.inl (tm θ (mappingCone f))).v p q hpq) := by
  subst hr
  simp [coneInl]
  exact Preadditive.neg_comp _ _

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem inr_coneInl (p q : ℤ) (hpq : p + (-1) = q) :
    (mappingCone.inr (tm θ X)).f p ≫ (coneInl θ f).v p q hpq =
      F₂.map ((mappingCone.inl f).v p q hpq) ≫
        (mappingCone.inr (tm θ (mappingCone f))).f q := by
  simp [coneInl]
  rfl

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem map_inl_d (F : C₁ ⥤ C₂) [F.Additive] (i j k : ℤ) (hij : i + (-1) = j)
    (hik : k + (-1) = i) :
    F.map ((mappingCone.inl f).v i j hij) ≫ F.map ((mappingCone f).d j i) =
      F.map (f.f i) ≫ F.map ((mappingCone.inr f).f i) -
        F.map (X.d i k) ≫ F.map ((mappingCone.inl f).v k i hik) := by
  rw [← F.map_comp, mappingCone.inl_v_d f i j k hij hik, F.map_sub, F.map_comp, F.map_comp]

omit [HasDerivedCategory.{w₂} C₂] in
theorem δ_aux₁ {A B E E' B' G H G' A₂ A' Y₁ BY : C₂} (i : A ⟶ B) (a₁ : B ⟶ E') (d₁ : E' ⟶ E)
    (d₂ : B ⟶ B') (a₂ : B' ⟶ E) (x : A ⟶ G) (j : G ⟶ E') (tc : G ⟶ H) (rc : H ⟶ E) (dc : G ⟶ G')
    (jc : G' ⟶ E) (tx : A ⟶ A₂) (k : A₂ ⟶ B') (dx : A ⟶ A') (i' : A' ⟶ B') (x' : A' ⟶ G')
    (y : A₂ ⟶ H) (f₁ : A ⟶ Y₁) (s : Y₁ ⟶ G') (m₁ : B ⟶ BY) (m₂ : BY ⟶ E) (iy : Y₁ ⟶ BY)
    (l1 : i ≫ a₁ = -(x ≫ j)) (l5 : j ≫ d₁ = tc ≫ rc - dc ≫ jc) (l2 : i ≫ d₂ = tx ≫ k - dx ≫ i')
    (l3 : i' ≫ a₂ = -(x' ≫ jc)) (l4 : k ≫ a₂ = y ≫ rc) (l6 : x ≫ dc = f₁ ≫ s - dx ≫ x')
    (l9 : x ≫ tc = tx ≫ y) (l7 : i ≫ m₁ = f₁ ≫ iy) (l8 : iy ≫ m₂ = s ≫ jc) :
    i ≫ (a₁ ≫ d₁ + d₂ ≫ a₂) = i ≫ m₁ ≫ m₂ := by
  rw [Preadditive.comp_add, ← Category.assoc i a₁, l1, ← Category.assoc i d₂, l2,
    Preadditive.neg_comp, Category.assoc x, l5, ← Category.assoc i m₁, l7, Category.assoc f₁, l8,
    Preadditive.comp_sub, ← Category.assoc x tc, l9, ← Category.assoc x dc, l6,
    Preadditive.sub_comp (tx ≫ k), Category.assoc tx k, l4, Category.assoc dx i', l3,
    Preadditive.sub_comp, Preadditive.comp_neg]
  simp only [Category.assoc]
  abel

omit [HasDerivedCategory.{w₂} C₂] in
theorem δ_aux₂ {A B E E' B' G G' A' Y₁ BY : C₂} (k : A ⟶ B) (a₁ : B ⟶ E') (d₁ : E' ⟶ E)
    (d₂ : B ⟶ B') (a₂ : B' ⟶ E) (x : A ⟶ G) (r : G ⟶ E') (rc : G' ⟶ E) (dc : G ⟶ G')
    (dx : A ⟶ A') (k' : A' ⟶ B') (x' : A' ⟶ G')
    (f₂ : A ⟶ Y₁) (s : Y₁ ⟶ G') (m₁ : B ⟶ BY) (m₂ : BY ⟶ E) (ky : Y₁ ⟶ BY)
    (l1 : k ≫ a₁ = x ≫ r) (l4 : r ≫ d₁ = dc ≫ rc) (l2 : k ≫ d₂ = dx ≫ k')
    (l3 : k' ≫ a₂ = x' ≫ rc) (l6 : x ≫ dc = f₂ ≫ s - dx ≫ x')
    (l7 : k ≫ m₁ = f₂ ≫ ky) (l8 : ky ≫ m₂ = s ≫ rc) :
    k ≫ (a₁ ≫ d₁ + d₂ ≫ a₂) = k ≫ m₁ ≫ m₂ := by
  rw [Preadditive.comp_add, ← Category.assoc k a₁, l1, ← Category.assoc k d₂, l2,
    Category.assoc x, l4, ← Category.assoc k m₁, l7, Category.assoc f₂, l8,
    ← Category.assoc x dc, l6, Category.assoc dx k', l3, Preadditive.sub_comp]
  simp only [Category.assoc]
  abel

/-- The cone functor on morphisms, with the cones visible in the type. -/
noncomputable abbrev cm {M N : CochainComplex C₁ ℤ} (g : M ⟶ N) :
    mappingCone (tm θ M) ⟶ mappingCone (tm θ N) :=
  mappingCone.map _ _ _ _ (cone_comm θ g)

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem δ_coneInl :
    HomComplex.δ (-1) 0 (coneInl θ f) =
      HomComplex.Cochain.ofHom (cm θ f ≫ cm θ (mappingCone.inr f)) := by
  ext p
  rw [HomComplex.δ_v (-1) 0 (neg_add_cancel 1) _ p p (add_zero p) (p - 1) (p + 1) rfl rfl,
    Int.negOnePow_zero, one_smul, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f]
  apply mappingCone.ext_from _ (p + 1) p rfl
  · have l1 := inl_coneInl θ f p (p - 1) (p + 1) rfl (by lia)
    have l2 := mappingCone.inl_v_d (tm θ X) (p + 1) p (p + 1 + 1) (by lia) (by lia)
    have l3 := inl_coneInl θ f (p + 1) p (p + 1 + 1) rfl (by lia)
    have l4 := inr_coneInl θ f (p + 1) p (by lia)
    have l5 := mappingCone.inl_v_d (tm θ (mappingCone f)) p (p - 1) (p + 1) (by lia) (by lia)
    have l6 := map_inl_d f F₁ (p + 1) p (p + 1 + 1) (by lia) (by lia)
    have l7 := inl_map _ _ _ _ (cone_comm θ f) (p + 1) p (by lia)
    have l8 := inl_map _ _ _ _ (cone_comm θ (mappingCone.inr f)) (p + 1) p (by lia)
    have l9 := θ.naturality ((mappingCone.inl f).v (p + 1) p (by lia))
    exact δ_aux₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l1 l5 l2 l3 l4 l6 l9 l7 l8
  · have l1 := inr_coneInl θ f p (p - 1) (by lia)
    have l2 := mappingCone.inr_f_d (tm θ X) p (p + 1)
    have l3 := inr_coneInl θ f (p + 1) p (by lia)
    have l4 := mappingCone.inr_f_d (tm θ (mappingCone f)) (p - 1) p
    have l6 := map_inl_d f F₂ p (p - 1) (p + 1) (by lia) (by lia)
    have l7 := inr_map _ _ _ _ (cone_comm θ f) p
    have l8 := inr_map _ _ _ _ (cone_comm θ (mappingCone.inr f)) p
    exact δ_aux₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l1 l4 l2 l3 l6 l7 l8

/-- The comparison from the cone of `Φ f` to `Φ (cone f)`, for `Φ` the cone functor. -/
noncomputable def coneComparison :
    mappingCone (cm θ f) ⟶ mappingCone (tm θ (mappingCone f)) :=
  mappingCone.desc _ (coneInl θ f) (cm θ (mappingCone.inr f)) (δ_coneInl θ f)

omit [HasDerivedCategory.{w₂} C₂] in
theorem iso_aux {P Q' R S CX CY T U V W : C₂} (iP : P ⟶ CX) (iQ : Q' ⟶ CX) (iR : R ⟶ CY)
    (iS : S ⟶ CY) (jX : CX ⟶ T) (jY : CY ⟶ T) (w₁ : U ⟶ W) (w₂ : V ⟶ W)
    (ui : P ⟶ U) (ur : R ⟶ U) (uf : U ⟶ P) (us : U ⟶ R)
    (vi : Q' ⟶ V) (vr : S ⟶ V) (vf : V ⟶ Q') (vs : V ⟶ S)
    (hT : ∀ {Z : C₂} (a b : T ⟶ Z), jX ≫ a = jX ≫ b → jY ≫ a = jY ≫ b → a = b)
    (hX : ∀ {Z : C₂} (a b : CX ⟶ Z), iP ≫ a = iP ≫ b → iQ ≫ a = iQ ≫ b → a = b)
    (hY : ∀ {Z : C₂} (a b : CY ⟶ Z), iR ≫ a = iR ≫ b → iS ≫ a = iS ≫ b → a = b)
    (hW : ∀ {Z : C₂} (a b : W ⟶ Z), w₁ ≫ a = w₁ ≫ b → w₂ ≫ a = w₂ ≫ b → a = b)
    (e : T ⟶ W) (g : W ⟶ T) (α : CX ⟶ W) (β : CY ⟶ W) (he₁ : jX ≫ e = α) (he₂ : jY ≫ e = β)
    (h₁ : iP ≫ α = -(ui ≫ w₁)) (h₂ : iQ ≫ α = vi ≫ w₂) (h₃ : iR ≫ β = ur ≫ w₁)
    (h₄ : iS ≫ β = vr ≫ w₂)
    (hg₁ : w₁ ≫ g = -(uf ≫ iP ≫ jX) + us ≫ iR ≫ jY)
    (hg₂ : w₂ ≫ g = vf ≫ iQ ≫ jX + vs ≫ iS ≫ jY)
    (u₁ : ui ≫ uf = 𝟙 _) (u₂ : ui ≫ us = 0) (u₃ : ur ≫ uf = 0) (u₄ : ur ≫ us = 𝟙 _)
    (u₅ : uf ≫ ui + us ≫ ur = 𝟙 _)
    (v₁ : vi ≫ vf = 𝟙 _) (v₂ : vi ≫ vs = 0) (v₃ : vr ≫ vf = 0) (v₄ : vr ≫ vs = 𝟙 _)
    (v₅ : vf ≫ vi + vs ≫ vr = 𝟙 _) : IsIso e := by
  refine ⟨g, ?_, ?_⟩
  · apply hT
    · rw [← Category.assoc, he₁, Category.comp_id]
      apply hX
      · rw [← Category.assoc, h₁, Preadditive.neg_comp, Category.assoc, hg₁, Preadditive.comp_add,
          Preadditive.comp_neg, ← Category.assoc ui, ← Category.assoc ui, u₁, u₂]
        simp
      · rw [← Category.assoc, h₂, Category.assoc, hg₂, Preadditive.comp_add,
          ← Category.assoc vi, ← Category.assoc vi, v₁, v₂]
        simp
    · rw [← Category.assoc, he₂, Category.comp_id]
      apply hY
      · rw [← Category.assoc, h₃, Category.assoc, hg₁, Preadditive.comp_add,
          Preadditive.comp_neg, ← Category.assoc ur, ← Category.assoc ur, u₃, u₄]
        simp
      · rw [← Category.assoc, h₄, Category.assoc, hg₂, Preadditive.comp_add,
          ← Category.assoc vr, ← Category.assoc vr, v₃, v₄]
        simp
  · apply hW
    · rw [← Category.assoc, hg₁, Preadditive.add_comp, Preadditive.neg_comp]
      simp only [Category.assoc]
      rw [he₁, he₂, h₁, h₃, Preadditive.comp_neg, neg_neg, ← Category.assoc, ← Category.assoc,
        ← Preadditive.add_comp, u₅, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, hg₂, Preadditive.add_comp]
      simp only [Category.assoc]
      rw [he₁, he₂, h₂, h₄, ← Category.assoc, ← Category.assoc,
        ← Preadditive.add_comp, v₅, Category.id_comp, Category.comp_id]

omit [HasDerivedCategory.{w₂} C₂] in
theorem proj_aux₁ {U V W T : C₂} (w : U ⟶ W) (q₁ : W ⟶ U) (q₂ : W ⟶ V) (a : U ⟶ T) (b : V ⟶ T)
    (h₁ : w ≫ q₁ = 𝟙 _) (h₂ : w ≫ q₂ = 0) : w ≫ (q₁ ≫ a + q₂ ≫ b) = a := by
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc w q₂, h₁, h₂,
    Category.id_comp, zero_comp, add_zero]

omit [HasDerivedCategory.{w₂} C₂] in
theorem proj_aux₂ {U V W T : C₂} (w : V ⟶ W) (q₁ : W ⟶ U) (q₂ : W ⟶ V) (a : U ⟶ T) (b : V ⟶ T)
    (h₁ : w ≫ q₁ = 0) (h₂ : w ≫ q₂ = 𝟙 _) : w ≫ (q₁ ≫ a + q₂ ≫ b) = b := by
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc w q₂, h₁, h₂,
    Category.id_comp, zero_comp, zero_add]

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem coneComparison_isIso : IsIso (coneComparison θ f) := by
  have key : ∀ n : ℤ, IsIso ((coneComparison θ f).f n) := fun n => by
    let uf := F₁.map ((mappingCone.fst f).1.v (n + 1) (n + 1 + 1) rfl)
    let us := F₁.map ((mappingCone.snd f).v (n + 1) (n + 1) (add_zero _))
    let vf := F₂.map ((mappingCone.fst f).1.v n (n + 1) rfl)
    let vs := F₂.map ((mappingCone.snd f).v n n (add_zero _))
    let ui := F₁.map ((mappingCone.inl f).v (n + 1 + 1) (n + 1) (by lia))
    let ur := F₁.map ((mappingCone.inr f).f (n + 1))
    let vi := F₂.map ((mappingCone.inl f).v (n + 1) n (by lia))
    let vr := F₂.map ((mappingCone.inr f).f n)
    let iP := (mappingCone.inl (tm θ X)).v (n + 1 + 1) (n + 1) (by lia)
    let iQ := (mappingCone.inr (tm θ X)).f (n + 1)
    let iR := (mappingCone.inl (tm θ Y)).v (n + 1) n (by lia)
    let iS := (mappingCone.inr (tm θ Y)).f n
    let jX := (mappingCone.inl (cm θ f)).v (n + 1) n (by lia)
    let jY := (mappingCone.inr (cm θ f)).f n
    let w₁ := (mappingCone.inl (tm θ (mappingCone f))).v (n + 1) n (by lia)
    let w₂ := (mappingCone.inr (tm θ (mappingCone f))).f n
    let q₁ := (mappingCone.fst (tm θ (mappingCone f))).1.v n (n + 1) rfl
    let q₂ := (mappingCone.snd (tm θ (mappingCone f))).v n n (add_zero _)
    have wq₁ : w₁ ≫ q₁ = 𝟙 _ := mappingCone.inl_v_fst_v _ _ _ _
    have wq₂ : w₁ ≫ q₂ = 0 := mappingCone.inl_v_snd_v _ _ _ _
    have wq₃ : w₂ ≫ q₁ = 0 := mappingCone.inr_f_fst_v _ _ _ _
    have wq₄ : w₂ ≫ q₂ = 𝟙 _ := mappingCone.inr_f_snd_v _ _
    refine iso_aux iP iQ iR iS jX jY w₁ w₂ ui ur uf us vi vr vf vs
      (fun a b h h' => mappingCone.ext_from _ (n + 1) n rfl h h')
      (fun a b h h' => mappingCone.ext_from _ (n + 1 + 1) (n + 1) rfl h h')
      (fun a b h h' => mappingCone.ext_from _ (n + 1) n rfl h h')
      (fun a b h h' => mappingCone.ext_from _ (n + 1) n rfl h h')
      _ (q₁ ≫ (-(uf ≫ iP ≫ jX) + us ≫ iR ≫ jY) + q₂ ≫ (vf ≫ iQ ≫ jX + vs ≫ iS ≫ jY)) _ _
      (mappingCone.inl_v_desc_f _ _ _ _ (n + 1) n (by lia)) (mappingCone.inr_f_desc_f _ _ _ _ n)
      (inl_coneInl θ f (n + 1) n (n + 1 + 1) rfl (by lia)) (inr_coneInl θ f (n + 1) n (by lia))
      (inl_map _ _ _ _ (cone_comm θ (mappingCone.inr f)) (n + 1) n (by lia))
      (inr_map _ _ _ _ (cone_comm θ (mappingCone.inr f)) n)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact proj_aux₁ _ _ _ _ _ wq₁ wq₂
    · exact proj_aux₂ _ _ _ _ _ wq₃ wq₄
    · exact (F₁.map_comp _ _).symm.trans ((congrArg F₁.map
        (mappingCone.inl_v_fst_v f _ _ _)).trans (F₁.map_id _))
    · exact (F₁.map_comp _ _).symm.trans ((congrArg F₁.map
        (mappingCone.inl_v_snd_v f _ _ _)).trans (F₁.map_zero _ _))
    · exact (F₁.map_comp _ _).symm.trans ((congrArg F₁.map
        (mappingCone.inr_f_fst_v f _ _ _)).trans (F₁.map_zero _ _))
    · exact (F₁.map_comp _ _).symm.trans ((congrArg F₁.map
        (mappingCone.inr_f_snd_v f _)).trans (F₁.map_id _))
    · have := congrArg F₁.map (mappingCone.id_X f (n + 1) (n + 1 + 1) rfl)
      rwa [F₁.map_add, F₁.map_comp, F₁.map_comp, F₁.map_id] at this
    · exact (F₂.map_comp _ _).symm.trans ((congrArg F₂.map
        (mappingCone.inl_v_fst_v f _ _ _)).trans (F₂.map_id _))
    · exact (F₂.map_comp _ _).symm.trans ((congrArg F₂.map
        (mappingCone.inl_v_snd_v f _ _ _)).trans (F₂.map_zero _ _))
    · exact (F₂.map_comp _ _).symm.trans ((congrArg F₂.map
        (mappingCone.inr_f_fst_v f _ _ _)).trans (F₂.map_zero _ _))
    · exact (F₂.map_comp _ _).symm.trans ((congrArg F₂.map
        (mappingCone.inr_f_snd_v f _)).trans (F₂.map_id _))
    · have := congrArg F₂.map (mappingCone.id_X f n (n + 1) rfl)
      rwa [F₂.map_add, F₂.map_comp, F₂.map_comp, F₂.map_id] at this
  exact HomologicalComplex.Hom.isIso_of_components _

omit [HasDerivedCategory.{w₂} C₂] in
theorem shift_aux₁ {P Q' CX T U V W W' : C₂} (iP : P ⟶ CX) (iQ : Q' ⟶ CX) (jX : CX ⟶ T)
    (hX : ∀ {Z : C₂} (a b : CX ⟶ Z), iP ≫ a = iP ≫ b → iQ ≫ a = iQ ≫ b → a = b)
    (e : T ⟶ W) (m : W ⟶ W') (s : W' ⟶ CX) (t : T ⟶ CX) (α : CX ⟶ W) (ui : P ⟶ U) (vi : Q' ⟶ V)
    (w₁ : U ⟶ W) (w₂ : V ⟶ W) (y : U ⟶ P) (y' : V ⟶ Q') (w₁' : P ⟶ W') (w₂' : Q' ⟶ W')
    (he : jX ≫ e = α) (h₁ : iP ≫ α = -(ui ≫ w₁)) (h₂ : iQ ≫ α = vi ≫ w₂)
    (hm₁ : w₁ ≫ m = y ≫ w₁') (hm₂ : w₂ ≫ m = y' ≫ w₂') (hy : ui ≫ y = -𝟙 _)
    (hy' : vi ≫ y' = -𝟙 _) (hs₁ : w₁' ≫ s = -iP) (hs₂ : w₂' ≫ s = iQ) (ht : jX ≫ t = -𝟙 _) :
    jX ≫ e ≫ m ≫ s = jX ≫ t := by
  rw [← Category.assoc, he, ht]
  apply hX
  · rw [← Category.assoc, h₁, Preadditive.neg_comp, Category.assoc, ← Category.assoc w₁, hm₁,
      Category.assoc, hs₁, ← Category.assoc, hy]
    simp
  · rw [← Category.assoc, h₂, Category.assoc, ← Category.assoc w₂, hm₂,
      Category.assoc, hs₂, ← Category.assoc, hy']
    simp

omit [HasDerivedCategory.{w₂} C₂] in
theorem shift_aux₂ {R S CX CY T U V W W' P Q' : C₂} (iR : R ⟶ CY) (iS : S ⟶ CY) (jY : CY ⟶ T)
    (hY : ∀ {Z : C₂} (a b : CY ⟶ Z), iR ≫ a = iR ≫ b → iS ≫ a = iS ≫ b → a = b)
    (e : T ⟶ W) (m : W ⟶ W') (s : W' ⟶ CX) (t : T ⟶ CX) (β : CY ⟶ W) (ur : R ⟶ U) (vr : S ⟶ V)
    (w₁ : U ⟶ W) (w₂ : V ⟶ W) (y : U ⟶ P) (y' : V ⟶ Q') (w₁' : P ⟶ W') (w₂' : Q' ⟶ W')
    (he : jY ≫ e = β) (h₁ : iR ≫ β = ur ≫ w₁) (h₂ : iS ≫ β = vr ≫ w₂)
    (hm₁ : w₁ ≫ m = y ≫ w₁') (hm₂ : w₂ ≫ m = y' ≫ w₂') (hy : ur ≫ y = 0)
    (hy' : vr ≫ y' = 0) (ht : jY ≫ t = 0) :
    jY ≫ e ≫ m ≫ s = jY ≫ t := by
  rw [← Category.assoc, he, ht]
  apply hY
  · rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc w₁, hm₁,
      Category.assoc, ← Category.assoc, hy]
    simp
  · rw [← Category.assoc, h₂, Category.assoc, ← Category.assoc w₂, hm₂,
      Category.assoc, ← Category.assoc, hy']
    simp

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem map_inl_mor₃ (F : C₁ ⥤ C₂) [F.Additive] (n : ℤ) :
    F.map ((mappingCone.inl f).v (n + 1) n (by lia)) ≫ F.map ((mappingCone.triangle f).mor₃.f n) =
      -𝟙 (F.obj (X.X (n + 1))) := by
  refine (F.map_comp _ _).symm.trans ((congrArg F.map
    (mappingCone.inl_v_triangle_mor₃_f f (n + 1) n (by lia))).trans ?_)
  have h : ∀ t : X.X (n + 1) ⟶ X.X (n + 1), t = 𝟙 _ → F.map (-t) = -𝟙 _ := by
    rintro _ rfl
    rw [F.map_neg, F.map_id]
  exact h _ rfl

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem map_inr_mor₃ (F : C₁ ⥤ C₂) [F.Additive] (n : ℤ) :
    F.map ((mappingCone.inr f).f n) ≫ F.map ((mappingCone.triangle f).mor₃.f n) = 0 :=
  (F.map_comp _ _).symm.trans ((congrArg F.map
    (mappingCone.inr_f_triangle_mor₃_f f n)).trans (F.map_zero _ _))

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem coneComparison_mor₃ :
    coneComparison θ f ≫ (coneFunctor θ).map (mappingCone.triangle f).mor₃ ≫
        ((coneFunctor θ).commShiftIso (1 : ℤ)).hom.app X =
      (mappingCone.triangle ((coneFunctor θ).map f)).mor₃ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply mappingCone.ext_from _ (n + 1) n rfl
  · have hs₁ : (mappingCone.inl (tm θ (X⟦(1 : ℤ)⟧))).v (n + 1) n (by lia) ≫
        (coneShiftApp θ 1 X).hom.f n =
        (-(mappingCone.inl (tm θ X)).v (n + 1 + 1) (n + 1) (by lia) :) := by
      refine (inl_coneShiftApp θ 1 X (n + 1) n (by lia)).trans ?_
      rw [Int.negOnePow_one, Units.neg_smul, one_smul]
    exact shift_aux₁ ((mappingCone.inl (tm θ X)).v (n + 1 + 1) (n + 1) (by lia))
      ((mappingCone.inr (tm θ X)).f (n + 1)) _
      (fun a b h h' => mappingCone.ext_from _ (n + 1 + 1) (n + 1) rfl h h')
      _ _ _ _ _ _ _ _ _ _ _ _ _
      (mappingCone.inl_v_desc_f _ _ _ _ (n + 1) n (by lia))
      (inl_coneInl θ f (n + 1) n (n + 1 + 1) rfl (by lia)) (inr_coneInl θ f (n + 1) n (by lia))
      (inl_map _ _ _ _ (cone_comm θ (mappingCone.triangle f).mor₃) (n + 1) n (by lia))
      (inr_map _ _ _ _ (cone_comm θ (mappingCone.triangle f).mor₃) n)
      (map_inl_mor₃ f F₁ (n + 1)) (map_inl_mor₃ f F₂ n) hs₁ (inr_coneShiftApp θ 1 X n)
      (mappingCone.inl_v_triangle_mor₃_f (cm θ f) (n + 1) n (by lia))
  · exact shift_aux₂ ((mappingCone.inl (tm θ Y)).v (n + 1) n (by lia))
      ((mappingCone.inr (tm θ Y)).f n) _
      (fun a b h h' => mappingCone.ext_from _ (n + 1) n rfl h h')
      _ _ _ _ _ _ _ _ _ _ _ _ _
      (mappingCone.inr_f_desc_f _ _ _ _ n)
      (inl_map _ _ _ _ (cone_comm θ (mappingCone.inr f)) (n + 1) n (by lia))
      (inr_map _ _ _ _ (cone_comm θ (mappingCone.inr f)) n)
      (inl_map _ _ _ _ (cone_comm θ (mappingCone.triangle f).mor₃) (n + 1) n (by lia))
      (inr_map _ _ _ _ (cone_comm θ (mappingCone.triangle f).mor₃) n)
      (map_inr_mor₃ f F₁ (n + 1)) (map_inr_mor₃ f F₂ n)
      (mappingCone.inr_f_triangle_mor₃_f (cm θ f) n)

omit [HasDerivedCategory.{w₁} C₁] in
/-- The cone functor sends cone triangles to distinguished triangles. -/
theorem coneFunctor_distinguished :
    (coneFunctor θ ⋙ Q).mapTriangle.obj (mappingCone.triangle f) ∈
      distTriang (DerivedCategory C₂) := by
  have := coneComparison_isIso θ f
  have hq : QuasiIso (coneComparison θ f) := inferInstance
  exact cone_distinguished_of_comparison (coneFunctor θ) f (coneComparison θ f) hq
    (mappingCone.inr_desc _ _ _ _) (coneComparison_mor₃ θ f)

end Comparison

section Composite

open CochainComplex

variable {G₁ G₂ : C₂ ⥤ C₁} [G₁.Additive] [G₂.Additive] (ω : G₁ ⟶ G₂)
  (p : F₂ ⋙ G₁ ⟶ 𝟭 C₁) (q : F₁ ⋙ G₂ ⟶ 𝟭 C₁)

/-- The part of `ΨΦ M ⟶ M[1]` on `G₂ (Φ M)`: project to `G₂ F₁ M[1]` and apply `q`. -/
noncomputable def counitRight (M : CochainComplex C₁ ℤ) :
    (G₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone (tm θ M)) ⟶ M⟦(1 : ℤ)⟧ where
  f n := G₂.map ((mappingCone.fst (tm θ M)).1.v n (n + 1) rfl) ≫ q.app (M.X (n + 1))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have h1 : G₂.map ((mappingCone (tm θ M)).d i (i + 1)) ≫
        G₂.map ((mappingCone.fst (tm θ M)).1.v (i + 1) (i + 1 + 1) rfl) =
        -(G₂.map ((mappingCone.fst (tm θ M)).1.v i (i + 1) rfl) ≫
          G₂.map (F₁.map (M.d (i + 1) (i + 1 + 1)))) := by
      rw [← G₂.map_comp, mappingCone.d_fst_v (tm θ M) i (i + 1) (i + 1 + 1) rfl rfl,
        G₂.map_neg, G₂.map_comp]
      rfl
    have h2 := q.naturality (M.d (i + 1) (i + 1 + 1))
    have h3 : (M⟦(1 : ℤ)⟧).d i (i + 1) = (-(M.d (i + 1) (i + 1 + 1)) :) := by
      refine (CochainComplex.shiftFunctor_obj_d' M 1 i (i + 1)).trans ?_
      rw [Int.negOnePow_one, Units.neg_smul, one_smul]
    rw [h3]
    have aux : ∀ {A₀ A₁ B₀ B₁ D₀ D₁ : C₁} (d : A₀ ⟶ A₁) (a : A₀ ⟶ B₀) (b : A₁ ⟶ B₁)
        (d' : B₀ ⟶ B₁) (u : B₀ ⟶ D₀) (v : B₁ ⟶ D₁) (e : D₀ ⟶ D₁), d ≫ b = -(a ≫ d') →
        d' ≫ v = u ≫ e → (a ≫ u) ≫ (-e) = d ≫ b ≫ v := by
      intro A₀ A₁ B₀ B₁ D₀ D₁ d a b d' u v e h h'
      rw [← Category.assoc d, h, Preadditive.neg_comp, Category.assoc a d', h',
        Preadditive.comp_neg, Category.assoc a u]
    exact aux _ _ _ _ _ _ _ h1 h2

/-- The part of `ΨΦ M ⟶ M[1]` on `G₁ (Φ M)[1]`: project to `G₁ F₂ M` and apply `p`. -/
noncomputable def counitLeft (M : CochainComplex C₁ ℤ) :
    HomComplex.Cochain ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone (tm θ M)))
      (M⟦(1 : ℤ)⟧) (-1) :=
  HomComplex.Cochain.mk fun i j hij =>
    G₁.map ((mappingCone.snd (tm θ M)).v i i (add_zero i)) ≫ p.app (M.X i) ≫
      (M.XIsoOfEq (show i = j + 1 by lia)).hom

omit [HasDerivedCategory.{w₁} C₁] in
theorem counit_aux {N N₁ N₂ S₀ S₁ M₀ M₀' M₁ P P₂ : C₁} (s₀ : N ⟶ S₀) (p₀ : S₀ ⟶ M₀) (e : M₀ ⟶ M₀')
    (d' : M₀' ⟶ M₁) (dm : M₀ ⟶ M₁) (dN : N ⟶ N₁) (s₁ : N₁ ⟶ S₁) (p₁ : S₁ ⟶ M₁) (e₁ : M₁ ⟶ M₁)
    (f : N ⟶ P) (t : P ⟶ S₁) (dS : S₀ ⟶ S₁) (w : N ⟶ N₂) (f₂ : N₂ ⟶ P₂) (q₁ : P₂ ⟶ M₁)
    (w' : P ⟶ P₂) (hd : e ≫ d' = -dm) (he : e₁ = 𝟙 _) (hS : dN ≫ s₁ = f ≫ t + s₀ ≫ dS)
    (hp : dS ≫ p₁ = p₀ ≫ dm) (hw : w ≫ f₂ = f ≫ w') (hpq : t ≫ p₁ = w' ≫ q₁) :
    (s₀ ≫ p₀ ≫ e) ≫ d' + dN ≫ s₁ ≫ p₁ ≫ e₁ = w ≫ f₂ ≫ q₁ := by
  subst he
  rw [Category.comp_id, Category.assoc, Category.assoc, hd, ← Category.assoc dN, hS,
    Preadditive.add_comp, Category.assoc f, hpq, Category.assoc s₀ dS, hp, ← Category.assoc w, hw,
    Category.assoc, Preadditive.comp_neg, Preadditive.comp_neg]
  abel

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem δ_counitLeft (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (M : CochainComplex C₁ ℤ) :
    HomComplex.δ (-1) 0 (counitLeft θ p M) =
      HomComplex.Cochain.ofHom (tm ω (mappingCone (tm θ M)) ≫ counitRight θ q M) := by
  ext n
  rw [HomComplex.δ_v (-1) 0 (neg_add_cancel 1) _ n n (add_zero n) (n - 1) (n + 1) rfl rfl,
    Int.negOnePow_zero, one_smul, HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f]
  have hd : (M.XIsoOfEq (show n = n - 1 + 1 by lia)).hom ≫ (M⟦(1 : ℤ)⟧).d (n - 1) n =
      -(M.d n (n + 1)) := by
    have h3 : (M⟦(1 : ℤ)⟧).d (n - 1) n = (-(M.d (n - 1 + 1) (n + 1)) :) := by
      refine (CochainComplex.shiftFunctor_obj_d' M 1 (n - 1) n).trans ?_
      rw [Int.negOnePow_one, Units.neg_smul, one_smul]
    rw [h3]
    refine (Preadditive.comp_neg _ _).trans ?_
    exact congrArg (fun t => -t) (HomologicalComplex.XIsoOfEq_hom_comp_d M _ _)
  have hS : G₁.map ((mappingCone (tm θ M)).d n (n + 1)) ≫
      G₁.map ((mappingCone.snd (tm θ M)).v (n + 1) (n + 1) (add_zero _)) =
      G₁.map ((mappingCone.fst (tm θ M)).1.v n (n + 1) rfl) ≫ G₁.map (θ.app (M.X (n + 1))) +
        G₁.map ((mappingCone.snd (tm θ M)).v n n (add_zero n)) ≫
          G₁.map (F₂.map (M.d n (n + 1))) := by
    rw [← G₁.map_comp, mappingCone.d_snd_v (tm θ M) n (n + 1) rfl, G₁.map_add, G₁.map_comp,
      G₁.map_comp]
    rfl
  exact counit_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd rfl hS (p.naturality (M.d n (n + 1)))
    (ω.naturality ((mappingCone.fst (tm θ M)).1.v n (n + 1) rfl)).symm (hpq (M.X (n + 1)))

/-- The comparison `ΨΦ M ⟶ M[1]` for the two cone functors. -/
noncomputable def counitMap
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (M : CochainComplex C₁ ℤ) : (coneFunctor ω).obj ((coneFunctor θ).obj M) ⟶ M⟦(1 : ℤ)⟧ :=
  mappingCone.desc (tm ω (mappingCone (tm θ M))) (counitLeft θ p M) (counitRight θ q M)
    (δ_counitLeft θ ω p q hpq M)

omit [HasDerivedCategory.{w₂} C₂] in
theorem map_fst_snd {K₁ L₁ K₂ L₂ : CochainComplex C₂ ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (mappingCone.map φ₁ φ₂ a b comm).f n ≫ (mappingCone.fst φ₂).1.v n (n + 1) rfl =
        (mappingCone.fst φ₁).1.v n (n + 1) rfl ≫ a.f (n + 1) ∧
      (mappingCone.map φ₁ φ₂ a b comm).f n ≫ (mappingCone.snd φ₂).v n n (add_zero n) =
        (mappingCone.snd φ₁).v n n (add_zero n) ≫ b.f n := by
  constructor <;> apply mappingCone.ext_from _ (n + 1) n rfl <;> simp [mappingCone.map]

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem nat_aux (G : C₂ ⥤ C₁) {A B B' D D' : C₁} {V V' S S' : C₂} (i : A ⟶ B) (m : B ⟶ B')
    (x : V ⟶ V') (z : G.obj V = A) (i' : G.obj V' ⟶ B') (s' : B' ⟶ D') (s : B ⟶ D) (t : D ⟶ D')
    (g : V ⟶ S) (g' : V' ⟶ S') (y : S ⟶ S') (u : G.obj S ⟶ D) (u' : G.obj S' ⟶ D')
    (l1 : i ≫ m = eqToHom z.symm ≫ G.map x ≫ i') (l2 : i' ≫ s' = G.map g' ≫ u')
    (r1 : i ≫ s = eqToHom z.symm ≫ G.map g ≫ u) (h : x ≫ g' = g ≫ y)
    (h' : G.map y ≫ u' = u ≫ t) : i ≫ m ≫ s' = i ≫ s ≫ t := by
  subst z
  rw [← Category.assoc, l1, ← Category.assoc i, r1]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [l2, ← Category.assoc, ← G.map_comp, h, G.map_comp, Category.assoc, h']

/-- The comparison `ΨΦ ⟶ [1]` for the two cone functors, as a natural transformation. -/
noncomputable def counitNat
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M) :
    coneFunctor θ ⋙ coneFunctor ω ⟶ shiftFunctor (CochainComplex C₁ ℤ) (1 : ℤ) where
  app M := counitMap θ ω p q hpq M
  naturality {M N} f := by
    apply HomologicalComplex.hom_ext
    intro n
    apply mappingCone.ext_from _ (n + 1) n rfl
    · refine nat_aux G₁ _ _ ((cm θ f).f (n + 1)) rfl _ _ _ _
        ((mappingCone.snd (tm θ M)).v (n + 1) (n + 1) (add_zero _))
        ((mappingCone.snd (tm θ N)).v (n + 1) (n + 1) (add_zero _)) (F₂.map (f.f (n + 1)))
        (p.app (M.X (n + 1))) (p.app (N.X (n + 1)))
        ((inl_map _ _ _ _ (cone_comm ω (cm θ f)) (n + 1) n (by lia)).trans
          (Category.id_comp _).symm) ?_ ?_ (map_fst_snd _ _ _ _ (cone_comm θ f) (n + 1)).2
        (p.naturality (f.f (n + 1)))
      · refine (mappingCone.inl_v_desc_f _ _ _ _ (n + 1) n (by lia)).trans ?_
        exact congrArg (fun t => _ ≫ t) (Category.comp_id _)
      · refine (mappingCone.inl_v_desc_f _ _ _ _ (n + 1) n (by lia)).trans ?_
        exact (congrArg (fun t => _ ≫ t) (Category.comp_id _)).trans (Category.id_comp _).symm
    · exact nat_aux G₂ _ _ ((cm θ f).f n) rfl _ _ _ _
        ((mappingCone.fst (tm θ M)).1.v n (n + 1) rfl)
        ((mappingCone.fst (tm θ N)).1.v n (n + 1) rfl) (F₁.map (f.f (n + 1)))
        (q.app (M.X (n + 1))) (q.app (N.X (n + 1)))
        ((inr_map _ _ _ _ (cone_comm ω (cm θ f)) n).trans (Category.id_comp _).symm)
        (mappingCone.inr_f_desc_f _ _ _ _ n)
        ((mappingCone.inr_f_desc_f _ _ _ _ n).trans (Category.id_comp _).symm)
        (map_fst_snd _ _ _ _ (cone_comm θ f) n).1 (q.naturality (f.f (n + 1)))

/-- A complex map which is onto with acyclic kernel is a quasi-isomorphism. -/
theorem quasiIso_g_of_acyclic {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (h : S.X₁.Acyclic) :
    QuasiIso S.g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz : ∀ j, IsZero (S.X₁.homology j) := fun j =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h j)
  have h1 : Mono (HomologicalComplex.homologyMap S.g i) :=
    (hS.homology_exact₂ i).mono_g ((hz i).eq_of_src _ _)
  have h2 : Epi (HomologicalComplex.homologyMap S.g i) :=
    (hS.homology_exact₃ i (i + 1) rfl).epi_f ((hz (i + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The cone of an identity is acyclic. -/
theorem cone_id_acyclic {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ) :
    (mappingCone (𝟙 K)).Acyclic := by
  intro i
  have h₀ : Homotopy (𝟙 (mappingCone (𝟙 K))) 0 :=
    mappingCone.descHomotopy _ _ _ 0 (mappingCone.inl _) (by simp) (by simp)
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, h₀.homologyMap_eq, HomologicalComplex.homologyMap_zero]

/-- The degreewise statement: `L₂ ⊞ L₁ ⟶ (L₂ ⊞ A) ⊞ B ⟶ M` is short exact as soon as
`L₁ ⟶ A ⊞ B ⟶ M` is. -/
theorem ses_aux {C : Type*} [Category* C] [Abelian C] {K P M U V L₁ L₂ A B : C}
    (iU : U ⟶ P) (iV : V ⟶ P) (rU : P ⟶ U) (rV : P ⟶ V)
    (hU : iU ≫ rU = 𝟙 U) (hUV : iU ≫ rV = 0) (hVU : iV ≫ rU = 0) (hV : iV ≫ rV = 𝟙 V)
    (hP : rU ≫ iU + rV ≫ iV = 𝟙 P)
    (i₂ : L₂ ⟶ U) (iA : A ⟶ U) (r₂ : U ⟶ L₂) (rA : U ⟶ A)
    (h₂ : i₂ ≫ r₂ = 𝟙 L₂) (h₂A : i₂ ≫ rA = 0) (hA₂ : iA ≫ r₂ = 0) (hA : iA ≫ rA = 𝟙 A)
    (hU' : r₂ ≫ i₂ + rA ≫ iA = 𝟙 U)
    (iB : B ⟶ V) (rB : V ⟶ B) (hB : iB ≫ rB = 𝟙 B) (hB' : rB ≫ iB = 𝟙 V)
    (j₂ : L₂ ⟶ K) (j₁ : L₁ ⟶ K) (s₂ : K ⟶ L₂) (s₁ : K ⟶ L₁)
    (hK : s₂ ≫ j₂ + s₁ ≫ j₁ = 𝟙 K)
    (a : L₁ ⟶ A) (b : L₁ ⟶ B) (p : A ⟶ M) (q : B ⟶ M) (x : L₁ ⟶ L₂)
    (ι : K ⟶ P) (c : P ⟶ M) (hj₂ : j₂ ≫ ι = i₂ ≫ iU)
    (hj₁ : j₁ ≫ ι = -(a ≫ iA ≫ iU + b ≫ iB ≫ iV) + x ≫ i₂ ≫ iU)
    (hcU : iU ≫ c = rA ≫ p) (hcV : iV ≫ c = rB ≫ q)
    (w : biprod.lift a b ≫ biprod.desc p q = 0) (h : (ShortComplex.mk _ _ w).ShortExact)
    (w' : ι ≫ c = 0) : (ShortComplex.mk ι c w').ShortExact := by
  have hmono : Mono (biprod.lift a b) := h.mono_f
  have hepi : Epi (biprod.desc p q) := h.epi_g
  have hι : ι = s₂ ≫ i₂ ≫ iU +
      s₁ ≫ (-(a ≫ iA ≫ iU + b ≫ iB ≫ iV) + x ≫ i₂ ≫ iU) := by
    rw [← hj₁, ← hj₂, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hK,
      Category.id_comp]
  have e1 : ι ≫ rU ≫ rA = -(s₁ ≫ a) := by
    rw [hι]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_add,
      Preadditive.comp_neg, Category.assoc, reassoc_of% hU, reassoc_of% hVU, h₂A, hA,
      zero_comp, comp_zero, Category.comp_id, add_zero, zero_add]
  have e2 : ι ≫ rV ≫ rB = -(s₁ ≫ b) := by
    rw [hι]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_add,
      Preadditive.comp_neg, Category.assoc, reassoc_of% hUV, reassoc_of% hV, hB,
      zero_comp, comp_zero, Category.comp_id, add_zero, zero_add]
  have e3 : ι ≫ rU ≫ r₂ = s₂ + s₁ ≫ x := by
    rw [hι]
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_add,
      Preadditive.comp_neg, Category.assoc, reassoc_of% hU, reassoc_of% hVU, h₂, hA₂,
      zero_comp, comp_zero, Category.comp_id, add_zero, zero_add, neg_zero]
  have m : Mono ι := by
    refine Preadditive.mono_of_cancel_zero _ fun {T} f hf => ?_
    have f1 : f ≫ s₁ = 0 := by
      rw [← cancel_mono (biprod.lift a b), zero_comp]
      apply biprod.hom_ext
      · have := congrArg (fun t => t ≫ rU ≫ rA) hf
        simp only [Category.assoc, e1, Preadditive.comp_neg, zero_comp, neg_eq_zero] at this
        simpa using this
      · have := congrArg (fun t => t ≫ rV ≫ rB) hf
        simp only [Category.assoc, e2, Preadditive.comp_neg, zero_comp, neg_eq_zero] at this
        simpa using this
    have f2 : f ≫ s₂ = 0 := by
      have := congrArg (fun t => t ≫ rU ≫ r₂) hf
      simpa only [Category.assoc, e3, Preadditive.comp_add, zero_comp, reassoc_of% f1,
        add_zero] using this
    rw [← Category.comp_id f, ← hK, Preadditive.comp_add, reassoc_of% f1, reassoc_of% f2,
      zero_comp, zero_comp, add_zero]
  have e : Epi c := by
    refine Preadditive.epi_of_cancel_zero _ fun {T} f hf => ?_
    rw [← cancel_epi (biprod.desc p q), comp_zero]
    apply biprod.hom_ext'
    · have : iA ≫ iU ≫ c ≫ f = 0 := by rw [hf, comp_zero, comp_zero]
      rw [reassoc_of% hcU, reassoc_of% hA] at this
      simpa using this
    · have : iB ≫ iV ≫ c ≫ f = 0 := by rw [hf, comp_zero, comp_zero]
      rw [reassoc_of% hcV, reassoc_of% hB] at this
      simpa using this
  have main : ∀ {T : C} (k : T ⟶ P), k ≫ c = 0 → ∃ l : T ⟶ K, l ≫ ι = k := by
   intro T k hk
   have hk' : k = (k ≫ rU ≫ r₂) ≫ i₂ ≫ iU + (k ≫ rU ≫ rA) ≫ iA ≫ iU +
       (k ≫ rV ≫ rB) ≫ iB ≫ iV := by
     have h1 : rU ≫ iU = rU ≫ r₂ ≫ i₂ ≫ iU + rU ≫ rA ≫ iA ≫ iU := by
       rw [← Preadditive.comp_add, ← Category.assoc r₂, ← Category.assoc rA,
         ← Preadditive.add_comp, hU', Category.id_comp]
     have h2 : rV ≫ iV = rV ≫ rB ≫ iB ≫ iV := by
       rw [reassoc_of% hB']
     conv_lhs => rw [← Category.comp_id k, ← hP, h1, h2]
     simp only [Preadditive.comp_add, Category.assoc]
   have hl : biprod.lift (k ≫ rU ≫ rA) (k ≫ rV ≫ rB) ≫ biprod.desc p q = 0 := by
     have h1 : c = rU ≫ rA ≫ p + rV ≫ rB ≫ q := by
       rw [← hcU, ← hcV, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hP,
         Category.id_comp]
     rw [h1] at hk
     simpa only [biprod.lift_desc, Category.assoc, Preadditive.comp_add] using hk
   obtain ⟨t, ht⟩ : ∃ t : T ⟶ L₁,
       t ≫ biprod.lift a b = biprod.lift (k ≫ rU ≫ rA) (k ≫ rV ≫ rB) :=
     ⟨h.exact.lift _ hl, h.exact.lift_f _ hl⟩
   have ha : t ≫ a = k ≫ rU ≫ rA := by simpa using congrArg (fun s => s ≫ biprod.fst) ht
   have hb : t ≫ b = k ≫ rV ≫ rB := by simpa using congrArg (fun s => s ≫ biprod.snd) ht
   refine ⟨-(t ≫ j₁) + (k ≫ rU ≫ r₂ + t ≫ x) ≫ j₂, ?_⟩
   rw [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc t, hj₁,
     Category.assoc _ j₂, hj₂, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
     Preadditive.comp_add, ← Category.assoc t a, ← Category.assoc t b, ha, hb,
     Category.assoc t x]
   refine Eq.trans ?_ hk'.symm
   abel
  refine { exact := ?_, mono_f := m, epi_g := e }
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T k hk
  obtain ⟨l, hl⟩ := main k hk
  exact ⟨T, 𝟙 T, inferInstance, l, (Category.id_comp _).trans hl.symm⟩

theorem zero_comp_aux {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (G : D ⥤ C) [G.Additive] {X Y Z : D} {U T : C} (f : X ⟶ Y) (g : Y ⟶ Z) (u : G.obj Y ⟶ U)
    (c : U ⟶ T) (h : G.obj Z ⟶ T) (hu : u ≫ c = G.map g ≫ h) (e : f ≫ g = 0) :
    (G.map f ≫ u) ≫ c = 0 := by
  rw [Category.assoc, hu, ← Category.assoc, ← G.map_comp, e, G.map_zero, zero_comp]

theorem comp_comp_aux {C : Type*} [Category* C] [Preadditive C] {A B D E : C} (i : A ⟶ B)
    (k : B ⟶ D) (c : D ⟶ E) (v : A ⟶ D) (h : i ≫ k = v) (h' : v ≫ c = 0) :
    i ≫ k ≫ c = i ≫ 0 := by
  rw [← Category.assoc, h, h', comp_zero]

theorem δ_comp_aux {C : Type*} [Category* C] [Preadditive C] {A B P₀ P₁ T₀ T₁ : C}
    (α : A ⟶ P₀) (D : P₀ ⟶ P₁) (dL : A ⟶ B) (α' : B ⟶ P₁) (c₁ : P₁ ⟶ T₁) (c₀ : P₀ ⟶ T₀)
    (d' : T₀ ⟶ T₁) (h : c₀ ≫ d' = D ≫ c₁) (h0 : α ≫ c₀ = 0) (h1 : α' ≫ c₁ = 0) :
    (α ≫ D + dL ≫ α') ≫ c₁ = 0 := by
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, h1, ← h, ← Category.assoc α, h0,
    zero_comp, comp_zero, add_zero]

theorem map_zero_aux {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (G : D ⥤ C) [G.Additive] {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (e : f ≫ g = 0) :
    G.map f ≫ G.map g = 0 := by rw [← G.map_comp, e, G.map_zero]

theorem map_id_aux {C D : Type*} [Category* C] [Category* D] (G : D ⥤ C) {X Y : D}
    (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 X) : G.map f ≫ G.map g = 𝟙 (G.obj X) := by
  rw [← G.map_comp, e, G.map_id]

theorem map_add_aux {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (G : D ⥤ C) [G.Additive] {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ X) (f' : X ⟶ Z) (g' : Z ⟶ X)
    (e : f ≫ g + f' ≫ g' = 𝟙 X) :
    G.map f ≫ G.map g + G.map f' ≫ G.map g' = 𝟙 (G.obj X) := by
  rw [← G.map_comp, ← G.map_comp, ← G.map_add, e, G.map_id]

theorem map_add_zero_aux {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (G : D ⥤ C) [G.Additive] {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ X) (f' : X ⟶ Z)
    (g' : Z ⟶ X) (e : f ≫ g + f' ≫ g' = 𝟙 X) (hz : IsZero (G.obj Z)) :
    G.map f ≫ G.map g = 𝟙 (G.obj X) := by
  have h := map_add_aux G f g f' g' e
  rwa [hz.eq_of_tgt (G.map f') 0, zero_comp, add_zero] at h

theorem lift_desc_aux {C : Type*} [Category* C] [Abelian C] {L A B M : C} (a : L ⟶ A)
    (b : L ⟶ B) (p : A ⟶ M) (q : B ⟶ M) (h : a ≫ p = b ≫ q) :
    biprod.lift a (-b) ≫ biprod.desc p q = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp]
  exact add_neg_eq_zero.2 h

/-- `G₁ F₁ M [1]`. -/
noncomputable abbrev kerCx (F₁ : C₁ ⥤ C₂) [F₁.Additive] (G₁ : C₂ ⥤ C₁) [G₁.Additive]
    (M : CochainComplex C₁ ℤ) : CochainComplex C₁ ℤ :=
  ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))⟦(1 : ℤ)⟧

/-- The inclusion of `G₁ F₁ M [2]` in `ΨΦ M`, as a cochain on `G₁ F₁ M [1]`. -/
noncomputable def kerCochain (M : CochainComplex C₁ ℤ) :
    HomComplex.Cochain (((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))⟦(1 : ℤ)⟧)
      (mappingCone (tm ω (mappingCone (tm θ M)))) (-1) :=
  HomComplex.Cochain.mk fun i j hij =>
    G₁.map ((mappingCone.inl (tm θ M)).v (i + 1) i (by lia)) ≫
      (mappingCone.inl (tm ω (mappingCone (tm θ M)))).v i j hij

/-- The map from the cone of an identity onto the kernel of `ΨΦ M ⟶ M[1]`. -/
noncomputable def kerMap (M : CochainComplex C₁ ℤ) :
    mappingCone (𝟙 (((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))⟦(1 : ℤ)⟧)) ⟶
      mappingCone (tm ω (mappingCone (tm θ M))) :=
  mappingCone.desc _ (kerCochain θ ω M)
    (HomComplex.Cocycle.homOf (HomComplex.Cocycle.mk
      (HomComplex.δ (-1) 0 (kerCochain θ ω M)) 1 (zero_add 1) (HomComplex.δ_δ _ _ _ _)))
    (by rw [Category.id_comp, HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe]; rfl)

theorem ker_aux {C : Type*} [Category* C] [Preadditive C] {L K₀ K₁ P₀ P₁ A V B L₂ : C}
    (g : L ⟶ K₀) (u : K₀ ⟶ P₀) (D : P₀ ⟶ P₁) (dL : L ⟶ L₂) (g' : L₂ ⟶ K₁) (u' : K₁ ⟶ P₁)
    (W : K₀ ⟶ V) (r : V ⟶ P₁) (dK : K₀ ⟶ K₁) (t : L ⟶ A) (iA : A ⟶ K₁) (d₁ : L ⟶ L₂)
    (w : L ⟶ B) (g₂ : B ⟶ V) (h1 : u ≫ D = W ≫ r - dK ≫ u')
    (h2 : g ≫ dK = t ≫ iA - d₁ ≫ g') (h3 : g ≫ W = w ≫ g₂) :
    (g ≫ u) ≫ D + dL ≫ g' ≫ u' =
      -(t ≫ iA ≫ u' + (-w) ≫ g₂ ≫ r) + (d₁ + dL) ≫ g' ≫ u' := by
  rw [Category.assoc, h1, Preadditive.comp_sub, ← Category.assoc g W, h3, ← Category.assoc g dK,
    h2, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.neg_comp]
  simp only [Category.assoc]
  abel

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem δ_kerCochain_v (M : CochainComplex C₁ ℤ) (n : ℤ) :
    (HomComplex.δ (-1) 0 (kerCochain θ ω M)).v n n (add_zero n) =
      (kerCochain θ ω M).v n (n - 1) (by lia) ≫
          (mappingCone (tm ω (mappingCone (tm θ M)))).d (n - 1) n +
        (kerCx F₁ G₁ M).d n (n + 1) ≫ (kerCochain θ ω M).v (n + 1) n (by lia) := by
  rw [HomComplex.δ_v (-1) 0 (neg_add_cancel 1) _ n n (add_zero n) (n - 1) (n + 1) rfl rfl,
    Int.negOnePow_zero, one_smul]

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem δ_kerCochain (M : CochainComplex C₁ ℤ) (n : ℤ) :
    ∃ x : G₁.obj (F₁.obj (M.X (n + 1))) ⟶ G₁.obj (F₁.obj (M.X (n + 1 + 1))),
      (HomComplex.δ (-1) 0 (kerCochain θ ω M)).v n n (add_zero n) =
        -(G₁.map (θ.app (M.X (n + 1))) ≫ G₁.map ((mappingCone.inr (tm θ M)).f (n + 1)) ≫
              (mappingCone.inl (tm ω (mappingCone (tm θ M)))).v (n + 1) n (by lia) +
            (-(ω.app (F₁.obj (M.X (n + 1))))) ≫
              G₂.map ((mappingCone.inl (tm θ M)).v (n + 1) n (by lia)) ≫
                (mappingCone.inr (tm ω (mappingCone (tm θ M)))).f n) +
          x ≫ G₁.map ((mappingCone.inl (tm θ M)).v (n + 1 + 1) (n + 1) (by lia)) ≫
            (mappingCone.inl (tm ω (mappingCone (tm θ M)))).v (n + 1) n (by lia) := by
  let y : G₁.obj (F₁.obj (M.X (n + 1))) ⟶ G₁.obj (F₁.obj (M.X (n + 1 + 1))) :=
    (kerCx F₁ G₁ M).d n (n + 1)
  refine ⟨G₁.map (F₁.map (M.d (n + 1) (n + 1 + 1))) + y, (δ_kerCochain_v θ ω M n).trans ?_⟩
  have h := ker_aux
    (G₁.map ((mappingCone.inl (tm θ M)).v (n + 1) n (by lia)))
    ((mappingCone.inl (tm ω (mappingCone (tm θ M)))).v n (n - 1) (by lia))
    ((mappingCone (tm ω (mappingCone (tm θ M)))).d (n - 1) n) y
    (G₁.map ((mappingCone.inl (tm θ M)).v (n + 1 + 1) (n + 1) (by lia)))
    ((mappingCone.inl (tm ω (mappingCone (tm θ M)))).v (n + 1) n (by lia))
    ((tm ω (mappingCone (tm θ M))).f n) ((mappingCone.inr (tm ω (mappingCone (tm θ M)))).f n)
    (G₁.map ((mappingCone (tm θ M)).d n (n + 1)))
    (G₁.map (θ.app (M.X (n + 1)))) (G₁.map ((mappingCone.inr (tm θ M)).f (n + 1)))
    (G₁.map (F₁.map (M.d (n + 1) (n + 1 + 1)))) (ω.app (F₁.obj (M.X (n + 1))))
    (G₂.map ((mappingCone.inl (tm θ M)).v (n + 1) n (by lia)))
    (mappingCone.inl_v_d (tm ω (mappingCone (tm θ M))) n (n - 1) (n + 1) (by lia) (by lia))
    (map_inl_d (tm θ M) G₁ (n + 1) n (n + 1 + 1) (by lia) (by lia))
    (ω.naturality ((mappingCone.inl (tm θ M)).v (n + 1) n (by lia)))
  exact h

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem inl_counitMap
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (M : CochainComplex C₁ ℤ) (n : ℤ) :
    (mappingCone.inl (tm ω (mappingCone (tm θ M)))).v (n + 1) n (by lia) ≫
        (counitMap θ ω p q hpq M).f n =
      G₁.map ((mappingCone.snd (tm θ M)).v (n + 1) (n + 1) (add_zero _)) ≫
        p.app (M.X (n + 1)) := by
  refine (mappingCone.inl_v_desc_f _ _ _ _ (n + 1) n (by lia)).trans ?_
  exact congrArg (fun t => _ ≫ t) (Category.comp_id _)

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem kerCochain_counitMap
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (M : CochainComplex C₁ ℤ) (i j : ℤ) (hij : i + (-1) = j) :
    (kerCochain θ ω M).v i j hij ≫ (counitMap θ ω p q hpq M).f j = 0 := by
  obtain rfl : i = j + 1 := by lia
  exact zero_comp_aux G₁ ((mappingCone.inl (tm θ M)).v (j + 1 + 1) (j + 1) (by lia))
    ((mappingCone.snd (tm θ M)).v (j + 1) (j + 1) (add_zero _))
    ((mappingCone.inl (tm ω (mappingCone (tm θ M)))).v (j + 1) j (by lia))
    ((counitMap θ ω p q hpq M).f j) (p.app (M.X (j + 1)))
    (inl_counitMap θ ω p q hpq M j) (mappingCone.inl_v_snd_v _ _ _ _)

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem kerMap_counitMap_f
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (M : CochainComplex C₁ ℤ) (n : ℤ) :
    (kerMap θ ω M).f n ≫ (counitMap θ ω p q hpq M).f n = 0 := by
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · exact comp_comp_aux _ ((kerMap θ ω M).f n) ((counitMap θ ω p q hpq M).f n)
      ((kerCochain θ ω M).v (n + 1) n (by lia))
      (mappingCone.inl_v_desc_f _ _ _ _ (n + 1) n (by lia))
      (kerCochain_counitMap θ ω p q hpq M (n + 1) n (by lia))
  · refine comp_comp_aux _ ((kerMap θ ω M).f n) ((counitMap θ ω p q hpq M).f n) _
      ((mappingCone.inr_f_desc_f _ _ _ _ n).trans (δ_kerCochain_v θ ω M n)) ?_
    exact δ_comp_aux ((kerCochain θ ω M).v n (n - 1) (by lia))
      ((mappingCone (tm ω (mappingCone (tm θ M)))).d (n - 1) n) ((kerCx F₁ G₁ M).d n (n + 1))
      ((kerCochain θ ω M).v (n + 1) n (by lia))
      ((counitMap θ ω p q hpq M).f n) ((counitMap θ ω p q hpq M).f (n - 1))
      ((M⟦(1 : ℤ)⟧).d (n - 1) n) ((counitMap θ ω p q hpq M).comm (n - 1) n)
      (kerCochain_counitMap θ ω p q hpq M n (n - 1) (by lia))
      (kerCochain_counitMap θ ω p q hpq M (n + 1) n (by lia))

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem kerMap_counitMap
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (M : CochainComplex C₁ ℤ) : kerMap θ ω M ≫ counitMap θ ω p q hpq M = 0 :=
  HomologicalComplex.hom_ext _ _ (kerMap_counitMap_f θ ω p q hpq M)

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem counit_w
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M) (M : C₁) :
    biprod.lift (G₁.map (θ.app M)) (-(ω.app (F₁.obj M))) ≫
      biprod.desc (p.app M : G₁.obj (F₂.obj M) ⟶ M) (q.app M : G₂.obj (F₁.obj M) ⟶ M) = 0 :=
  lift_desc_aux _ _ _ _ (hpq M)

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem kerMap_shortExact (h₀ : ∀ M : C₁, IsZero (G₂.obj (F₂.obj M)))
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (hex : ∀ M : C₁, (ShortComplex.mk _ _ (counit_w θ ω p q hpq M)).ShortExact)
    (M : CochainComplex C₁ ℤ) :
    (ShortComplex.mk _ _ (kerMap_counitMap θ ω p q hpq M)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  obtain ⟨x, hx⟩ := δ_kerCochain θ ω M n
  have hz := h₀ (M.X n)
  have := ses_aux
    ((mappingCone.inl (tm ω (mappingCone (tm θ M)))).v (n + 1) n (by lia))
    ((mappingCone.inr (tm ω (mappingCone (tm θ M)))).f n)
    ((mappingCone.fst (tm ω (mappingCone (tm θ M)))).1.v n (n + 1) rfl)
    ((mappingCone.snd (tm ω (mappingCone (tm θ M)))).v n n (add_zero n))
    (mappingCone.inl_v_fst_v _ _ _ _) (mappingCone.inl_v_snd_v _ _ _ _)
    (mappingCone.inr_f_fst_v _ _ _ _) (mappingCone.inr_f_snd_v _ _)
    (mappingCone.id_X _ _ _ _)
    (G₁.map ((mappingCone.inl (tm θ M)).v (n + 1 + 1) (n + 1) (by lia)))
    (G₁.map ((mappingCone.inr (tm θ M)).f (n + 1)))
    (G₁.map ((mappingCone.fst (tm θ M)).1.v (n + 1) (n + 1 + 1) rfl))
    (G₁.map ((mappingCone.snd (tm θ M)).v (n + 1) (n + 1) (add_zero _)))
    (map_id_aux G₁ _ _ (mappingCone.inl_v_fst_v _ _ _ _))
    (map_zero_aux G₁ _ _ (mappingCone.inl_v_snd_v _ _ _ _))
    (map_zero_aux G₁ _ _ (mappingCone.inr_f_fst_v _ _ _ _))
    (map_id_aux G₁ _ _ (mappingCone.inr_f_snd_v _ _))
    (map_add_aux G₁ _ _ _ _ (mappingCone.id_X _ _ _ _))
    (G₂.map ((mappingCone.inl (tm θ M)).v (n + 1) n (by lia)))
    (G₂.map ((mappingCone.fst (tm θ M)).1.v n (n + 1) rfl))
    (map_id_aux G₂ _ _ (mappingCone.inl_v_fst_v _ _ _ _))
    (map_add_zero_aux G₂ _ _ ((mappingCone.snd (tm θ M)).v n n (add_zero n))
      ((mappingCone.inr (tm θ M)).f n) (mappingCone.id_X _ _ _ _) hz)
    ((mappingCone.inl (𝟙 (kerCx F₁ G₁ M))).v (n + 1) n (by lia))
    ((mappingCone.inr (𝟙 (kerCx F₁ G₁ M))).f n)
    ((mappingCone.fst (𝟙 (kerCx F₁ G₁ M))).1.v n (n + 1) rfl)
    ((mappingCone.snd (𝟙 (kerCx F₁ G₁ M))).v n n (add_zero n))
    (mappingCone.id_X _ _ _ _)
    (G₁.map (θ.app (M.X (n + 1)))) (-(ω.app (F₁.obj (M.X (n + 1)))))
    (p.app (M.X (n + 1))) (q.app (M.X (n + 1))) x
    ((kerMap θ ω M).f n) ((counitMap θ ω p q hpq M).f n)
    (mappingCone.inl_v_desc_f _ _ _ _ (n + 1) n (by lia))
    ((mappingCone.inr_f_desc_f _ _ _ _ n).trans hx)
    (inl_counitMap θ ω p q hpq M n)
    (mappingCone.inr_f_desc_f _ _ _ _ n)
    (counit_w θ ω p q hpq (M.X (n + 1))) (hex (M.X (n + 1)))
    (kerMap_counitMap_f θ ω p q hpq M n)
  exact this

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
/-- The comparison `ΨΦ M ⟶ M[1]` is a quasi-isomorphism. -/
theorem counitNat_quasiIso (h₀ : ∀ M : C₁, IsZero (G₂.obj (F₂.obj M)))
    (hpq : ∀ M : C₁, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (hex : ∀ M : C₁, (ShortComplex.mk _ _ (counit_w θ ω p q hpq M)).ShortExact)
    (M : CochainComplex C₁ ℤ) : QuasiIso ((counitNat θ ω p q hpq).app M) :=
  quasiIso_g_of_acyclic (kerMap_shortExact θ ω p q h₀ hpq hex M) (cone_id_acyclic _)

section Unit

variable (i : 𝟭 C₂ ⟶ G₂ ⋙ F₁) (j : 𝟭 C₂ ⟶ G₁ ⋙ F₂)

omit [HasDerivedCategory.{w₂} C₂] in
theorem unit_aux₁ {A A₁ A₁' I₀ I₁ B₀ B₁ : C₂} (e₀ : A ⟶ A) (i₀ : A ⟶ I₀) (r₀ : I₀ ⟶ B₀)
    (dB : B₀ ⟶ B₁) (d' : A ⟶ A₁) (e : A₁ ⟶ A₁') (i₁ : A₁' ⟶ I₁) (r₁ : I₁ ⟶ B₁)
    (dn : A ⟶ A₁') (dI : I₀ ⟶ I₁) (he : e₀ = 𝟙 _) (hd : d' ≫ e = -dn)
    (hi : dn ≫ i₁ = i₀ ≫ dI) (hr : r₀ ≫ dB = dI ≫ r₁) :
    (e₀ ≫ i₀ ≫ r₀) ≫ dB + d' ≫ e ≫ i₁ ≫ r₁ = 0 := by
  subst he
  rw [Category.id_comp, Category.assoc, hr, ← Category.assoc d', hd, Preadditive.neg_comp,
    ← Category.assoc dn, hi, Category.assoc, add_neg_cancel]

omit [HasDerivedCategory.{w₂} C₂] in
theorem unit_aux₂ {A A₁ J₀ J₁ B B' I₀ E W : C₂} (j₀ : A ⟶ J₀) (l₀ : J₀ ⟶ B) (dB : B ⟶ B')
    (d' : A ⟶ A₁) (j₁ : A₁ ⟶ J₁) (l₁ : J₁ ⟶ B') (e₀ : A ⟶ A) (i₀ : A ⟶ I₀) (r : I₀ ⟶ E)
    (t : E ⟶ B') (dn : A ⟶ A₁) (w : J₀ ⟶ W) (r' : W ⟶ B') (dJ : J₀ ⟶ J₁) (t₀ : I₀ ⟶ W)
    (he : e₀ = 𝟙 _) (hd : d' = -dn) (hl : l₀ ≫ dB = w ≫ r' - dJ ≫ l₁)
    (hj : dn ≫ j₁ = j₀ ≫ dJ) (ht : r ≫ t = t₀ ≫ r') (hij : j₀ ≫ w = i₀ ≫ t₀) :
    (j₀ ≫ l₀) ≫ dB + (-1 : ℤˣ) • (d' ≫ j₁ ≫ l₁) = (e₀ ≫ i₀ ≫ r) ≫ t := by
  subst he hd
  rw [Category.id_comp, Category.assoc, hl, Category.assoc, ht, ← Category.assoc i₀, ← hij,
    Units.neg_smul, one_smul, Preadditive.neg_comp, neg_neg, ← Category.assoc dn, hj,
    Preadditive.comp_sub, Category.assoc, Category.assoc, sub_add_cancel]

/-- The part of `N[1] ⟶ ΦΨ N` on `F₁ (Ψ N)[1]`: apply `i` and include `F₁ G₂ N[1]`. -/
noncomputable def unitLeft (N : CochainComplex C₂ ℤ) :
    HomComplex.Cocycle (N⟦(1 : ℤ)⟧)
      ((F₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone (tm ω N))) 1 :=
  HomComplex.Cocycle.mk
    (HomComplex.Cochain.mk fun m n hmn =>
      (N.XIsoOfEq (show m + 1 = n from hmn)).hom ≫ i.app (N.X n) ≫
        F₁.map ((mappingCone.inr (tm ω N)).f n)) 2 rfl (by
    ext n _ rfl
    rw [HomComplex.δ_v 1 2 rfl _ n (n + 2) rfl (n + 1) (n + 1) (by lia) rfl,
      show Int.negOnePow 2 = 1 from rfl, one_smul]
    have hd : (N⟦(1 : ℤ)⟧).d n (n + 1) ≫ (N.XIsoOfEq (show n + 1 + 1 = n + 2 by lia)).hom =
        -(N.d (n + 1) (n + 2)) := by
      have h3 : (N⟦(1 : ℤ)⟧).d n (n + 1) = (-(N.d (n + 1) (n + 1 + 1)) :) := by
        refine (CochainComplex.shiftFunctor_obj_d' N 1 n (n + 1)).trans ?_
        rw [Int.negOnePow_one, Units.neg_smul, one_smul]
      rw [h3]
      refine (Preadditive.neg_comp _ _).trans ?_
      exact congrArg (fun t => -t) (HomologicalComplex.d_comp_XIsoOfEq_hom N _ _)
    have hr : F₁.map ((mappingCone.inr (tm ω N)).f (n + 1)) ≫
        F₁.map ((mappingCone (tm ω N)).d (n + 1) (n + 2)) =
        F₁.map (G₂.map (N.d (n + 1) (n + 2))) ≫
          F₁.map ((mappingCone.inr (tm ω N)).f (n + 2)) := by
      rw [← F₁.map_comp, mappingCone.inr_f_d, F₁.map_comp]
      rfl
    exact unit_aux₁ _ _ _ _ _ _ _ _ _ _ rfl hd (i.naturality (N.d (n + 1) (n + 2))) hr)

/-- The part of `N[1] ⟶ ΦΨ N` on `F₂ (Ψ N)`: apply `j` and include `F₂ G₁ N[1]`. -/
noncomputable def unitRight (N : CochainComplex C₂ ℤ) :
    HomComplex.Cochain (N⟦(1 : ℤ)⟧)
      ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone (tm ω N))) 0 :=
  HomComplex.Cochain.mk fun m n hmn =>
    j.app (N.X (m + 1)) ≫ F₂.map ((mappingCone.inl (tm ω N)).v (m + 1) n (by lia))

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem δ_unitRight (hij : ∀ N : C₂, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N))
    (N : CochainComplex C₂ ℤ) :
    HomComplex.δ 0 1 (unitRight ω j N) =
      (unitLeft ω i N).1.comp
        (HomComplex.Cochain.ofHom (tm θ (mappingCone (tm ω N)))) (add_zero 1) := by
  ext n _ rfl
  rw [HomComplex.δ_v 0 1 (zero_add 1) _ n (n + 1) rfl n (n + 1) (by lia) rfl,
    HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v, Int.negOnePow_one]
  have hd : (N⟦(1 : ℤ)⟧).d n (n + 1) = (-(N.d (n + 1) (n + 1 + 1)) :) := by
    refine (CochainComplex.shiftFunctor_obj_d' N 1 n (n + 1)).trans ?_
    rw [Int.negOnePow_one, Units.neg_smul, one_smul]
  exact unit_aux₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hd
    (map_inl_d (tm ω N) F₂ (n + 1) n (n + 1 + 1) (by lia) (by lia))
    (j.naturality (N.d (n + 1) (n + 1 + 1)))
    (θ.naturality ((mappingCone.inr (tm ω N)).f (n + 1))) (hij (N.X (n + 1)))

/-- The comparison `N[1] ⟶ ΦΨ N` for the two cone functors. -/
noncomputable def unitMap
    (hij : ∀ N : C₂, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N))
    (N : CochainComplex C₂ ℤ) : N⟦(1 : ℤ)⟧ ⟶ (coneFunctor θ).obj ((coneFunctor ω).obj N) :=
  mappingCone.lift (tm θ (mappingCone (tm ω N))) (unitLeft ω i N) (-unitRight ω j N)
    (by rw [HomComplex.δ_neg, neg_add_eq_zero]; exact δ_unitRight θ ω i j hij N)

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem unitMap_fst (hij : ∀ N : C₂, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N))
    (N : CochainComplex C₂ ℤ) (n : ℤ) :
    (unitMap θ ω i j hij N).f n ≫
        (mappingCone.fst (tm θ (mappingCone (tm ω N)))).1.v n (n + 1) rfl =
      (i.app (N.X (n + 1)) ≫ F₁.map ((mappingCone.inr (tm ω N)).f (n + 1)) :) :=
  (mappingCone.lift_f_fst_v _ _ _ _ n (n + 1) rfl).trans (Category.id_comp _)

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem unitMap_snd (hij : ∀ N : C₂, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N))
    (N : CochainComplex C₂ ℤ) (n : ℤ) :
    (unitMap θ ω i j hij N).f n ≫
        (mappingCone.snd (tm θ (mappingCone (tm ω N)))).v n n (add_zero n) =
      (-(j.app (N.X (n + 1)) ≫
        F₂.map ((mappingCone.inl (tm ω N)).v (n + 1) n (by lia))) :) :=
  mappingCone.lift_f_snd_v _ _ _ _ n n (add_zero n)

omit [HasDerivedCategory.{w₂} C₂] in
theorem unit_nat_aux₁ {A A' X X' B B' I₀ I₁ : C₂} (u : A ⟶ A') (L' : A' ⟶ X') (π' : X' ⟶ B')
    (L : A ⟶ X) (m : X ⟶ X') (π : X ⟶ B) (mB : B ⟶ B') (i₀ : A ⟶ I₀) (r : I₀ ⟶ B)
    (i₁ : A' ⟶ I₁) (r' : I₁ ⟶ B') (dI : I₀ ⟶ I₁) (h₁ : L' ≫ π' = i₁ ≫ r')
    (h₂ : L ≫ π = i₀ ≫ r) (h₃ : m ≫ π' = π ≫ mB) (h₄ : u ≫ i₁ = i₀ ≫ dI)
    (h₅ : r ≫ mB = dI ≫ r') : (u ≫ L') ≫ π' = (L ≫ m) ≫ π' := by
  rw [Category.assoc, h₁, Category.assoc, h₃, ← Category.assoc L, h₂, ← Category.assoc u, h₄,
    Category.assoc, Category.assoc, h₅]

omit [HasDerivedCategory.{w₂} C₂] in
theorem unit_nat_aux₂ {A A' X X' B B' I₀ I₁ : C₂} (u : A ⟶ A') (L' : A' ⟶ X') (π' : X' ⟶ B')
    (L : A ⟶ X) (m : X ⟶ X') (π : X ⟶ B) (mB : B ⟶ B') (i₀ : A ⟶ I₀) (r : I₀ ⟶ B)
    (i₁ : A' ⟶ I₁) (r' : I₁ ⟶ B') (dI : I₀ ⟶ I₁) (h₁ : L' ≫ π' = -(i₁ ≫ r'))
    (h₂ : L ≫ π = -(i₀ ≫ r)) (h₃ : m ≫ π' = π ≫ mB) (h₄ : u ≫ i₁ = i₀ ≫ dI)
    (h₅ : r ≫ mB = dI ≫ r') : (u ≫ L') ≫ π' = (L ≫ m) ≫ π' := by
  rw [Category.assoc, h₁, Category.assoc, h₃, ← Category.assoc L, h₂, Preadditive.comp_neg,
    Preadditive.neg_comp, ← Category.assoc u, h₄, Category.assoc, Category.assoc, h₅]

/-- The comparison `[1] ⟶ ΦΨ` for the two cone functors, as a natural transformation. -/
noncomputable def unitNat
    (hij : ∀ N : C₂, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N)) :
    CategoryTheory.shiftFunctor (CochainComplex C₂ ℤ) (1 : ℤ) ⟶
      coneFunctor ω ⋙ coneFunctor θ where
  app N := unitMap θ ω i j hij N
  naturality {N N'} f := by
    apply HomologicalComplex.hom_ext
    intro n
    apply mappingCone.ext_to _ n (n + 1) rfl
    · exact unit_nat_aux₁ _ _ _ _ _ _ _ _ _ _ _ _ (unitMap_fst θ ω i j hij N' n)
        (unitMap_fst θ ω i j hij N n) (map_fst_snd _ _ _ _ (cone_comm θ (cm ω f)) n).1
        (i.naturality (f.f (n + 1)))
        ((F₁.map_comp _ _).symm.trans ((congrArg F₁.map
          (inr_map _ _ _ _ (cone_comm ω f) (n + 1))).trans (F₁.map_comp _ _)))
    · exact unit_nat_aux₂ _ _ _ _ _ _ _ _ _ _ _ _ (unitMap_snd θ ω i j hij N' n)
        (unitMap_snd θ ω i j hij N n) (map_fst_snd _ _ _ _ (cone_comm θ (cm ω f)) n).2
        (j.naturality (f.f (n + 1)))
        ((F₂.map_comp _ _).symm.trans ((congrArg F₂.map
          (inl_map _ _ _ _ (cone_comm ω f) (n + 1) n (by lia))).trans (F₂.map_comp _ _)))

theorem quasiIso_of_shortExact {S : ShortComplex (CochainComplex C₂ ℤ)} (hS : S.ShortExact)
    (h : IsZero (Q.obj S.X₃)) : QuasiIso S.f := by
  rw [← isIso_Q_map_iff_quasiIso]
  exact ((triangleOfSES hS).isZero₃_iff_isIso₁ (triangleOfSES_distinguished hS)).1 h

theorem isZero_cone_id (P : CochainComplex C₂ ℤ) : IsZero (Q.obj (mappingCone (𝟙 P))) :=
  Triangle.isZero₃_of_isIso₁ _ (mappingCone_triangle_distinguished (𝟙 P))
    (inferInstanceAs (IsIso (Q.map (𝟙 P))))

omit [HasDerivedCategory.{w₂} C₂] in
theorem coker_aux {T T' V V' U P P' Y I : C₂} (sT : T ⟶ V) (b : V ⟶ P) (dP : P ⟶ P')
    (dT : T ⟶ T') (sT' : T' ⟶ V') (b' : V' ⟶ P') (fT : T ⟶ U) (t' : U ⟶ V') (dV : V ⟶ V')
    (f : V ⟶ Y) (o : Y ⟶ P') (u : U ⟶ I) (t : I ⟶ P') (h₁ : dT ≫ sT' = fT ≫ t' + sT ≫ dV)
    (h₂ : dV ≫ b' = f ≫ o + b ≫ dP) (h₃ : t' ≫ b' = u ≫ t) :
    -((sT ≫ b) ≫ dP + (-1 : ℤˣ) • (dT ≫ sT' ≫ b')) = fT ≫ u ≫ t + sT ≫ f ≫ o := by
  rw [Units.neg_smul, one_smul, ← Category.assoc dT, h₁, Preadditive.add_comp, Category.assoc fT,
    h₃, Category.assoc sT dV, h₂, Preadditive.comp_add, Category.assoc sT b]
  abel

/-- The projection of `ΦΨ N` to `F₂ G₂ N`, as a cochain. -/
noncomputable def unitProj (N : CochainComplex C₂ ℤ) :
    HomComplex.Cochain (mappingCone (tm θ (mappingCone (tm ω N))))
      ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((G₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj N)) 0 :=
  HomComplex.Cochain.mk fun m n hmn =>
    (mappingCone.snd (tm θ (mappingCone (tm ω N)))).v m n hmn ≫
      F₂.map ((mappingCone.snd (tm ω N)).v n n (add_zero n))

/-- The cokernel map of `N[1] ⟶ ΦΨ N`, onto the cone of the identity of `F₂ G₂ N`. -/
noncomputable def unitCoker (N : CochainComplex C₂ ℤ) :
    mappingCone (tm θ (mappingCone (tm ω N))) ⟶
      mappingCone (𝟙 ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((G₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj N))) :=
  mappingCone.lift _
    (HomComplex.Cocycle.mk (-(HomComplex.δ 0 1 (unitProj θ ω N))) 2 rfl
      (by rw [HomComplex.δ_neg, HomComplex.δ_δ, neg_zero]))
    (unitProj θ ω N)
    ((congrArg (fun t => _ + t) (HomComplex.Cochain.comp_id _)).trans (add_neg_cancel _))

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem unitCoker_fst (N : CochainComplex C₂ ℤ) (n : ℤ) :
    (unitCoker θ ω N).f n ≫ (mappingCone.fst (𝟙 _)).1.v n (n + 1) rfl =
      ((mappingCone.fst (tm θ (mappingCone (tm ω N)))).1.v n (n + 1) rfl ≫
          F₁.map ((mappingCone.snd (tm ω N)).v (n + 1) (n + 1) (add_zero _)) ≫
            θ.app (G₂.obj (N.X (n + 1))) +
        (mappingCone.snd (tm θ (mappingCone (tm ω N)))).v n n (add_zero n) ≫
          F₂.map ((mappingCone.fst (tm ω N)).1.v n (n + 1) rfl) ≫
            F₂.map (ω.app (N.X (n + 1))) :) := by
  refine (mappingCone.lift_f_fst_v _ _ _ _ n (n + 1) rfl).trans ?_
  change (-(HomComplex.δ 0 1 (unitProj θ ω N))).v n (n + 1) rfl = _
  rw [HomComplex.Cochain.neg_v,
    HomComplex.δ_v 0 1 (zero_add 1) _ n (n + 1) rfl n (n + 1) (by lia) rfl, Int.negOnePow_one]
  have h₂ : F₂.map ((mappingCone (tm ω N)).d n (n + 1)) ≫
      F₂.map ((mappingCone.snd (tm ω N)).v (n + 1) (n + 1) (add_zero _)) =
      F₂.map ((mappingCone.fst (tm ω N)).1.v n (n + 1) rfl) ≫ F₂.map (ω.app (N.X (n + 1))) +
        F₂.map ((mappingCone.snd (tm ω N)).v n n (add_zero n)) ≫
          F₂.map (G₂.map (N.d n (n + 1))) := by
    rw [← F₂.map_comp, mappingCone.d_snd_v (tm ω N) n (n + 1) rfl, F₂.map_add, F₂.map_comp,
      F₂.map_comp]
    rfl
  exact coker_aux _ _ _ _ _ _ _ _ _ _ _ _ _
    (mappingCone.d_snd_v (tm θ (mappingCone (tm ω N))) n (n + 1) rfl) h₂
    (θ.naturality ((mappingCone.snd (tm ω N)).v (n + 1) (n + 1) (add_zero _))).symm

omit [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂] in
theorem unitCoker_snd (N : CochainComplex C₂ ℤ) (n : ℤ) :
    (unitCoker θ ω N).f n ≫ (mappingCone.snd (𝟙 _)).v n n (add_zero n) =
      ((mappingCone.snd (tm θ (mappingCone (tm ω N)))).v n n (add_zero n) ≫
        F₂.map ((mappingCone.snd (tm ω N)).v n n (add_zero n)) :) :=
  mappingCone.lift_f_snd_v _ _ _ _ n n (add_zero n)

omit [HasDerivedCategory.{w₂} C₂] in
theorem unit_w {A I J R : C₂} (i : A ⟶ I) (j : A ⟶ J) (a : I ⟶ R) (b : J ⟶ R)
    (h : j ≫ b = i ≫ a) : biprod.lift i (-j) ≫ biprod.desc a b = 0 := by
  rw [biprod.lift_desc, Preadditive.neg_comp, h, add_neg_cancel]

omit [HasDerivedCategory.{w₂} C₂] in
theorem coker_w {A T K I J R U V P : C₂} (f : A ⟶ T) (g : T ⟶ K) (i : A ⟶ I) (j : A ⟶ J)
    (a : I ⟶ R) (b : J ⟶ R) (fT : T ⟶ U) (sT : T ⟶ V) (uR : I ⟶ U) (uS : U ⟶ I)
    (vL : J ⟶ V) (vF : V ⟶ J) (vS : V ⟶ P) (kf : K ⟶ R) (ks : K ⟶ P)
    (hK : ∀ k : A ⟶ K, k ≫ kf = 0 → k ≫ ks = 0 → k = 0) (h : j ≫ b = i ≫ a)
    (u₁ : uR ≫ uS = 𝟙 _) (v₁ : vL ≫ vF = 𝟙 _) (v₂ : vL ≫ vS = 0)
    (f₁ : f ≫ fT = i ≫ uR) (f₂ : f ≫ sT = -(j ≫ vL))
    (g₁ : g ≫ kf = fT ≫ uS ≫ a + sT ≫ vF ≫ b) (g₂ : g ≫ ks = sT ≫ vS) : f ≫ g = 0 := by
  apply hK
  · rw [Category.assoc, g₁, Preadditive.comp_add, ← Category.assoc f fT, f₁, ← Category.assoc f sT,
      f₂]
    simp [reassoc_of% u₁, reassoc_of% v₁, h]
  · rw [Category.assoc, g₂, ← Category.assoc f sT, f₂]
    simp [v₂]

omit [HasDerivedCategory.{w₂} C₂] in
theorem coker_shortExact {A T K I J R U V P : C₂} (f : A ⟶ T) (g : T ⟶ K) (i : A ⟶ I)
    (j : A ⟶ J) (a : I ⟶ R) (b : J ⟶ R) (fT : T ⟶ U) (sT : T ⟶ V) (lT : U ⟶ T) (rT : V ⟶ T)
    (uR : I ⟶ U) (uS : U ⟶ I) (vL : J ⟶ V) (vF : V ⟶ J) (vS : V ⟶ P) (vR : P ⟶ V)
    (kf : K ⟶ R) (ks : K ⟶ P) (cl : R ⟶ K) (cr : P ⟶ K) (h : j ≫ b = i ≫ a) (w : f ≫ g = 0)
    (t₀ : fT ≫ lT + sT ≫ rT = 𝟙 _) (t₁ : lT ≫ fT = 𝟙 _) (t₂ : lT ≫ sT = 0) (t₃ : rT ≫ fT = 0)
    (t₄ : rT ≫ sT = 𝟙 _) (u₀ : uS ≫ uR = 𝟙 _) (u₁ : uR ≫ uS = 𝟙 _)
    (v₀ : vF ≫ vL + vS ≫ vR = 𝟙 _) (v₁ : vL ≫ vF = 𝟙 _) (v₂ : vL ≫ vS = 0) (v₃ : vR ≫ vF = 0)
    (v₄ : vR ≫ vS = 𝟙 _) (k₀ : kf ≫ cl + ks ≫ cr = 𝟙 _)
    (f₁ : f ≫ fT = i ≫ uR) (f₂ : f ≫ sT = -(j ≫ vL))
    (g₁ : g ≫ kf = fT ≫ uS ≫ a + sT ≫ vF ≫ b) (g₂ : g ≫ ks = sT ≫ vS)
    (hS : (ShortComplex.mk _ _ (unit_w i j a b h)).ShortExact) :
    (ShortComplex.mk f g w).ShortExact := by
  have m : Mono (biprod.lift i (-j)) := hS.mono_f
  have e : Epi (biprod.desc a b) := hS.epi_g
  have hg : g = (fT ≫ uS ≫ a + sT ≫ vF ≫ b) ≫ cl + (sT ≫ vS) ≫ cr := by
    rw [← g₁, ← g₂, Category.assoc, Category.assoc, ← Preadditive.comp_add, k₀, Category.comp_id]
  have eI : (uR ≫ lT) ≫ g = a ≫ cl := by
    rw [hg]
    simp [reassoc_of% t₁, reassoc_of% t₂, reassoc_of% u₁]
  have eJ : (vL ≫ rT) ≫ g = b ≫ cl := by
    rw [hg]
    simp [reassoc_of% t₃, reassoc_of% t₄, reassoc_of% v₁, reassoc_of% v₂]
  have eP : (vR ≫ rT) ≫ g = cr := by
    rw [hg]
    simp [reassoc_of% t₃, reassoc_of% t₄, reassoc_of% v₃, reassoc_of% v₄]
  have hT : ∀ {Z : C₂} (x y : Z ⟶ T), x ≫ fT ≫ uS = y ≫ fT ≫ uS → x ≫ sT ≫ vF = y ≫ sT ≫ vF →
      x ≫ sT ≫ vS = y ≫ sT ≫ vS → x = y := by
    intro Z x y h₁ h₂ h₃
    have key : (fT ≫ uS) ≫ uR ≫ lT + (sT ≫ vF) ≫ vL ≫ rT + (sT ≫ vS) ≫ vR ≫ rT = 𝟙 T := by
      have h₄ : sT ≫ (vF ≫ vL + vS ≫ vR) ≫ rT = sT ≫ rT := by rw [v₀, Category.id_comp]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] at h₄
      simp only [Category.assoc, reassoc_of% u₀]
      rw [add_assoc, h₄, t₀]
    rw [← Category.comp_id x, ← Category.comp_id y, ← key]
    simp only [Preadditive.comp_add, ← Category.assoc] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]
  have m' : Mono f := by
    apply Preadditive.mono_of_cancel_zero
    intro Z k hk
    apply zero_of_comp_mono (biprod.lift i (-j))
    have hi : k ≫ i = 0 := by
      have h₁ : k ≫ (f ≫ fT) ≫ uS = 0 := by rw [Category.assoc, reassoc_of% hk, zero_comp]
      rwa [f₁, Category.assoc, u₁, Category.comp_id] at h₁
    have hj : k ≫ j = 0 := by
      have h₁ : k ≫ (f ≫ sT) ≫ vF = 0 := by rw [Category.assoc, reassoc_of% hk, zero_comp]
      rwa [f₂, Preadditive.neg_comp, Category.assoc, v₁, Category.comp_id, Preadditive.comp_neg,
        neg_eq_zero] at h₁
    apply biprod.hom_ext <;> simp [hi, hj]
  have e' : Epi g := by
    apply Preadditive.epi_of_cancel_zero
    intro Z t ht
    have h₁ : cl ≫ t = 0 := by
      apply zero_of_epi_comp (biprod.desc a b)
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, ← Category.assoc, ← eI, Category.assoc, ht, comp_zero, comp_zero]
      · rw [biprod.inr_desc_assoc, ← Category.assoc, ← eJ, Category.assoc, ht, comp_zero, comp_zero]
    have h₂ : cr ≫ t = 0 := by rw [← eP, Category.assoc, ht, comp_zero]
    rw [← Category.id_comp t, ← k₀, Preadditive.add_comp, Category.assoc, Category.assoc, h₁, h₂,
      comp_zero, comp_zero, add_zero]
  refine { mono_f := m', epi_g := e', exact := ?_ }
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' f w fun {Z} k hk => ?_)
  have hk₁ : (k ≫ fT ≫ uS) ≫ a + (k ≫ sT ≫ vF) ≫ b = 0 := by
    have h₁ : k ≫ g ≫ kf = 0 := by rw [reassoc_of% hk, zero_comp]
    rw [g₁, Preadditive.comp_add] at h₁
    simpa only [Category.assoc] using h₁
  have hk₂ : k ≫ sT ≫ vS = 0 := by rw [← g₂, reassoc_of% hk, zero_comp]
  have hl := hS.exact.lift_f (biprod.lift (k ≫ fT ≫ uS) (k ≫ sT ≫ vF))
    (biprod.lift_desc.trans hk₁)
  refine ⟨hS.exact.lift (biprod.lift (k ≫ fT ≫ uS) (k ≫ sT ≫ vF))
    (biprod.lift_desc.trans hk₁), ?_⟩
  generalize hS.exact.lift (biprod.lift (k ≫ fT ≫ uS) (k ≫ sT ≫ vF))
    (biprod.lift_desc.trans hk₁) = l at hl ⊢
  change l ≫ biprod.lift i (-j) = _ at hl
  have l₁ : l ≫ i = k ≫ fT ≫ uS := by simpa using congrArg (fun t => t ≫ biprod.fst) hl
  have l₂ : l ≫ (-j) = k ≫ sT ≫ vF := by
    simpa only [Category.assoc, biprod.lift_snd] using congrArg (fun t => t ≫ biprod.snd) hl
  apply hT
  · rw [← l₁, Category.assoc, ← Category.assoc f, f₁, Category.assoc, u₁, Category.comp_id]
  · rw [← l₂, Category.assoc, ← Category.assoc f, f₂, Preadditive.neg_comp, Category.assoc, v₁,
      Category.comp_id]
  · rw [hk₂, Category.assoc, ← Category.assoc f, f₂, Preadditive.neg_comp, Category.assoc, v₂,
      comp_zero, neg_zero, comp_zero]

/-- The sequence `0 ⟶ N ⟶ F₁ G₂ N ⊞ F₂ G₁ N ⟶ F₂ G₂ N ⟶ 0`, with maps `(i, -j)` and `(θ, F₂ ω)`. -/
noncomputable def unitShortComplex
    (hij : ∀ N : C₂, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N)) (N : C₂) :
    ShortComplex C₂ :=
  ShortComplex.mk (X₁ := N) (X₂ := F₁.obj (G₂.obj N) ⊞ F₂.obj (G₁.obj N)) (X₃ := F₂.obj (G₂.obj N))
    (biprod.lift (i.app N) (-(j.app N))) (biprod.desc (θ.app (G₂.obj N)) (F₂.map (ω.app N)))
    (unit_w (i.app N) (j.app N) _ _ (hij N))

omit [HasDerivedCategory.{w₁} C₁] in
/-- The components of `unitNat` are quasi-isomorphisms. -/
theorem unitNat_quasiIso
    (hij : ∀ N : C₂, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N))
    (h₀ : ∀ N : C₂, IsZero (F₁.obj (G₁.obj N)))
    (hex : ∀ N : C₂, (unitShortComplex θ ω i j hij N).ShortExact) (N : CochainComplex C₂ ℤ) :
    QuasiIso ((unitNat θ ω i j hij).app N) := by
  have map_id₂ : ∀ {A B : C₁} (F : C₁ ⥤ C₂) (x : A ⟶ B) (y : B ⟶ A), x ≫ y = 𝟙 _ →
      F.map x ≫ F.map y = 𝟙 _ := by
    intro A B F x y h
    rw [← F.map_comp, h, F.map_id]
  have map_zero₂ : ∀ {A B D : C₁} (x : A ⟶ B) (y : B ⟶ D), x ≫ y = 0 →
      F₂.map x ≫ F₂.map y = 0 := by
    intro A B D x y h
    rw [← F₂.map_comp, h, F₂.map_zero]
  have u₁ (n : ℤ) := map_id₂ F₁ _ _ (mappingCone.inr_f_snd_v (tm ω N) n)
  have v₁ (n : ℤ) := map_id₂ F₂ _ _ (mappingCone.inl_v_fst_v (tm ω N) (n + 1) n rfl)
  have v₂ (n : ℤ) := map_zero₂ _ _ (mappingCone.inl_v_snd_v (tm ω N) (n + 1) n (by lia))
  have v₃ (n : ℤ) := map_zero₂ _ _ (mappingCone.inr_f_fst_v (tm ω N) n (n + 1) rfl)
  have v₄ (n : ℤ) := map_id₂ F₂ _ _ (mappingCone.inr_f_snd_v (tm ω N) n)
  have v₀ (n : ℤ) : F₂.map ((mappingCone.fst (tm ω N)).1.v n (n + 1) rfl) ≫
      F₂.map ((mappingCone.inl (tm ω N)).v (n + 1) n (by lia)) +
      F₂.map ((mappingCone.snd (tm ω N)).v n n (add_zero n)) ≫
        F₂.map ((mappingCone.inr (tm ω N)).f n) = 𝟙 _ := by
    rw [← F₂.map_comp, ← F₂.map_comp, ← F₂.map_add, mappingCone.id_X, F₂.map_id]
  have u₀ (n : ℤ) : F₁.map ((mappingCone.snd (tm ω N)).v n n (add_zero n)) ≫
      F₁.map ((mappingCone.inr (tm ω N)).f n) = 𝟙 _ := by
    have h₁ : F₁.map ((mappingCone.fst (tm ω N)).1.v n (n + 1) rfl) = 0 :=
      (h₀ (N.X (n + 1))).eq_of_tgt _ _
    have h₂ := congrArg F₁.map (mappingCone.id_X (tm ω N) n (n + 1) rfl)
    rwa [F₁.map_add, F₁.map_comp, h₁, zero_comp, zero_add, F₁.map_comp, F₁.map_id] at h₂
  have w : (unitNat θ ω i j hij).app N ≫ unitCoker θ ω N = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    exact coker_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun k h₁ h₂ => mappingCone.ext_to _ n (n + 1) rfl (h₁.trans zero_comp.symm)
        (h₂.trans zero_comp.symm)) (hij (N.X (n + 1))) (u₁ (n + 1)) (v₁ n) (v₂ n)
      (unitMap_fst θ ω i j hij N n) (unitMap_snd θ ω i j hij N n) (unitCoker_fst θ ω N n)
      (unitCoker_snd θ ω N n)
  have hS : (ShortComplex.mk _ _ w).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact coker_shortExact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hij (N.X (n + 1)))
      (HomologicalComplex.congr_hom w n)
      (mappingCone.id_X (tm θ (mappingCone (tm ω N))) n (n + 1) rfl)
      (mappingCone.inl_v_fst_v (tm θ (mappingCone (tm ω N))) (n + 1) n rfl)
      (mappingCone.inl_v_snd_v (tm θ (mappingCone (tm ω N))) (n + 1) n (by lia))
      (mappingCone.inr_f_fst_v (tm θ (mappingCone (tm ω N))) n (n + 1) rfl)
      (mappingCone.inr_f_snd_v (tm θ (mappingCone (tm ω N))) n)
      (u₀ (n + 1)) (u₁ (n + 1)) (v₀ n) (v₁ n) (v₂ n) (v₃ n) (v₄ n)
      (mappingCone.id_X (𝟙 _) n (n + 1) rfl)
      (unitMap_fst θ ω i j hij N n) (unitMap_snd θ ω i j hij N n) (unitCoker_fst θ ω N n)
      (unitCoker_snd θ ω N n) (hex (N.X (n + 1)))
  exact quasiIso_of_shortExact hS (isZero_cone_id _)

end Unit
end Composite

end Cone

end General

section Modules

theorem derivedEquivalent_refl (A : Type) [Ring A] : DerivedEquivalent A A := by
  let := HasDerivedCategory.standard (ModuleCat.{0} A)
  exact ⟨𝟭 _, inferInstance, inferInstance, inferInstance⟩

theorem derivedEquivalent_symm {A B : Type} [Ring A] [Ring B] (h : DerivedEquivalent A B) :
    DerivedEquivalent B A := by
  let := HasDerivedCategory.standard (ModuleCat.{0} A)
  let := HasDerivedCategory.standard (ModuleCat.{0} B)
  obtain ⟨F, hs, hT, hE⟩ := h
  let E := F.asEquivalence
  let : E.functor.CommShift ℤ := hs
  have : E.functor.IsTriangulated := hT
  let := E.commShiftInverse ℤ
  have := E.commShift_of_functor ℤ
  exact ⟨E.inverse, inferInstance, E.toAdjunction.isTriangulated_rightAdjoint, inferInstance⟩

theorem derivedEquivalent_trans {A B C : Type} [Ring A] [Ring B] [Ring C]
    (h : DerivedEquivalent A B) (h' : DerivedEquivalent B C) : DerivedEquivalent A C := by
  let := HasDerivedCategory.standard (ModuleCat.{0} A)
  let := HasDerivedCategory.standard (ModuleCat.{0} B)
  let := HasDerivedCategory.standard (ModuleCat.{0} C)
  obtain ⟨F, hs, hT, hE⟩ := h
  obtain ⟨G, hs', hT', hE'⟩ := h'
  exact ⟨F ⋙ G, inferInstance, inferInstance, inferInstance⟩

theorem derivedEquivalent_of_equivalence {A B : Type} [Ring A] [Ring B]
    (E : ModuleCat.{0} A ≌ ModuleCat.{0} B) : DerivedEquivalent A B := by
  let := HasDerivedCategory.standard (ModuleCat.{0} A)
  let := HasDerivedCategory.standard (ModuleCat.{0} B)
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨E.functor.mapDerivedCategory, inferInstance, inferInstance,
    mapDerivedCategory_isEquivalence E⟩

theorem derivedEquivalent_of_ringEquiv {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) :
    DerivedEquivalent A B :=
  derivedEquivalent_of_equivalence (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm

/-- The criterion for module categories. -/
theorem derivedEquivalent_of_complexFunctors {A B : Type} [Ring A] [Ring B]
    (Φ : CochainComplex (ModuleCat.{0} A) ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ) [Φ.CommShift ℤ]
    (Ψ : CochainComplex (ModuleCat.{0} B) ℤ ⥤ CochainComplex (ModuleCat.{0} A) ℤ)
    (hΦ : ∀ ⦃X Y : CochainComplex (ModuleCat.{0} A) ℤ⦄ (f : X ⟶ Y),
      QuasiIso f → QuasiIso (Φ.map f))
    (hΨ : ∀ ⦃X Y : CochainComplex (ModuleCat.{0} B) ℤ⦄ (f : X ⟶ Y),
      QuasiIso f → QuasiIso (Ψ.map f))
    (hcone : letI := HasDerivedCategory.standard (ModuleCat.{0} B)
      ∀ ⦃X Y : CochainComplex (ModuleCat.{0} A) ℤ⦄ (f : X ⟶ Y),
      (Φ ⋙ Q).mapTriangle.obj (CochainComplex.mappingCone.triangle f) ∈
        distTriang (DerivedCategory (ModuleCat.{0} B)))
    (n m : ℤ)
    (α : letI := HasDerivedCategory.standard (ModuleCat.{0} A)
      Nonempty (Φ ⋙ Ψ ⋙ Q ≅ shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) n ⋙ Q))
    (β : letI := HasDerivedCategory.standard (ModuleCat.{0} B)
      Nonempty (Ψ ⋙ Φ ⋙ Q ≅ shiftFunctor (CochainComplex (ModuleCat.{0} B) ℤ) m ⋙ Q)) :
    DerivedEquivalent A B := by
  let := HasDerivedCategory.standard (ModuleCat.{0} A)
  let := HasDerivedCategory.standard (ModuleCat.{0} B)
  obtain ⟨α⟩ := α
  obtain ⟨β⟩ := β
  exact exists_triangulated_equivalence Φ Ψ hΦ hΨ hcone n m α β

/-- Two natural transformations between exact functors, one in each direction, whose cones are
inverse up to shift, give a derived equivalence. -/
theorem derivedEquivalent_of_coneFunctors {A B : Type} [Ring A] [Ring B]
    {F₁ F₂ : ModuleCat.{0} A ⥤ ModuleCat.{0} B} [F₁.Additive] [F₂.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂] (θ : F₁ ⟶ F₂)
    {G₁ G₂ : ModuleCat.{0} B ⥤ ModuleCat.{0} A} [G₁.Additive] [G₂.Additive]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] (ω : G₁ ⟶ G₂) (n m : ℤ)
    (α : letI := HasDerivedCategory.standard (ModuleCat.{0} A)
      Nonempty (coneFunctor θ ⋙ coneFunctor ω ⋙ Q ≅
        shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) n ⋙ Q))
    (β : letI := HasDerivedCategory.standard (ModuleCat.{0} B)
      Nonempty (coneFunctor ω ⋙ coneFunctor θ ⋙ Q ≅
        shiftFunctor (CochainComplex (ModuleCat.{0} B) ℤ) m ⋙ Q)) :
    DerivedEquivalent A B := by
  let := HasDerivedCategory.standard (ModuleCat.{0} A)
  let := HasDerivedCategory.standard (ModuleCat.{0} B)
  exact derivedEquivalent_of_complexFunctors (coneFunctor θ) (coneFunctor ω)
    (coneFunctor_quasiIso θ) (coneFunctor_quasiIso ω)
    (fun _ _ f => coneFunctor_distinguished θ f) n m α β

/-- The same with explicit natural quasi-isomorphisms: `ΨΦ ⟶ [1]` and `[1] ⟶ ΦΨ`. -/
theorem derivedEquivalent_of_coneFunctors_quasiIso {A B : Type} [Ring A] [Ring B]
    {F₁ F₂ : ModuleCat.{0} A ⥤ ModuleCat.{0} B} [F₁.Additive] [F₂.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂] (θ : F₁ ⟶ F₂)
    {G₁ G₂ : ModuleCat.{0} B ⥤ ModuleCat.{0} A} [G₁.Additive] [G₂.Additive]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] (ω : G₁ ⟶ G₂)
    (ρ : coneFunctor θ ⋙ coneFunctor ω ⟶
      shiftFunctor (CochainComplex (ModuleCat.{0} A) ℤ) (1 : ℤ))
    (hρ : ∀ M, QuasiIso (ρ.app M))
    (σ : shiftFunctor (CochainComplex (ModuleCat.{0} B) ℤ) (1 : ℤ) ⟶
      coneFunctor ω ⋙ coneFunctor θ)
    (hσ : ∀ N, QuasiIso (σ.app N)) : DerivedEquivalent A B := by
  let := HasDerivedCategory.standard (ModuleCat.{0} A)
  let := HasDerivedCategory.standard (ModuleCat.{0} B)
  exact derivedEquivalent_of_coneFunctors θ ω 1 1
    ⟨(Functor.associator _ _ _).symm ≪≫ isoOfNatQuasiIso ρ hρ⟩
    ⟨(Functor.associator _ _ _).symm ≪≫ (isoOfNatQuasiIso σ hσ).symm⟩

/-- The criterion with the first quasi-isomorphism `ΨΦ ⟶ [1]` supplied by `counitNat`. -/
theorem derivedEquivalent_of_counit {A B : Type} [Ring A] [Ring B]
    {F₁ F₂ : ModuleCat.{0} A ⥤ ModuleCat.{0} B} [F₁.Additive] [F₂.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂] (θ : F₁ ⟶ F₂)
    {G₁ G₂ : ModuleCat.{0} B ⥤ ModuleCat.{0} A} [G₁.Additive] [G₂.Additive]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] (ω : G₁ ⟶ G₂)
    (p : F₂ ⋙ G₁ ⟶ 𝟭 _) (q : F₁ ⋙ G₂ ⟶ 𝟭 _)
    (h₀ : ∀ M, IsZero (G₂.obj (F₂.obj M)))
    (hpq : ∀ M, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (hex : ∀ M, (ShortComplex.mk _ _ (counit_w θ ω p q hpq M)).ShortExact)
    (σ : shiftFunctor (CochainComplex (ModuleCat.{0} B) ℤ) (1 : ℤ) ⟶
      coneFunctor ω ⋙ coneFunctor θ)
    (hσ : ∀ N, QuasiIso (σ.app N)) : DerivedEquivalent A B :=
  derivedEquivalent_of_coneFunctors_quasiIso θ ω (counitNat θ ω p q hpq)
    (counitNat_quasiIso θ ω p q h₀ hpq hex) σ hσ

/-- The reflection criterion: two pairs of exact functors joined by `θ` and `ω`, with the
two short exact sequences of the one-point extension/coextension shape, give a derived
equivalence. Both comparison maps are quasi-isomorphisms by `counitNat_quasiIso` and
`unitNat_quasiIso`. -/
theorem derivedEquivalent_of_reflection {A B : Type} [Ring A] [Ring B]
    {F₁ F₂ : ModuleCat.{0} A ⥤ ModuleCat.{0} B} [F₁.Additive] [F₂.Additive]
    [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
    [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂] (θ : F₁ ⟶ F₂)
    {G₁ G₂ : ModuleCat.{0} B ⥤ ModuleCat.{0} A} [G₁.Additive] [G₂.Additive]
    [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
    [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂] (ω : G₁ ⟶ G₂)
    (p : F₂ ⋙ G₁ ⟶ 𝟭 _) (q : F₁ ⋙ G₂ ⟶ 𝟭 _)
    (h₀ : ∀ M, IsZero (G₂.obj (F₂.obj M)))
    (hpq : ∀ M, G₁.map (θ.app M) ≫ p.app M = ω.app (F₁.obj M) ≫ q.app M)
    (hex : ∀ M, (ShortComplex.mk _ _ (counit_w θ ω p q hpq M)).ShortExact)
    (i : 𝟭 _ ⟶ G₂ ⋙ F₁) (j : 𝟭 _ ⟶ G₁ ⋙ F₂)
    (hij : ∀ N, j.app N ≫ F₂.map (ω.app N) = i.app N ≫ θ.app (G₂.obj N))
    (h₁ : ∀ N, IsZero (F₁.obj (G₁.obj N)))
    (hex' : ∀ N, (unitShortComplex θ ω i j hij N).ShortExact) : DerivedEquivalent A B := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} A)
  letI := HasDerivedCategory.standard (ModuleCat.{0} B)
  exact derivedEquivalent_of_counit θ ω p q h₀ hpq hex (unitNat θ ω i j hij)
    (fun N => unitNat_quasiIso θ ω i j hij h₁ hex' N)

end Modules

end H2

end PartDerived
section PartTri

namespace Helper8

/-- The matrix [[s, 0], [x, r]]. -/
structure Tri (S X R : Type) where
  s : S
  x : X
  r : R

namespace Tri

section Additive

variable {S X R : Type}

theorem ext' {a b : Tri S X R} (hs : a.s = b.s) (hx : a.x = b.x) (hr : a.r = b.r) : a = b := by
  cases a; cases b; cases hs; cases hx; cases hr; rfl

def toProd (a : Tri S X R) : S × X × R := (a.s, a.x, a.r)

theorem toProd_injective : Function.Injective (toProd : Tri S X R → S × X × R) := by
  intro a b h
  exact ext' (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)
    (congrArg (fun p => p.2.2) h)

instance instSMul {M : Type} [SMul M S] [SMul M X] [SMul M R] : SMul M (Tri S X R) :=
  ⟨fun c a => ⟨c • a.s, c • a.x, c • a.r⟩⟩

@[simp] theorem smul_s {M : Type} [SMul M S] [SMul M X] [SMul M R] (c : M) (a : Tri S X R) :
    (c • a).s = c • a.s := rfl
@[simp] theorem smul_x {M : Type} [SMul M S] [SMul M X] [SMul M R] (c : M) (a : Tri S X R) :
    (c • a).x = c • a.x := rfl
@[simp] theorem smul_r {M : Type} [SMul M S] [SMul M X] [SMul M R] (c : M) (a : Tri S X R) :
    (c • a).r = c • a.r := rfl

variable [Ring S] [Ring R] [AddCommGroup X]

instance : Zero (Tri S X R) := ⟨⟨0, 0, 0⟩⟩
instance : One (Tri S X R) := ⟨⟨1, 0, 1⟩⟩
instance : Add (Tri S X R) := ⟨fun a b => ⟨a.s + b.s, a.x + b.x, a.r + b.r⟩⟩
instance : Neg (Tri S X R) := ⟨fun a => ⟨-a.s, -a.x, -a.r⟩⟩
instance : Sub (Tri S X R) := ⟨fun a b => ⟨a.s - b.s, a.x - b.x, a.r - b.r⟩⟩

@[simp] theorem zero_s : (0 : Tri S X R).s = 0 := rfl
@[simp] theorem zero_x : (0 : Tri S X R).x = 0 := rfl
@[simp] theorem zero_r : (0 : Tri S X R).r = 0 := rfl
@[simp] theorem one_s : (1 : Tri S X R).s = 1 := rfl
@[simp] theorem one_x : (1 : Tri S X R).x = 0 := rfl
@[simp] theorem one_r : (1 : Tri S X R).r = 1 := rfl
@[simp] theorem add_s (a b : Tri S X R) : (a + b).s = a.s + b.s := rfl
@[simp] theorem add_x (a b : Tri S X R) : (a + b).x = a.x + b.x := rfl
@[simp] theorem add_r (a b : Tri S X R) : (a + b).r = a.r + b.r := rfl

instance instAddCommGroup : AddCommGroup (Tri S X R) :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

end Additive

section Ring

variable {S X R : Type} [Ring S] [Ring R] [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]

instance : Mul (Tri S X R) :=
  ⟨fun a b => ⟨a.s * b.s, MulOpposite.op b.s • a.x + a.r • b.x, a.r * b.r⟩⟩

@[simp] theorem mul_s (a b : Tri S X R) : (a * b).s = a.s * b.s := rfl
@[simp] theorem mul_x (a b : Tri S X R) :
    (a * b).x = MulOpposite.op b.s • a.x + a.r • b.x := rfl
@[simp] theorem mul_r (a b : Tri S X R) : (a * b).r = a.r * b.r := rfl

instance instRing [SMulCommClass R Sᵐᵒᵖ X] : Ring (Tri S X R) :=
  { instAddCommGroup with
    mul_assoc := fun a b c => ext' (mul_assoc _ _ _)
      (by simp only [mul_x, mul_s, mul_r, smul_add, MulOpposite.op_mul, mul_smul, add_assoc,
            smul_comm a.r (MulOpposite.op c.s) b.x])
      (mul_assoc _ _ _)
    one_mul := fun a => ext' (one_mul _) (by simp) (one_mul _)
    mul_one := fun a => ext' (mul_one _) (by simp) (mul_one _)
    zero_mul := fun a => ext' (zero_mul _) (by simp) (zero_mul _)
    mul_zero := fun a => ext' (mul_zero _) (by simp) (mul_zero _)
    left_distrib := fun a b c => ext' (mul_add _ _ _)
      (by simp only [mul_x, add_x, add_s, MulOpposite.op_add, add_smul, smul_add]; abel)
      (mul_add _ _ _)
    right_distrib := fun a b c => ext' (add_mul _ _ _)
      (by simp only [mul_x, add_x, add_r, add_smul, smul_add]; abel)
      (add_mul _ _ _) }

/-- The idempotent of the S corner. -/
def e₁ : Tri S X R := ⟨1, 0, 0⟩
/-- The idempotent of the R corner. -/
def e₂ : Tri S X R := ⟨0, 0, 1⟩

omit [Module R X] [Module Sᵐᵒᵖ X] in
theorem e₁_add_e₂ : (e₁ + e₂ : Tri S X R) = 1 :=
  ext' (by simp [e₁, e₂]) (by simp [e₁, e₂]) (by simp [e₁, e₂])
theorem e₁_mul_e₂ : (e₁ * e₂ : Tri S X R) = 0 :=
  ext' (by simp [e₁, e₂]) (by simp [e₁, e₂]) (by simp [e₁, e₂])
theorem e₂_mul_e₁ : (e₂ * e₁ : Tri S X R) = 0 :=
  ext' (by simp [e₁, e₂]) (by simp [e₁, e₂]) (by simp [e₁, e₂])
theorem e₁_mul_e₁ : (e₁ * e₁ : Tri S X R) = e₁ :=
  ext' (by simp [e₁]) (by simp [e₁]) (by simp [e₁])
theorem e₂_mul_e₂ : (e₂ * e₂ : Tri S X R) = e₂ :=
  ext' (by simp [e₂]) (by simp [e₂]) (by simp [e₂])

end Ring

section Algebra

variable {K S X R : Type} [Field K] [Ring S] [Ring R] [Algebra K S] [Algebra K R]
  [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X] [Module K X]
  [SMulCommClass R Sᵐᵒᵖ X] [IsScalarTower K R X] [IsScalarTower K Sᵐᵒᵖ X]

instance instAlgebra : Algebra K (Tri S X R) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c => ⟨c • 1, 0, c • 1⟩
      map_one' := ext' (one_smul _ _) rfl (one_smul _ _)
      map_mul' := fun c d => ext' (by simp [mul_smul, smul_comm c d]) (by simp) (by simp [mul_smul, smul_comm c d])
      map_zero' := ext' (zero_smul _ _) rfl (zero_smul _ _)
      map_add' := fun c d => ext' (add_smul _ _ _) (by simp) (add_smul _ _ _) }
  commutes' := fun c a => ext' (by simp) (by simp [MulOpposite.op_smul]) (by simp)
  smul_def' := fun c a => ext' (by simp) (by simp) (by simp)

theorem algebraMap_eq (c : K) : algebraMap K (Tri S X R) c = ⟨c • 1, 0, c • 1⟩ := rfl

/-- The underlying linear equivalence with the product. -/
def linearEquivProd : Tri S X R ≃ₗ[K] S × X × R where
  toFun := toProd
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensional [FiniteDimensional K S] [FiniteDimensional K X]
    [FiniteDimensional K R] : FiniteDimensional K (Tri S X R) :=
  Module.Finite.equiv (linearEquivProd (K := K) (S := S) (X := X) (R := R)).symm

end Algebra

end Tri

end Helper8



namespace Helper10

open Helper8 Helper8.Tri

/-- A triple: a biadditive map from X and V to Y, balanced over S and R-linear in X. -/
structure Datum (S X R V Y : Type) [Ring S] [Ring R] [AddCommGroup X] [Module R X]
    [Module Sᵐᵒᵖ X] [AddCommGroup V] [Module S V] [AddCommGroup Y] [Module R Y] where
  φ : X →+ V →+ Y
  balanced : ∀ (s : S) (x : X) (v : V), φ (MulOpposite.op s • x) v = φ x (s • v)
  linear : ∀ (r : R) (x : X) (v : V), φ (r • x) v = r • φ x v

section OfTriple

variable {S X R V Y : Type} [Ring S] [Ring R] [AddCommGroup X] [Module R X]
  [Module Sᵐᵒᵖ X] [AddCommGroup V] [Module S V] [AddCommGroup Y] [Module R Y]

/-- The module of a triple, with underlying group V × Y. -/
def Datum.Mod (_ : Datum S X R V Y) : Type := V × Y

instance (D : Datum S X R V Y) : AddCommGroup D.Mod := inferInstanceAs (AddCommGroup (V × Y))

instance (D : Datum S X R V Y) : SMul (Tri S X R) D.Mod :=
  ⟨fun a m => (a.s • m.1, D.φ a.x m.1 + a.r • m.2)⟩

theorem Datum.smul_def (D : Datum S X R V Y) (a : Tri S X R) (m : D.Mod) :
    a • m = ((a.s • m.1, D.φ a.x m.1 + a.r • m.2) : V × Y) := rfl

instance Datum.instModule [SMulCommClass R Sᵐᵒᵖ X] (D : Datum S X R V Y) :
    Module (Tri S X R) D.Mod where
  one_smul m := Prod.ext (one_smul S m.1)
    (show D.φ 0 m.1 + (1 : R) • m.2 = m.2 by simp)
  mul_smul a b m := Prod.ext (mul_smul a.s b.s m.1)
    (show D.φ (MulOpposite.op b.s • a.x + a.r • b.x) m.1 + (a.r * b.r) • m.2
        = D.φ a.x (b.s • m.1) + a.r • (D.φ b.x m.1 + b.r • m.2) by
      rw [map_add, AddMonoidHom.add_apply, D.balanced, D.linear, smul_add, mul_smul, add_assoc])
  smul_zero a := Prod.ext (smul_zero a.s)
    (show D.φ a.x 0 + a.r • (0 : Y) = 0 by simp)
  smul_add a m n := Prod.ext (smul_add a.s m.1 n.1)
    (show D.φ a.x (m.1 + n.1) + a.r • (m.2 + n.2)
        = (D.φ a.x m.1 + a.r • m.2) + (D.φ a.x n.1 + a.r • n.2) by
      rw [map_add, smul_add]; abel)
  add_smul a b m := Prod.ext (add_smul a.s b.s m.1)
    (show D.φ (a.x + b.x) m.1 + (a.r + b.r) • m.2
        = (D.φ a.x m.1 + a.r • m.2) + (D.φ b.x m.1 + b.r • m.2) by
      rw [map_add, AddMonoidHom.add_apply, add_smul]; abel)
  zero_smul m := Prod.ext (zero_smul S m.1)
    (show D.φ 0 m.1 + (0 : R) • m.2 = 0 by simp)

/-- A compatible pair of linear maps gives a map of modules. -/
def Datum.homOfPair [SMulCommClass R Sᵐᵒᵖ X] {V' Y' : Type} [AddCommGroup V'] [Module S V']
    [AddCommGroup Y'] [Module R Y'] (D : Datum S X R V Y) (D' : Datum S X R V' Y')
    (f : V →ₗ[S] V') (g : Y →ₗ[R] Y') (h : ∀ x v, g (D.φ x v) = D'.φ x (f v)) :
    D.Mod →ₗ[Tri S X R] D'.Mod where
  toFun m := (f m.1, g m.2)
  map_add' m n := Prod.ext (map_add f m.1 n.1) (map_add g m.2 n.2)
  map_smul' a m := Prod.ext (map_smul f a.s m.1)
    (show g (D.φ a.x m.1 + a.r • m.2) = D'.φ a.x (f m.1) + a.r • g m.2 by
      rw [map_add, h, map_smul])

end OfTriple

section ToTriple

variable (S X R M : Type) [Ring S] [Ring R] [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]
  [SMulCommClass R Sᵐᵒᵖ X] [AddCommGroup M] [Module (Tri S X R) M]

/-- The component of the first idempotent. -/
def corner₁ : AddSubgroup M where
  carrier := {m | (e₁ : Tri S X R) • m = m}
  zero_mem' := smul_zero _
  add_mem' {a b} ha hb := by
    change _ • (a + b) = a + b
    rw [smul_add, show (e₁ : Tri S X R) • a = a from ha, show (e₁ : Tri S X R) • b = b from hb]
  neg_mem' {a} ha := by
    change _ • (-a) = -a
    rw [smul_neg, show (e₁ : Tri S X R) • a = a from ha]

/-- The component of the second idempotent. -/
def corner₂ : AddSubgroup M where
  carrier := {m | (e₂ : Tri S X R) • m = m}
  zero_mem' := smul_zero _
  add_mem' {a b} ha hb := by
    change _ • (a + b) = a + b
    rw [smul_add, show (e₂ : Tri S X R) • a = a from ha, show (e₂ : Tri S X R) • b = b from hb]
  neg_mem' {a} ha := by
    change _ • (-a) = -a
    rw [smul_neg, show (e₂ : Tri S X R) • a = a from ha]

variable {S X R M}

theorem mem_corner₁ {m : M} : m ∈ corner₁ S X R M ↔ (e₁ : Tri S X R) • m = m := Iff.rfl
theorem mem_corner₂ {m : M} : m ∈ corner₂ S X R M ↔ (e₂ : Tri S X R) • m = m := Iff.rfl

theorem smul_mem_corner₁ (s : S) (m : M) : (⟨s, 0, 0⟩ : Tri S X R) • m ∈ corner₁ S X R M := by
  rw [mem_corner₁, ← mul_smul]
  congr 1
  exact ext' (by simp [e₁]) (by simp [e₁]) (by simp [e₁])

theorem smul_mem_corner₂ (x : X) (r : R) (m : M) :
    (⟨0, x, r⟩ : Tri S X R) • m ∈ corner₂ S X R M := by
  rw [mem_corner₂, ← mul_smul]
  congr 1
  exact ext' (by simp [e₂]) (by simp [e₂]) (by simp [e₂])

instance : SMul S (corner₁ S X R M) := ⟨fun s m => ⟨_, smul_mem_corner₁ (X := X) (R := R) s m.1⟩⟩
instance : SMul R (corner₂ S X R M) := ⟨fun r m => ⟨_, smul_mem_corner₂ (S := S) (0 : X) r m.1⟩⟩

theorem coe_smul₁ (s : S) (m : corner₁ S X R M) :
    ((s • m : corner₁ S X R M) : M) = (⟨s, 0, 0⟩ : Tri S X R) • (m : M) := rfl
theorem coe_smul₂ (r : R) (m : corner₂ S X R M) :
    ((r • m : corner₂ S X R M) : M) = (⟨0, 0, r⟩ : Tri S X R) • (m : M) := rfl

instance : Module S (corner₁ S X R M) where
  one_smul m := Subtype.ext m.2
  mul_smul s t m := Subtype.ext (by
    rw [coe_smul₁, coe_smul₁, coe_smul₁, ← mul_smul]
    congr 1
    exact ext' (by simp) (by simp) (by simp))
  smul_zero s := Subtype.ext (smul_zero (⟨s, 0, 0⟩ : Tri S X R))
  smul_add s m n := Subtype.ext (smul_add (⟨s, 0, 0⟩ : Tri S X R) (m : M) (n : M))
  add_smul s t m := Subtype.ext (by
    rw [AddSubgroup.coe_add, coe_smul₁, coe_smul₁, coe_smul₁, ← add_smul]
    congr 1
    exact ext' (by simp) (by simp) (by simp))
  zero_smul m := Subtype.ext (zero_smul (Tri S X R) (m : M))

instance : Module R (corner₂ S X R M) where
  one_smul m := Subtype.ext m.2
  mul_smul s t m := Subtype.ext (by
    rw [coe_smul₂, coe_smul₂, coe_smul₂, ← mul_smul]
    congr 1
    exact ext' (by simp) (by simp) (by simp))
  smul_zero s := Subtype.ext (smul_zero (⟨0, 0, s⟩ : Tri S X R))
  smul_add s m n := Subtype.ext (smul_add (⟨0, 0, s⟩ : Tri S X R) (m : M) (n : M))
  add_smul s t m := Subtype.ext (by
    rw [AddSubgroup.coe_add, coe_smul₂, coe_smul₂, coe_smul₂, ← add_smul]
    congr 1
    exact ext' (by simp) (by simp) (by simp))
  zero_smul m := Subtype.ext (zero_smul (Tri S X R) (m : M))

variable (S X R M)

/-- The triple of a module. -/
def toDatum : Datum S X R (corner₁ S X R M) (corner₂ S X R M) where
  φ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun m => ⟨_, smul_mem_corner₂ (S := S) x (0 : R) m.1⟩)
      (fun m n => Subtype.ext (smul_add (⟨0, x, 0⟩ : Tri S X R) (m : M) (n : M))))
    (fun x y => AddMonoidHom.ext fun m => Subtype.ext (by
      change (⟨0, x + y, 0⟩ : Tri S X R) • (m : M)
        = (⟨0, x, 0⟩ : Tri S X R) • (m : M) + (⟨0, y, 0⟩ : Tri S X R) • (m : M)
      rw [← add_smul]
      congr 1
      exact ext' (by simp) (by simp) (by simp)))
  balanced s x m := Subtype.ext (by
    change (⟨0, MulOpposite.op s • x, 0⟩ : Tri S X R) • (m : M)
      = (⟨0, x, 0⟩ : Tri S X R) • (⟨s, 0, 0⟩ : Tri S X R) • (m : M)
    rw [← mul_smul]
    congr 1
    exact ext' (by simp) (by simp) (by simp))
  linear r x m := Subtype.ext (by
    change (⟨0, r • x, 0⟩ : Tri S X R) • (m : M)
      = (⟨0, 0, r⟩ : Tri S X R) • (⟨0, x, 0⟩ : Tri S X R) • (m : M)
    rw [← mul_smul]
    congr 1
    exact ext' (by simp) (by simp) (by simp))

theorem coe_toDatum_φ (x : X) (m : corner₁ S X R M) :
    (((toDatum S X R M).φ x m : corner₂ S X R M) : M) = (⟨0, x, 0⟩ : Tri S X R) • (m : M) := rfl

/-- Every module is the module of its triple. -/
def equivMod : M ≃ₗ[Tri S X R] (toDatum S X R M).Mod where
  toFun m := (⟨_, smul_mem_corner₁ (X := X) (R := R) (1 : S) m⟩,
    ⟨_, smul_mem_corner₂ (S := S) (0 : X) (1 : R) m⟩)
  map_add' m n := Prod.ext (Subtype.ext (smul_add (e₁ : Tri S X R) m n))
    (Subtype.ext (smul_add (e₂ : Tri S X R) m n))
  map_smul' a m := Prod.ext
    (Subtype.ext (by
      change (e₁ : Tri S X R) • a • m = (⟨a.s, 0, 0⟩ : Tri S X R) • (e₁ : Tri S X R) • m
      rw [← mul_smul, ← mul_smul]
      congr 1
      exact ext' (by simp [e₁]) (by simp [e₁]) (by simp [e₁])))
    (Subtype.ext (by
      change (e₂ : Tri S X R) • a • m = (⟨0, a.x, 0⟩ : Tri S X R) • (e₁ : Tri S X R) • m
        + (⟨0, 0, a.r⟩ : Tri S X R) • (e₂ : Tri S X R) • m
      rw [← mul_smul, ← mul_smul, ← mul_smul, ← add_smul]
      congr 1
      exact ext' (by simp [e₁, e₂]) (by simp [e₁, e₂]) (by simp [e₁, e₂])))
  invFun p := (p.1 : M) + (p.2 : M)
  left_inv m := by
    change (e₁ : Tri S X R) • m + (e₂ : Tri S X R) • m = m
    rw [← add_smul, e₁_add_e₂, one_smul]
  right_inv p := by
    have h₁ : (e₁ : Tri S X R) • (p.1 : M) = p.1 := p.1.2
    have h₂ : (e₂ : Tri S X R) • (p.2 : M) = p.2 := p.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (e₁ : Tri S X R) • ((p.1 : M) + (p.2 : M)) = p.1
      rw [smul_add, h₁, ← h₂, ← mul_smul, e₁_mul_e₂, zero_smul, add_zero]
    · change (e₂ : Tri S X R) • ((p.1 : M) + (p.2 : M)) = p.2
      rw [smul_add, h₂, ← h₁, ← mul_smul, e₂_mul_e₁, zero_smul, zero_add]

end ToTriple

end Helper10



namespace Helper11

open Helper8 Helper8.Tri CategoryTheory

section Proj

variable {S X R : Type} [Ring S] [Ring R] [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]
  [SMulCommClass R Sᵐᵒᵖ X]

/-- Projection to the S corner. -/
def πS : Tri S X R →+* S where
  toFun a := a.s
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Projection to the R corner. -/
def πR : Tri S X R →+* R where
  toFun a := a.r
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem πS_apply (a : Tri S X R) : πS a = a.s := rfl
@[simp] theorem πR_apply (a : Tri S X R) : πR a = a.r := rfl

theorem πS_surjective : Function.Surjective (πS : Tri S X R →+* S) := fun s => ⟨⟨s, 0, 0⟩, rfl⟩
theorem πR_surjective : Function.Surjective (πR : Tri S X R →+* R) := fun r => ⟨⟨0, 0, r⟩, rfl⟩

end Proj

/-- A copy of S, on which Tri S X R acts through πS. -/
def ModS (S : Type) : Type := S
/-- A copy of R, on which Tri S X R acts through πR. -/
def ModR (R : Type) : Type := R

instance (S : Type) [Ring S] : AddCommGroup (ModS S) := inferInstanceAs (AddCommGroup S)
instance (R : Type) [Ring R] : AddCommGroup (ModR R) := inferInstanceAs (AddCommGroup R)

section Simple

variable {S X R : Type} [DivisionRing S] [DivisionRing R] [AddCommGroup X] [Module R X]
  [Module Sᵐᵒᵖ X] [SMulCommClass R Sᵐᵒᵖ X]

instance : Module (Tri S X R) (ModS S) := Module.compHom S (πS : Tri S X R →+* S)
instance : Module (Tri S X R) (ModR R) := Module.compHom R (πR : Tri S X R →+* R)

theorem smul_modS (a : Tri S X R) (c : ModS S) : a • c = (a.s * (show S from c) : S) := rfl
theorem smul_modR (a : Tri S X R) (c : ModR R) : a • c = (a.r * (show R from c) : R) := rfl

instance isSimple_modS : IsSimpleModule (Tri S X R) (ModS S) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨inferInstanceAs (Nontrivial S), fun c hc d => ⟨⟨(show S from d) * (show S from c)⁻¹, 0, 0⟩, ?_⟩⟩
  exact inv_mul_cancel_right₀ (G₀ := S) hc d

instance isSimple_modR : IsSimpleModule (Tri S X R) (ModR R) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨inferInstanceAs (Nontrivial R), fun c hc d => ⟨⟨0, 0, (show R from d) * (show R from c)⁻¹⟩, ?_⟩⟩
  exact inv_mul_cancel_right₀ (G₀ := R) hc d

theorem e₁_smul_modS (c : ModS S) : (e₁ : Tri S X R) • c = c := one_mul (M := S) c
theorem e₁_smul_modR (c : ModR R) : (e₁ : Tri S X R) • c = 0 := zero_mul (M₀ := R) c

theorem not_iso : IsEmpty (ModS S ≃ₗ[Tri S X R] ModR R) := by
  refine ⟨fun f => one_ne_zero (α := S) ?_⟩
  have h : f ((e₁ : Tri S X R) • (show ModS S from (1 : S))) = 0 := by
    rw [map_smul, e₁_smul_modR]
  rw [e₁_smul_modS] at h
  exact f.map_eq_zero_iff.mp h

variable {M : Type} [AddCommGroup M] [Module (Tri S X R) M]

/-- The map from the R corner module picked out by m. -/
def fromR (m : M) : ModR R →ₗ[Tri S X R] M where
  toFun c := (⟨0, 0, c⟩ : Tri S X R) • m
  map_add' c d := by
    rw [← add_smul]
    exact congrArg (· • m) (ext' (add_zero 0).symm (add_zero 0).symm rfl)
  map_smul' a c := by
    rw [RingHom.id_apply, ← mul_smul]
    exact congrArg (· • m) (ext' (by simp) (by simp) rfl)

/-- The map from the S corner module picked out by m, when e₂ kills the module. -/
def fromS (h : ∀ m : M, (e₂ : Tri S X R) • m = 0) (m : M) : ModS S →ₗ[Tri S X R] M where
  toFun c := (⟨c, 0, 0⟩ : Tri S X R) • m
  map_add' c d := by
    rw [← add_smul]
    exact congrArg (· • m) (ext' rfl (add_zero 0).symm (add_zero 0).symm)
  map_smul' a c := by
    have hx : (⟨0, MulOpposite.op (show S from c) • a.x, 0⟩ : Tri S X R) • m = 0 := by
      rw [← h ((⟨0, MulOpposite.op (show S from c) • a.x, 0⟩ : Tri S X R) • m), ← mul_smul]
      exact congrArg (· • m) (ext' (by simp [e₂]) (by simp [e₂]) (by simp [e₂]))
    rw [RingHom.id_apply, ← mul_smul, ← add_zero ((⟨a • c, 0, 0⟩ : Tri S X R) • m), ← hx,
      ← add_smul]
    exact congrArg (· • m) (ext' (add_zero (M := S) _) (by simp) (by simp))

/-- Every simple module is one of the two. -/
theorem simple_cases [IsSimpleModule (Tri S X R) M] :
    Nonempty (M ≃ₗ[Tri S X R] ModS S) ∨ Nonempty (M ≃ₗ[Tri S X R] ModR R) := by
  by_cases h : ∀ m : M, (e₂ : Tri S X R) • m = 0
  · left
    have := IsSimpleModule.nontrivial (Tri S X R) M
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hf : fromS h m ≠ 0 := fun h0 => hm (by
      have h1 : (e₁ : Tri S X R) • m = 0 := LinearMap.congr_fun h0 (show ModS S from (1 : S))
      rw [← one_smul (Tri S X R) m, ← e₁_add_e₂, add_smul, h1, h m, add_zero])
    exact ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hf)).symm⟩
  · right
    push Not at h
    obtain ⟨m, hm⟩ := h
    have hf : (fromR m : ModR R →ₗ[Tri S X R] M) ≠ 0 := fun h0 =>
      hm (LinearMap.congr_fun h0 (show ModR R from (1 : R)))
    exact ⟨(LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hf)).symm⟩

variable (S X R) in
/-- A triangular ring over two division rings has exactly two simple modules. -/
theorem hasNSimples_tri : OMA.S_mo_264844.HasNSimples (Tri S X R) 2 := by
  refine ⟨![ModuleCat.of _ (ModS S), ModuleCat.of _ (ModR R)], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isSimple_modS
    · exact isSimple_modR
  · intro i j hij
    obtain ⟨f⟩ := hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (not_iso.false (Iso.toLinearEquiv f)).elim
    · exact (not_iso.false (Iso.toLinearEquiv f).symm).elim
    · rfl
  · intro M hM
    rcases simple_cases (S := S) (X := X) (R := R) (M := M) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact ⟨0, ⟨f.toModuleIso⟩⟩
    · exact ⟨1, ⟨f.toModuleIso⟩⟩

end Simple

section Field

variable (K : Type) [Field K]

/-- The 2x2 lower triangular matrices over a field have exactly two simple modules. -/
theorem hasNSimples_triK : OMA.S_mo_264844.HasNSimples (Tri K K K) 2 := hasNSimples_tri K K K

end Field

end Helper11

namespace Helper13

open Helper8 Helper8.Tri Helper11 CategoryTheory

section Pull

variable {A B : Type} [Ring A] [Ring B]

/-- A copy of N, on which A acts through f. -/
def Pull (_f : A →+* B) (N : Type) : Type := N

variable (f : A →+* B)

instance (N : Type) [AddCommGroup N] : AddCommGroup (Pull f N) := inferInstanceAs (AddCommGroup N)
instance (N : Type) [AddCommGroup N] [Module B N] : Module A (Pull f N) := Module.compHom N f

variable {N N' : Type} [AddCommGroup N] [Module B N] [AddCommGroup N'] [Module B N']

theorem smul_pull (a : A) (x : Pull f N) : a • x = (f a • (show N from x) : N) := rfl

/-- The identity, semilinear over f. -/
def pullId : Pull f N →ₛₗ[f] N where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {f}

theorem isSimple_pull (hf : Function.Surjective f) :
    IsSimpleModule A (Pull f N) ↔ IsSimpleModule B N :=
  haveI : RingHomSurjective f := ⟨hf⟩
  LinearMap.isSimpleModule_iff_of_bijective (pullId f) Function.bijective_id

/-- Isomorphic modules have isomorphic pullbacks. -/
def pullCongr (g : N ≃ₗ[B] N') : Pull f N ≃ₗ[A] Pull f N' :=
  { g.toAddEquiv with map_smul' := fun a x => g.map_smul (f a) x }

/-- Along a surjection, modules with isomorphic pullbacks are isomorphic. -/
def ofPull (hf : Function.Surjective f) (g : Pull f N ≃ₗ[A] Pull f N') : N ≃ₗ[B] N' :=
  { g.toAddEquiv with
    map_smul' := fun b x => by
      obtain ⟨a, rfl⟩ := hf b
      exact g.map_smul a x }

variable {M : Type} [AddCommGroup M] [Module A M]

/-- A module killed by the kernel of a surjection is a module over the target. -/
theorem exists_descend (hf : Function.Surjective f) (hk : ∀ a, f a = 0 → ∀ m : M, a • m = 0) :
    ∃ _ : Module B M, ∀ (a : A) (m : M), f a • m = a • m := by
  let _ : SMul B M := ⟨fun b m => Function.surjInv hf b • m⟩
  have hs : ∀ (a : A) (m : M), f a • m = a • m := fun a m => by
    rw [← sub_eq_zero]
    change Function.surjInv hf (f a) • m - a • m = 0
    rw [← sub_smul]
    exact hk _ (by rw [map_sub, Function.surjInv_eq hf, sub_self]) m
  exact ⟨Function.Surjective.moduleLeft f hf hs, hs⟩

/-- A simple module killed by the kernel of f is the pullback of a listed simple module. -/
theorem simple_descend (hf : Function.Surjective f) {n : ℕ} {T : Fin n → ModuleCat.{0} B}
    (hT : ∀ Y : ModuleCat.{0} B, IsSimpleModule B Y → ∃ i, Nonempty (Y ≅ T i))
    (hM : IsSimpleModule A M) (hk : ∀ a, f a = 0 → ∀ m : M, a • m = 0) :
    ∃ i, Nonempty (M ≃ₗ[A] Pull f (T i)) := by
  obtain ⟨inst, hs⟩ := exists_descend hf hk
  let e : M ≃ₗ[A] Pull f M :=
    { AddEquiv.refl M with map_smul' := fun a m => (hs a m).symm }
  obtain ⟨i, ⟨g⟩⟩ := hT (ModuleCat.of B M) ((isSimple_pull hf).mp (e.isSimpleModule_iff.mp hM))
  exact ⟨i, ⟨e.trans (pullCongr g.toLinearEquiv)⟩⟩

end Pull

section Count

variable {S X R : Type} [Ring S] [Ring R] [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]
  [SMulCommClass R Sᵐᵒᵖ X]

/-- Pullbacks from the two corners are never isomorphic. -/
theorem not_iso_pull {N P : Type} [AddCommGroup N] [Module S N] [Nontrivial N] [AddCommGroup P]
    [Module R P] :
    IsEmpty (Pull (πS : Tri S X R →+* S) N ≃ₗ[Tri S X R] Pull (πR : Tri S X R →+* R) P) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  let y : Pull (πS : Tri S X R →+* S) N := x
  have h1 : (e₁ : Tri S X R) • y = y := one_smul S x
  have h2 : (e₁ : Tri S X R) • g y = 0 := zero_smul R (show P from g y)
  rw [← map_smul, h1] at h2
  exact hx (g.map_eq_zero_iff.mp h2)

variable {M : Type} [AddCommGroup M] [Module (Tri S X R) M]

/-- A simple module is killed by the kernel of one of the two projections. -/
theorem simple_killed (hM : IsSimpleModule (Tri S X R) M) :
    (∀ a : Tri S X R, πS a = 0 → ∀ m : M, a • m = 0) ∨
      (∀ a : Tri S X R, πR a = 0 → ∀ m : M, a • m = 0) := by
  by_cases h : ∀ m : M, (e₂ : Tri S X R) • m = 0
  · left
    intro a ha m
    have ha' : a.s = 0 := ha
    have h1 : e₂ * a = a := ext' (by simp [e₂, ha']) (by simp [e₂]) (by simp [e₂])
    rw [← h1, mul_smul, h]
  · right
    push Not at h
    obtain ⟨m₀, hm₀⟩ := h
    have h2 : ∀ a : Tri S X R, e₂ * a * e₂ = a * e₂ := fun a =>
      ext' (by simp [e₂]) (by simp [e₂]) (by simp [e₂])
    let W : Submodule (Tri S X R) M :=
      { carrier := {m | (e₂ : Tri S X R) • m = m}
        add_mem' := fun {x y} hx hy => by
          change e₂ • (x + y) = x + y
          rw [smul_add, show e₂ • x = x from hx, show e₂ • y = y from hy]
        zero_mem' := smul_zero _
        smul_mem' := fun a x hx => by
          have hx' : (e₂ : Tri S X R) • x = x := hx
          change (e₂ : Tri S X R) • a • x = a • x
          rw [← hx', ← mul_smul, ← mul_smul, h2, mul_smul] }
    have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun hb => hm₀ (by
      have h3 : (e₂ : Tri S X R) • m₀ ∈ W := by
        change (e₂ : Tri S X R) • (e₂ : Tri S X R) • m₀ = (e₂ : Tri S X R) • m₀
        rw [← mul_smul, e₂_mul_e₂]
      rw [hb] at h3
      exact (Submodule.mem_bot _).mp h3)
    intro a ha m
    have ha' : a.r = 0 := ha
    have hm : (e₂ : Tri S X R) • m = m := (hW ▸ Submodule.mem_top : m ∈ W)
    have h4 : a * e₂ = 0 := ext' (by simp [e₂]) (by simp [e₂]) (by simp [e₂, ha'])
    rw [← hm, ← mul_smul, h4, zero_smul]

/-- The simple modules of a triangular ring are those of its two corners. -/
theorem hasNSimples_tri_add {n m : ℕ} (hS : OMA.S_mo_264844.HasNSimples S n)
    (hR : OMA.S_mo_264844.HasNSimples R m) :
    OMA.S_mo_264844.HasNSimples (Tri S X R) (n + m) := by
  obtain ⟨T, hT1, hT2, hT3⟩ := hS
  obtain ⟨U, hU1, hU2, hU3⟩ := hR
  have hnt : ∀ i, Nontrivial (T i) := fun i =>
    haveI := hT1 i
    IsSimpleModule.nontrivial S (T i)
  refine ⟨Fin.append (fun i => ModuleCat.of _ (Pull (πS : Tri S X R →+* S) (T i)))
    (fun j => ModuleCat.of _ (Pull (πR : Tri S X R →+* R) (U j))), ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (isSimple_pull (N := T i) πS_surjective).mpr (hT1 i)
    | right j =>
      rw [Fin.append_right]
      exact (isSimple_pull (N := U j) πR_surjective).mpr (hU1 j)
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left] at hij
        obtain ⟨g⟩ := hij
        exact congrArg _ (hT2 i j ⟨(ofPull (N := T i) (N' := T j) πS_surjective g.toLinearEquiv).toModuleIso⟩)
      | right j =>
        rw [Fin.append_left, Fin.append_right] at hij
        obtain ⟨g⟩ := hij
        have := hnt i
        exact ((not_iso_pull (N := T i) (P := U j)).false g.toLinearEquiv).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_right] at hij
        obtain ⟨g⟩ := hij
        have := hnt j
        exact ((not_iso_pull (N := T j) (P := U i)).false g.toLinearEquiv.symm).elim
      | right j =>
        rw [Fin.append_right, Fin.append_right] at hij
        obtain ⟨g⟩ := hij
        exact congrArg _ (hU2 i j ⟨(ofPull (N := U i) (N' := U j) πR_surjective g.toLinearEquiv).toModuleIso⟩)
  · intro Y hY
    rcases simple_killed hY with hk | hk
    · obtain ⟨i, ⟨g⟩⟩ := simple_descend πS_surjective hT3 hY hk
      refine ⟨Fin.castAdd m i, ?_⟩
      rw [Fin.append_left]
      exact ⟨g.toModuleIso⟩
    · obtain ⟨j, ⟨g⟩⟩ := simple_descend πR_surjective hU3 hY hk
      refine ⟨Fin.natAdd n j, ?_⟩
      rw [Fin.append_right]
      exact ⟨g.toModuleIso⟩

end Count

end Helper13



namespace Helper16

open Helper8 Helper8.Tri Helper10 CategoryTheory

section Restrict

variable {A B : Type} [Ring A] [Ring B] (f : A →+* B)

/-- Restriction of scalars keeps exactness, over any rings. -/
theorem restrictScalars_map_exact (T : ShortComplex (ModuleCat.{0} B)) (h : T.Exact) :
    (T.map (ModuleCat.restrictScalars.{0} f)).Exact := by
  rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  exact h

theorem restrictScalars_finiteLimits :
    Limits.PreservesFiniteLimits (ModuleCat.restrictScalars.{0} f) := by
  have := ((CategoryTheory.Functor.exact_tfae (ModuleCat.restrictScalars.{0} f)).out 1 3).mp (restrictScalars_map_exact f)
  exact this.1

theorem restrictScalars_finiteColimits :
    Limits.PreservesFiniteColimits (ModuleCat.restrictScalars.{0} f) := by
  have := ((CategoryTheory.Functor.exact_tfae (ModuleCat.restrictScalars.{0} f)).out 1 3).mp (restrictScalars_map_exact f)
  exact this.2

end Restrict

section Proj

variable (S X R : Type) [Ring S] [Ring R] [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]
  [SMulCommClass R Sᵐᵒᵖ X]

/-- Projection to the S corner. -/
def πS : Tri S X R →+* S where
  toFun a := a.s
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Projection to the R corner. -/
def πR : Tri S X R →+* R where
  toFun a := a.r
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem πS_apply (a : Tri S X R) : πS S X R a = a.s := rfl
@[simp] theorem πR_apply (a : Tri S X R) : πR S X R a = a.r := rfl

/-- S-modules as Tri-modules. -/
noncomputable def resS : ModuleCat.{0} S ⥤ ModuleCat.{0} (Tri S X R) := ModuleCat.restrictScalars (πS S X R)

/-- R-modules as Tri-modules. -/
noncomputable def resR : ModuleCat.{0} R ⥤ ModuleCat.{0} (Tri S X R) := ModuleCat.restrictScalars (πR S X R)

instance : (resS S X R).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars (πS S X R)).Additive
instance : (resR S X R).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars (πR S X R)).Additive
instance : Limits.PreservesFiniteLimits (resS S X R) := restrictScalars_finiteLimits (πS S X R)
instance : Limits.PreservesFiniteLimits (resR S X R) := restrictScalars_finiteLimits (πR S X R)
instance : Limits.PreservesFiniteColimits (resS S X R) := restrictScalars_finiteColimits (πS S X R)
instance : Limits.PreservesFiniteColimits (resR S X R) := restrictScalars_finiteColimits (πR S X R)

end Proj

section Corner

variable (S X R : Type) [Ring S] [Ring R] [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]
  [SMulCommClass R Sᵐᵒᵖ X]

section Maps

variable {M N : Type} [AddCommGroup M] [Module (Tri S X R) M] [AddCommGroup N]
  [Module (Tri S X R) N]

/-- A Tri-linear map on the first components. -/
def cornerMap₁ (f : M →ₗ[Tri S X R] N) : corner₁ S X R M →ₗ[S] corner₁ S X R N where
  toFun m := ⟨f m.1, mem_corner₁.2 (by rw [← map_smul, mem_corner₁.1 m.2])⟩
  map_add' m n := Subtype.ext (map_add f m.1 n.1)
  map_smul' s m := Subtype.ext (map_smul f (⟨s, 0, 0⟩ : Tri S X R) m.1)

/-- A Tri-linear map on the second components. -/
def cornerMap₂ (f : M →ₗ[Tri S X R] N) : corner₂ S X R M →ₗ[R] corner₂ S X R N where
  toFun m := ⟨f m.1, mem_corner₂.2 (by rw [← map_smul, mem_corner₂.1 m.2])⟩
  map_add' m n := Subtype.ext (map_add f m.1 n.1)
  map_smul' r m := Subtype.ext (map_smul f (⟨0, 0, r⟩ : Tri S X R) m.1)

end Maps

/-- The first corner as a functor. -/
def cornerFunctor₁ : ModuleCat.{0} (Tri S X R) ⥤ ModuleCat.{0} S where
  obj M := ModuleCat.of S (corner₁ S X R M)
  map f := ModuleCat.ofHom (cornerMap₁ S X R f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The second corner as a functor. -/
def cornerFunctor₂ : ModuleCat.{0} (Tri S X R) ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (corner₂ S X R M)
  map f := ModuleCat.ofHom (cornerMap₂ S X R f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (cornerFunctor₁ S X R).Additive where
  map_add := rfl
instance : (cornerFunctor₂ S X R).Additive where
  map_add := rfl

theorem cornerFunctor₁_map_exact (T : ShortComplex (ModuleCat.{0} (Tri S X R))) (h : T.Exact) :
    (T.map (cornerFunctor₁ S X R)).Exact := by
  rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  intro (y : corner₁ S X R T.X₂)
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h y.1).1 (congrArg Subtype.val hy)
    refine ⟨(⟨_, smul_mem_corner₁ (1 : S) x⟩ : corner₁ S X R T.X₁), Subtype.ext ?_⟩
    change T.f.hom ((e₁ : Tri S X R) • x) = y.1
    rw [map_smul]
    exact (congrArg ((e₁ : Tri S X R) • ·) hx).trans y.2
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((h _).2 ⟨(show corner₁ S X R T.X₁ from x).1, rfl⟩)

theorem cornerFunctor₂_map_exact (T : ShortComplex (ModuleCat.{0} (Tri S X R))) (h : T.Exact) :
    (T.map (cornerFunctor₂ S X R)).Exact := by
  rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  intro (y : corner₂ S X R T.X₂)
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h y.1).1 (congrArg Subtype.val hy)
    refine ⟨(⟨_, smul_mem_corner₂ (0 : X) (1 : R) x⟩ : corner₂ S X R T.X₁), Subtype.ext ?_⟩
    change T.f.hom ((e₂ : Tri S X R) • x) = y.1
    rw [map_smul]
    exact (congrArg ((e₂ : Tri S X R) • ·) hx).trans y.2
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((h _).2 ⟨(show corner₂ S X R T.X₁ from x).1, rfl⟩)

instance : Limits.PreservesFiniteLimits (cornerFunctor₁ S X R) := by
  have := ((CategoryTheory.Functor.exact_tfae (cornerFunctor₁ S X R)).out 1 3).mp (cornerFunctor₁_map_exact S X R)
  exact this.1
instance : Limits.PreservesFiniteColimits (cornerFunctor₁ S X R) := by
  have := ((CategoryTheory.Functor.exact_tfae (cornerFunctor₁ S X R)).out 1 3).mp (cornerFunctor₁_map_exact S X R)
  exact this.2
instance : Limits.PreservesFiniteLimits (cornerFunctor₂ S X R) := by
  have := ((CategoryTheory.Functor.exact_tfae (cornerFunctor₂ S X R)).out 1 3).mp (cornerFunctor₂_map_exact S X R)
  exact this.1
instance : Limits.PreservesFiniteColimits (cornerFunctor₂ S X R) := by
  have := ((CategoryTheory.Functor.exact_tfae (cornerFunctor₂ S X R)).out 1 3).mp (cornerFunctor₂_map_exact S X R)
  exact this.2

end Corner

end Helper16



namespace Helper18

open Helper8 Helper8.Tri Helper10 Helper16 CategoryTheory

variable (S X R : Type) [Ring S] [Ring R] [AddCommGroup X] [Module R X] [Module Sᵐᵒᵖ X]
  [SMulCommClass R Sᵐᵒᵖ X]

theorem resS_smul (V : ModuleCat.{0} S) (a : Tri S X R) (v : V) :
    (a • (show (resS S X R).obj V from v) : (resS S X R).obj V) = (a.s • v : V) := rfl

theorem resR_smul (N : ModuleCat.{0} R) (a : Tri S X R) (n : N) :
    (a • (show (resR S X R).obj N from n) : (resR S X R).obj N) = (a.r • n : N) := rfl

theorem isZero_resR_corner₁ (N : ModuleCat.{0} R) :
    Limits.IsZero ((resR S X R ⋙ cornerFunctor₁ S X R).obj N) := by
  have h : ∀ m : corner₁ S X R ((resR S X R).obj N), m = 0 := fun m =>
    Subtype.ext (m.2.symm.trans (zero_smul R (show N from m.1)))
  have : Subsingleton ((resR S X R ⋙ cornerFunctor₁ S X R).obj N) :=
    ⟨fun a b => (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem isZero_resS_corner₂ (V : ModuleCat.{0} S) :
    Limits.IsZero ((resS S X R ⋙ cornerFunctor₂ S X R).obj V) := by
  have h : ∀ m : corner₂ S X R ((resS S X R).obj V), m = 0 := fun m =>
    Subtype.ext (m.2.symm.trans (zero_smul S (show V from m.1)))
  have : Subsingleton ((resS S X R ⋙ cornerFunctor₂ S X R).obj V) :=
    ⟨fun a b => (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The first corner of a restricted S-module is everything. -/
def resSCornerEquiv (V : ModuleCat.{0} S) : corner₁ S X R ((resS S X R).obj V) ≃ₗ[S] V where
  toFun m := m.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, one_smul S v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The second corner of a restricted R-module is everything. -/
def resRCornerEquiv (N : ModuleCat.{0} R) : corner₂ S X R ((resR S X R).obj N) ≃ₗ[R] N where
  toFun m := m.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun n := ⟨n, one_smul R n⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restriction from S followed by the first corner is the identity. -/
noncomputable def resSCornerIso : resS S X R ⋙ cornerFunctor₁ S X R ≅ 𝟭 (ModuleCat.{0} S) :=
  NatIso.ofComponents (fun V => (resSCornerEquiv S X R V).toModuleIso) (fun _ => rfl)

/-- Restriction from R followed by the second corner is the identity. -/
noncomputable def resRCornerIso : resR S X R ⋙ cornerFunctor₂ S X R ≅ 𝟭 (ModuleCat.{0} R) :=
  NatIso.ofComponents (fun N => (resRCornerEquiv S X R N).toModuleIso) (fun _ => rfl)

end Helper18

end PartTri
section PartLocal

namespace Helper17

open CategoryTheory OMA.S_mo_264844

/-- A (possibly noncommutative) local ring has only one maximal left ideal. -/
theorem maximal_unique (R : Type) [Ring R] [IsLocalRing R] (I J : Ideal R)
    (hI : I.IsMaximal) (hJ : J.IsMaximal) : I = J := by
  by_contra hne
  have htop : I ⊔ J = ⊤ := hI.coprime_of_ne hJ hne
  have h1 : (1 : R) ∈ I ⊔ J := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with h | h
  · exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I ha h)
  · exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J hb h)

/-- Every simple module over a local ring is the quotient by any given maximal left ideal. -/
theorem simple_equiv_quot (R : Type) [Ring R] [IsLocalRing R] (I : Ideal R) (hI : I.IsMaximal)
    (M : Type) [AddCommGroup M] [Module R M] (hM : IsSimpleModule R M) :
    Nonempty (M ≃ₗ[R] R ⧸ I) := by
  obtain ⟨J, hJ, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hM
  obtain rfl := maximal_unique R I J hI hJ
  exact ⟨e⟩

/-- Item 2, for every local ring, commutative or not. -/
theorem hasNSimples_local (R : Type) [Ring R] [IsLocalRing R] : HasNSimples R 1 := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  refine ⟨fun _ => ModuleCat.of R (R ⧸ I),
    fun _ => isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI),
    fun i j _ => Subsingleton.elim i j, fun X hX => ⟨0, ?_⟩⟩
  obtain ⟨e⟩ := simple_equiv_quot R I hI X hX
  exact ⟨e.toModuleIso⟩

/-- Every simple module over a commutative local ring is the residue field. -/
theorem simple_equiv_residue (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] (hM : IsSimpleModule R M) :
    Nonempty (M ≃ₗ[R] R ⧸ IsLocalRing.maximalIdeal R) :=
  simple_equiv_quot R _ (IsLocalRing.maximalIdeal.isMaximal R) M hM

/-- Every simple module over a field is the field itself. -/
theorem simple_equiv_field (K : Type) [Field K]
    (M : Type) [AddCommGroup M] [Module K M] (hM : IsSimpleModule K M) :
    Nonempty (M ≃ₗ[K] K) := by
  have := hM.nontrivial
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton K M m)
    ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton K hm),
      IsSimpleModule.toSpanSingleton_surjective K hm⟩).symm⟩

/-- Item 1. -/
theorem hasNSimples_field (K : Type) [Field K] : HasNSimples K 1 := by
  refine ⟨fun _ => ModuleCat.of K K, fun _ => inferInstanceAs (IsSimpleModule K K),
    fun i j _ => Subsingleton.elim i j, fun X hX => ⟨0, ?_⟩⟩
  obtain ⟨e⟩ := simple_equiv_field K X hX
  exact ⟨e.toModuleIso⟩

end Helper17

end PartLocal


section PartExt

namespace ExtData

open Finset BigOperators

/-- Sign of wedging two subsets `A` and `B` of `Fin m`: `0` if they overlap,
otherwise `(-1)^#{ (a, b) ∈ A × B | b < a }`. -/
def extSign {m : ℕ} (A B : Finset (Fin m)) : ℚ :=
  if Disjoint A B then
    (-1 : ℚ) ^ ((A ×ˢ B).filter (fun p => p.2 < p.1)).card
  else 0

lemma extSign_empty_left {m : ℕ} (B : Finset (Fin m)) : extSign ∅ B = 1 := by
  simp [extSign]

lemma extSign_empty_right {m : ℕ} (A : Finset (Fin m)) : extSign A ∅ = 1 := by
  simp [extSign]

lemma extSign_of_not_disjoint {m : ℕ} {A B : Finset (Fin m)} (h : ¬ Disjoint A B) :
    extSign A B = 0 := by
  simp [extSign, h]

lemma extSign_ne_zero {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B) :
    extSign A B ≠ 0 := by
  simp [extSign, h]

lemma extSign_sq {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B) :
    extSign A B * extSign A B = 1 := by
  simp only [extSign, h, ite_true, ← mul_pow]
  norm_num

/-- Associativity of the exterior sign on pairwise disjoint subsets. -/
lemma extSign_assoc {m : ℕ} {A B C : Finset (Fin m)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    extSign A B * extSign (A ∪ B) C = extSign B C * extSign A (B ∪ C) := by
  have h1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have h2 : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨hAB, hAC⟩
  simp only [extSign, hAB, hBC, h1, h2, ite_true, ← pow_add]
  congr 1
  have hL : ((A ∪ B) ×ˢ C).filter (fun p => p.2 < p.1) =
      (A ×ˢ C).filter (fun p => p.2 < p.1) ∪ (B ×ˢ C).filter (fun p => p.2 < p.1) := by
    ext ⟨x, y⟩; simp [or_and_right]
  have hR : (A ×ˢ (B ∪ C)).filter (fun p => p.2 < p.1) =
      (A ×ˢ B).filter (fun p => p.2 < p.1) ∪ (A ×ˢ C).filter (fun p => p.2 < p.1) := by
    ext ⟨x, y⟩; simp [or_and_right, and_or_left]
  have hdL : Disjoint ((A ×ˢ C).filter (fun p => p.2 < p.1))
      ((B ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hx hy
    simp only [mem_filter, mem_product] at hx hy
    exact Finset.disjoint_left.1 hAB hx.1.1 hy.1.1
  have hdR : Disjoint ((A ×ˢ B).filter (fun p => p.2 < p.1))
      ((A ×ˢ C).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hx hy
    simp only [mem_filter, mem_product] at hx hy
    exact Finset.disjoint_left.1 hBC hx.1.2 hy.1.2
  rw [hL, hR, Finset.card_union_of_disjoint hdL, Finset.card_union_of_disjoint hdR]
  omega

/-- Graded commutativity of the exterior sign on disjoint subsets. -/
lemma extSign_comm {m : ℕ} {A B : Finset (Fin m)} (hAB : Disjoint A B) :
    extSign B A = (-1 : ℚ) ^ (A.card * B.card) * extSign A B := by
  have hBA : Disjoint B A := hAB.symm
  simp only [extSign, hAB, hBA, ite_true, ← pow_add]
  have hswap : ((B ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ((A ×ˢ B).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨b, a⟩ h; simp only [mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨b1, a1⟩ _ ⟨b2, a2⟩ _ h; cases h; rfl
    · intro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩
      simp only [mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  have hpart : ((A ×ˢ B).filter (fun p => p.1 < p.2)).card +
      ((A ×ˢ B).filter (fun p => p.2 < p.1)).card = A.card * B.card := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : (A ×ˢ B).filter (fun p => p.1 < p.2) ∪
          (A ×ˢ B).filter (fun p => p.2 < p.1) = A ×ˢ B := by
        ext ⟨a, b⟩
        simp only [mem_union, mem_filter, mem_product]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ⟨ha, hb⟩
          have hne : a ≠ b := fun heq => Finset.disjoint_left.1 hAB ha (heq ▸ hb)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
          · exact Or.inr ⟨⟨ha, hb⟩, hgt⟩
      rw [hu, Finset.card_product]
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
  have hsum : ((B ×ˢ A).filter (fun p => p.2 < p.1)).card +
      ((A ×ˢ B).filter (fun p => p.2 < p.1)).card = A.card * B.card := by
    rw [hswap]; exact hpart
  set c1 := ((B ×ˢ A).filter (fun p => p.2 < p.1)).card
  set c2 := ((A ×ˢ B).filter (fun p => p.2 < p.1)).card
  have h2 : A.card * B.card + c2 = c1 + 2 * c2 := by omega
  rw [h2, pow_add, pow_mul]
  norm_num

/-- Exterior algebra on `m` generators over `ℚ`, realized as functions `Finset (Fin m) → ℚ`. -/
def ExtAlg (m : ℕ) : Type := Finset (Fin m) → ℚ

namespace ExtAlg

variable {m : ℕ}

instance : AddCommGroup (ExtAlg m) := inferInstanceAs (AddCommGroup (Finset (Fin m) → ℚ))
instance : Module ℚ (ExtAlg m) := inferInstanceAs (Module ℚ (Finset (Fin m) → ℚ))
instance : FiniteDimensional ℚ (ExtAlg m) :=
  inferInstanceAs (FiniteDimensional ℚ (Finset (Fin m) → ℚ))

lemma ext {x y : ExtAlg m} (h : ∀ S, x S = y S) : x = y := funext h

@[simp] lemma zero_apply (S : Finset (Fin m)) : (0 : ExtAlg m) S = 0 := rfl
@[simp] lemma add_apply (x y : ExtAlg m) (S : Finset (Fin m)) : (x + y) S = x S + y S := rfl
@[simp] lemma sub_apply (x y : ExtAlg m) (S : Finset (Fin m)) : (x - y) S = x S - y S := rfl
@[simp] lemma neg_apply (x : ExtAlg m) (S : Finset (Fin m)) : (-x) S = -(x S) := rfl
@[simp] lemma smul_apply (q : ℚ) (x : ExtAlg m) (S : Finset (Fin m)) :
    (q • x) S = q * x S := rfl
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → ExtAlg m) (S : Finset (Fin m)) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := Finset.sum_apply S s f

/-- Standard basis element `e_S`. -/
def eb (S : Finset (Fin m)) : ExtAlg m := Pi.single S 1

lemma eb_apply (S T : Finset (Fin m)) : eb S T = if T = S then 1 else 0 := by
  simp [eb, Pi.single_apply]

/-- Exterior product on `ExtAlg m`. -/
def mul (x y : ExtAlg m) : ExtAlg m :=
  fun C => ∑ A ∈ C.powerset, extSign A (C \ A) * x A * y (C \ A)

instance : Mul (ExtAlg m) := ⟨mul⟩
instance : One (ExtAlg m) := ⟨eb ∅⟩

lemma mul_apply (x y : ExtAlg m) (C : Finset (Fin m)) :
    (x * y) C = ∑ A ∈ C.powerset, extSign A (C \ A) * x A * y (C \ A) := rfl

lemma one_apply (C : Finset (Fin m)) : (1 : ExtAlg m) C = if C = ∅ then 1 else 0 :=
  eb_apply ∅ C

lemma mul_apply_sum (x y : ExtAlg m) (C : Finset (Fin m)) :
    (x * y) C = ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
      if A ∪ B = C ∧ Disjoint A B then extSign A B * x A * y B else 0 := by
  rw [mul_apply]
  have h1 : ∀ A : Finset (Fin m),
      (∑ B : Finset (Fin m), if A ∪ B = C ∧ Disjoint A B then extSign A B * x A * y B else 0) =
      if A ⊆ C then extSign A (C \ A) * x A * y (C \ A) else 0 := by
    intro A
    by_cases hAC : A ⊆ C
    · rw [if_pos hAC]
      rw [Finset.sum_eq_single (C \ A)]
      · have hu : A ∪ (C \ A) = C := Finset.union_sdiff_of_subset hAC
        have hd : Disjoint A (C \ A) := Finset.disjoint_sdiff
        simp [hu, hd]
      · intro B _ hne
        rw [if_neg]
        rintro ⟨rfl, hd⟩
        exact hne (Finset.union_sdiff_cancel_left hd).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hAC]
      refine Finset.sum_eq_zero fun B _ => ?_
      rw [if_neg]
      rintro ⟨rfl, _⟩
      exact hAC Finset.subset_union_left
  simp_rw [h1]
  rw [← Finset.sum_filter]
  congr 1
  ext A; simp

lemma mul_assoc' (x y z : ExtAlg m) : (x * y) * z = x * (y * z) := by
  apply ext; intro D
  have hL : ((x * y) * z) D =
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m), ∑ C : Finset (Fin m),
        if A ∪ B ∪ C = D ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C then
          extSign A B * extSign (A ∪ B) C * x A * y B * z C
        else 0 := by
    rw [mul_apply_sum]
    simp_rw [mul_apply_sum]
    trans (∑ E : Finset (Fin m), ∑ C : Finset (Fin m), ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
      if (E ∪ C = D ∧ Disjoint E C) ∧ (A ∪ B = E ∧ Disjoint A B) then
        extSign A B * extSign E C * x A * y B * z C else 0)
    · refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun C _ => ?_
      by_cases hEC : E ∪ C = D ∧ Disjoint E C
      · simp only [hEC, true_and, ite_true, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
        split_ifs <;> ring
      · simp [hEC]
    · rw [Finset.sum_comm]
      trans (∑ C : Finset (Fin m), ∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
          ∑ E : Finset (Fin m),
            if (E ∪ C = D ∧ Disjoint E C) ∧ (A ∪ B = E ∧ Disjoint A B) then
              extSign A B * extSign E C * x A * y B * z C else 0)
      · refine Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => ?_
        rw [Finset.sum_eq_single (A ∪ B)]
        · by_cases h : A ∪ B ∪ C = D ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
          · have hd : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨h.2.2.1, h.2.2.2⟩
            simp [h.1, h.2.1, h.2.2.1, h.2.2.2, hd]
          · rw [if_neg h, if_neg]
            rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
            have h2' := Finset.disjoint_union_left.1 h2
            exact h ⟨h1, h3, h2'.1, h2'.2⟩
        · intro E _ hne
          rw [if_neg]
          rintro ⟨_, ⟨h1, _⟩⟩
          exact hne h1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (x * (y * z)) D =
      ∑ A : Finset (Fin m), ∑ B : Finset (Fin m), ∑ C : Finset (Fin m),
        if A ∪ B ∪ C = D ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C then
          extSign B C * extSign A (B ∪ C) * x A * y B * z C
        else 0 := by
    rw [mul_apply_sum]
    simp_rw [mul_apply_sum]
    trans (∑ A : Finset (Fin m), ∑ F : Finset (Fin m), ∑ B : Finset (Fin m), ∑ C : Finset (Fin m),
      if (A ∪ F = D ∧ Disjoint A F) ∧ (B ∪ C = F ∧ Disjoint B C) then
        extSign B C * extSign A F * x A * y B * z C else 0)
    · refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun F _ => ?_
      by_cases hAF : A ∪ F = D ∧ Disjoint A F
      · simp only [hAF, true_and, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun C _ => ?_
        split_ifs <;> ring
      · simp [hAF]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.sum_eq_single (B ∪ C)]
      · by_cases h : A ∪ B ∪ C = D ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
        · have hd : Disjoint A (B ∪ C) := Finset.disjoint_union_right.2 ⟨h.2.1, h.2.2.1⟩
          have hu : A ∪ (B ∪ C) = D := by rw [← Finset.union_assoc]; exact h.1
          simp [hu, h.1, h.2.1, h.2.2.1, h.2.2.2, hd]
        · rw [if_neg h, if_neg]
          rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
          have h2' := Finset.disjoint_union_right.1 h2
          exact h ⟨by rw [Finset.union_assoc]; exact h1, h2'.1, h2'.2, h3⟩
      · intro F _ hne
        rw [if_neg]
        rintro ⟨_, ⟨h1, _⟩⟩
        exact hne h1.symm
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    Finset.sum_congr rfl fun C _ => ?_
  split_ifs with h
  · rw [extSign_assoc h.2.1 h.2.2.1 h.2.2.2]
  · rfl

instance instRing : Ring (ExtAlg m) where
  mul := mul
  one := eb ∅
  mul_assoc := mul_assoc'
  one_mul x := by
    apply ext; intro C
    rw [mul_apply, Finset.sum_eq_single ∅]
    · simp [one_apply, extSign_empty_left]
    · intro A _ hne; simp [one_apply, hne]
    · intro h; exact absurd (Finset.empty_mem_powerset C) h
  mul_one x := by
    apply ext; intro C
    rw [mul_apply, Finset.sum_eq_single C]
    · simp [one_apply, extSign_empty_right]
    · intro A hA hne
      have hne' : C \ A ≠ ∅ := fun hemp =>
        hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hA) (Finset.sdiff_eq_empty_iff_subset.1 hemp))
      simp [one_apply, hne']
    · intro h; exact absurd (Finset.mem_powerset_self C) h
  left_distrib x y z := by
    apply ext; intro C
    simp only [mul_apply, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  right_distrib x y z := by
    apply ext; intro C
    simp only [mul_apply, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  zero_mul x := by apply ext; intro C; simp [mul_apply]
  mul_zero x := by apply ext; intro C; simp [mul_apply]

instance instAlgebra : Algebra ℚ (ExtAlg m) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun q => q • (1 : ExtAlg m)
      map_one' := one_smul ℚ _
      map_mul' := fun a b => by
        apply ext; intro C
        simp only [mul_apply, smul_apply, one_apply]
        by_cases hC : C = ∅
        · subst hC; simp [extSign_empty_left]
        · simp only [hC, ite_false, mul_zero]
          symm
          refine Finset.sum_eq_zero fun A _ => ?_
          by_cases hA0 : A = ∅
          · subst hA0; simp [hC]
          · simp [hA0]
      map_zero' := zero_smul ℚ _
      map_add' := fun a b => add_smul a b _ }
  commutes' q x := by
    apply ext; intro C
    simp only [mul_apply, smul_apply, one_apply]
    rw [Finset.sum_eq_single ∅, Finset.sum_eq_single C]
    · simp [extSign_empty_left, extSign_empty_right, mul_comm]
    · intro A hA hne
      have hne' : C \ A ≠ ∅ := fun hemp => hne
        (Finset.Subset.antisymm (Finset.mem_powerset.1 hA) (Finset.sdiff_eq_empty_iff_subset.1 hemp))
      simp [one_apply, hne']
    · intro h; exact absurd (Finset.mem_powerset_self C) h
    · intro A _ hne; simp [one_apply, hne]
    · intro h; exact absurd (Finset.empty_mem_powerset C) h
  smul_def' q x := by
    apply ext; intro C
    simp only [mul_apply, smul_apply]
    rw [Finset.sum_eq_single ∅]
    · simp [one_apply, extSign_empty_left]
    · intro A _ hne; simp [one_apply, hne]
    · intro h; exact absurd (Finset.empty_mem_powerset C) h

lemma eb_mul_eb (A B : Finset (Fin m)) :
    eb A * eb B = extSign A B • eb (A ∪ B) := by
  apply ext; intro C
  rw [mul_apply_sum]
  simp only [smul_apply, eb_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · by_cases hC : C = A ∪ B
      · subst hC
        by_cases hd : Disjoint A B
        · simp [hd]
        · simp [hd, extSign_of_not_disjoint hd]
      · have hne : ¬ (A ∪ B = C) := fun h => hC h.symm
        simp [hC, hne]
    · intro B' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro A' _ hne
    refine Finset.sum_eq_zero fun B' _ => ?_
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_eb_apply (x : ExtAlg m) (B C : Finset (Fin m)) :
    (x * eb B) C = if B ⊆ C then extSign (C \ B) B * x (C \ B) else 0 := by
  rw [mul_apply]
  by_cases hBC : B ⊆ C
  · rw [if_pos hBC]
    rw [Finset.sum_eq_single (C \ B)]
    · have hs : C \ (C \ B) = B := Finset.sdiff_sdiff_eq_self hBC
      simp [hs, eb_apply]
    · intro A hA hne
      have hne' : C \ A ≠ B := by
        intro heq
        have hAC : A ⊆ C := Finset.mem_powerset.1 hA
        have : C \ B = A := by rw [← heq, Finset.sdiff_sdiff_eq_self hAC]
        exact hne this.symm
      simp [eb_apply, hne']
    · intro h; exact absurd (Finset.mem_powerset.2 Finset.sdiff_subset) h
  · rw [if_neg hBC]
    refine Finset.sum_eq_zero fun A _ => ?_
    have hne : C \ A ≠ B := fun heq => hBC (heq ▸ Finset.sdiff_subset)
    simp [eb_apply, hne]

lemma eb_mul_apply (A : Finset (Fin m)) (y : ExtAlg m) (C : Finset (Fin m)) :
    (eb A * y) C = if A ⊆ C then extSign A (C \ A) * y (C \ A) else 0 := by
  rw [mul_apply]
  by_cases hAC : A ⊆ C
  · rw [if_pos hAC]
    rw [Finset.sum_eq_single A]
    · simp [eb_apply]
    · intro A' _ hne; simp [eb_apply, hne]
    · intro h; exact absurd (Finset.mem_powerset.2 hAC) h
  · rw [if_neg hAC]
    refine Finset.sum_eq_zero fun A' hA' => ?_
    have hne : A' ≠ A := fun heq => hAC (heq ▸ Finset.mem_powerset.1 hA')
    simp [eb_apply, hne]

lemma eq_sum_eb (x : ExtAlg m) : x = ∑ S : Finset (Fin m), x S • eb S := by
  apply ext; intro C
  simp only [sum_apply, smul_apply, eb_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single C]
  · simp
  · intro S _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Even-supported elements are central in `ExtAlg m`. -/
lemma mul_comm_of_even {x : ExtAlg m} (hx : ∀ S, ¬ Even S.card → x S = 0) (y : ExtAlg m) :
    x * y = y * x := by
  apply ext; intro C
  rw [mul_apply_sum, mul_apply_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases h : A ∪ B = C ∧ Disjoint A B
  · have h' : B ∪ A = C ∧ Disjoint B A := ⟨by rw [Finset.union_comm]; exact h.1, h.2.symm⟩
    rw [if_pos h, if_pos h']
    by_cases hBe : Even B.card
    · rw [extSign_comm h.2]
      obtain ⟨r, hr⟩ := hBe
      have hpow : (-1 : ℚ) ^ (A.card * B.card) = 1 := by
        rw [hr, show A.card * (r + r) = 2 * (A.card * r) by ring, pow_mul]
        norm_num
      rw [hpow, one_mul]; ring
    · rw [hx B hBe]; ring
  · have h' : ¬ (B ∪ A = C ∧ Disjoint B A) := fun ⟨h1, h2⟩ =>
      h ⟨by rw [Finset.union_comm]; exact h1, h2.symm⟩
    rw [if_neg h, if_neg h']

end ExtAlg

/-- Even-cardinality subsets of `Fin (2*k+1)`. -/
abbrev EvenSet (k : ℕ) := { S : Finset (Fin (2 * k + 1)) // Even S.card }
/-- Odd-cardinality subsets of `Fin (2*k+1)`. -/
abbrev OddSet (k : ℕ) := { S : Finset (Fin (2 * k + 1)) // Odd S.card }

/-- The commutative local algebra `R_k = Λ^even(ℚ^{2k+1})`. -/
def EvenExt (k : ℕ) : Type := EvenSet k → ℚ
/-- The odd exterior module `D_k = Λ^odd(ℚ^{2k+1}) ≅ D(R_k)`. -/
def OddExt (k : ℕ) : Type := OddSet k → ℚ

namespace EvenExt

variable {k : ℕ}

instance : AddCommGroup (EvenExt k) := inferInstanceAs (AddCommGroup (EvenSet k → ℚ))
instance : Module ℚ (EvenExt k) := inferInstanceAs (Module ℚ (EvenSet k → ℚ))
instance : FiniteDimensional ℚ (EvenExt k) :=
  inferInstanceAs (FiniteDimensional ℚ (EvenSet k → ℚ))

lemma ext {x y : EvenExt k} (h : ∀ S, x S = y S) : x = y := funext h

@[simp] lemma zero_apply (S : EvenSet k) : (0 : EvenExt k) S = 0 := rfl
@[simp] lemma add_apply (x y : EvenExt k) (S : EvenSet k) : (x + y) S = x S + y S := rfl
@[simp] lemma sub_apply (x y : EvenExt k) (S : EvenSet k) : (x - y) S = x S - y S := rfl
@[simp] lemma neg_apply (x : EvenExt k) (S : EvenSet k) : (-x) S = -(x S) := rfl
@[simp] lemma smul_apply (q : ℚ) (x : EvenExt k) (S : EvenSet k) :
    (q • x) S = q * x S := rfl
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → EvenExt k) (S : EvenSet k) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := Finset.sum_apply S s f

/-- Embedding `R_k ↪ ExtAlg (2*k+1)`. -/
def toExt (x : EvenExt k) : ExtAlg (2 * k + 1) :=
  fun S => if h : Even S.card then x ⟨S, h⟩ else 0

/-- Restriction `ExtAlg (2*k+1) → R_k`. -/
def ofExt (x : ExtAlg (2 * k + 1)) : EvenExt k := fun S => x S.1

@[simp] lemma ofExt_toExt (x : EvenExt k) : ofExt (toExt x) = x := by
  apply ext; intro S; simp [ofExt, toExt, S.2]

lemma toExt_apply_of_not_even (x : EvenExt k) {S : Finset (Fin (2 * k + 1))} (h : ¬ Even S.card) :
    toExt x S = 0 := by simp [toExt, h]

lemma toExt_add (x y : EvenExt k) : toExt (x + y) = toExt x + toExt y := by
  apply ExtAlg.ext; intro S; by_cases h : Even S.card <;> simp [toExt, h]

lemma toExt_smul (q : ℚ) (x : EvenExt k) : toExt (q • x) = q • toExt x := by
  apply ExtAlg.ext; intro S; by_cases h : Even S.card <;> simp [toExt, h]

lemma toExt_zero : toExt (0 : EvenExt k) = 0 := by
  apply ExtAlg.ext; intro S; simp [toExt]

lemma toExt_injective : Function.Injective (toExt (k := k)) :=
  Function.LeftInverse.injective ofExt_toExt

lemma mul_toExt_even (x y : EvenExt k) {C : Finset (Fin (2 * k + 1))} (hC : ¬ Even C.card) :
    (toExt x * toExt y) C = 0 := by
  rw [ExtAlg.mul_apply]
  refine Finset.sum_eq_zero fun A hA => ?_
  by_cases hAe : Even A.card
  · have hCA : ¬ Even (C \ A).card := by
      intro he
      have hcard : C.card = A.card + (C \ A).card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hA)
        omega
      exact hC (hcard ▸ hAe.add he)
    simp [toExt_apply_of_not_even y hCA]
  · simp [toExt_apply_of_not_even x hAe]

lemma toExt_ofExt_mul (x y : EvenExt k) :
    toExt (ofExt (toExt x * toExt y)) = toExt x * toExt y := by
  apply ExtAlg.ext; intro C
  by_cases hC : Even C.card
  · simp [toExt, ofExt, hC]
  · simp [toExt, hC, mul_toExt_even x y hC]

instance : Mul (EvenExt k) := ⟨fun x y => ofExt (toExt x * toExt y)⟩
instance : One (EvenExt k) := ⟨ofExt 1⟩

lemma toExt_one : toExt (1 : EvenExt k) = 1 := by
  apply ExtAlg.ext; intro C
  by_cases hC : Even C.card
  · simp only [toExt, hC, dite_true]; rfl
  · have hne : C ≠ ∅ := fun h => hC (by simp [h])
    simp [toExt, hC, ExtAlg.one_apply, hne]

lemma toExt_mul (x y : EvenExt k) : toExt (x * y) = toExt x * toExt y :=
  toExt_ofExt_mul x y

instance instCommRing : CommRing (EvenExt k) where
  mul := (· * ·)
  one := 1
  mul_assoc x y z := toExt_injective (by simp [toExt_mul, mul_assoc])
  one_mul x := toExt_injective (by simp [toExt_mul, toExt_one])
  mul_one x := toExt_injective (by simp [toExt_mul, toExt_one])
  left_distrib x y z := toExt_injective (by simp [toExt_mul, toExt_add, mul_add])
  right_distrib x y z := toExt_injective (by simp [toExt_mul, toExt_add, add_mul])
  zero_mul x := toExt_injective (by simp [toExt_mul, toExt_zero])
  mul_zero x := toExt_injective (by simp [toExt_mul, toExt_zero])
  mul_comm x y := toExt_injective (by
    rw [toExt_mul, toExt_mul]
    exact ExtAlg.mul_comm_of_even (fun S hS => toExt_apply_of_not_even x hS) (toExt y))

instance instAlgebra : Algebra ℚ (EvenExt k) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun q => q • (1 : EvenExt k)
      map_one' := one_smul ℚ _
      map_mul' := fun a b => toExt_injective (by
        rw [toExt_mul, toExt_smul, toExt_smul, toExt_smul, toExt_one, smul_mul_assoc,
          mul_smul_comm, mul_one, smul_smul])
      map_zero' := zero_smul ℚ _
      map_add' := fun a b => add_smul a b _ }
  commutes' _ _ := mul_comm _ _
  smul_def' q x := toExt_injective (by
    simp [toExt_mul, toExt_smul, toExt_one])

/-- Basis element of `EvenExt k` at an even subset `S`. -/
def eb (S : EvenSet k) : EvenExt k := Pi.single S 1

lemma eb_apply (S T : EvenSet k) : eb S T = if T = S then 1 else 0 := by
  simp [eb, Pi.single_apply]

lemma toExt_eb (S : EvenSet k) : toExt (eb S) = ExtAlg.eb S.1 := by
  apply ExtAlg.ext; intro T
  by_cases hT : Even T.card
  · simp only [toExt, hT, dite_true, eb_apply, ExtAlg.eb_apply]
    by_cases heq : T = S.1
    · subst heq; simp
    · have : (⟨T, hT⟩ : EvenSet k) ≠ S := fun h => heq (congrArg Subtype.val h)
      simp [heq, this]
  · have hne : T ≠ S.1 := fun h => hT (h ▸ S.2)
    simp [toExt, hT, ExtAlg.eb_apply, hne]

/-- The empty subset as an `EvenSet k`. -/
def emptySet : EvenSet k := ⟨∅, by simp⟩

lemma one_apply (S : EvenSet k) : (1 : EvenExt k) S = if S = emptySet then 1 else 0 := by
  change (1 : ExtAlg (2 * k + 1)) S.1 = _
  rw [ExtAlg.one_apply]
  by_cases h : S = emptySet
  · subst h; simp [emptySet]
  · have hne : S.1 ≠ ∅ := fun h0 => h (Subtype.ext h0)
    simp [h, hne]

lemma mul_apply (x y : EvenExt k) (C : EvenSet k) :
    (x * y) C = ∑ A ∈ C.1.powerset, extSign A (C.1 \ A) * toExt x A * toExt y (C.1 \ A) := rfl

/-- If `x` vanishes on subsets of size `< 2*a` and `y` vanishes on `< 2*b`,
then `x * y` vanishes on `< 2*(a + b)`. -/
lemma mul_vanish {x y : EvenExt k} {a b : ℕ}
    (hx : ∀ S : EvenSet k, S.1.card < 2 * a → x S = 0)
    (hy : ∀ S : EvenSet k, S.1.card < 2 * b → y S = 0) :
    ∀ S : EvenSet k, S.1.card < 2 * (a + b) → (x * y) S = 0 := by
  intro C hC
  rw [mul_apply]
  refine Finset.sum_eq_zero fun A hA => ?_
  by_cases hAe : Even A.card
  · by_cases hCAe : Even (C.1 \ A).card
    · have hcard : A.card + (C.1 \ A).card = C.1.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hA); omega
      by_cases h1 : A.card < 2 * a
      · simp [toExt, hAe, hx ⟨A, hAe⟩ h1]
      · have h2 : (C.1 \ A).card < 2 * b := by omega
        simp [toExt, hCAe, hy ⟨C.1 \ A, hCAe⟩ h2]
    · simp [toExt_apply_of_not_even y hCAe]
  · simp [toExt_apply_of_not_even x hAe]

/-- Any element with zero constant term satisfies `x^(k+1) = 0`. -/
lemma pow_eq_zero_of_empty_eq_zero {x : EvenExt k} (hx : x emptySet = 0) :
    x ^ (k + 1) = 0 := by
  have hstep : ∀ n : ℕ, ∀ S : EvenSet k, S.1.card < 2 * n → (x ^ n) S = 0 := by
    intro n
    induction n with
    | zero => intro S hS; omega
    | succ n ih =>
      rw [pow_succ]
      refine mul_vanish ih (fun S hS => ?_)
      have h0 : S.1.card = 0 := by
        obtain ⟨r, hr⟩ := S.2; omega
      have hS0 : S = emptySet := Subtype.ext (Finset.card_eq_zero.1 h0)
      rw [hS0]; exact hx
  apply ext; intro S
  apply hstep (k + 1) S
  have hle : S.1.card ≤ 2 * k + 1 := by
    simpa using Finset.card_le_univ S.1
  obtain ⟨r, hr⟩ := S.2
  omega

/-- `x` is a unit in `EvenExt k` iff `x emptySet ≠ 0`. -/
lemma isUnit_iff (x : EvenExt k) : IsUnit x ↔ x emptySet ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have hmul : (u.val * u.inv) emptySet = 1 := by simp [one_apply]
    rw [mul_apply] at hmul
    simp only [emptySet, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty,
      extSign_empty_left, one_mul] at hmul
    change (toExt u.val ∅) * (toExt u.inv ∅) = 1 at hmul
    have hu0 : toExt u.val ∅ = 0 := by simpa [toExt, emptySet] using h0
    rw [hu0, zero_mul] at hmul
    norm_num at hmul
  · intro hne
    set c : ℚ := x emptySet
    set y : EvenExt k := c⁻¹ • x - 1
    have hy0 : y emptySet = 0 := by
      simp [y, c, one_apply, hne]
    have hnil : IsNilpotent y := ⟨k + 1, pow_eq_zero_of_empty_eq_zero hy0⟩
    have hu1 : IsUnit (1 + y) := hnil.isUnit_one_add
    have hx : x = c • (1 + y) := by
      apply ext; intro S; simp [y, c, hne]
    rw [hx, Algebra.smul_def]
    exact (IsUnit.map (algebraMap ℚ (EvenExt k)) (Ne.isUnit hne)).mul hu1

instance instNontrivial : Nontrivial (EvenExt k) :=
  ⟨⟨1, 0, fun h => by
    have := congrFun h emptySet
    simp [one_apply] at this⟩⟩

instance instIsLocalRing : IsLocalRing (EvenExt k) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rw [isUnit_iff, isUnit_iff]
    by_cases h : x emptySet = 0
    · right; simp [one_apply, h]
    · left; exact h

end EvenExt

namespace OddExt

variable {k : ℕ}

instance : AddCommGroup (OddExt k) := inferInstanceAs (AddCommGroup (OddSet k → ℚ))
instance : Module ℚ (OddExt k) := inferInstanceAs (Module ℚ (OddSet k → ℚ))
instance : FiniteDimensional ℚ (OddExt k) :=
  inferInstanceAs (FiniteDimensional ℚ (OddSet k → ℚ))

lemma ext {x y : OddExt k} (h : ∀ S, x S = y S) : x = y := funext h

@[simp] lemma zero_apply (S : OddSet k) : (0 : OddExt k) S = 0 := rfl
@[simp] lemma add_apply (x y : OddExt k) (S : OddSet k) : (x + y) S = x S + y S := rfl
@[simp] lemma sub_apply (x y : OddExt k) (S : OddSet k) : (x - y) S = x S - y S := rfl
@[simp] lemma neg_apply (x : OddExt k) (S : OddSet k) : (-x) S = -(x S) := rfl
@[simp] lemma smul_rat_apply (q : ℚ) (x : OddExt k) (S : OddSet k) :
    (q • x) S = q * x S := rfl
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → OddExt k) (S : OddSet k) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := Finset.sum_apply S s f

/-- Embedding `D_k ↪ ExtAlg (2*k+1)`. -/
def toExt (y : OddExt k) : ExtAlg (2 * k + 1) :=
  fun S => if h : Odd S.card then y ⟨S, h⟩ else 0

/-- Restriction `ExtAlg (2*k+1) → D_k`. -/
def ofExt (y : ExtAlg (2 * k + 1)) : OddExt k := fun S => y S.1

@[simp] lemma ofExt_toExt (y : OddExt k) : ofExt (toExt y) = y := by
  apply ext; intro S; simp [ofExt, toExt, S.2]

lemma toExt_apply_of_not_odd (y : OddExt k) {S : Finset (Fin (2 * k + 1))} (h : ¬ Odd S.card) :
    toExt y S = 0 := by simp [toExt, h]

lemma toExt_add (x y : OddExt k) : toExt (x + y) = toExt x + toExt y := by
  apply ExtAlg.ext; intro S; by_cases h : Odd S.card <;> simp [toExt, h]

lemma toExt_smul_rat (q : ℚ) (y : OddExt k) : toExt (q • y) = q • toExt y := by
  apply ExtAlg.ext; intro S; by_cases h : Odd S.card <;> simp [toExt, h]

lemma toExt_zero : toExt (0 : OddExt k) = 0 := by
  apply ExtAlg.ext; intro S; simp [toExt]

lemma toExt_injective : Function.Injective (toExt (k := k)) :=
  Function.LeftInverse.injective ofExt_toExt

lemma mul_toExt_odd (x : EvenExt k) (y : OddExt k) {C : Finset (Fin (2 * k + 1))}
    (hC : ¬ Odd C.card) : (EvenExt.toExt x * toExt y) C = 0 := by
  rw [ExtAlg.mul_apply]
  refine Finset.sum_eq_zero fun A hA => ?_
  by_cases hAe : Even A.card
  · have hCAo : ¬ Odd (C \ A).card := by
      intro ho
      have hcard : C.card = A.card + (C \ A).card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hA); omega
      exact hC (hcard ▸ hAe.add_odd ho)
    simp [toExt_apply_of_not_odd y hCAo]
  · simp [EvenExt.toExt_apply_of_not_even x hAe]

lemma toExt_ofExt_mul (x : EvenExt k) (y : OddExt k) :
    toExt (ofExt (EvenExt.toExt x * toExt y)) = EvenExt.toExt x * toExt y := by
  apply ExtAlg.ext; intro C
  by_cases hC : Odd C.card
  · simp [toExt, ofExt, hC]
  · simp [toExt, hC, mul_toExt_odd x y hC]

instance instModuleEven : Module (EvenExt k) (OddExt k) where
  smul x y := ofExt (EvenExt.toExt x * toExt y)
  one_smul y := toExt_injective (by
    change toExt (ofExt (EvenExt.toExt 1 * toExt y)) = toExt y
    rw [toExt_ofExt_mul, EvenExt.toExt_one, one_mul])
  mul_smul x₁ x₂ y := toExt_injective (by
    change toExt (ofExt (EvenExt.toExt (x₁ * x₂) * toExt y)) =
      toExt (ofExt (EvenExt.toExt x₁ * toExt (ofExt (EvenExt.toExt x₂ * toExt y))))
    rw [toExt_ofExt_mul, toExt_ofExt_mul, toExt_ofExt_mul, EvenExt.toExt_mul, mul_assoc])
  smul_zero x := toExt_injective (by
    change toExt (ofExt (EvenExt.toExt x * toExt 0)) = toExt 0
    rw [toExt_ofExt_mul, toExt_zero, mul_zero])
  smul_add x y₁ y₂ := toExt_injective (by
    change toExt (ofExt (EvenExt.toExt x * toExt (y₁ + y₂))) =
      toExt (ofExt (EvenExt.toExt x * toExt y₁) + ofExt (EvenExt.toExt x * toExt y₂))
    rw [toExt_ofExt_mul, toExt_add, toExt_add, toExt_ofExt_mul, toExt_ofExt_mul, mul_add])
  add_smul x₁ x₂ y := toExt_injective (by
    change toExt (ofExt (EvenExt.toExt (x₁ + x₂) * toExt y)) =
      toExt (ofExt (EvenExt.toExt x₁ * toExt y) + ofExt (EvenExt.toExt x₂ * toExt y))
    rw [toExt_ofExt_mul, toExt_add, EvenExt.toExt_add, toExt_ofExt_mul, toExt_ofExt_mul, add_mul])
  zero_smul y := toExt_injective (by
    change toExt (ofExt (EvenExt.toExt 0 * toExt y)) = toExt 0
    rw [toExt_ofExt_mul, EvenExt.toExt_zero, zero_mul, toExt_zero])

lemma toExt_smul (x : EvenExt k) (y : OddExt k) :
    toExt (x • y) = EvenExt.toExt x * toExt y :=
  toExt_ofExt_mul x y

instance instIsScalarTowerRat : IsScalarTower ℚ (EvenExt k) (OddExt k) :=
  ⟨fun q x y => toExt_injective (by
    simp only [toExt_smul, toExt_smul_rat, EvenExt.toExt_smul, smul_mul_assoc])⟩

/-- Right `EvenExt k`-module structure on `OddExt k` (same as left, since `EvenExt k` is commutative). -/
instance instModuleOp : Module (EvenExt k)ᵐᵒᵖ (OddExt k) where
  smul x y := MulOpposite.unop x • y
  one_smul y := one_smul (EvenExt k) y
  mul_smul x y z := by
    change (MulOpposite.unop y * MulOpposite.unop x) • z =
      MulOpposite.unop x • (MulOpposite.unop y • z)
    rw [mul_comm, mul_smul]
  smul_zero x := smul_zero (MulOpposite.unop x)
  smul_add x y z := smul_add (MulOpposite.unop x) y z
  add_smul x y z := add_smul (MulOpposite.unop x) (MulOpposite.unop y) z
  zero_smul y := zero_smul (EvenExt k) y

instance instSMulCommClass : SMulCommClass (EvenExt k) (EvenExt k)ᵐᵒᵖ (OddExt k) :=
  ⟨fun x y z => by
    change x • (MulOpposite.unop y • z) = MulOpposite.unop y • (x • z)
    rw [← mul_smul, mul_comm, mul_smul]⟩

instance instIsScalarTowerRatOp : IsScalarTower ℚ (EvenExt k)ᵐᵒᵖ (OddExt k) :=
  ⟨fun q x y => by
    change (q • MulOpposite.unop x) • y = q • (MulOpposite.unop x • y)
    rw [smul_assoc]⟩

/-- Basis element of `OddExt k` at an odd subset `S`. -/
def eb (S : OddSet k) : OddExt k := Pi.single S 1

lemma eb_apply (S T : OddSet k) : eb S T = if T = S then 1 else 0 := by
  simp [eb, Pi.single_apply]

lemma toExt_eb (S : OddSet k) : toExt (eb S) = ExtAlg.eb S.1 := by
  apply ExtAlg.ext; intro T
  by_cases hT : Odd T.card
  · simp only [toExt, hT, dite_true, eb_apply, ExtAlg.eb_apply]
    by_cases heq : T = S.1
    · subst heq; simp
    · have : (⟨T, hT⟩ : OddSet k) ≠ S := fun h => heq (congrArg Subtype.val h)
      simp [heq, this]
  · have hne : T ≠ S.1 := fun h => hT (h ▸ S.2)
    simp [toExt, hT, ExtAlg.eb_apply, hne]

/-- The top-degree volume subset `Finset.univ` as an `OddSet k`. -/
def topSet : OddSet k := ⟨Finset.univ, by simp⟩

/-- `D_k` is faithful as an `R_k`-module: if `r • d = 0` for all `d`, then `r = 0`. -/
lemma faithful_even {r : EvenExt k} (h : ∀ d : OddExt k, r • d = 0) : r = 0 := by
  apply EvenExt.ext; intro A
  have hAc : Odd A.1ᶜ.card := by
    have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by
      simpa using Finset.card_add_card_compl A.1
    obtain ⟨t, ht⟩ := A.2
    exact ⟨k - t, by omega⟩
  have h0 := congrArg (fun z => toExt z Finset.univ) (h (eb ⟨A.1ᶜ, hAc⟩))
  rw [toExt_smul, toExt_eb, toExt_zero, ExtAlg.mul_eb_apply] at h0
  have hsub : A.1ᶜ ⊆ Finset.univ := Finset.subset_univ _
  have hsdiff : Finset.univ \ A.1ᶜ = A.1 := by ext z; simp
  rw [if_pos hsub, hsdiff, ExtAlg.zero_apply] at h0
  have hdisj : Disjoint A.1 A.1ᶜ := disjoint_compl_right
  have hsn : extSign A.1 A.1ᶜ ≠ 0 := extSign_ne_zero hdisj
  have hr0 : EvenExt.toExt r A.1 = 0 := (mul_eq_zero.1 h0).resolve_left hsn
  simpa [EvenExt.toExt, A.2] using hr0

end OddExt

/-- The radical powers `J^t ⊆ R_k`: elements supported in cardinalities `≥ 2*t`. -/
def JSub (k t : ℕ) : Submodule (EvenExt k) (EvenExt k) where
  carrier := { x | ∀ S : EvenSet k, S.1.card < 2 * t → x S = 0 }
  add_mem' hx hy S hS := by simp [hx S hS, hy S hS]
  zero_mem' S _ := rfl
  smul_mem' r x hx S hS := by
    change (r * x) S = 0
    refine EvenExt.mul_vanish (a := 0) (b := t) (fun _ h => by omega) hx S (by simpa using hS)

/-- The filtration `D_t = J^t · D_k ⊆ D_k`: elements supported in cardinalities `≥ 2*t + 1`. -/
def DSub (k t : ℕ) : Submodule (EvenExt k) (OddExt k) where
  carrier := { y | ∀ S : OddSet k, S.1.card < 2 * t + 1 → y S = 0 }
  add_mem' hx hy S hS := by simp [hx S hS, hy S hS]
  zero_mem' S _ := rfl
  smul_mem' r y hy C hC := by
    change (EvenExt.toExt r * OddExt.toExt y) C.1 = 0
    rw [ExtAlg.mul_apply]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAe : Even A.card
    · by_cases hCAo : Odd (C.1 \ A).card
      · have hcard : A.card + (C.1 \ A).card = C.1.card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hA); omega
        have hlt : (C.1 \ A).card < 2 * t + 1 := by omega
        simp [OddExt.toExt, hCAo, hy ⟨C.1 \ A, hCAo⟩ hlt]
      · simp [OddExt.toExt_apply_of_not_odd y hCAo]
    · simp [EvenExt.toExt_apply_of_not_even r hAe]

lemma JSub_mono {k a b : ℕ} (h : a ≤ b) : JSub k b ≤ JSub k a :=
  fun _ hx S hS => hx S (by omega)

lemma DSub_mono {k a b : ℕ} (h : a ≤ b) : DSub k b ≤ DSub k a :=
  fun _ hx S hS => hx S (by omega)

lemma JSub_zero (k : ℕ) : JSub k 0 = ⊤ := by
  ext x; simp [JSub]

lemma DSub_zero (k : ℕ) : DSub k 0 = ⊤ := by
  ext y
  change (∀ S : OddSet k, S.1.card < 1 → y S = 0) ↔ True
  refine iff_true_intro fun S hS => ?_
  obtain ⟨r, hr⟩ := S.2
  omega

lemma JSub_gt (k : ℕ) {t : ℕ} (ht : k < t) : JSub k t = ⊥ := by
  ext x
  change (∀ S : EvenSet k, S.1.card < 2 * t → x S = 0) ↔ x = 0
  constructor
  · intro hx; apply EvenExt.ext; intro S
    apply hx S
    have hle : S.1.card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ S.1
    obtain ⟨r, hr⟩ := S.2
    omega
  · rintro rfl _ _; rfl

lemma DSub_gt (k : ℕ) {t : ℕ} (ht : k < t) : DSub k t = ⊥ := by
  ext y
  change (∀ S : OddSet k, S.1.card < 2 * t + 1 → y S = 0) ↔ y = 0
  constructor
  · intro hy; apply OddExt.ext; intro S
    apply hy S
    have hle : S.1.card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ S.1
    omega
  · rintro rfl _ _; rfl

lemma JSub_smul_rat {k t : ℕ} (q : ℚ) {x : EvenExt k} (hx : x ∈ JSub k t) :
    q • x ∈ JSub k t := by
  rw [Algebra.smul_def]
  exact Submodule.smul_mem _ _ hx

lemma DSub_smul_rat {k t : ℕ} (q : ℚ) {y : OddExt k} (hy : y ∈ DSub k t) :
    q • y ∈ DSub k t := by
  rw [← algebraMap_smul (EvenExt k) q y]
  exact Submodule.smul_mem _ _ hy

/-- `D_k • J^t ⊆ D_t` (for the arrow `0 → 1` of `B_k`). -/
lemma odd_smul_JSub_mem {k t : ℕ} {x : EvenExt k} (hx : x ∈ JSub k t) (d : OddExt k) :
    x • d ∈ DSub k t := by
  intro C hC
  change (EvenExt.toExt x * OddExt.toExt d) C.1 = 0
  rw [ExtAlg.mul_apply]
  refine Finset.sum_eq_zero fun A hA => ?_
  by_cases hAe : Even A.card
  · by_cases hCAo : Odd (C.1 \ A).card
    · have hcard : A.card + (C.1 \ A).card = C.1.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hA); omega
      obtain ⟨r, hr⟩ := hCAo
      have hlt : A.card < 2 * t := by omega
      simp [EvenExt.toExt, hAe, hx ⟨A, hAe⟩ hlt]
    · simp [OddExt.toExt_apply_of_not_odd d hCAo]
  · simp [EvenExt.toExt_apply_of_not_even x hAe]

/-- Lemma 1: If `a > b` and `b ≤ k`, every `R_k`-linear map `J^a → D_b` lands in `D_{b+1}`. -/
lemma map_JSub_to_DSub {k a b : ℕ} (hab : b < a)
    (f : JSub k a →ₗ[EvenExt k] DSub k b) (x : JSub k a) :
    (f x).1 ∈ DSub k (b + 1) := by
  intro S hS
  by_cases hlt : S.1.card < 2 * b + 1
  · exact (f x).2 S hlt
  have hcard : S.1.card = 2 * b + 1 := by
    obtain ⟨r, hr⟩ := S.2; omega
  have hSc_card : S.1ᶜ.card = 2 * (k - b) := by
    have hc : S.1.card + S.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl S.1
    omega
  have hSc_even : Even S.1ᶜ.card := ⟨k - b, by omega⟩
  let w : EvenExt k := EvenExt.eb ⟨S.1ᶜ, hSc_even⟩
  have hwx : w • x = 0 := by
    apply Subtype.ext; apply EvenExt.ext; intro T
    change (EvenExt.toExt w * EvenExt.toExt x.1) T.1 = 0
    rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply]
    split_ifs with hsub
    · by_cases hTe : Even (T.1 \ S.1ᶜ).card
      · have hle : T.1.card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ T.1
        have hsd : (T.1 \ S.1ᶜ).card + S.1ᶜ.card = T.1.card := Finset.card_sdiff_add_card_eq_card hsub
        have hlt2 : (T.1 \ S.1ᶜ).card < 2 * a := by omega
        change extSign S.1ᶜ (T.1 \ S.1ᶜ) * EvenExt.toExt x.1 (T.1 \ S.1ᶜ) = 0
        rw [EvenExt.toExt, dif_pos hTe, x.2 ⟨T.1 \ S.1ᶜ, hTe⟩ hlt2, mul_zero]
      · change extSign S.1ᶜ (T.1 \ S.1ᶜ) * EvenExt.toExt x.1 (T.1 \ S.1ᶜ) = 0
        rw [EvenExt.toExt_apply_of_not_even x.1 hTe, mul_zero]
    · rfl
  have hwf : w • (f x).1 = 0 := by
    have := congrArg Subtype.val (map_smul f w x)
    rw [hwx, map_zero] at this
    exact this.symm
  have htop := congrArg (fun z => OddExt.toExt z Finset.univ) hwf
  rw [OddExt.toExt_smul, EvenExt.toExt_eb, OddExt.toExt_zero, ExtAlg.eb_mul_apply] at htop
  have hsub : S.1ᶜ ⊆ Finset.univ := Finset.subset_univ _
  have hsdiff : Finset.univ \ S.1ᶜ = S.1 := by ext z; simp
  rw [if_pos hsub, hsdiff, ExtAlg.zero_apply] at htop
  have hsn : extSign S.1ᶜ S.1 ≠ 0 := extSign_ne_zero disjoint_compl_left
  have hy0 : OddExt.toExt (f x).1 S.1 = 0 := (mul_eq_zero.1 htop).resolve_left hsn
  simpa [OddExt.toExt, S.2] using hy0

/-- Lemma 2: If `b ≤ a` and `b < k`, every `R_k`-linear map `D_a → J^b` lands in `J^{b+1}`. -/
lemma map_DSub_to_JSub {k a b : ℕ} (hba : b ≤ a) (hbk : b < k)
    (f : DSub k a →ₗ[EvenExt k] JSub k b) (x : DSub k a) :
    (f x).1 ∈ JSub k (b + 1) := by
  intro I hI
  by_cases hlt : I.1.card < 2 * b
  · exact (f x).2 I hlt
  have hcard : I.1.card = 2 * b := by
    obtain ⟨r, hr⟩ := I.2; omega
  have hIc_card : I.1ᶜ.card = 2 * (k - b) + 1 := by
    have hc : I.1.card + I.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl I.1
    omega
  have hIc_gt : 1 < I.1ᶜ.card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hIc_gt
  set Wp := I.1ᶜ.erase p
  set Wq := I.1ᶜ.erase q
  have hWp_card : Wp.card = 2 * (k - b) := by rw [Finset.card_erase_of_mem hp]; omega
  have hWq_card : Wq.card = 2 * (k - b) := by rw [Finset.card_erase_of_mem hq]; omega
  have hWp_even : Even Wp.card := ⟨k - b, by omega⟩
  have hWq_even : Even Wq.card := ⟨k - b, by omega⟩
  let wp : EvenExt k := EvenExt.eb ⟨Wp, hWp_even⟩
  let wq : EvenExt k := EvenExt.eb ⟨Wq, hWq_even⟩
  have hsupp : ∀ (W : EvenSet k), W.1.card = 2 * (k - b) →
      ∀ S : OddSet k, S ≠ OddExt.topSet → (EvenExt.eb W • x.1) S = 0 := by
    intro W hW S hSne
    change (EvenExt.toExt (EvenExt.eb W) * OddExt.toExt x.1) S.1 = 0
    rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply]
    split_ifs with hsub
    · by_cases hSo : Odd (S.1 \ W.1).card
      · have hSlt : S.1.card < 2 * k + 1 := by
          have hle : S.1.card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ S.1
          have hne : S.1.card ≠ 2 * k + 1 := by
            intro heq
            exact hSne (Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using heq)))
          omega
        have hsd : (S.1 \ W.1).card + W.1.card = S.1.card := Finset.card_sdiff_add_card_eq_card hsub
        have hlt2 : (S.1 \ W.1).card < 2 * a + 1 := by omega
        simp [OddExt.toExt, hSo, x.2 ⟨S.1 \ W.1, hSo⟩ hlt2]
      · simp [OddExt.toExt_apply_of_not_odd x.1 hSo]
    · rfl
  set α : ℚ := (wp • x.1) OddExt.topSet
  set β : ℚ := (wq • x.1) OddExt.topSet
  have hex : ∃ cp cq : ℚ, (cp ≠ 0 ∨ cq ≠ 0) ∧ cp * α + cq * β = 0 := by
    by_cases hα : α = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hα]⟩
    · exact ⟨-β, α, Or.inr hα, by ring⟩
  obtain ⟨cp, cq, hne_c, hlin⟩ := hex
  let w : EvenExt k := cp • wp + cq • wq
  have hwx : w • x = 0 := by
    apply Subtype.ext; apply OddExt.ext; intro S
    have hval : (w • x).1 = cp • (wp • x.1) + cq • (wq • x.1) := by
      show (cp • wp + cq • wq) • x.1 = _
      rw [add_smul, smul_assoc, smul_assoc]
    rw [hval]
    simp only [OddExt.add_apply, OddExt.smul_rat_apply, ZeroMemClass.coe_zero, OddExt.zero_apply]
    by_cases hS : S = OddExt.topSet
    · subst hS; exact hlin
    · rw [hsupp ⟨Wp, hWp_even⟩ hWp_card S hS, hsupp ⟨Wq, hWq_even⟩ hWq_card S hS]; ring
  have hwf : w • (f x).1 = 0 := by
    have := congrArg Subtype.val (map_smul f w x)
    rw [hwx, map_zero] at this
    exact this.symm
  have heval : ∀ (r s : Fin (2 * k + 1)) (hr : r ∈ I.1ᶜ) (hs : s ∈ I.1ᶜ) (_ : r ≠ s)
      (hEr : Even (I.1ᶜ.erase r).card) (hEs : Even (I.1ᶜ.erase s).card)
      (hUr : Even (Finset.univ.erase r).card),
      (EvenExt.eb ⟨I.1ᶜ.erase r, hEr⟩ * (f x).1) ⟨Finset.univ.erase r, hUr⟩ =
        extSign (I.1ᶜ.erase r) I.1 * (f x).1 I ∧
      (EvenExt.eb ⟨I.1ᶜ.erase s, hEs⟩ * (f x).1) ⟨Finset.univ.erase r, hUr⟩ = 0 := by
    intro r s hr hs hrs hEr hEs hUr
    have hsub_r : I.1ᶜ.erase r ⊆ Finset.univ.erase r :=
      Finset.erase_subset_erase r (Finset.subset_univ _)
    have hsdiff_r : (Finset.univ.erase r) \ (I.1ᶜ.erase r) = I.1 := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_compl,
        and_true, not_and, not_not]
      constructor
      · rintro ⟨hzr, h2⟩; exact h2 hzr
      · intro hzI
        have hzr : z ≠ r := fun h => (Finset.mem_compl.1 hr) (h ▸ hzI)
        exact ⟨hzr, fun _ => hzI⟩
    constructor
    · change (EvenExt.toExt (EvenExt.eb ⟨I.1ᶜ.erase r, hEr⟩) * EvenExt.toExt (f x).1)
        (Finset.univ.erase r) = _
      rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply, if_pos hsub_r, hsdiff_r]
      simp [EvenExt.toExt, I.2]
    · change (EvenExt.toExt (EvenExt.eb ⟨I.1ᶜ.erase s, hEs⟩) * EvenExt.toExt (f x).1)
        (Finset.univ.erase r) = 0
      rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply]
      have hnsub : ¬ (I.1ᶜ.erase s ⊆ Finset.univ.erase r) := by
        intro hsub
        have hr_in : r ∈ I.1ᶜ.erase s := Finset.mem_erase.2 ⟨hrs, hr⟩
        exact (Finset.mem_erase.1 (hsub hr_in)).1 rfl
      rw [if_neg hnsub]
  have hwf' : cp • (wp * (f x).1) + cq • (wq * (f x).1) = 0 := by
    have : w * (f x).1 = 0 := hwf
    simpa [w, add_mul, smul_mul_assoc] using this
  rcases hne_c with hcp | hcq
  · have hUp : Even (Finset.univ.erase p).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; exact ⟨k, by simp; omega⟩
    have ⟨h1, h2⟩ := heval p q hp hq hpq hWp_even hWq_even hUp
    have h0 := congrFun hwf' ⟨Finset.univ.erase p, hUp⟩
    simp only [EvenExt.add_apply, EvenExt.smul_apply, EvenExt.zero_apply] at h0
    rw [h1, h2, mul_zero, add_zero] at h0
    have hdisj : Disjoint (I.1ᶜ.erase p) I.1 :=
      Disjoint.mono_left (Finset.erase_subset p I.1ᶜ) disjoint_compl_left
    have hprod : cp * extSign (I.1ᶜ.erase p) I.1 ≠ 0 := mul_ne_zero hcp (extSign_ne_zero hdisj)
    rw [← mul_assoc] at h0
    exact (mul_eq_zero.1 h0).resolve_left hprod
  · have hUq : Even (Finset.univ.erase q).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; exact ⟨k, by simp; omega⟩
    have ⟨h1, h2⟩ := heval q p hq hp hpq.symm hWq_even hWp_even hUq
    have h0 := congrFun hwf' ⟨Finset.univ.erase q, hUq⟩
    simp only [EvenExt.add_apply, EvenExt.smul_apply, EvenExt.zero_apply] at h0
    rw [h2, h1, mul_zero, zero_add] at h0
    have hdisj : Disjoint (I.1ᶜ.erase q) I.1 :=
      Disjoint.mono_left (Finset.erase_subset q I.1ᶜ) disjoint_compl_left
    have hprod : cq * extSign (I.1ᶜ.erase q) I.1 ≠ 0 := mul_ne_zero hcq (extSign_ne_zero hdisj)
    rw [← mul_assoc] at h0
    exact (mul_eq_zero.1 h0).resolve_left hprod

/-- Lemma 3a: If `a > b` and `b < k`, every `R_k`-linear map `J^a → J^b` lands in `J^{b+1}`. -/
lemma map_JSub_to_JSub_gt {k a b : ℕ} (hab : b < a) (hbk : b < k)
    (f : JSub k a →ₗ[EvenExt k] JSub k b) (x : JSub k a) :
    (f x).1 ∈ JSub k (b + 1) := by
  intro I hI
  by_cases hlt : I.1.card < 2 * b
  · exact (f x).2 I hlt
  have hcard : I.1.card = 2 * b := by
    obtain ⟨r, hr⟩ := I.2; omega
  have hIc_card : I.1ᶜ.card = 2 * (k - b) + 1 := by
    have hc : I.1.card + I.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl I.1
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < I.1ᶜ.card)
  set Wp := I.1ᶜ.erase p
  have hWp_card : Wp.card = 2 * (k - b) := by rw [Finset.card_erase_of_mem hp]; omega
  have hWp_even : Even Wp.card := ⟨k - b, by omega⟩
  let wp : EvenExt k := EvenExt.eb ⟨Wp, hWp_even⟩
  have hwx : wp • x = 0 := by
    apply Subtype.ext; apply EvenExt.ext; intro T
    change (EvenExt.toExt wp * EvenExt.toExt x.1) T.1 = 0
    rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply]
    split_ifs with hsub
    · by_cases hTe : Even (T.1 \ Wp).card
      · have hle : T.1.card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ T.1
        have hsd : (T.1 \ Wp).card + Wp.card = T.1.card := Finset.card_sdiff_add_card_eq_card hsub
        have hlt2 : (T.1 \ Wp).card < 2 * a := by omega
        simp [EvenExt.toExt, hTe, x.2 ⟨T.1 \ Wp, hTe⟩ hlt2]
      · simp [EvenExt.toExt_apply_of_not_even x.1 hTe]
    · rfl
  have hwf : wp * (f x).1 = 0 := by
    have := congrArg Subtype.val (map_smul f wp x)
    rw [hwx, map_zero] at this
    exact this.symm
  have hsub_p : Wp ⊆ Finset.univ.erase p := Finset.erase_subset_erase p (Finset.subset_univ _)
  have hsdiff_p : (Finset.univ.erase p) \ Wp = I.1 := by
    ext z
    simp only [Wp, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_compl,
      and_true, not_and, not_not]
    constructor
    · rintro ⟨hzp, h2⟩; exact h2 hzp
    · intro hzI
      have hzp : z ≠ p := fun h => (Finset.mem_compl.1 hp) (h ▸ hzI)
      exact ⟨hzp, fun _ => hzI⟩
  have h0 := congrArg (fun z => EvenExt.toExt z (Finset.univ.erase p)) hwf
  rw [EvenExt.toExt_mul, EvenExt.toExt_eb, EvenExt.toExt_zero, ExtAlg.eb_mul_apply,
    if_pos hsub_p, hsdiff_p, ExtAlg.zero_apply] at h0
  have hdisj : Disjoint Wp I.1 := Disjoint.mono_left (Finset.erase_subset p I.1ᶜ) disjoint_compl_left
  have hsn : extSign Wp I.1 ≠ 0 := extSign_ne_zero hdisj
  have hy0 : EvenExt.toExt (f x).1 I.1 = 0 := (mul_eq_zero.1 h0).resolve_left hsn
  simpa [EvenExt.toExt, I.2] using hy0

/-- Lemma 3b: If `a > b`, every `R_k`-linear map `D_a → D_b` lands in `D_{b+1}`. -/
lemma map_DSub_to_DSub_gt {k a b : ℕ} (hab : b < a)
    (f : DSub k a →ₗ[EvenExt k] DSub k b) (x : DSub k a) :
    (f x).1 ∈ DSub k (b + 1) := by
  intro S hS
  by_cases hlt : S.1.card < 2 * b + 1
  · exact (f x).2 S hlt
  have hcard : S.1.card = 2 * b + 1 := by obtain ⟨r, hr⟩ := S.2; omega
  have hSc_card : S.1ᶜ.card = 2 * (k - b) := by
    have hc : S.1.card + S.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl S.1
    omega
  have hSc_even : Even S.1ᶜ.card := ⟨k - b, by omega⟩
  let w : EvenExt k := EvenExt.eb ⟨S.1ᶜ, hSc_even⟩
  have hwx : w • x = 0 := by
    apply Subtype.ext; apply OddExt.ext; intro T
    change (EvenExt.toExt w * OddExt.toExt x.1) T.1 = 0
    rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply]
    split_ifs with hsub
    · by_cases hTo : Odd (T.1 \ S.1ᶜ).card
      · have hle : T.1.card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ T.1
        have hsd : (T.1 \ S.1ᶜ).card + S.1ᶜ.card = T.1.card := Finset.card_sdiff_add_card_eq_card hsub
        have hlt2 : (T.1 \ S.1ᶜ).card < 2 * a + 1 := by omega
        change extSign S.1ᶜ (T.1 \ S.1ᶜ) * OddExt.toExt x.1 (T.1 \ S.1ᶜ) = 0
        rw [OddExt.toExt, dif_pos hTo, x.2 ⟨T.1 \ S.1ᶜ, hTo⟩ hlt2, mul_zero]
      · change extSign S.1ᶜ (T.1 \ S.1ᶜ) * OddExt.toExt x.1 (T.1 \ S.1ᶜ) = 0
        rw [OddExt.toExt_apply_of_not_odd x.1 hTo, mul_zero]
    · rfl
  have hwf : w • (f x).1 = 0 := by
    have := congrArg Subtype.val (map_smul f w x)
    rw [hwx, map_zero] at this
    exact this.symm
  have htop := congrArg (fun z => OddExt.toExt z Finset.univ) hwf
  rw [OddExt.toExt_smul, EvenExt.toExt_eb, OddExt.toExt_zero, ExtAlg.eb_mul_apply] at htop
  have hsub : S.1ᶜ ⊆ Finset.univ := Finset.subset_univ _
  have hsdiff : Finset.univ \ S.1ᶜ = S.1 := by ext z; simp
  rw [if_pos hsub, hsdiff, ExtAlg.zero_apply] at htop
  have hsn : extSign S.1ᶜ S.1 ≠ 0 := extSign_ne_zero disjoint_compl_left
  have hy0 : OddExt.toExt (f x).1 S.1 = 0 := (mul_eq_zero.1 htop).resolve_left hsn
  simpa [OddExt.toExt, S.2] using hy0

/-- Leading-degree scalar theorem for `End_{R_k}(J^a)` when `a < k`:
every `R_k`-endomorphism of `J^a` is a scalar multiple of `id` modulo `J^{a+1}`. -/
lemma end_JSub_scalar {k a : ℕ} (hak : a < k) (f : JSub k a →ₗ[EvenExt k] JSub k a) :
    ∃ c : ℚ, ∀ x : JSub k a, (f x).1 - c • x.1 ∈ JSub k (a + 1) := by
  have hmem : ∀ A : EvenSet k, A.1.card = 2 * a → EvenExt.eb A ∈ JSub k a := by
    intro A hA S hS
    have hne : S ≠ A := fun h => by rw [h, hA] at hS; omega
    simp [EvenExt.eb_apply, hne]
  have hoff : ∀ (A C : EvenSet k) (hA : A.1.card = 2 * a), C.1.card = 2 * a → C ≠ A →
      (f ⟨EvenExt.eb A, hmem A hA⟩).1 C = 0 := by
    intro A C hA hC hCA
    have hne_set : A.1 ≠ C.1 := fun h => hCA (Subtype.ext h.symm)
    have hnot_sub : ¬ (A.1 ⊆ C.1) := fun hsub =>
      hne_set (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨x, hxA, hxC⟩ := Finset.not_subset.1 hnot_sub
    have hxCc : x ∈ C.1ᶜ := Finset.mem_compl.2 hxC
    have hCc_card : C.1ᶜ.card = 2 * (k - a) + 1 := by
      have hc : C.1.card + C.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl C.1
      omega
    obtain ⟨q, hqCc, hqx⟩ : ∃ q ∈ C.1ᶜ, q ≠ x := by
      have hpos : 0 < (C.1ᶜ.erase x).card := by rw [Finset.card_erase_of_mem hxCc]; omega
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
      exact ⟨q, (Finset.mem_erase.1 hq).2, (Finset.mem_erase.1 hq).1⟩
    set B := C.1ᶜ.erase q
    have hB_card : B.card = 2 * (k - a) := by rw [Finset.card_erase_of_mem hqCc]; omega
    have hB_even : Even B.card := ⟨k - a, by omega⟩
    have hxB : x ∈ B := Finset.mem_erase.2 ⟨hqx.symm, hxCc⟩
    let w : EvenExt k := EvenExt.eb ⟨B, hB_even⟩
    have hwA : w • (⟨EvenExt.eb A, hmem A hA⟩ : JSub k a) = 0 := by
      apply Subtype.ext; apply EvenExt.toExt_injective
      change EvenExt.toExt (w * EvenExt.eb A) = EvenExt.toExt 0
      rw [EvenExt.toExt_mul, EvenExt.toExt_eb, EvenExt.toExt_eb, EvenExt.toExt_zero,
        ExtAlg.eb_mul_eb, extSign_of_not_disjoint]
      · simp
      · intro hd; exact Finset.disjoint_left.1 hd hxB hxA
    have hwf : w * (f ⟨EvenExt.eb A, hmem A hA⟩).1 = 0 := by
      have := congrArg Subtype.val (map_smul f w ⟨EvenExt.eb A, hmem A hA⟩)
      rw [hwA, map_zero] at this
      exact this.symm
    have hsub_q : B ⊆ Finset.univ.erase q := Finset.erase_subset_erase q (Finset.subset_univ _)
    have hsdiff_q : (Finset.univ.erase q) \ B = C.1 := by
      ext z
      simp only [B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_compl,
        and_true, not_and, not_not]
      constructor
      · rintro ⟨hzq, h2⟩; exact h2 hzq
      · intro hzC
        have hzq : z ≠ q := fun h => (Finset.mem_compl.1 hqCc) (h ▸ hzC)
        exact ⟨hzq, fun _ => hzC⟩
    have h0 := congrArg (fun z => EvenExt.toExt z (Finset.univ.erase q)) hwf
    rw [EvenExt.toExt_mul, EvenExt.toExt_eb, EvenExt.toExt_zero, ExtAlg.eb_mul_apply,
      if_pos hsub_q, hsdiff_q, ExtAlg.zero_apply] at h0
    have hdisj : Disjoint B C.1 := Disjoint.mono_left (Finset.erase_subset q C.1ᶜ) disjoint_compl_left
    have hsn : extSign B C.1 ≠ 0 := extSign_ne_zero hdisj
    have hy0 : EvenExt.toExt (f ⟨EvenExt.eb A, hmem A hA⟩).1 C.1 = 0 :=
      (mul_eq_zero.1 h0).resolve_left hsn
    simpa [EvenExt.toExt, C.2] using hy0
  let diagVal (A : EvenSet k) (hA : A.1.card = 2 * a) : ℚ :=
    (f ⟨EvenExt.eb A, hmem A hA⟩).1 A
  have hadj : ∀ (A₁ A₂ : EvenSet k) (h1 : A₁.1.card = 2 * a) (h2 : A₂.1.card = 2 * a)
      (x y : Fin (2 * k + 1)), x ∈ A₁.1 → y ∉ A₁.1 → A₂.1 = insert y (A₁.1.erase x) →
      diagVal A₁ h1 = diagVal A₂ h2 := by
    intro A₁ A₂ h1 h2 x y hx1 hy1 hA2
    have hxy : x ≠ y := fun h => hy1 (h ▸ hx1)
    have hU_card : (insert y A₁.1).card = 2 * a + 1 := by
      rw [Finset.card_insert_of_notMem hy1, h1]
    have hcompl_pos : 0 < (insert y A₁.1)ᶜ.card := by
      have hc : (insert y A₁.1).card + (insert y A₁.1)ᶜ.card = 2 * k + 1 := by
        simpa using Finset.card_add_card_compl (insert y A₁.1)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.1 hcompl_pos
    have hzy : z ≠ y := fun h => (Finset.mem_compl.1 hz) (h ▸ Finset.mem_insert_self y A₁.1)
    have hz1 : z ∉ A₁.1 := fun h => (Finset.mem_compl.1 hz) (Finset.mem_insert_of_mem h)
    have hzx : z ≠ x := fun h => hz1 (h ▸ hx1)
    let U1 : Finset (Fin (2 * k + 1)) := {y, z}
    let U2 : Finset (Fin (2 * k + 1)) := {x, z}
    have hU1_even : Even U1.card := ⟨1, by rw [Finset.card_pair hzy.symm]⟩
    have hU2_even : Even U2.card := ⟨1, by rw [Finset.card_pair hzx.symm]⟩
    have hd1 : Disjoint U1 A₁.1 := by
      rw [Finset.disjoint_left]; intro t ht
      simp only [U1, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hx2 : x ∉ A₂.1 := by rw [hA2]; simp [hxy]
    have hz2 : z ∉ A₂.1 := by
      rw [hA2]; simp only [Finset.mem_insert, Finset.mem_erase, not_or]; exact ⟨hzy, fun h => hz1 h.2⟩
    have hd2 : Disjoint U2 A₂.1 := by
      rw [Finset.disjoint_left]; intro t ht
      simp only [U2, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hunion : U1 ∪ A₁.1 = U2 ∪ A₂.1 := by
      ext t
      simp only [U1, U2, hA2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase]
      by_cases htx : t = x
      · subst htx; simp [hx1]
      · tauto
    set T := U1 ∪ A₁.1
    have heq_in : (algebraMap ℚ (EvenExt k) (extSign U2 A₂.1)) • (EvenExt.eb ⟨U1, hU1_even⟩ •
        (⟨EvenExt.eb A₁, hmem A₁ h1⟩ : JSub k a)) =
      (algebraMap ℚ (EvenExt k) (extSign U1 A₁.1)) • (EvenExt.eb ⟨U2, hU2_even⟩ •
        (⟨EvenExt.eb A₂, hmem A₂ h2⟩ : JSub k a)) := by
      apply Subtype.ext; apply EvenExt.toExt_injective
      change EvenExt.toExt ((extSign U2 A₂.1 • (1 : EvenExt k)) * (EvenExt.eb ⟨U1, hU1_even⟩ * EvenExt.eb A₁)) =
        EvenExt.toExt ((extSign U1 A₁.1 • (1 : EvenExt k)) * (EvenExt.eb ⟨U2, hU2_even⟩ * EvenExt.eb A₂))
      rw [EvenExt.toExt_mul, EvenExt.toExt_mul, EvenExt.toExt_mul, EvenExt.toExt_mul,
        EvenExt.toExt_smul, EvenExt.toExt_smul, EvenExt.toExt_one, EvenExt.toExt_eb,
        EvenExt.toExt_eb, EvenExt.toExt_eb, EvenExt.toExt_eb, ExtAlg.eb_mul_eb, ExtAlg.eb_mul_eb]
      simp only [smul_mul_assoc, one_mul, smul_smul]
      rw [mul_comm (extSign U2 A₂.1) (extSign U1 A₁.1)]
      exact congrArg (fun S => (extSign U1 A₁.1 * extSign U2 A₂.1) • ExtAlg.eb S) hunion
    have hf_eq := congrArg (fun v : JSub k a => EvenExt.toExt (f v).1 T) heq_in
    simp only [map_smul] at hf_eq
    have hcomp : ∀ (U : Finset (Fin (2 * k + 1))) (hUe : Even U.card)
        (A : EvenSet k) (hA : A.1.card = 2 * a) (hd : Disjoint U A.1) (hu : U ∪ A.1 = T),
        EvenExt.toExt (EvenExt.eb ⟨U, hUe⟩ * (f ⟨EvenExt.eb A, hmem A hA⟩).1) T =
          extSign U A.1 * diagVal A hA := by
      intro U hUe A hA hd hu
      rw [EvenExt.toExt_mul, EvenExt.toExt_eb, ExtAlg.eb_mul_apply]
      have hsub : U ⊆ T := hu ▸ Finset.subset_union_left
      have hsd : T \ U = A.1 := by rw [← hu, Finset.union_sdiff_cancel_left hd]
      rw [if_pos hsub, hsd]
      simp [EvenExt.toExt, A.2, diagVal]
    have hscale : ∀ (q : ℚ) (z : EvenExt k),
        EvenExt.toExt (algebraMap ℚ (EvenExt k) q • z) T = q * EvenExt.toExt z T := by
      intro q z
      change EvenExt.toExt (algebraMap ℚ (EvenExt k) q * z) T = _
      rw [← Algebra.smul_def, EvenExt.toExt_smul, ExtAlg.smul_apply]
    change EvenExt.toExt (algebraMap ℚ (EvenExt k) (extSign U2 A₂.1) •
        (EvenExt.eb ⟨U1, hU1_even⟩ * (f ⟨EvenExt.eb A₁, hmem A₁ h1⟩).1)) T =
      EvenExt.toExt (algebraMap ℚ (EvenExt k) (extSign U1 A₁.1) •
        (EvenExt.eb ⟨U2, hU2_even⟩ * (f ⟨EvenExt.eb A₂, hmem A₂ h2⟩).1)) T at hf_eq
    rw [hscale, hscale, hcomp U1 hU1_even A₁ h1 hd1 rfl, hcomp U2 hU2_even A₂ h2 hd2 hunion.symm] at hf_eq
    have hprod_ne : extSign U1 A₁.1 * extSign U2 A₂.1 ≠ 0 :=
      mul_ne_zero (extSign_ne_zero hd1) (extSign_ne_zero hd2)
    have hdiff : (extSign U1 A₁.1 * extSign U2 A₂.1) * (diagVal A₁ h1 - diagVal A₂ h2) = 0 := by
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hprod_ne)
  have hconst : ∀ n : ℕ, ∀ (A₁ A₂ : EvenSet k) (h1 : A₁.1.card = 2 * a) (h2 : A₂.1.card = 2 * a),
      (A₁.1 \ A₂.1).card = n → diagVal A₁ h1 = diagVal A₂ h2 := by
    intro n
    induction n with
    | zero =>
      intro A₁ A₂ h1 h2 h0
      have hsub : A₁.1 ⊆ A₂.1 := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0)
      have heq : A₁ = A₂ := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))
      subst heq; rfl
    | succ n ih =>
      intro A₁ A₂ h1 h2 hcard
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (A₁.1 \ A₂.1).card)
      have hx1 : x ∈ A₁.1 := (Finset.mem_sdiff.1 hx).1
      have hx2 : x ∉ A₂.1 := (Finset.mem_sdiff.1 hx).2
      have hpos1 : 0 < A₁.1.card := Finset.card_pos.2 ⟨x, hx1⟩
      have hne_sub : ¬ (A₂.1 ⊆ A₁.1) := fun hsub => by
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [heq] at hx2; exact hx2 hx1
      obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.1 hne_sub
      set A' : Finset (Fin (2 * k + 1)) := insert y (A₁.1.erase x)
      have hy_not : y ∉ A₁.1.erase x := fun h => hy1 (Finset.mem_erase.1 h).2
      have hA'_card : A'.card = 2 * a := by
        rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx1]; omega
      have hA'_even : Even A'.card := ⟨a, by omega⟩
      have hsdiff : A' \ A₂.1 = (A₁.1 \ A₂.1).erase x := by
        ext z
        simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hzx, hz1⟩), hz2⟩
          · exact absurd hy2 hz2
          · exact ⟨hzx, hz1, hz2⟩
        · rintro ⟨hzx, hz1, hz2⟩
          exact ⟨Or.inr ⟨hzx, hz1⟩, hz2⟩
      have hcard' : (A' \ A₂.1).card = n := by
        rw [hsdiff, Finset.card_erase_of_mem hx]; omega
      exact (hadj A₁ ⟨A', hA'_even⟩ h1 hA'_card x y hx1 hy1 rfl).trans
        (ih ⟨A', hA'_even⟩ A₂ hA'_card h2 hcard')
  have hexA0 : ∃ A₀ : Finset (Fin (2 * k + 1)), A₀.card = 2 * a := by
    have hle : 2 * a ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp; omega
    obtain ⟨A₀, _, hA₀⟩ := Finset.exists_subset_card_eq hle
    exact ⟨A₀, hA₀⟩
  obtain ⟨A₀, hA₀⟩ := hexA0
  let A₀e : EvenSet k := ⟨A₀, ⟨a, by omega⟩⟩
  refine ⟨diagVal A₀e hA₀, fun x => ?_⟩
  let xtop : EvenExt k := ∑ A : EvenSet k, if A.1.card = 2 * a then x.1 A • EvenExt.eb A else 0
  have hxtop_mem : xtop ∈ JSub k a := by
    refine Submodule.sum_mem _ fun A _ => ?_
    split_ifs with hA
    · exact JSub_smul_rat (x.1 A) (hmem A hA)
    · exact Submodule.zero_mem _
  have hxhigh_mem : x.1 - xtop ∈ JSub k (a + 1) := by
    intro S hS
    simp only [EvenExt.sub_apply, xtop, EvenExt.sum_apply]
    have hval : (∑ A : EvenSet k, (if A.1.card = 2 * a then x.1 A • EvenExt.eb A else 0) S) =
        if S.1.card = 2 * a then x.1 S else 0 := by
      rw [Finset.sum_eq_single S]
      · split_ifs <;> simp [EvenExt.eb_apply]
      · intro A _ hne
        split_ifs <;> simp [EvenExt.eb_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval]
    by_cases hcard : S.1.card = 2 * a
    · rw [if_pos hcard, sub_self]
    · have hlt : S.1.card < 2 * a := by obtain ⟨r, hr⟩ := S.2; omega
      rw [if_neg hcard, x.2 S hlt, sub_zero]
  have hhigh_map : (f ⟨x.1 - xtop, JSub_mono (Nat.le_succ a) hxhigh_mem⟩).1 ∈ JSub k (a + 1) := by
    let g : JSub k (a + 1) →ₗ[EvenExt k] JSub k a :=
      f.comp (Submodule.inclusion (JSub_mono (Nat.le_succ a)))
    exact map_JSub_to_JSub_gt (Nat.lt_succ_self a) hak g ⟨x.1 - xtop, hxhigh_mem⟩
  have htop_map : (f ⟨xtop, hxtop_mem⟩).1 - diagVal A₀e hA₀ • xtop ∈ JSub k (a + 1) := by
    intro C hC
    by_cases hlt : C.1.card < 2 * a
    · simp only [EvenExt.sub_apply, EvenExt.smul_apply]
      rw [(f ⟨xtop, hxtop_mem⟩).2 C hlt, hxtop_mem C hlt, mul_zero, sub_zero]
    have hCc : C.1.card = 2 * a := by obtain ⟨r, hr⟩ := C.2; omega
    have hsum_eq : (⟨xtop, hxtop_mem⟩ : JSub k a) =
        ∑ A : EvenSet k, if hA : A.1.card = 2 * a then
          (algebraMap ℚ (EvenExt k) (x.1 A)) • (⟨EvenExt.eb A, hmem A hA⟩ : JSub k a) else 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, xtop]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with hA
      · change x.1 A • EvenExt.eb A = (algebraMap ℚ (EvenExt k) (x.1 A)) * EvenExt.eb A
        rw [Algebra.smul_def]
      · rfl
    rw [hsum_eq, map_sum]
    simp only [EvenExt.sub_apply, EvenExt.smul_apply, Submodule.coe_sum, EvenExt.sum_apply]
    have h1 : (∑ A : EvenSet k, (f (if hA : A.1.card = 2 * a then
          (algebraMap ℚ (EvenExt k) (x.1 A)) • (⟨EvenExt.eb A, hmem A hA⟩ : JSub k a) else 0)).1 C) =
        x.1 C * diagVal C hCc := by
      rw [Finset.sum_eq_single C]
      · simp only [hCc, dite_true, map_smul]
        change (algebraMap ℚ (EvenExt k) (x.1 C) * (f ⟨EvenExt.eb C, hmem C hCc⟩).1) C = _
        rw [← Algebra.smul_def, EvenExt.smul_apply]
      · intro A _ hne
        split_ifs with hA
        · simp only [map_smul]
          change (algebraMap ℚ (EvenExt k) (x.1 A) * (f ⟨EvenExt.eb A, hmem A hA⟩).1) C = 0
          rw [← Algebra.smul_def, EvenExt.smul_apply, hoff A C hA hCc hne.symm, mul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : xtop C = x.1 C := by
      simp only [xtop, EvenExt.sum_apply]
      rw [Finset.sum_eq_single C]
      · simp [hCc, EvenExt.eb_apply]
      · intro A _ hne; split_ifs <;> simp [EvenExt.eb_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, hconst (A₀e.1 \ C.1).card A₀e C hA₀ hCc rfl]
    ring
  have hdecomp : x = ⟨xtop, hxtop_mem⟩ + ⟨x.1 - xtop, JSub_mono (Nat.le_succ a) hxhigh_mem⟩ := by
    apply Subtype.ext; apply EvenExt.ext; intro S; simp
  have hfinal : (f x).1 - diagVal A₀e hA₀ • x.1 =
      ((f ⟨xtop, hxtop_mem⟩).1 - diagVal A₀e hA₀ • xtop) +
      (f ⟨x.1 - xtop, JSub_mono (Nat.le_succ a) hxhigh_mem⟩).1 -
      diagVal A₀e hA₀ • (x.1 - xtop) := by
    conv_lhs => rw [hdecomp, map_add]
    apply EvenExt.ext; intro S; simp; ring
  rw [hfinal]
  exact Submodule.sub_mem _ (Submodule.add_mem _ htop_map hhigh_map)
    (JSub_smul_rat _ hxhigh_mem)

/-- Leading-degree scalar theorem for `End_{R_k}(D_a)` when `a < k`:
every `R_k`-endomorphism of `D_a` is a scalar multiple of `id` modulo `D_{a+1}`. -/
lemma end_DSub_scalar {k a : ℕ} (hak : a < k) (f : DSub k a →ₗ[EvenExt k] DSub k a) :
    ∃ c : ℚ, ∀ x : DSub k a, (f x).1 - c • x.1 ∈ DSub k (a + 1) := by
  have hmem : ∀ A : OddSet k, A.1.card = 2 * a + 1 → OddExt.eb A ∈ DSub k a := by
    intro A hA S hS
    have hne : S ≠ A := fun h => by rw [h, hA] at hS; omega
    simp [OddExt.eb_apply, hne]
  have hoff : ∀ (A C : OddSet k) (hA : A.1.card = 2 * a + 1), C.1.card = 2 * a + 1 → C ≠ A →
      (f ⟨OddExt.eb A, hmem A hA⟩).1 C = 0 := by
    intro A C hA hC hCA
    have hne_set : A.1 ≠ C.1 := fun h => hCA (Subtype.ext h.symm)
    have hnot_sub : ¬ (A.1 ⊆ C.1) := fun hsub =>
      hne_set (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨x, hxA, hxC⟩ := Finset.not_subset.1 hnot_sub
    have hxCc : x ∈ C.1ᶜ := Finset.mem_compl.2 hxC
    have hCc_card : C.1ᶜ.card = 2 * (k - a) := by
      have hc : C.1.card + C.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl C.1
      omega
    have hCc_even : Even C.1ᶜ.card := ⟨k - a, by omega⟩
    let w : EvenExt k := EvenExt.eb ⟨C.1ᶜ, hCc_even⟩
    have hwA : w • (⟨OddExt.eb A, hmem A hA⟩ : DSub k a) = 0 := by
      apply Subtype.ext; apply OddExt.toExt_injective
      change OddExt.toExt (w • OddExt.eb A) = OddExt.toExt 0
      rw [OddExt.toExt_smul, EvenExt.toExt_eb, OddExt.toExt_eb, OddExt.toExt_zero,
        ExtAlg.eb_mul_eb, extSign_of_not_disjoint]
      · simp
      · intro hd; exact Finset.disjoint_left.1 hd hxCc hxA
    have hwf : w • (f ⟨OddExt.eb A, hmem A hA⟩).1 = 0 := by
      have := congrArg Subtype.val (map_smul f w ⟨OddExt.eb A, hmem A hA⟩)
      rw [hwA, map_zero] at this
      exact this.symm
    have htop := congrArg (fun z => OddExt.toExt z Finset.univ) hwf
    rw [OddExt.toExt_smul, EvenExt.toExt_eb, OddExt.toExt_zero, ExtAlg.eb_mul_apply] at htop
    have hsub : C.1ᶜ ⊆ Finset.univ := Finset.subset_univ _
    have hsdiff : Finset.univ \ C.1ᶜ = C.1 := by ext z; simp
    rw [if_pos hsub, hsdiff, ExtAlg.zero_apply] at htop
    have hsn : extSign C.1ᶜ C.1 ≠ 0 := extSign_ne_zero disjoint_compl_left
    have hy0 : OddExt.toExt (f ⟨OddExt.eb A, hmem A hA⟩).1 C.1 = 0 :=
      (mul_eq_zero.1 htop).resolve_left hsn
    simpa [OddExt.toExt, C.2] using hy0
  let diagVal (A : OddSet k) (hA : A.1.card = 2 * a + 1) : ℚ :=
    (f ⟨OddExt.eb A, hmem A hA⟩).1 A
  have hadj : ∀ (A₁ A₂ : OddSet k) (h1 : A₁.1.card = 2 * a + 1) (h2 : A₂.1.card = 2 * a + 1)
      (x y : Fin (2 * k + 1)), x ∈ A₁.1 → y ∉ A₁.1 → A₂.1 = insert y (A₁.1.erase x) →
      diagVal A₁ h1 = diagVal A₂ h2 := by
    intro A₁ A₂ h1 h2 x y hx1 hy1 hA2
    have hxy : x ≠ y := fun h => hy1 (h ▸ hx1)
    have hU_card : (insert y A₁.1).card = 2 * a + 2 := by
      rw [Finset.card_insert_of_notMem hy1, h1]
    have hcompl_pos : 0 < (insert y A₁.1)ᶜ.card := by
      have hc : (insert y A₁.1).card + (insert y A₁.1)ᶜ.card = 2 * k + 1 := by
        simpa using Finset.card_add_card_compl (insert y A₁.1)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.1 hcompl_pos
    have hzy : z ≠ y := fun h => (Finset.mem_compl.1 hz) (h ▸ Finset.mem_insert_self y A₁.1)
    have hz1 : z ∉ A₁.1 := fun h => (Finset.mem_compl.1 hz) (Finset.mem_insert_of_mem h)
    have hzx : z ≠ x := fun h => hz1 (h ▸ hx1)
    let U1 : Finset (Fin (2 * k + 1)) := {y, z}
    let U2 : Finset (Fin (2 * k + 1)) := {x, z}
    have hU1_even : Even U1.card := ⟨1, by rw [Finset.card_pair hzy.symm]⟩
    have hU2_even : Even U2.card := ⟨1, by rw [Finset.card_pair hzx.symm]⟩
    have hd1 : Disjoint U1 A₁.1 := by
      rw [Finset.disjoint_left]; intro t ht
      simp only [U1, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hx2 : x ∉ A₂.1 := by rw [hA2]; simp [hxy]
    have hz2 : z ∉ A₂.1 := by
      rw [hA2]; simp only [Finset.mem_insert, Finset.mem_erase, not_or]; exact ⟨hzy, fun h => hz1 h.2⟩
    have hd2 : Disjoint U2 A₂.1 := by
      rw [Finset.disjoint_left]; intro t ht
      simp only [U2, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hunion : U1 ∪ A₁.1 = U2 ∪ A₂.1 := by
      ext t
      simp only [U1, U2, hA2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase]
      by_cases htx : t = x
      · subst htx; simp [hx1]
      · tauto
    set T := U1 ∪ A₁.1
    have heq_in : (algebraMap ℚ (EvenExt k) (extSign U2 A₂.1)) • (EvenExt.eb ⟨U1, hU1_even⟩ •
        (⟨OddExt.eb A₁, hmem A₁ h1⟩ : DSub k a)) =
      (algebraMap ℚ (EvenExt k) (extSign U1 A₁.1)) • (EvenExt.eb ⟨U2, hU2_even⟩ •
        (⟨OddExt.eb A₂, hmem A₂ h2⟩ : DSub k a)) := by
      apply Subtype.ext; apply OddExt.toExt_injective
      change OddExt.toExt ((extSign U2 A₂.1 • (1 : EvenExt k)) • (EvenExt.eb ⟨U1, hU1_even⟩ • OddExt.eb A₁)) =
        OddExt.toExt ((extSign U1 A₁.1 • (1 : EvenExt k)) • (EvenExt.eb ⟨U2, hU2_even⟩ • OddExt.eb A₂))
      rw [OddExt.toExt_smul, OddExt.toExt_smul, OddExt.toExt_smul, OddExt.toExt_smul,
        EvenExt.toExt_smul, EvenExt.toExt_smul, EvenExt.toExt_one, EvenExt.toExt_eb,
        EvenExt.toExt_eb, OddExt.toExt_eb, OddExt.toExt_eb, ExtAlg.eb_mul_eb, ExtAlg.eb_mul_eb]
      simp only [smul_mul_assoc, one_mul, smul_smul]
      rw [mul_comm (extSign U2 A₂.1) (extSign U1 A₁.1)]
      exact congrArg (fun S => (extSign U1 A₁.1 * extSign U2 A₂.1) • ExtAlg.eb S) hunion
    have hf_eq := congrArg (fun v : DSub k a => OddExt.toExt (f v).1 T) heq_in
    simp only [map_smul] at hf_eq
    have hcomp : ∀ (U : Finset (Fin (2 * k + 1))) (hUe : Even U.card)
        (A : OddSet k) (hA : A.1.card = 2 * a + 1) (hd : Disjoint U A.1) (hu : U ∪ A.1 = T),
        OddExt.toExt (EvenExt.eb ⟨U, hUe⟩ • (f ⟨OddExt.eb A, hmem A hA⟩).1) T =
          extSign U A.1 * diagVal A hA := by
      intro U hUe A hA hd hu
      rw [OddExt.toExt_smul, EvenExt.toExt_eb, ExtAlg.eb_mul_apply]
      have hsub : U ⊆ T := hu ▸ Finset.subset_union_left
      have hsd : T \ U = A.1 := by rw [← hu, Finset.union_sdiff_cancel_left hd]
      rw [if_pos hsub, hsd]
      simp [OddExt.toExt, A.2, diagVal]
    have hscale : ∀ (q : ℚ) (z : OddExt k),
        OddExt.toExt (algebraMap ℚ (EvenExt k) q • z) T = q * OddExt.toExt z T := by
      intro q z
      rw [algebraMap_smul, OddExt.toExt_smul_rat, ExtAlg.smul_apply]
    change OddExt.toExt (algebraMap ℚ (EvenExt k) (extSign U2 A₂.1) •
        (EvenExt.eb ⟨U1, hU1_even⟩ • (f ⟨OddExt.eb A₁, hmem A₁ h1⟩).1)) T =
      OddExt.toExt (algebraMap ℚ (EvenExt k) (extSign U1 A₁.1) •
        (EvenExt.eb ⟨U2, hU2_even⟩ • (f ⟨OddExt.eb A₂, hmem A₂ h2⟩).1)) T at hf_eq
    rw [hscale, hscale, hcomp U1 hU1_even A₁ h1 hd1 rfl, hcomp U2 hU2_even A₂ h2 hd2 hunion.symm] at hf_eq
    have hprod_ne : extSign U1 A₁.1 * extSign U2 A₂.1 ≠ 0 :=
      mul_ne_zero (extSign_ne_zero hd1) (extSign_ne_zero hd2)
    have hdiff : (extSign U1 A₁.1 * extSign U2 A₂.1) * (diagVal A₁ h1 - diagVal A₂ h2) = 0 := by
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hprod_ne)
  have hconst : ∀ n : ℕ, ∀ (A₁ A₂ : OddSet k) (h1 : A₁.1.card = 2 * a + 1) (h2 : A₂.1.card = 2 * a + 1),
      (A₁.1 \ A₂.1).card = n → diagVal A₁ h1 = diagVal A₂ h2 := by
    intro n
    induction n with
    | zero =>
      intro A₁ A₂ h1 h2 h0
      have hsub : A₁.1 ⊆ A₂.1 := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h0)
      have heq : A₁ = A₂ := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))
      subst heq; rfl
    | succ n ih =>
      intro A₁ A₂ h1 h2 hcard
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (A₁.1 \ A₂.1).card)
      have hx1 : x ∈ A₁.1 := (Finset.mem_sdiff.1 hx).1
      have hx2 : x ∉ A₂.1 := (Finset.mem_sdiff.1 hx).2
      have hpos1 : 0 < A₁.1.card := Finset.card_pos.2 ⟨x, hx1⟩
      have hne_sub : ¬ (A₂.1 ⊆ A₁.1) := fun hsub => by
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [heq] at hx2; exact hx2 hx1
      obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.1 hne_sub
      set A' : Finset (Fin (2 * k + 1)) := insert y (A₁.1.erase x)
      have hy_not : y ∉ A₁.1.erase x := fun h => hy1 (Finset.mem_erase.1 h).2
      have hA'_card : A'.card = 2 * a + 1 := by
        rw [Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hx1]; omega
      have hA'_odd : Odd A'.card := ⟨a, by omega⟩
      have hsdiff : A' \ A₂.1 = (A₁.1 \ A₂.1).erase x := by
        ext z
        simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hzx, hz1⟩), hz2⟩
          · exact absurd hy2 hz2
          · exact ⟨hzx, hz1, hz2⟩
        · rintro ⟨hzx, hz1, hz2⟩
          exact ⟨Or.inr ⟨hzx, hz1⟩, hz2⟩
      have hcard' : (A' \ A₂.1).card = n := by
        rw [hsdiff, Finset.card_erase_of_mem hx]; omega
      exact (hadj A₁ ⟨A', hA'_odd⟩ h1 hA'_card x y hx1 hy1 rfl).trans
        (ih ⟨A', hA'_odd⟩ A₂ hA'_card h2 hcard')
  have hexA0 : ∃ A₀ : Finset (Fin (2 * k + 1)), A₀.card = 2 * a + 1 := by
    have hle : 2 * a + 1 ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp; omega
    obtain ⟨A₀, _, hA₀⟩ := Finset.exists_subset_card_eq hle
    exact ⟨A₀, hA₀⟩
  obtain ⟨A₀, hA₀⟩ := hexA0
  let A₀o : OddSet k := ⟨A₀, ⟨a, by omega⟩⟩
  refine ⟨diagVal A₀o hA₀, fun x => ?_⟩
  let xtop : OddExt k := ∑ A : OddSet k, if A.1.card = 2 * a + 1 then x.1 A • OddExt.eb A else 0
  have hxtop_mem : xtop ∈ DSub k a := by
    refine Submodule.sum_mem _ fun A _ => ?_
    split_ifs with hA
    · exact DSub_smul_rat (x.1 A) (hmem A hA)
    · exact Submodule.zero_mem _
  have hxhigh_mem : x.1 - xtop ∈ DSub k (a + 1) := by
    intro S hS
    simp only [OddExt.sub_apply, xtop, OddExt.sum_apply]
    have hval : (∑ A : OddSet k, (if A.1.card = 2 * a + 1 then x.1 A • OddExt.eb A else 0) S) =
        if S.1.card = 2 * a + 1 then x.1 S else 0 := by
      rw [Finset.sum_eq_single S]
      · split_ifs <;> simp [OddExt.eb_apply]
      · intro A _ hne
        split_ifs <;> simp [OddExt.eb_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval]
    by_cases hcard : S.1.card = 2 * a + 1
    · rw [if_pos hcard, sub_self]
    · have hlt : S.1.card < 2 * a + 1 := by obtain ⟨r, hr⟩ := S.2; omega
      rw [if_neg hcard, x.2 S hlt, sub_zero]
  have hhigh_map : (f ⟨x.1 - xtop, DSub_mono (Nat.le_succ a) hxhigh_mem⟩).1 ∈ DSub k (a + 1) := by
    let g : DSub k (a + 1) →ₗ[EvenExt k] DSub k a :=
      f.comp (Submodule.inclusion (DSub_mono (Nat.le_succ a)))
    exact map_DSub_to_DSub_gt (Nat.lt_succ_self a) g ⟨x.1 - xtop, hxhigh_mem⟩
  have htop_map : (f ⟨xtop, hxtop_mem⟩).1 - diagVal A₀o hA₀ • xtop ∈ DSub k (a + 1) := by
    intro C hC
    by_cases hlt : C.1.card < 2 * a + 1
    · simp only [OddExt.sub_apply, OddExt.smul_rat_apply]
      rw [(f ⟨xtop, hxtop_mem⟩).2 C hlt, hxtop_mem C hlt, mul_zero, sub_zero]
    have hCc : C.1.card = 2 * a + 1 := by obtain ⟨r, hr⟩ := C.2; omega
    have hsum_eq : (⟨xtop, hxtop_mem⟩ : DSub k a) =
        ∑ A : OddSet k, if hA : A.1.card = 2 * a + 1 then
          (algebraMap ℚ (EvenExt k) (x.1 A)) • (⟨OddExt.eb A, hmem A hA⟩ : DSub k a) else 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, xtop]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with hA
      · change x.1 A • OddExt.eb A = (algebraMap ℚ (EvenExt k) (x.1 A)) • OddExt.eb A
        rw [algebraMap_smul]
      · rfl
    rw [hsum_eq, map_sum]
    simp only [OddExt.sub_apply, OddExt.smul_rat_apply, Submodule.coe_sum, OddExt.sum_apply]
    have h1 : (∑ A : OddSet k, (f (if hA : A.1.card = 2 * a + 1 then
          (algebraMap ℚ (EvenExt k) (x.1 A)) • (⟨OddExt.eb A, hmem A hA⟩ : DSub k a) else 0)).1 C) =
        x.1 C * diagVal C hCc := by
      rw [Finset.sum_eq_single C]
      · simp only [hCc, dite_true, map_smul]
        change (algebraMap ℚ (EvenExt k) (x.1 C) • (f ⟨OddExt.eb C, hmem C hCc⟩).1) C = _
        rw [algebraMap_smul, OddExt.smul_rat_apply]
      · intro A _ hne
        split_ifs with hA
        · simp only [map_smul]
          change (algebraMap ℚ (EvenExt k) (x.1 A) • (f ⟨OddExt.eb A, hmem A hA⟩).1) C = 0
          rw [algebraMap_smul, OddExt.smul_rat_apply, hoff A C hA hCc hne.symm, mul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : xtop C = x.1 C := by
      simp only [xtop, OddExt.sum_apply]
      rw [Finset.sum_eq_single C]
      · simp [hCc, OddExt.eb_apply]
      · intro A _ hne; split_ifs <;> simp [OddExt.eb_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, hconst (A₀o.1 \ C.1).card A₀o C hA₀ hCc rfl]
    ring
  have hdecomp : x = ⟨xtop, hxtop_mem⟩ + ⟨x.1 - xtop, DSub_mono (Nat.le_succ a) hxhigh_mem⟩ := by
    apply Subtype.ext; apply OddExt.ext; intro S; simp
  have hfinal : (f x).1 - diagVal A₀o hA₀ • x.1 =
      ((f ⟨xtop, hxtop_mem⟩).1 - diagVal A₀o hA₀ • xtop) +
      (f ⟨x.1 - xtop, DSub_mono (Nat.le_succ a) hxhigh_mem⟩).1 -
      diagVal A₀o hA₀ • (x.1 - xtop) := by
    conv_lhs => rw [hdecomp, map_add]
    apply OddExt.ext; intro S; simp; ring
  rw [hfinal]
  exact Submodule.sub_mem _ (Submodule.add_mem _ htop_map hhigh_map)
    (DSub_smul_rat _ hxhigh_mem)

end ExtData

end PartExt

section PartDer

namespace PairDef

open CategoryTheory Helper8 Helper8.Tri Helper10 Helper13 Helper16 Helper17 ExtData
open OMA.S_mo_264844

/-- The duplicated algebra `T_k = Tri R_k D_k R_k = [[R_k, 0], [D_k, R_k]]`. -/
abbrev DupAlg (k : ℕ) : Type := Tri (EvenExt k) (OddExt k) (EvenExt k)

/-- The `(T_k, R_k)`-bimodule `X_k = R_k` (left `T_k` acts via `πS`, right `R_k` by multiplication). -/
structure BimodX (k : ℕ) where
  val : EvenExt k

/-- The `(R_k, T_k)`-bimodule `Y_k = R_k` (left `R_k` by multiplication, right `T_k` acts via `πS`). -/
structure BimodY (k : ℕ) where
  val : EvenExt k

namespace BimodX

variable {k : ℕ}

lemma ext {x y : BimodX k} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

instance : AddCommGroup (BimodX k) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_zsmul _)
  zsmul_succ' n a := ext (by
    change ((n.succ : ℕ) : ℤ) • a.val = ((n : ℕ) : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    change (Int.negSucc n : ℤ) • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])

@[simp] lemma zero_val : (0 : BimodX k).val = 0 := rfl
@[simp] lemma add_val (x y : BimodX k) : (x + y).val = x.val + y.val := rfl

instance : Module ℚ (BimodX k) where
  smul q x := ⟨q • x.val⟩
  one_smul _ := ext (one_smul ℚ _)
  mul_smul a b _ := ext (mul_smul a b _)
  smul_zero a := ext (smul_zero a)
  smul_add a _ _ := ext (smul_add a _ _)
  add_smul a b _ := ext (add_smul a b _)
  zero_smul _ := ext (zero_smul ℚ _)

def equivEven : BimodX k ≃ₗ[ℚ] EvenExt k where
  toFun x := x.val
  invFun r := ⟨r⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℚ (BimodX k) := Module.Finite.equiv equivEven.symm

instance : Module (DupAlg k) (BimodX k) where
  smul t x := ⟨t.s * x.val⟩
  one_smul _ := ext (one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _)
  zero_smul _ := ext (zero_mul _)

instance : Module (EvenExt k)ᵐᵒᵖ (BimodX k) where
  smul r x := ⟨MulOpposite.unop r * x.val⟩
  one_smul x := ext (one_mul _)
  mul_smul r s x := ext (by
    change (MulOpposite.unop s * MulOpposite.unop r) * x.val =
      MulOpposite.unop r * (MulOpposite.unop s * x.val)
    rw [mul_comm (MulOpposite.unop s), mul_assoc])
  smul_zero r := ext (mul_zero _)
  smul_add r x y := ext (mul_add _ _ _)
  add_smul r s x := ext (add_mul _ _ _)
  zero_smul x := ext (zero_mul _)

instance : SMulCommClass (DupAlg k) (EvenExt k)ᵐᵒᵖ (BimodX k) :=
  ⟨fun t r x => ext (by
    change t.s * (MulOpposite.unop r * x.val) = MulOpposite.unop r * (t.s * x.val)
    rw [← mul_assoc, mul_comm t.s, mul_assoc])⟩

instance : IsScalarTower ℚ (DupAlg k) (BimodX k) :=
  ⟨fun q t x => ext (by change (q • t.s) * x.val = q • (t.s * x.val); rw [smul_mul_assoc])⟩

instance : IsScalarTower ℚ (EvenExt k)ᵐᵒᵖ (BimodX k) :=
  ⟨fun q r x => ext (by
    change (q • MulOpposite.unop r) * x.val = q • (MulOpposite.unop r * x.val)
    rw [smul_mul_assoc])⟩

@[simp] lemma smul_dup_val (t : DupAlg k) (x : BimodX k) : (t • x).val = t.s * x.val := rfl
@[simp] lemma smul_op_val (r : (EvenExt k)ᵐᵒᵖ) (x : BimodX k) :
    (r • x).val = MulOpposite.unop r * x.val := rfl

end BimodX

namespace BimodY

variable {k : ℕ}

lemma ext {x y : BimodY k} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

instance : AddCommGroup (BimodY k) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  nsmul_zero a := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_zsmul _)
  zsmul_succ' n a := ext (by
    change ((n.succ : ℕ) : ℤ) • a.val = ((n : ℕ) : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext (by
    change (Int.negSucc n : ℤ) • a.val = -(((n.succ : ℕ) : ℤ) • a.val)
    rw [negSucc_zsmul, natCast_zsmul])

@[simp] lemma zero_val : (0 : BimodY k).val = 0 := rfl
@[simp] lemma add_val (x y : BimodY k) : (x + y).val = x.val + y.val := rfl

instance : Module ℚ (BimodY k) where
  smul q x := ⟨q • x.val⟩
  one_smul _ := ext (one_smul ℚ _)
  mul_smul a b _ := ext (mul_smul a b _)
  smul_zero a := ext (smul_zero a)
  smul_add a _ _ := ext (smul_add a _ _)
  add_smul a b _ := ext (add_smul a b _)
  zero_smul _ := ext (zero_smul ℚ _)

def equivEven : BimodY k ≃ₗ[ℚ] EvenExt k where
  toFun x := x.val
  invFun r := ⟨r⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℚ (BimodY k) := Module.Finite.equiv equivEven.symm

instance : Module (EvenExt k) (BimodY k) where
  smul r y := ⟨r * y.val⟩
  one_smul _ := ext (one_mul _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _)
  smul_zero _ := ext (mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _)
  add_smul _ _ _ := ext (add_mul _ _ _)
  zero_smul _ := ext (zero_mul _)

instance : Module (DupAlg k)ᵐᵒᵖ (BimodY k) where
  smul t y := ⟨(MulOpposite.unop t).s * y.val⟩
  one_smul y := ext (one_mul _)
  mul_smul t₁ t₂ y := ext (by
    change ((MulOpposite.unop t₂).s * (MulOpposite.unop t₁).s) * y.val =
      (MulOpposite.unop t₁).s * ((MulOpposite.unop t₂).s * y.val)
    rw [mul_comm (MulOpposite.unop t₂).s, mul_assoc])
  smul_zero t := ext (mul_zero _)
  smul_add t y₁ y₂ := ext (mul_add _ _ _)
  add_smul t₁ t₂ y := ext (add_mul _ _ _)
  zero_smul y := ext (zero_mul _)

instance : SMulCommClass (EvenExt k) (DupAlg k)ᵐᵒᵖ (BimodY k) :=
  ⟨fun r t y => ext (by
    change r * ((MulOpposite.unop t).s * y.val) = (MulOpposite.unop t).s * (r * y.val)
    rw [← mul_assoc, mul_comm r, mul_assoc])⟩

instance : IsScalarTower ℚ (EvenExt k) (BimodY k) :=
  ⟨fun q r y => ext (by change (q • r) * y.val = q • (r * y.val); rw [smul_mul_assoc])⟩

instance : IsScalarTower ℚ (DupAlg k)ᵐᵒᵖ (BimodY k) :=
  ⟨fun q t y => ext (by
    change (q • (MulOpposite.unop t).s) * y.val = q • ((MulOpposite.unop t).s * y.val)
    rw [smul_mul_assoc])⟩

@[simp] lemma smul_even_val (r : EvenExt k) (y : BimodY k) : (r • y).val = r * y.val := rfl
@[simp] lemma smul_op_val (t : (DupAlg k)ᵐᵒᵖ) (y : BimodY k) :
    (t • y).val = (MulOpposite.unop t).s * y.val := rfl

end BimodY

/-- The high-repdim 3-simple algebra `A_k = Tri R_k X_k T_k`. -/
abbrev AlgA (k : ℕ) : Type := Tri (EvenExt k) (BimodX k) (DupAlg k)

/-- The low-repdim 3-simple algebra `B_k = Tri T_k Y_k R_k`. -/
abbrev AlgB (k : ℕ) : Type := Tri (DupAlg k) (BimodY k) (EvenExt k)

theorem hasNSimples_dup (k : ℕ) : HasNSimples (DupAlg k) 2 :=
  hasNSimples_tri_add (hasNSimples_local (EvenExt k)) (hasNSimples_local (EvenExt k))

theorem hasNSimples_algA (k : ℕ) : HasNSimples (AlgA k) 3 :=
  hasNSimples_tri_add (hasNSimples_local (EvenExt k)) (hasNSimples_dup k)

theorem hasNSimples_algB (k : ℕ) : HasNSimples (AlgB k) 3 :=
  hasNSimples_tri_add (hasNSimples_dup k) (hasNSimples_local (EvenExt k))

section Reflection

variable (k : ℕ)

/-- Duplicate an `R_k`-module `U` into a `B_k`-module `(U, 0, U, 0, id)`. -/
def DupBObj (U : Type) : Type := U × U

instance (U : Type) [AddCommGroup U] : AddCommGroup (DupBObj U) :=
  inferInstanceAs (AddCommGroup (U × U))

instance (U : Type) [AddCommGroup U] [Module (EvenExt k) U] : Module (AlgB k) (DupBObj U) where
  smul b p := (b.s.s • p.1, b.x.val • p.1 + b.r • p.2)
  one_smul p := Prod.ext (one_smul (EvenExt k) p.1)
    (by change (0 : EvenExt k) • p.1 + (1 : EvenExt k) • p.2 = p.2; rw [zero_smul, zero_add, one_smul])
  mul_smul b₁ b₂ p := Prod.ext (mul_smul b₁.s.s b₂.s.s p.1)
    (by
      change (b₂.s.s * b₁.x.val + b₁.r * b₂.x.val) • p.1 + (b₁.r * b₂.r) • p.2 =
        b₁.x.val • (b₂.s.s • p.1) + b₁.r • (b₂.x.val • p.1 + b₂.r • p.2)
      rw [add_smul, mul_comm b₂.s.s, mul_smul, mul_smul, smul_add, mul_smul, add_assoc])
  smul_zero b := Prod.ext (smul_zero b.s.s)
    (by change b.x.val • (0 : U) + b.r • (0 : U) = 0; rw [smul_zero, smul_zero, add_zero])
  smul_add b p q := Prod.ext (smul_add b.s.s p.1 q.1)
    (by
      change b.x.val • (p.1 + q.1) + b.r • (p.2 + q.2) =
        (b.x.val • p.1 + b.r • p.2) + (b.x.val • q.1 + b.r • q.2)
      rw [smul_add, smul_add]; abel)
  add_smul b₁ b₂ p := Prod.ext (add_smul b₁.s.s b₂.s.s p.1)
    (by
      change (b₁.x.val + b₂.x.val) • p.1 + (b₁.r + b₂.r) • p.2 =
        (b₁.x.val • p.1 + b₁.r • p.2) + (b₂.x.val • p.1 + b₂.r • p.2)
      rw [add_smul, add_smul]; abel)
  zero_smul p := Prod.ext (zero_smul (EvenExt k) p.1)
    (by change (0 : EvenExt k) • p.1 + (0 : EvenExt k) • p.2 = 0; rw [zero_smul, zero_smul, add_zero])

def dupBMap {U V : Type} [AddCommGroup U] [Module (EvenExt k) U]
    [AddCommGroup V] [Module (EvenExt k) V] (f : U →ₗ[EvenExt k] V) :
    DupBObj U →ₗ[AlgB k] DupBObj V where
  toFun p := (f p.1, f p.2)
  map_add' p q := Prod.ext (f.map_add p.1 q.1) (f.map_add p.2 q.2)
  map_smul' b p := Prod.ext (f.map_smul b.s.s p.1)
    (by
      change f (b.x.val • p.1 + b.r • p.2) = b.x.val • f p.1 + b.r • f p.2
      rw [f.map_add, f.map_smul, f.map_smul])

def dupBFunctor : ModuleCat.{0} (EvenExt k) ⥤ ModuleCat.{0} (AlgB k) where
  obj U := ModuleCat.of (AlgB k) (DupBObj U)
  map f := ModuleCat.ofHom (dupBMap k f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (dupBFunctor k).Additive where map_add := rfl

lemma dupBFunctor_exact (T : ShortComplex (ModuleCat.{0} (EvenExt k))) (h : T.Exact) :
    (T.map (dupBFunctor k)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  intro p
  constructor
  · intro hp
    obtain ⟨a1, ha1⟩ := (h p.1).1 (congrArg Prod.fst hp)
    obtain ⟨a2, ha2⟩ := (h p.2).1 (congrArg Prod.snd hp)
    exact ⟨(a1, a2), Prod.ext ha1 ha2⟩
  · rintro ⟨a, rfl⟩
    exact Prod.ext ((h _).2 ⟨a.1, rfl⟩) ((h _).2 ⟨a.2, rfl⟩)

instance : Limits.PreservesFiniteLimits (dupBFunctor k) := by
  have := ((Functor.exact_tfae (dupBFunctor k)).out 1 3).mp (dupBFunctor_exact k)
  exact this.1

instance : Limits.PreservesFiniteColimits (dupBFunctor k) := by
  have := ((Functor.exact_tfae (dupBFunctor k)).out 1 3).mp (dupBFunctor_exact k)
  exact this.2

/-- Duplicate an `R_k`-module `V` into an `A_k`-module `(V, V, 0, id, 0)`. -/
def DupAObj (V : Type) : Type := V × V

instance (V : Type) [AddCommGroup V] : AddCommGroup (DupAObj V) :=
  inferInstanceAs (AddCommGroup (V × V))

instance (V : Type) [AddCommGroup V] [Module (EvenExt k) V] : Module (AlgA k) (DupAObj V) where
  smul a p := (a.s • p.1, a.x.val • p.1 + a.r.s • p.2)
  one_smul p := Prod.ext (one_smul (EvenExt k) p.1)
    (by change (0 : EvenExt k) • p.1 + (1 : EvenExt k) • p.2 = p.2; rw [zero_smul, zero_add, one_smul])
  mul_smul a₁ a₂ p := Prod.ext (mul_smul a₁.s a₂.s p.1)
    (by
      change (a₂.s * a₁.x.val + a₁.r.s * a₂.x.val) • p.1 + (a₁.r.s * a₂.r.s) • p.2 =
        a₁.x.val • (a₂.s • p.1) + a₁.r.s • (a₂.x.val • p.1 + a₂.r.s • p.2)
      rw [add_smul, mul_comm a₂.s, mul_smul, mul_smul, smul_add, mul_smul, add_assoc])
  smul_zero a := Prod.ext (smul_zero a.s)
    (by change a.x.val • (0 : V) + a.r.s • (0 : V) = 0; rw [smul_zero, smul_zero, add_zero])
  smul_add a p q := Prod.ext (smul_add a.s p.1 q.1)
    (by
      change a.x.val • (p.1 + q.1) + a.r.s • (p.2 + q.2) =
        (a.x.val • p.1 + a.r.s • p.2) + (a.x.val • q.1 + a.r.s • q.2)
      rw [smul_add, smul_add]; abel)
  add_smul a₁ a₂ p := Prod.ext (add_smul a₁.s a₂.s p.1)
    (by
      change (a₁.x.val + a₂.x.val) • p.1 + (a₁.r.s + a₂.r.s) • p.2 =
        (a₁.x.val • p.1 + a₁.r.s • p.2) + (a₂.x.val • p.1 + a₂.r.s • p.2)
      rw [add_smul, add_smul]; abel)
  zero_smul p := Prod.ext (zero_smul (EvenExt k) p.1)
    (by change (0 : EvenExt k) • p.1 + (0 : EvenExt k) • p.2 = 0; rw [zero_smul, zero_smul, add_zero])

def dupAMap {U V : Type} [AddCommGroup U] [Module (EvenExt k) U]
    [AddCommGroup V] [Module (EvenExt k) V] (f : U →ₗ[EvenExt k] V) :
    DupAObj U →ₗ[AlgA k] DupAObj V where
  toFun p := (f p.1, f p.2)
  map_add' p q := Prod.ext (f.map_add p.1 q.1) (f.map_add p.2 q.2)
  map_smul' a p := Prod.ext (f.map_smul a.s p.1)
    (by
      change f (a.x.val • p.1 + a.r.s • p.2) = a.x.val • f p.1 + a.r.s • f p.2
      rw [f.map_add, f.map_smul, f.map_smul])

def dupAFunctor : ModuleCat.{0} (EvenExt k) ⥤ ModuleCat.{0} (AlgA k) where
  obj V := ModuleCat.of (AlgA k) (DupAObj V)
  map f := ModuleCat.ofHom (dupAMap k f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (dupAFunctor k).Additive where map_add := rfl

lemma dupAFunctor_exact (T : ShortComplex (ModuleCat.{0} (EvenExt k))) (h : T.Exact) :
    (T.map (dupAFunctor k)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at h ⊢
  intro p
  constructor
  · intro hp
    obtain ⟨a1, ha1⟩ := (h p.1).1 (congrArg Prod.fst hp)
    obtain ⟨a2, ha2⟩ := (h p.2).1 (congrArg Prod.snd hp)
    exact ⟨(a1, a2), Prod.ext ha1 ha2⟩
  · rintro ⟨a, rfl⟩
    exact Prod.ext ((h _).2 ⟨a.1, rfl⟩) ((h _).2 ⟨a.2, rfl⟩)

instance : Limits.PreservesFiniteLimits (dupAFunctor k) := by
  have := ((Functor.exact_tfae (dupAFunctor k)).out 1 3).mp (dupAFunctor_exact k)
  exact this.1

instance : Limits.PreservesFiniteColimits (dupAFunctor k) := by
  have := ((Functor.exact_tfae (dupAFunctor k)).out 1 3).mp (dupAFunctor_exact k)
  exact this.2

/-- The four exact reflection functors between `AlgA k` and `AlgB k`. -/
noncomputable def F₁ : ModuleCat.{0} (AlgA k) ⥤ ModuleCat.{0} (AlgB k) :=
  cornerFunctor₁ (EvenExt k) (BimodX k) (DupAlg k) ⋙ dupBFunctor k

noncomputable def F₂ : ModuleCat.{0} (AlgA k) ⥤ ModuleCat.{0} (AlgB k) :=
  cornerFunctor₂ (EvenExt k) (BimodX k) (DupAlg k) ⋙ resS (DupAlg k) (BimodY k) (EvenExt k)

noncomputable def G₁ : ModuleCat.{0} (AlgB k) ⥤ ModuleCat.{0} (AlgA k) :=
  cornerFunctor₁ (DupAlg k) (BimodY k) (EvenExt k) ⋙ resR (EvenExt k) (BimodX k) (DupAlg k)

noncomputable def G₂ : ModuleCat.{0} (AlgB k) ⥤ ModuleCat.{0} (AlgA k) :=
  cornerFunctor₂ (DupAlg k) (BimodY k) (EvenExt k) ⋙ dupAFunctor k

instance : (F₁ k).Additive := inferInstanceAs (_ ⋙ _).Additive
instance : (F₂ k).Additive := inferInstanceAs (_ ⋙ _).Additive
instance : (G₁ k).Additive := inferInstanceAs (_ ⋙ _).Additive
instance : (G₂ k).Additive := inferInstanceAs (_ ⋙ _).Additive

instance : Limits.PreservesFiniteLimits (F₁ k) := inferInstanceAs (Limits.PreservesFiniteLimits (_ ⋙ _))
instance : Limits.PreservesFiniteColimits (F₁ k) := inferInstanceAs (Limits.PreservesFiniteColimits (_ ⋙ _))
instance : Limits.PreservesFiniteLimits (F₂ k) := inferInstanceAs (Limits.PreservesFiniteLimits (_ ⋙ _))
instance : Limits.PreservesFiniteColimits (F₂ k) := inferInstanceAs (Limits.PreservesFiniteColimits (_ ⋙ _))
instance : Limits.PreservesFiniteLimits (G₁ k) := inferInstanceAs (Limits.PreservesFiniteLimits (_ ⋙ _))
instance : Limits.PreservesFiniteColimits (G₁ k) := inferInstanceAs (Limits.PreservesFiniteColimits (_ ⋙ _))
instance : Limits.PreservesFiniteLimits (G₂ k) := inferInstanceAs (Limits.PreservesFiniteLimits (_ ⋙ _))
instance : Limits.PreservesFiniteColimits (G₂ k) := inferInstanceAs (Limits.PreservesFiniteColimits (_ ⋙ _))

/-- The connecting arrow `⟨0, ⟨1⟩, 0⟩` in `AlgA k`. -/
def arrowA : AlgA k := ⟨0, ⟨1⟩, 0⟩

/-- The connecting arrow `⟨0, ⟨1⟩, 0⟩` in `AlgB k`. -/
def arrowB : AlgB k := ⟨0, ⟨1⟩, 0⟩

lemma arrowA_mem_corner₂ (M : ModuleCat.{0} (AlgA k)) (m : M) :
    arrowA k • m ∈ corner₂ (EvenExt k) (BimodX k) (DupAlg k) M :=
  smul_mem_corner₂ (S := EvenExt k) (⟨1⟩ : BimodX k) (0 : DupAlg k) m

lemma arrowB_mem_corner₂ (N : ModuleCat.{0} (AlgB k)) (n : N) :
    arrowB k • n ∈ corner₂ (DupAlg k) (BimodY k) (EvenExt k) N :=
  smul_mem_corner₂ (S := DupAlg k) (⟨1⟩ : BimodY k) (0 : EvenExt k) n

/-- Natural transformation `θ : F₁ ⟶ F₂`. -/
noncomputable def θ : F₁ k ⟶ F₂ k where
  app M := ModuleCat.ofHom (X := (F₁ k).obj M) (Y := (F₂ k).obj M)
    { toFun := fun p => show (F₂ k).obj M from ⟨arrowA k • p.1.1, arrowA_mem_corner₂ k M p.1.1⟩
      map_add' := fun p q => Subtype.ext (smul_add (arrowA k) p.1.1 q.1.1)
      map_smul' := fun b p => Subtype.ext (by
        change arrowA k • ((⟨b.s.s, 0, 0⟩ : AlgA k) • p.1.1) =
          (⟨0, 0, b.s⟩ : AlgA k) • (arrowA k • p.1.1)
        rw [← mul_smul, ← mul_smul]
        congr 1
        refine ext' (by simp [arrowA]) (BimodX.ext ?_) (by simp [arrowA])
        change b.s.s * 1 + (0 : DupAlg k).s * 0 = 0 * 0 + b.s.s * 1
        simp) }
  naturality M M' f := by
    ext p
    exact Subtype.ext (map_smul f.hom (arrowA k) p.1.1).symm

/-- Natural transformation `ω : G₁ ⟶ G₂`. -/
noncomputable def ω : G₁ k ⟶ G₂ k where
  app N := ModuleCat.ofHom (X := (G₁ k).obj N) (Y := (G₂ k).obj N)
    { toFun := fun w =>
        show (G₂ k).obj N from
          ((0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N),
           ⟨arrowB k • w.1, arrowB_mem_corner₂ k N w.1⟩)
      map_add' := fun w₁ w₂ => Prod.ext (add_zero 0).symm (Subtype.ext (smul_add (arrowB k) w₁.1 w₂.1))
      map_smul' := fun a w => Prod.ext (by
        change (0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N) = a.s • 0
        rw [smul_zero])
        (Subtype.ext (by
          change arrowB k • ((⟨a.r, 0, 0⟩ : AlgB k) • w.1) =
            (⟨0, 0, a.x.val⟩ : AlgB k) • (0 : N) + (⟨0, 0, a.r.s⟩ : AlgB k) • (arrowB k • w.1)
          rw [smul_zero, zero_add, ← mul_smul, ← mul_smul]
          congr 1
          refine ext' (by simp [arrowB]) (BimodY.ext ?_) (by simp [arrowB])
          change a.r.s * 1 + 0 * 0 = (0 : DupAlg k).s * 0 + a.r.s * 1
          simp)) }
  naturality N N' f := by
    ext w
    exact Prod.ext (Subtype.ext (map_zero f.hom).symm)
      (Subtype.ext (map_smul f.hom (arrowB k) w.1).symm)

/-- Natural transformation `p : F₂ ⋙ G₁ ⟶ 𝟭 (Mod A_k)`. -/
noncomputable def pNat : F₂ k ⋙ G₁ k ⟶ 𝟭 (ModuleCat.{0} (AlgA k)) where
  app M := ModuleCat.ofHom (X := (F₂ k ⋙ G₁ k).obj M) (Y := M)
    { toFun := fun w => (show corner₂ (EvenExt k) (BimodX k) (DupAlg k) M from w.1).1
      map_add' := fun _ _ => rfl
      map_smul' := fun a w => by
        let w0 : corner₂ (EvenExt k) (BimodX k) (DupAlg k) M := w.1
        change ((⟨0, 0, a.r⟩ : AlgA k) • w0.1 : M) = a • w0.1
        have hw : (e₂ : AlgA k) • w0.1 = w0.1 := w0.2
        rw [← hw, ← mul_smul, ← mul_smul]
        congr 1
        exact ext' (by simp [e₂]) (by simp [e₂]) (by simp [e₂]) }
  naturality _ _ _ := rfl

/-- Natural transformation `q : F₁ ⋙ G₂ ⟶ 𝟭 (Mod A_k)`. -/
noncomputable def qNat : F₁ k ⋙ G₂ k ⟶ 𝟭 (ModuleCat.{0} (AlgA k)) where
  app M := ModuleCat.ofHom (X := (F₁ k ⋙ G₂ k).obj M) (Y := M)
    { toFun := fun v => v.1.1.2.1 + arrowA k • v.2.1.2.1
      map_add' := fun v w => by
        change (v.1.1.2.1 + w.1.1.2.1) + arrowA k • (v.2.1.2.1 + w.2.1.2.1) =
          (v.1.1.2.1 + arrowA k • v.2.1.2.1) + (w.1.1.2.1 + arrowA k • w.2.1.2.1)
        rw [smul_add]; abel
      map_smul' := fun a v => by
        have hsmul1 : ∀ (r : EvenExt k)
            (u : corner₂ (DupAlg k) (BimodY k) (EvenExt k) ((F₁ k).obj M)),
            (r • u).1.2.1 = (⟨r, 0, 0⟩ : AlgA k) • u.1.2.1 := fun r u => by
          change ((0 : EvenExt k) • u.1.1 + r • u.1.2).1 = _
          rw [zero_smul, zero_add]; rfl
        let v1 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) ((F₁ k).obj M) := v.1
        let v2 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) ((F₁ k).obj M) := v.2
        have h1 : (a.s • v1).1.2.1 = (⟨a.s, 0, 0⟩ : AlgA k) • v1.1.2.1 := hsmul1 a.s v1
        have h2 : (a.x.val • v1 + a.r.s • v2).1.2.1 =
            (⟨a.x.val, 0, 0⟩ : AlgA k) • v1.1.2.1 + (⟨a.r.s, 0, 0⟩ : AlgA k) • v2.1.2.1 := by
          change (a.x.val • v1).1.2.1 + (a.r.s • v2).1.2.1 = _
          rw [hsmul1 a.x.val v1, hsmul1 a.r.s v2]
        change (a.s • v1).1.2.1 + arrowA k • (a.x.val • v1 + a.r.s • v2).1.2.1 =
          a • (v1.1.2.1 + arrowA k • v2.1.2.1)
        rw [h1, h2, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul]
        have hv1 : (e₁ : AlgA k) • v1.1.2.1 = v1.1.2.1 := v1.1.2.2
        have heq1 : (⟨a.s, 0, 0⟩ : AlgA k) • v1.1.2.1 +
            (arrowA k * ⟨a.x.val, 0, 0⟩) • v1.1.2.1 = a • v1.1.2.1 := by
          rw [← add_smul, ← hv1, ← mul_smul, ← mul_smul]
          congr 1
          refine ext' (by simp [e₁, arrowA]) (BimodX.ext ?_) (by simp [e₁, arrowA])
          simp [e₁, arrowA]
        have heq2 : (arrowA k * ⟨a.r.s, 0, 0⟩) • v2.1.2.1 = (a * arrowA k) • v2.1.2.1 := by
          congr 1
          refine ext' (by simp [arrowA]) (BimodX.ext ?_) (by simp [arrowA])
          simp [arrowA]
        rw [← add_assoc, heq1, heq2] }
  naturality M M' f := by
    ext v
    change f.hom v.1.1.2.1 + arrowA k • f.hom v.2.1.2.1 =
      f.hom (v.1.1.2.1 + arrowA k • v.2.1.2.1)
    rw [map_add, map_smul]

/-- Natural transformation `i : 𝟭 (Mod B_k) ⟶ G₂ ⋙ F₁`. -/
noncomputable def iNat : 𝟭 (ModuleCat.{0} (AlgB k)) ⟶ G₂ k ⋙ F₁ k where
  app N := ModuleCat.ofHom (X := N) (Y := (G₂ k ⋙ F₁ k).obj N)
    { toFun := fun n =>
        let z0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N := 0
        let c1 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N :=
          ⟨arrowB k • n, arrowB_mem_corner₂ k N n⟩
        let c2 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N :=
          ⟨(e₂ : AlgB k) • n, smul_mem_corner₂ (0 : BimodY k) (1 : EvenExt k) n⟩
        (⟨(c1, z0),
          Prod.ext (one_smul (EvenExt k) c1) (by
            change (0 : EvenExt k) • c1 + (0 : EvenExt k) • z0 = z0
            rw [zero_smul, zero_smul, add_zero])⟩,
         ⟨(c2, z0),
          Prod.ext (one_smul (EvenExt k) c2) (by
            change (0 : EvenExt k) • c2 + (0 : EvenExt k) • z0 = z0
            rw [zero_smul, zero_smul, add_zero])⟩)
      map_add' := fun n₁ n₂ => Prod.ext
        (Subtype.ext (Prod.ext (Subtype.ext (smul_add (arrowB k) n₁ n₂)) (add_zero 0).symm))
        (Subtype.ext (Prod.ext (Subtype.ext (smul_add (e₂ : AlgB k) n₁ n₂)) (add_zero 0).symm))
      map_smul' := fun b n => by
        refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
          (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
        · change arrowB k • (b • n) = (⟨0, 0, b.s.s⟩ : AlgB k) • (arrowB k • n)
          rw [← mul_smul, ← mul_smul]
          congr 1
          refine ext' (by simp [arrowB]) (BimodY.ext ?_) (by simp [arrowB])
          simp [arrowB]
        · change (0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N) =
            (0 : EvenExt k) • _ + (0 : EvenExt k) • (0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N)
          rw [zero_smul, zero_smul, add_zero]
        · change (e₂ : AlgB k) • (b • n) =
            (⟨0, 0, b.x.val⟩ : AlgB k) • (arrowB k • n) +
              (⟨0, 0, b.r⟩ : AlgB k) • ((e₂ : AlgB k) • n)
          rw [← mul_smul, ← mul_smul, ← mul_smul, ← add_smul]
          congr 1
          refine ext' (by simp [e₂, arrowB]) (BimodY.ext ?_) (by simp [e₂, arrowB])
          simp [e₂, arrowB]
        · change (0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N) =
            ((0 : EvenExt k) • _ + (0 : EvenExt k) • (0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N)) +
            ((0 : EvenExt k) • _ + (0 : EvenExt k) • (0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N))
          simp only [zero_smul, add_zero] }
  naturality N N' f := by
    ext n
    refine Prod.ext
      (Subtype.ext (Prod.ext (Subtype.ext (map_smul f.hom (arrowB k) n).symm)
        (Subtype.ext (map_zero f.hom).symm)))
      (Subtype.ext (Prod.ext (Subtype.ext (map_smul f.hom (e₂ : AlgB k) n).symm)
        (Subtype.ext (map_zero f.hom).symm)))

/-- Natural transformation `j : 𝟭 (Mod B_k) ⟶ G₁ ⋙ F₂`. -/
noncomputable def jNat : 𝟭 (ModuleCat.{0} (AlgB k)) ⟶ G₁ k ⋙ F₂ k where
  app N := ModuleCat.ofHom (X := N) (Y := (G₁ k ⋙ F₂ k).obj N)
    { toFun := fun n => show (G₁ k ⋙ F₂ k).obj N from
        ⟨⟨(e₁ : AlgB k) • n, smul_mem_corner₁ (1 : DupAlg k) n⟩,
        Subtype.ext (by
          change ((e₁ : AlgB k) • ((e₁ : AlgB k) • n) : N) = (e₁ : AlgB k) • n
          rw [← mul_smul, e₁_mul_e₁])⟩
      map_add' := fun n₁ n₂ => Subtype.ext (Subtype.ext (smul_add (e₁ : AlgB k) n₁ n₂))
      map_smul' := fun b n => Subtype.ext (Subtype.ext (by
        change (e₁ : AlgB k) • (b • n) = (⟨b.s, 0, 0⟩ : AlgB k) • ((e₁ : AlgB k) • n)
        rw [← mul_smul, ← mul_smul]
        congr 1
        exact ext' (by simp [e₁]) (by simp [e₁]) (by simp [e₁]))) }
  naturality N N' f := by
    ext n
    exact Subtype.ext (Subtype.ext (map_smul f.hom (e₁ : AlgB k) n).symm)

lemma h₀_refl (M : ModuleCat.{0} (AlgA k)) : Limits.IsZero ((G₂ k).obj ((F₂ k).obj M)) :=
  (dupAFunctor k).map_isZero
    (Helper18.isZero_resS_corner₂ (DupAlg k) (BimodY k) (EvenExt k)
      ((cornerFunctor₂ (EvenExt k) (BimodX k) (DupAlg k)).obj M))

lemma h₁_refl (N : ModuleCat.{0} (AlgB k)) : Limits.IsZero ((F₁ k).obj ((G₁ k).obj N)) :=
  (dupBFunctor k).map_isZero
    (Helper18.isZero_resR_corner₁ (EvenExt k) (BimodX k) (DupAlg k)
      ((cornerFunctor₁ (DupAlg k) (BimodY k) (EvenExt k)).obj N))

lemma hpq_refl (M : ModuleCat.{0} (AlgA k)) :
    (G₁ k).map ((θ k).app M) ≫ (pNat k).app M =
      (ω k).app ((F₁ k).obj M) ≫ (qNat k).app M := by
  ext w
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  change arrowA k • w.1.1.1 = (0 : M) + arrowA k • ((arrowB k • w.1).2.1)
  rw [zero_add]
  congr 1
  change w.1.1.1 = ((1 : EvenExt k) • w.1.1 + (0 : EvenExt k) • w.1.2).1
  rw [one_smul, zero_smul, add_zero]

lemma hij_refl (N : ModuleCat.{0} (AlgB k)) :
    (jNat k).app N ≫ (F₂ k).map ((ω k).app N) =
      (iNat k).app N ≫ (θ k).app ((G₂ k).obj N) := by
  ext n
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  let c1 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N :=
    ⟨arrowB k • n, arrowB_mem_corner₂ k N n⟩
  let z0 : corner₂ (DupAlg k) (BimodY k) (EvenExt k) N := 0
  refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
  · change z0 = (0 : EvenExt k) • c1
    rw [zero_smul]
  · change arrowB k • ((e₁ : AlgB k) • n) =
      ((1 : EvenExt k) • c1 + (0 : EvenExt k) • z0).1
    rw [one_smul, zero_smul, add_zero, ← mul_smul]
    congr 1
    refine ext' (by simp [e₁, arrowB]) (BimodY.ext ?_) (by simp [e₁, arrowB])
    simp [e₁, arrowB]

lemma hex_refl (M : ModuleCat.{0} (AlgA k)) :
    (ShortComplex.mk _ _ (H2.counit_w (θ k) (ω k) (pNat k) (qNat k) (hpq_refl k) M)).ShortExact := by
  let X₁ : ModuleCat.{0} (AlgA k) := (G₁ k).obj ((F₂ k).obj M)
  let X₂ : ModuleCat.{0} (AlgA k) := (G₂ k).obj ((F₁ k).obj M)
  let Bmid : ModuleCat.{0} (AlgA k) := X₁ ⊞ X₂
  let pfst : Bmid ⟶ X₁ := Limits.biprod.fst
  let psnd : Bmid ⟶ X₂ := Limits.biprod.snd
  let pinl : X₁ ⟶ Bmid := Limits.biprod.inl
  let pinr : X₂ ⟶ Bmid := Limits.biprod.inr
  let f : (G₁ k).obj ((F₁ k).obj M) ⟶ Bmid :=
    Limits.biprod.lift ((G₁ k).map ((θ k).app M)) (-((ω k).app ((F₁ k).obj M)))
  let g : Bmid ⟶ M := Limits.biprod.desc ((pNat k).app M) ((qNat k).app M)
  have hf_fst : ∀ x : (G₁ k).obj ((F₁ k).obj M),
      (pfst.hom (f.hom x)).1.1 = arrowA k • x.1.1.1 := fun x => by
    have h1 := ConcreteCategory.congr_hom (Limits.biprod.lift_fst ((G₁ k).map ((θ k).app M))
      (-((ω k).app ((F₁ k).obj M)))) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact congrArg (fun z => z.1.1) h1
  have hf_snd : ∀ x : (G₁ k).obj ((F₁ k).obj M),
      (psnd.hom (f.hom x)).1.1.2.1 = 0 ∧
      (psnd.hom (f.hom x)).2.1.2.1 = -x.1.1.1 := fun x => by
    have h2 := ConcreteCategory.congr_hom (Limits.biprod.lift_snd ((G₁ k).map ((θ k).app M))
      (-((ω k).app ((F₁ k).obj M)))) x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_neg, LinearMap.comp_apply, LinearMap.neg_apply] at h2
    refine ⟨?_, ?_⟩
    · have := congrArg (fun z => z.1.1.2.1) h2
      exact this.trans (by change -(0 : M) = 0; rw [neg_zero])
    · have := congrArg (fun z => z.2.1.2.1) h2
      have h3 : (arrowB k • x.1).2.1 = x.1.1.1 := by
        change ((1 : EvenExt k) • x.1.1 + (0 : EvenExt k) • x.1.2).1 = x.1.1.1
        rw [one_smul, zero_smul, add_zero]
      exact this.trans (by change -(arrowB k • x.1).2.1 = -x.1.1.1; rw [h3])
  have hg_val : ∀ y : Bmid,
      g.hom y = (pfst.hom y).1.1 +
        ((psnd.hom y).1.1.2.1 + arrowA k • (psnd.hom y).2.1.2.1) := fun y => by
    have hid : pfst ≫ pinl + psnd ≫ pinr = 𝟙 Bmid := Limits.biprod.total
    have hcomp := congrArg (· ≫ g) hid
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.id_comp] at hcomp
    have h1 : pinl ≫ g = (pNat k).app M := Limits.biprod.inl_desc _ _
    have h2 : pinr ≫ g = (qNat k).app M := Limits.biprod.inr_desc _ _
    rw [h1, h2] at hcomp
    have hy := (ConcreteCategory.congr_hom hcomp y).symm
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at hy
    exact hy
  have hx_snd_zero : ∀ x : (G₁ k).obj ((F₁ k).obj M), x.1.2 = 0 := fun x => by
    have h := mem_corner₁.1 x.2
    have h2 := congrArg Prod.snd h
    change (0 : EvenExt k) • x.1.1 + (0 : EvenExt k) • x.1.2 = x.1.2 at h2
    rw [zero_smul, zero_smul, add_zero] at h2
    exact h2.symm
  have hv_fst_zero : ∀ v : corner₂ (DupAlg k) (BimodY k) (EvenExt k) ((F₁ k).obj M), v.1.1 = 0 := fun v => by
    have h := mem_corner₂.1 v.2
    have h1 := congrArg Prod.fst h
    change (0 : EvenExt k) • v.1.1 = v.1.1 at h1
    rw [zero_smul] at h1
    exact h1.symm
  have hmono : Function.Injective f.hom := by
    intro x₁ x₂ h
    have hs1 := (hf_snd x₁).2
    have hs2 := (hf_snd x₂).2
    rw [h] at hs1
    have hval : x₁.1.1.1 = x₂.1.1.1 := neg_inj.1 (hs1.symm.trans hs2)
    exact Subtype.ext (Prod.ext (Subtype.ext hval) ((hx_snd_zero x₁).trans (hx_snd_zero x₂).symm))
  have hepi : Function.Surjective g.hom := by
    intro m
    let y₁ : X₁ :=
      ⟨⟨(e₂ : AlgA k) • m, smul_mem_corner₂ (0 : BimodX k) (1 : DupAlg k) m⟩,
       Subtype.ext (by
         change ((e₂ : AlgA k) • ((e₂ : AlgA k) • m) : M) = (e₂ : AlgA k) • m
         rw [← mul_smul, e₂_mul_e₂])⟩
    let u₁ : corner₂ (DupAlg k) (BimodY k) (EvenExt k) ((F₁ k).obj M) :=
      ⟨(0, ⟨(e₁ : AlgA k) • m, smul_mem_corner₁ (1 : EvenExt k) m⟩),
       Prod.ext (by change (0 : EvenExt k) • (0 : _) = 0; rw [zero_smul])
         (by change (0 : EvenExt k) • 0 + (1 : EvenExt k) • _ = _; rw [zero_smul, zero_add, one_smul])⟩
    let y₂ : X₂ := (u₁, 0)
    refine ⟨pinl.hom y₁ + pinr.hom y₂, ?_⟩
    rw [map_add]
    have h1 : g.hom (pinl.hom y₁) = ((pNat k).app M).hom y₁ :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (Limits.biprod.inl_desc ((pNat k).app M) ((qNat k).app M))) y₁
    have h2 : g.hom (pinr.hom y₂) = ((qNat k).app M).hom y₂ :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (Limits.biprod.inr_desc ((pNat k).app M) ((qNat k).app M))) y₂
    rw [h1, h2]
    change (e₂ : AlgA k) • m + ((e₁ : AlgA k) • m + arrowA k • (0 : M)) = m
    rw [smul_zero, add_zero, add_comm, ← add_smul, e₁_add_e₂, one_smul]
  have hexact : Function.Exact f.hom g.hom := by
    intro y
    constructor
    · intro hgy
      rw [hg_val] at hgy
      have hv1_zero : (psnd.hom y).1.1.2.1 = 0 := by
        have h1 := congrArg ((e₁ : AlgA k) • ·) hgy
        rw [smul_zero, smul_add, smul_add] at h1
        have hy1 : (e₁ : AlgA k) • (pfst.hom y).1.1 = 0 := by
          rw [← mem_corner₂.1 (pfst.hom y).1.2, ← mul_smul, e₁_mul_e₂, zero_smul]
        have hv1 : (e₁ : AlgA k) • (psnd.hom y).1.1.2.1 = (psnd.hom y).1.1.2.1 :=
          mem_corner₁.1 (psnd.hom y).1.1.2.2
        have hv2 : (e₁ : AlgA k) • (arrowA k • (psnd.hom y).2.1.2.1) = 0 := by
          rw [← mul_smul]
          have : (e₁ : AlgA k) * arrowA k = 0 :=
            ext' (by simp [e₁, arrowA]) (BimodX.ext (by simp [e₁, arrowA])) (by simp [e₁, arrowA])
          rw [this, zero_smul]
        rw [hy1, hv1, hv2, zero_add, add_zero] at h1
        exact h1
      rw [hv1_zero, zero_add] at hgy
      let x : (G₁ k).obj ((F₁ k).obj M) :=
        ⟨(-(psnd.hom y).2.1.2, 0),
         Prod.ext (one_smul (EvenExt k) _)
           (by change (0 : EvenExt k) • _ + (0 : EvenExt k) • 0 = 0; rw [zero_smul, zero_smul, add_zero])⟩
      refine ⟨x, ?_⟩
      have hid : pfst ≫ pinl + psnd ≫ pinr = 𝟙 Bmid := Limits.biprod.total
      have heq_y : ∀ a b : Bmid, pfst.hom a = pfst.hom b → psnd.hom a = psnd.hom b → a = b :=
        fun a b h1 h2 => by
          have ha := ConcreteCategory.congr_hom hid a
          have hb := ConcreteCategory.congr_hom hid b
          simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
            LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at ha hb
          rw [← ha, ← hb, h1, h2]
      apply heq_y
      · apply Subtype.ext; apply Subtype.ext
        rw [hf_fst x]
        change arrowA k • (-(psnd.hom y).2.1.2.1) = (pfst.hom y).1.1
        rw [smul_neg]
        exact (eq_neg_of_add_eq_zero_left hgy).symm
      · refine Prod.ext (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_)))
          (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_)))
        · exact (hv_fst_zero _).trans (hv_fst_zero _).symm
        · rw [(hf_snd x).1, hv1_zero]
        · exact (hv_fst_zero _).trans (hv_fst_zero _).symm
        · rw [(hf_snd x).2]
          change -(-(psnd.hom y).2.1.2.1) = (psnd.hom y).2.1.2.1
          rw [neg_neg]
    · rintro ⟨x, rfl⟩
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (H2.counit_w (θ k) (ω k) (pNat k) (qNat k) (hpq_refl k) M)) x
  exact ModuleCat.shortComplex_shortExact _ hexact hmono hepi

lemma hex'_refl (N : ModuleCat.{0} (AlgB k)) :
    (H2.unitShortComplex (θ k) (ω k) (iNat k) (jNat k) (hij_refl k) N).ShortExact := by
  let Y₁ : ModuleCat.{0} (AlgB k) := (F₁ k).obj ((G₂ k).obj N)
  let Y₂ : ModuleCat.{0} (AlgB k) := (F₂ k).obj ((G₁ k).obj N)
  let Bmid : ModuleCat.{0} (AlgB k) := Y₁ ⊞ Y₂
  let pfst : Bmid ⟶ Y₁ := Limits.biprod.fst
  let psnd : Bmid ⟶ Y₂ := Limits.biprod.snd
  let pinl : Y₁ ⟶ Bmid := Limits.biprod.inl
  let pinr : Y₂ ⟶ Bmid := Limits.biprod.inr
  let f : N ⟶ Bmid := Limits.biprod.lift ((iNat k).app N) (-((jNat k).app N))
  let g : Bmid ⟶ (F₂ k).obj ((G₂ k).obj N) :=
    Limits.biprod.desc ((θ k).app ((G₂ k).obj N)) ((F₂ k).map ((ω k).app N))
  have hf_fst : ∀ n : N,
      (pfst.hom (f.hom n)).1.1.1.1 = arrowB k • n ∧
      (pfst.hom (f.hom n)).2.1.1.1 = (e₂ : AlgB k) • n := fun n => by
    have h1 := ConcreteCategory.congr_hom (Limits.biprod.lift_fst ((iNat k).app N)
      (-((jNat k).app N))) n
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact ⟨congrArg (fun z => z.1.1.1.1) h1, congrArg (fun z => z.2.1.1.1) h1⟩
  have hf_snd : ∀ n : N,
      (psnd.hom (f.hom n)).1.1 = -((e₁ : AlgB k) • n) := fun n => by
    have h2 := ConcreteCategory.congr_hom (Limits.biprod.lift_snd ((iNat k).app N)
      (-((jNat k).app N))) n
    simp only [ModuleCat.hom_comp, ModuleCat.hom_neg, LinearMap.comp_apply, LinearMap.neg_apply] at h2
    exact congrArg (fun z => z.1.1) h2
  have hu_snd_zero : ∀ u : corner₁ (EvenExt k) (BimodX k) (DupAlg k) ((G₂ k).obj N), u.1.2 = 0 := fun u => by
    have h := mem_corner₁.1 u.2
    have h2 := congrArg Prod.snd h
    change (0 : EvenExt k) • u.1.1 + (0 : EvenExt k) • u.1.2 = u.1.2 at h2
    rw [zero_smul, zero_smul, add_zero] at h2
    exact h2.symm
  have hg_val : ∀ y : Bmid,
      (g.hom y).1.1 = 0 ∧
      (g.hom y).1.2.1 = (pfst.hom y).1.1.1.1 + arrowB k • (psnd.hom y).1.1 := fun y => by
    have hid : pfst ≫ pinl + psnd ≫ pinr = 𝟙 Bmid := Limits.biprod.total
    have hcomp := congrArg (· ≫ g) hid
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.id_comp] at hcomp
    have h1 : pinl ≫ g = (θ k).app ((G₂ k).obj N) := Limits.biprod.inl_desc _ _
    have h2 : pinr ≫ g = (F₂ k).map ((ω k).app N) := Limits.biprod.inr_desc _ _
    rw [h1, h2] at hcomp
    have hy := (ConcreteCategory.congr_hom hcomp y).symm
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at hy
    refine ⟨?_, ?_⟩
    · have := congrArg (fun z => z.1.1) hy
      change (g.hom y).1.1 =
        (0 : EvenExt k) • (pfst.hom y).1.1.1 + 0 at this
      rw [zero_smul, add_zero] at this; exact this
    · have := congrArg (fun z => z.1.2.1) hy
      change (g.hom y).1.2.1 =
        ((1 : EvenExt k) • (pfst.hom y).1.1.1 + (0 : EvenExt k) • (pfst.hom y).1.1.2).1 +
          arrowB k • (psnd.hom y).1.1 at this
      rw [one_smul, zero_smul, add_zero] at this; exact this
  have hmono : Function.Injective f.hom := by
    intro n₁ n₂ h
    have h1 := (hf_fst n₁).2
    have h2 := (hf_fst n₂).2
    rw [h] at h1
    have he2 : (e₂ : AlgB k) • n₁ = (e₂ : AlgB k) • n₂ := h1.symm.trans h2
    have hs1 := hf_snd n₁
    have hs2 := hf_snd n₂
    rw [h] at hs1
    have he1 : (e₁ : AlgB k) • n₁ = (e₁ : AlgB k) • n₂ := neg_inj.1 (hs1.symm.trans hs2)
    have hsum : ∀ n : N, (e₁ : AlgB k) • n + (e₂ : AlgB k) • n = n := fun n => by
      rw [← add_smul, e₁_add_e₂, one_smul]
    rw [← hsum n₁, ← hsum n₂, he1, he2]
  have hepi : Function.Surjective g.hom := by
    intro z
    have hz1 : z.1.1 = 0 := by
      have h := mem_corner₂.1 z.2
      have h1 := congrArg Prod.fst h
      change (0 : EvenExt k) • z.1.1 = z.1.1 at h1
      rw [zero_smul] at h1
      exact h1.symm
    let u : corner₁ (EvenExt k) (BimodX k) (DupAlg k) ((G₂ k).obj N) :=
      ⟨(z.1.2, 0),
       Prod.ext (one_smul (EvenExt k) _)
         (by change (0 : EvenExt k) • z.1.2 + (0 : EvenExt k) • (0 : _) = 0; rw [zero_smul, zero_smul, add_zero])⟩
    let y : Bmid := pinl.hom (u, 0)
    refine ⟨y, Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))⟩
    · rw [(hg_val y).1, hz1]
    · rw [(hg_val y).2]
      have hfst : pfst.hom y = (u, 0) :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (Limits.biprod.inl_fst (X := Y₁) (Y := Y₂))) (u, 0)
      have hsnd : psnd.hom y = 0 :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (Limits.biprod.inl_snd (X := Y₁) (Y := Y₂))) (u, 0)
      rw [hfst, hsnd]
      change z.1.2.1 + arrowB k • (0 : N) = z.1.2.1
      rw [smul_zero, add_zero]
  have hexact : Function.Exact f.hom g.hom := by
    intro y
    constructor
    · intro hgy
      have h2 := (hg_val y).2
      rw [hgy] at h2
      change (0 : N) = _ at h2
      let n : N := -((psnd.hom y).1.1) + (pfst.hom y).2.1.1.1
      refine ⟨n, ?_⟩
      have hid : pfst ≫ pinl + psnd ≫ pinr = 𝟙 Bmid := Limits.biprod.total
      have heq_y : ∀ a b : Bmid, pfst.hom a = pfst.hom b → psnd.hom a = psnd.hom b → a = b :=
        fun a b h1 h2 => by
          have ha := ConcreteCategory.congr_hom hid a
          have hb := ConcreteCategory.congr_hom hid b
          simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
            LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at ha hb
          rw [← ha, ← hb, h1, h2]
      have h_e1_snd : (e₁ : AlgB k) • (psnd.hom y).1.1 = (psnd.hom y).1.1 :=
        mem_corner₁.1 (psnd.hom y).1.2
      have h_e2_fst2 : (e₂ : AlgB k) • (pfst.hom y).2.1.1.1 = (pfst.hom y).2.1.1.1 :=
        mem_corner₂.1 (pfst.hom y).2.1.1.2
      apply heq_y
      · refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) ((hu_snd_zero _).trans (hu_snd_zero _).symm)))
          (Subtype.ext (Prod.ext (Subtype.ext ?_) ((hu_snd_zero _).trans (hu_snd_zero _).symm)))
        · rw [(hf_fst n).1]
          dsimp only [n]
          rw [smul_add, smul_neg]
          have hkill : arrowB k • (pfst.hom y).2.1.1.1 = 0 := by
            rw [← h_e2_fst2, ← mul_smul]
            have : arrowB k * (e₂ : AlgB k) = 0 :=
              ext' (by simp [arrowB, e₂]) (BimodY.ext (by simp [arrowB, e₂])) (by simp [arrowB, e₂])
            rw [this, zero_smul]
          rw [hkill, add_zero]
          exact (eq_neg_of_add_eq_zero_left h2.symm).symm
        · rw [(hf_fst n).2]
          dsimp only [n]
          rw [smul_add, smul_neg, h_e2_fst2]
          have hkill : (e₂ : AlgB k) • (psnd.hom y).1.1 = 0 := by
            rw [← h_e1_snd, ← mul_smul, e₂_mul_e₁, zero_smul]
          rw [hkill, neg_zero, zero_add]
      · apply Subtype.ext; apply Subtype.ext
        rw [hf_snd n]
        dsimp only [n]
        rw [smul_add, smul_neg, h_e1_snd]
        have hkill : (e₁ : AlgB k) • (pfst.hom y).2.1.1.1 = 0 := by
          rw [← h_e2_fst2, ← mul_smul, e₁_mul_e₂, zero_smul]
        rw [hkill, add_zero, neg_neg]
    · rintro ⟨n, rfl⟩
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (H2.unit_w ((iNat k).app N) ((jNat k).app N) _ _ (hij_refl k N))) n
  exact ModuleCat.shortComplex_shortExact _ hexact hmono hepi

/-- `AlgA k` and `AlgB k` are derived equivalent for every `k : ℕ`! -/
theorem derivedEquivalent_algA_algB (k : ℕ) : DerivedEquivalent (AlgA k) (AlgB k) :=
  H2.derivedEquivalent_of_reflection (θ k) (ω k) (pNat k) (qNat k)
    (h₀_refl k) (hpq_refl k) (hex_refl k) (iNat k) (jNat k) (hij_refl k) (h₁_refl k) (hex'_refl k)

end Reflection

end PairDef

end PartDer

section PartUpperStrat

namespace UpperBound

open CategoryTheory Helper3 OMA.S_mo_264844

section AbstractStrat

lemma hasProjectiveDimensionLT_of_shortExact {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) {n : ℕ}
    (h₁ : HasProjectiveDimensionLT S.X₁ n) (h₃ : HasProjectiveDimensionLT S.X₃ n) :
    HasProjectiveDimensionLT S.X₂ n := by
  have : EnoughInjectives (ModuleCat.{0} R) := ModuleCat.enoughInjectives.{0, 0} R
  refine hasProjectiveDimensionLT_of_enoughInjectives S.X₂ n fun Y => ?_
  refine subsingleton_of_forall_eq 0 fun x₂ => ?_
  have hx₁ : (Abelian.Ext.mk₀ S.f).comp x₂ (zero_add n) = 0 :=
    (HasProjectiveDimensionLT.subsingleton S.X₁ n n le_rfl Y).elim _ 0
  obtain ⟨x₃, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS Y x₂ hx₁
  have hx₃ : x₃ = 0 := (HasProjectiveDimensionLT.subsingleton S.X₃ n n le_rfl Y).elim x₃ 0
  rw [hx₃, Abelian.Ext.comp_zero]

lemma hasProjectiveDimensionLT_of_equiv {R X Y : Type} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) {n : ℕ} (h : HasProjectiveDimensionLT (ModuleCat.of R X) n) :
    HasProjectiveDimensionLT (ModuleCat.of R Y) n := by
  have : EnoughInjectives (ModuleCat.{0} R) := ModuleCat.enoughInjectives.{0, 0} R
  refine hasProjectiveDimensionLT_of_enoughInjectives (ModuleCat.of R Y) n fun Z => ?_
  refine subsingleton_of_forall_eq 0 fun α => ?_
  let f : ModuleCat.of R X ⟶ ModuleCat.of R Y := ModuleCat.ofHom e.toLinearMap
  let g : ModuleCat.of R Y ⟶ ModuleCat.of R X := ModuleCat.ofHom e.symm.toLinearMap
  have hgf : g ≫ f = 𝟙 (ModuleCat.of R Y) := by
    ext y; exact e.apply_symm_apply y
  have h0 : (Abelian.Ext.mk₀ f).comp α (zero_add n) = 0 :=
    (HasProjectiveDimensionLT.subsingleton (ModuleCat.of R X) n n le_rfl Z).elim _ 0
  have h1 : (Abelian.Ext.mk₀ g).comp ((Abelian.Ext.mk₀ f).comp α (zero_add n)) (zero_add n) = 0 := by
    rw [h0, Abelian.Ext.comp_zero]
  rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ g) (Abelian.Ext.mk₀ f) α
    (zero_add 0) (zero_add n) (zero_add n),
    Abelian.Ext.mk₀_comp_mk₀, hgf, Abelian.Ext.mk₀_id_comp] at h1
  exact h1

lemma isUnit_one_add_of_isNilpotent {R : Type} [Ring R] {x : R} (hx : IsNilpotent x) :
    IsUnit (1 + x) := by
  obtain ⟨m, hm⟩ := hx
  let v : R := ∑ r ∈ Finset.range m, (-x) ^ r
  have h1 : (1 + x) * v = 1 := by
    have hv : (1 + x) * v = v - (-x) * v := by rw [add_mul, one_mul, neg_mul, sub_neg_eq_add]
    rw [hv, Finset.mul_sum]
    have hshift : ∑ r ∈ Finset.range m, (-x) * (-x) ^ r = ∑ r ∈ Finset.range m, (-x) ^ (r + 1) :=
      Finset.sum_congr rfl fun r _ => (pow_succ' (-x) r).symm
    rw [hshift]
    cases m with
    | zero => simp only [pow_zero] at hm; simp [v, hm.symm]
    | succ m =>
      have hsub : (∑ r ∈ Finset.range (m + 1), (-x) ^ r) -
          (∑ r ∈ Finset.range (m + 1), (-x) ^ (r + 1)) = 1 - (-x) ^ (m + 1) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]; simp only [pow_zero]; abel
      rw [hsub, neg_pow, hm, mul_zero, sub_zero]
  have h2 : v * (1 + x) = 1 := by
    have hv : v * (1 + x) = v - v * (-x) := by rw [mul_add, mul_one, mul_neg, sub_neg_eq_add]
    rw [hv, Finset.sum_mul]
    have hshift : ∑ r ∈ Finset.range m, (-x) ^ r * (-x) = ∑ r ∈ Finset.range m, (-x) ^ (r + 1) :=
      Finset.sum_congr rfl fun r _ => (pow_succ (-x) r).symm
    rw [hshift]
    cases m with
    | zero => simp only [pow_zero] at hm; simp [v, hm.symm]
    | succ m =>
      have hsub : (∑ r ∈ Finset.range (m + 1), (-x) ^ r) -
          (∑ r ∈ Finset.range (m + 1), (-x) ^ (r + 1)) = 1 - (-x) ^ (m + 1) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]; simp only [pow_zero]; abel
      rw [hsub, neg_pow, hm, mul_zero, sub_zero]
  exact ⟨⟨1 + x, v, h1, h2⟩, rfl⟩

lemma eq_zero_of_idempotent_of_isNilpotent {R : Type} [Ring R] {p : R}
    (hp : p * p = p) (hn : IsNilpotent p) : p = 0 := by
  obtain ⟨m, hm⟩ := hn
  have hpow : ∀ n : ℕ, 1 ≤ n → p ^ n = p := by
    intro n hn1
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n => rw [pow_succ, ih (by omega), hp]
  cases m with
  | zero =>
    simp only [pow_zero] at hm
    calc p = p * 1 := (mul_one p).symm
      _ = p * 0 := by rw [hm]
      _ = 0 := mul_zero p
  | succ m => rw [← hpow (m + 1) (Nat.succ_pos m), hm]

lemma comp_mem_sub_of_ne {B : Type} [Ring B] [Algebra ℚ B]
    {Y Z : Type} [AddCommGroup Y] [Module B Y] [Module ℚ Y] [IsScalarTower ℚ B Y]
    [AddCommGroup Z] [Module B Z] [Module ℚ Z] [IsScalarTower ℚ B Z]
    (Y' : Submodule B Y) (Z' : Submodule B Z)
    (hYsc : ∀ f : Module.End B Y, ∃ c : ℚ, ∀ y : Y, f y - c • y ∈ Y')
    (hZsc : ∀ f : Module.End B Z, ∃ c : ℚ, ∀ z : Z, f z - c • z ∈ Z')
    (hYnil : ∀ f : Module.End B Y, (∀ y : Y, f y ∈ Y') → IsNilpotent f)
    (hZnil : ∀ f : Module.End B Z, (∀ z : Z, f z ∈ Z') → IsNilpotent f)
    (hnoniso : ¬ Nonempty (Y ≃ₗ[B] Z)) (hYtop : Y' ≠ ⊤) (hZtop : Z' ≠ ⊤)
    (f : Y →ₗ[B] Z) (g : Z →ₗ[B] Y) (y : Y) : g (f y) ∈ Y' := by
  have : SMulCommClass B ℚ Y := ⟨fun b q x => by
    rw [← algebraMap_smul B q x, ← mul_smul, ← Algebra.commutes q b, mul_smul, algebraMap_smul]⟩
  have : SMulCommClass B ℚ Z := ⟨fun b q x => by
    rw [← algebraMap_smul B q x, ← mul_smul, ← Algebra.commutes q b, mul_smul, algebraMap_smul]⟩
  obtain ⟨c, hc⟩ := hYsc (g ∘ₗ f)
  by_cases hc0 : c = 0
  · have hy := hc y; rw [hc0, zero_smul, sub_zero] at hy; exact hy
  exfalso
  let h : Module.End B Y := c⁻¹ • (g ∘ₗ f - c • LinearMap.id)
  have hh_mem : ∀ x : Y, h x ∈ Y' := fun x => by
    change c⁻¹ • (g (f x) - c • x) ∈ Y'
    rw [← algebraMap_smul B c⁻¹]
    exact Y'.smul_mem _ (hc x)
  obtain ⟨u, hu⟩ := isUnit_one_add_of_isNilpotent (hYnil h hh_mem)
  have hu_eq : (1 : Module.End B Y) + h = c⁻¹ • (g ∘ₗ f) := by
    refine LinearMap.ext fun x => ?_
    change x + c⁻¹ • (g (f x) - c • x) = c⁻¹ • g (f x)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul]; abel
  let v : Module.End B Y := ↑u⁻¹
  have hvu : (1 + h) * v = 1 := by rw [← hu]; exact u.mul_inv
  have hgf_eq : g ∘ₗ (f ∘ₗ (c⁻¹ • v)) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have h1 : ((1 + h) * v) x = x := LinearMap.congr_fun hvu x
    rw [hu_eq] at h1
    change g (f (c⁻¹ • v x)) = x
    have h2 : c⁻¹ • g (f (v x)) = x := h1
    rw [← LinearMap.map_smul_of_tower g, ← LinearMap.map_smul_of_tower f] at h2
    exact h2
  let f' : Y →ₗ[B] Z := f ∘ₗ (c⁻¹ • v)
  let p : Module.End B Z := f' ∘ₗ g
  have hp_idem : p * p = p := LinearMap.ext fun z => by
    change f' (g (f' (g z))) = f' (g z)
    rw [show g (f' (g z)) = g z from LinearMap.congr_fun hgf_eq (g z)]
  obtain ⟨d, hd⟩ := hZsc p
  let q : Module.End B Z := p - d • LinearMap.id
  have hq_nilp : IsNilpotent q := hZnil q hd
  have hqp : p = d • LinearMap.id + q := LinearMap.ext fun z => by simp [q]
  have hd_sq : d * d - d = 0 := by
    by_contra hne
    apply hZtop
    rw [eq_top_iff]; intro z _
    have hrel : (d * d - d) • z = (1 - 2 * d) • q z - q (q z) := by
      have h1 : (p * p - p) z = 0 := by rw [hp_idem, sub_self]; rfl
      have h2 : (p * p) z = (d * d) • z + (2 * d) • q z + q (q z) := by
        conv_lhs => rw [hqp]
        change d • (d • z + q z) + q (d • z + q z) = _
        rw [smul_add, map_add, LinearMap.map_smul_of_tower q, smul_smul]
        have h2d : (2 * d) • q z = d • q z + d • q z := by rw [two_mul, add_smul]
        rw [h2d]; abel
      have h3 : p z = d • z + q z := by rw [hqp]; rfl
      have h4 : (d * d) • z + (2 * d) • q z + q (q z) - (d • z + q z) = 0 := by
        rw [← h2, ← h3]; exact h1
      rw [sub_smul, sub_smul, one_smul]
      exact eq_of_sub_eq_zero (by
        calc (d * d) • z - d • z - (q z - (2 * d) • q z - q (q z))
            = (d * d) • z + (2 * d) • q z + q (q z) - (d • z + q z) := by abel
          _ = 0 := h4)
    have hmem_rhs : (1 - 2 * d) • q z - q (q z) ∈ Z' := by
      refine Z'.sub_mem ?_ (hd (q z))
      rw [← algebraMap_smul B (1 - 2 * d)]
      exact Z'.smul_mem _ (hd z)
    rw [← hrel] at hmem_rhs
    have hinv := Z'.smul_mem (algebraMap ℚ B (d * d - d)⁻¹) hmem_rhs
    rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
    exact hinv
  have hd_cases : d = 0 ∨ d = 1 := by
    have : d * (d - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.1 h1)
  rcases hd_cases with rfl | rfl
  · have hpq : p = q := by rw [hqp, zero_smul, zero_add]
    have hp0 : p = 0 := eq_zero_of_idempotent_of_isNilpotent hp_idem (hpq ▸ hq_nilp)
    apply hYtop
    rw [eq_top_iff]; intro x _
    have hx0 : x = 0 := by
      have h1 : g (p (f' x)) = 0 := by rw [hp0]; simp
      change g (f' (g (f' x))) = 0 at h1
      rw [show g (f' x) = x from LinearMap.congr_fun hgf_eq x,
        show g (f' x) = x from LinearMap.congr_fun hgf_eq x] at h1
      exact h1
    rw [hx0]; exact Y'.zero_mem
  · have h1p_idem : (1 - p) * (1 - p) = 1 - p := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hp_idem]; abel
    have h1p_eq : (1 : Module.End B Z) - p = -q := LinearMap.ext fun z => by simp [q]
    have h1p0 : (1 : Module.End B Z) - p = 0 :=
      eq_zero_of_idempotent_of_isNilpotent h1p_idem (h1p_eq ▸ hq_nilp.neg)
    exact hnoniso ⟨LinearEquiv.ofLinearMap f' g (sub_eq_zero.1 h1p0).symm hgf_eq⟩

lemma exists_simple_submodule {Γ W : Type} [Ring Γ] [Algebra ℚ Γ]
    [AddCommGroup W] [Module Γ W] [Module ℚ W] [IsScalarTower ℚ Γ W] [FiniteDimensional ℚ W]
    (hnt : Nontrivial W) :
    ∃ U : Submodule Γ W, U ≠ ⊥ ∧ IsSimpleModule Γ U := by
  let Pdim : ℕ → Prop := fun m => ∃ U : Submodule Γ W, U ≠ ⊥ ∧ Module.finrank ℚ U = m
  have hexP : ∃ m, Pdim m := ⟨Module.finrank ℚ W, ⊤, top_ne_bot,
    LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℚ) (M := W))⟩
  classical
  obtain ⟨U, hU_ne, hU_dim⟩ := Nat.find_spec hexP
  have hU_min : ∀ V : Submodule Γ W, V ≠ ⊥ → Nat.find hexP ≤ Module.finrank ℚ V := fun V hV =>
    Nat.find_min' hexP ⟨V, hV, rfl⟩
  refine ⟨U, hU_ne, ?_⟩
  rw [isSimpleModule_iff]
  have hU_nt : Nontrivial U := by
    have : ∃ u : W, u ∈ U ∧ u ≠ 0 := by
      by_contra h; push Not at h; exact hU_ne (eq_bot_iff.2 fun x hx => h x hx)
    obtain ⟨u, hu, hne⟩ := this
    exact ⟨⟨⟨u, hu⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  refine ⟨fun V => ?_⟩
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right
    let V' : Submodule Γ W := V.map U.subtype
    have hV'_ne : V' ≠ ⊥ := by
      intro hbot; apply hV
      rw [eq_bot_iff]; intro v hv
      have : (v : W) ∈ V' := ⟨v, hv, rfl⟩
      rw [hbot, Submodule.mem_bot] at this; exact Subtype.ext this
    have hV'_le : V'.restrictScalars ℚ ≤ U.restrictScalars ℚ := fun _ hx => by
      obtain ⟨v, _, rfl⟩ := hx; exact v.2
    have hV'_eq_dim : Module.finrank ℚ (V'.restrictScalars ℚ) =
        Module.finrank ℚ (U.restrictScalars ℚ) :=
      le_antisymm (Submodule.finrank_mono hV'_le) (hU_dim.symm ▸ hU_min V' hV'_ne)
    have hV'_eq : V'.restrictScalars ℚ = U.restrictScalars ℚ :=
      Submodule.eq_of_le_of_finrank_eq hV'_le hV'_eq_dim
    rw [eq_top_iff]; intro u _
    have hu_mem : (u : W) ∈ V' := by
      change (u : W) ∈ V'.restrictScalars ℚ; rw [hV'_eq]; exact u.2
    obtain ⟨v, hv, hvu⟩ := hu_mem
    exact Subtype.ext hvu ▸ hv

/-- Inner dimension induction: if every simple `U` with `eIdem i • U ≠ 0` has `lvl i ≤ t` and
`HasProjectiveDimensionLT U (t + 2)`, then every f.d. `W` annihilated by `eIdem j` (`t + 1 ≤ lvl j`)
has `HasProjectiveDimensionLT W (t + 2)`. -/
lemma projDim_of_simple_filtration {Γ : Type} [Ring Γ] [Algebra ℚ Γ]
    {ι : Type} [Fintype ι]
    (eIdem : ι → Γ) (heIdem_sum : ∑ i : ι, eIdem i = 1)
    (lvl : ι → ℕ) (t : ℕ)
    (hU_bound : ∀ (U : Type) [AddCommGroup U] [Module Γ U],
      IsSimpleModule Γ U → ∀ i (u : U), eIdem i • u ≠ 0 → lvl i ≤ t →
      HasProjectiveDimensionLT (ModuleCat.of Γ U) (t + 2)) :
    ∀ d : ℕ, ∀ (W : Type) [AddCommGroup W] [Module Γ W]
      [Module ℚ W] [IsScalarTower ℚ Γ W] [FiniteDimensional ℚ W],
      Module.finrank ℚ W ≤ d →
      (∀ j, t + 1 ≤ lvl j → ∀ w : W, eIdem j • w = 0) →
      HasProjectiveDimensionLT (ModuleCat.of Γ W) (t + 2) := by
  intro d
  induction d with
  | zero =>
    intro W _ _ _ _ _ hd _
    have hsub : Subsingleton W := Module.finrank_zero_iff.1 (Nat.eq_zero_of_le_zero hd)
    have hproj : Module.Projective Γ W :=
      Module.Projective.of_split (0 : W →ₗ[Γ] Γ) (0 : Γ →ₗ[Γ] W)
        (LinearMap.ext fun _ => Subsingleton.elim _ _)
    have : Projective (ModuleCat.of Γ W) := (IsProjective.iff_projective _).1 hproj
    exact hasProjectiveDimensionLT_of_ge _ 1 (t + 2) (by omega)
  | succ d ihd =>
    intro W _ _ _ _ _ hd hW
    by_cases hsub : Subsingleton W
    · have hproj : Module.Projective Γ W :=
        Module.Projective.of_split (0 : W →ₗ[Γ] Γ) (0 : Γ →ₗ[Γ] W)
          (LinearMap.ext fun _ => Subsingleton.elim _ _)
      have : Projective (ModuleCat.of Γ W) := (IsProjective.iff_projective _).1 hproj
      exact hasProjectiveDimensionLT_of_ge _ 1 (t + 2) (by omega)
    obtain ⟨U, hU_ne, hU_simple⟩ :=
      exists_simple_submodule (Γ := Γ) (not_subsingleton_iff_nontrivial.1 hsub)
    have hU_nt : Nontrivial (U.restrictScalars ℚ) := by
      have : ∃ u : W, u ∈ U ∧ u ≠ 0 := by
        by_contra h; push Not at h; exact hU_ne (eq_bot_iff.2 fun x hx => h x hx)
      obtain ⟨u, hu, hne⟩ := this
      exact ⟨⟨⟨u, hu⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
    have hU_pos : 0 < Module.finrank ℚ (U.restrictScalars ℚ) :=
      Module.finrank_pos_iff.2 hU_nt
    have hex_i : ∃ i : ι, ∃ u : U, eIdem i • u ≠ 0 := by
      by_contra h; push Not at h; apply hU_ne
      rw [eq_bot_iff]; intro x hx
      have hx0 : (⟨x, hx⟩ : U) = 0 := by
        calc (⟨x, hx⟩ : U) = (1 : Γ) • ⟨x, hx⟩ := (one_smul Γ _).symm
          _ = (∑ j : ι, eIdem j) • ⟨x, hx⟩ := by rw [heIdem_sum]
          _ = ∑ j : ι, eIdem j • ⟨x, hx⟩ := by rw [Finset.sum_smul]
          _ = 0 := Finset.sum_eq_zero fun j _ => h j ⟨x, hx⟩
      exact congrArg Subtype.val hx0
    obtain ⟨i, u, hu⟩ := hex_i
    have hi_lt : lvl i ≤ t := by
      by_contra hge; exact hu (Subtype.ext (hW i (by omega) u.1))
    have hU_pd := hU_bound U hU_simple i u hu hi_lt
    have : Module.Finite ℚ (W ⧸ U) :=
      Module.Finite.of_surjective (U.mkQ.restrictScalars ℚ) (Submodule.mkQ_surjective _)
    have hquot_dim : Module.finrank ℚ (W ⧸ U) ≤ d := by
      have hadd_dim := Submodule.finrank_quotient_add_finrank (U.restrictScalars ℚ)
      change Module.finrank ℚ (W ⧸ U) + Module.finrank ℚ (U.restrictScalars ℚ) =
        Module.finrank ℚ W at hadd_dim
      omega
    have hquot_annih : ∀ j, t + 1 ≤ lvl j → ∀ q : W ⧸ U, eIdem j • q = 0 := by
      intro j hj q
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, hW j hj w, Submodule.Quotient.mk_zero]
    have hquot_pd := ihd (W ⧸ U) hquot_dim hquot_annih
    have hS_U : (ModuleCat.shortComplexOfCompEqZero (Submodule.subtype U) (Submodule.mkQ U)
        (LinearMap.exact_subtype_mkQ U).linearMap_comp_eq_zero).ShortExact :=
      ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ _)
        Subtype.val_injective (Submodule.mkQ_surjective _)
    exact hasProjectiveDimensionLT_of_shortExact hS_U hU_pd hquot_pd

/-- Opaque-ring stratified global dimension bound (zero typeclass unfolding). -/
theorem glDimLE_of_idem_filtration {Γ : Type} [Ring Γ] [Algebra ℚ Γ] [FiniteDimensional ℚ Γ]
    {ι : Type} [Fintype ι]
    (eIdem : ι → Γ) (heIdem_sum : ∑ i : ι, eIdem i = 1)
    (lvl : ι → ℕ) (L : ℕ) (hlvl : ∀ i, lvl i ≤ L)
    (Smod : ι → Type) [∀ i, AddCommGroup (Smod i)] [∀ i, Module Γ (Smod i)]
    (hS_step : ∀ i (t : ℕ), lvl i ≤ t →
      (∀ (W : Type) [AddCommGroup W] [Module Γ W] [Module.Finite Γ W],
        (∀ j, t ≤ lvl j → ∀ w : W, eIdem j • w = 0) →
        HasProjectiveDimensionLT (ModuleCat.of Γ W) (t + 1)) →
      HasProjectiveDimensionLT (ModuleCat.of Γ (Smod i)) (t + 2))
    (hsimple : ∀ (U : Type) [AddCommGroup U] [Module Γ U],
      IsSimpleModule Γ U → ∀ i (u : U), eIdem i • u ≠ 0 → Nonempty (Smod i ≃ₗ[Γ] U)) :
    GlDimLE Γ (L + 1) := by
  have hmain : ∀ t : ℕ, ∀ (W : Type) [AddCommGroup W] [Module Γ W] [Module.Finite Γ W],
      (∀ j, t ≤ lvl j → ∀ w : W, eIdem j • w = 0) →
      HasProjectiveDimensionLT (ModuleCat.of Γ W) (t + 1) := by
    intro t
    induction t with
    | zero =>
      intro W _ _ _ hW
      have hsub : Subsingleton W := subsingleton_of_forall_eq 0 fun w => by
        calc w = (1 : Γ) • w := (one_smul Γ w).symm
          _ = (∑ j : ι, eIdem j) • w := by rw [heIdem_sum]
          _ = ∑ j : ι, eIdem j • w := by rw [Finset.sum_smul]
          _ = 0 := Finset.sum_eq_zero fun j _ => hW j (Nat.zero_le _) w
      have hproj : Module.Projective Γ W :=
        Module.Projective.of_split (0 : W →ₗ[Γ] Γ) (0 : Γ →ₗ[Γ] W)
          (LinearMap.ext fun _ => Subsingleton.elim _ _)
      have : Projective (ModuleCat.of Γ W) := (IsProjective.iff_projective _).1 hproj
      exact inferInstanceAs (HasProjectiveDimensionLT (ModuleCat.of Γ W) 1)
    | succ t ih =>
      intro W _ _ _ hW
      letI : Module ℚ W := Module.compHom W (algebraMap ℚ Γ)
      have : IsScalarTower ℚ Γ W := ⟨fun q γ w => by
        change (q • γ) • w = algebraMap ℚ Γ q • (γ • w)
        rw [Algebra.smul_def, mul_smul]⟩
      have : Module.Finite ℚ W := Module.Finite.trans Γ W
      refine projDim_of_simple_filtration eIdem heIdem_sum lvl t (fun U _ _ hU i u hu hi => ?_)
        (Module.finrank ℚ W) W le_rfl hW
      obtain ⟨e⟩ := hsimple U hU i u hu
      exact hasProjectiveDimensionLT_of_equiv e (hS_step i t hi ih)
  refine glDimLE_of_projDim_quotient fun I => ?_
  exact hmain (L + 1) (Γ ⧸ I) fun j hj => absurd (hlvl j) (by omega)

/-- Abstract stratified global dimension theorem for `M = ∏ i, X i`. -/
theorem glDimLE_of_stratified {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module B (X i)]
    [∀ i, Module ℚ (X i)] [∀ i, IsScalarTower ℚ B (X i)] [∀ i, FiniteDimensional ℚ (X i)]
    (lvl : ι → ℕ) (L : ℕ) (hlvl : ∀ i, lvl i ≤ L)
    (X' : ∀ i, Submodule B (X i))
    (hadd : ∀ i, InAdd (ModuleCat.of B ((j : ι) → X j)) (ModuleCat.of B (X' i)))
    (hscalar : ∀ i (f : Module.End B (X i)), ∃ c : ℚ, ∀ x : X i, f x - c • x ∈ X' i)
    (hnilp : ∀ i (f : Module.End B (X i)), (∀ x : X i, f x ∈ X' i) → IsNilpotent f)
    (hcross : ∀ i j, i ≠ j → lvl i ≤ lvl j → ∀ f : X j →ₗ[B] X i, ∀ x : X j, f x ∈ X' i)
    (hnoniso : ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₗ[B] X j))
    (hne_top : ∀ i, X' i ≠ ⊤) :
    GlDimLE (Module.End B (ModuleCat.of B ((j : ι) → X j))) (L + 1) := by
  have : ∀ i, SMulCommClass B ℚ (X i) := fun i =>
    ⟨fun b q x => by
      rw [← algebraMap_smul B q x, ← mul_smul, ← Algebra.commutes q b, mul_smul, algebraMap_smul]⟩
  have : SMulCommClass B ℚ ((j : ι) → X j) := ⟨fun b q m => funext fun i => smul_comm b q (m i)⟩
  have : IsScalarTower ℚ B ((j : ι) → X j) := ⟨fun q b m => funext fun i => smul_assoc q b (m i)⟩
  have : Module.Finite ℚ ((j : ι) → X j) := inferInstance
  have : Module.Finite B ((j : ι) → X j) := Module.Finite.of_restrictScalars_finite ℚ B _
  have : Module.Finite ℚ (Module.End B ((j : ι) → X j)) := Helper3.finite_hom (A := B) ℚ
  have : Module.Finite ℚ (Module.End B ((j : ι) → X j))ᵐᵒᵖ :=
    Module.Finite.of_surjective (MulOpposite.opLinearEquiv ℚ :
      Module.End B ((j : ι) → X j) ≃ₗ[ℚ] (Module.End B ((j : ι) → X j))ᵐᵒᵖ).toLinearMap
      (MulOpposite.opLinearEquiv ℚ).surjective
  let incl (i : ι) : X i →ₗ[B] ((j : ι) → X j) := LinearMap.single B X i
  let proj (i : ι) : ((j : ι) → X j) →ₗ[B] X i := LinearMap.proj i
  let eIdem (i : ι) : (Module.End B ((j : ι) → X j))ᵐᵒᵖ := MulOpposite.op (incl i ∘ₗ proj i)
  have hproj_incl : ∀ i (x : X i), proj i (incl i x) = x := fun i x => Pi.single_eq_same i x
  have hdecomp : ∀ m : (j : ι) → X j, ∑ j : ι, incl j (proj j m) = m := fun m => by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · exact Pi.single_eq_same i (m i)
    · intro j _ hji; exact Pi.single_eq_of_ne (Ne.symm hji) (m j)
    · intro h; exact absurd (Finset.mem_univ i) h
  have heIdem_mul_self : ∀ i, eIdem i * eIdem i = eIdem i := fun i => by
    apply MulOpposite.unop_injective
    refine LinearMap.ext fun m => ?_
    change incl i (proj i (incl i (proj i m))) = incl i (proj i m)
    rw [hproj_incl]
  have heIdem_sum : ∑ i : ι, eIdem i = (1 : (Module.End B ((j : ι) → X j))ᵐᵒᵖ) := by
    apply MulOpposite.unop_injective
    have hsum := map_sum (MulOpposite.opAddEquiv (α := Module.End B ((j : ι) → X j))).symm
      eIdem Finset.univ
    change MulOpposite.unop (∑ i : ι, eIdem i) = ∑ i : ι, MulOpposite.unop (eIdem i) at hsum
    rw [hsum, MulOpposite.unop_one]
    refine LinearMap.ext fun m => ?_
    simp only [LinearMap.sum_apply, Module.End.one_apply]
    exact hdecomp m
  have : ∀ i, IsScalarTower ℚ (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X i) :=
    fun i => ⟨fun q γ φ => LinearMap.ext fun m => by
      change φ ((q • MulOpposite.unop γ) m) = q • φ (MulOpposite.unop γ m)
      exact LinearMap.map_smul_of_tower φ q _⟩
  have : ∀ i, Module.Finite ℚ (((j : ι) → X j) →ₗ[B] X i) :=
    fun i => Helper3.finite_hom (A := B) ℚ
  let Rad (i : ι) : Submodule (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X i) :=
    { carrier := { φ | ∀ x : X i, φ (incl i x) ∈ X' i }
      zero_mem' := fun _ => (X' i).zero_mem
      add_mem' := fun h1 h2 x => (X' i).add_mem (h1 x) (h2 x)
      smul_mem' := fun γ φ hφ x => by
        change φ (MulOpposite.unop γ (incl i x)) ∈ X' i
        rw [← hdecomp (MulOpposite.unop γ (incl i x)), map_sum]
        refine (X' i).sum_mem fun j _ => ?_
        by_cases hji : j = i
        · subst hji; exact hφ _
        · exact comp_mem_sub_of_ne (X' i) (X' j) (hscalar i) (hscalar j) (hnilp i) (hnilp j)
            (hnoniso i j (Ne.symm hji)) (hne_top i) (hne_top j)
            (proj j ∘ₗ MulOpposite.unop γ ∘ₗ incl i) (φ ∘ₗ incl j) x }
  have hP_proj : ∀ i, Projective
      (ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X i)) := fun i => by
    have hΓ : Module.Projective (Module.End B ((j : ι) → X j))ᵐᵒᵖ
        (((j : ι) → X j) →ₗ[B] ((j : ι) → X j)) := by
      let eΓ : (Module.End B ((j : ι) → X j))ᵐᵒᵖ ≃ₗ[(Module.End B ((j : ι) → X j))ᵐᵒᵖ]
          (((j : ι) → X j) →ₗ[B] ((j : ι) → X j)) :=
        { toFun := MulOpposite.unop, invFun := MulOpposite.op,
          left_inv := MulOpposite.op_unop, right_inv := MulOpposite.unop_op,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact Module.Projective.of_equiv eΓ
    have hsplit : Module.Projective (Module.End B ((j : ι) → X j))ᵐᵒᵖ
        (((j : ι) → X j) →ₗ[B] X i) :=
      Module.Projective.of_split
        (post (M := ModuleCat.of B ((j : ι) → X j)) (incl i))
        (post (M := ModuleCat.of B ((j : ι) → X j)) (proj i))
        (LinearMap.ext fun φ => LinearMap.ext fun m => hproj_incl i (φ m))
    exact (IsProjective.iff_projective _).1 hsplit
  have hΓ_gl : GlDimLE (Module.End B ((j : ι) → X j))ᵐᵒᵖ (L + 1) := by
    refine glDimLE_of_idem_filtration eIdem heIdem_sum lvl L hlvl
      (fun i => (((j : ι) → X j) →ₗ[B] X i) ⧸ Rad i) ?_ ?_
    · intro i t hi hIH
      let Ksub : Submodule (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X i) :=
        { carrier := { φ | ∀ m, φ m ∈ X' i }
          zero_mem' := fun _ => (X' i).zero_mem
          add_mem' := fun h1 h2 m => (X' i).add_mem (h1 m) (h2 m)
          smul_mem' := fun γ φ hφ m => hφ (MulOpposite.unop γ m) }
      let Qsub : Submodule (Module.End B ((j : ι) → X j))ᵐᵒᵖ
          ((((j : ι) → X j) →ₗ[B] X i) ⧸ Ksub) := (Rad i).map Ksub.mkQ
      let fK : (((j : ι) → X j) →ₗ[B] X' i) →ₗ[(Module.End B ((j : ι) → X j))ᵐᵒᵖ] Rad i :=
        { toFun := fun φ => ⟨(X' i).subtype ∘ₗ φ, fun x => (φ (incl i x)).2⟩
          map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
          map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl) }
      let pQ : Rad i →ₗ[(Module.End B ((j : ι) → X j))ᵐᵒᵖ] Qsub :=
        { toFun := fun φ => ⟨Ksub.mkQ φ.1, ⟨φ.1, φ.2, rfl⟩⟩
          map_add' := fun _ _ => Subtype.ext (map_add Ksub.mkQ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul Ksub.mkQ _ _) }
      have hfK_inj : Function.Injective fK := fun φ₁ φ₂ h =>
        LinearMap.ext fun m => Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val h) m)
      have hpQ_surj : Function.Surjective pQ := fun q => by
        obtain ⟨φ, hφ, hq⟩ := q.2
        exact ⟨⟨φ, hφ⟩, Subtype.ext hq⟩
      have hex_fK : Function.Exact fK pQ := fun φ => by
        constructor
        · intro h0
          have hmem : φ.1 ∈ Ksub := (Submodule.Quotient.mk_eq_zero Ksub).1 (congrArg Subtype.val h0)
          exact ⟨{ toFun := fun m => ⟨φ.1 m, hmem m⟩
                   map_add' := fun m₁ m₂ => Subtype.ext (map_add φ.1 m₁ m₂)
                   map_smul' := fun b m => Subtype.ext (map_smul φ.1 b m) },
            Subtype.ext (LinearMap.ext fun _ => rfl)⟩
        · rintro ⟨ψ, rfl⟩
          apply Subtype.ext
          exact (Submodule.Quotient.mk_eq_zero Ksub).2 fun m => (ψ m).2
      have hK_proj : Projective
          (ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X' i)) := by
        obtain ⟨r, ι', π', hπι⟩ := hadd i
        have hpow := Helper3.projective_homRight_pow (M := ModuleCat.of B ((j : ι) → X j)) r
        have hX'_proj : Module.Projective (Module.End B ((j : ι) → X j))ᵐᵒᵖ
            (((j : ι) → X j) →ₗ[B] X' i) :=
          Module.Projective.of_split
            (post (M := ModuleCat.of B ((j : ι) → X j)) ι')
            (post (M := ModuleCat.of B ((j : ι) → X j)) π')
            (LinearMap.ext fun φ => LinearMap.ext fun m => LinearMap.congr_fun hπι (φ m))
        exact (IsProjective.iff_projective _).1 hX'_proj
      have hK_pd : HasProjectiveDimensionLT
          (ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X' i)) (t + 1) :=
        hasProjectiveDimensionLT_of_ge _ 1 (t + 1) (by omega)
      have hNoeth : IsNoetherianRing (Module.End B ((j : ι) → X j))ᵐᵒᵖ :=
        IsNoetherianRing.of_finite ℚ _
      have hP_fin : Module.Finite (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X i) :=
        Module.Finite.of_restrictScalars_finite ℚ _ _
      have hQ_fin_quot : Module.Finite (Module.End B ((j : ι) → X j))ᵐᵒᵖ
          ((((j : ι) → X j) →ₗ[B] X i) ⧸ Ksub) :=
        Module.Finite.of_surjective Ksub.mkQ (Submodule.mkQ_surjective _)
      have hQ_fin : Module.Finite (Module.End B ((j : ι) → X j))ᵐᵒᵖ Qsub :=
        Module.Finite.iff_fg.2 (IsNoetherian.noetherian Qsub)
      have hQ_pd : HasProjectiveDimensionLT
          (ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ Qsub) (t + 1) := by
        refine hIH Qsub fun j hj q => ?_
        obtain ⟨φ, hφ, hq⟩ := q.2
        apply Subtype.ext
        change eIdem j • q.1 = 0
        rw [← hq, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        intro m
        change φ (incl j (proj j m)) ∈ X' i
        by_cases hji : j = i
        · subst hji; exact hφ (proj j m)
        · exact hcross i j (Ne.symm hji) (hi.trans hj) (φ ∘ₗ incl j) (proj j m)
      let SK : ShortComplex (ModuleCat.{0} (Module.End B ((j : ι) → X j))ᵐᵒᵖ) :=
        ShortComplex.mk
          (ModuleCat.ofHom (X := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X' i))
            (Y := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (Rad i)) fK)
          (ModuleCat.ofHom (X := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (Rad i))
            (Y := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ Qsub) pQ)
          (by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun φ => Subtype.ext ?_
            exact (Submodule.Quotient.mk_eq_zero Ksub).2 fun m => (φ m).2)
      have hS_K : SK.ShortExact := ModuleCat.shortComplex_shortExact SK hex_fK hfK_inj hpQ_surj
      have hRad_pd := hasProjectiveDimensionLT_of_shortExact hS_K hK_pd hQ_pd
      let SR : ShortComplex (ModuleCat.{0} (Module.End B ((j : ι) → X j))ᵐᵒᵖ) :=
        ShortComplex.mk
          (ModuleCat.ofHom (X := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (Rad i))
            (Y := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X i))
            (Submodule.subtype (Rad i)))
          (ModuleCat.ofHom (X := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ (((j : ι) → X j) →ₗ[B] X i))
            (Y := ModuleCat.of (Module.End B ((j : ι) → X j))ᵐᵒᵖ ((((j : ι) → X j) →ₗ[B] X i) ⧸ Rad i))
            (Submodule.mkQ (Rad i)))
          (by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun φ => ?_
            exact (Submodule.Quotient.mk_eq_zero (Rad i)).2 φ.2)
      have hS_R : SR.ShortExact :=
        ModuleCat.shortComplex_shortExact SR (LinearMap.exact_subtype_mkQ (Rad i))
          Subtype.val_injective (Submodule.mkQ_surjective (Rad i))
      exact (hS_R.hasProjectiveDimensionLT_X₃_iff t (hP_proj i)).2 hRad_pd
    · intro U _ _ hU i u hu
      let u₀ : U := eIdem i • u
      let ψ : (((j : ι) → X j) →ₗ[B] X i) →ₗ[(Module.End B ((j : ι) → X j))ᵐᵒᵖ] U :=
        { toFun := fun φ => MulOpposite.op (incl i ∘ₗ φ) • u₀
          map_add' := fun φ₁ φ₂ => by
            change MulOpposite.op (incl i ∘ₗ (φ₁ + φ₂)) • u₀ = _
            rw [LinearMap.comp_add, MulOpposite.op_add, add_smul]
          map_smul' := fun γ φ => by
            change MulOpposite.op (incl i ∘ₗ (φ ∘ₗ MulOpposite.unop γ)) • u₀ =
              γ • (MulOpposite.op (incl i ∘ₗ φ) • u₀)
            rw [← mul_smul γ (MulOpposite.op (incl i ∘ₗ φ)) u₀]
            rfl }
      have hψ_proj : ψ (proj i) = u₀ := by
        change eIdem i • (eIdem i • u) = eIdem i • u
        rw [← mul_smul, heIdem_mul_self]
      have hψ_surj : Function.Surjective ψ := by
        have hne : LinearMap.range ψ ≠ ⊥ := by
          intro hbot
          have : u₀ ∈ LinearMap.range ψ := ⟨proj i, hψ_proj⟩
          rw [hbot, Submodule.mem_bot] at this; exact hu this
        have htop : LinearMap.range ψ = ⊤ := (hU.eq_bot_or_eq_top _).resolve_left hne
        intro y; exact (LinearMap.mem_range).1 (htop ▸ Submodule.mem_top)
      have hRad_le : Rad i ≤ LinearMap.ker ψ := by
        by_contra hnot
        let img := (Rad i).map ψ
        have himg_ne : img ≠ ⊥ := by
          intro hbot; apply hnot; intro φ hφ
          have : ψ φ ∈ img := ⟨φ, hφ, rfl⟩
          rw [hbot, Submodule.mem_bot] at this; exact this
        have himg_top : img = ⊤ := (hU.eq_bot_or_eq_top _).resolve_left himg_ne
        obtain ⟨φ, hφ, hφu⟩ := (Submodule.mem_map).1 (himg_top ▸ Submodule.mem_top : u₀ ∈ img)
        let a : (Module.End B ((j : ι) → X j))ᵐᵒᵖ := MulOpposite.op (incl i ∘ₗ φ)
        have hb_u : (eIdem i * a * eIdem i) • u₀ = u₀ := by
          rw [mul_smul, mul_smul]
          have heu : eIdem i • u₀ = u₀ := by
            change eIdem i • (eIdem i • u) = _; rw [← mul_smul, heIdem_mul_self]
          rw [heu, show a • u₀ = u₀ from hφu, heu]
        let f : Module.End B (X i) := φ ∘ₗ incl i
        obtain ⟨m, hm⟩ := hnilp i f hφ
        have hb_pow : ∀ n : ℕ, 1 ≤ n →
            (eIdem i * a * eIdem i) ^ n = MulOpposite.op (incl i ∘ₗ (f ^ n) ∘ₗ proj i) := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            cases n with
            | zero =>
              rw [pow_one]; apply MulOpposite.unop_injective
              refine LinearMap.ext fun x => ?_
              change incl i (proj i (incl i (φ (incl i (proj i x))))) = incl i (φ (incl i (proj i x)))
              rw [hproj_incl]
            | succ n =>
              rw [pow_succ, ih (by omega)]
              apply MulOpposite.unop_injective
              refine LinearMap.ext fun x => ?_
              change incl i (proj i (incl i (φ (incl i (proj i
                (incl i ((f ^ (n + 1)) (proj i x)))))))) =
                incl i (((f ^ (n + 1)) * f) (proj i x))
              simp only [hproj_incl]
              change incl i ((f * f ^ (n + 1)) (proj i x)) = incl i ((f ^ (n + 1) * f) (proj i x))
              rw [Commute.pow_self f (n + 1)]
        have hb_zero : (eIdem i * a * eIdem i) ^ (m + 1) = 0 := by
          rw [hb_pow (m + 1) (Nat.succ_pos m), pow_succ, hm, zero_mul]
          apply MulOpposite.unop_injective; refine LinearMap.ext fun x => ?_; simp
        have hfix : ∀ n : ℕ, ((eIdem i * a * eIdem i) ^ n) • u₀ = u₀ := by
          intro n; induction n with
          | zero => rw [pow_zero, one_smul]
          | succ n ih => rw [pow_succ', mul_smul, ih, hb_u]
        exact hu (by change u₀ = 0; rw [← hfix (m + 1), hb_zero, zero_smul])
      let ψbar := (Rad i).liftQ ψ hRad_le
      have hψbar_surj : Function.Surjective ψbar := fun y => by
        obtain ⟨φ, rfl⟩ := hψ_surj y; exact ⟨Submodule.Quotient.mk φ, rfl⟩
      have hψbar_inj : Function.Injective ψbar := by
        rw [injective_iff_map_eq_zero]; intro s hs
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ s
        obtain ⟨c, hc⟩ := hscalar i (φ ∘ₗ incl i)
        have hdiff : φ - c • proj i ∈ Rad i := fun x => by
          change φ (incl i x) - c • proj i (incl i x) ∈ X' i; rw [hproj_incl]; exact hc x
        have hmk : Submodule.Quotient.mk (p := Rad i) φ =
            (algebraMap ℚ (Module.End B ((j : ι) → X j))ᵐᵒᵖ c) • Submodule.Quotient.mk (proj i) := by
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, algebraMap_smul]; exact hdiff
        by_cases hc0 : c = 0
        · rw [hmk, hc0, map_zero, zero_smul]
        · exfalso
          rw [hmk, map_smul] at hs
          have h1 : (algebraMap ℚ (Module.End B ((j : ι) → X j))ᵐᵒᵖ c⁻¹) •
              ((algebraMap ℚ (Module.End B ((j : ι) → X j))ᵐᵒᵖ c) •
                ψbar (Submodule.Quotient.mk (proj i))) = 0 := by rw [hs, smul_zero]
          rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_smul] at h1
          exact hu (hψ_proj.symm.trans h1)
      exact ⟨LinearEquiv.ofBijective ψbar ⟨hψbar_inj, hψbar_surj⟩⟩
  exact (glDimLE_op_iff (E := Module.End B ((j : ι) → X j)) ℚ).1 hΓ_gl

end AbstractStrat

end UpperBound

end PartUpperStrat

section PartUpperExtHelpers

namespace UpperBound

open ExtData Finset BigOperators

instance instFiniteDimensionalJSub (k a : ℕ) : FiniteDimensional ℚ (JSub k a) :=
  Module.Finite.of_injective ((JSub k a).subtype.restrictScalars ℚ) Subtype.val_injective

instance instFiniteDimensionalDSub (k a : ℕ) : FiniteDimensional ℚ (DSub k a) :=
  Module.Finite.of_injective ((DSub k a).subtype.restrictScalars ℚ) Subtype.val_injective

lemma JSub_zero_top {k : ℕ} (x : EvenExt k) : x ∈ JSub k 0 := fun _ hS => by omega

lemma DSub_zero_top {k : ℕ} (d : OddExt k) : d ∈ DSub k 0 := fun S hS => by
  obtain ⟨r, hr⟩ := S.2; omega

lemma JSub_k_plus_one_eq_zero {k : ℕ} {x : EvenExt k} (hx : x ∈ JSub k (k + 1)) : x = 0 := by
  apply EvenExt.ext
  intro S
  have hlt : S.1.card < 2 * (k + 1) := by
    have hle : S.1.card ≤ 2 * k + 1 := by simpa using S.1.card_le_univ
    obtain ⟨r, hr⟩ := S.2
    omega
  exact hx S hlt

lemma DSub_k_plus_one_eq_zero {k : ℕ} {x : OddExt k} (hx : x ∈ DSub k (k + 1)) : x = 0 := by
  apply OddExt.ext
  intro S
  have hlt : S.1.card < 2 * (k + 1) + 1 := by
    have hle : S.1.card ≤ 2 * k + 1 := by simpa using S.1.card_le_univ
    omega
  exact hx S hlt

lemma JSub_mul_JSub_mem {k a b : ℕ} {x y : EvenExt k} (hx : x ∈ JSub k a) (hy : y ∈ JSub k b) :
    x * y ∈ JSub k (a + b) := by
  intro S hS
  have h0 : EvenExt.toExt (x * y) S.1 = 0 := by
    rw [EvenExt.toExt_mul, ExtAlg.mul_apply]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hsub : A ⊆ S.1 := Finset.mem_powerset.1 hA
    have hcard : A.card + (S.1 \ A).card = S.1.card := by
      rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
    by_cases hAe : Even A.card
    · by_cases hBe : Even (S.1 \ A).card
      · have hcases : A.card < 2 * a ∨ (S.1 \ A).card < 2 * b := by omega
        rcases hcases with hltA | hltB
        · have h1 : EvenExt.toExt x A = 0 := by simp [EvenExt.toExt, hAe, hx ⟨A, hAe⟩ hltA]
          rw [h1, mul_zero, zero_mul]
        · have h2 : EvenExt.toExt y (S.1 \ A) = 0 := by
            simp [EvenExt.toExt, hBe, hy ⟨S.1 \ A, hBe⟩ hltB]
          rw [h2, mul_zero]
      · have h2 : EvenExt.toExt y (S.1 \ A) = 0 := by simp [EvenExt.toExt, hBe]
        rw [h2, mul_zero]
    · have h1 : EvenExt.toExt x A = 0 := by simp [EvenExt.toExt, hAe]
      rw [h1, mul_zero, zero_mul]
  simpa [EvenExt.toExt, S.2] using h0

lemma JSub_mul_DSub_mem {k a b : ℕ} {x : EvenExt k} {d : OddExt k}
    (hx : x ∈ JSub k a) (hd : d ∈ DSub k b) : x • d ∈ DSub k (a + b) := by
  intro S hS
  have h0 : OddExt.toExt (x • d) S.1 = 0 := by
    rw [OddExt.toExt_smul, ExtAlg.mul_apply]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hsub : A ⊆ S.1 := Finset.mem_powerset.1 hA
    have hcard : A.card + (S.1 \ A).card = S.1.card := by
      rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
    by_cases hAe : Even A.card
    · by_cases hBo : Odd (S.1 \ A).card
      · have hcases : A.card < 2 * a ∨ (S.1 \ A).card < 2 * b + 1 := by omega
        rcases hcases with hltA | hltB
        · have h1 : EvenExt.toExt x A = 0 := by simp [EvenExt.toExt, hAe, hx ⟨A, hAe⟩ hltA]
          rw [h1, mul_zero, zero_mul]
        · have h2 : OddExt.toExt d (S.1 \ A) = 0 := by
            simp [OddExt.toExt, hBo, hd ⟨S.1 \ A, hBo⟩ hltB]
          rw [h2, mul_zero]
      · have h2 : OddExt.toExt d (S.1 \ A) = 0 := by simp [OddExt.toExt, hBo]
        rw [h2, mul_zero]
    · have h1 : EvenExt.toExt x A = 0 := by simp [EvenExt.toExt, hAe]
      rw [h1, mul_zero, zero_mul]
  simpa [OddExt.toExt, S.2] using h0

lemma evenExt_eq_sum_eb {k : ℕ} (x : EvenExt k) :
    x = ∑ A : EvenSet k, x A • EvenExt.eb A := by
  apply EvenExt.ext; intro S
  rw [EvenExt.sum_apply, Finset.sum_eq_single S]
  · simp [EvenExt.eb_apply]
  · intro A _ hne; simp [EvenExt.eb_apply, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma oddExt_eq_sum_eb {k : ℕ} (d : OddExt k) :
    d = ∑ A : OddSet k, d A • OddExt.eb A := by
  apply OddExt.ext; intro S
  rw [OddExt.sum_apply, Finset.sum_eq_single S]
  · simp [OddExt.eb_apply]
  · intro A _ hne; simp [OddExt.eb_apply, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evenExt_eb_mem_JSub {k a : ℕ} (A : EvenSet k) (hA : 2 * a ≤ A.1.card) :
    EvenExt.eb A ∈ JSub k a := fun S hS => by
  have hne : S ≠ A := fun h => by rw [h] at hS; omega
  simp [EvenExt.eb_apply, hne]

lemma oddExt_eb_mem_DSub {k a : ℕ} (A : OddSet k) (hA : 2 * a + 1 ≤ A.1.card) :
    OddExt.eb A ∈ DSub k a := fun S hS => by
  have hne : S ≠ A := fun h => by rw [h] at hS; omega
  simp [OddExt.eb_apply, hne]

/-- If `g : J_a → J_a` maps into `J_{a+1}`, then for all `b ≥ a`, `g(J_b) ⊆ J_{b+1}`. -/
lemma JSub_map_step {k a : ℕ} (g : JSub k a →ₗ[EvenExt k] JSub k a)
    (hg : ∀ x : JSub k a, (g x).1 ∈ JSub k (a + 1)) :
    ∀ d : ℕ, ∀ x : EvenExt k, (hx : x ∈ JSub k (a + d)) →
      (g ⟨x, JSub_mono (Nat.le_add_right a d) hx⟩).1 ∈ JSub k (a + d + 1) := by
  intro d
  induction d with
  | zero => intro x hx; simpa using hg ⟨x, hx⟩
  | succ d ih =>
    intro x hx
    have hsum : (⟨x, JSub_mono (Nat.le_add_right a (d + 1)) hx⟩ : JSub k a) =
        ∑ A : EvenSet k, if hA : 2 * (a + d + 1) ≤ A.1.card then
          (algebraMap ℚ (EvenExt k) (x A)) • (⟨EvenExt.eb A, evenExt_eb_mem_JSub A (by omega)⟩ : JSub k a)
        else 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change x = _
      conv_lhs => rw [evenExt_eq_sum_eb x]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with hA
      · change x A • EvenExt.eb A = algebraMap ℚ (EvenExt k) (x A) * EvenExt.eb A
        rw [Algebra.smul_def]
      · have hxA : x A = 0 := hx A (by omega)
        rw [hxA, zero_smul]; rfl
    rw [hsum, map_sum, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun A _ => ?_
    split_ifs with hA
    · rw [map_smul]
      change algebraMap ℚ (EvenExt k) (x A) * (g ⟨EvenExt.eb A, _⟩).1 ∈ JSub k (a + (d + 1) + 1)
      rw [← Algebra.smul_def]
      refine JSub_smul_rat (x A) ?_
      have h2 : 2 ≤ A.1.card := by omega
      obtain ⟨U, hUA, hUcard⟩ := Finset.exists_subset_card_eq h2
      let T : Finset (Fin (2 * k + 1)) := A.1 \ U
      have hdUT : Disjoint U T := disjoint_sdiff_self_right
      have huUT : U ∪ T = A.1 := Finset.union_sdiff_of_subset hUA
      have hUeven : Even U.card := ⟨1, by omega⟩
      have hTcard : T.card = A.1.card - 2 := by rw [Finset.card_sdiff_of_subset hUA, hUcard]
      have hTeven : Even T.card := by obtain ⟨r, hr⟩ := A.2; exact ⟨r - 1, by omega⟩
      have hsn : extSign U T ≠ 0 := extSign_ne_zero hdUT
      have hmul : EvenExt.eb ⟨U, hUeven⟩ * EvenExt.eb ⟨T, hTeven⟩ = extSign U T • EvenExt.eb A := by
        apply EvenExt.toExt_injective
        rw [EvenExt.toExt_mul, EvenExt.toExt_smul, EvenExt.toExt_eb, EvenExt.toExt_eb,
          EvenExt.toExt_eb, ExtAlg.eb_mul_eb, huUT]
      have hT_ge_a : 2 * a ≤ (⟨T, hTeven⟩ : EvenSet k).1.card := by dsimp; omega
      have hT_ge_ad : 2 * (a + d) ≤ (⟨T, hTeven⟩ : EvenSet k).1.card := by dsimp; omega
      have hU_ge_1 : 2 * 1 ≤ (⟨U, hUeven⟩ : EvenSet k).1.card := by dsimp; omega
      have heq_sub : (⟨EvenExt.eb A, evenExt_eb_mem_JSub A (by omega)⟩ : JSub k a) =
          (algebraMap ℚ (EvenExt k) (extSign U T)⁻¹ * EvenExt.eb ⟨U, hUeven⟩) •
            (⟨EvenExt.eb ⟨T, hTeven⟩, evenExt_eb_mem_JSub ⟨T, hTeven⟩ hT_ge_a⟩ : JSub k a) := by
        apply Subtype.ext
        change EvenExt.eb A = (algebraMap ℚ (EvenExt k) (extSign U T)⁻¹ * EvenExt.eb ⟨U, hUeven⟩) *
          EvenExt.eb ⟨T, hTeven⟩
        rw [mul_assoc, hmul, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hsn, one_smul]
      rw [heq_sub, map_smul]
      change (algebraMap ℚ (EvenExt k) (extSign U T)⁻¹ * EvenExt.eb ⟨U, hUeven⟩) *
        (g ⟨EvenExt.eb ⟨T, hTeven⟩, _⟩).1 ∈ JSub k (a + (d + 1) + 1)
      rw [mul_assoc, ← Algebra.smul_def]
      refine JSub_smul_rat _ ?_
      have hgT : (g ⟨EvenExt.eb ⟨T, hTeven⟩, _⟩).1 ∈ JSub k (a + d + 1) :=
        ih (EvenExt.eb ⟨T, hTeven⟩) (evenExt_eb_mem_JSub ⟨T, hTeven⟩ hT_ge_ad)
      have hUmem : EvenExt.eb ⟨U, hUeven⟩ ∈ JSub k 1 := evenExt_eb_mem_JSub ⟨U, hUeven⟩ hU_ge_1
      have hprod := JSub_mul_JSub_mem hUmem hgT
      have heq_idx : 1 + (a + d + 1) = a + (d + 1) + 1 := by omega
      rwa [heq_idx] at hprod
    · simp

/-- If `g : D_a → D_a` maps into `D_{a+1}`, then for all `b ≥ a`, `g(D_b) ⊆ D_{b+1}`. -/
lemma DSub_map_step {k a : ℕ} (g : DSub k a →ₗ[EvenExt k] DSub k a)
    (hg : ∀ x : DSub k a, (g x).1 ∈ DSub k (a + 1)) :
    ∀ d : ℕ, ∀ x : OddExt k, (hx : x ∈ DSub k (a + d)) →
      (g ⟨x, DSub_mono (Nat.le_add_right a d) hx⟩).1 ∈ DSub k (a + d + 1) := by
  intro d
  induction d with
  | zero => intro x hx; simpa using hg ⟨x, hx⟩
  | succ d ih =>
    intro x hx
    have hsum : (⟨x, DSub_mono (Nat.le_add_right a (d + 1)) hx⟩ : DSub k a) =
        ∑ A : OddSet k, if hA : 2 * (a + d + 1) + 1 ≤ A.1.card then
          (algebraMap ℚ (EvenExt k) (x A)) • (⟨OddExt.eb A, oddExt_eb_mem_DSub A (by omega)⟩ : DSub k a)
        else 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change x = _
      conv_lhs => rw [oddExt_eq_sum_eb x]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with hA
      · change x A • OddExt.eb A = algebraMap ℚ (EvenExt k) (x A) • OddExt.eb A
        rw [algebraMap_smul]
      · have hxA : x A = 0 := hx A (by omega)
        rw [hxA, zero_smul]; rfl
    rw [hsum, map_sum, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun A _ => ?_
    split_ifs with hA
    · rw [map_smul]
      change algebraMap ℚ (EvenExt k) (x A) • (g ⟨OddExt.eb A, _⟩).1 ∈ DSub k (a + (d + 1) + 1)
      rw [algebraMap_smul]
      refine DSub_smul_rat (x A) ?_
      have h2 : 2 ≤ A.1.card := by omega
      obtain ⟨U, hUA, hUcard⟩ := Finset.exists_subset_card_eq h2
      let T : Finset (Fin (2 * k + 1)) := A.1 \ U
      have hdUT : Disjoint U T := disjoint_sdiff_self_right
      have huUT : U ∪ T = A.1 := Finset.union_sdiff_of_subset hUA
      have hUeven : Even U.card := ⟨1, by omega⟩
      have hTcard : T.card = A.1.card - 2 := by rw [Finset.card_sdiff_of_subset hUA, hUcard]
      have hTodd : Odd T.card := by obtain ⟨r, hr⟩ := A.2; exact ⟨r - 1, by omega⟩
      have hsn : extSign U T ≠ 0 := extSign_ne_zero hdUT
      have hmul : EvenExt.eb ⟨U, hUeven⟩ • OddExt.eb ⟨T, hTodd⟩ = extSign U T • OddExt.eb A := by
        apply OddExt.toExt_injective
        rw [OddExt.toExt_smul, OddExt.toExt_smul_rat, EvenExt.toExt_eb, OddExt.toExt_eb,
          OddExt.toExt_eb, ExtAlg.eb_mul_eb, huUT]
      have hT_ge_a : 2 * a + 1 ≤ (⟨T, hTodd⟩ : OddSet k).1.card := by dsimp; omega
      have hT_ge_ad : 2 * (a + d) + 1 ≤ (⟨T, hTodd⟩ : OddSet k).1.card := by dsimp; omega
      have hU_ge_1 : 2 * 1 ≤ (⟨U, hUeven⟩ : EvenSet k).1.card := by dsimp; omega
      have heq_sub : (⟨OddExt.eb A, oddExt_eb_mem_DSub A (by omega)⟩ : DSub k a) =
          (algebraMap ℚ (EvenExt k) (extSign U T)⁻¹ * EvenExt.eb ⟨U, hUeven⟩) •
            (⟨OddExt.eb ⟨T, hTodd⟩, oddExt_eb_mem_DSub ⟨T, hTodd⟩ hT_ge_a⟩ : DSub k a) := by
        apply Subtype.ext
        change OddExt.eb A = (algebraMap ℚ (EvenExt k) (extSign U T)⁻¹ * EvenExt.eb ⟨U, hUeven⟩) •
          OddExt.eb ⟨T, hTodd⟩
        rw [mul_smul, hmul, algebraMap_smul, smul_smul, inv_mul_cancel₀ hsn, one_smul]
      rw [heq_sub, map_smul]
      change (algebraMap ℚ (EvenExt k) (extSign U T)⁻¹ * EvenExt.eb ⟨U, hUeven⟩) •
        (g ⟨OddExt.eb ⟨T, hTodd⟩, _⟩).1 ∈ DSub k (a + (d + 1) + 1)
      rw [mul_smul, algebraMap_smul]
      refine DSub_smul_rat _ ?_
      have hgT : (g ⟨OddExt.eb ⟨T, hTodd⟩, _⟩).1 ∈ DSub k (a + d + 1) :=
        ih (OddExt.eb ⟨T, hTodd⟩) (oddExt_eb_mem_DSub ⟨T, hTodd⟩ hT_ge_ad)
      have hUmem : EvenExt.eb ⟨U, hUeven⟩ ∈ JSub k 1 := evenExt_eb_mem_JSub ⟨U, hUeven⟩ hU_ge_1
      have hprod := JSub_mul_DSub_mem hUmem hgT
      have heq_idx : 1 + (a + d + 1) = a + (d + 1) + 1 := by omega
      rwa [heq_idx] at hprod
    · simp

lemma JSub_map_pow_mem {k a : ℕ} (g : JSub k a →ₗ[EvenExt k] JSub k a)
    (hg : ∀ x : JSub k a, (g x).1 ∈ JSub k (a + 1)) :
    ∀ n : ℕ, ∀ x : JSub k a, ((g ^ n) x).1 ∈ JSub k (a + n) := by
  intro n
  induction n with
  | zero => intro x; simp [x.2]
  | succ n ih =>
    intro x
    rw [pow_succ']
    exact JSub_map_step g hg n ((g ^ n) x).1 (ih x)

lemma DSub_map_pow_mem {k a : ℕ} (g : DSub k a →ₗ[EvenExt k] DSub k a)
    (hg : ∀ x : DSub k a, (g x).1 ∈ DSub k (a + 1)) :
    ∀ n : ℕ, ∀ x : DSub k a, ((g ^ n) x).1 ∈ DSub k (a + n) := by
  intro n
  induction n with
  | zero => intro x; simp [x.2]
  | succ n ih =>
    intro x
    rw [pow_succ']
    exact DSub_map_step g hg n ((g ^ n) x).1 (ih x)

lemma mem_JSub_k_of_J1_annih {k : ℕ} {r : EvenExt k}
    (hr : ∀ u : EvenExt k, u ∈ JSub k 1 → u * r = 0) : r ∈ JSub k k := by
  intro A hA
  have hcompl : 2 ≤ A.1ᶜ.card := by
    have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
    omega
  obtain ⟨U, hUc, hUcard⟩ := Finset.exists_subset_card_eq hcompl
  have hUeven : Even U.card := ⟨1, by omega⟩
  have hU_ge_1 : 2 * 1 ≤ (⟨U, hUeven⟩ : EvenSet k).1.card := by dsimp; omega
  have hUmem : EvenExt.eb ⟨U, hUeven⟩ ∈ JSub k 1 := evenExt_eb_mem_JSub ⟨U, hUeven⟩ hU_ge_1
  have hdisj : Disjoint U A.1 := Finset.disjoint_left.2 fun x hx =>
    Finset.mem_compl.1 (hUc hx)
  have h0 := congrArg (fun z => EvenExt.toExt z (U ∪ A.1)) (hr (EvenExt.eb ⟨U, hUeven⟩) hUmem)
  rw [EvenExt.toExt_mul, EvenExt.toExt_eb, EvenExt.toExt_zero, ExtAlg.eb_mul_apply,
    if_pos Finset.subset_union_left, Finset.union_sdiff_cancel_left hdisj, ExtAlg.zero_apply] at h0
  have hsn : extSign U A.1 ≠ 0 := extSign_ne_zero hdisj
  have hrA := (mul_eq_zero.1 h0).resolve_left hsn
  simpa [EvenExt.toExt, A.2] using hrA

lemma mem_DSub_k_of_J1_annih {k : ℕ} {d : OddExt k}
    (hd : ∀ u : EvenExt k, u ∈ JSub k 1 → u • d = 0) : d ∈ DSub k k := by
  intro A hA
  have hcompl : 2 ≤ A.1ᶜ.card := by
    have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
    obtain ⟨r, hr⟩ := A.2
    omega
  obtain ⟨U, hUc, hUcard⟩ := Finset.exists_subset_card_eq hcompl
  have hUeven : Even U.card := ⟨1, by omega⟩
  have hU_ge_1 : 2 * 1 ≤ (⟨U, hUeven⟩ : EvenSet k).1.card := by dsimp; omega
  have hUmem : EvenExt.eb ⟨U, hUeven⟩ ∈ JSub k 1 := evenExt_eb_mem_JSub ⟨U, hUeven⟩ hU_ge_1
  have hdisj : Disjoint U A.1 := Finset.disjoint_left.2 fun x hx =>
    Finset.mem_compl.1 (hUc hx)
  have h0 := congrArg (fun z => OddExt.toExt z (U ∪ A.1)) (hd (EvenExt.eb ⟨U, hUeven⟩) hUmem)
  rw [OddExt.toExt_smul, EvenExt.toExt_eb, OddExt.toExt_zero, ExtAlg.eb_mul_apply,
    if_pos Finset.subset_union_left, Finset.union_sdiff_cancel_left hdisj, ExtAlg.zero_apply] at h0
  have hsn : extSign U A.1 ≠ 0 := extSign_ne_zero hdisj
  have hdA := (mul_eq_zero.1 h0).resolve_left hsn
  simpa [OddExt.toExt, A.2] using hdA

/-- Every `y ∈ DSub k a` is in the `ℚ`-span of `{ x • d | x ∈ JSub k a, d ∈ OddExt k }`. -/
lemma map_DSub_eq_zero_of_kill_JSub_smul {k a b : ℕ} (hba : b ≤ a)
    {W : Type} [AddCommGroup W] [Module (EvenExt k) W]
    (f : DSub k b →ₗ[EvenExt k] W)
    (hkill : ∀ (x : EvenExt k) (hx : x ∈ JSub k a) (d : OddExt k),
      f ⟨x • d, DSub_mono hba (by simpa using JSub_mul_DSub_mem hx (DSub_zero_top d))⟩ = 0)
    (y : OddExt k) (hy : y ∈ DSub k a) :
    f ⟨y, DSub_mono hba hy⟩ = 0 := by
  have hsum : (⟨y, DSub_mono hba hy⟩ : DSub k b) =
      ∑ A : OddSet k, if hA : 2 * a + 1 ≤ A.1.card then
        (algebraMap ℚ (EvenExt k) (y A)) • (⟨OddExt.eb A, oddExt_eb_mem_DSub A (by omega)⟩ : DSub k b)
      else 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change y = _
    conv_lhs => rw [oddExt_eq_sum_eb y]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with hA
    · change y A • OddExt.eb A = algebraMap ℚ (EvenExt k) (y A) • OddExt.eb A
      rw [algebraMap_smul]
    · have hyA : y A = 0 := hy A (by omega)
      rw [hyA, zero_smul]; rfl
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  split_ifs with hA
  · rw [map_smul]
    have hpos : 0 < A.1.card := by omega
    obtain ⟨i, hiA⟩ := Finset.card_pos.1 hpos
    let T : Finset (Fin (2 * k + 1)) := A.1.erase i
    have hTeven : Even T.card := by
      have hc : T.card = A.1.card - 1 := Finset.card_erase_of_mem hiA
      obtain ⟨r, hr⟩ := A.2; exact ⟨r, by omega⟩
    have hTcard : 2 * a ≤ (⟨T, hTeven⟩ : EvenSet k).1.card := by
      have hc : T.card = A.1.card - 1 := Finset.card_erase_of_mem hiA
      dsimp; omega
    have hdTi : Disjoint T {i} := Finset.disjoint_singleton_right.2 (Finset.notMem_erase i A.1)
    have huTi : T ∪ {i} = A.1 := by ext z; simp [T]; by_cases hz : z = i <;> simp [hz, hiA]
    have hiodd : Odd ({i} : Finset (Fin (2 * k + 1))).card := ⟨0, by simp⟩
    have hsn : extSign T {i} ≠ 0 := extSign_ne_zero hdTi
    have hmul : EvenExt.eb ⟨T, hTeven⟩ • OddExt.eb ⟨{i}, hiodd⟩ = extSign T {i} • OddExt.eb A := by
      apply OddExt.toExt_injective
      rw [OddExt.toExt_smul, OddExt.toExt_smul_rat, EvenExt.toExt_eb, OddExt.toExt_eb,
        OddExt.toExt_eb, ExtAlg.eb_mul_eb, huTi]
    have hTmem : EvenExt.eb ⟨T, hTeven⟩ ∈ JSub k a := evenExt_eb_mem_JSub ⟨T, hTeven⟩ hTcard
    have hprod_mem : EvenExt.eb ⟨T, hTeven⟩ • OddExt.eb ⟨{i}, hiodd⟩ ∈ DSub k a := by
      simpa using JSub_mul_DSub_mem hTmem (DSub_zero_top (OddExt.eb ⟨{i}, hiodd⟩))
    have hA_eq : (⟨OddExt.eb A, oddExt_eb_mem_DSub A (by omega)⟩ : DSub k b) =
        (algebraMap ℚ (EvenExt k) (extSign T {i})⁻¹) •
          (⟨EvenExt.eb ⟨T, hTeven⟩ • OddExt.eb ⟨{i}, hiodd⟩, DSub_mono hba hprod_mem⟩ : DSub k b) := by
      apply Subtype.ext
      change OddExt.eb A = algebraMap ℚ (EvenExt k) (extSign T {i})⁻¹ •
        (EvenExt.eb ⟨T, hTeven⟩ • OddExt.eb ⟨{i}, hiodd⟩)
      rw [hmul, algebraMap_smul, smul_smul, inv_mul_cancel₀ hsn, one_smul]
    rw [hA_eq, map_smul, hkill _ hTmem (OddExt.eb ⟨{i}, hiodd⟩), smul_zero, smul_zero]
  · simp

/-- Volume functional on `OddExt k`. -/
def volOdd (k : ℕ) : OddExt k →ₗ[ℚ] ℚ where
  toFun d := d ⟨Finset.univ, ⟨k, by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma volOdd_even_eb_smul {k : ℕ} (A : EvenSet k) (d : OddExt k) :
    volOdd k (EvenExt.eb A • d) =
      extSign A.1 A.1ᶜ * d ⟨A.1ᶜ, by
        have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
        obtain ⟨r, hr⟩ := A.2; exact ⟨k - r, by omega⟩⟩ := by
  have h1 := OddExt.toExt_smul (EvenExt.eb A) d
  have h2 := congrArg (fun z => z Finset.univ) h1
  rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply, if_pos (Finset.subset_univ _)] at h2
  have hsdiff : Finset.univ \ A.1 = A.1ᶜ := by ext x; simp
  rw [hsdiff] at h2
  have hodd_c : Odd A.1ᶜ.card := by
    have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
    obtain ⟨r, hr⟩ := A.2; exact ⟨k - r, by omega⟩
  have hodd_u : Odd (Finset.univ : Finset (Fin (2 * k + 1))).card := ⟨k, by simp⟩
  change (EvenExt.eb A • d) ⟨Finset.univ, hodd_u⟩ = _
  simpa [OddExt.toExt, hodd_u, hodd_c] using h2

lemma volOdd_smul_odd_eb {k : ℕ} (r : EvenExt k) (B : OddSet k) :
    volOdd k (r • OddExt.eb B) =
      extSign B.1ᶜ B.1 * r ⟨B.1ᶜ, by
        have hc : B.1.card + B.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
        obtain ⟨a, ha⟩ := B.2; exact ⟨k - a, by omega⟩⟩ := by
  have h1 := OddExt.toExt_smul r (OddExt.eb B)
  have h2 := congrArg (fun z => z Finset.univ) h1
  rw [OddExt.toExt_eb, ExtAlg.mul_eb_apply, if_pos (Finset.subset_univ _)] at h2
  have hsdiff : Finset.univ \ B.1 = B.1ᶜ := by ext x; simp
  rw [hsdiff] at h2
  have heven_c : Even B.1ᶜ.card := by
    have hc : B.1.card + B.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
    obtain ⟨a, ha⟩ := B.2; exact ⟨k - a, by omega⟩
  have hodd_u : Odd (Finset.univ : Finset (Fin (2 * k + 1))).card := ⟨k, by simp⟩
  change (r • OddExt.eb B) ⟨Finset.univ, hodd_u⟩ = _
  simpa [OddExt.toExt, EvenExt.toExt, hodd_u, heven_c] using h2

lemma oddExt_eq_of_volOdd {k : ℕ} {d₁ d₂ : OddExt k}
    (h : ∀ r : EvenExt k, volOdd k (r • d₁) = volOdd k (r • d₂)) : d₁ = d₂ := by
  apply OddExt.ext; intro B
  have heven_c : Even B.1ᶜ.card := by
    have hc : B.1.card + B.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
    obtain ⟨a, ha⟩ := B.2; exact ⟨k - a, by omega⟩
  have h1 := h (EvenExt.eb ⟨B.1ᶜ, heven_c⟩)
  rw [volOdd_even_eb_smul, volOdd_even_eb_smul] at h1
  simp only [compl_compl] at h1
  exact mul_left_cancel₀ (extSign_ne_zero disjoint_compl_left) h1

lemma evenExt_eq_of_volOdd {k : ℕ} {r₁ r₂ : EvenExt k}
    (h : ∀ d : OddExt k, volOdd k (r₁ • d) = volOdd k (r₂ • d)) : r₁ = r₂ := by
  apply EvenExt.ext; intro A
  have hodd_c : Odd A.1ᶜ.card := by
    have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
    obtain ⟨a, ha⟩ := A.2; exact ⟨k - a, by omega⟩
  have h1 := h (OddExt.eb ⟨A.1ᶜ, hodd_c⟩)
  rw [volOdd_smul_odd_eb, volOdd_smul_odd_eb] at h1
  simp only [compl_compl] at h1
  exact mul_left_cancel₀ (extSign_ne_zero disjoint_compl_right) h1

/-- Strict monotonicity of `finrank ℚ (JSub k a)` and `finrank ℚ (DSub k a)` for `a ≤ k`. -/
lemma finrank_JSub_strictAnti {k a b : ℕ} (hab : a < b) (hbk : b ≤ k) :
    Module.finrank ℚ (JSub k b) < Module.finrank ℚ (JSub k a) := by
  have hle : (JSub k b).restrictScalars ℚ ≤ (JSub k a).restrictScalars ℚ := JSub_mono (le_of_lt hab)
  have hlt : (JSub k b).restrictScalars ℚ < (JSub k a).restrictScalars ℚ := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hcard : 2 * a ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp; omega
    obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hcard
    let Ae : EvenSet k := ⟨A, ⟨a, by omega⟩⟩
    have hAe_card : Ae.1.card = 2 * a := hA
    have hmem : EvenExt.eb Ae ∈ (JSub k a).restrictScalars ℚ :=
      evenExt_eb_mem_JSub Ae (by omega)
    rw [← heq] at hmem
    have h0 : EvenExt.eb Ae Ae = 0 := hmem Ae (by omega)
    simp [EvenExt.eb_apply] at h0
  exact Submodule.finrank_lt_finrank_of_lt hlt

lemma finrank_DSub_strictAnti {k a b : ℕ} (hab : a < b) (hbk : b ≤ k) :
    Module.finrank ℚ (DSub k b) < Module.finrank ℚ (DSub k a) := by
  have hle : (DSub k b).restrictScalars ℚ ≤ (DSub k a).restrictScalars ℚ := DSub_mono (le_of_lt hab)
  have hlt : (DSub k b).restrictScalars ℚ < (DSub k a).restrictScalars ℚ := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hcard : 2 * a + 1 ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp; omega
    obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hcard
    let Ao : OddSet k := ⟨A, ⟨a, by omega⟩⟩
    have hAo_card : Ao.1.card = 2 * a + 1 := hA
    have hmem : OddExt.eb Ao ∈ (DSub k a).restrictScalars ℚ :=
      oddExt_eb_mem_DSub Ao (by omega)
    rw [← heq] at hmem
    have h0 : OddExt.eb Ao Ao = 0 := hmem Ao (by omega)
    simp [OddExt.eb_apply] at h0
  exact Submodule.finrank_lt_finrank_of_lt hlt

lemma finrank_DSub_k_eq_one (k : ℕ) : Module.finrank ℚ (DSub k k) = 1 := by
  let U : OddSet k := ⟨Finset.univ, ⟨k, by simp⟩⟩
  let e : DSub k k ≃ₗ[ℚ] ℚ :=
    { toFun := fun d => d.1 U
      invFun := fun q => ⟨q • OddExt.eb U, DSub_smul_rat q (oddExt_eb_mem_DSub U (by simp [U]))⟩
      left_inv := fun d => Subtype.ext (OddExt.ext fun S => by
        by_cases hSU : S = U
        · subst hSU; simp [OddExt.eb_apply]
        · have hlt : S.1.card < 2 * k + 1 := by
            have hne : S.1 ≠ Finset.univ := fun h => hSU (Subtype.ext h)
            have hlt' : S.1.card < (Finset.univ : Finset (Fin (2 * k + 1))).card :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
            simpa using hlt'
          simp [OddExt.eb_apply, hSU, d.2 S hlt])
      right_inv := fun q => by simp [OddExt.eb_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

lemma finrank_JSub_k_eq {k : ℕ} : Module.finrank ℚ (JSub k k) = 2 * k + 1 := by
  have hf_card : ∀ i : Fin (2 * k + 1), (Finset.univ.erase i).card = 2 * k := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  let f : Fin (2 * k + 1) → EvenSet k := fun i =>
    ⟨Finset.univ.erase i, ⟨k, by rw [hf_card i]; omega⟩⟩
  let e : JSub k k ≃ₗ[ℚ] (Fin (2 * k + 1) → ℚ) :=
    { toFun := fun x i => x.1 (f i)
      invFun := fun c => ⟨∑ i : Fin (2 * k + 1), c i • EvenExt.eb (f i),
        Submodule.sum_mem _ fun i _ =>
          JSub_smul_rat (c i) (evenExt_eb_mem_JSub (f i) (by show 2 * k ≤ (Finset.univ.erase i).card; rw [hf_card i]))⟩
      left_inv := fun x => Subtype.ext (EvenExt.ext fun S => by
        change (∑ i : Fin (2 * k + 1), x.1 (f i) • EvenExt.eb (f i)) S = x.1 S
        rw [EvenExt.sum_apply]
        by_cases hcard : S.1.card < 2 * k
        · rw [x.2 S hcard]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : S ≠ f i := fun h => by
            have h1 := congrArg (fun z : EvenSet k => z.1.card) h
            dsimp [f] at h1; rw [hf_card i] at h1; omega
          simp [EvenExt.eb_apply, hne]
        · have hScard : S.1.card = 2 * k := by
            have hle : S.1.card ≤ 2 * k + 1 := by simpa using S.1.card_le_univ
            obtain ⟨r, hr⟩ := S.2; omega
          have hcompl : S.1ᶜ.card = 1 := by
            have hc : S.1.card + S.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
            omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hcompl
          have hS_eq : S = f i₀ := by
            apply Subtype.ext; ext z
            have hz : z ∈ S.1ᶜ ↔ z = i₀ := by rw [hi₀]; simp
            simp only [f, Finset.mem_erase, Finset.mem_univ, and_true]
            rw [Finset.mem_compl] at hz
            tauto
          rw [Finset.sum_eq_single i₀]
          · simp [hS_eq, EvenExt.eb_apply]
          · intro i _ hne
            have hneS : S ≠ f i := fun h => by
              rw [hS_eq] at h
              have h1 := congrArg (fun z : EvenSet k => z.1) h
              have hi_mem : i ∈ (f i₀).1 := by simp [f, hne]
              rw [h1] at hi_mem; simp [f] at hi_mem
            simp [EvenExt.eb_apply, hneS]
          · intro h; exact absurd (Finset.mem_univ _) h)
      right_inv := fun c => funext fun i => by
        change (∑ j : Fin (2 * k + 1), c j • EvenExt.eb (f j)) (f i) = c i
        rw [EvenExt.sum_apply, Finset.sum_eq_single i]
        · simp [EvenExt.eb_apply]
        · intro j _ hji
          have hne : f i ≠ f j := fun h => by
            have h1 := congrArg (fun z : EvenSet k => z.1) h
            have : j ∈ (f i).1 := by simp [f, hji]
            rw [h1] at this; simp [f] at this
          simp [EvenExt.eb_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

lemma one_lt_finrank_JSub {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k) :
    1 < Module.finrank ℚ (JSub k t) := by
  have h1 : Module.finrank ℚ ((JSub k k).restrictScalars ℚ) ≤
      Module.finrank ℚ ((JSub k t).restrictScalars ℚ) :=
    Submodule.finrank_mono (JSub_mono ht)
  change Module.finrank ℚ (JSub k k) ≤ Module.finrank ℚ (JSub k t) at h1
  rw [finrank_JSub_k_eq] at h1
  omega

lemma zero_lt_finrank_DSub {k a : ℕ} (ha : a ≤ k) : 0 < Module.finrank ℚ (DSub k a) := by
  have h1 : Module.finrank ℚ ((DSub k k).restrictScalars ℚ) ≤
      Module.finrank ℚ ((DSub k a).restrictScalars ℚ) :=
    Submodule.finrank_mono (DSub_mono ha)
  change Module.finrank ℚ (DSub k k) ≤ Module.finrank ℚ (DSub k a) at h1
  rw [finrank_DSub_k_eq_one] at h1
  omega

end UpperBound

end PartUpperExtHelpers

section PartUpperB

namespace UpperBound

open CategoryTheory Helper3 Helper8 Helper8.Tri ExtData PairDef OMA.S_mo_264844 Finset BigOperators

/-- Generic representation of a left `AlgB k`-module as a triple `(V0, V1, V2)` of `EvenExt k`-modules
with `φ01 : OddExt k →ₗ V0 →ₗ V1` and `φ02 : V0 →ₗ V2`. -/
structure BMod {k : ℕ} {V0 V1 V2 : Type}
    [AddCommGroup V0] [Module (EvenExt k) V0]
    [AddCommGroup V1] [Module (EvenExt k) V1]
    [AddCommGroup V2] [Module (EvenExt k) V2]
    (φ01 : OddExt k →ₗ[EvenExt k] V0 →ₗ[EvenExt k] V1)
    (φ02 : V0 →ₗ[EvenExt k] V2) where
  v0 : V0
  v1 : V1
  v2 : V2

namespace BMod

variable {k : ℕ} {V0 V1 V2 : Type}
  [AddCommGroup V0] [Module (EvenExt k) V0]
  [AddCommGroup V1] [Module (EvenExt k) V1]
  [AddCommGroup V2] [Module (EvenExt k) V2]
  {φ01 : OddExt k →ₗ[EvenExt k] V0 →ₗ[EvenExt k] V1}
  {φ02 : V0 →ₗ[EvenExt k] V2}

lemma ext {x y : BMod φ01 φ02} (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) (h2 : x.v2 = y.v2) :
    x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

instance : AddCommGroup (BMod φ01 φ02) where
  add x y := ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2⟩
  zero := ⟨0, 0, 0⟩
  neg x := ⟨-x.v0, -x.v1, -x.v2⟩
  sub x y := ⟨x.v0 - y.v0, x.v1 - y.v1, x.v2 - y.v2⟩
  nsmul n x := ⟨n • x.v0, n • x.v1, n • x.v2⟩
  zsmul n x := ⟨n • x.v0, n • x.v1, n • x.v2⟩
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ext
    (by change ((n.succ : ℕ) : ℤ) • a.v0 = ((n : ℕ) : ℤ) • a.v0 + a.v0; rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (by change ((n.succ : ℕ) : ℤ) • a.v1 = ((n : ℕ) : ℤ) • a.v1 + a.v1; rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (by change ((n.succ : ℕ) : ℤ) • a.v2 = ((n : ℕ) : ℤ) • a.v2 + a.v2; rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := ext
    (by change (Int.negSucc n : ℤ) • a.v0 = -(((n.succ : ℕ) : ℤ) • a.v0); rw [negSucc_zsmul, natCast_zsmul])
    (by change (Int.negSucc n : ℤ) • a.v1 = -(((n.succ : ℕ) : ℤ) • a.v1); rw [negSucc_zsmul, natCast_zsmul])
    (by change (Int.negSucc n : ℤ) • a.v2 = -(((n.succ : ℕ) : ℤ) • a.v2); rw [negSucc_zsmul, natCast_zsmul])

@[simp] lemma zero_v0 : (0 : BMod φ01 φ02).v0 = 0 := rfl
@[simp] lemma zero_v1 : (0 : BMod φ01 φ02).v1 = 0 := rfl
@[simp] lemma zero_v2 : (0 : BMod φ01 φ02).v2 = 0 := rfl
@[simp] lemma add_v0 (x y : BMod φ01 φ02) : (x + y).v0 = x.v0 + y.v0 := rfl
@[simp] lemma add_v1 (x y : BMod φ01 φ02) : (x + y).v1 = x.v1 + y.v1 := rfl
@[simp] lemma add_v2 (x y : BMod φ01 φ02) : (x + y).v2 = x.v2 + y.v2 := rfl
@[simp] lemma sub_v0 (x y : BMod φ01 φ02) : (x - y).v0 = x.v0 - y.v0 := rfl
@[simp] lemma sub_v1 (x y : BMod φ01 φ02) : (x - y).v1 = x.v1 - y.v1 := rfl
@[simp] lemma sub_v2 (x y : BMod φ01 φ02) : (x - y).v2 = x.v2 - y.v2 := rfl

instance : Module (AlgB k) (BMod φ01 φ02) where
  smul b x := ⟨b.s.s • x.v0, φ01 b.s.x x.v0 + b.s.r • x.v1, b.x.val • φ02 x.v0 + b.r • x.v2⟩
  one_smul x := ext (one_smul _ _)
    (by change φ01 0 x.v0 + (1 : EvenExt k) • x.v1 = x.v1; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (1 : EvenExt k) • x.v2 = x.v2; simp)
  mul_smul b₁ b₂ x := ext (mul_smul _ _ _)
    (by
      change φ01 (b₂.s.s • b₁.s.x + b₁.s.r • b₂.s.x) x.v0 + (b₁.s.r * b₂.s.r) • x.v1 =
        φ01 b₁.s.x (b₂.s.s • x.v0) + b₁.s.r • (φ01 b₂.s.x x.v0 + b₂.s.r • x.v1)
      rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul, smul_add, mul_smul, add_assoc])
    (by
      change (b₂.s.s * b₁.x.val + b₁.r * b₂.x.val) • φ02 x.v0 + (b₁.r * b₂.r) • x.v2 =
        b₁.x.val • φ02 (b₂.s.s • x.v0) + b₁.r • (b₂.x.val • φ02 x.v0 + b₂.r • x.v2)
      rw [map_smul, add_smul, mul_comm b₂.s.s, mul_smul, mul_smul, smul_add, mul_smul, add_assoc])
  smul_zero b := ext (smul_zero _)
    (by change φ01 b.s.x 0 + b.s.r • (0 : V1) = 0; simp)
    (by change b.x.val • φ02 0 + b.r • (0 : V2) = 0; simp)
  smul_add b x y := ext (smul_add _ _ _)
    (by
      change φ01 b.s.x (x.v0 + y.v0) + b.s.r • (x.v1 + y.v1) =
        (φ01 b.s.x x.v0 + b.s.r • x.v1) + (φ01 b.s.x y.v0 + b.s.r • y.v1)
      rw [map_add, smul_add]; abel)
    (by
      change b.x.val • φ02 (x.v0 + y.v0) + b.r • (x.v2 + y.v2) =
        (b.x.val • φ02 x.v0 + b.r • x.v2) + (b.x.val • φ02 y.v0 + b.r • y.v2)
      rw [map_add, smul_add, smul_add]; abel)
  add_smul b₁ b₂ x := ext (add_smul _ _ _)
    (by
      change φ01 (b₁.s.x + b₂.s.x) x.v0 + (b₁.s.r + b₂.s.r) • x.v1 =
        (φ01 b₁.s.x x.v0 + b₁.s.r • x.v1) + (φ01 b₂.s.x x.v0 + b₂.s.r • x.v1)
      rw [map_add, LinearMap.add_apply, add_smul]; abel)
    (by
      change (b₁.x.val + b₂.x.val) • φ02 x.v0 + (b₁.r + b₂.r) • x.v2 =
        (b₁.x.val • φ02 x.v0 + b₁.r • x.v2) + (b₂.x.val • φ02 x.v0 + b₂.r • x.v2)
      rw [add_smul, add_smul]; abel)
  zero_smul x := ext (zero_smul _ _)
    (by change φ01 0 x.v0 + (0 : EvenExt k) • x.v1 = 0; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (0 : EvenExt k) • x.v2 = 0; simp)

instance [Module ℚ V0] [Module ℚ V1] [Module ℚ V2] : Module ℚ (BMod φ01 φ02) where
  smul q x := ⟨q • x.v0, q • x.v1, q • x.v2⟩
  one_smul _ := ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

@[simp] lemma smul_rat_v0 [Module ℚ V0] [Module ℚ V1] [Module ℚ V2] (q : ℚ) (x : BMod φ01 φ02) :
    (q • x).v0 = q • x.v0 := rfl
@[simp] lemma smul_rat_v1 [Module ℚ V0] [Module ℚ V1] [Module ℚ V2] (q : ℚ) (x : BMod φ01 φ02) :
    (q • x).v1 = q • x.v1 := rfl
@[simp] lemma smul_rat_v2 [Module ℚ V0] [Module ℚ V1] [Module ℚ V2] (q : ℚ) (x : BMod φ01 φ02) :
    (q • x).v2 = q • x.v2 := rfl

instance [Module ℚ V0] [Module ℚ V1] [Module ℚ V2]
    [IsScalarTower ℚ (EvenExt k) V0] [IsScalarTower ℚ (EvenExt k) V1]
    [IsScalarTower ℚ (EvenExt k) V2] : IsScalarTower ℚ (AlgB k) (BMod φ01 φ02) :=
  ⟨fun q b x => ext (smul_assoc q b.s.s x.v0)
    (by
      change φ01 (q • b.s.x) x.v0 + (q • b.s.r) • x.v1 = q • (φ01 b.s.x x.v0 + b.s.r • x.v1)
      rw [← algebraMap_smul (EvenExt k) q b.s.x, map_smul, LinearMap.smul_apply,
        algebraMap_smul, smul_assoc, smul_add])
    (by
      change (q • b.x.val) • φ02 x.v0 + (q • b.r) • x.v2 = q • (b.x.val • φ02 x.v0 + b.r • x.v2)
      rw [smul_assoc, smul_assoc, smul_add])⟩

def toProdEquiv [Module ℚ V0] [Module ℚ V1] [Module ℚ V2] :
    BMod φ01 φ02 ≃ₗ[ℚ] V0 × V1 × V2 where
  toFun x := (x.v0, x.v1, x.v2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module ℚ V0] [Module ℚ V1] [Module ℚ V2]
    [FiniteDimensional ℚ V0] [FiniteDimensional ℚ V1] [FiniteDimensional ℚ V2] :
    FiniteDimensional ℚ (BMod φ01 φ02) :=
  Module.Finite.equiv toProdEquiv.symm

/-- Vertex idempotents and arrows in `AlgB k`. -/
def ev0 (k : ℕ) : AlgB k := ⟨⟨1, 0, 0⟩, 0, 0⟩
def ev1 (k : ℕ) : AlgB k := ⟨⟨0, 0, 1⟩, 0, 0⟩
def ev2 (k : ℕ) : AlgB k := ⟨0, 0, 1⟩
def bDiag0 {k : ℕ} (r : EvenExt k) : AlgB k := ⟨⟨r, 0, 0⟩, 0, 0⟩
def bDiag1 {k : ℕ} (r : EvenExt k) : AlgB k := ⟨⟨0, 0, r⟩, 0, 0⟩
def bDiag2 {k : ℕ} (r : EvenExt k) : AlgB k := ⟨0, 0, r⟩
def bArr01 {k : ℕ} (d : OddExt k) : AlgB k := ⟨⟨0, d, 0⟩, 0, 0⟩
def bArr02 {k : ℕ} (r : EvenExt k) : AlgB k := ⟨0, ⟨r⟩, 0⟩

lemma ev0_smul (x : BMod φ01 φ02) : ev0 k • x = ⟨x.v0, 0, 0⟩ :=
  ext (one_smul _ _) (by change φ01 0 x.v0 + (0 : EvenExt k) • x.v1 = 0; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (0 : EvenExt k) • x.v2 = 0; simp)

lemma ev1_smul (x : BMod φ01 φ02) : ev1 k • x = ⟨0, x.v1, 0⟩ :=
  ext (zero_smul _ _) (by change φ01 0 x.v0 + (1 : EvenExt k) • x.v1 = x.v1; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (0 : EvenExt k) • x.v2 = 0; simp)

lemma ev2_smul (x : BMod φ01 φ02) : ev2 k • x = ⟨0, 0, x.v2⟩ :=
  ext (zero_smul _ _) (by change φ01 0 x.v0 + (0 : EvenExt k) • x.v1 = 0; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (1 : EvenExt k) • x.v2 = x.v2; simp)

lemma bDiag0_smul (r : EvenExt k) (x : BMod φ01 φ02) : bDiag0 r • x = ⟨r • x.v0, 0, 0⟩ :=
  ext rfl (by change φ01 0 x.v0 + (0 : EvenExt k) • x.v1 = 0; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (0 : EvenExt k) • x.v2 = 0; simp)

lemma bDiag1_smul (r : EvenExt k) (x : BMod φ01 φ02) : bDiag1 r • x = ⟨0, r • x.v1, 0⟩ :=
  ext (zero_smul _ _) (by change φ01 0 x.v0 + r • x.v1 = r • x.v1; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (0 : EvenExt k) • x.v2 = 0; simp)

lemma bDiag2_smul (r : EvenExt k) (x : BMod φ01 φ02) : bDiag2 r • x = ⟨0, 0, r • x.v2⟩ :=
  ext (zero_smul _ _) (by change φ01 0 x.v0 + (0 : EvenExt k) • x.v1 = 0; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + r • x.v2 = r • x.v2; simp)

lemma bArr01_smul (d : OddExt k) (x : BMod φ01 φ02) : bArr01 d • x = ⟨0, φ01 d x.v0, 0⟩ :=
  ext (zero_smul _ _) (by change φ01 d x.v0 + (0 : EvenExt k) • x.v1 = φ01 d x.v0; simp)
    (by change (0 : EvenExt k) • φ02 x.v0 + (0 : EvenExt k) • x.v2 = 0; simp)

lemma bArr02_smul (r : EvenExt k) (x : BMod φ01 φ02) : bArr02 r • x = ⟨0, 0, r • φ02 x.v0⟩ :=
  ext (zero_smul _ _) (by change φ01 0 x.v0 + (0 : EvenExt k) • x.v1 = 0; simp)
    (by change r • φ02 x.v0 + (0 : EvenExt k) • x.v2 = r • φ02 x.v0; simp)

section HomDecomp

variable {W0 W1 W2 : Type}
  [AddCommGroup W0] [Module (EvenExt k) W0]
  [AddCommGroup W1] [Module (EvenExt k) W1]
  [AddCommGroup W2] [Module (EvenExt k) W2]
  {ψ01 : OddExt k →ₗ[EvenExt k] W0 →ₗ[EvenExt k] W1}
  {ψ02 : W0 →ₗ[EvenExt k] W2}

def comp0 (f : BMod φ01 φ02 →ₗ[AlgB k] BMod ψ01 ψ02) : V0 →ₗ[EvenExt k] W0 where
  toFun v := (f ⟨v, 0, 0⟩).v0
  map_add' u v := by
    have : (⟨u + v, 0, 0⟩ : BMod φ01 φ02) = ⟨u, 0, 0⟩ + ⟨v, 0, 0⟩ := ext rfl (add_zero 0).symm (add_zero 0).symm
    rw [this, map_add, add_v0]
  map_smul' r v := by
    have h1 : (⟨r • v, 0, 0⟩ : BMod φ01 φ02) = bDiag0 r • ⟨v, 0, 0⟩ := (bDiag0_smul r ⟨v, 0, 0⟩).symm
    rw [h1, map_smul, bDiag0_smul]; rfl

def comp1 (f : BMod φ01 φ02 →ₗ[AlgB k] BMod ψ01 ψ02) : V1 →ₗ[EvenExt k] W1 where
  toFun v := (f ⟨0, v, 0⟩).v1
  map_add' u v := by
    have : (⟨0, u + v, 0⟩ : BMod φ01 φ02) = ⟨0, u, 0⟩ + ⟨0, v, 0⟩ := ext (add_zero 0).symm rfl (add_zero 0).symm
    rw [this, map_add, add_v1]
  map_smul' r v := by
    have h1 : (⟨0, r • v, 0⟩ : BMod φ01 φ02) = bDiag1 r • ⟨0, v, 0⟩ := (bDiag1_smul r ⟨0, v, 0⟩).symm
    rw [h1, map_smul, bDiag1_smul]; rfl

def comp2 (f : BMod φ01 φ02 →ₗ[AlgB k] BMod ψ01 ψ02) : V2 →ₗ[EvenExt k] W2 where
  toFun v := (f ⟨0, 0, v⟩).v2
  map_add' u v := by
    have : (⟨0, 0, u + v⟩ : BMod φ01 φ02) = ⟨0, 0, u⟩ + ⟨0, 0, v⟩ := ext (add_zero 0).symm (add_zero 0).symm rfl
    rw [this, map_add, add_v2]
  map_smul' r v := by
    have h1 : (⟨0, 0, r • v⟩ : BMod φ01 φ02) = bDiag2 r • ⟨0, 0, v⟩ := (bDiag2_smul r ⟨0, 0, v⟩).symm
    rw [h1, map_smul, bDiag2_smul]; rfl

lemma apply_eq_comps (f : BMod φ01 φ02 →ₗ[AlgB k] BMod ψ01 ψ02) (x : BMod φ01 φ02) :
    f x = ⟨comp0 f x.v0, comp1 f x.v1, comp2 f x.v2⟩ := by
  have h0 : (f x).v0 = comp0 f x.v0 := by
    have h := congrArg BMod.v0 (f.map_smul (ev0 k) x)
    rw [ev0_smul, ev0_smul] at h; exact h.symm
  have h1 : (f x).v1 = comp1 f x.v1 := by
    have h := congrArg BMod.v1 (f.map_smul (ev1 k) x)
    rw [ev1_smul, ev1_smul] at h; exact h.symm
  have h2 : (f x).v2 = comp2 f x.v2 := by
    have h := congrArg BMod.v2 (f.map_smul (ev2 k) x)
    rw [ev2_smul, ev2_smul] at h; exact h.symm
  exact ext h0 h1 h2

lemma comp_comm01 (f : BMod φ01 φ02 →ₗ[AlgB k] BMod ψ01 ψ02) (d : OddExt k) (x0 : V0) :
    comp1 f (φ01 d x0) = ψ01 d (comp0 f x0) := by
  have h := congrArg BMod.v1 (f.map_smul (bArr01 d) ⟨x0, 0, 0⟩)
  rw [bArr01_smul, bArr01_smul] at h
  exact h

lemma comp_comm02 (f : BMod φ01 φ02 →ₗ[AlgB k] BMod ψ01 ψ02) (x0 : V0) :
    comp2 f (φ02 x0) = ψ02 (comp0 f x0) := by
  have h := congrArg BMod.v2 (f.map_smul (bArr02 (1 : EvenExt k)) ⟨x0, 0, 0⟩)
  rw [bArr02_smul, bArr02_smul, one_smul, one_smul] at h
  exact h

def mkHom (f0 : V0 →ₗ[EvenExt k] W0) (f1 : V1 →ₗ[EvenExt k] W1) (f2 : V2 →ₗ[EvenExt k] W2)
    (h01 : ∀ d x0, f1 (φ01 d x0) = ψ01 d (f0 x0))
    (h02 : ∀ x0, f2 (φ02 x0) = ψ02 (f0 x0)) :
    BMod φ01 φ02 →ₗ[AlgB k] BMod ψ01 ψ02 where
  toFun x := ⟨f0 x.v0, f1 x.v1, f2 x.v2⟩
  map_add' x y := ext (map_add f0 _ _) (map_add f1 _ _) (map_add f2 _ _)
  map_smul' b x := ext (map_smul f0 _ _)
    (by
      change f1 (φ01 b.s.x x.v0 + b.s.r • x.v1) = ψ01 b.s.x (f0 x.v0) + b.s.r • f1 x.v1
      rw [map_add, map_smul, h01])
    (by
      change f2 (b.x.val • φ02 x.v0 + b.r • x.v2) = b.x.val • ψ02 (f0 x.v0) + b.r • f2 x.v2
      rw [map_add, map_smul, map_smul, h02])

def mkSub (U0 : Submodule (EvenExt k) V0) (U1 : Submodule (EvenExt k) V1)
    (U2 : Submodule (EvenExt k) V2)
    (h01 : ∀ d x0, x0 ∈ U0 → φ01 d x0 ∈ U1)
    (h02 : ∀ x0, x0 ∈ U0 → φ02 x0 ∈ U2) : Submodule (AlgB k) (BMod φ01 φ02) where
  carrier := { x | x.v0 ∈ U0 ∧ x.v1 ∈ U1 ∧ x.v2 ∈ U2 }
  zero_mem' := ⟨U0.zero_mem, U1.zero_mem, U2.zero_mem⟩
  add_mem' hx hy := ⟨U0.add_mem hx.1 hy.1, U1.add_mem hx.2.1 hy.2.1, U2.add_mem hx.2.2 hy.2.2⟩
  smul_mem' b x hx := ⟨U0.smul_mem b.s.s hx.1,
    U1.add_mem (h01 b.s.x x.v0 hx.1) (U1.smul_mem b.s.r hx.2.1),
    U2.add_mem (U2.smul_mem b.x.val (h02 x.v0 hx.1)) (U2.smul_mem b.r hx.2.2)⟩

lemma comp0_pow (f : Module.End (AlgB k) (BMod φ01 φ02)) (n : ℕ) (x : V0) :
    comp0 (f ^ n) x = ((comp0 f) ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (f ((f ^ n) ⟨x, 0, 0⟩)).v0 = comp0 f (((comp0 f) ^ n) x)
    rw [← ih, apply_eq_comps]
    rfl

lemma comp1_pow (f : Module.End (AlgB k) (BMod φ01 φ02)) (n : ℕ) (x : V1) :
    comp1 (f ^ n) x = ((comp1 f) ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (f ((f ^ n) ⟨0, x, 0⟩)).v1 = comp1 f (((comp1 f) ^ n) x)
    rw [← ih, apply_eq_comps]
    rfl

lemma comp2_pow (f : Module.End (AlgB k) (BMod φ01 φ02)) (n : ℕ) (x : V2) :
    comp2 (f ^ n) x = ((comp2 f) ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (f ((f ^ n) ⟨0, 0, x⟩)).v2 = comp2 f (((comp2 f) ^ n) x)
    rw [← ih, apply_eq_comps]
    rfl

lemma pow_eq_zero_of_comps (f : Module.End (AlgB k) (BMod φ01 φ02)) (n : ℕ)
    (h0 : (comp0 f) ^ n = 0) (h1 : (comp1 f) ^ n = 0) (h2 : (comp2 f) ^ n = 0) :
    f ^ n = 0 := by
  ext x
  rw [apply_eq_comps (f ^ n) x, comp0_pow, comp1_pow, comp2_pow, h0, h1, h2]
  rfl

end HomDecomp

end BMod

/-- Helper: `EvenExt k`-bilinear multiplication map `OddExt k →ₗ JSub k a →ₗ DSub k b` when `b ≤ a`. -/
def mulJD {k a b : ℕ} (hba : b ≤ a) :
    OddExt k →ₗ[EvenExt k] JSub k a →ₗ[EvenExt k] DSub k b where
  toFun d :=
    { toFun := fun x => ⟨x.1 • d, DSub_mono hba (by simpa using JSub_mul_DSub_mem x.2 (DSub_zero_top d))⟩
      map_add' := fun x y => Subtype.ext (add_smul x.1 y.1 d)
      map_smul' := fun r x => Subtype.ext (mul_smul r x.1 d) }
  map_add' d₁ d₂ := LinearMap.ext fun x => Subtype.ext (smul_add x.1 d₁ d₂)
  map_smul' r d := LinearMap.ext fun x => Subtype.ext (by
    change x.1 • (r • d) = r • (x.1 • d)
    rw [← mul_smul, ← mul_smul, mul_comm])

/-- Index type for the `6k + 6` indecomposable `AlgB k`-modules. -/
inductive BIdx (k : ℕ) : Type
  | P0Init
  | P0 (t : Fin k)
  | P1 (t : Fin k)
  | P2 (t : Fin k)
  | I0 (b : Fin k)
  | I1Init
  | I1 (b : Fin k)
  | I2Init
  | I2 (b : Fin k)
  | S0
  | S1
  | S2
  deriving DecidableEq

def bIdxEquiv (k : ℕ) :
    BIdx k ≃ Unit ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Unit ⊕ Fin k ⊕ Unit ⊕ Fin k ⊕ Fin 3 where
  toFun
    | .P0Init => Sum.inl ()
    | .P0 t => Sum.inr (Sum.inl t)
    | .P1 t => Sum.inr (Sum.inr (Sum.inl t))
    | .P2 t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .I0 b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))
    | .I1Init => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    | .I1 b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))))
    | .I2Init => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
    | .I2 b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))))))))
    | .S0 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))))))
    | .S1 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 1))))))))
    | .S2 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 2))))))))
  invFun
    | Sum.inl () => .P0Init
    | Sum.inr (Sum.inl t) => .P0 t
    | Sum.inr (Sum.inr (Sum.inl t)) => .P1 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .P2 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))) => .I0 b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => .I1Init
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))))) => .I1 b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) => .I2Init
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))))))) => .I2 b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩)))))))) => .S0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩)))))))) => .S1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨2, _⟩)))))))) => .S2
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | t | t | t | b | ⟨⟩ | b | ⟨⟩ | b | i
    all_goals try rfl
    fin_cases i <;> rfl

instance (k : ℕ) : Fintype (BIdx k) := Fintype.ofEquiv _ (bIdxEquiv k).symm

/-- Level of each indecomposable module in `{0, ..., k + 2}`. -/
def bLvl (k : ℕ) : BIdx k → ℕ
  | .P0Init => 0
  | .P0 t => t.1 + 1
  | .P1 t => t.1
  | .P2 t => t.1
  | .I0 b => b.1 + 2
  | .I1Init => 1
  | .I1 b => b.1 + 2
  | .I2Init => 1
  | .I2 b => b.1 + 2
  | .S0 => k + 2
  | .S1 => k + 2
  | .S2 => k + 2

lemma bLvl_le (k : ℕ) (i : BIdx k) : bLvl k i ≤ k + 2 := by
  cases i with
  | P0 t => dsimp [bLvl]; omega
  | P1 t => dsimp [bLvl]; omega
  | P2 t => dsimp [bLvl]; omega
  | I0 b => dsimp [bLvl]; omega
  | I1 b => dsimp [bLvl]; omega
  | I2 b => dsimp [bLvl]; omega
  | _ => dsimp [bLvl]; omega

/-- The 12 concrete `BMod` types. -/
abbrev ModP0Init (k : ℕ) := BMod (mulJD (k := k) (a := 0) (b := 0) le_rfl) LinearMap.id
abbrev ModP0 (k : ℕ) (t : Fin k) :=
  BMod (mulJD (k := k) (a := t.1 + 1) (b := t.1) (Nat.le_succ _))
    (Submodule.inclusion (JSub_mono (k := k) (Nat.le_succ t.1)))
abbrev ModP1 (k : ℕ) (t : Fin k) := BMod (k := k) (V0 := PUnit) (V1 := JSub k t.1) (V2 := PUnit) 0 0
abbrev ModP2 (k : ℕ) (t : Fin k) := BMod (k := k) (V0 := PUnit) (V1 := PUnit) (V2 := JSub k t.1) 0 0
abbrev ModI0 (k : ℕ) (b : Fin k) := BMod (k := k) (V0 := DSub k b.1) (V1 := PUnit) (V2 := PUnit) 0 0
abbrev ModI1Init (k : ℕ) := BMod (k := k) (V2 := PUnit) (mulJD (k := k) (a := 0) (b := 0) le_rfl) 0
abbrev ModI1 (k : ℕ) (b : Fin k) :=
  BMod (k := k) (V2 := PUnit) (mulJD (k := k) (a := b.1 + 1) (b := b.1) (Nat.le_succ _)) 0
abbrev ModI2Init (k : ℕ) := BMod (k := k) (V1 := PUnit) (V2 := DSub k 0) 0 LinearMap.id
abbrev ModI2 (k : ℕ) (b : Fin k) :=
  BMod (k := k) (V1 := PUnit) 0 (Submodule.inclusion (DSub_mono (k := k) (Nat.le_succ b.1)))
abbrev ModS0 (k : ℕ) := BMod (k := k) (V0 := DSub k k) (V1 := PUnit) (V2 := PUnit) 0 0
abbrev ModS1 (k : ℕ) := BMod (k := k) (V0 := PUnit) (V1 := DSub k k) (V2 := PUnit) 0 0
abbrev ModS2 (k : ℕ) := BMod (k := k) (V0 := PUnit) (V1 := PUnit) (V2 := DSub k k) 0 0

abbrev BComp (k : ℕ) : BIdx k → Type
  | .P0Init => ModP0Init k
  | .P0 t => ModP0 k t
  | .P1 t => ModP1 k t
  | .P2 t => ModP2 k t
  | .I0 b => ModI0 k b
  | .I1Init => ModI1Init k
  | .I1 b => ModI1 k b
  | .I2Init => ModI2Init k
  | .I2 b => ModI2 k b
  | .S0 => ModS0 k
  | .S1 => ModS1 k
  | .S2 => ModS2 k

instance (k : ℕ) : ∀ i : BIdx k, AddCommGroup (BComp k i)
  | .P0Init => inferInstance
  | .P0 _ => inferInstance
  | .P1 _ => inferInstance
  | .P2 _ => inferInstance
  | .I0 _ => inferInstance
  | .I1Init => inferInstance
  | .I1 _ => inferInstance
  | .I2Init => inferInstance
  | .I2 _ => inferInstance
  | .S0 => inferInstance
  | .S1 => inferInstance
  | .S2 => inferInstance

instance (k : ℕ) : ∀ i : BIdx k, Module (AlgB k) (BComp k i)
  | .P0Init => inferInstance
  | .P0 _ => inferInstance
  | .P1 _ => inferInstance
  | .P2 _ => inferInstance
  | .I0 _ => inferInstance
  | .I1Init => inferInstance
  | .I1 _ => inferInstance
  | .I2Init => inferInstance
  | .I2 _ => inferInstance
  | .S0 => inferInstance
  | .S1 => inferInstance
  | .S2 => inferInstance

instance (k : ℕ) : ∀ i : BIdx k, Module ℚ (BComp k i)
  | .P0Init => inferInstance
  | .P0 _ => inferInstance
  | .P1 _ => inferInstance
  | .P2 _ => inferInstance
  | .I0 _ => inferInstance
  | .I1Init => inferInstance
  | .I1 _ => inferInstance
  | .I2Init => inferInstance
  | .I2 _ => inferInstance
  | .S0 => inferInstance
  | .S1 => inferInstance
  | .S2 => inferInstance

instance (k : ℕ) : ∀ i : BIdx k, IsScalarTower ℚ (AlgB k) (BComp k i)
  | .P0Init => inferInstance
  | .P0 _ => inferInstance
  | .P1 _ => inferInstance
  | .P2 _ => inferInstance
  | .I0 _ => inferInstance
  | .I1Init => inferInstance
  | .I1 _ => inferInstance
  | .I2Init => inferInstance
  | .I2 _ => inferInstance
  | .S0 => inferInstance
  | .S1 => inferInstance
  | .S2 => inferInstance

instance (k : ℕ) : ∀ i : BIdx k, FiniteDimensional ℚ (BComp k i)
  | .P0Init => inferInstance
  | .P0 _ => inferInstance
  | .P1 _ => inferInstance
  | .P2 _ => inferInstance
  | .I0 _ => inferInstance
  | .I1Init => inferInstance
  | .I1 _ => inferInstance
  | .I2Init => inferInstance
  | .I2 _ => inferInstance
  | .S0 => inferInstance
  | .S1 => inferInstance
  | .S2 => inferInstance

/-- Pullback of `JSub k b` into `JSub k a` (`a ≤ b`) as an `EvenExt k`-submodule. -/
def JSubIn {k a b : ℕ} (_hab : a ≤ b) : Submodule (EvenExt k) (JSub k a) :=
  (JSub k b).comap (JSub k a).subtype

/-- Pullback of `DSub k b` into `DSub k a` (`a ≤ b`) as an `EvenExt k`-submodule. -/
def DSubIn {k a b : ℕ} (_hab : a ≤ b) : Submodule (EvenExt k) (DSub k a) :=
  (DSub k b).comap (DSub k a).subtype

/-- The distinguished submodule `X' i` of `BComp k i`. -/
def BSub (k : ℕ) : (i : BIdx k) → Submodule (AlgB k) (BComp k i)
  | .P0Init => BMod.mkSub (JSubIn (Nat.zero_le 1)) ⊤ ⊤
      (fun _ _ _ => trivial) (fun _ _ => trivial)
  | .P0 t => BMod.mkSub (JSubIn (Nat.le_succ (t.1 + 1))) (DSubIn (Nat.le_succ t.1))
      (JSubIn (Nat.le_succ t.1))
      (fun d x hx => by
        change x.1 • d ∈ DSub k (t.1 + 1)
        exact DSub_mono (Nat.le_succ _) (by simpa using JSub_mul_DSub_mem hx (DSub_zero_top d)))
      (fun x hx => JSub_mono (Nat.le_succ _) hx)
  | .P1 t => BMod.mkSub ⊤ (JSubIn (Nat.le_succ t.1)) ⊤
      (fun _ _ _ => Submodule.zero_mem _) (fun _ _ => trivial)
  | .P2 t => BMod.mkSub ⊤ ⊤ (JSubIn (Nat.le_succ t.1))
      (fun _ _ _ => trivial) (fun _ _ => Submodule.zero_mem _)
  | .I0 b => BMod.mkSub (DSubIn (Nat.le_succ b.1)) ⊤ ⊤
      (fun _ _ _ => trivial) (fun _ _ => trivial)
  | .I1Init => BMod.mkSub (JSubIn (Nat.zero_le 1)) ⊤ ⊤
      (fun _ _ _ => trivial) (fun _ _ => trivial)
  | .I1 b => BMod.mkSub (JSubIn (Nat.le_succ (b.1 + 1))) (DSubIn (Nat.le_succ b.1)) ⊤
      (fun d x hx => by
        change x.1 • d ∈ DSub k (b.1 + 1)
        exact DSub_mono (Nat.le_succ _) (by simpa using JSub_mul_DSub_mem hx (DSub_zero_top d)))
      (fun _ _ => trivial)
  | .I2Init => BMod.mkSub (DSubIn (Nat.zero_le 1)) ⊤ ⊤
      (fun _ _ _ => trivial) (fun _ _ => trivial)
  | .I2 b => BMod.mkSub (DSubIn (Nat.le_succ (b.1 + 1))) ⊤ (DSubIn (Nat.le_succ b.1))
      (fun _ _ _ => trivial)
      (fun x hx => DSub_mono (Nat.le_succ _) hx)
  | .S0 => ⊥
  | .S1 => ⊥
  | .S2 => ⊥

end UpperBound

end PartUpperB

section PartUpperProofs

namespace UpperBound

open CategoryTheory Helper3 Helper8 Helper8.Tri ExtData PairDef OMA.S_mo_264844 Finset BigOperators

lemma mem_JSub_of_smul_odd_mem_DSub {k a : ℕ} {y : EvenExt k}
    (hy : ∀ d : OddExt k, y • d ∈ DSub k a) : y ∈ JSub k a := by
  by_cases hak : k < a
  · have hy0 : y = 0 := OddExt.faithful_even fun d =>
      DSub_k_plus_one_eq_zero (DSub_mono (by omega) (hy d))
    rw [hy0]; exact Submodule.zero_mem _
  · intro A hA
    have hcompl : 0 < A.1ᶜ.card := by
      have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl A.1
      omega
    obtain ⟨x₀, hx₀c⟩ := Finset.card_pos.1 hcompl
    have hx₀ : x₀ ∉ A.1 := Finset.mem_compl.1 hx₀c
    let S : Finset (Fin (2 * k + 1)) := insert x₀ A.1
    have hScard : S.card = A.1.card + 1 := Finset.card_insert_of_notMem hx₀
    have hSodd : Odd S.card := by obtain ⟨r, hr⟩ := A.2; exact ⟨r, by omega⟩
    have hSlt : S.card < 2 * a + 1 := by omega
    have hx0odd : Odd ({x₀} : Finset (Fin (2 * k + 1))).card := ⟨0, by simp⟩
    have h0 : (y • OddExt.eb ⟨{x₀}, hx0odd⟩) ⟨S, hSodd⟩ = 0 := hy _ ⟨S, hSodd⟩ hSlt
    have h1 := congrArg (fun z => z S) (OddExt.toExt_smul y (OddExt.eb ⟨{x₀}, hx0odd⟩))
    rw [OddExt.toExt_eb, ExtAlg.mul_eb_apply] at h1
    have hsub : ({x₀} : Finset (Fin (2 * k + 1))) ⊆ S := by simp [S]
    have hsdiff : S \ {x₀} = A.1 := by ext z; simp [S, hx₀]; by_cases hz : z = x₀ <;> simp [hz, hx₀]
    rw [if_pos hsub, hsdiff] at h1
    have hlhs : OddExt.toExt (y • OddExt.eb ⟨{x₀}, hx0odd⟩) S = 0 := by
      simpa [OddExt.toExt, hSodd] using h0
    rw [hlhs] at h1
    have hdisj : Disjoint A.1 {x₀} := Finset.disjoint_singleton_right.2 hx₀
    have hsn : extSign A.1 {x₀} ≠ 0 := extSign_ne_zero hdisj
    have hyA : EvenExt.toExt y A.1 = 0 := (mul_eq_zero.1 h1.symm).resolve_left hsn
    simpa [EvenExt.toExt, A.2] using hyA

lemma exists_JSub_not_succ {k a : ℕ} (ha : a < k) :
    ∃ x : JSub k a, x.1 ∉ JSub k (a + 1) := by
  have hle : 2 * a ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp; omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hle
  let Ae : EvenSet k := ⟨A, ⟨a, by omega⟩⟩
  have hAe : Ae.1.card = 2 * a := hA
  refine ⟨⟨EvenExt.eb Ae, evenExt_eb_mem_JSub Ae (by omega)⟩, fun hmem => ?_⟩
  have h0 : EvenExt.eb Ae Ae = 0 := hmem Ae (by omega)
  simp [EvenExt.eb_apply] at h0

lemma exists_DSub_not_succ {k a : ℕ} (ha : a < k) :
    ∃ x : DSub k a, x.1 ∉ DSub k (a + 1) := by
  have hle : 2 * a + 1 ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp; omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hle
  let Ao : OddSet k := ⟨A, ⟨a, by omega⟩⟩
  have hAo : Ao.1.card = 2 * a + 1 := hA
  refine ⟨⟨OddExt.eb Ao, oddExt_eb_mem_DSub Ao (by omega)⟩, fun hmem => ?_⟩
  have h0 : OddExt.eb Ao Ao = 0 := hmem Ao (by omega)
  simp [OddExt.eb_apply] at h0

lemma exists_DSub_k_ne_zero (k : ℕ) : ∃ x : DSub k k, x ≠ 0 := by
  let U : OddSet k := ⟨Finset.univ, ⟨k, by simp⟩⟩
  refine ⟨⟨OddExt.eb U, oddExt_eb_mem_DSub U (by simp [U])⟩, fun h => ?_⟩
  have h0 : OddExt.eb U U = 0 := congrArg (fun z : DSub k k => z.1 U) h
  simp [OddExt.eb_apply] at h0

lemma BSub_ne_top {k : ℕ} (hk : 1 ≤ k) (i : BIdx k) : BSub k i ≠ ⊤ := by
  intro htop
  cases i with
  | P0Init =>
    obtain ⟨x, hx⟩ := exists_JSub_not_succ (k := k) (a := 0) (by omega)
    have hmem : (⟨x, 0, 0⟩ : ModP0Init k) ∈ BSub k .P0Init := htop ▸ Submodule.mem_top
    exact hx hmem.1
  | P0 t =>
    obtain ⟨x, hx⟩ := exists_JSub_not_succ (k := k) (a := t.1) t.2
    have hmem : (⟨0, 0, x⟩ : ModP0 k t) ∈ BSub k (.P0 t) := htop ▸ Submodule.mem_top
    exact hx hmem.2.2
  | P1 t =>
    obtain ⟨x, hx⟩ := exists_JSub_not_succ (k := k) (a := t.1) t.2
    have hmem : (⟨PUnit.unit, x, PUnit.unit⟩ : ModP1 k t) ∈ BSub k (.P1 t) := htop ▸ Submodule.mem_top
    exact hx hmem.2.1
  | P2 t =>
    obtain ⟨x, hx⟩ := exists_JSub_not_succ (k := k) (a := t.1) t.2
    have hmem : (⟨PUnit.unit, PUnit.unit, x⟩ : ModP2 k t) ∈ BSub k (.P2 t) := htop ▸ Submodule.mem_top
    exact hx hmem.2.2
  | I0 b =>
    obtain ⟨x, hx⟩ := exists_DSub_not_succ (k := k) (a := b.1) b.2
    have hmem : (⟨x, PUnit.unit, PUnit.unit⟩ : ModI0 k b) ∈ BSub k (.I0 b) := htop ▸ Submodule.mem_top
    exact hx hmem.1
  | I1Init =>
    obtain ⟨x, hx⟩ := exists_JSub_not_succ (k := k) (a := 0) (by omega)
    have hmem : (⟨x, 0, PUnit.unit⟩ : ModI1Init k) ∈ BSub k .I1Init := htop ▸ Submodule.mem_top
    exact hx hmem.1
  | I1 b =>
    obtain ⟨x, hx⟩ := exists_DSub_not_succ (k := k) (a := b.1) b.2
    have hmem : (⟨0, x, PUnit.unit⟩ : ModI1 k b) ∈ BSub k (.I1 b) := htop ▸ Submodule.mem_top
    exact hx hmem.2.1
  | I2Init =>
    obtain ⟨x, hx⟩ := exists_DSub_not_succ (k := k) (a := 0) (by omega)
    have hmem : (⟨x, PUnit.unit, 0⟩ : ModI2Init k) ∈ BSub k .I2Init := htop ▸ Submodule.mem_top
    exact hx hmem.1
  | I2 b =>
    obtain ⟨x, hx⟩ := exists_DSub_not_succ (k := k) (a := b.1) b.2
    have hmem : (⟨0, PUnit.unit, x⟩ : ModI2 k b) ∈ BSub k (.I2 b) := htop ▸ Submodule.mem_top
    exact hx hmem.2.2
  | S0 =>
    obtain ⟨x, hx⟩ := exists_DSub_k_ne_zero k
    have hmem : (⟨x, PUnit.unit, PUnit.unit⟩ : ModS0 k) ∈ BSub k .S0 := htop ▸ Submodule.mem_top
    exact hx (congrArg BMod.v0 hmem)
  | S1 =>
    obtain ⟨x, hx⟩ := exists_DSub_k_ne_zero k
    have hmem : (⟨PUnit.unit, x, PUnit.unit⟩ : ModS1 k) ∈ BSub k .S1 := htop ▸ Submodule.mem_top
    exact hx (congrArg BMod.v1 hmem)
  | S2 =>
    obtain ⟨x, hx⟩ := exists_DSub_k_ne_zero k
    have hmem : (⟨PUnit.unit, PUnit.unit, x⟩ : ModS2 k) ∈ BSub k .S2 := htop ▸ Submodule.mem_top
    exact hx (congrArg BMod.v2 hmem)

/-- Dimension triple `(finrank V0, finrank V1, finrank V2)` of each indecomposable `BComp k i`. -/
noncomputable def bDimTriple (k : ℕ) : BIdx k → ℕ × ℕ × ℕ
  | .P0Init => (Module.finrank ℚ (JSub k 0), Module.finrank ℚ (DSub k 0), Module.finrank ℚ (JSub k 0))
  | .P0 t => (Module.finrank ℚ (JSub k (t.1 + 1)), Module.finrank ℚ (DSub k t.1), Module.finrank ℚ (JSub k t.1))
  | .P1 t => (0, Module.finrank ℚ (JSub k t.1), 0)
  | .P2 t => (0, 0, Module.finrank ℚ (JSub k t.1))
  | .I0 b => (Module.finrank ℚ (DSub k b.1), 0, 0)
  | .I1Init => (Module.finrank ℚ (JSub k 0), Module.finrank ℚ (DSub k 0), 0)
  | .I1 b => (Module.finrank ℚ (JSub k (b.1 + 1)), Module.finrank ℚ (DSub k b.1), 0)
  | .I2Init => (Module.finrank ℚ (DSub k 0), 0, Module.finrank ℚ (DSub k 0))
  | .I2 b => (Module.finrank ℚ (DSub k (b.1 + 1)), 0, Module.finrank ℚ (DSub k b.1))
  | .S0 => (Module.finrank ℚ (DSub k k), 0, 0)
  | .S1 => (0, Module.finrank ℚ (DSub k k), 0)
  | .S2 => (0, 0, Module.finrank ℚ (DSub k k))

lemma finrank_JSub_inj {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    (h : Module.finrank ℚ (JSub k a) = Module.finrank ℚ (JSub k b)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (finrank_JSub_strictAnti hlt hb) h.symm
  · exact ne_of_lt (finrank_JSub_strictAnti hgt ha) h

lemma finrank_DSub_inj {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    (h : Module.finrank ℚ (DSub k a) = Module.finrank ℚ (DSub k b)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (finrank_DSub_strictAnti hlt hb) h.symm
  · exact ne_of_lt (finrank_DSub_strictAnti hgt ha) h

def bVertSpace {k : ℕ} (e : AlgB k) (M : Type) [AddCommGroup M] [Module (AlgB k) M]
    [Module ℚ M] [IsScalarTower ℚ (AlgB k) M] : Submodule ℚ M where
  carrier := { m | e • m = m }
  zero_mem' := smul_zero e
  add_mem' hx hy := by change e • (_ + _) = _; rw [smul_add, hx, hy]
  smul_mem' q x hx := by
    change e • (q • x) = q • x
    rw [← algebraMap_smul (AlgB k) q x, ← mul_smul, ← Algebra.commutes q e, mul_smul,
      algebraMap_smul, hx, algebraMap_smul]

lemma bMod_vert0_finrank {k : ℕ} {V0 V1 V2 : Type}
    [AddCommGroup V0] [Module (EvenExt k) V0] [Module ℚ V0] [IsScalarTower ℚ (EvenExt k) V0]
    [AddCommGroup V1] [Module (EvenExt k) V1] [Module ℚ V1] [IsScalarTower ℚ (EvenExt k) V1]
    [AddCommGroup V2] [Module (EvenExt k) V2] [Module ℚ V2] [IsScalarTower ℚ (EvenExt k) V2]
    {φ01 : OddExt k →ₗ[EvenExt k] V0 →ₗ[EvenExt k] V1} {φ02 : V0 →ₗ[EvenExt k] V2} :
    Module.finrank ℚ (bVertSpace (BMod.ev0 k) (BMod φ01 φ02)) = Module.finrank ℚ V0 := by
  let e : bVertSpace (BMod.ev0 k) (BMod φ01 φ02) ≃ₗ[ℚ] V0 :=
    { toFun := fun x => x.1.v0
      invFun := fun v => ⟨⟨v, 0, 0⟩, BMod.ev0_smul ⟨v, 0, 0⟩⟩
      left_inv := fun x => Subtype.ext (by
        have hx := x.2; change BMod.ev0 k • x.1 = x.1 at hx; rw [BMod.ev0_smul] at hx; exact hx)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearEquiv.finrank_eq e

lemma bMod_vert1_finrank {k : ℕ} {V0 V1 V2 : Type}
    [AddCommGroup V0] [Module (EvenExt k) V0] [Module ℚ V0] [IsScalarTower ℚ (EvenExt k) V0]
    [AddCommGroup V1] [Module (EvenExt k) V1] [Module ℚ V1] [IsScalarTower ℚ (EvenExt k) V1]
    [AddCommGroup V2] [Module (EvenExt k) V2] [Module ℚ V2] [IsScalarTower ℚ (EvenExt k) V2]
    {φ01 : OddExt k →ₗ[EvenExt k] V0 →ₗ[EvenExt k] V1} {φ02 : V0 →ₗ[EvenExt k] V2} :
    Module.finrank ℚ (bVertSpace (BMod.ev1 k) (BMod φ01 φ02)) = Module.finrank ℚ V1 := by
  let e : bVertSpace (BMod.ev1 k) (BMod φ01 φ02) ≃ₗ[ℚ] V1 :=
    { toFun := fun x => x.1.v1
      invFun := fun v => ⟨⟨0, v, 0⟩, BMod.ev1_smul ⟨0, v, 0⟩⟩
      left_inv := fun x => Subtype.ext (by
        have hx := x.2; change BMod.ev1 k • x.1 = x.1 at hx; rw [BMod.ev1_smul] at hx; exact hx)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearEquiv.finrank_eq e

lemma bMod_vert2_finrank {k : ℕ} {V0 V1 V2 : Type}
    [AddCommGroup V0] [Module (EvenExt k) V0] [Module ℚ V0] [IsScalarTower ℚ (EvenExt k) V0]
    [AddCommGroup V1] [Module (EvenExt k) V1] [Module ℚ V1] [IsScalarTower ℚ (EvenExt k) V1]
    [AddCommGroup V2] [Module (EvenExt k) V2] [Module ℚ V2] [IsScalarTower ℚ (EvenExt k) V2]
    {φ01 : OddExt k →ₗ[EvenExt k] V0 →ₗ[EvenExt k] V1} {φ02 : V0 →ₗ[EvenExt k] V2} :
    Module.finrank ℚ (bVertSpace (BMod.ev2 k) (BMod φ01 φ02)) = Module.finrank ℚ V2 := by
  let e : bVertSpace (BMod.ev2 k) (BMod φ01 φ02) ≃ₗ[ℚ] V2 :=
    { toFun := fun x => x.1.v2
      invFun := fun v => ⟨⟨0, 0, v⟩, BMod.ev2_smul ⟨0, 0, v⟩⟩
      left_inv := fun x => Subtype.ext (by
        have hx := x.2; change BMod.ev2 k • x.1 = x.1 at hx; rw [BMod.ev2_smul] at hx; exact hx)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearEquiv.finrank_eq e

lemma bDimTriple_eq_verts (k : ℕ) (i : BIdx k) :
    bDimTriple k i =
      (Module.finrank ℚ (bVertSpace (BMod.ev0 k) (BComp k i)),
       Module.finrank ℚ (bVertSpace (BMod.ev1 k) (BComp k i)),
       Module.finrank ℚ (bVertSpace (BMod.ev2 k) (BComp k i))) := by
  have hp0 : Module.finrank ℚ PUnit = 0 := Module.finrank_zero_iff.2 inferInstance
  cases i <;>
    exact Prod.ext (by rw [bMod_vert0_finrank]; simp [bDimTriple, hp0])
      (Prod.ext (by rw [bMod_vert1_finrank]; simp [bDimTriple, hp0])
        (by rw [bMod_vert2_finrank]; simp [bDimTriple, hp0]))

def bTag (d : ℕ × ℕ × ℕ) : Fin 6 :=
  if 0 < d.1 then
    if 0 < d.2.1 then (if 0 < d.2.2 then 0 else 1)
    else (if 0 < d.2.2 then 2 else 3)
  else if 0 < d.2.1 then 4 else 5

lemma bTag_bDimTriple {k : ℕ} (hk : 1 ≤ k) (i : BIdx k) :
    bTag (bDimTriple k i) = match i with
      | .P0Init | .P0 _ => 0
      | .I1Init | .I1 _ => 1
      | .I2Init | .I2 _ => 2
      | .I0 _ | .S0 => 3
      | .P1 _ | .S1 => 4
      | .P2 _ | .S2 => 5 := by
  have hJ : ∀ a, a ≤ k → 0 < Module.finrank ℚ (JSub k a) := fun a ha => by
    have := one_lt_finrank_JSub hk ha; omega
  have hD : ∀ a, a ≤ k → 0 < Module.finrank ℚ (DSub k a) := fun a ha => zero_lt_finrank_DSub ha
  cases i with
  | P0Init => simp [bTag, bDimTriple, hJ 0 (by omega), hD 0 (by omega)]
  | P0 t => simp [bTag, bDimTriple, hJ (t.1 + 1) (by omega), hD t.1 (by omega), hJ t.1 (by omega)]
  | P1 t => simp [bTag, bDimTriple, hJ t.1 (by omega)]
  | P2 t => simp [bTag, bDimTriple, hJ t.1 (by omega)]
  | I0 b => simp [bTag, bDimTriple, hD b.1 (by omega)]
  | I1Init => simp [bTag, bDimTriple, hJ 0 (by omega), hD 0 (by omega)]
  | I1 b => simp [bTag, bDimTriple, hJ (b.1 + 1) (by omega), hD b.1 (by omega)]
  | I2Init => simp [bTag, bDimTriple, hD 0 (by omega)]
  | I2 b => simp [bTag, bDimTriple, hD (b.1 + 1) (by omega), hD b.1 (by omega)]
  | S0 => simp [bTag, bDimTriple, hD k le_rfl]
  | S1 => simp [bTag, bDimTriple, hD k le_rfl]
  | S2 => simp [bTag, bDimTriple, hD k le_rfl]

lemma BComp_noniso {k : ℕ} (hk : 1 ≤ k) (i j : BIdx k) (hij : i ≠ j) :
    ¬ Nonempty (BComp k i ≃ₗ[AlgB k] BComp k j) := by
  rintro ⟨e⟩
  have hvert : ∀ u : AlgB k,
      Module.finrank ℚ (bVertSpace u (BComp k i)) =
      Module.finrank ℚ (bVertSpace u (BComp k j)) := fun u => by
    let eu : bVertSpace u (BComp k i) ≃ₗ[ℚ] bVertSpace u (BComp k j) :=
      { toFun := fun x => ⟨e x.1, by change u • e x.1 = e x.1; rw [← map_smul, x.2]⟩
        invFun := fun y => ⟨e.symm y.1, by change u • e.symm y.1 = e.symm y.1; rw [← map_smul, y.2]⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun _ _ => Subtype.ext (map_add e _ _)
        map_smul' := fun q x => Subtype.ext (LinearMap.map_smul_of_tower e.toLinearMap q x.1) }
    exact LinearEquiv.finrank_eq eu
  have hdim : bDimTriple k i = bDimTriple k j := by
    rw [bDimTriple_eq_verts, bDimTriple_eq_verts, hvert, hvert, hvert]
  have htag : bTag (bDimTriple k i) = bTag (bDimTriple k j) := congrArg bTag hdim
  rw [bTag_bDimTriple hk i, bTag_bDimTriple hk j] at htag
  have hJgt : ∀ a, a ≤ k → 1 < Module.finrank ℚ (JSub k a) := fun a ha => one_lt_finrank_JSub hk ha
  have hDk : Module.finrank ℚ (DSub k k) = 1 := finrank_DSub_k_eq_one k
  apply hij
  cases i with
  | P0Init =>
    cases j with
    | P0Init => rfl
    | P0 u =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_JSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | _ => simp at htag
  | P0 t =>
    cases j with
    | P0Init =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_JSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | P0 u =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      congr 1; apply Fin.ext
      have := finrank_JSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | _ => simp at htag
  | I1Init =>
    cases j with
    | I1Init => rfl
    | I1 b =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_JSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | _ => simp at htag
  | I1 b =>
    cases j with
    | I1Init =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_JSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | I1 c =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      congr 1; apply Fin.ext
      have := finrank_JSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | _ => simp at htag
  | I2Init =>
    cases j with
    | I2Init => rfl
    | I2 b =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_DSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | _ => simp at htag
  | I2 b =>
    cases j with
    | I2Init =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_DSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | I2 c =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      congr 1; apply Fin.ext
      have := finrank_DSub_inj (k := k) (by omega) (by omega) hdim.1; omega
    | _ => simp at htag
  | I0 b =>
    cases j with
    | I0 c =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      congr 1; apply Fin.ext
      exact finrank_DSub_inj (k := k) (by omega) (by omega) hdim.1
    | S0 =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_DSub_inj (k := k) (by omega) le_rfl hdim.1; omega
    | _ => simp at htag
  | S0 =>
    cases j with
    | I0 c =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := finrank_DSub_inj (k := k) le_rfl (by omega) hdim.1; omega
    | S0 => rfl
    | _ => simp at htag
  | P1 t =>
    cases j with
    | P1 u =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      congr 1; apply Fin.ext
      exact finrank_JSub_inj (k := k) (by omega) (by omega) hdim.2.1
    | S1 =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := hJgt t.1 (by omega); omega
    | _ => simp at htag
  | S1 =>
    cases j with
    | P1 u =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := hJgt u.1 (by omega); omega
    | S1 => rfl
    | _ => simp at htag
  | P2 t =>
    cases j with
    | P2 u =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      congr 1; apply Fin.ext
      exact finrank_JSub_inj (k := k) (by omega) (by omega) hdim.2.2
    | S2 =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := hJgt t.1 (by omega); omega
    | _ => simp at htag
  | S2 =>
    cases j with
    | P2 u =>
      simp only [bDimTriple, Prod.mk.injEq] at hdim
      have := hJgt u.1 (by omega); omega
    | S2 => rfl
    | _ => simp at htag

/-- Residue-field action on `JSub k k` and `DSub k k` gives `JSub k k ≃ₗ[EvenExt k] (Fin (2*k+1) → DSub k k)`. -/
def JSub_k_equiv_fin_DSub_k (k : ℕ) : JSub k k ≃ₗ[EvenExt k] (Fin (2 * k + 1) → DSub k k) := by
  let f : Fin (2 * k + 1) → EvenSet k := fun i =>
    ⟨Finset.univ.erase i, ⟨k, by
      have hc : (Finset.univ.erase i : Finset (Fin (2 * k + 1))).card = 2 * k := by
        simp [Finset.card_erase_of_mem]
      omega⟩⟩
  let U : OddSet k := ⟨Finset.univ, ⟨k, by simp⟩⟩
  let e₀ : EvenSet k := EvenExt.emptySet
  have hactJ : ∀ (r : EvenExt k) (x : JSub k k), r • x = r e₀ • x := fun r x => by
    apply Subtype.ext
    have hr' : r - r e₀ • (1 : EvenExt k) ∈ JSub k 1 := by
      intro S hS
      have hSc : S.1.card = 0 := by obtain ⟨a, ha⟩ := S.2; omega
      have hSe : S = e₀ := Subtype.ext (Finset.card_eq_zero.1 hSc)
      subst hSe
      simp [EvenExt.sub_apply, EvenExt.smul_apply, EvenExt.one_apply, e₀]
    have hkill : (r - r e₀ • (1 : EvenExt k)) * x.1 = 0 :=
      JSub_k_plus_one_eq_zero (by simpa [add_comm] using JSub_mul_JSub_mem hr' x.2)
    have hsub : r * x.1 - r e₀ • x.1 = 0 := by
      calc r * x.1 - r e₀ • x.1 = (r - r e₀ • (1 : EvenExt k)) * x.1 := by
            rw [sub_mul, smul_mul_assoc, one_mul]
        _ = 0 := hkill
    exact sub_eq_zero.1 hsub
  have hactD : ∀ (r : EvenExt k) (y : DSub k k), r • y = r e₀ • y := fun r y => by
    apply Subtype.ext
    have hr' : r - r e₀ • (1 : EvenExt k) ∈ JSub k 1 := by
      intro S hS
      have hSc : S.1.card = 0 := by obtain ⟨a, ha⟩ := S.2; omega
      have hSe : S = e₀ := Subtype.ext (Finset.card_eq_zero.1 hSc)
      subst hSe
      simp [EvenExt.sub_apply, EvenExt.smul_apply, EvenExt.one_apply, e₀]
    have hkill : (r - r e₀ • (1 : EvenExt k)) • y.1 = 0 :=
      DSub_k_plus_one_eq_zero (by simpa [add_comm] using JSub_mul_DSub_mem hr' y.2)
    have hsub : r • y.1 - r e₀ • y.1 = 0 := by
      calc r • y.1 - r e₀ • y.1 = (r - r e₀ • (1 : EvenExt k)) • y.1 := by
            rw [sub_smul, smul_assoc, one_smul]
        _ = 0 := hkill
    exact sub_eq_zero.1 hsub
  refine
    { toFun := fun x i => ⟨x.1 (f i) • OddExt.eb U, DSub_smul_rat _ (oddExt_eb_mem_DSub U (by simp [U]))⟩
      invFun := fun g => ⟨∑ i : Fin (2 * k + 1), (g i).1 U • EvenExt.eb (f i),
        Submodule.sum_mem _ fun i _ =>
          JSub_smul_rat _ (evenExt_eb_mem_JSub (f i) (by simp [f, Finset.card_erase_of_mem]))⟩
      map_add' := fun x y => funext fun i => Subtype.ext (by simp [add_smul])
      map_smul' := fun r x => funext fun i => by
        rw [hactJ r x]
        change (⟨(r e₀ • x).1 (f i) • OddExt.eb U, _⟩ : DSub k k) =
          r • ⟨x.1 (f i) • OddExt.eb U, _⟩
        rw [hactD r]
        apply Subtype.ext
        change (r e₀ * x.1 (f i)) • OddExt.eb U = r e₀ • (x.1 (f i) • OddExt.eb U)
        rw [mul_smul]
      left_inv := fun x => Subtype.ext (EvenExt.ext fun S => by
        change (∑ i : Fin (2 * k + 1), (x.1 (f i) • OddExt.eb U) U • EvenExt.eb (f i)) S = x.1 S
        rw [EvenExt.sum_apply]
        by_cases hcard : S.1.card < 2 * k
        · rw [x.2 S hcard]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : S ≠ f i := fun h => by
            have := congrArg (fun z : EvenSet k => z.1.card) h
            simp [f, Finset.card_erase_of_mem] at this; omega
          simp [EvenExt.eb_apply, hne]
        · have hScard : S.1.card = 2 * k := by
            have hle : S.1.card ≤ 2 * k + 1 := by simpa using S.1.card_le_univ
            obtain ⟨r, hr⟩ := S.2; omega
          have hcompl : S.1ᶜ.card = 1 := by
            have hc : S.1.card + S.1ᶜ.card = 2 * k + 1 := by simpa using Finset.card_add_card_compl S.1
            omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hcompl
          have hS_eq : S = f i₀ := by
            apply Subtype.ext; ext z
            have hz : z ∈ S.1ᶜ ↔ z = i₀ := by rw [hi₀]; simp
            simp only [f, Finset.mem_erase, Finset.mem_univ, and_true]
            rw [Finset.mem_compl] at hz
            tauto
          rw [Finset.sum_eq_single i₀]
          · simp [hS_eq, EvenExt.eb_apply, OddExt.eb_apply]
          · intro i _ hne
            have hneS : S ≠ f i := fun h => by
              rw [hS_eq] at h
              have h1 := congrArg (fun z : EvenSet k => z.1) h
              have hi_mem : i ∈ (f i₀).1 := by simp [f, hne]
              rw [h1] at hi_mem; simp [f] at hi_mem
            simp [EvenExt.eb_apply, hneS]
          · intro h; exact absurd (Finset.mem_univ _) h)
      right_inv := fun g => funext fun i => Subtype.ext (OddExt.ext fun S => by
        by_cases hSU : S = U
        · subst hSU
          simp only [OddExt.smul_rat_apply, OddExt.eb_apply, if_true, mul_one, EvenExt.sum_apply]
          rw [Finset.sum_eq_single i]
          · simp [EvenExt.eb_apply]
          · intro j _ hji
            have hne : f i ≠ f j := fun h => by
              have h1 := congrArg (fun z : EvenSet k => z.1) h
              have : j ∈ (f i).1 := by simp [f, hji]
              rw [h1] at this; simp [f] at this
            simp [EvenExt.eb_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hlt : S.1.card < 2 * k + 1 := by
            have hne : S.1 ≠ Finset.univ := fun h => hSU (Subtype.ext h)
            have hlt' : S.1.card < (Finset.univ : Finset (Fin (2 * k + 1))).card :=
              Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
            simpa using hlt'
          simp [OddExt.eb_apply, hSU, (g i).2 S hlt]) }

/-- Helper lemmas for `InAdd`. -/
lemma inAdd_of_equiv_comp {k : ℕ} {X : Type} [AddCommGroup X] [Module (AlgB k) X]
    (j : BIdx k) (e : X ≃ₗ[AlgB k] BComp k j) :
    InAdd (ModuleCat.of (AlgB k) ((i : BIdx k) → BComp k i)) (ModuleCat.of (AlgB k) X) := by
  let M := (i : BIdx k) → BComp k i
  let ι : X →ₗ[AlgB k] (Fin 1 → M) :=
    LinearMap.pi fun _ => LinearMap.single (AlgB k) (BComp k) j ∘ₗ e.toLinearMap
  let π : (Fin 1 → M) →ₗ[AlgB k] X :=
    e.symm.toLinearMap ∘ₗ LinearMap.proj j ∘ₗ (LinearMap.proj 0 : (Fin 1 → M) →ₗ[AlgB k] M)
  refine ⟨1, ι, π, LinearMap.ext fun x => ?_⟩
  change e.symm (Pi.single j (e x) j) = x
  rw [Pi.single_eq_same, e.symm_apply_apply]

lemma inAdd_of_equiv_fin_comp {k m : ℕ} {X : Type} [AddCommGroup X] [Module (AlgB k) X]
    (j : BIdx k) (e : X ≃ₗ[AlgB k] (Fin m → BComp k j)) :
    InAdd (ModuleCat.of (AlgB k) ((i : BIdx k) → BComp k i)) (ModuleCat.of (AlgB k) X) := by
  let M := (i : BIdx k) → BComp k i
  let ι : X →ₗ[AlgB k] (Fin m → M) :=
    LinearMap.pi fun r => LinearMap.single (AlgB k) (BComp k) j ∘ₗ
      (LinearMap.proj r : (Fin m → BComp k j) →ₗ[AlgB k] BComp k j) ∘ₗ e.toLinearMap
  let π : (Fin m → M) →ₗ[AlgB k] X :=
    e.symm.toLinearMap ∘ₗ LinearMap.pi fun r =>
      LinearMap.proj j ∘ₗ (LinearMap.proj r : (Fin m → M) →ₗ[AlgB k] M)
  refine ⟨m, ι, π, LinearMap.ext fun x => ?_⟩
  change e.symm (fun r => Pi.single j (e x r) j) = x
  have h : (fun r => Pi.single (M := BComp k) j (e x r) j) = e x :=
    funext fun r => Pi.single_eq_same j (e x r)
  rw [h, e.symm_apply_apply]

lemma inAdd_of_subsingleton {k : ℕ} {X : Type} [AddCommGroup X] [Module (AlgB k) X]
    [Subsingleton X] :
    InAdd (ModuleCat.of (AlgB k) ((i : BIdx k) → BComp k i)) (ModuleCat.of (AlgB k) X) :=
  ⟨0, 0, 0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩

private lemma inAdd_of_equiv_pair {k m : ℕ} {X : Type} [AddCommGroup X] [Module (AlgB k) X]
    (i₁ i₂ : BIdx k) (e : X ≃ₗ[AlgB k] (BComp k i₁ × (Fin m → BComp k i₂))) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) X) := by
  let M := (j : BIdx k) → BComp k j
  let ι : X →ₗ[AlgB k] (Fin (m + 1) → M) :=
    { toFun := fun x r =>
        if h : r.1 = 0 then Pi.single (M := BComp k) i₁ (e x).1
        else Pi.single (M := BComp k) i₂ ((e x).2 ⟨r.1 - 1, by omega⟩)
      map_add' := fun x y => funext fun r => by
        simp only [Pi.add_apply]
        split_ifs with h
        · change Pi.single (M := BComp k) i₁ (e (x + y)).1 = _
          rw [map_add, Prod.fst_add, Pi.single_add]
        · change Pi.single (M := BComp k) i₂ ((e (x + y)).2 ⟨r.1 - 1, by omega⟩) = _
          rw [map_add, Prod.snd_add, Pi.add_apply, Pi.single_add]
      map_smul' := fun b x => funext fun r => by
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs with h
        · change Pi.single (M := BComp k) i₁ (e (b • x)).1 = b • _
          rw [map_smul, Prod.smul_fst, Pi.single_smul]
        · change Pi.single (M := BComp k) i₂ ((e (b • x)).2 ⟨r.1 - 1, by omega⟩) = b • _
          rw [map_smul, Prod.smul_snd, Pi.smul_apply, Pi.single_smul] }
  let π : (Fin (m + 1) → M) →ₗ[AlgB k] X :=
    { toFun := fun u => e.symm (u ⟨0, by omega⟩ i₁, fun r : Fin m => u ⟨r.1 + 1, by omega⟩ i₂)
      map_add' := fun u v => by
        rw [← map_add]; rfl
      map_smul' := fun b u => by
        rw [← map_smul]; rfl }
  refine ⟨m + 1, ι, π, LinearMap.ext fun x => ?_⟩
  change e.symm (ι x ⟨0, by omega⟩ i₁, fun r : Fin m => ι x ⟨r.1 + 1, by omega⟩ i₂) = x
  have h1 : ι x ⟨0, by omega⟩ i₁ = (e x).1 := by
    dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_pos rfl, Pi.single_eq_same]
  have h2 : (fun r : Fin m => ι x ⟨r.1 + 1, by omega⟩ i₂) = (e x).2 := funext fun r => by
    have hne : r.1 + 1 ≠ 0 := by omega
    dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_neg hne, Pi.single_eq_same]
    exact congrArg (e x).2 (Fin.ext (Nat.add_sub_cancel r.1 1))
  rw [h1, h2]
  exact e.symm_apply_apply x

private lemma BSub_inAdd_P0Init {k : ℕ} (hk : 1 ≤ k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k .P0Init)) := by
  let e : BSub k .P0Init ≃ₗ[AlgB k] ModP0 k ⟨0, hk⟩ :=
    { toFun := fun x => ⟨⟨x.1.v0.1, x.2.1⟩, x.1.v1, x.1.v2⟩
      invFun := fun y => ⟨⟨⟨y.v0.1, JSub_mono (Nat.zero_le 1) y.v0.2⟩, y.v1, y.v2⟩,
        ⟨y.v0.2, trivial, trivial⟩⟩
      left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) rfl rfl)
      right_inv := fun _ => BMod.ext (Subtype.ext rfl) rfl rfl
      map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl
      map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl }
  exact inAdd_of_equiv_comp (.P0 ⟨0, hk⟩) e

private lemma BSub_inAdd_P0 {k : ℕ} (t : Fin k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k (.P0 t))) := by
  by_cases hlt : t.1 + 1 < k
  · let e : BSub k (.P0 t) ≃ₗ[AlgB k] ModP0 k ⟨t.1 + 1, hlt⟩ :=
      { toFun := fun x => ⟨⟨x.1.v0.1, x.2.1⟩, ⟨x.1.v1.1, x.2.2.1⟩, ⟨x.1.v2.1, x.2.2.2⟩⟩
        invFun := fun y =>
          ⟨⟨⟨y.v0.1, JSub_mono (Nat.le_succ _) y.v0.2⟩,
            ⟨y.v1.1, DSub_mono (Nat.le_succ _) y.v1.2⟩,
            ⟨y.v2.1, JSub_mono (Nat.le_succ _) y.v2.2⟩⟩,
           ⟨y.v0.2, y.v1.2, y.v2.2⟩⟩
        left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl))
        right_inv := fun _ => BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl)
        map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl)
        map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) (Subtype.ext rfl) }
    exact inAdd_of_equiv_comp (.P0 ⟨t.1 + 1, hlt⟩) e
  · have htk : t.1 + 1 = k := by omega
    have hJ_eq : ∀ {z : EvenExt k}, z ∈ JSub k (t.1 + 1) → z ∈ JSub k k := fun hz => JSub_mono (by omega) hz
    have hJ_eq' : ∀ {z : EvenExt k}, z ∈ JSub k k → z ∈ JSub k (t.1 + 1) := fun hz => JSub_mono (by omega) hz
    have hJ_succ : ∀ {z : EvenExt k}, z ∈ JSub k (t.1 + 2) → z ∈ JSub k (k + 1) := fun hz => JSub_mono (by omega) hz
    have hD_eq : ∀ {z : OddExt k}, z ∈ DSub k (t.1 + 1) → z ∈ DSub k k := fun hz => DSub_mono (by omega) hz
    have hD_eq' : ∀ {z : OddExt k}, z ∈ DSub k k → z ∈ DSub k (t.1 + 1) := fun hz => DSub_mono (by omega) hz
    let eJ := JSub_k_equiv_fin_DSub_k k
    let e : BSub k (.P0 t) ≃ₗ[AlgB k] (ModS1 k × (Fin (2 * k + 1) → ModS2 k)) :=
      { toFun := fun x =>
          (⟨PUnit.unit, ⟨x.1.v1.1, hD_eq x.2.2.1⟩, PUnit.unit⟩,
           fun r => ⟨PUnit.unit, PUnit.unit, eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ r⟩)
        invFun := fun p =>
          let y1 := p.1.v1
          let y2 := eJ.symm (fun r => (p.2 r).v2)
          ⟨⟨0, ⟨y1.1, DSub_mono (by omega) y1.2⟩, ⟨y2.1, JSub_mono (by omega) y2.2⟩⟩,
           ⟨Submodule.zero_mem _, hD_eq' y1.2, hJ_eq' y2.2⟩⟩
        left_inv := fun x => Subtype.ext (BMod.ext
          (Subtype.ext (JSub_k_plus_one_eq_zero (hJ_succ x.2.1)).symm)
          (Subtype.ext rfl)
          (Subtype.ext (by
            change (eJ.symm (eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩)).1 = x.1.v2.1
            rw [eJ.symm_apply_apply])))
        right_inv := fun p => Prod.ext (BMod.ext rfl (Subtype.ext rfl) rfl) (funext fun r => BMod.ext rfl rfl (by
          change eJ (eJ.symm (fun s => (p.2 s).v2)) r = (p.2 r).v2
          rw [eJ.apply_symm_apply]))
        map_add' := fun x y => Prod.ext (BMod.ext rfl (Subtype.ext rfl) rfl) (funext fun r => BMod.ext rfl rfl (by
          have harg : (⟨(x + y).1.v2.1, hJ_eq (x + y).2.2.2⟩ : JSub k k) =
              ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ + ⟨y.1.v2.1, hJ_eq y.2.2.2⟩ := Subtype.ext rfl
          change eJ ⟨(x + y).1.v2.1, hJ_eq (x + y).2.2.2⟩ r =
            eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ r + eJ ⟨y.1.v2.1, hJ_eq y.2.2.2⟩ r
          rw [harg, map_add]; rfl))
        map_smul' := fun b x => Prod.ext
          (BMod.ext rfl (Subtype.ext (by
            have hx0 : x.1.v0.1 = 0 := JSub_k_plus_one_eq_zero (hJ_succ x.2.1)
            change x.1.v0.1 • b.s.x + b.s.r • x.1.v1.1 = 0 + b.s.r • x.1.v1.1
            rw [hx0, zero_smul])) rfl)
          (funext fun r => BMod.ext rfl rfl (by
            have hx0 : x.1.v0.1 = 0 := JSub_k_plus_one_eq_zero (hJ_succ x.2.1)
            have hval : (⟨(b • x).1.v2.1, hJ_eq (b • x).2.2.2⟩ : JSub k k) =
                b.r • ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ := by
              apply Subtype.ext
              change b.x.val * x.1.v0.1 + b.r * x.1.v2.1 = b.r * x.1.v2.1
              rw [hx0, mul_zero, zero_add]
            change eJ ⟨(b • x).1.v2.1, hJ_eq (b • x).2.2.2⟩ r =
              b.x.val • 0 + b.r • eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ r
            rw [hval, map_smul, smul_zero, zero_add]; rfl)) }
    exact inAdd_of_equiv_pair .S1 .S2 e

private lemma BSub_inAdd_P1 {k : ℕ} (t : Fin k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k (.P1 t))) := by
  by_cases hlt : t.1 + 1 < k
  · let e : BSub k (.P1 t) ≃ₗ[AlgB k] ModP1 k ⟨t.1 + 1, hlt⟩ :=
      { toFun := fun x => ⟨PUnit.unit, ⟨x.1.v1.1, x.2.2.1⟩, PUnit.unit⟩
        invFun := fun y => ⟨⟨PUnit.unit, ⟨y.v1.1, JSub_mono (Nat.le_succ _) y.v1.2⟩, PUnit.unit⟩,
          ⟨trivial, y.v1.2, trivial⟩⟩
        left_inv := fun _ => Subtype.ext (BMod.ext rfl (Subtype.ext rfl) rfl)
        right_inv := fun _ => BMod.ext rfl (Subtype.ext rfl) rfl
        map_add' := fun _ _ => BMod.ext rfl (Subtype.ext rfl) rfl
        map_smul' := fun _ _ => BMod.ext rfl (Subtype.ext rfl) rfl }
    exact inAdd_of_equiv_comp (.P1 ⟨t.1 + 1, hlt⟩) e
  · have htk : t.1 + 1 = k := by omega
    have hJ_eq : ∀ {z : EvenExt k}, z ∈ JSub k (t.1 + 1) → z ∈ JSub k k := fun hz => JSub_mono (by omega) hz
    have hJ_eq' : ∀ {z : EvenExt k}, z ∈ JSub k k → z ∈ JSub k (t.1 + 1) := fun hz => JSub_mono (by omega) hz
    let eJ := JSub_k_equiv_fin_DSub_k k
    let e : BSub k (.P1 t) ≃ₗ[AlgB k] (Fin (2 * k + 1) → ModS1 k) :=
      { toFun := fun x r => ⟨PUnit.unit, eJ ⟨x.1.v1.1, hJ_eq x.2.2.1⟩ r, PUnit.unit⟩
        invFun := fun g =>
          let y := eJ.symm (fun r => (g r).v1)
          ⟨⟨PUnit.unit, ⟨y.1, JSub_mono (by omega) y.2⟩, PUnit.unit⟩, ⟨trivial, hJ_eq' y.2, trivial⟩⟩
        left_inv := fun x => Subtype.ext (BMod.ext rfl (Subtype.ext (by
          change (eJ.symm (eJ ⟨x.1.v1.1, hJ_eq x.2.2.1⟩)).1 = x.1.v1.1
          rw [eJ.symm_apply_apply])) rfl)
        right_inv := fun g => funext fun r => BMod.ext rfl (by
          change eJ (eJ.symm (fun s => (g s).v1)) r = (g r).v1
          rw [eJ.apply_symm_apply]) rfl
        map_add' := fun x y => funext fun r => BMod.ext rfl (by
          have harg : (⟨(x + y).1.v1.1, hJ_eq (x + y).2.2.1⟩ : JSub k k) =
              ⟨x.1.v1.1, hJ_eq x.2.2.1⟩ + ⟨y.1.v1.1, hJ_eq y.2.2.1⟩ := Subtype.ext rfl
          change eJ ⟨(x + y).1.v1.1, hJ_eq (x + y).2.2.1⟩ r =
            eJ ⟨x.1.v1.1, hJ_eq x.2.2.1⟩ r + eJ ⟨y.1.v1.1, hJ_eq y.2.2.1⟩ r
          rw [harg, map_add]; rfl) rfl
        map_smul' := fun b x => funext fun r => BMod.ext rfl (by
          have h1 : (⟨(b • x).1.v1.1, hJ_eq (b • x).2.2.1⟩ : JSub k k) =
              b.s.r • ⟨x.1.v1.1, hJ_eq x.2.2.1⟩ := by
            apply Subtype.ext; change (0 : EvenExt k) + b.s.r * x.1.v1.1 = b.s.r * x.1.v1.1
            rw [zero_add]
          change eJ ⟨(b • x).1.v1.1, hJ_eq (b • x).2.2.1⟩ r =
            0 + b.s.r • eJ ⟨x.1.v1.1, hJ_eq x.2.2.1⟩ r
          rw [h1, map_smul, zero_add]; rfl) rfl }
    exact inAdd_of_equiv_fin_comp .S1 e

private lemma BSub_inAdd_P2 {k : ℕ} (t : Fin k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k (.P2 t))) := by
  by_cases hlt : t.1 + 1 < k
  · let e : BSub k (.P2 t) ≃ₗ[AlgB k] ModP2 k ⟨t.1 + 1, hlt⟩ :=
      { toFun := fun x => ⟨PUnit.unit, PUnit.unit, ⟨x.1.v2.1, x.2.2.2⟩⟩
        invFun := fun y => ⟨⟨PUnit.unit, PUnit.unit, ⟨y.v2.1, JSub_mono (Nat.le_succ _) y.v2.2⟩⟩,
          ⟨trivial, trivial, y.v2.2⟩⟩
        left_inv := fun _ => Subtype.ext (BMod.ext rfl rfl (Subtype.ext rfl))
        right_inv := fun _ => BMod.ext rfl rfl (Subtype.ext rfl)
        map_add' := fun _ _ => BMod.ext rfl rfl (Subtype.ext rfl)
        map_smul' := fun _ _ => BMod.ext rfl rfl (Subtype.ext rfl) }
    exact inAdd_of_equiv_comp (.P2 ⟨t.1 + 1, hlt⟩) e
  · have htk : t.1 + 1 = k := by omega
    have hJ_eq : ∀ {z : EvenExt k}, z ∈ JSub k (t.1 + 1) → z ∈ JSub k k := fun hz => JSub_mono (by omega) hz
    have hJ_eq' : ∀ {z : EvenExt k}, z ∈ JSub k k → z ∈ JSub k (t.1 + 1) := fun hz => JSub_mono (by omega) hz
    let eJ := JSub_k_equiv_fin_DSub_k k
    let e : BSub k (.P2 t) ≃ₗ[AlgB k] (Fin (2 * k + 1) → ModS2 k) :=
      { toFun := fun x r => ⟨PUnit.unit, PUnit.unit, eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ r⟩
        invFun := fun g =>
          let y := eJ.symm (fun r => (g r).v2)
          ⟨⟨PUnit.unit, PUnit.unit, ⟨y.1, JSub_mono (by omega) y.2⟩⟩, ⟨trivial, trivial, hJ_eq' y.2⟩⟩
        left_inv := fun x => Subtype.ext (BMod.ext rfl rfl (Subtype.ext (by
          change (eJ.symm (eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩)).1 = x.1.v2.1
          rw [eJ.symm_apply_apply])))
        right_inv := fun g => funext fun r => BMod.ext rfl rfl (by
          change eJ (eJ.symm (fun s => (g s).v2)) r = (g r).v2
          rw [eJ.apply_symm_apply])
        map_add' := fun x y => funext fun r => BMod.ext rfl rfl (by
          have harg : (⟨(x + y).1.v2.1, hJ_eq (x + y).2.2.2⟩ : JSub k k) =
              ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ + ⟨y.1.v2.1, hJ_eq y.2.2.2⟩ := Subtype.ext rfl
          change eJ ⟨(x + y).1.v2.1, hJ_eq (x + y).2.2.2⟩ r =
            eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ r + eJ ⟨y.1.v2.1, hJ_eq y.2.2.2⟩ r
          rw [harg, map_add]; rfl)
        map_smul' := fun b x => funext fun r => BMod.ext rfl rfl (by
          have h1 : (⟨(b • x).1.v2.1, hJ_eq (b • x).2.2.2⟩ : JSub k k) =
              b.r • ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ := by
            apply Subtype.ext; change b.x.val * 0 + b.r * x.1.v2.1 = b.r * x.1.v2.1
            rw [mul_zero, zero_add]
          change eJ ⟨(b • x).1.v2.1, hJ_eq (b • x).2.2.2⟩ r =
            b.x.val • 0 + b.r • eJ ⟨x.1.v2.1, hJ_eq x.2.2.2⟩ r
          rw [h1, map_smul, smul_zero, zero_add]; rfl) }
    exact inAdd_of_equiv_fin_comp .S2 e

private lemma BSub_inAdd_I0 {k : ℕ} (b : Fin k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k (.I0 b))) := by
  by_cases hlt : b.1 + 1 < k
  · let e : BSub k (.I0 b) ≃ₗ[AlgB k] ModI0 k ⟨b.1 + 1, hlt⟩ :=
      { toFun := fun x => ⟨⟨x.1.v0.1, x.2.1⟩, PUnit.unit, PUnit.unit⟩
        invFun := fun y => ⟨⟨⟨y.v0.1, DSub_mono (Nat.le_succ _) y.v0.2⟩, PUnit.unit, PUnit.unit⟩,
          ⟨y.v0.2, trivial, trivial⟩⟩
        left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) rfl rfl)
        right_inv := fun _ => BMod.ext (Subtype.ext rfl) rfl rfl
        map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl
        map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl }
    exact inAdd_of_equiv_comp (.I0 ⟨b.1 + 1, hlt⟩) e
  · have hbk : b.1 + 1 = k := by omega
    have hD_eq : ∀ {z : OddExt k}, z ∈ DSub k (b.1 + 1) → z ∈ DSub k k := fun hz => DSub_mono (by omega) hz
    have hD_eq' : ∀ {z : OddExt k}, z ∈ DSub k k → z ∈ DSub k (b.1 + 1) := fun hz => DSub_mono (by omega) hz
    let e : BSub k (.I0 b) ≃ₗ[AlgB k] ModS0 k :=
      { toFun := fun x => ⟨⟨x.1.v0.1, hD_eq x.2.1⟩, PUnit.unit, PUnit.unit⟩
        invFun := fun y => ⟨⟨⟨y.v0.1, DSub_mono (by omega) y.v0.2⟩, PUnit.unit, PUnit.unit⟩,
          ⟨hD_eq' y.v0.2, trivial, trivial⟩⟩
        left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) rfl rfl)
        right_inv := fun _ => BMod.ext (Subtype.ext rfl) rfl rfl
        map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl
        map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl }
    exact inAdd_of_equiv_comp .S0 e

private lemma BSub_inAdd_I1Init {k : ℕ} (hk : 1 ≤ k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k .I1Init)) := by
  let e : BSub k .I1Init ≃ₗ[AlgB k] ModI1 k ⟨0, hk⟩ :=
    { toFun := fun x => ⟨⟨x.1.v0.1, x.2.1⟩, x.1.v1, PUnit.unit⟩
      invFun := fun y => ⟨⟨⟨y.v0.1, JSub_mono (Nat.zero_le 1) y.v0.2⟩, y.v1, PUnit.unit⟩,
        ⟨y.v0.2, trivial, trivial⟩⟩
      left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) rfl rfl)
      right_inv := fun _ => BMod.ext (Subtype.ext rfl) rfl rfl
      map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl
      map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl }
  exact inAdd_of_equiv_comp (.I1 ⟨0, hk⟩) e

private lemma BSub_inAdd_I1 {k : ℕ} (b : Fin k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k (.I1 b))) := by
  by_cases hlt : b.1 + 1 < k
  · let e : BSub k (.I1 b) ≃ₗ[AlgB k] ModI1 k ⟨b.1 + 1, hlt⟩ :=
      { toFun := fun x => ⟨⟨x.1.v0.1, x.2.1⟩, ⟨x.1.v1.1, x.2.2.1⟩, PUnit.unit⟩
        invFun := fun y => ⟨⟨⟨y.v0.1, JSub_mono (Nat.le_succ _) y.v0.2⟩,
          ⟨y.v1.1, DSub_mono (Nat.le_succ _) y.v1.2⟩, PUnit.unit⟩, ⟨y.v0.2, y.v1.2, trivial⟩⟩
        left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) rfl)
        right_inv := fun _ => BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) rfl
        map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) rfl
        map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) (Subtype.ext rfl) rfl }
    exact inAdd_of_equiv_comp (.I1 ⟨b.1 + 1, hlt⟩) e
  · have hbk : b.1 + 1 = k := by omega
    have hJ_succ : ∀ {z : EvenExt k}, z ∈ JSub k (b.1 + 2) → z ∈ JSub k (k + 1) := fun hz => JSub_mono (by omega) hz
    have hD_eq : ∀ {z : OddExt k}, z ∈ DSub k (b.1 + 1) → z ∈ DSub k k := fun hz => DSub_mono (by omega) hz
    have hD_eq' : ∀ {z : OddExt k}, z ∈ DSub k k → z ∈ DSub k (b.1 + 1) := fun hz => DSub_mono (by omega) hz
    let e : BSub k (.I1 b) ≃ₗ[AlgB k] ModS1 k :=
      { toFun := fun x => ⟨PUnit.unit, ⟨x.1.v1.1, hD_eq x.2.2.1⟩, PUnit.unit⟩
        invFun := fun y => ⟨⟨0, ⟨y.v1.1, DSub_mono (by omega) y.v1.2⟩, PUnit.unit⟩,
          ⟨Submodule.zero_mem _, hD_eq' y.v1.2, trivial⟩⟩
        left_inv := fun x => Subtype.ext (BMod.ext
          (Subtype.ext (JSub_k_plus_one_eq_zero (hJ_succ x.2.1)).symm) (Subtype.ext rfl) rfl)
        right_inv := fun _ => BMod.ext rfl (Subtype.ext rfl) rfl
        map_add' := fun _ _ => BMod.ext rfl (Subtype.ext rfl) rfl
        map_smul' := fun b' x => BMod.ext rfl (Subtype.ext (by
          have hx0 : x.1.v0.1 = 0 := JSub_k_plus_one_eq_zero (hJ_succ x.2.1)
          change x.1.v0.1 • b'.s.x + b'.s.r • x.1.v1.1 = 0 + b'.s.r • x.1.v1.1
          rw [hx0, zero_smul])) rfl }
    exact inAdd_of_equiv_comp .S1 e

private lemma BSub_inAdd_I2Init {k : ℕ} (hk : 1 ≤ k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k .I2Init)) := by
  let e : BSub k .I2Init ≃ₗ[AlgB k] ModI2 k ⟨0, hk⟩ :=
    { toFun := fun x => ⟨⟨x.1.v0.1, x.2.1⟩, PUnit.unit, x.1.v2⟩
      invFun := fun y => ⟨⟨⟨y.v0.1, DSub_mono (Nat.zero_le 1) y.v0.2⟩, PUnit.unit, y.v2⟩,
        ⟨y.v0.2, trivial, trivial⟩⟩
      left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) rfl rfl)
      right_inv := fun _ => BMod.ext (Subtype.ext rfl) rfl rfl
      map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl
      map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl rfl }
  exact inAdd_of_equiv_comp (.I2 ⟨0, hk⟩) e

private lemma BSub_inAdd_I2 {k : ℕ} (b : Fin k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k (.I2 b))) := by
  by_cases hlt : b.1 + 1 < k
  · let e : BSub k (.I2 b) ≃ₗ[AlgB k] ModI2 k ⟨b.1 + 1, hlt⟩ :=
      { toFun := fun x => ⟨⟨x.1.v0.1, x.2.1⟩, PUnit.unit, ⟨x.1.v2.1, x.2.2.2⟩⟩
        invFun := fun y => ⟨⟨⟨y.v0.1, DSub_mono (Nat.le_succ _) y.v0.2⟩, PUnit.unit,
          ⟨y.v2.1, DSub_mono (Nat.le_succ _) y.v2.2⟩⟩, ⟨y.v0.2, trivial, y.v2.2⟩⟩
        left_inv := fun _ => Subtype.ext (BMod.ext (Subtype.ext rfl) rfl (Subtype.ext rfl))
        right_inv := fun _ => BMod.ext (Subtype.ext rfl) rfl (Subtype.ext rfl)
        map_add' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl (Subtype.ext rfl)
        map_smul' := fun _ _ => BMod.ext (Subtype.ext rfl) rfl (Subtype.ext rfl) }
    exact inAdd_of_equiv_comp (.I2 ⟨b.1 + 1, hlt⟩) e
  · have hbk : b.1 + 1 = k := by omega
    have hD_succ : ∀ {z : OddExt k}, z ∈ DSub k (b.1 + 2) → z ∈ DSub k (k + 1) := fun hz => DSub_mono (by omega) hz
    have hD_eq : ∀ {z : OddExt k}, z ∈ DSub k (b.1 + 1) → z ∈ DSub k k := fun hz => DSub_mono (by omega) hz
    have hD_eq' : ∀ {z : OddExt k}, z ∈ DSub k k → z ∈ DSub k (b.1 + 1) := fun hz => DSub_mono (by omega) hz
    let e : BSub k (.I2 b) ≃ₗ[AlgB k] ModS2 k :=
      { toFun := fun x => ⟨PUnit.unit, PUnit.unit, ⟨x.1.v2.1, hD_eq x.2.2.2⟩⟩
        invFun := fun y => ⟨⟨0, PUnit.unit, ⟨y.v2.1, DSub_mono (by omega) y.v2.2⟩⟩,
          ⟨Submodule.zero_mem _, trivial, hD_eq' y.v2.2⟩⟩
        left_inv := fun x => Subtype.ext (BMod.ext
          (Subtype.ext (DSub_k_plus_one_eq_zero (hD_succ x.2.1)).symm) rfl (Subtype.ext rfl))
        right_inv := fun _ => BMod.ext rfl rfl (Subtype.ext rfl)
        map_add' := fun _ _ => BMod.ext rfl rfl (Subtype.ext rfl)
        map_smul' := fun b' x => BMod.ext rfl rfl (Subtype.ext (by
          have hx0 : x.1.v0.1 = 0 := DSub_k_plus_one_eq_zero (hD_succ x.2.1)
          change b'.x.val • x.1.v0.1 + b'.r • x.1.v2.1 = b'.x.val • 0 + b'.r • x.1.v2.1
          rw [hx0])) }
    exact inAdd_of_equiv_comp .S2 e

lemma BSub_inAdd {k : ℕ} (hk : 1 ≤ k) (i : BIdx k) :
    InAdd (ModuleCat.of (AlgB k) ((j : BIdx k) → BComp k j)) (ModuleCat.of (AlgB k) (BSub k i)) := by
  cases i with
  | P0Init => exact BSub_inAdd_P0Init hk
  | P0 t => exact BSub_inAdd_P0 t
  | P1 t => exact BSub_inAdd_P1 t
  | P2 t => exact BSub_inAdd_P2 t
  | I0 b => exact BSub_inAdd_I0 b
  | I1Init => exact BSub_inAdd_I1Init hk
  | I1 b => exact BSub_inAdd_I1 b
  | I2Init => exact BSub_inAdd_I2Init hk
  | I2 b => exact BSub_inAdd_I2 b
  | S0 => exact ⟨0, 0, 0, LinearMap.ext fun x => Subtype.ext x.2.symm⟩
  | S1 => exact ⟨0, 0, 0, LinearMap.ext fun x => Subtype.ext x.2.symm⟩
  | S2 => exact ⟨0, 0, 0, LinearMap.ext fun x => Subtype.ext x.2.symm⟩

lemma end_DSub_k_scalar {k : ℕ} (f : DSub k k →ₗ[EvenExt k] DSub k k) :
    ∃ c : ℚ, ∀ x : DSub k k, f x - c • x = 0 := by
  let U : OddSet k := ⟨Finset.univ, ⟨k, by simp⟩⟩
  let u : DSub k k := ⟨OddExt.eb U, oddExt_eb_mem_DSub U (by simp [U])⟩
  let c : ℚ := (f u).1 U
  refine ⟨c, fun x => ?_⟩
  let a : ℚ := x.1 U
  have hx : x = a • u := by
    apply Subtype.ext; apply OddExt.ext; intro S
    by_cases hSU : S = U
    · subst hSU; simp [u, a, OddExt.eb_apply]
    · have hlt : S.1.card < 2 * k + 1 := by
        have hne : S.1 ≠ Finset.univ := fun h => hSU (Subtype.ext h)
        have hlt' : S.1.card < (Finset.univ : Finset (Fin (2 * k + 1))).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
        simpa using hlt'
      simp [u, a, OddExt.eb_apply, hSU, x.2 S hlt]
  have hfu : f u = c • u := by
    apply Subtype.ext; apply OddExt.ext; intro S
    by_cases hSU : S = U
    · subst hSU; simp [u, c, OddExt.eb_apply]
    · have hlt : S.1.card < 2 * k + 1 := by
        have hne : S.1 ≠ Finset.univ := fun h => hSU (Subtype.ext h)
        have hlt' : S.1.card < (Finset.univ : Finset (Fin (2 * k + 1))).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
        simpa using hlt'
      simp [u, c, OddExt.eb_apply, hSU, (f u).2 S hlt]
  rw [hx, LinearMap.map_smul_of_tower, hfu, smul_smul, smul_smul, mul_comm, sub_self]

lemma BComp_end_scalar {k : ℕ} (hk : 1 ≤ k) (i : BIdx k) (f : Module.End (AlgB k) (BComp k i)) :
    ∃ c : ℚ, ∀ x : BComp k i, f x - c • x ∈ BSub k i := by
  cases i with
  | P0Init =>
    obtain ⟨c, hc⟩ := end_JSub_scalar (k := k) (a := 0) (by omega) (BMod.comp0 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨hc x.v0, trivial, trivial⟩
  | P0 t =>
    obtain ⟨c2, hc2⟩ := end_JSub_scalar (k := k) (a := t.1) t.2 (BMod.comp2 f)
    obtain ⟨c1, hc1⟩ := end_DSub_scalar (k := k) (a := t.1) t.2 (BMod.comp1 f)
    let g2 : JSub k t.1 →ₗ[EvenExt k] JSub k t.1 := BMod.comp2 f - c2 • LinearMap.id
    let g1 : DSub k t.1 →ₗ[EvenExt k] DSub k t.1 := BMod.comp1 f - c1 • LinearMap.id
    have h0_eq : ∀ x : JSub k (t.1 + 1), (BMod.comp0 f x).1 = (BMod.comp2 f ⟨x.1, JSub_mono (Nat.le_succ _) x.2⟩).1 :=
      fun x => congrArg Subtype.val (BMod.comp_comm02 f x).symm
    have h0_mem : ∀ x : JSub k (t.1 + 1), (BMod.comp0 f x).1 - c2 • x.1 ∈ JSub k (t.1 + 2) := fun x => by
      rw [h0_eq x]
      exact JSub_map_step g2 hc2 1 x.1 x.2
    have hc12 : c1 = c2 := by
      have hle' : 2 * (t.1 + 1) + 1 ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := by
        have ht : t.1 < k := t.2; simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hle'
      obtain ⟨x₀, hx₀S⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      let A : Finset (Fin (2 * k + 1)) := S.erase x₀
      have hAcard : A.card = 2 * (t.1 + 1) := by rw [Finset.card_erase_of_mem hx₀S, hS]; omega
      have hAeven : Even A.card := ⟨t.1 + 1, by omega⟩
      have hSodd : Odd S.card := ⟨t.1 + 1, by omega⟩
      have hx0odd : Odd ({x₀} : Finset (Fin (2 * k + 1))).card := ⟨0, by simp⟩
      let x : JSub k (t.1 + 1) := ⟨EvenExt.eb ⟨A, hAeven⟩, evenExt_eb_mem_JSub ⟨A, hAeven⟩ (by dsimp; omega)⟩
      let d : OddExt k := OddExt.eb ⟨{x₀}, hx0odd⟩
      have hcomm := congrArg Subtype.val (BMod.comp_comm01 f d x)
      change (BMod.comp1 f ⟨x.1 • d, _⟩).1 = (BMod.comp0 f x).1 • d at hcomm
      have hg1_step : (g1 ⟨x.1 • d, DSub_mono (Nat.le_succ _)
          (by simpa using JSub_mul_DSub_mem x.2 (DSub_zero_top d))⟩).1 ∈ DSub k (t.1 + 2) :=
        DSub_map_step g1 hc1 1 (x.1 • d) (by simpa using JSub_mul_DSub_mem x.2 (DSub_zero_top d))
      have h0d : ((BMod.comp0 f x).1 - c2 • x.1) • d ∈ DSub k (t.1 + 2) := by
        simpa using JSub_mul_DSub_mem (h0_mem x) (DSub_zero_top d)
      have hxd_mem : x.1 • d ∈ DSub k t.1 :=
        DSub_mono (Nat.le_succ _) (by simpa using JSub_mul_DSub_mem x.2 (DSub_zero_top d))
      have hdiff : (c1 - c2) • (x.1 • d) ∈ DSub k (t.1 + 2) := by
        have heq : (c1 - c2) • (x.1 • d) =
            ((BMod.comp0 f x).1 - c2 • x.1) • d - (g1 ⟨x.1 • d, hxd_mem⟩).1 := by
          rw [sub_smul, sub_smul, ← hcomm, smul_assoc]
          change c1 • (x.1 • d) - c2 • (x.1 • d) =
            (BMod.comp1 f ⟨x.1 • d, hxd_mem⟩).1 - c2 • (x.1 • d) - ((BMod.comp1 f ⟨x.1 • d, hxd_mem⟩).1 - c1 • (x.1 • d))
          abel
        rw [heq]
        exact Submodule.sub_mem _ h0d hg1_step
      have h0 : ((c1 - c2) • (x.1 • d)) ⟨S, hSodd⟩ = 0 := hdiff ⟨S, hSodd⟩ (by dsimp; omega)
      have hdAx : Disjoint A {x₀} := Finset.disjoint_singleton_right.2 (Finset.notMem_erase x₀ S)
      have huAx : A ∪ {x₀} = S := by ext z; simp [A]; by_cases hz : z = x₀ <;> simp [hz, hx₀S]
      have hxd : x.1 • d = extSign A {x₀} • OddExt.eb ⟨S, hSodd⟩ := by
        apply OddExt.toExt_injective
        rw [OddExt.toExt_smul, OddExt.toExt_smul_rat, EvenExt.toExt_eb, OddExt.toExt_eb,
          OddExt.toExt_eb, ExtAlg.eb_mul_eb, huAx]
      rw [hxd, smul_smul, OddExt.smul_rat_apply, OddExt.eb_apply, if_pos rfl, mul_one] at h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (extSign_ne_zero hdAx))
    subst hc12
    refine ⟨c1, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨h0_mem x.v0, hc1 x.v1, hc2 x.v2⟩
  | P1 t =>
    obtain ⟨c, hc⟩ := end_JSub_scalar (k := k) (a := t.1) t.2 (BMod.comp1 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, hc x.v1, trivial⟩
  | P2 t =>
    obtain ⟨c, hc⟩ := end_JSub_scalar (k := k) (a := t.1) t.2 (BMod.comp2 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, hc x.v2⟩
  | I0 b =>
    obtain ⟨c, hc⟩ := end_DSub_scalar (k := k) (a := b.1) b.2 (BMod.comp0 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨hc x.v0, trivial, trivial⟩
  | I1Init =>
    obtain ⟨c, hc⟩ := end_JSub_scalar (k := k) (a := 0) (by omega) (BMod.comp0 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨hc x.v0, trivial, trivial⟩
  | I1 b =>
    obtain ⟨c1, hc1⟩ := end_DSub_scalar (k := k) (a := b.1) b.2 (BMod.comp1 f)
    let g1 : DSub k b.1 →ₗ[EvenExt k] DSub k b.1 := BMod.comp1 f - c1 • LinearMap.id
    have h0_mem : ∀ x : JSub k (b.1 + 1), (BMod.comp0 f x).1 - c1 • x.1 ∈ JSub k (b.1 + 2) := fun x => by
      refine mem_JSub_of_smul_odd_mem_DSub fun d => ?_
      have hcomm := congrArg Subtype.val (BMod.comp_comm01 f d x)
      change (BMod.comp1 f ⟨x.1 • d, _⟩).1 = (BMod.comp0 f x).1 • d at hcomm
      have heq : ((BMod.comp0 f x).1 - c1 • x.1) • d =
          (g1 ⟨x.1 • d, DSub_mono (Nat.le_succ _)
            (by simpa using JSub_mul_DSub_mem x.2 (DSub_zero_top d))⟩).1 := by
        rw [sub_smul, ← hcomm, smul_assoc]; rfl
      rw [heq]
      exact DSub_map_step g1 hc1 1 (x.1 • d) (by simpa using JSub_mul_DSub_mem x.2 (DSub_zero_top d))
    refine ⟨c1, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨h0_mem x.v0, hc1 x.v1, trivial⟩
  | I2Init =>
    obtain ⟨c, hc⟩ := end_DSub_scalar (k := k) (a := 0) (by omega) (BMod.comp0 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨hc x.v0, trivial, trivial⟩
  | I2 b =>
    obtain ⟨c2, hc2⟩ := end_DSub_scalar (k := k) (a := b.1) b.2 (BMod.comp2 f)
    let g2 : DSub k b.1 →ₗ[EvenExt k] DSub k b.1 := BMod.comp2 f - c2 • LinearMap.id
    have h0_mem : ∀ x : DSub k (b.1 + 1), (BMod.comp0 f x).1 - c2 • x.1 ∈ DSub k (b.1 + 2) := fun x => by
      have hcomm := congrArg Subtype.val (BMod.comp_comm02 f x)
      change (BMod.comp2 f ⟨x.1, DSub_mono (Nat.le_succ _) x.2⟩).1 = (BMod.comp0 f x).1 at hcomm
      rw [← hcomm]
      exact DSub_map_step g2 hc2 1 x.1 x.2
    refine ⟨c2, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact ⟨h0_mem x.v0, trivial, hc2 x.v2⟩
  | S0 =>
    obtain ⟨c, hc⟩ := end_DSub_k_scalar (BMod.comp0 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact BMod.ext (hc x.v0) rfl rfl
  | S1 =>
    obtain ⟨c, hc⟩ := end_DSub_k_scalar (BMod.comp1 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact BMod.ext rfl (hc x.v1) rfl
  | S2 =>
    obtain ⟨c, hc⟩ := end_DSub_k_scalar (BMod.comp2 f)
    refine ⟨c, fun x => ?_⟩
    rw [BMod.apply_eq_comps f x]
    exact BMod.ext rfl rfl (hc x.v2)

lemma end_JSub_pow_zero {k a : ℕ} (g : JSub k a →ₗ[EvenExt k] JSub k a)
    (hg : ∀ x : JSub k a, (g x).1 ∈ JSub k (a + 1)) : g ^ (k + 1) = 0 := by
  ext x
  exact JSub_k_plus_one_eq_zero (JSub_mono (by omega) (JSub_map_pow_mem g hg (k + 1) x))

lemma end_DSub_pow_zero {k a : ℕ} (g : DSub k a →ₗ[EvenExt k] DSub k a)
    (hg : ∀ x : DSub k a, (g x).1 ∈ DSub k (a + 1)) : g ^ (k + 1) = 0 := by
  ext x
  exact DSub_k_plus_one_eq_zero (DSub_mono (by omega) (DSub_map_pow_mem g hg (k + 1) x))

lemma BComp_end_nilp {k : ℕ} (i : BIdx k) (f : Module.End (AlgB k) (BComp k i))
    (hf : ∀ x : BComp k i, f x ∈ BSub k i) : IsNilpotent f := by
  have hpunit : ∀ (g : Module.End (EvenExt k) PUnit), g ^ (k + 1) = 0 := fun _ =>
    LinearMap.ext fun _ => rfl
  cases i with
  | P0Init =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) ?_ ?_ ?_⟩
    · exact end_JSub_pow_zero (BMod.comp0 f) fun x => (hf ⟨x, 0, 0⟩).1
    · refine end_DSub_pow_zero (BMod.comp1 f) fun d => ?_
      have hcomm := congrArg Subtype.val (BMod.comp_comm01 f d.1 ⟨1, JSub_zero_top 1⟩)
      change (BMod.comp1 f ⟨(1 : EvenExt k) • d.1, DSub_zero_top _⟩).1 =
        (BMod.comp0 f ⟨1, JSub_zero_top 1⟩).1 • d.1 at hcomm
      have hd_eq : (⟨(1 : EvenExt k) • d.1, DSub_zero_top _⟩ : DSub k 0) = d := Subtype.ext (one_smul _ _)
      rw [hd_eq] at hcomm; rw [hcomm]
      have h0 : (BMod.comp0 f ⟨1, JSub_zero_top 1⟩).1 ∈ JSub k 1 := (hf ⟨⟨1, JSub_zero_top 1⟩, 0, 0⟩).1
      simpa using JSub_mul_DSub_mem h0 (DSub_zero_top d.1)
    · refine end_JSub_pow_zero (BMod.comp2 f) fun x => ?_
      have hcomm := congrArg Subtype.val (BMod.comp_comm02 f x)
      change (BMod.comp2 f x).1 = (BMod.comp0 f x).1 at hcomm
      rw [hcomm]; exact (hf ⟨x, 0, 0⟩).1
  | P0 t =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) ?_ ?_ ?_⟩
    · exact end_JSub_pow_zero (BMod.comp0 f) fun x => (hf ⟨x, 0, 0⟩).1
    · exact end_DSub_pow_zero (BMod.comp1 f) fun x => (hf ⟨0, x, 0⟩).2.1
    · exact end_JSub_pow_zero (BMod.comp2 f) fun x => (hf ⟨0, 0, x⟩).2.2
  | P1 t =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) (hpunit _) ?_ (hpunit _)⟩
    exact end_JSub_pow_zero (BMod.comp1 f) fun x => (hf ⟨PUnit.unit, x, PUnit.unit⟩).2.1
  | P2 t =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) (hpunit _) (hpunit _) ?_⟩
    exact end_JSub_pow_zero (BMod.comp2 f) fun x => (hf ⟨PUnit.unit, PUnit.unit, x⟩).2.2
  | I0 b =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) ?_ (hpunit _) (hpunit _)⟩
    exact end_DSub_pow_zero (BMod.comp0 f) fun x => (hf ⟨x, PUnit.unit, PUnit.unit⟩).1
  | I1Init =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) ?_ ?_ (hpunit _)⟩
    · exact end_JSub_pow_zero (BMod.comp0 f) fun x => (hf ⟨x, 0, PUnit.unit⟩).1
    · refine end_DSub_pow_zero (BMod.comp1 f) fun d => ?_
      have hcomm := congrArg Subtype.val (BMod.comp_comm01 f d.1 ⟨1, JSub_zero_top 1⟩)
      change (BMod.comp1 f ⟨(1 : EvenExt k) • d.1, DSub_zero_top _⟩).1 =
        (BMod.comp0 f ⟨1, JSub_zero_top 1⟩).1 • d.1 at hcomm
      have hd_eq : (⟨(1 : EvenExt k) • d.1, DSub_zero_top _⟩ : DSub k 0) = d := Subtype.ext (one_smul _ _)
      rw [hd_eq] at hcomm; rw [hcomm]
      have h0 : (BMod.comp0 f ⟨1, JSub_zero_top 1⟩).1 ∈ JSub k 1 := (hf ⟨⟨1, JSub_zero_top 1⟩, 0, PUnit.unit⟩).1
      simpa using JSub_mul_DSub_mem h0 (DSub_zero_top d.1)
  | I1 b =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) ?_ ?_ (hpunit _)⟩
    · exact end_JSub_pow_zero (BMod.comp0 f) fun x => (hf ⟨x, 0, PUnit.unit⟩).1
    · exact end_DSub_pow_zero (BMod.comp1 f) fun x => (hf ⟨0, x, PUnit.unit⟩).2.1
  | I2Init =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) ?_ (hpunit _) ?_⟩
    · exact end_DSub_pow_zero (BMod.comp0 f) fun x => (hf ⟨x, PUnit.unit, 0⟩).1
    · refine end_DSub_pow_zero (BMod.comp2 f) fun x => ?_
      have hcomm := congrArg Subtype.val (BMod.comp_comm02 f x)
      change (BMod.comp2 f x).1 = (BMod.comp0 f x).1 at hcomm
      rw [hcomm]; exact (hf ⟨x, PUnit.unit, 0⟩).1
  | I2 b =>
    refine ⟨k + 1, BMod.pow_eq_zero_of_comps f (k + 1) ?_ (hpunit _) ?_⟩
    · exact end_DSub_pow_zero (BMod.comp0 f) fun x => (hf ⟨x, PUnit.unit, 0⟩).1
    · exact end_DSub_pow_zero (BMod.comp2 f) fun x => (hf ⟨0, PUnit.unit, x⟩).2.2
  | S0 => refine ⟨1, by rw [pow_one]; ext x; exact hf x⟩
  | S1 => refine ⟨1, by rw [pow_one]; ext x; exact hf x⟩
  | S2 => refine ⟨1, by rw [pow_one]; ext x; exact hf x⟩

/-- Helper: if `f : DSub k a → JSub k t` kills `DSub k (a + 1)`, then `f` lands in `JSub k k`. -/
lemma DSub_to_JSub_mem_k_of_kill_succ {k a t : ℕ} (f : DSub k a →ₗ[EvenExt k] JSub k t)
    (hkill : ∀ y : OddExt k, (hy : y ∈ DSub k (a + 1)) → f ⟨y, DSub_mono (Nat.le_succ a) hy⟩ = 0)
    (x : DSub k a) : (f x).1 ∈ JSub k k := by
  refine mem_JSub_k_of_J1_annih fun u hu => ?_
  have h1 : u * (f x).1 = (f (u • x)).1 := (congrArg Subtype.val (f.map_smul u x)).symm
  rw [h1]
  have hmem : u • x.1 ∈ DSub k (a + 1) := by simpa [add_comm] using JSub_mul_DSub_mem hu x.2
  exact congrArg Subtype.val (hkill (u • x.1) hmem)

/-- Helper: if `f : JSub k a → JSub k t` kills `JSub k (a + 1)`, then `f` lands in `JSub k k`. -/
lemma JSub_to_JSub_mem_k_of_kill_succ {k a t : ℕ} (f : JSub k a →ₗ[EvenExt k] JSub k t)
    (hkill : ∀ y : EvenExt k, (hy : y ∈ JSub k (a + 1)) → f ⟨y, JSub_mono (Nat.le_succ a) hy⟩ = 0)
    (x : JSub k a) : (f x).1 ∈ JSub k k := by
  refine mem_JSub_k_of_J1_annih fun u hu => ?_
  have h1 : u * (f x).1 = (f (u • x)).1 := (congrArg Subtype.val (f.map_smul u x)).symm
  rw [h1]
  have hmem : u * x.1 ∈ JSub k (a + 1) := by simpa [add_comm] using JSub_mul_JSub_mem hu x.2
  exact congrArg Subtype.val (hkill (u * x.1) hmem)

/-- Helper: if `f : DSub k a → DSub k t` kills `DSub k (a + 1)`, then `f` lands in `DSub k k`. -/
lemma DSub_to_DSub_mem_k_of_kill_succ {k a t : ℕ} (f : DSub k a →ₗ[EvenExt k] DSub k t)
    (hkill : ∀ y : OddExt k, (hy : y ∈ DSub k (a + 1)) → f ⟨y, DSub_mono (Nat.le_succ a) hy⟩ = 0)
    (x : DSub k a) : (f x).1 ∈ DSub k k := by
  refine mem_DSub_k_of_J1_annih fun u hu => ?_
  have h1 : u • (f x).1 = (f (u • x)).1 := (congrArg Subtype.val (f.map_smul u x)).symm
  rw [h1]
  have hmem : u • x.1 ∈ DSub k (a + 1) := by simpa [add_comm] using JSub_mul_DSub_mem hu x.2
  exact congrArg Subtype.val (hkill (u • x.1) hmem)

private lemma map_punit_zero {k : ℕ} {W : Type} [AddCommGroup W] [Module (EvenExt k) W]
    (g : PUnit →ₗ[EvenExt k] W) (u : PUnit) : g u = 0 := by
  have hu : u = 0 := rfl; rw [hu, map_zero]

private lemma punit_mem_JSubIn {k a b : ℕ} (hab : a ≤ b)
    (g : PUnit →ₗ[EvenExt k] JSub k a) (u : PUnit) : g u ∈ JSubIn hab := by
  rw [map_punit_zero]; exact Submodule.zero_mem _

private lemma punit_mem_DSubIn {k a b : ℕ} (hab : a ≤ b)
    (g : PUnit →ₗ[EvenExt k] DSub k a) (u : PUnit) : g u ∈ DSubIn hab := by
  rw [map_punit_zero]; exact Submodule.zero_mem _

private lemma eq_zero_mem_JSubIn {k a b : ℕ} (hab : a ≤ b) {x : JSub k a}
    (hx : x.1 = 0) : x ∈ JSubIn hab := by
  change x.1 ∈ JSub k b; rw [hx]; exact Submodule.zero_mem _

private lemma eq_zero_mem_DSubIn {k a b : ℕ} (hab : a ≤ b) {x : DSub k a}
    (hx : x.1 = 0) : x ∈ DSubIn hab := by
  change x.1 ∈ DSub k b; rw [hx]; exact Submodule.zero_mem _

private lemma BComp_cross_P0Init {k : ℕ} (hk : 1 ≤ k) (j : BIdx k) (hij : BIdx.P0Init ≠ j)
    (f : BComp k j →ₗ[AlgB k] BComp k .P0Init) (x : BComp k j) : f x ∈ BSub k .P0Init := by
  cases j with
  | P0Init => exact absurd rfl hij
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_JSub_to_JSub_gt (Nat.succ_pos u.1) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P1 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I0 b =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I1Init =>
    rw [BMod.apply_eq_comps f x]
    refine ⟨eq_zero_mem_JSubIn _ ?_, trivial, trivial⟩
    have hcomm := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
    change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hcomm
    rw [← hcomm, map_punit_zero]; rfl
  | I1 b =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_JSub_to_JSub_gt (Nat.succ_pos b.1) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I2Init =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I2 b =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩

private lemma BComp_cross_P0 {k : ℕ} (t : Fin k) (j : BIdx k) (hij : BIdx.P0 t ≠ j)
    (hlvl : bLvl k (.P0 t) ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k (.P0 t)) (x : BComp k j) : f x ∈ BSub k (.P0 t) := by
  cases j with
  | P0Init => dsimp [bLvl] at hlvl; omega
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    have hne : t ≠ u := fun h => hij (congrArg BIdx.P0 h)
    have htu : t.1 < u.1 := by dsimp [bLvl] at hlvl; have := Fin.val_ne_of_ne hne; omega
    exact ⟨map_JSub_to_JSub_gt (by omega) (by omega) (BMod.comp0 f) x.v0,
      map_DSub_to_DSub_gt htu (BMod.comp1 f) x.v1,
      map_JSub_to_JSub_gt htu t.2 (BMod.comp2 f) x.v2⟩
  | P1 u =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      map_JSub_to_DSub (by omega) (BMod.comp1 f) x.v1,
      punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | P2 u =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      punit_mem_DSubIn _ (BMod.comp1 f) x.v1,
      map_JSub_to_JSub_gt (by omega) t.2 (BMod.comp2 f) x.v2⟩
  | I0 b =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hc
      rw [← hc, map_punit_zero]; rfl
    exact ⟨eq_zero_mem_JSubIn _ h0,
      punit_mem_DSubIn _ (BMod.comp1 f) x.v1,
      punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | I1Init =>
    rw [BMod.apply_eq_comps f x]
    have h0 : ∀ y, (BMod.comp0 f y).1 = 0 := fun y => by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f y)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f y).1 at hc
      rw [← hc, map_punit_zero]; rfl
    have h1 : (BMod.comp1 f x.v1).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm01 f x.v1.1 ⟨1, JSub_zero_top 1⟩)
      change (BMod.comp1 f ⟨(1 : EvenExt k) • x.v1.1, DSub_zero_top _⟩).1 =
        (BMod.comp0 f ⟨1, JSub_zero_top 1⟩).1 • x.v1.1 at hc
      have hxeq : (⟨(1 : EvenExt k) • x.v1.1, DSub_zero_top _⟩ : DSub k 0) = x.v1 :=
        Subtype.ext (one_smul _ _)
      rw [hxeq, h0, zero_smul] at hc; exact hc
    exact ⟨eq_zero_mem_JSubIn _ (h0 x.v0),
      eq_zero_mem_DSubIn _ h1,
      punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | I1 b =>
    rw [BMod.apply_eq_comps f x]
    have h0 : ∀ y, (BMod.comp0 f y).1 = 0 := fun y => by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f y)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f y).1 at hc
      rw [← hc, map_punit_zero]; rfl
    refine ⟨eq_zero_mem_JSubIn _ (h0 x.v0), ?_, punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
    refine DSub_mono (by omega) (DSub_to_DSub_mem_k_of_kill_succ (BMod.comp1 f) (fun y hy => ?_) x.v1)
    refine map_DSub_eq_zero_of_kill_JSub_smul (Nat.le_succ b.1) (BMod.comp1 f) (fun r hr d => ?_) y hy
    apply Subtype.ext
    have hc := congrArg Subtype.val (BMod.comp_comm01 f d ⟨r, hr⟩)
    change (BMod.comp1 f ⟨r • d, _⟩).1 = (BMod.comp0 f ⟨r, hr⟩).1 • d at hc
    rw [hc, h0, zero_smul]; rfl
  | I2Init =>
    rw [BMod.apply_eq_comps f x]
    have h0 : ∀ y, (BMod.comp0 f y).1 = 0 := fun y => OddExt.faithful_even fun d => by
      have hc := congrArg Subtype.val (BMod.comp_comm01 f d y)
      change (BMod.comp1 f PUnit.unit).1 = (BMod.comp0 f y).1 • d at hc
      rw [map_punit_zero] at hc; exact hc.symm
    have h2 : (BMod.comp2 f x.v2).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v2)
      change (BMod.comp2 f x.v2).1 = (BMod.comp0 f x.v2).1 at hc
      rw [hc, h0]
    exact ⟨eq_zero_mem_JSubIn _ (h0 x.v0),
      punit_mem_DSubIn _ (BMod.comp1 f) x.v1,
      eq_zero_mem_JSubIn _ h2⟩
  | I2 b =>
    rw [BMod.apply_eq_comps f x]
    have h0 : ∀ y, (BMod.comp0 f y).1 = 0 := fun y => OddExt.faithful_even fun d => by
      have hc := congrArg Subtype.val (BMod.comp_comm01 f d y)
      change (BMod.comp1 f PUnit.unit).1 = (BMod.comp0 f y).1 • d at hc
      rw [map_punit_zero] at hc; exact hc.symm
    refine ⟨eq_zero_mem_JSubIn _ (h0 x.v0), punit_mem_DSubIn _ (BMod.comp1 f) x.v1, ?_⟩
    refine JSub_mono (by omega) (DSub_to_JSub_mem_k_of_kill_succ (BMod.comp2 f) (fun y hy => ?_) x.v2)
    apply Subtype.ext
    have hc := congrArg Subtype.val (BMod.comp_comm02 f ⟨y, hy⟩)
    change (BMod.comp2 f ⟨y, DSub_mono (Nat.le_succ b.1) hy⟩).1 = (BMod.comp0 f ⟨y, hy⟩).1 at hc
    rw [hc, h0]; rfl
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hc
      rw [← hc, map_punit_zero]; rfl
    exact ⟨eq_zero_mem_JSubIn _ h0,
      punit_mem_DSubIn _ (BMod.comp1 f) x.v1,
      punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      map_DSub_to_DSub_gt t.2 (BMod.comp1 f) x.v1,
      punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      punit_mem_DSubIn _ (BMod.comp1 f) x.v1,
      map_DSub_to_JSub (by omega) t.2 (BMod.comp2 f) x.v2⟩

private lemma BComp_cross_P1 {k : ℕ} (t : Fin k) (j : BIdx k) (hij : BIdx.P1 t ≠ j)
    (hlvl : bLvl k (.P1 t) ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k (.P1 t)) (x : BComp k j) : f x ∈ BSub k (.P1 t) := by
  cases j with
  | P0Init =>
    rw [BMod.apply_eq_comps f x]
    refine ⟨trivial, eq_zero_mem_JSubIn _ ?_, trivial⟩
    have hc := congrArg Subtype.val (BMod.comp_comm01 f x.v1.1 ⟨1, JSub_zero_top 1⟩)
    change (BMod.comp1 f ⟨(1 : EvenExt k) • x.v1.1, DSub_zero_top _⟩).1 = 0 at hc
    have hxeq : (⟨(1 : EvenExt k) • x.v1.1, DSub_zero_top _⟩ : DSub k 0) = x.v1 :=
      Subtype.ext (one_smul _ _)
    rw [hxeq] at hc; exact hc
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    refine ⟨trivial, ?_, trivial⟩
    refine JSub_mono (by omega) (DSub_to_JSub_mem_k_of_kill_succ (BMod.comp1 f) (fun y hy => ?_) x.v1)
    refine map_DSub_eq_zero_of_kill_JSub_smul (Nat.le_succ u.1) (BMod.comp1 f) (fun r hr d => ?_) y hy
    exact BMod.comp_comm01 f d ⟨r, hr⟩
  | P1 u =>
    rw [BMod.apply_eq_comps f x]
    have hne : t ≠ u := fun h => hij (congrArg BIdx.P1 h)
    have htu : t.1 < u.1 := by dsimp [bLvl] at hlvl; have := Fin.val_ne_of_ne hne; omega
    exact ⟨trivial, map_JSub_to_JSub_gt htu t.2 (BMod.comp1 f) x.v1, trivial⟩
  | P2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, punit_mem_JSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | I0 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, punit_mem_JSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | I1Init =>
    rw [BMod.apply_eq_comps f x]
    refine ⟨trivial, eq_zero_mem_JSubIn _ ?_, trivial⟩
    have hc := congrArg Subtype.val (BMod.comp_comm01 f x.v1.1 ⟨1, JSub_zero_top 1⟩)
    change (BMod.comp1 f ⟨(1 : EvenExt k) • x.v1.1, DSub_zero_top _⟩).1 = 0 at hc
    have hxeq : (⟨(1 : EvenExt k) • x.v1.1, DSub_zero_top _⟩ : DSub k 0) = x.v1 :=
      Subtype.ext (one_smul _ _)
    rw [hxeq] at hc; exact hc
  | I1 b =>
    rw [BMod.apply_eq_comps f x]
    refine ⟨trivial, ?_, trivial⟩
    refine JSub_mono (by omega) (DSub_to_JSub_mem_k_of_kill_succ (BMod.comp1 f) (fun y hy => ?_) x.v1)
    refine map_DSub_eq_zero_of_kill_JSub_smul (Nat.le_succ b.1) (BMod.comp1 f) (fun r hr d => ?_) y hy
    exact BMod.comp_comm01 f d ⟨r, hr⟩
  | I2Init =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, punit_mem_JSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | I2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, punit_mem_JSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, punit_mem_JSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, map_DSub_to_JSub (by omega) t.2 (BMod.comp1 f) x.v1, trivial⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, punit_mem_JSubIn _ (BMod.comp1 f) x.v1, trivial⟩

private lemma BComp_cross_P2 {k : ℕ} (t : Fin k) (j : BIdx k) (hij : BIdx.P2 t ≠ j)
    (hlvl : bLvl k (.P2 t) ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k (.P2 t)) (x : BComp k j) : f x ∈ BSub k (.P2 t) := by
  cases j with
  | P0Init =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, eq_zero_mem_JSubIn _ (congrArg Subtype.val (BMod.comp_comm02 f x.v2))⟩
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    refine ⟨trivial, trivial, ?_⟩
    refine JSub_mono (by omega) (JSub_to_JSub_mem_k_of_kill_succ (BMod.comp2 f) (fun y hy => ?_) x.v2)
    exact BMod.comp_comm02 f ⟨y, hy⟩
  | P1 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | P2 u =>
    rw [BMod.apply_eq_comps f x]
    have hne : t ≠ u := fun h => hij (congrArg BIdx.P2 h)
    have htu : t.1 < u.1 := by dsimp [bLvl] at hlvl; have := Fin.val_ne_of_ne hne; omega
    exact ⟨trivial, trivial, map_JSub_to_JSub_gt htu t.2 (BMod.comp2 f) x.v2⟩
  | I0 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | I1Init =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | I1 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | I2Init =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, eq_zero_mem_JSubIn _ (congrArg Subtype.val (BMod.comp_comm02 f x.v2))⟩
  | I2 b =>
    rw [BMod.apply_eq_comps f x]
    refine ⟨trivial, trivial, ?_⟩
    refine JSub_mono (by omega) (DSub_to_JSub_mem_k_of_kill_succ (BMod.comp2 f) (fun y hy => ?_) x.v2)
    exact BMod.comp_comm02 f ⟨y, hy⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, punit_mem_JSubIn _ (BMod.comp2 f) x.v2⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨trivial, trivial, map_DSub_to_JSub (by omega) t.2 (BMod.comp2 f) x.v2⟩

private lemma BComp_cross_I0 {k : ℕ} (b : Fin k) (j : BIdx k) (hij : BIdx.I0 b ≠ j)
    (hlvl : bLvl k (.I0 b) ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k (.I0 b)) (x : BComp k j) : f x ∈ BSub k (.I0 b) := by
  cases j with
  | P0Init => dsimp [bLvl] at hlvl; omega
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨map_JSub_to_DSub (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P1 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I0 c =>
    rw [BMod.apply_eq_comps f x]
    have hne : b ≠ c := fun h => hij (congrArg BIdx.I0 h)
    have hbc : b.1 < c.1 := by dsimp [bLvl] at hlvl; have := Fin.val_ne_of_ne hne; omega
    exact ⟨map_DSub_to_DSub_gt hbc (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I1Init => dsimp [bLvl] at hlvl; omega
  | I1 c =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨map_JSub_to_DSub (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I2Init => dsimp [bLvl] at hlvl; omega
  | I2 c =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨map_DSub_to_DSub_gt (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_DSub_gt b.2 (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩

private lemma BComp_cross_I1Init {k : ℕ} (hk : 1 ≤ k) (j : BIdx k) (hij : BIdx.I1Init ≠ j)
    (hlvl : bLvl k .I1Init ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k .I1Init) (x : BComp k j) : f x ∈ BSub k .I1Init := by
  cases j with
  | P0Init => dsimp [bLvl] at hlvl; omega
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_JSub_to_JSub_gt (Nat.succ_pos u.1) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P1 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I0 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I1Init => exact absurd rfl hij
  | I1 b =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_JSub_to_JSub_gt (Nat.succ_pos b.1) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I2Init =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_JSub (by omega) (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩

private lemma BComp_cross_I1 {k : ℕ} (b : Fin k) (j : BIdx k) (hij : BIdx.I1 b ≠ j)
    (hlvl : bLvl k (.I1 b) ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k (.I1 b)) (x : BComp k j) : f x ∈ BSub k (.I1 b) := by
  cases j with
  | P0Init => dsimp [bLvl] at hlvl; omega
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨map_JSub_to_JSub_gt (by omega) (by omega) (BMod.comp0 f) x.v0,
      map_DSub_to_DSub_gt (by omega) (BMod.comp1 f) x.v1, trivial⟩
  | P1 u =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      map_JSub_to_DSub (by omega) (BMod.comp1 f) x.v1, trivial⟩
  | P2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      punit_mem_DSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | I0 _ =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := OddExt.faithful_even fun d => by
      have hc := congrArg Subtype.val (BMod.comp_comm01 f d x.v0)
      change (BMod.comp1 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 • d at hc
      rw [map_punit_zero] at hc; exact hc.symm
    exact ⟨eq_zero_mem_JSubIn _ h0, punit_mem_DSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | I1Init => dsimp [bLvl] at hlvl; omega
  | I1 c =>
    rw [BMod.apply_eq_comps f x]
    have hne : b ≠ c := fun h => hij (congrArg BIdx.I1 h)
    have hbc : b.1 < c.1 := by dsimp [bLvl] at hlvl; have := Fin.val_ne_of_ne hne; omega
    exact ⟨map_JSub_to_JSub_gt (by omega) (by omega) (BMod.comp0 f) x.v0,
      map_DSub_to_DSub_gt hbc (BMod.comp1 f) x.v1, trivial⟩
  | I2Init => dsimp [bLvl] at hlvl; omega
  | I2 _ =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := OddExt.faithful_even fun d => by
      have hc := congrArg Subtype.val (BMod.comp_comm01 f d x.v0)
      change (BMod.comp1 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 • d at hc
      rw [map_punit_zero] at hc; exact hc.symm
    exact ⟨eq_zero_mem_JSubIn _ h0, punit_mem_DSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := OddExt.faithful_even fun d => by
      have hc := congrArg Subtype.val (BMod.comp_comm01 f d x.v0)
      change (BMod.comp1 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 • d at hc
      rw [map_punit_zero] at hc; exact hc.symm
    exact ⟨eq_zero_mem_JSubIn _ h0, punit_mem_DSubIn _ (BMod.comp1 f) x.v1, trivial⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      map_DSub_to_DSub_gt b.2 (BMod.comp1 f) x.v1, trivial⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_JSubIn _ (BMod.comp0 f) x.v0,
      punit_mem_DSubIn _ (BMod.comp1 f) x.v1, trivial⟩

private lemma BComp_cross_I2Init {k : ℕ} (hk : 1 ≤ k) (j : BIdx k) (hij : BIdx.I2Init ≠ j)
    (hlvl : bLvl k .I2Init ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k .I2Init) (x : BComp k j) : f x ∈ BSub k .I2Init := by
  cases j with
  | P0Init => dsimp [bLvl] at hlvl; omega
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_JSub_to_DSub (Nat.succ_pos u.1) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P1 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | P2 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I0 _ =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hc
      rw [← hc, map_punit_zero]; rfl
    exact ⟨eq_zero_mem_DSubIn _ h0, trivial, trivial⟩
  | I1Init =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hc
      rw [← hc, map_punit_zero]; rfl
    exact ⟨eq_zero_mem_DSubIn _ h0, trivial, trivial⟩
  | I1 b =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_JSub_to_DSub (Nat.succ_pos b.1) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | I2Init => exact absurd rfl hij
  | I2 b =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_DSub_gt (Nat.succ_pos b.1) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨map_DSub_to_DSub_gt (by omega) (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial, trivial⟩

private lemma BComp_cross_I2 {k : ℕ} (b : Fin k) (j : BIdx k) (hij : BIdx.I2 b ≠ j)
    (hlvl : bLvl k (.I2 b) ≤ bLvl k j)
    (f : BComp k j →ₗ[AlgB k] BComp k (.I2 b)) (x : BComp k j) : f x ∈ BSub k (.I2 b) := by
  cases j with
  | P0Init => dsimp [bLvl] at hlvl; omega
  | P0 u =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨map_JSub_to_DSub (by omega) (BMod.comp0 f) x.v0, trivial,
      map_JSub_to_DSub (by omega) (BMod.comp2 f) x.v2⟩
  | P1 _ =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial,
      punit_mem_DSubIn _ (BMod.comp2 f) x.v2⟩
  | P2 u =>
    rw [BMod.apply_eq_comps f x]
    dsimp [bLvl] at hlvl
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial,
      map_JSub_to_DSub (by omega) (BMod.comp2 f) x.v2⟩
  | I0 _ =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hc
      rw [← hc, map_punit_zero]; rfl
    exact ⟨eq_zero_mem_DSubIn _ h0, trivial, punit_mem_DSubIn _ (BMod.comp2 f) x.v2⟩
  | I1Init => dsimp [bLvl] at hlvl; omega
  | I1 _ =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hc
      rw [← hc, map_punit_zero]; rfl
    exact ⟨eq_zero_mem_DSubIn _ h0, trivial, punit_mem_DSubIn _ (BMod.comp2 f) x.v2⟩
  | I2Init => dsimp [bLvl] at hlvl; omega
  | I2 c =>
    rw [BMod.apply_eq_comps f x]
    have hne : b ≠ c := fun h => hij (congrArg BIdx.I2 h)
    have hbc : b.1 < c.1 := by dsimp [bLvl] at hlvl; have := Fin.val_ne_of_ne hne; omega
    exact ⟨map_DSub_to_DSub_gt (by omega) (BMod.comp0 f) x.v0, trivial,
      map_DSub_to_DSub_gt hbc (BMod.comp2 f) x.v2⟩
  | S0 =>
    rw [BMod.apply_eq_comps f x]
    have h0 : (BMod.comp0 f x.v0).1 = 0 := by
      have hc := congrArg Subtype.val (BMod.comp_comm02 f x.v0)
      change (BMod.comp2 f PUnit.unit).1 = (BMod.comp0 f x.v0).1 at hc
      rw [← hc, map_punit_zero]; rfl
    exact ⟨eq_zero_mem_DSubIn _ h0, trivial, punit_mem_DSubIn _ (BMod.comp2 f) x.v2⟩
  | S1 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial,
      punit_mem_DSubIn _ (BMod.comp2 f) x.v2⟩
  | S2 =>
    rw [BMod.apply_eq_comps f x]
    exact ⟨punit_mem_DSubIn _ (BMod.comp0 f) x.v0, trivial,
      map_DSub_to_DSub_gt b.2 (BMod.comp2 f) x.v2⟩

private lemma BComp_cross_S {k : ℕ} (i j : BIdx k) (hij : i ≠ j)
    (hlvl : bLvl k i ≤ bLvl k j) (f : BComp k j →ₗ[AlgB k] BComp k i) (x : BComp k j)
    (hi : i = .S0 ∨ i = .S1 ∨ i = .S2) : f x ∈ BSub k i := by
  rcases hi with rfl | rfl | rfl
  · cases j with
    | S0 => exact absurd rfl hij
    | S1 => rw [BMod.apply_eq_comps f x]; exact BMod.ext (map_punit_zero _ _) rfl rfl
    | S2 => rw [BMod.apply_eq_comps f x]; exact BMod.ext (map_punit_zero _ _) rfl rfl
    | P0Init | P0 _ | P1 _ | P2 _ | I0 _ | I1Init | I1 _ | I2Init | I2 _ =>
      dsimp [bLvl] at hlvl; omega
  · cases j with
    | S1 => exact absurd rfl hij
    | S0 => rw [BMod.apply_eq_comps f x]; exact BMod.ext rfl (map_punit_zero _ _) rfl
    | S2 => rw [BMod.apply_eq_comps f x]; exact BMod.ext rfl (map_punit_zero _ _) rfl
    | P0Init | P0 _ | P1 _ | P2 _ | I0 _ | I1Init | I1 _ | I2Init | I2 _ =>
      dsimp [bLvl] at hlvl; omega
  · cases j with
    | S2 => exact absurd rfl hij
    | S0 => rw [BMod.apply_eq_comps f x]; exact BMod.ext rfl rfl (map_punit_zero _ _)
    | S1 => rw [BMod.apply_eq_comps f x]; exact BMod.ext rfl rfl (map_punit_zero _ _)
    | P0Init | P0 _ | P1 _ | P2 _ | I0 _ | I1Init | I1 _ | I2Init | I2 _ =>
      dsimp [bLvl] at hlvl; omega

/-- Condition `(dagger)`: every morphism `f : BComp k j → BComp k i` with `j ≠ i` and
`bLvl k i ≤ bLvl k j` lands in `BSub k i`. -/
lemma BComp_cross {k : ℕ} (hk : 1 ≤ k) (i j : BIdx k) (hij : i ≠ j)
    (hlvl : bLvl k i ≤ bLvl k j) (f : BComp k j →ₗ[AlgB k] BComp k i) (x : BComp k j) :
    f x ∈ BSub k i := by
  cases i with
  | P0Init => exact BComp_cross_P0Init hk j hij f x
  | P0 t => exact BComp_cross_P0 t j hij hlvl f x
  | P1 t => exact BComp_cross_P1 t j hij hlvl f x
  | P2 t => exact BComp_cross_P2 t j hij hlvl f x
  | I0 b => exact BComp_cross_I0 b j hij hlvl f x
  | I1Init => exact BComp_cross_I1Init hk j hij hlvl f x
  | I1 b => exact BComp_cross_I1 b j hij hlvl f x
  | I2Init => exact BComp_cross_I2Init hk j hij hlvl f x
  | I2 b => exact BComp_cross_I2 b j hij hlvl f x
  | S0 => exact BComp_cross_S .S0 j hij hlvl f x (Or.inl rfl)
  | S1 => exact BComp_cross_S .S1 j hij hlvl f x (Or.inr (Or.inl rfl))
  | S2 => exact BComp_cross_S .S2 j hij hlvl f x (Or.inr (Or.inr rfl))

lemma B_isGenerator {k : ℕ} (hk : 1 ≤ k) :
    IsGenerator (AlgB k) (ModuleCat.of (AlgB k) ((i : BIdx k) → BComp k i)) := by
  let M := (i : BIdx k) → BComp k i
  let f : (Fin 3 → M) →ₗ[AlgB k] AlgB k :=
    { toFun := fun u =>
        let p0 : ModP0Init k := u 0 .P0Init
        let p1 : ModP1 k ⟨0, hk⟩ := u 1 (.P1 ⟨0, hk⟩)
        let p2 : ModP2 k ⟨0, hk⟩ := u 2 (.P2 ⟨0, hk⟩)
        ⟨⟨p0.v0.1, p0.v1.1, p1.v1.1⟩, ⟨p0.v2.1⟩, p2.v2.1⟩
      map_add' := fun u v => ext' (ext' rfl rfl rfl) (BimodY.ext rfl) rfl
      map_smul' := fun b u => by
        refine ext' (ext' rfl rfl ?_) (BimodY.ext ?_) ?_
        · change 0 + b.s.r * (u 1 (.P1 ⟨0, hk⟩)).v1.1 = b.s.r * (u 1 (.P1 ⟨0, hk⟩)).v1.1
          rw [zero_add]
        · change b.x.val * (u 0 .P0Init).v0.1 + b.r * (u 0 .P0Init).v2.1 =
            (u 0 .P0Init).v0.1 * b.x.val + b.r * (u 0 .P0Init).v2.1
          rw [mul_comm b.x.val]
        · change b.x.val * 0 + b.r * (u 2 (.P2 ⟨0, hk⟩)).v2.1 = b.r * (u 2 (.P2 ⟨0, hk⟩)).v2.1
          rw [mul_zero, zero_add] }
  refine ⟨3, f, fun a => ?_⟩
  let m0 : M := Pi.single (M := BComp k) .P0Init
    ⟨⟨a.s.s, JSub_zero_top _⟩, ⟨a.s.x, DSub_zero_top _⟩, ⟨a.x.val, JSub_zero_top _⟩⟩
  let m1 : M := Pi.single (M := BComp k) (.P1 ⟨0, hk⟩)
    ⟨PUnit.unit, ⟨a.s.r, JSub_zero_top _⟩, PUnit.unit⟩
  let m2 : M := Pi.single (M := BComp k) (.P2 ⟨0, hk⟩)
    ⟨PUnit.unit, PUnit.unit, ⟨a.r, JSub_zero_top _⟩⟩
  refine ⟨fun r => match r with | ⟨0, _⟩ => m0 | ⟨1, _⟩ => m1 | ⟨2, _⟩ => m2, ?_⟩
  refine ext' (ext' ?_ ?_ ?_) (BimodY.ext ?_) ?_
  · change (Pi.single (M := BComp k) .P0Init _ .P0Init).v0.1 = a.s.s; rw [Pi.single_eq_same]
  · change (Pi.single (M := BComp k) .P0Init _ .P0Init).v1.1 = a.s.x; rw [Pi.single_eq_same]
  · change (Pi.single (M := BComp k) (.P1 ⟨0, hk⟩) _ (.P1 ⟨0, hk⟩)).v1.1 = a.s.r; rw [Pi.single_eq_same]
  · change (Pi.single (M := BComp k) .P0Init _ .P0Init).v2.1 = a.x.val; rw [Pi.single_eq_same]
  · change (Pi.single (M := BComp k) (.P2 ⟨0, hk⟩) _ (.P2 ⟨0, hk⟩)).v2.1 = a.r; rw [Pi.single_eq_same]

/-- Constructing `AlgB k`-linear maps into `I0 0`, `I1Init`, `I2Init` from any `ℚ`-linear functional. -/
lemma B_isCogenerator {k : ℕ} (hk : 1 ≤ k) :
    IsCogenerator (AlgB k) (ModuleCat.of (AlgB k) ((i : BIdx k) → BComp k i)) := by
  intro Z _ z hz
  letI : Module ℚ Z := Module.compHom Z (algebraMap ℚ (AlgB k))
  have hZ_tower : ∀ (q : ℚ) (b : AlgB k) (w : Z), (q • b) • w = q • (b • w) := fun q b w => by
    rw [Algebra.smul_def, mul_smul]; rfl
  have hev_sum : BMod.ev0 k + BMod.ev1 k + BMod.ev2 k = (1 : AlgB k) :=
    ext' (ext' (by simp [BMod.ev0, BMod.ev1, BMod.ev2])
      (by simp [BMod.ev0, BMod.ev1, BMod.ev2])
      (by simp [BMod.ev0, BMod.ev1, BMod.ev2]))
      (BimodY.ext (by simp [BMod.ev0, BMod.ev1, BMod.ev2]))
      (by simp [BMod.ev0, BMod.ev1, BMod.ev2])
  have hex_v : BMod.ev0 k • z ≠ 0 ∨ BMod.ev1 k • z ≠ 0 ∨ BMod.ev2 k • z ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    calc z = (1 : AlgB k) • z := (one_smul _ _).symm
      _ = (BMod.ev0 k + BMod.ev1 k + BMod.ev2 k) • z := by rw [hev_sum]
      _ = BMod.ev0 k • z + BMod.ev1 k • z + BMod.ev2 k • z := by rw [add_smul, add_smul]
      _ = 0 := by rw [h.1, h.2.1, h.2.2, add_zero, add_zero]
  -- Helper: build `OddExt k` element representing `r ↦ ℓ(h(r) • w)`
  let mkOdd (ℓ : Z →ₗ[ℚ] ℚ) (h : EvenExt k →ₗ[ℚ] AlgB k) (w : Z) : OddExt k :=
    fun B => extSign B.1ᶜ B.1 * ℓ (h (EvenExt.eb ⟨B.1ᶜ, by
      have hc : B.1.card + B.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
      obtain ⟨a, ha⟩ := B.2; exact ⟨k - a, by omega⟩⟩) • w)
  have hmkOdd_vol : ∀ (ℓ : Z →ₗ[ℚ] ℚ) (h : EvenExt k →ₗ[ℚ] AlgB k) (w : Z) (r : EvenExt k),
      volOdd k (r • mkOdd ℓ h w) = ℓ (h r • w) := fun ℓ h w r => by
    conv_lhs => rw [evenExt_eq_sum_eb r]
    conv_rhs => rw [evenExt_eq_sum_eb r]
    rw [Finset.sum_smul, map_sum, map_sum, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [smul_assoc, map_smul (volOdd k), map_smul h, hZ_tower, map_smul ℓ]
    congr 1
    rw [volOdd_even_eb_smul]
    dsimp only [mkOdd]
    have hcc : A.1ᶜᶜ = A.1 := compl_compl A.1
    have hA_eq : ∀ h : Even A.1ᶜᶜ.card, (⟨A.1ᶜᶜ, h⟩ : EvenSet k) = A := fun _ => Subtype.ext hcc
    rw [hA_eq, hcc, ← mul_assoc, extSign_sq disjoint_compl_right, one_mul]
  -- Helper: build `EvenExt k` element representing `d ↦ ℓ(h(d) • w)`
  let mkEven (ℓ : Z →ₗ[ℚ] ℚ) (h : OddExt k →ₗ[ℚ] AlgB k) (w : Z) : EvenExt k :=
    fun A => extSign A.1 A.1ᶜ * ℓ (h (OddExt.eb ⟨A.1ᶜ, by
      have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
      obtain ⟨a, ha⟩ := A.2; exact ⟨k - a, by omega⟩⟩) • w)
  have hmkEven_vol : ∀ (ℓ : Z →ₗ[ℚ] ℚ) (h : OddExt k →ₗ[ℚ] AlgB k) (w : Z) (d : OddExt k),
      volOdd k (mkEven ℓ h w • d) = ℓ (h d • w) := fun ℓ h w d => by
    conv_lhs => rw [oddExt_eq_sum_eb d]
    conv_rhs => rw [oddExt_eq_sum_eb d]
    rw [smul_sum, map_sum, map_sum, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [smul_comm (mkEven ℓ h w) (d B), map_smul (volOdd k), map_smul h, hZ_tower, map_smul ℓ]
    congr 1
    rw [volOdd_smul_odd_eb]
    dsimp only [mkEven]
    have hcc : B.1ᶜᶜ = B.1 := compl_compl B.1
    have hB_eq : ∀ h : Odd B.1ᶜᶜ.card, (⟨B.1ᶜᶜ, h⟩ : OddSet k) = B := fun _ => Subtype.ext hcc
    rw [hB_eq, hcc, ← mul_assoc, extSign_sq disjoint_compl_left, one_mul]
  let hDiag0 : EvenExt k →ₗ[ℚ] AlgB k :=
    { toFun := BMod.bDiag0,
      map_add' := fun _ _ => ext' (ext' rfl (add_zero 0).symm (add_zero 0).symm)
        (BimodY.ext (add_zero 0).symm) (add_zero 0).symm,
      map_smul' := fun _ _ => ext' (ext' rfl (smul_zero _).symm (smul_zero _).symm)
        (BimodY.ext (smul_zero _).symm) (smul_zero _).symm }
  let hDiag1 : EvenExt k →ₗ[ℚ] AlgB k :=
    { toFun := BMod.bDiag1,
      map_add' := fun _ _ => ext' (ext' (add_zero 0).symm (add_zero 0).symm rfl)
        (BimodY.ext (add_zero 0).symm) (add_zero 0).symm,
      map_smul' := fun _ _ => ext' (ext' (smul_zero _).symm (smul_zero _).symm rfl)
        (BimodY.ext (smul_zero _).symm) (smul_zero _).symm }
  let hDiag2 : EvenExt k →ₗ[ℚ] AlgB k :=
    { toFun := BMod.bDiag2,
      map_add' := fun _ _ => ext' (ext' (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm)
        (BimodY.ext (add_zero 0).symm) rfl,
      map_smul' := fun _ _ => ext' (ext' (smul_zero _).symm (smul_zero _).symm (smul_zero _).symm)
        (BimodY.ext (smul_zero _).symm) rfl }
  let hArr01 : OddExt k →ₗ[ℚ] AlgB k :=
    { toFun := BMod.bArr01,
      map_add' := fun _ _ => ext' (ext' (add_zero 0).symm rfl (add_zero 0).symm)
        (BimodY.ext (add_zero 0).symm) (add_zero 0).symm,
      map_smul' := fun _ _ => ext' (ext' (smul_zero _).symm rfl (smul_zero _).symm)
        (BimodY.ext (smul_zero _).symm) (smul_zero _).symm }
  let hArr02 : EvenExt k →ₗ[ℚ] AlgB k :=
    { toFun := BMod.bArr02,
      map_add' := fun _ _ => ext' (ext' (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm)
        (BimodY.ext rfl) (add_zero 0).symm,
      map_smul' := fun _ _ => ext' (ext' (smul_zero _).symm (smul_zero _).symm (smul_zero _).symm)
        (BimodY.ext rfl) (smul_zero _).symm }
  have hex_func : ∀ w : Z, w ≠ 0 → ∃ ℓ : Z →ₗ[ℚ] ℚ, ℓ w ≠ 0 := fun w hw => by
    let b := Module.Basis.ofVectorSpace ℚ Z
    have hne : b.repr w ≠ 0 := fun h => hw (b.repr.injective (by simpa using h))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
    exact ⟨b.coord i, hi⟩
  rcases hex_v with hv0 | hv1 | hv2
  · obtain ⟨ℓ, hℓ⟩ := hex_func (BMod.ev0 k • z) hv0
    let φ : Z →ₗ[AlgB k] ModI0 k ⟨0, hk⟩ :=
      { toFun := fun w => ⟨⟨mkOdd ℓ hDiag0 w, DSub_zero_top _⟩, PUnit.unit, PUnit.unit⟩
        map_add' := fun w₁ w₂ => BMod.ext (Subtype.ext (oddExt_eq_of_volOdd fun r => by
          change volOdd k (r • mkOdd ℓ hDiag0 (w₁ + w₂)) = volOdd k (r • (mkOdd ℓ hDiag0 w₁ + mkOdd ℓ hDiag0 w₂))
          rw [smul_add, map_add, hmkOdd_vol, hmkOdd_vol, hmkOdd_vol, smul_add, map_add])) rfl rfl
        map_smul' := fun b w => BMod.ext (Subtype.ext (oddExt_eq_of_volOdd fun r => by
          change volOdd k (r • mkOdd ℓ hDiag0 (b • w)) = volOdd k (r • (b.s.s • mkOdd ℓ hDiag0 w))
          rw [hmkOdd_vol, ← mul_smul, ← mul_smul, hmkOdd_vol]
          congr 2
          exact ext' (ext' (by simp [hDiag0, BMod.bDiag0]) (by simp [hDiag0, BMod.bDiag0])
            (by simp [hDiag0, BMod.bDiag0])) (BimodY.ext (by simp [hDiag0, BMod.bDiag0]))
            (by simp [hDiag0, BMod.bDiag0]))) rfl rfl }
    refine ⟨LinearMap.single (AlgB k) (BComp k) (.I0 ⟨0, hk⟩) ∘ₗ φ, fun h0 => hℓ ?_⟩
    have h1 : φ z = 0 := by
      have h' : (LinearMap.single (AlgB k) (BComp k) (.I0 ⟨0, hk⟩) (φ z)) (.I0 ⟨0, hk⟩) = 0 :=
        congrFun h0 (.I0 ⟨0, hk⟩)
      simpa [LinearMap.single_apply] using h'
    have h2 := congrArg (fun u : ModI0 k ⟨0, hk⟩ => volOdd k ((1 : EvenExt k) • u.v0.1)) h1
    change volOdd k ((1 : EvenExt k) • mkOdd ℓ hDiag0 z) = volOdd k ((1 : EvenExt k) • (0 : OddExt k)) at h2
    rw [hmkOdd_vol] at h2
    simpa [hDiag0, BMod.bDiag0, BMod.ev0] using h2
  · obtain ⟨ℓ, hℓ⟩ := hex_func (BMod.ev1 k • z) hv1
    let φ : Z →ₗ[AlgB k] ModI1Init k :=
      { toFun := fun w => ⟨⟨mkEven ℓ hArr01 w, JSub_zero_top _⟩,
          ⟨mkOdd ℓ hDiag1 w, DSub_zero_top _⟩, PUnit.unit⟩
        map_add' := fun w₁ w₂ => BMod.ext
          (Subtype.ext (evenExt_eq_of_volOdd fun d => by
            change volOdd k (mkEven ℓ hArr01 (w₁ + w₂) • d) = volOdd k ((mkEven ℓ hArr01 w₁ + mkEven ℓ hArr01 w₂) • d)
            rw [add_smul, map_add, hmkEven_vol, hmkEven_vol, hmkEven_vol, smul_add, map_add]))
          (Subtype.ext (oddExt_eq_of_volOdd fun r => by
            change volOdd k (r • mkOdd ℓ hDiag1 (w₁ + w₂)) = volOdd k (r • (mkOdd ℓ hDiag1 w₁ + mkOdd ℓ hDiag1 w₂))
            rw [smul_add, map_add, hmkOdd_vol, hmkOdd_vol, hmkOdd_vol, smul_add, map_add])) rfl
        map_smul' := fun b w => BMod.ext
          (Subtype.ext (evenExt_eq_of_volOdd fun d => by
            change volOdd k (mkEven ℓ hArr01 (b • w) • d) = volOdd k ((b.s.s * mkEven ℓ hArr01 w) • d)
            rw [hmkEven_vol, mul_comm b.s.s, mul_smul, hmkEven_vol, ← mul_smul]
            congr 2
            exact ext' (ext' (by simp [hArr01, BMod.bArr01])
              (by change b.s.s • d + (0 : EvenExt k) • b.s.x = b.s.s • d; simp)
              (by simp [hArr01, BMod.bArr01])) (BimodY.ext (by simp [hArr01, BMod.bArr01]))
              (by simp [hArr01, BMod.bArr01])))
          (Subtype.ext (oddExt_eq_of_volOdd fun r => by
            change volOdd k (r • mkOdd ℓ hDiag1 (b • w)) =
              volOdd k (r • (mkEven ℓ hArr01 w • b.s.x + b.s.r • mkOdd ℓ hDiag1 w))
            rw [hmkOdd_vol, ← mul_smul, smul_add, map_add, ← mul_smul, mul_comm r (mkEven ℓ hArr01 w),
              mul_smul (mkEven ℓ hArr01 w) r b.s.x, hmkEven_vol, ← mul_smul, hmkOdd_vol, ← map_add, ← add_smul]
            congr 2
            refine ext' (ext' (by simp [hDiag1, hArr01, BMod.bDiag1, BMod.bArr01]) ?_
              (by simp [hDiag1, hArr01, BMod.bDiag1, BMod.bArr01]))
              (BimodY.ext (by simp [hDiag1, hArr01, BMod.bDiag1, BMod.bArr01]))
              (by simp [hDiag1, hArr01, BMod.bDiag1, BMod.bArr01])
            change MulOpposite.op b.s.s • (0 : OddExt k) + r • b.s.x = r • b.s.x + 0
            rw [smul_zero, zero_add, add_zero])) rfl }
    refine ⟨LinearMap.single (AlgB k) (BComp k) .I1Init ∘ₗ φ, fun h0 => hℓ ?_⟩
    have h1 : φ z = 0 := by
      have h' : (LinearMap.single (AlgB k) (BComp k) .I1Init (φ z)) .I1Init = 0 :=
        congrFun h0 .I1Init
      simpa [LinearMap.single_apply] using h'
    have h2 := congrArg (fun u : ModI1Init k => volOdd k ((1 : EvenExt k) • u.v1.1)) h1
    change volOdd k ((1 : EvenExt k) • mkOdd ℓ hDiag1 z) = volOdd k ((1 : EvenExt k) • (0 : OddExt k)) at h2
    rw [hmkOdd_vol] at h2
    simpa [hDiag1, BMod.bDiag1, BMod.ev1] using h2
  · obtain ⟨ℓ, hℓ⟩ := hex_func (BMod.ev2 k • z) hv2
    let φ : Z →ₗ[AlgB k] ModI2Init k :=
      { toFun := fun w => ⟨⟨mkOdd ℓ hArr02 w, DSub_zero_top _⟩, PUnit.unit,
          ⟨mkOdd ℓ hDiag2 w, DSub_zero_top _⟩⟩
        map_add' := fun w₁ w₂ => BMod.ext
          (Subtype.ext (oddExt_eq_of_volOdd fun r => by
            change volOdd k (r • mkOdd ℓ hArr02 (w₁ + w₂)) = volOdd k (r • (mkOdd ℓ hArr02 w₁ + mkOdd ℓ hArr02 w₂))
            rw [smul_add, map_add, hmkOdd_vol, hmkOdd_vol, hmkOdd_vol, smul_add, map_add])) rfl
          (Subtype.ext (oddExt_eq_of_volOdd fun r => by
            change volOdd k (r • mkOdd ℓ hDiag2 (w₁ + w₂)) = volOdd k (r • (mkOdd ℓ hDiag2 w₁ + mkOdd ℓ hDiag2 w₂))
            rw [smul_add, map_add, hmkOdd_vol, hmkOdd_vol, hmkOdd_vol, smul_add, map_add]))
        map_smul' := fun b w => BMod.ext
          (Subtype.ext (oddExt_eq_of_volOdd fun r => by
            change volOdd k (r • mkOdd ℓ hArr02 (b • w)) = volOdd k (r • (b.s.s • mkOdd ℓ hArr02 w))
            rw [hmkOdd_vol, ← mul_smul, ← mul_smul, hmkOdd_vol]
            congr 2
            refine ext' (ext' (by simp [hArr02, BMod.bArr02]) (by simp [hArr02, BMod.bArr02])
              (by simp [hArr02, BMod.bArr02])) (BimodY.ext ?_) (by simp [hArr02, BMod.bArr02])
            change b.s.s * r + 0 * b.x.val = r * b.s.s
            rw [zero_mul, add_zero, mul_comm])) rfl
          (Subtype.ext (oddExt_eq_of_volOdd fun r => by
            change volOdd k (r • mkOdd ℓ hDiag2 (b • w)) =
              volOdd k (r • (b.x.val • mkOdd ℓ hArr02 w + b.r • mkOdd ℓ hDiag2 w))
            rw [hmkOdd_vol, ← mul_smul, smul_add, map_add, ← mul_smul, hmkOdd_vol, ← mul_smul,
              hmkOdd_vol, ← map_add, ← add_smul]
            congr 2
            refine ext' (ext' (by simp [hDiag2, hArr02, BMod.bDiag2, BMod.bArr02])
              (by simp [hDiag2, hArr02, BMod.bDiag2, BMod.bArr02])
              (by simp [hDiag2, hArr02, BMod.bDiag2, BMod.bArr02])) (BimodY.ext ?_)
              (by simp [hDiag2, hArr02, BMod.bDiag2, BMod.bArr02])
            change b.s.s * 0 + r * b.x.val = r * b.x.val + 0
            simp)) }
    refine ⟨LinearMap.single (AlgB k) (BComp k) .I2Init ∘ₗ φ, fun h0 => hℓ ?_⟩
    have h1 : φ z = 0 := by
      have h' : (LinearMap.single (AlgB k) (BComp k) .I2Init (φ z)) .I2Init = 0 :=
        congrFun h0 .I2Init
      simpa [LinearMap.single_apply] using h'
    have h2 := congrArg (fun u : ModI2Init k => volOdd k ((1 : EvenExt k) • u.v2.1)) h1
    change volOdd k ((1 : EvenExt k) • mkOdd ℓ hDiag2 z) = volOdd k ((1 : EvenExt k) • (0 : OddExt k)) at h2
    rw [hmkOdd_vol] at h2
    simpa [hDiag2, BMod.bDiag2, BMod.ev2] using h2

/-- Main upper bound: for every `k ≥ 1`, `RepDimLE (AlgB k) (k + 3)`. -/
theorem repDimLE_algB {k : ℕ} (hk : 1 ≤ k) : RepDimLE (AlgB k) (k + 3) := by
  let M : ModuleCat.{0} (AlgB k) := ModuleCat.of (AlgB k) ((i : BIdx k) → BComp k i)
  have hfinQ : Module.Finite ℚ ((i : BIdx k) → BComp k i) := inferInstance
  have hfinB : Module.Finite (AlgB k) M := Module.Finite.of_restrictScalars_finite ℚ (AlgB k) _
  refine ⟨M, hfinB, B_isGenerator hk, B_isCogenerator hk, ?_⟩
  exact glDimLE_of_stratified (BComp k) (bLvl k) (k + 2) (bLvl_le k) (BSub k)
    (BSub_inAdd hk) (BComp_end_scalar hk) BComp_end_nilp (BComp_cross hk)
    (BComp_noniso hk) (BSub_ne_top hk)

end UpperBound

end PartUpperProofs

section PartLowerCorner

namespace LowerBound

open CategoryTheory Helper3 Helper8 Helper8.Tri ExtData PairDef UpperBound OMA.S_mo_264844 Finset BigOperators

/-- Resolution of `Z` of length `m` by modules in `InAdd N`. -/
def NRes {E : Type} [Ring E] (N : ModuleCat.{0} E) : ℕ → ModuleCat.{0} E → Prop
  | 0, Z => InAdd N Z
  | m + 1, Z => ∃ (P K : ModuleCat.{0} E) (f : K ⟶ P) (g : P ⟶ Z) (h : f ≫ g = 0),
      InAdd N P ∧ (ShortComplex.mk f g h).ShortExact ∧ NRes N m K

lemma ext_comp_zero_of_inAdd {E : Type} [Ring E] {N P A B : ModuleCat.{0} E}
    (hP : InAdd N P) {α : Abelian.Ext.{0} A B 1}
    (hkill : ∀ x : Abelian.Ext.{0} N A 0, x.comp α (zero_add 1) = 0)
    (y : Abelian.Ext.{0} P A 0) : y.comp α (zero_add 1) = 0 := by
  obtain ⟨r, ι, π, hπι⟩ := hP
  let ιcat : P ⟶ ModuleCat.of E (Fin r → N) := ModuleCat.ofHom ι
  let πcat : ModuleCat.of E (Fin r → N) ⟶ P := ModuleCat.ofHom π
  have hcomp : ιcat ≫ πcat = 𝟙 P := by ext x; exact LinearMap.congr_fun hπι x
  have hdecomp : 𝟙 (ModuleCat.of E (Fin r → N)) =
      ∑ j : Fin r, ModuleCat.ofHom (LinearMap.proj j : (Fin r → N) →ₗ[E] N) ≫
        ModuleCat.ofHom (LinearMap.single E (fun _ : Fin r => N) j) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun u => ?_
    simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    change u = ∑ j : Fin r, Pi.single j (u j)
    exact (Finset.univ_sum_single u).symm
  have hmk0_sum : ∀ {X Y : ModuleCat.{0} E} {α : Type} (s : Finset α) (f : α → (X ⟶ Y)),
      Abelian.Ext.mk₀ (∑ j ∈ s, f j) = ∑ j ∈ s, Abelian.Ext.mk₀ (f j) := fun s f => by
    change Abelian.Ext.addEquiv₀.symm (∑ j ∈ s, f j) = ∑ j ∈ s, Abelian.Ext.addEquiv₀.symm (f j)
    exact map_sum Abelian.Ext.addEquiv₀.symm f s
  have hsum : y = ∑ j : Fin r,
      (Abelian.Ext.mk₀ (ιcat ≫ ModuleCat.ofHom (LinearMap.proj j : (Fin r → N) →ₗ[E] N))).comp
        ((Abelian.Ext.mk₀ (ModuleCat.ofHom (LinearMap.single E (fun _ : Fin r => N) j) ≫ πcat)).comp
          y (zero_add 0)) (zero_add 0) := by
    have h1 : y = (Abelian.Ext.mk₀ (ιcat ≫ 𝟙 (ModuleCat.of E (Fin r → N)) ≫ πcat)).comp y (zero_add 0) := by
      rw [Category.id_comp, hcomp, Abelian.Ext.mk₀_id_comp]
    conv_lhs => rw [h1, hdecomp]
    rw [Preadditive.sum_comp, Preadditive.comp_sum, hmk0_sum, Abelian.Ext.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Abelian.Ext.comp_assoc _ _ y (zero_add 0) (zero_add 0) (zero_add 0),
      Abelian.Ext.mk₀_comp_mk₀, Category.assoc, Category.assoc]
  rw [hsum, Abelian.Ext.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Abelian.Ext.comp_assoc _ _ α (zero_add 0) (zero_add 1) (zero_add 1),
    hkill _, Abelian.Ext.comp_zero]

/-- Clean inductive chain of `n` ghosts `α_0 ∘ ... ∘ α_{n-1}` in `Ext^n(A 0, A n)`. -/
noncomputable def extChain {E : Type} [Ring E] :
    ∀ (n : ℕ) (A : Fin (n + 1) → ModuleCat.{0} E)
      (_ : ∀ j : Fin n, Abelian.Ext.{0} (A j.castSucc) (A j.succ) 1),
      Abelian.Ext.{0} (A 0) (A (Fin.last n)) n
  | 0, A, _ => Abelian.Ext.mk₀ (𝟙 (A 0))
  | n + 1, A, α =>
      (α 0).comp (extChain n (fun i => A i.succ) (fun j => α j.succ)) (by omega)

lemma extChain_snoc {E : Type} [Ring E] :
    ∀ (n : ℕ) (A : Fin (n + 2) → ModuleCat.{0} E)
      (α : ∀ j : Fin (n + 1), Abelian.Ext.{0} (A j.castSucc) (A j.succ) 1),
      extChain (n + 1) A α =
        (extChain n (fun i => A i.castSucc) (fun j => α j.castSucc)).comp (α (Fin.last n)) rfl
  | 0, A, α => by
    change (α 0).comp (Abelian.Ext.mk₀ (𝟙 (A (0 : Fin 1).succ))) (add_zero 1) =
      (Abelian.Ext.mk₀ (𝟙 (A (0 : Fin 1).castSucc))).comp (α 0) (zero_add 1)
    rw [Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp]
  | n + 1, A, α => by
    have ih := extChain_snoc n (fun i => A i.succ) (fun j => α j.succ)
    change (α 0).comp (extChain (n + 1) (fun i => A i.succ) (fun j => α j.succ)) (by omega) =
      ((α 0).comp (extChain n (fun i => A i.succ.castSucc) (fun j => α j.succ.castSucc)) (by omega)).comp
        (α (Fin.last (n + 1))) rfl
    rw [ih]
    symm
    exact Abelian.Ext.comp_assoc (α 0)
      (extChain n (fun i => A i.castSucc.succ) (fun j => α j.castSucc.succ))
      (α (Fin.last n).succ) (by omega) (by omega) (by omega)

lemma ghost_chain_zero {E : Type} [Ring E] {N : ModuleCat.{0} E} :
    ∀ (m : ℕ) (Z : ModuleCat.{0} E), NRes N m Z →
    ∀ (A : Fin (m + 2) → ModuleCat.{0} E)
      (α : ∀ j : Fin (m + 1), Abelian.Ext.{0} (A j.castSucc) (A j.succ) 1),
      (∀ (j : Fin (m + 1)) (y : Abelian.Ext.{0} N (A j.castSucc) 0),
        y.comp (α j) (zero_add 1) = 0) →
    ∀ (x : Abelian.Ext.{0} Z (A 0) 0),
      x.comp (extChain (m + 1) A α) (zero_add (m + 1)) = 0 := by
  intro m
  induction m with
  | zero =>
    intro Z hZ A α hkill x
    change x.comp ((α 0).comp (Abelian.Ext.mk₀ (𝟙 (A 1))) (by omega)) (zero_add 1) = 0
    have h0 : x.comp (α 0) (zero_add 1) = 0 := ext_comp_zero_of_inAdd hZ (hkill 0) x
    rw [← Abelian.Ext.comp_assoc x (α 0) (Abelian.Ext.mk₀ (𝟙 (A 1))) (zero_add 1) (by omega) (zero_add 1),
      h0, Abelian.Ext.zero_comp]
  | succ m ih =>
    intro Z hZ A α hkill x
    obtain ⟨P, K, f, g, hfg, hP, hS, hK⟩ := hZ
    have hx' : (Abelian.Ext.mk₀ g).comp (x.comp (α 0) (zero_add 1)) (zero_add 1) = 0 := by
      rw [← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ g) x (α 0) (zero_add 0) (zero_add 1) (zero_add 1)]
      exact ext_comp_zero_of_inAdd hP (hkill 0) _
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS (A 1) (x.comp (α 0) (zero_add 1))
      hx' (n₀ := 0) rfl
    have hy_tail : y.comp (extChain (m + 1) (fun i => A i.succ) (fun j => α j.succ))
        (zero_add (m + 1)) = 0 :=
      ih K hK (fun i => A i.succ) (fun j => α j.succ) (fun j => hkill j.succ) y
    let α0 : Abelian.Ext.{0} (A 0) (A 1) 1 := α 0
    let tail := extChain (m + 1) (fun i => A i.succ) (fun j => α j.succ)
    have hstep : x.comp (α0.comp tail (by omega)) (zero_add (m + 2)) = 0 := by
      rw [← Abelian.Ext.comp_assoc x α0 tail (zero_add 1) (by omega) (by omega)]
      change (x.comp (α 0) (zero_add 1)).comp tail (by omega) = 0
      have h12 : 1 + (m + 1) = m + 2 := by omega
      have e1 : (x.comp (α 0) (zero_add 1)).comp tail h12 =
          (hS.extClass.comp y (add_zero 1)).comp tail h12 :=
        congrArg (fun t => Abelian.Ext.comp t tail h12) hy.symm
      have e2 := Abelian.Ext.comp_assoc hS.extClass y tail (add_zero 1) (zero_add (m + 1))
        (show 1 + 0 + (m + 1) = m + 2 by omega)
      have e3 : hS.extClass.comp (y.comp tail (zero_add (m + 1))) h12 =
          hS.extClass.comp (0 : Abelian.Ext.{0} K _ (m + 1)) h12 :=
        congrArg (fun t => Abelian.Ext.comp hS.extClass t h12) hy_tail
      exact e1.trans (e2.trans (e3.trans (Abelian.Ext.comp_zero _ _ _ _ _)))
    exact hstep

lemma ghost_chain_zero_of_le {E : Type} [Ring E] {N Z : ModuleCat.{0} E} {m d : ℕ}
    (hmd : m + 1 ≤ d) (hZ : NRes N m Z)
    (A : Fin (d + 1) → ModuleCat.{0} E)
    (α : ∀ j : Fin d, Abelian.Ext.{0} (A j.castSucc) (A j.succ) 1)
    (hkill : ∀ (j : Fin d) (y : Abelian.Ext.{0} N (A j.castSucc) 0),
      y.comp (α j) (zero_add 1) = 0)
    (hA0 : Z = A 0) :
    extChain d A α = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases heq : m + 1 = d + 1
    · have hmd' : m = d := by omega
      subst hmd'; subst hA0
      have h0 := ghost_chain_zero m (A 0) hZ A α hkill (Abelian.Ext.mk₀ (𝟙 (A 0)))
      rwa [Abelian.Ext.mk₀_id_comp] at h0
    · have hle : m + 1 ≤ d := by omega
      rw [extChain_snoc d A α]
      have hprev : extChain d (fun i => A i.castSucc) (fun j => α j.castSucc) = 0 :=
        ih hle (fun i => A i.castSucc) (fun j => α j.castSucc) (fun j => hkill j.castSucc) hA0
      rw [hprev, Abelian.Ext.zero_comp]; rfl

/-- Morita invariance of `GlDimLE` for finite powers `Fin (s + 1) → M`. -/
lemma glDimLE_end_fin_pow {A : Type} [Ring A] (M : Type) [AddCommGroup M] [Module A M]
    (s d : ℕ) (h : GlDimLE (Module.End A M) d) :
    GlDimLE (Module.End A (Fin (s + 1) → M)) d := by
  let E := Module.End A M
  let E' := Module.End A (Fin (s + 1) → M)
  let incl (j : Fin (s + 1)) : M →ₗ[A] (Fin (s + 1) → M) := LinearMap.single A (fun _ => M) j
  let proj (j : Fin (s + 1)) : (Fin (s + 1) → M) →ₗ[A] M := LinearMap.proj j
  let mat (i j : Fin (s + 1)) (a : E) : E' := incl i ∘ₗ a ∘ₗ proj j
  let e0 : E' := mat 0 0 1
  -- Exact functor `F : Mod E' → Mod E` sending `W` to `e0 • W`
  let Fobj (W : Type) [AddCommGroup W] [Module E' W] : Type := { w : W // e0 • w = w }
  letI Fadd (W : Type) [AddCommGroup W] [Module E' W] : AddCommGroup (Fobj W) :=
    { add := fun x y => ⟨x.1 + y.1, by rw [smul_add, x.2, y.2]⟩
      zero := ⟨0, smul_zero _⟩
      neg := fun x => ⟨-x.1, by rw [smul_neg, x.2]⟩
      sub := fun x y => ⟨x.1 - y.1, by rw [smul_sub, x.2, y.2]⟩
      nsmul := fun n x => ⟨n • x.1, by rw [smul_comm, x.2]⟩
      zsmul := fun n x => ⟨n • x.1, by rw [smul_comm, x.2]⟩
      add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _)
      sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => Subtype.ext (zero_nsmul _)
      nsmul_succ := fun _ _ => Subtype.ext (succ_nsmul _ _)
      zsmul_zero' := fun _ => Subtype.ext (zero_zsmul _)
      zsmul_succ' := fun n a => Subtype.ext (by
        change ((n.succ : ℕ) : ℤ) • a.1 = ((n : ℕ) : ℤ) • a.1 + a.1; rw [Nat.cast_succ, add_zsmul, one_zsmul])
      zsmul_neg' := fun n a => Subtype.ext (by
        change (Int.negSucc n : ℤ) • a.1 = -(((n.succ : ℕ) : ℤ) • a.1); rw [negSucc_zsmul, natCast_zsmul]) }
  have hmat_mul : ∀ i j k l a b, mat i j a * mat k l b = if j = k then mat i l (a * b) else 0 := by
    intro i j k l a b
    refine LinearMap.ext fun u => ?_
    change incl i (a (proj j (incl k (b (proj l u))))) = _
    by_cases hjk : j = k
    · subst hjk; simp [mat, incl, proj, Pi.single_eq_same]; rfl
    · simp [mat, incl, proj, hjk, Pi.single_eq_of_ne hjk]
  have he0_mat : ∀ a : E, e0 * mat 0 0 a = mat 0 0 a := fun a => by
    rw [show e0 = mat 0 0 1 from rfl, hmat_mul, if_pos rfl, one_mul]
  letI Fmod (W : Type) [AddCommGroup W] [Module E' W] : Module E (Fobj W) :=
    { smul := fun a x => ⟨mat 0 0 a • x.1, by rw [← mul_smul, he0_mat]⟩
      one_smul := fun x => Subtype.ext x.2
      mul_smul := fun a b x => Subtype.ext (by
        change mat 0 0 (a * b) • x.1 = mat 0 0 a • (mat 0 0 b • x.1)
        rw [← mul_smul, hmat_mul, if_pos rfl])
      smul_zero := fun a => Subtype.ext (smul_zero _)
      smul_add := fun a x y => Subtype.ext (smul_add _ _ _)
      add_smul := fun a b x => Subtype.ext (by
        have hadd : mat 0 0 (a + b) = mat 0 0 a + mat 0 0 b := LinearMap.ext fun u => by
          change incl 0 ((a + b) (proj 0 u)) = incl 0 (a (proj 0 u)) + incl 0 (b (proj 0 u))
          rw [LinearMap.add_apply, map_add]
        change mat 0 0 (a + b) • x.1 = mat 0 0 a • x.1 + mat 0 0 b • x.1
        rw [hadd, add_smul])
      zero_smul := fun x => Subtype.ext (by
        have hz : mat 0 0 0 = 0 := LinearMap.ext fun u => by simp [mat]
        change mat 0 0 0 • x.1 = 0; rw [hz, zero_smul]) }
  -- Exact functor `G : Mod E → Mod E'` sending `V` to `Fin (s + 1) → V`
  letI Gmod (V : Type) [AddCommGroup V] [Module E V] : Module E' (Fin (s + 1) → V) :=
    { smul := fun φ v i => ∑ j : Fin (s + 1), (proj i ∘ₗ φ ∘ₗ incl j) • v j
      one_smul := fun v => funext fun i => by
        change ∑ j : Fin (s + 1), (proj i ∘ₗ (1 : E') ∘ₗ incl j) • v j = v i
        rw [Finset.sum_eq_single i]
        · have h1 : proj i ∘ₗ (1 : E') ∘ₗ incl i = (1 : E) := LinearMap.ext fun m => by
            simp [proj, incl]
          rw [h1, one_smul]
        · intro j _ hji
          have h0 : proj i ∘ₗ (1 : E') ∘ₗ incl j = (0 : E) := LinearMap.ext fun m => by
            simp [proj, incl, Pi.single_eq_of_ne (Ne.symm hji)]
          rw [h0, zero_smul]
        · intro h; exact absurd (Finset.mem_univ i) h
      mul_smul := fun φ ψ v => funext fun i => by
        have hdecomp : ∀ u : Fin (s + 1) → M, ∑ k : Fin (s + 1), incl k (proj k u) = u := fun u =>
          Finset.univ_sum_single u
        change ∑ j : Fin (s + 1), (proj i ∘ₗ (φ * ψ) ∘ₗ incl j) • v j =
          ∑ k : Fin (s + 1), (proj i ∘ₗ φ ∘ₗ incl k) • ∑ j : Fin (s + 1), (proj k ∘ₗ ψ ∘ₗ incl j) • v j
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul_sc : ∀ k : Fin (s + 1),
            (proj i ∘ₗ φ ∘ₗ incl k) • (proj k ∘ₗ ψ ∘ₗ incl j) • v j =
              ((proj i ∘ₗ φ ∘ₗ incl k) * (proj k ∘ₗ ψ ∘ₗ incl j)) • v j := fun k => (mul_smul _ _ _).symm
        simp_rw [hmul_sc, ← Finset.sum_smul]
        congr 1
        refine LinearMap.ext fun m => ?_
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, Module.End.mul_apply]
        change proj i (φ (ψ (incl j m))) = ∑ k, proj i (φ (incl k (proj k (ψ (incl j m)))))
        rw [← map_sum, ← map_sum, hdecomp]
      smul_zero := fun φ => funext fun i => Finset.sum_eq_zero fun j _ => smul_zero _
      smul_add := fun φ v w => funext fun i => by
        change ∑ j : Fin (s + 1), (proj i ∘ₗ φ ∘ₗ incl j) • (v j + w j) =
          (∑ j : Fin (s + 1), (proj i ∘ₗ φ ∘ₗ incl j) • v j) + ∑ j : Fin (s + 1), (proj i ∘ₗ φ ∘ₗ incl j) • w j
        simp only [smul_add, Finset.sum_add_distrib]
      add_smul := fun φ ψ v => funext fun i => by
        change ∑ j : Fin (s + 1), (proj i ∘ₗ (φ + ψ) ∘ₗ incl j) • v j =
          (∑ j : Fin (s + 1), (proj i ∘ₗ φ ∘ₗ incl j) • v j) + ∑ j : Fin (s + 1), (proj i ∘ₗ ψ ∘ₗ incl j) • v j
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : proj i ∘ₗ (φ + ψ) ∘ₗ incl j = (proj i ∘ₗ φ ∘ₗ incl j) + (proj i ∘ₗ ψ ∘ₗ incl j) :=
          LinearMap.ext fun m => by
            change proj i ((φ + ψ) (incl j m)) = proj i (φ (incl j m)) + proj i (ψ (incl j m))
            rw [LinearMap.add_apply, map_add]
        rw [this, add_smul]
      zero_smul := fun v => funext fun i => Finset.sum_eq_zero fun j _ => by
        have : proj i ∘ₗ (0 : E') ∘ₗ incl j = 0 := LinearMap.ext fun m => by simp
        rw [this, zero_smul] }
  -- Natural isomorphism `G(F(W)) ≃ₗ[E'] W`
  have hGF : ∀ (W : Type) [AddCommGroup W] [Module E' W],
      letI := Fadd W; letI := Fmod W; letI := Gmod (Fobj W)
      Nonempty ((Fin (s + 1) → Fobj W) ≃ₗ[E'] W) := fun W _ _ => by
    letI := Fadd W; letI := Fmod W; letI := Gmod (Fobj W)
    have hsum1 : ∑ i : Fin (s + 1), mat i i 1 = (1 : E') := LinearMap.ext fun u => by
      rw [LinearMap.sum_apply]
      exact Finset.univ_sum_single u
    refine ⟨{ toFun := fun v => ∑ i : Fin (s + 1), mat i 0 1 • (v i).1
              invFun := fun w i => ⟨mat 0 i 1 • w, by
                rw [← mul_smul, show e0 = mat 0 0 1 from rfl, hmat_mul, if_pos rfl, one_mul]⟩
              left_inv := fun v => funext fun i => Subtype.ext (by
                change mat 0 i 1 • (∑ j : Fin (s + 1), mat j 0 1 • (v j).1) = (v i).1
                rw [smul_sum, Finset.sum_eq_single i]
                · rw [← mul_smul, hmat_mul, if_pos rfl, one_mul]; exact (v i).2
                · intro j _ hji; rw [← mul_smul, hmat_mul, if_neg (Ne.symm hji), zero_smul]
                · intro h; exact absurd (Finset.mem_univ i) h)
              right_inv := fun w => by
                have h1 : ∀ i, mat i 0 1 • (mat 0 i 1 • w) = mat i i 1 • w := fun i => by
                  rw [← mul_smul, hmat_mul, if_pos rfl, one_mul]
                change ∑ i : Fin (s + 1), mat i 0 1 • (mat 0 i 1 • w) = w
                simp only [h1, ← Finset.sum_smul, hsum1, one_smul]
              map_add' := fun v₁ v₂ => by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => smul_add _ _ _
              map_smul' := fun φ v => by
                simp only [RingHom.id_apply]
                have hv_smul : ∀ i, ((φ • v) i).1 =
                    ∑ j : Fin (s + 1), mat 0 0 (proj i ∘ₗ φ ∘ₗ incl j) • (v j).1 := fun i => by
                  change (∑ j : Fin (s + 1), (proj i ∘ₗ φ ∘ₗ incl j) • v j).1 = _
                  have hval : ∀ (t : Finset (Fin (s + 1))) (g : Fin (s + 1) → Fobj W),
                      (∑ j ∈ t, g j).1 = ∑ j ∈ t, (g j).1 := fun t g => by
                    induction t using Finset.cons_induction with
                    | empty => rfl
                    | cons a t ha ih =>
                      rw [Finset.sum_cons, Finset.sum_cons]
                      exact congrArg (fun x => (g a).1 + x) ih
                  rw [hval]; rfl
                simp_rw [hv_smul]
                rw [smul_sum]
                have h1 : ∀ j, φ • (mat j 0 1 • (v j).1) =
                    ∑ i, mat i 0 1 • (mat 0 0 (proj i ∘ₗ φ ∘ₗ incl j) • (v j).1) := fun j => by
                  have heq : φ * mat j 0 1 = ∑ i, mat i 0 1 * mat 0 0 (proj i ∘ₗ φ ∘ₗ incl j) := by
                    refine LinearMap.ext fun u => ?_
                    refine Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm
                    change φ (incl j (proj 0 u)) = ∑ i, incl i (proj i (φ (incl j (proj 0 (incl 0 (proj 0 u))))))
                    have h00 : proj 0 (incl 0 (proj 0 u)) = proj 0 u := by simp [proj, incl]
                    simp only [h00]
                    exact (Finset.univ_sum_single (φ (incl j (proj 0 u)))).symm
                  rw [← mul_smul, heq, Finset.sum_smul]
                  refine Finset.sum_congr rfl fun i _ => mul_smul _ _ _
                simp only [h1]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => smul_sum }⟩
  -- G preserves projectives and exactness, hence preserves `HasProjectiveDimensionLT`
  have hG_proj : ∀ (P : Type) [AddCommGroup P] [Module E P],
      letI := Gmod P
      Module.Projective E P → Module.Projective E' (Fin (s + 1) → P) := by
    intro P _ _ hP
    letI := Gmod P
    letI := Gmod E
    let ιE' : (Fin (s + 1) → E) →ₗ[E'] E' :=
      { toFun := fun v => ∑ i, mat i 0 (v i)
        map_add' := fun v₁ v₂ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => LinearMap.ext fun u => by
            change incl i ((v₁ i + v₂ i) (proj 0 u)) = incl i (v₁ i (proj 0 u)) + incl i (v₂ i (proj 0 u))
            rw [LinearMap.add_apply, map_add]
        map_smul' := fun φ v => by
          refine LinearMap.ext fun u => ?_
          change (∑ i, mat i 0 ((φ • v) i)) u = φ ((∑ j, mat j 0 (v j)) u)
          rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
          have h1 : ∀ i, mat i 0 ((φ • v) i) u =
              ∑ j, incl i (proj i (φ (incl j (v j (proj 0 u))))) := fun i => by
            change incl i ((∑ j, (proj i ∘ₗ φ ∘ₗ incl j) * v j) (proj 0 u)) = _
            simp only [LinearMap.sum_apply, map_sum]; rfl
          simp only [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.univ_sum_single _ }
    let πE' : E' →ₗ[E'] (Fin (s + 1) → E) :=
      { toFun := fun φ i => proj i ∘ₗ φ ∘ₗ incl 0
        map_add' := fun φ ψ => funext fun i => LinearMap.ext fun m => by
          change proj i ((φ + ψ) (incl 0 m)) = proj i (φ (incl 0 m)) + proj i (ψ (incl 0 m))
          rw [LinearMap.add_apply, map_add]
        map_smul' := fun φ ψ => funext fun i => LinearMap.ext fun m => by
          simp only [RingHom.id_apply]
          change proj i (φ (ψ (incl 0 m))) = (∑ j, (proj i ∘ₗ φ ∘ₗ incl j) * (proj j ∘ₗ ψ ∘ₗ incl 0)) m
          rw [LinearMap.sum_apply]
          change proj i (φ (ψ (incl 0 m))) = ∑ j, proj i (φ (incl j (proj j (ψ (incl 0 m)))))
          rw [← map_sum, ← map_sum]
          exact congrArg (fun z => proj i (φ z)) (Finset.univ_sum_single (ψ (incl 0 m))).symm }
    have hπE'_ιE' : πE' ∘ₗ ιE' = LinearMap.id := LinearMap.ext fun v => funext fun i => LinearMap.ext fun m => by
      change proj i ((∑ j, mat j 0 (v j)) (incl 0 m)) = v i m
      rw [LinearMap.sum_apply, map_sum]
      rw [Finset.sum_eq_single i]
      · simp [mat, proj, incl]
      · intro j _ hji
        change proj i (incl j (v j (proj 0 (incl 0 m)))) = 0
        simp [proj, incl, Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact absurd (Finset.mem_univ i) h
    obtain ⟨I, ιP, πP, hπP⟩ : ∃ (I : Type) (ιP : P →ₗ[E] (I →₀ E)) (πP : (I →₀ E) →ₗ[E] P),
        πP ∘ₗ ιP = LinearMap.id := by
      let πP : (P →₀ E) →ₗ[E] P := Finsupp.linearCombination E id
      have hsurj : Function.Surjective πP := fun p => ⟨Finsupp.single p 1, by simp [πP]⟩
      obtain ⟨ιP, hιP⟩ := Module.projective_lifting_property πP LinearMap.id hsurj
      exact ⟨P, ιP, πP, hιP⟩
    letI := Gmod (I →₀ E)
    let Gmap {X Y : Type} [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module E Y]
        (f : X →ₗ[E] Y) :
        letI := Gmod X; letI := Gmod Y
        (Fin (s + 1) → X) →ₗ[E'] (Fin (s + 1) → Y) :=
      letI := Gmod X; letI := Gmod Y
      { toFun := fun v i => f (v i)
        map_add' := fun _ _ => funext fun _ => map_add f _ _
        map_smul' := fun φ v => funext fun i => by
          change f (∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • v j) = ∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • f (v j)
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul f _ _ }
    have hsplit : Module.Projective E' (Fin (s + 1) → (I →₀ E)) := by
      let eI : (Fin (s + 1) → (I →₀ E)) ≃ₗ[E'] (I →₀ (Fin (s + 1) → E)) :=
        { toFun := fun v => ∑ i : Fin (s + 1),
            Finsupp.mapRange.linearMap (LinearMap.single E (fun _ => E) i) (v i)
          invFun := fun g i =>
            Finsupp.mapRange.linearMap (LinearMap.proj i : (Fin (s + 1) → E) →ₗ[E] E) g
          left_inv := fun v => funext fun i => Finsupp.ext fun a => by
            simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.proj_apply,
              Finsupp.finsetSum_apply, LinearMap.single_apply]
            rw [Finset.sum_apply, Finset.sum_eq_single i]
            · exact Pi.single_eq_same i _
            · intro j _ hji; exact Pi.single_eq_of_ne (Ne.symm hji) _
            · intro h; exact absurd (Finset.mem_univ i) h
          right_inv := fun g => Finsupp.ext fun a => funext fun i => by
            simp only [Finsupp.finsetSum_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
              LinearMap.single_apply, LinearMap.proj_apply]
            rw [Finset.sum_apply, Finset.sum_eq_single i]
            · exact Pi.single_eq_same i _
            · intro j _ hji; exact Pi.single_eq_of_ne (Ne.symm hji) _
            · intro h; exact absurd (Finset.mem_univ i) h
          map_add' := fun v w => by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => map_add _ _ _
          map_smul' := fun φ v => Finsupp.ext fun a => funext fun i => by
            simp only [Finsupp.finsetSum_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
              LinearMap.single_apply, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]
            rw [Finset.sum_apply, Finset.sum_eq_single i]
            · rw [Pi.single_eq_same]
              change (∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • v j) a =
                ∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • (∑ k, Pi.single (M := fun _ => E) k (v k a)) j
              rw [Finsupp.finsetSum_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_apply, Finset.sum_eq_single j]
              · rw [Pi.single_eq_same]; rfl
              · intro k _ hkj; rw [Pi.single_eq_of_ne (Ne.symm hkj)]
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro j _ hji; rw [Pi.single_eq_of_ne (Ne.symm hji)]
            · intro h; exact absurd (Finset.mem_univ i) h }
      have hproj_fs : Module.Projective E' (I →₀ (Fin (s + 1) → E)) :=
        Module.Projective.of_split (Finsupp.mapRange.linearMap ιE') (Finsupp.mapRange.linearMap πE')
          (LinearMap.ext fun g => Finsupp.ext fun a => LinearMap.congr_fun hπE'_ιE' (g a))
      exact Module.Projective.of_equiv eI.symm
    exact Module.Projective.of_split (Gmap ιP) (Gmap πP)
      (LinearMap.ext fun v => funext fun i => LinearMap.congr_fun hπP (v i))
  -- Induction on n: `HasProjectiveDimensionLT V (n+1) → HasProjectiveDimensionLT (Fin (s+1) → V) (n+1)`
  have hG_pd : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module E V],
      letI := Gmod V
      HasProjectiveDimensionLT (ModuleCat.of E V) (n + 1) →
      HasProjectiveDimensionLT (ModuleCat.of E' (Fin (s + 1) → V)) (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro V _ _ hV
      letI := Gmod V
      have h1 : Projective (ModuleCat.of E V) := projective_iff_hasProjectiveDimensionLT_one.2 hV
      have h2 : Module.Projective E V := (IsProjective.iff_projective _).2 h1
      have h3 : Projective (ModuleCat.of E' (Fin (s + 1) → V)) :=
        (IsProjective.iff_projective _).1 (hG_proj V h2)
      exact inferInstanceAs (HasProjectiveDimensionLT _ 1)
    | succ n ih =>
      intro V _ _ hV
      letI := Gmod V
      let π : (V →₀ E) →ₗ[E] V := Finsupp.linearCombination E id
      have hsurj : Function.Surjective π := fun v => ⟨Finsupp.single v 1, by simp [π]⟩
      have hS := LinearMap.shortExact_shortComplexKer hsurj
      have hP : Projective (ModuleCat.of E (V →₀ E)) := (IsProjective.iff_projective _).1 inferInstance
      have hK_pd : HasProjectiveDimensionLT (ModuleCat.of E (LinearMap.ker π)) (n + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff n hP).1 hV
      letI := Gmod (LinearMap.ker π)
      letI := Gmod (V →₀ E)
      have hGK_pd := ih (LinearMap.ker π) hK_pd
      let Gf : (Fin (s + 1) → LinearMap.ker π) →ₗ[E'] (Fin (s + 1) → (V →₀ E)) :=
        { toFun := fun v i => (v i).1
          map_add' := fun _ _ => rfl
          map_smul' := fun φ v => funext fun i => by
            change (∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • v j).1 = ∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • (v j).1
            rw [Submodule.coe_sum]; rfl }
      let Gg : (Fin (s + 1) → (V →₀ E)) →ₗ[E'] (Fin (s + 1) → V) :=
        { toFun := fun v i => π (v i)
          map_add' := fun _ _ => funext fun _ => map_add π _ _
          map_smul' := fun φ v => funext fun i => by
            change π (∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • v j) = ∑ j, (proj i ∘ₗ φ ∘ₗ incl j) • π (v j)
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul π _ _ }
      have hGex : Function.Exact Gf Gg := fun u => by
        constructor
        · intro hu
          exact ⟨fun i => ⟨u i, congrFun hu i⟩, funext fun i => rfl⟩
        · rintro ⟨v, rfl⟩; exact funext fun i => (v i).2
      have hGinj : Function.Injective Gf := fun u v huv =>
        funext fun i => Subtype.ext (congrFun huv i)
      have hGsurj : Function.Surjective Gg := fun v => by
        choose g hg using fun i => hsurj (v i)
        exact ⟨g, funext hg⟩
      let S_G : ShortComplex (ModuleCat.{0} E') :=
        ShortComplex.mk
          (ModuleCat.ofHom (X := ModuleCat.of E' (Fin (s + 1) → LinearMap.ker π))
            (Y := ModuleCat.of E' (Fin (s + 1) → (V →₀ E))) Gf)
          (ModuleCat.ofHom (X := ModuleCat.of E' (Fin (s + 1) → (V →₀ E)))
            (Y := ModuleCat.of E' (Fin (s + 1) → V)) Gg)
          (by apply ModuleCat.hom_ext; refine LinearMap.ext fun v => funext fun i => (v i).2)
      have hGS : S_G.ShortExact := ModuleCat.shortComplex_shortExact S_G hGex hGinj hGsurj
      have hGP : Projective (ModuleCat.of E' (Fin (s + 1) → (V →₀ E))) :=
        (IsProjective.iff_projective _).1 (hG_proj (V →₀ E) inferInstance)
      exact (hGS.hasProjectiveDimensionLT_X₃_iff n hGP).2 hGK_pd
  rw [glDimLE_iff] at h ⊢
  intro W
  letI := Fadd W; letI := Fmod W; letI := Gmod (Fobj W)
  obtain ⟨e⟩ := hGF W
  exact hasProjectiveDimensionLT_of_equiv e (hG_pd d (Fobj W) (h (ModuleCat.of E (Fobj W))))

/-- Corner Resolution Lemma: if `GlDimLE Γ e` for a finite-dimensional `ℚ`-algebra `Γ`, and
`E ≃+* p Γ p` via `ι, π`, then `N = p Γ` is a f.d. left `E`-module such that every f.d. left
`E`-module `Z` satisfies `NRes N e Z`. -/
lemma corner_res_of_glDimLE {Γ E : Type} [Ring Γ] [Algebra ℚ Γ] [FiniteDimensional ℚ Γ]
    [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (p : Γ) (hp : p * p = p)
    (ι : E →ₗ[ℚ] Γ) (π : Γ →ₗ[ℚ] E)
    (hι1 : ι 1 = p) (hιmul : ∀ a b, ι (a * b) = ι a * ι b)
    (hπι : ∀ a, π (ι a) = a) (hιπ : ∀ x, p * x * p = ι (π x))
    {e : ℕ} (hgl : GlDimLE Γ e) :
    ∃ (N : ModuleCat.{0} E), Module.Finite E N ∧
      ∀ (Z : ModuleCat.{0} E), Module.Finite E Z → NRes N e Z := by
  have hp_ι : ∀ a, p * ι a = ι a := fun a => by rw [← hι1, ← hιmul, one_mul]
  have hι_p : ∀ a, ι a * p = ι a := fun a => by rw [← hι1, ← hιmul, mul_one]
  -- Left E-module `N = { x : Γ // p * x = x }`
  let Ntype : Type := { x : Γ // p * x = x }
  letI : AddCommGroup Ntype :=
    { add := fun x y => ⟨x.1 + y.1, by rw [mul_add, x.2, y.2]⟩
      zero := ⟨0, mul_zero p⟩
      neg := fun x => ⟨-x.1, by rw [mul_neg, x.2]⟩
      sub := fun x y => ⟨x.1 - y.1, by rw [mul_sub, x.2, y.2]⟩
      nsmul := fun n x => ⟨n • x.1, by rw [mul_smul_comm, x.2]⟩
      zsmul := fun n x => ⟨n • x.1, by rw [mul_smul_comm, x.2]⟩
      add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _)
      sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => Subtype.ext (zero_nsmul _)
      nsmul_succ := fun _ _ => Subtype.ext (succ_nsmul _ _)
      zsmul_zero' := fun _ => Subtype.ext (zero_zsmul _)
      zsmul_succ' := fun n a => Subtype.ext (by
        change ((n.succ : ℕ) : ℤ) • a.1 = ((n : ℕ) : ℤ) • a.1 + a.1; rw [Nat.cast_succ, add_zsmul, one_zsmul])
      zsmul_neg' := fun n a => Subtype.ext (by
        change (Int.negSucc n : ℤ) • a.1 = -(((n.succ : ℕ) : ℤ) • a.1); rw [negSucc_zsmul, natCast_zsmul]) }
  letI : Module E Ntype :=
    { smul := fun a x => ⟨ι a * x.1, by rw [← mul_assoc, hp_ι]⟩
      one_smul := fun x => Subtype.ext (by change ι 1 * x.1 = x.1; rw [hι1, x.2])
      mul_smul := fun a b x => Subtype.ext (by change ι (a * b) * x.1 = ι a * (ι b * x.1); rw [hιmul, mul_assoc])
      smul_zero := fun a => Subtype.ext (mul_zero _)
      smul_add := fun a x y => Subtype.ext (mul_add _ _ _)
      add_smul := fun a b x => Subtype.ext (by change ι (a + b) * x.1 = ι a * x.1 + ι b * x.1; rw [map_add, add_mul])
      zero_smul := fun x => Subtype.ext (by change ι 0 * x.1 = 0; rw [map_zero, zero_mul]) }
  letI : Module ℚ Ntype :=
    { smul := fun q x => ⟨q • x.1, by rw [mul_smul_comm, x.2]⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _)
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (add_smul _ _ _)
      zero_smul := fun _ => Subtype.ext (zero_smul _ _) }
  have : IsScalarTower ℚ E Ntype := ⟨fun q a x => Subtype.ext (by
    change ι (q • a) * x.1 = q • (ι a * x.1); rw [map_smul, smul_mul_assoc])⟩
  let ιNQ : Ntype →ₗ[ℚ] Γ :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hN_finQ : Module.Finite ℚ Ntype := Module.Finite.of_injective ιNQ Subtype.val_injective
  have hN_finE : Module.Finite E Ntype := Module.Finite.of_restrictScalars_finite ℚ E Ntype
  let Ncat : ModuleCat.{0} E := ModuleCat.of E Ntype
  -- Corner functor `C(X) = { x : X // p • x = x }` from `Mod Γ` to `Mod E`
  let Cobj (X : Type) [AddCommGroup X] [Module Γ X] : Type := { x : X // p • x = x }
  letI Cadd (X : Type) [AddCommGroup X] [Module Γ X] : AddCommGroup (Cobj X) :=
    { add := fun x y => ⟨x.1 + y.1, by rw [smul_add, x.2, y.2]⟩
      zero := ⟨0, smul_zero p⟩
      neg := fun x => ⟨-x.1, by rw [smul_neg, x.2]⟩
      sub := fun x y => ⟨x.1 - y.1, by rw [smul_sub, x.2, y.2]⟩
      nsmul := fun n x => ⟨n • x.1, by rw [smul_comm, x.2]⟩
      zsmul := fun n x => ⟨n • x.1, by rw [smul_comm, x.2]⟩
      add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _)
      sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => Subtype.ext (zero_nsmul _)
      nsmul_succ := fun _ _ => Subtype.ext (succ_nsmul _ _)
      zsmul_zero' := fun _ => Subtype.ext (zero_zsmul _)
      zsmul_succ' := fun n a => Subtype.ext (by
        change ((n.succ : ℕ) : ℤ) • a.1 = ((n : ℕ) : ℤ) • a.1 + a.1; rw [Nat.cast_succ, add_zsmul, one_zsmul])
      zsmul_neg' := fun n a => Subtype.ext (by
        change (Int.negSucc n : ℤ) • a.1 = -(((n.succ : ℕ) : ℤ) • a.1); rw [negSucc_zsmul, natCast_zsmul]) }
  letI Cmod (X : Type) [AddCommGroup X] [Module Γ X] : Module E (Cobj X) :=
    { smul := fun a x => ⟨ι a • x.1, by rw [← mul_smul, hp_ι]⟩
      one_smul := fun x => Subtype.ext (by change ι 1 • x.1 = x.1; rw [hι1, x.2])
      mul_smul := fun a b x => Subtype.ext (by change ι (a * b) • x.1 = ι a • (ι b • x.1); rw [hιmul, mul_smul])
      smul_zero := fun a => Subtype.ext (smul_zero _)
      smul_add := fun a x y => Subtype.ext (smul_add _ _ _)
      add_smul := fun a b x => Subtype.ext (by change ι (a + b) • x.1 = _; rw [map_add, add_smul]; rfl)
      zero_smul := fun x => Subtype.ext (by change ι 0 • x.1 = 0; rw [map_zero, zero_smul]) }
  let Cmap {X Y : Type} [AddCommGroup X] [Module Γ X] [AddCommGroup Y] [Module Γ Y]
      (f : X →ₗ[Γ] Y) :
      letI := Cadd X; letI := Cmod X; letI := Cadd Y; letI := Cmod Y
      Cobj X →ₗ[E] Cobj Y :=
    letI := Cadd X; letI := Cmod X; letI := Cadd Y; letI := Cmod Y
    { toFun := fun x => ⟨f x.1, by rw [← map_smul, x.2]⟩
      map_add' := fun x y => Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul f (ι a) x.1) }
  -- For any f.g. Γ-module `X` with `HasProjectiveDimensionLT X (n+1)`, `NRes Ncat n (Cobj X)`
  have hC_res : ∀ n : ℕ, ∀ (X : Type) [AddCommGroup X] [Module Γ X] [Module.Finite Γ X],
      letI := Cadd X; letI := Cmod X
      HasProjectiveDimensionLT (ModuleCat.of Γ X) (n + 1) →
      NRes Ncat n (ModuleCat.of E (Cobj X)) := by
    intro n
    induction n with
    | zero =>
      intro X _ _ _ hX
      letI := Cadd X; letI := Cmod X
      letI := Cadd (Fin 0 → Γ)
      have h1 : Projective (ModuleCat.of Γ X) := projective_iff_hasProjectiveDimensionLT_one.2 hX
      have h2 : Module.Projective Γ X := (IsProjective.iff_projective _).2 h1
      obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Γ X
      obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
      letI := Cadd (Fin r → Γ); letI := Cmod (Fin r → Γ)
      let ePow : Cobj (Fin r → Γ) ≃ₗ[E] (Fin r → Ntype) :=
        { toFun := fun u i => ⟨u.1 i, congrFun u.2 i⟩
          invFun := fun v => ⟨fun i => (v i).1, funext fun i => (v i).2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine ⟨r, ePow.toLinearMap ∘ₗ Cmap s, Cmap f ∘ₗ ePow.symm.toLinearMap, LinearMap.ext fun x => ?_⟩
      apply Subtype.ext
      exact LinearMap.congr_fun hs x.1
    | succ n ih =>
      intro X _ _ _ hX
      letI := Cadd X; letI := Cmod X
      obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Γ X
      have hS := LinearMap.shortExact_shortComplexKer hf
      have hP : Projective (ModuleCat.of Γ (Fin r → Γ)) := (IsProjective.iff_projective _).1 inferInstance
      have hK_pd : HasProjectiveDimensionLT (ModuleCat.of Γ (LinearMap.ker f)) (n + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff n hP).1 hX
      have hK_fin : Module.Finite Γ (LinearMap.ker f) := by
        haveI hNoe : IsNoetherianRing Γ := IsNoetherianRing.of_finite ℚ Γ
        haveI : Module.Finite ℚ (Fin r → Γ) := inferInstance
        haveI : Module.Finite ℚ (LinearMap.ker f) :=
          Module.Finite.of_injective ((LinearMap.ker f).subtype.restrictScalars ℚ) Subtype.val_injective
        exact Module.Finite.of_restrictScalars_finite ℚ Γ (LinearMap.ker f)
      letI := Cadd (LinearMap.ker f); letI := Cmod (LinearMap.ker f)
      letI := Cadd (Fin r → Γ); letI := Cmod (Fin r → Γ)
      have hK_res := ih (LinearMap.ker f) hK_pd
      have hC_ex : Function.Exact (Cmap (LinearMap.ker f).subtype) (Cmap f) := fun u => by
        constructor
        · intro hu; exact ⟨⟨⟨u.1, congrArg Subtype.val hu⟩, Subtype.ext u.2⟩, Subtype.ext rfl⟩
        · rintro ⟨v, rfl⟩; exact Subtype.ext v.1.2
      have hC_inj : Function.Injective (Cmap (LinearMap.ker f).subtype) := fun u v huv =>
        Subtype.ext (Subtype.ext (congrArg (fun x => x.1) huv))
      have hC_surj : Function.Surjective (Cmap f) := fun x => by
        obtain ⟨u, hu⟩ := hf x.1
        refine ⟨⟨p • u, by rw [← mul_smul, hp]⟩, Subtype.ext ?_⟩
        change f (p • u) = x.1; rw [map_smul, hu, x.2]
      let fC : ModuleCat.of E (Cobj (LinearMap.ker f)) ⟶ ModuleCat.of E (Cobj (Fin r → Γ)) :=
        ModuleCat.ofHom (Cmap (LinearMap.ker f).subtype)
      let gC : ModuleCat.of E (Cobj (Fin r → Γ)) ⟶ ModuleCat.of E (Cobj X) :=
        ModuleCat.ofHom (Cmap f)
      have hfgC : fC ≫ gC = 0 := by
        apply ModuleCat.hom_ext; exact LinearMap.ext fun v => Subtype.ext v.1.2
      have hCS : (ShortComplex.mk fC gC hfgC).ShortExact :=
        ModuleCat.shortComplex_shortExact (ShortComplex.mk fC gC hfgC) hC_ex hC_inj hC_surj
      have hInAdd : InAdd Ncat (ModuleCat.of E (Cobj (Fin r → Γ))) := by
        let ePow : Cobj (Fin r → Γ) ≃ₗ[E] (Fin r → Ntype) :=
          { toFun := fun u i => ⟨u.1 i, congrFun u.2 i⟩
            invFun := fun v => ⟨fun i => (v i).1, funext fun i => (v i).2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact ⟨r, ePow.toLinearMap, ePow.symm.toLinearMap, LinearMap.ext fun x => ePow.symm_apply_apply x⟩
      exact ⟨ModuleCat.of E (Cobj (Fin r → Γ)), ModuleCat.of E (Cobj (LinearMap.ker f)),
        fC, gC, hfgC, hInAdd, hCS, hK_res⟩
  -- For any f.g. E-module Z, construct f.g. Γ-module `W = (Γp ⊗_ℚ Z) / Rel` with `Cobj W ≃ₗ[E] Z`
  refine ⟨Ncat, hN_finE, fun Z hZ => ?_⟩
  letI : Module ℚ Z := Module.compHom Z (algebraMap ℚ E)
  have hZ_tower : IsScalarTower ℚ E Z := ⟨fun q a z => by
    change (q • a) • z = algebraMap ℚ E q • (a • z); rw [Algebra.smul_def, mul_smul]⟩
  have hZ_finQ : Module.Finite ℚ Z := Module.Finite.trans E Z
  let Qtype : Type := { x : Γ // x * p = x }
  letI : AddCommGroup Qtype :=
    { add := fun x y => ⟨x.1 + y.1, by rw [add_mul, x.2, y.2]⟩
      zero := ⟨0, zero_mul p⟩
      neg := fun x => ⟨-x.1, by rw [neg_mul, x.2]⟩
      sub := fun x y => ⟨x.1 - y.1, by rw [sub_mul, x.2, y.2]⟩
      nsmul := fun n x => ⟨n • x.1, by rw [smul_mul_assoc, x.2]⟩
      zsmul := fun n x => ⟨n • x.1, by rw [smul_mul_assoc, x.2]⟩
      add_assoc := fun _ _ _ => Subtype.ext (add_assoc _ _ _)
      zero_add := fun _ => Subtype.ext (zero_add _)
      add_zero := fun _ => Subtype.ext (add_zero _)
      neg_add_cancel := fun _ => Subtype.ext (neg_add_cancel _)
      add_comm := fun _ _ => Subtype.ext (add_comm _ _)
      sub_eq_add_neg := fun _ _ => Subtype.ext (sub_eq_add_neg _ _)
      nsmul_zero := fun _ => Subtype.ext (zero_nsmul _)
      nsmul_succ := fun _ _ => Subtype.ext (succ_nsmul _ _)
      zsmul_zero' := fun _ => Subtype.ext (zero_zsmul _)
      zsmul_succ' := fun n a => Subtype.ext (by
        change ((n.succ : ℕ) : ℤ) • a.1 = ((n : ℕ) : ℤ) • a.1 + a.1; rw [Nat.cast_succ, add_zsmul, one_zsmul])
      zsmul_neg' := fun n a => Subtype.ext (by
        change (Int.negSucc n : ℤ) • a.1 = -(((n.succ : ℕ) : ℤ) • a.1); rw [negSucc_zsmul, natCast_zsmul]) }
  letI : Module Γ Qtype :=
    { smul := fun g x => ⟨g * x.1, by rw [mul_assoc, x.2]⟩
      one_smul := fun x => Subtype.ext (one_mul _)
      mul_smul := fun g₁ g₂ x => Subtype.ext (mul_assoc _ _ _)
      smul_zero := fun g => Subtype.ext (mul_zero _)
      smul_add := fun g x y => Subtype.ext (mul_add _ _ _)
      add_smul := fun g₁ g₂ x => Subtype.ext (add_mul _ _ _)
      zero_smul := fun x => Subtype.ext (zero_mul _) }
  letI : Module ℚ Qtype :=
    { smul := fun q x => ⟨q • x.1, by rw [smul_mul_assoc, x.2]⟩
      one_smul := fun _ => Subtype.ext (one_smul _ _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_smul _ _ _)
      smul_zero := fun _ => Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (smul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (add_smul _ _ _)
      zero_smul := fun _ => Subtype.ext (zero_smul _ _) }
  have : IsScalarTower ℚ Γ Qtype := ⟨fun q g x => Subtype.ext (smul_mul_assoc q g x.1)⟩
  let ιQQ : Qtype →ₗ[ℚ] Γ :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hQ_finQ : Module.Finite ℚ Qtype := Module.Finite.of_injective ιQQ Subtype.val_injective
  let W0 := TensorProduct ℚ Qtype Z
  let relSet : Set W0 :=
    { w | ∃ (q : Qtype) (a : E) (z : Z),
      w = (⟨q.1 * ι a, by rw [mul_assoc, hι_p]⟩ : Qtype) ⊗ₜ[ℚ] z - q ⊗ₜ[ℚ] (a • z) }
  let Rel : Submodule Γ W0 := Submodule.span Γ relSet
  let W := W0 ⧸ Rel
  have hW0_finQ : Module.Finite ℚ W0 := inferInstance
  have hW0_finΓ : Module.Finite Γ W0 := Module.Finite.of_restrictScalars_finite ℚ Γ W0
  have hW_finΓ : Module.Finite Γ W := Module.Finite.of_surjective Rel.mkQ (Submodule.mkQ_surjective _)
  -- Forward map `α0 : W0 →ₗ[ℚ] Z` sending `q ⊗ z ↦ π (p * q) • z`
  let bil : Qtype →ₗ[ℚ] Z →ₗ[ℚ] Z :=
    { toFun := fun q =>
        { toFun := fun z => π (p * q.1) • z
          map_add' := fun z₁ z₂ => smul_add _ _ _
          map_smul' := fun c z => by
            change π (p * q.1) • (c • z) = c • (π (p * q.1) • z)
            rw [← algebraMap_smul E c, ← mul_smul, ← Algebra.commutes c, mul_smul, algebraMap_smul] }
      map_add' := fun q₁ q₂ => LinearMap.ext fun z => by
        change π (p * (q₁.1 + q₂.1)) • z = _; rw [mul_add, map_add, add_smul]; rfl
      map_smul' := fun c q => LinearMap.ext fun z => by
        change π (p * (c • q.1)) • z = c • (π (p * q.1) • z)
        rw [mul_smul_comm, map_smul, smul_assoc] }
  let α0 : W0 →ₗ[ℚ] Z := TensorProduct.lift bil
  have hα0_smul : ∀ (g : Γ) (q : Qtype) (z : Z),
      α0 (g • (q ⊗ₜ[ℚ] z)) = π (p * g * q.1) • z := fun g q z => by
    change α0 ((g • q) ⊗ₜ[ℚ] z) = _
    rw [TensorProduct.lift.tmul]
    change π (p * (g * q.1)) • z = _
    rw [mul_assoc]
  have hRel_le_all : ∀ w ∈ Rel, ∀ g : Γ, α0 (g • w) = 0 := fun w hw => by
    refine Submodule.span_induction ?_ (fun _ => by rw [smul_zero, map_zero])
      (fun x y _ _ hx hy g => by rw [smul_add, map_add, hx g, hy g, add_zero])
      (fun g' x _ ih g => by rw [← mul_smul]; exact ih (g * g')) hw
    rintro _ ⟨q, a, z, rfl⟩ g
    rw [smul_sub, map_sub, hα0_smul, hα0_smul]
    have h1 : p * g * (q.1 * ι a) = ι (π (p * g * q.1) * a) := by
      rw [hιmul, ← hιπ (p * g * q.1)]
      calc p * g * (q.1 * ι a)
          = (p * g * q.1) * ι a := by simp only [mul_assoc]
        _ = (p * g * (q.1 * p)) * ι a := by rw [q.2]
        _ = (p * (p * g * q.1) * p) * ι a := by simp only [mul_assoc]; rw [← mul_assoc p p, hp]
    rw [h1, hπι, mul_smul, sub_self]
  have hRel_le : Rel.restrictScalars ℚ ≤ LinearMap.ker α0 := fun w hw => by
    have := hRel_le_all w hw 1; rwa [one_smul] at this
  letI := Cadd W; letI := Cmod W
  let αW : W →ₗ[ℚ] Z := (Rel.restrictScalars ℚ).liftQ α0 hRel_le
  -- Equivalence `Cobj W ≃ₗ[E] Z`
  let eWZ : Cobj W ≃ₗ[E] Z :=
    { toFun := fun w => αW w.1
      invFun := fun z =>
        ⟨Rel.mkQ ((⟨p, hp⟩ : Qtype) ⊗ₜ[ℚ] z), by
          rw [← map_smul]; congr 1
          change ((⟨p * p, _⟩ : Qtype) ⊗ₜ[ℚ] z) = (⟨p, hp⟩ : Qtype) ⊗ₜ[ℚ] z
          congr 1; exact Subtype.ext hp⟩
      map_add' := fun w₁ w₂ => map_add αW w₁.1 w₂.1
      map_smul' := fun a w => by
        obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ w.1
        change αW (ι a • w.1) = a • αW w.1
        rw [← hu]
        change α0 (ι a • u) = a • α0 u
        refine TensorProduct.induction_on u (by simp) (fun q z => ?_)
          (fun x y hx hy => by rw [smul_add, map_add, map_add, smul_add, hx, hy])
        rw [hα0_smul, TensorProduct.lift.tmul]
        change π (p * ι a * q.1) • z = a • (π (p * q.1) • z)
        have h1 : p * ι a * q.1 = ι (a * π (p * q.1)) := by
          rw [hιmul, ← hιπ (p * q.1), hp_ι]
          calc ι a * q.1 = ι a * (q.1 * p) := by rw [q.2]
            _ = (ι a * p) * (q.1 * p) := by rw [hι_p]
            _ = ι a * (p * (p * q.1) * p) := by rw [← mul_assoc p p, hp]; simp only [mul_assoc]
        rw [h1, hπι, mul_smul]
      right_inv := fun z => by
        change α0 ((⟨p, hp⟩ : Qtype) ⊗ₜ[ℚ] z) = z
        rw [TensorProduct.lift.tmul]
        change π (p * p) • z = z
        rw [hp, ← hι1, hπι, one_smul]
      left_inv := fun w => by
        apply Subtype.ext
        have hw : p • w.1 = w.1 := w.2
        obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ w.1
        have hgoal : Rel.mkQ ((⟨p, hp⟩ : Qtype) ⊗ₜ[ℚ] α0 u) = Rel.mkQ (p • u) → 
            Rel.mkQ ((⟨p, hp⟩ : Qtype) ⊗ₜ[ℚ] αW w.1) = w.1 := fun h => by
          have h1 : αW w.1 = α0 u := by rw [← hu]; rfl
          have h2 : Rel.mkQ (p • u) = w.1 := by
            rw [map_smul]
            exact (congrArg (fun t => p • t) hu).trans hw
          rw [h1, h, h2]
        refine hgoal ?_
        refine TensorProduct.induction_on u (by simp) (fun q z => ?_)
          (fun x y hx hy => by
            rw [map_add, TensorProduct.tmul_add, map_add, smul_add, map_add, hx, hy])
        rw [TensorProduct.lift.tmul]
        change Rel.mkQ ((⟨p, hp⟩ : Qtype) ⊗ₜ[ℚ] (π (p * q.1) • z)) =
          Rel.mkQ ((⟨p * q.1, by rw [mul_assoc, q.2]⟩ : Qtype) ⊗ₜ[ℚ] z)
        have hrel_mem : (⟨p * ι (π (p * q.1)), by rw [mul_assoc, hι_p]⟩ : Qtype) ⊗ₜ[ℚ] z -
            (⟨p, hp⟩ : Qtype) ⊗ₜ[ℚ] (π (p * q.1) • z) ∈ Rel :=
          Submodule.subset_span ⟨⟨p, hp⟩, π (p * q.1), z, rfl⟩
        have hqeq : (⟨p * ι (π (p * q.1)), by rw [mul_assoc, hι_p]⟩ : Qtype) =
            ⟨p * q.1, by rw [mul_assoc, q.2]⟩ := by
          apply Subtype.ext
          change p * ι (π (p * q.1)) = p * q.1
          rw [hp_ι, ← hιπ (p * q.1), ← mul_assoc p p, hp, mul_assoc, q.2]
        rw [hqeq] at hrel_mem
        exact ((Submodule.Quotient.eq Rel).2 hrel_mem).symm }
  have hW_pd : HasProjectiveDimensionLT (ModuleCat.of Γ W) (e + 1) := (glDimLE_iff.1 hgl) _
  have hC_W : NRes Ncat e (ModuleCat.of E (Cobj W)) := hC_res e W hW_pd
  -- Transport `NRes` across `eWZ : Cobj W ≃ₗ[E] Z`
  have htransport : ∀ {m : ℕ} {X Y : ModuleCat.{0} E} (eXY : X ≃ₗ[E] Y),
      NRes Ncat m X → NRes Ncat m Y := by
    intro m
    cases m with
    | zero =>
      intro X Y eXY ⟨r, i, pr, hpi⟩
      have hpi' : ∀ x, pr (i x) = x := LinearMap.congr_fun hpi
      exact ⟨r, i ∘ₗ eXY.symm.toLinearMap, eXY.toLinearMap ∘ₗ pr, LinearMap.ext fun y => by
        change eXY (pr (i (eXY.symm y))) = y
        rw [hpi', eXY.apply_symm_apply]⟩
    | succ m =>
      intro X Y eXY ⟨P, K, f, g, hfg, hP, hS, hK⟩
      let g' : P ⟶ Y := g ≫ ModuleCat.ofHom eXY.toLinearMap
      have hfg' : f ≫ g' = 0 := by rw [← Category.assoc, hfg, Limits.zero_comp]
      have hex' : Function.Exact f.hom g'.hom := fun x => by
        have hEx : Function.Exact f.hom g.hom :=
          (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact
        constructor
        · intro hx
          have hgx : g.hom x = 0 := eXY.injective (hx.trans (map_zero eXY).symm)
          exact (hEx x).1 hgx
        · rintro ⟨k, rfl⟩
          have hfgk : g.hom (f.hom k) = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) k
          change eXY (g.hom (f.hom k)) = 0
          rw [hfgk, map_zero]
      have hepi' : Function.Surjective g'.hom := eXY.surjective.comp ((ModuleCat.epi_iff_surjective g).1 hS.epi_g)
      have hmono' : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 hS.mono_f
      have hS' : (ShortComplex.mk f g' hfg').ShortExact :=
        ModuleCat.shortComplex_shortExact _ hex' hmono' hepi'
      exact ⟨P, K, f, g', hfg', hP, hS', hK⟩
  exact htransport eWZ hC_W

def mkDupA {V : Type} (x y : V) : DupAObj V := (x, y)

/-- The corner algebra `E_k = End_{R_k}(R_k × D_k)`. -/
abbrev EAlg (k : ℕ) : Type := Module.End (EvenExt k) (EvenExt k × OddExt k)

/-- From `RepDimLE (AlgA k) e`, extract a f.g. `EAlg k`-module `N` such that every f.g. `EAlg k`-module
has an `NRes` of length `e`. -/
theorem exists_N_res_algA {k e : ℕ} (hrep : RepDimLE (AlgA k) e) :
    ∃ (N : ModuleCat.{0} (EAlg k)), Module.Finite (EAlg k) N ∧
      ∀ (Z : ModuleCat.{0} (EAlg k)), Module.Finite (EAlg k) Z → NRes N e Z := by
  obtain ⟨M, hMfin, hgen, hcog, hgl⟩ := hrep
  obtain ⟨s, πA, hπA⟩ := hgen
  -- 1. `P₀ = DupAObj (EvenExt k)` is a direct summand of `AlgA k`, hence of `Fin s → M`
  let ιP0 : DupAObj (EvenExt k) →ₗ[AlgA k] AlgA k :=
    { toFun := fun p => ⟨p.1, ⟨p.2⟩, 0⟩
      map_add' := fun _ _ => ext' rfl (BimodX.ext rfl) (add_zero 0).symm
      map_smul' := fun a p => ext' rfl (BimodX.ext (by
        change a.x.val * p.1 + a.r.s * p.2 = p.1 * a.x.val + a.r.s * p.2
        rw [mul_comm a.x.val])) (mul_zero a.r).symm }
  let πP0 : AlgA k →ₗ[AlgA k] DupAObj (EvenExt k) :=
    { toFun := fun a => (a.s, a.x.val)
      map_add' := fun _ _ => Prod.ext rfl rfl
      map_smul' := fun a b => Prod.ext rfl (by
        change b.s * a.x.val + a.r.s * b.x.val = a.x.val * b.s + a.r.s * b.x.val
        rw [mul_comm b.s]) }
  obtain ⟨ιA, hιA⟩ := Module.projective_lifting_property πA LinearMap.id hπA
  let ιP0_M : DupAObj (EvenExt k) →ₗ[AlgA k] (Fin s → M) := ιA ∘ₗ ιP0
  let πP0_M : (Fin s → M) →ₗ[AlgA k] DupAObj (EvenExt k) := πP0 ∘ₗ πA
  have hP0_split : πP0_M ∘ₗ ιP0_M = LinearMap.id := LinearMap.ext fun p => by
    change πP0 (πA (ιA (ιP0 p))) = p
    have h1 : πA (ιA (ιP0 p)) = ιP0 p := LinearMap.congr_fun hιA (ιP0 p)
    rw [h1]; rfl
  -- 2. `I₁ = DupAObj (OddExt k)` embeds into `M` via `hcog` and splits via `volOdd`
  let aArr01 : EvenExt k →ₗ[ℚ] AlgA k :=
    { toFun := fun r => ⟨0, ⟨r⟩, 0⟩
      map_add' := fun _ _ => ext' (add_zero 0).symm (BimodX.ext rfl) (add_zero 0).symm
      map_smul' := fun _ _ => ext' (smul_zero _).symm (BimodX.ext rfl) (smul_zero _).symm }
  let aDiag1 : EvenExt k →ₗ[ℚ] AlgA k :=
    { toFun := fun r => ⟨0, 0, ⟨r, 0, 0⟩⟩
      map_add' := fun _ _ => ext' (add_zero 0).symm (BimodX.ext (add_zero 0).symm) (ext' rfl (add_zero 0).symm (add_zero 0).symm)
      map_smul' := fun _ _ => ext' (smul_zero _).symm (BimodX.ext (smul_zero _).symm) (ext' rfl (smul_zero _).symm (smul_zero _).symm) }
  let U : OddSet k := ⟨Finset.univ, ⟨k, by simp⟩⟩
  let uTop : OddExt k := OddExt.eb U
  have huTop_ne : (⟨0, uTop⟩ : DupAObj (OddExt k)) ≠ 0 := fun h => by
    have h0 := congrArg (fun p : DupAObj (OddExt k) => p.2 U) h
    simp [uTop, OddExt.eb_apply] at h0
  letI : Module ℚ (DupAObj (OddExt k)) := inferInstanceAs (Module ℚ (OddExt k × OddExt k))
  haveI : IsScalarTower ℚ (AlgA k) (DupAObj (OddExt k)) := ⟨fun q a p =>
    Prod.ext (by change (q • a.s) • p.1 = q • (a.s • p.1); rw [smul_assoc])
      (by change (q • a.x.val) • p.1 + (q • a.r.s) • p.2 = q • (a.x.val • p.1 + a.r.s • p.2)
          rw [smul_assoc, smul_assoc, smul_add])⟩
  have hI1_finQ : Module.Finite ℚ (DupAObj (OddExt k)) :=
    inferInstanceAs (Module.Finite ℚ (OddExt k × OddExt k))
  have hI1_finA : Module.Finite (AlgA k) (DupAObj (OddExt k)) :=
    Module.Finite.of_restrictScalars_finite ℚ (AlgA k) _
  obtain ⟨ιI1, hιI1_ne⟩ := hcog (ModuleCat.of (AlgA k) (DupAObj (OddExt k))) hI1_finA (0, uTop) huTop_ne
  -- Show `ιI1` is injective using essential 1-dim socle `⟨(0, uTop)⟩`
  have hsoc_odd : ∀ d : OddExt k, d ≠ 0 → ∃ r : EvenExt k, ∃ c : ℚ, c ≠ 0 ∧ r • d = c • uTop := by
    intro d hd
    have hex : ∃ n : ℕ, ∃ B : OddSet k, d B ≠ 0 ∧ B.1.card = n := by
      have : ∃ B : OddSet k, d B ≠ 0 := by
        by_contra h; push Not at h; exact hd (OddExt.ext h)
      obtain ⟨B, hB⟩ := this; exact ⟨B.1.card, B, hB, rfl⟩
    classical
    obtain ⟨B, hBne, hBcard⟩ := Nat.find_spec hex
    have hBmin : ∀ S : OddSet k, d S ≠ 0 → B.1.card ≤ S.1.card := fun S hS =>
      hBcard.symm ▸ Nat.find_min' hex ⟨S, hS, rfl⟩
    have heven_c : Even B.1ᶜ.card := by
      have hc : B.1.card + B.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
      obtain ⟨a, ha⟩ := B.2; exact ⟨k - a, by omega⟩
    let r : EvenExt k := EvenExt.eb ⟨B.1ᶜ, heven_c⟩
    refine ⟨r, extSign B.1ᶜ B.1 * d B, mul_ne_zero (extSign_ne_zero disjoint_compl_left) hBne, ?_⟩
    apply OddExt.ext; intro S
    by_cases hSU : S = U
    · subst hSU
      have hv := volOdd_even_eb_smul ⟨B.1ᶜ, heven_c⟩ d
      change (r • d) U = _ at hv
      simp only [compl_compl] at hv
      rw [hv]; simp [uTop, OddExt.eb_apply]
    · simp only [uTop, OddExt.smul_rat_apply, OddExt.eb_apply, if_neg hSU, mul_zero]
      have h1 := congrArg (fun z => z S.1) (OddExt.toExt_smul r d)
      rw [EvenExt.toExt_eb, ExtAlg.eb_mul_apply] at h1
      have h0 : OddExt.toExt (r • d) S.1 = 0 := by
        rw [h1]
        dsimp only
        split_ifs with hsub
        · have hSlt : S.1.card < 2 * k + 1 := by
            have hne : S.1 ≠ Finset.univ := fun h => hSU (Subtype.ext h)
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
            simpa using this
          have hsd_lt : (S.1 \ B.1ᶜ).card < B.1.card := by
            rw [Finset.card_sdiff_of_subset hsub]
            have hle := Finset.card_le_card hsub
            have hc : B.1.card + B.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
            omega
          by_cases hodd : Odd (S.1 \ B.1ᶜ).card
          · have hd0 : d ⟨S.1 \ B.1ᶜ, hodd⟩ = 0 := by
              by_contra hne
              have hle := hBmin ⟨S.1 \ B.1ᶜ, hodd⟩ hne
              dsimp only at hle; omega
            simp only [OddExt.toExt, dif_pos hodd, hd0, mul_zero]
          · simp only [OddExt.toExt, dif_neg hodd, mul_zero]
        · rfl
      simpa [OddExt.toExt, S.2] using h0
  have hιI1_inj : Function.Injective ιI1 := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hpne
    by_cases hp2 : p.2 ≠ 0
    · obtain ⟨r, c, hc, hrc⟩ := hsoc_odd p.2 hp2
      have hact : aDiag1 r • p = (0, c • uTop) := Prod.ext (zero_smul _ _) (by
        change (0 : EvenExt k) • p.1 + r • p.2 = c • uTop; rw [zero_smul, zero_add, hrc])
      have h0 : ιI1 (0, c • uTop) = 0 := by
        rw [← hact, map_smul, hp, smul_zero]
      have h0' : (algebraMap ℚ (AlgA k) c) • ιI1 (mkDupA 0 uTop) = 0 := by
        rw [← ιI1.map_smul (algebraMap ℚ (AlgA k) c) (mkDupA 0 uTop)]
        have heq : (algebraMap ℚ (AlgA k) c) • mkDupA (0 : OddExt k) uTop = mkDupA 0 (c • uTop) :=
          Prod.ext (by change algebraMap ℚ (EvenExt k) c • (0 : OddExt k) = 0; rw [smul_zero])
            (by change (0 : EvenExt k) • (0 : OddExt k) + algebraMap ℚ (EvenExt k) c • uTop = c • uTop
                rw [zero_smul, zero_add, algebraMap_smul])
        rw [heq]; exact h0
      have h1 := congrArg ((algebraMap ℚ (AlgA k) c⁻¹) • ·) h0'
      rw [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul] at h1
      exact hιI1_ne h1
    · push Not at hp2
      have hp1 : p.1 ≠ 0 := fun h1 => hpne (Prod.ext h1 hp2)
      obtain ⟨r, c, hc, hrc⟩ := hsoc_odd p.1 hp1
      have hact : aArr01 r • p = (0, c • uTop) := Prod.ext (zero_smul _ _) (by
        change r • p.1 + (0 : EvenExt k) • p.2 = c • uTop; rw [zero_smul, add_zero, hrc])
      have h0 : ιI1 (0, c • uTop) = 0 := by
        rw [← hact, map_smul, hp, smul_zero]
      have h0' : (algebraMap ℚ (AlgA k) c) • ιI1 (mkDupA 0 uTop) = 0 := by
        rw [← ιI1.map_smul (algebraMap ℚ (AlgA k) c) (mkDupA 0 uTop)]
        have heq : (algebraMap ℚ (AlgA k) c) • mkDupA (0 : OddExt k) uTop = mkDupA 0 (c • uTop) :=
          Prod.ext (by change algebraMap ℚ (EvenExt k) c • (0 : OddExt k) = 0; rw [smul_zero])
            (by change (0 : EvenExt k) • (0 : OddExt k) + algebraMap ℚ (EvenExt k) c • uTop = c • uTop
                rw [zero_smul, zero_add, algebraMap_smul])
        rw [heq]; exact h0
      have h1 := congrArg ((algebraMap ℚ (AlgA k) c⁻¹) • ·) h0'
      rw [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul] at h1
      exact hιI1_ne h1
  -- Split `ιI1` via `volOdd`
  letI : Module ℚ M := Module.compHom M (algebraMap ℚ (AlgA k))
  have hM_tower : IsScalarTower ℚ (AlgA k) M := ⟨fun q a m => by
    change (q • a) • m = algebraMap ℚ (AlgA k) q • (a • m); rw [Algebra.smul_def, mul_smul]⟩
  have hI1_Q : ∀ (q : ℚ) (p : DupAObj (OddExt k)), (algebraMap ℚ (AlgA k) q) • p = (q • p.1, q • p.2) :=
    fun q p => Prod.ext (by change algebraMap ℚ (EvenExt k) q • p.1 = q • p.1; rw [algebraMap_smul])
      (by change (0 : EvenExt k) • p.1 + algebraMap ℚ (EvenExt k) q • p.2 = q • p.2
          rw [zero_smul, zero_add, algebraMap_smul])
  let ιI1_Q : DupAObj (OddExt k) →ₗ[ℚ] M :=
    { toFun := ιI1
      map_add' := ιI1.map_add
      map_smul' := fun q p => by
        have := ιI1.map_smul (algebraMap ℚ (AlgA k) q) p
        rw [hI1_Q] at this; exact this }
  obtain ⟨rQ, hrQ⟩ := ιI1_Q.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hιI1_inj)
  let ℓ : M →ₗ[ℚ] ℚ := volOdd k ∘ₗ LinearMap.snd ℚ (OddExt k) (OddExt k) ∘ₗ rQ
  let mkOddA (h : EvenExt k →ₗ[ℚ] AlgA k) (m : M) : OddExt k :=
    fun B => extSign B.1ᶜ B.1 * ℓ (h (EvenExt.eb ⟨B.1ᶜ, by
      have hc : B.1.card + B.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
      obtain ⟨a, ha⟩ := B.2; exact ⟨k - a, by omega⟩⟩) • m)
  have hmkOddA_vol : ∀ (h : EvenExt k →ₗ[ℚ] AlgA k) (m : M) (r : EvenExt k),
      volOdd k (r • mkOddA h m) = ℓ (h r • m) := fun h m r => by
    conv_lhs => rw [evenExt_eq_sum_eb r]
    conv_rhs => rw [evenExt_eq_sum_eb r]
    rw [Finset.sum_smul, map_sum, map_sum, Finset.sum_smul, map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [smul_assoc, map_smul (volOdd k), map_smul h, smul_assoc, map_smul ℓ]
    congr 1
    rw [volOdd_even_eb_smul]
    dsimp only [mkOddA]
    simp only [compl_compl]
    rw [← mul_assoc, extSign_sq disjoint_compl_right, one_mul]
  let πI1 : M →ₗ[AlgA k] DupAObj (OddExt k) :=
    { toFun := fun m => (mkOddA aArr01 m, mkOddA aDiag1 m)
      map_add' := fun m₁ m₂ => Prod.ext
        (oddExt_eq_of_volOdd fun r => by
          change volOdd k (r • mkOddA aArr01 (m₁ + m₂)) = volOdd k (r • (mkOddA aArr01 m₁ + mkOddA aArr01 m₂))
          rw [smul_add, map_add, hmkOddA_vol, hmkOddA_vol, hmkOddA_vol, smul_add, map_add])
        (oddExt_eq_of_volOdd fun r => by
          change volOdd k (r • mkOddA aDiag1 (m₁ + m₂)) = volOdd k (r • (mkOddA aDiag1 m₁ + mkOddA aDiag1 m₂))
          rw [smul_add, map_add, hmkOddA_vol, hmkOddA_vol, hmkOddA_vol, smul_add, map_add])
      map_smul' := fun a m => Prod.ext
        (oddExt_eq_of_volOdd fun r => by
          change volOdd k (r • mkOddA aArr01 (a • m)) = volOdd k (r • (a.s • mkOddA aArr01 m))
          rw [hmkOddA_vol, ← mul_smul, ← mul_smul, hmkOddA_vol]
          congr 2
          refine ext' (by simp [aArr01]) (BimodX.ext ?_) (by simp [aArr01])
          change a.s * r + (0 : DupAlg k).s * a.x.val = r * a.s
          rw [show (0 : DupAlg k).s = 0 from rfl, zero_mul, add_zero, mul_comm])
        (oddExt_eq_of_volOdd fun r => by
          change volOdd k (r • mkOddA aDiag1 (a • m)) =
            volOdd k (r • (a.x.val • mkOddA aArr01 m + a.r.s • mkOddA aDiag1 m))
          rw [hmkOddA_vol, ← mul_smul, smul_add, map_add, ← mul_smul, hmkOddA_vol, ← mul_smul,
            hmkOddA_vol, ← map_add, ← add_smul]
          congr 2
          refine ext' (by simp [aDiag1, aArr01]) (BimodX.ext ?_) (ext' (by simp [aDiag1, aArr01])
            (by simp [aDiag1, aArr01]) (by simp [aDiag1, aArr01]))
          change a.s * 0 + r * a.x.val = r * a.x.val + 0; simp) }
  have hrQ' : ∀ p : DupAObj (OddExt k), rQ (ιI1_Q p) = p := LinearMap.congr_fun hrQ
  have hI1_split : πI1 ∘ₗ ιI1 = LinearMap.id := LinearMap.ext fun p => Prod.ext
    (oddExt_eq_of_volOdd fun r => by
      change volOdd k (r • mkOddA aArr01 (ιI1 p)) = volOdd k (r • p.1)
      rw [hmkOddA_vol, ← ιI1.map_smul]
      change volOdd k (rQ (ιI1_Q (aArr01 r • p))).2 = volOdd k (r • p.1)
      rw [hrQ']
      change volOdd k (r • p.1 + (0 : EvenExt k) • p.2) = volOdd k (r • p.1)
      rw [zero_smul, add_zero])
    (oddExt_eq_of_volOdd fun r => by
      change volOdd k (r • mkOddA aDiag1 (ιI1 p)) = volOdd k (r • p.2)
      rw [hmkOddA_vol, ← ιI1.map_smul]
      change volOdd k (rQ (ιI1_Q (aDiag1 r • p))).2 = volOdd k (r • p.2)
      rw [hrQ']
      change volOdd k ((0 : EvenExt k) • p.1 + r • p.2) = volOdd k (r • p.2)
      rw [zero_smul, zero_add])
  -- 3. `T = DupAObj (EvenExt k × OddExt k) ≃ₗ[AlgA k] P₀ × I₁` is a direct summand of `Fin (s+1) → M`
  let T := DupAObj (EvenExt k × OddExt k)
  let M' := Fin (s + 1) → M
  let ιT : T →ₗ[AlgA k] M' :=
    { toFun := fun t j =>
        if hj : j.1 < s then ιP0_M (mkDupA t.1.1 t.2.1) ⟨j.1, hj⟩
        else ιI1 (mkDupA t.1.2 t.2.2)
      map_add' := fun t₁ t₂ => funext fun j => by
        change (if hj : j.1 < s then ιP0_M (mkDupA (t₁ + t₂).1.1 (t₁ + t₂).2.1) ⟨j.1, hj⟩
            else ιI1 (mkDupA (t₁ + t₂).1.2 (t₁ + t₂).2.2)) =
          (if hj : j.1 < s then ιP0_M (mkDupA t₁.1.1 t₁.2.1) ⟨j.1, hj⟩ else ιI1 (mkDupA t₁.1.2 t₁.2.2)) +
          (if hj : j.1 < s then ιP0_M (mkDupA t₂.1.1 t₂.2.1) ⟨j.1, hj⟩ else ιI1 (mkDupA t₂.1.2 t₂.2.2))
        split_ifs with hj
        · exact congrFun (map_add ιP0_M (mkDupA t₁.1.1 t₁.2.1) (mkDupA t₂.1.1 t₂.2.1)) ⟨j.1, hj⟩
        · exact map_add ιI1 (mkDupA t₁.1.2 t₁.2.2) (mkDupA t₂.1.2 t₂.2.2)
      map_smul' := fun a t => funext fun j => by
        change (if hj : j.1 < s then ιP0_M (mkDupA (a • t).1.1 (a • t).2.1) ⟨j.1, hj⟩
            else ιI1 (mkDupA (a • t).1.2 (a • t).2.2)) =
          a • (if hj : j.1 < s then ιP0_M (mkDupA t.1.1 t.2.1) ⟨j.1, hj⟩ else ιI1 (mkDupA t.1.2 t.2.2))
        split_ifs with hj
        · exact congrFun (map_smul ιP0_M a (mkDupA t.1.1 t.2.1)) ⟨j.1, hj⟩
        · exact map_smul ιI1 a (mkDupA t.1.2 t.2.2) }
  let πT : M' →ₗ[AlgA k] T :=
    { toFun := fun u =>
        let p0 := πP0_M (fun i : Fin s => u ⟨i.1, by omega⟩)
        let p1 := πI1 (u ⟨s, by omega⟩)
        mkDupA (p0.1, p1.1) (p0.2, p1.2)
      map_add' := fun u v => by
        have h0 := map_add πP0_M (fun i : Fin s => u ⟨i.1, by omega⟩) (fun i : Fin s => v ⟨i.1, by omega⟩)
        have h1 := map_add πI1 (u ⟨s, by omega⟩) (v ⟨s, by omega⟩)
        have h01 : (πP0_M fun i : Fin s => (u + v) ⟨i.1, by omega⟩).1 =
            (πP0_M fun i : Fin s => u ⟨i.1, by omega⟩).1 + (πP0_M fun i : Fin s => v ⟨i.1, by omega⟩).1 :=
          congrArg Prod.fst h0
        have h02 : (πP0_M fun i : Fin s => (u + v) ⟨i.1, by omega⟩).2 =
            (πP0_M fun i : Fin s => u ⟨i.1, by omega⟩).2 + (πP0_M fun i : Fin s => v ⟨i.1, by omega⟩).2 :=
          congrArg Prod.snd h0
        have h11 : (πI1 ((u + v) ⟨s, by omega⟩)).1 = (πI1 (u ⟨s, by omega⟩)).1 + (πI1 (v ⟨s, by omega⟩)).1 :=
          congrArg Prod.fst h1
        have h12 : (πI1 ((u + v) ⟨s, by omega⟩)).2 = (πI1 (u ⟨s, by omega⟩)).2 + (πI1 (v ⟨s, by omega⟩)).2 :=
          congrArg Prod.snd h1
        exact Prod.ext (Prod.ext h01 h11) (Prod.ext h02 h12)
      map_smul' := fun a u => by
        have h0 := map_smul πP0_M a (fun i : Fin s => u ⟨i.1, by omega⟩)
        have h1 := map_smul πI1 a (u ⟨s, by omega⟩)
        have h01 : (πP0_M fun i : Fin s => (a • u) ⟨i.1, by omega⟩).1 =
            (a • πP0_M fun i : Fin s => u ⟨i.1, by omega⟩).1 := congrArg Prod.fst h0
        have h02 : (πP0_M fun i : Fin s => (a • u) ⟨i.1, by omega⟩).2 =
            (a • πP0_M fun i : Fin s => u ⟨i.1, by omega⟩).2 := congrArg Prod.snd h0
        have h11 : (πI1 ((a • u) ⟨s, by omega⟩)).1 = (a • πI1 (u ⟨s, by omega⟩)).1 := congrArg Prod.fst h1
        have h12 : (πI1 ((a • u) ⟨s, by omega⟩)).2 = (a • πI1 (u ⟨s, by omega⟩)).2 := congrArg Prod.snd h1
        exact Prod.ext (Prod.ext h01 h11) (Prod.ext h02 h12) }
  have hT_split' : ∀ t : T, πT (ιT t) = t := fun t => by
    have h0 : πP0_M (fun i : Fin s => ιT t ⟨i.1, by omega⟩) = mkDupA t.1.1 t.2.1 := by
      have harg : (fun i : Fin s => ιT t ⟨i.1, by omega⟩) = ιP0_M (mkDupA t.1.1 t.2.1) :=
        funext fun i => dif_pos i.2
      rw [harg]; exact LinearMap.congr_fun hP0_split (mkDupA t.1.1 t.2.1)
    have h1 : πI1 (ιT t ⟨s, by omega⟩) = mkDupA t.1.2 t.2.2 := by
      have harg : ιT t ⟨s, by omega⟩ = ιI1 (mkDupA t.1.2 t.2.2) := dif_neg (lt_irrefl s)
      rw [harg]; exact LinearMap.congr_fun hI1_split (mkDupA t.1.2 t.2.2)
    have h01 := congrArg Prod.fst h0
    have h02 := congrArg Prod.snd h0
    have h11 := congrArg Prod.fst h1
    have h12 := congrArg Prod.snd h1
    exact Prod.ext (Prod.ext h01 h11) (Prod.ext h02 h12)
  -- 4. Corner isomorphism `EAlg k ≃+* p End(M') p`
  let Γ := Module.End (AlgA k) M'
  let p : Γ := ιT ∘ₗ πT
  have hp : p * p = p := LinearMap.ext fun u => by
    change ιT (πT (ιT (πT u))) = ιT (πT u)
    rw [hT_split']
  have hM'_comm : SMulCommClass (AlgA k) ℚ M' := ⟨fun a q u => funext fun j => by
    change a • algebraMap ℚ (AlgA k) q • u j = algebraMap ℚ (AlgA k) q • a • u j
    rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
  have hM_finQ : Module.Finite ℚ M := Module.Finite.trans (AlgA k) M
  have hM'_finQ : Module.Finite ℚ M' := inferInstance
  have hΓ_finQ : Module.Finite ℚ Γ := Helper3.finite_hom (A := AlgA k) ℚ
  have hE_comm : SMulCommClass (EvenExt k) ℚ (EvenExt k × OddExt k) := ⟨fun r q x => by
    rw [← algebraMap_smul (EvenExt k) q x, ← mul_smul, ← Algebra.commutes q r, mul_smul, algebraMap_smul]⟩
  have hEO_finE : Module.Finite (EvenExt k) (EvenExt k × OddExt k) :=
    Module.Finite.of_restrictScalars_finite ℚ (EvenExt k) (EvenExt k × OddExt k)
  have hE_finQ : Module.Finite ℚ (EAlg k) := Helper3.finite_hom (A := EvenExt k) ℚ
  let ιE : EAlg k →ₗ[ℚ] Γ :=
    { toFun := fun φ => ιT ∘ₗ dupAMap k φ ∘ₗ πT
      map_add' := fun φ ψ => LinearMap.ext fun u => by
        change ιT (dupAMap k (φ + ψ) (πT u)) = ιT (dupAMap k φ (πT u)) + ιT (dupAMap k ψ (πT u))
        rw [← map_add]; rfl
      map_smul' := fun q φ => LinearMap.ext fun u => by
        change ιT (dupAMap k (q • φ) (πT u)) = q • ιT (dupAMap k φ (πT u))
        have hq : dupAMap k (q • φ) (πT u) = (algebraMap ℚ (AlgA k) q) • dupAMap k φ (πT u) :=
          Prod.ext
            (by change q • (φ (πT u).1) = algebraMap ℚ (EvenExt k) q • (φ (πT u).1); rw [algebraMap_smul])
            (by change q • (φ (πT u).2) = (0 : EvenExt k) • (φ (πT u).1) + algebraMap ℚ (EvenExt k) q • (φ (πT u).2)
                rw [zero_smul, zero_add, algebraMap_smul])
        rw [hq, map_smul]; rfl }
  let πE : Γ →ₗ[ℚ] EAlg k :=
    { toFun := fun f =>
        { toFun := fun x => (πT (f (ιT (mkDupA x 0)))).1
          map_add' := fun x y => by
            have : mkDupA (x + y) (0 : EvenExt k × OddExt k) = mkDupA x 0 + mkDupA y 0 :=
              Prod.ext rfl (add_zero 0).symm
            rw [this, map_add, map_add, map_add]; rfl
          map_smul' := fun r x => by
            have h1 : mkDupA (r • x) (0 : EvenExt k × OddExt k) = (⟨r, 0, 0⟩ : AlgA k) • mkDupA x 0 :=
              Prod.ext (by change r • x = r • x; rfl)
                (by change (0 : EvenExt k × OddExt k) = (0 : EvenExt k) • x + (0 : EvenExt k) • 0; simp)
            rw [h1, map_smul, map_smul, map_smul]; rfl }
      map_add' := fun f g => LinearMap.ext fun x => by
        change (πT ((f + g) (ιT (mkDupA x 0)))).1 = (πT (f (ιT (mkDupA x 0)))).1 + (πT (g (ιT (mkDupA x 0)))).1
        rw [LinearMap.add_apply, map_add]; rfl
      map_smul' := fun q f => LinearMap.ext fun x => by
        change (πT ((q • f) (ιT (mkDupA x 0)))).1 = q • (πT (f (ιT (mkDupA x 0)))).1
        change (πT ((algebraMap ℚ (AlgA k) q) • f (ιT (mkDupA x 0)))).1 = _
        rw [map_smul]
        change algebraMap ℚ (EvenExt k) q • _ = _
        rw [algebraMap_smul] }
  have hι1 : ιE 1 = p := LinearMap.ext fun u => rfl
  have hιmul : ∀ φ ψ, ιE (φ * ψ) = ιE φ * ιE ψ := fun φ ψ => LinearMap.ext fun u => by
    change ιT (dupAMap k (φ * ψ) (πT u)) = ιT (dupAMap k φ (πT (ιT (dupAMap k ψ (πT u)))))
    rw [hT_split']; rfl
  have hπι : ∀ φ, πE (ιE φ) = φ := fun φ => LinearMap.ext fun x => by
    change (πT (ιT (dupAMap k φ (πT (ιT (mkDupA x 0)))))).1 = φ x
    rw [hT_split', hT_split']; rfl
  have hιπ : ∀ f, p * f * p = ιE (πE f) := fun f => LinearMap.ext fun u => by
    change ιT (πT (f (ιT (πT u)))) = ιT (dupAMap k (πE f) (πT u))
    congr 1
    let g : T →ₗ[AlgA k] T := πT ∘ₗ f ∘ₗ ιT
    have hg_eq : ∀ t : T, g t = mkDupA (πE f t.1) (πE f t.2) := fun t => by
      have hfst : (g t).1 = πE f t.1 := by
        have h := congrArg Prod.fst (g.map_smul (⟨1, 0, 0⟩ : AlgA k) t)
        have h1 : (⟨1, 0, 0⟩ : AlgA k) • t = mkDupA t.1 0 :=
          Prod.ext (one_smul _ _) (by change (0 : EvenExt k) • t.1 + (0 : EvenExt k) • t.2 = 0; simp)
        have h2 : ((⟨1, 0, 0⟩ : AlgA k) • g t).1 = (g t).1 := one_smul _ _
        rw [h1, h2] at h; exact h.symm
      have hsnd_zero : ∀ x : EvenExt k × OddExt k, (g (mkDupA 0 x)).2 = πE f x := fun x => by
        have h := congrArg Prod.snd (g.map_smul (aArr01 1) (mkDupA x 0))
        have h1 : aArr01 1 • mkDupA x 0 = mkDupA 0 x :=
          Prod.ext (by change (0 : EvenExt k) • x = 0; rw [zero_smul])
            (by change (1 : EvenExt k) • x + (0 : EvenExt k) • (0 : EvenExt k × OddExt k) = x; simp)
        have h2 : (aArr01 1 • g (mkDupA x 0)).2 = (g (mkDupA x 0)).1 := by
          change (1 : EvenExt k) • (g (mkDupA x 0)).1 + (0 : EvenExt k) • (g (mkDupA x 0)).2 = _; simp
        rw [h1, h2] at h; exact h
      have hsnd : (g t).2 = πE f t.2 := by
        have h := congrArg Prod.snd (g.map_smul (aDiag1 1) t)
        have h1 : aDiag1 1 • t = mkDupA 0 t.2 :=
          Prod.ext (by change (0 : EvenExt k) • t.1 = 0; rw [zero_smul])
            (by change (0 : EvenExt k) • t.1 + (1 : EvenExt k) • t.2 = t.2; simp)
        have h2 : (aDiag1 1 • g t).2 = (g t).2 := by
          change (0 : EvenExt k) • (g t).1 + (1 : EvenExt k) • (g t).2 = _; simp
        rw [h1, h2] at h
        exact h.symm.trans (hsnd_zero t.2)
      exact Prod.ext hfst hsnd
    exact hg_eq (πT u)
  exact corner_res_of_glDimLE p hp ιE πE hι1 hιmul hπι hιπ (glDimLE_end_fin_pow M s e hgl)

end LowerBound

end PartLowerCorner


section PartLowerXMod

namespace LowerBound

open ExtData UpperBound Finset BigOperators

section ExtCAlg

variable {k : ℕ} {C : Type} [CommRing C] [Algebra ℚ C]

/-- Exterior algebra `Λ(C^{2k+1})` over any commutative `ℚ`-algebra `C`. -/
abbrev ExtC (k : ℕ) (C : Type) : Type := Finset (Fin (2 * k + 1)) → C

def ebC {k : ℕ} {C : Type} [CommRing C] (S : Finset (Fin (2 * k + 1))) : ExtC k C :=
  fun T => if T = S then 1 else 0

def extMulC (x y : ExtC k C) : ExtC k C :=
  fun S => ∑ A ∈ S.powerset, algebraMap ℚ C (extSign A (S \ A)) * x A * y (S \ A)

def embC (x : ExtAlg (2 * k + 1)) : ExtC k C :=
  fun S => algebraMap ℚ C (x S)

lemma extMulC_zero_left (y : ExtC k C) : extMulC (0 : ExtC k C) y = 0 := by
  funext S; simp [extMulC]

lemma extMulC_zero_right (x : ExtC k C) : extMulC x (0 : ExtC k C) = 0 := by
  funext S; simp [extMulC]

lemma extMulC_add_left (x₁ x₂ y : ExtC k C) :
    extMulC (x₁ + x₂) y = extMulC x₁ y + extMulC x₂ y := by
  funext S
  simp only [extMulC, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma extMulC_add_right (x y₁ y₂ : ExtC k C) :
    extMulC x (y₁ + y₂) = extMulC x y₁ + extMulC x y₂ := by
  funext S
  simp only [extMulC, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma extMulC_sub_left (x₁ x₂ y : ExtC k C) :
    extMulC (x₁ - x₂) y = extMulC x₁ y - extMulC x₂ y := by
  funext S
  simp only [extMulC, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma extMulC_sub_right (x y₁ y₂ : ExtC k C) :
    extMulC x (y₁ - y₂) = extMulC x y₁ - extMulC x y₂ := by
  funext S
  simp only [extMulC, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma extMulC_smul_left (c : C) (x y : ExtC k C) :
    extMulC (c • x) y = c • extMulC x y := by
  funext S
  simp only [extMulC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma extMulC_smul_right (c : C) (x y : ExtC k C) :
    extMulC x (c • y) = c • extMulC x y := by
  funext S
  simp only [extMulC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

lemma extMulC_neg_left (x y : ExtC k C) : extMulC (-x) y = -extMulC x y := by
  have := extMulC_smul_left (-1 : C) x y
  simpa using this

lemma extMulC_neg_right (x y : ExtC k C) : extMulC x (-y) = -extMulC x y := by
  have := extMulC_smul_right (-1 : C) x y
  simpa using this

lemma extMulC_sum_left {α : Type} (s : Finset α) (f : α → ExtC k C) (y : ExtC k C) :
    extMulC (∑ a ∈ s, f a) y = ∑ a ∈ s, extMulC (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extMulC_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, extMulC_add_left, ih, Finset.sum_insert ha]

lemma extMulC_sum_right {α : Type} (s : Finset α) (x : ExtC k C) (f : α → ExtC k C) :
    extMulC x (∑ a ∈ s, f a) = ∑ a ∈ s, extMulC x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extMulC_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, extMulC_add_right, ih, Finset.sum_insert ha]

lemma extMulC_eb_left (A : Finset (Fin (2 * k + 1))) (y : ExtC k C) (S : Finset (Fin (2 * k + 1))) :
    extMulC (ebC A) y S = if A ⊆ S then algebraMap ℚ C (extSign A (S \ A)) * y (S \ A) else 0 := by
  unfold extMulC ebC
  by_cases hAS : A ⊆ S
  · rw [if_pos hAS, Finset.sum_eq_single A]
    · simp
    · intro B _ hBA; simp [hBA]
    · intro h; exact absurd (Finset.mem_powerset.2 hAS) h
  · rw [if_neg hAS]
    refine Finset.sum_eq_zero fun B hB => ?_
    have hBA : B ≠ A := fun h => hAS (h ▸ Finset.mem_powerset.1 hB)
    simp [hBA]

lemma extMulC_eb_right (x : ExtC k C) (B : Finset (Fin (2 * k + 1))) (S : Finset (Fin (2 * k + 1))) :
    extMulC x (ebC B) S = if B ⊆ S then algebraMap ℚ C (extSign (S \ B) B) * x (S \ B) else 0 := by
  unfold extMulC ebC
  by_cases hBS : B ⊆ S
  · rw [if_pos hBS, Finset.sum_eq_single (S \ B)]
    · have hsd : S \ (S \ B) = B := Finset.sdiff_sdiff_eq_self hBS
      simp [hsd]
    · intro A hA hne
      have hsub : A ⊆ S := Finset.mem_powerset.1 hA
      have hne' : S \ A ≠ B := fun h => hne (by rw [← h, Finset.sdiff_sdiff_eq_self hsub])
      simp [hne']
    · intro h; exact absurd (Finset.mem_powerset.2 Finset.sdiff_subset) h
  · rw [if_neg hBS]
    refine Finset.sum_eq_zero fun A _ => ?_
    have hne : S \ A ≠ B := fun h => hBS (h ▸ Finset.sdiff_subset)
    simp [hne]

lemma extMulC_eb_eb (A B : Finset (Fin (2 * k + 1))) :
    extMulC (ebC (k := k) (C := C) A) (ebC B) =
      algebraMap ℚ C (extSign A B) • ebC (A ∪ B) := by
  funext S
  rw [extMulC_eb_left]
  simp only [Pi.smul_apply, smul_eq_mul, ebC]
  by_cases hd : Disjoint A B
  · by_cases hS : S = A ∪ B
    · subst hS
      rw [if_pos Finset.subset_union_left, if_pos rfl, Finset.union_sdiff_cancel_left hd,
        if_pos rfl, mul_one]
    · rw [if_neg hS, mul_zero]
      split_ifs with hAS hsd
      · exfalso; apply hS; rw [← hsd, Finset.union_sdiff_of_subset hAS]
      · simp
      · rfl
  · rw [extSign_of_not_disjoint hd, map_zero, zero_mul]
    split_ifs with hAS hsd
    · exfalso; exact hd (hsd ▸ disjoint_sdiff_self_right)
    · simp
    · rfl

lemma extC_eq_sum_eb (x : ExtC k C) : x = ∑ A : Finset (Fin (2 * k + 1)), x A • ebC A := by
  funext S
  rw [Finset.sum_apply, Finset.sum_eq_single S]
  · simp [ebC]
  · intro A _ hne; simp [ebC, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma extSign_assoc_all {m : ℕ} (A B D : Finset (Fin m)) :
    extSign A B * extSign (A ∪ B) D = extSign B D * extSign A (B ∪ D) := by
  by_cases hAB : Disjoint A B
  · by_cases hAD : Disjoint A D
    · by_cases hBD : Disjoint B D
      · exact extSign_assoc hAB hAD hBD
      · have h1 : ¬ Disjoint (A ∪ B) D := fun h => hBD (Finset.disjoint_union_left.1 h).2
        rw [extSign_of_not_disjoint h1, extSign_of_not_disjoint hBD, mul_zero, zero_mul]
    · have h1 : ¬ Disjoint (A ∪ B) D := fun h => hAD (Finset.disjoint_union_left.1 h).1
      have h2 : ¬ Disjoint A (B ∪ D) := fun h => hAD (Finset.disjoint_union_right.1 h).2
      rw [extSign_of_not_disjoint h1, extSign_of_not_disjoint h2, mul_zero, mul_zero]
  · have h2 : ¬ Disjoint A (B ∪ D) := fun h => hAB (Finset.disjoint_union_right.1 h).1
    rw [extSign_of_not_disjoint hAB, extSign_of_not_disjoint h2, zero_mul, mul_zero]

lemma extMulC_assoc (x y z : ExtC k C) :
    extMulC (extMulC x y) z = extMulC x (extMulC y z) := by
  conv_lhs => rw [extC_eq_sum_eb x, extC_eq_sum_eb y, extC_eq_sum_eb z]
  conv_rhs => rw [extC_eq_sum_eb x, extC_eq_sum_eb y, extC_eq_sum_eb z]
  simp only [extMulC_sum_left, extMulC_sum_right, extMulC_smul_left, extMulC_smul_right,
    extMulC_eb_eb, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.union_assoc]
  congr 1
  have h1 := congrArg (algebraMap ℚ C) (extSign_assoc_all A B D)
  simp only [map_mul] at h1
  linear_combination (z D * y B * x A) * h1

lemma extSign_comm_all {m : ℕ} (A B : Finset (Fin m)) :
    extSign B A = (-1 : ℚ) ^ (A.card * B.card) * extSign A B := by
  by_cases h : Disjoint A B
  · exact extSign_comm h
  · rw [extSign_of_not_disjoint h, extSign_of_not_disjoint (fun h' => h h'.symm), mul_zero]

lemma extMulC_comm_of_even (r x : ExtC k C) (hr : ∀ A, ¬ Even A.card → r A = 0) :
    extMulC r x = extMulC x r := by
  conv_lhs => rw [extC_eq_sum_eb r, extC_eq_sum_eb x]
  conv_rhs => rw [extC_eq_sum_eb r, extC_eq_sum_eb x]
  simp only [extMulC_sum_left, extMulC_sum_right, extMulC_smul_left, extMulC_smul_right,
    extMulC_eb_eb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases hA : Even A.card
  · rw [Finset.union_comm]
    have hsign : extSign A B = extSign B A := by
      rw [extSign_comm_all B A]
      have hev : Even (B.card * A.card) := hA.mul_left _
      rw [hev.neg_one_pow, one_mul]
    rw [hsign]
    congr 1; ring
  · rw [hr A hA]; simp

lemma extMulC_deg1_anticomm (u v : ExtC k C)
    (hu : ∀ A, A.card ≠ 1 → u A = 0) (hv : ∀ B, B.card ≠ 1 → v B = 0) :
    extMulC u v = -extMulC v u := by
  conv_lhs => rw [extC_eq_sum_eb u, extC_eq_sum_eb v]
  conv_rhs => rw [extC_eq_sum_eb u, extC_eq_sum_eb v]
  simp only [extMulC_sum_left, extMulC_sum_right, extMulC_smul_left, extMulC_smul_right,
    extMulC_eb_eb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hA : A.card = 1
  · by_cases hB : B.card = 1
    · rw [Finset.union_comm, ← neg_smul]
      have hsign : extSign A B = -extSign B A := by
        rw [extSign_comm_all B A, hA, hB]; simp
      rw [hsign, map_neg]
      congr 1; ring
    · rw [hv B hB]; simp
  · rw [hu A hA]; simp

lemma extMulC_deg1_self (v : ExtC k C) (hv : ∀ A, A.card ≠ 1 → v A = 0) :
    extMulC v v = 0 := by
  have hanti := extMulC_deg1_anticomm v v hv hv
  funext S
  have h2 : (2 : ℚ) • (extMulC v v S) = 0 := by
    have h1 : extMulC v v S + extMulC v v S = 0 := by
      have := congrFun hanti S
      simp only [Pi.neg_apply] at this
      exact add_eq_zero_iff_eq_neg.2 this
    rw [Algebra.smul_def]
    calc algebraMap ℚ C 2 * extMulC v v S = (1 + 1) * extMulC v v S := by
          rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
      _ = extMulC v v S + extMulC v v S := by ring
      _ = 0 := h1
  have hhalf := congrArg (fun z : C => algebraMap ℚ C (2⁻¹ : ℚ) * z) h2
  rw [mul_zero, Algebra.smul_def, ← mul_assoc, ← map_mul] at hhalf
  norm_num at hhalf
  exact hhalf

lemma extSign_singleton_zero (S : Finset (Fin (2 * k + 1))) (h0 : (0 : Fin (2 * k + 1)) ∉ S) :
    extSign {0} S = 1 := by
  have hd : Disjoint ({0} : Finset (Fin (2 * k + 1))) S := Finset.disjoint_singleton_left.2 h0
  rw [extSign, if_pos hd]
  have hempty : (({0} ×ˢ S).filter (fun p => p.2 < p.1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    have hp1 : p.1 = 0 := Finset.mem_singleton.1 (Finset.mem_product.1 hp).1
    rw [hp1]; exact not_lt.2 (Fin.zero_le p.2)
  rw [hempty, Finset.card_empty, pow_zero]

/-- Split any `z : ExtC k C` into `noZero z + ebC {0} * stripZero z`. -/
def noZero (z : ExtC k C) : ExtC k C := fun S => if (0 : Fin (2 * k + 1)) ∈ S then 0 else z S
def stripZero (z : ExtC k C) : ExtC k C := fun S => if (0 : Fin (2 * k + 1)) ∈ S then 0 else z (insert 0 S)

lemma split_zero (z : ExtC k C) : z = noZero z + extMulC (ebC {0}) (stripZero z) := by
  funext S
  rw [Pi.add_apply, extMulC_eb_left]
  by_cases h0 : (0 : Fin (2 * k + 1)) ∈ S
  · have hsub : ({0} : Finset (Fin (2 * k + 1))) ⊆ S := Finset.singleton_subset_iff.2 h0
    have h0_not : (0 : Fin (2 * k + 1)) ∉ S \ {0} := by simp
    have hins : insert 0 (S \ {0}) = S := by ext x; simp; by_cases hx : x = 0 <;> simp [hx, h0]
    simp only [noZero, stripZero, if_pos h0, zero_add, if_pos hsub, if_neg h0_not,
      extSign_singleton_zero (S \ {0}) h0_not, map_one, one_mul, hins]
  · have hnsub : ¬ ({0} : Finset (Fin (2 * k + 1))) ⊆ S := by simp [h0]
    simp only [noZero, if_neg h0, if_neg hnsub, add_zero]

/-- The degree-1 element `wC a = ∑ a_j e_{j+1}` and `vC a = e_0 + wC a`. -/
def wC (a : Fin (2 * k - 1) → C) : ExtC k C :=
  ∑ j : Fin (2 * k - 1), a j • ebC {⟨j.1 + 1, by omega⟩}

def vC (a : Fin (2 * k - 1) → C) : ExtC k C :=
  ebC {0} + wC a

lemma wC_deg1 (a : Fin (2 * k - 1) → C) (S : Finset (Fin (2 * k + 1))) (hS : S.card ≠ 1) :
    wC a S = 0 := by
  rw [wC, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : S ≠ {⟨j.1 + 1, by omega⟩} := fun h => hS (by rw [h]; simp)
  simp [ebC, hne]

lemma vC_deg1 (a : Fin (2 * k - 1) → C) (S : Finset (Fin (2 * k + 1))) (hS : S.card ≠ 1) :
    vC a S = 0 := by
  rw [vC, Pi.add_apply, wC_deg1 a S hS, add_zero]
  have hne : S ≠ {0} := fun h => hS (by rw [h]; simp)
  simp [ebC, hne]

lemma wC_no_zero (a : Fin (2 * k - 1) → C) (S : Finset (Fin (2 * k + 1))) (h0 : (0 : Fin (2 * k + 1)) ∈ S) :
    wC a S = 0 := by
  rw [wC, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : S ≠ {⟨j.1 + 1, by omega⟩} := fun h => by
    rw [h, Finset.mem_singleton] at h0
    have := congrArg Fin.val h0; simp at this
  simp [ebC, hne]

lemma extMulC_no_zero_pres {x y : ExtC k C}
    (hx : ∀ S, (0 : Fin (2 * k + 1)) ∈ S → x S = 0)
    (hy : ∀ S, (0 : Fin (2 * k + 1)) ∈ S → y S = 0)
    (S : Finset (Fin (2 * k + 1))) (h0 : (0 : Fin (2 * k + 1)) ∈ S) :
    extMulC x y S = 0 := by
  unfold extMulC
  refine Finset.sum_eq_zero fun A hA => ?_
  by_cases h0A : (0 : Fin (2 * k + 1)) ∈ A
  · rw [hx A h0A, mul_zero, zero_mul]
  · have h0B : (0 : Fin (2 * k + 1)) ∈ S \ A := Finset.mem_sdiff.2 ⟨h0, h0A⟩
    rw [hy (S \ A) h0B, mul_zero]

/-- Basis of `XMod k C a`: subsets `S` of `Fin (2k+1)` not containing `0` with `|S| ≤ 2k - 1`. -/
abbrev BasisX (k : ℕ) : Type :=
  { S : Finset (Fin (2 * k + 1)) // (0 : Fin (2 * k + 1)) ∉ S ∧ S.card ≤ 2 * k - 1 }

/-- The `EAlg k`-module `XMod k C a`, free over `C` on `BasisX k`. -/
structure XMod (k : ℕ) (C : Type) (a : Fin (2 * k - 1) → C) where
  val : BasisX k → C

namespace XMod

lemma ext {a : Fin (2 * k - 1) → C} {x y : XMod k C a} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance (a : Fin (2 * k - 1) → C) : AddCommGroup (XMod k C a) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = ((n : ℕ) : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n : ℤ) • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

instance (a : Fin (2 * k - 1) → C) : Module C (XMod k C a) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

instance (a : Fin (2 * k - 1) → C) : Module ℚ (XMod k C a) where
  smul q x := ⟨(algebraMap ℚ C q) • x.val⟩
  one_smul x := ext (by change algebraMap ℚ C 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul q₁ q₂ x := ext (by
    change algebraMap ℚ C (q₁ * q₂) • x.val = algebraMap ℚ C q₁ • (algebraMap ℚ C q₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero q := ext (smul_zero _)
  smul_add q x y := ext (smul_add _ _ _)
  add_smul q₁ q₂ x := ext (by
    change algebraMap ℚ C (q₁ + q₂) • x.val = algebraMap ℚ C q₁ • x.val + algebraMap ℚ C q₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := ext (by change algebraMap ℚ C 0 • x.val = 0; rw [map_zero, zero_smul])

instance (a : Fin (2 * k - 1) → C) : IsScalarTower ℚ C (XMod k C a) :=
  ⟨fun q c x => ext (by
    change (q • c) • x.val = algebraMap ℚ C q • (c • x.val)
    exact (congrArg (fun t : C => t • x.val) (Algebra.smul_def q c)).trans (mul_smul _ _ _))⟩

@[simp] lemma zero_val {a : Fin (2 * k - 1) → C} : (0 : XMod k C a).val = 0 := rfl
@[simp] lemma add_val {a : Fin (2 * k - 1) → C} (x y : XMod k C a) : (x + y).val = x.val + y.val := rfl
@[simp] lemma sub_val {a : Fin (2 * k - 1) → C} (x y : XMod k C a) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_C_val {a : Fin (2 * k - 1) → C} (c : C) (x : XMod k C a) : (c • x).val = c • x.val := rfl

end XMod

/-- Projection `projX a : ExtC k C →ₗ[C] XMod k C a` and section `inclX`. -/
def projX (a : Fin (2 * k - 1) → C) : ExtC k C →ₗ[C] XMod k C a where
  toFun z := ⟨fun S => (noZero z - extMulC (wC a) (stripZero z)) S.1⟩
  map_add' z₁ z₂ := XMod.ext (funext fun S => by
    have h1 : noZero (z₁ + z₂) = noZero z₁ + noZero z₂ := funext fun T => by
      simp only [noZero, Pi.add_apply]; split_ifs <;> simp
    have h2 : stripZero (z₁ + z₂) = stripZero z₁ + stripZero z₂ := funext fun T => by
      simp only [stripZero, Pi.add_apply]; split_ifs <;> simp
    rw [h1, h2, extMulC_add_right]
    simp only [XMod.add_val, Pi.sub_apply, Pi.add_apply]; ring)
  map_smul' c z := XMod.ext (funext fun S => by
    have h1 : noZero (c • z) = c • noZero z := funext fun T => by
      simp only [noZero, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    have h2 : stripZero (c • z) = c • stripZero z := funext fun T => by
      simp only [stripZero, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [h1, h2, extMulC_smul_right]
    simp only [XMod.smul_C_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

def inclX (a : Fin (2 * k - 1) → C) : XMod k C a →ₗ[C] ExtC k C where
  toFun x S := if h : (0 : Fin (2 * k + 1)) ∉ S ∧ S.card ≤ 2 * k - 1 then x.val ⟨S, h⟩ else 0
  map_add' x y := funext fun S => by
    simp only [XMod.add_val, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := funext fun S => by
    simp only [XMod.smul_C_val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma projX_inclX (a : Fin (2 * k - 1) → C) (x : XMod k C a) : projX a (inclX a x) = x := by
  apply XMod.ext; funext S
  have hstrip : stripZero (inclX a x) = 0 := funext fun T => by
    simp only [stripZero, inclX, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h0 h1
    · rfl
    · exact absurd (Finset.mem_insert_self 0 T) h1.1
    · rfl
  change (noZero (inclX a x) - extMulC (wC a) (stripZero (inclX a x))) S.1 = x.val S
  rw [hstrip, extMulC_zero_right, sub_zero]
  simp [noZero, inclX, S.2.1, S.2.2]

lemma projX_high (a : Fin (2 * k - 1) → C) {z : ExtC k C}
    (hz : ∀ S, S.card ≤ 2 * k - 1 → z S = 0) : projX a z = 0 := by
  apply XMod.ext; funext S
  change noZero z S.1 - extMulC (wC a) (stripZero z) S.1 = 0
  have h1 : noZero z S.1 = 0 := by simp [noZero, S.2.1, hz S.1 S.2.2]
  have h2 : extMulC (wC a) (stripZero z) S.1 = 0 := by
    unfold extMulC
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hA1 : A.card = 1
    · have hsub : A ⊆ S.1 := Finset.mem_powerset.1 hA
      have hcard_sd : (S.1 \ A).card = S.1.card - 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hA1]
      have h0_not : (0 : Fin (2 * k + 1)) ∉ S.1 \ A := fun h => S.2.1 (Finset.mem_sdiff.1 h).1
      have hins_le : (insert 0 (S.1 \ A)).card ≤ 2 * k - 1 := by
        rw [Finset.card_insert_of_notMem h0_not, hcard_sd]
        have hpos : 1 ≤ S.1.card := by have := Finset.card_le_card hsub; omega
        have := S.2.2; omega
      simp [stripZero, h0_not, hz _ hins_le]
    · rw [wC_deg1 a A hA1, mul_zero, zero_mul]
  rw [h1, h2, sub_self]

lemma projX_mul_vC (a : Fin (2 * k - 1) → C) (z : ExtC k C) :
    projX a (extMulC (vC a) z) = 0 := by
  have hz := split_zero z
  let z0 := noZero z
  let z1 := stripZero z
  have hz0 : ∀ S, (0 : Fin (2 * k + 1)) ∈ S → z0 S = 0 := fun S h0 => by simp [z0, noZero, h0]
  have hz1 : ∀ S, (0 : Fin (2 * k + 1)) ∈ S → z1 S = 0 := fun S h0 => by simp [z1, stripZero, h0]
  have he0_sq : extMulC (ebC (k := k) (C := C) {0}) (ebC {0}) = 0 := by
    rw [extMulC_eb_eb, extSign_of_not_disjoint (by simp), map_zero, zero_smul]
  have hanti : extMulC (wC a) (ebC {0}) = -extMulC (ebC {0}) (wC a) :=
    extMulC_deg1_anticomm (wC a) (ebC {0}) (wC_deg1 a) (fun A hA => by
      have : A ≠ {0} := fun h => hA (by rw [h]; simp)
      simp [ebC, this])
  have hprod : extMulC (vC a) z =
      extMulC (wC a) z0 + extMulC (ebC {0}) (z0 - extMulC (wC a) z1) := by
    conv_lhs => rw [hz, vC, extMulC_add_left, extMulC_add_right, extMulC_add_right]
    rw [← extMulC_assoc, he0_sq, extMulC_zero_left, add_zero, ← extMulC_assoc, hanti,
      extMulC_neg_left, extMulC_assoc, extMulC_sub_right]
    abel
  have hu0 : noZero (extMulC (vC a) z) = extMulC (wC a) z0 := by
    funext S
    rw [hprod]
    by_cases h0 : (0 : Fin (2 * k + 1)) ∈ S
    · simp [noZero, h0, extMulC_no_zero_pres (wC_no_zero a) hz0 S h0]
    · simp only [noZero, if_neg h0, Pi.add_apply, extMulC_eb_left]
      have hnsub : ¬ ({0} : Finset (Fin (2 * k + 1))) ⊆ S := by simp [h0]
      rw [if_neg hnsub, add_zero]
  have hu1 : stripZero (extMulC (vC a) z) = z0 - extMulC (wC a) z1 := by
    funext S
    rw [hprod]
    by_cases h0 : (0 : Fin (2 * k + 1)) ∈ S
    · simp [stripZero, h0, hz0 S h0, extMulC_no_zero_pres (wC_no_zero a) hz1 S h0]
    · simp only [stripZero, if_neg h0, Pi.add_apply, extMulC_eb_left]
      have h0in : (0 : Fin (2 * k + 1)) ∈ insert 0 S := Finset.mem_insert_self 0 S
      have h1 : extMulC (wC a) z0 (insert 0 S) = 0 := extMulC_no_zero_pres (wC_no_zero a) hz0 _ h0in
      have hsub : ({0} : Finset (Fin (2 * k + 1))) ⊆ insert 0 S := by simp
      have hsd : insert 0 S \ {0} = S := by ext x; simp; by_cases hx : x = 0 <;> simp [hx, h0]
      rw [h1, zero_add, if_pos hsub, hsd, extSign_singleton_zero S h0, map_one, one_mul]
  apply XMod.ext; funext S
  change (noZero (extMulC (vC a) z) - extMulC (wC a) (stripZero (extMulC (vC a) z))) S.1 = 0
  rw [hu0, hu1, extMulC_sub_right, ← extMulC_assoc, extMulC_deg1_self (wC a) (wC_deg1 a),
    extMulC_zero_left, sub_zero, sub_self, Pi.zero_apply]

lemma sub_inclX_projX_decomp (a : Fin (2 * k - 1) → C) (z : ExtC k C) :
    ∃ (u top : ExtC k C),
      z - inclX a (projX a z) = extMulC (vC a) u + top ∧
      (∀ S, S.card ≤ 2 * k - 1 → top S = 0) := by
  let q := noZero z - extMulC (wC a) (stripZero z)
  let top : ExtC k C := fun S => if (0 : Fin (2 * k + 1)) ∉ S ∧ 2 * k - 1 < S.card then q S else 0
  refine ⟨stripZero z, top, ?_, fun S hS => by simp only [top]; split_ifs with h <;> [omega; rfl]⟩
  have h1 : z = q + extMulC (vC a) (stripZero z) := by
    conv_lhs => rw [split_zero z]
    rw [vC, extMulC_add_left]
    simp only [q]; abel
  have hq : q = inclX a (projX a z) + top := by
    funext S
    simp only [Pi.add_apply, inclX, projX, top, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : (0 : Fin (2 * k + 1)) ∈ S
    · have hq0 : q S = 0 := by
        simp only [q, Pi.sub_apply, noZero, if_pos h0, zero_sub, neg_eq_zero]
        exact extMulC_no_zero_pres (wC_no_zero a) (fun T hT => by simp [stripZero, hT]) S h0
      simp [h0, hq0]
    · by_cases hle : S.card ≤ 2 * k - 1
      · have hnot : ¬ (2 * k - 1 < S.card) := by omega
        simp [h0, hle, hnot, q]
      · have hgt : 2 * k - 1 < S.card := by omega
        simp [h0, hle, hgt]
  have h2 := h1.trans (congrArg (fun t => t + extMulC (vC a) (stripZero z)) hq)
  refine sub_eq_iff_eq_add.2 (h2.trans ?_)
  change inclX a (projX a z) + top + extMulC (vC a) (stripZero z) =
    extMulC (vC a) (stripZero z) + top + inclX a (projX a z)
  abel

/-- Convert `φ : EAlg k = End_{R_k}(R_k × D_k)` to `ExtAlg (2k+1) →ₗ[ℚ] ExtAlg (2k+1)`. -/
def toExtProd (k : ℕ) : (EvenExt k × OddExt k) ≃ₗ[ℚ] ExtAlg (2 * k + 1) where
  toFun p := EvenExt.toExt p.1 + OddExt.toExt p.2
  invFun z := (fun A => z A.1, fun B => z B.1)
  map_add' _ _ := by
    refine ExtAlg.ext fun S => ?_
    simp [EvenExt.toExt, OddExt.toExt]; split_ifs <;> ring
  map_smul' _ _ := by
    refine ExtAlg.ext fun S => ?_
    simp [EvenExt.toExt, OddExt.toExt]; split_ifs <;> ring
  left_inv p := Prod.ext
    (EvenExt.ext fun A => by
      have hno : ¬ Odd A.1.card := Nat.not_odd_iff_even.2 A.2
      simp [EvenExt.toExt, OddExt.toExt, A.2, hno])
    (OddExt.ext fun B => by
      have hne : ¬ Even B.1.card := Nat.not_even_iff_odd.2 B.2
      simp [EvenExt.toExt, OddExt.toExt, B.2, hne])
  right_inv z := ExtAlg.ext fun S => by
    by_cases hE : Even S.card
    · have hno : ¬ Odd S.card := Nat.not_odd_iff_even.2 hE
      simp [EvenExt.toExt, OddExt.toExt, hE, hno]
    · have hO : Odd S.card := Nat.not_even_iff_odd.1 hE
      simp [EvenExt.toExt, OddExt.toExt, hE, hO]

def φToExt {k : ℕ} (φ : EAlg k) : ExtAlg (2 * k + 1) →ₗ[ℚ] ExtAlg (2 * k + 1) :=
  (toExtProd k).toLinearMap ∘ₗ φ.restrictScalars ℚ ∘ₗ (toExtProd k).symm.toLinearMap

def extMapC (φ : EAlg k) : ExtC k C →ₗ[C] ExtC k C where
  toFun z S := ∑ T : Finset (Fin (2 * k + 1)), algebraMap ℚ C (φToExt φ (ExtAlg.eb T) S) * z T
  map_add' x y := funext fun S => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => mul_add _ _ _
  map_smul' c x := funext fun S => by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun T _ => by ring

lemma extMapC_eb (φ : EAlg k) (T : Finset (Fin (2 * k + 1))) :
    extMapC (C := C) φ (ebC T) = embC (φToExt φ (ExtAlg.eb T)) := by
  funext S
  change ∑ U, algebraMap ℚ C (φToExt φ (ExtAlg.eb U) S) * ebC T U = _
  rw [Finset.sum_eq_single T]
  · simp [ebC, embC]
  · intro U _ hne; simp [ebC, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma extMapC_one : extMapC (k := k) (C := C) 1 = LinearMap.id := by
  refine LinearMap.ext fun z => funext fun S => ?_
  change ∑ T, algebraMap ℚ C (φToExt 1 (ExtAlg.eb T) S) * z T = z S
  have h1 : ∀ T, φToExt (k := k) 1 (ExtAlg.eb T) = ExtAlg.eb T := fun T => by
    simp [φToExt]
  simp only [h1]
  rw [Finset.sum_eq_single S]
  · simp [ExtAlg.eb_apply]
  · intro T _ hne; simp [ExtAlg.eb_apply, hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma extMapC_mul (φ ψ : EAlg k) : extMapC (C := C) (φ * ψ) = extMapC φ ∘ₗ extMapC ψ := by
  refine LinearMap.ext fun z => funext fun S => ?_
  have hexp : ∀ y : ExtAlg (2 * k + 1), y = ∑ U : Finset (Fin (2 * k + 1)), y U • ExtAlg.eb U := fun y => by
    apply ExtAlg.ext; intro T
    rw [ExtAlg.sum_apply, Finset.sum_eq_single T]
    · simp [ExtAlg.eb_apply]
    · intro U _ hne; simp [ExtAlg.eb_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∑ T, algebraMap ℚ C (φToExt (φ * ψ) (ExtAlg.eb T) S) * z T =
    ∑ U, algebraMap ℚ C (φToExt φ (ExtAlg.eb U) S) *
      (∑ T, algebraMap ℚ C (φToExt ψ (ExtAlg.eb T) U) * z T)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hcomp : φToExt (φ * ψ) (ExtAlg.eb T) = φToExt φ (φToExt ψ (ExtAlg.eb T)) := by
    simp [φToExt]
  rw [hcomp]
  conv_lhs => rw [hexp (φToExt ψ (ExtAlg.eb T))]
  rw [map_sum, ExtAlg.sum_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [map_smul, ExtAlg.smul_apply, map_mul]; ring

lemma extMapC_add (φ ψ : EAlg k) : extMapC (C := C) (φ + ψ) = extMapC φ + extMapC ψ := by
  refine LinearMap.ext fun z => funext fun S => ?_
  change ∑ T, algebraMap ℚ C (φToExt (φ + ψ) (ExtAlg.eb T) S) * z T =
    (∑ T, algebraMap ℚ C (φToExt φ (ExtAlg.eb T) S) * z T) +
    (∑ T, algebraMap ℚ C (φToExt ψ (ExtAlg.eb T) S) * z T)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h : φToExt (φ + ψ) (ExtAlg.eb T) = φToExt φ (ExtAlg.eb T) + φToExt ψ (ExtAlg.eb T) := by
    simp [φToExt]
  rw [h, ExtAlg.add_apply, map_add, add_mul]

lemma extMapC_zero : extMapC (k := k) (C := C) 0 = 0 := by
  refine LinearMap.ext fun z => funext fun S => ?_
  have h : ∀ T, φToExt (k := k) 0 (ExtAlg.eb T) = 0 := fun T => by simp [φToExt]
  simp [extMapC, h]

lemma embC_eb (T : Finset (Fin (2 * k + 1))) :
    embC (k := k) (C := C) (ExtAlg.eb T) = ebC T :=
  funext fun U => by simp [embC, ExtAlg.eb_apply, ebC]

lemma embC_mul (x y : ExtAlg (2 * k + 1)) :
    embC (k := k) (C := C) (x * y) = extMulC (embC x) (embC y) := by
  funext S
  simp only [embC, extMulC, ExtAlg.mul_apply, map_sum, map_mul]

/-- `extMapC φ` is `EvenC`-linear! -/
lemma extMapC_even_mul (φ : EAlg k) (r x : ExtC k C) (hr : ∀ A, ¬ Even A.card → r A = 0) :
    extMapC φ (extMulC r x) = extMulC r (extMapC φ x) := by
  conv_lhs => rw [extC_eq_sum_eb r, extC_eq_sum_eb x]
  conv_rhs => rw [extC_eq_sum_eb r, extC_eq_sum_eb x]
  simp only [extMulC_sum_left, extMulC_sum_right, extMulC_smul_left, extMulC_smul_right,
    map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : Even A.card
  · congr 1; congr 1
    rw [extMulC_eb_eb, map_smul, extMapC_eb, extMapC_eb]
    have hmul : φToExt φ (ExtAlg.eb A * ExtAlg.eb B) = ExtAlg.eb A * φToExt φ (ExtAlg.eb B) := by
      let rA : EvenExt k := EvenExt.eb ⟨A, hA⟩
      have hto : ∀ z : ExtAlg (2 * k + 1),
          toExtProd k (rA • (toExtProd k).symm z) = ExtAlg.eb A * z := fun z => by
        apply ExtAlg.ext; intro S
        let zE : EvenExt k := fun U => z U.1
        let zO : OddExt k := fun U => z U.1
        change EvenExt.toExt (rA * zE) S + OddExt.toExt (rA • zO) S = (ExtAlg.eb A * z) S
        rw [EvenExt.toExt_mul, OddExt.toExt_smul, EvenExt.toExt_eb, ← ExtAlg.add_apply, ← mul_add]
        have hz : EvenExt.toExt zE + OddExt.toExt zO = z :=
          (toExtProd k).apply_symm_apply z
        rw [hz]
      have h1 : ExtAlg.eb A * ExtAlg.eb B = toExtProd k (rA • (toExtProd k).symm (ExtAlg.eb B)) :=
        (hto (ExtAlg.eb B)).symm
      have h2 : ∀ p, φToExt φ (toExtProd k p) = toExtProd k (φ p) := fun p =>
        congrArg (fun t => toExtProd k (φ t)) ((toExtProd k).symm_apply_apply p)
      rw [h1, h2, φ.map_smul]
      have h3 := hto (toExtProd k (φ ((toExtProd k).symm (ExtAlg.eb B))))
      rw [(toExtProd k).symm_apply_apply] at h3
      exact h3
    have hemb := congrArg (embC (k := k) (C := C)) hmul
    rw [ExtAlg.eb_mul_eb, map_smul, embC_mul] at hemb
    have h1 : embC (k := k) (C := C) (extSign A B • φToExt φ (ExtAlg.eb (A ∪ B))) =
        algebraMap ℚ C (extSign A B) • embC (φToExt φ (ExtAlg.eb (A ∪ B))) := by
      funext S; simp [embC]
    rw [h1, embC_eb] at hemb
    exact hemb
  · rw [hr A hA, zero_smul, zero_smul]

/-- Every `R_k`-endomorphism of `D_k` is multiplication by a unique `s ∈ R_k`. -/
lemma end_oddExt_eq_smul {k : ℕ} (ψ : OddExt k →ₗ[EvenExt k] OddExt k) :
    ∃ s : EvenExt k, ∀ d : OddExt k, ψ d = s • d := by
  let s : EvenExt k := fun A => extSign A.1 A.1ᶜ * volOdd k (ψ (OddExt.eb ⟨A.1ᶜ, by
    have hc : A.1.card + A.1ᶜ.card = 2 * k + 1 := by simp [Finset.card_add_card_compl]
    obtain ⟨a, ha⟩ := A.2; exact ⟨k - a, by omega⟩⟩))
  have hs_vol : ∀ d : OddExt k, volOdd k (s • d) = volOdd k (ψ d) := fun d => by
    conv_lhs => rw [oddExt_eq_sum_eb d]
    conv_rhs => rw [oddExt_eq_sum_eb d]
    rw [smul_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [smul_comm s (d B), (volOdd k).map_smul, LinearMap.map_smul_of_tower ψ, (volOdd k).map_smul]
    congr 1
    rw [volOdd_smul_odd_eb]
    dsimp only [s]
    have hcc : B.1ᶜᶜ = B.1 := compl_compl B.1
    have hsub : ∀ h, (⟨B.1ᶜᶜ, h⟩ : OddSet k) = B := fun h => Subtype.ext hcc
    rw [hsub, hcc, ← mul_assoc, extSign_sq disjoint_compl_left, one_mul]
  refine ⟨s, fun d => oddExt_eq_of_volOdd fun r => ?_⟩
  rw [← mul_smul, mul_comm r s, mul_smul, hs_vol, ← ψ.map_smul]

private lemma extMapC_top_zero [Fact (1 ≤ k)] (a : Fin (2 * k - 1) → C) (φ : EAlg k)
    {top : ExtC k C} (htop : ∀ S, S.card ≤ 2 * k - 1 → top S = 0) :
    projX a (extMapC φ top) = 0 := by
  have hk : 1 ≤ k := Fact.out
  refine projX_high a fun S hS => ?_
  change ∑ T, algebraMap ℚ C (φToExt φ (ExtAlg.eb T) S) * top T = 0
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T.card ≤ 2 * k - 1
  · rw [htop T hT, mul_zero]
  · have h0 : φToExt φ (ExtAlg.eb T) S = 0 := by
      have hTge : 2 * k ≤ T.card := by omega
      by_cases hTe : Even T.card
      · let tE : EvenExt k := EvenExt.eb ⟨T, hTe⟩
        have htmem : tE ∈ JSub k k := evenExt_eb_mem_JSub ⟨T, hTe⟩ hTge
        have hφt : φ (tE, 0) = (tE * (φ (1, 0)).1, tE • (φ (1, 0)).2) := by
          have h1 : ((tE, 0) : EvenExt k × OddExt k) = tE • (1, 0) :=
            Prod.ext (mul_one tE).symm (smul_zero tE).symm
          rw [h1, φ.map_smul]; rfl
        have hφe : (φ (tE, 0)).1 ∈ JSub k k := by
          rw [hφt]; simpa using JSub_mul_JSub_mem htmem (JSub_zero_top (φ (1, 0)).1)
        have hφo : (φ (tE, 0)).2 ∈ DSub k k := by
          rw [hφt]; simpa using JSub_mul_DSub_mem htmem (DSub_zero_top (φ (1, 0)).2)
        have hto_eq : φToExt φ (ExtAlg.eb T) = EvenExt.toExt (φ (tE, 0)).1 + OddExt.toExt (φ (tE, 0)).2 := by
          change toExtProd k (φ ((toExtProd k).symm (ExtAlg.eb T))) = _
          have hsym : (toExtProd k).symm (ExtAlg.eb T) = (tE, 0) := by
            apply (toExtProd k).injective
            rw [(toExtProd k).apply_symm_apply]
            change ExtAlg.eb T = EvenExt.toExt tE + OddExt.toExt 0
            rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
          rw [hsym]; rfl
        rw [hto_eq, ExtAlg.add_apply]
        by_cases hSe : Even S.card
        · have hno : ¬ Odd S.card := Nat.not_odd_iff_even.2 hSe
          simp only [EvenExt.toExt, OddExt.toExt, hSe, hno, dite_true, dite_false, add_zero]
          exact hφe ⟨S, hSe⟩ (by dsimp; omega)
        · have hSo : Odd S.card := Nat.not_even_iff_odd.1 hSe
          simp only [EvenExt.toExt, OddExt.toExt, hSe, hSo, dite_true, dite_false, zero_add]
          exact hφo ⟨S, hSo⟩ (by dsimp; omega)
      · have hTo : Odd T.card := Nat.not_even_iff_odd.1 hTe
        have hTk : 2 * k + 1 ≤ T.card := by obtain ⟨r, hr⟩ := hTo; omega
        let tO : OddExt k := OddExt.eb ⟨T, hTo⟩
        have htmem : tO ∈ DSub k k := oddExt_eb_mem_DSub ⟨T, hTo⟩ hTk
        have hφe : (φ (0, tO)).1 ∈ JSub k k := by
          refine mem_JSub_k_of_J1_annih fun r hr => ?_
          have h1 : ((0, r • tO) : EvenExt k × OddExt k) = r • (0, tO) :=
            Prod.ext (smul_zero r).symm rfl
          have hrt0 : r • tO = 0 :=
            DSub_k_plus_one_eq_zero (by simpa [add_comm] using JSub_mul_DSub_mem hr htmem)
          have h2 := congrArg Prod.fst (φ.map_smul r (0, tO))
          change (φ (r • (0, tO))).1 = r * (φ (0, tO)).1 at h2
          rw [← h1, hrt0, show ((0, (0 : OddExt k)) : EvenExt k × OddExt k) = 0 from rfl,
            map_zero] at h2
          exact h2.symm
        obtain ⟨s, hs⟩ := end_oddExt_eq_smul
          { toFun := fun d => (φ (0, d)).2
            map_add' := fun x y => by
              have : ((0, x + y) : EvenExt k × OddExt k) = (0, x) + (0, y) := Prod.ext (add_zero 0).symm rfl
              rw [this, map_add]; rfl
            map_smul' := fun r x => by
              have : ((0, r • x) : EvenExt k × OddExt k) = r • (0, x) := Prod.ext (smul_zero r).symm rfl
              rw [this, map_smul]; rfl }
        have hφo : (φ (0, tO)).2 ∈ DSub k k := by
          have hst : (φ (0, tO)).2 = s • tO := hs tO
          rw [hst]; simpa using JSub_mul_DSub_mem (JSub_zero_top s) htmem
        have hto_eq : φToExt φ (ExtAlg.eb T) = EvenExt.toExt (φ (0, tO)).1 + OddExt.toExt (φ (0, tO)).2 := by
          change toExtProd k (φ ((toExtProd k).symm (ExtAlg.eb T))) = _
          have hsym : (toExtProd k).symm (ExtAlg.eb T) = (0, tO) := by
            apply (toExtProd k).injective
            rw [(toExtProd k).apply_symm_apply]
            change ExtAlg.eb T = EvenExt.toExt 0 + OddExt.toExt tO
            rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
          rw [hsym]; rfl
        rw [hto_eq, ExtAlg.add_apply]
        by_cases hSe : Even S.card
        · have hno : ¬ Odd S.card := Nat.not_odd_iff_even.2 hSe
          simp only [EvenExt.toExt, OddExt.toExt, hSe, hno, dite_true, dite_false, add_zero]
          exact hφe ⟨S, hSe⟩ (by dsimp; omega)
        · have hSo : Odd S.card := Nat.not_even_iff_odd.1 hSe
          simp only [EvenExt.toExt, OddExt.toExt, hSe, hSo, dite_true, dite_false, zero_add]
          exact hφo ⟨S, hSo⟩ (by dsimp; omega)
    rw [h0, map_zero, zero_mul]

private lemma extMapC_vC_fvO_eq (a : Fin (2 * k - 1) → C) (φ : EAlg k) :
    ∃ s : EvenExt k,
      (fun S => if Odd S.card then extMapC φ (vC a) S else 0) =
        extMulC (vC a) (embC (EvenExt.toExt s)) := by
  obtain ⟨s, hs⟩ := end_oddExt_eq_smul
    { toFun := fun d => (φ (0, d)).2
      map_add' := fun x y => by
        have : ((0, x + y) : EvenExt k × OddExt k) = (0, x) + (0, y) := Prod.ext (add_zero 0).symm rfl
        rw [this, map_add]; rfl
      map_smul' := fun r x => by
        have : ((0, r • x) : EvenExt k × OddExt k) = r • (0, x) := Prod.ext (smul_zero r).symm rfl
        rw [this, map_smul]; rfl }
  refine ⟨s, ?_⟩
  have hsr : extMulC (vC a) (embC (EvenExt.toExt s)) = extMulC (embC (EvenExt.toExt s)) (vC a) :=
    (extMulC_comm_of_even (embC (EvenExt.toExt s)) (vC a) fun A hA => by
      simp [embC, EvenExt.toExt, hA]).symm
  rw [hsr]
  funext S
  by_cases hSo : Odd S.card
  · simp only [if_pos hSo, extMapC, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [extC_eq_sum_eb (vC a), extMulC_sum_right, Finset.sum_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT1 : T.card = 1
    · have hTo : Odd T.card := ⟨0, by omega⟩
      have hφT : φToExt φ (ExtAlg.eb T) S = (EvenExt.toExt s * ExtAlg.eb T) S := by
        have hsym : (toExtProd k).symm (ExtAlg.eb T) = (0, OddExt.eb ⟨T, hTo⟩) := by
          apply (toExtProd k).injective
          rw [(toExtProd k).apply_symm_apply]
          change ExtAlg.eb T = EvenExt.toExt 0 + OddExt.toExt (OddExt.eb ⟨T, hTo⟩)
          rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
        change (toExtProd k (φ ((toExtProd k).symm (ExtAlg.eb T)))) S = _
        rw [hsym]
        change EvenExt.toExt (φ (0, OddExt.eb ⟨T, hTo⟩)).1 S +
          OddExt.toExt (φ (0, OddExt.eb ⟨T, hTo⟩)).2 S = _
        have hne : ¬ Even S.card := Nat.not_even_iff_odd.2 hSo
        simp only [EvenExt.toExt, hne, dite_false, zero_add]
        have h2 : (φ (0, OddExt.eb ⟨T, hTo⟩)).2 = s • OddExt.eb ⟨T, hTo⟩ := hs (OddExt.eb ⟨T, hTo⟩)
        rw [h2, OddExt.toExt_smul, OddExt.toExt_eb]
      rw [hφT, extMulC_smul_right, Pi.smul_apply, smul_eq_mul]
      have hmul := congrFun (embC_mul (k := k) (C := C) (EvenExt.toExt s) (ExtAlg.eb T)) S
      rw [embC_eb] at hmul
      change algebraMap ℚ C ((EvenExt.toExt s * ExtAlg.eb T) S) * vC a T =
        vC a T * extMulC (embC (EvenExt.toExt s)) (ebC T) S
      rw [← hmul, mul_comm]; rfl
    · rw [vC_deg1 a T hT1, mul_zero, zero_smul, extMulC_zero_right, Pi.zero_apply]
  · simp only [if_neg hSo]
    unfold extMulC
    symm
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAe : Even A.card
    · by_cases hB1 : (S \ A).card = 1
      · exfalso; apply hSo
        have hsub : A ⊆ S := Finset.mem_powerset.1 hA
        have hc : A.card + (S \ A).card = S.card := by
          rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
        obtain ⟨r, hr⟩ := hAe; exact ⟨r, by omega⟩
      · rw [vC_deg1 a (S \ A) hB1, mul_zero]
    · simp [embC, EvenExt.toExt, hAe]

private lemma extMapC_vC_fvE_annih (a : Fin (2 * k - 1) → C) (φ : EAlg k) (i : Fin (2 * k + 1)) :
    extMulC (ebC {i}) (extMulC (vC a) (fun S => if Even S.card then extMapC φ (vC a) S else 0)) = 0 := by
  let fv := extMapC φ (vC a)
  let fvO : ExtC k C := fun S => if Odd S.card then fv S else 0
  let fvE : ExtC k C := fun S => if Even S.card then fv S else 0
  have hfv_split : fv = fvE + fvO := funext fun S => by
    simp only [fvE, fvO, Pi.add_apply]
    by_cases hE : Even S.card
    · simp [hE, Nat.not_odd_iff_even.2 hE]
    · simp [hE, Nat.not_even_iff_odd.1 hE]
  let ui : ExtC k C := extMulC (ebC {i}) (vC a)
  have hui_even : ∀ S, ¬ Even S.card → ui S = 0 := fun S hne => by
    unfold ui extMulC
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hA1 : A = {i}
    · subst hA1
      by_cases hB1 : (S \ {i}).card = 1
      · exfalso; apply hne
        have hsub : ({i} : Finset (Fin (2 * k + 1))) ⊆ S := Finset.mem_powerset.1 hA
        have hc : ({i} : Finset (Fin (2 * k + 1))).card + (S \ {i}).card = S.card := by
          rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
        simp at hc; exact ⟨1, by omega⟩
      · rw [vC_deg1 a (S \ {i}) hB1, mul_zero]
    · simp [ebC, hA1]
  have hzero_in : extMulC ui (vC a) = 0 := by
    rw [extMulC_assoc, extMulC_deg1_self (vC a) (vC_deg1 a), extMulC_zero_right]
  have hzero_out : extMulC ui fv = 0 := by
    rw [← extMapC_even_mul φ ui (vC a) hui_even, hzero_in, map_zero]
  funext S
  have hS0 := congrFun hzero_out S
  rw [hfv_split, extMulC_add_right, Pi.add_apply] at hS0
  by_cases hSe : Even S.card
  · have hodd_zero : extMulC ui fvO S = 0 := by
      unfold extMulC
      refine Finset.sum_eq_zero fun A hA => ?_
      by_cases hAe : Even A.card
      · have hsub : A ⊆ S := Finset.mem_powerset.1 hA
        have hc : A.card + (S \ A).card = S.card := by
          rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
        have hno : ¬ Odd (S \ A).card := fun hO => by
          obtain ⟨r, hr⟩ := hSe; obtain ⟨q, hq⟩ := hAe; obtain ⟨p, hp⟩ := hO; omega
        simp [fvO, hno]
      · rw [hui_even A hAe, mul_zero, zero_mul]
    rw [hodd_zero, add_zero] at hS0
    simpa [ui, extMulC_assoc] using hS0
  · have heven_zero : extMulC ui fvE S = 0 := by
      unfold extMulC
      refine Finset.sum_eq_zero fun A hA => ?_
      by_cases hAe : Even A.card
      · have hsub : A ⊆ S := Finset.mem_powerset.1 hA
        have hc : A.card + (S \ A).card = S.card := by
          rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
        have hne' : ¬ Even (S \ A).card := fun hE => hSe (by
          obtain ⟨r, hr⟩ := hAe; obtain ⟨p, hp⟩ := hE; exact ⟨r + p, by omega⟩)
        simp [fvE, hne']
      · rw [hui_even A hAe, mul_zero, zero_mul]
    simpa [ui, extMulC_assoc] using heven_zero

private lemma extMapC_vC_ker [Fact (1 ≤ k)] (a : Fin (2 * k - 1) → C) (φ : EAlg k) :
    projX a (extMapC φ (vC a)) = 0 := by
  have hk : 1 ≤ k := Fact.out
  let fv := extMapC φ (vC a)
  let fvO : ExtC k C := fun S => if Odd S.card then fv S else 0
  let fvE : ExtC k C := fun S => if Even S.card then fv S else 0
  have hfv_split : fv = fvE + fvO := funext fun S => by
    simp only [fvE, fvO, Pi.add_apply]
    by_cases hE : Even S.card
    · simp [hE, Nat.not_odd_iff_even.2 hE]
    · simp [hE, Nat.not_even_iff_odd.1 hE]
  obtain ⟨s, hfvO_eq⟩ := extMapC_vC_fvO_eq a φ
  have hfvE_ker : projX a fvE = 0 := by
    obtain ⟨u', top', hdec', htop'⟩ := sub_inclX_projX_decomp a fvE
    let w : ExtC k C := inclX a (projX a fvE)
    have hfvE_eq : fvE = w + extMulC (vC a) u' + top' := by
      have : fvE - w = extMulC (vC a) u' + top' := hdec'
      calc fvE = w + (fvE - w) := by abel
        _ = w + extMulC (vC a) u' + top' := by rw [this]; abel
    have hw_even : ∀ S, ¬ Even S.card → w S = 0 := fun S hne => by
      simp only [w, inclX, projX, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · have h1 : noZero fvE S = 0 := by simp [noZero, fvE, hne]
        have h2 : extMulC (wC a) (stripZero fvE) S = 0 := by
          unfold extMulC
          refine Finset.sum_eq_zero fun A hA => ?_
          by_cases hA1 : A.card = 1
          · have hsub : A ⊆ S := Finset.mem_powerset.1 hA
            have hc : A.card + (S \ A).card = S.card := by
              rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
            have h0n : (0 : Fin (2 * k + 1)) ∉ S \ A := fun hm => h.1 (Finset.mem_sdiff.1 hm).1
            have hne_ins : ¬ Even (insert 0 (S \ A)).card := by
              rw [Finset.card_insert_of_notMem h0n]
              intro hE; apply hne; obtain ⟨r, hr⟩ := hE; exact ⟨r, by omega⟩
            simp only [stripZero, h0n, ite_false, fvE, if_neg hne_ins, mul_zero]
          · rw [wC_deg1 a A hA1, mul_zero, zero_mul]
        rw [Pi.sub_apply, h1, h2, sub_self]
      · rfl
    apply XMod.ext; funext S
    have hS_eq : (projX a fvE).val S = w S.1 := by
      simp [w, inclX, S.2.1, S.2.2]
    rw [hS_eq]
    by_cases hSe : Even S.1.card
    · have hSle : S.1.card ≤ 2 * k - 2 := by
        obtain ⟨r, hr⟩ := hSe; have := S.2.2; omega
      have hex_i : ∃ i : Fin (2 * k + 1), i ≠ 0 ∧ i ∉ S.1 := by
        have hcard : (insert (0 : Fin (2 * k + 1)) S.1).card < (Finset.univ : Finset (Fin (2 * k + 1))).card := by
          rw [Finset.card_insert_of_notMem S.2.1, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        simp only [Finset.mem_insert, not_or] at hi
        exact ⟨i, hi.1, hi.2⟩
      obtain ⟨i, hi0, hiS⟩ := hex_i
      have h0_eq : extMulC (ebC {i}) (extMulC (vC a) fvE) (insert i (insert 0 S.1)) = 0 :=
        congrFun (extMapC_vC_fvE_annih a φ i) _
      rw [hfvE_eq, extMulC_add_right (vC a), extMulC_add_right (vC a),
        ← extMulC_assoc (vC a) (vC a) u', extMulC_deg1_self (vC a) (vC_deg1 a),
        extMulC_zero_left, add_zero, extMulC_add_right, Pi.add_apply] at h0_eq
      have htop0 : extMulC (ebC {i}) (extMulC (vC a) top') (insert i (insert 0 S.1)) = 0 := by
        rw [extMulC_eb_left]
        split_ifs with hsub
        · suffices hz : extMulC (vC a) top' (insert i (insert 0 S.1) \ {i}) = 0 by rw [hz, mul_zero]
          unfold extMulC
          refine Finset.sum_eq_zero fun A hA => ?_
          by_cases hA1 : A.card = 1
          · have hsubA : A ⊆ insert i (insert 0 S.1) \ {i} := Finset.mem_powerset.1 hA
            have hsd_card : ((insert i (insert 0 S.1) \ {i}) \ A).card ≤ 2 * k - 1 := by
              have h1 : (insert i (insert 0 S.1)).card ≤ S.1.card + 2 := by
                calc (insert i (insert 0 S.1)).card ≤ (insert 0 S.1).card + 1 := Finset.card_insert_le _ _
                  _ ≤ S.1.card + 1 + 1 := by have := Finset.card_insert_le (0 : Fin (2 * k + 1)) S.1; omega
              have h2 : (insert i (insert 0 S.1) \ {i}).card = (insert i (insert 0 S.1)).card - 1 := by
                rw [Finset.card_sdiff_of_subset hsub]; simp
              rw [Finset.card_sdiff_of_subset hsubA, hA1, h2]; omega
            rw [htop' _ hsd_card, mul_zero]
          · rw [vC_deg1 a A hA1, mul_zero, zero_mul]
        · rfl
      rw [htop0, add_zero] at h0_eq
      have hi_not : i ∉ insert 0 S.1 := by simp [hi0, hiS]
      have hsub_i : ({i} : Finset (Fin (2 * k + 1))) ⊆ insert i (insert 0 S.1) := by simp
      have hsd_i : insert i (insert 0 S.1) \ {i} = insert 0 S.1 := by
        ext x; simp; by_cases hx : x = i <;> simp [hx, hi0, hiS]
      rw [extMulC_eb_left, if_pos hsub_i, hsd_i, vC, extMulC_add_left, Pi.add_apply] at h0_eq
      have hw_no0 : ∀ T, (0 : Fin (2 * k + 1)) ∈ T → w T = 0 := fun T hT => by
        simp [w, inclX, hT]
      have hw_term : extMulC (wC a) w (insert 0 S.1) = 0 :=
        extMulC_no_zero_pres (wC_no_zero a) hw_no0 _ (Finset.mem_insert_self 0 S.1)
      have hsub_0 : ({0} : Finset (Fin (2 * k + 1))) ⊆ insert 0 S.1 := by simp
      have hsd_0 : insert 0 S.1 \ {0} = S.1 := by
        ext x; simp; by_cases hx : x = 0 <;> simp [hx, S.2.1]
      rw [hw_term, add_zero, extMulC_eb_left, if_pos hsub_0, hsd_0,
        extSign_singleton_zero S.1 S.2.1, map_one, one_mul] at h0_eq
      have hdisj_i : Disjoint ({i} : Finset (Fin (2 * k + 1))) (insert 0 S.1) :=
        Finset.disjoint_singleton_left.2 hi_not
      have hsn := extSign_sq hdisj_i
      have hres := congrArg (algebraMap ℚ C (extSign {i} (insert 0 S.1)) * ·) h0_eq
      rw [mul_zero, ← mul_assoc, ← map_mul, hsn, map_one, one_mul] at hres
      exact hres
    · exact hw_even S.1 hSe
  change projX a fv = 0
  rw [hfv_split, map_add, hfvE_ker, zero_add]
  exact (congrArg (projX a) hfvO_eq).trans (projX_mul_vC a _)

/-- Main invariance theorem: every `φ : EAlg k` preserves `ker(projX a)`! -/
lemma extMapC_preserves_ker [Fact (1 ≤ k)] (a : Fin (2 * k - 1) → C) (φ : EAlg k) {z : ExtC k C}
    (hz : projX a z = 0) : projX a (extMapC φ z) = 0 := by
  have hz_eq : z = z - inclX a (projX a z) := by rw [hz, map_zero, sub_zero]
  obtain ⟨u, top, hdecomp, htop⟩ := sub_inclX_projX_decomp a z
  rw [hz_eq, hdecomp, map_add, map_add, extMapC_top_zero a φ htop, add_zero]
  let uEven : ExtC k C := fun S => if Even S.card then u S else 0
  let uOdd : ExtC k C := fun S => if Odd S.card then u S else 0
  have hu_split : u = uEven + uOdd := funext fun S => by
    simp only [uEven, uOdd, Pi.add_apply]
    by_cases hE : Even S.card
    · simp [hE, Nat.not_odd_iff_even.2 hE]
    · simp [hE, Nat.not_even_iff_odd.1 hE]
  rw [hu_split, extMulC_add_right, map_add, map_add]
  have hodd_part : projX a (extMapC φ (extMulC (vC a) uOdd)) = 0 := by
    have hvu_even : ∀ S, ¬ Even S.card → extMulC (vC a) uOdd S = 0 := fun S hne => by
      unfold extMulC
      refine Finset.sum_eq_zero fun A hA => ?_
      by_cases hA1 : A.card = 1
      · have hsub : A ⊆ S := Finset.mem_powerset.1 hA
        have hcard : A.card + (S \ A).card = S.card := by
          rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
        have hno : ¬ Odd (S \ A).card := fun hO => hne (by obtain ⟨r, hr⟩ := hO; exact ⟨r + 1, by omega⟩)
        simp [uOdd, hno]
      · rw [vC_deg1 a A hA1, mul_zero, zero_mul]
    have h1 : extMapC φ (extMulC (vC a) uOdd) =
        extMulC (extMulC (vC a) uOdd) (extMapC φ (ebC ∅)) := by
      have heb1 : extMulC (extMulC (vC a) uOdd) (ebC ∅) = extMulC (vC a) uOdd := by
        funext S; rw [extMulC_eb_right, if_pos (Finset.empty_subset S), Finset.sdiff_empty,
          extSign_empty_right, map_one, one_mul]
      conv_lhs => rw [← heb1]
      exact extMapC_even_mul φ (extMulC (vC a) uOdd) (ebC ∅) hvu_even
    rw [h1, extMulC_assoc]
    exact projX_mul_vC a _
  have heven_part : projX a (extMapC φ (extMulC (vC a) uEven)) = 0 := by
    have huE : ∀ S, ¬ Even S.card → uEven S = 0 := fun S hne => by simp [uEven, hne]
    have hcomm : extMulC (vC a) uEven = extMulC uEven (vC a) := (extMulC_comm_of_even uEven (vC a) huE).symm
    have hv_ker : projX a (extMapC φ (vC a)) = 0 := extMapC_vC_ker a φ
    rw [hcomm, extMapC_even_mul φ uEven (vC a) huE]
    obtain ⟨u'', top'', hdec'', htop''⟩ := sub_inclX_projX_decomp a (extMapC φ (vC a))
    rw [hv_ker, map_zero, sub_zero] at hdec''
    rw [hdec'', extMulC_add_right, map_add]
    have h1 : projX a (extMulC uEven (extMulC (vC a) u'')) = 0 := by
      rw [← extMulC_assoc, extMulC_comm_of_even uEven (vC a) huE, extMulC_assoc]
      exact projX_mul_vC a _
    have h2 : projX a (extMulC uEven top'') = 0 := by
      refine projX_high a fun S hS => ?_
      unfold extMulC
      refine Finset.sum_eq_zero fun A hA => ?_
      have hsub : A ⊆ S := Finset.mem_powerset.1 hA
      have hsd_le : (S \ A).card ≤ 2 * k - 1 := (Finset.card_le_card Finset.sdiff_subset).trans hS
      rw [htop'' _ hsd_le, mul_zero]
    rw [h1, h2, add_zero]
  rw [heven_part, hodd_part, add_zero]

/-- `EAlg k`-module structure on `XMod k C a`! -/
instance instModuleEAlgXMod [Fact (1 ≤ k)] (a : Fin (2 * k - 1) → C) : Module (EAlg k) (XMod k C a) where
  smul φ x := projX a (extMapC φ (inclX a x))
  one_smul x := by change projX a (extMapC 1 (inclX a x)) = x; rw [extMapC_one]; exact projX_inclX a x
  mul_smul φ ψ x := by
    change projX a (extMapC (φ * ψ) (inclX a x)) =
      projX a (extMapC φ (inclX a (projX a (extMapC ψ (inclX a x)))))
    rw [extMapC_mul, LinearMap.comp_apply]
    have hdiff : projX a (inclX a (projX a (extMapC ψ (inclX a x))) - extMapC ψ (inclX a x)) = 0 := by
      rw [map_sub, projX_inclX, sub_self]
    have h0 := extMapC_preserves_ker a φ hdiff
    rw [map_sub, map_sub] at h0
    exact (sub_eq_zero.1 h0).symm
  smul_zero φ := by change projX a (extMapC φ (inclX a 0)) = 0; simp
  smul_add φ x y := by
    change projX a (extMapC φ (inclX a (x + y))) =
      projX a (extMapC φ (inclX a x)) + projX a (extMapC φ (inclX a y))
    rw [map_add, map_add, map_add]
  add_smul φ ψ x := by
    change projX a (extMapC (φ + ψ) (inclX a x)) =
      projX a (extMapC φ (inclX a x)) + projX a (extMapC ψ (inclX a x))
    rw [extMapC_add, LinearMap.add_apply, map_add]
  zero_smul x := by change projX a (extMapC 0 (inclX a x)) = 0; rw [extMapC_zero]; simp

instance instSMulCommClassEAlgXMod [Fact (1 ≤ k)] (a : Fin (2 * k - 1) → C) :
    SMulCommClass (EAlg k) C (XMod k C a) :=
  ⟨fun φ c x => by
    change projX a (extMapC φ (inclX a (c • x))) = c • projX a (extMapC φ (inclX a x))
    rw [map_smul, map_smul, map_smul]⟩

/-- `projX a` is `EAlg k`-linear! -/
lemma projX_extMapC [Fact (1 ≤ k)] (a : Fin (2 * k - 1) → C) (φ : EAlg k) (z : ExtC k C) :
    projX a (extMapC φ z) = φ • projX a z := by
  change projX a (extMapC φ z) = projX a (extMapC φ (inclX a (projX a z)))
  have hdiff : projX a (z - inclX a (projX a z)) = 0 := by rw [map_sub, projX_inclX, sub_self]
  have h0 := extMapC_preserves_ker a φ hdiff
  rw [map_sub, map_sub] at h0
  exact sub_eq_zero.1 h0

/-- Base change `mapX σ : XMod k C a →ₗ[EAlg k] XMod k C' (σ ∘ a)`. -/
def mapX [Fact (1 ≤ k)] {C' : Type} [CommRing C'] [Algebra ℚ C'] (σ : C →ₐ[ℚ] C') (a : Fin (2 * k - 1) → C) :
    XMod k C a →ₗ[EAlg k] XMod k C' (σ ∘ a) where
  toFun x := ⟨fun S => σ (x.val S)⟩
  map_add' x y := XMod.ext (funext fun S => map_add σ (x.val S) (y.val S))
  map_smul' φ x := by
    apply XMod.ext; funext S
    change σ ((projX a (extMapC φ (inclX a x))).val S) =
      (projX (σ ∘ a) (extMapC φ (inclX (σ ∘ a) ⟨fun T => σ (x.val T)⟩))).val S
    have hmap : ∀ z : ExtC k C,
        (fun T => σ (extMapC φ z T)) = extMapC φ (fun T => σ (z T)) := fun z => funext fun T => by
      change σ (∑ U, algebraMap ℚ C (φToExt φ (ExtAlg.eb U) T) * z U) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [map_mul, AlgHom.commutes]
    have hmul : ∀ u v : ExtC k C,
        (fun T => σ (extMulC u v T)) = extMulC (fun T => σ (u T)) (fun T => σ (v T)) := fun u v =>
      funext fun T => by
        change σ (∑ A ∈ T.powerset, algebraMap ℚ C (extSign A (T \ A)) * u A * v (T \ A)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [map_mul, map_mul, AlgHom.commutes]
    have hincl : (fun T => σ (inclX a x T)) = inclX (σ ∘ a) ⟨fun T => σ (x.val T)⟩ := funext fun T => by
      simp only [inclX, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp
    have hw : (fun T => σ (wC a T)) = wC (σ ∘ a) := funext fun T => by
      simp only [wC, Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1; simp only [ebC]; split_ifs <;> simp
    have hno : ∀ z : ExtC k C, (fun T => σ (noZero z T)) = noZero (fun T => σ (z T)) := fun z =>
      funext fun T => by simp only [noZero]; split_ifs <;> simp
    have hst : ∀ z : ExtC k C, (fun T => σ (stripZero z T)) = stripZero (fun T => σ (z T)) := fun z =>
      funext fun T => by simp only [stripZero]; split_ifs <;> simp
    change σ (noZero (extMapC φ (inclX a x)) S.1 -
        extMulC (wC a) (stripZero (extMapC φ (inclX a x))) S.1) = _
    rw [map_sub]
    have hL1 := congrFun (hno (extMapC φ (inclX a x))) S.1
    have hL2 := congrFun (hmul (wC a) (stripZero (extMapC φ (inclX a x)))) S.1
    rw [hL1, hL2, hw, hst, hmap, hincl]
    rfl

end ExtCAlg

section ElemOperators

/-- The idempotents `eP, eI` and degree-1 wedge operators `wP v, wI v` in `EAlg k`. -/
def eP (k : ℕ) : EAlg k where
  toFun p := (p.1, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

def eI (k : ℕ) : EAlg k where
  toFun p := (0, p.2)
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl

def wP {k : ℕ} (v : OddExt k) : EAlg k where
  toFun p := (0, p.1 • v)
  map_add' _ _ := Prod.ext (add_zero 0).symm (add_smul _ _ _)
  map_smul' _ _ := Prod.ext (smul_zero _).symm (mul_smul _ _ _)

def oddWedge {k : ℕ} (v d : OddExt k) : EvenExt k :=
  fun A => (OddExt.toExt v * OddExt.toExt d) A.1

lemma oddWedge_toExt {k : ℕ} (v d : OddExt k) :
    EvenExt.toExt (oddWedge v d) = OddExt.toExt v * OddExt.toExt d := by
  apply ExtAlg.ext; intro S
  by_cases hE : Even S.card
  · simp [EvenExt.toExt, oddWedge, hE]
  · simp only [EvenExt.toExt, hE, dite_false]
    symm; rw [ExtAlg.mul_apply]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAo : Odd A.card
    · have hsub : A ⊆ S := Finset.mem_powerset.1 hA
      have hc : A.card + (S \ A).card = S.card := by
        rw [Finset.card_sdiff_of_subset hsub]; have := Finset.card_le_card hsub; omega
      have hno : ¬ Odd (S \ A).card := fun hBo => hE (by
        obtain ⟨r, hr⟩ := hAo; obtain ⟨q, hq⟩ := hBo; exact ⟨r + q + 1, by omega⟩)
      simp [OddExt.toExt, hno]
    · simp [OddExt.toExt, hAo]

def wI {k : ℕ} (v : OddExt k) : EAlg k where
  toFun p := (oddWedge v p.2, 0)
  map_add' x y := Prod.ext (EvenExt.toExt_injective (by
    change EvenExt.toExt (oddWedge v (x.2 + y.2)) = EvenExt.toExt (oddWedge v x.2 + oddWedge v y.2)
    rw [EvenExt.toExt_add, oddWedge_toExt, oddWedge_toExt, oddWedge_toExt, OddExt.toExt_add, mul_add]))
    (add_zero 0).symm
  map_smul' r x := Prod.ext (EvenExt.toExt_injective (by
    change EvenExt.toExt (oddWedge v (r • x.2)) = EvenExt.toExt (r * oddWedge v x.2)
    rw [EvenExt.toExt_mul, oddWedge_toExt, oddWedge_toExt, OddExt.toExt_smul]
    change OddExt.toExt v * (EvenExt.toExt r * OddExt.toExt x.2) =
      EvenExt.toExt r * (OddExt.toExt v * OddExt.toExt x.2)
    rw [← mul_assoc, ← mul_assoc, ExtAlg.mul_comm_of_even (x := EvenExt.toExt r)
      (fun A hA => by simp [EvenExt.toExt, hA]) (OddExt.toExt v)]))
    (smul_zero _).symm

lemma eP_mul_eP (k : ℕ) : eP k * eP k = eP k := LinearMap.ext fun _ => rfl
lemma eI_mul_eI (k : ℕ) : eI k * eI k = eI k := LinearMap.ext fun _ => rfl
lemma eP_add_eI (k : ℕ) : eP k + eI k = 1 := LinearMap.ext fun p => Prod.ext (add_zero _) (zero_add _)
lemma eI_mul_wP {k : ℕ} (v : OddExt k) : eI k * wP v = wP v := LinearMap.ext fun _ => rfl
lemma wP_mul_eP {k : ℕ} (v : OddExt k) : wP v * eP k = wP v := LinearMap.ext fun _ => rfl
lemma eP_mul_wI {k : ℕ} (v : OddExt k) : eP k * wI v = wI v := LinearMap.ext fun _ => rfl
lemma wI_mul_eI {k : ℕ} (v : OddExt k) : wI v * eI k = wI v := LinearMap.ext fun _ => rfl

lemma wI_mul_wP_of_deg1 {k : ℕ} (v : OddExt k) (hv : ∀ A : OddSet k, A.1.card ≠ 1 → v A = 0) :
    wI v * wP v = 0 := by
  have hv_sq : OddExt.toExt v * OddExt.toExt v = 0 := by
    have h := extMulC_deg1_self (k := k) (C := ℚ) (OddExt.toExt v) fun S hS => by
      by_cases hSo : Odd S.card
      · simp [OddExt.toExt, hSo, hv ⟨S, hSo⟩ hS]
      · simp [OddExt.toExt, hSo]
    exact ExtAlg.ext fun S => congrFun h S
  refine LinearMap.ext fun p => Prod.ext (EvenExt.toExt_injective ?_) rfl
  change EvenExt.toExt (oddWedge v (p.1 • v)) = EvenExt.toExt 0
  rw [oddWedge_toExt, EvenExt.toExt_zero, OddExt.toExt_smul, ← mul_assoc,
    ← ExtAlg.mul_comm_of_even (x := EvenExt.toExt p.1)
      (fun A hA => by simp [EvenExt.toExt, hA]) (OddExt.toExt v), mul_assoc, hv_sq, mul_zero]

lemma wP_mul_wI_of_deg1 {k : ℕ} (v : OddExt k) (hv : ∀ A : OddSet k, A.1.card ≠ 1 → v A = 0) :
    wP v * wI v = 0 := by
  have hv_sq : OddExt.toExt v * OddExt.toExt v = 0 := by
    have h := extMulC_deg1_self (k := k) (C := ℚ) (OddExt.toExt v) fun S hS => by
      by_cases hSo : Odd S.card
      · simp [OddExt.toExt, hSo, hv ⟨S, hSo⟩ hS]
      · simp [OddExt.toExt, hSo]
    exact ExtAlg.ext fun S => congrFun h S
  refine LinearMap.ext fun p => Prod.ext rfl (OddExt.toExt_injective ?_)
  change OddExt.toExt (oddWedge v p.2 • v) = OddExt.toExt 0
  rw [OddExt.toExt_smul, oddWedge_toExt, OddExt.toExt_zero,
    ExtAlg.mul_comm_of_even (x := OddExt.toExt v * OddExt.toExt p.2)
      (fun A hA => by rw [← oddWedge_toExt]; simp [EvenExt.toExt, hA]) (OddExt.toExt v),
    ← mul_assoc, hv_sq, zero_mul]

/-- Action of `wP v` and `wI v` on `XMod k C a` when `x` has pure even / odd parity! -/
lemma wP_smul_xmod {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) (v : OddExt k) (x : XMod k C a)
    (hx : ∀ S : BasisX k, ¬ Even S.1.card → x.val S = 0) :
    wP v • x = projX a (extMulC (embC (OddExt.toExt v)) (inclX a x)) := by
  change projX a (extMapC (wP v) (inclX a x)) = _
  congr 1
  have h1 : ∀ T : Finset (Fin (2 * k + 1)), Even T.card →
      φToExt (wP v) (ExtAlg.eb T) = OddExt.toExt v * ExtAlg.eb T := fun T hTe => by
    have hsym : (toExtProd k).symm (ExtAlg.eb T) = (EvenExt.eb ⟨T, hTe⟩, 0) := by
      apply (toExtProd k).injective
      rw [(toExtProd k).apply_symm_apply]
      change ExtAlg.eb T = EvenExt.toExt (EvenExt.eb ⟨T, hTe⟩) + OddExt.toExt 0
      rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
    change toExtProd k (wP v ((toExtProd k).symm (ExtAlg.eb T))) = _
    rw [hsym]
    change EvenExt.toExt 0 + OddExt.toExt (EvenExt.eb ⟨T, hTe⟩ • v) = _
    rw [EvenExt.toExt_zero, zero_add, OddExt.toExt_smul, EvenExt.toExt_eb]
    exact ExtAlg.mul_comm_of_even (x := ExtAlg.eb T)
        (fun A hA => by
          have hne : A ≠ T := fun h => hA (h ▸ hTe)
          simp [ExtAlg.eb_apply, hne]) (OddExt.toExt v)
  funext S
  change ∑ T, algebraMap ℚ C (φToExt (wP v) (ExtAlg.eb T) S) * inclX a x T = _
  conv_rhs => rw [extC_eq_sum_eb (inclX a x), extMulC_sum_right, Finset.sum_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hTe : Even T.card
  · rw [h1 T hTe, extMulC_smul_right, Pi.smul_apply, smul_eq_mul, ← embC_eb, ← embC_mul]
    simp [embC, mul_comm]
  · have hz : inclX a x T = 0 := by
      simp only [inclX, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · exact hx ⟨T, h⟩ hTe
      · rfl
    rw [hz, mul_zero, zero_smul, extMulC_zero_right, Pi.zero_apply]

lemma wI_smul_xmod {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) (v : OddExt k) (x : XMod k C a)
    (hx : ∀ S : BasisX k, ¬ Odd S.1.card → x.val S = 0) :
    wI v • x = projX a (extMulC (embC (OddExt.toExt v)) (inclX a x)) := by
  change projX a (extMapC (wI v) (inclX a x)) = _
  congr 1
  have h1 : ∀ T : Finset (Fin (2 * k + 1)), Odd T.card →
      φToExt (wI v) (ExtAlg.eb T) = OddExt.toExt v * ExtAlg.eb T := fun T hTo => by
    have hsym : (toExtProd k).symm (ExtAlg.eb T) = (0, OddExt.eb ⟨T, hTo⟩) := by
      apply (toExtProd k).injective
      rw [(toExtProd k).apply_symm_apply]
      change ExtAlg.eb T = EvenExt.toExt 0 + OddExt.toExt (OddExt.eb ⟨T, hTo⟩)
      rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
    change toExtProd k (wI v ((toExtProd k).symm (ExtAlg.eb T))) = _
    rw [hsym]
    change EvenExt.toExt (oddWedge v (OddExt.eb ⟨T, hTo⟩)) + OddExt.toExt 0 = _
    rw [OddExt.toExt_zero, add_zero, oddWedge_toExt, OddExt.toExt_eb]
  funext S
  change ∑ T, algebraMap ℚ C (φToExt (wI v) (ExtAlg.eb T) S) * inclX a x T = _
  conv_rhs => rw [extC_eq_sum_eb (inclX a x), extMulC_sum_right, Finset.sum_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hTo : Odd T.card
  · rw [h1 T hTo, extMulC_smul_right, Pi.smul_apply, smul_eq_mul, ← embC_eb, ← embC_mul]
    simp [embC, mul_comm]
  · have hz : inclX a x T = 0 := by
      simp only [inclX, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · exact hx ⟨T, h⟩ hTo
      · rfl
    rw [hz, mul_zero, zero_smul, extMulC_zero_right, Pi.zero_apply]

lemma eP_smul_xmod_of_even {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) (x : XMod k C a)
    (hx : ∀ S : BasisX k, ¬ Even S.1.card → x.val S = 0) : eP k • x = x := by
  change projX a (extMapC (eP k) (inclX a x)) = x
  have h1 : extMapC (eP k) (inclX a x) = inclX a x := by
    funext S
    change ∑ T, algebraMap ℚ C (φToExt (eP k) (ExtAlg.eb T) S) * inclX a x T = inclX a x S
    rw [Finset.sum_eq_single S]
    · by_cases hSe : Even S.card
      · have hsym : (toExtProd k).symm (ExtAlg.eb S) = (EvenExt.eb ⟨S, hSe⟩, 0) := by
          apply (toExtProd k).injective
          rw [(toExtProd k).apply_symm_apply]
          change ExtAlg.eb S = EvenExt.toExt (EvenExt.eb ⟨S, hSe⟩) + OddExt.toExt 0
          rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
        have hφ : φToExt (eP k) (ExtAlg.eb S) = ExtAlg.eb S := by
          change toExtProd k (eP k ((toExtProd k).symm (ExtAlg.eb S))) = _
          rw [hsym]
          change EvenExt.toExt (EvenExt.eb ⟨S, hSe⟩) + OddExt.toExt 0 = _
          rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
        rw [hφ, ExtAlg.eb_apply, if_pos rfl, map_one, one_mul]
      · have hz : inclX a x S = 0 := by
          simp only [inclX, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h
          · exact hx ⟨S, h⟩ hSe
          · rfl
        rw [hz, mul_zero]
    · intro T _ hTS
      by_cases hTe : Even T.card
      · have hsym : (toExtProd k).symm (ExtAlg.eb T) = (EvenExt.eb ⟨T, hTe⟩, 0) := by
          apply (toExtProd k).injective
          rw [(toExtProd k).apply_symm_apply]
          change ExtAlg.eb T = EvenExt.toExt (EvenExt.eb ⟨T, hTe⟩) + OddExt.toExt 0
          rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
        have hφ : φToExt (eP k) (ExtAlg.eb T) = ExtAlg.eb T := by
          change toExtProd k (eP k ((toExtProd k).symm (ExtAlg.eb T))) = _
          rw [hsym]
          change EvenExt.toExt (EvenExt.eb ⟨T, hTe⟩) + OddExt.toExt 0 = _
          rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
        rw [hφ, ExtAlg.eb_apply, if_neg hTS.symm, map_zero, zero_mul]
      · have hz : inclX a x T = 0 := by
          simp only [inclX, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h
          · exact hx ⟨T, h⟩ hTe
          · rfl
        rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, projX_inclX]

lemma eI_smul_xmod_of_odd {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) (x : XMod k C a)
    (hx : ∀ S : BasisX k, ¬ Odd S.1.card → x.val S = 0) : eI k • x = x := by
  change projX a (extMapC (eI k) (inclX a x)) = x
  have h1 : extMapC (eI k) (inclX a x) = inclX a x := by
    funext S
    change ∑ T, algebraMap ℚ C (φToExt (eI k) (ExtAlg.eb T) S) * inclX a x T = inclX a x S
    rw [Finset.sum_eq_single S]
    · by_cases hSo : Odd S.card
      · have hsym : (toExtProd k).symm (ExtAlg.eb S) = (0, OddExt.eb ⟨S, hSo⟩) := by
          apply (toExtProd k).injective
          rw [(toExtProd k).apply_symm_apply]
          change ExtAlg.eb S = EvenExt.toExt 0 + OddExt.toExt (OddExt.eb ⟨S, hSo⟩)
          rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
        have hφ : φToExt (eI k) (ExtAlg.eb S) = ExtAlg.eb S := by
          change toExtProd k (eI k ((toExtProd k).symm (ExtAlg.eb S))) = _
          rw [hsym]
          change EvenExt.toExt 0 + OddExt.toExt (OddExt.eb ⟨S, hSo⟩) = _
          rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
        rw [hφ, ExtAlg.eb_apply, if_pos rfl, map_one, one_mul]
      · have hz : inclX a x S = 0 := by
          simp only [inclX, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h
          · exact hx ⟨S, h⟩ hSo
          · rfl
        rw [hz, mul_zero]
    · intro T _ hTS
      by_cases hTo : Odd T.card
      · have hsym : (toExtProd k).symm (ExtAlg.eb T) = (0, OddExt.eb ⟨T, hTo⟩) := by
          apply (toExtProd k).injective
          rw [(toExtProd k).apply_symm_apply]
          change ExtAlg.eb T = EvenExt.toExt 0 + OddExt.toExt (OddExt.eb ⟨T, hTo⟩)
          rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
        have hφ : φToExt (eI k) (ExtAlg.eb T) = ExtAlg.eb T := by
          change toExtProd k (eI k ((toExtProd k).symm (ExtAlg.eb T))) = _
          rw [hsym]
          change EvenExt.toExt 0 + OddExt.toExt (OddExt.eb ⟨T, hTo⟩) = _
          rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
        rw [hφ, ExtAlg.eb_apply, if_neg hTS.symm, map_zero, zero_mul]
      · have hz : inclX a x T = 0 := by
          simp only [inclX, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h
          · exact hx ⟨T, h⟩ hTo
          · rfl
        rw [hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, projX_inclX]

end ElemOperators

end LowerBound

end PartLowerXMod

section PartLowerFinal

namespace LowerBound

open CategoryTheory Helper3 Helper8 Helper8.Tri ExtData PairDef UpperBound OMA.S_mo_264844 Finset BigOperators

section PolyEval

lemma mvPoly_fin0_eq_C (f : MvPolynomial (Fin 0) ℚ) :
    f = MvPolynomial.C (MvPolynomial.eval Fin.elim0 f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
  | mul_X p i _ => exact Fin.elim0 i

lemma finSuccEquiv_C' {d : ℕ} (r : ℚ) :
    MvPolynomial.finSuccEquiv ℚ d (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
  (MvPolynomial.finSuccEquiv ℚ d).commutes r

lemma eval_finSuccEquiv {d : ℕ} (a₀ : ℚ) (β : Fin d → ℚ) (g : MvPolynomial (Fin (d + 1)) ℚ) :
    MvPolynomial.eval (Fin.cons a₀ β) g =
      ((MvPolynomial.finSuccEquiv ℚ d g).map (MvPolynomial.eval β)).eval a₀ := by
  induction g using MvPolynomial.induction_on with
  | C r => rw [finSuccEquiv_C']; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

lemma exists_eval_ne_zero : ∀ {d : ℕ} (f : MvPolynomial (Fin d) ℚ), f ≠ 0 →
    ∃ α : Fin d → ℚ, MvPolynomial.eval α f ≠ 0
  | 0, f, hf =>
    ⟨Fin.elim0, fun h => hf (by rw [mvPoly_fin0_eq_C f, h, map_zero])⟩
  | d + 1, f, hf => by
    let p := MvPolynomial.finSuccEquiv ℚ d f
    have hp : p ≠ 0 := fun h => hf ((MvPolynomial.finSuccEquiv ℚ d).injective (by simpa [p] using h))
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
    obtain ⟨β, hβ⟩ := exists_eval_ne_zero p.leadingCoeff hlc
    let q : Polynomial ℚ := p.map (MvPolynomial.eval β)
    have hq : q ≠ 0 := fun h => hβ (by
      change MvPolynomial.eval β (p.coeff p.natDegree) = 0
      rw [← Polynomial.coeff_map]
      change q.coeff p.natDegree = 0
      rw [h, Polynomial.coeff_zero])
    obtain ⟨a₀, ha₀⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hqa : q.eval a₀ ≠ 0 := fun h => ha₀ (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq).2 h))
    refine ⟨Fin.cons a₀ β, ?_⟩
    rw [eval_finSuccEquiv]
    exact hqa

end PolyEval

section MatrixLift

lemma exists_nonzero_poly_ker_lift {d : ℕ} {RowIdx ColIdx : Type}
    [Fintype RowIdx] [Fintype ColIdx] [DecidableEq RowIdx] [DecidableEq ColIdx]
    (M : Matrix RowIdx ColIdx (MvPolynomial (Fin d) ℚ)) :
    ∃ f : MvPolynomial (Fin d) ℚ, f ≠ 0 ∧
      ∀ {C₁ C₂ : Type} [CommRing C₁] [CommRing C₂] [Algebra ℚ C₁] [Algebra ℚ C₂]
        (σ₁ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] C₁) (π : C₁ →ₐ[ℚ] C₂),
        Function.Surjective π → IsUnit (σ₁ f) →
        ∀ x₂ : ColIdx → C₂, (M.map (π.comp σ₁)).mulVec x₂ = 0 →
          ∃ x₁ : ColIdx → C₁, (M.map σ₁).mulVec x₁ = 0 ∧ ∀ c, π (x₁ c) = x₂ c := by
  classical
  let S := MvPolynomial (Fin d) ℚ
  let K := FractionRing S
  let ι : S →+* K := algebraMap S K
  have hι_inj : Function.Injective ι := IsFractionRing.injective S K
  let MK : Matrix RowIdx ColIdx K := M.map ι
  obtain ⟨κ, row, hrow_inj, hrow_span, hrow_li⟩ :=
    exists_linearIndependent' K (fun r : RowIdx => MK r)
  haveI : Finite κ := Finite.of_injective row hrow_inj
  letI : Fintype κ := Fintype.ofFinite κ
  let B : Matrix κ ColIdx K := MK.submatrix row id
  have hB_col_span : Submodule.span K (Set.range fun c : ColIdx => fun i : κ => B i c) = ⊤ := by
    by_contra hne
    let W := Submodule.span K (Set.range fun c : ColIdx => fun i : κ => B i c)
    have hlt : W < ⊤ := lt_top_iff_ne_top.2 hne
    obtain ⟨v, _, hvW⟩ := SetLike.exists_of_lt hlt
    have hvq : Submodule.Quotient.mk (p := W) v ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    let bQ := Module.Basis.ofVectorSpace K ((κ → K) ⧸ W)
    have hcoord : ∃ i, bQ.repr (Submodule.Quotient.mk (p := W) v) i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hvq (bQ.repr.injective (by rw [map_zero]; ext i; exact hall i))
    obtain ⟨i₀, hi₀⟩ := hcoord
    let ℓ₀ : ((κ → K) ⧸ W) →ₗ[K] K := bQ.coord i₀
    have hℓ₀ : ℓ₀ (Submodule.Quotient.mk (p := W) v) ≠ 0 := hi₀
    let ℓ : (κ → K) →ₗ[K] K := ℓ₀.comp W.mkQ
    let a : κ → K := fun i => ℓ (Pi.single i 1)
    have hℓ_apply : ∀ u : κ → K, ℓ u = ∑ i : κ, u i * a i := fun u => by
      have hu : u = ∑ i : κ, u i • Pi.single (M := fun _ : κ => K) i (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    have ha_sum : ∑ i : κ, a i • MK (row i) = 0 := by
      funext c
      rw [Finset.sum_apply]
      have hc : (fun i : κ => B i c) ∈ W := Submodule.subset_span ⟨c, rfl⟩
      have h0 : ℓ (fun i : κ => B i c) = 0 := by
        change ℓ₀ (W.mkQ (fun i : κ => B i c)) = 0
        rw [show W.mkQ (fun i : κ => B i c) = 0 from (Submodule.Quotient.mk_eq_zero W).2 hc, map_zero]
      rw [hℓ_apply] at h0
      simpa [B, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
    have ha_zero : ∀ i : κ, a i = 0 := Fintype.linearIndependent_iff.1 hrow_li a ha_sum
    exact hℓ₀ (by
      change ℓ v = 0
      rw [hℓ_apply]
      simp [ha_zero])
  obtain ⟨κ', col', hcol'_inj, hcol'_span, hcol'_li⟩ :=
    exists_linearIndependent' K (fun c : ColIdx => fun i : κ => B i c)
  haveI : Finite κ' := Finite.of_injective col' hcol'_inj
  letI : Fintype κ' := Fintype.ofFinite κ'
  have hspan_top : Submodule.span K (Set.range (fun j : κ' => fun i : κ => B i (col' j))) = ⊤ :=
    hcol'_span.trans hB_col_span
  let bCol : Module.Basis κ' K (κ → K) := Module.Basis.mk hcol'_li (le_of_eq hspan_top.symm)
  have hcard_eq : Fintype.card κ = Fintype.card κ' := by
    have h1 : Module.finrank K (κ → K) = Fintype.card κ := by simp
    have h2 : Module.finrank K (κ → K) = Fintype.card κ' := Module.finrank_eq_card_basis bCol
    omega
  let eκ : κ ≃ κ' := Fintype.equivOfCardEq hcard_eq
  let col : κ → ColIdx := col' ∘ eκ
  have hcol_inj : Function.Injective col := hcol'_inj.comp eκ.injective
  let A : Matrix κ κ S := M.submatrix row col
  let AK : Matrix κ κ K := MK.submatrix row col
  have hAK_eq : AK = A.map ι := rfl
  have hAK_cols : LinearIndependent K (fun j : κ => fun i : κ => AK i j) :=
    hcol'_li.comp eκ eκ.injective
  have hAK_unit : IsUnit AK := Matrix.linearIndependent_cols_iff_isUnit.1 hAK_cols
  have hAK_det_unit : IsUnit AK.det := (Matrix.isUnit_iff_isUnit_det AK).1 hAK_unit
  let f : S := A.det
  have hιf : ι f = AK.det := by
    change ι A.det = (ι.mapMatrix A).det
    exact RingHom.map_det ι A
  have hf_ne : f ≠ 0 := fun h => hAK_det_unit.ne_zero (by rw [← hιf, h, map_zero])
  let u : RowIdx → κ → S := fun r i => ∑ j : κ, M r (col j) * A.adjugate j i
  have hrel : ∀ r c, f * M r c = ∑ i : κ, u r i * M (row i) c := fun r c => by
    have hr_mem : MK r ∈ Submodule.span K (Set.range (fun i : κ => MK (row i))) := by
      have h0 : MK r ∈ Submodule.span K (Set.range (fun r : RowIdx => MK r)) := Submodule.subset_span ⟨r, rfl⟩
      rw [← hrow_span] at h0; exact h0
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hr_mem
    have hu_eq : ∀ m : κ, ι (u r m) = w m * AK.det := fun m => by
      have h1 : ι (u r m) = ∑ j : κ, MK r (col j) * AK.adjugate j m := by
        simp only [u, map_sum, map_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact congrFun (congrFun (RingHom.map_adjugate ι A) j) m
      rw [h1]
      have h2 : ∀ j : κ, MK r (col j) = ∑ i : κ, w i * AK i j := fun j => by
        have := congrFun hw (col j)
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AK] using this.symm
      have h4 : ∑ j : κ, MK r (col j) * AK.adjugate j m =
          ∑ j : κ, ∑ i : κ, w i * AK i j * AK.adjugate j m :=
        Finset.sum_congr rfl fun j _ =>
          (congrArg (fun t => t * AK.adjugate j m) (h2 j)).trans (Finset.sum_mul _ _ _)
      refine h4.trans (Finset.sum_comm.trans ?_)
      have h3 : ∀ i : κ, ∑ j : κ, w i * AK i j * AK.adjugate j m =
          w i * (AK * AK.adjugate) i m := fun i => by
        simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      have h5 : ∀ i : κ, w i * (AK * AK.adjugate) i m = if i = m then w i * AK.det else 0 := fun i => by
        rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      refine (Finset.sum_congr rfl fun i _ => (h3 i).trans (h5 i)).trans ?_
      simp
    apply hι_inj
    rw [map_mul, map_sum, hιf]
    simp only [map_mul]
    have hrc : MK r c = ∑ i : κ, w i * MK (row i) c := by
      have := congrFun hw c
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    change AK.det * MK r c = ∑ i : κ, ι (u r i) * MK (row i) c
    rw [hrc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu_eq i]; ring
  refine ⟨f, hf_ne, fun {C₁ C₂} _ _ _ _ σ₁ π hπ hu₁ x₂ hx₂ => ?_⟩
  let σ₂ := π.comp σ₁
  have hu₂ : IsUnit (σ₂ f) := hu₁.map π
  let invf : C₁ := (hu₁.unit⁻¹ : C₁ˣ)
  have hinvf_mul : invf * σ₁ f = 1 := hu₁.unit.inv_mul
  choose y₁ hy₁ using fun c : ColIdx => hπ (x₂ c)
  let colSet : Finset ColIdx := Finset.univ.image col
  let s : κ → C₁ := fun i => ∑ c ∈ colSetᶜ, σ₁ (M (row i) c) * y₁ c
  let x₁ : ColIdx → C₁ := fun c =>
    if hc : c ∈ colSet then
      (-invf) * ∑ i : κ, σ₁ (A.adjugate (Classical.choose (Finset.mem_image.1 hc)) i) * s i
    else y₁ c
  have hx₁_col : ∀ j : κ, x₁ (col j) = -invf * ∑ i : κ, σ₁ (A.adjugate j i) * s i := fun j => by
    have hmem : col j ∈ colSet := Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
    simp only [x₁, dif_pos hmem]
    have hj_eq : Classical.choose (Finset.mem_image.1 hmem) = j :=
      hcol_inj (Classical.choose_spec (Finset.mem_image.1 hmem)).2
    rw [hj_eq]
  have hx₁_not : ∀ c, c ∉ colSet → x₁ c = y₁ c := fun c hc => by simp only [x₁, dif_neg hc]
  have hrow_zero : ∀ i : κ, ((M.map σ₁).mulVec x₁) (row i) = 0 := fun i => by
    change ∑ c : ColIdx, σ₁ (M (row i) c) * x₁ c = 0
    rw [← Finset.sum_add_sum_compl colSet]
    have hpart2 : ∑ c ∈ colSetᶜ, σ₁ (M (row i) c) * x₁ c = s i :=
      Finset.sum_congr rfl fun c hc => by rw [hx₁_not c (Finset.mem_compl.1 hc)]
    have hpart1 : ∑ c ∈ colSet, σ₁ (M (row i) c) * x₁ c = -s i := by
      rw [Finset.sum_image (fun a _ b _ h => hcol_inj h)]
      simp_rw [hx₁_col]
      have h1 : ∑ j : κ, σ₁ (M (row i) (col j)) * (-invf * ∑ m : κ, σ₁ (A.adjugate j m) * s m) =
          -invf * ∑ m : κ, (∑ j : κ, σ₁ (A i j) * σ₁ (A.adjugate j m)) * s m := by
        calc ∑ j : κ, σ₁ (M (row i) (col j)) * (-invf * ∑ m : κ, σ₁ (A.adjugate j m) * s m)
            = -invf * ∑ j : κ, ∑ m : κ, σ₁ (A i j) * σ₁ (A.adjugate j m) * s m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              change σ₁ (A i j) * (-invf * (σ₁ (A.adjugate j m) * s m)) = _
              ring
          _ = -invf * ∑ m : κ, (∑ j : κ, σ₁ (A i j) * σ₁ (A.adjugate j m)) * s m := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
      rw [h1]
      have h2 : ∀ m : κ, ∑ j : κ, σ₁ (A i j) * σ₁ (A.adjugate j m) =
          if i = m then σ₁ f else 0 := fun m => by
        have hma := congrFun (congrFun (Matrix.mul_adjugate A) i) m
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hma
        have hma' := congrArg σ₁ hma
        rw [map_sum] at hma'
        simp only [map_mul] at hma'
        rw [hma']
        split_ifs <;> simp [f]
      simp_rw [h2]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      calc -invf * (σ₁ f * s i) = -(invf * σ₁ f) * s i := by ring
        _ = -s i := by rw [hinvf_mul]; ring
    rw [hpart1, hpart2, neg_add_cancel]
  have hM_zero : (M.map σ₁).mulVec x₁ = 0 := by
    funext r
    have hmul : σ₁ f * ((M.map σ₁).mulVec x₁) r = 0 := by
      change σ₁ f * ∑ c : ColIdx, σ₁ (M r c) * x₁ c = 0
      rw [Finset.mul_sum]
      have h1 : ∀ c : ColIdx, σ₁ f * (σ₁ (M r c) * x₁ c) =
          ∑ i : κ, σ₁ (u r i) * (σ₁ (M (row i) c) * x₁ c) := fun c => by
        rw [← mul_assoc, ← map_mul, hrel r c, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum]
      have hi0 := hrow_zero i
      change ∑ c : ColIdx, σ₁ (M (row i) c) * x₁ c = 0 at hi0
      rw [hi0, mul_zero]
    calc ((M.map σ₁).mulVec x₁) r = (invf * σ₁ f) * ((M.map σ₁).mulVec x₁) r := by
          rw [hinvf_mul, one_mul]
      _ = invf * (σ₁ f * ((M.map σ₁).mulVec x₁) r) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  refine ⟨x₁, hM_zero, fun c => ?_⟩
  by_cases hc : c ∈ colSet
  · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hc
    let z : ColIdx → C₂ := fun c' => π (x₁ c') - x₂ c'
    have hz_not : ∀ c', c' ∉ colSet → z c' = 0 := fun c' hc' => by
      simp [z, hx₁_not c' hc', hy₁ c']
    have hz_ker : ∀ i : κ, ∑ j : κ, σ₂ (A i j) * z (col j) = 0 := fun i => by
      have hπ1 : ∑ c' : ColIdx, σ₂ (M (row i) c') * π (x₁ c') = 0 := by
        have h := congrArg π (congrFun hM_zero (row i))
        simpa [Matrix.mulVec, dotProduct, map_sum, map_mul, σ₂] using h
      have h2 : ∑ c' : ColIdx, σ₂ (M (row i) c') * x₂ c' = 0 := by
        simpa [Matrix.mulVec, dotProduct, σ₂] using congrFun hx₂ (row i)
      have hdiff : ∑ c' : ColIdx, σ₂ (M (row i) c') * z c' = 0 := by
        simp_rw [z, mul_sub, Finset.sum_sub_distrib, hπ1, h2, sub_self]
      rw [← Finset.sum_add_sum_compl colSet] at hdiff
      have hcompl : ∑ c' ∈ colSetᶜ, σ₂ (M (row i) c') * z c' = 0 :=
        Finset.sum_eq_zero fun c' hc' => by rw [hz_not c' (Finset.mem_compl.1 hc'), mul_zero]
      rw [hcompl, add_zero, Finset.sum_image (fun a _ b _ h => hcol_inj h)] at hdiff
      exact hdiff
    have hdetz : σ₂ f * z (col m) = 0 := by
      have h0 : ∑ i : κ, σ₂ (A.adjugate m i) * (∑ j : κ, σ₂ (A i j) * z (col j)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hz_ker i, mul_zero]
      have h1 : ∑ i : κ, σ₂ (A.adjugate m i) * (∑ j : κ, σ₂ (A i j) * z (col j)) =
          ∑ j : κ, (∑ i : κ, σ₂ (A.adjugate m i) * σ₂ (A i j)) * z (col j) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      rw [h1] at h0
      have h2 : ∀ j : κ, ∑ i : κ, σ₂ (A.adjugate m i) * σ₂ (A i j) =
          if m = j then σ₂ f else 0 := fun j => by
        have hma := congrFun (congrFun (Matrix.adjugate_mul A) m) j
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hma
        have hma' := congrArg σ₂ hma
        rw [map_sum] at hma'
        simp only [map_mul] at hma'
        rw [hma']
        split_ifs <;> simp [f]
      simp_rw [h2] at h0
      simpa using h0
    have hz0 : z (col m) = 0 := hu₂.mul_right_eq_zero.1 hdetz
    exact sub_eq_zero.1 hz0
  · rw [hx₁_not c hc, hy₁ c]

end MatrixLift

section HomLift

instance instSMulCommClassEvenExtRat (k : ℕ) :
    SMulCommClass (EvenExt k) ℚ (EvenExt k × OddExt k) :=
  ⟨fun r q x => by
    rw [← algebraMap_smul (EvenExt k) q x, ← mul_smul, ← Algebra.commutes q r, mul_smul,
      algebraMap_smul]⟩

lemma finite_EAlg (k : ℕ) : Module.Finite ℚ (EAlg k) := by
  haveI : Module.Finite (EvenExt k) (EvenExt k × OddExt k) :=
    Module.Finite.of_restrictScalars_finite ℚ (EvenExt k) (EvenExt k × OddExt k)
  exact Helper3.finite_hom (A := EvenExt k) ℚ

lemma xmod_sum_val {k : ℕ} {C : Type} [CommRing C] [Algebra ℚ C] {a : Fin (2 * k - 1) → C}
    {ι : Type} (s : Finset ι) (g : ι → XMod k C a) (T : BasisX k) :
    (∑ i ∈ s, g i).val T = ∑ i ∈ s, (g i).val T := by
  classical
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, XMod.add_val, Pi.add_apply, ih]

lemma algebraMap_EAlg_smul_xmod {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) (q : ℚ) (x : XMod k C a) :
    algebraMap ℚ (EAlg k) q • x = algebraMap ℚ C q • x := by
  change projX a (extMapC (algebraMap ℚ (EAlg k) q) (inclX a x)) = algebraMap ℚ C q • x
  have hφ : extMapC (k := k) (C := C) (algebraMap ℚ (EAlg k) q) =
      algebraMap ℚ C q • LinearMap.id := by
    refine LinearMap.ext fun z => funext fun S => ?_
    change ∑ U, algebraMap ℚ C (φToExt (algebraMap ℚ (EAlg k) q) (ExtAlg.eb U) S) * z U =
      algebraMap ℚ C q * z S
    have hqU : ∀ U, φToExt (algebraMap ℚ (EAlg k) q) (ExtAlg.eb U) = q • ExtAlg.eb U := fun U => by
      change toExtProd k (q • (toExtProd k).symm (ExtAlg.eb U)) = _
      rw [map_smul, (toExtProd k).apply_symm_apply]
    simp_rw [hqU, ExtAlg.smul_apply, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single S]
    · simp [ExtAlg.eb_apply]
    · intro U _ hne; simp [ExtAlg.eb_apply, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hφ, LinearMap.smul_apply, LinearMap.id_apply, map_smul, projX_inclX]

instance instIsScalarTowerRatEAlgXMod {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) : IsScalarTower ℚ (EAlg k) (XMod k C a) :=
  ⟨fun q φ x => by
    rw [Algebra.smul_def, mul_smul, algebraMap_EAlg_smul_xmod, algebraMap_smul]⟩

lemma exists_poly_hom_lift {k : ℕ} [Fact (1 ≤ k)] (N : ModuleCat.{0} (EAlg k)) [Module.Finite (EAlg k) N] :
    ∃ f : MvPolynomial (Fin (2 * k - 1)) ℚ, f ≠ 0 ∧
      ∀ {C₁ C₂ : Type} [CommRing C₁] [CommRing C₂] [Algebra ℚ C₁] [Algebra ℚ C₂]
        (σ₁ : MvPolynomial (Fin (2 * k - 1)) ℚ →ₐ[ℚ] C₁) (π : C₁ →ₐ[ℚ] C₂),
        Function.Surjective π → IsUnit (σ₁ f) →
        ∀ h₂ : N →ₗ[EAlg k] XMod k C₂ ((π.comp σ₁) ∘ MvPolynomial.X),
          ∃ h₁ : N →ₗ[EAlg k] XMod k C₁ (σ₁ ∘ MvPolynomial.X),
            (mapX π (σ₁ ∘ MvPolynomial.X)).comp h₁ = h₂ := by
  classical
  let d := 2 * k - 1
  let S := MvPolynomial (Fin d) ℚ
  haveI hE_finQ : Module.Finite ℚ (EAlg k) := finite_EAlg k
  letI : Module ℚ N := Module.compHom N (algebraMap ℚ (EAlg k))
  haveI : IsScalarTower ℚ (EAlg k) N := ⟨fun q φ n => by
    change (q • φ) • n = algebraMap ℚ (EAlg k) q • (φ • n); rw [Algebra.smul_def, mul_smul]⟩
  haveI hN_finQ : Module.Finite ℚ N := Module.Finite.trans (EAlg k) N
  let bN := Module.finBasis ℚ N
  let bE := Module.finBasis ℚ (EAlg k)
  let pN := Module.finrank ℚ N
  let pE := Module.finrank ℚ (EAlg k)
  let xBas (S₀ : BasisX k) : XMod k S MvPolynomial.X := ⟨fun T => if T = S₀ then 1 else 0⟩
  let M : Matrix (Fin pE × Fin pN × BasisX k) (Fin pN × BasisX k) S := fun r c =>
    (if c.2 = r.2.2 then MvPolynomial.C (bN.repr (bE r.1 • bN r.2.1) c.1) else 0) -
    (if c.1 = r.2.1 then (bE r.1 • xBas c.2).val r.2.2 else 0)
  have hmap_xBas : ∀ {C : Type} [CommRing C] [Algebra ℚ C] (σ : S →ₐ[ℚ] C)
      (φ : EAlg k) (x : XMod k C (σ ∘ MvPolynomial.X)) (T : BasisX k),
      (φ • x).val T = ∑ S₀ : BasisX k, σ ((φ • xBas S₀).val T) * x.val S₀ := by
    intro C _ _ σ φ x T
    have hx : x = ∑ S₀ : BasisX k, x.val S₀ • mapX σ MvPolynomial.X (xBas S₀) := by
      apply XMod.ext; funext U
      rw [xmod_sum_val, Finset.sum_eq_single U]
      · simp [mapX, xBas]
      · intro S₀ _ hne; simp [mapX, xBas, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [hx, smul_sum, xmod_sum_val]
    refine Finset.sum_congr rfl fun S₀ _ => ?_
    rw [smul_comm φ (x.val S₀), ← map_smul (mapX σ MvPolynomial.X)]
    change x.val S₀ * σ ((φ • xBas S₀).val T) = _
    rw [mul_comm]
  obtain ⟨f, hf_ne, hlift⟩ := exists_nonzero_poly_ker_lift M
  refine ⟨f, hf_ne, fun {C₁ C₂} _ _ _ _ σ₁ π hπ hu₁ h₂ => ?_⟩
  let σ₂ := π.comp σ₁
  let c₂ : Fin pN × BasisX k → C₂ := fun p => (h₂ (bN p.1)).val p.2
  have hc₂_ker : (M.map σ₂).mulVec c₂ = 0 := by
    funext ⟨v, u, T⟩
    change ∑ p : Fin pN × BasisX k, σ₂ (M (v, u, T) p) * c₂ p = 0
    simp only [M, map_sub, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type]
    have h1 : ∑ u' : Fin pN, ∑ S₀ : BasisX k,
        σ₂ (if S₀ = T then MvPolynomial.C (bN.repr (bE v • bN u) u') else 0) * c₂ (u', S₀) =
        (h₂ (bE v • bN u)).val T := by
      have hsum : ∀ u' : Fin pN,
          ∑ S₀ : BasisX k, σ₂ (if S₀ = T then MvPolynomial.C (bN.repr (bE v • bN u) u') else 0) * c₂ (u', S₀) =
            algebraMap ℚ C₂ (bN.repr (bE v • bN u) u') * (h₂ (bN u')).val T := fun u' => by
        rw [Finset.sum_eq_single T]
        · simp [c₂, AlgHom.commutes]
        · intro S₀ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsum]
      have hlin : bE v • bN u = ∑ u' : Fin pN, bN.repr (bE v • bN u) u' • bN u' :=
        (bN.sum_repr (bE v • bN u)).symm
      conv_rhs => rw [hlin, map_sum, xmod_sum_val]
      refine Finset.sum_congr rfl fun u' _ => ?_
      have hq : h₂ (bN.repr (bE v • bN u) u' • bN u') =
          algebraMap ℚ (EAlg k) (bN.repr (bE v • bN u) u') • h₂ (bN u') :=
        h₂.map_smul (algebraMap ℚ (EAlg k) (bN.repr (bE v • bN u) u')) (bN u')
      rw [hq, algebraMap_EAlg_smul_xmod]; rfl
    have h2 : ∑ u' : Fin pN, ∑ S₀ : BasisX k,
        σ₂ (if u' = u then (bE v • xBas S₀).val T else 0) * c₂ (u', S₀) =
        (bE v • h₂ (bN u)).val T := by
      rw [Finset.sum_eq_single u]
      · simp only [ite_true]
        exact (hmap_xBas σ₂ (bE v) (h₂ (bN u)) T).symm
      · intro u' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, map_smul, sub_self]
  obtain ⟨c₁, hc₁_ker, hc₁_proj⟩ := hlift σ₁ π hπ hu₁ c₂ hc₂_ker
  let h₁Q : N →ₗ[ℚ] XMod k C₁ (σ₁ ∘ MvPolynomial.X) :=
    bN.constr ℚ fun u => ⟨fun T => c₁ (u, T)⟩
  have h₁_val : ∀ (u : Fin pN) (T : BasisX k), (h₁Q (bN u)).val T = c₁ (u, T) := fun u T => by
    simp [h₁Q]
  have h₁_smul_basis : ∀ (v : Fin pE) (u : Fin pN), h₁Q (bE v • bN u) = bE v • h₁Q (bN u) := fun v u => by
    apply XMod.ext; funext T
    have hker := congrFun hc₁_ker (v, u, T)
    change ∑ p : Fin pN × BasisX k, σ₁ (M (v, u, T) p) * c₁ p = 0 at hker
    simp only [M, map_sub, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type] at hker
    have h1 : ∑ u' : Fin pN, ∑ S₀ : BasisX k,
        σ₁ (if S₀ = T then MvPolynomial.C (bN.repr (bE v • bN u) u') else 0) * c₁ (u', S₀) =
        (h₁Q (bE v • bN u)).val T := by
      have hsum : ∀ u' : Fin pN,
          ∑ S₀ : BasisX k, σ₁ (if S₀ = T then MvPolynomial.C (bN.repr (bE v • bN u) u') else 0) * c₁ (u', S₀) =
            algebraMap ℚ C₁ (bN.repr (bE v • bN u) u') * (h₁Q (bN u')).val T := fun u' => by
        rw [Finset.sum_eq_single T]
        · simp [h₁_val, AlgHom.commutes]
        · intro S₀ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsum]
      have hlin : bE v • bN u = ∑ u' : Fin pN, bN.repr (bE v • bN u) u' • bN u' :=
        (bN.sum_repr (bE v • bN u)).symm
      conv_rhs => rw [hlin, map_sum, xmod_sum_val]
      refine Finset.sum_congr rfl fun u' _ => ?_
      exact (congrArg (fun t : XMod k C₁ (σ₁ ∘ MvPolynomial.X) => t.val T)
        (h₁Q.map_smul (bN.repr (bE v • bN u) u') (bN u'))).symm
    have h2 : ∑ u' : Fin pN, ∑ S₀ : BasisX k,
        σ₁ (if u' = u then (bE v • xBas S₀).val T else 0) * c₁ (u', S₀) =
        (bE v • h₁Q (bN u)).val T := by
      rw [Finset.sum_eq_single u]
      · simp only [ite_true]
        rw [hmap_xBas σ₁ (bE v) (h₁Q (bN u)) T]
        refine Finset.sum_congr rfl fun S₀ _ => by rw [h₁_val]
      · intro u' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2] at hker
    exact sub_eq_zero.1 hker
  have h₁_smul : ∀ (φ : EAlg k) (n : N), h₁Q (φ • n) = φ • h₁Q n := fun φ n => by
    have hφ : φ = ∑ v : Fin pE, bE.repr φ v • bE v := (bE.sum_repr φ).symm
    have hn : n = ∑ u : Fin pN, bN.repr n u • bN u := (bN.sum_repr n).symm
    conv_lhs => rw [hφ, hn, Finset.sum_smul]
    conv_rhs => rw [hφ, hn, map_sum, Finset.sum_smul]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_sum, map_sum, smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_assoc, smul_comm (bE v), map_smul, map_smul, h₁_smul_basis, map_smul, smul_assoc,
      smul_comm (bE v), ← smul_assoc]
  let h₁ : N →ₗ[EAlg k] XMod k C₁ (σ₁ ∘ MvPolynomial.X) :=
    { toFun := h₁Q, map_add' := h₁Q.map_add, map_smul' := h₁_smul }
  refine ⟨h₁, LinearMap.ext fun n => ?_⟩
  have hn : n = ∑ u : Fin pN, bN.repr n u • bN u := (bN.sum_repr n).symm
  rw [hn]
  have hq_map : ∀ (q : ℚ) (x : N), mapX π (σ₁ ∘ MvPolynomial.X) (h₁ (q • x)) =
      q • mapX π (σ₁ ∘ MvPolynomial.X) (h₁ x) := fun q x => by
    change mapX π _ (h₁Q (q • x)) = _
    rw [map_smul]
    apply XMod.ext; funext T
    change π (algebraMap ℚ C₁ q * (h₁Q x).val T) = algebraMap ℚ C₂ q * π ((h₁Q x).val T)
    rw [map_mul, AlgHom.commutes]
  have h2_q : ∀ (q : ℚ) (x : N), h₂ (q • x) = q • h₂ x := fun q x => by
    have hq : q • x = algebraMap ℚ (EAlg k) q • x := rfl
    rw [hq, map_smul, algebraMap_EAlg_smul_xmod, algebraMap_smul]
  refine (map_sum ((mapX π (σ₁ ∘ MvPolynomial.X)).comp h₁) _ _).trans
    (Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (map_sum h₂ _ _).symm)
  rw [LinearMap.comp_apply, hq_map, h2_q]
  congr 1
  apply XMod.ext; funext T
  change π ((h₁Q (bN u)).val T) = (h₂ (bN u)).val T
  rw [h₁_val, hc₁_proj (u, T)]

end HomLift

section AbstractLadder

lemma extChain_ladder_eq {E : Type} [Ring E] :
    ∀ (d : ℕ)
      (A : Fin (d + 1) → ModuleCat.{0} E) (M : Fin d → ModuleCat.{0} E)
      (fS : ∀ j : Fin d, A j.succ ⟶ M j) (gS : ∀ j : Fin d, M j ⟶ A j.castSucc)
      (hfgS : ∀ j : Fin d, fS j ≫ gS j = 0)
      (hS : ∀ j : Fin d, (ShortComplex.mk (fS j) (gS j) (hfgS j)).ShortExact)
      (K : Fin (d + 1) → ModuleCat.{0} E) (P : Fin d → ModuleCat.{0} E)
      (fT : ∀ j : Fin d, K j.succ ⟶ P j) (gT : ∀ j : Fin d, P j ⟶ K j.castSucc)
      (hfgT : ∀ j : Fin d, fT j ≫ gT j = 0)
      (hT : ∀ j : Fin d, (ShortComplex.mk (fT j) (gT j) (hfgT j)).ShortExact)
      (φ : ∀ i : Fin (d + 1), K i ⟶ A i) (ψ : ∀ j : Fin d, P j ⟶ M j)
      (_ : ∀ j : Fin d, fT j ≫ ψ j = φ j.succ ≫ fS j)
      (_ : ∀ j : Fin d, ψ j ≫ gS j = gT j ≫ φ j.castSucc),
      (Abelian.Ext.mk₀ (φ 0)).comp (extChain d A (fun j => (hS j).extClass)) (zero_add d) =
        (extChain d K (fun j => (hT j).extClass)).comp (Abelian.Ext.mk₀ (φ (Fin.last d))) (add_zero d)
  | 0, A, _, _, _, _, _, K, _, _, _, _, _, φ, _, _, _ => by
    change (Abelian.Ext.mk₀ (φ 0)).comp (Abelian.Ext.mk₀ (𝟙 (A 0))) (add_zero 0) =
      (Abelian.Ext.mk₀ (𝟙 (K 0))).comp (Abelian.Ext.mk₀ (φ 0)) (zero_add 0)
    rw [Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp]
  | d + 1, A, M, fS, gS, hfgS, hS, K, P, fT, gT, hfgT, hT, φ, ψ, hcomm1, hcomm2 => by
    have ih := extChain_ladder_eq d
      (fun i => A i.succ) (fun j => M j.succ) (fun j => fS j.succ) (fun j => gS j.succ)
      (fun j => hfgS j.succ) (fun j => hS j.succ)
      (fun i => K i.succ) (fun j => P j.succ) (fun j => fT j.succ) (fun j => gT j.succ)
      (fun j => hfgT j.succ) (fun j => hT j.succ)
      (fun i => φ i.succ) (fun j => ψ j.succ) (fun j => hcomm1 j.succ) (fun j => hcomm2 j.succ)
    let mor0 : ShortComplex.mk (fT 0) (gT 0) (hfgT 0) ⟶ ShortComplex.mk (fS 0) (gS 0) (hfgS 0) :=
      { τ₁ := φ 1, τ₂ := ψ 0, τ₃ := φ 0, comm₁₂ := (hcomm1 0).symm, comm₂₃ := hcomm2 0 }
    have hnat : (hT 0).extClass.comp (Abelian.Ext.mk₀ (φ 1)) (add_zero 1) =
        (Abelian.Ext.mk₀ (φ 0)).comp (hS 0).extClass (zero_add 1) :=
      ShortComplex.ShortExact.extClass_naturality (hT 0) (hS 0) mor0
    change (Abelian.Ext.mk₀ (φ 0)).comp
        ((hS 0).extClass.comp (extChain d (fun i => A i.succ) (fun j => (hS j.succ).extClass)) (by omega))
        (zero_add (d + 1)) =
      ((hT 0).extClass.comp (extChain d (fun i => K i.succ) (fun j => (hT j.succ).extClass)) (by omega)).comp
        (Abelian.Ext.mk₀ (φ (Fin.last (d + 1)))) (add_zero (d + 1))
    let eA := extChain d (fun i => A i.succ) (fun j => (hS j.succ).extClass)
    let eK := extChain d (fun i => K i.succ) (fun j => (hT j.succ).extClass)
    have h1d : 1 + d = d + 1 := by omega
    have s1 := (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (φ 0)) (hS 0).extClass eA (zero_add 1) h1d
      (show 0 + 1 + d = d + 1 by omega)).symm
    have s2 := congrArg (fun t => Abelian.Ext.comp t eA h1d) hnat.symm
    have s3 := Abelian.Ext.comp_assoc (hT 0).extClass (Abelian.Ext.mk₀ (φ 1)) eA (add_zero 1) (zero_add d)
      (show 1 + 0 + d = d + 1 by omega)
    have s4 := congrArg (fun t => Abelian.Ext.comp (hT 0).extClass t h1d) ih
    have s5 := (Abelian.Ext.comp_assoc (hT 0).extClass eK (Abelian.Ext.mk₀ (φ (Fin.last (d + 1)))) h1d
      (add_zero d) (show 1 + d + 0 = d + 1 by omega)).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

lemma extChain_proj_peel {E : Type} [Ring E] :
    ∀ (d : ℕ)
      (K : Fin (d + 2) → ModuleCat.{0} E) (P : Fin (d + 1) → ModuleCat.{0} E)
      (_ : ∀ j : Fin (d + 1), Projective (P j))
      (fT : ∀ j : Fin (d + 1), K j.succ ⟶ P j) (gT : ∀ j : Fin (d + 1), P j ⟶ K j.castSucc)
      (hfgT : ∀ j : Fin (d + 1), fT j ≫ gT j = 0)
      (hT : ∀ j : Fin (d + 1), (ShortComplex.mk (fT j) (gT j) (hfgT j)).ShortExact)
      {Y : ModuleCat.{0} E} (χ : K (Fin.last (d + 1)) ⟶ Y),
      (extChain (d + 1) K (fun j => (hT j).extClass)).comp (Abelian.Ext.mk₀ χ) (add_zero (d + 1)) = 0 →
      ∃ η : P (Fin.last d) ⟶ Y, fT (Fin.last d) ≫ η = χ
  | 0, K, P, _, fT, gT, hfgT, hT, Y, χ, h0 => by
    change (((hT 0).extClass.comp (Abelian.Ext.mk₀ (𝟙 (K 1))) (add_zero 1)).comp
      (Abelian.Ext.mk₀ χ) (add_zero 1)) = 0 at h0
    have e1 := Abelian.Ext.comp_assoc (hT 0).extClass (Abelian.Ext.mk₀ (𝟙 (K 1))) (Abelian.Ext.mk₀ χ)
      (add_zero 1) (zero_add 0) (show 1 + 0 + 0 = 1 by omega)
    have e2 := congrArg (fun t => Abelian.Ext.comp (hT 0).extClass t (add_zero 1))
      (Abelian.Ext.mk₀_id_comp (Abelian.Ext.mk₀ χ))
    have h1 : (hT 0).extClass.comp (Abelian.Ext.mk₀ χ) (add_zero 1) = 0 := e2.symm.trans (e1.symm.trans h0)
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ (hT 0) Y (Abelian.Ext.mk₀ χ) (add_zero 1) h1
    obtain ⟨η, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x₂
    refine ⟨η, Abelian.Ext.addEquiv₀.symm.injective ?_⟩
    simpa [Abelian.Ext.mk₀_comp_mk₀] using hx₂
  | d + 1, K, P, hP, fT, gT, hfgT, hT, Y, χ, h0 => by
    haveI : Projective (P 0) := hP 0
    let tail := (extChain (d + 1) (fun i => K i.succ) (fun j => (hT j.succ).extClass)).comp
      (Abelian.Ext.mk₀ χ) (add_zero (d + 1))
    have h1d : 1 + (d + 1) = d + 2 := by omega
    have hstep : (hT 0).extClass.comp tail h1d = 0 := by
      have e1 := Abelian.Ext.comp_assoc (hT 0).extClass
        (extChain (d + 1) (fun i => K i.succ) (fun j => (hT j.succ).extClass)) (Abelian.Ext.mk₀ χ) h1d
        (add_zero (d + 1)) (show 1 + (d + 1) + 0 = d + 2 by omega)
      exact e1.symm.trans h0
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ (hT 0) Y tail h1d hstep
    have hx₂0 : x₂ = 0 := Abelian.Ext.eq_zero_of_projective x₂
    rw [hx₂0, Abelian.Ext.comp_zero] at hx₂
    exact extChain_proj_peel d (fun i => K i.succ) (fun j => P j.succ) (fun j => hP j.succ)
      (fun j => fT j.succ) (fun j => gT j.succ) (fun j => hfgT j.succ) (fun j => hT j.succ)
      χ hx₂.symm

lemma extChain_family_peel {E : Type} [Ring E] (d : ℕ)
    (K : Fin (d + 1) → ModuleCat.{0} E) (P : Fin d → ModuleCat.{0} E)
    (hP : ∀ j : Fin d, Projective (P j))
    (fT : ∀ j : Fin d, K j.succ ⟶ P j) (gT : ∀ j : Fin d, P j ⟶ K j.castSucc)
    (hfgT : ∀ j : Fin d, fT j ≫ gT j = 0)
    (hT : ∀ j : Fin d, (ShortComplex.mk (fT j) (gT j) (hfgT j)).ShortExact)
    (A : Fin (d + 1) → ModuleCat.{0} E) (φ : ∀ i : Fin (d + 1), K i ⟶ A i)
    (h0 : (extChain d K (fun j => (hT j).extClass)).comp
      (Abelian.Ext.mk₀ (φ (Fin.last d))) (add_zero d) = 0)
    (j : Fin d) (hj : j.succ = Fin.last d) : ∃ η : P j ⟶ A j.succ, fT j ≫ η = φ j.succ := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    obtain rfl : j = Fin.last n := Fin.succ_injective _ hj
    exact extChain_proj_peel n K P hP fT gT hfgT hT (φ (Fin.last (n + 1))) h0

end AbstractLadder

section LocTower

noncomputable def evPoly {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r ≤ d) :
    MvPolynomial (Fin d) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
  MvPolynomial.aeval fun i : Fin d =>
    if h : d - r ≤ i.1 then MvPolynomial.X ⟨i.1 - (d - r), by omega⟩ else MvPolynomial.C (α i)

noncomputable def evAll {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r ≤ d) :
    MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun j : Fin r => α ⟨d - r + j.1, by omega⟩

lemma evAll_comp_evPoly {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r ≤ d) :
    (evAll α r hr).comp (evPoly α r hr) = MvPolynomial.aeval α := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, evPoly, evAll, MvPolynomial.aeval_X]
  split_ifs with h
  · simp only [MvPolynomial.aeval_X]
    congr 1; apply Fin.ext; dsimp; omega
  · simp

noncomputable def fPoly {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r ≤ d) :
    MvPolynomial (Fin r) ℚ :=
  evPoly α r hr f

lemma fPoly_ne_zero {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ) (hr : r ≤ d) : fPoly α f r hr ≠ 0 := fun h0 => hα (by
  have h1 := congrArg (evAll α r hr) h0
  rw [map_zero] at h1
  have h2 : evAll α r hr (fPoly α f r hr) = MvPolynomial.eval α f := by
    change ((evAll α r hr).comp (evPoly α r hr)) f = _
    rw [evAll_comp_evPoly α r hr]; rfl
  rw [h2] at h1; exact h1)

abbrev LocRing {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r ≤ d) : Type :=
  Localization.Away (fPoly α f r hr)

lemma locRing_isDomain {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ) (hr : r ≤ d) : IsDomain (LocRing α f r hr) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers (fPoly α f r hr)) fun y hy => by
    obtain ⟨n, rfl⟩ := hy
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (fPoly_ne_zero hα r hr))

lemma locRing_algebraMap_injective {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ) (hr : r ≤ d) :
    Function.Injective (algebraMap (MvPolynomial (Fin r) ℚ) (LocRing α f r hr)) :=
  IsLocalization.injective (M := Submonoid.powers (fPoly α f r hr)) (LocRing α f r hr) fun y hy => by
    obtain ⟨n, rfl⟩ := hy
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (fPoly_ne_zero hα r hr))

noncomputable def σLoc {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r ≤ d) :
    MvPolynomial (Fin d) ℚ →ₐ[ℚ] LocRing α f r hr :=
  (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin r) ℚ) (LocRing α f r hr)).comp (evPoly α r hr)

lemma σLoc_f_isUnit {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r ≤ d) :
    IsUnit (σLoc α f r hr f) :=
  IsLocalization.Away.algebraMap_isUnit (fPoly α f r hr)

noncomputable def aLoc {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r ≤ d) :
    Fin d → LocRing α f r hr :=
  σLoc α f r hr ∘ MvPolynomial.X

noncomputable def stepPoly {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    MvPolynomial (Fin (r + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
  ((Polynomial.aeval (R := MvPolynomial (Fin r) ℚ) (A := MvPolynomial (Fin r) ℚ)
    (MvPolynomial.C (α ⟨d - 1 - r, by omega⟩))).restrictScalars ℚ).comp
    (MvPolynomial.finSuccEquiv ℚ r).toAlgHom

lemma stepPoly_X_zero {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    stepPoly α r hr (MvPolynomial.X 0) = MvPolynomial.C (α ⟨d - 1 - r, by omega⟩) := by
  simp [stepPoly, MvPolynomial.finSuccEquiv_X_zero]

lemma stepPoly_X_succ {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r + 1 ≤ d) (j : Fin r) :
    stepPoly α r hr (MvPolynomial.X j.succ) = MvPolynomial.X j := by
  simp [stepPoly, MvPolynomial.finSuccEquiv_X_succ]

lemma stepPoly_comp_evPoly {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    (stepPoly α r hr).comp (evPoly α (r + 1) hr) = evPoly α r (Nat.le_of_succ_le hr) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, evPoly, MvPolynomial.aeval_X]
  by_cases h1 : d - r ≤ i.1
  · have h2 : d - (r + 1) ≤ i.1 := by omega
    rw [dif_pos h2, dif_pos h1]
    have hidx : (⟨i.1 - (d - (r + 1)), by omega⟩ : Fin (r + 1)) =
        (⟨i.1 - (d - r), by omega⟩ : Fin r).succ := Fin.ext (by dsimp; omega)
    rw [hidx, stepPoly_X_succ]
  · by_cases h2 : d - (r + 1) ≤ i.1
    · rw [dif_pos h2, dif_neg h1]
      have hi : i = ⟨d - 1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx : (⟨i.1 - (d - (r + 1)), by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by dsimp; omega)
      rw [hidx, stepPoly_X_zero, hi]
    · rw [dif_neg h2, dif_neg h1]
      simp [AlgHom.commutes]

lemma stepPoly_fPoly {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    stepPoly α r hr (fPoly α f (r + 1) hr) = fPoly α f r (Nat.le_of_succ_le hr) := by
  change ((stepPoly α r hr).comp (evPoly α (r + 1) hr)) f = evPoly α r (Nat.le_of_succ_le hr) f
  rw [stepPoly_comp_evPoly]

noncomputable def πLoc {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    LocRing α f (r + 1) hr →ₐ[ℚ] LocRing α f r (Nat.le_of_succ_le hr) :=
  IsLocalization.Away.liftAlgHom (fPoly α f (r + 1) hr)
    (f := (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin r) ℚ) (LocRing α f r (Nat.le_of_succ_le hr))).comp
      (stepPoly α r hr))
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin r) ℚ) (LocRing α f r (Nat.le_of_succ_le hr))
        (stepPoly α r hr (fPoly α f (r + 1) hr)))
      rw [stepPoly_fPoly]
      exact IsLocalization.Away.algebraMap_isUnit (fPoly α f r (Nat.le_of_succ_le hr)))

lemma πLoc_algebraMap {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r + 1 ≤ d)
    (g : MvPolynomial (Fin (r + 1)) ℚ) :
    πLoc α f r hr (algebraMap (MvPolynomial (Fin (r + 1)) ℚ) (LocRing α f (r + 1) hr) g) =
      algebraMap (MvPolynomial (Fin r) ℚ) (LocRing α f r (Nat.le_of_succ_le hr)) (stepPoly α r hr g) := by
  simp only [πLoc, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  rfl

lemma πLoc_comp_σLoc {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    (πLoc α f r hr).comp (σLoc α f (r + 1) hr) = σLoc α f r (Nat.le_of_succ_le hr) := by
  apply MvPolynomial.algHom_ext; intro i
  change πLoc α f r hr (algebraMap _ (LocRing α f (r + 1) hr) (evPoly α (r + 1) hr (MvPolynomial.X i))) = _
  rw [πLoc_algebraMap]
  change algebraMap _ _ (((stepPoly α r hr).comp (evPoly α (r + 1) hr)) (MvPolynomial.X i)) = _
  rw [stepPoly_comp_evPoly]; rfl

lemma πLoc_comp_aLoc {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    πLoc α f r hr ∘ aLoc α f (r + 1) hr = aLoc α f r (Nat.le_of_succ_le hr) :=
  funext fun i => by
    change ((πLoc α f r hr).comp (σLoc α f (r + 1) hr)) (MvPolynomial.X i) = _
    rw [πLoc_comp_σLoc]; rfl

lemma πLoc_surjective {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ) (hr : r + 1 ≤ d) :
    Function.Surjective (πLoc α f r hr) := fun y => by
  haveI : IsDomain (LocRing α f r (Nat.le_of_succ_le hr)) := locRing_isDomain hα r (Nat.le_of_succ_le hr)
  obtain ⟨n, g, hy⟩ := IsLocalization.Away.surj (fPoly α f r (Nat.le_of_succ_le hr)) y
  let g' : MvPolynomial (Fin (r + 1)) ℚ := MvPolynomial.rename Fin.succ g
  have hg' : stepPoly α r hr g' = g := by
    have hcomp : (stepPoly α r hr).comp (MvPolynomial.rename Fin.succ) = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext; intro j
      simp [stepPoly_X_succ]
    exact AlgHom.congr_fun hcomp g
  let invF : LocRing α f (r + 1) hr := IsLocalization.Away.invSelf (fPoly α f (r + 1) hr)
  refine ⟨algebraMap _ (LocRing α f (r + 1) hr) g' * invF ^ n, ?_⟩
  have hmul_inv : πLoc α f r hr invF *
      algebraMap _ (LocRing α f r (Nat.le_of_succ_le hr)) (fPoly α f r (Nat.le_of_succ_le hr)) = 1 := by
    have h1 := πLoc_algebraMap α f r hr (fPoly α f (r + 1) hr)
    have h2 := congrArg (algebraMap (MvPolynomial (Fin r) ℚ) (LocRing α f r (Nat.le_of_succ_le hr)))
      (stepPoly_fPoly α f r hr)
    rw [← h2, ← h1, ← map_mul, mul_comm,
      IsLocalization.Away.mul_invSelf, map_one]
  have hpow : (πLoc α f r hr invF) ^ n *
      (algebraMap _ (LocRing α f r (Nat.le_of_succ_le hr)) (fPoly α f r (Nat.le_of_succ_le hr))) ^ n = 1 := by
    rw [← mul_pow, hmul_inv, one_pow]
  have hcancel : πLoc α f r hr (algebraMap _ (LocRing α f (r + 1) hr) g' * invF ^ n) *
      (algebraMap _ (LocRing α f r (Nat.le_of_succ_le hr)) (fPoly α f r (Nat.le_of_succ_le hr))) ^ n =
      y * (algebraMap _ (LocRing α f r (Nat.le_of_succ_le hr)) (fPoly α f r (Nat.le_of_succ_le hr))) ^ n := by
    rw [map_mul, map_pow, πLoc_algebraMap, hg', mul_assoc, hpow, mul_one, hy]
  have hne : (algebraMap (MvPolynomial (Fin r) ℚ) (LocRing α f r (Nat.le_of_succ_le hr))
      (fPoly α f r (Nat.le_of_succ_le hr))) ^ n ≠ 0 := by
    rw [← map_pow]
    intro h0
    exact pow_ne_zero n (fPoly_ne_zero hα r (Nat.le_of_succ_le hr))
      (locRing_algebraMap_injective hα r (Nat.le_of_succ_le hr) (by rw [map_zero]; exact h0))
  exact mul_right_cancel₀ hne hcancel

noncomputable def δPoly {d : ℕ} (α : Fin d → ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    MvPolynomial (Fin (r + 1)) ℚ :=
  MvPolynomial.X 0 - MvPolynomial.C (α ⟨d - 1 - r, by omega⟩)

noncomputable def δLoc {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    LocRing α f (r + 1) hr :=
  algebraMap (MvPolynomial (Fin (r + 1)) ℚ) (LocRing α f (r + 1) hr) (δPoly α r hr)

lemma δLoc_ne_zero {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ) (hr : r + 1 ≤ d) : δLoc α f r hr ≠ 0 := fun h0 => by
  have h1 : δPoly α r hr = 0 := locRing_algebraMap_injective hα (r + 1) hr (by rw [map_zero]; exact h0)
  have h2 := congrArg (MvPolynomial.eval (fun _ : Fin (r + 1) => α ⟨d - 1 - r, by omega⟩ + 1)) h1
  simp [δPoly] at h2

lemma πLoc_δLoc {d : ℕ} (α : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) (r : ℕ) (hr : r + 1 ≤ d) :
    πLoc α f r hr (δLoc α f r hr) = 0 := by
  rw [δLoc, πLoc_algebraMap, δPoly, map_sub, stepPoly_X_zero]
  simp [AlgHom.commutes]

lemma πLoc_ker_iff {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ) (hr : r + 1 ≤ d) (x : LocRing α f (r + 1) hr) :
    πLoc α f r hr x = 0 ↔ ∃ y : LocRing α f (r + 1) hr, δLoc α f r hr * y = x := by
  haveI : IsDomain (LocRing α f (r + 1) hr) := locRing_isDomain hα (r + 1) hr
  constructor
  · intro hx0
    obtain ⟨n, g, hx⟩ := IsLocalization.Away.surj (fPoly α f (r + 1) hr) x
    have hsg : stepPoly α r hr g = 0 := by
      apply locRing_algebraMap_injective hα r (Nat.le_of_succ_le hr)
      rw [← πLoc_algebraMap α f r hr g, map_zero, ← hx, map_mul, hx0, zero_mul]
    let p : Polynomial (MvPolynomial (Fin r) ℚ) := MvPolynomial.finSuccEquiv ℚ r g
    have hroot : p.IsRoot (MvPolynomial.C (α ⟨d - 1 - r, by omega⟩)) := by
      simpa [Polynomial.IsRoot, p, stepPoly, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hsg
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hroot
    let h : MvPolynomial (Fin (r + 1)) ℚ := (MvPolynomial.finSuccEquiv ℚ r).symm q
    have hg_eq : g = δPoly α r hr * h := by
      apply (MvPolynomial.finSuccEquiv ℚ r).injective
      rw [map_mul, (MvPolynomial.finSuccEquiv ℚ r).apply_symm_apply]
      have hδp : MvPolynomial.finSuccEquiv ℚ r (δPoly α r hr) =
          Polynomial.X - Polynomial.C (MvPolynomial.C (α ⟨d - 1 - r, by omega⟩)) := by
        rw [δPoly, map_sub, MvPolynomial.finSuccEquiv_X_zero, finSuccEquiv_C']
      rw [hδp]; exact hq
    let invF : LocRing α f (r + 1) hr := IsLocalization.Away.invSelf (fPoly α f (r + 1) hr)
    refine ⟨algebraMap _ (LocRing α f (r + 1) hr) h * invF ^ n, ?_⟩
    have hpow : invF ^ n * (algebraMap _ (LocRing α f (r + 1) hr) (fPoly α f (r + 1) hr)) ^ n = 1 := by
      rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
    have hcancel : (δLoc α f r hr * (algebraMap _ (LocRing α f (r + 1) hr) h * invF ^ n)) *
        (algebraMap _ (LocRing α f (r + 1) hr) (fPoly α f (r + 1) hr)) ^ n =
        x * (algebraMap _ (LocRing α f (r + 1) hr) (fPoly α f (r + 1) hr)) ^ n := by
      rw [hx, hg_eq, map_mul]
      calc (δLoc α f r hr * (algebraMap _ (LocRing α f (r + 1) hr) h * invF ^ n)) *
            (algebraMap _ (LocRing α f (r + 1) hr) (fPoly α f (r + 1) hr)) ^ n
          = (δLoc α f r hr * algebraMap _ (LocRing α f (r + 1) hr) h) *
              (invF ^ n * (algebraMap _ (LocRing α f (r + 1) hr) (fPoly α f (r + 1) hr)) ^ n) := by ring
        _ = δLoc α f r hr * algebraMap _ (LocRing α f (r + 1) hr) h := by rw [hpow, mul_one]
    have hne : (algebraMap (MvPolynomial (Fin (r + 1)) ℚ) (LocRing α f (r + 1) hr)
        (fPoly α f (r + 1) hr)) ^ n ≠ 0 := by
      rw [← map_pow]
      intro h0
      exact pow_ne_zero n (fPoly_ne_zero hα (r + 1) hr)
        (locRing_algebraMap_injective hα (r + 1) hr (by rw [map_zero]; exact h0))
    exact mul_right_cancel₀ hne hcancel
  · rintro ⟨y, rfl⟩
    rw [map_mul, πLoc_δLoc, zero_mul]

lemma locRing0_finite_rat {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) :
    Module.Finite ℚ (LocRing α f 0 (Nat.zero_le d)) := by
  haveI : IsDomain (LocRing α f 0 (Nat.zero_le d)) := locRing_isDomain hα 0 (Nat.zero_le d)
  have hsurj : Function.Surjective (algebraMap ℚ (LocRing α f 0 (Nat.zero_le d))) := fun x => by
    obtain ⟨n, g, hx⟩ := IsLocalization.Away.surj (fPoly α f 0 (Nat.zero_le d)) x
    let cg : ℚ := MvPolynomial.eval Fin.elim0 g
    let cf : ℚ := MvPolynomial.eval Fin.elim0 (fPoly α f 0 (Nat.zero_le d))
    have hcf : cf ≠ 0 := by
      have h2 : cf = MvPolynomial.eval α f := by
        have h3 : evAll α 0 (Nat.zero_le d) (MvPolynomial.C cf) = cf := by
          rw [evAll, MvPolynomial.aeval_C]; rfl
        have h4 : evAll α 0 (Nat.zero_le d) (fPoly α f 0 (Nat.zero_le d)) = MvPolynomial.eval α f := by
          change ((evAll α 0 (Nat.zero_le d)).comp (evPoly α 0 (Nat.zero_le d))) f = _
          rw [evAll_comp_evPoly α 0 (Nat.zero_le d)]; rfl
        exact h3.symm.trans ((congrArg (evAll α 0 (Nat.zero_le d)) (mvPoly_fin0_eq_C _).symm).trans h4)
      rw [h2]; exact hα
    have hg_eq : g = MvPolynomial.C cg := mvPoly_fin0_eq_C g
    have hf_eq : fPoly α f 0 (Nat.zero_le d) = MvPolynomial.C cf := mvPoly_fin0_eq_C _
    refine ⟨cg / cf ^ n, ?_⟩
    have h1 : algebraMap ℚ (LocRing α f 0 (Nat.zero_le d)) (cg / cf ^ n) *
        (algebraMap (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le d)) (fPoly α f 0 (Nat.zero_le d))) ^ n =
        x * (algebraMap (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le d)) (fPoly α f 0 (Nat.zero_le d))) ^ n := by
      have hcast : ∀ q : ℚ, algebraMap (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le d)) (MvPolynomial.C q) =
          algebraMap ℚ (LocRing α f 0 (Nat.zero_le d)) q := fun q =>
        (IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le d)) q).symm
      have hf' := (congrArg (algebraMap (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le d))) hf_eq).trans (hcast cf)
      have hg' := (congrArg (algebraMap (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le d))) hg_eq).trans (hcast cg)
      rw [hx, hg', hf', ← map_pow (algebraMap ℚ (LocRing α f 0 (Nat.zero_le d))), ← map_mul, div_mul_cancel₀ cg (pow_ne_zero n hcf)]
    have hne : (algebraMap (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le d))
        (fPoly α f 0 (Nat.zero_le d))) ^ n ≠ 0 := by
      rw [← map_pow]
      intro h0
      exact pow_ne_zero n (fPoly_ne_zero hα 0 (Nat.zero_le d))
        (locRing_algebraMap_injective hα 0 (Nat.zero_le d) (by rw [map_zero]; exact h0))
    exact mul_right_cancel₀ hne h1
  exact Module.Finite.of_surjective (Algebra.linearMap ℚ (LocRing α f 0 (Nat.zero_le d))) hsurj

noncomputable def evαLoc {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) : LocRing α f d le_rfl →ₐ[ℚ] ℚ :=
  IsLocalization.Away.liftAlgHom (fPoly α f d le_rfl) (f := MvPolynomial.aeval α) (by
    have hfd : fPoly α f d le_rfl = f := by
      have hcomp : evPoly α d le_rfl = AlgHom.id ℚ (MvPolynomial (Fin d) ℚ) := by
        apply MvPolynomial.algHom_ext; intro i; simp [evPoly]
      exact AlgHom.congr_fun hcomp f
    rw [hfd]
    exact IsUnit.mk0 (MvPolynomial.eval α f) hα)

lemma evαLoc_comp_aLoc {d : ℕ} {α : Fin d → ℚ} {f : MvPolynomial (Fin d) ℚ}
    (hα : MvPolynomial.eval α f ≠ 0) :
    evαLoc hα ∘ aLoc α f d le_rfl = α := funext fun i => by
  change evαLoc hα (algebraMap _ (LocRing α f d le_rfl) (evPoly α d le_rfl (MvPolynomial.X i))) = α i
  have h1 : evPoly α d le_rfl (MvPolynomial.X i) = MvPolynomial.X i := by simp [evPoly]
  rw [h1, evαLoc, IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  simp

end LocTower

section NonVanishing

lemma eP_smul_xmod_odd_zero {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) (x : XMod k C a) (S : BasisX k) (hS : ¬ Even S.1.card) :
    (eP k • x).val S = 0 := by
  let y : ExtC k C := extMapC (eP k) (inclX a x)
  have hy_odd : ∀ T : Finset (Fin (2 * k + 1)), ¬ Even T.card → y T = 0 := fun T hTo => by
    change ∑ U, algebraMap ℚ C (φToExt (eP k) (ExtAlg.eb U) T) * inclX a x U = 0
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hUe : Even U.card
    · have hsym : (toExtProd k).symm (ExtAlg.eb U) = (EvenExt.eb ⟨U, hUe⟩, 0) := by
        apply (toExtProd k).injective
        rw [(toExtProd k).apply_symm_apply]
        change ExtAlg.eb U = EvenExt.toExt (EvenExt.eb ⟨U, hUe⟩) + OddExt.toExt 0
        rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
      have hφ : φToExt (eP k) (ExtAlg.eb U) = ExtAlg.eb U := by
        change toExtProd k (eP k ((toExtProd k).symm (ExtAlg.eb U))) = _
        rw [hsym]
        change EvenExt.toExt (EvenExt.eb ⟨U, hUe⟩) + OddExt.toExt 0 = _
        rw [EvenExt.toExt_eb, OddExt.toExt_zero, add_zero]
      have hUT : T ≠ U := fun h => hTo (h ▸ hUe)
      rw [hφ, ExtAlg.eb_apply, if_neg hUT, map_zero, zero_mul]
    · have hUo : Odd U.card := Nat.not_even_iff_odd.1 hUe
      have hsym : (toExtProd k).symm (ExtAlg.eb U) = (0, OddExt.eb ⟨U, hUo⟩) := by
        apply (toExtProd k).injective
        rw [(toExtProd k).apply_symm_apply]
        change ExtAlg.eb U = EvenExt.toExt 0 + OddExt.toExt (OddExt.eb ⟨U, hUo⟩)
        rw [EvenExt.toExt_zero, OddExt.toExt_eb, zero_add]
      have hφ : φToExt (eP k) (ExtAlg.eb U) = 0 := by
        change toExtProd k (eP k ((toExtProd k).symm (ExtAlg.eb U))) = _
        rw [hsym]
        change EvenExt.toExt 0 + OddExt.toExt 0 = 0
        rw [EvenExt.toExt_zero, OddExt.toExt_zero, add_zero]
      rw [hφ, ExtAlg.zero_apply, map_zero, zero_mul]
  change (projX a y).val S = 0
  change noZero y S.1 - extMulC (wC a) (stripZero y) S.1 = 0
  have h1 : noZero y S.1 = 0 := by simp [noZero, S.2.1, hy_odd S.1 hS]
  have h2 : extMulC (wC a) (stripZero y) S.1 = 0 := by
    unfold extMulC
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hA1 : A.card = 1
    · have hsub : A ⊆ S.1 := Finset.mem_powerset.1 hA
      have hpos : 1 ≤ S.1.card := by have := Finset.card_le_card hsub; omega
      have h0_not : (0 : Fin (2 * k + 1)) ∉ S.1 \ A := fun h => S.2.1 (Finset.mem_sdiff.1 h).1
      have hcard_ins : (insert 0 (S.1 \ A)).card = S.1.card := by
        rw [Finset.card_insert_of_notMem h0_not, Finset.card_sdiff_of_subset hsub, hA1]; omega
      have hodd_ins : ¬ Even (insert 0 (S.1 \ A)).card := hcard_ins ▸ hS
      simp [stripZero, h0_not, hy_odd _ hodd_ins]
    · rw [wC_deg1 a A hA1, mul_zero, zero_mul]
  rw [h1, h2, sub_self]

def xmodCast {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    {a b : Fin (2 * k - 1) → C} (h : a = b) : XMod k C a →ₗ[EAlg k] XMod k C b where
  toFun x := ⟨x.val⟩
  map_add' _ _ := rfl
  map_smul' φ x := by subst h; rfl

def topTail (k r : ℕ) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.filter fun i : Fin (2 * k + 1) => 2 * k - r ≤ i.1 ∧ i.1 ≤ 2 * k - 1 ∧ 1 ≤ i.1

lemma topTail_zero (k : ℕ) : topTail k 0 = ∅ := by
  ext i; simp only [topTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  omega

lemma topTail_succ {k r : ℕ} (hr : r < 2 * k - 1) :
    topTail k (r + 1) = insert ⟨2 * k - 1 - r, by omega⟩ (topTail k r) := by
  ext i
  simp only [topTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

lemma notMem_topTail {k r : ℕ} (hr : r < 2 * k - 1) :
    (⟨2 * k - 1 - r, by omega⟩ : Fin (2 * k + 1)) ∉ topTail k r := by
  simp only [topTail, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma topTail_card {k : ℕ} : ∀ {r : ℕ}, r ≤ 2 * k - 1 → (topTail k r).card = r
  | 0, _ => by rw [topTail_zero]; simp
  | r + 1, hr => by
    rw [topTail_succ (by omega), Finset.card_insert_of_notMem (notMem_topTail (by omega)),
      topTail_card (by omega)]

lemma zero_notMem_topTail {k r : ℕ} (hr : r ≤ 2 * k - 1) :
    (0 : Fin (2 * k + 1)) ∉ topTail k r := by
  simp only [topTail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]
  omega

def topTailB (k r : ℕ) (hr : r ≤ 2 * k - 1) : BasisX k :=
  ⟨topTail k r, zero_notMem_topTail hr, by rw [topTail_card hr]; exact hr⟩

lemma extSign_topTail_step {k r : ℕ} (hr : r < 2 * k - 1) :
    extSign ({⟨2 * k - 1 - r, by omega⟩} : Finset (Fin (2 * k + 1))) (topTail k r) = 1 := by
  have hd : Disjoint ({⟨2 * k - 1 - r, by omega⟩} : Finset (Fin (2 * k + 1))) (topTail k r) :=
    Finset.disjoint_singleton_left.2 (notMem_topTail hr)
  simp only [extSign, hd, ite_true]
  have hempty : (({⟨2 * k - 1 - r, by omega⟩} : Finset (Fin (2 * k + 1))) ×ˢ topTail k r).filter
      (fun p => p.2 < p.1) = ∅ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, topTail,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨rfl, hb1, _⟩ hlt
    have : b.1 < 2 * k - 1 - r := hlt
    omega
  rw [hempty, Finset.card_empty, pow_zero]

def xTail {k : ℕ} {C : Type} [CommRing C] (a : Fin (2 * k - 1) → C)
    (r : ℕ) (hr : r ≤ 2 * k - 1) : XMod k C a :=
  ⟨fun S => if S = topTailB k r hr then (-1 : C) ^ r else 0⟩

lemma inclX_xTail {k : ℕ} {C : Type} [CommRing C] [Algebra ℚ C] (a : Fin (2 * k - 1) → C)
    (r : ℕ) (hr : r ≤ 2 * k - 1) :
    inclX a (xTail a r hr) = ((-1 : C) ^ r) • ebC (topTail k r) := by
  funext S
  simp only [inclX, xTail, ebC, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hS : S = topTail k r
  · subst hS
    have hmem : (0 : Fin (2 * k + 1)) ∉ topTail k r ∧ (topTail k r).card ≤ 2 * k - 1 :=
      (topTailB k r hr).2
    simp [dif_pos hmem, topTailB]
  · split_ifs with h1 h2
    · exact absurd (congrArg Subtype.val h2) hS
    · simp
    · simp

def projSummand {E : Type} [Ring E] (e : E) : Submodule E E where
  carrier := { φ | φ * e = φ }
  zero_mem' := zero_mul e
  add_mem' hx hy := by change (_ + _) * e = _; rw [add_mul, hx, hy]
  smul_mem' a x hx := by change (a * x) * e = a * x; rw [mul_assoc, hx]

lemma projective_projSummand {E : Type} [Ring E] (e : E) (he : e * e = e) :
    Module.Projective E (projSummand e) := by
  let ι : projSummand e →ₗ[E] E := (projSummand e).subtype
  let π : E →ₗ[E] projSummand e :=
    { toFun := fun a => ⟨a * e, by change (a * e) * e = a * e; rw [mul_assoc, he]⟩
      map_add' := fun a b => Subtype.ext (add_mul a b e)
      map_smul' := fun a b => Subtype.ext (mul_assoc a b e) }
  exact Module.Projective.of_split ι π (LinearMap.ext fun x => Subtype.ext x.2)

noncomputable abbrev AObjN {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r ≤ 2 * k - 1) : ModuleCat.{0} (EAlg k) :=
  ModuleCat.of (EAlg k) (XMod k (LocRing α f r hr) (aLoc α f r hr))

noncomputable def fSLin {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1) :
    XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr) →ₗ[EAlg k]
      XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr) where
  toFun x := δLoc α f r hr • x
  map_add' x y := smul_add _ x y
  map_smul' φ x := (smul_comm φ (δLoc α f r hr) x).symm

noncomputable def gSLin {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1) :
    XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr) →ₗ[EAlg k]
      XMod k (LocRing α f r (Nat.le_of_succ_le hr)) (aLoc α f r (Nat.le_of_succ_le hr)) :=
  (xmodCast (πLoc_comp_aLoc α f r hr)).comp (mapX (πLoc α f r hr) (aLoc α f (r + 1) hr))

lemma fSLin_val {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1)
    (x : XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr)) (S : BasisX k) :
    (fSLin α f r hr x).val S = δLoc α f r hr * x.val S := rfl

lemma gSLin_val {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1)
    (x : XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr)) (S : BasisX k) :
    (gSLin α f r hr x).val S = πLoc α f r hr (x.val S) := rfl

lemma gSLin_fSLin {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1)
    (x : XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr)) :
    gSLin α f r hr (fSLin α f r hr x) = 0 := by
  refine XMod.ext (funext fun S => ?_)
  rw [gSLin_val, fSLin_val, map_mul, πLoc_δLoc, zero_mul]; rfl

lemma fSLin_injective {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ)
    (hr : r + 1 ≤ 2 * k - 1) : Function.Injective (fSLin α f r hr) := by
  haveI : IsDomain (LocRing α f (r + 1) hr) := locRing_isDomain hα (r + 1) hr
  intro x₁ x₂ h
  refine XMod.ext (funext fun S => ?_)
  have hS : δLoc α f r hr * x₁.val S = δLoc α f r hr * x₂.val S :=
    congrArg (fun u : XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr) => u.val S) h
  exact mul_left_cancel₀ (δLoc_ne_zero hα r hr) hS

lemma gSLin_surjective {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ)
    (hr : r + 1 ≤ 2 * k - 1) : Function.Surjective (gSLin α f r hr) := fun y => by
  choose x hx using fun S : BasisX k => πLoc_surjective hα r hr (y.val S)
  exact ⟨⟨x⟩, XMod.ext (funext hx)⟩

lemma gSLin_ker {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ)
    (hr : r + 1 ≤ 2 * k - 1) (x : XMod k (LocRing α f (r + 1) hr) (aLoc α f (r + 1) hr))
    (hx : gSLin α f r hr x = 0) : ∃ y, fSLin α f r hr y = x := by
  have hcomp : ∀ S : BasisX k, ∃ y : LocRing α f (r + 1) hr, δLoc α f r hr * y = x.val S := fun S =>
    (πLoc_ker_iff hα r hr (x.val S)).1
      (congrArg (fun u : XMod k (LocRing α f r (Nat.le_of_succ_le hr))
        (aLoc α f r (Nat.le_of_succ_le hr)) => u.val S) hx)
  choose y hy using hcomp
  exact ⟨⟨y⟩, XMod.ext (funext hy)⟩

noncomputable def fSN {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1) :
    AObjN α f (r + 1) hr ⟶ AObjN α f (r + 1) hr := ModuleCat.ofHom (fSLin α f r hr)

noncomputable def gSN {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1) :
    AObjN α f (r + 1) hr ⟶ AObjN α f r (Nat.le_of_succ_le hr) := ModuleCat.ofHom (gSLin α f r hr)

lemma fSN_comp_gSN {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1) :
    fSN α f r hr ≫ gSN α f r hr = 0 := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => gSLin_fSLin α f r hr x

lemma hSN_exact {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) (r : ℕ)
    (hr : r + 1 ≤ 2 * k - 1) :
    (ShortComplex.mk (fSN α f r hr) (gSN α f r hr) (fSN_comp_gSN α f r hr)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (fSLin_injective hα r hr) (gSLin_surjective hα r hr)
  intro x
  constructor
  · intro hx
    exact gSLin_ker hα r hr x hx
  · rintro ⟨y, rfl⟩
    exact gSLin_fSLin α f r hr y

noncomputable abbrev AObj {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (i : Fin (2 * k - 1 + 1)) : ModuleCat.{0} (EAlg k) :=
  AObjN α f i.1 (Nat.le_of_lt_succ i.2)

noncomputable def fS {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (j : Fin (2 * k - 1)) :
    AObj α f j.succ ⟶ AObj α f j.succ := fSN α f j.1 j.2

noncomputable def gS {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (j : Fin (2 * k - 1)) :
    AObj α f j.succ ⟶ AObj α f j.castSucc := gSN α f j.1 j.2

lemma fS_comp_gS {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (j : Fin (2 * k - 1)) :
    fS α f j ≫ gS α f j = 0 := fSN_comp_gSN α f j.1 j.2

lemma hS_exact {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) (j : Fin (2 * k - 1)) :
    (ShortComplex.mk (fS α f j) (gS α f j) (fS_comp_gS α f j)).ShortExact := hSN_exact hα j.1 j.2

lemma hA0_finE {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) :
    Module.Finite (EAlg k) (AObjN α f 0 (Nat.zero_le _)) := by
  haveI : Module.Finite ℚ (LocRing α f 0 (Nat.zero_le _)) := locRing0_finite_rat hα
  let X := XMod k (LocRing α f 0 (Nat.zero_le _)) (aLoc α f 0 (Nat.zero_le _))
  haveI : Module.Finite ℚ X := by
    let e : X ≃ₗ[ℚ] (BasisX k → LocRing α f 0 (Nat.zero_le _)) :=
      { toFun := XMod.val, invFun := XMod.mk, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun q x => funext fun S => (Algebra.smul_def q (x.val S)).symm }
    exact Module.Finite.equiv e.symm
  exact Module.Finite.of_restrictScalars_finite ℚ (EAlg k) X

def vAlpha {k : ℕ} (α : Fin (2 * k - 1) → ℚ) : OddExt k :=
  OddExt.eb ⟨{0}, ⟨0, by simp⟩⟩ +
    ∑ i : Fin (2 * k - 1), α i • OddExt.eb ⟨{⟨i.1 + 1, by omega⟩}, ⟨0, by simp⟩⟩

lemma vAlpha_deg1 {k : ℕ} (α : Fin (2 * k - 1) → ℚ) (A : OddSet k) (hA : A.1.card ≠ 1) :
    vAlpha α A = 0 := by
  simp only [vAlpha, OddExt.add_apply, OddExt.eb_apply]
  have h0 : A ≠ ⟨{0}, ⟨0, by simp⟩⟩ := fun h => hA (by rw [h]; simp)
  rw [if_neg h0, zero_add]
  have hsum : (∑ i : Fin (2 * k - 1), α i • OddExt.eb ⟨{⟨i.1 + 1, by omega⟩}, ⟨0, by simp⟩⟩) A =
      ∑ i : Fin (2 * k - 1), α i * OddExt.eb ⟨{⟨i.1 + 1, by omega⟩}, ⟨0, by simp⟩⟩ A := by
    have hval : ∀ (s : Finset (Fin (2 * k - 1))) (g : Fin (2 * k - 1) → OddExt k),
        (∑ i ∈ s, g i) A = ∑ i ∈ s, g i A := fun s g => by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, OddExt.add_apply, ih]
    rw [hval]
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [hsum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : A ≠ ⟨{⟨i.1 + 1, by omega⟩}, ⟨0, by simp⟩⟩ := fun h => hA (by rw [h]; simp)
  simp [OddExt.eb_apply, hi]

lemma vAlpha_emb {k : ℕ} (α : Fin (2 * k - 1) → ℚ) {C : Type} [CommRing C] [Algebra ℚ C] :
    embC (k := k) (C := C) (OddExt.toExt (vAlpha α)) =
      vC (fun i : Fin (2 * k - 1) => algebraMap ℚ C (α i)) := by
  funext S
  simp only [embC, vAlpha, vC, wC, OddExt.toExt_add, Pi.add_apply, ExtAlg.add_apply, map_add]
  congr 1
  · rw [OddExt.toExt_eb, ExtAlg.eb_apply]; simp [ebC]
  · have hsum1 : OddExt.toExt (∑ i : Fin (2 * k - 1),
        α i • OddExt.eb (k := k) ⟨{⟨i.1 + 1, by omega⟩}, ⟨0, by simp⟩⟩) =
        ∑ i : Fin (2 * k - 1), α i • ExtAlg.eb {⟨i.1 + 1, by omega⟩} := by
      have h : ∀ (s : Finset (Fin (2 * k - 1))) (g : Fin (2 * k - 1) → OddExt k),
          OddExt.toExt (∑ i ∈ s, g i) = ∑ i ∈ s, OddExt.toExt (g i) := fun s g => by
        induction s using Finset.cons_induction with
        | empty => exact OddExt.toExt_zero
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, OddExt.toExt_add, ih]
      rw [h]
      refine Finset.sum_congr rfl fun i _ => by rw [OddExt.toExt_smul_rat, OddExt.toExt_eb]
    rw [hsum1]
    have hval : ∀ (s : Finset (Fin (2 * k - 1))) (g : Fin (2 * k - 1) → ExtAlg (2 * k + 1)),
        (∑ i ∈ s, g i) S = ∑ i ∈ s, g i S := fun s g => by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ExtAlg.add_apply, ih]
    rw [hval, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ExtAlg.smul_apply, ExtAlg.eb_apply, ebC]
    split_ifs <;> simp

def eId (k r : ℕ) : EAlg k := if Even r then eP k else eI k
def wOp {k : ℕ} (α : Fin (2 * k - 1) → ℚ) (r : ℕ) : EAlg k :=
  if Even r then wP (vAlpha α) else wI (vAlpha α)

lemma eId_idem (k r : ℕ) : eId k r * eId k r = eId k r := by
  dsimp [eId]; split_ifs <;> [exact eP_mul_eP k; exact eI_mul_eI k]

lemma wOp_eId {k : ℕ} (α : Fin (2 * k - 1) → ℚ) (r : ℕ) : wOp α r * eId k r = wOp α r := by
  dsimp [wOp, eId]; split_ifs <;> [exact wP_mul_eP (vAlpha α); exact wI_mul_eI (vAlpha α)]

lemma eId_wOp {k : ℕ} (α : Fin (2 * k - 1) → ℚ) (r : ℕ) : eId k (r + 1) * wOp α r = wOp α r := by
  dsimp [wOp, eId]
  by_cases h : Even r
  · have h' : ¬ Even (r + 1) := by obtain ⟨m, hm⟩ := h; intro ⟨n, hn⟩; omega
    rw [if_neg h', if_pos h]; exact eI_mul_wP (vAlpha α)
  · have h' : Even (r + 1) := by obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 h; exact ⟨m + 1, by omega⟩
    rw [if_pos h', if_neg h]; exact eP_mul_wI (vAlpha α)

lemma wOp_sq {k : ℕ} (α : Fin (2 * k - 1) → ℚ) (r : ℕ) : wOp α (r + 1) * wOp α r = 0 := by
  dsimp [wOp]
  by_cases h : Even r
  · have h' : ¬ Even (r + 1) := by obtain ⟨m, hm⟩ := h; intro ⟨n, hn⟩; omega
    rw [if_neg h', if_pos h]; exact wI_mul_wP_of_deg1 (vAlpha α) (vAlpha_deg1 α)
  · have h' : Even (r + 1) := by obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 h; exact ⟨m + 1, by omega⟩
    rw [if_pos h', if_neg h]; exact wP_mul_wI_of_deg1 (vAlpha α) (vAlpha_deg1 α)

lemma eId_xTail {k : ℕ} [Fact (1 ≤ k)] {C : Type} [CommRing C] [Algebra ℚ C]
    (a : Fin (2 * k - 1) → C) (r : ℕ) (hr : r ≤ 2 * k - 1) :
    eId k r • xTail a r hr = xTail a r hr := by
  dsimp [eId]
  split_ifs with h
  · exact eP_smul_xmod_of_even a (xTail a r hr) fun S hSe => by
      have hne : S ≠ topTailB k r hr := fun heq => hSe (by rw [heq, topTailB, topTail_card hr]; exact h)
      simp [xTail, hne]
  · exact eI_smul_xmod_of_odd a (xTail a r hr) fun S hSo => by
      have hne : S ≠ topTailB k r hr := fun heq =>
        hSo (by rw [heq, topTailB, topTail_card hr]; exact Nat.not_even_iff_odd.1 h)
      simp [xTail, hne]

lemma wOp_xTail_zero {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) :
    wOp α 0 • xTail (aLoc α f 0 (Nat.zero_le _)) 0 (Nat.zero_le _) = 0 := by
  change wP (vAlpha α) • xTail (aLoc α f 0 (Nat.zero_le _)) 0 (Nat.zero_le _) = 0
  rw [wP_smul_xmod _ (vAlpha α) _ fun S hSe => by
    have hne : S ≠ topTailB k 0 (Nat.zero_le _) := fun heq =>
      hSe (by rw [heq, topTailB, topTail_card (Nat.zero_le _)]; exact ⟨0, rfl⟩)
    simp [xTail, hne]]
  rw [vAlpha_emb, inclX_xTail, pow_zero, one_smul]
  have ha0 : (fun i : Fin (2 * k - 1) => algebraMap ℚ (LocRing α f 0 (Nat.zero_le _)) (α i)) =
      aLoc α f 0 (Nat.zero_le _) :=
    funext fun i => by
      change algebraMap ℚ _ (α i) = algebraMap _ _ (evPoly α 0 (Nat.zero_le _) (MvPolynomial.X i))
      have hnot : ¬ (2 * k - 1 - 0 ≤ i.1) := by omega
      have h1 : evPoly α 0 (Nat.zero_le _) (MvPolynomial.X i) = MvPolynomial.C (α i) := by
        rw [evPoly, MvPolynomial.aeval_X, dif_neg hnot]
      rw [h1]
      exact IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 0) ℚ) (LocRing α f 0 (Nat.zero_le _)) (α i)
  rw [ha0]
  exact projX_mul_vC _ _

lemma wOp_xTail_step {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1) :
    wOp α r • xTail (aLoc α f (r + 1) hr) r (by omega) =
      δLoc α f r hr • xTail (aLoc α f (r + 1) hr) (r + 1) hr := by
  let d := 2 * k - 1
  have hw_eq : wOp α r • xTail (aLoc α f (r + 1) hr) r (by omega) =
      projX (aLoc α f (r + 1) hr) (extMulC (embC (OddExt.toExt (vAlpha α)))
        (inclX (aLoc α f (r + 1) hr) (xTail (aLoc α f (r + 1) hr) r (by omega)))) := by
    dsimp [wOp]
    split_ifs with h
    · exact wP_smul_xmod _ (vAlpha α) _ fun S hSe => by
        have hne : S ≠ topTailB k r (by omega) := fun heq =>
          hSe (by rw [heq, topTailB, topTail_card (by omega)]; exact h)
        simp [xTail, hne]
    · exact wI_smul_xmod _ (vAlpha α) _ fun S hSo => by
        have hne : S ≠ topTailB k r (by omega) := fun heq =>
          hSo (by rw [heq, topTailB, topTail_card (by omega)]; exact Nat.not_even_iff_odd.1 h)
        simp [xTail, hne]
  rw [hw_eq, vAlpha_emb, inclX_xTail]
  have hv_diff : vC (fun i : Fin d => algebraMap ℚ (LocRing α f (r + 1) hr) (α i)) =
      vC (aLoc α f (r + 1) hr) -
        ∑ i : Fin d, (aLoc α f (r + 1) hr i - algebraMap ℚ (LocRing α f (r + 1) hr) (α i)) •
          ebC {⟨i.1 + 1, by omega⟩} := by
    funext S
    simp only [vC, wC, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ i : Fin d,
        aLoc α f (r + 1) hr i * ebC {⟨i.1 + 1, by omega⟩} S -
          (aLoc α f (r + 1) hr i - algebraMap ℚ (LocRing α f (r + 1) hr) (α i)) *
            ebC {⟨i.1 + 1, by omega⟩} S =
        algebraMap ℚ (LocRing α f (r + 1) hr) (α i) * ebC {⟨i.1 + 1, by omega⟩} S := fun i => by ring
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => (h1 i).symm
  rw [hv_diff, extMulC_sub_left, map_sub, projX_mul_vC, zero_sub, extMulC_sum_left, map_sum]
  let i₀ : Fin d := ⟨d - 1 - r, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · have ha_i0 : aLoc α f (r + 1) hr i₀ - algebraMap ℚ (LocRing α f (r + 1) hr) (α i₀) =
        δLoc α f r hr := by
      change algebraMap (MvPolynomial (Fin (r + 1)) ℚ) (LocRing α f (r + 1) hr)
          (evPoly α (r + 1) hr (MvPolynomial.X i₀)) -
        algebraMap ℚ (LocRing α f (r + 1) hr) (α i₀) = _
      have h1 : evPoly α (r + 1) hr (MvPolynomial.X i₀) = MvPolynomial.X 0 := by
        simp only [evPoly, MvPolynomial.aeval_X]
        have hle : d - (r + 1) ≤ i₀.1 := by dsimp [i₀]; omega
        rw [dif_pos hle]
        congr 1; apply Fin.ext; dsimp [i₀]; omega
      rw [h1, IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin (r + 1)) ℚ) (LocRing α f (r + 1) hr),
        ← map_sub]
      rfl
    rw [ha_i0, extMulC_smul_left, extMulC_smul_right, extMulC_eb_eb]
    have hidx_eq : (⟨i₀.1 + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k - 1 - r, by omega⟩ :=
      Fin.ext (by dsimp [i₀, d]; omega)
    rw [hidx_eq, extSign_topTail_step (by omega), map_one, one_smul, ← Finset.insert_eq,
      ← topTail_succ (show r < 2 * k - 1 by omega)]
    have hmul : -(projX (aLoc α f (r + 1) hr) (δLoc α f r hr • ((-1 : LocRing α f (r + 1) hr) ^ r •
        ebC (topTail k (r + 1))))) =
        δLoc α f r hr • projX (aLoc α f (r + 1) hr)
          (inclX (aLoc α f (r + 1) hr) (xTail (aLoc α f (r + 1) hr) (r + 1) hr)) := by
      rw [inclX_xTail, map_smul, map_smul, map_smul, ← smul_neg, ← neg_smul, ← neg_one_mul,
        ← pow_succ']
    rw [hmul, projX_inclX]
  · intro i _ hne
    by_cases hlt_i : i.1 < d - 1 - r
    · have ha_eq : aLoc α f (r + 1) hr i = algebraMap ℚ (LocRing α f (r + 1) hr) (α i) := by
        change algebraMap _ _ (evPoly α (r + 1) hr (MvPolynomial.X i)) = _
        simp only [evPoly, MvPolynomial.aeval_X]
        have hnot : ¬ (d - (r + 1) ≤ i.1) := by omega
        rw [dif_neg hnot]
        exact (IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin (r + 1)) ℚ)
          (LocRing α f (r + 1) hr) _).symm
      rw [ha_eq, sub_self, zero_smul, extMulC_zero_left, map_zero]
    · have hmem : (⟨i.1 + 1, by omega⟩ : Fin (2 * k + 1)) ∈ topTail k r := by
        have : i.1 ≠ d - 1 - r := fun h => hne (Fin.ext h)
        simp only [topTail, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [d] at *; omega
      have hnd : ¬ Disjoint ({⟨i.1 + 1, by omega⟩} : Finset (Fin (2 * k + 1))) (topTail k r) :=
        fun hd => Finset.disjoint_singleton_left.1 hd hmem
      rw [extMulC_smul_left, extMulC_smul_right, extMulC_eb_eb, extSign_of_not_disjoint hnd,
        map_zero, zero_smul, smul_zero, smul_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

structure LadderState {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r ≤ 2 * k - 1) : Type 1 where
  K : ModuleCat.{0} (EAlg k)
  K_fin : Module.Finite (EAlg k) K
  z : K
  φ : K ⟶ AObjN α f r hr
  hz_e : eId k r • z = z
  hz_w : wOp α r • z = 0
  hφ_z : φ.hom z = xTail (aLoc α f r hr) r hr

structure LadderStep {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1)
    (st : LadderState α f r (Nat.le_of_succ_le hr)) : Type 1 where
  P : ModuleCat.{0} (EAlg k)
  P_proj : Projective P
  next : LadderState α f (r + 1) hr
  fT : next.K ⟶ P
  gT : P ⟶ st.K
  hfgT : fT ≫ gT = 0
  hT : (ShortComplex.mk fT gT hfgT).ShortExact
  ψ : P ⟶ AObjN α f (r + 1) hr
  gMain : P
  hcomm1 : fT ≫ ψ = next.φ ≫ fSN α f r hr
  hcomm2 : ψ ≫ gSN α f r hr = gT ≫ st.φ
  hgMain_e : eId k r • gMain = gMain
  hz_eq : fT.hom next.z = wOp α r • gMain

noncomputable def initLadderState {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) :
    LadderState α f 0 (Nat.zero_le _) where
  K := AObjN α f 0 (Nat.zero_le _)
  K_fin := hA0_finE hα
  z := xTail (aLoc α f 0 (Nat.zero_le _)) 0 (Nat.zero_le _)
  φ := 𝟙 (AObjN α f 0 (Nat.zero_le _))
  hz_e := eId_xTail (aLoc α f 0 (Nat.zero_le _)) 0 (Nat.zero_le _)
  hz_w := wOp_xTail_zero α f
  hφ_z := rfl

/-- `(p, c) ↦ p • z + ∑ c j • b j` from `E e × E^n`. -/
def coverMap {E : Type} [Ring E] (e : E) {K : Type} [AddCommGroup K] [Module E K] (z : K) {n : ℕ}
    (b : Fin n → K) : (projSummand e × (Fin n → E)) →ₗ[E] K where
  toFun p := p.1.1 • z + ∑ j, p.2 j • b j
  map_add' p q := by
    change (p.1.1 + q.1.1) • z + ∑ j, (p.2 j + q.2 j) • b j =
      (p.1.1 • z + ∑ j, p.2 j • b j) + (q.1.1 • z + ∑ j, q.2 j • b j)
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  map_smul' a p := by
    change (a * p.1.1) • z + ∑ j, (a * p.2 j) • b j = a • (p.1.1 • z + ∑ j, p.2 j • b j)
    simp only [mul_smul, smul_add, Finset.smul_sum]

lemma coverMap_apply {E : Type} [Ring E] (e : E) {K : Type} [AddCommGroup K] [Module E K] (z : K)
    {n : ℕ} (b : Fin n → K) (p : projSummand e × (Fin n → E)) :
    coverMap e z b p = p.1.1 • z + ∑ j, p.2 j • b j := rfl

lemma coverMap_surjective {E : Type} [Ring E] (e : E) {K : Type} [AddCommGroup K] [Module E K] (z : K)
    {n : ℕ} (b : Fin n → K) (hb : Submodule.span E (Set.range b) = ⊤) :
    Function.Surjective (coverMap e z b) := fun x => by
  have hx : x ∈ Submodule.span E (Set.range b) := by rw [hb]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx
  refine ⟨(0, c), ?_⟩
  change (0 : E) • z + ∑ j, c j • b j = x
  rw [zero_smul, zero_add, hc]

lemma map_coverMap {E : Type} [Ring E] (e : E) {K L : Type} [AddCommGroup K] [Module E K]
    [AddCommGroup L] [Module E L] (g : K →ₗ[E] L) (z : K) {n : ℕ} (b : Fin n → K)
    (p : projSummand e × (Fin n → E)) :
    g (coverMap e z b p) = coverMap e (g z) (fun j => g (b j)) p := by
  rw [coverMap_apply, coverMap_apply, map_add, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => g.map_smul _ _

lemma gSLin_xTail {k : ℕ} [Fact (1 ≤ k)] (α : Fin (2 * k - 1) → ℚ)
    (f : MvPolynomial (Fin (2 * k - 1)) ℚ) (r : ℕ) (hr : r + 1 ≤ 2 * k - 1) :
    gSLin α f r hr (xTail (aLoc α f (r + 1) hr) r (Nat.le_of_succ_le hr)) =
      xTail (aLoc α f r (Nat.le_of_succ_le hr)) r (Nat.le_of_succ_le hr) := by
  refine XMod.ext (funext fun S => ?_)
  rw [gSLin_val]
  change πLoc α f r hr (if S = topTailB k r (Nat.le_of_succ_le hr) then (-1) ^ r else 0) =
    if S = topTailB k r (Nat.le_of_succ_le hr) then (-1) ^ r else 0
  split_ifs
  · rw [map_pow, map_neg, map_one]
  · rw [map_zero]

lemma exists_ladderStep {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0)
    (m : ℕ) (hm : m + 1 ≤ 2 * k - 1) (st : LadderState α f m (Nat.le_of_succ_le hm)) :
    Nonempty (LadderStep α f m hm st) := by
  classical
  haveI : Module.Finite ℚ (EAlg k) := finite_EAlg k
  haveI : IsNoetherianRing (EAlg k) := IsNoetherianRing.of_finite ℚ (EAlg k)
  haveI : Module.Finite (EAlg k) st.K := st.K_fin
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := EAlg k) (M := st.K)
  haveI hprojS : Module.Projective (EAlg k) (projSummand (eId k m)) :=
    projective_projSummand (eId k m) (eId_idem k m)
  let φ₀ : st.K →ₗ[EAlg k] XMod k (LocRing α f m (Nat.le_of_succ_le hm))
    (aLoc α f m (Nat.le_of_succ_le hm)) := st.φ.hom
  have hφ₀z : φ₀ st.z = xTail (aLoc α f m (Nat.le_of_succ_le hm)) m (Nat.le_of_succ_le hm) := st.hφ_z
  let g := coverMap (eId k m) st.z b
  have hg_surj : Function.Surjective g := coverMap_surjective _ _ _ hb
  choose y hy using fun j : Fin n => gSLin_surjective hα m hm (φ₀ (b j))
  let ψ := coverMap (eId k m) (xTail (aLoc α f (m + 1) hm) m (Nat.le_of_succ_le hm)) y
  have hcomm2 : ∀ p, gSLin α f m hm (ψ p) = φ₀ (g p) := fun p => by
    rw [map_coverMap, map_coverMap, gSLin_xTail, hφ₀z]
    simp only [hy]
  have hker : ∀ x : LinearMap.ker g, ∃ w, fSLin α f m hm w = ψ x.1 := fun x =>
    gSLin_ker hα m hm (ψ x.1) (by rw [hcomm2, LinearMap.mem_ker.1 x.2, map_zero])
  choose φ' hφ' using hker
  have hfs_inj := fSLin_injective hα m hm
  let φL : LinearMap.ker g →ₗ[EAlg k] XMod k (LocRing α f (m + 1) hm) (aLoc α f (m + 1) hm) :=
    { toFun := φ'
      map_add' := fun x y => hfs_inj (by
        rw [map_add, hφ', hφ', hφ', Submodule.coe_add, map_add])
      map_smul' := fun a x => hfs_inj (by
        rw [hφ', RingHom.id_apply, map_smul, hφ', Submodule.coe_smul, map_smul]) }
  let gMain : projSummand (eId k m) × (Fin n → EAlg k) := (⟨eId k m, eId_idem k m⟩, 0)
  let w0 : projSummand (eId k m) × (Fin n → EAlg k) := (⟨wOp α m, wOp_eId α m⟩, 0)
  have hw0 : g w0 = 0 := by
    change wOp α m • st.z + ∑ j : Fin n, (0 : EAlg k) • b j = 0
    rw [st.hz_w, zero_add]
    exact Finset.sum_eq_zero fun _ _ => zero_smul _ _
  let zNew : LinearMap.ker g := ⟨w0, LinearMap.mem_ker.2 hw0⟩
  have hψw : ψ w0 = wOp α m • xTail (aLoc α f (m + 1) hm) m (Nat.le_of_succ_le hm) := by
    change wOp α m • xTail (aLoc α f (m + 1) hm) m (Nat.le_of_succ_le hm) +
      ∑ j : Fin n, (0 : EAlg k) • y j = _
    rw [Finset.sum_eq_zero (fun _ _ => zero_smul _ _), add_zero]
  have hφz : φL zNew = xTail (aLoc α f (m + 1) hm) (m + 1) hm := by
    apply hfs_inj
    exact (hφ' zNew).trans (hψw.trans (wOp_xTail_step α f m hm))
  let next : LadderState α f (m + 1) hm :=
    { K := ModuleCat.of (EAlg k) (LinearMap.ker g)
      K_fin := inferInstanceAs (Module.Finite (EAlg k) (LinearMap.ker g))
      z := zNew
      φ := ModuleCat.ofHom φL
      hz_e := Subtype.ext (Prod.ext (Subtype.ext (eId_wOp α m)) (smul_zero _))
      hz_w := Subtype.ext (Prod.ext (Subtype.ext (wOp_sq α m)) (smul_zero _))
      hφ_z := hφz }
  have hfg : (ModuleCat.ofHom (LinearMap.ker g).subtype : next.K ⟶ ModuleCat.of (EAlg k)
      (projSummand (eId k m) × (Fin n → EAlg k))) ≫ (ModuleCat.ofHom g : _ ⟶ st.K) = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => x.2
  have hex : ∀ p, g p = 0 ↔ p ∈ Set.range (LinearMap.ker g).subtype := fun p =>
    ⟨fun hp => ⟨⟨p, LinearMap.mem_ker.2 hp⟩, rfl⟩, by
      rintro ⟨x, rfl⟩
      exact LinearMap.mem_ker.1 x.2⟩
  exact ⟨
    { P := ModuleCat.of (EAlg k) (projSummand (eId k m) × (Fin n → EAlg k))
      P_proj := (IsProjective.iff_projective _).1 inferInstance
      next := next
      fT := ModuleCat.ofHom (LinearMap.ker g).subtype
      gT := ModuleCat.ofHom g
      hfgT := hfg
      hT := ModuleCat.shortComplex_shortExact _ hex Subtype.val_injective hg_surj
      ψ := ModuleCat.ofHom ψ
      gMain := gMain
      hcomm1 := by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => (hφ' x).symm
      hcomm2 := by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun p => hcomm2 p
      hgMain_e := Prod.ext (Subtype.ext (eId_idem k m)) (smul_zero _)
      hz_eq := Prod.ext (Subtype.ext (wOp_eId α m).symm) (smul_zero _).symm }⟩

noncomputable def makeLadderStep {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0)
    (m : ℕ) (hm : m + 1 ≤ 2 * k - 1) (st : LadderState α f m (Nat.le_of_succ_le hm)) :
    LadderStep α f m hm st := (exists_ladderStep hα m hm st).some

noncomputable def getLadderState {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0) :
    (r : ℕ) → (hr : r ≤ 2 * k - 1) → LadderState α f r hr
  | 0, _ => initLadderState hα
  | r + 1, hr => (makeLadderStep hα r hr (getLadderState hα r (Nat.le_of_succ_le hr))).next

lemma final_contra {k : ℕ} [Fact (1 ≤ k)] {α : Fin (2 * k - 1) → ℚ}
    {f : MvPolynomial (Fin (2 * k - 1)) ℚ} (hα : MvPolynomial.eval α f ≠ 0)
    {s : ℕ} (hs : s ≤ 2 * k - 1) (hs' : s = 2 * k - 1)
    (u : XMod k (LocRing α f s hs) (aLoc α f s hs)) (he : eP k • u = u)
    (hw : wP (vAlpha α) • u = xTail (aLoc α f s hs) s hs) : False := by
  subst hs'
  let T : XMod k (LocRing α f (2 * k - 1) hs) (aLoc α f (2 * k - 1) hs) →ₗ[EAlg k] XMod k ℚ α :=
    (xmodCast (evαLoc_comp_aLoc hα)).comp (mapX (evαLoc hα) (aLoc α f (2 * k - 1) hs))
  have hu_eP : eP k • T u = T u := (T.map_smul _ _).symm.trans (congrArg T he)
  have hu_even : ∀ S : BasisX k, ¬ Even S.1.card → (T u).val S = 0 := fun S hS => by
    rw [← hu_eP]
    exact eP_smul_xmod_odd_zero α (T u) S hS
  have hLHS0 : wP (vAlpha α) • T u = 0 := by
    rw [wP_smul_xmod α (vAlpha α) (T u) hu_even, vAlpha_emb]
    exact projX_mul_vC α (inclX α (T u))
  have h1 : wP (vAlpha α) • T u = T (xTail (aLoc α f (2 * k - 1) hs) (2 * k - 1) hs) :=
    (T.map_smul _ _).symm.trans (congrArg T hw)
  have hcontr := congrArg (fun x : XMod k ℚ α => x.val (topTailB k (2 * k - 1) hs)) (hLHS0.symm.trans h1)
  change (0 : ℚ) = evαLoc hα (if topTailB k (2 * k - 1) hs = topTailB k (2 * k - 1) hs then
    (-1) ^ (2 * k - 1) else 0) at hcontr
  rw [if_pos rfl, map_pow, map_neg, map_one] at hcontr
  exact pow_ne_zero (2 * k - 1) (by norm_num : (-1 : ℚ) ≠ 0) hcontr.symm

theorem repdim_algA_ge {k e : ℕ} (hk : 1 ≤ k) (hrep : RepDimLE (AlgA k) e) : 2 * k - 1 ≤ e := by
  classical
  haveI : Fact (1 ≤ k) := ⟨hk⟩
  let d := 2 * k - 1
  have hd : 1 ≤ d := by omega
  obtain ⟨N, hNfin, hNres⟩ := exists_N_res_algA hrep
  haveI : Module.Finite (EAlg k) N := hNfin
  obtain ⟨f, hf_ne, hlift⟩ := exists_poly_hom_lift N
  obtain ⟨α, hα⟩ := exists_eval_ne_zero f hf_ne
  have hkill : ∀ (j : Fin d) (y : Abelian.Ext.{0} N (AObj α f j.castSucc) 0),
      y.comp (hS_exact hα j).extClass (zero_add 1) = 0 := fun j y => by
    obtain ⟨h, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective y
    let h₂ : N →ₗ[EAlg k] XMod k (LocRing α f j.1 (by omega))
        (((πLoc α f j.1 j.2).comp (σLoc α f (j.1 + 1) j.2)) ∘ MvPolynomial.X) :=
      (xmodCast (πLoc_comp_aLoc α f j.1 j.2).symm).comp h.hom
    obtain ⟨h₁, hh₁⟩ := hlift (σLoc α f (j.1 + 1) j.2) (πLoc α f j.1 j.2)
      (πLoc_surjective hα j.1 j.2) (σLoc_f_isUnit α f (j.1 + 1) j.2) h₂
    have hfac : (ModuleCat.ofHom h₁ : N ⟶ AObj α f j.succ) ≫ gS α f j = h := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun n => XMod.ext (funext fun S => ?_)
      exact congrFun (congrArg XMod.val (LinearMap.congr_fun hh₁ n)) S
    change (Abelian.Ext.mk₀ h).comp (hS_exact hα j).extClass (zero_add 1) = 0
    let hc : N ⟶ AObj α f j.succ := ModuleCat.ofHom h₁
    have e1 := Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ hc) (Abelian.Ext.mk₀ (gS α f j))
        (hS_exact hα j).extClass (zero_add 0) (zero_add 1) (show 0 + 0 + 1 = 1 by omega)
    have e2 : (Abelian.Ext.mk₀ (gS α f j)).comp (hS_exact hα j).extClass (zero_add 1) = 0 :=
      ShortComplex.ShortExact.comp_extClass (hS_exact hα j)
    have e3 : (Abelian.Ext.mk₀ hc).comp (Abelian.Ext.mk₀ (gS α f j)) (zero_add 0) = Abelian.Ext.mk₀ h :=
      (Abelian.Ext.mk₀_comp_mk₀ _ _).trans (congrArg Abelian.Ext.mk₀ hfac)
    have e4 := congrArg (fun t => Abelian.Ext.comp t (hS_exact hα j).extClass (zero_add 1)) e3
    have e5 := congrArg (fun t => Abelian.Ext.comp (Abelian.Ext.mk₀ hc) t (zero_add 1)) e2
    exact e4.symm.trans (e1.trans (e5.trans (Abelian.Ext.comp_zero _ _ _ _ _)))
  by_contra hlt
  have hed : e + 1 ≤ d := by omega
  have hchain0 : extChain d (AObj α f) (fun j => (hS_exact hα j).extClass) = 0 :=
    ghost_chain_zero_of_le hed (hNres (AObj α f 0) (hA0_finE hα)) (AObj α f)
      (fun j => (hS_exact hα j).extClass) hkill rfl
  let getStep (j : Fin d) := makeLadderStep hα j.1 j.2 (getLadderState hα j.1 (Nat.le_of_succ_le j.2))
  let K (i : Fin (d + 1)) := (getLadderState hα i.1 (Nat.le_of_lt_succ i.2)).K
  let P (j : Fin d) := (getStep j).P
  let fT (j : Fin d) : K j.succ ⟶ P j := (getStep j).fT
  let gT (j : Fin d) : P j ⟶ K j.castSucc := (getStep j).gT
  have hfgT : ∀ j : Fin d, fT j ≫ gT j = 0 := fun j => (getStep j).hfgT
  have hT : ∀ j : Fin d, (ShortComplex.mk (fT j) (gT j) (hfgT j)).ShortExact := fun j => (getStep j).hT
  let φ (i : Fin (d + 1)) : K i ⟶ AObj α f i := (getLadderState hα i.1 (Nat.le_of_lt_succ i.2)).φ
  let ψ (j : Fin d) : P j ⟶ AObj α f j.succ := (getStep j).ψ
  let z (i : Fin (d + 1)) : K i := (getLadderState hα i.1 (Nat.le_of_lt_succ i.2)).z
  have hladder := extChain_ladder_eq d (AObj α f) (fun j => AObj α f j.succ)
    (fS α f) (gS α f) (fS_comp_gS α f) (hS_exact hα)
    K P fT gT hfgT hT φ ψ (fun j => (getStep j).hcomm1) (fun j => (getStep j).hcomm2)
  rw [hchain0, Abelian.Ext.comp_zero] at hladder
  obtain ⟨m, hm1⟩ : ∃ m, m + 1 = 2 * k - 1 := ⟨2 * k - 2, by omega⟩
  have hm : m + 1 ≤ 2 * k - 1 := le_of_eq hm1
  let jm : Fin d := ⟨m, hm⟩
  obtain ⟨η, hη⟩ := extChain_family_peel d K P (fun j => (getStep j).P_proj) fT gT hfgT hT (AObj α f) φ
    hladder.symm jm (Fin.ext hm1)
  let step := getStep jm
  let ηL : step.P →ₗ[EAlg k] XMod k (LocRing α f (m + 1) hm) (aLoc α f (m + 1) hm) := η.hom
  have hη' : ∀ x, ηL (step.fT.hom x) = step.next.φ.hom x := fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hη) x
  have h1 : wOp α m • ηL step.gMain = xTail (aLoc α f (m + 1) hm) (m + 1) hm :=
    (ηL.map_smul _ _).symm.trans ((congrArg ηL step.hz_eq.symm).trans
      ((hη' step.next.z).trans step.next.hφ_z))
  have h2 : eId k m • ηL step.gMain = ηL step.gMain :=
    (ηL.map_smul _ _).symm.trans (congrArg ηL step.hgMain_e)
  have hev : Even m := ⟨k - 1, by omega⟩
  rw [wOp, if_pos hev] at h1
  rw [eId, if_pos hev] at h2
  exact final_contra hα hm hm1 _ h2 h1

end NonVanishing

end LowerBound

end PartLowerFinal

section FinalProof

open OMA.S_mo_264844 PairDef UpperBound LowerBound

theorem OMA.solution : type_of% @OMA.S_mo_264844.main := by
  refine ⟨3, fun N => ?_⟩
  let k := N + 4
  have hk : 1 ≤ k := by omega
  refine ⟨ℚ, AlgA k, AlgB k, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hasNSimples_algA k, hasNSimples_algB k, derivedEquivalent_algA_algB k,
    k + 3, repDimLE_algB hk, fun e he => ?_⟩
  have hge := repdim_algA_ge hk he
  omega

end FinalProof
