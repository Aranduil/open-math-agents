import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic

/-!
# de Rham-Witt complex vs. de Rham complex of the Witt ring

Source: https://mathoverflow.net/questions/425159

Let `p` be a prime and `CAlg_{F_p}^{reg}` the category of regular Noetherian commutative
`F_p`-algebras. Bhatt, Lurie, and Mathew (*Revisiting the de Rham-Witt complex*, Theorem 10.1.2)
show that if `A` is a `p`-complete commutative algebra object in `D(Fun(CAlg_{F_p}^{reg}, Ab))`
equipped with an isomorphism `u_0 : Ω^*_{(-)} ≅ A ⊗^L F_p` of commutative algebra objects, then
`u_0` lifts uniquely to an isomorphism `RΓ_{crys} ≅ A`. This formalizes whether the `p`-adically
completed de Rham complex `A = Ω̂^*_{W(-)}` of the `p`-typical Witt ring `W(-)` satisfies the
assumptions of Theorem 10.1.2.
-/

namespace OMA.S_mo_425159

open CategoryTheory

/-- The category `CAlg_{F_p}^{reg}` of regular Noetherian commutative `F_p`-algebras. -/
abbrev RegNoethFpAlg (p : ℕ) [Fact p.Prime] : Type 1 :=
  ObjectProperty.FullSubcategory
    (fun R : Under (CommRingCat.of (ZMod p)) =>
      IsNoetherianRing R.right ∧ IsRegularRing R.right)

/-- The abelian functor category `Fun(CAlg_{F_p}^{reg}, Ab)`. -/
abbrev RegAb (p : ℕ) [Fact p.Prime] : Type 1 :=
  RegNoethFpAlg p ⥤ AddCommGrpCat.{0}

/-- Derived `p`-completeness in `D(Fun(CAlg_{F_p}^{reg}, Ab))`: `Hom(Y, X) = 0` whenever
multiplication by `p` on `Y` is an isomorphism. -/
def IsDerivedPComplete (p : ℕ) [Fact p.Prime] [HasDerivedCategory.{1} (RegAb p)]
    (X : DerivedCategory (RegAb p)) : Prop :=
  ∀ Y : DerivedCategory (RegAb p), IsIso (p • 𝟙 Y) → Subsingleton (Y ⟶ X)

/-- The unique `k`-linear exterior derivative `d` on `⋀^*_S Ω^1_{S/k}` defining the algebraic
de Rham complex `Ω^*_{S/k}`. -/
structure DeRhamDiff (k S : Type) [CommRing k] [CommRing S] [Algebra k S] where
  d : ExteriorAlgebra S (KaehlerDifferential k S) →ₗ[k]
    ExteriorAlgebra S (KaehlerDifferential k S)
  map_alg : ∀ s : S,
    d (algebraMap S (ExteriorAlgebra S (KaehlerDifferential k S)) s) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)
  map_D : ∀ s : S,
    d (ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)) = 0
  map_wedge : ∀ (i : ℕ) {x : ExteriorAlgebra S (KaehlerDifferential k S)},
    x ∈ ⋀[S]^i (KaehlerDifferential k S) →
      ∀ y : ExteriorAlgebra S (KaehlerDifferential k S),
        d (x * y) = d x * y + (-1 : ℤ) ^ i • (x * d y)
  deg_succ : ∀ (i : ℕ) {x : ExteriorAlgebra S (KaehlerDifferential k S)},
    x ∈ ⋀[S]^i (KaehlerDifferential k S) →
      d x ∈ ⋀[S]^(i + 1) (KaehlerDifferential k S)
  d_sq : ∀ x : ExteriorAlgebra S (KaehlerDifferential k S), d (d x) = 0

/-- Induced `S`-algebra structure on `⋀^*_{S'} Ω^1_{S'/k}` along `f : S →ₐ[k] S'`. -/
noncomputable abbrev extTargetAlg (k S S' : Type) [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (f : S →ₐ[k] S') :
    Algebra S (ExteriorAlgebra S' (KaehlerDifferential k S')) :=
  RingHom.toAlgebra'
    ((algebraMap S' (ExteriorAlgebra S' (KaehlerDifferential k S'))).comp f.toRingHom)
    (fun s x => Algebra.commutes (f s) x)

/-- Induced `S`-linear map `Ω^1_{S/k} → ⋀^*_{S'} Ω^1_{S'/k}` along `f : S →ₐ[k] S'`. -/
noncomputable def extIotaMap (k S S' : Type) [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (f : S →ₐ[k] S') :
    @LinearMap S S _ _ (RingHom.id S) (KaehlerDifferential k S)
      (ExteriorAlgebra S' (KaehlerDifferential k S')) _ _ _
      (extTargetAlg k S S' f).toModule :=
  let _ : Algebra S S' := f.toRingHom.toAlgebra
  have _ : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let _ : Algebra S (ExteriorAlgebra S' (KaehlerDifferential k S')) := extTargetAlg k S S' f
  { toFun := fun v => ExteriorAlgebra.ι S' (KaehlerDifferential.map k k S S' v)
    map_add' := fun u v =>
      (congrArg (ExteriorAlgebra.ι S') (map_add _ u v)).trans (map_add _ _ _)
    map_smul' := fun s v =>
      have h1 : ExteriorAlgebra.ι S' (KaehlerDifferential.map k k S S' (s • v)) =
          ExteriorAlgebra.ι S' (f s • KaehlerDifferential.map k k S S' v) :=
        congrArg (ExteriorAlgebra.ι S') (LinearMap.map_smul_of_tower _ s v)
      have h2 : ExteriorAlgebra.ι S' (f s • KaehlerDifferential.map k k S S' v) =
          f s • ExteriorAlgebra.ι S' (KaehlerDifferential.map k k S S' v) :=
        (ExteriorAlgebra.ι S').map_smul (f s) _
      have h3 : f s • ExteriorAlgebra.ι S' (KaehlerDifferential.map k k S S' v) =
          algebraMap S' _ (f s) * ExteriorAlgebra.ι S' (KaehlerDifferential.map k k S S' v) :=
        Algebra.smul_def (f s) _
      h1.trans (h2.trans h3) }

/-- Induced ring map `⋀^*_S Ω^1_{S/k} →+* ⋀^*_{S'} Ω^1_{S'/k}` along `f : S →ₐ[k] S'`. -/
noncomputable def extFormsMap (k S S' : Type) [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (f : S →ₐ[k] S') :
    ExteriorAlgebra S (KaehlerDifferential k S) →+*
      ExteriorAlgebra S' (KaehlerDifferential k S') :=
  let _ : Algebra S (ExteriorAlgebra S' (KaehlerDifferential k S')) := extTargetAlg k S S' f
  (ExteriorAlgebra.lift S
    ⟨extIotaMap k S S' f, fun _ => ExteriorAlgebra.ι_sq_zero _⟩).toRingHom

/-- Degreewise functoriality of `Ω^m_{S/k} = ⋀^m_S Ω^1_{S/k}` along `f : S →ₐ[k] S'`. -/
noncomputable def deRhamDegMap (k S S' : Type) [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (f : S →ₐ[k] S') (m : ℕ) :
    ↥(⋀[S]^m (KaehlerDifferential k S)) →+ ↥(⋀[S']^m (KaehlerDifferential k S')) where
  toFun ω :=
    ⟨extFormsMap k S S' f ω.1,
      Submodule.pow_induction_on_left' (LinearMap.range (ExteriorAlgebra.ι S))
        (fun s =>
          let _ : Algebra S (ExteriorAlgebra S' (KaehlerDifferential k S')) :=
            extTargetAlg k S S' f
          have hs : extFormsMap k S S' f (algebraMap S _ s) = algebraMap S' _ (f s) :=
            (ExteriorAlgebra.lift S
              ⟨extIotaMap k S S' f, fun _ => ExteriorAlgebra.ι_sq_zero _⟩).commutes s
          let M' : Submodule S' (ExteriorAlgebra S' (KaehlerDifferential k S')) :=
            LinearMap.range (ExteriorAlgebra.ι S')
          have h1 : algebraMap S' (ExteriorAlgebra S' (KaehlerDifferential k S')) (f s) ∈
              (1 : Submodule S' (ExteriorAlgebra S' (KaehlerDifferential k S'))) :=
            Submodule.mem_one.2 ⟨f s, rfl⟩
          have hmem : algebraMap S' (ExteriorAlgebra S' (KaehlerDifferential k S')) (f s) ∈
              M' ^ 0 := (pow_zero M').symm ▸ h1
          hs.symm ▸ hmem)
        (fun x y _ _ _ hx hy => (map_add (extFormsMap k S S' f) x y).symm ▸ add_mem hx hy)
        (fun a ha i x _ hx =>
          have ha' : extFormsMap k S S' f a ∈ LinearMap.range (ExteriorAlgebra.ι S') :=
            let _ : Algebra S S' := f.toRingHom.toAlgebra
            have _ : IsScalarTower k S S' :=
              IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
            let _ : Algebra S (ExteriorAlgebra S' (KaehlerDifferential k S')) :=
              extTargetAlg k S S' f
            Exists.elim ha fun v hv =>
              ⟨KaehlerDifferential.map k k S S' v,
                hv ▸ (ExteriorAlgebra.lift_ι_apply (R := S) (extIotaMap k S S' f)
                  (fun _ => ExteriorAlgebra.ι_sq_zero _) v).symm⟩
          let M' : Submodule S' (ExteriorAlgebra S' (KaehlerDifferential k S')) :=
            LinearMap.range (ExteriorAlgebra.ι S')
          have hmul : extFormsMap k S S' f a * extFormsMap k S S' f x ∈ M' ^ (i + 1) :=
            (pow_succ' M' i).symm ▸ Submodule.mul_mem_mul ha' hx
          (map_mul (extFormsMap k S S' f) a x).symm ▸ hmul)
        ω.2⟩
  map_zero' := Subtype.ext (map_zero (extFormsMap k S S' f))
  map_add' x y := Subtype.ext (map_add (extFormsMap k S S' f) x.1 y.1)

/-- Canonical `n`-th degree abelian group of the algebraic de Rham complex `Ω^*_{S/k}`. -/
noncomputable def deRhamObj (k S : Type) [CommRing k] [CommRing S] [Algebra k S] :
    ℤ → AddCommGrpCat.{0}
  | Int.ofNat m => AddCommGrpCat.of ↥(⋀[S]^m (KaehlerDifferential k S))
  | Int.negSucc _ => AddCommGrpCat.of PUnit

/-- Canonical unit `1 ∈ Ω^0_{S/k}`. -/
noncomputable def deRhamOne (k S : Type) [CommRing k] [CommRing S] [Algebra k S] :
    deRhamObj k S 0 :=
  let M : Submodule S (ExteriorAlgebra S (KaehlerDifferential k S)) :=
    LinearMap.range (ExteriorAlgebra.ι S)
  have h1 : (1 : ExteriorAlgebra S (KaehlerDifferential k S)) ∈
      (1 : Submodule S (ExteriorAlgebra S (KaehlerDifferential k S))) :=
    Submodule.mem_one.2 ⟨1, map_one _⟩
  ⟨1, show (1 : ExteriorAlgebra S (KaehlerDifferential k S)) ∈ M ^ 0 from
    (pow_zero M).symm ▸ h1⟩

/-- Canonical wedge product `Ω^i_{S/k} →+ Ω^j_{S/k} →+ Ω^{i+j}_{S/k}`. -/
noncomputable def deRhamWedge (k S : Type) [CommRing k] [CommRing S] [Algebra k S] :
    ∀ i j : ℤ, deRhamObj k S i →+ deRhamObj k S j →+ deRhamObj k S (i + j)
  | Int.ofNat _, Int.ofNat _ =>
      AddMonoidHom.mk' (fun ω =>
        AddMonoidHom.mk' (fun η =>
          ⟨ω.1 * η.1, SetLike.GradedMul.mul_mem ω.2 η.2⟩)
          (fun η₁ η₂ => Subtype.ext (mul_add ω.1 η₁.1 η₂.1)))
        (fun ω₁ ω₂ => AddMonoidHom.ext fun η => Subtype.ext (add_mul ω₁.1 ω₂.1 η.1))
  | Int.ofNat _, Int.negSucc _ => 0
  | Int.negSucc _, _ => 0

/-- Natural family of algebraic de Rham differentials over a functor into `k`-algebras. -/
structure NaturalDeRham (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k]
    (obj : RegNoethFpAlg p → Type) [hR : ∀ R, CommRing (obj R)] [hA : ∀ R, Algebra k (obj R)]
    (map : ∀ {R S : RegNoethFpAlg p}, (R ⟶ S) → (obj R →ₐ[k] obj S)) where
  diff : ∀ R : RegNoethFpAlg p, DeRhamDiff k (obj R)
  map_id : ∀ (R : RegNoethFpAlg p)
      (x : ExteriorAlgebra (obj R) (KaehlerDifferential k (obj R))),
    extFormsMap k (obj R) (obj R) (map (𝟙 R)) x = x
  map_comp : ∀ {R S T : RegNoethFpAlg p} (f : R ⟶ S) (g : S ⟶ T)
      (x : ExteriorAlgebra (obj R) (KaehlerDifferential k (obj R))),
    extFormsMap k (obj R) (obj T) (map (f ≫ g)) x =
      extFormsMap k (obj S) (obj T) (map g) (extFormsMap k (obj R) (obj S) (map f) x)
  comm_d : ∀ {R S : RegNoethFpAlg p} (f : R ⟶ S)
      (x : ExteriorAlgebra (obj R) (KaehlerDifferential k (obj R))),
    (diff S).d (extFormsMap k (obj R) (obj S) (map f) x) =
      extFormsMap k (obj R) (obj S) (map f) ((diff R).d x)

/-- The subgroup `p^r M` of an abelian group `M`. -/
def pPowSubgroup (p r : ℕ) (M : Type) [AddCommGroup M] : AddSubgroup M :=
  (nsmulAddMonoidHom (p ^ r) : M →+ M).range

/-- Canonical reduction `M / p^{r+1} M →+ M / p^r M`. -/
def modPPowSucc (p r : ℕ) (M : Type) [AddCommGroup M] :
    (M ⧸ pPowSubgroup p (r + 1) M) →+ (M ⧸ pPowSubgroup p r M) :=
  QuotientAddGroup.lift (pPowSubgroup p (r + 1) M)
    (QuotientAddGroup.mk' (pPowSubgroup p r M))
    (fun _ ⟨m, hm⟩ => (QuotientAddGroup.eq_zero_iff _).2
      ⟨p • m, (mul_nsmul' m (p ^ r) p).symm.trans
        ((congrArg (· • m) (pow_succ p r).symm).trans hm)⟩)

/-- The `p`-adic completion `lim_r (M / p^r M)` of an abelian group `M`. -/
def pAdicComp (p : ℕ) (M : Type) [AddCommGroup M] :
    AddSubgroup (∀ r : ℕ, M ⧸ pPowSubgroup p r M) where
  carrier := {x | ∀ r : ℕ, modPPowSucc p r M (x (r + 1)) = x r}
  zero_mem' r := map_zero (modPPowSucc p r M)
  add_mem' {a b} ha hb r :=
    (map_add (modPPowSucc p r M) (a (r + 1)) (b (r + 1))).trans (congrArg₂ (· + ·) (ha r) (hb r))
  neg_mem' {a} ha r :=
    (map_neg (modPPowSucc p r M) (a (r + 1))).trans (congrArg Neg.neg (ha r))

/-- The canonical map `M →+ lim_r (M / p^r M)` into the `p`-adic completion. -/
def toPAdicComp (p : ℕ) (M : Type) [AddCommGroup M] : M →+ ↥(pAdicComp p M) where
  toFun m := ⟨fun r => QuotientAddGroup.mk' (pPowSubgroup p r M) m, fun _ => rfl⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

/-- Reduction `M / p^r M →+ N / p^r N` induced by `g : M →+ N`. -/
def modPPowMap (p r : ℕ) {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) :
    (M ⧸ pPowSubgroup p r M) →+ (N ⧸ pPowSubgroup p r N) :=
  QuotientAddGroup.lift (pPowSubgroup p r M)
    ((QuotientAddGroup.mk' (pPowSubgroup p r N)).comp g)
    (fun _ ⟨m, hm⟩ => (QuotientAddGroup.eq_zero_iff _).2
      ⟨g m, (map_nsmul g (p ^ r) m).symm.trans (congrArg g hm)⟩)

/-- Functorial action of `g : M →+ N` on `p`-adic completions. -/
def pAdicCompMap (p : ℕ) {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) :
    ↥(pAdicComp p M) →+ ↥(pAdicComp p N) where
  toFun x :=
    ⟨fun r => modPPowMap p r g (x.1 r), fun r =>
      have hcomm : modPPowSucc p r N (modPPowMap p (r + 1) g (x.1 (r + 1))) =
          modPPowMap p r g (modPPowSucc p r M (x.1 (r + 1))) :=
        QuotientAddGroup.induction_on (x.1 (r + 1)) fun _ => rfl
      hcomm.trans (congrArg (modPPowMap p r g) (x.2 r))⟩
  map_zero' := Subtype.ext (funext fun r => map_zero (modPPowMap p r g))
  map_add' x y := Subtype.ext (funext fun r => map_add (modPPowMap p r g) (x.1 r) (y.1 r))

/-- Induced bilinear map on `M / p^r M` from `μ : M →+ N →+ P`. -/
def modPPowMap₂ (p r : ℕ) {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (μ : M →+ N →+ P) :
    (M ⧸ pPowSubgroup p r M) →+ (N ⧸ pPowSubgroup p r N) →+ (P ⧸ pPowSubgroup p r P) :=
  QuotientAddGroup.lift (pPowSubgroup p r M)
    (AddMonoidHom.mk'
      (fun m => modPPowMap p r (μ m))
      (fun m₁ m₂ => AddMonoidHom.ext fun qn =>
        QuotientAddGroup.induction_on qn fun n =>
          (congrArg (QuotientAddGroup.mk' _) (congrArg (· n) (map_add μ m₁ m₂))).trans
            (map_add (QuotientAddGroup.mk' _) (μ m₁ n) (μ m₂ n))))
    (fun _ ⟨m, hm⟩ => AddMonoidHom.ext fun qn =>
      QuotientAddGroup.induction_on qn fun n =>
        (QuotientAddGroup.eq_zero_iff _).2
          ⟨μ m n, (map_nsmul (μ.flip n) (p ^ r) m).symm.trans (congrArg (μ · n) hm)⟩)

/-- Induced bilinear map on `p`-adic completions from `μ : M →+ N →+ P`. -/
def pAdicCompMap₂ (p : ℕ) {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (μ : M →+ N →+ P) :
    ↥(pAdicComp p M) →+ ↥(pAdicComp p N) →+ ↥(pAdicComp p P) :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun y =>
        ⟨fun r => modPPowMap₂ p r μ (x.1 r) (y.1 r), fun r =>
          have hcomm : modPPowSucc p r P (modPPowMap₂ p (r + 1) μ (x.1 (r + 1)) (y.1 (r + 1))) =
              modPPowMap₂ p r μ (modPPowSucc p r M (x.1 (r + 1)))
                (modPPowSucc p r N (y.1 (r + 1))) :=
            QuotientAddGroup.induction_on (x.1 (r + 1)) fun _ =>
              QuotientAddGroup.induction_on (y.1 (r + 1)) fun _ => rfl
          hcomm.trans (congrArg₂ (fun a b => modPPowMap₂ p r μ a b) (x.2 r) (y.2 r))⟩)
      (fun _ _ => Subtype.ext (funext fun r => map_add (modPPowMap₂ p r μ (x.1 r)) _ _)))
    (fun _ _ => AddMonoidHom.ext fun y =>
      Subtype.ext (funext fun r => congrArg (· (y.1 r)) (map_add (modPPowMap₂ p r μ) _ _)))

/-- A cochain complex in `Fun(CAlg_{F_p}^{reg}, Ab)` equipped with functorial unit and graded
multiplication (representing a commutative differential graded algebra functor). -/
structure FunctorCDGA (p : ℕ) [Fact p.Prime] where
  complex : CochainComplex (RegAb p) ℤ
  unit : ∀ R : RegNoethFpAlg p, (complex.X 0).obj R
  unit_cocycle : ∀ R : RegNoethFpAlg p, ((complex.d 0 1).app R) (unit R) = 0
  mul : ∀ (R : RegNoethFpAlg p) (i j : ℤ),
    (complex.X i).obj R →+ (complex.X j).obj R →+ (complex.X (i + j)).obj R

/-- Canonical `F_p`-algebra structure on an object `R` of `CAlg_{F_p}^{reg}`. -/
abbrev regAlgebra {p : ℕ} [Fact p.Prime] (R : RegNoethFpAlg p) : Algebra (ZMod p) R.obj.right :=
  R.obj.hom.hom.toAlgebra

/-- Underlying `F_p`-algebra homomorphism of a morphism in `CAlg_{F_p}^{reg}`. -/
def regAlgHom {p : ℕ} [Fact p.Prime] {R S : RegNoethFpAlg p} (f : R ⟶ S) :
    @AlgHom (ZMod p) R.obj.right S.obj.right _ _ _ (regAlgebra R) (regAlgebra S) :=
  let _ : Algebra (ZMod p) R.obj.right := regAlgebra R
  let _ : Algebra (ZMod p) S.obj.right := regAlgebra S
  { f.hom.right.hom with
    commutes' := fun c => RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Under.w f.hom)) c }

/-- Functorial cochain complex associated to a `NaturalDeRham` family. -/
noncomputable def deRhamComplexOf {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]
    {obj : RegNoethFpAlg p → Type} [∀ R, CommRing (obj R)] [∀ R, Algebra k (obj R)]
    {map : ∀ {R S : RegNoethFpAlg p}, (R ⟶ S) → (obj R →ₐ[k] obj S)}
    (sys : NaturalDeRham p k obj (fun f => map f)) :
    CochainComplex (RegAb p) ℤ :=
  let Xfun : ℤ → RegAb p := fun i =>
    match i with
    | Int.ofNat m =>
        { obj := fun R => AddCommGrpCat.of ↥(⋀[obj R]^m (KaehlerDifferential k (obj R)))
          map := fun {R S} f => AddCommGrpCat.ofHom (deRhamDegMap k (obj R) (obj S) (map f) m)
          map_id := fun R => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ω =>
            Subtype.ext (sys.map_id R ω.1))
          map_comp := fun f g => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ω =>
            Subtype.ext (sys.map_comp f g ω.1)) }
    | Int.negSucc _ =>
        { obj := fun _ => AddCommGrpCat.of PUnit
          map := fun _ => 𝟙 (AddCommGrpCat.of PUnit) }
  let dStep : ∀ m : ℕ, Xfun (Int.ofNat m) ⟶ Xfun (Int.ofNat (m + 1)) := fun m =>
    { app := fun R => AddCommGrpCat.ofHom
        { toFun := fun (ω : ↥(⋀[obj R]^m (KaehlerDifferential k (obj R)))) =>
            ⟨(sys.diff R).d ω.1, (sys.diff R).deg_succ m ω.2⟩
          map_zero' := Subtype.ext (map_zero (sys.diff R).d)
          map_add' := fun x y => Subtype.ext (map_add (sys.diff R).d x.1 y.1) }
      naturality := fun {R _} f =>
        AddCommGrpCat.hom_ext (AddMonoidHom.ext
          fun (ω : ↥(⋀[obj R]^m (KaehlerDifferential k (obj R)))) =>
            Subtype.ext (sys.comm_d f ω.1)) }
  let dfun : ∀ i j : ℤ, Xfun i ⟶ Xfun j := fun i j =>
    match i, j with
    | Int.ofNat m, Int.ofNat n =>
        if h : m + 1 = n then dStep m ≫ eqToHom (congrArg (fun t => Xfun (Int.ofNat t)) h)
        else 0
    | Int.ofNat _, Int.negSucc _ => 0
    | Int.negSucc _, _ => 0
  { X := Xfun
    d := dfun
    shape := fun i j hij =>
      match i, j with
      | Int.ofNat m, Int.ofNat n => dif_neg fun h => hij (congrArg Int.ofNat h)
      | Int.ofNat _, Int.negSucc _ => rfl
      | Int.negSucc _, _ => rfl
    d_comp_d' := fun i j j' hij hjk =>
      match i, j, j' with
      | Int.ofNat m, Int.ofNat n, Int.ofNat l =>
          match n, l, Int.ofNat.inj hij, Int.ofNat.inj hjk with
          | _, _, rfl, rfl =>
              (congrArg₂ (· ≫ ·)
                ((dif_pos rfl).trans (Category.comp_id _))
                ((dif_pos rfl).trans (Category.comp_id _))).trans <|
                (show dStep m ≫ dStep (m + 1) = 0 from
                  NatTrans.ext (funext fun R =>
                    AddCommGrpCat.hom_ext (AddMonoidHom.ext
                      fun (ω : ↥(⋀[obj R]^m (KaehlerDifferential k (obj R)))) =>
                        Subtype.ext ((sys.diff R).d_sq ω.1))))
      | Int.ofNat _, Int.ofNat _, Int.negSucc _ => Limits.comp_zero
      | Int.ofNat _, Int.negSucc _, _ => Limits.zero_comp
      | Int.negSucc _, _, _ => Limits.zero_comp }

/-- The algebraic de Rham complex functor `Ω^*_{(-)} = Ω^*_{(-)/F_p}` on `CAlg_{F_p}^{reg}`. -/
noncomputable def deRhamCDGA (p : ℕ) [Fact p.Prime]
    (sys : @NaturalDeRham p _ (ZMod p) _ (fun R => R.obj.right) _
      (fun R => regAlgebra R) (fun f => regAlgHom f)) :
    FunctorCDGA p :=
  let _ : ∀ R : RegNoethFpAlg p, Algebra (ZMod p) R.obj.right := fun R => regAlgebra R
  { complex := deRhamComplexOf sys
    unit := fun R => deRhamOne (ZMod p) R.obj.right
    unit_cocycle := fun R =>
      Subtype.ext <|
        ((congrArg (sys.diff R).d (map_one (algebraMap R.obj.right _)).symm).trans
          ((sys.diff R).map_alg 1)).trans
          ((congrArg (ExteriorAlgebra.ι R.obj.right)
            (Derivation.map_one_eq_zero (KaehlerDifferential.D (ZMod p) R.obj.right))).trans
            (map_zero (ExteriorAlgebra.ι R.obj.right)))
    mul := fun R i j =>
      match i, j with
      | Int.ofNat m, Int.ofNat n =>
          deRhamWedge (ZMod p) R.obj.right (Int.ofNat m) (Int.ofNat n)
      | Int.ofNat _, Int.negSucc _ => 0
      | Int.negSucc _, _ => 0 }

/-- `Z`-algebra map `W_p(R) →ₐ[Z] W_p(S)` induced by a morphism in `CAlg_{F_p}^{reg}`. -/
noncomputable def wittAlgHom (p : ℕ) [Fact p.Prime] {R S : RegNoethFpAlg p} (f : R ⟶ S) :
    WittVector p R.obj.right →ₐ[ℤ] WittVector p S.obj.right :=
  (WittVector.map f.hom.right.hom).toIntAlgHom

/-- Degreewise `p`-adic completion functor `Ab ⥤ Ab`. -/
def pAdicCompFunctor (p : ℕ) : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj M := AddCommGrpCat.of ↥(pAdicComp p M)
  map f := AddCommGrpCat.ofHom (pAdicCompMap p f.hom)
  map_id M := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (x : ↥(pAdicComp p M)) =>
    Subtype.ext (funext fun r =>
      QuotientAddGroup.induction_on
        (C := fun q => modPPowMap p r (AddMonoidHom.id M) q = q) (x.1 r) fun _ => rfl))
  map_comp {M _ _} f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (x : ↥(pAdicComp p M)) =>
    Subtype.ext (funext fun r =>
      QuotientAddGroup.induction_on
        (C := fun q => modPPowMap p r (g.hom.comp f.hom) q =
          modPPowMap p r g.hom (modPPowMap p r f.hom q)) (x.1 r) fun _ => rfl))

/-- The `p`-adically completed de Rham complex functor `Ω̂^*_{W(-)}` of the `p`-typical Witt ring
`W(-)` on `CAlg_{F_p}^{reg}`. -/
noncomputable def completedWittDeRhamCDGA (p : ℕ) [Fact p.Prime]
    (sys : NaturalDeRham p ℤ (fun R => WittVector p R.obj.right) (fun f => wittAlgHom p f)) :
    FunctorCDGA p :=
  let raw := deRhamComplexOf sys
  let W : RegAb p ⥤ RegAb p :=
    (Functor.whiskeringRight (RegNoethFpAlg p) AddCommGrpCat.{0} AddCommGrpCat.{0}).obj
      (pAdicCompFunctor p)
  have _ : Functor.PreservesZeroMorphisms (pAdicCompFunctor p) :=
    ⟨fun M N => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (x : ↥(pAdicComp p M)) =>
      Subtype.ext (funext fun r =>
        QuotientAddGroup.induction_on
          (C := fun q => modPPowMap p r (0 : M →+ N) q = 0) (x.1 r) fun _ => rfl))⟩
  have _ : Functor.PreservesZeroMorphisms W :=
    ⟨fun _ _ => NatTrans.ext (funext fun _ => (pAdicCompFunctor p).map_zero _ _)⟩
  let cpl : CochainComplex (RegAb p) ℤ := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj raw
  { complex := cpl
    unit := fun R =>
      show ↥(pAdicComp p ↥(⋀[WittVector p R.obj.right]^0
        (KaehlerDifferential ℤ (WittVector p R.obj.right)))) from
        toPAdicComp p _ (deRhamOne ℤ (WittVector p R.obj.right))
    unit_cocycle := fun R =>
      Subtype.ext (funext fun _ =>
        congrArg (QuotientAddGroup.mk' _) <| Subtype.ext <|
          ((congrArg (sys.diff R).d
            (map_one (algebraMap (WittVector p R.obj.right) _)).symm).trans
            ((sys.diff R).map_alg 1)).trans
            ((congrArg (ExteriorAlgebra.ι (WittVector p R.obj.right))
              (Derivation.map_one_eq_zero
                (KaehlerDifferential.D ℤ (WittVector p R.obj.right)))).trans
              (map_zero (ExteriorAlgebra.ι (WittVector p R.obj.right)))))
    mul := fun R i j =>
      let W0 := WittVector p R.obj.right
      let K0 := KaehlerDifferential ℤ W0
      match i, j with
      | Int.ofNat m, Int.ofNat n =>
          pAdicCompMap₂ p (M := ↥(⋀[W0]^m K0)) (N := ↥(⋀[W0]^n K0)) (P := ↥(⋀[W0]^(m + n) K0))
            (deRhamWedge ℤ W0 (Int.ofNat m) (Int.ofNat n))
      | Int.ofNat _, Int.negSucc _ => 0
      | Int.negSucc _, _ => 0 }

/-- Alternating sign `(-1)^n` in `ℤ`. -/
def intSign (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

/-- Underlying pair type `(A^n(R)) × (A^{n+1}(R))` of the Koszul mod-`p` complex. -/
abbrev KoszulPair {p : ℕ} [Fact p.Prime] (A : FunctorCDGA p) (n : ℤ) (R : RegNoethFpAlg p) :
    Type :=
  ↥((A.complex.X n).obj R) × ↥((A.complex.X (n + 1)).obj R)

/-- Derived mod-`p` reduction `A ⊗^L_Z F_p`, represented by the Koszul cdga
`A ⊗_Z [Z·e --(·p)--> Z·1]` (`deg(e) = -1`, `e^2 = 0`, `d(e) = p`). -/
def modPDerivedTensor (p : ℕ) [Fact p.Prime] (A : FunctorCDGA p) : FunctorCDGA p where
  complex :=
    let Xfun : ℤ → RegAb p := fun n =>
      { obj := fun R => AddCommGrpCat.of (KoszulPair A n R)
        map := fun f => AddCommGrpCat.ofHom
          (((A.complex.X n).map f).hom.prodMap ((A.complex.X (n + 1)).map f).hom)
        map_id := fun R => AddCommGrpCat.ext fun (xy : KoszulPair A n R) => Prod.ext
          (ConcreteCategory.congr_hom ((A.complex.X n).map_id R) xy.1)
          (ConcreteCategory.congr_hom ((A.complex.X (n + 1)).map_id R) xy.2)
        map_comp := fun {R _ _} f g => AddCommGrpCat.ext fun (xy : KoszulPair A n R) => Prod.ext
          (ConcreteCategory.congr_hom ((A.complex.X n).map_comp f g) xy.1)
          (ConcreteCategory.congr_hom ((A.complex.X (n + 1)).map_comp f g) xy.2) }
    let dStep : ∀ n : ℤ, Xfun n ⟶ Xfun (n + 1) := fun n =>
      { app := fun R => AddCommGrpCat.ofHom
          { toFun := fun (xy : KoszulPair A n R) =>
              (((A.complex.d n (n + 1)).app R) xy.1 + intSign (n + 1) • (p • xy.2),
               ((A.complex.d (n + 1) (n + 1 + 1)).app R) xy.2)
            map_zero' := Prod.ext
              ((congrArg₂ (· + ·) (map_zero _)
                ((congrArg (intSign (n + 1) • ·) (nsmul_zero p)).trans (zsmul_zero _))).trans
                (add_zero 0))
              (map_zero _)
            map_add' := fun a b => Prod.ext
              ((congrArg₂ (· + ·) (map_add _ a.1 b.1)
                ((congrArg (intSign (n + 1) • ·) (nsmul_add a.2 b.2 p)).trans
                  (zsmul_add _ _ (intSign (n + 1))))).trans
                (add_add_add_comm _ _ _ _))
              (map_add _ a.2 b.2) }
        naturality := fun {R _} f => AddCommGrpCat.hom_ext (AddMonoidHom.ext
          fun (xy : KoszulPair A n R) =>
            let g1 := ((A.complex.X (n + 1)).map f).hom
            Prod.ext
              ((congrArg₂ (· + ·)
                (ConcreteCategory.congr_hom ((A.complex.d n (n + 1)).naturality f) xy.1)
                (((map_zsmul g1 (intSign (n + 1)) (p • xy.2)).trans
                  (congrArg (intSign (n + 1) • ·) (map_nsmul g1 p xy.2))).symm)).trans
                (map_add g1 _ _).symm)
              (ConcreteCategory.congr_hom
                ((A.complex.d (n + 1) (n + 1 + 1)).naturality f) xy.2)) }
    { X := Xfun
      d := fun i j => if h : i + 1 = j then dStep i ≫ eqToHom (congrArg Xfun h) else 0
      shape := fun _ _ hij => dif_neg hij
      d_comp_d' := fun i j k hij hjk =>
        match j, k, hij, hjk with
        | _, _, rfl, rfl =>
            (congrArg₂ (· ≫ ·)
              ((dif_pos rfl).trans (Category.comp_id _))
              ((dif_pos rfl).trans (Category.comp_id _))).trans <|
                NatTrans.ext (funext fun R => AddCommGrpCat.ext fun (xy : KoszulPair A i R) =>
                  have hd1 : ((A.complex.d (i + 1) (i + 1 + 1)).app R)
                      (((A.complex.d i (i + 1)).app R) xy.1) = 0 :=
                    ConcreteCategory.congr_hom
                      (NatTrans.congr_app (A.complex.d_comp_d i (i + 1) (i + 1 + 1)) R) xy.1
                  have hd2 : ((A.complex.d (i + 1 + 1) (i + 1 + 1 + 1)).app R)
                      (((A.complex.d (i + 1) (i + 1 + 1)).app R) xy.2) = 0 :=
                    ConcreteCategory.congr_hom
                      (NatTrans.congr_app
                        (A.complex.d_comp_d (i + 1) (i + 1 + 1) (i + 1 + 1 + 1)) R) xy.2
                  have hsign : intSign (i + 1) + intSign (i + 1 + 1) = 0 :=
                    if hev : (i + 1) % 2 = 0 then
                      have h1 : (i + 1 + 1) % 2 = 1 :=
                        (Int.add_emod (i + 1) 1 2).trans (congrArg (fun t => (t + 1) % 2) hev)
                      have ho : (i + 1 + 1) % 2 ≠ 0 := fun hc => one_ne_zero (h1.symm.trans hc)
                      (congrArg₂ (· + ·) (if_pos hev) (if_neg ho)).trans (add_neg_cancel 1)
                    else
                      have he2 : (i + 1 + 1) % 2 = 0 :=
                        (Int.add_emod (i + 1) 1 2).trans
                          ((congrArg (fun t => (t + 1) % 2)
                            (Int.emod_two_ne_zero.1 hev)).trans Int.emod_self)
                      (congrArg₂ (· + ·) (if_neg hev) (if_pos he2)).trans (neg_add_cancel 1)
                  let f1 := ((A.complex.d (i + 1) (i + 1 + 1)).app R).hom
                  let w := p • f1 xy.2
                  have hfw : f1 (intSign (i + 1) • (p • xy.2)) = intSign (i + 1) • w :=
                    (map_zsmul f1 (intSign (i + 1)) (p • xy.2)).trans
                      (congrArg (intSign (i + 1) • ·) (map_nsmul f1 p xy.2))
                  have hfirst : f1 (((A.complex.d i (i + 1)).app R) xy.1 +
                      intSign (i + 1) • (p • xy.2)) = intSign (i + 1) • w :=
                    (map_add f1 _ _).trans ((congrArg₂ (· + ·) hd1 hfw).trans (zero_add _))
                  Prod.ext
                    ((congrArg (· + intSign (i + 1 + 1) • w) hfirst).trans
                      ((add_zsmul w (intSign (i + 1)) (intSign (i + 1 + 1))).symm.trans
                        ((congrArg (· • w) hsign).trans (zero_zsmul w))))
                    hd2) }
  unit R := (A.unit R, (0 : (A.complex.X ((0 : ℤ) + 1)).obj R))
  unit_cocycle R :=
    let z1 : (A.complex.X ((0 : ℤ) + 1)).obj R := 0
    have hz1 : ((A.complex.d 0 ((0 : ℤ) + 1)).app R) (A.unit R) = z1 := A.unit_cocycle R
    Prod.ext
      ((congrArg₂ (· + ·) hz1
        ((congrArg (intSign ((0 : ℤ) + 1) • ·) (nsmul_zero p)).trans
          (zsmul_zero (α := (A.complex.X ((0 : ℤ) + 1)).obj R) _))).trans (add_zero z1))
      (map_zero ((A.complex.d ((0 : ℤ) + 1) ((0 : ℤ) + 1 + 1)).app R).hom)
  mul R i j :=
    let castL : (A.complex.X (i + (j + 1))).obj R →+ (A.complex.X (i + j + 1)).obj R :=
      ((A.complex.XIsoOfEq (add_assoc i j 1).symm).hom.app R).hom
    let castR : (A.complex.X (i + 1 + j)).obj R →+ (A.complex.X (i + j + 1)).obj R :=
      ((A.complex.XIsoOfEq (add_right_comm i 1 j)).hom.app R).hom
    AddMonoidHom.mk'
      (fun a : KoszulPair A i R => AddMonoidHom.mk'
        (fun b : KoszulPair A j R =>
          (A.mul R i j a.1 b.1,
           castL (A.mul R i (j + 1) a.1 b.2) + intSign j • castR (A.mul R (i + 1) j a.2 b.1)))
        (fun b₁ b₂ => Prod.ext
          (map_add (A.mul R i j a.1) b₁.1 b₂.1)
          ((congrArg₂ (· + ·)
            ((congrArg castL (map_add _ b₁.2 b₂.2)).trans (map_add castL _ _))
            ((congrArg (fun t => intSign j • castR t) (map_add _ b₁.1 b₂.1)).trans
              ((congrArg (intSign j • ·) (map_add castR _ _)).trans
                (zsmul_add _ _ (intSign j))))).trans
            (add_add_add_comm _ _ _ _))))
      (fun a₁ a₂ => AddMonoidHom.ext fun b => Prod.ext
        (congrArg (· b.1) (map_add (A.mul R i j) a₁.1 a₂.1))
        ((congrArg₂ (· + ·)
          ((congrArg castL (congrArg (· b.2) (map_add (A.mul R i (j + 1)) a₁.1 a₂.1))).trans
            (map_add castL _ _))
          ((congrArg (fun t => intSign j • castR t)
            (congrArg (· b.1) (map_add (A.mul R (i + 1) j) a₁.2 a₂.2))).trans
            ((congrArg (intSign j • ·) (map_add castR _ _)).trans
              (zsmul_add _ _ (intSign j))))).trans
          (add_add_add_comm _ _ _ _)))

/-- Evaluation of a cochain complex in `Fun(CAlg_{F_p}^{reg}, Ab)` at `R`. -/
def evalComplex (p : ℕ) [Fact p.Prime] (R : RegNoethFpAlg p) :
    CochainComplex (RegAb p) ℤ ⥤ CochainComplex AddCommGrpCat.{0} ℤ :=
  ((evaluation (RegNoethFpAlg p) AddCommGrpCat.{0}).obj R).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- Cohomology class `[x] ∈ H^i(K(R))` of a degree-`i` cocycle `x`. -/
noncomputable def cohomClass (p : ℕ) [Fact p.Prime] (K : CochainComplex (RegAb p) ℤ)
    (R : RegNoethFpAlg p) (i : ℤ) (x : (K.X i).obj R)
    (hx : ((K.d i (i + 1)).app R) x = 0) :
    (((evalComplex p R).obj K).homology i : AddCommGrpCat.{0}) :=
  let KR := (evalComplex p R).obj K
  let zx : AddCommGrpCat.of ℤ ⟶ KR.X i := AddCommGrpCat.ofHom (zmultiplesHom (KR.X i) x)
  have hzx : zx ≫ KR.d i (i + 1) = 0 :=
    AddCommGrpCat.ext fun n =>
      (map_zsmul ((K.d i (i + 1)).app R).hom n x).trans
        ((congrArg (n • ·) hx).trans (zsmul_zero n))
  (KR.liftCycles zx (i + 1) ((ComplexShape.up ℤ).next_eq' rfl) hzx ≫ KR.homologyπ i) (1 : ℤ)

/-- Pointwise degree-`i` cohomology isomorphism `H^i(K(R)) ≅ H^i(L(R))` induced by an isomorphism
`Q(K) ≅ Q(L)` in `D(Fun(CAlg_{F_p}^{reg}, Ab))`. -/
noncomputable def inducedCohomIso (p : ℕ) [Fact p.Prime] [HasDerivedCategory.{1} (RegAb p)]
    {K L : CochainComplex (RegAb p) ℤ}
    (u : (DerivedCategory.Q (C := RegAb p)).obj K ≅ (DerivedCategory.Q (C := RegAb p)).obj L)
    (R : RegNoethFpAlg p) (i : ℤ) :
    ((evalComplex p R).obj K).homology i ≅ ((evalComplex p R).obj L).homology i :=
  let ev := (evaluation (RegNoethFpAlg p) AddCommGrpCat.{0}).obj R
  let qIso := DerivedCategory.homologyFunctorFactors (RegAb p) i
  (K.sc i).mapHomologyIso ev ≪≫
    ev.mapIso ((qIso.app K).symm ≪≫
      (DerivedCategory.homologyFunctor (RegAb p) i).mapIso u ≪≫
      qIso.app L) ≪≫
    ((L.sc i).mapHomologyIso ev).symm

/-- An isomorphism `u_0 : B_1 ≅ B_2` in `D(Fun(CAlg_{F_p}^{reg}, Ab))` compatible with the
commutative algebra structures (preserving the unit and induced cohomology multiplication). -/
structure DerivedCommAlgIso (p : ℕ) [Fact p.Prime] [HasDerivedCategory.{1} (RegAb p)]
    (B₁ B₂ : FunctorCDGA p) where
  iso : (DerivedCategory.Q (C := RegAb p)).obj B₁.complex ≅
    (DerivedCategory.Q (C := RegAb p)).obj B₂.complex
  map_unit : ∀ R : RegNoethFpAlg p,
    (inducedCohomIso p iso R 0).hom
      (cohomClass p B₁.complex R 0 (B₁.unit R) (B₁.unit_cocycle R)) =
      cohomClass p B₂.complex R 0 (B₂.unit R) (B₂.unit_cocycle R)
  map_mul : ∀ (R : RegNoethFpAlg p) (i j : ℤ)
      (x : (B₁.complex.X i).obj R) (hx : ((B₁.complex.d i (i + 1)).app R) x = 0)
      (y : (B₁.complex.X j).obj R) (hy : ((B₁.complex.d j (j + 1)).app R) y = 0)
      (hxy : ((B₁.complex.d (i + j) (i + j + 1)).app R) (B₁.mul R i j x y) = 0),
    ∃ (x' : (B₂.complex.X i).obj R) (hx' : ((B₂.complex.d i (i + 1)).app R) x' = 0)
      (y' : (B₂.complex.X j).obj R) (hy' : ((B₂.complex.d j (j + 1)).app R) y' = 0)
      (hx'y' : ((B₂.complex.d (i + j) (i + j + 1)).app R) (B₂.mul R i j x' y') = 0),
      (inducedCohomIso p iso R i).hom (cohomClass p B₁.complex R i x hx) =
        cohomClass p B₂.complex R i x' hx' ∧
      (inducedCohomIso p iso R j).hom (cohomClass p B₁.complex R j y hy) =
        cohomClass p B₂.complex R j y' hy' ∧
      (inducedCohomIso p iso R (i + j)).hom
        (cohomClass p B₁.complex R (i + j) (B₁.mul R i j x y) hxy) =
        cohomClass p B₂.complex R (i + j) (B₂.mul R i j x' y') hx'y'

/-- Whether, for every prime `p`, the `p`-adically completed de Rham complex `A = Ω̂^*_{W(-)}` of
the `p`-typical Witt ring `W(-)` satisfies the assumptions of Bhatt-Lurie-Mathew Theorem 10.1.2:
`A` is `p`-complete in `D(Fun(CAlg_{F_p}^{reg}, Ab))` and admits a commutative algebra isomorphism
`u_0 : Ω^*_{(-)} ≅ A ⊗^L F_p`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] [HasDerivedCategory.{1} (RegAb p)]
      (dFp : @NaturalDeRham p _ (ZMod p) _ (fun R => R.obj.right) _
        (fun R => regAlgebra R) (fun f => regAlgHom f))
      (dWitt : NaturalDeRham p ℤ (fun R => WittVector p R.obj.right) (fun f => wittAlgHom p f)),
      IsDerivedPComplete p
        ((DerivedCategory.Q (C := RegAb p)).obj (completedWittDeRhamCDGA p dWitt).complex) ∧
      Nonempty (DerivedCommAlgIso p (deRhamCDGA p dFp)
        (modPDerivedTensor p (completedWittDeRhamCDGA p dWitt))) := by
  sorry

end OMA.S_mo_425159
