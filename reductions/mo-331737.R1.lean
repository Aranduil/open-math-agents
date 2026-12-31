import OMAStatements.S_mo_331737

-- Reduction mo-331737.R1 of Embed FPPF group scheme into smooth one
-- Credit: @MonMothma1ABY

/-!
Over a finitely generated base we start with one finite group morphism.
Adding a homomorphism to a separated smooth target preserves finiteness.
Choose such a product with minimal scheme of coinciding pairs inside G × G
over the base. For a point of this relation, every available detector
must take the same value on the two projections.

The diagonal defines an idempotent endomorphism of the relation. Its
action on finite residue fields and relative tangent vectors suffices
to prove it is the identity, by the cotangent calculation and Nakayama
below. Thus the chosen finite map is a monomorphism, hence a closed
immersion. To pass to arbitrary universes, a countable closure argument preserves
flatness, finite presentation and injectivity of the comparison maps
on tensor squares and cubes. This allows the Hopf laws to descend.
A surjection from a smooth Hopf algebra then extends to the original base.
-/

namespace OMA.R_mo_331737_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MonObj GrpObj

universe u

-- Descend the input and its group law. No ambient group is required here.
def H1 : Prop :=
  ∀ (A : CommRingCat.{0}) [Countable A] (G : CommGrp (Over (Spec A))),
    (IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
      LocallyOfFinitePresentation G.X.hom) →
    ¬ Algebra.FiniteType ℤ A → ¬ Smooth G.X.hom →
    ∃ (B : CommRingCat.{0}) (f : Spec A ⟶ Spec B) (L : CommGrp (Over (Spec B))),
      Algebra.FiniteType ℤ B ∧
      (IsAffineHom L.X.hom ∧ Flat L.X.hom ∧ Surjective L.X.hom ∧
        LocallyOfFinitePresentation L.X.hom) ∧
      Nonempty (G.toGrp ≅ (Over.pullback f).mapGrp.obj L.toGrp)

-- Only finiteness of this map is needed. Its kernel can be nontrivial.
def H2 : Prop :=
  ∀ (A : CommRingCat.{0}) [Algebra.FiniteType ℤ A] (G : CommGrp (Over (Spec A))),
    (IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
      LocallyOfFinitePresentation G.X.hom) →
    ¬ Smooth G.X.hom → ¬ IsFinite G.X.hom →
    ∃ (H : Grp (Over (Spec A))) (i : G.toGrp ⟶ H),
      Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsFinite ((Grp.forget _).map i).left

-- Detect one nonidentity finite-field point. The target may depend on the point.
def H3 : Prop :=
  ∀ (A : CommRingCat.{0}) [Algebra.FiniteType ℤ A] (G : CommGrp (Over (Spec A))),
    (IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
      LocallyOfFinitePresentation G.X.hom) →
    ¬ Smooth G.X.hom →
    ∀ (k : Type) [Field k] [Finite k] (a : Spec (.of k) ⟶ Spec A)
      (z : Over.mk a ⟶ G.X), z ≠ 1 →
      ∃ (K : Grp (Over (Spec A))) (j : G.toGrp ⟶ K), Smooth K.X.hom ∧ IsAffineHom K.X.hom ∧
        z ≫ (show G.X ⟶ K.X from (Grp.forget _).map j) ≠ 1

-- Detect one nonzero relative tangent vector at the identity over a finite field.
def H4 : Prop :=
  ∀ (A : CommRingCat.{0}) [Algebra.FiniteType ℤ A] (G : CommGrp (Over (Spec A))),
    (IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
      LocallyOfFinitePresentation G.X.hom) →
    ¬ Smooth G.X.hom →
    ∀ (k : Type) [Field k] [Finite k] (a : Spec (.of k) ⟶ Spec A)
      (z : Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) ⟶ G.X),
      z ≠ 1 →
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ z.left =
        (1 : Over.mk a ⟶ G.X).left →
      ∃ (K : Grp (Over (Spec A))) (j : G.toGrp ⟶ K), Smooth K.X.hom ∧ IsAffineHom K.X.hom ∧
        z ≫ (show G.X ⟶ K.X from (Grp.forget _).map j) ≠ 1

-- If e is a retraction fixing a closed point, b - e(b) gives a derivation
-- into the cotangent space. Each functional on it gives a dual-number test.
lemma tangentBound {B : Type u} [CommRing B] (e : B →+* B)
    (he : ∀ b, e (e b) = e b) (m : Ideal B) [m.IsMaximal]
    (h0 : ∀ b, Ideal.Quotient.mk m (e b) = Ideal.Quotient.mk m b)
    (h1 : ∀ (q : B →+* DualNumber (B ⧸ m)),
      (∀ b, (q (e b)).snd = 0) → ∀ b, q (e b) = q b) :
    RingHom.ker e ≤ m ^ 2 := by
  let := Ideal.Quotient.field m
  let r := Ideal.Quotient.mk m
  let d : B → m := fun x => ⟨x - e x, Ideal.Quotient.eq_zero_iff_mem.mp
    (by rw [map_sub, h0, sub_self])⟩
  have hd1 : d 1 = 0 := by ext; simp [d]
  have hd0 : d 0 = 0 := by ext; simp [d]
  have hda (x y) : d (x+y) = d x + d y := by
    ext
    simp [d, add_sub_add_comm]
  have hdm (x y) : d (x*y) = x • d y + e y • d x := by
    ext
    simp only [d, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_eq_mul, map_mul]
    ring
  intro x hx
  suffices hdx : m.toCotangent (d x) = 0 by
    have hv := (m.toCotangent_eq_zero (d x)).mp hdx
    simpa only [d, show e x = 0 from hx, sub_zero] using hv
  apply (Module.forall_dual_apply_eq_zero_iff (B ⧸ m) _).mp
  intro l
  have hs (x : B) (z : m.Cotangent) : l (x • z) = r x * l z :=
    l.map_smul (r x) z
  let q : B →+* DualNumber (B ⧸ m) :=
    { toFun := fun b => ⟨r b, l (m.toCotangent (d b))⟩
      map_zero' := TrivSqZeroExt.ext (map_zero r) (by simp only [TrivSqZeroExt.snd_mk,
        hd0, map_zero, TrivSqZeroExt.snd_zero])
      map_one' := TrivSqZeroExt.ext (map_one r) (by simp only [TrivSqZeroExt.snd_mk,
        hd1, map_zero, TrivSqZeroExt.snd_one])
      map_add' := fun a b => TrivSqZeroExt.ext (map_add r a b) (by
        change l (m.toCotangent (d (a + b))) = l (m.toCotangent (d a)) + l (m.toCotangent (d b))
        rw [hda, map_add, map_add])
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul r a b) (by
        change l (m.toCotangent (d (a * b))) =
          r a * l (m.toCotangent (d b)) + l (m.toCotangent (d a)) * r b
        rw [hdm, map_add, map_smul, map_smul, map_add, hs, hs,
          show r (e b) = r b from h0 b, mul_comm (r b)]) }
  have hc (b : B) : (q (e b)).snd = 0 := by
    change l (m.toCotangent (d (e b))) = 0
    rw [show d (e b) = 0 by ext; simp [d, he], map_zero, map_zero]
  have hv := congrArg TrivSqZeroExt.snd (h1 q hc x).symm
  change l (m.toCotangent (d x)) = l (m.toCotangent (d (e x))) at hv
  rw [show d (e x) = 0 by ext; simp [d, he], map_zero, map_zero] at hv
  exact hv

lemma finiteFieldOfFG (K : Type u) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro I hI
    by_cases hz : I = ⊥
    · subst I
      apply eq_bot_iff.mpr
      intro x hx
      apply Ideal.mem_bot.mpr
      rcases Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3) with h | h <;> omega
    · have := hI.isMaximal hz
      exact Ideal.jacobson_eq_self_of_isMaximal
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  have : NeZero p := by
    refine ⟨fun hz => ?_⟩
    subst p
    have := CharP.charP_to_charZero K
    exact Int.not_isField (isField_of_isIntegral_of_isField
      (FaithfulSMul.algebraMap_injective ℤ K) (Field.toIsField K))
  let := ZMod.algebra K p
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
  exact Module.finite_of_finite (ZMod p)

-- With J = ker e, apply the difference operator to products in m squared.
-- The resulting inclusion J ≤ mJ allows Nakayama at a point supporting J.
lemma retractBound {B : Type u} [CommRing B] (e : B →+* B)
    (he : ∀ b, e (e b) = e b) (m : Ideal B) (h : RingHom.ker e ≤ m ^ 2) :
    RingHom.ker e ≤ m * RingHom.ker e := by
  let J := RingHom.ker e
  have hd (x : B) : x - e x ∈ J := by
    change e (x - e x) = 0
    rw [map_sub, he, sub_self]
  have hs : J ≤ m := h.trans (Ideal.pow_le_self (by decide))
  have ht : ∀ z ∈ m * m, z - e z ∈ m * J := by
    intro z hz
    refine Submodule.smul_induction_on (I := m) (N := m) (p := fun z => z - e z ∈ m * J) hz ?_ ?_
    · intro x hx y hy
      have hey : e y ∈ m := by
        simpa only [sub_sub_cancel] using m.sub_mem hy (hs (hd y))
      change x * y - e (x * y) ∈ m * J
      rw [map_mul, show x * y - e x * e y = x * (y - e y) + e y * (x - e x) by ring]
      exact add_mem (Ideal.mul_mem_mul hx (hd y)) (Ideal.mul_mem_mul hey (hd x))
    · intro a b ha hb
      rw [map_add, add_sub_add_comm]
      exact add_mem ha hb
  intro x hx
  have h0 := ht x (by rw [← pow_two]; exact h hx)
  rwa [show e x = 0 from hx, sub_zero] at h0

lemma retractRigid (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B] (e : B →+* B)
    (he : ∀ b, e (e b) = e b)
    (h : ∀ (k : Type u) [Field k] [Finite k] (q : B →+* DualNumber k),
      (∀ b, (q (e b)).snd = 0) → ∀ b, q (e b) = q b) : ∀ b, e b = b := by
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  suffices hker : RingHom.ker e = ⊥ by
    exact fun b => (RingHom.injective_iff_ker_eq_bot e).mpr hker (he b)
  by_contra hn
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal (RingHom.ker e).annihilator
    (fun htop => hn (Submodule.annihilator_eq_top_iff.mp htop))
  have : Finite (B ⧸ m) := by
    let := Ideal.Quotient.field m
    have : Algebra.FiniteType ℤ (B ⧸ m) := Algebra.FiniteType.trans
      (inferInstance : Algebra.FiniteType ℤ B) (inferInstance : Algebra.FiniteType B (B ⧸ m))
    exact @finiteFieldOfFG _ (Ideal.Quotient.field m) this
  let := Ideal.Quotient.field m
  have hle : RingHom.ker e ≤ m ^ 2 := by
    apply tangentBound e he m
    · intro b
      exact congrArg TrivSqZeroExt.fst (h (B ⧸ m)
        ((TrivSqZeroExt.inlHom _ _).comp (Ideal.Quotient.mk m)) (fun _ => rfl) b)
    · exact h (B ⧸ m)
  obtain ⟨z, hz, hkill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m (RingHom.ker e) (IsNoetherian.noetherian _) (retractBound e he m hle)
  have hz' : z ∈ m := hm' (Submodule.mem_annihilator.mpr hkill)
  exact Ideal.one_notMem m (by simpa using m.sub_mem hz' hz)

lemma rigidScheme {D : Scheme.{u}} [IsAffine D] [Algebra.FiniteType ℤ Γ(D, ⊤)]
    (e : D ⟶ D) (he : e ≫ e = e)
    (h : ∀ (k : Type u) [Field k] [Finite k] (d : Spec (.of (DualNumber k)) ⟶ D),
      (∃ a : Spec (.of k) ⟶ D, d ≫ e = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) →
      d ≫ e = d) : e = 𝟙 D := by
  have he' : ∀ b, e.appTop.hom (e.appTop.hom b) = e.appTop.hom b := by
    have hh := congrArg Scheme.Hom.appTop he
    rw [Scheme.Hom.comp_appTop] at hh
    exact fun b => ConcreteCategory.congr_hom hh b
  have eq : e.appTop = (𝟙 D : D ⟶ D).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext (retractRigid _ e.appTop.hom he' ?_))
    intro k _ _ q hc b
    let r : Γ(D, ⊤) ⟶ CommRingCat.of (DualNumber k) := CommRingCat.ofHom q
    let t : Γ(D, ⊤) ⟶ CommRingCat.of k :=
      CommRingCat.ofHom (((TrivSqZeroExt.fstHom k k k).toRingHom.comp q).comp e.appTop.hom)
    have hfac : e.appTop ≫ r = t ≫ CommRingCat.ofHom (TrivSqZeroExt.inlHom k k) := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun x => TrivSqZeroExt.ext rfl (hc x)
    have hh := h k (Spec.map r ≫ D.isoSpec.inv)
      ⟨Spec.map t ≫ D.isoSpec.inv, by
        rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
          ← Spec.map_comp, hfac, Spec.map_comp, Category.assoc]⟩
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
      ← Spec.map_comp, cancel_mono] at hh
    exact ConcreteCategory.congr_hom (Spec.map_injective hh) b
  apply (cancel_epi D.isoSpec.inv).mp
  rw [← Scheme.isoSpec_inv_naturality, ← Scheme.isoSpec_inv_naturality, eq]

-- Retract the relation onto its diagonal by repeating its first projection.
-- Constancy after retraction ensures the base point stays fixed.
lemma diagTest {X Y S D : Scheme.{u}} [IsAffine D] [Algebra.FiniteType ℤ Γ(D, ⊤)]
    (s : X ⟶ S) (p : X ⟶ Y) (r : D ⟶ pullback s s) [Mono r]
    (hl : ∀ {Z : Scheme.{u}} (d : Z ⟶ pullback s s),
        d ≫ pullback.fst s s ≫ p = d ≫ pullback.snd s s ≫ p →
        ∃ u, u ≫ r = d)
    (h : ∀ (k : Type u) [Field k] [Finite k] (d : Spec (.of (DualNumber k)) ⟶ D),
      (∃ a : Spec (.of k) ⟶ S, (d ≫ r ≫ pullback.fst s s) ≫ s =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) →
      d ≫ r ≫ pullback.fst s s = d ≫ r ≫ pullback.snd s s) :
    r ≫ pullback.fst s s = r ≫ pullback.snd s s := by
  let z := pullback.lift (𝟙 X) (𝟙 X) (show 𝟙 X ≫ s = 𝟙 X ≫ s from rfl)
  have ha : z ≫ pullback.fst s s = 𝟙 X := pullback.lift_fst _ _ _
  have hb : z ≫ pullback.snd s s = 𝟙 X := pullback.lift_snd _ _ _
  obtain ⟨a, hza⟩ := hl z (by rw [← Category.assoc, ← Category.assoc, ha, hb])
  let e := r ≫ pullback.fst s s ≫ a
  have he : e ≫ e = e := by
    simp only [e, Category.assoc, show a ≫ r ≫ pullback.fst s s ≫ a = a by
      rw [← Category.assoc, hza, ← Category.assoc, ha, Category.id_comp]]
  have he1 : e ≫ r ≫ pullback.fst s s = r ≫ pullback.fst s s := by
    simp only [e, Category.assoc, show a ≫ r ≫ pullback.fst s s = 𝟙 X by
      rw [← Category.assoc, hza, ha], Category.comp_id]
  have he2 : e ≫ r ≫ pullback.snd s s = r ≫ pullback.fst s s := by
    simp only [e, Category.assoc, show a ≫ r ≫ pullback.snd s s = 𝟙 X by
      rw [← Category.assoc, hza, hb], Category.comp_id]
  have hfix : e = 𝟙 D := by
    apply rigidScheme e he
    rintro k _ _ d ⟨b, hb'⟩
    have hc : (d ≫ r ≫ pullback.fst s s) ≫ s =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ b ≫ r ≫ pullback.fst s s ≫ s := by
      rw [← Category.assoc _ b, ← hb', ← Category.assoc r (pullback.fst s s) s,
        ← Category.assoc (d ≫ e), Category.assoc d e, he1]
    apply (cancel_mono r).mp
    apply pullback.hom_ext
    · simp only [Category.assoc, he1]
    · simp only [Category.assoc, he2, h k d ⟨_, hc⟩]
  rw [hfix, Category.id_comp] at he2
  exact he2.symm
lemma fgTop {A : CommRingCat.{u}} [Algebra.FiniteType ℤ A]
    {X : Scheme.{u}} (f : X ⟶ Spec A) [LocallyOfFiniteType f] [IsAffine X] :
    Algebra.FiniteType ℤ Γ(X, ⊤) := by
  let e := (Scheme.ΓSpecIso A).symm
  have he : e.hom.hom.FiniteType := RingHom.FiniteType.of_surjective _
    e.commRingCatIsoToRingEquiv.surjective
  have hf := f.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  have hg := hf.comp (he.comp (RingHom.finiteType_algebraMap.mpr
    (inferInstance : Algebra.FiniteType ℤ A)))
  apply RingHom.finiteType_algebraMap.mp
  exact (show ∀ v : ℤ →+* Γ(X, ⊤), v.FiniteType → (algebraMap ℤ Γ(X, ⊤)).FiniteType from
    fun v hv => Subsingleton.elim v (algebraMap ℤ Γ(X, ⊤)) ▸ hv) _ hg

lemma closed_of_finite_mono {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Mono f] : IsClosedImmersion f := by
  refine isClosedImmersion_iff_isAffineHom.mpr ⟨inferInstance, fun U hU => ?_⟩
  have hm : Mono (Spec.map (f.app U) ≫ hU.fromSpec) := by
    rw [Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec f hU (hU.preimage f)]
    infer_instance
  have : Mono (Spec.map (f.app U)) := mono_of_mono (Spec.map (f.app U)) hU.fromSpec
  have : Epi (f.app U) := by
    constructor
    intro Z a b hab
    apply Spec.map_injective
    rw [← cancel_mono (Spec.map (f.app U)), ← Spec.map_comp, ← Spec.map_comp, hab]
  exact RingHom.surjective_of_epi_of_finite (f.app U) (IsFinite.finite_app f U hU)

-- The kernel pair maps finitely and monomorphically to the relative square.
-- In particular there is no separatedness assumption on Y here.
lemma closedRel {X Y S : Scheme.{u}} (s : X ⟶ S) [IsSeparated s]
    (p : X ⟶ Y) (t : Y ⟶ S) (w : p ≫ t = s) (hp : IsFinite p) :
    ∃ (D : Scheme.{u}) (r : D ⟶ pullback s s), IsClosedImmersion r ∧
      r ≫ pullback.fst s s ≫ p = r ≫ pullback.snd s s ≫ p ∧
      ∀ {Z : Scheme.{u}} (d : Z ⟶ pullback s s),
        d ≫ pullback.fst s s ≫ p = d ≫ pullback.snd s s ≫ p →
        ∃ u, u ≫ r = d := by
  have e : pullback.fst p p ≫ s = pullback.snd p p ≫ s := by
    rw [← w, ← Category.assoc, pullback.condition, Category.assoc]
  let r := pullback.lift (pullback.fst p p) (pullback.snd p p) e
  have ha : r ≫ pullback.fst s s = pullback.fst p p := pullback.lift_fst _ _ _
  have hb : r ≫ pullback.snd s s = pullback.snd p p := pullback.lift_snd _ _ _
  have : IsFinite (r ≫ pullback.fst s s) := by rw [ha]; infer_instance
  have : IsFinite r := IsFinite.of_comp r (pullback.fst s s)
  have : Mono r := by
    constructor
    intro Z a b h
    apply pullback.hom_ext
    · rw [← ha, ← Category.assoc, h, Category.assoc]
    · rw [← hb, ← Category.assoc, h, Category.assoc]
  refine ⟨_, r, closed_of_finite_mono r, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc, ha, hb, pullback.condition]
  · intro Z d hd
    let u := pullback.lift (d ≫ pullback.fst s s) (d ≫ pullback.snd s s)
      (show (d ≫ pullback.fst s s) ≫ p = (d ≫ pullback.snd s s) ≫ p by
        rw [Category.assoc, Category.assoc, hd])
    refine ⟨u, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, ha]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, hb]
      exact pullback.lift_snd _ _ _

lemma ofRel {X Y S D : Scheme.{u}} (s : X ⟶ S)
    (p : X ⟶ Y) (t : Y ⟶ S) (w : p ≫ t = s)
    (r : D ⟶ pullback s s) (he : r ≫ pullback.fst s s = r ≫ pullback.snd s s)
    (hl : ∀ {Z : Scheme.{u}} (d : Z ⟶ pullback s s),
        d ≫ pullback.fst s s ≫ p = d ≫ pullback.snd s s ≫ p →
        ∃ u, u ≫ r = d) : Mono p := by
  constructor
  intro Z a b h
  have hw : a ≫ s = b ≫ s := by rw [← w, ← Category.assoc, h, Category.assoc]
  let d := pullback.lift a b hw
  have h1 : d ≫ pullback.fst s s = a := pullback.lift_fst _ _ _
  have h2 : d ≫ pullback.snd s s = b := pullback.lift_snd _ _ _
  obtain ⟨u, hu⟩ := hl d (by rw [← Category.assoc, ← Category.assoc, h1, h2, h])
  rw [← h1, ← h2, ← hu, Category.assoc, Category.assoc, he]

-- In an affine noetherian scheme choose a minimal member of any nonempty
-- family of closed subschemes by maximizing its ideal of global sections.
lemma maxKer {X : Scheme.{u}} [IsAffine X] [IsNoetherianRing Γ(X, ⊤)]
    (P : ∀ {D : Scheme.{u}}, (D ⟶ X) → Prop) (hP : ∃ (D : Scheme.{u}) (r : D ⟶ X), P r) :
    ∃ (D : Scheme.{u}) (r : D ⟶ X), P r ∧
      ∀ {E : Scheme.{u}} (e : E ⟶ X), P e → IsClosedImmersion e →
        (∃ a, a ≫ r = e) → ∃ b, b ≫ e = r := by
  let K : ∀ {D : Scheme.{u}}, (D ⟶ X) → Ideal Γ(X, ⊤) :=
    fun {_} r => r.ker.ideal ⟨⊤, isAffineOpen_top X⟩
  let M : Set (Ideal Γ(X, ⊤)) := {I | ∃ (D : Scheme.{u}) (r : D ⟶ X), P r ∧ K r = I}
  have hM : M.Nonempty := by
    obtain ⟨D, r, h⟩ := hP
    exact ⟨K r, D, r, h, rfl⟩
  have wf : WellFounded ((· > ·) : Ideal Γ(X, ⊤) → Ideal Γ(X, ⊤) → Prop) :=
    IsNoetherian.wf inferInstance
  obtain ⟨I, ⟨D, r, hr, rfl⟩, hmax⟩ := wf.has_min M hM
  refine ⟨D, r, hr, ?_⟩
  rintro E e he hec ⟨a, ha⟩
  have hle : r.ker ≤ e.ker := by
    rw [← ha]
    exact Scheme.Hom.le_ker_comp a r
  have hk : K r ≤ K e := Scheme.IdealSheafData.le_def.mp hle _
  have hkeq : K r = K e := hk.eq_of_not_lt (hmax (K e) ⟨E, e, he, rfl⟩)
  have hh : r.ker = e.ker := Scheme.IdealSheafData.ext_of_isAffine hkeq
  exact ⟨_, IsClosedImmersion.lift_fac e r hh.ge⟩

-- A strict refinement of this relation would contradict maximality.
lemma jointDetection {A : CommRingCat.{u}} [Algebra.FiniteType ℤ A]
    {X : Scheme.{u}} (s : X ⟶ Spec A) [IsAffineHom s] [LocallyOfFiniteType s]
    (F : ∀ {Y : Scheme.{u}}, (X ⟶ Y) → Prop)
    (hF : ∀ {Y : Scheme.{u}} (p : X ⟶ Y), F p → IsFinite p ∧ ∃ t, p ≫ t = s)
    (h0 : ∃ (Y : Scheme.{u}) (p : X ⟶ Y), F p)
    (hstep : ∀ {Y : Scheme.{u}} (p : X ⟶ Y), F p →
      ∀ (k : Type u) [Field k] [Finite k] (x y : Spec (.of (DualNumber k)) ⟶ X), x ≫ s = y ≫ s →
        (∃ a : Spec (.of k) ⟶ Spec A,
          x ≫ s = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) →
        x ≠ y →
        ∃ (Y' : Scheme.{u}) (p' : X ⟶ Y'), F p' ∧ (∃ a, p' ≫ a = p) ∧ x ≫ p' ≠ y ≫ p') :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y), F p ∧ IsClosedImmersion p := by
  have := isAffine_of_isAffineHom s
  have := isAffine_of_isAffineHom (pullback.fst s s)
  have := fgTop (pullback.fst s s ≫ s)
  have := Algebra.FiniteType.isNoetherianRing ℤ Γ(pullback s s, ⊤)
  let C : ∀ {D : Scheme.{u}}, (D ⟶ pullback s s) → Prop := fun {_} r =>
    IsClosedImmersion r ∧ ∃ (Y : Scheme.{u}) (p : X ⟶ Y), F p ∧
      r ≫ pullback.fst s s ≫ p = r ≫ pullback.snd s s ≫ p ∧
      ∀ {Z : Scheme.{u}} (d : Z ⟶ pullback s s),
        d ≫ pullback.fst s s ≫ p = d ≫ pullback.snd s s ≫ p → ∃ u, u ≫ r = d
  have hC : ∃ (D : Scheme.{u}) (r : D ⟶ pullback s s), C r := by
    obtain ⟨Y, p, hp⟩ := h0
    obtain ⟨hf, t, hw⟩ := hF p hp
    obtain ⟨D, r, hc, he, hl⟩ := closedRel s p t hw hf
    exact ⟨D, r, hc, Y, p, hp, he, hl⟩
  obtain ⟨D, r, ⟨hc, Y, p, hp, he, hl⟩, hmax⟩ := maxKer C hC
  obtain ⟨hf, t, hw⟩ := hF p hp
  have := isAffine_of_isAffineHom r
  have := fgTop (r ≫ pullback.fst s s ≫ s)
  suffices heq : r ≫ pullback.fst s s = r ≫ pullback.snd s s by
    have := ofRel s p t hw r heq hl
    exact ⟨Y, p, hp, closed_of_finite_mono p⟩
  apply diagTest s p r hl
  intro k _ _ d hbase
  by_contra hne
  obtain ⟨Y', p', hp', ⟨a, ha⟩, hsep⟩ :=
    hstep p hp k _ _ (by simp only [Category.assoc, pullback.condition]) hbase hne
  obtain ⟨hf', t', hw'⟩ := hF p' hp'
  obtain ⟨E, e, hc', he', hl'⟩ := closedRel s p' t' hw' hf'
  obtain ⟨b, hb⟩ := hmax e ⟨hc', Y', p', hp', he', hl'⟩ hc' (hl e (by
    rw [← ha, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    simpa only [Category.assoc] using congrArg (fun z => z ≫ a) he'))
  apply hsep
  simp only [← hb, Category.assoc, he']

-- The first projection is separated, so the paired morphism is still finite.

lemma combine {S : Scheme.{u}} {G H K : Grp (Over S)} (p : G ⟶ H) (q : G ⟶ K)
    (hs : Smooth H.X.hom) (haff : IsAffineHom H.X.hom) (ks : Smooth K.X.hom) (ksep : IsAffineHom K.X.hom)
    (hp : IsFinite ((Grp.forget _).map p).left) :
    ∃ (L : Grp (Over S)) (r : G ⟶ L) (a : L.X.left ⟶ H.X.left) (b : L.X.left ⟶ K.X.left),
      Smooth L.X.hom ∧ IsAffineHom L.X.hom ∧ IsFinite ((Grp.forget _).map r).left ∧
      ((Grp.forget _).map r).left ≫ a = ((Grp.forget _).map p).left ∧
      ((Grp.forget _).map r).left ≫ b = ((Grp.forget _).map q).left := by
  let i : G.X ⟶ H.X := (Grp.forget _).map p
  let j : G.X ⟶ K.X := (Grp.forget _).map q
  let L : Grp (Over S) := Grp.mk (H.X ⊗ K.X)
  have : IsMonHom i := by change IsMonHom p.hom.hom; infer_instance
  have : IsMonHom j := by change IsMonHom q.hom.hom; infer_instance
  let r : G ⟶ L := Grp.homMk (lift i j)
  let a := pullback.fst H.X.hom K.X.hom
  let b := pullback.snd H.X.hom K.X.hom
  have ha : (lift i j).left ≫ a = i.left := by
    rw [Over.lift_left]
    exact pullback.lift_fst _ _ _
  have hb : (lift i j).left ≫ b = j.left := by
    rw [Over.lift_left]
    exact pullback.lift_snd _ _ _
  refine ⟨L, r, a, b, ?_, ?_, ?_, ha, hb⟩
  · change Smooth (pullback.fst H.X.hom K.X.hom ≫ H.X.hom)
    infer_instance
  · have : IsAffineHom (pullback.fst H.X.hom K.X.hom) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback H.X.hom K.X.hom).flip ksep
    exact (inferInstanceAs (IsAffineHom (pullback.fst H.X.hom K.X.hom ≫ H.X.hom)))
  · have : IsFinite ((lift i j).left ≫ a) := ha.symm ▸ (show IsFinite i.left from hp)
    exact IsFinite.of_comp (lift i j).left a

lemma groupDetection {A : CommRingCat.{u}} [Algebra.FiniteType ℤ A]
    (G : Grp (Over (Spec A))) (ga : IsAffineHom G.X.hom) (gt : LocallyOfFiniteType G.X.hom)
    (h0 : ∃ (H : Grp (Over (Spec A))) (i : G ⟶ H),
      Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsFinite ((Grp.forget _).map i).left)
    (hdet : ∀ (k : Type u) [Field k] [Finite k] (x y : Spec (.of (DualNumber k)) ⟶ G.X.left),
      x ≫ G.X.hom = y ≫ G.X.hom →
        (∃ a : Spec (.of k) ⟶ Spec A,
          x ≫ G.X.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) →
        x ≠ y →
      ∃ (K : Grp (Over (Spec A))) (j : G ⟶ K), Smooth K.X.hom ∧ IsAffineHom K.X.hom ∧
        x ≫ ((Grp.forget _).map j).left ≠ y ≫ ((Grp.forget _).map j).left) :
    ∃ (H : Grp (Over (Spec A))) (i : G ⟶ H), Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧
      IsClosedImmersion ((Grp.forget _).map i).left := by
  let F : ∀ {Y : Scheme.{u}}, (G.X.left ⟶ Y) → Prop := fun {Y} p =>
    ∃ (H : Grp (Over (Spec A))) (i : G ⟶ H) (e : Y ≅ H.X.left),
      Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsFinite ((Grp.forget _).map i).left ∧
        p ≫ e.hom = ((Grp.forget _).map i).left
  have hF : ∀ {Y : Scheme.{u}} (p : G.X.left ⟶ Y), F p →
      IsFinite p ∧ ∃ t, p ≫ t = G.X.hom := by
    rintro Y p ⟨H, i, e, hs, haf, hi, he⟩
    have : IsFinite (p ≫ e.hom) := by rw [he]; exact hi
    refine ⟨IsFinite.of_comp p e.hom, e.hom ≫ H.X.hom, ?_⟩
    rw [← Category.assoc, he]
    exact Over.w ((Grp.forget _).map i)
  have h1 : ∃ (Y : Scheme.{u}) (p : G.X.left ⟶ Y), F p := by
    obtain ⟨H, i, hs, haf, hi⟩ := h0
    exact ⟨H.X.left, ((Grp.forget _).map i).left, H, i, Iso.refl _, hs, haf, hi, Category.comp_id _⟩
  have h2 : ∀ {Y : Scheme.{u}} (p : G.X.left ⟶ Y), F p →
      ∀ (k : Type u) [Field k] [Finite k] (x y : Spec (.of (DualNumber k)) ⟶ G.X.left),
        x ≫ G.X.hom = y ≫ G.X.hom →
        (∃ a : Spec (.of k) ⟶ Spec A,
          x ≫ G.X.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) →
        x ≠ y →
        ∃ (Y' : Scheme.{u}) (p' : G.X.left ⟶ Y'),
          F p' ∧ (∃ a, p' ≫ a = p) ∧ x ≫ p' ≠ y ≫ p' := by
    rintro Y p ⟨H, i, e, hs, haf, hi, he⟩ k _ _ x y hw hbase hne
    obtain ⟨K, j, ks, ksep, hxy⟩ := hdet k x y hw hbase hne
    obtain ⟨L, r, a, b, ls, laf, lr, ha, hb⟩ := combine i j hs haf ks ksep hi
    refine ⟨L.X.left, ((Grp.forget _).map r).left,
      ⟨L, r, Iso.refl _, ls, laf, lr, Category.comp_id _⟩, ⟨a ≫ e.inv, ?_⟩, ?_⟩
    · erw [← Category.assoc, ha, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · intro hh
      apply hxy
      erw [← hb, ← Category.assoc, hh, Category.assoc]
  obtain ⟨Y, p, ⟨H, i, e, hs, haf, hi, he⟩, hc⟩ := jointDetection G.X.hom F hF h1 h2
  refine ⟨H, i, hs, haf, ?_⟩
  have hcomp : IsClosedImmersion (p ≫ e.hom) := by infer_instance
  rw [he] at hcomp
  exact hcomp

lemma finiteZero {S : Scheme.{u}} (G : Grp (Over S)) (hf : IsFinite G.X.hom) :
    ∃ (H : Grp (Over S)) (i : G ⟶ H),
      Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsFinite ((Grp.forget _).map i).left := by
  let H := Grp.mk (𝟙_ (Over S))
  let i : G ⟶ H := 0
  have e : ((Grp.forget _).map i).left = G.X.hom := by
    have w := Over.w ((Grp.forget _).map i)
    change ((Grp.forget _).map i).left ≫ 𝟙 S = G.X.hom at w
    erw [Category.comp_id] at w
    exact w
  refine ⟨H, i, ?_, ?_, ?_⟩
  · change Smooth (𝟙 S)
    infer_instance
  · change IsAffineHom (𝟙 S)
    infer_instance
  · rw [e]
    exact hf

-- Divide two points over the dual numbers. Either the quotient already
-- differs from the unit over the field, or it is a nonzero tangent vector.
lemma detectDual {A : CommRingCat.{u}} (G : Grp (Over (Spec A)))
    (hp : ∀ (k : Type u) [Field k] [Finite k] (a : Spec (.of k) ⟶ Spec A)
      (z : Over.mk a ⟶ G.X), z ≠ 1 →
      ∃ (K : Grp (Over (Spec A))) (j : G ⟶ K), Smooth K.X.hom ∧ IsAffineHom K.X.hom ∧
        z ≫ (show G.X ⟶ K.X from (Grp.forget _).map j) ≠ 1)
    (ht : ∀ (k : Type u) [Field k] [Finite k] (a : Spec (.of k) ⟶ Spec A)
      (z : Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) ⟶ G.X),
      z ≠ 1 →
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ z.left =
        (1 : Over.mk a ⟶ G.X).left →
      ∃ (K : Grp (Over (Spec A))) (j : G ⟶ K), Smooth K.X.hom ∧ IsAffineHom K.X.hom ∧
        z ≫ (show G.X ⟶ K.X from (Grp.forget _).map j) ≠ 1) :
    ∀ (k : Type u) [Field k] [Finite k] (x y : Spec (.of (DualNumber k)) ⟶ G.X.left),
      x ≫ G.X.hom = y ≫ G.X.hom →
      (∃ a : Spec (.of k) ⟶ Spec A,
        x ≫ G.X.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a) →
      x ≠ y →
      ∃ (K : Grp (Over (Spec A))) (j : G ⟶ K), Smooth K.X.hom ∧ IsAffineHom K.X.hom ∧
        x ≫ ((Grp.forget _).map j).left ≠ y ≫ ((Grp.forget _).map j).left := by
  rintro k _ _ x y hw ⟨a, ha⟩ hne
  let b : Spec (.of (DualNumber k)) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) ≫ a
  let u : Over.mk b ⟶ G.X := Over.homMk x ha
  let v : Over.mk b ⟶ G.X := Over.homMk y (hw.symm.trans ha)
  let z := u / v
  have hz : z ≠ 1 := div_ne_one.mpr (fun h => hne (congrArg Over.Hom.left h))
  let i : Over.mk a ⟶ Over.mk b := Over.homMk
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) (by
      dsimp only [Over.mk_hom, b]
      rw [← Category.assoc, ← Spec.map_comp, show
        CommRingCat.ofHom (TrivSqZeroExt.inlHom k k) ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = 𝟙 (CommRingCat.of k) by
            ext c; rfl, Spec.map_id]
      exact Category.id_comp a)
  have hdet : ∃ (K : Grp (Over (Spec A))) (j : G ⟶ K),
      Smooth K.X.hom ∧ IsAffineHom K.X.hom ∧ z ≫ (show G.X ⟶ K.X from (Grp.forget _).map j) ≠ 1 := by
    by_cases h : i ≫ z = 1
    · exact ht k a z hz (congrArg Over.Hom.left h)
    · obtain ⟨K, j, hs, hk, hj⟩ := hp k a (i ≫ z) h
      refine ⟨K, j, hs, hk, fun hc => hj ?_⟩
      rw [Category.assoc, hc, MonObj.comp_one]
  obtain ⟨K, j, hs, hk, hj⟩ := hdet
  refine ⟨K, j, hs, hk, fun he => hj ?_⟩
  let f : G.X ⟶ K.X := (Grp.forget _).map j
  have : IsMonHom f := by change IsMonHom j.hom.hom; infer_instance
  change (u / v) ≫ f = 1
  rw [GrpObj.div_comp, div_eq_one]
  exact Over.OverMorphism.ext he

lemma pullSmooth {S T : Scheme.{u}} (f : T ⟶ S)
    (H : Grp (Over S)) (hs : Smooth H.X.hom) :
    Smooth ((Over.pullback f).mapGrp.obj H).X.hom := by
  change Smooth (pullback.snd H.X.hom f)
  infer_instance

lemma pullClosed {S T : Scheme.{u}} (f : T ⟶ S)
    (G H : Grp (Over S)) (i : G ⟶ H)
    (hi : IsClosedImmersion ((Grp.forget _).map i).left) :
    IsClosedImmersion ((Grp.forget _).map ((Over.pullback f).mapGrp.map i)).left := by
  let j : G.X ⟶ H.X := (Grp.forget _).map i
  change IsClosedImmersion ((Over.pullback f).map j).left
  let k := pullback.lift (pullback.fst G.X.hom f ≫ j.left) (pullback.snd G.X.hom f)
    (show (pullback.fst G.X.hom f ≫ j.left) ≫ H.X.hom = pullback.snd G.X.hom f ≫ f by
      rw [Category.assoc, show j.left ≫ H.X.hom = G.X.hom from Over.w j, pullback.condition])
  have sq : IsPullback k (pullback.fst G.X.hom f) (pullback.fst H.X.hom f) j.left := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback H.X.hom f).flip
    rw [show k ≫ pullback.snd H.X.hom f = pullback.snd G.X.hom f from pullback.lift_snd _ _ _,
        show j.left ≫ H.X.hom = G.X.hom from Over.w j]
    exact (IsPullback.of_hasPullback G.X.hom f).flip
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip hi

lemma transportClosed {S : Scheme.{u}} {G G' H : Grp (Over S)} (e : G ≅ G') (i : G' ⟶ H)
    (hi : IsClosedImmersion ((Grp.forget _).map i).left) :
    IsClosedImmersion ((Grp.forget _).map (e.hom ≫ i)).left := by
  let F := Grp.forget (Over S) ⋙ Over.forget S
  change IsClosedImmersion (F.map (e.hom ≫ i))
  rw [Functor.map_comp]
  change IsClosedImmersion (F.map i) at hi
  infer_instance

lemma pullEmbed {S T : Scheme.{u}} (f : T ⟶ S)
    (G : Grp (Over S)) (G' : Grp (Over T))
    (e : G' ≅ (Over.pullback f).mapGrp.obj G)
    (h : ∃ (H : Grp (Over S)) (i : G ⟶ H),
          Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsClosedImmersion ((Grp.forget _).map i).left) :
    ∃ (H : Grp (Over T)) (i : G' ⟶ H),
          Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsClosedImmersion ((Grp.forget _).map i).left := by
  obtain ⟨H, i, hs, haf, hi⟩ := h
  exact ⟨_, e.hom ≫ (Over.pullback f).mapGrp.map i, pullSmooth f H hs,
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback H.X.hom f) haf,
    transportClosed e _ (pullClosed f G H i hi)⟩

lemma alreadySmooth {A : CommRingCat.{u}} (G : CommGrp (Over (Spec A))) (hs : Smooth G.X.hom) (ha : IsAffineHom G.X.hom) :
    ∃ (H : Grp (Over (Spec A))) (i : G.toGrp ⟶ H),
      Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsClosedImmersion ((Grp.forget _).map i).left := by
  refine ⟨G.toGrp, 𝟙 _, hs, ha, ?_⟩
  change IsClosedImmersion (𝟙 G.X.left)
  infer_instance

lemma overFG (h2 : H2) (h3 : H3) (h4 : H4)
    (A : CommRingCat.{0}) [Algebra.FiniteType ℤ A] (G : CommGrp (Over (Spec A)))
    (hg : IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
      LocallyOfFinitePresentation G.X.hom) :
    ∃ (H : Grp (Over (Spec A))) (i : G.toGrp ⟶ H),
      Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsClosedImmersion ((Grp.forget _).map i).left := by
  by_cases hs : Smooth G.X.hom
  · exact alreadySmooth G hs hg.1
  have := hg.2.2.2
  have gt : LocallyOfFiniteType G.X.hom := inferInstance
  refine groupDetection G.toGrp hg.1 gt ?_
    (detectDual G.toGrp (h3 A G hg hs) (h4 A G hg hs))
  by_cases hf : IsFinite G.X.hom
  · exact finiteZero G.toGrp hf
  exact h2 A G hg hs hf

lemma smallEmbed (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (A : CommRingCat.{0}) [Countable A] (G : CommGrp (Over (Spec A)))
    (hg : IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
      LocallyOfFinitePresentation G.X.hom) :
    ∃ (H : Grp (Over (Spec A))) (i : G.toGrp ⟶ H),
      Smooth H.X.hom ∧ IsAffineHom H.X.hom ∧ IsClosedImmersion ((Grp.forget _).map i).left := by
  by_cases hs : Smooth G.X.hom
  · exact alreadySmooth G hs hg.1
  by_cases hfg : Algebra.FiniteType ℤ A
  · exact overFG h2 h3 h4 A G hg
  obtain ⟨B, f, L, ht, hl, ⟨e⟩⟩ := h1 A G hg hfg hs
  exact pullEmbed f L.toGrp G.toGrp e (overFG h2 h3 h4 B L hl)

lemma comm_of_iso {S : Scheme.{u}} {G : Grp (Over S)} {L : CommGrp (Over S)}
    (e : G ≅ L.toGrp) : IsCommMonObj G.X := by
  let f : G.X ⟶ L.X := (Grp.forget _).map e.hom
  have : IsMonHom f := by change IsMonHom e.hom.hom.hom; infer_instance
  have mf : Mono f := by exact (inferInstanceAs (Mono ((Grp.forget _).map e.hom)))
  refine ⟨?_⟩
  rw [← cancel_mono f, Category.assoc, IsMonHom.mul_hom,
    ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]

lemma cocomm_of_comm {A : CommRingCat.{u}} (B : CommHopfAlgCat.{u} A)
    (h : IsCommMonObj ((hopfSpec A).obj (.op B)).X) : Coalgebra.IsCocomm A B := by
  let X := ((commHopfAlgCatEquivCogrpCommAlgCat A).functor.leftOp.obj (.op B)).X
  let F := algSpec A
  have he : (β_ X X).hom ≫ μ[X] = μ[X] := by
    apply F.map_injective
    rw [Functor.map_comp, ← cancel_epi (Functor.LaxMonoidal.μ F X X),
      ← Category.assoc, Functor.Braided.braided, Category.assoc]
    exact h.mul_comm
  constructor
  apply LinearMap.ext
  intro x
  exact congrArg (fun f => f.unop.hom x) he

lemma surj_of_closed {A B : CommRingCat.{u}} (f : A ⟶ B) (h : IsClosedImmersion (Spec.map f)) :
    Function.Surjective f.hom := by
  intro b
  obtain ⟨x,hx⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2
    ((Scheme.ΓSpecIso B).inv b)
  refine ⟨(Scheme.ΓSpecIso A).hom x, ?_⟩
  have e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) x
  change (Spec.map f).appTop x = _ at hx
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hx] at e
  exact e.symm.trans (ConcreteCategory.congr_hom (Scheme.ΓSpecIso B).inv_hom_id b)

lemma closed_of_surj {A B : CommRingCat.{u}} (f : A ⟶ B) (h : Function.Surjective f.hom) :
    IsClosedImmersion (Spec.map f) := by
  have : Epi f := ConcreteCategory.epi_of_surjective f h
  have : IsFinite (Spec.map f) := (IsFinite.SpecMap_iff f).mpr (RingHom.Finite.of_surjective _ h)
  have : Mono (Spec.map f) := Scheme.Spec.map_mono f.op
  exact closed_of_finite_mono _

lemma overIsoHom {S : Scheme.{u}} {G H : Grp (Over S)} (e : G ≅ H) :
    ∃ f : G.X.left ⟶ H.X.left, IsIso f ∧ f ≫ H.X.hom = G.X.hom := by
  let F := Grp.forget (Over S) ⋙ Over.forget S
  exact ⟨F.map e.hom, (F.mapIso e).isIso_hom, Over.w ((Grp.forget _).map e.hom)⟩

lemma commInput (R : Type) [CommRing R] (C : Type) [CommRing C] [HopfAlgebra R C]
    [Coalgebra.IsCocomm R C] [Module.Flat R C] [Algebra.FinitePresentation R C] :
    ∃ G : CommGrp (Over (Spec (.of R))),
      G.toGrp = (hopfSpec (.of R)).obj (.op (.of R C)) ∧
      IsAffineHom G.X.hom ∧ Flat G.X.hom ∧ Surjective G.X.hom ∧
      LocallyOfFinitePresentation G.X.hom := by
  let A := CommRingCat.of R
  let B := CommRingCat.of C
  let G := (hopfSpec A).obj (.op (.of R C))
  have : IsCommMonObj G.X := by
    exact (inferInstanceAs (IsCommMonObj ((Spec B).asOver (Spec A))))
  let L : CommGrp (Over (Spec A)) := CommGrp.mk G.X
  refine ⟨L, rfl, ?_, ?_, ?_, ?_⟩
  · change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R C)))
    infer_instance
  · exact Flat.SpecMap_iff (f := CommRingCat.ofHom (algebraMap R C)) |>.mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  · let j : 𝟙_ (Over (Spec A)) ⟶ G.X := η[G.X]
    have h : j.left ≫ G.X.hom = 𝟙 (Spec A) := Over.w j
    have : Surjective (j.left ≫ G.X.hom) := h.symm ▸ (inferInstanceAs (Surjective (𝟙 (Spec A))))
    exact Surjective.of_comp j.left G.X.hom
  · exact (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap R C))).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)

lemma specToCover {A : CommRingCat.{u}} (C : CommHopfAlgCat.{u} A)
    (H : Grp (Over (Spec A))) (i : (hopfSpec A).obj (.op C) ⟶ H)
    (hs : Smooth H.X.hom) (ha : IsAffineHom H.X.hom)
    (hi : IsClosedImmersion ((Grp.forget _).map i).left) :
    ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra A D) (f : D →ₐc[A] C),
      Algebra.Smooth A D ∧ Function.Surjective f := by
  obtain ⟨Y, ⟨e⟩⟩ := (essImage_hopfSpec (G := H)).mpr (isAffine_of_isAffineHom H.X.hom)
  let j := (hopfSpec A).preimage (i ≫ e.inv)
  refine ⟨Y.unop, inferInstance, inferInstance, j.unop.hom, ?_, ?_⟩
  · obtain ⟨g, hg, hw⟩ := overIsoHom e
    have h : Smooth ((hopfSpec A).obj Y).X.hom := by rw [← hw]; infer_instance
    exact RingHom.smooth_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Smooth)
        (φ := CommRingCat.ofHom (algebraMap A Y.unop))).mp h)
  · apply surj_of_closed (CommRingCat.ofHom j.unop.hom.toAlgHom.toRingHom)
    let F := Grp.forget (Over (Spec A)) ⋙ Over.forget (Spec A)
    change IsClosedImmersion (F.map ((hopfSpec A).map j))
    rw [show (hopfSpec A).map j = i ≫ e.inv from Functor.map_preimage _ _, Functor.map_comp]
    change IsClosedImmersion (F.map i) at hi
    infer_instance

lemma fromCover {A : CommRingCat.{u}} (B : CommHopfAlgCat.{u} A)
    (D : Type u) [CommRing D] [HopfAlgebra A D] (f : D →ₐc[A] B)
    (h : Algebra.Smooth A D) (hf : Function.Surjective f) :
    ∃ (H : Grp (Over (Spec A))) (i : (hopfSpec A).obj (.op B) ⟶ H),
      Smooth H.X.hom ∧ IsClosedImmersion ((Grp.forget _).map i).left := by
  refine ⟨_, (hopfSpec A).map (CommHopfAlgCat.ofHom f).op, ?_, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap A D))).mpr (RingHom.smooth_algebraMap.mpr h)
  · exact closed_of_surj (CommRingCat.ofHom f.toAlgHom.toRingHom) hf

lemma ringConditions {A : CommRingCat.{u}} {G : CommGrp (Over (Spec A))}
    (B : CommHopfAlgCat.{u} A) (e : (hopfSpec A).obj (.op B) ≅ G.toGrp)
    (hf : Flat G.X.hom) (hp : LocallyOfFinitePresentation G.X.hom) :
    Coalgebra.IsCocomm A B ∧ Module.Flat A B ∧ Algebra.FinitePresentation A B := by
  obtain ⟨g, hg, hw⟩ := overIsoHom e
  change g ≫ G.X.hom = Spec.map (CommRingCat.ofHom (algebraMap A B)) at hw
  refine ⟨cocomm_of_comm B (comm_of_iso e), ?_, ?_⟩
  · apply RingHom.flat_algebraMap_iff.mp
    apply (Flat.SpecMap_iff (f := CommRingCat.ofHom (algebraMap A B))).mp
    rw [← hw]
    exact (inferInstanceAs (Flat (g ≫ G.X.hom)))
  · apply RingHom.finitePresentation_algebraMap.mp
    apply (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap A B))).mp
    rw [← hw]
    exact (inferInstanceAs (LocallyOfFinitePresentation (g ≫ G.X.hom)))

lemma countableCover (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (R C : Type) [CommRing R] [Countable R] [CommRing C] [HopfAlgebra R C]
    [Coalgebra.IsCocomm R C] [Module.Flat R C] [Algebra.FinitePresentation R C] :
    ∃ (D : Type) (_ : CommRing D) (_ : HopfAlgebra R D) (f : D →ₐc[R] C),
      Algebra.Smooth R D ∧ Function.Surjective f := by
  obtain ⟨G,e,hg⟩ := commInput R C
  obtain ⟨H,i,hs,ha,hi⟩ := smallEmbed h1 h2 h3 h4 (CommRingCat.of R) G hg
  have hex : ∃ i : G.toGrp ⟶ H, IsClosedImmersion ((Grp.forget _).map i).left := ⟨i,hi⟩
  rw [e] at hex
  obtain ⟨j,hj⟩ := hex
  exact specToCover (A := CommRingCat.of R) (.of R C) H j hs ha hj

open TensorProduct
open scoped TensorProduct

-- Close a countable set of coefficients under ring operations and under
-- a specified countable set of witnesses for each finite tuple.
lemma coefficientClosure {A : Type u} [CommRing A] (s : Set A) (hs : s.Countable)
    (w : Finset A → Set A) (hw : ∀ f, (w f).Countable) :
    ∃ R : Subring A, Countable R ∧ s ⊆ R ∧ ∀ f : Finset A, (f : Set A) ⊆ R → w f ⊆ R := by
  classical
  let extend : Set A → Set A := fun U =>
    U ∪ {0, 1} ∪ ((fun x : U => -(x : A)) '' Set.univ) ∪
    Set.range (fun x : U × U => x.1.1 + x.2.1) ∪
    Set.range (fun x : U × U => x.1.1 * x.2.1) ∪
    ⋃ f : Finset U, w (f.map (Function.Embedding.subtype (· ∈ U)))
  have hc (U : Set A) (h : U.Countable) : (extend U).Countable := by
    have := h.to_subtype
    exact ((((h.union ((Set.countable_singleton _).insert _)).union
      ((Set.countable_univ).image _)).union (Set.countable_range _)).union
      (Set.countable_range _)).union (Set.countable_iUnion fun _ => hw _)
  let seq : ℕ → Set A := Nat.rec s (fun _ U => extend U)
  have hm : Monotone seq := by
    apply monotone_nat_of_le_succ
    intro n a ha
    change a ∈ extend (seq n)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))
  let U := ⋃ n, seq n
  have hu : U.Countable := Set.countable_iUnion fun n => by
    induction n with
    | zero => exact hs
    | succ n ih => exact hc (seq n) ih
  have hh (n : ℕ) : extend (seq n) ⊆ U := Set.subset_iUnion seq (n+1)
  have common (x y : A) (hx : x ∈ U) (hy : y ∈ U) :
      ∃ n, x ∈ seq n ∧ y ∈ seq n := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact ⟨max i j, hm (le_max_left _ _) hi, hm (le_max_right _ _) hj⟩
  let R : Subring A :=
    { carrier := U
      zero_mem' := hh 0 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp))))))
      one_mem' := hh 0 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp))))))
      neg_mem' := by
        intro x hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact hh n (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨x, hn⟩, Set.mem_univ _, rfl⟩))))
      add_mem' := by
        intro x y hx hy
        obtain ⟨n, h1, h2⟩ := common x y hx hy
        exact hh n (Or.inl (Or.inl (Or.inr ⟨(⟨x, h1⟩, ⟨y, h2⟩), rfl⟩)))
      mul_mem' := by
        intro x y hx hy
        obtain ⟨n, h1, h2⟩ := common x y hx hy
        exact hh n (Or.inl (Or.inr ⟨(⟨x, h1⟩, ⟨y, h2⟩), rfl⟩)) }
  refine ⟨R, hu.to_subtype, Set.subset_iUnion seq 0, ?_⟩
  intro f hf
  have bound : ∃ n, (f : Set A) ⊆ seq n := by
    induction f using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert a t _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hf
      obtain ⟨n, hn⟩ := ih hf.2
      obtain ⟨m, hm'⟩ := Set.mem_iUnion.mp (show a ∈ U from hf.1)
      rw [Finset.coe_insert]
      exact ⟨max m n, Set.insert_subset_iff.mpr
        ⟨hm (le_max_left _ _) hm', hn.trans (hm (le_max_right _ _))⟩⟩
  obtain ⟨n, hn⟩ := bound
  intro a ha
  apply hh n
  right
  let p : A → Prop := fun x => x ∈ seq n
  let dp : DecidablePred p := Classical.decPred _
  have hq := @Finset.subtype_map_of_mem A p dp f (fun x hx => hn hx)
  have hw' : a ∈ w (((@Finset.subtype A p dp f).map (Function.Embedding.subtype p))) :=
    by rw [hq]; exact ha
  exact Set.mem_iUnion.mpr ⟨@Finset.subtype A p dp f, hw'⟩

open MvPolynomial
lemma countPolys {A : Type u} [CommRing A] (n : ℕ) (s : Finset A) :
    Set.Countable {p : MvPolynomial (Fin n) A | (p.coeffs : Set A) ⊆ s} := by
  obtain ⟨R,hR,hs,-⟩ := coefficientClosure (s : Set A) s.finite_toSet.countable
    (fun _ => ∅) (fun _ => Set.countable_empty)
  have : Countable (MvPolynomial (Fin n) R) := by
    let g : MvPolynomial (Fin n) R → ((Fin n →₀ ℕ) →₀ R) :=
      fun p => Finsupp.ofSupportFinite (fun i => coeff i p)
        (p.support.finite_toSet.subset (fun i hi => mem_support_iff.mpr hi))
    apply Function.Injective.countable (f := g)
    intro p q hp
    apply MvPolynomial.ext
    intro i
    exact congrArg (fun f => f i) hp
  refine (Set.countable_range (MvPolynomial.map (σ := Fin n) R.subtype)).mono ?_
  intro p hp
  apply mem_range_map_iff_coeffs_subset.mpr
  exact fun a ha => ⟨⟨a, hs (hp ha)⟩, rfl⟩

lemma getWitness {A I : Type u} (U : Finset A → Set I) (hc : ∀ f, (U f).Countable)
    (H : I → Set A → Prop) (hm : ∀ i P Q, P ⊆ Q → H i P → H i Q)
    (he : ∀ i, ∃ P, Set.Countable P ∧ H i P) :
    ∃ w : Finset A → Set A, (∀ f, (w f).Countable) ∧
      ∀ (P : Set A), (∀ f : Finset A, (↑f : Set A) ⊆ P → w f ⊆ P) →
      ∀ f : Finset A, (↑f : Set A) ⊆ P → ∀ i ∈ U f, H i P := by
  choose W hW h using he
  refine ⟨fun f => ⋃ i : U f, W i, fun f => ?_, ?_⟩
  · have := (hc f).to_subtype
    exact Set.countable_iUnion fun _ => hW _
  intro P hp f hf i hi
  exact hm i _ _ ((Set.subset_iUnion (fun j : U f => W j) ⟨i, hi⟩).trans (hp f hf)) (h i)

-- For the flatness criterion, remember a trivialization of every finite
-- tensor relation visible with a given finite set of coefficients.
lemma tupleWitness {A B M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [CommRing B] [Algebra A B] [Module.Flat A B]
    (n : ℕ) (F : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective F)
    (U : Finset A → Set M) (hc : ∀ f, (U f).Countable)
    (V : Finset A → Set B) (hd : ∀ f, (V f).Countable) :
    ∃ w : Finset A → Set A, (∀ f, (w f).Countable) ∧
      ∀ (P : Set A), (∀ f : Finset A, (↑f : Set A) ⊆ P → w f ⊆ P) →
      ∀ f : Finset A, (↑f : Set A) ⊆ P → ∀ (l : ℕ) (m : Fin l → M) (b : Fin l → B),
      (∀ i, m i ∈ U f) → (∀ i, b i ∈ V f) → (∑ i, m i ⊗ₜ[A] b i) = 0 →
      ∃ (k : ℕ) (a : Fin l → Fin k → A) (y : Fin k → MvPolynomial (Fin n) A),
        (∀ i j, a i j ∈ P) ∧ (∀ j, ((y j).coeffs : Set A) ⊆ P) ∧
        (∀ i, b i = ∑ j, a i j • F (y j)) ∧ ∀ j, ∑ i, a i j • m i = 0 := by
  let I := Σ l : ℕ, (Fin l → M) × (Fin l → B)
  let W : Finset A → Set I := fun f => Set.range
    (fun z : Σ l : ℕ, (Fin l → U f) × (Fin l → V f) =>
      (⟨z.1, fun i => (z.2.1 i).1, fun i => (z.2.2 i).1⟩ : I))
  have hW (f : Finset A) : (W f).Countable := by
    have := (hc f).to_subtype
    have := (hd f).to_subtype
    exact Set.countable_range _
  let H : I → Set A → Prop := fun z P =>
    (∑ i, z.2.1 i ⊗ₜ[A] z.2.2 i) = 0 →
      ∃ (k : ℕ) (a : Fin z.1 → Fin k → A) (y : Fin k → MvPolynomial (Fin n) A),
        (∀ i j, a i j ∈ P) ∧ (∀ j, ((y j).coeffs : Set A) ⊆ P) ∧
        (∀ i, z.2.2 i = ∑ j, a i j • F (y j)) ∧ ∀ j, ∑ i, a i j • z.2.1 i = 0
  have hm : ∀ i P Q, P ⊆ Q → H i P → H i Q := by
    intro i P Q le h hz
    obtain ⟨k,a,y,h1,h2,h3⟩ := h hz
    exact ⟨k,a,y, fun x j => le (h1 x j), fun j => (h2 j).trans le, h3⟩
  have he : ∀ i, ∃ P, Set.Countable P ∧ H i P := by
    intro z
    by_cases hz : (∑ i, z.2.1 i ⊗ₜ[A] z.2.2 i) = 0
    · obtain ⟨k,a,y,h1,h2⟩ := TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective
        A (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)) hz
      choose g hg using fun j => hf (y j)
      refine ⟨(⋃ i, Set.range (a i)) ∪ ⋃ j, ((g j).coeffs : Set A),
        (Set.countable_iUnion fun i => Set.countable_range _).union
          (Set.countable_iUnion fun j => (g j).coeffs.finite_toSet.countable), ?_⟩
      exact fun _ => ⟨k,a,g, fun i j => Or.inl (Set.mem_iUnion.mpr ⟨i,j,rfl⟩),
        fun j _ hj => Or.inr (Set.mem_iUnion.mpr ⟨j,hj⟩), by simp_rw [hg]; exact h1, h2⟩
    · exact ⟨∅, Set.countable_empty, fun h => (hz h).elim⟩
  obtain ⟨w, hw, hw'⟩ := getWitness W hW H hm he
  refine ⟨w,hw,?_⟩
  intro P hp f hfp l m b h1 h2
  exact hw' P hp f hfp ⟨l,m,b⟩ ⟨⟨l,fun i => ⟨_, h1 i⟩,fun i => ⟨_,h2 i⟩⟩,rfl⟩

-- Record coefficients of expressions in the original kernel generators.
-- This makes those same generators suffice after restricting the base.
lemma fpWitness {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (F : MvPolynomial (Fin n) A →ₐ[A] B) (hF : (RingHom.ker F.toRingHom).FG) :
    ∃ (s : Set A) (w : Finset A → Set A), s.Countable ∧ (∀ f, (w f).Countable) ∧
      ∀ (R : Type) [CommRing R] (baseIncl : R →+* A), Function.Injective baseIncl →
        s ⊆ Set.range baseIncl → (∀ f : Finset A, (f : Set A) ⊆ Set.range baseIncl → w f ⊆ Set.range baseIncl) →
        (RingHom.ker (F.toRingHom.comp (MvPolynomial.map baseIncl))).FG := by
  obtain ⟨m, p, hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hF
  change Ideal.span (Set.range p) = RingHom.ker F.toRingHom at hp
  let U := fun f : Finset A => {x : MvPolynomial (Fin n) A | (x.coeffs : Set A) ⊆ f}
  let H := fun (x : MvPolynomial (Fin n) A) (P : Set A) =>
    x ∈ RingHom.ker F.toRingHom → ∃ c : Fin m → MvPolynomial (Fin n) A,
      (∀ i, ((c i).coeffs : Set A) ⊆ P) ∧ ∑ i, c i * p i = x
  have hm : ∀ i P Q, P ⊆ Q → H i P → H i Q := by
    intro x P Q le h hx
    obtain ⟨c,hc,he⟩ := h hx
    exact ⟨c,fun i => (hc i).trans le,he⟩
  have he : ∀ i, ∃ P, Set.Countable P ∧ H i P := by
    intro x
    by_cases hx : x ∈ RingHom.ker F.toRingHom
    · rw [← hp, Ideal.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c,hc⟩ := hx
      exact ⟨⋃ i, ((c i).coeffs : Set A), Set.countable_iUnion fun i => (c i).coeffs.finite_toSet.countable,
        fun _ => ⟨c, fun i => Set.subset_iUnion (fun j => ((c j).coeffs : Set A)) i, hc⟩⟩
    · exact ⟨∅, Set.countable_empty, fun h => (hx h).elim⟩
  obtain ⟨w,hw,hw'⟩ := getWitness U (countPolys n) H hm he
  refine ⟨⋃ i, ((p i).coeffs : Set A),w,Set.countable_iUnion fun i =>
    (p i).coeffs.finite_toSet.countable,hw,?_⟩
  intro R _ baseIncl hbaseIncl hs hw0
  choose q hq using fun i => (mem_range_map_iff_coeffs_subset (f := baseIncl) (x := p i)).mpr
    ((Set.subset_iUnion _ i).trans hs)
  refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨m,q,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change MvPolynomial.map baseIncl (q i) ∈ RingHom.ker F.toRingHom
    rw [hq, ← hp]
    exact Ideal.subset_span (Set.mem_range_self i)
  · intro x hx
    let y := MvPolynomial.map baseIncl x
    have hy : (y.coeffs : Set A) ⊆ Set.range baseIncl :=
      mem_range_map_iff_coeffs_subset.mp ⟨x,rfl⟩
    obtain ⟨c,hc,hc'⟩ := hw' _ hw0 y.coeffs hy y (Set.Subset.rfl) hx
    choose d hd using fun i => mem_range_map_iff_coeffs_subset.mpr (hc i)
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨d, MvPolynomial.map_injective baseIncl hbaseIncl ?_⟩
    simp only [map_sum, map_mul, hd, hq]
    exact hc'

lemma opWitness {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra A B]
    (n : ℕ) (F : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective F)
    (V : Finset A → Set B) (hd : ∀ f, (V f).Countable) :
    ∃ w : Finset A → Set A, (∀ f, (w f).Countable) ∧
      ∀ (P : Set A), (∀ f : Finset A, (↑f : Set A) ⊆ P → w f ⊆ P) →
      ∀ f : Finset A, (↑f : Set A) ⊆ P → ∀ b ∈ V f,
        Coalgebra.counit (R := A) b ∈ P ∧
        (∃ q : MvPolynomial (Fin n) A, (q.coeffs : Set A) ⊆ P ∧ F q = HopfAlgebra.antipode A b) ∧
        ∃ (k : ℕ) (x y : Fin k → MvPolynomial (Fin n) A),
          (∀ i, ((x i).coeffs : Set A) ⊆ P) ∧ (∀ i, ((y i).coeffs : Set A) ⊆ P) ∧
          Coalgebra.comul (R := A) b = ∑ i, F (x i) ⊗ₜ[A] F (y i) := by
  apply getWitness V hd
  · rintro b P Q h ⟨h1,⟨q,hq,he⟩,k,x,y,hx,hy,he'⟩
    exact ⟨h h1,⟨q,hq.trans h,he⟩,k,x,y,fun i => (hx i).trans h,fun i => (hy i).trans h,he'⟩
  · intro b
    obtain ⟨q,hq⟩ := hf (HopfAlgebra.antipode A b)
    obtain ⟨k,a,c,he⟩ := TensorProduct.exists_sum_tmul_eq (Coalgebra.comul (R := A) b)
    choose x hx using fun i => hf (a i)
    choose y hy using fun i => hf (c i)
    refine ⟨insert (Coalgebra.counit (R := A) b) ((q.coeffs : Set A) ∪
      (⋃ i, ((x i).coeffs : Set A)) ∪ ⋃ i, ((y i).coeffs : Set A)), ?_,
      Set.mem_insert _ _, ⟨q, fun _ h => Or.inr (Or.inl (Or.inl h)), hq⟩,
      k,x,y,fun i _ h => Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩))),
      fun i _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)), by simp_rw [hx,hy]; exact he⟩
    exact Set.Countable.insert _ ((q.coeffs.finite_toSet.countable.union
      (Set.countable_iUnion fun i => (x i).coeffs.finite_toSet.countable)).union
      (Set.countable_iUnion fun i => (y i).coeffs.finite_toSet.countable))

lemma finiteBound {A M : Type*} {P : Set A} {l : ℕ} {U : Finset A → Set M}
    (h : Monotone U) (x : Fin l → M)
    (hx : ∀ i, ∃ f : Finset A, (↑f : Set A) ⊆ P ∧ x i ∈ U f) :
    ∃ f : Finset A, (↑f : Set A) ⊆ P ∧ ∀ i, x i ∈ U f := by
  classical
  choose t ht he using hx
  refine ⟨Finset.univ.biUnion t, ?_, fun i => h (Finset.subset_biUnion_of_mem t
    (Finset.mem_univ i)) (he i)⟩
  intro a ha
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ha
  exact ht i hi

lemma pullWitness {A B M : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ} {F : MvPolynomial (Fin n) A →ₐ[A] B}
    {R C L : Type} [CommRing R] [CommRing C] [AddCommGroup L]
    [Algebra R A] [Algebra R B] [IsScalarTower R A B]
    [Module R M] [IsScalarTower R A M] [Module R L] [Algebra R C]
    (j : C →ₐ[R] B) (hj : Function.Injective j) (t : L →ₗ[R] M) (ht : Function.Injective t)
    (Hj : ∀ p : MvPolynomial (Fin n) A, (p.coeffs : Set A) ⊆ Set.range (algebraMap R A) →
      F p ∈ Set.range j)
    {U : Finset A → Set M} {V : Finset A → Set B} (hu : Monotone U) (hv : Monotone V)
    (hU : ∀ x, ∃ f : Finset A, (↑f : Set A) ⊆ Set.range (algebraMap R A) ∧ t x ∈ U f)
    (hV : ∀ b, ∃ f : Finset A, (↑f : Set A) ⊆ Set.range (algebraMap R A) ∧ j b ∈ V f)
    (hw : ∀ f : Finset A, (↑f : Set A) ⊆ Set.range (algebraMap R A) →
      ∀ (l : ℕ) (m : Fin l → M) (b : Fin l → B),
      (∀ i, m i ∈ U f) → (∀ i, b i ∈ V f) → (∑ i, m i ⊗ₜ[A] b i) = 0 →
      ∃ (k : ℕ) (a : Fin l → Fin k → A) (y : Fin k → MvPolynomial (Fin n) A),
        (∀ i j, a i j ∈ Set.range (algebraMap R A)) ∧
        (∀ j, ((y j).coeffs : Set A) ⊆ Set.range (algebraMap R A)) ∧
        (∀ i, b i = ∑ j, a i j • F (y j)) ∧ ∀ j, ∑ i, a i j • m i = 0)
    {l : ℕ} (m : Fin l → L) (b : Fin l → C)
    (h : (∑ i, t (m i) ⊗ₜ[A] j (b i)) = 0) :
    TensorProduct.VanishesTrivially R m b := by
  classical
  obtain ⟨f,hf,h1⟩ := finiteBound hu (fun i => t (m i)) (fun i => hU (m i))
  obtain ⟨g,hg,h2⟩ := finiteBound hv (fun i => j (b i)) (fun i => hV (b i))
  obtain ⟨k,a,y,ha,hy,hx,hz⟩ :=
    hw (f ∪ g) (by rw [Finset.coe_union]; exact Set.union_subset hf hg) l
      (fun i => t (m i)) (fun i => j (b i))
      (fun i => hu Finset.subset_union_left (h1 i))
      (fun i => hv Finset.subset_union_right (h2 i)) h
  choose a' ha' using ha
  choose y' hy' using fun i => Hj (y i) (hy i)
  refine ⟨k,a',y',fun i => hj ?_,fun k => ht ?_⟩
  · rw [hx, map_sum]
    exact Finset.sum_congr rfl fun r _ => by
      rw [map_smul, hy', ← ha', algebraMap_smul]
  · rw [map_sum, map_zero, ← hz]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← ha', algebraMap_smul]

-- Apply the retained trivializations to the kernel of a tensor comparison.
lemma tensorInj {R C L : Type} [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup L] [Module R L] {A B M : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Algebra R A] [Algebra R B] [Module R M]
    (j : C →ₐ[R] B) (t : L →ₗ[R] M)
    (T : L ⊗[R] C →+ M ⊗[A] B)
    (hT : ∀ x y, T (x ⊗ₜ[R] y) = t x ⊗ₜ[A] j y)
    (h : ∀ {l : ℕ} (m : Fin l → L) (b : Fin l → C),
       (∑ i, t (m i) ⊗ₜ[A] j (b i)) = 0 → TensorProduct.VanishesTrivially R m b) :
    Function.Injective T := by
  apply (injective_iff_map_eq_zero T).mpr
  intro x hx
  obtain ⟨k,m,n,rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  rw [map_sum] at hx
  simp only [hT] at hx
  exact TensorProduct.sum_tmul_eq_zero_of_vanishesTrivially R (h m n hx)

lemma pairedAlgMaps {R C : Type} [CommRing R] [CommRing C] [Algebra R C]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] (j : C →ₐ[R] B) :
    ∃ (t : C ⊗[R] C →ₐ[R] B ⊗[A] B)
      (v : (C ⊗[R] C) ⊗[R] C →ₐ[R] (B ⊗[A] B) ⊗[A] B),
      (∀ x y, t (x ⊗ₜ[R] y) = j x ⊗ₜ[A] j y) ∧
      ∀ x y, v (x ⊗ₜ[R] y) = t x ⊗ₜ[A] j y := by
  let l : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
  let t := Algebra.TensorProduct.lift ((l.restrictScalars R).comp j)
    ((r.restrictScalars R).comp j) (fun _ _ => Commute.all _ _)
  let l' : B ⊗[A] B →ₐ[A] (B ⊗[A] B) ⊗[A] B := Algebra.TensorProduct.includeLeft
  let r' : B →ₐ[A] (B ⊗[A] B) ⊗[A] B := Algebra.TensorProduct.includeRight
  let v := Algebra.TensorProduct.lift ((l'.restrictScalars R).comp t)
    ((r'.restrictScalars R).comp j) (fun _ _ => Commute.all _ _)
  refine ⟨t, v, ?_, ?_⟩
  · intro x y
    simp [t,l,r,Algebra.TensorProduct.tmul_mul_tmul]
  · intro x y
    simp [v,l',r',Algebra.TensorProduct.tmul_mul_tmul]

lemma spanTensor {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {R C : Type} [CommRing R] [CommRing C] [Algebra R C] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] (j : C →ₐ[R] B) (t : C ⊗[R] C →ₐ[R] B ⊗[A] B)
    (ht : ∀ x y, t (x ⊗ₜ[R] y) = j x ⊗ₜ[A] j y)
    {V : Finset A → Set B} (hv : Monotone V)
    (hV : ∀ b, ∃ f : Finset A, (↑f : Set A) ⊆ Set.range (algebraMap R A) ∧ j b ∈ V f)
    (x : C ⊗[R] C) :
    ∃ f : Finset A, (↑f : Set A) ⊆ Set.range (algebraMap R A) ∧
      ∃ (n : ℕ) (a b : Fin n → B), (∀ i, a i ∈ V f) ∧ (∀ i, b i ∈ V f) ∧
        t x = ∑ i, a i ⊗ₜ[A] b i := by
  classical
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  obtain ⟨f,hf,h1⟩ := finiteBound hv (fun i => j (a i)) (fun i => hV (a i))
  obtain ⟨g,hg,h2⟩ := finiteBound hv (fun i => j (b i)) (fun i => hV (b i))
  exact ⟨f ∪ g, by rw [Finset.coe_union]; exact Set.union_subset hf hg,
    n,fun i => j (a i),fun i => j (b i),fun i => hv Finset.subset_union_left (h1 i),
    fun i => hv Finset.subset_union_right (h2 i), by simp only [map_sum,ht]⟩

-- Apply the closure construction simultaneously to the presentation,
-- the structure maps, and relations in tensor degrees one, two and three.
set_option maxHeartbeats 1050000 in
lemma smallCore {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra A B]
    [Module.Flat A B] [Algebra.FinitePresentation A B] :
    ∃ (R C : Type) (_ : CommRing R) (_ : CommRing C) (_ : Algebra R A) (_ : Algebra R B)
      (_ : IsScalarTower R A B) (_ : Algebra R C) (j : C →ₐ[R] B)
      (t : C ⊗[R] C →ₐ[R] B ⊗[A] B)
      (v : (C ⊗[R] C) ⊗[R] C →ₐ[R] (B ⊗[A] B) ⊗[A] B),
      Countable R ∧ Function.Injective (algebraMap R A) ∧ Function.Injective j ∧
      Function.Injective t ∧ Function.Injective v ∧ Module.Flat R C ∧
      Algebra.FinitePresentation R C ∧ Algebra.adjoin A (Set.range j) = ⊤ ∧
      (∀ x y, t (x ⊗ₜ[R] y) = j x ⊗ₜ[A] j y) ∧
      (∀ x y, v (x ⊗ₜ[R] y) = t x ⊗ₜ[A] j y) ∧
      (∀ c, Coalgebra.counit (R := A) (j c) ∈ Set.range (algebraMap R A)) ∧
      (∀ c, HopfAlgebra.antipode A (j c) ∈ Set.range j) ∧
      (∀ c, Coalgebra.comul (R := A) (j c) ∈ Set.range t) := by
  classical
  obtain ⟨n,F,hf,hker⟩ := Algebra.FinitePresentation.out (R := A) (A := B)
  let V : Finset A → Set B := fun f =>
    F '' {p : MvPolynomial (Fin n) A | (p.coeffs : Set A) ⊆ f}
  have hv : Monotone V := fun _ _ h => Set.image_mono fun _ hp => Set.Subset.trans hp h
  have hd (f : Finset A) : (V f).Countable := (countPolys n f).image _
  let U : Finset A → Set (B ⊗[A] B) := fun f =>
    {x | ∃ (l : ℕ) (a b : Fin l → B), (∀ i, a i ∈ V f) ∧ (∀ i, b i ∈ V f) ∧
      x = ∑ i, a i ⊗ₜ[A] b i}
  have hu : Monotone U := by
    rintro f g le x ⟨l,a,b,h1,h2,e⟩
    exact ⟨l,a,b,fun i => hv le (h1 i),fun i => hv le (h2 i),e⟩
  have hc (f : Finset A) : (U f).Countable := by
    have := (hd f).to_subtype
    refine (Set.countable_range (fun z : Σ l : ℕ, (Fin l → V f) × (Fin l → V f) =>
      ∑ i, (z.2.1 i).1 ⊗ₜ[A] (z.2.2 i).1)).mono ?_
    rintro x ⟨l,a,b,h1,h2,rfl⟩
    exact ⟨⟨l,fun i => ⟨_,h1 i⟩,fun i => ⟨_,h2 i⟩⟩,rfl⟩
  obtain ⟨s,w,hS,hw,hW⟩ := fpWitness n F hker
  obtain ⟨u,hu0,hU⟩ := opWitness n F hf V hd
  obtain ⟨d,hd0,hD⟩ := tupleWitness n F hf (fun f => (f : Set A))
    (fun f => f.finite_toSet.countable) V hd
  obtain ⟨e,he0,hE⟩ := tupleWitness n F hf V hd V hd
  obtain ⟨g,hg0,hG⟩ := tupleWitness n F hf U hc V hd
  obtain ⟨R₀,hR₀,hs,h⟩ := coefficientClosure s hS
    (fun f => w f ∪ u f ∪ d f ∪ e f ∪ g f)
    (fun f => ((((hw f).union (hu0 f)).union (hd0 f)).union (he0 f)).union (hg0 f))
  obtain ⟨R,_,_,_,_,hr,hi,he⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra R A) (_ : Algebra R B)
      (_ : IsScalarTower R A B), Countable R ∧ Function.Injective (algebraMap R A) ∧
        Set.range (algebraMap R A) = (R₀ : Set A) := by
    have : Small.{0} R₀ := Countable.toSmall _
    let R := Shrink.{0} R₀
    let baseIncl : R →+* A := R₀.subtype.comp (Shrink.ringEquiv.{0} R₀).toRingHom
    let : Algebra R A := baseIncl.toAlgebra
    let : Algebra R B := Algebra.compHom B baseIncl
    have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hi : Function.Injective (algebraMap R A) :=
      Subtype.val_injective.comp (Shrink.ringEquiv.{0} R₀).injective
    have he : Set.range (algebraMap R A) = (R₀ : Set A) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ((Shrink.ringEquiv.{0} R₀) y).2
      · intro hx
        obtain ⟨y,hy⟩ := (Shrink.ringEquiv.{0} R₀).surjective ⟨x,hx⟩
        exact ⟨y,congrArg Subtype.val hy⟩
    exact ⟨R,_,_,_,‹IsScalarTower R A B›,
      (Shrink.ringEquiv.{0} R₀).injective.countable,hi,he⟩
  rw [← he] at h hs
  obtain ⟨C,_,_,j,hj,hfp,hjp,hV⟩ : ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (j : C →ₐ[R] B),
      Function.Injective j ∧ Algebra.FinitePresentation R C ∧
      (∀ p : MvPolynomial (Fin n) A, (p.coeffs : Set A) ⊆ Set.range (algebraMap R A) →
        F p ∈ Set.range j) ∧
      (∀ c : C, ∃ f : Finset A, (↑f : Set A) ⊆ Set.range (algebraMap R A) ∧ j c ∈ V f) := by
    let F' := (F.restrictScalars R).comp (MvPolynomial.mapAlgHom (Algebra.ofId R A))
    let I := RingHom.ker F'.toRingHom
    let C := MvPolynomial (Fin n) R ⧸ I
    let j : C →ₐ[R] B := Ideal.Quotient.liftₐ I F' (fun _ h => h)
    have hj : Function.Injective j := by
      apply (injective_iff_map_eq_zero j).mpr
      intro c
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective c
      exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr h
    have hfp : Algebra.FinitePresentation R C := by
      have hi' : I.FG := hW R _ hi hs (fun f hf _ hx =>
        h f hf (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
      exact Algebra.FinitePresentation.quotient hi'
    have hjp (p : MvPolynomial (Fin n) A) (hp : (p.coeffs : Set A) ⊆ Set.range (algebraMap R A)) :
        F p ∈ Set.range j := by
      obtain ⟨q,rfl⟩ := mem_range_map_iff_coeffs_subset.mpr hp
      exact ⟨Ideal.Quotient.mk I q,rfl⟩
    have hV (c : C) : ∃ f : Finset A, (↑f : Set A) ⊆ Set.range (algebraMap R A) ∧ j c ∈ V f := by
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective c
      let q := MvPolynomial.map (algebraMap R A) p
      exact ⟨q.coeffs,mem_range_map_iff_coeffs_subset.mp ⟨p,rfl⟩,q,Set.Subset.rfl,rfl⟩
    exact ⟨C,_,_,j,hj,hfp,hjp,hV⟩
  obtain ⟨t,v,ht,hv'⟩ := pairedAlgMaps (A := A) (R := R) (C := C) (B := B) j
  have ha : Module.Flat R C := by
    apply Module.Flat.of_forall_isTrivialRelation
    intro l f x rel
    apply Module.isTrivialRelation_iff_vanishesTrivially.mpr
    refine pullWitness j hj (Algebra.linearMap R A) hi hjp (fun _ _ h => h) hv
      (fun r => ⟨{algebraMap R A r}, by simp, by simp⟩) hV
      (hD _ (fun a ha _ hx => h a ha (Or.inl (Or.inl (Or.inr hx))))) f x ?_
    apply (TensorProduct.lid A B).injective
    simp only [map_sum, lid_tmul, Algebra.linearMap_apply,algebraMap_smul,map_zero]
    simpa only [map_sum,map_smul,map_zero] using congrArg j rel
  have hti : Function.Injective t := by
    exact tensorInj j j.toLinearMap t.toRingHom.toAddMonoidHom ht
      (pullWitness j hj j.toLinearMap hj hjp hv hv hV hV
        (hE _ (fun a ha _ hx => h a ha (Or.inl (Or.inr hx)))))
  have hvi : Function.Injective v := by
    exact tensorInj j t.toLinearMap v.toRingHom.toAddMonoidHom hv'
      (pullWitness j hj t.toLinearMap hti hjp hu hv (spanTensor j t ht hv hV) hV
        (hG _ (fun a ha _ hx => h a ha (Or.inr hx))))
  have ht0 : Algebra.adjoin A (Set.range j) = ⊤ := by
    apply top_unique
    intro b hb
    clear hb
    obtain ⟨p,rfl⟩ := hf b
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.algHom_C]; exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact mul_mem ha (Algebra.subset_adjoin
        (hjp _ (mem_range_map_iff_coeffs_subset.mp ⟨X i, MvPolynomial.map_X _ _⟩)))
  refine ⟨R,C,_,_,_,_,‹IsScalarTower R A B›,_,j,t,v,hr,hi,hj,hti,hvi,ha,hfp,ht0,ht,hv',?_⟩
  have hop := hU _ (fun a ha _ hx => h a ha (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  refine ⟨fun c => ?_,fun c => ?_,fun c => ?_⟩
  · obtain ⟨f,hf,hc⟩ := hV c
    exact (hop f hf _ hc).1
  · obtain ⟨f,hf,hc⟩ := hV c
    obtain ⟨q,hq,hq'⟩ := (hop f hf _ hc).2.1
    exact hq' ▸ hjp q hq
  · obtain ⟨f,hf,hc⟩ := hV c
    obtain ⟨k,x,y,hx,hy,he⟩ := (hop f hf _ hc).2.2
    choose a ha' using fun i => hjp (x i) (hx i)
    choose b hb' using fun i => hjp (y i) (hy i)
    exact ⟨∑ i, a i ⊗ₜ[R] b i, by simp only [map_sum,ht,ha',hb',he]⟩

open Coalgebra HopfAlgebra

lemma restrictAlg {R X Y : Type} {Z : Type u} [CommRing R] [CommRing X] [CommRing Y]
    [CommRing Z] [Algebra R X] [Algebra R Y] [Algebra R Z]
    (i : Y →ₐ[R] Z) (hi : Function.Injective i) (f : X →ₐ[R] Z)
    (h : ∀ x, f x ∈ Set.range i) : ∃ g : X →ₐ[R] Y, ∀ x, i (g x) = f x := by
  let e := AlgEquiv.ofInjective i hi
  let k := f.codRestrict i.range h
  exact ⟨e.symm.toAlgHom.comp k, fun x => congrArg Subtype.val (e.apply_symm_apply (k x))⟩

-- Reflect coassociativity in the tensor cube. The two counit identities
-- and the antipode identities can be checked in the coordinate ring.
set_option maxHeartbeats 2200000 in
lemma carrySmall {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra A B]
    [IsCocomm A B] {R C : Type} [CommRing R] [CommRing C] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] [Algebra R C] (j : C →ₐ[R] B)
    (t : C ⊗[R] C →ₐ[R] B ⊗[A] B)
    (v : (C ⊗[R] C) ⊗[R] C →ₐ[R] (B ⊗[A] B) ⊗[A] B)
    (hi : Function.Injective (algebraMap R A)) (hj : Function.Injective j)
    (hti : Function.Injective t) (hvi : Function.Injective v)
    (hflat : Module.Flat R C) (hfp : Algebra.FinitePresentation R C)
    (hgen : Algebra.adjoin A (Set.range j) = ⊤)
    (ht : ∀ x y, t (x ⊗ₜ[R] y) = j x ⊗ₜ[A] j y)
    (hv : ∀ x y, v (x ⊗ₜ[R] y) = t x ⊗ₜ[A] j y)
    (hc : ∀ c, Coalgebra.counit (R := A) (j c) ∈ Set.range (algebraMap R A))
    (hs : ∀ c, antipode A (j c) ∈ Set.range j)
    (hd : ∀ c, Coalgebra.comul (R := A) (j c) ∈ Set.range t)
    (P : Prop) (finish : ∀ (D : Type) [CommRing D] [HopfAlgebra R D] [IsCocomm R D]
      [Module.Flat R D] [Algebra.FinitePresentation R D]
      (i : D →ₐ[R] B) (w : D ⊗[R] D →ₐ[R] B ⊗[A] B),
      Algebra.adjoin A (Set.range i) = ⊤ →
      (∀ x y, w (x ⊗ₜ[R] y) = i x ⊗ₜ[A] i y) →
      (∀ c, algebraMap R A (Coalgebra.counit (R := R) c) = Coalgebra.counit (R := A) (i c)) →
      (∀ c, w (Coalgebra.comul (R := R) c) = Coalgebra.comul (R := A) (i c)) → P) : P := by
  obtain ⟨d,hd'⟩ := restrictAlg t hti (((Bialgebra.comulAlgHom A B).restrictScalars R).comp j) hd
  obtain ⟨e,he⟩ := restrictAlg (Algebra.ofId R A) hi
    (((Bialgebra.counitAlgHom A B).restrictScalars R).comp j) hc
  obtain ⟨s,hs'⟩ := restrictAlg j hj (((antipodeAlgHom A B).restrictScalars R).comp j) hs
  change ∀ x, t (d x) = Coalgebra.comul (R := A) (j x) at hd'
  change ∀ x, algebraMap R A (e x) = Coalgebra.counit (R := A) (j x) at he
  change ∀ x, j (s x) = antipode A (j x) at hs'
  have big (c : C) {n : ℕ} (x y : Fin n → C) (h : d c = ∑ i, x i ⊗ₜ[R] y i) :
      Coalgebra.comul (R := A) (j c) = ∑ i, j (x i) ⊗ₜ[A] j (y i) := by
    rw [← hd', h, map_sum]
    simp only [ht]
  have shift (x : C) (z : C ⊗[R] C) :
      v ((Algebra.TensorProduct.assoc R R R C C C).symm (x ⊗ₜ[R] z)) =
      (TensorProduct.assoc A B B B).symm (j x ⊗ₜ[A] t z) := by
    obtain ⟨n,a,b,h⟩ := TensorProduct.exists_sum_tmul_eq z
    simp only [h, tmul_sum, map_sum, Algebra.TensorProduct.assoc_symm_tmul, hv, ht,
      TensorProduct.assoc_symm_tmul]
  let : Bialgebra R C := Bialgebra.ofAlgHom d e (by
    apply AlgHom.ext
    intro c
    obtain ⟨n,x,y,h⟩ := TensorProduct.exists_sum_tmul_eq (d c)
    have h' := congrArg (TensorProduct.assoc A B B B).symm (coassoc_apply (R := A) (j c))
    simp only [LinearEquiv.symm_apply_apply, big c x y h, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul] at h'
    change Algebra.TensorProduct.assoc R R R C C C
      (Algebra.TensorProduct.map d (AlgHom.id R C) (d c)) =
      Algebra.TensorProduct.map (AlgHom.id R C) d (d c)
    apply (Algebra.TensorProduct.assoc R R R C C C).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    apply hvi
    simp only [h, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hv, shift, hd']
    exact h') (by
    apply AlgHom.ext
    intro c
    obtain ⟨n,x,y,h⟩ := TensorProduct.exists_sum_tmul_eq (d c)
    have h' := congrArg (TensorProduct.lid A B) (rTensor_counit_comul (R := A) (j c))
    simp only [big c x y h, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      Algebra.smul_def, map_one, one_mul] at h'
    change Algebra.TensorProduct.map e (AlgHom.id R C) (d c) =
      (Algebra.TensorProduct.lid R C).symm c
    apply (Algebra.TensorProduct.lid R C).injective
    rw [AlgEquiv.apply_symm_apply]
    apply hj
    simp only [h, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_mul, j.commutes,
      IsScalarTower.algebraMap_apply R A B, he]
    exact h') (by
    apply AlgHom.ext
    intro c
    obtain ⟨n,x,y,h⟩ := TensorProduct.exists_sum_tmul_eq (d c)
    have h' := congrArg (TensorProduct.rid A B) (lTensor_counit_comul (R := A) (j c))
    simp only [big c x y h, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      Algebra.smul_def, map_one, one_mul] at h'
    change Algebra.TensorProduct.map (AlgHom.id R C) e (d c) =
      (Algebra.TensorProduct.rid R R C).symm c
    apply (Algebra.TensorProduct.rid R R C).injective
    rw [AlgEquiv.apply_symm_apply]
    apply hj
    simp only [h, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.rid_tmul, Algebra.smul_def, map_mul, j.commutes,
      IsScalarTower.algebraMap_apply R A B, he]
    exact h')
  have dd (c : C) : Bialgebra.comulAlgHom R C c = d c := rfl
  have ee (c : C) : Bialgebra.counitAlgHom R C c = e c := rfl
  let : HopfAlgebra R C := HopfAlgebra.ofAlgHom s (by
    apply AlgHom.ext
    intro c
    obtain ⟨n,x,y,h⟩ := TensorProduct.exists_sum_tmul_eq (d c)
    have h' := mul_antipode_rTensor_comul_apply (R := A) (j c)
    simp only [big c x y h, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h'
    apply hj
    simp only [AlgHom.comp_apply, dd, ee, h, map_sum, Algebra.ofId_apply, j.commutes,
      IsScalarTower.algebraMap_apply R A B, he]
    change (∑ i, j (s (x i) * y i)) =
      algebraMap A B (Coalgebra.counit (R := A) (j c))
    simp only [map_mul, hs']
    exact h') (by
    apply AlgHom.ext
    intro c
    obtain ⟨n,x,y,h⟩ := TensorProduct.exists_sum_tmul_eq (d c)
    have h' := mul_antipode_lTensor_comul_apply (R := A) (j c)
    simp only [big c x y h, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at h'
    apply hj
    simp only [AlgHom.comp_apply, dd, ee, h, map_sum, Algebra.ofId_apply, j.commutes,
      IsScalarTower.algebraMap_apply R A B, he]
    change (∑ i, j (x i * s (y i))) =
      algebraMap A B (Coalgebra.counit (R := A) (j c))
    simp only [map_mul, hs']
    exact h')
  have : IsCocomm R C := by
    constructor
    apply LinearMap.ext
    intro c
    change TensorProduct.comm R C C (d c) = d c
    obtain ⟨n,x,y,h⟩ := TensorProduct.exists_sum_tmul_eq (d c)
    have h' := comm_comul A (j c)
    simp only [big c x y h, map_sum, TensorProduct.comm_tmul] at h'
    apply hti
    simpa only [h, map_sum, TensorProduct.comm_tmul, ht] using h'
  exact @finish C _ _ this hflat hfp j t hgen ht he hd'

-- Tensor the smooth cover with the large base. The chosen small
-- coordinates generate B, so no comparison isomorphism is needed.
set_option maxHeartbeats 1600000 in
lemma extendCover {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra A B]
    {R C D : Type} [CommRing R] [CommRing C] [CommRing D] [Algebra R A] [Algebra R B]
    [IsScalarTower R A B] [HopfAlgebra R C] [HopfAlgebra R D]
    (j : C →ₐ[R] B) (t : C ⊗[R] C →ₐ[R] B ⊗[A] B)
    (hgen : Algebra.adjoin A (Set.range j) = ⊤)
    (ht : ∀ x y, t (x ⊗ₜ[R] y) = j x ⊗ₜ[A] j y)
    (he : ∀ c, algebraMap R A (Coalgebra.counit (R := R) c) = Coalgebra.counit (R := A) (j c))
    (hd : ∀ c, t (Coalgebra.comul (R := R) c) = Coalgebra.comul (R := A) (j c))
    (f : D →ₐc[R] C) (hD : Algebra.Smooth R D) (hf : Function.Surjective f) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra A E) (g : E →ₐc[A] B),
      Algebra.Smooth A E ∧ Function.Surjective g := by
  let g : A ⊗[R] D →ₐ[A] B := Algebra.TensorProduct.lift (Algebra.ofId A B)
    (j.comp f.toAlgHom) fun _ _ => mul_comm _ _
  have hg (x : D) : g (1 ⊗ₜ[R] x) = j (f x) := by
    change algebraMap A B 1 * j (f x) = j (f x)
    rw [map_one, one_mul]
  have hu : (Bialgebra.counitAlgHom A B).comp g = Bialgebra.counitAlgHom A (A ⊗[R] D) := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    apply AlgHom.ext
    intro x
    change Coalgebra.counit (R := A) (g (1 ⊗ₜ[R] x)) = Coalgebra.counit (R := A) ((1 : A) ⊗ₜ[R] x)
    have h : Coalgebra.counit (R := R) (f x) = Coalgebra.counit (R := R) x :=
      LinearMap.congr_fun (CoalgHomClass.counit_comp f) x
    rw [hg, ← he, h, TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.smul_def, mul_one]
  have hm : (Algebra.TensorProduct.map g g).comp (Bialgebra.comulAlgHom A (A ⊗[R] D)) =
      (Bialgebra.comulAlgHom A B).comp g := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    apply AlgHom.ext
    intro x
    change Algebra.TensorProduct.map g g (Coalgebra.comul (R := A) (1 ⊗ₜ[R] x)) =
      Coalgebra.comul (R := A) (g (1 ⊗ₜ[R] x))
    have h : TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap
        (Coalgebra.comul (R := R) x) = Coalgebra.comul (R := R) (f x) :=
      LinearMap.congr_fun (CoalgHomClass.map_comp_comul f) x
    obtain ⟨n,a,b,hx⟩ := TensorProduct.exists_sum_tmul_eq (Coalgebra.comul (R := R) x)
    rw [hg, ← hd, ← h, TensorProduct.comul_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, hx]
    simp only [tmul_sum, map_sum, AlgebraTensorModule.tensorTensorTensorComm_tmul,
      Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, hg, ht]
    rfl
  refine ⟨A ⊗[R] D, inferInstance, inferInstance, BialgHom.ofAlgHom g hu hm, inferInstance, ?_⟩
  change Function.Surjective g
  apply (AlgHom.range_eq_top g).mp
  apply top_unique
  rw [← hgen, Algebra.adjoin_le_iff]
  rintro _ ⟨c,rfl⟩
  obtain ⟨d,rfl⟩ := hf c
  exact ⟨1 ⊗ₜ[R] d, hg d⟩

set_option maxHeartbeats 1200000 in
lemma generalCover (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (A B : Type u) [CommRing A] [CommRing B] [HopfAlgebra A B]
    [Coalgebra.IsCocomm A B] [Module.Flat A B] [Algebra.FinitePresentation A B] :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra A E) (g : E →ₐc[A] B),
      Algebra.Smooth A E ∧ Function.Surjective g := by
  obtain ⟨R,C,_,_,_,_,_,_,j,t,v,hr,hi,hj,hti,hvi,hflat,hfp,hgen,ht,hv,hc,hs,hd⟩ :=
    smallCore (A := A) (B := B)
  refine carrySmall j t v hi hj hti hvi hflat hfp hgen ht hv hc hs hd _ ?_
  intro C' _ _ _ _ _ i w hgen' hw he hd'
  obtain ⟨D,_,_,f,hD,hf⟩ := countableCover h1 h2 h3 h4 R C'
  exact extendCover i w hgen' hw he hd' f hD hf

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_331737.main := by
  intro h1 h2 h3 h4 A G hg
  have := hg.1
  obtain ⟨Y, ⟨e⟩⟩ := (essImage_hopfSpec (G := G.toGrp)).mpr (isAffine_of_isAffineHom G.X.hom)
  obtain ⟨hc,hf,hp⟩ := ringConditions Y.unop e hg.2.1 hg.2.2.2
  obtain ⟨D,_,_,f,hD,hf'⟩ := generalCover h1 h2 h3 h4 A Y.unop
  obtain ⟨H,i,hs,hi⟩ := fromCover Y.unop D f hD hf'
  exact ⟨H,e.inv ≫ i,hs,transportClosed e.symm i hi⟩

end OMA.R_mo_331737_R1
