import OMAStatements.S_mo_94532
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.Grp.LargeColimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Ulift

/- Crux. For every countable abelian group F on which doubling is injective and
every additive homomorphism p : F →+ ZMod 2, there is a sequence b : ℕ → ZMod 2
such that there do not exist y : F and x : ℕ → F with p (x n) = b n and
x n = (b n).val • y + 2 • x (n + 1) for every n : ℕ. -/

namespace CountableCounterexample

open CategoryTheory Limits OMA.S_mo_94532

def FlatAt.{w,u,v} {D : Type u} [Category.{v} D] (X : D) : Prop :=
  ∀ ⦃E : D⦄ (p : E ⟶ X), Epi p →
    ∀ ⦃K : D⦄, IsFinitelyPresentable.{w} K →
      ∀ f : K ⟶ X, ∃ g : K ⟶ E, g ≫ p = f

universe w u v u' v'

theorem digitObstruction {F : Type} [AddCommGroup F] [Countable F]
    (p : F →+ ZMod 2) (h₂ : Function.Injective fun x : F => (2 : ℕ) • x) :
    ∃ b : ℕ → ZMod 2, ¬ ∃ (y : F) (x : ℕ → F),
      (∀ n, p (x n) = b n) ∧ ∀ n, x n = (b n).val • y + (2 : ℕ) • x (n + 1) := by
  by_contra! h
  choose y x hx hs using h
  have hi : Function.Injective fun b => (y b, x b 0) := by
    intro b c e
    obtain ⟨hy, h0⟩ := Prod.mk.inj e
    have he (n : ℕ) : x b n = x c n := by
      induction n with
      | zero => exact h0
      | succ n ih =>
          apply h₂
          apply add_left_cancel (a := (c n).val • y c)
          rw [← hs c n, ← ih, hs b n, ← hx b n, ih, hx, hy]
    exact funext fun n => by rw [← hx b, he, hx]
  have := hi.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ZMod 2)
  obtain ⟨n, hn⟩ := hg fun i => g i i + 1
  simpa using congrFun hn n

def P : ObjectProperty AddCommGrpCat.{0} := fun X => Countable X

abbrev C := P.FullSubcategory

abbrev pack (G : Type) [AddCommGroup G] [Countable G] : C :=
  ⟨AddCommGrpCat.of G, inferInstanceAs (Countable G)⟩

instance : P.IsClosedUnderSubobjects where
  prop_of_mono {_ Y} f _ h :=
    have : Countable Y := h
    ((AddCommGrpCat.mono_iff_injective f).mp inferInstance).countable

instance : P.IsClosedUnderQuotients where
  prop_of_epi {X _} f _ h :=
    have : Countable X := h
    ((AddCommGrpCat.epi_iff_surjective f).mp inferInstance).countable

instance : P.ContainsZero :=
  ⟨⟨AddCommGrpCat.of PUnit, AddCommGrpCat.isZero_of_subsingleton _,
    inferInstanceAs (Countable PUnit)⟩⟩

instance : P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    constructor
    rintro X ⟨q⟩
    have (j : J) : Countable (q.diag.obj ⟨j⟩) := q.prop_diag_obj ⟨j⟩
    exact Function.Injective.countable (f := fun (x : X) (j : J) => q.cone.π.app ⟨j⟩ x)
      fun a b h => Concrete.isLimit_ext _ q.isLimit a b fun j => congrFun h j.as

instance : P.IsClosedUnderColimitsOfShape ℕ := ⟨by
  rintro X ⟨q⟩
  have (n : ℕ) : Countable (q.diag.obj n) := q.prop_diag_obj n
  refine Function.Surjective.countable (f := fun z : Σ n, q.diag.obj n => q.ι.app z.1 z.2) fun x => ?_
  obtain ⟨n, y, h⟩ := Concrete.isColimit_exists_rep q.diag q.isColimit x
  exact ⟨⟨n, y⟩, h⟩⟩

theorem surj_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : Function.Surjective f.hom := by
  have := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact (AddCommGrpCat.epi_iff_surjective (P.ι.map f)).mp inferInstance

instance : Countable (AddCircle (1 : ℚ)) :=
  (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ))).countable

-- Testing against the countable character group detects ambient colimits.
open AddCommGrpCat.Colimits in
noncomputable def ambientColimit {J : Type*} [Category* J] {D : J ⥤ C}
    {c : Cocone D} (hc : IsColimit c) : IsColimit (P.ι.mapCocone c) := by
  classical
  let F := D ⋙ P.ι
  let t := P.ι.mapCocone c
  let Q := pack (AddCircle (1 : ℚ))
  apply isColimit_of_bijective_desc F t
  change Function.Bijective (Quot.desc F t).toIntLinearMap
  rw [← CharacterModule.dual_bijective_iff_bijective]
  refine ⟨fun χ ψ e => ?_, fun χ => ?_⟩
  · have h : P.homMk (Y := Q) (AddCommGrpCat.ofHom χ) = P.homMk (AddCommGrpCat.ofHom ψ) := by
      refine hc.hom_ext fun j => P.ι.map_injective ?_
      ext x
      change χ (t.ι.app j x) = ψ (t.ι.app j x)
      rw [← Quot.ι_desc F t j x]
      exact DFunLike.congr_fun e (Quot.ι F j x)
    exact CharacterModule.ext _ fun x => congrArg (fun f : c.pt ⟶ Q => f.hom x) h
  · let d : Cocone D :=
      { pt := Q
        ι :=
          { app j := P.homMk (AddCommGrpCat.ofHom (χ.comp (Quot.ι F j)))
            naturality {j j'} u := by
              apply P.ι.map_injective
              ext x
              change χ (Quot.ι F j' (F.map u x)) = χ (Quot.ι F j x)
              rw [Quot.map_ι F (f := u)] } }
    refine ⟨(hc.desc d).hom.hom, Quot.addMonoidHom_ext _ fun j x => ?_⟩
    change (hc.desc d).hom (Quot.desc F t (Quot.ι F j x)) = χ (Quot.ι F j x)
    rw [Quot.ι_desc]
    exact DFunLike.congr_fun (congrArg (fun f => f.hom.hom) (hc.fac d j)) x

abbrev Two := pack (ZMod 2)

theorem intPresentable : IsFinitelyPresentable.{w} (pack ℤ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ?_⟩
  have : PreservesColimitsOfShape J (P.ι ⋙ forget AddCommGrpCat.{0}) :=
    ⟨⟨fun hc => ⟨isColimitOfReflects uliftFunctor.{w, 0}
      (isColimitOfPreserves (forget AddCommGrpCat.{w})
        (isColimitOfPreserves AddCommGrpCat.uliftFunctor.{w, 0} (ambientColimit hc)))⟩⟩⟩
  exact preservesColimitsOfShape_of_natIso (NatIso.ofComponents (fun Y =>
    ((P.fullyFaithfulι.homEquiv (X := pack ℤ)).trans
      ((AddCommGrpCat.homAddEquiv (M := .of ℤ)).toEquiv.trans (zmultiplesHom Y.obj).symm)).toIso) :
    coyoneda.obj (.op (pack ℤ)) ≅ P.ι ⋙ forget AddCommGrpCat.{0}).symm

abbrev double : pack ℤ ⟶ pack ℤ := P.homMk (AddCommGrpCat.ofHom (zmultiplesHom ℤ 2))

-- The test object with 2-torsion is the cokernel of doubling on the integers.
theorem cokerPresentable : IsFinitelyPresentable.{w} (cokernel double) := by
  have : Fact (Cardinal.IsRegular (Cardinal.aleph0 : Cardinal.{w})) :=
    Cardinal.fact_isRegular_aleph0
  have (k : WalkingParallelPair) :
      IsFinitelyPresentable.{w} ((parallelPair double 0).obj k) := by
    cases k <;> exact intPresentable
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit (parallelPair double 0))
    (Cardinal.aleph0 : Cardinal.{w})
    ((hasCardinalLT_aleph0_iff _).mpr inferInstance)

theorem proj_lift {M : Type} [AddCommGroup M] [Countable M] [Module.Projective ℤ M]
    {X Y : C} (p : X ⟶ Y) [Epi p] (f : pack M ⟶ Y) : ∃ g : pack M ⟶ X, g ≫ p = f := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property p.hom.hom.toIntLinearMap
    f.hom.hom.toIntLinearMap (surj_of_epi p)
  exact ⟨P.homMk (AddCommGrpCat.ofHom g.toAddMonoidHom), by ext x; exact DFunLike.congr_fun hg x⟩

noncomputable abbrev freeOn (X : C) : C :=
  have : Countable X.obj := X.property
  pack (X.obj →₀ ℤ)

noncomputable def freeOnto (X : C) : freeOn X ⟶ X :=
  P.homMk (AddCommGrpCat.ofHom (Finsupp.linearCombination ℤ id).toAddMonoidHom)

theorem freeOnto_epi (X : C) : Epi (freeOnto X) :=
  P.ι.epi_of_epi_map ((AddCommGrpCat.epi_iff_surjective _).mpr
    (Finsupp.linearCombination_id_surjective ℤ X.obj))

theorem freeOn_flat (X : C) : FlatAt.{w} (freeOn X) := by
  intro E p _ K _ f
  have : Countable X.obj := X.property
  obtain ⟨s, hs⟩ := proj_lift p (𝟙 (freeOn X))
  exact ⟨f ≫ s, by simp [hs]⟩

theorem flat_two_injective {X : C} (hX : FlatAt.{w} X) :
    Function.Injective fun x : X.obj => (2 : ℕ) • x := by
  refine (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := X.obj) 2)).mpr fun x hx => ?_
  have : Countable X.obj := X.property
  let f : pack ℤ ⟶ X := P.homMk (AddCommGrpCat.ofHom (zmultiplesHom X.obj x))
  have hf : double ≫ f = 0 := by
    refine P.ι.map_injective (AddCommGrpCat.hom_ext (AddMonoidHom.ext_int ?_))
    simpa [f, ofNat_zsmul] using hx
  obtain ⟨g, hg⟩ := hX (freeOnto X) (freeOnto_epi X) cokerPresentable (cokernel.desc double f hf)
  have h : double ≫ cokernel.π double ≫ g = 0 := by rw [cokernel.condition_assoc, zero_comp]
  have h2 : (2 : ℕ) • (cokernel.π double ≫ g).hom.hom 1 = 0 := by
    rw [← map_nsmul]
    exact congr($(h).hom.hom 1)
  have h0 : cokernel.π double ≫ g = 0 :=
    P.ι.map_injective (AddCommGrpCat.hom_ext (AddMonoidHom.ext_int
      ((nsmul_eq_zero_iff_right (M := X.obj →₀ ℤ) two_ne_zero).mp h2)))
  have := cokernel.π_desc double f hf
  rw [← hg, reassoc_of% h0, zero_comp] at this
  simpa [f] using congr($(this).hom.hom 1).symm

abbrev pairHom {X : Type} [AddCommGroup X] (a b : X) : ℤ × ℤ →+ X :=
  (zmultiplesHom X a).coprod (zmultiplesHom X b)

abbrev Plane := pack (ℤ × ℤ)

def step (b : ZMod 2) : Plane ⟶ Plane :=
  P.homMk (AddCommGrpCat.ofHom (pairHom (1, 0) ((b.val : ℤ), 2)))

-- Both generators are written in the standard basis at every stage.
abbrev chain (b : ℕ → ZMod 2) : ℕ ⥤ C :=
  Functor.ofSequence fun n => step (b n)

theorem chainFlat (b : ℕ → ZMod 2) : FlatAt.{w} (colimit (chain b)) := by
  intro E p _ K _ f
  have := Cardinal.fact_isRegular_aleph0.{w}
  have : IsCardinalFiltered ℕ (Cardinal.aleph0 : Cardinal.{w}) :=
    (isCardinalFiltered_aleph0_iff.{w} ℕ).mpr inferInstance
  obtain ⟨n, g, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    (Cardinal.aleph0 : Cardinal.{w}) (colimit.isColimit (chain b)) f
  obtain ⟨s, hs⟩ := proj_lift (M := ℤ × ℤ) p (colimit.ι (chain b) n)
  exact ⟨g ≫ s, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) hs)⟩

def digitMap (b : ZMod 2) : Plane ⟶ Two :=
  P.homMk (AddCommGrpCat.ofHom (pairHom 1 b))

def digitCocone (b : ℕ → ZMod 2) : Cocone (chain b) where
  pt := Two
  ι := NatTrans.ofSequence (fun n => digitMap (b n)) fun n => by
    have h : (2 : ZMod 2) = 0 := rfl
    rw [Functor.ofSequence_map_homOfLE_succ]
    change step (b n) ≫ digitMap (b (n + 1)) = digitMap (b n) ≫ 𝟙 Two
    ext x
    simp [step, digitMap, h]

theorem noPrecover {F : C} (p : F ⟶ Two) (hF : FlatAt.{w} F)
    (hlift : ∀ ⦃G : C⦄, FlatAt.{w} G → ∀ f : G ⟶ Two, ∃ g : G ⟶ F, g ≫ p = f) :
    False := by
  have : Countable F.obj := F.property
  obtain ⟨b, hb⟩ := digitObstruction p.hom.hom (flat_two_injective hF)
  obtain ⟨g, hg⟩ := hlift (chainFlat b) (colimit.desc (chain b) (digitCocone b))
  let j (n : ℕ) : Plane ⟶ F := colimit.ι (chain b) n ≫ g
  have hj (n : ℕ) : j n ≫ p = digitMap (b n) :=
    (Category.assoc _ _ _).trans <| (congrArg _ hg).trans <| colimit.ι_desc (digitCocone b) n
  have hind (n : ℕ) : step (b n) ≫ j (n + 1) = j n := by
    have := colimit.w (chain b) (homOfLE (n.le_add_right 1))
    rw [Functor.ofSequence_map_homOfLE_succ] at this
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) this)
  have hy (n : ℕ) : (j n).hom.hom (1, 0) = (j 0).hom.hom (1, 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← hind n]
      exact (congrArg (j (n + 1)).hom.hom
        (show (step (b n)).hom.hom (1, 0) = (1, 0) by simp [step])).symm
  apply hb
  refine ⟨(j 0).hom.hom (1, 0), fun n => (j n).hom.hom (0, 1), fun n => ?_, fun n => ?_⟩
  · simpa [digitMap] using congr($(hj n).hom.hom (0, 1))
  · have := congrArg (j (n + 1)).hom.hom (show (step (b n)).hom.hom (0, 1) =
      (b n).val • (1, 0) + (2 : ℕ) • (0, 1) by ext <;> simp [step])
    rw [map_add, map_nsmul, map_nsmul, hy] at this
    exact congr($(hind n).hom.hom (0, 1)).symm.trans this

section Equivalence

variable {D : Type u} [Category.{v} D] {B : Type u'} [Category.{v'} B]

theorem flat_map (e : D ≌ B) {X : D} (hX : FlatAt.{w} X) : FlatAt.{w} (e.functor.obj X) := by
  intro E p _ K _ f
  let u : e.inverse.obj (e.functor.obj X) ≅ X := (e.unitIso.app X).symm
  obtain ⟨g, hg⟩ := hX (e.inverse.map p ≫ u.hom) inferInstance
    (show IsFinitelyPresentable.{w} (e.inverse.obj K) from inferInstance) (e.inverse.map f ≫ u.hom)
  obtain ⟨g', rfl⟩ := e.inverse.map_surjective g
  exact ⟨g', e.inverse.map_injective ((cancel_mono u.hom).mp (by simpa using hg))⟩

theorem enough_map (e : C ≌ D) : HasEnoughFlatObjects D := by
  intro X
  have := freeOnto_epi (e.functor.objPreimage X)
  exact ⟨_, e.functor.map (freeOnto _) ≫ (e.functor.objObjPreimageIso X).hom,
    flat_map e (freeOn_flat.{max u v} _), inferInstance⟩

theorem noCover_map (e : C ≌ D) : ¬ ∃ (F : D) (p : F ⟶ e.functor.obj Two), IsFlatCover p := by
  rintro ⟨F, p, hF, hlift, _⟩
  let u : e.inverse.obj (e.functor.obj Two) ≅ Two := (e.unitIso.app Two).symm
  refine noPrecover.{max u v} (e.inverse.map p ≫ u.hom) (flat_map e.symm hF) fun G hG f => ?_
  obtain ⟨g, hg⟩ := hlift (flat_map e hG) (e.functor.map f)
  let v : G ≅ e.inverse.obj (e.functor.obj G) := e.unitIso.app G
  refine ⟨v.hom ≫ e.inverse.map g, ?_⟩
  rw [Category.assoc, ← Functor.map_comp_assoc, hg]
  simp [u, v]

end Equivalence

-- Countable groups carried by subsets of ℕ give a small category of representatives.
abbrev natObj (s : Σ S : Set ℕ, AddCommGroup S) : C :=
  letI := s.2
  pack s.1

instance : (inducedFunctor natObj).EssSurj where
  mem_essImage X := by
    have : Countable X.obj := X.property
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat X.obj
    let e := (Equiv.ofInjective f hf).symm
    let := e.addCommGroup
    exact ⟨⟨_, this⟩, ⟨P.isoMk e.addEquiv.toAddCommGrpIso⟩⟩

instance : (inducedFunctor natObj).IsEquivalence where

theorem universalCounterexample :
    ¬ (∀ (A : Type u) [Category.{v} A] [Abelian A], HasEnoughFlatObjects A →
      ∀ X : A, ∃ (F : A) (p : F ⟶ X), IsFlatCover p) := by
  intro h
  let D := ULiftHom.{v} (ULift.{u} (InducedCategory C natObj))
  let e : C ≌ D :=
    (inducedFunctor natObj).asEquivalence.symm.trans (ULiftHomULiftCategory.equiv _)
  let : Preadditive D := .ofFullyFaithful e.fullyFaithfulInverse
  let : HasFiniteLimits D := ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let : Abelian D := abelianOfEquivalence e.inverse
  exact noCover_map e (h D (enough_map e) (e.functor.obj Two))

end CountableCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_94532.main) :=
  CountableCounterexample.universalCounterexample
