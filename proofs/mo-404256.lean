import OMAStatements.S_mo_404256
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Sigma

section

open OMA.S_mo_404256 CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_404256

variable {C : AddCat}

instance (C : AddCat) : Category C.Obj := { C with assoc := C.comp_assoc }

instance (C : AddCat) : Preadditive C.Obj :=
  ⟨C.homGrp, fun _ _ _ => C.add_comp, fun _ _ _ => C.comp_add⟩

@[simp] theorem ce {X Y Z : C.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) : C.comp f g = f ≫ g := rfl

theorem zeroIsZero (C : AddCat) : IsZero C.zeroObj :=
  (IsZero.iff_id_eq_zero _).2 (C.zero_from _ _)

instance (C : AddCat) : HasZeroObject C.Obj := ⟨⟨_, zeroIsZero C⟩⟩

def cone (X Y : C.Obj) : BinaryBicone X Y :=
  ⟨_, C.fst X Y, C.snd X Y, C.inl X Y, C.inr X Y,
    C.fst_inl X Y, C.snd_inl X Y, C.fst_inr X Y, C.snd_inr X Y⟩

instance (C : AddCat) : HasBinaryBiproducts C.Obj :=
  ⟨fun X Y => hasBinaryBiproduct_of_total (cone X Y) (C.biprod_total X Y)⟩

noncomputable def bp (X Y : C.Obj) : C.biprodObj X Y ≅ (X ⊞ Y) :=
  biprod.uniqueUpToIso X Y (isBinaryBilimitOfTotal (cone X Y) (C.biprod_total X Y))

instance (C : AddCat) : HasFiniteBiproducts C.Obj :=
  letI : HasFiniteProducts C.Obj := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

def toIso {X Y : C.Obj} (e : CatIso C X Y) : X ≅ Y :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

def fromIso {X Y : C.Obj} (e : X ≅ Y) : CatIso C X Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

theorem qiso {X Y : C.Obj} (e : X ≅ Y) :
    Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y :=
  Quot.sound ⟨fromIso e⟩

theorem collapse {S : Type*} [Semiring S] (A : SemiringCatAction S C)
    {s : S} (h : 1 + s = 0) (X : C.Obj) : IsZero X := by
  obtain ⟨e⟩ := A.add_act 1 s X
  rw [h] at e
  obtain ⟨z⟩ := A.zero_act X
  obtain ⟨o⟩ := A.one_act X
  have hz := (zeroIsZero C).of_iso ((bp _ _).symm ≪≫ (toIso e).symm ≪≫ toIso z)
  exact ((biprod_isZero_iff _ _).1 hz).1.of_iso (toIso o).symm

theorem freeNonzero (R : Type*) [Ring R] [Nontrivial R] : IsNontrivialCat (finFreeCat R) :=
  ⟨⟨1⟩, fun h => one_ne_zero (congrFun (congrFun h (0 : Fin 1)) 0)⟩

noncomputable abbrev cp (n : ℕ) : C.Obj ⥤ C.Obj where
  obj X := ⨁ fun _ : Fin n => X
  map f := biproduct.map fun _ => f

def fn (F : AddEndo C) : C.Obj ⥤ C.Obj := ⟨F.obj, F.map, F.map_id, F.map_comp⟩

theorem natAction (C : AddCat) : Nonempty (SemiringCatAction ℕ C) := by
  refine ⟨⟨fun n => ⟨(cp n).obj, (cp n).map, (cp n).map_id, (cp n).map_comp, fun _ _ => biproduct.hom_ext _ _ fun _ => by
      erw [Preadditive.add_comp]; simp [cp]; exact C.comp_add _ _ _⟩,
    fun n Y E X ⟨i, p, hp, mono, epi⟩ => ?_,
    fun n X Y => ⟨fromIso ((biproduct.mapIso fun _ => bp X Y) ≪≫ ?_ ≪≫ (bp _ _).symm)⟩,
    fun m n X => ⟨fromIso (?_ ≪≫ (bp _ _).symm)⟩,
    fun m n X => ⟨fromIso ((biproduct.reindex ((Equiv.sigmaEquivProd _ _).trans finProdFinEquiv)
      fun _ => X).symm ≪≫ (biproductBiproductIso (fun _ => Fin n) fun _ _ => X).symm)⟩,
    fun X => ⟨fromIso (biproductUniqueIso _)⟩,
    fun X => ⟨fromIso (IsZero.iso ((IsZero.iff_id_eq_zero _).2
      (biproduct.hom_ext _ _ fun j => j.elim0)) (zeroIsZero C))⟩⟩⟩
  · dsimp only
    rw [ce] at hp
    refine ⟨⟨(cp n).map i, (cp n).map p, ?_, fun f hf => ?_, fun f hf => ?_⟩, rfl, rfl⟩
    · rw [ce]
      exact biproduct.hom_ext _ _ fun j => by simp [hp]
    · rw [ce] at hf
      choose g hg hu using fun j : Fin n => mono (f ≫ biproduct.π (fun _ => E) j) (by
        simpa using hf =≫ biproduct.π _ j)
      refine ⟨biproduct.lift (f := fun _ => Y) g, biproduct.hom_ext (f := fun _ => E) _ _ fun j => ?_,
        fun k hk => biproduct.hom_ext (f := fun _ => Y) _ _ fun j => ?_⟩
      · simpa using hg j
      · rw [biproduct.lift_π]
        rw [ce] at hk
        exact hu j _ (by simpa using hk =≫ biproduct.π _ j)
    · rw [ce] at hf
      choose g hg hu using fun j : Fin n => epi (biproduct.ι (fun _ => E) j ≫ f) (by
        simpa using biproduct.ι _ j ≫= hf)
      refine ⟨biproduct.desc (f := fun _ => X) g, biproduct.hom_ext' (f := fun _ => E) _ _ fun j => ?_,
        fun k hk => biproduct.hom_ext' (f := fun _ => X) _ _ fun j => ?_⟩
      · simpa using hg j
      · rw [biproduct.ι_desc]
        rw [ce] at hk
        exact hu j _ (by simpa using biproduct.ι _ j ≫= hk)
  · exact
    { hom := biprod.lift (biproduct.map fun _ => biprod.fst) (biproduct.map fun _ => biprod.snd)
      inv := biproduct.lift fun j => biprod.lift (biprod.fst ≫ biproduct.π _ j)
        (biprod.snd ≫ biproduct.π _ j)
      hom_inv_id := by
        refine biproduct.hom_ext _ _ fun j => ?_
        apply biprod.hom_ext <;> simp
      inv_hom_id := by apply biprod.hom_ext <;> ext <;> simp }
  · exact
    { hom := biprod.lift (biproduct.lift fun j => biproduct.π _ (Fin.castAdd n j))
        (biproduct.lift fun j => biproduct.π _ (Fin.natAdd m j))
      inv := biproduct.lift (Fin.addCases (fun k => biprod.fst ≫ biproduct.π _ k)
        fun k => biprod.snd ≫ biproduct.π _ k)
      hom_inv_id := by
        refine biproduct.hom_ext _ _ fun j => ?_
        induction j using Fin.addCases <;> simp
      inv_hom_id := by ext <;> simp }

end OMA.P_mo_404256

open OMA.P_mo_404256

theorem OMA.solution : type_of% @OMA.S_mo_404256.main := by
  refine ⟨fun R _ C A X => ?_, fun R _ T _ _ A => ?_, fun S _ C ⟨X, hX⟩ A s h => ?_, natAction,
    fun T _ _ => ⟨freeNonzero T, natAction _⟩, fun S _ C A => ?_⟩
  · have hz := collapse A (add_neg_cancel (1 : R)) X
    exact ⟨hz.eq_of_src _ _, ⟨fromIso (hz.iso (zeroIsZero C))⟩⟩
  · obtain ⟨X, hX⟩ := freeNonzero T
    exact hX ((collapse A (add_neg_cancel (1 : R)) X).eq_of_src _ _)
  · exact hX ((collapse A h X).eq_of_src _ _)
  · refine ⟨⟨Quot.mk _ C.zeroObj,
      Quot.map₂ C.biprodObj (fun X _ _ ⟨e⟩ => ⟨fromIso
          (bp _ _ ≪≫ biprod.mapIso (Iso.refl X) (toIso e) ≪≫ (bp _ _).symm)⟩)
        fun _ _ Y ⟨e⟩ => ⟨fromIso (bp _ _ ≪≫ biprod.mapIso (toIso e) (Iso.refl Y) ≪≫ (bp _ _).symm)⟩,
      fun r => Quot.map (A.act r).obj fun _ _ ⟨e⟩ => ⟨fromIso ((fn (A.act r)).mapIso (toIso e))⟩,
      Quot.ind fun X => Quot.ind fun Y => Quot.ind fun Z => qiso (bp _ _ ≪≫
        biprod.mapIso (bp _ _) (Iso.refl _) ≪≫ biprod.associator X Y Z ≪≫
        biprod.mapIso (Iso.refl _) (bp _ _).symm ≪≫ (bp _ _).symm),
      Quot.ind fun X => qiso (bp _ _ ≪≫ (isoZeroBiprod (zeroIsZero C)).symm),
      Quot.ind fun X => qiso (bp _ _ ≪≫ (isoBiprodZero (zeroIsZero C)).symm),
      Quot.ind fun X => Quot.ind fun Y => qiso (bp _ _ ≪≫ biprod.braiding X Y ≪≫ (bp _ _).symm),
      fun r => Quot.ind fun X => Quot.ind fun Y => Quot.sound (A.act_biprod r X Y),
      fun r s => Quot.ind fun X => Quot.sound (A.add_act r s X),
      fun r s => Quot.ind fun X => Quot.sound (A.mul_act r s X),
      Quot.ind fun X => Quot.sound (A.one_act X),
      Quot.ind fun X => Quot.sound (A.zero_act X),
      Quot.ind fun X => Quot.ind fun Y h => ?_⟩, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have hz : IsZero (C.biprodObj X Y) := (congrArg (Quot.lift IsZero fun _ _ ⟨e⟩ =>
      propext (toIso e).isZero_iff) h).mpr (zeroIsZero C)
    obtain ⟨hx, hy⟩ := (biprod_isZero_iff X Y).1 (hz.of_iso (bp X Y).symm)
    exact ⟨qiso (hx.iso (zeroIsZero C)), qiso (hy.iso (zeroIsZero C))⟩

end
