import OMAStatements.S_mo_177594
import Mathlib

-- Credit: @pankajarm

namespace OMA.P177594

open CategoryTheory MonoidalCategory

open scoped ComonObj

section Generic
variable {D : Type} [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D]

def pfst (X Y : D) [ComonObj Y] : X ⊗ Y ⟶ X := X ◁ ε[Y] ≫ (ρ_ X).hom
def psnd (X Y : D) [ComonObj X] : X ⊗ Y ⟶ Y := ε[X] ▷ Y ≫ (λ_ Y).hom

lemma unit_aux (A B : D) :
    ((ρ_ A).inv ⊗ₘ (λ_ B).inv) ≫ tensorμ A (𝟙_ D) (𝟙_ D) B ≫ ((ρ_ A).hom ⊗ₘ (λ_ B).hom) = 𝟙 _ := by
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

lemma prod_id (A B : D) [ComonObj A] [ComonObj B] :
    Δ[A ⊗ B] ≫ (pfst A B ⊗ₘ psnd A B) = 𝟙 _ := by
  rw [Comon.tensorObj_comul]
  have h1 : pfst A B ⊗ₘ psnd A B = ((𝟙 A ⊗ₘ ε[B]) ⊗ₘ (ε[A] ⊗ₘ 𝟙 B)) ≫ ((ρ_ A).hom ⊗ₘ (λ_ B).hom) := by
    simp [pfst, psnd]
  have h2 := tensorμ_natural (𝟙 A) ε[A] ε[B] (𝟙 B)
  rw [h1, Category.assoc, ← Category.assoc (tensorμ A A B B), ← h2]
  simp only [← Category.assoc, tensorHom_comp_tensorHom]
  simp only [id_tensorHom, tensorHom_id, ComonObj.comul_counit, ComonObj.counit_comul, Category.assoc]
  exact unit_aux A B


lemma pfst_hom (A B : D) [ComonObj A] [ComonObj B] : IsComonHom (pfst A B) where
  hom_counit := by
    simp only [pfst, Category.assoc]
    rw [Comon.tensorObj_counit, ← MonoidalCategory.rightUnitor_naturality, MonoidalCategory.tensorHom_def', Category.assoc, unitors_equal]
  hom_comul := by
    rw [Comon.tensorObj_comul]
    have e1 : pfst A B ⊗ₘ pfst A B = ((𝟙 A ⊗ₘ ε[B]) ⊗ₘ (𝟙 A ⊗ₘ ε[B])) ≫ ((ρ_ A).hom ⊗ₘ (ρ_ A).hom) := by
      simp [pfst]
    have h2 := tensorμ_natural (𝟙 A) (𝟙 A) ε[B] ε[B]
    rw [e1, Category.assoc, ← Category.assoc (tensorμ A A B B), ← h2]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, ComonObj.counit_comul_hom]
    have h3 := tensor_right_unitality A A
    calc pfst A B ≫ Δ[A]
        = A ◁ ε[B] ≫ Δ[A] ▷ 𝟙_ D ≫ (ρ_ (A ⊗ A)).hom := by simp [pfst]
      _ = _ := by
        rw [h3]
        simp only [Category.assoc, MonoidalCategory.tensorHom_def, whisker_exchange_assoc, comp_whiskerRight, whiskerLeft_comp]
        simp

lemma psnd_hom (A B : D) [ComonObj A] [ComonObj B] : IsComonHom (psnd A B) where
  hom_counit := by
    simp only [psnd, Category.assoc]
    rw [Comon.tensorObj_counit, ← MonoidalCategory.leftUnitor_naturality, MonoidalCategory.tensorHom_def, Category.assoc, unitors_equal]
  hom_comul := by
    rw [Comon.tensorObj_comul]
    have e1 : psnd A B ⊗ₘ psnd A B = ((ε[A] ⊗ₘ 𝟙 B) ⊗ₘ (ε[A] ⊗ₘ 𝟙 B)) ≫ ((λ_ B).hom ⊗ₘ (λ_ B).hom) := by
      simp [psnd]
    have h2 := tensorμ_natural ε[A] ε[A] (𝟙 B) (𝟙 B)
    rw [e1, Category.assoc, ← Category.assoc (tensorμ A A B B), ← h2]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, ComonObj.counit_comul_hom]
    have h3 := tensor_left_unitality B B
    calc psnd A B ≫ Δ[B]
        = ε[A] ▷ B ≫ 𝟙_ D ◁ Δ[B] ≫ (λ_ (B ⊗ B)).hom := by simp [psnd]
      _ = _ := by
        rw [h3]
        simp only [Category.assoc, MonoidalCategory.tensorHom_def, whisker_exchange_assoc, comp_whiskerRight, whiskerLeft_comp]
        simp

lemma tensor_hom {A B X Y : D} [ComonObj A] [ComonObj B] [ComonObj X] [ComonObj Y]
    (f : A ⟶ X) (g : B ⟶ Y) [IsComonHom f] [IsComonHom g] : IsComonHom (f ⊗ₘ g) := by
  let F : Comon.mk A ⟶ Comon.mk X := ⟨f⟩
  let G : Comon.mk B ⟶ Comon.mk Y := ⟨g⟩
  have h : IsComonHom (F ⊗ₘ G).hom := inferInstance
  have e : (F ⊗ₘ G).hom = f ⊗ₘ g := by simp [F, G]; rfl
  rw [e] at h
  exact h

lemma comul_hom (X : D) [ComonObj X] [IsCommComonObj X] : IsComonHom (Δ[X]) where
  hom_counit := by
    simp [unitors_equal]
  hom_comul := by
    have K : Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) = Δ[X] ≫ X ◁ (Δ[X] ≫ X ◁ Δ[X]) ≫ (α_ X X (X ⊗ X)).inv := by
      rw [MonoidalCategory.tensorHom_def, ComonObj.comul_assoc_flip_assoc,
        ← associator_inv_naturality_right, whiskerLeft_comp_assoc]
    have inner : Δ[X] ≫ X ◁ Δ[X] ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom
        = Δ[X] ≫ X ◁ Δ[X] := by
      rw [← ComonObj.comul_assoc_flip_assoc, ← comp_whiskerRight_assoc, IsCommComonObj.comul_comm,
        ComonObj.comul_assoc]
    rw [Comon.tensorObj_comul, ← Category.assoc, K]
    simp only [tensorμ, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    simp only [Category.assoc, inner]


lemma lift_fst' {X A B : D} [ComonObj X] [ComonObj A] [ComonObj B] (f : X ⟶ A) (g : X ⟶ B)
    [IsComonHom g] : (Δ[X] ≫ (f ⊗ₘ g)) ≫ pfst A B = f := by
  simp only [pfst, Category.assoc]
  rw [← Category.assoc (f ⊗ₘ g), ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    IsComonHom.hom_counit, ComonObj.comul_counit_hom_assoc, Iso.inv_hom_id, Category.comp_id]

lemma lift_snd' {X A B : D} [ComonObj X] [ComonObj A] [ComonObj B] (f : X ⟶ A) (g : X ⟶ B)
    [IsComonHom f] : (Δ[X] ≫ (f ⊗ₘ g)) ≫ psnd A B = g := by
  simp only [psnd, Category.assoc]
  rw [← Category.assoc (f ⊗ₘ g), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    IsComonHom.hom_counit, ComonObj.counit_comul_hom_assoc, Iso.inv_hom_id, Category.comp_id]

lemma lift_uniq' {X A B : D} [ComonObj X] [ComonObj A] [ComonObj B] (h : X ⟶ A ⊗ B)
    [IsComonHom h] : h = Δ[X] ≫ ((h ≫ pfst A B) ⊗ₘ (h ≫ psnd A B)) := by
  rw [← tensorHom_comp_tensorHom, ← Category.assoc, ← IsComonHom.hom_comul, Category.assoc,
    prod_id, Category.comp_id]

end Generic


section Bridge
open OMA.S_mo_177594 (SymMonCat)

abbrev W (C : SymMonCat) : Type := C.Obj

instance catW (C : SymMonCat) : Category.{0} (W C) where
  Hom X Y := C.Hom X Y
  id X := C.id X
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc f g h := C.assoc f g h

instance structW (C : SymMonCat) : MonoidalCategoryStruct (W C) where
  tensorObj X Y := C.tensorObj X Y
  whiskerLeft X _ _ f := C.tensorHom (C.id X) f
  whiskerRight f Y := C.tensorHom f (C.id Y)
  tensorHom f g := C.tensorHom f g
  tensorUnit := C.unit
  associator X Y Z := ⟨C.assocIso X Y Z, C.assocInv X Y Z, C.assoc_inv_right X Y Z, C.assoc_inv_left X Y Z⟩
  leftUnitor X := ⟨C.leftUnitor X, C.leftUnitorInv X, C.leftUnitor_inv_right X, C.leftUnitor_inv_left X⟩
  rightUnitor X := ⟨C.rightUnitor X, C.rightUnitorInv X, C.rightUnitor_inv_right X, C.rightUnitor_inv_left X⟩

instance monW (C : SymMonCat) : MonoidalCategory (W C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => C.tensor_id X Y)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (C.tensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f g h => C.assoc_nat f g h)
    (leftUnitor_naturality := fun f => C.leftUnitor_nat f)
    (rightUnitor_naturality := fun f => C.rightUnitor_nat f)
    (pentagon := fun A B C' D' => C.pentagon A B C' D')
    (triangle := fun A B => C.triangle A B)

def braidIso (C : SymMonCat) (X Y : W C) : X ⊗ Y ≅ Y ⊗ X :=
  ⟨C.braid X Y, C.braid Y X, C.braid_inv X Y, C.braid_inv Y X⟩

lemma hexW (C : SymMonCat) (X Y Z : W C) :
    (α_ X Y Z).hom ≫ (braidIso C X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidIso C X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidIso C X Z).hom) :=
  C.hexagon X Y Z

instance braidW (C : SymMonCat) : BraidedCategory (W C) where
  braiding := braidIso C
  braiding_naturality_right X _ _ f := C.braid_nat (C.id X) f
  braiding_naturality_left f Z := C.braid_nat f (C.id Z)
  hexagon_forward := hexW C
  hexagon_reverse X Y Z := by
    have h := hexW C Z X Y
    have e : (α_ Z X Y ≪≫ braidIso C Z (X ⊗ Y) ≪≫ α_ X Y Z) =
        (whiskerRightIso (braidIso C Z X) Y ≪≫ α_ X Z Y ≪≫ whiskerLeftIso X (braidIso C Z Y)) :=
      Iso.ext (by simpa using h)
    have e2 := congrArg Iso.inv e
    simp at e2
    exact e2

instance symW (C : SymMonCat) : SymmetricCategory (W C) where
  symmetry X Y := C.braid_inv X Y

end Bridge

section Fox
open OMA.S_mo_177594 (SymMonCat CComonObj CComonHom ccomonCat IsCartesian HasTerminal
  HasBinaryProducts TerminalObj TerminalAt BinaryProd ProdConeAt)

variable {C : SymMonCat}

instance instOf (A : CComonObj C) : ComonObj (A.obj : W C) where
  counit := A.counit
  comul := A.comult
  counit_comul := by
    have h : A.comult ≫ ((A.counit ▷ (A.obj : W C)) ≫ (λ_ (A.obj : W C)).hom) = 𝟙 _ := A.counit_left
    rw [← Category.assoc] at h
    exact (Iso.comp_hom_eq_id _).1 h
  comul_counit := by
    have h : A.comult ≫ (((A.obj : W C) ◁ A.counit) ≫ (ρ_ (A.obj : W C)).hom) = 𝟙 _ := A.counit_right
    rw [← Category.assoc] at h
    exact (Iso.comp_hom_eq_id _).1 h
  comul_assoc := A.coassoc.symm

instance commOf (A : CComonObj C) : IsCommComonObj (A.obj : W C) where
  comul_comm := A.cocomm

instance homOf {A B : CComonObj C} (f : CComonHom A B) :
    IsComonHom (M := (A.obj : W C)) (f.hom : (A.obj : W C) ⟶ B.obj) where
  hom_counit := f.hom_counit
  hom_comul := f.hom_comult

lemma homExt {A B : CComonObj C} {f g : CComonHom A B} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

abbrev wh {X Y : C.Obj} (f : C.Hom X Y) : (X : W C) ⟶ Y := f

def ofInst (X : W C) [ComonObj X] [IsCommComonObj X] : CComonObj C where
  obj := X
  comult := Δ[X]
  counit := ε[X]
  coassoc := (ComonObj.comul_assoc X).symm
  counit_left := by
    show Δ[X] ≫ ((ε[X] ▷ X) ≫ (λ_ X).hom) = 𝟙 _
    rw [ComonObj.counit_comul_assoc, Iso.inv_hom_id]
  counit_right := by
    show Δ[X] ≫ ((X ◁ ε[X]) ≫ (ρ_ X).hom) = 𝟙 _
    rw [ComonObj.comul_counit_assoc, Iso.inv_hom_id]
  cocomm := IsCommComonObj.comul_comm X

def unitObj (C : SymMonCat) : CComonObj C where
  obj := C.unit
  comult := C.leftUnitorInv C.unit
  counit := C.id C.unit
  coassoc := by
    show (λ_ (𝟙_ (W C))).inv ≫ ((λ_ (𝟙_ (W C))).inv ▷ 𝟙_ (W C) ≫ (α_ _ _ _).hom) =
      (λ_ (𝟙_ (W C))).inv ≫ (𝟙_ (W C) ◁ (λ_ (𝟙_ (W C))).inv)
    monoidal
  counit_left := by
    show (λ_ (𝟙_ (W C))).inv ≫ ((𝟙 (𝟙_ (W C)) ▷ 𝟙_ (W C)) ≫ (λ_ (𝟙_ (W C))).hom) = 𝟙 _
    simp
  counit_right := by
    show (λ_ (𝟙_ (W C))).inv ≫ ((𝟙_ (W C) ◁ 𝟙 (𝟙_ (W C))) ≫ (ρ_ (𝟙_ (W C))).hom) = 𝟙 _
    simp only [id_whiskerLeft, Category.id_comp]
    rw [← unitors_equal]
    simp
  cocomm := by
    show (λ_ (𝟙_ (W C))).inv ≫ (β_ (𝟙_ (W C)) (𝟙_ (W C))).hom = (λ_ (𝟙_ (W C))).inv
    simp [unitors_inv_equal]

def prodObj (A B : CComonObj C) : CComonObj C := ofInst ((A.obj : W C) ⊗ (B.obj : W C))

theorem fox : IsCartesian (ccomonCat C) := by
  refine ⟨⟨⟨unitObj C, ?_⟩⟩, fun (A B : CComonObj C) => ⟨?_⟩⟩
  · refine ⟨fun (X : CComonObj C) => ⟨X.counit, ?_, ?_⟩, fun {X : CComonObj C} (f g : CComonHom X (unitObj C)) => ?_⟩
    · show ε[(X.obj : W C)] ≫ (λ_ (𝟙_ (W C))).inv = Δ[(X.obj : W C)] ≫ (ε[(X.obj : W C)] ⊗ₘ ε[(X.obj : W C)])
      rw [ComonObj.counit_comul_hom]
    · exact C.comp_id _
    · apply homExt
      have hf : f.hom = X.counit := by
        have := f.hom_counit
        exact (C.comp_id _).symm.trans this
      have hg : g.hom = X.counit := by
        have := g.hom_counit
        exact (C.comp_id _).symm.trans this
      exact hf.trans hg.symm
  · refine ⟨prodObj A B, ⟨pfst (A.obj : W C) (B.obj : W C), (pfst_hom (A.obj : W C) (B.obj : W C)).hom_comul, (pfst_hom (A.obj : W C) (B.obj : W C)).hom_counit⟩,
      ⟨psnd (A.obj : W C) (B.obj : W C), (psnd_hom (A.obj : W C) (B.obj : W C)).hom_comul, (psnd_hom (A.obj : W C) (B.obj : W C)).hom_counit⟩, ?_⟩
    have liftInst : ∀ {X : CComonObj C} (f : CComonHom X A) (g : CComonHom X B),
        IsComonHom (Δ[(X.obj : W C)] ≫ ((f.hom : (X.obj : W C) ⟶ A.obj) ⊗ₘ (g.hom : (X.obj : W C) ⟶ B.obj))) := by
      intro X f g
      have := comul_hom (X.obj : W C)
      have := tensor_hom (wh f.hom) (wh g.hom)
      infer_instance
    refine ⟨fun {X : CComonObj C} (f : CComonHom X A) (g : CComonHom X B) => ⟨Δ[(X.obj : W C)] ≫ ((f.hom : (X.obj : W C) ⟶ A.obj) ⊗ₘ g.hom),
      (liftInst f g).hom_comul, (liftInst f g).hom_counit⟩, ?_, ?_, ?_⟩
    · intro (X : CComonObj C) (f : CComonHom X A) (g : CComonHom X B)
      exact homExt (lift_fst' (wh f.hom) (wh g.hom))
    · intro (X : CComonObj C) (f : CComonHom X A) (g : CComonHom X B)
      exact homExt (lift_snd' (wh f.hom) (wh g.hom))
    · intro (X : CComonObj C) (f : CComonHom X A) (g : CComonHom X B) (h : CComonHom X (prodObj A B)) hf hg
      apply homExt
      have hf' : wh h.hom ≫ pfst (A.obj : W C) (B.obj : W C) = wh f.hom := congrArg CComonHom.hom hf
      have hg' : wh h.hom ≫ psnd (A.obj : W C) (B.obj : W C) = wh g.hom := congrArg CComonHom.hom hg
      have : IsComonHom (M := (X.obj : W C)) (N := ((A.obj : W C) ⊗ (B.obj : W C)))
          (wh h.hom) := ⟨h.hom_counit, h.hom_comult⟩
      have := lift_uniq' (wh h.hom)
      erw [hf', hg'] at this
      exact this

end Fox

end OMA.P177594

namespace OMA.Q177594

open OMA.S_mo_177594

lemma coalgHomExt {C : SmallCat} {G : Comonad C} {A B : CoalgObj G} {f g : CoalgHom A B}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def idCoalgIso (C : SmallCat) : CatIso (coalgCat (idComonad C)) C where
  objEquiv :=
    { toFun := fun A => A.obj
      invFun := fun X => ⟨X, C.id X, C.id_comp _, rfl⟩
      left_inv := by
        intro A
        rcases A with ⟨X, c, h1, h2⟩
        have : c = C.id X := (C.comp_id c).symm.trans h1
        subst this
        rfl
      right_inv := fun _ => rfl }
  homEquiv := fun A B =>
    { toFun := fun f => f.hom
      invFun := fun g => ⟨g, by
        have hA : A.coalg = C.id A.obj := (C.comp_id _).symm.trans A.coalg_counit
        have hB : B.coalg = C.id B.obj := (C.comp_id _).symm.trans B.coalg_counit
        show C.comp g B.coalg = C.comp A.coalg g
        rw [hA, hB]
        exact (C.comp_id _).trans (C.id_comp _).symm⟩
      left_inv := fun f => coalgHomExt rfl
      right_inv := fun _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def discObj (b : Bool) : CoalgObj (idComonad disc2Cat) := ⟨b, ⟨rfl⟩, rfl, rfl⟩

lemma disc_noTerm : ¬ HasTerminal (coalgCat (idComonad disc2Cat)) := by
  rintro ⟨T⟩
  have h := (T.isTerminal.fromObj (discObj (!T.obj.obj))).hom.down
  revert h
  cases T.obj.obj <;> simp [discObj]

lemma disc_noProd : ¬ HasBinaryProducts (coalgCat (idComonad disc2Cat)) := by
  intro h
  obtain ⟨P⟩ := h (discObj false) (discObj true)
  have h1 := P.fst.hom.down
  have h2 := P.snd.hom.down
  simp [discObj] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

def setIso (S : Type) : SetCoalgSliceIso S where
  objEquiv :=
    { toFun := fun A => ⟨A.carrier, fun x => (A.coalg x).2⟩
      invFun := fun X => ⟨X.carrier, fun x => (x, X.proj x), fun _ => rfl, fun _ => rfl⟩
      left_inv := by
        intro A
        rcases A with ⟨c, f, h1, h2⟩
        have : (fun x => (x, (f x).2)) = f := funext fun x => Prod.ext (h1 x).symm rfl
        simp only [this]
      right_inv := fun _ => rfl }
  homEquiv := fun A B =>
    { toFun := fun f => ⟨f.toFun, fun x => congrArg Prod.snd (f.comm x)⟩
      invFun := fun g => ⟨g.toFun, fun x => Prod.ext
        (by rw [B.coalg_counit, A.coalg_counit]) (g.comm x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def boolA : CComonObj boolGroupMonCat :=
  ⟨false, (true : Bool), (true : Bool), rfl, rfl, rfl, rfl⟩
def boolB : CComonObj boolGroupMonCat :=
  ⟨true, (true : Bool), (true : Bool), rfl, rfl, rfl, rfl⟩

lemma part4b : (∃ (A B : CComonObj boolGroupMonCat), A ≠ B ∧
        (∃ h : CComonHom A B, h.hom = true) ∧
        (∀ h : CComonHom A B, h.hom ≠ false)) := by
  refine ⟨boolA, boolB, fun h => Bool.noConfusion (congrArg CComonObj.obj h), ⟨⟨(true : Bool), rfl, rfl⟩, rfl⟩, ?_⟩
  intro h hf
  have := h.hom_counit
  rw [hf] at this
  exact Bool.noConfusion this

lemma part4c : ∃ (X Y : SetSliceObj (Fin 2)),
        Nonempty X.carrier ∧ Nonempty Y.carrier ∧ (SetSliceHom X Y → False) :=
  ⟨⟨Unit, fun _ => 0⟩, ⟨Unit, fun _ => 1⟩, ⟨()⟩, ⟨()⟩, fun h => by
    have h1 : (1 : Fin 2) = 0 := h.comm ()
    exact absurd h1 (by decide)⟩

section Part3
variable {C : SmallCat} (G : Comonad C)

def eps (X : C.Obj) : C.Hom (G.F.obj X) X := G.counit.app X
def del (X : C.Obj) : C.Hom (G.F.obj X) (G.F.obj (G.F.obj X)) := G.comult.app X

lemma counit_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (G.F.map f) (eps G Y) = C.comp (eps G X) f :=
  G.counit.naturality f

lemma comult_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (G.F.map f) (del G Y) = C.comp (del G X) (G.F.map (G.F.map f)) :=
  G.comult.naturality f

lemma cc {G : Comonad C} (A : CoalgObj G) : C.comp A.coalg (eps G A.obj) = C.id A.obj := A.coalg_counit
lemma ca {G : Comonad C} (A : CoalgObj G) : C.comp A.coalg (G.F.map A.coalg) = C.comp A.coalg (del G A.obj) :=
  A.coalg_coassoc

theorem coalg_terminal (hT : HasTerminal C) (hG : PreservesTerminal G.F) :
    HasTerminal (coalgCat G) := by
  obtain ⟨T⟩ := hT
  obtain ⟨t⟩ := hG T
  obtain ⟨tt⟩ := hG ⟨G.F.obj T.obj, t⟩
  let c : C.Hom T.obj (G.F.obj T.obj) := t.fromObj T.obj
  let TC : CoalgObj G := ⟨T.obj, c, T.isTerminal.uniq _ _, tt.uniq _ _⟩
  refine ⟨⟨TC, fun (X : CoalgObj G) => ⟨T.isTerminal.fromObj X.obj, t.uniq _ _⟩,
    fun {X : CoalgObj G} (f g : CoalgHom X TC) => coalgHomExt (T.isTerminal.uniq _ _)⟩⟩

theorem coalg_prod (hP : HasBinaryProducts C) (hG : PreservesBinaryProducts G.F) :
    HasBinaryProducts (coalgCat G) := by
  intro (A : CoalgObj G) (B : CoalgObj G)
  obtain ⟨P⟩ := hP A.obj B.obj
  obtain ⟨gp⟩ := hG P
  obtain ⟨ggp⟩ := hG ⟨G.F.obj P.obj, G.F.map P.fst, G.F.map P.snd, gp⟩
  let c : C.Hom P.obj (G.F.obj P.obj) := gp.lift (C.comp P.fst A.coalg) (C.comp P.snd B.coalg)
  have cf : C.comp c (G.F.map P.fst) = C.comp P.fst A.coalg := gp.lift_fst _ _
  have cs : C.comp c (G.F.map P.snd) = C.comp P.snd B.coalg := gp.lift_snd _ _
  have hcounit : C.comp c (eps G P.obj) = C.id P.obj := by
    have e1 : C.comp (C.comp c (eps G P.obj)) P.fst = P.fst := by
      rw [C.assoc, ← counit_nat, ← C.assoc, cf, C.assoc, cc A, C.comp_id]
    have e2 : C.comp (C.comp c (eps G P.obj)) P.snd = P.snd := by
      rw [C.assoc, ← counit_nat, ← C.assoc, cs, C.assoc, cc B, C.comp_id]
    rw [P.isProd.lift_uniq _ _ _ e1 e2, P.isProd.lift_uniq P.fst P.snd (C.id P.obj)
      (C.id_comp _) (C.id_comp _)]
  have hcoassoc : C.comp c (G.F.map c) = C.comp c (del G P.obj) := by
    have e1 : C.comp (C.comp c (G.F.map c)) (G.F.map (G.F.map P.fst)) =
        C.comp P.fst (C.comp A.coalg (G.F.map A.coalg)) := by
      rw [C.assoc, ← G.F.map_comp, cf, G.F.map_comp, ← C.assoc, cf, C.assoc]
    have e2 : C.comp (C.comp c (G.F.map c)) (G.F.map (G.F.map P.snd)) =
        C.comp P.snd (C.comp B.coalg (G.F.map B.coalg)) := by
      rw [C.assoc, ← G.F.map_comp, cs, G.F.map_comp, ← C.assoc, cs, C.assoc]
    have e3 : C.comp (C.comp c (del G P.obj)) (G.F.map (G.F.map P.fst)) =
        C.comp P.fst (C.comp A.coalg (G.F.map A.coalg)) := by
      rw [C.assoc, ← comult_nat, ← C.assoc, cf, C.assoc, ca A]
    have e4 : C.comp (C.comp c (del G P.obj)) (G.F.map (G.F.map P.snd)) =
        C.comp P.snd (C.comp B.coalg (G.F.map B.coalg)) := by
      rw [C.assoc, ← comult_nat, ← C.assoc, cs, C.assoc, ca B]
    rw [ggp.lift_uniq _ _ _ e1 e2, ggp.lift_uniq _ _ _ e3 e4]
  let PC : CoalgObj G := ⟨P.obj, c, hcounit, hcoassoc⟩
  refine ⟨⟨PC, ⟨P.fst, cf.symm⟩, ⟨P.snd, cs.symm⟩, ?_⟩⟩
  have liftComm : ∀ {X : CoalgObj G} (f : CoalgHom X A) (g : CoalgHom X B),
      C.comp (P.isProd.lift f.hom g.hom) c = C.comp X.coalg (G.F.map (P.isProd.lift f.hom g.hom)) := by
    intro X f g
    have e1 : C.comp (C.comp (P.isProd.lift f.hom g.hom) c) (G.F.map P.fst) =
        C.comp X.coalg (G.F.map f.hom) := by
      rw [C.assoc, cf, ← C.assoc, P.isProd.lift_fst, f.comm]
    have e2 : C.comp (C.comp (P.isProd.lift f.hom g.hom) c) (G.F.map P.snd) =
        C.comp X.coalg (G.F.map g.hom) := by
      rw [C.assoc, cs, ← C.assoc, P.isProd.lift_snd, g.comm]
    have e3 : C.comp (C.comp X.coalg (G.F.map (P.isProd.lift f.hom g.hom))) (G.F.map P.fst) =
        C.comp X.coalg (G.F.map f.hom) := by
      rw [C.assoc, ← G.F.map_comp, P.isProd.lift_fst]
    have e4 : C.comp (C.comp X.coalg (G.F.map (P.isProd.lift f.hom g.hom))) (G.F.map P.snd) =
        C.comp X.coalg (G.F.map g.hom) := by
      rw [C.assoc, ← G.F.map_comp, P.isProd.lift_snd]
    rw [gp.lift_uniq _ _ _ e1 e2, gp.lift_uniq _ _ _ e3 e4]
  refine ⟨fun {X : CoalgObj G} (f : CoalgHom X A) (g : CoalgHom X B) =>
    ⟨P.isProd.lift f.hom g.hom, liftComm f g⟩, ?_, ?_, ?_⟩
  · intro (X : CoalgObj G) (f : CoalgHom X A) (g : CoalgHom X B)
    exact coalgHomExt (P.isProd.lift_fst f.hom g.hom)
  · intro (X : CoalgObj G) (f : CoalgHom X A) (g : CoalgHom X B)
    exact coalgHomExt (P.isProd.lift_snd f.hom g.hom)
  · intro (X : CoalgObj G) (f : CoalgHom X A) (g : CoalgHom X B) (h : CoalgHom X PC) hf hg
    exact coalgHomExt (P.isProd.lift_uniq f.hom g.hom h.hom
      (congrArg CoalgHom.hom hf) (congrArg CoalgHom.hom hg))

end Part3

end OMA.Q177594

theorem OMA.solution : type_of% @OMA.S_mo_177594.main :=
  ⟨fun _ => OMA.P177594.fox,
   ⟨fun C => ⟨OMA.Q177594.idCoalgIso C⟩, OMA.Q177594.disc_noTerm, OMA.Q177594.disc_noProd⟩,
   fun _ G hC hG => ⟨OMA.Q177594.coalg_terminal G hC.1 hG.1, OMA.Q177594.coalg_prod G hC.2 hG.2⟩,
   ⟨fun S => ⟨OMA.Q177594.setIso S⟩, ⟨(true : Bool), (false : Bool), fun h => Bool.noConfusion h⟩,
    OMA.Q177594.part4b, OMA.Q177594.part4c⟩⟩
