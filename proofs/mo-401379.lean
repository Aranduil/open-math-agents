import OMAStatements.S_mo_401379
import Mathlib
-- Credit: @pankajarm
namespace OMA.X401379
open OMA.S_mo_401379

inductive Tr : Type
  | leaf : Tr
  | node : Tr → Tr → Tr

def wCat : MonoidalCat where
  Obj := Tr
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun f g => f && g
  id_comp := by intro X Y f; cases f <;> rfl
  comp_id := by intro X Y f; cases f <;> rfl
  comp_assoc := by intro W X Y Z f g h; cases f <;> cases g <;> cases h <;> rfl
  tensorObj := Tr.node
  tensorHom := fun f g => f && g
  tensor_id := fun _ _ => rfl
  tensor_comp := by
    intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ g₁ f₂ g₂; cases f₁ <;> cases g₁ <;> cases f₂ <;> cases g₂ <;> rfl
  unit := Tr.leaf
  assoc := fun _ _ _ => ⟨true, true, rfl, rfl⟩
  assoc_nat := by intro X₁ Y₁ X₂ Y₂ X₃ Y₃ f g h; cases f <;> cases g <;> cases h <;> rfl
  leftUnitor := fun _ => ⟨true, true, rfl, rfl⟩
  leftUnitor_nat := by intro X Y f; cases f <;> rfl
  rightUnitor := fun _ => ⟨true, true, rfl, rfl⟩
  rightUnitor_nat := by intro X Y f; cases f <;> rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

def wObj : MonComonObj wCat where
  carrier := Tr.leaf
  mul := true
  one := true
  mul_assoc := rfl
  one_mul := rfl
  mul_one := rfl
  comul := true
  counit := true
  comul_coassoc := rfl
  counit_comul := rfl
  comul_counit := rfl

theorem part3 : ∃ (C : MonoidalCat) (A : MonComonObj C),
      C.tensorObj (C.tensorObj A.carrier A.carrier) A.carrier ≠
        C.tensorObj A.carrier (C.tensorObj A.carrier A.carrier) ∧
      (∃ f g : C.Hom A.carrier A.carrier, f ≠ g) ∧
      SatisfiesFrobeniusLaw A :=
  ⟨wCat, wObj, fun h => Tr.noConfusion h (fun h1 _ => Tr.noConfusion h1),
    ⟨true, false, Bool.noConfusion⟩, rfl, rfl⟩

end OMA.X401379

namespace OMA.X401379
open OMA.S_mo_401379

theorem reassoc {C : SmallCat} {W X Y Z : C.Obj} {f : C.Hom W X} {g : C.Hom X Y}
    {h : C.Hom W X} {k : C.Hom X Y} (e : C.comp f g = C.comp h k) (r : C.Hom Y Z) :
    C.comp f (C.comp g r) = C.comp h (C.comp k r) := by
  rw [← C.comp_assoc, e, C.comp_assoc]

theorem reassoc' {C : SmallCat} {W X X' Y Z : C.Obj} {f : C.Hom W X} {g : C.Hom X Y}
    {h : C.Hom W X'} {k : C.Hom X' Y} (e : C.comp f g = C.comp h k) (r : C.Hom Y Z) :
    C.comp f (C.comp g r) = C.comp h (C.comp k r) := by
  rw [← C.comp_assoc, e, C.comp_assoc]

theorem iso_cancel_left {C : SmallCat} {X Y Z : C.Obj} (i : Iso (C := C) X Y)
    {f g : C.Hom Y Z} (h : C.comp i.hom f = C.comp i.hom g) : f = g := by
  have := congrArg (C.comp i.inv) h
  rw [← C.comp_assoc, ← C.comp_assoc, i.inv_hom_id, C.id_comp, C.id_comp] at this
  exact this

theorem iso_cancel_right {C : SmallCat} {X Y Z : C.Obj} (i : Iso (C := C) Y Z)
    {f g : C.Hom X Y} (h : C.comp f i.hom = C.comp g i.hom) : f = g := by
  have := congrArg (fun t => C.comp t i.inv) h
  simp only [C.comp_assoc, i.hom_inv_id, C.comp_id] at this
  exact this

theorem faithful_of_equiv {C D : MonoidalCat} (E : StrongMonoidalEquiv C D) {X Y : C.Obj}
    {f g : C.Hom X Y} (h : E.toFun.map f = E.toFun.map g) : f = g := by
  have h1 := E.unitIso.naturality f
  have h2 := E.unitIso.naturality g
  apply iso_cancel_right (E.unitIso.app Y)
  refine h1.trans (Eq.trans ?_ h2.symm)
  show C.comp _ (E.invFun.map (E.toFun.map f)) = C.comp _ (E.invFun.map (E.toFun.map g))
  rw [h]

theorem tens_id_comp (D : MonoidalCat) {X Y₁ Y₂ Y₃ : D.Obj} (f : D.Hom Y₁ Y₂) (g : D.Hom Y₂ Y₃) :
    D.tensorHom (D.id X) (D.comp f g) = D.comp (D.tensorHom (D.id X) f) (D.tensorHom (D.id X) g) := by
  rw [← D.tensor_comp, D.id_comp]

theorem comp_tens_id (D : MonoidalCat) {X Y₁ Y₂ Y₃ : D.Obj} (f : D.Hom Y₁ Y₂) (g : D.Hom Y₂ Y₃) :
    D.tensorHom (D.comp f g) (D.id X) = D.comp (D.tensorHom f (D.id X)) (D.tensorHom g (D.id X)) := by
  rw [← D.tensor_comp, D.id_comp]

section
variable {C D : MonoidalCat} (F : StrongMonoidalFunctor C D) (A : MonComonObj C)

theorem intertwineR :
    D.comp (F.mu A.carrier A.carrier).hom (F.map (C.comp A.mul A.comul)) =
    D.comp (D.comp (mapMonComon F A).mul (mapMonComon F A).comul) (F.mu A.carrier A.carrier).hom := by
  simp only [mapMonComon, D.comp_assoc, F.map_comp, Iso.inv_hom_id, D.comp_id]

theorem intertwineL1 :
    D.comp (F.mu A.carrier A.carrier).hom
      (F.map (C.comp (C.tensorHom (C.id A.carrier) A.comul)
        (C.comp (C.assoc A.carrier A.carrier A.carrier).inv (C.tensorHom A.mul (C.id A.carrier))))) =
    D.comp (D.comp (D.tensorHom (D.id (mapMonComon F A).carrier) (mapMonComon F A).comul)
      (D.comp (D.assoc (mapMonComon F A).carrier (mapMonComon F A).carrier
        (mapMonComon F A).carrier).inv
        (D.tensorHom (mapMonComon F A).mul (D.id (mapMonComon F A).carrier))))
      (F.mu A.carrier A.carrier).hom := by
  have s1 := F.mu_nat (C.id A.carrier) A.comul
  rw [F.map_id] at s1
  have s2 := F.mu_nat A.mul (C.id A.carrier)
  rw [F.map_id] at s2
  have s3 := F.assoc_coh A.carrier A.carrier A.carrier
  have hFα : D.comp (F.map (C.assoc A.carrier A.carrier A.carrier).hom)
      (F.map (C.assoc A.carrier A.carrier A.carrier).inv) = D.id _ := by
    rw [← F.map_comp, (C.assoc _ _ _).hom_inv_id, F.map_id]
  have s4 : D.comp (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom
      (F.map (C.assoc A.carrier A.carrier A.carrier).inv) =
      D.comp (D.tensorHom (D.id _) (F.mu A.carrier A.carrier).inv)
        (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).inv
          (D.comp (D.tensorHom (F.mu A.carrier A.carrier).hom (D.id _))
            (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).hom)) := by
    have key : D.comp (D.tensorHom (D.id (F.obj A.carrier)) (F.mu A.carrier A.carrier).inv)
        (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).inv
          (D.comp (D.tensorHom (F.mu A.carrier A.carrier).hom (D.id _))
            (D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).hom
              (F.map (C.assoc A.carrier A.carrier A.carrier).hom)))) =
        (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom := by
      rw [s3, ← D.comp_assoc (D.assoc _ _ _).inv, (D.assoc _ _ _).inv_hom_id, D.id_comp,
        ← D.comp_assoc, ← D.tensor_comp, D.id_comp, (F.mu _ _).inv_hom_id, D.tensor_id, D.id_comp]
    rw [← key]
    simp only [D.comp_assoc]
    rw [hFα, D.comp_id]
  simp only [mapMonComon, F.map_comp, tens_id_comp, comp_tens_id, D.comp_assoc]
  rw [reassoc' s1.symm, reassoc' s4]
  simp only [D.comp_assoc]
  rw [s2]
theorem intertwineL2 :
    D.comp (F.mu A.carrier A.carrier).hom
      (F.map (C.comp (C.tensorHom A.comul (C.id A.carrier))
        (C.comp (C.assoc A.carrier A.carrier A.carrier).hom (C.tensorHom (C.id A.carrier) A.mul)))) =
    D.comp (D.comp (D.tensorHom (mapMonComon F A).comul (D.id (mapMonComon F A).carrier))
      (D.comp (D.assoc (mapMonComon F A).carrier (mapMonComon F A).carrier
        (mapMonComon F A).carrier).hom
        (D.tensorHom (D.id (mapMonComon F A).carrier) (mapMonComon F A).mul)))
      (F.mu A.carrier A.carrier).hom := by
  have t1 := F.mu_nat A.comul (C.id A.carrier)
  rw [F.map_id] at t1
  have t2 := F.mu_nat (C.id A.carrier) A.mul
  rw [F.map_id] at t2
  have s3 := F.assoc_coh A.carrier A.carrier A.carrier
  have t4 : D.comp (F.mu (C.tensorObj A.carrier A.carrier) A.carrier).hom
      (F.map (C.assoc A.carrier A.carrier A.carrier).hom) =
      D.comp (D.tensorHom (F.mu A.carrier A.carrier).inv (D.id _))
        (D.comp (D.assoc (F.obj A.carrier) (F.obj A.carrier) (F.obj A.carrier)).hom
          (D.comp (D.tensorHom (D.id _) (F.mu A.carrier A.carrier).hom)
            (F.mu A.carrier (C.tensorObj A.carrier A.carrier)).hom)) := by
    rw [← s3, ← D.comp_assoc, ← D.tensor_comp, D.id_comp, (F.mu _ _).inv_hom_id, D.tensor_id,
      D.id_comp]
  simp only [mapMonComon, F.map_comp, tens_id_comp, comp_tens_id, D.comp_assoc]
  rw [reassoc' t1.symm, reassoc' t4]
  simp only [D.comp_assoc]
  rw [t2]
end

theorem transfer_iff {C D : MonoidalCat} (E : StrongMonoidalEquiv C D) {X : C.Obj}
    {P : D.Obj} (i : Iso (C := D.toSmallCat) P (E.toFun.obj X)) {L R : C.Hom X X}
    {L' R' : D.Hom P P}
    (hL : D.comp i.hom (E.toFun.map L) = D.comp L' i.hom)
    (hR : D.comp i.hom (E.toFun.map R) = D.comp R' i.hom) : L = R ↔ L' = R' := by
  constructor
  · intro h
    apply iso_cancel_right i
    rw [← hL, ← hR, h]
  · intro h
    apply faithful_of_equiv E
    apply iso_cancel_left i
    rw [hL, hR, h]

theorem part2 : ∀ {C D : MonoidalCat} (E : StrongMonoidalEquiv C D) (A : MonComonObj C),
      SatisfiesFrobeniusLaw A ↔ SatisfiesFrobeniusLaw (mapMonComon E.toFun A) := by
  intro C D E A
  unfold SatisfiesFrobeniusLaw
  rw [transfer_iff E _ (intertwineL1 E.toFun A) (intertwineR E.toFun A),
    transfer_iff E _ (intertwineL2 E.toFun A) (intertwineR E.toFun A)]
  exact Iff.rfl

end OMA.X401379

namespace OMA.X401379
open OMA.S_mo_401379

inductive Cd : Type
  | one : Cd
  | bool : Cd
  | prod : Cd → Cd → Cd

def Cd.El : Cd → Type
  | Cd.one => Unit
  | Cd.bool => Bool
  | Cd.prod a b => Cd.El a × Cd.El b

def skewTO (X Y : Cd) : Cd := Cd.prod X (Cd.prod Y Cd.bool)

def skewCat : LaxMonoidalCat where
  Obj := Cd
  Hom := fun X Y => Cd.El X → Cd.El Y
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  tensorObj := skewTO
  tensorHom := fun {_ Y₁ _ Y₂} f g p => ((f p.1, (g p.2.1, p.2.2)) : Cd.El Y₁ × (Cd.El Y₂ × Bool))
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unit := Cd.one
  assoc := fun X Y Z p =>
    ((p.1.1, ((p.1.2.1, p.2), p.1.2.2 && p.2.2)) :
      Cd.El X × ((Cd.El Y × (Cd.El Z × Bool)) × Bool))
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ p => p.2.1
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun X x => ((x, ((), true)) : Cd.El X × (Unit × Bool))
  rightUnitor_nat := fun _ => rfl
  pentagon := by
    intro W X Y Z
    funext p
    obtain ⟨⟨⟨w, x, b1⟩, y, b2⟩, z, b3⟩ := p
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  unit_left_assoc := fun _ _ => rfl
  unit_mid_assoc := fun _ _ => rfl
  unit_right_assoc := by
    intro X Y
    funext p
    obtain ⟨x, y, b⟩ := p
    cases b <;> rfl
  unit_coh := rfl

def skewObj : LaxMonComonObj skewCat where
  carrier := Cd.one
  mul := fun _ => ()
  one := fun _ => ()
  mul_assoc := rfl
  one_mul := rfl
  mul_one := rfl
  comul := fun _ => (((), ((), true)) : Unit × (Unit × Bool))
  counit := fun _ => ()
  comul_coassoc := rfl
  counit_comul := rfl
  comul_counit := rfl

theorem part4 : ∃ (L : LaxMonoidalCat) (A : LaxMonComonObj L),
      ¬ IsIso (C := L.toSmallCat) (L.assoc A.carrier A.carrier A.carrier) := by
  refine ⟨skewCat, skewObj, ?_⟩
  rintro ⟨g, hg, _⟩
  have h1 := congrFun hg ((((), ((), true)), ((), false)) : (Unit × (Unit × Bool)) × (Unit × Bool))
  have h2 := congrFun hg ((((), ((), false)), ((), false)) : (Unit × (Unit × Bool)) × (Unit × Bool))
  have h3 : (skewCat.assoc skewObj.carrier skewObj.carrier skewObj.carrier)
      ((((), ((), true)), ((), false)) : (Unit × (Unit × Bool)) × (Unit × Bool)) =
      (skewCat.assoc skewObj.carrier skewObj.carrier skewObj.carrier)
      ((((), ((), false)), ((), false)) : (Unit × (Unit × Bool)) × (Unit × Bool)) := rfl
  have h4 := h1.symm.trans ((congrArg g h3).trans h2)
  have := congrArg (fun p : (Unit × (Unit × Bool)) × (Unit × Bool) => p.1.2.2) h4
  exact Bool.noConfusion this

end OMA.X401379

namespace OMA.X401379
open OMA.S_mo_401379
open CategoryTheory

def MW (C : MonoidalCat) : Type := C.Obj

instance mwCat (C : MonoidalCat) : Category (MW C) where
  Hom X Y := C.Hom X Y
  id X := C.id X
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc f g h := C.comp_assoc f g h

def toMIso {C : MonoidalCat} {X Y : C.Obj} (i : Iso (C := C.toSmallCat) X Y) :
    @CategoryTheory.Iso (MW C) _ X Y where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

instance mwStruct (C : MonoidalCat) : MonoidalCategoryStruct (MW C) where
  tensorObj X Y := C.tensorObj X Y
  whiskerLeft X _ _ f := C.tensorHom (C.id X) f
  whiskerRight f Y := C.tensorHom f (C.id Y)
  tensorHom f g := C.tensorHom f g
  tensorUnit := C.unit
  associator X Y Z := toMIso (C.assoc X Y Z)
  leftUnitor X := toMIso (C.leftUnitor X)
  rightUnitor X := toMIso (C.rightUnitor X)

instance mwMon (C : MonoidalCat) : MonoidalCategory (MW C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => C.tensor_id X Y)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (C.tensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ => C.assoc_nat f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => C.leftUnitor_nat f)
    (rightUnitor_naturality := fun f => C.rightUnitor_nat f)
    (pentagon := fun W X Y Z => C.pentagon W X Y Z)
    (triangle := fun X Y => C.triangle X Y)

theorem kellyA (C : MonoidalCat) (X Y : C.Obj) :
    C.comp (C.assoc C.unit X Y).hom (C.leftUnitor (C.tensorObj X Y)).hom =
      C.tensorHom (C.leftUnitor X).hom (C.id Y) :=
  MonoidalCategory.leftUnitor_tensor_hom'' (C := MW C) X Y

theorem kellyB (C : MonoidalCat) (X Y : C.Obj) :
    C.comp (C.assoc X Y C.unit).hom (C.tensorHom (C.id X) (C.rightUnitor Y).hom) =
      (C.rightUnitor (C.tensorObj X Y)).hom :=
  (MonoidalCategory.rightUnitor_tensor_hom (C := MW C) X Y).symm

theorem kellyC (C : MonoidalCat) :
    (C.leftUnitor C.unit).hom = (C.rightUnitor C.unit).hom :=
  MonoidalCategory.unitors_equal (C := MW C)


section strict
variable (C : MonoidalCat)
open MonoidalCategory

abbrev evc : MW C → List (MW C) → MW C
  | X, [] => X
  | X, Y :: L => X ⊗ evc Y L

abbrev ev : List (MW C) → MW C
  | [] => 𝟙_ (MW C)
  | X :: L => evc C X L

def phc : (X : MW C) → (L M : List (MW C)) → (evc C X L ⊗ ev C M ≅ evc C X (L ++ M))
  | X, [], [] => ρ_ X
  | _, [], _ :: _ => Iso.refl _
  | X, Y :: L, M => α_ X (evc C Y L) (ev C M) ≪≫ whiskerLeftIso X (phc Y L M)

def ph : (L M : List (MW C)) → (ev C L ⊗ ev C M ≅ ev C (L ++ M))
  | [], M => λ_ (ev C M)
  | X :: L, M => phc C X L M

theorem eqc_cons (X Y : MW C) {L L' : List (MW C)} (h : L = L') :
    eqToHom (congrArg (evc C X) (congrArg (List.cons Y) h)) =
      X ◁ eqToHom (congrArg (evc C Y) h) := by
  subst h; simp only [eqToHom_refl, whiskerLeft_id]

theorem cohc (X : MW C) (L M N : List (MW C)) :
    (phc C X L M).hom ▷ ev C N ≫ (phc C X (L ++ M) N).hom ≫
        eqToHom (congrArg (evc C X) (List.append_assoc L M N)) =
      (α_ (evc C X L) (ev C M) (ev C N)).hom ≫ evc C X L ◁ (ph C M N).hom ≫
        (phc C X L (M ++ N)).hom := by
  match L, M with
  | [], [] =>
    show (ρ_ X).hom ▷ ev C N ≫ (phc C X [] N).hom ≫ 𝟙 _ =
      (α_ X (𝟙_ (MW C)) (ev C N)).hom ≫ X ◁ (λ_ (ev C N)).hom ≫ (phc C X [] N).hom
    rw [triangle_assoc, Category.comp_id]
  | [], Y :: M' =>
    show 𝟙 _ ▷ ev C N ≫ (phc C X (Y :: M') N).hom ≫ 𝟙 _ =
      (α_ X (evc C Y M') (ev C N)).hom ≫ X ◁ (phc C Y M' N).hom ≫ 𝟙 _
    simp only [id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl
  | Y :: L', M =>
    have ih := cohc Y L' M N
    show ((α_ X (evc C Y L') (ev C M)).hom ≫ X ◁ (phc C Y L' M).hom) ▷ ev C N ≫
        ((α_ X (evc C Y (L' ++ M)) (ev C N)).hom ≫ X ◁ (phc C Y (L' ++ M) N).hom) ≫
        eqToHom (congrArg (evc C X) (congrArg (List.cons Y) (List.append_assoc L' M N))) =
      (α_ (X ⊗ evc C Y L') (ev C M) (ev C N)).hom ≫ (X ⊗ evc C Y L') ◁ (ph C M N).hom ≫
        ((α_ X (evc C Y L') (ev C (M ++ N))).hom ≫ X ◁ (phc C Y L' (M ++ N)).hom)
    erw [eqc_cons C X Y (List.append_assoc L' M N)]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ih]
    simp only [whiskerLeft_comp, pentagon_assoc, associator_naturality_right_assoc]

theorem coh (L M N : List (MW C)) :
    (ph C L M).hom ▷ ev C N ≫ (ph C (L ++ M) N).hom ≫
        eqToHom (congrArg (ev C) (List.append_assoc L M N)) =
      (α_ (ev C L) (ev C M) (ev C N)).hom ≫ ev C L ◁ (ph C M N).hom ≫
        (ph C L (M ++ N)).hom := by
  match L with
  | [] =>
    show (λ_ (ev C M)).hom ▷ ev C N ≫ (ph C M N).hom ≫ 𝟙 _ =
      (α_ (𝟙_ (MW C)) (ev C M) (ev C N)).hom ≫ 𝟙_ (MW C) ◁ (ph C M N).hom ≫
        (λ_ (ev C (M ++ N))).hom
    rw [leftUnitor_naturality, leftUnitor_tensor_hom''_assoc, Category.comp_id]
    rfl
  | X :: L' => exact cohc C X L' M N

theorem runitc (X : MW C) (L : List (MW C)) :
    (phc C X L []).hom ≫ eqToHom (congrArg (evc C X) (List.append_nil L)) = (ρ_ (evc C X L)).hom := by
  match L with
  | [] =>
    show (ρ_ X).hom ≫ 𝟙 _ = _
    rw [Category.comp_id]
  | Y :: L' =>
    have ih := runitc Y L'
    show ((α_ X (evc C Y L') (𝟙_ (MW C))).hom ≫ X ◁ (phc C Y L' []).hom) ≫
        eqToHom (congrArg (evc C X) (congrArg (List.cons Y) (List.append_nil L'))) = _
    erw [eqc_cons C X Y (List.append_nil L')]
    rw [Category.assoc, ← whiskerLeft_comp, ih, rightUnitor_tensor_hom]

theorem runit (L : List (MW C)) :
    (ph C L []).hom ≫ eqToHom (congrArg (ev C) (List.append_nil L)) = (ρ_ (ev C L)).hom := by
  match L with
  | [] =>
    show (λ_ (𝟙_ (MW C))).hom ≫ 𝟙 _ = _
    rw [Category.comp_id, unitors_equal]
  | X :: L' => exact runitc C X L'

def tH {L₁ M₁ L₂ M₂ : List (MW C)} (f : ev C L₁ ⟶ ev C M₁) (g : ev C L₂ ⟶ ev C M₂) :
    ev C (L₁ ++ L₂) ⟶ ev C (M₁ ++ M₂) :=
  (ph C L₁ L₂).inv ≫ (f ⊗ₘ g) ≫ (ph C M₁ M₂).hom

def PhiI (L M N : List (MW C)) : (ev C L ⊗ ev C M) ⊗ ev C N ≅ ev C ((L ++ M) ++ N) :=
  whiskerRightIso (ph C L M) (ev C N) ≪≫ ph C (L ++ M) N

def PsiI (L M N : List (MW C)) : ev C L ⊗ (ev C M ⊗ ev C N) ≅ ev C (L ++ (M ++ N)) :=
  whiskerLeftIso (ev C L) (ph C M N) ≪≫ ph C L (M ++ N)

theorem keyPhi {L₁ M₁ L₂ M₂ L₃ M₃ : List (MW C)} (f : ev C L₁ ⟶ ev C M₁)
    (g : ev C L₂ ⟶ ev C M₂) (h : ev C L₃ ⟶ ev C M₃) :
    (PhiI C L₁ L₂ L₃).hom ≫ tH C (tH C f g) h = ((f ⊗ₘ g) ⊗ₘ h) ≫ (PhiI C M₁ M₂ M₃).hom := by
  simp only [PhiI, tH, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  simp only [Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id]

theorem keyPsi {L₁ M₁ L₂ M₂ L₃ M₃ : List (MW C)} (f : ev C L₁ ⟶ ev C M₁)
    (g : ev C L₂ ⟶ ev C M₂) (h : ev C L₃ ⟶ ev C M₃) :
    (PsiI C L₁ L₂ L₃).hom ≫ tH C f (tH C g h) = (f ⊗ₘ (g ⊗ₘ h)) ≫ (PsiI C M₁ M₂ M₃).hom := by
  simp only [PsiI, tH, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
  simp only [Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id]

theorem cohI (L M N : List (MW C)) :
    eqToHom (congrArg (ev C) (List.append_assoc L M N)) =
      (PhiI C L M N).inv ≫ (α_ (ev C L) (ev C M) (ev C N)).hom ≫ (PsiI C L M N).hom := by
  rw [Iso.eq_inv_comp]
  simp only [PhiI, PsiI, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  exact coh C L M N

theorem tH_assoc {L₁ M₁ L₂ M₂ L₃ M₃ : List (MW C)} (f : ev C L₁ ⟶ ev C M₁)
    (g : ev C L₂ ⟶ ev C M₂) (h : ev C L₃ ⟶ ev C M₃) :
    eqToHom (congrArg (ev C) (List.append_assoc L₁ L₂ L₃).symm) ≫ tH C (tH C f g) h ≫
      eqToHom (congrArg (ev C) (List.append_assoc M₁ M₂ M₃)) = tH C f (tH C g h) := by
  rw [eqToHom_comp_iff, cohI, cohI]
  simp only [Category.assoc]
  have k1 : tH C (tH C f g) h ≫ (PhiI C M₁ M₂ M₃).inv =
      (PhiI C L₁ L₂ L₃).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
    rw [Iso.comp_inv_eq, Category.assoc, ← keyPhi, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (tH C (tH C f g) h), k1, keyPsi]
  simp only [Category.assoc]
  rw [associator_naturality_assoc]

abbrev SCat : SmallCat where
  Obj := List (MW C)
  Hom L M := ev C L ⟶ ev C M
  id L := 𝟙 (ev C L)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  comp_assoc f g h := Category.assoc f g h

theorem castS {L L' M M' : List (MW C)} (h1 : L = L') (h2 : M = M') (f : ev C L ⟶ ev C M) :
    castHom (C := SCat C) h1 h2 f =
      eqToHom (congrArg (ev C) h1.symm) ≫ f ≫ eqToHom (congrArg (ev C) h2) := by
  subst h1; subst h2
  show f = _
  simp

theorem eqToHom_self' {X : MW C} (p : X = X) : eqToHom p = 𝟙 X := rfl

def SC : StrictMonoidalCat where
  toSmallCat := SCat C
  tensorObj L M := List.append (α := MW C) L M
  tensorHom f g := tH C f g
  tensor_id L M := by
    show (ph C L M).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (ph C L M).hom = 𝟙 _
    simp
  tensor_comp f₁ g₁ f₂ g₂ := by
    show tH C (f₁ ≫ g₁) (f₂ ≫ g₂) = tH C f₁ f₂ ≫ tH C g₁ g₂
    simp only [tH, Category.assoc, Iso.hom_inv_id_assoc]
    rw [tensorHom_comp_tensorHom_assoc]
  unit := []
  tensorObj_assoc := List.append_assoc
  tensorObj_unit_left := List.nil_append
  tensorObj_unit_right := List.append_nil
  tensorHom_assoc f g h := by
    rw [castS]
    exact tH_assoc C f g h
  tensorHom_unit_left {L M} f := by
    rw [castS]
    erw [eqToHom_self']
    show 𝟙 _ ≫ ((λ_ (ev C L)).inv ≫ (𝟙 _ ⊗ₘ f) ≫ (λ_ (ev C M)).hom) ≫ 𝟙 _ = f
    simp
  tensorHom_unit_right {L M} f := by
    rw [castS]
    show eqToHom _ ≫ ((ph C L []).inv ≫ (f ⊗ₘ 𝟙 _) ≫ (ph C M []).hom) ≫ eqToHom _ = f
    have r1 := runit C M
    have r2 : (ph C L []).inv = eqToHom (congrArg (ev C) (List.append_nil L)) ≫ (ρ_ (ev C L)).inv := by
      have r := runit C L
      calc (ph C L []).inv = (ph C L []).inv ≫ ((ph C L []).hom ≫
            eqToHom (congrArg (ev C) (List.append_nil L))) ≫ (ρ_ (ev C L)).inv := by
              rw [r, CategoryTheory.Iso.hom_inv_id, Category.comp_id]
        _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [r2]
    simp only [Category.assoc, r1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, tensorHom_id,
      rightUnitor_naturality, Iso.inv_hom_id_assoc]

def ofM {X Y : MW C} (i : X ≅ Y) : S_mo_401379.Iso (C := C.toSmallCat) X Y where
  hom := i.hom
  inv := i.inv
  hom_inv_id := i.hom_inv_id
  inv_hom_id := i.inv_hom_id

def idI (D : SmallCat) (X : D.Obj) : S_mo_401379.Iso (C := D) X X where
  hom := D.id X
  inv := D.id X
  hom_inv_id := D.id_comp _
  inv_hom_id := D.id_comp _

def FF : StrongMonoidalFunctor (SC C).toMonoidalCat C where
  obj L := ev C L
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  eps := idI C.toSmallCat C.unit
  mu L M := ofM C (ph C L M)
  mu_nat {L₁ M₁ L₂ M₂} f g := by
    show (f ⊗ₘ g) ≫ (ph C M₁ M₂).hom = (ph C L₁ L₂).hom ≫ ((ph C L₁ L₂).inv ≫ (f ⊗ₘ g) ≫ (ph C M₁ M₂).hom)
    simp
  assoc_coh := fun (L M N : List (MW C)) => by
    show (ph C L M).hom ▷ ev C N ≫ (ph C (L ++ M) N).hom ≫
        castHom (C := SCat C) rfl (List.append_assoc L M N) (𝟙 _) = _
    rw [castS]
    simp only [eqToHom_refl, Category.id_comp]
    exact coh C L M N
  leftUnitor_coh := fun (L : List (MW C)) => by
    show (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (ev C L)).hom ≫
        castHom (C := SCat C) rfl (List.nil_append L) (𝟙 _) = (λ_ (ev C L)).hom
    rw [castS]
    erw [eqToHom_self']
    simp
  rightUnitor_coh := fun (L : List (MW C)) => by
    show (𝟙 _ ⊗ₘ 𝟙 _) ≫ (ph C L []).hom ≫
        castHom (C := SCat C) rfl (List.append_nil L) (𝟙 _) = (ρ_ (ev C L)).hom
    rw [castS]
    simp only [eqToHom_refl, Category.id_comp, id_tensorHom_id]
    exact runit C L

def GG : StrongMonoidalFunctor C (SC C).toMonoidalCat where
  obj X := [X]
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  eps :=
    { hom := (𝟙 (𝟙_ (MW C)) : ev C [] ⟶ ev C [C.unit])
      inv := (𝟙 (𝟙_ (MW C)) : ev C [C.unit] ⟶ ev C [])
      hom_inv_id := Category.id_comp _
      inv_hom_id := Category.id_comp _ }
  mu := fun (X Y : MW C) =>
    { hom := (𝟙 (X ⊗ Y) : ev C [X, Y] ⟶ ev C [C.tensorObj X Y])
      inv := (𝟙 (X ⊗ Y) : ev C [C.tensorObj X Y] ⟶ ev C [X, Y])
      hom_inv_id := Category.id_comp _
      inv_hom_id := Category.id_comp _ }
  mu_nat := fun {X₁ Y₁ X₂ Y₂ : MW C} f g => by
    show tH C (L₁ := [X₁]) (L₂ := [X₂]) (M₁ := [Y₁]) (M₂ := [Y₂]) f g ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ g)
    simp [tH, ph, phc]
  assoc_coh := fun (X Y Z : MW C) => by
    show tH C (L₁ := [X, Y]) (L₂ := [Z]) (M₁ := [C.tensorObj X Y]) (M₂ := [Z]) (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫
        (α_ X Y Z).hom =
      castHom (C := SCat C) rfl (List.append_assoc [X] [Y] [Z]) (𝟙 _) ≫
        (tH C (L₁ := [X]) (L₂ := [Y, Z]) (M₁ := [X]) (M₂ := [C.tensorObj Y Z]) (𝟙 _) (𝟙 _) ≫ 𝟙 _)
    rw [castS]
    erw [eqToHom_self']
    simp [tH, ph, phc]
  leftUnitor_coh := fun (X : MW C) => by
    show tH C (L₁ := []) (L₂ := [X]) (M₁ := [C.unit]) (M₂ := [X]) (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫
        (λ_ X).hom = castHom (C := SCat C) rfl (List.nil_append [X]) (𝟙 _)
    rw [castS]
    erw [eqToHom_self']
    simp [tH, ph, phc]
  rightUnitor_coh := fun (X : MW C) => by
    show tH C (L₁ := [X]) (L₂ := []) (M₁ := [X]) (M₂ := [C.unit]) (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫
        (ρ_ X).hom = castHom (C := SCat C) rfl (List.append_nil [X]) (𝟙 _)
    rw [castS]
    erw [eqToHom_self']
    simp [tH, ph, phc]

def EqF : StrongMonoidalEquiv (SC C).toMonoidalCat C where
  toFun := FF C
  invFun := GG C
  unitIso :=
    { app := fun (L : List (MW C)) =>
        { hom := (𝟙 (ev C L) : ev C L ⟶ ev C [ev C L])
          inv := (𝟙 (ev C L) : ev C [ev C L] ⟶ ev C L)
          hom_inv_id := Category.id_comp _
          inv_hom_id := Category.id_comp _ }
      naturality := fun _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  counitIso :=
    { app := fun (X : MW C) =>
        { hom := (𝟙 X : ev C [X] ⟶ X)
          inv := (𝟙 X : X ⟶ ev C [X])
          hom_inv_id := C.id_comp _
          inv_hom_id := C.id_comp _ }
      naturality := fun _ => (C.comp_id _).trans (C.id_comp _).symm }

def EqG : StrongMonoidalEquiv C (SC C).toMonoidalCat where
  toFun := GG C
  invFun := FF C
  unitIso :=
    { app := fun (X : MW C) =>
        { hom := (𝟙 X : X ⟶ ev C [X])
          inv := (𝟙 X : ev C [X] ⟶ X)
          hom_inv_id := C.id_comp _
          inv_hom_id := C.id_comp _ }
      naturality := fun _ => (C.comp_id _).trans (C.id_comp _).symm }
  counitIso :=
    { app := fun (L : List (MW C)) =>
        { hom := (𝟙 (ev C L) : ev C [ev C L] ⟶ ev C L)
          inv := (𝟙 (ev C L) : ev C L ⟶ ev C [ev C L])
          hom_inv_id := Category.id_comp _
          inv_hom_id := Category.id_comp _ }
      naturality := fun _ => (Category.comp_id _).trans (Category.id_comp _).symm }

end strict

theorem castId1 (S : StrictMonoidalCat) {P Q R : S.Obj} (h : P = Q) (u : S.Hom P R) :
    S.comp (castHom (C := S.toSmallCat) h rfl (S.id P)) u = castHom (C := S.toSmallCat) h rfl u := by
  subst h
  exact S.id_comp u

theorem castId2 (S : StrictMonoidalCat) {P Q R : S.Obj} (h : P = Q) (v : S.Hom Q R) :
    S.comp (castHom (C := S.toSmallCat) rfl h (S.id P)) v =
      castHom (C := S.toSmallCat) h.symm rfl v := by
  subst h
  exact S.id_comp v

theorem strictFrob (S : StrictMonoidalCat) (A : MonComonObj S.toMonoidalCat) :
    SatisfiesFrobeniusLaw A ↔ SatisfiesStrictFrobeniusLaw A := by
  unfold SatisfiesFrobeniusLaw SatisfiesStrictFrobeniusLaw
  have e1 := castId1 S (S.tensorObj_assoc A.carrier A.carrier A.carrier)
    (S.tensorHom A.mul (S.id A.carrier))
  have e2 := castId2 S (S.tensorObj_assoc A.carrier A.carrier A.carrier)
    (S.tensorHom (S.id A.carrier) A.mul)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(congrArg (S.comp _) e1).symm.trans h1, (congrArg (S.comp _) e2).symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(congrArg (S.comp _) e1).trans h1, (congrArg (S.comp _) e2).trans h2⟩

theorem part1 : ∀ C : MonoidalCat,
      ∃ (S : StrictMonoidalCat) (E : StrongMonoidalEquiv S.toMonoidalCat C),
        ∀ A : MonComonObj C,
          SatisfiesFrobeniusLaw A ↔ SatisfiesStrictFrobeniusLaw (mapMonComon E.invFun A) := by
  intro C
  refine ⟨SC C, EqF C, fun A => ?_⟩
  have h1 := part2 (EqG C) A
  have h2 := strictFrob (SC C) (mapMonComon (GG C) A)
  exact h1.trans h2

end OMA.X401379

theorem OMA.solution : type_of% @OMA.S_mo_401379.main :=
  ⟨OMA.X401379.part1, OMA.X401379.part2, OMA.X401379.part3, OMA.X401379.part4⟩
