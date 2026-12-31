import OMAStatements.S_mo_376110

open OMA.S_mo_376110
open CategoryTheory HomotopicalAlgebra CategoryTheory.Limits

namespace OMA.P_mo_376110

universe u

abbrev B := ULift.{u} (Fin 2)

lemma idem (a : B) : a * a = a := by
  rcases a with ⟨a⟩
  fin_cases a <;> rfl

def S : Submonoid (B.{u} × B.{u}) where
  carrier := {x | x.1 * x.2 = x.2}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ha hb
    change a.1 * a.2 = a.2 at ha
    change b.1 * b.2 = b.2 at hb
    change (a.1 * b.1) * (a.2 * b.2) = a.2 * b.2
    calc
      _ = (a.1 * a.2) * (b.1 * b.2) := by ac_rfl
      _ = _ := by rw [ha, hb]

def collapse : (B.{u} × B.{u}) →* S.{u} where
  toFun x := ⟨(x.1, x.1 * x.2), by
    change x.1 * (x.1 * x.2) = x.1 * x.2
    rw [← mul_assoc, idem]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change (x.1 * y.1, (x.1 * y.1) * (x.2 * y.2)) =
      (x.1 * y.1, (x.1 * x.2) * (y.1 * y.2))
    congr 1
    ac_rfl

inductive Ob (M : Type u) : Type u
  | star

instance (M : Type u) [Monoid M] : Category (Ob M) where
  Hom _ _ := M
  id _ := 1
  comp f g := g * f
  id_comp := mul_one
  comp_id := one_mul
  assoc x y z := (mul_assoc z y x).symm

def F {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) : Ob M ⥤ Ob N where
  obj _ := .star
  map := f
  map_id _ := f.map_one
  map_comp x y := f.map_mul y x

abbrev p := F (MonoidHom.fst B.{u} B.{u})
abbrev q := F ((MonoidHom.fst B.{u} B.{u}).comp S.{u}.subtype)

lemma p_fibered : p.{u}.IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a R f
  cases a
  cases R
  change B at f
  refine ⟨Ob.star, (f, 1), ?_⟩
  refine { toIsHomLift := ?_, universal_property' := ?_ }
  · exact Functor.IsHomLift.map (p := p) (a := Ob.star) (b := Ob.star) ((f, 1) : B × B)
  intro a' g ψ hψ
  cases a'
  change B at g
  have h : ψ.1 = f * g := (@IsHomLift.eq_of_isHomLift _ _ _ _ p Ob.star Ob.star (f * g : B) ψ hψ).symm
  refine ⟨(g, ψ.2), ⟨?_, ?_⟩, ?_⟩
  · exact Functor.IsHomLift.map (p := p) (a := Ob.star) (b := Ob.star) ((g, ψ.2) : B × B)
  · change (f * g, 1 * ψ.2) = ψ
    rw [one_mul, ← h]
    exact Prod.ext rfl rfl
  · intro y hy
    haveI := hy.1
    have hy1 : y.1 = g := (@IsHomLift.eq_of_isHomLift _ _ _ _ p Ob.star Ob.star g y hy.1).symm
    have hy2 := congrArg Prod.snd hy.2
    change 1 * y.2 = ψ.2 at hy2
    simp only [one_mul] at hy2
    exact Prod.ext hy1 hy2

lemma q_not_fibered : ¬ q.{u}.IsFibered := by
  intro h
  obtain ⟨b, φ, hc⟩ := Functor.IsPreFibered.exists_isCartesian' (p := q)
    (a := Ob.star) (R := Ob.star) (0 : B)
  cases b
  have hf : (φ : S).val.1 = 0 :=
    (IsHomLift.eq_of_isHomLift q (0 : B) φ).symm
  have hs : (φ : S).val.2 = 0 := by
    have hp := (φ : S).property
    change (φ : S).val.1 * (φ : S).val.2 = (φ : S).val.2 at hp
    rw [hf, zero_mul] at hp
    exact hp.symm
  let z : S := ⟨(1, 0), by change (1 : B) * 0 = 0; simp⟩
  have hz : q.IsHomLift (𝟙 (Ob.star : Ob B)) z := Functor.IsHomLift.map (p := q) (a := Ob.star) (b := Ob.star) z
  have hi : q.IsHomLift (𝟙 (Ob.star : Ob B)) (𝟙 (Ob.star : Ob S)) :=
    Functor.IsHomLift.map (p := q) (a := Ob.star) (b := Ob.star) (1 : S)
  have he : (z : (Ob.star : Ob S) ⟶ Ob.star) ≫ φ = 𝟙 _ ≫ φ := by
    apply Subtype.ext
    change ((φ : S).val.1 * 1, (φ : S).val.2 * 0) =
      ((φ : S).val.1 * 1, (φ : S).val.2 * 1)
    simp [hs]
  have e := Functor.IsCartesian.ext q (R := Ob.star) (S := Ob.star) (a := Ob.star) (b := Ob.star) (a' := Ob.star) (0 : B) φ z (𝟙 (Ob.star : Ob S)) he
  have en := congrArg (fun x : S => x.val.2) e
  change (0 : B) = 1 at en
  have e0 : (0 : Fin 2) = 1 := congrArg ULift.down en
  exact (by decide : (0 : Fin 2) ≠ 1) e0

abbrev C := Cat.of (Ob B.{u})
def X : Over C.{u} := Over.mk p.toCatHom
def Y : Over C.{u} := Over.mk q.toCatHom

def i : Y.{u} ⟶ X.{u} := Over.homMk (F S.subtype).toCatHom (by rfl)
def r : X.{u} ⟶ Y.{u} := Over.homMk (F collapse).toCatHom (by rfl)

lemma ir : i.{u} ≫ r.{u} = 𝟙 Y.{u} := by
  apply Over.OverMorphism.ext
  apply Cat.ext
  change F S.subtype ⋙ F collapse = 𝟭 (Ob S)
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · cases x
    rfl
  · intro x y f
    cases x
    cases y
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Subtype.ext
    exact Prod.ext rfl (f : S).property

lemma noModel : ¬ (∀ C : Cat.{u,u}, ∃ M : ModelCategory (Over C),
      letI := M
      ∀ X : Over C, X.hom.toFunctor.IsFibered ↔ IsFibrant X) := by
  intro h
  obtain ⟨M, hM⟩ := h C.{u}
  letI := M
  have hX : IsFibrant X.{u} := (hM X).mp p_fibered
  have hr : RetractArrow (terminal.from Y.{u}) (terminal.from X.{u}) :=
    { i := Arrow.homMk' i (𝟙 _) (terminal.hom_ext _ _)
      r := Arrow.homMk' r (𝟙 _) (terminal.hom_ext _ _)
      retract := by ext <;> simp [ir] }
  have hY : IsFibrant Y.{u} := ⟨MorphismProperty.of_retract hr hX.mem⟩
  exact q_not_fibered ((hM Y).mpr hY)

end OMA.P_mo_376110

open OMA.P_mo_376110

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376110.main) := noModel
