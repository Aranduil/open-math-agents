-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_tate_conjecture_R1_H1_R1

/-
Reduction `wp-tate-conjecture.R1.H1.R1.H2.R1`:
Reduces `wp-tate-conjecture.R1.H1.R1.H2` (low-codimension `i ≤ 1` rational Tate conjecture over
infinite finitely generated fields `¬ Finite K`) by unconditionally proving the `i = 0` case for
all smooth projective varieties over all fields `K` and splitting the remaining divisor case
(`i = 1`) into characteristic zero (`CharZero K`, `H1`) vs positive characteristic
(`ringChar K ≠ 0`, `H2`).

Inside `theorem main`, the `i = 0` case is proved unconditionally:
1. Choose the empty Zariski open subscheme `U = ⊥ : X.Opens`, which trivially satisfies the
   codimension condition `(0 : ℕ∞) ≤ Order.coheight x` for all `x ∉ U`.
2. Its pullback `Y.hom ⁻¹ᵁ ⊥` has empty underlying scheme `Z := zariskiObject Y (Y.hom ⁻¹ᵁ ⊥)`.
3. For any `Z : Over X` with `IsEmpty Z.left`, the free abelian pro-étale sheaf associated to
   `Z` is a zero object (`IsZero`): on every empty `W : X.ProEt`, `⊥ ∈ Scheme.ProEt.topology X W`
   forces any sheaf value `S.obj (op W)` to be terminal (`Sheaf.isTerminalOfBotCover`); on every
   nonempty `W : X.ProEt`, `Hom((ProEt.forget X).obj W, Z)` is empty so the free abelian group is
   initial. By `sheafificationAdjunction`, `Subsingleton (S ⟶ S)` hence `𝟙 S = 0`, so `IsZero S`.
4. Additivity of `extFunctor n` implies `IsZero (cohomology F n Z)`, so
   `restrictOpen F 0 Y (Y.hom ⁻¹ᵁ ⊥) v = 0`, which is trivially `rationallyZero ℓ`.
-/

namespace OMA.R_wp_tate_conjecture_R1_H1_R1_H2_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open OMA.S_wp_tate_conjecture
open scoped AlgebraicGeometry ENat

section Helpers

private lemma isZero_freeProEtSheaf_of_isEmpty {X : Scheme.{0}} (Z : Over X) [IsEmpty Z.left] :
    IsZero ((presheafToSheaf (Scheme.ProEt.topology X) Ab.{1}).obj
      ((uliftYoneda.{1} (C := Over X) ⋙
        (Functor.whiskeringLeft _ _ _).obj (Scheme.ProEt.forget X).op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).obj Z)) := by
  let P : (X.ProEt)ᵒᵖ ⥤ Ab.{1} :=
    (uliftYoneda.{1} (C := Over X) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Scheme.ProEt.forget X).op ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).obj Z
  let S : Sheaf (Scheme.ProEt.topology X) Ab.{1} :=
    (presheafToSheaf (Scheme.ProEt.topology X) Ab.{1}).obj P
  change IsZero S
  rw [IsZero.iff_id_eq_zero]
  apply ((sheafificationAdjunction (Scheme.ProEt.topology X) Ab.{1}).homEquiv P S).injective
  apply NatTrans.ext
  funext W
  by_cases hW : IsEmpty W.unop.left
  · have hbot : ⊥ ∈ Scheme.ProEt.topology X W.unop := Scheme.ProEt.bot_mem_topology W.unop
    have hterm : IsTerminal (S.obj.obj W) := Sheaf.isTerminalOfBotCover S W.unop hbot
    exact hterm.hom_ext _ _
  · rw [not_isEmpty_iff] at hW
    obtain ⟨w⟩ := hW
    have hempty : IsEmpty (ULift.{1} ((Scheme.ProEt.forget X).obj W.unop ⟶ Z)) :=
      ⟨fun ⟨g⟩ => IsEmpty.false (g.left.base w)⟩
    apply (AddCommGrpCat.adj.homEquiv _ _).injective
    ext x
    exact (hempty.false x).elim

private lemma cohomology_eq_zero_of_isEmpty {X : Scheme.{0}}
    (F : Sheaf (Scheme.ProEt.topology X) Ab.{1}) (n : ℕ) (Z : Over X) [IsEmpty Z.left]
    (x : cohomology F n Z) : x = 0 := by
  have hzS := isZero_freeProEtSheaf_of_isEmpty Z
  have hzExt : IsZero ((extFunctor n).obj (op
      ((presheafToSheaf (Scheme.ProEt.topology X) Ab.{1}).obj
        ((uliftYoneda.{1} (C := Over X) ⋙
          (Functor.whiskeringLeft _ _ _).obj (Scheme.ProEt.forget X).op ⋙
          (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).obj Z)))) :=
    (extFunctor n).map_isZero hzS.op
  have hzCoh : IsZero (cohomology F n Z) :=
    ((evaluation _ _).obj F).map_isZero hzExt
  have hsub : Subsingleton (cohomology F n Z) := by
    refine ⟨fun a b => ?_⟩
    have hid : (𝟙 (cohomology F n Z)) = 0 := hzCoh.eq_of_src _ _
    have ha : a = 0 := by
      have h1 := congrArg (fun f : cohomology F n Z ⟶ cohomology F n Z => f a) hid
      exact h1
    have hb : b = 0 := by
      have h1 := congrArg (fun f : cohomology F n Z ⟶ cohomology F n Z => f b) hid
      exact h1
    rw [ha, hb]
  exact Subsingleton.elim x 0

private lemma tateInDegree_zero {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ fieldSpec K) (ℓ : ℕ) [Fact ℓ.Prime] :
    tateInDegree f ℓ 0 := by
  intro v _
  refine ⟨⊥, fun _ _ => bot_le, ?_⟩
  let Y := geometricObject f
  let Z := zariskiObject Y (Y.hom ⁻¹ᵁ (⊥ : X.Opens))
  have hEmpty : IsEmpty Z.left := by
    refine ⟨fun z => ?_⟩
    have hz : z.1 ∈ (Y.hom ⁻¹ᵁ (⊥ : X.Opens) : Set Y.left) := z.2
    exact hz
  have h0 : restrictOpen (coefficients X ℓ) (2 * 0) Y (Y.hom ⁻¹ᵁ (⊥ : X.Opens)) v = 0 :=
    cohomology_eq_zero_of_isEmpty (coefficients X ℓ) (2 * 0) Z _
  refine ⟨0, ?_⟩
  rw [h0, smul_zero]

end Helpers

/-- Divisor Tate conjecture (`i = 1`) over finitely generated fields of characteristic zero. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] [CharZero K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ),
    let _ : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    Smooth f → IsClosedImmersion e → CategoryStruct.comp e (projectiveBase K N) = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → tateInDegree f ℓ 1

/-- Divisor Tate conjecture (`i = 1`) over infinite finitely generated fields of positive
characteristic (`ringChar K ≠ 0`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ), ¬ Finite K → ringChar K ≠ 0 →
    let _ : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    Smooth f → IsClosedImmersion e → CategoryStruct.comp e (projectiveBase K N) = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → tateInDegree f ℓ 1

theorem main : H1 → H2 → OMA.R_wp_tate_conjecture_R1_H1_R1.H2 := by
  intro hZero hPos K _ _ X _ f N hInf e hSm hImm he ℓ _ hℓ i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · exact tateInDegree_zero f ℓ
  · by_cases hch : ringChar K = 0
    · have : CharP K 0 := hch ▸ ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact hZero K X f N e hSm hImm he ℓ hℓ
    · exact hPos K X f N hInf hch e hSm hImm he ℓ hℓ

end OMA.R_wp_tate_conjecture_R1_H1_R1_H2_R1
