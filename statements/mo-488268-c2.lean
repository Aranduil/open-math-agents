-- corrects: mo-488268
import Mathlib

/-!
# Intrinsic categorical characterization of Hilbert spaces in the category of Banach spaces

Source: https://mathoverflow.net/questions/488268
Credit: @pankajarm

MO 488268 asks for a purely category-theoretic characterization of the objects of the category of
Banach spaces (with contractions or bounded linear maps as morphisms) that are isomorphic to a
Hilbert space, with no posted answer on the page. In the comments, Bill Johnson (2025-02-21)
pointed to the criterion that every closed subspace is complemented, the same as every short
exact sequence splitting (the Lindenstrauss–Tzafriri theorem), and later (2025-02-22) to Quillen
exact categories; Yemon Choi (2025-02-22) noted that cokernels, images and epimorphisms in Ban
need care; David Roberts (2025-02-22 and 2025-02-24) asked for a characterization intrinsic to
the abstract category, without the embedding into vector spaces; and Cameron Zwarich, the asker
(2025-02-25), proposed in the contractive category that every extremal monomorphism into X
splits, extremal monomorphisms being the isometric embeddings. That criterion alone needs
dimension at least 3 to exclude non-Hilbert 2-dimensional spaces (part 3 below).

This edition constructs the category `Ban1` of real Banach spaces and linear contractions
(`‖f‖ ≤ 1`) and defines an intrinsic, purely category-theoretic predicate
`IsCategoricalHilbert {C : Type u} [Category C] (X : C) : Prop` quantified solely over objects,
morphisms, composition, identities, epimorphisms, zero objects, and binary coproducts (with no
reference to `ℝ`, norms, inner products, or forgetful functors). Inside `Ban1`, a one-dimensional
object `U` is characterized categorically as a nonzero object into which every nonzero morphism is
epic, the negation involution `-𝟙 U` is the unique non-identity involution on `U`, the midpoint
operation `(f + g) / 2` is captured via the unique symmetric section `c : U ⟶ U ⨿ U` of the
codiagonal, nonnegative contraction scalars `[0, 1]` are squares in `End(U)` ordered by
divisibility, and the categorical norm of `f : U ⟶ X` is the least scalar through which `f`
factors, yielding a purely categorical midpoint-parallelogram identity.

This edition states three results:
1. **Intrinsic categorical invariance**: for any two categories `C`, `D` and any equivalence of
   categories `E : C ≌ D`, `IsCategoricalHilbert X ↔ IsCategoricalHilbert (E.functor.obj X)`.
2. **Exact characterization in `Ban1` (all dimensions `≥ 0`)**: an object `X : Ban1` satisfies
   `IsCategoricalHilbert X` if and only if `X` is isometrically linearly isomorphic to a real
   Hilbert space (a complete real `InnerProductSpace`).
3. **Separation in dimension 2**: `EuclideanSpace ℝ (Fin 2)` satisfies `IsCategoricalHilbert` in
   `Ban1`, whereas `WithLp 1 (Fin 2 → ℝ)` does not (distinguishing `ℓ₂²` from `ℓ₁²` categorically,
   where splitting of extremal monomorphisms alone does not).

Earlier work: `statements/mo-488268.lean` (PR #135399, @vince-gonzalez, 2026-12-02; proof in PR
#210183, @faddat, 2026-12-06) stated only the classical metric Jordan–von Neumann theorem with no
category or morphisms; this was flagged in issue #195819 (@CydeWeys, @jswiergo, @eltociear,
2026-12-05 to 2026-12-25) and `content/open_review.json` (2026-12-13).

PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27
(github.com/PythonProgrammer77/open-math-agents/blob/6c71195285d3/research/LTS-2026-12-27-ThreeHundred/notes/mo-488268.md).
The answer gives the following. The Banach spaces in which every equalizer splits are exactly those
isomorphic to Hilbert spaces, through the Lindenstrauss-Tzafriri theorem. It has no Lean proof; this
edition claims only its Lean proof.
-/

namespace OMA.S_mo_488268_c2

open CategoryTheory

/-- An object of the category `Ban1` of real Banach spaces and linear contractions. -/
structure Ban1 where
  carrier : Type
  normedAddCommGroup : NormedAddCommGroup carrier
  normedSpace : NormedSpace ℝ carrier
  completeSpace : CompleteSpace carrier

instance (X : Ban1) : NormedAddCommGroup X.carrier := X.normedAddCommGroup
instance (X : Ban1) : NormedSpace ℝ X.carrier := X.normedSpace
instance (X : Ban1) : CompleteSpace X.carrier := X.completeSpace

/-- Helper constructor bundling a real Banach space as an object of `Ban1`. -/
def Ban1.of (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] : Ban1 :=
  ⟨E, inferInstance, inferInstance, inferInstance⟩

/-- A morphism in `Ban1`: a continuous `ℝ`-linear contraction (`‖toCLM‖ ≤ 1`). -/
structure Ban1Hom (X Y : Ban1) where
  toCLM : X.carrier →L[ℝ] Y.carrier
  norm_le_one : ‖toCLM‖ ≤ 1

/-- The category structure on `Ban1` with linear contractions as morphisms. -/
instance : Category Ban1 where
  Hom := Ban1Hom
  id X := ⟨ContinuousLinearMap.id ℝ X.carrier,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp⟩
  comp f g :=
    ⟨g.toCLM.comp f.toCLM,
      (ContinuousLinearMap.opNorm_comp_le g.toCLM f.toCLM).trans
        (by nlinarith [f.norm_le_one, g.norm_le_one, norm_nonneg f.toCLM, norm_nonneg g.toCLM])⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

section PureCategory

variable {C : Type*} [Category C]

/-- Purely categorical zero object: both initial and terminal. -/
def IsZeroObj (Z : C) : Prop :=
  (∀ Y : C, Nonempty (Unique (Z ⟶ Y))) ∧ (∀ Y : C, Nonempty (Unique (Y ⟶ Z)))

/-- Purely categorical zero morphism: factors through a zero object. -/
def IsZeroMorph {A B : C} (f : A ⟶ B) : Prop :=
  ∃ Z : C, IsZeroObj Z ∧ ∃ (g : A ⟶ Z) (h : Z ⟶ B), f = g ≫ h

/-- Purely categorical line object: nonzero, and every nonzero morphism into it is epic. -/
def IsLineObj (U : C) : Prop :=
  ¬ IsZeroObj U ∧ ∀ (Y : C) (f : Y ⟶ U), ¬ IsZeroMorph f → Epi f

/-- Purely categorical binary coproduct diagram `i₁, i₂ : U ⟶ S`. -/
def IsBinaryCoprod {U S : C} (i₁ i₂ : U ⟶ S) : Prop :=
  ∀ (Y : C) (f g : U ⟶ Y), ∃! h : S ⟶ Y, i₁ ≫ h = f ∧ i₂ ≫ h = g

/-- Purely categorical midpoint witness `c : U ⟶ S` on a binary coproduct `U ⨿ U`:
`c` is a section of the codiagonal fixed by the swap automorphism. -/
def IsMidpointWitness {U S : C} (i₁ i₂ : U ⟶ S) (c : U ⟶ S) : Prop :=
  IsBinaryCoprod i₁ i₂ ∧
  (∀ d : S ⟶ U, i₁ ≫ d = 𝟙 U → i₂ ≫ d = 𝟙 U → c ≫ d = 𝟙 U) ∧
  (∀ sw : S ⟶ S, i₁ ≫ sw = i₂ → i₂ ≫ sw = i₁ → c ≫ sw = c)

/-- Purely categorical midpoint relation `m = (f + g) / 2` induced by `(i₁, i₂, c)`. -/
def IsMidpoint {U S Y : C} (i₁ i₂ : U ⟶ S) (c : U ⟶ S) (f g m : U ⟶ Y) : Prop :=
  ∃ h : S ⟶ Y, i₁ ≫ h = f ∧ i₂ ≫ h = g ∧ m = c ≫ h

/-- Purely categorical negation involution on `U`. -/
def IsNegInvolution {U : C} (ν : U ⟶ U) : Prop :=
  ν ≫ ν = 𝟙 U ∧ ν ≠ 𝟙 U

/-- Purely categorical nonnegative contraction scalar: a square in `End(U)`. -/
def IsSquareScalar {U : C} (s : U ⟶ U) : Prop :=
  ∃ t : U ⟶ U, s = t ≫ t

/-- Purely categorical order on nonnegative scalars via divisibility in `End(U)`. -/
def LeScalar {U : C} (s t : U ⟶ U) : Prop :=
  ∃ u : U ⟶ U, IsSquareScalar u ∧ s = u ≫ t

/-- Purely categorical norm bound: `f : U ⟶ X` factors through `s : U ⟶ U`. -/
def FactorsThrough {U X : C} (f : U ⟶ X) (s : U ⟶ U) : Prop :=
  ∃ g : U ⟶ X, f = s ≫ g

/-- Purely categorical norm: least nonnegative scalar `s : U ⟶ U` through which `f` factors. -/
def IsCatNorm {U X : C} (f : U ⟶ X) (s : U ⟶ U) : Prop :=
  IsSquareScalar s ∧ FactorsThrough f s ∧
  ∀ t : U ⟶ U, IsSquareScalar t → FactorsThrough f t → LeScalar s t

/-- Purely categorical characterization of Hilbert objects in an abstract category `C`. -/
def IsCategoricalHilbert (X : C) : Prop :=
  ∃ (U S : C) (i₁ i₂ : U ⟶ S) (c : U ⟶ S) (ν h z : U ⟶ U),
    IsLineObj U ∧
    IsMidpointWitness i₁ i₂ c ∧
    IsNegInvolution ν ∧
    IsZeroMorph z ∧
    IsMidpoint i₁ i₂ c (𝟙 U) z h ∧
    ∀ (f g mf df : U ⟶ X) (a b p q lhs rhs : U ⟶ U),
      IsMidpoint i₁ i₂ c f g mf →
      IsMidpoint i₁ i₂ c f (ν ≫ g) df →
      IsCatNorm f a →
      IsCatNorm g b →
      IsCatNorm mf p →
      IsCatNorm df q →
      IsMidpoint i₁ i₂ c (p ≫ p) (q ≫ q) lhs →
      IsMidpoint i₁ i₂ c (a ≫ a) (b ≫ b) rhs →
      lhs = h ≫ rhs

end PureCategory

theorem main :
    (∀ (C D : Type 1) [Category.{0} C] [Category.{0} D] (E : C ≌ D) (X : C),
      IsCategoricalHilbert X ↔ IsCategoricalHilbert (E.functor.obj X)) ∧
    (∀ X : Ban1,
      IsCategoricalHilbert X ↔
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
          Nonempty (X.carrier ≃ₗᵢ[ℝ] H)) ∧
    IsCategoricalHilbert (Ban1.of (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ IsCategoricalHilbert (Ban1.of (WithLp 1 (Fin 2 → ℝ))) := by
  sorry

end OMA.S_mo_488268_c2
