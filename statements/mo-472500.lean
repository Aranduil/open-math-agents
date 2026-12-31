import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Model structures on simplicial presheaves of PL manifolds

Source: https://mathoverflow.net/questions/472500 (user528837, CC BY-SA 4.0)
Credit: @HenryHe520

We allow boundary and use PL charts as in the discussion of Definition 1.4 in
https://www.maths.gla.ac.uk/~mpowell/topological-manifolds-lecture-notes.pdf
We use a small presentation of the category with the usual closed interval.
The Grothendieck topology is arbitrary. Both classes
to be inverted are those in the two displayed formulas of the question.
Postcomposition by η goes from F to G. We test the resulting map on sheafified
components for being an isomorphism. The second test uses the product of η
with the identity of the representable interval.

For left localization we use the universal property for left Quillen functors
(Hirschhorn, Model Categories and Their Localizations, Definition 3.1.1
and Theorem 3.3.19). The model structures in the construction are given
as hypotheses, with their defining properties specified below.
The question asks for a Quillen adjunction, so we allow a direct Quillen
equivalence with either category on the left (Hovey, Model Categories,
Definition 1.3.12).
-/

namespace OMA.S_mo_472500

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra TopologicalSpace

section Geometry

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A closed convex polyhedron, allowing unbounded and lower-dimensional pieces. -/
def Polyhedron (s : Set E) : Prop :=
  ∃ k : ℕ, ∃ l : Fin k → (E →ᵃ[ℝ] ℝ), ∀ x, x ∈ s ↔ ∀ j, 0 ≤ l j x

/-- In ambient coordinates e, a neighborhood of each point is covered by finitely
many polyhedra on each of which f agrees with an affine map. -/
def LocallyPL {D : Type} [TopologicalSpace D] (s : Set D) (e : D → E) (f : D → F) : Prop :=
  ∀ x ∈ s, ∃ U : Set D, IsOpen U ∧ x ∈ U ∧
    ∃ k : ℕ, ∃ P : Fin k → Set E, ∃ a : Fin k → (E →ᵃ[ℝ] F),
      (∀ i, Polyhedron (P i)) ∧
      (∀ y ∈ U ∩ s, ∃ i, e y ∈ P i) ∧
      ∀ i, ∀ y ∈ U ∩ s, e y ∈ P i → f y = a i (e y)

/-- The closed half-space in dimension n, a point when n is zero. -/
abbrev HalfSpace (n : ℕ) :=
  {v : Fin n → ℝ // ∀ i : Fin n, i.val = 0 → 0 ≤ v i}

structure Charts (X : Type) [TopologicalSpace X] where
  dim : ℕ
  charts : Set (OpenPartialHomeomorph X (HalfSpace dim))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def PLMap (A : Charts X) (B : Charts Y) (f : X → Y) : Prop :=
  Continuous f ∧ ∀ φ ∈ A.charts, ∀ ψ ∈ B.charts,
    LocallyPL (φ.target ∩ (f ∘ φ.symm) ⁻¹' ψ.source) Subtype.val
      (fun z => (ψ (f (φ.symm z))).val)

/-- Applying the chart test to the identity checks every transition map. -/
def PLManifold (A : Charts X) : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    (∀ x : X, ∃ φ ∈ A.charts, x ∈ φ.source) ∧ PLMap A A id

/-- A PL identification with the interval in its ordinary real coordinate. -/
def StandardInterval (A : Charts X) : Prop :=
  ∃ h : X ≃ₜ ↥(Set.Icc (0 : ℝ) 1), ∀ φ ∈ A.charts,
    LocallyPL φ.target Subtype.val (fun z => (h (φ.symm z)).val) ∧
    LocallyPL (h.symm ⁻¹' φ.source) Subtype.val (fun t => (φ (h.symm t)).val)

/-- All PL maps occur, with no extra or duplicate arrows, and all PL manifolds
occur up to PL homeomorphism. This lets the presheaves live on a small site. -/
def PresentsPL {C : Type} [SmallCategory C] (U : C ⥤ TopCat.{0})
    (A : ∀ c, Charts (U.obj c)) : Prop :=
  (∀ c, PLManifold (A c)) ∧ U.Faithful ∧
  (∀ c d, ∀ f : U.obj c → U.obj d, PLMap (A c) (A d) f ↔
    ∃ g : c ⟶ d, ∀ x, U.map g x = f x) ∧
  ∀ (M : TopCat.{0}) (B : Charts M), PLManifold B →
    ∃ c, ∃ h : M ≃ₜ U.obj c, PLMap B (A c) h ∧ PLMap (A c) B h.symm

end Geometry

section Models

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]

/-- Keep the model structure explicit since three structures share a category. -/
abbrev cof (M : ModelCategory D) : MorphismProperty D :=
  @cofibrations D _ M.categoryWithCofibrations

abbrev fib (M : ModelCategory D) : MorphismProperty D :=
  @fibrations D _ M.categoryWithFibrations

abbrev weak (M : ModelCategory D) : MorphismProperty D :=
  @weakEquivalences D _ M.categoryWithWeakEquivalences

def CofibrantIn (M : ModelCategory D) (X : D) : Prop :=
  ∀ {O : D} (h : IsInitial O), cof M (h.to X)

def FibrantIn (M : ModelCategory D) (X : D) : Prop :=
  ∀ {O : D} (h : IsTerminal O), fib M (h.from X)

/-- A left adjoint must preserve both cofibrations and trivial cofibrations. -/
def LeftQuillenConditions (M : ModelCategory D) (N : ModelCategory E) (L : D ⥤ E) : Prop :=
  ∀ ⦃X Y : D⦄ (f : X ⟶ Y), cof M f →
    cof N (L.map f) ∧ (weak M f → weak N (L.map f))

def QuillenEquivalence (M : ModelCategory D) (N : ModelCategory E) : Prop :=
  ∃ (L : D ⥤ E) (R : E ⥤ D) (adj : L ⊣ R),
    LeftQuillenConditions M N L ∧
    ∀ (X : D) (Y : E), CofibrantIn M X → FibrantIn N Y →
      ∀ f : L.obj X ⟶ Y, weak N f ↔ weak M (adj.homEquiv X Y f)

/-- Compute the total left derived functor on arrows using cofibrant replacements
p and q and any map v between them over the given arrow. -/
def DerivedInverts (M : ModelCategory D) (N : ModelCategory E)
    (L : D ⥤ E) (W : MorphismProperty D) : Prop :=
  ∀ ⦃X Y : D⦄ (f : X ⟶ Y), W f →
    ∀ ⦃A B : D⦄ (p : A ⟶ X) (q : B ⟶ Y) (v : A ⟶ B),
      CofibrantIn M A → CofibrantIn M B →
      fib M p → weak M p → fib M q → weak M q →
      p ≫ f = v ≫ q → weak N (L.map v)

/-- The identity preserves cofibrations, inverts W on homotopy categories, and
is universal among left Quillen functors whose derived functor inverts W. -/
def LeftBousfield (M N : ModelCategory D) (W : MorphismProperty D) : Prop :=
  cof N = cof M ∧ weak M ≤ weak N ∧ W ≤ weak N ∧
  ∀ (T : Type 1) [Category.{0} T] (P : ModelCategory T)
    (L : D ⥤ T) (R : T ⥤ D), (L ⊣ R) →
    LeftQuillenConditions M P L → DerivedInverts M P L W →
    LeftQuillenConditions N P L

end Models

/-- Kan fibrations lift against horns. Weak equivalences factor as an anodyne
extension followed by a map lifting against the boundary inclusions. -/
def KanQuillen (K : ModelCategory SSet.{0}) : Prop :=
  cof K = MorphismProperty.monomorphisms SSet.{0} ∧
  fib K = SSet.modelCategoryQuillen.J.rlp ∧
  weak K = SSet.modelCategoryQuillen.J.rlp.llp.comp SSet.modelCategoryQuillen.I.rlp

abbrev SPre (C : Type) [SmallCategory C] := Cᵒᵖ ⥤ SSet.{0}

variable {C : Type} [SmallCategory C]

def Projective (K : ModelCategory SSet.{0}) (P : ModelCategory (SPre C)) : Prop :=
  weak P = (weak K).functorCategory Cᵒᵖ ∧
  fib P = (fib K).functorCategory Cᵒᵖ ∧
  cof P = (fib P ⊓ weak P).llp

/-- Regard representables as discrete simplicial presheaves. -/
abbrev representable (M : C) : SPre C :=
  yoneda.obj M ⋙ SimplicialObject.const (Type 0)

/-- By simplicial Yoneda, the mapping space out of y(M) is evaluation at M.
GrothendieckTopology.W tests for an isomorphism after sheafification. -/
def topologyClass (τ : GrothendieckTopology C) : MorphismProperty (SPre C) :=
  fun _ _ η => τ.W (Functor.whiskerRight η SSet.π₀Functor)

/-- Test the product map in the first localization. -/
def intervalClass (T : ModelCategory (SPre C)) (I : C) : MorphismProperty (SPre C) :=
  fun _ _ η => weak T (Limits.prod.map η (𝟙 (representable I)))

theorem main :
    ∀ (C : Type) [SmallCategory C] (U : C ⥤ TopCat.{0}) (A : ∀ c, Charts (U.obj c))
      (I : C), PresentsPL U A → StandardInterval (A I) →
    ∀ (τ : GrothendieckTopology C) (K : ModelCategory SSet.{0})
      (P T L : ModelCategory (SPre C)),
      KanQuillen K → Projective K P →
      LeftBousfield P T (topologyClass τ) →
      LeftBousfield T L (intervalClass T I) →
      QuillenEquivalence L K ∨ QuillenEquivalence K L := by
  sorry

end OMA.S_mo_472500
