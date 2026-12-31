import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Characterizing the direct integral of Hilbert spaces

Source: https://math.stackexchange.com/questions/2378141 (Saal Hardali, CC BY-SA 3.0)
Credit: @HenryHe520

The question leaves the sense of uniqueness open. Here the construction includes
the map from square-integrable sections. We ask whether the usual Hilbert space
of sections modulo almost everywhere equality is characterized by a universal
property for contractions, up to a unique surjective linear isometry
respecting that map.

The last clause describes the action of measurable, essentially bounded fields
of operators. For a field of representations, take the operator of each group
or algebra element in turn. No uniform bound over the elements is imposed.

For the conventions on fields, sections and operators see sections 3, 6, 8 and 10 of
https://openmaths.org/courses/OA-FOUND-REMAINDER/reader/supplements/measurable-fields-direct-integrals.html
-/

namespace OMA.S_mse_2378141

open MeasureTheory

variable {𝕜 : Type} [RCLike 𝕜] {X : Type} [MeasurableSpace X] {H : X → Type}
  [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace 𝕜 (H x)]

/-- A fundamental sequence is total in each fibre and detects measurable sections. -/
def IsMeasurableField (S : Submodule 𝕜 (∀ x, H x)) : Prop :=
  ∃ u : ℕ → S,
    (∀ x, Dense (Submodule.span 𝕜 (Set.range fun n => (u n).val x) : Set (H x))) ∧
    ∀ s : (∀ x, H x), s ∈ S ↔ ∀ n, Measurable fun x => inner 𝕜 ((u n).val x) (s x)

variable (μ : Measure X) {D : Submodule 𝕜 (∀ x, H x)}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- The concrete description, with every vector represented by a section in D. -/
def IsDirectIntegral (j : D →ₗ[𝕜] K) : Prop :=
  Function.Surjective j ∧
  (∀ s t : D, j s = j t ↔ ∀ᵐ x ∂μ, s.val x = t.val x) ∧
  ∀ s t : D, inner 𝕜 (j s) (j t) = ∫ x, inner 𝕜 (s.val x) (t.val x) ∂μ

/-- A linear contraction for the L² seminorm on sections. -/
def IsSectionContraction (j : D →ₗ[𝕜] K) : Prop :=
  ∀ s : D, ‖j s‖ ^ 2 ≤ ∫ x, ‖s.val x‖ ^ 2 ∂μ

/-- Every linear contraction on sections factors uniquely through j by a contraction. -/
def HasUniversalProperty (j : D →ₗ[𝕜] K) : Prop :=
  IsSectionContraction μ j ∧
  ∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [CompleteSpace L]
    (f : D →ₗ[𝕜] L), IsSectionContraction μ f →
      ∃! A : K →L[𝕜] L, ‖A‖ ≤ 1 ∧ ∀ s, A (j s) = f s

/-- The induced operator acts on representatives by the given fibre operators. -/
def IntegratesOperators (S : Submodule 𝕜 (∀ x, H x)) (j : D →ₗ[𝕜] K) : Prop :=
  ∀ T : (x : X) → H x →L[𝕜] H x,
    (∀ s ∈ S, (fun x => T x (s x)) ∈ S) →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖T x‖ ≤ C) →
    ∃! A : K →L[𝕜] K, ∀ s : D, ∃ t : D,
      (∀ x, t.val x = T x (s.val x)) ∧ A (j s) = j t

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [MeasurableSpace X] (μ : Measure X)
      (H : X → Type) [∀ x, NormedAddCommGroup (H x)]
      [∀ x, InnerProductSpace 𝕜 (H x)] [∀ x, CompleteSpace (H x)]
      (S : Submodule 𝕜 (∀ x, H x)), IsMeasurableField S →
    ∃ D : Submodule 𝕜 (∀ x, H x),
      (∀ s : (∀ x, H x), s ∈ D ↔ s ∈ S ∧ Integrable (fun x => ‖s x‖ ^ 2) μ) ∧
      (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K)
        (_ : CompleteSpace K) (j : D →ₗ[𝕜] K), IsDirectIntegral μ j) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
        (j : D →ₗ[𝕜] K),
        (IsDirectIntegral μ j ↔ HasUniversalProperty μ j) ∧
        (IsDirectIntegral μ j →
          (∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [CompleteSpace L]
            (k : D →ₗ[𝕜] L), IsDirectIntegral μ k →
              ∃! U : K ≃ₗᵢ[𝕜] L, ∀ s, U (j s) = k s) ∧
          IntegratesOperators μ S j) := by
  sorry

end OMA.S_mse_2378141
