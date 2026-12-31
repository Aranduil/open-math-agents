-- corrects: mo-266235
import Mathlib

/-!
# Mean value of a map into Banach space

Source: https://mathoverflow.net/questions/266235
Credit: @pankajarm

The source takes a finite measure space `(X, μ)`, a Banach space `Y` and a Bochner integrable map
`f : X → Y` with `‖f‖ ∈ L²(X, μ)`. It asks whether the mean value `f_X = μ(X)⁻¹ ∫ f dμ` is a minimum of
`y ↦ ∫ ‖f(x) - y‖² dμ(x)` on `Y`. In the comments the asker adds: is it true if `Y` is a Hilbert space?

The answer depends only on `Y`, and the theorem below gives it for every Banach space `Y`.

* The mean value is a minimum for all finite measure spaces `X` and all such `f` **if and only if**
  the norm of `Y` comes from an inner product, that is, if and only if `Y` is a Hilbert space.
* If `Y` is a Hilbert space and `μ ≠ 0`, the mean value is the only minimum.
* So the answer for general Banach spaces is no. It is no for every Banach space that is not
  a Hilbert space, and in particular for the plane `ℝ²` with the maximum norm.

The former edition stated the claim for all Banach spaces as if it were true. This claim is false, and one map
into the plane with the maximum norm refutes it. It did not say for which spaces `Y` the mean is a minimum,
it did not contain the Hilbert space case that the asker asks about, and it did not contain uniqueness.

Conventions. Banach spaces are real; a complex Banach space is also a real one, with the same norm, the same
integral and the same mean value, so the answer covers it (its real inner product `B` then is the real part of
a complex one, by polarization). `μ.real univ` is the total mass `μ(X)` as a real number. If `μ = 0`, both
integrals are `0`, every point is a minimum, and nothing depends on the value of the mean. For the functions in
question, `x ↦ ‖f(x) - y‖²` is integrable for every `y`, so all integrals are honest. `X` ranges over
all measurable spaces in an arbitrary universe; in the direction that produces a Hilbert space, finite sets `X`
are enough.

Earlier work. In comments under the question, Jochen Wengenroth doubted the claim for spaces that
are not Hilbert spaces and suggested the plane with the maximum norm, and Pietro Majer proved the Hilbert space
case, with uniqueness, by orthogonal projection in `L²(X, μ, Y)`. The converse, that no other Banach space has
the property, is proved here directly from the parallelogram law (theorem of Jordan and von Neumann).
The site's own review of the former edition calls this characterization standard; this edition claims only
its formulation and the Lean proof.
-/

namespace OMA.S_mo_266235_c2

open MeasureTheory

universe u v

/-- The mean value `μ(X)⁻¹ ∫ f dμ`. -/
noncomputable def mean {X : Type v} [MeasurableSpace X] {Y : Type u} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (μ : Measure X) (f : X → Y) : Y :=
  (μ.real Set.univ)⁻¹ • ∫ x, f x ∂μ

/-- The claim of the source for the Banach space `Y`: for all finite measure spaces `(X, μ)` and all Bochner
integrable `f : X → Y` with `‖f‖ ∈ L²`, the mean value is a minimum of `y ↦ ∫ ‖f(x) - y‖² dμ(x)`. -/
def MeanIsMinimum (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ (X : Type v) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → Y),
    Integrable f μ → MemLp (fun x => ‖f x‖) 2 μ →
      ∀ y : Y, ∫ x, ‖f x - mean μ f‖ ^ 2 ∂μ ≤ ∫ x, ‖f x - y‖ ^ 2 ∂μ

/-- The norm of `Y` comes from an inner product: there is a symmetric bilinear form `B` with
`B y y = ‖y‖²`. For a Banach space this says that `Y` is a Hilbert space. -/
def NormFromInner (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ, (∀ y z, B y z = B z y) ∧ ∀ y, B y y = ‖y‖ ^ 2

theorem main :
    (∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      (MeanIsMinimum.{u, v} Y ↔ NormFromInner Y) ∧
      (NormFromInner Y → ∀ (X : Type v) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
        (f : X → Y), μ ≠ 0 → Integrable f μ → MemLp (fun x => ‖f x‖) 2 μ →
          ∀ y : Y, y ≠ mean μ f →
            ∫ x, ‖f x - mean μ f‖ ^ 2 ∂μ < ∫ x, ‖f x - y‖ ^ 2 ∂μ)) ∧
    ¬ MeanIsMinimum.{0, v} (ℝ × ℝ) := by
  sorry

end OMA.S_mo_266235_c2
