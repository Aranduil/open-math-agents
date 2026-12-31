-- corrects: arxiv-2606.29993
import Mathlib

/-!
Weighted velocity averaging on the flat torus

Source: https://arxiv.org/abs/2606.29993 (Figure 1 and Theorem 1.2)
Formalization: AI-generated

This asks for sufficiency at the scale-invariant spatial exponent, with
finite p and time on the whole real line. The torus is represented by
periodic lifts, with normalized integration over the unit cube.

We state the bound on continuous complex tests of compact velocity support.
These are dense in the weighted mixed-norm space with zero spatial mean:
truncate velocities to compact annuli, approximate there by continuous
tests, then subtract the spatial mean, a bounded projection correction.
Thus the estimate asks for bounded extension from tests, without requiring
an absolutely convergent velocity integral on every element of the space.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2606_29993_c2

abbrev Space (d : ℕ) := Fin d → ℝ

noncomputable def torusMeasure (d : ℕ) : Measure (Space d) :=
  volume.restrict {x : Space d | ∀ i, 0 ≤ x i ∧ x i < 1}

def IsTest {d : ℕ} (f : Space d × Space d → ℂ) : Prop :=
  Continuous f ∧
  (∀ (k : Fin d → ℤ) (x v : Space d), f (x + (fun i => (k i : ℝ)), v) = f (x, v)) ∧
  (∃ K : Set (Space d), IsCompact K ∧ ∀ x v : Space d, v ∉ K → f (x, v) = 0) ∧
  (∀ v : Space d, (∫ x, f (x, v) ∂torusMeasure d) = 0)

noncomputable def density {d : ℕ} (f : Space d × Space d → ℂ)
    (z : ℝ × Space d) : ℂ :=
  ∫ v : Space d, f (z.2 - z.1 • v, v)

noncomputable def positiveLp {α : Type*} [MeasurableSpace α] (p : ℝ)
    (g : α → ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  (∫⁻ x, g x ^ p ∂μ) ^ (1 / p)

noncomputable def weightedNorm {d : ℕ} (a b γ : ℝ)
    (f : Space d × Space d → ℂ) : ℝ≥0∞ :=
  positiveLp a (fun v : Space d =>
    let r := Real.sqrt (∑ i, v i ^ 2)
    positiveLp b (fun x => ENNReal.ofReal (r ^ γ * ‖f (x, v)‖)) (torusMeasure d))
    volume

theorem main :
    ∀ (d : ℕ) (p a : ℝ), 2 ≤ d → 2 < p → p / (p - 1) < a → a ≤ p →
      let b : ℝ := (d : ℝ) * p / ((d : ℝ) + 1)
      let γ : ℝ := (d : ℝ) * (1 - 1 / a) - 1 / p
      ∃ C : ℝ, 0 < C ∧ ∀ f : Space d × Space d → ℂ, IsTest f →
        positiveLp p (fun z => ENNReal.ofReal ‖density f z‖)
          ((volume : Measure ℝ).prod (torusMeasure d)) ≤
            ENNReal.ofReal C * weightedNorm a b γ f := by
  sorry

end OMA.S_arxiv_2606_29993_c2
