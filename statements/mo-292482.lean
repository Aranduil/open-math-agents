import Mathlib

/-!
# Gagliardo–Nirenberg inequality on annuli

Source: https://mathoverflow.net/questions/292482
Credit: @Aranduil

The author allows the constant to depend on the radii. The first assertion is the
proposed inequality after subtracting the average. The second records the question
about omitting the average, for positive interpolation exponent.

For finite p ≥ 1 we use the smooth-approximation characterization of W¹ᵖ on an
open set (the Meyers–Serrin theorem). The operator norm of the real differential on
Euclidean space is the Euclidean norm of the gradient. Extended Lᵖ seminorms also
cover the source's full range τ > 0.
-/

namespace OMA.S_mo_292482

open Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def annulus (d : ℕ) (r R : ℝ) : Set (Space d) :=
  {x | r < ‖x‖ ∧ ‖x‖ < R}

/-- The function and its first weak differential lie in Lᵖ on the open set D. -/
def SobolevOn {d : ℕ} (D : Set (Space d)) (p : ℝ≥0∞)
    (u : Space d → ℝ) (g : Space d → Space d →L[ℝ] ℝ) : Prop :=
  let μ := volume.restrict D
  MemLp u p μ ∧ MemLp g p μ ∧
    ∃ v : ℕ → Space d → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (v j) D ∧ MemLp (v j) p μ ∧ MemLp (fderiv ℝ (v j)) p μ) ∧
      Tendsto (fun j => eLpNorm (v j - u) p μ) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fderiv ℝ (v j) - g) p μ) atTop (𝓝 0)

theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ r R p q τ a : ℝ,
      0 < r → r < R → 1 ≤ p → 1 ≤ q → 0 < τ → a ∈ Icc 0 1 →
      1 / τ = a * (1 / p - 1 / (d : ℝ)) + (1 - a) / q →
      let D := annulus d r R
      let μ := volume.restrict D
      let P := ENNReal.ofReal p
      let Q := ENNReal.ofReal q
      let T := ENNReal.ofReal τ
      (∃ C : ℝ≥0, ∀ (u : Space d → ℝ) (g : Space d → Space d →L[ℝ] ℝ),
        SobolevOn D P u g → MemLp u Q μ →
        let u₀ := fun x => u x - ⨍ y in D, u y
        eLpNorm u₀ T μ ≤ (C : ℝ≥0∞) * eLpNorm g P μ ^ a * eLpNorm u₀ Q μ ^ (1 - a)) ∧
      (0 < a → ∀ C : ℝ≥0, ∃ (u : Space d → ℝ) (g : Space d → Space d →L[ℝ] ℝ),
        SobolevOn D P u g ∧ MemLp u Q μ ∧
        (C : ℝ≥0∞) * eLpNorm g P μ ^ a * eLpNorm u Q μ ^ (1 - a) < eLpNorm u T μ) := by
  sorry

end OMA.S_mo_292482
