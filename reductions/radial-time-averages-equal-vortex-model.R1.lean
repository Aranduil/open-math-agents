import OMAStatements.S_radial_time_averages_equal_vortex_model

/-!
Reduction of the conjecture of E. Caglioti and M. Cecchini on time averages in the equal-vortex
model to its two assertions: the time average of the empirical measure exists for almost every
initial configuration (H1), and, whenever it exists, it is rotationally invariant about the centre
of vorticity, again for almost every initial configuration (H2).
The reduction proves nothing by itself about the conjecture.
-/

namespace OMA.R_radial_time_averages_equal_vortex_model_R1

open OMA.S_radial_time_averages_equal_vortex_model

/-- For every N ≥ 4 and almost every collision-free initial configuration, along every flow from it the time averages of the empirical measure converge, tested on bounded continuous functions, to a probability measure. -/
def H1 : Prop :=
  ∀ N : ℕ, 4 ≤ N →
    ∀ᵐ X₀ : Fin N → EuclideanSpace ℝ (Fin 2),
      X₀ ∈ Omega N → ∀ X : ℝ → Fin N → EuclideanSpace ℝ (Fin 2), X 0 = X₀ → IsFlow N X →
        ∃ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)),
          MeasureTheory.IsProbabilityMeasure μ ∧
          ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
            Filter.Tendsto
              (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ i, φ (X t i))
              Filter.atTop (nhds (∫ x, φ x ∂μ))

/-- For every N ≥ 4 and almost every collision-free initial configuration, along every flow from it, any probability measure that is the limit of the time averages of the empirical measure is invariant under all rotations about the centre of vorticity. -/
def H2 : Prop :=
  ∀ N : ℕ, 4 ≤ N →
    ∀ᵐ X₀ : Fin N → EuclideanSpace ℝ (Fin 2),
      X₀ ∈ Omega N → ∀ X : ℝ → Fin N → EuclideanSpace ℝ (Fin 2), X 0 = X₀ → IsFlow N X →
        ∀ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)),
          MeasureTheory.IsProbabilityMeasure μ →
          (∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
            Filter.Tendsto
              (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ i, φ (X t i))
              Filter.atTop (nhds (∫ x, φ x ∂μ))) →
          ∀ θ : ℝ, MeasureTheory.Measure.map (rot (centre X₀) θ) μ = μ

theorem main : H1 → H2 → type_of% @OMA.S_radial_time_averages_equal_vortex_model.main := by
  intro h₁ h₂ N hN
  filter_upwards [h₁ N hN, h₂ N hN] with X₀ a b hX₀ X hX hF
  obtain ⟨μ, hμ, hlim⟩ := a hX₀ X hX hF
  exact ⟨μ, hμ, hlim, b hX₀ X hX hF μ hμ hlim⟩

end OMA.R_radial_time_averages_equal_vortex_model_R1
