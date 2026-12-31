import OMAStatements.S_mo_199458

-- Reduction mo-199458.R1 of Approximation in the tensor square of a weakly exact von Neumann algebra
-- Credit: @adavidzh

namespace OMA.R_mo_199458_R1
open OMA.S_mo_199458
open scoped InnerProductSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H), Nonempty H → IsWeaklyExact M →
      ∀ (f : predual M →ₗ[ℂ] M.toStarSubalgebra),
        cbNorm f < ⊤ →
        (∀ ε : ℝ, 0 < ε → ∃ W : Submodule ℂ M.toStarSubalgebra,
          FiniteDimensional ℂ W ∧ quotientCbNorm W f < ENNReal.ofReal ε) →
        (∀ ε : ℝ, 0 < ε → ∃ V : Submodule ℂ (predual M),
          HasFiniteCodim V ∧ restrictCbNorm V f < ENNReal.ofReal ε) →
        ∃ fn : ℕ → predual M →ₗ[ℂ] M.toStarSubalgebra,
          (∀ n, cbNorm (fn n) < ⊤ ∧ FiniteDimensional ℂ (LinearMap.range (fn n))) ∧
          Filter.Tendsto (fun n => cbNorm (fn n - f)) Filter.atTop (nhds 0)

/-- Second half. -/
def H2 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H), ¬ Nonempty H → IsWeaklyExact M →
      ∀ (f : predual M →ₗ[ℂ] M.toStarSubalgebra),
        cbNorm f < ⊤ →
        (∀ ε : ℝ, 0 < ε → ∃ W : Submodule ℂ M.toStarSubalgebra,
          FiniteDimensional ℂ W ∧ quotientCbNorm W f < ENNReal.ofReal ε) →
        (∀ ε : ℝ, 0 < ε → ∃ V : Submodule ℂ (predual M),
          HasFiniteCodim V ∧ restrictCbNorm V f < ENNReal.ofReal ε) →
        ∃ fn : ℕ → predual M →ₗ[ℂ] M.toStarSubalgebra,
          (∀ n, cbNorm (fn n) < ⊤ ∧ FiniteDimensional ℂ (LinearMap.range (fn n))) ∧
          Filter.Tendsto (fun n => cbNorm (fn n - f)) Filter.atTop (nhds 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_199458.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro H _inst1 _inst2 _inst3 M
  by_cases hc : Nonempty H
  · exact @h1 H _inst1 _inst2 _inst3 M hc
  · exact @h2 H _inst1 _inst2 _inst3 M hc

end OMA.R_mo_199458_R1
