import OMAReductions.R_Erdos120_erdos_120_R1_H2_R3

-- Reduction Erdos120.erdos_120.R1.H2.R3.H2.R1 of step Erdos120.erdos_120.R1.H2.R3.H2
-- Credit: @adavidzh

open Filter Topology MeasureTheory Erdos120
open scoped ENNReal

namespace OMA.R_Erdos120_erdos_120_R1_H2_R3_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℝ), Function.Injective u → (∀ n : ℕ, 0 < u n) →
    (∀ n : ℕ, ((n : ℝ) + 2) * u (n+1) < u n) →
    ∀ B : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ m N : ℕ, ∃ l r : Fin m → ℝ,
      (∑ i : Fin m, ENNReal.ofReal (r i - l i)) < ε ∧
      ∀ x c : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → c ≠ 0 →
        |c| ≤ B → |c⁻¹| ≤ B →
        ∃ j : Fin N, ∃ i : Fin m, x + c * (u j - u 0) ∈ Set.Ioo (l i) (r i)

/-- Second half. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℝ), ¬ Function.Injective u → (∀ n : ℕ, 0 < u n) →
    (∀ n : ℕ, ((n : ℝ) + 2) * u (n+1) < u n) →
    ∀ B : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ m N : ℕ, ∃ l r : Fin m → ℝ,
      (∑ i : Fin m, ENNReal.ofReal (r i - l i)) < ε ∧
      ∀ x c : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → c ≠ 0 →
        |c| ≤ B → |c⁻¹| ≤ B →
        ∃ j : Fin N, ∃ i : Fin m, x + c * (u j - u 0) ∈ Set.Ioo (l i) (r i)

theorem main : H1 → H2 →
    OMA.R_Erdos120_erdos_120_R1_H2_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro u
  by_cases hc : Function.Injective u
  · exact @h1 u hc
  · exact @h2 u hc

end OMA.R_Erdos120_erdos_120_R1_H2_R3_H2_R1
