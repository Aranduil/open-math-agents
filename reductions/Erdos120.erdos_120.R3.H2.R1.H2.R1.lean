import OMAReductions.R_Erdos120_erdos_120_R3_H2_R1

-- Reduction Erdos120.erdos_120.R3.H2.R1.H2.R1 of step Erdos120.erdos_120.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos120_erdos_120_R3_H2_R1_H2_R1

open MeasureTheory Set Erdos120

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℝ), A.Nonempty → (0 : ℝ) ∉ A → A.Infinite → ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
    (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
        ∃ x ∈ F, a * x + b ∈ U m

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℝ), ¬ A.Nonempty → (0 : ℝ) ∉ A → A.Infinite → ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
    (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
      ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
        ∃ x ∈ F, a * x + b ∈ U m

theorem main : H1 → H2 →
    OMA.R_Erdos120_erdos_120_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos120_erdos_120_R3_H2_R1_H2_R1
