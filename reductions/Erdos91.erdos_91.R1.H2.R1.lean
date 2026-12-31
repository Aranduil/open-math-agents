import OMAReductions.R_Erdos91_erdos_91_R1

-- Reduction Erdos91.erdos_91.R1.H2.R1 of step Erdos91.erdos_91.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos91_erdos_91_R1_H2_R1

open Finset EuclideanGeometry Filter

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
    A.card = n ∧ B.card = n ∧ (0 : ℝ²) ∈ A ∧ (0 : ℝ²) ∈ B ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances A ≤ distinctDistances C) ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances B ≤ distinctDistances C) ∧
    ¬ ∃ f : ℝ² ≃ᵈ ℝ², (f '' (A : Set ℝ²)) = (B : Set ℝ²)

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
    A.card = n ∧ B.card = n ∧ (0 : ℝ²) ∈ A ∧ (0 : ℝ²) ∈ B ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances A ≤ distinctDistances C) ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances B ≤ distinctDistances C) ∧
    ¬ ∃ f : ℝ² ≃ᵈ ℝ², (f '' (A : Set ℝ²)) = (B : Set ℝ²)

theorem main : H1 → H2 →
    OMA.R_Erdos91_erdos_91_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos91_erdos_91_R1_H2_R1
