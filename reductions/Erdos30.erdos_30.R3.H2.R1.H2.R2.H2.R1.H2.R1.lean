import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1

-- Reduction Erdos30.erdos_30.R3.H2.R1.H2.R2.H2.R1.H2.R1 of step Erdos30.erdos_30.R3.H2.R1.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m ^ 2 ∧ ∃ (A : Finset ℕ) (F : Finset (ℕ × ℕ)),
      (∀ a ∈ A, a < M) ∧ IsSidon (A : Set ℕ) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        b < a → d < c → a - b ≤ c - d → (a - b) + (c - d) = M → (a, b) ∈ F) ∧
      (m : ℝ) - (m : ℝ) ^ ε ≤ (A.card : ℝ) - (F.card : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m ^ 2 ∧ ∃ (A : Finset ℕ) (F : Finset (ℕ × ℕ)),
      (∀ a ∈ A, a < M) ∧ IsSidon (A : Set ℕ) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        b < a → d < c → a - b ≤ c - d → (a - b) + (c - d) = M → (a, b) ∈ F) ∧
      (m : ℝ) - (m : ℝ) ^ ε ≤ (A.card : ℝ) - (F.card : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R2_H2_R1_H2_R1
