import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H1_R1

-- Reduction Erdos1137.erdos_1137.R1.H2.R1.H1.R1.H2.R1 of step Erdos1137.erdos_1137.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∃ (X : ℕ), X % 2 = 0 ∧ ∀ x : ℕ, X ≤ x → Odd x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      2 * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- Second half. -/
def H2 : Prop :=
  ∃ (X : ℕ), X % 2 ≠ 0 ∧ ∀ x : ℕ, X ≤ x → Odd x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      2 * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨X, _hc, hrest⟩
  exact ⟨X, hrest⟩

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H1_R1_H2_R1
