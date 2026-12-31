import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R3.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ ∀ K : ℕ,
    (∑ k ∈ Finset.range K,
      (({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
        ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
         (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 2) = 1)) ∧
        ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
           (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 1) = 1))} : Set ℕ).ncard : ℝ) /
      (2 ^ k : ℝ)) ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ ∀ K : ℕ,
    (∑ k ∈ Finset.range K,
      (({n : ℕ | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
        ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
         (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 2) = 1)) ∧
        ¬ ((∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n) = 1) ↔
           (∃ t : ℕ, CollatzConjecture.collatzStep^[t] (2 * n + 1) = 1))} : Set ℕ).ncard : ℝ) /
      (2 ^ k : ℝ)) ≤ C

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R1_H2_R1
