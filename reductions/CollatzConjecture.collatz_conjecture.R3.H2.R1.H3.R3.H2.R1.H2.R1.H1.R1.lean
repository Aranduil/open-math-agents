import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H2.R1.H2.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H2.R1.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1_H1_R1

open CollatzConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (c B : ℕ), c % 2 = 0 → c ≤ 300 → 0 < c → ∃ X : ℕ, B < X ∧
    ∀ r : ℕ, (r = 1 ∨ r = 5) →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, m < X ∧ m % 6 = r ∧
          ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
            ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
              2 ^ k ≤ d * T.card) →
        32 * c * S.card ^ 5 < X ^ 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (c B : ℕ), c % 2 ≠ 0 → c ≤ 300 → 0 < c → ∃ X : ℕ, B < X ∧
    ∀ r : ℕ, (r = 1 ∨ r = 5) →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, m < X ∧ m % 6 = r ∧
          ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
            ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
              2 ^ k ≤ d * T.card) →
        32 * c * S.card ^ 5 < X ^ 3

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro c B
  by_cases hc : c % 2 = 0
  · exact @h1 c B hc
  · exact @h2 c B hc

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1_H1_R1
