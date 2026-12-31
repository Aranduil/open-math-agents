import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R2.H2.R2.H2.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R2.H2.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R1_H2_R1

open CollatzConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → N % 2 ≠ 0 → 300 < N → ∃ k : ℕ, ∀ n : ℕ, n ≤ N → 10000 ≤ n →
    n % 256 ∈ ([155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ t : ℕ, 1 ≤ t → ¬ 3 ∣ collatzStep^[t] n) →
    ∃ t : ℕ, t ≤ k ∧ collatzStep^[t] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → N % 2 ≠ 0 → 300 < N → ∃ k : ℕ, ∀ n : ℕ, n ≤ N → 10000 ≤ n →
    n % 256 ∈ ([155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ t : ℕ, 1 ≤ t → ¬ 3 ∣ collatzStep^[t] n) →
    ∃ t : ℕ, t ≤ k ∧ collatzStep^[t] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1_H2_R1_H2_R1
