import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

open CollatzConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 2000 < n → n % 256 ∈ ([31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
      223, 231, 239, 251, 255] : List ℕ) → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 2000 < n → n % 256 ∈ ([31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
      223, 231, 239, 251, 255] : List ℕ) → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
