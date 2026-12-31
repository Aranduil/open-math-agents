import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 1 < n → 0 < k → collatzStep^[k] n = n →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    let m := ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card
    2 ≤ m → n ≤ 2 ^ 100 * o ^ 21 → False

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 1 < n → 0 < k → collatzStep^[k] n = n →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    let m := ((Finset.range k).filter (fun i => collatzStep^[i] n % 4 = 1)).card
    2 ≤ m → n ≤ 2 ^ 100 * o ^ 21 → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
