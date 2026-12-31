import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R2.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R2.H2.R1.H2
-- Credit: @adavidzh

open Function Finset CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2_H2_R1_H2_R1

open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (n k o e : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 100000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    971 ≤ o → 1539 ≤ e → 2510 ≤ k → o + e = k →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun x => x % 2 = 1)).card
    let E := (S.filter (fun x => ¬ x % 2 = 1)).card
    971 ≤ O → 3^O < 2^E →
    (2^E)^6 * (n-1) ≤ (3^O)^6 * (n-1+2*O) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k o e : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 100000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    971 ≤ o → 1539 ≤ e → 2510 ≤ k → o + e = k →
    3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun x => x % 2 = 1)).card
    let E := (S.filter (fun x => ¬ x % 2 = 1)).card
    971 ≤ O → 3^O < 2^E →
    (2^E)^6 * (n-1) ≤ (3^O)^6 * (n-1+2*O) →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k o e
  by_cases hc : n % 2 = 0
  · exact @h1 n k o e hc
  · exact @h2 n k o e hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2_H2_R1_H2_R1
