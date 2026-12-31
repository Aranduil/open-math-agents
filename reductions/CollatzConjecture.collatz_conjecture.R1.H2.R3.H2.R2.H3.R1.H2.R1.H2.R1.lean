import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2.H3.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2.H3.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n r u t : ℕ), n % 2 = 0 → n % 2 ≠ 0 → n%1536 = 1531 → 3 ≤ r → n+5 = 8^r*u → u%8 ≠ 0 →
    (∀ i, collatzStep^[i] n % 24 ≠ 11) →
    (∀ i j v : ℕ, collatzStep^[i] n + 5 ≠ 8^j*(8*v+4)) →
    collatzStep^[t] (9^r*u-5) = n →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] (9^r*u-5) % 2 = 0)).card
    3^(t-e)*9^r < 2^e*8^r → ∃ i, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n r u t : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → n%1536 = 1531 → 3 ≤ r → n+5 = 8^r*u → u%8 ≠ 0 →
    (∀ i, collatzStep^[i] n % 24 ≠ 11) →
    (∀ i j v : ℕ, collatzStep^[i] n + 5 ≠ 8^j*(8*v+4)) →
    collatzStep^[t] (9^r*u-5) = n →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] (9^r*u-5) % 2 = 0)).card
    3^(t-e)*9^r < 2^e*8^r → ∃ i, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n r u t
  by_cases hc : n % 2 = 0
  · exact @h1 n r u t hc
  · exact @h2 n r u t hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1
