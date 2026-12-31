import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1

/-!
Refine H2 at q = 1200.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Function CollatzConjecture

def H1 : Prop :=
  ∀ q k u e v : ℕ, 600 < q → q ≤ 1200 → 8 ≤ q → q % 3 ≠ 2 →
    q % 16 ∉ ([4, 5, 9, 11, 13] : List ℕ) →
    138 + 19683 * q = 2 ^ k * u → u % 2 = 1 →
    3 ^ k * u = 2 ^ e * v + 1 → v % 2 = 1 →
    17 * e < 39 + 10 * k →
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e

def H2 : Prop :=
  ∀ q k u e v : ℕ, 1200 < q → 8 ≤ q → q % 3 ≠ 2 →
    q % 16 ∉ ([4, 5, 9, 11, 13] : List ℕ) →
    138 + 19683 * q = 2 ^ k * u → u % 2 = 1 →
    3 ^ k * u = 2 ^ e * v + 1 → v % 2 = 1 →
    17 * e < 39 + 10 * k →
    ∃ m : ℕ, 27 * m + 39 + 10 * k ≤
      44 * ((Finset.range m).filter (fun i => collatzStep^[i] v % 2 = 0)).card + 17 * e

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 q k u e v hlo
  by_cases h : q ≤ 1200
  · exact h1 q k u e v hlo h
  · exact h2 q k u e v (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
