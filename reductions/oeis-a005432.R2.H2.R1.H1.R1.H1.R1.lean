import OMAReductions.R_oeis_a005432_R2_H2_R1_H1_R1

/-!
Bisect H1 at j = 75.
-/

namespace OMA.R_oeis_a005432_R2_H2_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 75 → ∃ N : ℕ, ∀ n ≥ N,
    2 ^ (n ^ 2 * j) ≤ OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ∧
    OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ≤ 2 ^ (n ^ 2 * (j + 2))

def H2 : Prop :=
  ∀ j : ℕ, 75 < j → j ≤ 150 → ∃ N : ℕ, ∀ n ≥ N,
    2 ^ (n ^ 2 * j) ≤ OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ∧
    OMA.S_oeis_a005432.a n ^ (16 * (j + 1)) ≤ 2 ^ (n ^ 2 * (j + 2))

theorem main : H1 → H2 → OMA.R_oeis_a005432_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 j hhi
  by_cases h : j ≤ 75
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a005432_R2_H2_R1_H1_R1_H1_R1
