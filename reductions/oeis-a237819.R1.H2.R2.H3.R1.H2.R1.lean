import OMAReductions.R_oeis_a237819_R1_H2_R2_H3_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a237819_R1_H2_R2_H3_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → 10 ^ 21 < n →
    ∃ q : ℕ, q.Prime ∧ (2 * q + 1).Prime ∧ q ^ 2 ≤ n ∧
      max 65536 q ≤ n - q ^ 2 ∧ (n - q ^ 2) ^ 10 ≤ q ^ 19

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → 10 ^ 21 < n →
    ∃ q : ℕ, q.Prime ∧ (2 * q + 1).Prime ∧ q ^ 2 ≤ n ∧
      max 65536 q ≤ n - q ^ 2 ∧ (n - q ^ 2) ^ 10 ≤ q ^ 19

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237819_R1_H2_R2_H3_R1_H2_R1
