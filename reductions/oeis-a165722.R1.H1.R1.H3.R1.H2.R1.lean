import OMAReductions.R_oeis_a165722_R1_H1_R1_H3_R1

/-!
Refine H2 at k = 4400.
-/

namespace OMA.R_oeis_a165722_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 2200 < k → k ≤ 4400 → (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤
      3 * k - 3 * k / 2

def H2 : Prop :=
  ∀ k : ℕ, 4400 < k → (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤
      3 * k - 3 * k / 2

theorem main : H1 → H2 → OMA.R_oeis_a165722_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 4400
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a165722_R1_H1_R1_H3_R1_H2_R1
