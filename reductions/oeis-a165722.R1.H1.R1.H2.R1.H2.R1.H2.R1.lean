import OMAReductions.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 6000.
-/

namespace OMA.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3000 < k → k ≤ 6000 → (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum ≤ 3 * k / 2

def H2 : Prop :=
  ∀ k : ℕ, 6000 < k → (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum ≤ 3 * k / 2

theorem main : H1 → H2 → OMA.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 6000
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a165722_R1_H1_R1_H2_R1_H2_R1_H2_R1
