import OMAReductions.R_oeis_a274605_R2_H3_R1_H2_R1

/-!
Refine H2 at k = 97072.
-/

namespace OMA.R_oeis_a274605_R2_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a274605

def H1 : Prop :=
  ∀ k : ℕ, 48536 < k → k ≤ 97072 → Odd k → ¬ IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 97072 < k → Odd k → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a274605_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 97072
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a274605_R2_H3_R1_H2_R1_H2_R1
