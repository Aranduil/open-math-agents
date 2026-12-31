import OMAReductions.R_oeis_a130694_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 44000.
-/

namespace OMA.R_oeis_a130694_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 22000 < k → k ≤ 44000 → OMA.S_oeis_a130694.P k

def H2 : Prop :=
  ∀ k : ℕ, 44000 < k → OMA.S_oeis_a130694.P k

theorem main : H1 → H2 → OMA.R_oeis_a130694_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 44000
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a130694_R1_H2_R1_H2_R1_H2_R1
