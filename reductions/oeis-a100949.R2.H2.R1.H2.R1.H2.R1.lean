import OMAReductions.R_oeis_a100949_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 49200.
-/

namespace OMA.R_oeis_a100949_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a100949

def H1 : Prop :=
  ∀ n : ℕ, 24600 < n → n ≤ 49200 → Even n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 49200 < n → Even n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a100949_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 49200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a100949_R2_H2_R1_H2_R1_H2_R1
