import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at N = 1260.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1_H1_R1_H2_R1_H2_R1

open CatchUp

def H1 : Prop :=
  ∀ N : ℕ, 630 < N → N ≤ 1260 → Even (N * (N + 1) / 2) →
    valueAux (Finset.Icc 3 N) 0 1 false ≠ .win

def H2 : Prop :=
  ∀ N : ℕ, 1260 < N → Even (N * (N + 1) / 2) →
    valueAux (Finset.Icc 3 N) 0 1 false ≠ .win

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1260
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1_H1_R1_H2_R1_H2_R1
