import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1

/-!
Refine H2 at N = 1244.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1_H2_R1

open CatchUp

def H1 : Prop :=
  ∀ N : ℕ, 622 < N → N ≤ 1244 → N % 4 = 3 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

def H2 : Prop :=
  ∀ N : ℕ, 1244 < N → N % 4 = 3 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1244
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1_H2_R1
