import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1

/-!
Bisect H1 band (311, 622] at N = 466.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1_H1_R1

open CatchUp

def H1 : Prop :=
  ∀ N : ℕ, 311 < N → N ≤ 466 → N % 4 = 3 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

def H2 : Prop :=
  ∀ N : ℕ, 466 < N → N ≤ 622 → N % 4 = 3 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 N hlo hhi
  by_cases h : N ≤ 466
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1_H2_R1_H1_R1
