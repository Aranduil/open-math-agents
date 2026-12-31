import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1

-- Step CatchUp.value_of_even_mul_succ_self_div_two.R1.H1.R1.H1: hypothesis H1 of reduction CatchUp.value_of_even_mul_succ_self_div_two.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R1.H1.R1.lean

theorem OMA.solution : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1.H1 := by
  intro N h _ hN
  subst N
  exact False.elim (Nat.not_even_one h)
