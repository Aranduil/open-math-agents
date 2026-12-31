import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H1_R1

-- Step CatchUp.value_of_even_mul_succ_self_div_two.R2.H1.R1.H1: hypothesis H1 of reduction CatchUp.value_of_even_mul_succ_self_div_two.R2.H1.R1
-- Credit: @huurou
-- H1 := ∀ N : ℕ, Even (N * (N + 1) / 2) → 1 ≤ N → N = 1 → CatchUp.valueAux ((Finset.Icc 1 N).erase 1) 0 1 false ≠ CatchUp.Outcome.win

theorem OMA.solution : OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H1_R1.H1 := by
  rintro N ⟨k, hk⟩ _ rfl
  omega
