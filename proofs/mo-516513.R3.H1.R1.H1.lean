import OMAReductions.R_mo_516513_R3_H1_R1

-- Step mo-516513.R3.H1.R1.H1: vacuous: no odd n <= 300 is abundant (the least odd abundant number is 945); kernel check per case.

theorem OMA.solution : OMA.R_mo_516513_R3_H1_R1.H1 := by
  intro n hn hodd hab
  exfalso
  unfold OMA.S_mo_516513.IsAbundant at hab
  interval_cases n <;> revert hodd hab <;> decide +kernel
