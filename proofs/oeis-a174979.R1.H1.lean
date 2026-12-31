import OMAReductions.R_oeis_a174979_R1

open OMA.S_oeis_a174979 in
theorem OMA.solution : OMA.R_oeis_a174979_R1.H1 := by
  intro n h1 h6
  interval_cases n <;> first
    | (refine ⟨[], [1], ?_⟩; norm_num [CubicDigits, concat, Nat.ofDigits]; done)
    | (refine ⟨[1], [1], ?_⟩; norm_num [CubicDigits, concat, Nat.ofDigits]; done)
    | (refine ⟨[1], [], ?_⟩; norm_num [CubicDigits, concat, Nat.ofDigits])
