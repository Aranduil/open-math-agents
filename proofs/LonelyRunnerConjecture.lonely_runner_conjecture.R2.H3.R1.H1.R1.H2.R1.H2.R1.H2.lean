import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @vika527
-- In the odd branch k + 1 is even and strictly greater than two.

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k hk hlow hp
  have hd : 2 ∣ k + 1 := by omega
  have he := (Nat.dvd_prime hp).mp hd
  omega
