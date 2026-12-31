import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H1_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H3.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 600000 ≤ n → n ≤ 1574575419577561356470 → n < 3149150839155122112940 → ∃ i : ℕ, collatzStep^[i] n < n

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro n h0 h1
  exact absurd h0 h1
