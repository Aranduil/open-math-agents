import OMAReductions.R_oeis_a352627_R1_H1_R1

-- Step: oeis-a352627.R1.H1.R1.H1
-- Method: the bounded search of the sibling proof proofs/oeis-a352627.R1.H2.R1.H1.lean, which covers every n up to 2000.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a352627_R1_H1_R1.H1 := by
  intro n h k
  have : ∃ a ≤ n, ∃ c < 6, ∃ d < 4, ∃ b < 32, a ^ 2 + 2 * b ^ 2 + c ^ 4 + 4 * d ^ 4 + c ^ 2 * d ^ 2 = n := by
    interval_cases n <;> decide +kernel
  tauto
