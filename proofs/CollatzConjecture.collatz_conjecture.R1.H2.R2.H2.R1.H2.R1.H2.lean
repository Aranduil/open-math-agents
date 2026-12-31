import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/reductions/CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro bs empty
  exact (empty ⟨bs⟩).elim
