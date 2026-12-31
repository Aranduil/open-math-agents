import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5bd381560a18ef7cdfc2217b7a851b0badc4a3d/reductions/CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n k he hn _ _ hmin
  have h : n ≤ CollatzConjecture.collatzStep n := hmin 1
  rw [CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr he)] at h
  have bad : False := by omega
  exact bad.elim
