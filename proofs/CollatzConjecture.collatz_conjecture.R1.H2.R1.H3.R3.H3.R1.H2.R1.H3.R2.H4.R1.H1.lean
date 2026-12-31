import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H4.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H4.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f2a7b6e67c07987be2b41d64b9a2c2807764591/reductions/CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H4.R1.lean

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H4_R1.H1 := by
  intro n k he hn
  have drop : ∃ i : ℕ, (CollatzConjecture.collatzStep^[i]) n < n := by
    refine ⟨1, ?_⟩
    change CollatzConjecture.collatzStep n < n
    rw [CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr he)]
    omega
  intros
  exact drop
