import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d5987ffc13c396492d361c681c2abc9e36599fa/reductions/CollatzConjecture.collatz_conjecture.R1.H2.R3.H2.R2.H3.R1.H2.R1.lean

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro n r u t he h
  have hp : n % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (show 2 ∣ 1536 by decide), h]
  exact False.elim (by omega)
