import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H2_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H3.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R2.H3.R1.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 1574575419577561356470 < n → n ≤ 3149150839155122712940 → n < 3149150839155122112940 → ∃ i : ℕ, collatzStep^[i] n < n

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hEven hLow _ _
  refine ⟨1, ?_⟩
  change CollatzConjecture.collatzStep n < n
  rw [CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr hEven)]
  exact Nat.div_lt_self (by omega) (by decide)
