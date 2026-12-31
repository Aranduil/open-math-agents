import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1
-- Credit: @sashaMSU

-- Related one-step lemma by @Twalways.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d2b74877b70139864c2123b58ce7d919eaa55670/reductions/CollatzConjecture.collatz_conjecture.R2.lean#L73-L76 (via LTS Wiki)
theorem OMA.halve_lt (n : ℕ) (hn : 0 < n) (he : n % 2 = 0) :
    CollatzConjecture.collatzStep n < n := by
  rw [CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr he)]
  exact Nat.div_lt_self hn (by decide)

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro n he hn _ _ _
  refine ⟨1, ?_⟩
  rw [Function.iterate_one]
  exact OMA.halve_lt n (by omega) he
