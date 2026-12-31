import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42e87c101ea88d85c9338f491cde75678bb77a90/proofs/oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.lean
-- H1 := ∀ k : ℕ, 600 < k → k ≤ 1200 → 4000000 < 6*k + 2 → ¬ (3*k + 1).Prime →     (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 2 - p).Prime) →     ∃ a b : ℕ, a + b = k ∧ (6*a + 1).Prime ∧ (6*b + 1).Prime

theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk hlarge
  exact False.elim (by omega)
