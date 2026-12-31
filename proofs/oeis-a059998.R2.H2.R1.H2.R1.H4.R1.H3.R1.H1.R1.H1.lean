import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

-- Step oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H3.R1.H1.R1
-- Credit: @thatoneguy006
-- H1 := ∀ k : ℕ, k ≤ 150 → 4000000 < 6*k + 4 → ¬ (3*k + 2).Prime →     (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k + 4 - p).Prime) →     ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 5).Prime ∧ (6*b + 5).Prime

theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro k hsmall hlarge
  omega
