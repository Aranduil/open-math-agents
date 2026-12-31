import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a059998.R2.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k : ℕ, 600 < k → k ≤ 1200 → 4000000 < 6*k →     (∀ p : ℕ, p < 752 → p.Prime → ¬ (6*k - p).Prime) →     ∃ a b : ℕ, a + b + 1 = k ∧ (6*a + 1).Prime ∧ (6*b + 5).Prime

theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k _ hk hlarge
  have h : 6 * k ≤ 4000000 := le_trans (Nat.mul_le_mul_left 6 hk) (by decide)
  exact (not_lt_of_ge h hlarge).elim
