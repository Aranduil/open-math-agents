import OMAReductions.R_oeis_a007063_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a007063.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007063.R1.H1.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (n T : ℕ) (z : ℕ → ℤ), (z T = 1 ∨ z T = -1) →     (∀ t < T, (z t ≠ -3 ∧ z (t+1) = 2 * z t - (4 * ((n:ℤ) + t) + 7)) ∨               (z t ≠ 3 ∧ z (t+1) = 2 * z t + (4 * ((n:ℤ) + t) + 7))) →     ∀ t < T, (3 ≤ z t → z (t+1) = 2 * z t - (4 * ((n:ℤ) + t) + 7)) ∧              (z t ≤ -3 → z (t+1) = 2 * z t + (4 * ((n:ℤ) + t) + 7))

-- Source: reductions/oeis-a007063.R1.H1.R1.H1.R1.H2.R1.lean (signed_bound)
-- Credit: @Zihanbubu (proof of signed_bound)
theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H2_R1.signed_bound
