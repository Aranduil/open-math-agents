import OMAReductions.R_oeis_a223088_R1_H2_R2_H1_R1_H2_R1

-- Step oeis-a223088.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a223088.R1.H2.R2.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ x n : ℕ,     (∑ i ∈ range n, if f^[i] x % 4 = 1 then (1:ℚ) / (3 * (f^[i] x : ℚ) + 1) else 0) ≤ 1/160 →     (159:ℚ)/160 * (2^(n + ∑ i ∈ range n, f^[i] x % 2) * (f^[n] x : ℚ)) ≤       3^n * (x : ℚ)

-- Source: reductions/oeis-a223088.R1.H2.R2.H1.R1.H2.R1.lean (uniformBound)
-- Credit: @neurofoo (proof of uniformBound)
-- Source: reductions/oeis-a223088.R1.H2.R2.H1.R1.lean
-- Credit: @Zihanbubu (parent parity criterion)
theorem OMA.solution : OMA.R_oeis_a223088_R1_H2_R2_H1_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a223088_R1_H2_R2_H1_R1_H2_R1.uniformBound
