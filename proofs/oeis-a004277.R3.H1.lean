import OMAReductions.R_oeis_a004277_R3

-- Step oeis-a004277.R3.H1: hypothesis H1 of reduction oeis-a004277.R3
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dc8479b6cab447c5335a6822cdc1d95790fcf037/reductions/oeis-a004277.R3.lean#L110
-- Credit: @joe-salamy-2 (H1_holds)
-- H1 := ∀ k : ℕ, 0 < k → Even k → k ≤ 280 → ∃ n : ℕ, primeGap n = k

theorem OMA.solution : OMA.R_oeis_a004277_R3.H1 := by
  exact OMA.R_oeis_a004277_R3.H1_holds
