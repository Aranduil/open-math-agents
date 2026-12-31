import OMAReductions.R_oeis_a363295_R1_H2_R1

-- Step oeis-a363295.R1.H2.R1.H1
-- Credit: @SultanovIlnur
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42ab6b437d6425e85901f6c0f149847a5d53c633/proofs/oeis-a363295.R1.H2.R1.H1.lean

open OMA.S_oeis_a363295

-- Even at 60 the unitary divisor sum only reaches equality.
private lemma bound : ∀ n < 301, n % 4 = 0 →
    (∑ d ∈ unitaryDivisors n, d) ≤ 2 * n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a363295_R1_H2_R1.H1 := by
  intro n hn h4 _ hw
  exact (bound n (by omega) h4).not_gt hw.1
