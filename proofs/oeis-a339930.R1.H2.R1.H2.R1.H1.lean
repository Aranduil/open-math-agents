import OMAReductions.R_oeis_a339930_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: reductions/oeis-a339930.R1.H2.R1.H2.R1.lean by @Zihanbubu, theorem pathBound.
-- This file registers that existing proof at the H1 leaf.

theorem OMA.solution : OMA.R_oeis_a339930_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a339930_R1_H2_R1_H2_R1.pathBound
