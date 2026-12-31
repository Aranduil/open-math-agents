import OMAReductions.R_oeis_a223087_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a223087.R1.H2.R1.H2.R1.H1` using the prefix lower bound `prefix_bound`
established in the reduction module.
-/

theorem OMA.solution : OMA.R_oeis_a223087_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a223087_R1_H2_R1_H2_R1.prefix_bound
