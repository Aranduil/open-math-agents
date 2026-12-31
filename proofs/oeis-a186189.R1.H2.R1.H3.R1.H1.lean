import OMAReductions.R_oeis_a186189_R1_H2_R1_H3_R1

/-!
# Proof of oeis-a186189.R1.H2.R1.H3.R1.H1

The reduction already proves `H1` unconditionally as `propagate`.
-/

theorem OMA.solution : OMA.R_oeis_a186189_R1_H2_R1_H3_R1.H1 :=
  OMA.R_oeis_a186189_R1_H2_R1_H3_R1.propagate
