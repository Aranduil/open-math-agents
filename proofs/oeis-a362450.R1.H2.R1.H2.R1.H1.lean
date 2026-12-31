import OMAReductions.R_oeis_a362450_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a362450.R1.H2.R1.H2.R1.H1`

The target statement is already established in
`OMAReductions.R_oeis_a362450_R1_H2_R1_H2_R1` as `parity_pair`.
-/

theorem OMA.solution : OMA.R_oeis_a362450_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a362450_R1_H2_R1_H2_R1.parity_pair
