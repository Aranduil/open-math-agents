import OMAReductions.R_oeis_a000959_R1_H2_R1_H4_R1

/-!
# Proof of `oeis-a000959.R1.H2.R1.H4.R1.H1`

The target statement is already established in `OMAReductions.R_oeis_a000959_R1_H2_R1_H4_R1`
as `first_sieve` by induction on `k`.
-/

theorem OMA.solution : OMA.R_oeis_a000959_R1_H2_R1_H4_R1.H1 :=
  OMA.R_oeis_a000959_R1_H2_R1_H4_R1.first_sieve
