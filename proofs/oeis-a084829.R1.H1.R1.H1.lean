import OMAReductions.R_oeis_a084829_R1_H1_R1

/-!
# Spherical Code Inner Product Certificates

This file establishes the elementary and fourth-moment inner product bounds
for spherical codes in `ℝ³` of sizes `m ∈ {2, 3, 4, 5, 6, 11, 12}` by
applying `OMA.R_oeis_a084829_R1_H1_R1.certificates`.
-/

theorem OMA.solution : OMA.R_oeis_a084829_R1_H1_R1.H1 :=
  OMA.R_oeis_a084829_R1_H1_R1.certificates
