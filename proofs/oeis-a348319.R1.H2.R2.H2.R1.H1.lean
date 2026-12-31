import OMAReductions.R_oeis_a348319_R1_H2_R2_H2_R1

-- Credit: @ordinarybob

/-!
# Proof of oeis-a348319.R1.H2.R2.H2.R1.H1

The parent reduction `OMA.R_oeis_a348319_R1_H2_R2_H2_R1` already proves `H1` directly as `pin`
using `reflect` (prefix/suffix digit matching for palindromic sixth powers) and `gap`
(`v^6 + 10^(D - r) ≤ m^6` whenever `v < m` and `v % 10^r = m % 10^r`).
-/

theorem OMA.solution : OMA.R_oeis_a348319_R1_H2_R2_H2_R1.H1 :=
  OMA.R_oeis_a348319_R1_H2_R2_H2_R1.pin
