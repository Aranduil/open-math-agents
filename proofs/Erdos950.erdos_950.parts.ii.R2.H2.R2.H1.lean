import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2_H2_R2

/-!
# Proof of Erdos950.erdos_950.parts.ii.R2.H2.R2.H1

The reduction already proves `H1` unconditionally as `H1_holds` via the weighted
sieve construction `extract`.
-/

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R2.H1 :=
  OMA.R_Erdos950_erdos_950_parts_ii_R2_H2_R2.H1_holds
