import OMAReductions.R_Erdos30_erdos_30_R1_H2_R1_H3_R1

/-!
# Proof of `Erdos30.erdos_30.R1.H2.R1.H3.R1.H1`

The hypothesis `H1` assumes both `ε < 0` and `0 < ε` for a real number `ε`,
which is contradictory by strict order asymmetry (`lt_asymm`).
-/

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H2_R1_H3_R1.H1 := by
  intro ε hneg hpos
  exact absurd hpos (lt_asymm hneg)
