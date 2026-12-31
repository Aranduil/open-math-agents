import OMAReductions.R_Erdos572_erdos_572_R3_H2_R1
import Mathlib

-- Target step: Erdos572.erdos_572.R3.H2.R1.H1 (OMA.R_Erdos572_erdos_572_R3_H2_R1.H1)
theorem OMA.solution : OMA.R_Erdos572_erdos_572_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos572_erdos_572_R3_H2_R1.H1
  intro k hk h0 h1
  exact absurd h0 h1
