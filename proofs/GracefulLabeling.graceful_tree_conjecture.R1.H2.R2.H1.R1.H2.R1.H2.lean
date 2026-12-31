import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- A tree is connected, so its vertex type is inhabited. -/

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro V _ _ T _ hempty htree
  exact (hempty htree.connected.nonempty).elim
