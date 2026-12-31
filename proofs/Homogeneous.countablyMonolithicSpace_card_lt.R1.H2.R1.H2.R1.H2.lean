import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- An empty space is separable, so the hypotheses are contradictory.

theorem OMA.solution : OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1_H2_R1.H2 := by
  intro X _ hne _ _ _ _ hsep _ _
  exact absurd ⟨∅, Set.countable_empty, fun x => (hne ⟨x⟩).elim⟩ hsep
