import OMAReductions.R_wilson_countably_categorical_locally_nilpotent_groups_R1
import Mathlib.Tactic.Linarith

theorem OMA.solution : OMA.R_wilson_countably_categorical_locally_nilpotent_groups_R1.H2 := by
  unfold OMA.R_wilson_countably_categorical_locally_nilpotent_groups_R1.H2
  intro G _ _ hEmpty
  exfalso
  exact hEmpty ⟨1⟩
