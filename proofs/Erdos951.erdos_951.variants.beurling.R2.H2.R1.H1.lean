import OMAReductions.R_Erdos951_erdos_951_variants_beurling_R2_H2_R1
import Mathlib

/-!
A Beurling prime system starts strictly above one, so the lower branch is empty.
-/

theorem OMA.solution : OMA.R_Erdos951_erdos_951_variants_beurling_R2_H2_R1.H1 := by
  intro a h₀ ha
  exact (not_lt_of_ge h₀ ha.1).elim
