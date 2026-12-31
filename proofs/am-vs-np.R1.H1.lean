import OMAReductions.R_am_vs_np_R1
import Mathlib

/-! An injective language would embed the infinite type of bit strings into Prop. -/

theorem OMA.solution : OMA.R_am_vs_np_R1.H1 := by
  intro L hL
  have : Finite (List Bool) := Finite.of_injective L hL
  exact (not_finite (List Bool)).elim
