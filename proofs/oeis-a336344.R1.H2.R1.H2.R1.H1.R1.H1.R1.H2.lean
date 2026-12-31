import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
No n in (221, 371] survives the modular filters.
-/

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi h32 h27 _ _ _ _ _ _ _ _ _ _ h361 _
  exfalso
  have h : n = 230 ∨ n = 262 ∨ n = 294 ∨ n = 326 ∨ n = 358 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact absurd h27 (by decide)
  · exact absurd h27 (by decide)
  · exact h361 (by decide)
  · exact absurd h27 (by decide)
  · exact absurd h27 (by decide)
