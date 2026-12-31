import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1_H1_R1

/-!
No n in (221, 371] survives the modular filters.
-/

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro n hlo hhi h32 h3 h9 h27 _ _ h256
  exfalso
  have h : n = 222 ∨ n = 254 ∨ n = 286 ∨ n = 318 ∨ n = 350 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact h3 (by decide)
  · exact h9 (by decide)
  · exact h256 (by decide)
  · exact h3 (by decide)
  · exact h27 (by decide)
