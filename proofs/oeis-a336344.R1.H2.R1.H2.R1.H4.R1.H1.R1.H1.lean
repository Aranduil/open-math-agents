import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1_H1_R1

/-!
No n in [71, 221] survives the modular filters.
-/

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro n hlo hhi h32 h3 h9 _ _ _ h256 h2048
  exfalso
  have h : n = 94 ∨ n = 126 ∨ n = 158 ∨ n = 190 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact h9 (by decide)
  · exact h3 (by decide)
  · exact h2048 (by decide)
  · exact h256 (by decide)
