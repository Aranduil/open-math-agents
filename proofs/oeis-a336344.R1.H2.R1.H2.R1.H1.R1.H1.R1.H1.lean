import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
No n in [71, 221] satisfies n % 32 = 6 and n % 27 in [0, 15, 24].
-/

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi h32 h27
  exfalso
  have h : n = 102 ∨ n = 134 ∨ n = 166 ∨ n = 198 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> exact absurd h27 (by decide)
