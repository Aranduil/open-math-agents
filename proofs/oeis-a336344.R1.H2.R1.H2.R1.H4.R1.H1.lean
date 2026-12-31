import OMAReductions.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1

theorem OMA.solution :
    OMA.R_oeis_a336344_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn1 hn2 h32 h3 h9 h27 _ _ h256 h2048 _ _ _ _ _ _ _ _ _ _
  have hcases :
      n = 94 ∨ n = 126 ∨ n = 158 ∨ n = 190 ∨ n = 222 ∨
      n = 254 ∨ n = 286 ∨ n = 318 ∨ n = 350 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by decide) h9
  · omega
  · exact absurd (by decide) h2048
  · exact absurd (by decide) h256
  · omega
  · exact absurd (by decide) h9
  · exact absurd (by decide) h256
  · omega
  · omega
