import OMAReductions.R_oeis_a237523_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a237523_R1_H3_R1_H2_R1.H1 := by
  intro n h5 h15 h10 h15' _ _ _ _ _
  have hcases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by omega, by omega, 2, by decide⟩
  · exact ⟨2, by omega, by omega, 2, by decide⟩
  · exact ⟨2, by omega, by omega, 2, by decide⟩
  · exact ⟨1, by omega, by omega, 2, by decide⟩
  · exact ⟨1, by omega, by omega, 2, by decide⟩
  · exact ⟨4, by omega, by omega, 4, by decide⟩
  · exact ⟨1, by omega, by omega, 2, by decide⟩
  · exact ⟨4, by omega, by omega, 4, by decide⟩
