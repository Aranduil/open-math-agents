import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro n lo hi ⟨k, rfl⟩
  have hk : 2 ≤ k := by omega
  have hk' : k ≤ 51 := by omega
  interval_cases k
  · exact ⟨1, 2, 3, by decide +kernel⟩
  · exact ⟨1, 2, 6, by decide +kernel⟩
  · exact ⟨1, 2, 9, by decide +kernel⟩
  · exact ⟨1, 3, 11, by decide +kernel⟩
  · exact ⟨1, 2, 15, by decide +kernel⟩
  · exact ⟨1, 2, 18, by decide +kernel⟩
  · exact ⟨1, 2, 21, by decide +kernel⟩
  · exact ⟨1, 3, 23, by decide +kernel⟩
  · exact ⟨1, 3, 26, by decide +kernel⟩
  · exact ⟨1, 2, 30, by decide +kernel⟩
  · exact ⟨1, 2, 33, by decide +kernel⟩
  · exact ⟨1, 3, 35, by decide +kernel⟩
  · exact ⟨1, 2, 39, by decide +kernel⟩
  · exact ⟨1, 3, 41, by decide +kernel⟩
  · exact ⟨1, 6, 41, by decide +kernel⟩
  · exact ⟨1, 2, 48, by decide +kernel⟩
  · exact ⟨1, 3, 50, by decide +kernel⟩
  · exact ⟨1, 2, 54, by decide +kernel⟩
  · exact ⟨1, 3, 56, by decide +kernel⟩
  · exact ⟨1, 6, 56, by decide +kernel⟩
  · exact ⟨1, 2, 63, by decide +kernel⟩
  · exact ⟨1, 3, 65, by decide +kernel⟩
  · exact ⟨1, 2, 69, by decide +kernel⟩
  · exact ⟨1, 5, 69, by decide +kernel⟩
  · exact ⟨1, 2, 75, by decide +kernel⟩
  · exact ⟨1, 2, 78, by decide +kernel⟩
  · exact ⟨1, 5, 78, by decide +kernel⟩
  · exact ⟨1, 3, 83, by decide +kernel⟩
  · exact ⟨1, 3, 86, by decide +kernel⟩
  · exact ⟨1, 2, 90, by decide +kernel⟩
  · exact ⟨1, 5, 90, by decide +kernel⟩
  · exact ⟨1, 3, 95, by decide +kernel⟩
  · exact ⟨1, 2, 99, by decide +kernel⟩
  · exact ⟨1, 5, 99, by decide +kernel⟩
  · exact ⟨1, 2, 105, by decide +kernel⟩
  · exact ⟨1, 5, 105, by decide +kernel⟩
  · exact ⟨1, 8, 105, by decide +kernel⟩
  · exact ⟨1, 2, 114, by decide +kernel⟩
  · exact ⟨1, 3, 116, by decide +kernel⟩
  · exact ⟨1, 2, 120, by decide +kernel⟩
  · exact ⟨1, 5, 120, by decide +kernel⟩
  · exact ⟨1, 3, 125, by decide +kernel⟩
  · exact ⟨1, 3, 128, by decide +kernel⟩
  · exact ⟨1, 3, 131, by decide +kernel⟩
  · exact ⟨1, 2, 135, by decide +kernel⟩
  · exact ⟨1, 6, 134, by decide +kernel⟩
  · exact ⟨1, 3, 140, by decide +kernel⟩
  · exact ⟨1, 5, 141, by decide +kernel⟩
  · exact ⟨1, 3, 146, by decide +kernel⟩
  · exact ⟨1, 6, 146, by decide +kernel⟩
