import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro n lo hi ⟨k, rfl⟩
  have hk : 52 ≤ k := by omega
  have hk' : k ≤ 101 := by omega
  interval_cases k
  · exact ⟨1, 2, 153, by decide +kernel⟩
  · exact ⟨1, 5, 153, by decide +kernel⟩
  · exact ⟨1, 3, 158, by decide +kernel⟩
  · exact ⟨1, 9, 155, by decide +kernel⟩
  · exact ⟨1, 2, 165, by decide +kernel⟩
  · exact ⟨1, 2, 168, by decide +kernel⟩
  · exact ⟨1, 5, 168, by decide +kernel⟩
  · exact ⟨1, 2, 174, by decide +kernel⟩
  · exact ⟨1, 5, 174, by decide +kernel⟩
  · exact ⟨1, 6, 176, by decide +kernel⟩
  · exact ⟨1, 2, 183, by decide +kernel⟩
  · exact ⟨1, 5, 183, by decide +kernel⟩
  · exact ⟨1, 2, 189, by decide +kernel⟩
  · exact ⟨1, 3, 191, by decide +kernel⟩
  · exact ⟨1, 6, 191, by decide +kernel⟩
  · exact ⟨1, 2, 198, by decide +kernel⟩
  · exact ⟨1, 3, 200, by decide +kernel⟩
  · exact ⟨1, 2, 204, by decide +kernel⟩
  · exact ⟨1, 5, 204, by decide +kernel⟩
  · exact ⟨1, 2, 210, by decide +kernel⟩
  · exact ⟨1, 11, 204, by decide +kernel⟩
  · exact ⟨1, 3, 215, by decide +kernel⟩
  · exact ⟨1, 2, 219, by decide +kernel⟩
  · exact ⟨1, 3, 221, by decide +kernel⟩
  · exact ⟨1, 86, 141, by decide +kernel⟩
  · exact ⟨1, 2, 228, by decide +kernel⟩
  · exact ⟨1, 3, 230, by decide +kernel⟩
  · exact ⟨1, 3, 233, by decide +kernel⟩
  · exact ⟨1, 6, 233, by decide +kernel⟩
  · exact ⟨1, 21, 221, by decide +kernel⟩
  · exact ⟨1, 6, 239, by decide +kernel⟩
  · exact ⟨1, 3, 245, by decide +kernel⟩
  · exact ⟨1, 2, 249, by decide +kernel⟩
  · exact ⟨1, 5, 249, by decide +kernel⟩
  · exact ⟨1, 6, 251, by decide +kernel⟩
  · exact ⟨1, 6, 254, by decide +kernel⟩
  · exact ⟨1, 9, 254, by decide +kernel⟩
  · exact ⟨1, 6, 260, by decide +kernel⟩
  · exact ⟨1, 8, 261, by decide +kernel⟩
  · exact ⟨1, 2, 270, by decide +kernel⟩
  · exact ⟨1, 2, 273, by decide +kernel⟩
  · exact ⟨1, 5, 273, by decide +kernel⟩
  · exact ⟨1, 3, 278, by decide +kernel⟩
  · exact ⟨1, 6, 278, by decide +kernel⟩
  · exact ⟨1, 6, 281, by decide +kernel⟩
  · exact ⟨1, 2, 288, by decide +kernel⟩
  · exact ⟨1, 5, 288, by decide +kernel⟩
  · exact ⟨1, 3, 293, by decide +kernel⟩
  · exact ⟨1, 3, 296, by decide +kernel⟩
  · exact ⟨1, 2, 300, by decide +kernel⟩
