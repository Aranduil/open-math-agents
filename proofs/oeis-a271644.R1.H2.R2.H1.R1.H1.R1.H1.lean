import OMAReductions.R_oeis_a271644_R1_H2_R2_H1_R1_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a271644_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro p lower upper hp hr
  rcases hr with hr | hr
  · have h : p = 10031 ∨ p = 10071 ∨ p = 10111 ∨ p = 10151 ∨ p = 10191 ∨ p = 10231 ∨ p = 10271 ∨ p = 10311 ∨ p = 10351 ∨ p = 10391 ∨ p = 10431 ∨ p = 10471 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨3, 38, 3, 93, by decide, by decide, 30, by decide⟩
    · exact ⟨5, 6, 17, 99, by decide, by decide, 60, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨1, 15, 21, 98, by decide, by decide, 69, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨1, 70, 69, 27, by decide, by decide, 116, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
  · have h : p = 10039 ∨ p = 10079 ∨ p = 10119 ∨ p = 10159 ∨ p = 10199 ∨ p = 10239 ∨ p = 10279 ∨ p = 10319 ∨ p = 10359 ∨ p = 10399 ∨ p = 10439 ∨ p = 10479 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 1, 46, 89, by decide, by decide, 91, by decide⟩
    · exact ⟨1, 58, 33, 75, by decide, by decide, 94, by decide⟩
    · exact absurd hp (by norm_num)
    · exact ⟨3, 50, 75, 45, by decide, by decide, 120, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨1, 26, 79, 59, by decide, by decide, 116, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
