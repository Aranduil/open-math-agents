import OMAReductions.R_oeis_a301601_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a301601_R1_H3_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a301601_R1_H3_R1_H1_R1.H1
  intro p h1 h2 hp
  unfold OMA.S_oeis_a301601.IsTerm
  interval_cases p
  · exact ⟨![79, 59, 52, 49, 41, 37, 28, 23, 21, 17, 13], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![88, 50, 43, 41, 41, 29, 27, 23, 7, 7, 7], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![95, 54, 53, 53, 49, 49, 32, 7, 5, 5, 5], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![99, 70, 35, 25, 23, 22, 19, 7, 5, 1, 1], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact ⟨![101, 68, 49, 47, 43, 37, 21, 19, 17, 7, 4], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![106, 59, 53, 49, 35, 34, 29, 19, 7, 3, 1], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact ⟨![107, 63, 61, 59, 49, 41, 31, 28, 22, 19, 17], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![112, 62, 56, 47, 46, 22, 22, 14, 6, 4, 2], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![126, 64, 56, 56, 52, 52, 50, 44, 34, 2, 1], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![130, 68, 68, 52, 38, 36, 35, 34, 28, 28, 20], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![136, 73, 70, 40, 38, 38, 38, 34, 28, 24, 14], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact ⟨![137, 85, 70, 59, 56, 51, 49, 29, 29, 25, 11], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![148, 86, 53, 42, 32, 14, 14, 10, 8, 8, 8], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact ⟨![149, 97, 61, 47, 46, 40, 35, 29, 21, 17, 7], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![155, 100, 67, 49, 35, 32, 31, 29, 21, 19, 1], by decide, by decide⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨![162, 82, 70, 70, 61, 58, 56, 52, 26, 20, 10], by decide, by decide⟩
  · exact absurd hp (by norm_num)
