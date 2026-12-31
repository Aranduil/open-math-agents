import OMAReductions.R_Erdos287_erdos_287_R3_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3_H3_R1_H2_R1.H1 := by
  intro B hlo hhi _
  refine ⟨277, by omega, by omega, ?_⟩
  intro n hn
  rcases hn with rfl | rfl
  · exact ⟨277, 2, 2, by norm_num, dvd_refl 277, by omega, by omega, by decide, by decide⟩
  · exact ⟨139, 4, 12, by norm_num, ⟨2, by norm_num⟩, by omega, by omega, by decide, by decide⟩
