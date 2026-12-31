import OMAReductions.R_oeis_a282058_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a282058_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a282058_R1_H1_R1_H1_R1_H1_R1.H2
  intro n hlo hn hodd h3 htri hk
  interval_cases n
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨17, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨17, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (hk (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨13, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨9, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨18, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨18, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨6, 4, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 0, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨18, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨6, 0, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨14, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨18, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 2, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, 0, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨9, 4, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 2, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨13, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨9, 0, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 3, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨18, 0, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 0, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨14, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨21, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨21, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨2, 1, 7, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨9, 2, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨17, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨18, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨21, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨14, 2, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨22, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨21, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨13, 0, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨22, 0, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨14, 4, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 3, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨22, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨21, 0, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨13, 2, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨22, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 0, 8, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨18, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 5, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 1, 8, by norm_num⟩
  · exact absurd hodd (by decide)
