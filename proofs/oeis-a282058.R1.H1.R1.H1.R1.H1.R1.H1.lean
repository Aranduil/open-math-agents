import OMAReductions.R_oeis_a282058_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a282058_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a282058_R1_H1_R1_H1_R1_H1_R1.H1
  intro n hn hodd h3 htri hk
  interval_cases n
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨2, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨2, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (hk (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 0, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨5, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨5, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨6, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨6, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨6, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨9, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨9, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 0, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 0, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨9, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 0, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (hk (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨9, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 0, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (hk (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨13, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨9, 0, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 3, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 0, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact (htri ⟨14, by norm_num⟩).elim
  · exact absurd hodd (by decide)
  · exact ⟨14, 0, 0, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨6, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨13, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨9, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨10, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨14, 0, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨9, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 0, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨13, 0, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨6, 0, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact (h3 (by decide)).elim
  · exact absurd hodd (by decide)
  · exact ⟨1, 2, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
