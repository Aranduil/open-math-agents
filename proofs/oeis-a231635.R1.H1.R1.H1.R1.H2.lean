import OMAReductions.R_oeis_a231635_R1_H1_R1_H1_R1

-- Credit: @vavo

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a231635_R1_H1_R1_H1_R1.H2 := by
  intro n lo hi h
  interval_cases n
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨11, by decide, 5, by decide +kernel⟩
  · exact ⟨127, by decide, 6, by decide +kernel⟩
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 16 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 37 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 29 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨131, by decide, 3, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨53, by decide, 3, by decide +kernel⟩
  · exact (h 38 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 89 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨67, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨137, by decide, 2, by decide +kernel⟩
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨13, by decide, 3, by decide +kernel⟩
  · exact (h 7 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨17, by decide, 5, by decide +kernel⟩
  · exact (h 10 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨97, by decide, 2, by decide +kernel⟩
  · exact ⟨73, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨59, by decide, 2, by decide +kernel⟩
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 27 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨149, by decide, 3, by decide +kernel⟩
  · exact (h 23 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 20 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨7, by decide, 2, by decide +kernel⟩
  · exact ⟨151, by decide, 6, by decide +kernel⟩
  · exact ⟨101, by decide, 3, by decide +kernel⟩
  · exact (h 76 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨5, by decide, 2, by decide +kernel⟩
  · exact ⟨17, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨5, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨11, by decide, 2, by decide +kernel⟩
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨107, by decide, 2, by decide +kernel⟩
  · exact (h 46 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 17 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 12 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 13 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨163, by decide, 10,  by decide, by decide, by decide, by norm_num⟩
  · exact ⟨109, by decide, 2, by decide +kernel⟩
  · exact ⟨41, by decide, 8, by decide +kernel⟩
  · exact (h 47 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨5, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨167, by decide, 2, by decide +kernel⟩
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 11 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 7 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 8 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 15 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨173, by decide, 3, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨71, by decide, 2, by decide +kernel⟩
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 21 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨179, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨19, by decide, 2, by decide +kernel⟩
  · exact ⟨181, by decide, 3, by decide +kernel⟩
  · exact (h 11 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 28 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 73 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨61, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨37, by decide, 2, by decide +kernel⟩
  · exact ⟨53, by decide, 3, by decide +kernel⟩
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 29 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨191, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 7 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨193, by decide, 9,  by decide, by decide, by decide, by norm_num⟩
  · exact (h 9 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨97, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨17, by decide, 2, by decide +kernel⟩
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 131 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨197, by decide, 6, by decide +kernel⟩
  · exact (h 79 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 18 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
