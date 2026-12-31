import OMAReductions.R_oeis_a231635_R1_H1_R1_H1_R1

-- Credit: @vavo

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a231635_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi h
  interval_cases n
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨53, by decide, 14, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨5, by decide, 2, by decide +kernel⟩
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 9 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨59, by decide, 2, by decide +kernel⟩
  · exact (h 7 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 8 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨11, by decide, 2, by decide +kernel⟩
  · exact ⟨61, by decide, 3, by decide +kernel⟩
  · exact (h 41 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨31, by decide, 2, by decide +kernel⟩
  · exact (h 25 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 14 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨5, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 7 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨67, by decide, 6, by decide +kernel⟩
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 34 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨71, by decide, 2, by decide +kernel⟩
  · exact (h 13 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨29, by decide, 2, by decide +kernel⟩
  · exact ⟨73, by decide, 3, by decide +kernel⟩
  · exact (h 21 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨37, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨11, by decide, 3, by decide +kernel⟩
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 23 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨83, by decide, 8, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 13 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 34 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 9 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨43, by decide, 5, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 25 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨59, by decide, 4, by decide +kernel⟩
  · exact ⟨89, by decide, 2, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨11, by decide, 2, by decide +kernel⟩
  · exact ⟨47, by decide, 8, by decide +kernel⟩
  · exact (h 9 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 10 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨101, by decide, 2, by decide +kernel⟩
  · exact (h 7 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨41, by decide, 3, by decide +kernel⟩
  · exact ⟨103, by decide, 3, by decide +kernel⟩
  · exact (h 9 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 16 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 11 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 14 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨107, by decide, 2, by decide +kernel⟩
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 7 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨109, by decide, 6, by decide +kernel⟩
  · exact ⟨73, by decide, 3, by decide +kernel⟩
  · exact (h 10 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨13, by decide, 4, by decide +kernel⟩
  · exact (h 74 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨113, by decide, 3, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨5, by decide, 2, by decide +kernel⟩
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact ⟨79, by decide, 2, by decide +kernel⟩
  · exact ⟨7, by decide, 3, by decide +kernel⟩
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 1 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 2 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 3 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 4 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 5 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 6 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 19 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 8 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 83 (by decide) (by decide) (by decide +kernel)).elim
  · exact (h 10 (by decide) (by decide) (by decide +kernel)).elim
