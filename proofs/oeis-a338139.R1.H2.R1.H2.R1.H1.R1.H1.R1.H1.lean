import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @vavo

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi hn h
  have he : n = 4 * (n / 4) + 2 := by omega
  generalize n / 4 = q at he
  subst n
  have ha : 113 ≤ q := by omega
  have hb : q ≤ 149 := by omega
  interval_cases q
  · exact ⟨1, 1, 14, 16, 4, by decide⟩
  · exact ⟨1, 0, 4, 21, 0, by decide⟩
  · exact ⟨1, 0, 10, 19, 0, by decide⟩
  · exact ⟨1, 1, 8, 20, 4, by decide⟩
  · exact ⟨1, 1, 12, 18, 4, by decide⟩
  · exact ⟨2, 2, 5, 21, 6, by decide⟩
  · exact ⟨1, 0, 6, 21, 0, by decide⟩
  · exact ⟨1, 0, 15, 16, 0, by decide⟩
  · exact ⟨1, 0, 14, 17, 0, by decide⟩
  · exact ⟨1, 1, 2, 22, 4, by decide⟩
  · exact ⟨1, 0, 13, 18, 0, by decide⟩
  · exact ⟨2, 1, 13, 18, 3, by decide⟩
  · exact ⟨1, 1, 10, 20, 4, by decide⟩
  · exact ⟨1, 0, 12, 19, 0, by decide⟩
  · exact ⟨1, 0, 5, 22, 0, by decide⟩
  · exact ⟨1, 1, 16, 16, 4, by decide⟩
  · exact ⟨2, 0, 15, 17, 2, by decide⟩
  · exact ⟨1, 0, 11, 20, 0, by decide⟩
  · exact ⟨2, 0, 9, 21, 2, by decide⟩
  · exact ⟨1, 0, 0, 23, 0, by decide⟩
  · exact ⟨1, 0, 7, 22, 0, by decide⟩
  · exact ⟨2, 1, 7, 22, 3, by decide⟩
  · exact ⟨1, 0, 10, 21, 0, by decide⟩
  · exact ⟨1, 0, 16, 17, 0, by decide⟩
  · exact ⟨1, 0, 15, 18, 0, by decide⟩
  · exact ⟨2, 1, 15, 18, 3, by decide⟩
  · exact ⟨1, 0, 14, 19, 0, by decide⟩
  · exact ⟨2, 1, 14, 19, 3, by decide⟩
  · exact ⟨1, 0, 9, 22, 0, by decide⟩
  · exact ⟨1, 0, 13, 20, 0, by decide⟩
  · exact ⟨2, 1, 13, 20, 3, by decide⟩
  · exact ⟨1, 0, 1, 24, 0, by decide⟩
  · exact ⟨1, 1, 16, 18, 4, by decide⟩
  · exact ⟨1, 0, 12, 21, 0, by decide⟩
  · exact ⟨2, 0, 15, 19, 2, by decide⟩
  · exact ⟨1, 0, 8, 23, 0, by decide⟩
  · exact ⟨1, 1, 14, 20, 4, by decide⟩
