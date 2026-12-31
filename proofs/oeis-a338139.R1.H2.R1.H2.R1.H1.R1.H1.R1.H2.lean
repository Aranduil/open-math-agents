import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @vavo

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro n lo hi hn h
  have he : n = 4 * (n / 4) + 2 := by omega
  generalize n / 4 = q at he
  subst n
  have ha : 150 ≤ q := by omega
  have hb : q ≤ 187 := by omega
  interval_cases q
  · exact ⟨1, 0, 5, 24, 0, by decide⟩
  · exact ⟨1, 0, 11, 22, 0, by decide⟩
  · exact ⟨2, 1, 11, 22, 3, by decide⟩
  · exact ⟨1, 0, 17, 18, 0, by decide⟩
  · exact ⟨1, 0, 16, 19, 0, by decide⟩
  · exact ⟨2, 1, 16, 19, 3, by decide⟩
  · exact ⟨1, 0, 15, 20, 0, by decide⟩
  · exact ⟨1, 0, 10, 23, 0, by decide⟩
  · exact ⟨2, 1, 10, 23, 3, by decide⟩
  · exact ⟨1, 0, 14, 21, 0, by decide⟩
  · exact ⟨1, 0, 4, 25, 0, by decide⟩
  · exact ⟨2, 1, 4, 25, 3, by decide⟩
  · exact ⟨1, 1, 18, 18, 4, by decide⟩
  · exact ⟨1, 0, 13, 22, 0, by decide⟩
  · exact ⟨1, 0, 9, 24, 0, by decide⟩
  · exact ⟨1, 0, 6, 25, 0, by decide⟩
  · exact ⟨2, 1, 6, 25, 3, by decide⟩
  · exact ⟨2, 0, 15, 21, 2, by decide⟩
  · exact ⟨1, 0, 12, 23, 0, by decide⟩
  · exact ⟨1, 0, 1, 26, 0, by decide⟩
  · exact ⟨1, 1, 14, 22, 4, by decide⟩
  · exact ⟨1, 0, 18, 19, 0, by decide⟩
  · exact ⟨1, 0, 17, 20, 0, by decide⟩
  · exact ⟨1, 1, 4, 26, 4, by decide⟩
  · exact ⟨1, 0, 16, 21, 0, by decide⟩
  · exact ⟨1, 0, 5, 26, 0, by decide⟩
  · exact ⟨2, 1, 5, 26, 3, by decide⟩
  · exact ⟨1, 0, 15, 22, 0, by decide⟩
  · exact ⟨1, 1, 6, 26, 4, by decide⟩
  · exact ⟨4, 2, 13, 23, 5, by decide⟩
  · exact ⟨1, 1, 12, 24, 4, by decide⟩
  · exact ⟨1, 0, 14, 23, 0, by decide⟩
  · exact ⟨1, 0, 0, 27, 0, by decide⟩
  · exact ⟨1, 0, 2, 27, 0, by decide⟩
  · exact ⟨2, 1, 2, 27, 3, by decide⟩
  · exact ⟨1, 1, 16, 22, 4, by decide⟩
  · exact ⟨1, 0, 13, 24, 0, by decide⟩
  · exact ⟨2, 0, 11, 25, 2, by decide⟩
