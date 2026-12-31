import OMAReductions.R_oeis_a235709_R1_H2_R1_H4_R1_H2_R1

-- Credit: @vavo

set_option maxHeartbeats 4000000 in
private theorem cover : ∀ p ∈ List.range' 1001 1000,
    (p % 12 = 5 ∨ p % 12 = 7) →
    ((p % 4 = 1 ∧ p % 7 ∈ ({3, 5, 6} : Finset ℕ)) ∨
      (p % 4 = 3 ∧ p % 7 ∈ ({1, 2, 4} : Finset ℕ))) →
    ((p % 4 = 1 ∧
        p % 31 ∈ ({3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30} : Finset ℕ)) ∨
      (p % 4 = 3 ∧
        p % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ))) →
    Nat.Prime p →
    p = 1013 ∨ p = 1049 ∨ p = 1051 ∨ p = 1087 ∨ p = 1097 ∨ p = 1109 ∨ p = 1181 ∨ p = 1193 ∨ p = 1277 ∨ p = 1301 ∨ p = 1303 ∨ p = 1327 ∨ p = 1423 ∨ p = 1471 ∨ p = 1553 ∨ p = 1663 ∨ p = 1697 ∨ p = 1723 ∨ p = 1831 ∨ p = 1889 ∨ p = 1949 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro p lo hi hp h12 h7 h31
  have h := cover p (List.mem_range'_1.mpr (by omega)) h12 h7 h31 hp
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by norm_num, by decide, by decide, 487, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 489, by decide⟩
  · exact ⟨17, by norm_num, by decide, by decide, 191, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 490, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 100, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 264, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 223, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 270, by decide⟩
  · exact ⟨13, by norm_num, by decide, by decide, 23, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 496, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 319, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 630, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 400, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 24, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 60, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 153, by decide⟩
  · exact ⟨23, by norm_num, by decide, by decide, 378, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 18, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 390, by decide⟩
  · exact ⟨11, by norm_num, by decide, by decide, 580, by decide⟩
  · exact ⟨7, by norm_num, by decide, by decide, 626, by decide⟩
