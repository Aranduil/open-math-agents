import OMAReductions.R_oeis_a271644_R1_H2_R2_H1_R1_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a271644_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro p lower upper hp hr
  rcases hr with hr | hr
  · have h : p = 10511 ∨ p = 10551 ∨ p = 10591 ∨ p = 10631 ∨ p = 10671 ∨ p = 10711 ∨ p = 10751 ∨ p = 10791 ∨ p = 10831 ∨ p = 10871 ∨ p = 10911 ∨ p = 10951 ∨ p = 10991 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨3, 51, 86, 25, by decide, by decide, 115, by decide⟩
    · exact absurd hp (by norm_num)
    · exact ⟨1, 22, 101, 5, by decide, by decide, 74, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨1, 25, 2, 101, by decide, by decide, 23, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
  · have h : p = 10519 ∨ p = 10559 ∨ p = 10599 ∨ p = 10639 ∨ p = 10679 ∨ p = 10719 ∨ p = 10759 ∨ p = 10799 ∨ p = 10839 ∨ p = 10879 ∨ p = 10919 ∨ p = 10959 ∨ p = 10999 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hp (by norm_num)
    · exact ⟨1, 9, 26, 99, by decide, by decide, 75, by decide⟩
    · exact absurd hp (by norm_num)
    · exact ⟨1, 2, 103, 5, by decide, by decide, 38, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact ⟨1, 39, 21, 94, by decide, by decide, 75, by decide⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
