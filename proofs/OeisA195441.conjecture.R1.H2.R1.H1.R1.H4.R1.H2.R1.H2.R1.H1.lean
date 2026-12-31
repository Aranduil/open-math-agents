import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro q r i j lo hi _ _ hr _ _ _ _
  have he : q = 30 * (q / 30) + 1 := by omega
  generalize q / 30 = k at he
  subst q
  have ha : 20 ≤ k := by omega
  have hb : k ≤ 39 := by omega
  interval_cases k <;> first
    | exact ⟨7, by decide +kernel⟩
    | exact ⟨11, by decide +kernel⟩
    | exact ⟨13, by decide +kernel⟩
