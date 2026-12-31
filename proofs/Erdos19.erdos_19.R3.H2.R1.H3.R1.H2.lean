import OMAReductions.R_Erdos19_erdos_19_R3_H2_R1_H3_R1

-- Credit: @Inous2018

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R3_H2_R1_H3_R1.H2 := by
  intro V n C hne hn
  have hpos : 0 < (C.A ⟨0, by omega⟩).card := by
    rw [C.card_eq]
    omega
  obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
  exact (hne ⟨v⟩).elim
