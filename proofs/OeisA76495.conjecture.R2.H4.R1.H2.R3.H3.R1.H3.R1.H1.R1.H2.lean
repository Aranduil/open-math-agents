import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H3_R1_H3_R1_H1_R1.H2 := by
  intro a t s hlo hhi h10 ht _ _
  rcases ht with rfl | ⟨_, hmod | hmod⟩ <;> omega
