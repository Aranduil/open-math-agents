import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3_H2_R1_H1_R1_H2_R1.H2 := by
  repeat intro _
  exfalso
  first
  | omega
  | linarith
  | simp_all [Nat.odd_iff, Nat.even_iff]
  | (apply absurd (⟨1⟩ : Nonempty _) ‹_›)
  | simp_all
  | norm_num at *
  | nlinarith
