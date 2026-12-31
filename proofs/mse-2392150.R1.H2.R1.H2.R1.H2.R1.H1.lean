import OMAReductions.R_mse_2392150_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mse_2392150_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
