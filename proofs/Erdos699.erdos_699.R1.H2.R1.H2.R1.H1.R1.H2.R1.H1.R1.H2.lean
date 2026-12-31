import OMAReductions.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n p q a b _ h1 h2
  have hle : Nat.log 2 n ≤ Nat.log 2 300 := Nat.log_mono_right h1
  have hlt : Nat.log 2 300 < 15000000 := by decide
  omega
