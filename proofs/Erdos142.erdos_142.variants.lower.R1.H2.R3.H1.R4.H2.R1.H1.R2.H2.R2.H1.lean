import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R2

-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R4.H1.R1.H2.R2.H1.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R2.H1 := by
  intro n x
  exact Nat.ceil_le.symm
