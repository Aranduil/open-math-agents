import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R2

-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R2.H3.R2.H1.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R2.H1 := by
  intro _ _ _ h i j
  simp [Finset.card_union_of_disjoint, add_assoc, *]
