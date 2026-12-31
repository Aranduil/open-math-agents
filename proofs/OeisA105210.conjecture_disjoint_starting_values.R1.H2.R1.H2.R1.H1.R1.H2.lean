import OMAReductions.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA105210_conjecture_disjoint_starting_values_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro j k h1 h2 hj
  exfalso
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
