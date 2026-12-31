import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hmem hbit hmod
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hn : n = 1135 := by omega
  subst hn
  exact absurd hbit (by decide)
