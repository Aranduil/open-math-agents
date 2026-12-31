import OMAReductions.R_Erdos28_erdos_28_R3_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro A _ _ _ _ hne _ hfin
  have hA : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  rw [hA, Set.empty_add, Set.compl_empty] at hfin
  exact False.elim (Set.infinite_univ hfin)
