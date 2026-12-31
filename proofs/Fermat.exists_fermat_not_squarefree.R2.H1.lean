import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R2

theorem OMA.solution : OMA.R_Fermat_exists_fermat_not_squarefree_R2.H1 := by
  refine ⟨5, 641, le_rfl, by norm_num, ?_, ?_⟩
  · exact ⟨6700417, by norm_num [Nat.fermatNumber]⟩
  · norm_num [Nat.fermatNumber]
