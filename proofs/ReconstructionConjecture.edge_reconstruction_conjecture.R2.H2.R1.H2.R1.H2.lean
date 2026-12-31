import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1_H2_R1

-- Step ReconstructionConjecture.edge_reconstruction_conjecture.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction ReconstructionConjecture.edge_reconstruction_conjecture.R2.H2.R1.H2.R1
-- Credit: @thatoneguy006

theorem OMA.solution : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro V _ G H hV _ _ _ _ _ hnonregular
  exact (hnonregular ⟨0, fun v => (hV ⟨v⟩).elim⟩).elim
