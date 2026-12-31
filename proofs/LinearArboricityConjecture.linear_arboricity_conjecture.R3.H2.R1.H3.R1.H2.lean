import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1_H3_R1

-- Proof of LinearArboricityConjecture.linear_arboricity_conjecture.R3.H2.R1.H3.R1.H2.
-- Credit: @adavidzh
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/404364
theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1_H3_R1.H2 := by
  intro V _ G k hEmpty
  intro hcyc
  have heq : G = ⊥ := by
    ext u v
    exact (hEmpty ⟨u⟩).elim
  exact (hcyc (heq ▸ SimpleGraph.isAcyclic_bot)).elim
