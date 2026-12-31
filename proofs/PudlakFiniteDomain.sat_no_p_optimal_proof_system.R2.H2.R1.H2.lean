import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2_H2_R1

/-!
Vacuous proof of PudlakFiniteDomain.sat_no_p_optimal_proof_system.R2.H2.R1.H2:
the hypothesis supplies L : DecisionProblem while assuming not Nonempty DecisionProblem.
-/

theorem OMA.solution :
    OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2_H2_R1.H2 := by
  intro L hne
  exact (hne ⟨L⟩).elim
