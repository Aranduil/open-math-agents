import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2

-- Reduction PudlakFiniteDomain.sat_no_p_optimal_proof_system.R2.H2.R1 of step PudlakFiniteDomain.sat_no_p_optimal_proof_system.R2.H2
-- Credit: @adavidzh

open ComplexityTheory PudlakFiniteDomain

namespace OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (L : DecisionProblem), Nonempty (DecisionProblem) → IsCompleteFor NP L → L [] = false →
    ¬ ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : DecisionProblem), ¬ Nonempty (DecisionProblem) → IsCompleteFor NP L → L [] = false →
    ¬ ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P

theorem main : H1 → H2 →
    OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : Nonempty (DecisionProblem)
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R2_H2_R1
