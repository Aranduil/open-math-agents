import OMAStatements.S_arxiv_2603_03055

-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open Polynomial OMA.S_arxiv_2603_03055
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_03055.main := λ p _ h => by
  have a : (p - 1) / 2 ≤ natDegree (legendreHW p) :=
    le_natDegree_of_ne_zero (by simp [legendreHW, coeff_monomial])
  have b : natDegree (truncatedPeriod p) ≤ p - 1 :=
    natDegree_sum_le_of_forall_le _ _ λ _ _ => by grind [natDegree_monomial_le]
  have c : natDegree (parameter p) = 3 := by unfold parameter; compute_degree!
  constructor <;> (apply ne_of_apply_ne natDegree; simp [natDegree_comp, c]; omega)
