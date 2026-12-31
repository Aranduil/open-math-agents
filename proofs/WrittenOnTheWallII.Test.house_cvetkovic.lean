import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.house_cvetkovic := by
  classical
  let f : ℝ[X] := X^3 - 2*X^2 - 2*X + 2
  have hp : (HouseGraph.adjMatrix ℝ).charpoly = X * (X+2) * f := by
    simp [HouseGraph, f, charpoly, charmatrix_apply, det_succ_row_zero, Fin.sum_univ_succ,
      Fin.succAbove, fromEdgeSet_adj]
    ring
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc (by norm_num : (-3/2 : ℝ) ≤ -1)
    f.continuous.continuousOn (show (0 : ℝ) ∈ _ by norm_num [f])
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' (by norm_num : (1/2 : ℝ) ≤ 1)
    f.continuous.continuousOn (show (0 : ℝ) ∈ _ by norm_num [f])
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3)
    f.continuous.continuousOn (show (0 : ℝ) ∈ _ by norm_num [f])
  have hp' : (HouseGraph.adjMatrix ℝ).charpoly.roots = (-2) ::ₘ a ::ₘ 0 ::ₘ b ::ₘ c ::ₘ 0 := by
    refine roots_eq_of_natDegree_le_card_of_ne_zero (S := ⟨_, ?_⟩) ?_
      (by change (HouseGraph.adjMatrix ℝ).charpoly.natDegree ≤ 5; simp)
      (charpoly_monic _).ne_zero
    · simp
      grind
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp_all
  simp only [Set.mem_Icc] at ha hb hc
  simp only [cvetkovic, hp', Multiset.countP_cons, Multiset.countP_zero]
  norm_num
  split_ifs <;> (first | decide | linarith)
