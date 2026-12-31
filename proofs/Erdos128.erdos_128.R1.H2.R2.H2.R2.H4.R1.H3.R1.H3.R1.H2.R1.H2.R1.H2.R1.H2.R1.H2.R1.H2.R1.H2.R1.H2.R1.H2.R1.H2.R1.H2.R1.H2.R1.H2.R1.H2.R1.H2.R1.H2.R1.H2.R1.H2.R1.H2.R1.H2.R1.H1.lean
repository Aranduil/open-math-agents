import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The actual crossing neighborhoods give the required finite sets. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S P
  dsimp only
  intro hTF hcross
  refine ⟨fun y => S.filter (G.Adj y), ?_, ?_⟩
  · intro y hy
    refine ⟨filter_subset .., rfl, ?_, ?_, ?_⟩
    · exact (G.isIndepSet_neighborSet_of_triangleFree hTF y).mono
        fun _ hx => (mem_filter.mp hx).2
    · intro x hx
      obtain ⟨hxS, hyx⟩ := mem_filter.mp hx
      exact hcross x hxS y hy hyx.symm
    · intro z _ hyz
      refine disjoint_left.mpr fun x hx hx' => ?_
      exact (G.isIndepSet_neighborSet_of_triangleFree hTF x)
        (mem_filter.mp hx).2.symm (mem_filter.mp hx').2.symm hyz.ne hyz
  · intro x hx
    have hF : ((Sᶜ).filter fun y => x ∈ S.filter (G.Adj y)) =
        (Sᶜ).filter (G.Adj x) := by
      ext y
      simp only [mem_filter, hx, true_and]
      exact and_congr_right fun _ => ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
    have hdegree : (G.neighborSet x).ncard =
        #(S.filter (G.Adj x)) + #((Sᶜ).filter (G.Adj x)) := by
      simp only [← G.coe_neighborFinset, Set.ncard_coe_finset,
        G.neighborFinset_eq_filter, card_filter]
      exact (sum_add_sum_compl S _).symm
    rw [hF, hdegree]
    omega
