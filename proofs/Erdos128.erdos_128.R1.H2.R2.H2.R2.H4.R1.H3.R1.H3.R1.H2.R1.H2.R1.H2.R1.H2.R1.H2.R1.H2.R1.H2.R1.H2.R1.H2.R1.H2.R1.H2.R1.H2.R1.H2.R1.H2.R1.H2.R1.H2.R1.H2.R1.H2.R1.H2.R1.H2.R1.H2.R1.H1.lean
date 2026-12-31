import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy for the first proof in #412906.
-- Credit: @sashaMSU
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ bound S T U ts us ht hu
  let W := U.filter fun y => Disjoint T (S.filter (G.Adj y))
  have dis : Disjoint T W := disjoint_left.mpr fun _ hx hy =>
    mem_compl.mp (us (mem_filter.mp hy).1) (ts hx)
  rw [← card_union_of_disjoint dis, ← Set.ncard_coe_finset]
  apply bound
  rw [coe_union, SimpleGraph.isIndepSet_iff, Set.pairwise_union]
  refine ⟨ht, hu.mono (show (W : Set V) ⊆ U from filter_subset _ _), ?_⟩
  intro x hx y hy _
  have h : ¬ G.Adj y x := fun e =>
    disjoint_left.mp (mem_filter.mp hy).2 hx (mem_filter.mpr ⟨ts hx,e⟩)
  exact ⟨fun e => h e.symm,h⟩
