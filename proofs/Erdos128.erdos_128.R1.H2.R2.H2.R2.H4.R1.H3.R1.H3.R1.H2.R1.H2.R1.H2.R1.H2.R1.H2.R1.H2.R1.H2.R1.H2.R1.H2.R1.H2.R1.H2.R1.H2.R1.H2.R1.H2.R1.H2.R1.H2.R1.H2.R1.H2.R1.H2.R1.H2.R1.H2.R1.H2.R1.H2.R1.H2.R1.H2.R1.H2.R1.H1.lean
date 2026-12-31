import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the edges covered by an independent set. -/
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a hAlpha T hT
  have member (e : Sym2 V) : ∃ y : V, y ∈ e := by
    induction e using Sym2.ind with
    | h y z => exact ⟨y, Sym2.mem_mk_left y z⟩
  choose endpoint hEndpoint using member
  let I := ⋃ x ∈ (T : Set V), G.incidenceSet x
  let F := G.edgeSet \ I
  let R : Set V := T ∪ (endpoint '' F)
  have hIndependent : G.IsIndepSet Rᶜ := by
    intro y hy z hz _ hadj
    have he : s(y, z) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    by_cases hi : s(y, z) ∈ I
    · rcases Set.mem_iUnion.mp hi with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hxT, hxE⟩
      rcases (G.mk'_mem_incidenceSet_iff.mp hxE).2 with rfl | rfl
      · exact hy (Or.inl hxT)
      · exact hz (Or.inl hxT)
    · rcases Sym2.mem_iff.mp (hEndpoint s(y, z)) with h | h
      · exact hy (Or.inr ⟨s(y, z), ⟨he, hi⟩, h⟩)
      · exact hz (Or.inr ⟨s(y, z), ⟨he, hi⟩, h⟩)
  have hRemaining := hAlpha _ hIndependent
  have hRemoved : R.ncard ≤ T.card + F.ncard :=
    (Set.ncard_union_le _ _).trans (by
      rw [Set.ncard_coe_finset]
      exact Nat.add_le_add_left Set.ncard_image_le _)
  have hVertices := Set.ncard_sdiff_add_ncard_of_subset R.subset_univ
  rw [← Set.compl_eq_univ_sdiff, Set.ncard_univ] at hVertices
  have hSub : I ⊆ G.edgeSet := by
    intro e he
    rcases Set.mem_iUnion.mp he with ⟨x, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨_, hxE⟩
    exact G.incidenceSet_subset x hxE
  have hEdges : F.ncard + I.ncard = G.edgeSet.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hSub
  have hDisjoint : (T : Set V).PairwiseDisjoint G.incidenceSet := by
    intro x hx y hy hne
    exact Set.disjoint_left.mpr (fun _ he1 he2 =>
      hT hx hy hne (G.adj_of_mem_incidenceSet hne he1 he2))
  have hDegree : I.ncard = ∑ x ∈ T, (G.neighborSet x).ncard := by
    rw [Set.Finite.ncard_biUnion T.finite_toSet (fun _ _ => Set.toFinite _) hDisjoint,
      finsum_mem_eq_finite_toFinset_sum _ T.finite_toSet]
    simp only [Finset.finite_toSet_toFinset]
    exact sum_congr rfl (fun x _ => Nat.card_congr (G.incidenceSetEquivNeighborSet x))
  omega
