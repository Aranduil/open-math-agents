import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the distinguished vertex and one endpoint of each edge not
incident to it as a vertex cover. Its complement is independent. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a hAlpha x
  have member (e : Sym2 V) : ∃ y : V, y ∈ e := by
    induction e using Sym2.ind with
    | h y z => exact ⟨y, Sym2.mem_mk_left y z⟩
  choose endpoint hEndpoint using member
  let I := G.incidenceSet x
  let F := G.edgeSet \ I
  let R : Set V := insert x (endpoint '' F)
  have hIndependent : G.IsIndepSet Rᶜ := by
    intro y hy z hz _ hadj
    have he : s(y, z) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
    by_cases hi : s(y, z) ∈ I
    · rcases (G.mk'_mem_incidenceSet_iff.mp hi).2 with rfl | rfl
      · exact hy (Set.mem_insert _ _)
      · exact hz (Set.mem_insert _ _)
    · rcases Sym2.mem_iff.mp (hEndpoint s(y, z)) with h | h
      · exact hy (Set.mem_insert_of_mem _ ⟨s(y, z), ⟨he, hi⟩, h⟩)
      · exact hz (Set.mem_insert_of_mem _ ⟨s(y, z), ⟨he, hi⟩, h⟩)
  have hRemaining := hAlpha _ hIndependent
  have hRemoved : R.ncard ≤ F.ncard + 1 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right Set.ncard_image_le 1)
  have hVertices := Set.ncard_sdiff_add_ncard_of_subset R.subset_univ
  rw [← Set.compl_eq_univ_sdiff, Set.ncard_univ] at hVertices
  have hEdges : F.ncard + I.ncard = G.edgeSet.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (G.incidenceSet_subset x)
  have hDegree : I.ncard = (G.neighborSet x).ncard :=
    Nat.card_congr (G.incidenceSetEquivNeighborSet x)
  omega
