import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Remove one endpoint of every induced edge. The remaining vertices
are independent, and the set of removed vertices has at most one vertex
per edge. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G a hAlpha S
  have member (e : Sym2 S) : ∃ x : S, x ∈ e := by
    induction e using Sym2.ind with
    | h x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  choose endpoint hEndpoint using member
  let F := (G.induce S).edgeSet
  let removed : Set V := (fun e => (endpoint e).val) '' F
  have hSub : removed ⊆ S := by
    rintro _ ⟨e, _, rfl⟩
    exact (endpoint e).property
  have hIndependent : G.IsIndepSet (S \ removed) := by
    intro x hx y hy _ hxy
    let x' : S := ⟨x, hx.1⟩
    let y' : S := ⟨y, hy.1⟩
    have he : s(x', y') ∈ F := ((G.induce S).mem_edgeSet).mpr hxy
    rcases Sym2.mem_iff.mp (hEndpoint s(x', y')) with heq | heq
    · exact hx.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
    · exact hy.2 ⟨s(x', y'), he, congrArg Subtype.val heq⟩
  have hRemoved : removed.ncard ≤ F.ncard := Set.ncard_image_le
  have hRemaining := hAlpha _ hIndependent
  have hSplit := Set.ncard_sdiff_add_ncard_of_subset hSub
  change S.ncard ≤ a + F.ncard
  omega
