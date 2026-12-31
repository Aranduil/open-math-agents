import OMAReductions.R_e_mdt_complexity_R1

/-!
# Completion of Pairwise Plane Edge Families to a Triangulation

Proves that any family `A` of segments on a finite planar point set `S` whose pairs
`{e, f}` are each plane straight-line graphs (`IsPSLG S (fromEdgeSet {e, f})`) forms
a plane straight-line graph `fromEdgeSet A` and can be extended to an edge-maximal
plane straight-line graph (triangulation) `T ≥ fromEdgeSet A`.
-/

theorem OMA.solution : OMA.R_e_mdt_complexity_R1.H1 := by
  intro S A hpair
  have hPSLG : OMA.S_e_mdt_complexity.IsPSLG S (SimpleGraph.fromEdgeSet A) := by
    constructor
    · intro i j k hadj hki hkj
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      have h1 := (hpair s(i, j) hadj.1 s(i, j) hadj.1).1 i j k
      exact h1 (by simp [SimpleGraph.fromEdgeSet_adj, hadj.2]) hki hkj
    · intro i j u v hij huv hne
      rw [SimpleGraph.fromEdgeSet_adj] at hij huv
      have h2 := (hpair s(i, j) hij.1 s(u, v) huv.1).2 i j u v
      exact h2 (by simp [SimpleGraph.fromEdgeSet_adj, hij.2])
        (by simp [SimpleGraph.fromEdgeSet_adj, huv.2]) hne
  obtain ⟨T, hle, hmax⟩ := Finite.exists_le_maximal (p := OMA.S_e_mdt_complexity.IsPSLG S) hPSLG
  refine ⟨T, ⟨hmax.prop, ?_⟩, hle⟩
  intro i j hij hnot hsup
  have hle_sup : T ≤ T ⊔ SimpleGraph.fromEdgeSet {s(i, j)} := le_sup_left
  have hge : T ⊔ SimpleGraph.fromEdgeSet {s(i, j)} ≤ T := hmax.le_of_ge hsup hle_sup
  have hadj_sup : (T ⊔ SimpleGraph.fromEdgeSet {s(i, j)}).Adj i j := by
    right
    simp [SimpleGraph.fromEdgeSet_adj, hij]
  exact hnot (hge hadj_sup)
