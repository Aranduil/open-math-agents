import OMAReductions.R_mo_152033_R1

/-!
# Minimal Tutte Obstruction Transversals and Restricted Perfect Matchings

Proves that for any finite graph `G` on `Fin n` and edge sets `A, X ⊆ Sym2 (Fin n)`,
`X` hits every inclusion-minimal subset `F ⊆ A` whose deletion produces a Tutte violator
if and only if `G` has a perfect matching whose edges in `A` all lie in `X`.

Method:
1. Perfect matchings of `G` avoiding `A \ X` correspond identically to perfect matchings
   of `H = G.deleteEdges (A \ X)`.
2. By Tutte's theorem (`SimpleGraph.tutte`), `H` has a perfect matching iff `H` has no
   Tutte violator.
3. By monotonicity of `IsTutteViolator` under edge deletion (`IsTutteViolator.mono`) and
   finiteness (`Finite.exists_le_minimal`), `H` has a Tutte violator iff some minimal
   obstructing subset `F ⊆ A` is disjoint from `X`.
-/

theorem OMA.solution : OMA.R_mo_152033_R1.H1 := by
  intro n G A X
  let H : SimpleGraph (Fin n) := G.deleteEdges (A \ X)
  have hmatch : (∃ M : H.Subgraph, M.IsPerfectMatching) ↔
      ∃ B : G.Subgraph, B.IsPerfectMatching ∧ ∀ e ∈ B.edgeSet, e ∈ A → e ∈ X := by
    constructor
    · rintro ⟨M, hM⟩
      let B : G.Subgraph :=
        { verts := M.verts
          Adj := M.Adj
          adj_sub := fun h => SimpleGraph.deleteEdges_le (A \ X) (M.adj_sub h)
          edge_vert := M.edge_vert
          symm := M.symm }
      refine ⟨B, hM, ?_⟩
      intro e he hA
      induction e using Sym2.ind with
      | _ v w =>
        have hadj : H.Adj v w := M.adj_sub he
        rw [SimpleGraph.deleteEdges_adj] at hadj
        by_contra hnotX
        exact hadj.2 ⟨hA, hnotX⟩
    · rintro ⟨B, hB, havoid⟩
      let M : H.Subgraph :=
        { verts := B.verts
          Adj := B.Adj
          adj_sub := fun {v w} h => by
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨B.adj_sub h, ?_⟩
            rintro ⟨hA, hnotX⟩
            exact hnotX (havoid s(v, w) h hA)
          edge_vert := B.edge_vert
          symm := B.symm }
      exact ⟨M, hB⟩
  rw [← hmatch, SimpleGraph.tutte]
  let P : Set (Sym2 (Fin n)) → Prop :=
    fun Y => Y ⊆ A ∧ ∃ u, (G.deleteEdges Y).IsTutteViolator u
  constructor
  · intro hhit u hviol
    have hP : P (A \ X) := ⟨Set.sdiff_subset, u, hviol⟩
    obtain ⟨F, hFsub, hFmin⟩ := Finite.exists_le_minimal hP
    exact hhit F hFmin (Set.disjoint_left.mpr fun e heF heX => (hFsub heF).2 heX)
  · intro hno F hFmin hdisj
    rcases hFmin.prop with ⟨hFA, u, hu⟩
    have hFsub : F ⊆ A \ X := fun e heF =>
      ⟨hFA heF, Set.disjoint_left.mp hdisj heF⟩
    have hle : H ≤ G.deleteEdges F := by
      intro v w hadj
      rw [SimpleGraph.deleteEdges_adj] at hadj ⊢
      exact ⟨hadj.1, fun hF => hadj.2 (hFsub hF)⟩
    exact hno u (hu.mono hle)
