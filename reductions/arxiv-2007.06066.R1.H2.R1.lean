import OMAReductions.R_arxiv_2007_06066_R1

-- Credit: @para1lel

/-!
A bridge can be deleted and then restored in a linear coloring. Each endpoint
has a color with at most one incident edge after deletion. Permute the colors
in one component to make the two available colors agree. The restored edge
cannot create a cycle. The bridgeless case splits according to the presence
of a vertex of degree three.
-/

namespace OMA.R_arxiv_2007_06066_R1_H2_R1

open SimpleGraph OMA.S_arxiv_2007_06066

private lemma colorAdj {n : ℕ} {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    {i : Fin 2} {x y : Fin n} :
    (colorClass G c i).Adj x y ↔ G.Adj x y ∧ c s(x, y) = i := by
  rw [colorClass, fromEdgeSet_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩

private lemma neighborNcard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) : (G.neighborSet x).ncard = G.degree x := by
  calc
    (G.neighborSet x).ncard = (↑(G.neighborFinset x) : Set (Fin n)).ncard :=
      congrArg Set.ncard (coe_neighborFinset G x).symm
    _ = G.degree x := by rw [Set.ncard_coe_finset, card_neighborFinset_eq_degree]

private lemma availableColor {n : ℕ} (H : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Fin 2) (x : Fin n) (small : (H.neighborSet x).ncard ≤ 3) :
    ∃ i : Fin 2, ((colorClass H c i).neighborSet x).ncard ≤ 1 := by
  let A := (colorClass H c 0).neighborSet x
  let B := (colorClass H c 1).neighborSet x
  have split : A ∪ B = H.neighborSet x := by
    ext y
    change (colorClass H c 0).Adj x y ∨ (colorClass H c 1).Adj x y ↔ H.Adj x y
    rw [colorAdj, colorAdj]
    have colors (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases colors (c s(x, y)) with h | h <;> simp [h]
  have disjoint : Disjoint A B := Set.disjoint_left.mpr (by
    intro y hA hB
    exact (by decide : (0 : Fin 2) ≠ 1) ((colorAdj.mp hA).2.symm.trans (colorAdj.mp hB).2))
  rw [← split, Set.ncard_union_eq disjoint] at small
  by_cases h : A.ncard ≤ 1
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    change B.ncard ≤ 1
    omega

private theorem bridgeExtension {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (maximum : G.maxDegree ≤ 4) {u v : Fin n} (uv : G.Adj u v)
    (bridge : G.IsBridge s(u, v)) (c : Sym2 (Fin n) → Fin 2)
    (linear : IsLinearColoring (G.deleteEdges {s(u, v)}) c) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring G c' := by
  classical
  let H := G.deleteEdges {s(u, v)}
  have separate : ¬ H.Reachable u v := isBridge_iff.mp bridge
  have deleteAdj (x y : Fin n) : H.Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) :=
    deleteEdges_adj
  have small (x y : Fin n) (hxy : G.Adj x y) (edgeEq : s(x, y) = s(u, v)) :
      (H.neighborSet x).ncard ≤ 3 := by
    have subset : insert y (H.neighborSet x) ⊆ G.neighborSet x := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact hxy
      · exact (deleteAdj _ _ |>.mp hz).1
    have missing : y ∉ H.neighborSet x := fun h => (deleteAdj _ _ |>.mp h).2 edgeEq
    have count := Set.ncard_le_ncard subset
    rw [Set.ncard_insert_of_notMem missing] at count
    have degreeBound : (G.neighborSet x).ncard ≤ 4 := by
      rw [neighborNcard G]
      exact (G.degree_le_maxDegree x).trans maximum
    omega
  obtain ⟨a, ha⟩ := availableColor H c u (small u v uv rfl)
  obtain ⟨b, hb⟩ := availableColor H c v (small v u uv.symm Sym2.eq_swap)
  let p (x : Fin n) : Equiv.Perm (Fin 2) :=
    if H.Reachable u x then Equiv.refl _ else Equiv.swap a b
  let d (e : Sym2 (Fin n)) : Fin 2 :=
    if ∃ x ∈ e, H.Reachable u x then c e else Equiv.swap a b (c e)
  have onEdge {x y : Fin n} (h : H.Adj x y) : d s(x, y) = p x (c s(x, y)) := by
    have same : (∃ z ∈ s(x, y), H.Reachable u z) ↔ H.Reachable u x := by
      simp only [Sym2.mem_iff]
      constructor
      · rintro ⟨z, rfl | rfl, hz⟩
        · exact hz
        · exact hz.trans h.symm.reachable
      · exact fun hx => ⟨x, Or.inl rfl, hx⟩
    simp only [d, p, same]
    split <;> rfl
  have sameColorGraph (i : Fin 2) (x y : Fin n) :
      (colorClass H d i).Adj x y ↔ (colorClass H c ((p x).symm i)).Adj x y := by
    simp only [colorAdj]
    constructor
    · rintro ⟨h, hd⟩
      rw [onEdge h] at hd
      exact ⟨h, (p x).eq_symm_apply.mpr hd⟩
    · rintro ⟨h, hc⟩
      rw [onEdge h]
      exact ⟨h, (p x).eq_symm_apply.mp hc⟩
  have palette {x y : Fin n} (h : H.Reachable x y) : p x = p y := by
    have hreach : H.Reachable u x ↔ H.Reachable u y :=
      ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩
    simp only [p, hreach]
  have class_le (i : Fin 2) : colorClass H d i ≤ H := fun _ _ h => (colorAdj.mp h).1
  have acyclic (i : Fin 2) : (colorClass H d i).IsAcyclic := by
    intro x w cycle
    let old := colorClass H c ((p x).symm i)
    have allEdges (e : Sym2 (Fin n)) (he : e ∈ w.edges) : e ∈ old.edgeSet := by
      obtain ⟨y,z⟩ := e
      have reach : H.Reachable x y :=
        (show (colorClass H d i).Reachable x y from ⟨w.takeUntil y (w.fst_mem_support_of_mem_edges he)⟩).mono
          (class_le i)
      apply old.mem_edgeSet.mpr
      change (colorClass H c ((p x).symm i)).Adj y z
      rw [palette reach]
      exact (sameColorGraph i y z).mp (w.adj_of_mem_edges he)
    exact (linear ((p x).symm i)).1 (w.transfer old allEdges) (cycle.transfer allEdges)
  let c' (e : Sym2 (Fin n)) := if e = s(u, v) then a else d e
  have recolorAdj (i : Fin 2) (x y : Fin n) :
      (colorClass G c' i).Adj x y ↔
        (colorClass H d i).Adj x y ∨ (s(x, y) = s(u, v) ∧ a = i) := by
    rw [colorAdj, colorAdj, deleteAdj]
    by_cases same : s(x, y) = s(u, v)
    · have hxy : G.Adj x y := G.mem_edgeSet.mp (same ▸ G.mem_edgeSet.mpr uv)
      simp [c', same, hxy]
    · simp [c', same]
  refine ⟨c', fun i => ⟨?_, ?_⟩⟩
  · apply (IsAcyclic.sup_edge_of_not_reachable (G := colorClass H d i)
      (fun h => separate (h.mono (class_le i))) (acyclic i)).anti
    intro x y hxy
    rcases (recolorAdj i x y).mp hxy with old | ⟨same, _⟩
    · exact Or.inl old
    · exact Or.inr ((edge_adj _ _ _ _).mpr ⟨Sym2.eq_iff.mp same, hxy.ne⟩)
  · intro x
    have neighbors (y : Fin n) : (colorClass H d i).neighborSet y =
        (colorClass H c ((p y).symm i)).neighborSet y :=
      Set.ext (sameColorGraph i y)
    by_cases hi : i = a
    · subst i
      have bound (x y : Fin n) (hf : ((colorClass H d a).neighborSet x).ncard ≤ 1)
          (hx : ∀ z, s(x, z) = s(u, v) → z = y) :
          ((colorClass G c' a).neighborSet x).ncard ≤ 2 := by
        have subset : (colorClass G c' a).neighborSet x ⊆
            insert y ((colorClass H d a).neighborSet x) := by
          intro z hz
          rcases (recolorAdj a x z).mp hz with old | ⟨same, _⟩
          · exact Set.mem_insert_of_mem _ old
          · exact Set.mem_insert_iff.mpr (Or.inl (hx z same))
        exact (Set.ncard_le_ncard subset).trans ((Set.ncard_insert_le _ _).trans (by omega))
      by_cases xu : x = u
      · subst x
        apply bound u v
        · rw [neighbors]
          simpa [p, Reachable.refl] using ha
        · intro z hz
          rcases Sym2.eq_iff.mp hz with ⟨_, rfl⟩ | ⟨e, _⟩
          · rfl
          · exact (uv.ne e).elim
      by_cases xv : x = v
      · subst x
        apply bound v u
        · rw [neighbors]
          simpa [p, separate] using hb
        · intro z hz
          rcases Sym2.eq_iff.mp hz with ⟨e, _⟩ | ⟨_, rfl⟩
          · exact (uv.ne e.symm).elim
          · rfl
      apply (Set.ncard_le_ncard (t := (colorClass H d a).neighborSet x) ?_).trans
      · rw [neighbors]
        exact (linear ((p x).symm a)).2 x
      · intro y hy
        exact ((recolorAdj a x y).mp hy).elim id fun ⟨same, _⟩ =>
          (Sym2.eq_iff.mp same).elim (fun e => (xu e.1).elim) (fun e => (xv e.1).elim)
    · apply (Set.ncard_le_ncard (t := (colorClass H d i).neighborSet x) ?_).trans
      · rw [neighbors]
        exact (linear ((p x).symm i)).2 x
      · intro y hy
        exact ((recolorAdj i x y).mp hy).elim id fun ⟨_, eq⟩ => (hi eq.symm).elim

private def InductionStep {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (n' : ℕ) (G' : SimpleGraph (Fin n')) [DecidableRel G'.Adj],
    G'.edgeSet.ncard < G.edgeSet.ncard → IsDegenerate G' 2 → G'.maxDegree ≤ 4 →
    ∃ c : Sym2 (Fin n') → Fin 2, IsLinearColoring G' c

private def Bridgeless {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)

/-- The bridgeless case with a vertex of degree three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsDegenerate G 2 → G.maxDegree ≤ 4 →
    (∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4) →
    InductionStep G → Bridgeless G → (∃ x, G.degree x = 3) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

/-- The bridgeless case with no vertex of degree three. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsDegenerate G 2 → G.maxDegree ≤ 4 →
    (∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4) →
    InductionStep G → Bridgeless G → (∀ x, G.degree x ≠ 3) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

theorem main : H1 → H2 → OMA.R_arxiv_2007_06066_R1.H2 := by
  intro h1 h2 n G _ degenerate maximum localDegrees inductionHyp
  classical
  by_cases bridgeless : Bridgeless G
  · by_cases degreeThree : ∃ x, G.degree x = 3
    · exact h1 n G degenerate maximum localDegrees inductionHyp bridgeless degreeThree
    · exact h2 n G degenerate maximum localDegrees inductionHyp bridgeless (not_exists.mp degreeThree)
  unfold Bridgeless at bridgeless
  push Not at bridgeless
  obtain ⟨u, v, uv, bridge⟩ := bridgeless
  let H := G.deleteEdges {s(u, v)}
  have le : H ≤ G := G.deleteEdges_le _
  have fewer : H.edgeSet.ncard < G.edgeSet.ncard := by
    dsimp only [H]
    rw [edgeSet_deleteEdges]
    exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr (G.mem_edgeSet.mpr uv))
  have degenerateH : IsDegenerate H 2 := by
    intro S hS
    obtain ⟨x, hx, bound⟩ := degenerate S hS
    have subset : S.filter (H.Adj x) ⊆ S.filter (G.Adj x) := by
      intro y hy
      obtain ⟨mem, adj⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨mem, le adj⟩
    exact ⟨x, hx, (Finset.card_le_card subset).trans bound⟩
  have maximumH : H.maxDegree ≤ 4 := H.maxDegree_le_of_forall_degree_le _ fun x =>
    (H.degree_le_of_le le).trans ((G.degree_le_maxDegree x).trans maximum)
  obtain ⟨c, hc⟩ := inductionHyp n H fewer degenerateH maximumH
  exact bridgeExtension G maximum uv bridge c hc

end OMA.R_arxiv_2007_06066_R1_H2_R1
