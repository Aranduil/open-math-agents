import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1

-- Credit: @bigdegenenergy
-- Adapted from the accepted root reduction proof R1.H1.

-- Step opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H1: hypothesis H1 of reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1
-- Credit: @YevhenDiachenko0

/-!
# Minimal graphs with a prescribed number of spanning trees, step H1

`α (d * q) ≤ α d + α q` for `d, q ≥ 3`.

Spanning trees are handled as graphs `H ≤ G`. Take `G₁` on `α d` vertices with `d` spanning trees
and `G₂` on `α q` vertices with `q` spanning trees, and join them by one bridge edge. A spanning
tree of the join must contain the bridge (otherwise it lies in the disjoint sum, which is not
connected) and is the join of its two restrictions; each restriction is connected by retracting
the other side to the end of the bridge. Conversely the join of two trees is a tree by counting
edges. So the join has `d * q` spanning trees on `α d + α q` vertices.

Both minima are attained because the cycle `C_n` (`n ≥ 3`) has exactly `n` spanning trees: the
cycle with any one of its edges deleted.
-/

namespace OMA.K1_opg_mgst_H1

open SimpleGraph OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

variable {U V W : Type*}

/-- The spanning trees of `G`, as graphs. -/
def ST (G : SimpleGraph V) : Set (SimpleGraph V) := {H | H ≤ G ∧ H.IsTree}

theorem num_eq {k : ℕ} (G : SimpleGraph (Fin k)) : numSpanningTrees G = (ST G).ncard := by
  refine (Set.ncard_congr (s := ST G) (fun H _ => H.edgeSet) ?_ (fun _ _ _ _ => edgeSet_inj.1) ?_).symm
  · rintro H ⟨h, t⟩
    exact ⟨edgeSet_mono h, by rwa [fromEdgeSet_edgeSet]⟩
  · rintro T ⟨h, t⟩
    exact ⟨_, ⟨(fromEdgeSet_mono h).trans (fromEdgeSet_edgeSet G).le, t⟩, (edgeSet_eq_iff _ _).2
      ⟨rfl, disjoint_compl_left.mono_left (h.trans G.edgeSet_subset_compl_diagSet)⟩⟩

theorem st_comap (e : U ≃ V) (G : SimpleGraph V) : (ST (G.comap e)).ncard = (ST G).ncard :=
  Set.ncard_congr' <| e.simpleGraph.subtypeEquiv fun H => and_congr
    (comap_symm H e ▸ map_le_iff_le_comap e.toEmbedding H G).symm (Iso.comap e.symm H).isTree_iff.symm

/-- A side of a tree on `V ⊕ W` is a tree, if the other side can be retracted. -/
theorem side {H : SimpleGraph (V ⊕ W)} (t : H.IsTree) (f : U ↪ V ⊕ W) (r : V ⊕ W → U)
    (hr : ∀ a, r (f a) = a) (h : ∀ u v, H.Adj u v → r u ≠ r v → H.Adj (f (r u)) (f (r v))) :
    (H.comap f).IsTree := by
  have := t.connected.nonempty.map r
  refine ⟨⟨fun a b => ?_⟩, t.isAcyclic.comap (Hom.comap f H) f.injective⟩
  have := ((reachable_iff_reflTransGen _ _).1 (t.connected (f a) (f b))).lift' r
    (p := (H.comap f).Adj) fun u v huv => by
      show Relation.ReflTransGen _ (r u) (r v)
      by_cases e : r u = r v
      · rw [e]
      · exact .single (h u v huv e)
  rwa [Function.onFun, hr, hr, ← reachable_iff_reflTransGen] at this

theorem st_join [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) (x : V) (y : W) :
    (ST ((A ⊕g B) ⊔ edge (.inl x) (.inr y))).ncard = (ST A).ncard * (ST B).ncard := by
  have key : ∀ (P : SimpleGraph V) (Q : SimpleGraph W),
      ((P ⊕g Q) ⊔ edge (.inl x) (.inr y)).comap Sum.inl = P ∧
      ((P ⊕g Q) ⊔ edge (.inl x) (.inr y)).comap Sum.inr = Q := by
    intro P Q
    constructor <;> ext <;> simp [edge_adj]
  rw [← Set.ncard_prod]
  symm
  refine Set.ncard_congr (fun p _ => (p.1 ⊕g p.2) ⊔ edge (.inl x) (.inr y)) ?_ ?_ ?_
  · rintro ⟨P, Q⟩ ⟨⟨hP, tP⟩, hQ, tQ⟩
    refine ⟨sup_le_sup_right ?_ _, ?_⟩
    · rintro (a | c) (b | d) h <;> simp at h ⊢
      exacts [hP h, hQ h]
    rw [isTree_iff_connected_and_card] at tP tQ ⊢
    refine ⟨tP.1.sum_sup_edge tQ.1, ?_⟩
    have h : (P ⊕g Q).edgeSet.ncard = Nat.card P.edgeSet + Nat.card Q.edgeSet :=
      (Nat.card_congr edgeSetSumEquiv).trans Nat.card_sum
    rw [Nat.card_coe_set_eq, edgeSet_sup, edgeSet_edge_of_ne Sum.inl_ne_inr, Set.union_singleton,
      Set.ncard_insert_of_notMem (by simp), h, Nat.card_sum]
    linarith [tP.2, tQ.2]
  · rintro ⟨P, Q⟩ ⟨P', Q'⟩ _ _ h
    have h1 := congrArg (·.comap Sum.inl) h
    have h2 := congrArg (·.comap Sum.inr) h
    simp only [key] at h1 h2
    rw [h1, h2]
  · rintro H ⟨hle, t⟩
    have hb : H.Adj (.inl x) (.inr y) := by
      by_contra hb
      exact not_reachable_sum_inl_inr x y
        ((t.connected (.inl x) (.inr y)).mono (sdiff_edge H hb ▸ sdiff_le_iff'.2 hle))
    refine ⟨(H.comap Sum.inl, H.comap Sum.inr),
      ⟨⟨(comap_monotone .inl hle).trans (key A B).1.le,
          side t .inl (Sum.elim id fun _ => x) (fun _ => rfl) ?_⟩,
        (comap_monotone .inr hle).trans (key A B).2.le,
          side t .inr (Sum.elim (fun _ => y) id) (fun _ => rfl) ?_⟩, ?_⟩
    iterate 2
      intro u v huv hne
      have := hle huv
      rcases u with a | c <;> rcases v with b | d <;> simp_all [edge_adj]
    ext u v
    have := @hle u v
    rcases u with a | c <;> rcases v with b | d <;> simp [edge_adj] at this ⊢
    all_goals exact ⟨fun ⟨e, f⟩ => e ▸ f ▸ by first | exact hb | exact hb.symm, this⟩

/-- A connected `2`-regular graph with as many edges as vertices has that many spanning trees. -/
theorem st_cycle [Finite V] {G : SimpleGraph V} (hG : G.Connected) (hc : G.IsCycles)
    (hE : G.edgeSet.ncard = Nat.card V) : (ST G).ncard = Nat.card V := by
  have : ST G = (fun e => G.deleteEdges {e}) '' G.edgeSet := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro H ⟨hle, t⟩
      have h := (isTree_iff_connected_and_card.1 t).2
      rw [Nat.card_coe_set_eq] at h
      obtain ⟨e, he⟩ : ∃ e, G.edgeSet \ H.edgeSet = {e} := by
        rw [← Set.ncard_eq_one, Set.ncard_sdiff (edgeSet_mono hle)]
        omega
      refine ⟨e, (he.ge rfl).1, edgeSet_inj.1 ?_⟩
      rw [edgeSet_deleteEdges, ← he, Set.sdiff_sdiff_cancel_left (edgeSet_mono hle)]
    · rintro _ ⟨e, he, rfl⟩
      refine ⟨deleteEdges_le _, isTree_iff_connected_and_card.2 ?_⟩
      rw [Nat.card_coe_set_eq, edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one he]
      induction e with | h u v
      exact ⟨hG.connected_delete_edge_of_not_isBridge fun h => h (hc.reachable_deleteEdges he), hE⟩
  rw [this, Set.InjOn.ncard_image, hE]
  intro e he e' _ h
  by_contra hne
  have := Set.ext_iff.1 (congrArg edgeSet h) e
  simp [he, hne] at this

theorem cycle (m : ℕ) : (ST (cycleGraph (m + 3))).ncard = m + 3 := by
  refine (st_cycle (G := cycleGraph (m + 3)) cycleGraph_connected
    (fun _ _ => (Set.ncard_eq_toFinset_card' _).trans cycleGraph_degree_three_le) ?_).trans
    (Nat.card_fin _)
  have h := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_fin]
  omega

end OMA.K1_opg_mgst_H1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees OMA.K1_opg_mgst_H1
  SimpleGraph in
theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R3_H2_R1.H1 := by
  intro d q hd hq
  have hα : ∀ n, 3 ≤ n → ∃ G : SimpleGraph (Fin (α n)), numSpanningTrees G = n := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact Nat.sInf_mem (s := {k | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = m + 3})
      ⟨_, _, (num_eq _).trans (cycle m)⟩
  obtain ⟨G1, h1⟩ := hα d hd
  obtain ⟨G2, h2⟩ := hα q hq
  rw [num_eq] at h1 h2
  obtain ⟨_, -, t1⟩ := Set.nonempty_of_ncard_ne_zero (h1.trans_ne (by omega : d ≠ 0))
  obtain ⟨x⟩ := t1.connected.nonempty
  obtain ⟨_, -, t2⟩ := Set.nonempty_of_ncard_ne_zero (h2.trans_ne (by omega : q ≠ 0))
  obtain ⟨y⟩ := t2.connected.nonempty
  refine Nat.sInf_le ⟨((G1 ⊕g G2) ⊔ edge (.inl x) (.inr y)).comap finSumFinEquiv.symm, ?_⟩
  rw [num_eq, st_comap, st_join, h1, h2]
