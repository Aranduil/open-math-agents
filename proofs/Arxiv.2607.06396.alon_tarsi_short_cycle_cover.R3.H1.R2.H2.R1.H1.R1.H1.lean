import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1_H1_R1
import Mathlib

/- A spanning two-factor with more than one component in a cubic graph
   exhibits a cyclic cut using only the complementary perfect matching. -/

namespace OddCut

lemma componentCycle {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    (h : F ≤ G) (hF : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2)
    (D : F.ConnectedComponent) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, F.connectedComponentMk v = D := by
  have hdeg (v : V) : (F.neighborSet v).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact hF v
  have hcyc : F.IsCycles := fun {v} _ => hdeg v
  obtain ⟨a, ha⟩ := D.nonempty_supp
  have hn : (F.neighborSet a).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdeg]; decide)
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hn
  refine ⟨a, p.mapLe h, (SimpleGraph.Walk.isCycle_mapLe h).mpr hp, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hv
  apply (D.mem_supp_iff v).mp
  rw [← hverts, SimpleGraph.Walk.mem_verts_toSubgraph]
  exact hv


lemma spareEdges {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel F.Adj] (h : F ≤ G)
    (hc : ∀ v : V, G.degree v = 3)
    (hF : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2) :
    2 * (G.edgeFinset \ F.edgeFinset).card = Fintype.card V := by
  have hd (v : V) : F.degree v = 2 := by
    rw [← F.card_neighborSet_eq_degree v, ← Nat.card_eq_fintype_card]
    exact hF v
  have hg := G.sum_degrees_eq_twice_card_edges
  have hf := F.sum_degrees_eq_twice_card_edges
  simp only [hc, hd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hg hf
  rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono h)]
  omega


/-- Every edge leaving a component of a spanning 2-factor is one of the
remaining edges. Two distinct components give a cycle on each side. -/
lemma twoCycles {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : SimpleGraph V} (h : F ≤ G)
    (hc : ∀ v, G.degree v = 3)
    (hF : ∀ v : V, Nat.card {u : V // F.Adj v u} = 2)
    (ho : Nat.card {D : F.ConnectedComponent //
      Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2)
    (t : ℕ)
    (hcut : ∀ S : Finset V,
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →
      (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →
      t ≤ (G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) : 2 * t ≤ Fintype.card V := by
  classical
  obtain ⟨c, d, hn, _⟩ := Nat.card_eq_two_iff.mp ho
  let S := Finset.univ.filter (fun v => F.connectedComponentMk v = c.val)
  have inside (v : V) : v ∈ S ↔ F.connectedComponentMk v = c.val := by simp [S]
  obtain ⟨a, p, hp, rp⟩ := componentCycle h hF c.val
  obtain ⟨b, q, hq, rq⟩ := componentCycle h hF d.val
  have lower := hcut S ⟨a, p, hp, fun v hv => (inside v).mpr (rp v hv)⟩
    ⟨b, q, hq, fun v hv hm =>
      hn (Subtype.ext (((inside v).mp hm).symm.trans (rq v hv)))⟩
  have upper : G.edgeFinset.filter (fun e =>
        ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)) ⊆ G.edgeFinset \ F.edgeFinset := by
    intro e he
    obtain ⟨hg, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
    refine Finset.mem_sdiff.mpr ⟨hg, ?_⟩
    intro hf
    have hadj : F.Adj u v := by simpa using hf
    have same : F.connectedComponentMk u = F.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    exact hv ((inside v).mpr (same.symm.trans ((inside u).mp hu)))
  rw [← spareEdges h hc hF]
  exact Nat.mul_le_mul_left 2 (lower.trans (Finset.card_le_card upper))

end OddCut

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hcard _ hc hcore _ hcut
  obtain ⟨F, h, hF, ho⟩ := hcore.2.2
  have bound := OddCut.twoCycles h hc hF ho 8 hcut
  omega
