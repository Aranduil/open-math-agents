import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H1_R1

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R3.H1.R2.H1.R1.H1: hypothesis H1 of reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R3.H1.R2.H1.R1
-- Credit: @MonMothma1ABY
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsBridgeless →     (∀ v, G.degree v = 3) →     ((∀ a (p : G.Walk a a), p.IsCycle → 5 ≤ p.length) ∧     (∀ S : Finset V,       (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →       (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →       5 ≤ (G.edgeFinset.filter (fun e =>         ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) ∧     (∃ F : SimpleGraph V, F ≤ G ∧       (∀ v : V, Nat.card {u : V // F.Adj v u} = 2) ∧       Nat.card {D : F.ConnectedComponent //         Odd (Nat.card {v : V // F.connectedComponentMk v = D})} = 2)) →     (∀ S : Finset V,       (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∈ S) →       (∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, v ∉ S) →       10 ≤ (G.edgeFinset.filter (fun e =>         ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v))).card) →     ∃ C : Multiset (SimpleGraph.Cycle G), IsCycleCover G C ∧         (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

open SimpleGraph

namespace FactorCut

variable {V : Type} [Fintype V] {F G : SimpleGraph V} [DecidableRel F.Adj]

/-- Lift a cycle in the factor without changing its vertex support. -/
private lemma component_cycle (hFG : F ≤ G) (hF : ∀ v, F.degree v = 2)
    (D : F.ConnectedComponent) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ v ∈ p.support, F.connectedComponentMk v = D := by
  have htwo (v : V) : (F.neighborSet v).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, F.card_neighborSet_eq_degree, hF]
  have hcycles : F.IsCycles := fun {v} _ => htwo v
  obtain ⟨a, ha⟩ := D.nonempty_supp
  have hn : (F.neighborSet a).Nonempty := by
    rw [← Set.ncard_pos, htwo]
    decide
  obtain ⟨p, hp, hs⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hn
  refine ⟨a, p.mapLe hFG, hp.mapLe hFG, ?_⟩
  intro v hv
  rw [Walk.support_mapLe_eq_support, ← p.mem_verts_toSubgraph, hs] at hv
  exact (D.mem_supp_iff v).mp hv

variable [DecidableEq V] [DecidableRel G.Adj]

/-- The handshaking identities leave exactly half the order in edges outside the factor. -/
private lemma outside_factor (hFG : F ≤ G) (hF : ∀ v, F.degree v = 2)
    (hG : ∀ v, G.degree v = 3) :
    2 * (G.edgeFinset \ F.edgeFinset).card = Fintype.card V := by
  have h₁ := F.sum_degrees_eq_twice_card_edges
  have h₂ := G.sum_degrees_eq_twice_card_edges
  simp only [hF, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₁
  simp only [hG, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₂
  rw [Finset.card_sdiff_of_subset (edgeFinset_mono hFG)]
  omega

/-- No edge of the factor can cross the boundary of one of its components. -/
private lemma component_cut (D : F.ConnectedComponent) (S : Finset V)
    (hS : ∀ v, v ∈ S ↔ F.connectedComponentMk v = D) :
    G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)) ⊆
      G.edgeFinset \ F.edgeFinset := by
  intro e he
  obtain ⟨heG, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
  refine Finset.mem_sdiff.mpr ⟨heG, ?_⟩
  intro heF
  have huv := F.mem_edgeSet.mp (mem_edgeFinset.mp heF)
  exact hv ((hS v).mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm.trans
    ((hS u).mp hu)))

end FactorCut

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R3_H1_R2_H1_R1.H1 := by
  intro V _ _ G _ hsize _ hG hcore hcut
  classical
  obtain ⟨F, hFG, hdeg, hodd⟩ := hcore.2.2
  have hF (v : V) : F.degree v = 2 := by
    rw [← F.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hdeg v
  obtain ⟨D, E, hne, _⟩ := Nat.card_eq_two_iff.mp hodd
  let S := D.val.supp.toFinset
  have hS (v : V) : v ∈ S ↔ F.connectedComponentMk v = D.val :=
    Set.mem_toFinset.trans (D.val.mem_supp_iff v)
  obtain ⟨a, p, hp, hD⟩ := FactorCut.component_cycle hFG hF D.val
  obtain ⟨b, q, hq, hE⟩ := FactorCut.component_cycle hFG hF E.val
  have lower := hcut S
    ⟨a, p, hp, fun v hv => (hS v).mpr (hD v hv)⟩
    ⟨b, q, hq, fun v hv hvS => hne (Subtype.ext (((hS v).mp hvS).symm.trans (hE v hv)))⟩
  have ten := lower.trans (Finset.card_le_card (FactorCut.component_cut (G := G) D.val S hS))
  have count := FactorCut.outside_factor hFG hF hG
  exfalso
  omega
