import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H2_R1

/-!
# Avoiding four edges of a perfect matching in a cubic graph

The weighted Tutte argument works for arbitrary finite graphs of even order.
For cubic graphs, capacities one on a chosen perfect matching and two off it
give degree five. An odd three-edge cut must contain at most one matching edge;
larger odd cuts automatically have capacity at least five.

The unweighted cut identities are adapted from the merged Fan–Raspaud R2
reduction in this repository. Its unweighted argument avoids two arbitrary edges.
Here an odd Tutte obstruction exceeds the size of its vertex set by at least two;
its capacity deficit is at least twice the weighted degree.
-/

namespace WeightedMatching

open SimpleGraph BergeFulkersonConjecture
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each crossing edge is oriented out of the indicated shore. -/
noncomputable def boundary (A : Set V) : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ A ∧ G.Adj p.1 p.2

/-- Bridgelessness and parity: an odd cut has three or at least five edges. -/
lemma cut_min (cubic : IsCubic G) (bridgeless : G.IsBridgeless) (A : Set V) (odd : Odd A.ncard) :
    (boundary G A).card = 3 ∨ 5 ≤ (boundary G A).card := by
  have ne : (boundary G A).card ≠ 1 := by
    intro hcard
    obtain ⟨⟨x, y⟩, h⟩ := Finset.card_eq_one.mp hcard
    have key (a b : V) : a ∈ A ∧ b ∉ A ∧ G.Adj a b ↔ (a, b) = (x, y) := by
      simpa [boundary] using Finset.ext_iff.mp h (a, b)
    obtain ⟨hx, hy, ha⟩ := (key x y).mpr rfl
    refine bridgeless s(x, y) ha (isBridge_iff.mpr fun ⟨p⟩ => ?_)
    obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart A hx hy
    obtain ⟨hG, hne⟩ := deleteEdges_adj.mp d.adj
    exact hne (congrArg (Function.uncurry Sym2.mk) ((key _ _).mp ⟨h₁, h₂, hG⟩))
  have deg (v : A) : (G.induce A).degree v + (G.neighborFinset v \ A.toFinset).card = 3 := by
    rw [← cubic v, ← G.card_neighborFinset_eq_degree v,
      ← Finset.card_inter_add_card_sdiff (G.neighborFinset v) A.toFinset,
      ← G.map_neighborFinset_induce, Finset.card_map, card_neighborFinset_eq_degree]
  have cut : (boundary G A).card = ∑ v : A, (G.neighborFinset v \ A.toFinset).card := by
    rw [Finset.sum_set_coe (f := fun v => (G.neighborFinset v \ A.toFinset).card) A, boundary,
      Finset.card_filter, Fintype.sum_prod_type,
      ← Finset.sum_subset (Finset.subset_univ A.toFinset) (by simp_all)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.card_filter]
    congr 1; ext; simp_all [and_comm]
  have total : ∑ v : A, ((G.induce A).degree v + (G.neighborFinset v \ A.toFinset).card) = A.ncard * 3 := by
    simp [deg, ← Nat.card_coe_set_eq]
  rw [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges] at total
  rw [Nat.odd_iff] at odd
  omega

/-- Deleting a set of total weight strictly less than the common weighted degree
preserves a perfect matching whenever every odd cut has at least that capacity. -/
theorem weighted_avoid (even : Even (Fintype.card V)) (w : Sym2 V → ℕ) (k : ℕ)
    (degree : ∀ y, ∑ x ∈ G.neighborFinset y, w s(y, x) = k)
    (cuts : ∀ A : Set V, Odd A.ncard → k ≤ ∑ p ∈ boundary G A, w s(p.1, p.2))
    (F : Finset (Sym2 V)) (budget : ∑ e ∈ F, w e < k) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ F, e ∉ M.edgeSet := by
  let G' := G.deleteEdges (F : Set (Sym2 V))
  have pm : ∃ M : G'.Subgraph, M.IsPerfectMatching := by
    apply (tutte (G := G')).mpr
    intro U bad
    let D := (⊤ : G'.Subgraph).deleteVerts U
    let C := D.coe
    let part (c : C.ConnectedComponent) : Set V := Subtype.val '' c.supp
    let O := C.oddComponents.toFinset
    let cut (c : C.ConnectedComponent) := boundary G (part c)
    let X := Finset.univ.filter fun p : V × V => s(p.1, p.2) ∈ F
    let incoming := Finset.univ.filter fun p : V × V => p.2 ∈ U ∧ G.Adj p.2 p.1
    have outside (v : V) : v ∈ D.verts ↔ v ∉ U := by simp [D]
    have dis : (O : Set C.ConnectedComponent).PairwiseDisjoint cut := by
      intro c _ d _ hne
      refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
      obtain ⟨a, ha, eq⟩ := (Finset.mem_filter.mp h₁).2.1
      obtain ⟨b, hb, eq'⟩ := (Finset.mem_filter.mp h₂).2.1
      obtain rfl := Subtype.val_injective (eq.trans eq'.symm)
      exact hne (ConnectedComponent.eq_of_common_vertex ha hb)
    have sub : O.biUnion cut ⊆ incoming ∪ X := by
      intro p hp
      obtain ⟨c, _, he⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hx, hy, adj⟩ := (Finset.mem_filter.mp he).2
      by_cases removed : s(p.1, p.2) ∈ F
      · exact Finset.mem_union_right _ (by simpa [X])
      · have hu : p.2 ∈ U := by
          by_contra hn
          refine hy (ConnectedComponent.mem_coe_supp_of_adj hx ((outside _).mpr hn) ?_)
          obtain ⟨v, _, eq⟩ := hx
          exact Subgraph.deleteVerts_adj.mpr ⟨by simp, (outside _).mp (eq ▸ v.property),
            by simp, hn, deleteEdges_adj.mpr ⟨adj, removed⟩⟩
        exact Finset.mem_union_left _ (by simp [incoming, hu, adj.symm])
    have lower : O.card * k ≤ ∑ p ∈ O.biUnion cut, w s(p.1, p.2) := by
      rw [Finset.sum_biUnion dis]
      refine Finset.card_nsmul_le_sum _ _ _ fun c hc => cuts _ ?_
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.mem_toFinset.mp hc :)
    have mass : ∑ p ∈ incoming, w s(p.1, p.2) = k * U.ncard := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      simp [ite_and, Finset.sum_ite_irrel, ← Finset.sum_filter, ← neighborFinset_eq_filter,
        Sym2.eq_swap, degree, Set.ncard_eq_toFinset_card', Nat.mul_comm]
    have lost : ∑ p ∈ X, w s(p.1, p.2) ≤ 2 * ∑ e ∈ F, w e := by
      rw [← Finset.sum_fiberwise_of_maps_to' (g := fun p : V × V => s(p.1, p.2)) (t := F) (by simp [X]),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.sum_const, smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      induction e with
      | h a b =>
        refine (Finset.card_le_card (t := {(a, b), (b, a)}) fun p hp => ?_).trans Finset.card_le_two
        simpa [Prod.ext_iff] using (Finset.mem_filter.mp hp).2
    have total := lower.trans (Finset.sum_le_sum_of_subset sub)
    have union := Finset.sum_union_inter (s₁ := incoming) (s₂ := X) (f := fun p => w s(p.1, p.2))
    have tooMany : U.ncard + 2 ≤ O.card := by
      have count : C.oddComponents.ncard = O.card := Set.ncard_eq_toFinset_card' _
      change U.ncard < C.oddComponents.ncard at bad
      have parity := odd_ncard_oddComponents (G := C)
      have size : D.verts.ncard + U.ncard = Fintype.card V := by
        rw [show D.verts = Uᶜ by ext; simp [D], add_comm, Set.ncard_add_ncard_compl,
          Nat.card_eq_fintype_card]
      rw [Nat.card_coe_set_eq, count, Nat.odd_iff, Nat.odd_iff] at parity
      rw [Nat.even_iff] at even
      omega
    have mul := Nat.mul_le_mul_left k tooMany
    rw [Nat.mul_add, Nat.mul_comm k O.card] at mul
    omega
  obtain ⟨M, hm⟩ := pm
  refine ⟨{ M with adj_sub := fun h => (M.adj_sub h).1 },
    Subgraph.isPerfectMatching_iff.mpr (Subgraph.isPerfectMatching_iff.mp hm), fun e he hmem => ?_⟩
  have hg : e ∈ G'.edgeSet := M.edgeSet_subset hmem
  rw [edgeSet_deleteEdges] at hg
  exact hg.2 he

private theorem two_weight {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ i ∈ s, if p i then 1 else 2) + (s.filter p).card = 2 * s.card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  simp [ite_add_ite, mul_comm]

/-- Count edges inside a chosen matching once and the remaining edges twice.
In particular, any four prescribed edges of the matching can all be omitted. -/
theorem avoid_four (cubic : IsCubic G) (bridgeless : G.IsBridgeless) (P : G.Subgraph)
    (hP : P.IsPerfectMatching)
    (tight : ∀ A : Set V, Odd A.ncard → (boundary G A).card = 3 →
      ((boundary G A).filter fun p => s(p.1, p.2) ∈ P.edgeSet).card ≤ 1)
    (F : Finset (Sym2 V)) (subset : ↑F ⊆ P.edgeSet) (small : F.card ≤ 4) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ F, e ∉ M.edgeSet := by
  apply weighted_avoid G (by simpa [show ∀ v, G.degree v = 3 from cubic, Nat.odd_iff]
    using G.even_card_odd_degree_vertices) (fun e => if e ∈ P.edgeSet then 1 else 2) 5
  · intro v
    obtain ⟨z, hz, uniq⟩ := Subgraph.isPerfectMatching_iff.mp hP v
    have single : ((G.neighborFinset v).filter fun x => s(v, x) ∈ P.edgeSet) = {z} := by
      ext x
      simp
      exact ⟨fun h => uniq x h.2, by rintro rfl; exact ⟨P.adj_sub hz, hz⟩⟩
    have := two_weight (G.neighborFinset v) fun x => s(v, x) ∈ P.edgeSet
    rw [single, Finset.card_singleton, G.card_neighborFinset_eq_degree, cubic v] at this
    omega
  · intro A odd
    have := two_weight (boundary G A) fun p => s(p.1, p.2) ∈ P.edgeSet
    have := Finset.card_filter_le (boundary G A) fun p => s(p.1, p.2) ∈ P.edgeSet
    rcases cut_min G cubic bridgeless A odd with h | h
    · have := tight A odd h
      omega
    · omega
  · rw [Finset.sum_congr rfl fun e he => if_pos (subset he)]
    simp; omega

end WeightedMatching

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ cubic bridgeless P Q hP _ cuts small
  have res := WeightedMatching.avoid_four G cubic bridgeless P hP cuts
    (P.edgeSet ∩ Q.edgeSet).toFinset (by simp) (by rwa [← Set.ncard_eq_toFinset_card'])
  simpa using res
