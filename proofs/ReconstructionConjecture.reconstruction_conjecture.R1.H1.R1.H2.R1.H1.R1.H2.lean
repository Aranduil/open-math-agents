import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1

-- Proof ReconstructionConjecture.reconstruction_conjecture.R1.H1.R1.H2.R1.H1.R1.H2:
-- Kelly's lemma for k-cliques containing a vertex:
-- 1. The k-cliques of G avoiding x correspond to the k-cliques of any graph that embeds in G with image
--    the complement of x. Hence G has as many k-cliques avoiding y as K has avoiding σ y.
-- 2. A k-clique avoids exactly n - k vertices, and k < n, so G and K have equally many k-cliques.
-- 3. Subtraction gives the count of k-cliques containing x.
-- Agent: Antigravity
-- Model: Gemini

section
open SimpleGraph Finset
open scoped Classical

private lemma card_avoid {V : Type} [Fintype V] {n k : ℕ} {A : SimpleGraph V} {G : SimpleGraph (Fin n)} {x : Fin n}
    (e : A ↪g G) (he : Set.range e = {x}ᶜ) :
    (A.cliqueFinset k).card = ((G.cliqueFinset k).filter (x ∉ ·)).card := by
  have hu : univ.map e.toEmbedding = {x}ᶜ := coe_injective (by simpa using he)
  have h t : G.IsNClique k (t.map e.toEmbedding) ↔ A.IsNClique k t := by
    simp [isNClique_iff, isClique_iff, Set.Pairwise, e.map_adj_iff]
  refine card_bij (fun s _ => s.map e.toEmbedding) (fun s hs => ?_) (fun _ _ _ _ => map_inj.1) fun t ht => ?_
  · simpa [h, ← subset_compl_singleton, ← hu] using hs
  · simp [← subset_compl_singleton, ← hu, subset_map_iff] at ht
    obtain ⟨ht, u, rfl⟩ := ht
    exact ⟨u, by simpa [h] using ht, rfl⟩

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n G K σ h x k hk
  have e : ∀ y, ((G.cliqueFinset k).filter (y ∉ ·)).card = ((K.cliqueFinset k).filter (σ y ∉ ·)).card := by
    intro y
    obtain ⟨f⟩ := h y
    exact (card_avoid (Embedding.induce {y}ᶜ) Subtype.range_val).symm.trans
      (card_avoid ((Embedding.induce _).comp f.toEmbedding) ((f.surjective.range_comp _).trans Subtype.range_val))
  have s (G : SimpleGraph (Fin n)) : ∑ y, ((G.cliqueFinset k).filter (y ∉ ·)).card = (G.cliqueFinset k).card * (n - k) :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).trans (sum_const_nat fun s hs => by
      simp [bipartiteBelow, filter_not, card_univ_sdiff, (mem_cliqueFinset_iff.1 hs).2])
  have t := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hk) <|
    (s G).symm.trans <| (Fintype.sum_equiv σ _ _ e).trans (s K)
  have a := card_filter_add_card_filter_not (s := G.cliqueFinset k) (x ∈ ·)
  have b := card_filter_add_card_filter_not (s := K.cliqueFinset k) (σ x ∈ ·)
  have := e x
  omega

end
