import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1

-- Proof ReconstructionConjecture.reconstruction_conjecture.R1.H1.R1.H2.R1.H1.R1.H1:
-- Kelly's lemma for edges and neighbor degree counts:
-- 1. Summing |E(G - x)| = |E(K - σ x)| gives (n - 2)|E(G)| = (n - 2)|E(K)|, so |E(G)| = |E(K)|.
-- 2. Hence G.degree x = |E(G)| - |E(G - x)| = |E(K)| - |E(K - σ x)| = K.degree (σ x).
-- 3. Comparing degree-d counts in the isomorphic cards G - x ≃g K - σ x gives
--    B G x d - B G x (d + 1) = B K (σ x) d - B K (σ x) (d + 1), whence B G x d = B K (σ x) d
--    by induction on d (with B G x 0 = 0 = B K (σ x) 0).
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H1

open SimpleGraph Finset
open scoped Classical

private lemma card_edges {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    #(G.induce {x}ᶜ).edgeFinset + G.degree x = #G.edgeFinset := by
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
    Nat.sub_add_cancel (G.degree_le_card_edgeFinset x)]

private lemma card_deg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (d : ℕ) :
    (∑ y : ↑({x}ᶜ : Set (Fin n)), if (G.induce {x}ᶜ).degree y = d then 1 else 0) +
      (∑ y, if G.Adj y x ∧ G.degree y = d then 1 else 0) + (if G.degree x = d then 1 else 0) =
    (∑ y, if G.Adj y x ∧ G.degree y = d + 1 then 1 else 0) +
      ∑ y, if G.degree y = d then 1 else 0 := by
  have hs (f : Fin n → ℕ) : ∑ y, f y = f x + ∑ y : ↑({x}ᶜ : Set (Fin n)), f y :=
    Fintype.sum_eq_add_sum_subtype_ne f x
  have h (y : ↑({x}ᶜ : Set (Fin n))) :
      (if (G.induce {x}ᶜ).degree y = d then 1 else 0) + (if G.Adj y x ∧ G.degree y = d then 1 else 0) =
      (if G.Adj y x ∧ G.degree y = d + 1 then 1 else 0) + (if G.degree y = d then 1 else 0) := by
    have : (G.induce {x}ᶜ).degree y + (if G.Adj y x then 1 else 0) = G.degree y := by
      simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
      rw [hs fun z => if G.Adj y z then 1 else 0, add_comm]
      rfl
    rw [← this]
    by_cases ha : G.Adj y x <;> simp [ha]
  have := Fintype.sum_congr _ _ h
  simp only [sum_add_distrib] at this
  simp only [hs, SimpleGraph.irrefl, false_and, if_false]
  omega

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H1

open SimpleGraph Finset OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn G K σ hcards
  have hE : #G.edgeFinset = #K.edgeFinset := by
    have h (H : SimpleGraph (Fin n)) :
        (∑ x, #(H.induce {x}ᶜ).edgeFinset) + 2 * #H.edgeFinset = n * #H.edgeFinset := by
      simp [← sum_degrees_eq_twice_card_edges, ← sum_add_distrib, card_edges]
    have hs : ∑ x, #(G.induce {x}ᶜ).edgeFinset = ∑ x, #(K.induce {x}ᶜ).edgeFinset :=
      Fintype.sum_equiv σ _ _ fun x => (hcards x).elim fun f => f.card_edgeFinset_eq
    refine Nat.eq_of_mul_eq_mul_left (show 0 < n - 2 by omega) ?_
    have := h G
    have := h K
    rw [Nat.sub_mul, Nat.sub_mul]; omega
  have hdeg x : G.degree x = K.degree (σ x) := by
    have := card_edges G x
    have := card_edges K (σ x)
    have := (hcards x).elim fun f => f.card_edgeFinset_eq
    omega
  refine fun x => ⟨hdeg x, fun d => ?_⟩
  induction d with
  | zero =>
    have h0 (H : SimpleGraph (Fin n)) z : (∑ y, if H.Adj y z ∧ H.degree y = 0 then 1 else 0) = 0 :=
      sum_eq_zero fun y _ => if_neg fun h => ((H.degree_pos_iff_exists_adj y).2 ⟨z, h.1⟩).ne' h.2
    rw [h0, h0]
  | succ d ih =>
    have hG := card_deg G x d
    have hK := card_deg K (σ x) d
    obtain ⟨f⟩ := hcards x
    rw [← hdeg, ← f.toEquiv.sum_comp] at hK
    simp only [RelIso.coe_fn_toEquiv, Iso.degree_eq] at hK
    have := Equiv.sum_comp σ fun y => if K.degree y = d then 1 else 0
    simp only [← hdeg] at this
    omega
