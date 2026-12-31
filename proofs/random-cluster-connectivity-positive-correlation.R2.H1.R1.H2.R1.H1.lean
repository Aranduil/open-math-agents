import OMAReductions.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1

-- Proof of random-cluster-connectivity-positive-correlation.R2.H1.R1.H2.R1.H1
-- Unique path characterization in forests via edge-removal disconnection.

open Finset SimpleGraph
open OMA.S_random_cluster_connectivity_positive_correlation

theorem OMA.solution :
    OMA.R_random_cluster_connectivity_positive_correlation_R2_H1_R1_H2_R1.H1 := by
  classical
  intro n R a b hR hab
  have hm (B : Finset (Sym2 (Fin n))) (q : (spanningGraph B).Walk a b) (e) (he : e ∈ q.edges) :
      e ∈ B ∧ ¬e.IsDiag := by
    simpa [spanningGraph] using q.edges_subset_edgeSet he
  have ht (A B : Finset (Sym2 (Fin n))) (w : (spanningGraph A).Walk a b) (h : ∀ e ∈ w.edges, e ∈ B) :
      ∀ e ∈ w.edges, e ∈ (spanningGraph B).edgeSet := fun e he => by
    simp [spanningGraph, h e he, (hm A w e he).2]
  have key (A : Finset (Sym2 (Fin n))) (hA : A.card + componentCount A = n)
      (w : (spanningGraph A).Walk a b) (hw : w.IsPath) :
      A.filter (fun e => ¬ connectivityEvent a b (A.erase e)) = w.edges.toFinset := by
    ext e
    rw [mem_filter, List.mem_toFinset]
    constructor
    · intro hd
      by_contra h
      exact hd.2 (w.transfer _ (ht A (A.erase e) w fun f hf =>
        mem_erase.mpr ⟨fun e' => h (e' ▸ hf), (hm A w f hf).1⟩)).reachable
    · intro he
      refine ⟨(hm A w e he).1, fun hc => ?_⟩
      obtain ⟨q, hq⟩ := hc.exists_isPath
      have h' := ht _ A q fun f hf => mem_of_mem_erase (hm _ q f hf).1
      obtain ⟨_, _, _, _, _, _, hc⟩ := hw.exists_isCycle_of_ne (hq.transfer h') fun h => by
        rw [h, Walk.edges_transfer] at he
        exact notMem_erase _ _ (hm _ q _ he).1
      have hf := Walk.mk_start_snd_mem_edges hc.not_nil
      refine (isBridge_iff.mpr ?_).notMem_edges_of_isCycle hc hf
      simpa [spanningGraph, connectivityEvent] using
        OMA.R_random_cluster_connectivity_positive_correlation_R2.forest_separates
          (hA.trans (Nat.card_fin n).symm) (Walk.edges_subset_edgeSet _ hf).1
  obtain ⟨w, hw⟩ := hab.exists_isPath
  dsimp only
  rw [key R hR w hw]
  refine ⟨(w.transfer _ (ht R _ w fun e => List.mem_toFinset.mpr)).reachable, fun T hT hsub => ?_⟩
  rw [key T hT _ (hw.transfer (ht R T w fun e he => hsub (List.mem_toFinset.mpr he))),
    Walk.edges_transfer]
