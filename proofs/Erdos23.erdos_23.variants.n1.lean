import FormalConjectures.ErdosProblems.«23»

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince (shortening); original proof @mbilenko03.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268856
-- Earlier finite certificates: @AminAhantab (#12580), @waldiralberto (#14608).
/-! Enumerate subsets of the actual ten unordered edges, not an adjacency-bit
encoding. Check the ten ascending vertex triples. The kernel finds a cut with at
most one monochromatic edge; the same edge filter certifies the deletion. -/

open SimpleGraph Finset

private theorem cut : ∀ E ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset.powerset,
    (∀ i j k : Fin 5, i < j → j < k → ¬ (s(i,j) ∈ E ∧ s(i,k) ∈ E ∧ s(j,k) ∈ E)) →
    ∃ c : Fin 5 → Fin 2,
      (E.filter fun e => (e.map c).IsDiag).card ≤ 1 := by
  decide +kernel

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n1 := by
  classical
  intro G h
  obtain ⟨c, hc⟩ := cut G.edgeFinset (mem_powerset.2 (edgeFinset_mono le_top))
    (fun i j k _ _ p => h {i,j,k} (is3Clique_triple_iff.2 (by simpa using p)))
  refine ⟨G ⊓ SimpleGraph.comap c ⊤, inf_le_left, ⟨⟨c, (·.2)⟩⟩, ?_⟩
  refine (card_le_card ?_).trans hc
  rintro ⟨i,j⟩
  simp
