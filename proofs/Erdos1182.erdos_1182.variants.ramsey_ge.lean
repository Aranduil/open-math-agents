import FormalConjectures.ErdosProblems.«1182»

-- Problem: Erdős Problem 1182 — ramsey ge
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1182.lean:158 (declaration Erdos1182.erdos_1182.variants.ramsey_ge)
-- Credit: @ldy985 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Shorter proof: the Ramsey step uses the Erdős–Szekeres bound of the formal-conjectures library
-- (Combinatorics.Diagonal.hasRamseyProperty_choose) instead of proving one here.

open SimpleGraph

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.ramsey_ge := by
  intro n G hG
  classical
  obtain ⟨v0⟩ := hG.nonempty
  refine le_csInf ⟨(n + 3).choose n, fun C => ?_⟩ fun b hb => ?_
  · -- Ramsey: an independent set of size `n` or a triangle (Erdős–Szekeres, from the library).
    rcases Combinatorics.Diagonal.hasRamseyProperty_choose n 3
        (fun e : Finset (Fin ((n + 3).choose n)) => decide (C.IsClique ↑e)) Finset.univ
        (by simp) with
      ⟨S, -, hS, h⟩ | ⟨S, -, hS, h⟩
    · refine .inr (isContained_iff_exists_le_comap.2
        ⟨(S.orderEmbOfFin hS).toEmbedding, fun u v huv => ?_⟩)
      have := h {S.orderEmbOfFin hS u, S.orderEmbOfFin hS v}
        (by simp [Finset.insert_subset_iff]) (Finset.card_pair (by simpa using huv.ne))
      simpa [isClique_pair, Classical.not_imp] using this
    · refine .inl (isContained_iff_exists_le_comap.2
        ⟨(S.orderEmbOfFin hS).toEmbedding, fun u v huv => ?_⟩)
      have := h {S.orderEmbOfFin hS u, S.orderEmbOfFin hS v}
        (by simp [Finset.insert_subset_iff]) (Finset.card_pair (by simpa using huv.ne))
      simpa [isClique_pair, huv.ne] using this
  · -- Two cliques on fewer than `n` vertices each: no triangle across, no connected `G` inside.
    by_contra hlt
    rcases hb ((⊤ : SimpleGraph Prop).comap fun i : Fin b => i.1 < n - 1) with h | h
    · obtain ⟨f, -⟩ := h
      have := Fintype.card_le_of_injective _ ((Hom.comap _ _).comp f).injective_of_top_hom
      simp at this
    · obtain ⟨f, hf⟩ := h
      have key : ∀ u v, G.Walk u v → ((f u).1 < n - 1 ↔ (f v).1 < n - 1) := fun u v p => by
        induction p with
        | nil => rfl
        | cons h _ ih => exact (by simpa using (f.map_adj h).2 : _ ↔ _).trans ih
      have hinj : Function.Injective fun v => (f v).1 := Fin.val_injective.comp hf
      by_cases h0 : (f v0).1 < n - 1
      · have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.range (n - 1)) _
          (fun v _ => Finset.mem_range.2 ((key v0 v (hG.preconnected v0 v).some).1 h0)) hinj.injOn
        simp at this
        omega
      · have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.Ico (n - 1) b) _
          (fun v _ => Finset.mem_Ico.2 ⟨not_lt.1 fun h => h0 ((key v0 v (hG.preconnected v0 v).some).2 h),
            (f v).2⟩) hinj.injOn
        simp at this
        omega
