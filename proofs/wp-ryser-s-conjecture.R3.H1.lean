import OMAReductions.R_wp_ryser_s_conjecture_R3

-- Credit: @bigdegenenergy

open Finset in
theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R3.H1 := by
  intro V _ _ part H hH
  classical
  let A : Finset V := {v | part v = 0}
  let adj (u : V) : Finset V := {w | part w = 1 ∧ ∃ e ∈ H, u ∈ e ∧ w ∈ e}
  obtain ⟨S, hS, hmax⟩ := A.powerset.exists_max_image (fun X => (#X : ℤ) - #(X.biUnion adj))
    ⟨∅, empty_mem_powerset A⟩
  let D : Finset (Fin (#S - #(S.biUnion adj))) := univ
  obtain ⟨f, hf, hfm⟩ := (all_card_le_biUnion_card_iff_exists_injective
      fun u : A => (adj u).disjSum D).1 fun X => by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have h := hmax (X.image (↑)) (mem_powerset.2 (image_subset_iff.2 fun u _ => u.2))
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at h
    refine le_trans ?_ (card_le_card (s := (X.biUnion fun u => adj u).disjSum D) ?_)
    · simp [D]; omega
    · rintro (w | i) hw <;> simp [D] at hw ⊢
      exacts [hw, ⟨_, _, hx⟩]
  have hA : ∀ u : A, part u = 0 := fun u => (mem_filter.1 u.2).2
  have hp : ∀ u w, f u = .inl w → part w = 1 ∧ ∃ e ∈ H, ↑u ∈ e ∧ w ∈ e := fun u w h => by
    simpa [adj, h] using hfm u
  let M : Finset (Finset V) := {e ∈ H | ∃ u w, f u = .inl w ∧ ↑u ∈ e ∧ w ∈ e}
  refine ⟨A \ S ∪ S.biUnion adj, fun e he => ?_, M, filter_subset _ _, fun e he e' he' hne => ?_, ?_⟩
  · obtain ⟨u, ⟨hue, hu⟩, -⟩ := hH e he 0
    obtain ⟨w, ⟨hwe, hw⟩, -⟩ := hH e he 1
    by_cases h : u ∈ S
    · exact ⟨w, mem_inter.2 ⟨hwe, mem_union_right _ <| mem_biUnion.2
        ⟨u, h, (mem_filter_univ _).2 ⟨hw, e, he, hue, hwe⟩⟩⟩⟩
    · exact ⟨u, by simp [A, *]⟩
  · obtain ⟨he, u, w, hu, hue, hwe⟩ := mem_filter.1 he
    obtain ⟨he', u', w', hu', hue', hwe'⟩ := mem_filter.1 he'
    refine disjoint_left.2 fun x hx hx' => hne ?_
    have huu : u = u' := by
      obtain h | h : part x = 0 ∨ part x = 1 := by omega
      · exact Subtype.ext <| ((hH e he 0).unique ⟨hue, hA u⟩ ⟨hx, h⟩).trans
          ((hH e' he' 0).unique ⟨hx', h⟩ ⟨hue', hA u'⟩)
      · apply hf
        rw [hu, hu', (hH e he 1).unique ⟨hwe, (hp u w hu).1⟩ ⟨hx, h⟩,
          (hH e' he' 1).unique ⟨hwe', (hp u' w' hu').1⟩ ⟨hx', h⟩]
    subst huu
    cases hu.symm.trans hu'
    have key : ∀ a ∈ H, ∀ b : Finset V, ↑u ∈ a → w ∈ a → ↑u ∈ b → w ∈ b → a ⊆ b :=
      fun a ha b h1 h2 h3 h4 y hy => by
        obtain h | h : part y = 0 ∨ part y = 1 := by omega
        · rwa [(hH a ha 0).unique ⟨hy, h⟩ ⟨h1, hA u⟩]
        · rwa [(hH a ha 1).unique ⟨hy, h⟩ ⟨h2, (hp u w hu).1⟩]
    exact (key e he e' hue hwe hue' hwe').antisymm (key e' he' e hue' hwe' hue hwe)
  · have h1 : #(univ.image f) ≤ #((M.biUnion fun e => {w ∈ e | part w = 1}).disjSum D) :=
      card_le_card <| image_subset_iff.2 fun u _ => by
        rcases h : f u with w | i
        · obtain ⟨hw, e, he, hue, hwe⟩ := hp u w h
          exact inl_mem_disjSum.2 <| mem_biUnion.2
            ⟨e, mem_filter.2 ⟨he, u, w, h, hue, hwe⟩, mem_filter.2 ⟨hwe, hw⟩⟩
        · simp [D]
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe, card_disjSum] at h1
    have h2 := card_biUnion_le_card_mul M (fun e => {w ∈ e | part w = 1}) 1 fun e he =>
      card_le_one.2 fun a ha b hb =>
        (hH e (mem_filter.1 he).1 1).unique (mem_filter.1 ha) (mem_filter.1 hb)
    have h3 := card_union_le (A \ S) (S.biUnion adj)
    rw [card_sdiff_of_subset (mem_powerset.1 hS)] at h3
    have h4 := hmax ∅ (empty_mem_powerset A)
    have h5 := card_le_card (mem_powerset.1 hS)
    simp [D] at h1 h4
    omega
