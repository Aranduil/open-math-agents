import OMAReductions.R_opg_double_critical_graph_conjecture_R3_H2_R1

open SimpleGraph Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R3_H2_R1.H1 := by
  intro V _ G k _ _ hchi hfree _ hs
  obtain ⟨I, hI, hmax⟩ := G.maximumClique_exists
  have hmk : I.card ≤ k := not_lt.1 fun h => hfree.mono h I ⟨hI, rfl⟩
  have cov : ∀ v, ∃ x ∈ I, ¬ G.Adj x v := fun v => by
    by_contra! h
    have := hmax (insert v I) (by
      rw [coe_insert]; exact hI.insert fun x hx _ => (h x hx).symm)
    rw [card_insert_of_notMem fun hv => (h v hv).ne rfl] at this
    omega
  choose f hf hfv using cov
  suffices G.Colorable I.card by
    have := hchi ▸ (this.mono (show I.card ≤ k+1 by omega)).chromaticNumber_le
    norm_cast at this
    omega
  rw [← Fintype.card_coe]
  refine (Coloring.mk (G := G) (fun w => (⟨f w, hf w⟩ : I)) fun {u v} e q => ?_).colorable
  obtain ⟨x, hx, hu, hv⟩ : ∃ x ∈ I, ¬ G.Adj x u ∧ ¬ G.Adj x v :=
    ⟨f v, hf v, (Subtype.mk.inj q : f u = f v) ▸ hfv u, hfv v⟩
  let A x := (G.neighborFinset x)ᶜ
  have ha : 2 < (A x).card := two_lt_card.2 ⟨x, by simp [A], u, by simpa [A], v, by simpa [A],
    fun h => hv (h ▸ e), fun h => hu (h ▸ e.symm), e.ne⟩
  have h2 := hmax {u, v} (by simpa using fun _ => e)
  rw [card_pair e.ne] at h2
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne h2 x
  have key : ∀ y ∈ I, y ≠ x → (A y \ A x).card + (A x).card + k < Fintype.card V := fun y hy hyx => by
    have h := hs x y (hI hx hy hyx.symm)
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (G.neighborFinset x ∩ G.neighborFinset y)
      (by simp [adj_comm])] at h
    rw [card_sdiff_add_card, ← compl_inter, card_compl, inter_comm]
    have := card_le_univ (G.neighborFinset x ∩ G.neighborFinset y)
    omega
  have sub : univ ⊆ A x ∪ (I.erase x).biUnion fun y => A y \ A x := fun w _ => by
    by_cases h : G.Adj x w <;> simp [A, h]
    exact ⟨f w, ⟨fun q => hfv w (q ▸ h), hf w⟩, hfv w⟩
  have := (card_le_card sub).trans <| (card_union_le _ _).trans <| Nat.add_le_add_left
    (card_biUnion_le_card_mul _ _ (Fintype.card V - k - 1 - (A x).card) fun y hy => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hy
      have := key y h2 h1
      omega) _
  rw [card_univ, card_erase_of_mem hx] at this
  have := key y hy hyx
  have : I.card ≤ 6 := by omega
  interval_cases h : I.card <;> omega
