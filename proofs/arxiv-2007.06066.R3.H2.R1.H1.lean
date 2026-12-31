import OMAReductions.R_arxiv_2007_06066_R3_H2_R1

-- Credit: @nobody519

open OMA.S_arxiv_2007_06066 SimpleGraph Finset in
theorem OMA.solution : OMA.R_arxiv_2007_06066_R3_H2_R1.H1 := by
  intro n G _ x hmax hx ⟨c, hc⟩
  obtain ⟨y, hxy, hu⟩ := degree_eq_one_iff_existsUnique_adj.1 hx
  set G' := G.deleteIncidenceSet x
  have lt : #(G'.neighborFinset y) < 4 := by
    refine (card_le_card (t := (G.neighborFinset y).erase x) fun z => ?_).trans_lt
      ((card_erase_lt_of_mem (by simpa using hxy.symm)).trans_le
        ((G.degree_le_maxDegree y).trans hmax))
    simp [G', deleteIncidenceSet_adj]
    tauto
  obtain ⟨k, -, hk⟩ := exists_card_fiber_lt_of_card_lt_mul (n := 2) (t := univ)
    (f := fun z => c s(y, z)) lt
  refine ⟨Function.update c s(x, y) k, fun i => ?_⟩
  have step (u v) (h : (colorClass G (Function.update c s(x, y) k) i).Adj u v) :
      (colorClass G' c i).Adj u v ∨ i = k ∧ s(u, v) = s(x, y) := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    by_cases he : s(u, v) = s(x, y)
    · simp [he] at h2
      exact Or.inr ⟨h2.symm, he⟩
    · rw [Function.update_of_ne he] at h2
      refine Or.inl ⟨⟨deleteIncidenceSet_adj.2 ⟨h1, ?_, ?_⟩, h2⟩, h3⟩
      · rintro rfl
        exact he (by rw [hu v h1])
      · rintro rfl
        exact he (by rw [hu u h1.symm, Sym2.eq_swap])
  refine ⟨?_, fun v => ?_⟩
  · refine ((hc i).1.sup_edge_of_not_reachable (u := x) (v := y) fun r => ?_).anti
      fun u v h => (step u v h).imp_right fun he => (adj_edge ..).2 ⟨he.2.symm, h.ne⟩
    exact (r.nonempty_neighborSet_left hxy.ne).elim
      fun w h => (deleteIncidenceSet_adj.1 h.1.1).2.1 rfl
  by_cases hvx : v = x
  · subst v
    exact (Set.ncard_le_ncard (t := {y}) fun z h => hu z h.1.1).trans (by simp)
  by_cases h : v = y ∧ i = k
  · obtain ⟨rfl, rfl⟩ := h
    refine (Set.ncard_le_ncard
      (t := ↑(insert x {z ∈ G'.neighborFinset v | c s(v, z) = i})) fun z h => ?_).trans
      ((Set.ncard_coe_finset _).trans_le ((card_insert_le _ _).trans hk))
    rcases step v z h with h | ⟨_, he⟩
    · exact mem_insert_of_mem (mem_filter.2 ⟨(mem_neighborFinset ..).2 h.1.1, h.1.2⟩)
    · exact mem_insert.2 (.inl (Sym2.congr_right.1 (he.trans Sym2.eq_swap)))
  refine (Set.ncard_le_ncard fun z hz => ?_).trans ((hc i).2 v)
  refine (step v z hz).resolve_right fun ⟨hi, he⟩ => ?_
  rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [hvx h1, h ⟨h1, hi⟩]
