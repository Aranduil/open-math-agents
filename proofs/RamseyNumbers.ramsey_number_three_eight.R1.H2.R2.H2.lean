import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2

open Finset SimpleGraph

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2.H2 := by
  classical
  rintro V _ _ G tri T A ia dis three
  obtain ⟨B, sub, card⟩ := exists_subset_card_eq three
  obtain ⟨x, hx, y, hy, ne, hxy⟩ : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬G.Adj x y := by
    by_contra! h; exact tri B ⟨fun _ ha _ hb => h _ ha _ hb, card⟩
  obtain ⟨hxT, hxA, hxG⟩ := (mem_filter.mp (sub hx)).2
  obtain ⟨hyT, hyA, hyG⟩ := (mem_filter.mp (sub hy)).2
  refine ⟨insert y (insert x A), ⟨?_, by simp [card_insert_of_notMem, ne.symm, hyA, hxA]⟩,
    by simp [dis, hyT, hxT]⟩
  simp only [coe_insert, isClique_insert, mem_coe, compl_adj]
  refine ⟨⟨ia, fun a ha _ => ⟨fun e => hxA (e ▸ ha), hxG a ha⟩⟩, fun a ha _ => ?_⟩
  rcases ha with rfl | ha
  · exact ⟨ne.symm, fun h => hxy h.symm⟩
  · exact ⟨fun e => hyA (e ▸ ha), hyG a ha⟩
