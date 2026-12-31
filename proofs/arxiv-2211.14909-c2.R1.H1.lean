import OMAReductions.R_arxiv_2211_14909_c2_R1

open OMA.S_arxiv_2211_14909_c2

theorem OMA.solution : OMA.R_arxiv_2211_14909_c2_R1.H1 := by
  unfold OMA.R_arxiv_2211_14909_c2_R1.H1 P
  have huniq : Unique {S : Finset (ℤ × ℤ) // S.card = 1 ∧ IsPoly S} := by
    refine ⟨⟨⟨{(0, 0)}, by simp, ?_⟩⟩, ?_⟩
    · refine ⟨by simp, by simp, ?_⟩
      refine { preconnected := ?_, nonempty := ⟨⟨(0, 0), by simp⟩⟩ }
      intro a b
      have ha : a = ⟨(0, 0), by simp⟩ := Subtype.ext (Finset.mem_singleton.mp a.property)
      have hb : b = ⟨(0, 0), by simp⟩ := Subtype.ext (Finset.mem_singleton.mp b.property)
      rw [ha, hb]
    · rintro ⟨S, hcard, h0, _, _⟩
      apply Subtype.ext
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
      have hc : (0, 0) = c := Finset.mem_singleton.mp h0
      simp [hc]
  exact Nat.card_unique
