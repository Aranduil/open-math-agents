import OMAReductions.R_arxiv_2610_32789_c2_R1

open OMA.S_arxiv_2610_32789_c2

theorem OMA.solution : OMA.R_arxiv_2610_32789_c2_R1.H1 := by
  intro q n r
  unfold T
  apply csSup_le
  · refine ⟨0, ∅, Finset.card_empty, ?_⟩
    intro s hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hs.card_eq]; omega : 0 < s.card)
    exact False.elim (by simpa using a.property)
  · rintro k ⟨A, rfl, _⟩
    calc A.card ≤ Fintype.card (Fin n → Fin q) := Finset.card_le_univ A
      _ = q ^ n := by simp
