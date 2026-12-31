import OMAReductions.R_oeis_a303234_R1

theorem OMA.solution : OMA.R_oeis_a303234_R1.H1 := by
  intro n h1 h2
  obtain ⟨u, -, a, -, x, -, y, -, h⟩ := (by decide +kernel : ∀ n < 301, 1 < n → ∃ u < 2, ∃ a < 9, ∃ x < 25, ∃ y < 9, u * (u + 1) / 2 + 2 ^ a + (x * (x + 1) / 2 + 2 ^ y) = n) n (by omega) h1
  exact ⟨_, _, ⟨u, a, rfl⟩, ⟨x, y, rfl⟩, h⟩
