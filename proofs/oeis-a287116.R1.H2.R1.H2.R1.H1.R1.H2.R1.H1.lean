import OMAReductions.R_oeis_a287116_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @deetilya
-- Quotient split adapted from @justinehler’s oeis-a287116.R1.H2.R1.H1.R1.H1.R1.H1.

-- Each nonsquare in this residue class has a direct witness (a, b, M, d).
theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hnsq _ _
  obtain ⟨q, hmin, hmax, rfl⟩ : ∃ q : ℕ, 10 ≤ q ∧ q ≤ 18 ∧ n = 32 * q + 9 :=
    ⟨n / 32, by omega, by omega, by omega⟩
  interval_cases q
  · exact ⟨1, 83, 83, 3, by decide⟩  -- 329
  · exact (hnsq ⟨19, by decide⟩).elim  -- 361
  · exact ⟨1, 11, 99, 3, by decide⟩  -- 393
  · exact ⟨1, 107, 107, 3, by decide⟩  -- 425
  · exact ⟨1, 5, 115, 3, by decide⟩  -- 457
  · exact ⟨1, 41, 123, 3, by decide⟩  -- 489
  · exact ⟨1, 131, 131, 3, by decide⟩  -- 521
  · exact ⟨1, 20, 140, 7, by decide⟩  -- 553
  · exact ⟨5, 10, 150, 15, by decide⟩  -- 585
