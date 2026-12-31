import OMAReductions.R_oeis_a287116_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @deetilya
-- Quotient split adapted from @justinehler’s oeis-a287116.R1.H2.R1.H1.R1.H1.R1.H1.

-- Each nonsquare in this residue class has a direct witness (a, b, M, d).
theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hnsq _ _
  obtain ⟨q, hmin, hmax, rfl⟩ : ∃ q : ℕ, 9 ≤ q ∧ q ≤ 17 ∧ n = 32 * q + 25 :=
    ⟨n / 32, by omega, by omega, by omega⟩
  interval_cases q
  · exact ⟨1, 20, 80, 7, by decide⟩  -- 313
  · exact ⟨1, 29, 87, 3, by decide⟩  -- 345
  · exact ⟨1, 5, 95, 3, by decide⟩  -- 377
  · exact ⟨1, 13, 104, 7, by decide⟩  -- 409
  · exact (hnsq ⟨21, by decide⟩).elim  -- 441
  · exact ⟨1, 17, 119, 3, by decide⟩  -- 473
  · exact ⟨1, 43, 129, 11, by decide⟩  -- 505
  · exact ⟨1, 5, 135, 3, by decide⟩  -- 537
  · exact ⟨1, 11, 143, 3, by decide⟩  -- 569
