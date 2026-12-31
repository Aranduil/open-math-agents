import OMAReductions.R_oeis_a287116_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @deetilya
-- Quotient split adapted from @justinehler’s oeis-a287116.R1.H2.R1.H1.R1.H1.R1.H1.

-- Each nonsquare in this residue class has a direct witness (a, b, M, d).
theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hnsq _ _
  obtain ⟨q, hmin, hmax, rfl⟩ : ∃ q : ℕ, 9 ≤ q ∧ q ≤ 18 ∧ n = 32 * q + 17 :=
    ⟨n / 32, by omega, by omega, by omega⟩
  interval_cases q
  · exact ⟨1, 11, 77, 3, by decide⟩  -- 305
  · exact ⟨1, 5, 85, 3, by decide⟩  -- 337
  · exact ⟨2, 47, 94, 7, by decide⟩  -- 369
  · exact ⟨1, 101, 101, 3, by decide⟩  -- 401
  · exact ⟨1, 55, 110, 7, by decide⟩  -- 433
  · exact ⟨3, 3, 117, 3, by decide⟩  -- 465
  · exact ⟨1, 5, 125, 3, by decide⟩  -- 497
  · exact (hnsq ⟨23, by decide⟩).elim  -- 529
  · exact ⟨1, 47, 141, 3, by decide⟩  -- 561
  · exact ⟨1, 149, 149, 3, by decide⟩  -- 593
