import OMAReductions.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @deetilya
-- Quotient split adapted from @justinehler’s oeis-a287116.R1.H2.R1.H1.R1.H1.R1.H1.

-- Each nonsquare in this residue class has a direct witness (a, b, M, d).
theorem OMA.solution : OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _ _ _ _
  obtain ⟨q, hmin, hmax, rfl⟩ : ∃ q : ℕ, 10 ≤ q ∧ q ≤ 18 ∧ n = 32 * q + 1 :=
    ⟨n / 32, by omega, by omega, by omega⟩
  interval_cases q
  · exact ⟨3, 3, 81, 3, by decide⟩  -- 321
  · exact ⟨1, 89, 89, 3, by decide⟩  -- 353
  · exact ⟨7, 7, 98, 7, by decide⟩  -- 385
  · exact ⟨1, 5, 105, 3, by decide⟩  -- 417
  · exact ⟨1, 113, 113, 3, by decide⟩  -- 449
  · exact ⟨1, 11, 121, 3, by decide⟩  -- 481
  · exact ⟨1, 13, 130, 7, by decide⟩  -- 513
  · exact ⟨1, 137, 137, 3, by decide⟩  -- 545
  · exact ⟨1, 5, 145, 3, by decide⟩  -- 577
