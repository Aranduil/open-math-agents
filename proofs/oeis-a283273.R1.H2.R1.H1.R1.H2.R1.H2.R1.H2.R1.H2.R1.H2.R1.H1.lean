import OMAReductions.R_oeis_a283273_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a283273_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k ≤ 18 ∧ n = 1105 + 8 * k :=
    ⟨n / 8 - 138, by omega, by omega⟩
  interval_cases k
  · exact ⟨30, 6, 13, by decide, 9, Or.inl (by decide)⟩
  · exact ⟨2, 22, 25, by decide, 11, Or.inl (by decide)⟩
  · exact ⟨14, 22, 21, by decide, 11, Or.inl (by decide)⟩
  · exact ⟨15, 30, 2, by decide, 9, Or.inl (by decide)⟩
  · exact ⟨14, 10, 29, by decide, 11, Or.inl (by decide)⟩
  · exact ⟨13, 24, 20, by decide, 11, Or.inl (by decide)⟩
  · exact ⟨33, 8, 0, by decide, 7, Or.inl (by decide)⟩
  · exact ⟨24, 24, 3, by decide, 9, Or.inl (by decide)⟩
  · exact ⟨3, 26, 22, by decide, 11, Or.inl (by decide)⟩
  · exact ⟨-32, 12, 3, by decide, 1, Or.inl (by decide)⟩
  · exact ⟨20, 16, 23, by decide, 11, Or.inl (by decide)⟩
  · exact ⟨34, 6, 1, by decide, 7, Or.inl (by decide)⟩
  · exact ⟨-29, 18, 6, by decide, 5, Or.inl (by decide)⟩
  · exact ⟨7, 34, 2, by decide, 9, Or.inl (by decide)⟩
  · exact ⟨-31, 16, 0, by decide, 1, Or.inl (by decide)⟩
  · exact ⟨18, 30, 1, by decide, 9, Or.inl (by decide)⟩
  · exact ⟨33, -12, 0, by decide, 3, Or.inl (by decide)⟩
  · exact ⟨21, 20, 20, by decide, 11, Or.inl (by decide)⟩
  · exact ⟨30, 18, 5, by decide, 9, Or.inl (by decide)⟩
