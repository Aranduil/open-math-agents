import OMAReductions.R_oeis_a389852_R1_H1_R1

-- Step oeis-a389852.R1.H1.R1.H2
-- Credit: @Qwert-ly

theorem OMA.solution : OMA.R_oeis_a389852_R1_H1_R1.H2 := by
  intro n hn _ h₃ h₂
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, 0 < t ∧ n = 6 * t + 3 :=
    ⟨n / 6, by omega, by omega⟩
  intros
  let z := 3 * t ^ 3 + 12 * t ^ 2 + 14 * t + 4
  refine ⟨z + 1, t, 3 * t ^ 2 + 8 * t + 4, z, by omega, ht, by omega, by omega, ?_⟩
  unfold z
  ring
