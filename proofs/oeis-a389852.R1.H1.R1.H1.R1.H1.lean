import OMAReductions.R_oeis_a389852_R1_H1_R1_H1_R1

-- Step oeis-a389852.R1.H1.R1.H1.R1.H1
-- Credit: @Qwert-ly

theorem OMA.solution : OMA.R_oeis_a389852_R1_H1_R1_H1_R1.H1 := by
  intro n hn _ h
  by_cases h₁ : n % 36 = 18
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 36 * t + 18 := ⟨n / 36, by omega⟩
    intros
    let z := 72*t^4 + 144*t^3 + 192*t^2 + 117*t + 48
    refine ⟨z + 6*t + 3, 36*t^3 + 66*t^2 + 63*t + 28,
      36*t^3 + 42*t^2 + 39*t + 5, z, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold z) <;> first | positivity | ring
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 36 * t + 72 := ⟨n / 36 - 2, by omega⟩
  intros
  let z := 6*t^4 + 48*t^3 + 174*t^2 + 310*t + 249
  refine ⟨z + 4*t + 8, 6*t^3 + 30*t^2 + 62*t + 38,
    6*t^3 + 42*t^2 + 110*t + 114, z, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold z) <;> first | positivity | ring
