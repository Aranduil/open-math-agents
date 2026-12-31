import OMAStatements.S_oeis_a077866

open Finset OMA.S_oeis_a077866
theorem OMA.solution : type_of% @OMA.S_oeis_a077866.main := by
  have e n : b n = ∑ j ∈ range n, (n - (j + 1) - (j + 1)) * 2 ^ j := by
    trans #((range n).sigma λ j ↦ (Ioc (j + 1) (n - (j + 1))).sigma λ y ↦ (Ioo y (y + j + 1)).powerset)
    · symm
      apply card_nbij λ ⟨j, y, T⟩ ↦ {j + 1, y, y + j + 1} ∪ T
      · rintro ⟨j, y, T⟩ h
        simp
        exact ⟨by grind, j + 1, y, y + j + 1, by grind⟩
      · rintro ⟨j, y, T⟩ h ⟨J, Y, U⟩ H g
        simp [Set.subset_def, Finset.ext_iff] at *
        grind [g (j+1),g (J+1),g y,g Y]
      · simp
        rintro S ⟨s, x, y, m, h⟩
        exact ⟨⟨x - 1, y, S ∩ Ioo y m⟩, by simp; grind, by grind⟩
    · simp [add_assoc]
  have r n : b (n + 2) = 2 * b n + n := by
    rw [e, e, sum_range_succ', sum_range_succ, mul_sum]
    grind
  simp [e 0,e 1,r]
  intro n
  induction n using a.induct <;> simp [r,e 0,e 1,a] at *; grind
