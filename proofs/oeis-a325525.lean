import OMAStatements.S_oeis_a325525

open OMA.S_oeis_a325525

-- If two skipped numbers differ by 8 then both are multiples of 4.
-- From such a starting point the modular witness occurs before offset 8.
theorem OMA.solution : type_of% @OMA.S_oeis_a325525.main := by
  rintro x y ⟨h, hx, hy, e⟩
  unfold Mem selected at hx hy
  obtain ⟨d, _, _, hd, q⟩ := (by decide +kernel : ∀ r < 144, ∃ d < 10, 0 < d ∧
    (4 ∣ r → d < 8) ∧ (3 ∣ r+d ∧ ¬ 9 ∣ r+d ∧ ¬ 4 ∣ r+d ∨
                        4 ∣ r+d ∧ ¬ 16 ∣ r+d ∧ ¬ 3 ∣ r+d)) (x%144) (by omega)
  suffices y ≤ x + d by split at hx <;> split at hy <;> omega
  apply not_lt.1
  intro l
  apply e (x+d) (by omega) l
  refine ⟨by omega, ?_⟩
  rw [selected, dif_pos (by omega)]
  unfold selected
  split_ifs <;> omega
