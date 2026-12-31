import OMAStatements.S_oeis_a025756

-- Shorter proof: @midnitefox.
open OMA.S_oeis_a025756 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025756.main := by
  rintro (_ | _ | _ | n) h <;> try omega
  have step (r : ℚ) (j : ℕ) := Ring.choose_smul_choose r (Nat.le_succ j)
  simp at step
  simp [a, d, term, Finset.sum_range_succ]
  grind
