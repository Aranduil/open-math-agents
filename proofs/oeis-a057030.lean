import OMAStatements.S_oeis_a057030

open OMA.S_oeis_a057030

-- Extending each fixed prefix by one translates every source position by one.
theorem shift (r i) : afterStages 1 r (i + 1) = afterStages 0 r i + 1 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [afterStages, afterStages, ← ih]
    congr 1
    simp [sourcePosition]
    split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a057030.main := by
  intro n h
  unfold term
  rw [Nat.add_sub_cancel, afterStages, sourcePosition, if_pos (by omega)]
  have := shift n (n - 1)
  rw [Nat.sub_add_cancel h] at this
  omega
