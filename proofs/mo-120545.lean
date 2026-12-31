import OMAStatements.S_mo_120545

/-!
# mo-120545: clearing denominators in `u/(a+bx) + v/(c+dx) = 0`

With both denominators nonzero, `u/A + v/C = (uC + vA)/(AC)`, which vanishes iff `uC + vA = 0`.
-/

-- Problem: MathOverflow 120545
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x hA hC
  rw [div_add_div _ _ hA hC, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (mul_ne_zero hA hC)
  · intro h
    left
    linarith
