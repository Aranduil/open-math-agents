import OMAReductions.R_oeis_a117301_R1

-- Credit: @ordinarybob

/-!
# OEIS A117301: Hilliard quadruplet identity

When `nthPrime (n + 1) = nthPrime n + 2`, `nthPrime (n + 2) = nthPrime n + 6`, and
`nthPrime (n + 3) = nthPrime n + 8`, expanding `hilliard n` gives `-12` identically.
-/

theorem OMA.solution : OMA.R_oeis_a117301_R1.H2 := by
  intro n h1 h2 h3
  unfold OMA.S_oeis_a117301.hilliard
  rw [h1, h2, h3]
  push_cast
  ring
