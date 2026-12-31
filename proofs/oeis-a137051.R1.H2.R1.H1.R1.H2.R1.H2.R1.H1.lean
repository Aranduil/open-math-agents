import OMAReductions.R_oeis_a137051_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a137051.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a137051.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ r : ℕ, 600 < r → r ≤ 1200 → 10^12 ≤ r → UsesDigits (r^2) →     4 ≤ (Nat.digits 10 (r^2)).toFinset.card →     r^2%100000=45441 → ¬ UsesDigits (r^4)

theorem OMA.solution : OMA.R_oeis_a137051_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro r _ hsmall hlarge
  have h : (1200 : ℕ) < 10 ^ 12 := by decide
  exact False.elim (h.not_ge (le_trans hlarge hsmall))
