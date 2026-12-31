import OMAReductions.R_oeis_a137051_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a137051.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a137051.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ r : ℕ, 300 < r → r ≤ 600 → 10^12 ≤ r → UsesDigits (r^2) →     4 ≤ (Nat.digits 10 (r^2)).toFinset.card →     r^2%100000=95441 → ¬ UsesDigits (r^4)

theorem OMA.solution : OMA.R_oeis_a137051_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r _ hmax hmin
  exact False.elim ((by decide : ¬ (10 ^ 12 ≤ (600 : ℕ))) (hmin.trans hmax))

