import OMAReductions.R_Erdos236_erdos_236_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos236.erdos_236.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos236.erdos_236.R2.H2.R1.H2.R1.H2.R1
-- Credit: @Gonhog-Creator
-- H1 := ∀ (i C : ℕ), i % 2 = 0 → i % 2 ≠ 0 → ∀ᶠ n : ℕ in atTop,     C * ((range (Nat.log 2 n + 1)).filter fun k =>       Nat.Prime (n - 2 ^ k) ∧ Nat.Prime (n - 2 ^ (k + (i + 1)))).card ≤ Nat.log 2 n

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro i C h_even h_odd
  exact absurd h_even h_odd

