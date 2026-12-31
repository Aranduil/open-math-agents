import OMAReductions.R_oeis_a070247_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a070247.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a070247.R1.H2.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ k : ℕ, 300 < k → (k = 24 ∨ k = 32 ∨ k = 34 ∨ k = 36 ∨ k = 42 ∨ k = 44 ∨     k = 52 ∨ k = 56 ∨ k = 60 ∨ k = 70 ∨ k = 74 ∨ k = 76 ∨     k = 78 ∨ k = 82 ∨ k = 84 ∨ k = 86) →     ¬ (10 ^ (2 ^ k) + 1).Prime

theorem OMA.solution : OMA.R_oeis_a070247_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k hk hlist
  exfalso
  rcases hlist with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
