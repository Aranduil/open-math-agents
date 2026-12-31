import OMAReductions.R_mse_3779447_R1

open ArithmeticFunction

theorem OMA.solution : OMA.R_mse_3779447_R1.H2 := by
  intro x hodd hx
  have h1 : x % 2 = 1 := Nat.odd_iff.mp hodd
  have hx_cases : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 ∨ x = 11 ∨ x = 13 ∨ x = 15 := by omega
  rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [sigma_one_apply]; decide)
