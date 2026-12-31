import OMAReductions.R_mse_1088563_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_mse_1088563_R1_H1_R1_H1_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ p q n : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    Transcendental ℚ ((p : ℝ) ^ logb q n)

def H2 : Prop :=
  ∀ p q n : ℕ, 300 < p → p ≤ 300 → p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    Transcendental ℚ ((p : ℝ) ^ logb q n)

theorem main : H1 → H2 → OMA.R_mse_1088563_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p q n hlo
  by_cases h : p ≤ 300
  · exact h1 p q n hlo h
  · exact h2 p q n (Nat.lt_of_not_ge h)

end OMA.R_mse_1088563_R1_H1_R1_H1_R1_H2_R1
