import OMAReductions.R_mse_3219050_R2_H2_R2

/-!
Refine H2 at n = 19.
-/

namespace OMA.R_mse_3219050_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 19 → n % 12 = 9 →
    n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 → n % 13 ≠ 5 → n % 13 ≠ 8 →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 19 < n → n % 12 = 9 →
    n % 5 ≠ 2 → n % 5 ≠ 3 → n % 7 ≠ 1 → n % 7 ≠ 6 → n % 13 ≠ 5 → n % 13 ≠ 8 →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

theorem main : H1 → H2 → OMA.R_mse_3219050_R2_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 19
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mse_3219050_R2_H2_R2_H2_R1
