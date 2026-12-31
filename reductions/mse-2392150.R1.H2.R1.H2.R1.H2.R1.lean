import OMAReductions.R_mse_2392150_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mse_2392150_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n → 1408 ≤ n → n % 3 = 2 →
    ∃ a : ℕ, 0 < a ∧ 2 * a ≤ n ∧
      (a ^ 2 + (n - a) ^ 2).Prime ∧ (a ^ 2 + (n - a + 2) ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n → 1408 ≤ n → n % 3 = 2 →
    ∃ a : ℕ, 0 < a ∧ 2 * a ≤ n ∧
      (a ^ 2 + (n - a) ^ 2).Prime ∧ (a ^ 2 + (n - a + 2) ^ 2).Prime

theorem main : H1 → H2 → OMA.R_mse_2392150_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mse_2392150_R1_H2_R1_H2_R1_H2_R1
