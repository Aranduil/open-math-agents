import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 600 < n → n ≤ 1200 → 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

def H2 : Prop :=
  ∀ n k : ℕ, 1200 < n → 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 1200
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_mse_3683851_R1_H1_R1_H2_R1_H2_R1_H2_R1
