import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 126 < n → n ≤ k ^ 2 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p < n + k

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_3683851_R1_H1_R1_H2_R1_H1_R1
