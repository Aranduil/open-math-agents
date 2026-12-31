import OMAReductions.R_mse_3587363_R3_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mse_3587363_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k a b : ℕ, 600 < n → n ≤ 1200 → 3 < k → 2 ≤ b → n.factorial + k = a ^ b →
    (¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) → n ≤ k

def H2 : Prop :=
  ∀ n k a b : ℕ, 1200 < n → 3 < k → 2 ≤ b → n.factorial + k = a ^ b →
    (¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) → n ≤ k

theorem main : H1 → H2 → OMA.R_mse_3587363_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k a b hlo
  by_cases h : n ≤ 1200
  · exact h1 n k a b hlo h
  · exact h2 n k a b (Nat.lt_of_not_ge h)

end OMA.R_mse_3587363_R3_H2_R1_H2_R1_H2_R1
