import OMAReductions.R_oeis_a233204_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1212.
-/

namespace OMA.R_oeis_a233204_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 606 < n → n ≤ 1212 → Nat.nth Nat.Prime (n - 2) % 5 = 1 →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1212 < n → Nat.nth Nat.Prime (n - 2) % 5 = 1 →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233204_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1212
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a233204_R2_H1_R1_H2_R1_H2_R1
