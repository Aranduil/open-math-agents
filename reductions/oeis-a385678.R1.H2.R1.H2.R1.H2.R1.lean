import OMAReductions.R_oeis_a385678_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1600.
-/

namespace OMA.R_oeis_a385678_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a385678 Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1600 → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 →
        IsCoprime (totientPoly n p) (X ^ (p ^ k) - X)

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 →
        IsCoprime (totientPoly n p) (X ^ (p ^ k) - X)

theorem main : H1 → H2 → OMA.R_oeis_a385678_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a385678_R1_H2_R1_H2_R1_H2_R1
