import OMAReductions.R_oeis_a385678_R1_H2_R1_H2_R1

/-!
Bisect H1 band (400, 800] at n = 600.
-/

namespace OMA.R_oeis_a385678_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a385678 Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 600 → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 →
        IsCoprime (totientPoly n p) (X ^ (p ^ k) - X)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 800 → ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 - 2 * n + 4 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 →
        IsCoprime (totientPoly n p) (X ^ (p ^ k) - X)

theorem main : H1 → H2 → OMA.R_oeis_a385678_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a385678_R1_H2_R1_H2_R1_H1_R1
