import OMAReductions.R_Erdos396_erdos_396_R42_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R42_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k →
      ∃ a : ℕ, k + 1 < p ^ a ∧
        n % p ^ (a + ((k + 1).factorial).factorization p) =
          (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) ∧
    ∀ p e : ℕ, p.Prime → k < p → 0 < e → p ^ e ≤ n → n % p ^ e ≤ k →
      ∃ b : ℕ, e ≤ ((Ico 1 b).filter fun j : ℕ =>
        p ^ j ≤ 2 * ((n / p ^ e) % p ^ j)).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k →
      ∃ a : ℕ, k + 1 < p ^ a ∧
        n % p ^ (a + ((k + 1).factorial).factorization p) =
          (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) ∧
    ∀ p e : ℕ, p.Prime → k < p → 0 < e → p ^ e ≤ n → n % p ^ e ≤ k →
      ∃ b : ℕ, e ≤ ((Ico 1 b).filter fun j : ℕ =>
        p ^ j ≤ 2 * ((n / p ^ e) % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R42_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R42_H2_R1_H2_R1_H1_R1_H2_R1
