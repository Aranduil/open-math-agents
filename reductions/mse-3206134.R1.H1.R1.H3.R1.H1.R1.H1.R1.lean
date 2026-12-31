import OMAReductions.R_mse_3206134_R1_H1_R1_H3_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_mse_3206134_R1_H1_R1_H3_R1_H1_R1_H1_R1

open Finset OMA.S_mse_3206134

def H1 : Prop :=
  ∀ n a d : ℕ, n ≤ 75 → 6 ≤ n → 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → (a % 5 = 0 ∨ d % 5 ≠ 0) →
    (((∏ i ∈ range n, (a + i * d)) % 100 = 25 ∧
      ∃ k, 52 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
        ∏ i ∈ range n, (a + i * d) < 53 * 10 ^ k) ∨
     ((∏ i ∈ range n, (a + i * d)) % 100 = 75 ∧
      ∃ k, 57 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
        ∏ i ∈ range n, (a + i * d) < 58 * 10 ^ k)) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

def H2 : Prop :=
  ∀ n a d : ℕ, 75 < n → n ≤ 150 → 6 ≤ n → 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → (a % 5 = 0 ∨ d % 5 ≠ 0) →
    (((∏ i ∈ range n, (a + i * d)) % 100 = 25 ∧
      ∃ k, 52 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
        ∏ i ∈ range n, (a + i * d) < 53 * 10 ^ k) ∨
     ((∏ i ∈ range n, (a + i * d)) % 100 = 75 ∧
      ∃ k, 57 * 10 ^ k ≤ ∏ i ∈ range n, (a + i * d) ∧
        ∏ i ∈ range n, (a + i * d) < 58 * 10 ^ k)) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

theorem main : H1 → H2 → OMA.R_mse_3206134_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 n a d hhi
  by_cases h : n ≤ 75
  · exact h1 n a d h
  · exact h2 n a d (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_3206134_R1_H1_R1_H3_R1_H1_R1_H1_R1
