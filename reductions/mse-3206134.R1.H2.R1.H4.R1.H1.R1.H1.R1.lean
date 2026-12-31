import OMAReductions.R_mse_3206134_R1_H2_R1_H4_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H4_R1_H1_R1_H1_R1

open Finset OMA.S_mse_3206134

def H1 : Prop :=
  ∀ n a d : ℕ, n ≤ 75 → 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 0 → a % 2 = 0 → a % 5 ≠ 0 →
    10 ^ 12 ≤ ∏ i ∈ range n, (a + i * d) →
    13 ≤ (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
    2 ^ n ∣ ∏ i ∈ range n, (a + i * d) →
    (∏ i ∈ range n, (a + i * d)) % (5 * 2 ^ n) = a ^ n % (5 * 2 ^ n) →
    (∏ i ∈ range n, (a + i * d)) % d ^ 2 =
      (a ^ n + (∑ i ∈ range n, i) * a ^ (n - 1) * d) % d ^ 2 →
    (∀ k : ℕ,
      Nat.ofDigits 10 ((Nat.digits 10 (∏ i ∈ range n, (a + i * d))).reverse.take k) =
        (∏ i ∈ range n, (a + i * d)) % 10 ^ k) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

def H2 : Prop :=
  ∀ n a d : ℕ, 75 < n → n ≤ 150 → 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 0 → a % 2 = 0 → a % 5 ≠ 0 →
    10 ^ 12 ≤ ∏ i ∈ range n, (a + i * d) →
    13 ≤ (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
    2 ^ n ∣ ∏ i ∈ range n, (a + i * d) →
    (∏ i ∈ range n, (a + i * d)) % (5 * 2 ^ n) = a ^ n % (5 * 2 ^ n) →
    (∏ i ∈ range n, (a + i * d)) % d ^ 2 =
      (a ^ n + (∑ i ∈ range n, i) * a ^ (n - 1) * d) % d ^ 2 →
    (∀ k : ℕ,
      Nat.ofDigits 10 ((Nat.digits 10 (∏ i ∈ range n, (a + i * d))).reverse.take k) =
        (∏ i ∈ range n, (a + i * d)) % 10 ^ k) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

theorem main : H1 → H2 → OMA.R_mse_3206134_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 n a d hhi
  by_cases h : n ≤ 75
  · exact h1 n a d h
  · exact h2 n a d (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_3206134_R1_H2_R1_H4_R1_H1_R1_H1_R1
