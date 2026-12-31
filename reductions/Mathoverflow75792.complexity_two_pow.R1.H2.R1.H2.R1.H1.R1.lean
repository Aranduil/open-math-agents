import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1_H2_R1

/-!
Bisect H1 band (0, 300] at n = 150.
-/

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1_H2_R1_H1_R1

open Mathoverflow75792

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → (∀ i : ℕ, 0 < i → i < n → ∀ k < 2 * i, ¬ Reachable (2 ^ i) k) →
    ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y → 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) →
      Reachable x a → Reachable y b → 2 * n ≤ a + b

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → (∀ i : ℕ, 0 < i → i < n → ∀ k < 2 * i, ¬ Reachable (2 ^ i) k) →
    ∀ x y a b : ℕ, x + y = 2 ^ n → x ≤ y → 8 ^ (n - 1) * x ^ 3 ≤ 3 ^ (2 * n - 1) →
      Reachable x a → Reachable y b → 2 * n ≤ a + b

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 150
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Mathoverflow75792_complexity_two_pow_R1_H2_R1_H2_R1_H1_R1
