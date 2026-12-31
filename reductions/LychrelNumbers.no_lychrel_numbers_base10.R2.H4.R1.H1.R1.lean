import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1

/-!
Bisect H1 band (7688, 8688] at n = 8188.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1

open LychrelNumbers
open Function

def H1 : Prop :=
  ∀ n : ℕ, 7688 < n → n ≤ 8188 → 11 ∣ n → ¬ IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    n ≠ 13783 → n ≠ 17787 → lychrelStep n ≠ 13783 → lychrelStep n ≠ 17787 →
    (∀ m : ℕ, 0 < m → m < n → 11 ∣ m →
      lychrelStep m ≠ n ∧ lychrelStep m ≠ lychrelStep n) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 8188 < n → n ≤ 8688 → 11 ∣ n → ¬ IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    n ≠ 13783 → n ≠ 17787 → lychrelStep n ≠ 13783 → lychrelStep n ≠ 17787 →
    (∀ m : ℕ, 0 < m → m < n → 11 ∣ m →
      lychrelStep m ≠ n ∧ lychrelStep m ≠ lychrelStep n) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 8188
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1
