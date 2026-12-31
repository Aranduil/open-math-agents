import OMAReductions.R_oeis_a060464_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 2640.
-/

namespace OMA.R_oeis_a060464_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1320 < n → n ≤ 2640 → n % 9 = 2 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 2640 < n → n % 9 = 2 →
    (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n) →
    (∀ a : ℤ, 2 < |(n : ℤ) - a ^ 3|) →
    (∀ a b : ℤ, |(n : ℤ) - a ^ 3| ≠ 6 * b ^ 2 + 2) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2640
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a060464_R1_H2_R1_H2_R1_H2_R1_H2_R1
