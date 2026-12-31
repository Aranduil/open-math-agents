import OMAReductions.R_oeis_a351338_R1_H3_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 81200.
-/

namespace OMA.R_oeis_a351338_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 40600 < n → n ≤ 81200 → n % 9 = 4 ∨ n % 9 = 5 →
    (∀ d : ℕ, 2 ≤ d → ¬ d^3 ∣ n) →
    (∀ r s : ℤ, 3*(r^2-2*s^2) ≠ 7 - 4*n ∧ 3*(r^2-2*s^2) ≠ 7 + 4*n) →
    ∃ a b c d : ℤ, c+d < 0 ∧ (n : ℤ) = a^3+b^3+c^3+d^3

def H2 : Prop :=
  ∀ n : ℕ, 81200 < n → n % 9 = 4 ∨ n % 9 = 5 →
    (∀ d : ℕ, 2 ≤ d → ¬ d^3 ∣ n) →
    (∀ r s : ℤ, 3*(r^2-2*s^2) ≠ 7 - 4*n ∧ 3*(r^2-2*s^2) ≠ 7 + 4*n) →
    ∃ a b c d : ℤ, c+d < 0 ∧ (n : ℤ) = a^3+b^3+c^3+d^3

theorem main : H1 → H2 → OMA.R_oeis_a351338_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 81200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351338_R1_H3_R1_H3_R1_H2_R1_H2_R1
