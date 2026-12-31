import OMAReductions.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 12096.
-/

namespace OMA.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 6048 < n → n ≤ 12096 → n % 2 = 0 → moebius (n - 1) ≠ 1 → moebius (n / 2) ≠ 1 →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ moebius a = 1 ∧ moebius b = 1

def H2 : Prop :=
  ∀ n : ℕ, 12096 < n → n % 2 = 0 → moebius (n - 1) ≠ 1 → moebius (n / 2) ≠ 1 →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ moebius a = 1 ∧ moebius b = 1

theorem main : H1 → H2 → OMA.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 12096
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a285796_R1_H2_R1_H1_R1_H2_R1_H2_R1
