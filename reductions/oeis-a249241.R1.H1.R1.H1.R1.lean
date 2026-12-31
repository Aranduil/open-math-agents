import OMAReductions.R_oeis_a249241_R1_H1_R1

/-!
Bisect H1 band [7, 53] at n = 30.
-/

namespace OMA.R_oeis_a249241_R1_H1_R1_H1_R1

open OMA.S_oeis_a249241

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 30 → n ≤ 100 →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 53 → n ≤ 100 →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249241_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 30
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a249241_R1_H1_R1_H1_R1
