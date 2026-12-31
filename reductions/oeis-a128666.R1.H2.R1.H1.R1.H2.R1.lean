import OMAReductions.R_oeis_a128666_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 56.
-/

namespace OMA.R_oeis_a128666_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a128666

def H1 : Prop :=
  ∀ n : ℕ, 28 < n → n ≤ 56 → n ≤ 50 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) - (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ))

def H2 : Prop :=
  ∀ n : ℕ, 56 < n → n ≤ 50 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) - (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ))

theorem main : H1 → H2 → OMA.R_oeis_a128666_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 56
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a128666_R1_H2_R1_H1_R1_H2_R1
