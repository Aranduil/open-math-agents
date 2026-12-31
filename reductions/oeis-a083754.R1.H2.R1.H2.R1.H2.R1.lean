import OMAReductions.R_oeis_a083754_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1252.
-/

namespace OMA.R_oeis_a083754_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a083754

def H1 : Prop :=
  ∀ m : ℕ, 626 < m → m ≤ 1252 → (m % 10 = 3 ∨ m % 10 = 7) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

def H2 : Prop :=
  ∀ m : ℕ, 1252 < m → (m % 10 = 3 ∨ m % 10 = 7) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

theorem main : H1 → H2 → OMA.R_oeis_a083754_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1252
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a083754_R1_H2_R1_H2_R1_H2_R1
