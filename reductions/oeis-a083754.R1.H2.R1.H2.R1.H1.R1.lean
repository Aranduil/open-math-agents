import OMAReductions.R_oeis_a083754_R1_H2_R1_H2_R1

/-!
Bisect H1 band (313, 626] at m = 469.
-/

namespace OMA.R_oeis_a083754_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a083754

def H1 : Prop :=
  ∀ m : ℕ, 313 < m → m ≤ 469 → (m % 10 = 3 ∨ m % 10 = 7) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

def H2 : Prop :=
  ∀ m : ℕ, 469 < m → m ≤ 626 → (m % 10 = 3 ∨ m % 10 = 7) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

theorem main : H1 → H2 → OMA.R_oeis_a083754_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 469
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a083754_R1_H2_R1_H2_R1_H1_R1
