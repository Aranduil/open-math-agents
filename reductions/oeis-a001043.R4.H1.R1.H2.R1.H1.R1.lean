import OMAReductions.R_oeis_a001043_R4_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_oeis_a001043_R4_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → Even m → ∀ q : ℚ, 0 < q → q ≤ 1 → HasPrimeBlockExpansion m q

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → Even m → ∀ q : ℚ, 0 < q → q ≤ 1 → HasPrimeBlockExpansion m q

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a001043_R4_H1_R1_H2_R1_H1_R1
