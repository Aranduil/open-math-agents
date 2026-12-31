import OMAReductions.R_oeis_a007053_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a007053_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n y : ℕ, 300 < n → n ≤ 450 → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

def H2 : Prop :=
  ∀ n y : ℕ, 450 < n → n ≤ 600 → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a007053_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n y hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n y hlo h
  · exact h2 n y (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a007053_R1_H1_R1_H2_R1_H1_R1
