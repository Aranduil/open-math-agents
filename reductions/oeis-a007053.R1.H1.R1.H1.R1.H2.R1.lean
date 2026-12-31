import OMAReductions.R_oeis_a007053_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a007053_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n y : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

def H2 : Prop :=
  ∀ n y : ℕ, 300 < n → n ≤ 300 → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a007053_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n y hlo
  by_cases h : n ≤ 300
  · exact h1 n y hlo h
  · exact h2 n y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007053_R1_H1_R1_H1_R1_H2_R1
