import OMAReductions.R_oeis_a007053_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a007053_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n y : ℕ, n ≤ 75 → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

def H2 : Prop :=
  ∀ n y : ℕ, 75 < n → n ≤ 150 → 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a007053_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n y hhi
  by_cases h : n ≤ 75
  · exact h1 n y h
  · exact h2 n y (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a007053_R1_H1_R1_H1_R1_H1_R1
