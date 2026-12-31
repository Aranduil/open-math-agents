import OMAReductions.R_oeis_a007053_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a007053_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n y q : ℕ, n ≤ 75 → 3 < n → 1 < y → q.Prime → q ≠ 2 → Nat.primeCounting (2 ^ n) ≠ y ^ q

def H2 : Prop :=
  ∀ n y q : ℕ, 75 < n → n ≤ 150 → 3 < n → 1 < y → q.Prime → q ≠ 2 → Nat.primeCounting (2 ^ n) ≠ y ^ q

theorem main : H1 → H2 → OMA.R_oeis_a007053_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n y q hhi
  by_cases h : n ≤ 75
  · exact h1 n y q h
  · exact h2 n y q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a007053_R1_H2_R1_H1_R1_H1_R1
