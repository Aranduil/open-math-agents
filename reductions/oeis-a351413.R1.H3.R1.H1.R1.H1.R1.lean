import OMAReductions.R_oeis_a351413_R1_H3_R1_H1_R1

/-!
Bisect H1 at j = 75.
-/

namespace OMA.R_oeis_a351413_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a351413

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 75 → ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

def H2 : Prop :=
  ∀ j : ℕ, 75 < j → j ≤ 150 → ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

theorem main : H1 → H2 → OMA.R_oeis_a351413_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 j hhi
  by_cases h : j ≤ 75
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a351413_R1_H3_R1_H1_R1_H1_R1
