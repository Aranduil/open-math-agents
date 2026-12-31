import OMAReductions.R_oeis_a351413_R1_H3_R1_H1_R1

/-!
Refine H2 at j = 300.
-/

namespace OMA.R_oeis_a351413_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a351413

def H1 : Prop :=
  ∀ j : ℕ, 150 < j → j ≤ 300 → j ≤ 300 → ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → j ≤ 300 → ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

theorem main : H1 → H2 → OMA.R_oeis_a351413_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 300
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351413_R1_H3_R1_H1_R1_H2_R1
