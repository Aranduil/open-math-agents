import OMAReductions.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1

/-!
Refine H2 at b = 300.
-/

namespace OMA.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b m : ℕ, 150 < b → b ≤ 300 → b ≤ 300 → 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (m-1) j + 1 ≠ j + m

def H2 : Prop :=
  ∀ b m : ℕ, 300 < b → b ≤ 300 → 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (m-1) j + 1 ≠ j + m

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1.H2 := by
  intro h1 h2 b m hlo
  by_cases h : b ≤ 300
  · exact h1 b m hlo h
  · exact h2 b m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1_H2_R1
