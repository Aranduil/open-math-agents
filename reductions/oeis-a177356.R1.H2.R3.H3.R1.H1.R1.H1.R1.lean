import OMAReductions.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1

/-!
Bisect H1 at b = 75.
-/

namespace OMA.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b m : ℕ, b ≤ 75 → 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (m-1) j + 1 ≠ j + m

def H2 : Prop :=
  ∀ b m : ℕ, 75 < b → b ≤ 150 → 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (m-1) j + 1 ≠ j + m

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1.H1 := by
  intro h1 h2 b m hhi
  by_cases h : b ≤ 75
  · exact h1 b m h
  · exact h2 b m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a177356_R1_H2_R3_H3_R1_H1_R1_H1_R1
