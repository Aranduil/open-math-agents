import OMAReductions.R_oeis_a208242_R1_H4_R1_H3_R1_H2_R1

/-!
Bisect H1 band (1, 11] at b = 6.
-/

namespace OMA.R_oeis_a208242_R1_H4_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a208242

def H1 : Prop :=
  ∀ b m y e : ℕ, 1 < b → b ≤ 6 → 4 < m → (2 < b ∨ 13 < m) → Odd m → ¬ 3 ∣ m →
    1 < y → e.Prime → 3 ≤ e → repunit b m ≠ y ^ e

def H2 : Prop :=
  ∀ b m y e : ℕ, 6 < b → b ≤ 11 → 4 < m → (2 < b ∨ 13 < m) → Odd m → ¬ 3 ∣ m →
    1 < y → e.Prime → 3 ≤ e → repunit b m ≠ y ^ e

theorem main : H1 → H2 → OMA.R_oeis_a208242_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 b m y e hlo hhi
  by_cases h : b ≤ 6
  · exact h1 b m y e hlo h
  · exact h2 b m y e (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a208242_R1_H4_R1_H3_R1_H2_R1_H1_R1
