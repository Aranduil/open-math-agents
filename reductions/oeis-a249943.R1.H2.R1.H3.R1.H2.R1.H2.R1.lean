import OMAReductions.R_oeis_a249943_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 1276.
-/

namespace OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a249943

def H1 : Prop :=
  ∀ p : ℕ, 638 < p → p ≤ 1276 → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * p ∧ OMA.S_oeis_a249943.y i = p

def H2 : Prop :=
  ∀ p : ℕ, 1276 < p → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * p ∧ OMA.S_oeis_a249943.y i = p

theorem main : H1 → H2 → OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1276
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H2_R1_H2_R1
