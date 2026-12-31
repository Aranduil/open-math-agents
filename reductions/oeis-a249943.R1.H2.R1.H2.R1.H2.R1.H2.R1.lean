import OMAReductions.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1276.
-/

namespace OMA.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a249943

def H1 : Prop :=
  ∀ m : ℕ, 638 < m → m ≤ 1276 → Odd m → ¬ m.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

def H2 : Prop :=
  ∀ m : ℕ, 1276 < m → Odd m → ¬ m.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

theorem main : H1 → H2 → OMA.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1276
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1_H2_R1
