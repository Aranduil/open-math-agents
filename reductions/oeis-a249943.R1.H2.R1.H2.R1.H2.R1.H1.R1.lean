import OMAReductions.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (319, 638] at m = 478.
-/

namespace OMA.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a249943

def H1 : Prop :=
  ∀ m : ℕ, 319 < m → m ≤ 478 → Odd m → ¬ m.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

def H2 : Prop :=
  ∀ m : ℕ, 478 < m → m ≤ 638 → Odd m → ¬ m.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

theorem main : H1 → H2 → OMA.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 478
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a249943_R1_H2_R1_H2_R1_H2_R1_H1_R1
