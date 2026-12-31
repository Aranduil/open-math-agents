import OMAReductions.R_oeis_a249943_R1_H2_R1_H3_R1

/-!
Bisect H1 band (19, 319] at p = 169.
-/

namespace OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H1_R1

open OMA.S_oeis_a249943

def H1 : Prop :=
  ∀ p : ℕ, 19 < p → p ≤ 169 → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * p ∧ OMA.S_oeis_a249943.y i = p

def H2 : Prop :=
  ∀ p : ℕ, 169 < p → p ≤ 319 → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * p ∧ OMA.S_oeis_a249943.y i = p

theorem main : H1 → H2 → OMA.R_oeis_a249943_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 169
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a249943_R1_H2_R1_H3_R1_H1_R1
