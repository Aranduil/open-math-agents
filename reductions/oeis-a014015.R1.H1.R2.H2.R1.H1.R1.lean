import OMAReductions.R_oeis_a014015_R1_H1_R2_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a014015_R1_H1_R2_H2_R1_H1_R1

open OMA.S_oeis_a014015
open scoped BigOperators
open OMA.S_oeis_a014015 A014015.WeightedTail
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → ∑ i ∈ Finset.range m, (-Real.log (1 / r (20 + i) - (a (20 + i) : ℝ)) / (2 : ℝ) ^ (20 + i + 1)) ≤ (0.00003 : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∑ i ∈ Finset.range m, (-Real.log (1 / r (20 + i) - (a (20 + i) : ℝ)) / (2 : ℝ) ^ (20 + i + 1)) ≤ (0.00003 : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a014015_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a014015_R1_H1_R2_H2_R1_H1_R1
