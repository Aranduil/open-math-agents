import OMAReductions.R_oeis_a103667_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a103667_R1_H1_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ N0 : ℕ, ∀ M N : ℕ, N0 ≤ M → N0 ≤ N →
    |(OMA.S_oeis_a103667.countGood M : ℝ) / (OMA.S_oeis_a103667.primePi M : ℝ) -
      (OMA.S_oeis_a103667.countGood N : ℝ) / (OMA.S_oeis_a103667.primePi N : ℝ)| ≤
      1 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ N0 : ℕ, ∀ M N : ℕ, N0 ≤ M → N0 ≤ N →
    |(OMA.S_oeis_a103667.countGood M : ℝ) / (OMA.S_oeis_a103667.primePi M : ℝ) -
      (OMA.S_oeis_a103667.countGood N : ℝ) / (OMA.S_oeis_a103667.primePi N : ℝ)| ≤
      1 / ((k + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a103667_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a103667_R1_H1_R1_H1_R1
