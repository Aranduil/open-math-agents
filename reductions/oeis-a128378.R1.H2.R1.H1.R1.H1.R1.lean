import OMAReductions.R_oeis_a128378_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_oeis_a128378_R1_H2_R1_H1_R1_H1_R1

open PowerSeries

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 75 → 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128378.S k n ≠ 0

def H2 : Prop :=
  ∀ k n : ℕ, 75 < k → k ≤ 150 → 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128378.S k n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a128378_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k n hhi
  by_cases h : k ≤ 75
  · exact h1 k n h
  · exact h2 k n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a128378_R1_H2_R1_H1_R1_H1_R1
