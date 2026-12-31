import OMAReductions.R_oeis_a007497_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 band (55, 205] at n = 130.
-/

namespace OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a007497

def H1 : Prop :=
  ∀ n : ℕ, 55 < n → n ≤ 130 → 2 ∣ a n →
    ∏ p ∈ (a n).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

def H2 : Prop :=
  ∀ n : ℕ, 130 < n → n ≤ 205 → 2 ∣ a n →
    ∏ p ∈ (a n).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 130
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H1_R1_H1_R1
