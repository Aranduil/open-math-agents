import OMAReductions.R_oeis_a007497_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1420.
-/

namespace OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a007497

def H1 : Prop :=
  ∀ n : ℕ, 710 < n → n ≤ 1420 → 2 ∣ a n →
    ∏ p ∈ (a n).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

def H2 : Prop :=
  ∀ n : ℕ, 1420 < n → 2 ∣ a n →
    ∏ p ∈ (a n).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1420
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007497_R1_H2_R1_H1_R1_H2_R1_H2_R1
