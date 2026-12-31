import OMAReductions.R_OeisA215926_conjecture_2_R2_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_OeisA215926_conjecture_2_R2_H1_R1_H1_R1_H1_R1_H2_R1

open OeisA215926

def H1 : Prop :=
  ∀ m k : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → 1 ≤ m → nextPrimeTwoPow m < 2 * k → k < 2 ^ m → Odd k →
    ∑ d ∈ k.divisors, d ≠ 2 * k - 1

def H2 : Prop :=
  ∀ m k : ℕ, 300 < m → m ≤ 300 → 1 ≤ m → nextPrimeTwoPow m < 2 * k → k < 2 ^ m → Odd k →
    ∑ d ∈ k.divisors, d ≠ 2 * k - 1

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m k hlo
  by_cases h : m ≤ 300
  · exact h1 m k hlo h
  · exact h2 m k (Nat.lt_of_not_ge h)

end OMA.R_OeisA215926_conjecture_2_R2_H1_R1_H1_R1_H1_R1_H2_R1
