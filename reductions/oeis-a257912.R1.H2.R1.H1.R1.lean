import OMAReductions.R_oeis_a257912_R1_H2_R1

/-!
Bisect H1 at a1 = 150.
-/

namespace OMA.R_oeis_a257912_R1_H2_R1_H1_R1

open OMA.S_oeis_a257912

def H1 : Prop :=
  ∀ a1 : ℕ, a1 ≤ 150 → ∀ (d1 : ℤ), 0 ≤ d1 → ∀ h : ℤ, h < 0 → ∃ n, 1 ≤ n ∧ dSeq a1 d1 n = h

/-! 1. Specification -/

def H2 : Prop :=
  ∀ a1 : ℕ, 150 < a1 → a1 ≤ 300 → ∀ (d1 : ℤ), 0 ≤ d1 → ∀ h : ℤ, h < 0 → ∃ n, 1 ≤ n ∧ dSeq a1 d1 n = h

/-! 1. Specification -/

theorem main : H1 → H2 → OMA.R_oeis_a257912_R1_H2_R1.H1 := by
  intro h1 h2 a1 hhi
  by_cases h : a1 ≤ 150
  · exact h1 a1 h
  · exact h2 a1 (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a257912_R1_H2_R1_H1_R1
