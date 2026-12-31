import OMAReductions.R_oeis_a242425_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 9492.
-/

namespace OMA.R_oeis_a242425_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction Chebyshev
open scoped Classical

def H1 : Prop :=
  ∀ p : ℕ, 4746 < p → p ≤ 9492 → p.Prime →
    ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) + ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) <
      ∑ n ∈ Ioo 1 (p - 1) with (∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p]), Λ n

def H2 : Prop :=
  ∀ p : ℕ, 9492 < p → p.Prime →
    ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) + ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) <
      ∑ n ∈ Ioo 1 (p - 1) with (∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p]), Λ n

theorem main : H1 → H2 → OMA.R_oeis_a242425_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 9492
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a242425_R1_H2_R1_H2_R1_H2_R1_H2_R1
