import OMAReductions.R_oeis_a249061_R1_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 2298.
-/

namespace OMA.R_oeis_a249061_R1_H2_R2_H1_R1_H1_R1_H2_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 1149 < n → n ≤ 2298 → n ≤ 1299 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
        (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d

def H2 : Prop :=
  ∀ n : ℕ, 2298 < n → n ≤ 1299 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
        (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2298
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249061_R1_H2_R2_H1_R1_H1_R1_H2_R1
