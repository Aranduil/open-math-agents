import OMAReductions.R_oeis_a249061_R1_H2_R2_H1_R1_H2_R1

/-!
Bisect H1 band (1299, 2598] at n = 1948.
-/

namespace OMA.R_oeis_a249061_R1_H2_R2_H1_R1_H2_R1_H1_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 1299 < n → n ≤ 1948 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
        (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d

def H2 : Prop :=
  ∀ n : ℕ, 1948 < n → n ≤ 2598 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
        (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1948
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a249061_R1_H2_R2_H1_R1_H2_R1_H1_R1
