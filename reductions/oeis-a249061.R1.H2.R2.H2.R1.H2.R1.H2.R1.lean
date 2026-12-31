import OMAReductions.R_oeis_a249061_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 2598.
-/

namespace OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 1299 < n → n ≤ 2598 → let r : ℕ := if n%4 = 0 then 2 else if n%4 = 1 then 3 else if n%4 = 2 then 1 else 7
    let s : ℕ := if n%4 = 0 then 5 else if n%4 = 1 then 4 else if n%4 = 2 then 6 else 8
    let W := fun a N : ℕ =>
      ∑ j ∈ range ((2*N)^10),
        ∑ d ∈ (32*j^2 + (8*a+4)*j + (n + a*(a+1)/2)).divisors,
          (((Ico N (2*N)).filter fun t => j < t^10 ∧ t < d).card : ℝ) *
            ((μ d : ℝ) * Real.log d)
    ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
      W r N + W s N ≤ η * ∑ t ∈ Ico N (2*N), (t:ℝ)^10

def H2 : Prop :=
  ∀ n : ℕ, 2598 < n → let r : ℕ := if n%4 = 0 then 2 else if n%4 = 1 then 3 else if n%4 = 2 then 1 else 7
    let s : ℕ := if n%4 = 0 then 5 else if n%4 = 1 then 4 else if n%4 = 2 then 6 else 8
    let W := fun a N : ℕ =>
      ∑ j ∈ range ((2*N)^10),
        ∑ d ∈ (32*j^2 + (8*a+4)*j + (n + a*(a+1)/2)).divisors,
          (((Ico N (2*N)).filter fun t => j < t^10 ∧ t < d).card : ℝ) *
            ((μ d : ℝ) * Real.log d)
    ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
      W r N + W s N ≤ η * ∑ t ∈ Ico N (2*N), (t:ℝ)^10

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2598
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249061_R1_H2_R2_H2_R1_H2_R1_H2_R1
