import OMAReductions.R_oeis_a233918_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1232.
-/

namespace OMA.R_oeis_a233918_R1_H4_R1_H2_R1_H2_R1

open ArithmeticFunction
open OMA.S_oeis_a233918

def H1 : Prop :=
  ∀ n : ℕ, 616 < n → n ≤ 1232 → ∃ k, 0 < k ∧ k < n ∧ Even (sigma 1 k + Nat.totient (n - k)) ∧
            ((sigma 1 k + Nat.totient (n - k)) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1232 < n → ∃ k, 0 < k ∧ k < n ∧ Even (sigma 1 k + Nat.totient (n - k)) ∧
            ((sigma 1 k + Nat.totient (n - k)) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233918_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1232
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a233918_R1_H4_R1_H2_R1_H2_R1
