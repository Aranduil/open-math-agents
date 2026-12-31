import OMAReductions.R_oeis_a007917_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_oeis_a007917_R2_H2_R1_H2_R1_H2_R1

open Finset
open OMA.S_oeis_a007917

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → ¬ ((2 * (n - a n) + 1) ^ 2 ≤ a n) →
    ¬ (∃ q : ℕ, q.Prime ∧ a n < q ^ 2 ∧ q ^ 2 ≤ n) →
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → ¬ ((2 * (n - a n) + 1) ^ 2 ≤ a n) →
    ¬ (∃ q : ℕ, q.Prime ∧ a n < q ^ 2 ∧ q ^ 2 ≤ n) →
    (a n : ℤ) = ⌊Real.log (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))⌋

theorem main : H1 → H2 → OMA.R_oeis_a007917_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007917_R2_H2_R1_H2_R1_H2_R1
