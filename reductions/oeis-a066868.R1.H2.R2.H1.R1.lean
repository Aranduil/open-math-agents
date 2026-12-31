import OMAReductions.R_oeis_a066868_R1_H2_R2

/-!
Refine H1 at n = 120.
-/

namespace OMA.R_oeis_a066868_R1_H2_R2_H1_R1

open Finset ArithmeticFunction OMA.S_oeis_a066868
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 120 → ∀ M₀ : ℕ, ∃ M : ℕ, M₀ < M ∧
    let A := (Icc 1 (M^3)).filter fun x => x%3 ≠ 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ x = n + ∑ i ∈ range k, Nat.nth IsSafePrime i
    5 * Chebyshev.psi M < ∑ x ∈ A, vonMangoldt x

def H2 : Prop :=
  ∀ n : ℕ, 120 < n → ∀ M₀ : ℕ, ∃ M : ℕ, M₀ < M ∧
    let A := (Icc 1 (M^3)).filter fun x => x%3 ≠ 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ x = n + ∑ i ∈ range k, Nat.nth IsSafePrime i
    5 * Chebyshev.psi M < ∑ x ∈ A, vonMangoldt x

theorem main : H1 → H2 → OMA.R_oeis_a066868_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 120
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066868_R1_H2_R2_H1_R1
