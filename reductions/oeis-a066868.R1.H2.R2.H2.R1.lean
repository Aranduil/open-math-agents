import OMAReductions.R_oeis_a066868_R1_H2_R2

/-!
Refine H2 at n = 120.
-/

namespace OMA.R_oeis_a066868_R1_H2_R2_H2_R1

open Finset ArithmeticFunction OMA.S_oeis_a066868
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 120 → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ < M →
    let A := (Icc 1 (M^3)).filter fun x => x%3 ≠ 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ x = n + ∑ i ∈ range k, Nat.nth IsSafePrime i
    (∑ x ∈ A, if x%3 = 2 then -vonMangoldt x else vonMangoldt x) ≤ Chebyshev.psi M

/- A composite prime power in the class 2 mod 3 has exponent 4j+3 or 4j+5.
In each family charge its log p to the power p^(j+1) up to M. -/

def H2 : Prop :=
  ∀ n : ℕ, 120 < n → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ < M →
    let A := (Icc 1 (M^3)).filter fun x => x%3 ≠ 0 ∧
      ∃ k : ℕ, 1 ≤ k ∧ x = n + ∑ i ∈ range k, Nat.nth IsSafePrime i
    (∑ x ∈ A, if x%3 = 2 then -vonMangoldt x else vonMangoldt x) ≤ Chebyshev.psi M

/- A composite prime power in the class 2 mod 3 has exponent 4j+3 or 4j+5.
In each family charge its log p to the power p^(j+1) up to M. -/

theorem main : H1 → H2 → OMA.R_oeis_a066868_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 120
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066868_R1_H2_R2_H2_R1
