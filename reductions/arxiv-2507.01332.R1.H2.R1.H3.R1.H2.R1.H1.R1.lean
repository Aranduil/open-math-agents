import OMAReductions.R_arxiv_2507_01332_R1_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2507_01332_R1_H2_R1_H3_R1_H2_R1_H1_R1

open Finset IncidenceAlgebra Polynomial
open OMA.S_arxiv_2507_01332 OMA.R_arxiv_2507_01332_R1 OMA.R_arxiv_2507_01332_R1_H2_R1
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 8 ≤ rankNat M →
    ∀ i j : ℕ, i < j → 4 ≤ j → 2 * j ≤ rankNat M →
      (inverseZ Q M).coeff i ≠ 0 → (inverseZ Q M).coeff j ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 8 ≤ rankNat M →
    ∀ i j : ℕ, i < j → 4 ≤ j → 2 * j ≤ rankNat M →
      (inverseZ Q M).coeff i ≠ 0 → (inverseZ Q M).coeff j ≠ 0

theorem main : H1 → H2 → OMA.R_arxiv_2507_01332_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2507_01332_R1_H2_R1_H3_R1_H2_R1_H1_R1
