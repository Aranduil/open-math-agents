import OMAReductions.R_arxiv_2501_07319_R1_H2_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2501_07319_R1_H2_R2_H1_R1_H1_R1

open OMA.S_arxiv_2501_07319 MvPolynomial Finset
open scoped Classical Pointwise

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    (∀ d : Exponent n, (∀ j, d j ≤ k) → ¬ HasKoszulHomology ((edgeIdeal K G)^k) d i) →
    ∀ d : Exponent n, (∀ j, d j ≤ k+1) → ¬ HasKoszulHomology ((edgeIdeal K G)^(k+1)) d i

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (K : Type) [Field K] (G : SimpleGraph (Fin n)) (i k : ℕ),
    G ≠ ⊥ → 1 ≤ i → i ≤ k →
    (∀ d : Exponent n, (∀ j, d j ≤ k) → ¬ HasKoszulHomology ((edgeIdeal K G)^k) d i) →
    ∀ d : Exponent n, (∀ j, d j ≤ k+1) → ¬ HasKoszulHomology ((edgeIdeal K G)^(k+1)) d i

theorem main : H1 → H2 → OMA.R_arxiv_2501_07319_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2501_07319_R1_H2_R2_H1_R1_H1_R1
