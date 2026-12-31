import OMAReductions.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1_H2_R1_H1_R1_H1_R1

open NumberField Polynomial OeisA38552
open scoped nonZeroDivisors
open NumberField Module Polynomial
open NumberField Module
open NumberField NumberField.InfinitePlace Ideal Module Real Nat
open OeisA38552 NumberField Polynomial

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 75 → Even n → IsA038552 n k → ∀ m : ℕ, Squarefree m → HasClassNumber m n →
    m % 4 ≠ 3 → 4 * m ≤ k

def H2 : Prop :=
  ∀ n k : ℕ, 75 < n → n ≤ 150 → Even n → IsA038552 n k → ∀ m : ℕ, Squarefree m → HasClassNumber m n →
    m % 4 ≠ 3 → 4 * m ≤ k

theorem main : H1 → H2 → OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 75
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1_H2_R1_H1_R1_H1_R1
