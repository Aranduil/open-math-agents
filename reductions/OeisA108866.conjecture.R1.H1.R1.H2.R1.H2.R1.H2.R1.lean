import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OeisA108866
open Finset

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 17 < p →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    ¬ (ratExpression (p^3)).num ≡ 0 [ZMOD (((p^3 : ℕ) : ℤ)^2)]

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 17 < p →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    ¬ (ratExpression (p^3)).num ≡ 0 [ZMOD (((p^3 : ℕ) : ℤ)^2)]

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
