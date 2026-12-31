import OMAReductions.R_oeis_a131394_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a131394_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a131394
open scoped Classical
open Finset

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ∃ n : ℕ, a n + k < a (n+1) ∧
    ∀ i ≤ n, a i ≤ a n ∨ a n + k < a i

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ∃ n : ℕ, a n + k < a (n+1) ∧
    ∀ i ≤ n, a i ≤ a n ∨ a n + k < a i

theorem main : H1 → H2 → OMA.R_oeis_a131394_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a131394_R2_H1_R1_H2_R1_H2_R1
