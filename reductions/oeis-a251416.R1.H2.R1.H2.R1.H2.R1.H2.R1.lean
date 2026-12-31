import OMAReductions.R_oeis_a251416_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a251416_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a251416
open Finset

def H1 : Prop :=
  ∀ p k : ℕ, 600 < p → p ≤ 1200 → p.Prime → 199 < p → p ∣ yellowstone (k+4) →
    (∀ i < k+3, ¬ p ∣ yellowstone (i+1)) →
    ∀ r : ℕ, r.Prime → r^2 < p → p ≤ r^3 →
      ∃ i j : ℕ, i ≠ j ∧
        (i ≤ k+1 ∧ r ∣ yellowstone (i+2) ∧ p ≤ yellowstone (i+4)) ∧
        (j ≤ k+1 ∧ r ∣ yellowstone (j+2) ∧ p ≤ yellowstone (j+4)) ∧
        (yellowstone (i+3)).gcd (yellowstone (j+3)) ≤ r

def H2 : Prop :=
  ∀ p k : ℕ, 1200 < p → p.Prime → 199 < p → p ∣ yellowstone (k+4) →
    (∀ i < k+3, ¬ p ∣ yellowstone (i+1)) →
    ∀ r : ℕ, r.Prime → r^2 < p → p ≤ r^3 →
      ∃ i j : ℕ, i ≠ j ∧
        (i ≤ k+1 ∧ r ∣ yellowstone (i+2) ∧ p ≤ yellowstone (i+4)) ∧
        (j ≤ k+1 ∧ r ∣ yellowstone (j+2) ∧ p ≤ yellowstone (j+4)) ∧
        (yellowstone (i+3)).gcd (yellowstone (j+3)) ≤ r

theorem main : H1 → H2 → OMA.R_oeis_a251416_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p k hlo
  by_cases h : p ≤ 1200
  · exact h1 p k hlo h
  · exact h2 p k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a251416_R1_H2_R1_H2_R1_H2_R1_H2_R1
