import OMAReductions.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at u = 1200.
-/

namespace OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Nat (fib)

def H1 : Prop :=
  ∀ u v a p : ℕ, 600 < u → u ≤ 1200 → 0 < v → v ≤ u → Even v → (5 ∣ u ∨ 5 ∣ v) →
    ((5 ∣ u ∧ 5 ∣ v) ∨ 25 ∣ u ∨ 25 ∣ v) → p.Prime → 5 ≤ p → ¬ IsSquare a →
    5 * fib u * fib v ≠ a ^ p

def H2 : Prop :=
  ∀ u v a p : ℕ, 1200 < u → 0 < v → v ≤ u → Even v → (5 ∣ u ∨ 5 ∣ v) →
    ((5 ∣ u ∧ 5 ∣ v) ∨ 25 ∣ u ∨ 25 ∣ v) → p.Prime → 5 ≤ p → ¬ IsSquare a →
    5 * fib u * fib v ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u v a p hlo
  by_cases h : u ≤ 1200
  · exact h1 u v a p hlo h
  · exact h2 u v a p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a113191_R1_H2_R1_H2_R1_H2_R1_H2_R1
