import OMAReductions.R_oeis_a182580_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1248.
-/

namespace OMA.R_oeis_a182580_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Nat

def H1 : Prop :=
  ∀ k : ℕ, 624 < k → k ≤ 1248 → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → c3 ≤ 2 * k - 1 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        fib (4 * k + 3)

def H2 : Prop :=
  ∀ k : ℕ, 1248 < k → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → c3 ≤ 2 * k - 1 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        fib (4 * k + 3)

theorem main : H1 → H2 → OMA.R_oeis_a182580_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1248
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a182580_R2_H2_R1_H2_R1_H2_R1_H2_R1
