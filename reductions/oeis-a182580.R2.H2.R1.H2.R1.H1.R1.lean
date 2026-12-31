import OMAReductions.R_oeis_a182580_R2_H2_R1_H2_R1

/-!
Bisect H1 band (12, 312] at k = 162.
-/

namespace OMA.R_oeis_a182580_R2_H2_R1_H2_R1_H1_R1

open Nat

def H1 : Prop :=
  ∀ k : ℕ, 12 < k → k ≤ 162 → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → c3 ≤ 2 * k - 1 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        fib (4 * k + 3)

def H2 : Prop :=
  ∀ k : ℕ, 162 < k → k ≤ 312 → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → c3 ≤ 2 * k - 1 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        fib (4 * k + 3)

theorem main : H1 → H2 → OMA.R_oeis_a182580_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 162
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a182580_R2_H2_R1_H2_R1_H1_R1
