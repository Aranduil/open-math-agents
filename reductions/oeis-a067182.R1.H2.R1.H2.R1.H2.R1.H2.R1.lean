import OMAReductions.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at q = 1200.
-/

namespace OMA.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a067182

def H1 : Prop :=
  ∀ q r : ℕ, 600 < q → q ≤ 1200 → 1 ≤ q → r < 300 → 256 ≤ r + 300 * q → 50 ≤ Nat.fib r % 100 →
    digitSum (Nat.fib (r + 300 * q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤
      r + 300 * q + 92

def H2 : Prop :=
  ∀ q r : ℕ, 1200 < q → 1 ≤ q → r < 300 → 256 ≤ r + 300 * q → 50 ≤ Nat.fib r % 100 →
    digitSum (Nat.fib (r + 300 * q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤
      r + 300 * q + 92

theorem main : H1 → H2 → OMA.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q r hlo
  by_cases h : q ≤ 1200
  · exact h1 q r hlo h
  · exact h2 q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067182_R1_H2_R1_H2_R1_H2_R1_H2_R1
