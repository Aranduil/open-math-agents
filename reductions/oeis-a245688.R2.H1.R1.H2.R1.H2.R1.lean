import OMAReductions.R_oeis_a245688_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a245688_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a245688

def H1 : Prop :=
  ∀ n i j k : ℕ, 600 < n → n ≤ 1200 → 1000 < n → 1 < Nat.fib i → Nat.fib i < Nat.fib j →
    Nat.fib j < Nat.fib k → n ^ 2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k →
    i ≠ 5 → n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

def H2 : Prop :=
  ∀ n i j k : ℕ, 1200 < n → 1000 < n → 1 < Nat.fib i → Nat.fib i < Nat.fib j →
    Nat.fib j < Nat.fib k → n ^ 2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k →
    i ≠ 5 → n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

theorem main : H1 → H2 → OMA.R_oeis_a245688_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n i j k hlo
  by_cases h : n ≤ 1200
  · exact h1 n i j k hlo h
  · exact h2 n i j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a245688_R2_H1_R1_H2_R1_H2_R1
