import OMAReductions.R_oeis_a233547_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1220.
-/

namespace OMA.R_oeis_a233547_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction
open OMA.S_oeis_a233547

def H1 : Prop :=
  ∀ n : ℕ, 610 < n → n ≤ 1220 → n ≠ 35 → ∃ k, 0 < k ∧ k < n ∧
            (Nat.totient k * Nat.totient (n - k) - 1).Prime ∧
            (2 * (Nat.totient k * Nat.totient (n - k) - 1) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1220 < n → n ≠ 35 → ∃ k, 0 < k ∧ k < n ∧
            (Nat.totient k * Nat.totient (n - k) - 1).Prime ∧
            (2 * (Nat.totient k * Nat.totient (n - k) - 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233547_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1220
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a233547_R1_H3_R1_H2_R1_H2_R1
