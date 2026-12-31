import OMAReductions.R_oeis_a224487_R1_H2_R1_H1_R1

/-!
Bisect H1 band (6, 156] at n = 81.
-/

namespace OMA.R_oeis_a224487_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a224487

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 81 → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

def H2 : Prop :=
  ∀ n : ℕ, 81 < n → n ≤ 156 → ∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime

theorem main : H1 → H2 → OMA.R_oeis_a224487_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 81
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a224487_R1_H2_R1_H1_R1_H1_R1
