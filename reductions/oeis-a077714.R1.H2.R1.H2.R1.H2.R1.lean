import OMAReductions.R_oeis_a077714_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1600.
-/

namespace OMA.R_oeis_a077714_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a077714

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1600 → ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a077714_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a077714_R1_H2_R1_H2_R1_H2_R1
