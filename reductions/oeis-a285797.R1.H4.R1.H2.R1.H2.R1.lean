import OMAReductions.R_oeis_a285797_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 2400.
-/

namespace OMA.R_oeis_a285797_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a285797

def H1 : Prop :=
  ∀ n : ℕ, 1200 < n → n ≤ 2400 → 4 ∣ n →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧
      ((Odd u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = u + v) ∨
       (Even u.primeFactors.card ∧ Even v.primeFactors.card ∧ n = 2 * (u + v)))

def H2 : Prop :=
  ∀ n : ℕ, 2400 < n → 4 ∣ n →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧
      ((Odd u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = u + v) ∨
       (Even u.primeFactors.card ∧ Even v.primeFactors.card ∧ n = 2 * (u + v)))

theorem main : H1 → H2 → OMA.R_oeis_a285797_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2400
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a285797_R1_H4_R1_H2_R1_H2_R1
