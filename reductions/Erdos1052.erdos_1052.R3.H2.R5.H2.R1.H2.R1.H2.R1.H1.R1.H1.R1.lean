import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 75 → p.Prime → 5 ≤ p →
    ∃ A₂ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
      p ∈ n.primeFactors → 2 ≤ n.factorization p → Even (n.factorization p) →
      (1 + p ^ n.factorization p).factorization 2 = 1 →
      13 ≤ (1 + p ^ n.factorization p) / 2 →
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 →
      (1 + p ^ n.factorization p) / 2 ∣ n →
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2) →
      padicValNat 2 n ≤ A₂

def H2 : Prop :=
  ∀ p : ℕ, 75 < p → p ≤ 150 → p.Prime → 5 ≤ p →
    ∃ A₂ : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
      p ∈ n.primeFactors → 2 ≤ n.factorization p → Even (n.factorization p) →
      (1 + p ^ n.factorization p).factorization 2 = 1 →
      13 ≤ (1 + p ^ n.factorization p) / 2 →
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 →
      (1 + p ^ n.factorization p) / 2 ∣ n →
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2) →
      padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 75
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
