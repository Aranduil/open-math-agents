import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at u = 1200.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ u : ℕ, 600 < u → u ≤ 1200 → Odd u → 1 < u →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ u.primeFactorsList.length →
    3 ≤ (u + 6).primeFactorsList.length →
    (4 ≤ u.primeFactorsList.length ∨ 4 ≤ (u + 6).primeFactorsList.length) →
    (¬ Squarefree u ∨ ¬ Squarefree (u + 6)) →
    1 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    1 ≤ ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card →
    ((u.primeFactors.filter fun p => Odd (u.factorization p)).card ≤ 2 ∨
      ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card ≤ 2) →
    (u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2) →
    False

def H2 : Prop :=
  ∀ u : ℕ, 1200 < u → Odd u → 1 < u →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    3 ≤ u.primeFactorsList.length →
    3 ≤ (u + 6).primeFactorsList.length →
    (4 ≤ u.primeFactorsList.length ∨ 4 ≤ (u + 6).primeFactorsList.length) →
    (¬ Squarefree u ∨ ¬ Squarefree (u + 6)) →
    1 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    1 ≤ ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card →
    ((u.primeFactors.filter fun p => Odd (u.factorization p)).card ≤ 2 ∨
      ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card ≤ 2) →
    (u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2) →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u hlo
  by_cases h : u ≤ 1200
  · exact h1 u hlo h
  · exact h2 u (Nat.lt_of_not_ge h)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1_H2_R1
