import OMAReductions.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → Odd n → ¬ Squarefree n → ¬ Squarefree (n+12) →
    ¬ IsPrimePow n → ¬ IsPrimePow (n+12) →
    (n.primeFactors.card = 2 ∨ (n+12).primeFactors.card = 2) →
    (4 ≤ n.primeFactorsList.length ∨ 4 ≤ (n+12).primeFactorsList.length) →
    Even (sigma 1 n) →
    (n+12).totient = n.totient+12 → sigma 1 (n+12) = sigma 1 n+12 → False

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → Odd n → ¬ Squarefree n → ¬ Squarefree (n+12) →
    ¬ IsPrimePow n → ¬ IsPrimePow (n+12) →
    (n.primeFactors.card = 2 ∨ (n+12).primeFactors.card = 2) →
    (4 ≤ n.primeFactorsList.length ∨ 4 ≤ (n+12).primeFactorsList.length) →
    Even (sigma 1 n) →
    (n+12).totient = n.totient+12 → sigma 1 (n+12) = sigma 1 n+12 → False

theorem main : H1 → H2 → OMA.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1_H2_R1
