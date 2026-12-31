import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2_H1_R1

/-!
Bisect H1 band [3, 303] at k = 153.
-/

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 153 → Odd k → ∃ A : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n →
    3 * (n.primeFactors.card - 7) < 20 * (n.factorization 3 - 2) →
    n.factorization 3 ≤ A

def H2 : Prop :=
  ∀ k : ℕ, 153 < k → k ≤ 303 → Odd k → ∃ A : ℕ, ∀ n : ℕ,
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n →
    3 * (n.primeFactors.card - 7) < 20 * (n.factorization 3 - 2) →
    n.factorization 3 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 153
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R2_H1_R1_H1_R1
