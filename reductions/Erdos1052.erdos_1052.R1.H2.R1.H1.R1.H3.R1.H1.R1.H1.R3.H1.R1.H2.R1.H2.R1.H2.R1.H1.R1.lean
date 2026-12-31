import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at q = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset Polynomial
open Classical

def H1 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 450 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors,
      ∃ d ∈ (n.factorization r).divisors, 4 ≤ d ∧ (q < r ∨ q < d) ∧
        n.factorization r % (2*d) = d ∧ 2*d ∣ p-1 ∧
          p^2 ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval (r : ℤ)).natAbs)).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, 450 < q → q ≤ 600 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors,
      ∃ d ∈ (n.factorization r).divisors, 4 ≤ d ∧ (q < r ∨ q < d) ∧
        n.factorization r % (2*d) = d ∧ 2*d ∣ p-1 ∧
          p^2 ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval (r : ℤ)).natAbs)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q hlo hhi
  by_cases h : q ≤ 450
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
