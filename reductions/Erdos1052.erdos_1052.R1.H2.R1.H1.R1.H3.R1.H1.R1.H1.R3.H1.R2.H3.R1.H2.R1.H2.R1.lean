import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R2_H3_R1_H2_R1

/-!
Refine H2 at q = 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R2_H3_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ q : ℕ, 600 < q → q ≤ 1200 → ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => ∃ p ∈ n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p),
      ¬r ∣ n.factorization p ∧ r^2 ∣ p^(r-1)-1)).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, 1200 < q → ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => ∃ p ∈ n.primeFactors.filter (fun p => r ∣ 1+p^n.factorization p),
      ¬r ∣ n.factorization p ∧ r^2 ∣ p^(r-1)-1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 1200
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R2_H3_R1_H2_R1_H2_R1
