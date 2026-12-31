import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1

/-!
Bisect H1 at E = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ E : ℕ, E ≤ 75 → ∃ X K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ (D : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f D → Disjoint D (D.image f) →
    (∀ p ∈ D, p ∈ n.primeFactors ∧ X<p ∧ p%3=1 ∧ ∃ j : ℕ, p+1=2^j) →
    (∀ p ∈ D, f p ∈ n.primeFactors ∧ f p%3=1 ∧ p∣f p+1 ∧
      (∀ q : ℕ, q.Prime → q≠2 → q∣f p+1 → X<q ∧ ((∃ j : ℕ, q+1=2^j) → q=p)) ∧
      (f p=2*p-1 ∨ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣f p+1)) → D.card ≤ K

def H2 : Prop :=
  ∀ E : ℕ, 75 < E → E ≤ 150 → ∃ X K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ (D : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f D → Disjoint D (D.image f) →
    (∀ p ∈ D, p ∈ n.primeFactors ∧ X<p ∧ p%3=1 ∧ ∃ j : ℕ, p+1=2^j) →
    (∀ p ∈ D, f p ∈ n.primeFactors ∧ f p%3=1 ∧ p∣f p+1 ∧
      (∀ q : ℕ, q.Prime → q≠2 → q∣f p+1 → X<q ∧ ((∃ j : ℕ, q+1=2^j) → q=p)) ∧
      (f p=2*p-1 ∨ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣f p+1)) → D.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 E hhi
  by_cases h : E ≤ 75
  · exact h1 E h
  · exact h2 E (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
