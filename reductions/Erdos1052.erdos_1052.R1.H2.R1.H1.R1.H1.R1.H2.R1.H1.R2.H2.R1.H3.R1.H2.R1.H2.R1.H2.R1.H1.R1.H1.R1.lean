import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    (Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
      (q+1)/2^((q+1).factorization 2) ∈ Q ∧ ((q+1)/2^((q+1).factorization 2)) % 3=1).card ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    (Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
      (q+1)/2^((q+1).factorization 2) ∈ Q ∧ ((q+1)/2^((q+1).factorization 2)) % 3=1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
