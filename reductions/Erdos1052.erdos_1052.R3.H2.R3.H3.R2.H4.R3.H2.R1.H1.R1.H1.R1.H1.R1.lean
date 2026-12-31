import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at K = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 75 → ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    ∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ≤ B

def H2 : Prop :=
  ∀ K : ℕ, 75 < K → K ≤ 150 → ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    ∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 K hhi
  by_cases h : K ≤ 75
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1_H1_R1_H1_R1_H1_R1
