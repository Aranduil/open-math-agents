import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at K = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 75 → ∃ B : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < n.factorization r →
    Odd (n.factorization r) → ¬ P ∣ r + 1 → P ∣ r ^ n.factorization r + 1 →
    (∀ q ∈ (r + 1).primeFactors, q ≤ K) → r ≤ B

def H2 : Prop :=
  ∀ K : ℕ, 75 < K → K ≤ 150 → ∃ B : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < n.factorization r →
    Odd (n.factorization r) → ¬ P ∣ r + 1 → P ∣ r ^ n.factorization r + 1 →
    (∀ q ∈ (r + 1).primeFactors, q ≤ K) → r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 K hhi
  by_cases h : K ≤ 75
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
