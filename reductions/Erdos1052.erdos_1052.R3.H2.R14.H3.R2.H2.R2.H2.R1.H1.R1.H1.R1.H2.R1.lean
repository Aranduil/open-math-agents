import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at r = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → r ≤ 300 → ∃ K : ℕ, ∀ n P s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < m → Odd m →
    n.factorization r = 2 ^ s * m → ¬ P ∣ r ^ (2 ^ s) + 1 →
    P ∣ ((r ^ (2 ^ s)) ^ m + 1) / (r ^ (2 ^ s) + 1) →
    ∃ k ≤ K, P ∣ r ^ k + 1

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 300 → ∃ K : ℕ, ∀ n P s m : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 1 < m → Odd m →
    n.factorization r = 2 ^ s * m → ¬ P ∣ r ^ (2 ^ s) + 1 →
    P ∣ ((r ^ (2 ^ s)) ^ m + 1) / (r ^ (2 ^ s) + 1) →
    ∃ k ≤ K, P ∣ r ^ k + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 300
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1
