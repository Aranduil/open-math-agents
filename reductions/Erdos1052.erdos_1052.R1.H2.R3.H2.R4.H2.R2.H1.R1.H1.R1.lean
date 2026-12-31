import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H1_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r ∈ n.primeFactors, ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    (n.primeFactors.filter fun p => p ≠ 2 ∧
      ∃ q ∈ n.primeFactors, p ^ 2 ∣ 1 + q ^ n.factorization q).card ≤ B

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r ∈ n.primeFactors, ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    (n.primeFactors.filter fun p => p ≠ 2 ∧
      ∃ q ∈ n.primeFactors, p ^ 2 ∣ 1 + q ^ n.factorization q).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H1_R1.H1 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H1_R1_H1_R1
