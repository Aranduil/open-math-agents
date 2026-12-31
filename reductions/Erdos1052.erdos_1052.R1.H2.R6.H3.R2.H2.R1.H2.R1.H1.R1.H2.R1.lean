import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at b = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ b q : ℕ, 150 < b → b ≤ 300 → b ≤ 300 → q.Prime → q ≠ 2 → q ∣ 2 ^ b + 1 → ¬ q ∣ b →
    ∃ M : ℕ, ∀ n k : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < k →
      padicValNat 2 n = q ^ k * b →
      ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat q (1 + p ^ n.factorization p) ≤ M

def H2 : Prop :=
  ∀ b q : ℕ, 300 < b → b ≤ 300 → q.Prime → q ≠ 2 → q ∣ 2 ^ b + 1 → ¬ q ∣ b →
    ∃ M : ℕ, ∀ n k : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < k →
      padicValNat 2 n = q ^ k * b →
      ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat q (1 + p ^ n.factorization p) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 b q hlo
  by_cases h : b ≤ 300
  · exact h1 b q hlo h
  · exact h2 b q (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1
