import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 75 → p.Prime → ∃ E : ℕ, ∀ b q e n : ℕ, q ∈ (2 ^ b + 1).primeFactors →
    ¬ q ∣ b → Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    b.factorization p ≤ E

def H2 : Prop :=
  ∀ p : ℕ, 75 < p → p ≤ 150 → p.Prime → ∃ E : ℕ, ∀ b q e n : ℕ, q ∈ (2 ^ b + 1).primeFactors →
    ¬ q ∣ b → Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    b.factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 75
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
