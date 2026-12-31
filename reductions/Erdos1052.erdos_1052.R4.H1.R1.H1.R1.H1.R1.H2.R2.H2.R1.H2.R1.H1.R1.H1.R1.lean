import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 75 → ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    q ∈ n.primeFactors →
    (∃ p ∈ n.primeFactors, 9 ∣ 1 + p ∧ Odd (n.factorization p) ∧
      p ∣ 1 + q ^ n.factorization q) → n.factorization q ≤ E

def H2 : Prop :=
  ∀ q : ℕ, 75 < q → q ≤ 150 → ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    q ∈ n.primeFactors →
    (∃ p ∈ n.primeFactors, 9 ∣ 1 + p ∧ Odd (n.factorization p) ∧
      p ∣ 1 + q ^ n.factorization q) → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 75
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
