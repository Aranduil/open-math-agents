import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at j = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ j : ℕ, 150 < j → j ≤ 300 → j ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S ⊆ n.primeFactors,
      (∀ p ∈ S, ∃ q ∈ n.primeFactors,
        q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        (1 + q).factorization 2 = j ∧
        ∀ r ∈ S, (q ∣ 1 + r ^ n.factorization r ↔ r = p)) → S.card ≤ B

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → j ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S ⊆ n.primeFactors,
      (∀ p ∈ S, ∃ q ∈ n.primeFactors,
        q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        (1 + q).factorization 2 = j ∧
        ∀ r ∈ S, (q ∣ 1 + r ^ n.factorization r ↔ r = p)) → S.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 300
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1
