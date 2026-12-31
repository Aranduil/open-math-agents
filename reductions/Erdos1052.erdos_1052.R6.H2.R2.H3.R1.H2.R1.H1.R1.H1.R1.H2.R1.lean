import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, 150 < B → B ≤ 300 → B ≤ 300 → ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ n.factorization q ≤ D

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 300 → ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ n.factorization q ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 300
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
