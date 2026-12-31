import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at B = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 75 → ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ n.factorization q ≤ D

def H2 : Prop :=
  ∀ B : ℕ, 75 < B → B ≤ 150 → ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ 1 + 3 ^ n.factorization 3 ∧ n.factorization q ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 B hhi
  by_cases h : B ≤ 75
  · exact h1 B h
  · exact h2 B (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
