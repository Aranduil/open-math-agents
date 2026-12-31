import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H3_R1_H1_R1

/-!
Bisect H1 at B = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ B D : ℕ, B ≤ 75 → ∃ L : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    q.Prime → 2 < q → q ∣ 1 + 3 ^ n.factorization 3 → n.factorization q ≤ D →
    (n.primeFactors.filter (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)) ∧
      ¬ q ∣ 1 + p ^ n.factorization p)).card ≤ L

def H2 : Prop :=
  ∀ B D : ℕ, 75 < B → B ≤ 150 → ∃ L : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    q.Prime → 2 < q → q ∣ 1 + 3 ^ n.factorization 3 → n.factorization q ≤ D →
    (n.primeFactors.filter (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)) ∧
      ¬ q ∣ 1 + p ^ n.factorization p)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 B D hhi
  by_cases h : B ≤ 75
  · exact h1 B D h
  · exact h2 B D (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
