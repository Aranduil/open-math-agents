import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at q = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 75 → ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    q.Prime → q ≠ 2 → q ∣ n → 2 ≤ n.factorization q →
    ∃ t u : ℕ, t ≤ T ∧ ¬ q ∣ u ∧ n.factorization q = q ^ t * u

def H2 : Prop :=
  ∀ q : ℕ, 75 < q → q ≤ 150 → ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    q.Prime → q ≠ 2 → q ∣ n → 2 ≤ n.factorization q →
    ∃ t u : ℕ, t ≤ T ∧ ¬ q ∣ u ∧ n.factorization q = q ^ t * u

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 75
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
