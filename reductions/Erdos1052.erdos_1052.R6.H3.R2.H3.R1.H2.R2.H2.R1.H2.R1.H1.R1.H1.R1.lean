import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at j = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 75 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q : ℕ, Nat.Prime q → q ≠ 2 → ∃ r : ℕ,
      n.factorization q ≤ B +
        ∑ p ∈ n.primeFactors.filter (fun p =>
          padicValNat 2 (1 + p ^ n.factorization p) ≠ j ∨ p = r),
          (1 + p ^ n.factorization p).factorization q

def H2 : Prop :=
  ∀ j : ℕ, 75 < j → j ≤ 150 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q : ℕ, Nat.Prime q → q ≠ 2 → ∃ r : ℕ,
      n.factorization q ≤ B +
        ∑ p ∈ n.primeFactors.filter (fun p =>
          padicValNat 2 (1 + p ^ n.factorization p) ≠ j ∨ p = r),
          (1 + p ^ n.factorization p).factorization q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 j hhi
  by_cases h : j ≤ 75
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
