import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 75 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    2 ≤ padicValNat 2 n →
    (∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      q ^ n.factorization q) = d → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ d : ℕ, 75 < d → d ≤ 150 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    2 ≤ padicValNat 2 n →
    (∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      q ^ n.factorization q) = d → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 75
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
