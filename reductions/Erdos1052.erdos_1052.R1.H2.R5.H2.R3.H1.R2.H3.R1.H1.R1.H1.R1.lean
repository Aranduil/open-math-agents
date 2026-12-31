import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1_H1_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 150 → ∃ D : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      ∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
      (r ^ (q - 1) - 1).factorization q ≤ D

def H2 : Prop :=
  ∀ q : ℕ, 150 < q → q ≤ 300 → ∃ D : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      ∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
      (r ^ (q - 1) - 1).factorization q ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 q hhi
  by_cases h : q ≤ 150
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1_H1_R1_H1_R1
