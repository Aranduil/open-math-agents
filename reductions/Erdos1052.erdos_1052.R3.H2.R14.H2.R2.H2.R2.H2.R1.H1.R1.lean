import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∃ M : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    ∀ r ∈ (padicValNat 2 n).primeFactors, r ≠ 2 → r ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ M : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    ∀ r ∈ (padicValNat 2 n).primeFactors, r ≠ 2 → r ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2_H2_R1_H1_R1
