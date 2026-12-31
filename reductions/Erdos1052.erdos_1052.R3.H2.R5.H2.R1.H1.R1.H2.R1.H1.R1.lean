import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H1_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → p.Prime → 5 ≤ p → p % 3 = 2 →
    ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ∈ n.primeFactors → n.factorization p = 1 →
      3 ∈ n.primeFactors → 3 ≤ (1 + p) / 2 → 3 ∣ (1 + p) / 2 →
      (1 + p) / 2 ∣ n → Nat.Coprime p ((1 + p) / 2) →
      padicValNat 2 n ≤ A₁

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p.Prime → 5 ≤ p → p % 3 = 2 →
    ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ∈ n.primeFactors → n.factorization p = 1 →
      3 ∈ n.primeFactors → 3 ≤ (1 + p) / 2 → 3 ∣ (1 + p) / 2 →
      (1 + p) / 2 ∣ n → Nat.Coprime p ((1 + p) / 2) →
      padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1_H1_R1_H2_R1_H1_R1
