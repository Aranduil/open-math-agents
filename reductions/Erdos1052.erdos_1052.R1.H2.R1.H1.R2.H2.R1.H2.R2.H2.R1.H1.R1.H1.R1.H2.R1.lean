import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ K z : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    padicValNat 2 n ≤ B

def H2 : Prop :=
  ∀ K z : ℕ, 300 < K → K ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    padicValNat 2 n ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 K z hlo
  by_cases h : K ≤ 300
  · exact h1 K z hlo h
  · exact h2 K z (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1
