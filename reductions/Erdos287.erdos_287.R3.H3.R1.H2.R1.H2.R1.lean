import OMAReductions.R_Erdos287_erdos_287_R3_H3_R1_H2_R1

/-!
Refine H2 at B = 1352.
-/

namespace OMA.R_Erdos287_erdos_287_R3_H3_R1_H2_R1_H2_R1

open Erdos287

def H1 : Prop :=
  ∀ B : ℕ, 676 < B → B ≤ 1352 → 1000 * B ≤ 1059 * 2 ^ 10835 →
    ∃ x : ℕ, x + 1 ≤ B ∧ 1000 * B ≤ 2718 * x ∧
      ∀ n : ℕ, (n = x ∨ n = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

def H2 : Prop :=
  ∀ B : ℕ, 1352 < B → 1000 * B ≤ 1059 * 2 ^ 10835 →
    ∃ x : ℕ, x + 1 ≤ B ∧ 1000 * B ≤ 2718 * x ∧
      ∀ n : ℕ, (n = x ∨ n = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 1352
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_Erdos287_erdos_287_R3_H3_R1_H2_R1_H2_R1
