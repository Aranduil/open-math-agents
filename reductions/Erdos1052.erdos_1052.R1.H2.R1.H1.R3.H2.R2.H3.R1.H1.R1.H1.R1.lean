import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H1_R1

/-!
Split H1 at z = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ z : ℕ, z ≤ 300 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    z < 128 → z ∈ S →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K

def H2 : Prop :=
  ∀ z : ℕ, 300 < z → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    z < 128 → z ∈ S →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 z
  by_cases hle : z ≤ 300
  · exact h1 z hle
  · exact h2 z (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R1_H1_R1_H1_R1
