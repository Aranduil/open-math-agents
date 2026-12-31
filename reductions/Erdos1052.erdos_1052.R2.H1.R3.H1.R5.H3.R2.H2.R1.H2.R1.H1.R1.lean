import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at J = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2_H2_R1_H2_R1_H1_R1

open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5 (cyclo_order double_cyclo_dvd)

def H1 : Prop :=
  ∀ J : ℕ, 300 < J → J ≤ 450 → ∃ b M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l ∧
        (∃ r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
          orderOf (p : ZMod r) = 2 * n.factorization p ∧ (n.factorization p) ^ b < (p ^ n.factorization p + 1).factorization r ∧
            r ^ ((n.factorization p) ^ b) < p)) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

def H2 : Prop :=
  ∀ J : ℕ, 450 < J → J ≤ 600 → ∃ b M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l ∧
        (∃ r : ℕ, r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
          orderOf (p : ZMod r) = 2 * n.factorization p ∧ (n.factorization p) ^ b < (p ^ n.factorization p + 1).factorization r ∧
            r ^ ((n.factorization p) ^ b) < p)) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 J hlo hhi
  by_cases h : J ≤ 450
  · exact h1 J hlo h
  · exact h2 J (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2_H2_R1_H2_R1_H1_R1
