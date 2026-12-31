import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1_H3_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ K M : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    S.card ≤ K →
    (∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r) →
    padicValNat 2 n ≤ A₂

def H2 : Prop :=
  ∀ K M : ℕ, 300 < K → K ≤ 300 → ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    S.card ≤ K →
    (∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 K M hlo
  by_cases h : K ≤ 300
  · exact h1 K M hlo h
  · exact h2 K M (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R1_H3_R1_H1_R1_H2_R1
