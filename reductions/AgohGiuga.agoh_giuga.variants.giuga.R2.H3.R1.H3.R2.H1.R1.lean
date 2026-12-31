import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H1_R1

open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → n % 3 = 1 →
    n % 4 = 3 → n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 16 = 1 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Composite → Squarefree n → Odd n → n % 3 = 1 →
    n % 4 = 3 → n.primeFactors.card % 4 = 1 → 5000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ (k + n.primeFactors.card) % 16 = 1 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R2_H1_R1
