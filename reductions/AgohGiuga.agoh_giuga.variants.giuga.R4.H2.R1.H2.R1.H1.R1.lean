import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H2_R1_H1_R1

open AgohGiuga
open scoped Nat

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∃ k p q m D A L : ℕ,
      1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      2 ∣ L ∧ 4 ∣ n - 1 ∧ (∃ r ∈ m.primeFactors, r % 4 = 1) ∧
      p * q < 2 * m * L ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∃ k p q m D A L : ℕ,
      1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      2 ∣ L ∧ 4 ∣ n - 1 ∧ (∃ r ∈ m.primeFactors, r % 4 = 1) ∧
      p * q < 2 * m * L ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H2_R1_H1_R1
