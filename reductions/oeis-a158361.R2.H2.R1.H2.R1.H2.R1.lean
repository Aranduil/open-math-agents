import OMAReductions.R_oeis_a158361_R2_H2_R1_H2_R1

/-!
Refine H2 at N = 1200.
-/

namespace OMA.R_oeis_a158361_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 600 < N → N ≤ 1200 → ∃ X K : ℕ, N ≤ X ∧ 1 ≤ K ∧ 2 * K + 1 ≤ X ∧
    4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 (2 * K + 1).sqrt, (1 : ℝ) / j) ^ 2 +
      ((2 * K + 1).sqrt : ℝ) ^ 2) <
    ((((Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a).card : ℕ) : ℝ)

def H2 : Prop :=
  ∀ N : ℕ, 1200 < N → ∃ X K : ℕ, N ≤ X ∧ 1 ≤ K ∧ 2 * K + 1 ≤ X ∧
    4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 (2 * K + 1).sqrt, (1 : ℝ) / j) ^ 2 +
      ((2 * K + 1).sqrt : ℝ) ^ 2) <
    ((((Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a).card : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a158361_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1200
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a158361_R2_H2_R1_H2_R1_H2_R1
