import OMAReductions.R_oeis_a158361_R2_H2_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_oeis_a158361_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → ∃ X K : ℕ, N ≤ X ∧ 1 ≤ K ∧ 2 * K + 1 ≤ X ∧
    4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 (2 * K + 1).sqrt, (1 : ℝ) / j) ^ 2 +
      ((2 * K + 1).sqrt : ℝ) ^ 2) <
    ((((Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a).card : ℕ) : ℝ)

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → ∃ X K : ℕ, N ≤ X ∧ 1 ≤ K ∧ 2 * K + 1 ≤ X ∧
    4 * ((K : ℝ) * (∑ j ∈ Finset.Icc 1 (2 * K + 1).sqrt, (1 : ℝ) / j) ^ 2 +
      ((2 * K + 1).sqrt : ℝ) ^ 2) <
    ((((Finset.Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * K * a).card : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a158361_R2_H2_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a158361_R2_H2_R1_H1_R1
