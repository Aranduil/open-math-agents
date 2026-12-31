import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2

/-!
# Composite Prime-Gap Exclusion (`p ∉ {6, 8, 9, 10}`) and `p = 7` vs. `11 ≤ p` Split for `EulerSumOfPowers.eulers_sum_of_powers_conjecture.R2.H1`

Unconditionally proves that every prime `p > 5` satisfies either `p = 7` or `11 ≤ p` (excluding
the composites `6, 8, 9, 10`). Splits the prime-exponent Euler sum-of-powers branch cleanly into:
- `H1`: the first open prime exponent `p = 7` (`2 ≤ n ≤ 6`);
- `H2`: all higher prime exponents `11 ≤ p` (`2 ≤ n < p`).
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H1_R1

private lemma seven_or_eleven_le {p : ℕ} (hp5 : 5 < p) (hp : p.Prime) :
    p = 7 ∨ 11 ≤ p := by
  by_cases h11 : 11 ≤ p
  · exact Or.inr h11
  · left
    interval_cases p
    · exact absurd hp (by decide)
    · rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)

/-- First open prime exponent `p = 7` (`2 ≤ n ≤ 6`). -/
def H1 : Prop :=
  ∀ (n b : ℕ), 2 ≤ n → n ≤ 6 →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → ∑ i, a i ^ 7 ≠ b ^ 7

/-- Higher prime exponents `11 ≤ p` (`2 ≤ n < p`). -/
def H2 : Prop :=
  ∀ (n p b : ℕ), 2 ≤ n → 11 ≤ p → p.Prime → n < p →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → ∑ i, a i ^ p ≠ b ^ p

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2.H1 := by
  intro h7 h11 n p b hn hp5 hp hnp a ha
  rcases seven_or_eleven_le hp5 hp with rfl | hp11
  · exact h7 n b (by omega) (by omega) a ha
  · exact h11 n p b (by omega) hp11 hp hnp a ha

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R2_H1_R1
