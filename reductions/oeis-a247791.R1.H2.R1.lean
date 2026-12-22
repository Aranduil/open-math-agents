import OMAReductions.R_oeis_a247791_R1

namespace OMA.R_oeis_a247791_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 500 → q.Prime → IsSquare (2 * q - 1) →
    (∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d).Prime →
    ∃ m : ℕ, ∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d = 2 ^ m - 1

def H2 : Prop :=
  ∀ q : ℕ, 500 < q → q.Prime → IsSquare (2 * q - 1) →
    (∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d).Prime →
    ∃ m : ℕ, ∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d = 2 ^ m - 1

theorem main : H1 → H2 → OMA.R_oeis_a247791_R1.H2 := by
  intro h1 h2 q hq hsq hpr
  by_cases hle : q ≤ 500
  · exact h1 q hle hq hsq hpr
  · exact h2 q (by omega) hq hsq hpr

end OMA.R_oeis_a247791_R1_H2_R1
