import OMAReductions.R_oeis_a006318_R1_H2_R1_H2_R1

/-!
Bisect H1 band (3, 303] at degree = 153.
-/

namespace OMA.R_oeis_a006318_R1_H2_R1_H2_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a006318

def H1 : Prop :=
  ∀ degree : ℕ, 3 < degree → degree ≤ 153 → ¬ IsPrimePow degree → degree ≠ 12 →
    ∃ (prime : ℕ) (primeIs : prime.Prime), prime ≠ 2 ∧ prime < degree * (degree + 1) ∧
      letI : Fact prime.Prime := ⟨primeIs⟩
      ¬ GCDMonoid.gcd (schroderPoly prime degree) (X ^ (prime ^ degree) - X) ∣
          ∏ factor ∈ degree.primeFactors, (X ^ (prime ^ (degree / factor)) - X)

def H2 : Prop :=
  ∀ degree : ℕ, 153 < degree → degree ≤ 303 → ¬ IsPrimePow degree → degree ≠ 12 →
    ∃ (prime : ℕ) (primeIs : prime.Prime), prime ≠ 2 ∧ prime < degree * (degree + 1) ∧
      letI : Fact prime.Prime := ⟨primeIs⟩
      ¬ GCDMonoid.gcd (schroderPoly prime degree) (X ^ (prime ^ degree) - X) ∣
          ∏ factor ∈ degree.primeFactors, (X ^ (prime ^ (degree / factor)) - X)

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 degree hlo hhi
  by_cases h : degree ≤ 153
  · exact h1 degree hlo h
  · exact h2 degree (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006318_R1_H2_R1_H2_R1_H1_R1
