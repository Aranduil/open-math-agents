import OMAReductions.R_oeis_a006318_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at base = 450.
-/

namespace OMA.R_oeis_a006318_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Polynomial Finset OMA.S_oeis_a006318

def H1 : Prop :=
  ∀ base exponent : ℕ, 300 < base → base ≤ 450 → base.Prime → 0 < exponent → 3 < base ^ (exponent + 1) → base ^ (exponent + 1) ≠ 16 →
    ∃ (prime : ℕ) (primeIs : prime.Prime), prime ≠ 2 ∧
      prime < base ^ (exponent + 1) * (base ^ (exponent + 1) + 1) ∧
      letI : Fact prime.Prime := ⟨primeIs⟩
      ¬ GCDMonoid.gcd (schroderPoly prime (base ^ (exponent + 1)))
          (X ^ (prime ^ (base ^ (exponent + 1))) - X) ∣ (X ^ (prime ^ (base ^ exponent)) - X)

def H2 : Prop :=
  ∀ base exponent : ℕ, 450 < base → base ≤ 600 → base.Prime → 0 < exponent → 3 < base ^ (exponent + 1) → base ^ (exponent + 1) ≠ 16 →
    ∃ (prime : ℕ) (primeIs : prime.Prime), prime ≠ 2 ∧
      prime < base ^ (exponent + 1) * (base ^ (exponent + 1) + 1) ∧
      letI : Fact prime.Prime := ⟨primeIs⟩
      ¬ GCDMonoid.gcd (schroderPoly prime (base ^ (exponent + 1)))
          (X ^ (prime ^ (base ^ (exponent + 1))) - X) ∣ (X ^ (prime ^ (base ^ exponent)) - X)

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 base exponent hlo hhi
  by_cases h : base ≤ 450
  · exact h1 base exponent hlo h
  · exact h2 base exponent (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006318_R1_H2_R1_H1_R1_H2_R1_H1_R1
