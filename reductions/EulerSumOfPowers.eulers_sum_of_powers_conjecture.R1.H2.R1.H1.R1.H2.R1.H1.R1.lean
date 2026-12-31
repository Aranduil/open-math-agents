import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p x y z : ℕ, 300 < p → p ≤ 450 → p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x < z → y < z → x.Coprime y → x.Coprime z → y.Coprime z →
    2 ∣ x * y * z → ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ z →
    x ^ p + y ^ p ≠ z ^ p

def H2 : Prop :=
  ∀ p x y z : ℕ, 450 < p → p ≤ 600 → p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x < z → y < z → x.Coprime y → x.Coprime z → y.Coprime z →
    2 ∣ x * y * z → ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ z →
    x ^ p + y ^ p ≠ z ^ p

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p x y z hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p x y z hlo h
  · exact h2 p x y z (Nat.lt_of_not_ge h) hhi

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1
