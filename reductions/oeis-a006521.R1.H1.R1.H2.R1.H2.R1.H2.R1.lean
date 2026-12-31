import OMAReductions.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 201200.
-/

namespace OMA.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a006521_R1

def H1 : Prop :=
  ∀ p : ℕ, 100600 < p → p ≤ 201200 → p.Prime → p % 8 = 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

def H2 : Prop :=
  ∀ p : ℕ, 201200 < p → p.Prime → p % 8 = 1 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

theorem main : H1 → H2 → OMA.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 201200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1
