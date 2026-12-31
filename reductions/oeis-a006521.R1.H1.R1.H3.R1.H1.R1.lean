import OMAReductions.R_oeis_a006521_R1_H1_R1_H3_R1

/-!
Bisect H1 band (50000, 51000] at p = 50500.
-/

namespace OMA.R_oeis_a006521_R1_H1_R1_H3_R1_H1_R1

open OMA.R_oeis_a006521_R1

def H1 : Prop :=
  ∀ p : ℕ, 50000 < p → p ≤ 50500 → p.Prime → p % 8 = 3 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

def H2 : Prop :=
  ∀ p : ℕ, 50500 < p → p ≤ 51000 → p.Prime → p % 8 = 3 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

theorem main : H1 → H2 → OMA.R_oeis_a006521_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 50500
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006521_R1_H1_R1_H3_R1_H1_R1
