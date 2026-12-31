import OMAReductions.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at b = 75.
-/

namespace OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ b k : ℕ, b ≤ 75 → b % 4 = 1 → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    7 ∣ k → Odd (sigma 1 k) →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

def H2 : Prop :=
  ∀ b k : ℕ, 75 < b → b ≤ 150 → b % 4 = 1 → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    7 ∣ k → Odd (sigma 1 k) →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

theorem main : H1 → H2 → OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 b k hhi
  by_cases h : b ≤ 75
  · exact h1 b k h
  · exact h2 b k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
