import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ a m : ℕ, a ≤ 75 → 2 ≤ a → Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

def H2 : Prop :=
  ∀ a m : ℕ, 75 < a → a ≤ 150 → 2 ≤ a → Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a m hhi
  by_cases h : a ≤ 75
  · exact h1 a m h
  · exact h2 a m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
