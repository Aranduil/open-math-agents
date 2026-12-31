import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at a = 300.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ a m : ℕ, 150 < a → a ≤ 300 → a ≤ 300 → 2 ≤ a → Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

def H2 : Prop :=
  ∀ a m : ℕ, 300 < a → a ≤ 300 → 2 ≤ a → Odd m → m.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p < 3 * 3 ^ (2 * a + 1)) →
    4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a m hlo
  by_cases h : a ≤ 300
  · exact h1 a m hlo h
  · exact h2 a m (Nat.lt_of_not_ge h)

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
