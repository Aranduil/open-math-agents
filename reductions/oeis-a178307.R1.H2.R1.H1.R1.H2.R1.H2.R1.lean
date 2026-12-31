import OMAReductions.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at b = 1200.
-/

namespace OMA.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a178307 OMA.R_oeis_a178307_R1

def H1 : Prop :=
  ∀ b : ℕ, 600 < b → b ≤ 1200 → Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 3 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1) →
    (¬ ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)) →
    (∃ k c : ℕ, 3 ≤ k ∧ Odd c ∧ c < 2 ^ (k - 1) ∧ c ^ 2 < 2 ^ (k + 1) ∧
      b = 2 ^ k - c ∧ Odd (Nat.digits 2 (c ^ 2)).sum) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

def H2 : Prop :=
  ∀ b : ℕ, 1200 < b → Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 3 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1) →
    (¬ ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)) →
    (∃ k c : ℕ, 3 ≤ k ∧ Odd c ∧ c < 2 ^ (k - 1) ∧ c ^ 2 < 2 ^ (k + 1) ∧
      b = 2 ^ k - c ∧ Odd (Nat.digits 2 (c ^ 2)).sum) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 1200
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1_H2_R1
