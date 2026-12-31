import OMAReductions.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1

/-!
Refine H2 at t = 595724597476184322.
-/

namespace OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 297862298738092161 < t → t ≤ 595724597476184322 → t < 595724597476184067 → Even t →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)

def H2 : Prop :=
  ∀ t : ℕ, 595724597476184322 < t → t < 595724597476184067 → Even t →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 595724597476184322
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187714_R1_H1_R1_H2_R1_H1_R1_H2_R1
