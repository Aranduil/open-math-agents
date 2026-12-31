import OMAReductions.R_oeis_a053695_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 1500.
-/

namespace OMA.R_oeis_a053695_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a053695

def H1 : Prop :=
  ∀ m : ℕ, 750 < m → m ≤ 1500 → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

def H2 : Prop :=
  ∀ m : ℕ, 1500 < m → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1500
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053695_R2_H2_R1_H2_R1_H2_R1
