import OMAReductions.R_oeis_a053695_R2_H2_R1_H2_R1

/-!
Bisect H1 band (375, 750] at m = 562.
-/

namespace OMA.R_oeis_a053695_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a053695

def H1 : Prop :=
  ∀ m : ℕ, 375 < m → m ≤ 562 → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

def H2 : Prop :=
  ∀ m : ℕ, 562 < m → m ≤ 750 → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 562
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a053695_R2_H2_R1_H2_R1_H1_R1
