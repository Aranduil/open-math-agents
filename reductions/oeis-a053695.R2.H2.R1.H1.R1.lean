import OMAReductions.R_oeis_a053695_R2_H2_R1

/-!
Bisect H1 band [75, 375] at m = 225.
-/

namespace OMA.R_oeis_a053695_R2_H2_R1_H1_R1

open OMA.S_oeis_a053695

def H1 : Prop :=
  ∀ m : ℕ, 75 ≤ m → m ≤ 225 → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

def H2 : Prop :=
  ∀ m : ℕ, 225 < m → m ≤ 375 → ∃ x : ℕ, 2 ≤ x ∧ x < 2 ^ (m + 3) ∧
    ∀ y : ℕ, x < y → y < x + (m ^ 2 + 2) / 3 → ¬ y.Prime

theorem main : H1 → H2 → OMA.R_oeis_a053695_R2_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 225
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a053695_R2_H2_R1_H1_R1
