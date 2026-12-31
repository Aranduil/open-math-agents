import OMAReductions.R_OeisA228552_conjecture_R3_H2_R1

/-!
Bisect H1 band (8, 308] at m = 158.
-/

namespace OMA.R_OeisA228552_conjecture_R3_H2_R1_H1_R1

open scoped BigOperators Matrix

def H1 : Prop :=
  ∀ m : ℕ, 8 < m → m ≤ 158 → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 5) then 1 else 0) = 0

def H2 : Prop :=
  ∀ m : ℕ, 158 < m → m ≤ 308 → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 5) then 1 else 0) = 0

theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R3_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 158
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA228552_conjecture_R3_H2_R1_H1_R1
