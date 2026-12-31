import OMAReductions.R_mo_302507_R3_H3_R1_H2_R1

/-!
Refine H2 at a = 528284.
-/

namespace OMA.R_mo_302507_R3_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ, 264142 < a → a ≤ 528284 → Squarefree a → a % 8 = 7 →
    (∀ x w : ℕ, a ≠ x ^ 2 + 1 + (x ^ 2 + 420) ^ 2 + w ^ 2) →
    (∀ c : ℕ,
      (c = 3 ∨ c = 9 ∨ c = 11 ∨ c = 18 ∨ c = 22 ∨ c = 46 ∨ c = 49 ∨ c = 51 ∨
       c = 66 ∨ c = 69 ∨ c = 81 ∨ c = 98 ∨ c = 99 ∨ c = 105 ∨ c = 114 ∨ c = 118 ∨
       c = 126 ∨ c = 131 ∨ c = 134 ∨ c = 141 ∨ c = 161 ∨ c = 182 ∨ c = 189 ∨ c = 198 ∨
       c = 201 ∨ c = 211 ∨ c = 222 ∨ c = 226 ∨ c = 230 ∨ c = 235 ∨ c = 246 ∨ c = 249) →
      ∀ t w : ℕ, a ≠ c * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

def H2 : Prop :=
  ∀ a : ℕ, 528284 < a → Squarefree a → a % 8 = 7 →
    (∀ x w : ℕ, a ≠ x ^ 2 + 1 + (x ^ 2 + 420) ^ 2 + w ^ 2) →
    (∀ c : ℕ,
      (c = 3 ∨ c = 9 ∨ c = 11 ∨ c = 18 ∨ c = 22 ∨ c = 46 ∨ c = 49 ∨ c = 51 ∨
       c = 66 ∨ c = 69 ∨ c = 81 ∨ c = 98 ∨ c = 99 ∨ c = 105 ∨ c = 114 ∨ c = 118 ∨
       c = 126 ∨ c = 131 ∨ c = 134 ∨ c = 141 ∨ c = 161 ∨ c = 182 ∨ c = 189 ∨ c = 198 ∨
       c = 201 ∨ c = 211 ∨ c = 222 ∨ c = 226 ∨ c = 230 ∨ c = 235 ∨ c = 246 ∨ c = 249) →
      ∀ t w : ℕ, a ≠ c * t ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, a = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

theorem main : H1 → H2 → OMA.R_mo_302507_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 528284
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_mo_302507_R3_H3_R1_H2_R1_H2_R1
