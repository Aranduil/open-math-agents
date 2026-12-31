import OMAReductions.R_OeisA232616_conjecture_2_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_OeisA232616_conjecture_2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x y n m : ℕ, 600 < x → x ≤ 1200 → 1 < x → 1 < y → 1 < n → 1 < m → Odd n → x ^ n - n = y ^ m →
    (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2)

def H2 : Prop :=
  ∀ x y n m : ℕ, 1200 < x → 1 < x → 1 < y → 1 < n → 1 < m → Odd n → x ^ n - n = y ^ m →
    (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2)

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 x y n m hlo
  by_cases h : x ≤ 1200
  · exact h1 x y n m hlo h
  · exact h2 x y n m (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_2_R1_H1_R1_H1_R1_H2_R1_H2_R1
