import OMAReductions.R_OeisA228425_conjecture_3_R1_H3_R1_H2_R1

/-!
Refine H2 at m = 1224.
-/

namespace OMA.R_OeisA228425_conjecture_3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 612 < m → m ≤ 1224 → ¬ m ≡ 6 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 6 x + Nat.polygonalNumber m y)

def H2 : Prop :=
  ∀ m : ℕ, 1224 < m → ¬ m ≡ 6 [MOD 2] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 6 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1224
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA228425_conjecture_3_R1_H3_R1_H2_R1_H2_R1
