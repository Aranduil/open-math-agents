import OMAReductions.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 310.
-/

namespace OMA.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 155 < m → m ≤ 310 → m ≤ 305 → m ≡ 4 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

def H2 : Prop :=
  ∀ m : ℕ, 310 < m → m ≤ 305 → m ≡ 4 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 310
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1_H2_R1
