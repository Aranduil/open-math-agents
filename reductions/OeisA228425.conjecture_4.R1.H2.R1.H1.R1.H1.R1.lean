import OMAReductions.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1

/-!
Bisect H1 band (5, 155] at m = 80.
-/

namespace OMA.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 5 < m → m ≤ 80 → m ≡ 4 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

def H2 : Prop :=
  ∀ m : ℕ, 80 < m → m ≤ 155 → m ≡ 4 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 80
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA228425_conjecture_4_R1_H2_R1_H1_R1_H1_R1
