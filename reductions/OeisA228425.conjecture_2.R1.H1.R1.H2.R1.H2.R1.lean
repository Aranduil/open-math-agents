import OMAReductions.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1212.
-/

namespace OMA.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 606 < k → k ≤ 1212 → (∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) →
    k = 3 ∨ k = 39 ∨ k = 99

def H2 : Prop :=
  ∀ k : ℕ, 1212 < k → (∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) →
    k = 3 ∨ k = 39 ∨ k = 99

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1212
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA228425_conjecture_2_R1_H1_R1_H2_R1_H2_R1
