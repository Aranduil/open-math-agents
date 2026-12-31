import OMAReductions.R_OeisA233566_conjecture_2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 44000.
-/

namespace OMA.R_OeisA233566_conjecture_2_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 22000 < n → n ≤ 44000 → Even n →
    ¬ Nat.Prime (4 * (n - 2).totient - 1) →
    ¬ Nat.Prime (9 * (n - 3).totient - 1) →
    ∃ p m : ℕ, 3 < p ∧ p.Prime ∧ Odd m ∧ p + m = n ∧
      ¬ IsSquare m.totient ∧ Nat.Prime (p ^ 2 * m.totient - 1)

def H2 : Prop :=
  ∀ n : ℕ, 44000 < n → Even n →
    ¬ Nat.Prime (4 * (n - 2).totient - 1) →
    ¬ Nat.Prime (9 * (n - 3).totient - 1) →
    ∃ p m : ℕ, 3 < p ∧ p.Prime ∧ Odd m ∧ p + m = n ∧
      ¬ IsSquare m.totient ∧ Nat.Prime (p ^ 2 * m.totient - 1)

theorem main : H1 → H2 → OMA.R_OeisA233566_conjecture_2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 44000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233566_conjecture_2_R1_H2_R1_H1_R1_H2_R1_H2_R1
