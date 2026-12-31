import OMAReductions.R_mo_446469_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 3596.
-/

namespace OMA.R_mo_446469_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1798 < n → n ≤ 3596 → Odd n →
    (¬ ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
      (n = p * m ^ 2 ∨ n = p * m ^ 2 + 2)) →
    ∃ x y z t : ℕ, n = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 3596 < n → Odd n →
    (¬ ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
      (n = p * m ^ 2 ∨ n = p * m ^ 2 + 2)) →
    ∃ x y z t : ℕ, n = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4

theorem main : H1 → H2 → OMA.R_mo_446469_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 3596
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_446469_R2_H2_R1_H2_R1_H2_R1
