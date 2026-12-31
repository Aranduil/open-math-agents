import OMAReductions.R_oeis_a394752_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 36104.
-/

namespace OMA.R_oeis_a394752_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a394752

def H1 : Prop :=
  ∀ n : ℕ, 18052 < n → n ≤ 36104 → n % 2 = 0 →
    ∃ a b k : ℕ, 0 < a ∧ 0 < b ∧ (k = 1 ∨ k = 3) ∧ a + b + k = n ∧ G a = G b

def H2 : Prop :=
  ∀ n : ℕ, 36104 < n → n % 2 = 0 →
    ∃ a b k : ℕ, 0 < a ∧ 0 < b ∧ (k = 1 ∨ k = 3) ∧ a + b + k = n ∧ G a = G b

theorem main : H1 → H2 → OMA.R_oeis_a394752_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 36104
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a394752_R1_H2_R1_H2_R1_H2_R1_H2_R1
