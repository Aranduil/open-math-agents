import OMAReductions.R_oeis_a007497_R1_H3_R2

/-!
Split tail 257 ≤ n at n = 557.
-/

namespace OMA.R_oeis_a007497_R1_H3_R2_H2_R1

open OMA.S_oeis_a007497 ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 257 ≤ n → n ≤ 557 → ∀ p : ℕ, p.Prime → (p % 9 = 2 ∨ p % 9 = 5) →
    ∀ x y : ℤ, (a n : ℤ) ≠ 9*p*(x^2 + 3*y^2)

def H2 : Prop :=
  ∀ n : ℕ, 557 < n → ∀ p : ℕ, p.Prime → (p % 9 = 2 ∨ p % 9 = 5) →
    ∀ x y : ℤ, (a n : ℤ) ≠ 9*p*(x^2 + 3*y^2)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H3_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 557
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a007497_R1_H3_R2_H2_R1
