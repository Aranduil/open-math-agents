import OMAReductions.R_oeis_a271644_R1_H2_R2_H1_R2_H1_R1

/-!
Refine H2 at p = 800000.
-/

namespace OMA.R_oeis_a271644_R1_H2_R2_H1_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 400000 < p → p ≤ 800000 → p.Prime → p % 40 = 31 →
    (∀ a b : ℕ, 0 < a → p ≠ 2*a^2 + 4*a*b + 9*b^2 ∧ p ≠ 3*a^2 + 4*a*b + 5*b^2 ∧
      p ≠ 7*a^2 + 8*a*b + 5*b^2) →
    ∃ w x y z : ℕ, 0 < w ∧ p = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

def H2 : Prop :=
  ∀ p : ℕ, 800000 < p → p.Prime → p % 40 = 31 →
    (∀ a b : ℕ, 0 < a → p ≠ 2*a^2 + 4*a*b + 9*b^2 ∧ p ≠ 3*a^2 + 4*a*b + 5*b^2 ∧
      p ≠ 7*a^2 + 8*a*b + 5*b^2) →
    ∃ w x y z : ℕ, 0 < w ∧ p = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

theorem main : H1 → H2 → OMA.R_oeis_a271644_R1_H2_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 800000
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a271644_R1_H2_R2_H1_R2_H1_R1_H2_R1
