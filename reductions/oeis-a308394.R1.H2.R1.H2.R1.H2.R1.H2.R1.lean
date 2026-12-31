import OMAReductions.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p q a b : ℕ, 600 < p → p ≤ 1200 → p.Prime → q.Prime → 2 < p → p < q → 4 ≤ b →
    b < a → a.Coprime b → p^a + q = q^b + p → False

def H2 : Prop :=
  ∀ p q a b : ℕ, 1200 < p → p.Prime → q.Prime → 2 < p → p < q → 4 ≤ b →
    b < a → a.Coprime b → p^a + q = q^b + p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q a b hlo
  by_cases h : p ≤ 1200
  · exact h1 p q a b hlo h
  · exact h2 p q a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1_H2_R1
