import OMAReductions.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p q a b : ℕ, 300 < p → p ≤ 450 → p.Prime → q.Prime → 2 < p → p < q → 4 ≤ b →
    b < a → a.Coprime b → p^a + q = q^b + p → False

def H2 : Prop :=
  ∀ p q a b : ℕ, 450 < p → p ≤ 600 → p.Prime → q.Prime → 2 < p → p < q → 4 ≤ b →
    b < a → a.Coprime b → p^a + q = q^b + p → False

theorem main : H1 → H2 → OMA.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p q a b hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p q a b hlo h
  · exact h2 p q a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a308394_R1_H2_R1_H2_R1_H2_R1_H1_R1
