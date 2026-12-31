import OMAReductions.R_oeis_a000705_R1_H2_R2_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_oeis_a000705_R1_H2_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p q a b : ℕ, 300 < p → p ≤ 450 → p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

def H2 : Prop :=
  ∀ p q a b : ℕ, 450 < p → p ≤ 600 → p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a000705_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 p q a b hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p q a b hlo h
  · exact h2 p q a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000705_R1_H2_R2_H3_R1_H2_R1_H1_R1
