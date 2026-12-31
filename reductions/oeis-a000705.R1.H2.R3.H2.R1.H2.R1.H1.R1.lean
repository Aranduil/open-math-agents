import OMAReductions.R_oeis_a000705_R1_H2_R3_H2_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a000705_R1_H2_R3_H2_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ p q a b : ℕ, p ≤ 150 → p.Prime → q.Prime → p ≠ q → 2 ≤ a → 2 ≤ b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 20 → Transcendental ℤ ε →
      (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
      (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

def H2 : Prop :=
  ∀ p q a b : ℕ, 150 < p → p ≤ 300 → p.Prime → q.Prime → p ≠ q → 2 ≤ a → 2 ≤ b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 20 → Transcendental ℤ ε →
      (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
      (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a000705_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 p q a b hhi
  by_cases h : p ≤ 150
  · exact h1 p q a b h
  · exact h2 p q a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a000705_R1_H2_R3_H2_R1_H2_R1_H1_R1
