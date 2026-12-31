import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a307213 (start)

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 150 → a.Prime → b.Prime → a < b → a < 132000000000000000000 →
    (∀ p : ℕ, a < p → p < b → ¬ p.Prime) → b - a ≤ 1854

def H2 : Prop :=
  ∀ a b : ℕ, 150 < a → a ≤ 300 → a.Prime → b.Prime → a < b → a < 132000000000000000000 →
    (∀ p : ℕ, a < p → p < b → ¬ p.Prime) → b - a ≤ 1854

theorem main : H1 → H2 → OMA.R_oeis_a307213_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b hhi
  by_cases h : a ≤ 150
  · exact h1 a b h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H1_R1
