import OMAReductions.R_oeis_a321616_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a321616_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p a : ℕ, p ≤ 150 → p.Prime → 6 ≤ a → Even a → ¬ IsSquare a → p = a ^ 2 + 1 →
    ¬ ((a ^ p - 1) / (a - 1)).Prime

def H2 : Prop :=
  ∀ p a : ℕ, 150 < p → p ≤ 300 → p.Prime → 6 ≤ a → Even a → ¬ IsSquare a → p = a ^ 2 + 1 →
    ¬ ((a ^ p - 1) / (a - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a321616_R1_H1_R1.H1 := by
  intro h1 h2 p a hhi
  by_cases h : p ≤ 150
  · exact h1 p a h
  · exact h2 p a (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a321616_R1_H1_R1_H1_R1
