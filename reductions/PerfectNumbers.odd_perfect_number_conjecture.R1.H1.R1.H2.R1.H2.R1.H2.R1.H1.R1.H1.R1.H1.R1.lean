import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p s : ℕ, p ≤ 75 → p.Prime → p % 4 = 1 → Odd s → ¬ p ∣ s → ¬ (p * s ^ 2).Perfect

def H2 : Prop :=
  ∀ p s : ℕ, 75 < p → p ≤ 150 → p.Prime → p % 4 = 1 → Odd s → ¬ p ∣ s → ¬ (p * s ^ 2).Perfect

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p s hhi
  by_cases h : p ≤ 75
  · exact h1 p s h
  · exact h2 p s (Nat.lt_of_not_ge h) hhi

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
