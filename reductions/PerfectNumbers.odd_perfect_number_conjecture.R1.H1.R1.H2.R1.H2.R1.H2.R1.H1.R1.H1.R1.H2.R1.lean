import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p s : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → p % 4 = 1 → Odd s → ¬ p ∣ s → ¬ (p * s ^ 2).Perfect

def H2 : Prop :=
  ∀ p s : ℕ, 300 < p → p ≤ 300 → p.Prime → p % 4 = 1 → Odd s → ¬ p ∣ s → ¬ (p * s ^ 2).Perfect

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p s hlo
  by_cases h : p ≤ 300
  · exact h1 p s hlo h
  · exact h2 p s (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
