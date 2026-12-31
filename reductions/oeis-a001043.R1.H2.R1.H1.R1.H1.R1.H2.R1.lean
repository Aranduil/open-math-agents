import OMAReductions.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at c = 300.
-/

namespace OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ c d : ℕ, 150 < c → c ≤ 300 → c ≤ 300 → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ c d : ℕ, 300 < c → c ≤ 300 → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 c d hlo
  by_cases h : c ≤ 300
  · exact h1 c d hlo h
  · exact h2 c d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1_H2_R1
