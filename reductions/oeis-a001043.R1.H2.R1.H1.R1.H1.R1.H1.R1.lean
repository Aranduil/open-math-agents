import OMAReductions.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at c = 75.
-/

namespace OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ c d : ℕ, c ≤ 75 → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ c d : ℕ, 75 < c → c ≤ 150 → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 c d hhi
  by_cases h : c ≤ 75
  · exact h1 c d h
  · exact h2 c d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H1_R1_H1_R1
