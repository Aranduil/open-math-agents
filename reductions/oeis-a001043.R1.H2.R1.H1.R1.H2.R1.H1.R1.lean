import OMAReductions.R_oeis_a001043_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at c = 450.
-/

namespace OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ c d : ℕ, 300 < c → c ≤ 450 → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ c d : ℕ, 450 < c → c ≤ 600 → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 c d hlo hhi
  by_cases h : c ≤ 450
  · exact h1 c d hlo h
  · exact h2 c d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a001043_R1_H2_R1_H1_R1_H2_R1_H1_R1
