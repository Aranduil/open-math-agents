import OMAReductions.R_oeis_a001043_R4_H3_R1

/-!
Refine H2 at m = 602.
-/

namespace OMA.R_oeis_a001043_R4_H3_R1_H2_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 301 < m → m ≤ 602 → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    ((c : ℚ) / (d : ℚ)) ≤ 1 → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ m : ℕ, 602 < m → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    ((c : ℚ) / (d : ℚ)) ≤ 1 → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4_H3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 602
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a001043_R4_H3_R1_H2_R1
