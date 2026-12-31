import OMAReductions.R_oeis_a001043_R4_H4_R1_H2_R1

/-!
Refine H2 at m = 1204.
-/

namespace OMA.R_oeis_a001043_R4_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 602 < m → m ≤ 1204 → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    1 < ((c : ℚ) / (d : ℚ)) → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ m : ℕ, 1204 < m → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    1 < ((c : ℚ) / (d : ℚ)) → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4_H4_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1204
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a001043_R4_H4_R1_H2_R1_H2_R1
