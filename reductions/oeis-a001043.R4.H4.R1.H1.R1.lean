import OMAReductions.R_oeis_a001043_R4_H4_R1

/-!
Bisect H1 band (1, 301] at m = 151.
-/

namespace OMA.R_oeis_a001043_R4_H4_R1_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 151 → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    1 < ((c : ℚ) / (d : ℚ)) → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ m : ℕ, 151 < m → m ≤ 301 → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    1 < ((c : ℚ) / (d : ℚ)) → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4_H4_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 151
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a001043_R4_H4_R1_H1_R1
