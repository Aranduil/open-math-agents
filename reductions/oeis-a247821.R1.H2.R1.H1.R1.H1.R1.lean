import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m r : ℕ, m ≤ 150 → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r →
    sigma 1 m = r ^ 2 → ¬ r ∣ m → ¬ 3 ∣ r - 1 → ¬ (sigma 1 (r ^ 2)).Prime

def H2 : Prop :=
  ∀ m r : ℕ, 150 < m → m ≤ 300 → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r →
    sigma 1 m = r ^ 2 → ¬ r ∣ m → ¬ 3 ∣ r - 1 → ¬ (sigma 1 (r ^ 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247821_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m r hhi
  by_cases h : m ≤ 150
  · exact h1 m r h
  · exact h2 m r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H1_R1
