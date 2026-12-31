import OMAReductions.R_oeis_a247225_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_oeis_a247225_R1_H2_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a247225

def H1 : Prop :=
  ∀ r m : ℕ, 600 < r → r ≤ 1200 → 19 ≤ r → 1 < m → Odd m → ¬ m.Prime →
    m ≤ 2*r + r/8 + 18 → m ∈ terms (3*r)

def H2 : Prop :=
  ∀ r m : ℕ, 1200 < r → 19 ≤ r → 1 < m → Odd m → ¬ m.Prime →
    m ≤ 2*r + r/8 + 18 → m ∈ terms (3*r)

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 r m hlo
  by_cases h : r ≤ 1200
  · exact h1 r m hlo h
  · exact h2 r m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247225_R1_H2_R2_H2_R1_H2_R1_H2_R1
