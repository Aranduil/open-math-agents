import OMAReductions.R_oeis_a137051_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_oeis_a137051_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a137051

def H1 : Prop :=
  ∀ r : ℕ, 600 < r → r ≤ 1200 → 10^12 ≤ r → UsesDigits (r^2) →
    4 ≤ (Nat.digits 10 (r^2)).toFinset.card →
    r^2%100000=45441 → ¬ UsesDigits (r^4)

def H2 : Prop :=
  ∀ r : ℕ, 1200 < r → 10^12 ≤ r → UsesDigits (r^2) →
    4 ≤ (Nat.digits 10 (r^2)).toFinset.card →
    r^2%100000=45441 → ¬ UsesDigits (r^4)

theorem main : H1 → H2 → OMA.R_oeis_a137051_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1200
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a137051_R1_H2_R1_H1_R1_H2_R1_H2_R1
