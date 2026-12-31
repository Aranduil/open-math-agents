import OMAReductions.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a325638

def H1 : Prop :=
  ∀ m k : ℕ, 600 < m → m ≤ 1200 → 0 < m → Odd m → ¬ IsSquare m → 2 ≤ k → clmul (2 * m) k ≠ sigma m

def H2 : Prop :=
  ∀ m k : ℕ, 1200 < m → 0 < m → Odd m → ¬ IsSquare m → 2 ≤ k → clmul (2 * m) k ≠ sigma m

theorem main : H1 → H2 → OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m k hlo
  by_cases h : m ≤ 1200
  · exact h1 m k hlo h
  · exact h2 m k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H2_R1_H2_R1
