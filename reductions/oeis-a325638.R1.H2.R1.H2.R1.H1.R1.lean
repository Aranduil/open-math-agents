import OMAReductions.R_oeis_a325638_R1_H2_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a325638

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 150 → 0 < m → Odd m → ¬ IsSquare m → 2 ≤ k → clmul (2 * m) k ≠ sigma m

def H2 : Prop :=
  ∀ m k : ℕ, 150 < m → m ≤ 300 → 0 < m → Odd m → ¬ IsSquare m → 2 ≤ k → clmul (2 * m) k ≠ sigma m

theorem main : H1 → H2 → OMA.R_oeis_a325638_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m k hhi
  by_cases h : m ≤ 150
  · exact h1 m k h
  · exact h2 m k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a325638_R1_H2_R1_H2_R1_H1_R1
