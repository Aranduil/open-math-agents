import OMAReductions.R_oeis_a303255_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a303255_R1_H2_R1_H1_R1

open OMA.S_oeis_a303255

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 150 → m % 4 = 3 → 1 ≤ p → collatz^[p] m ≠ m

def H2 : Prop :=
  ∀ m p : ℕ, 150 < m → m ≤ 300 → m % 4 = 3 → 1 ≤ p → collatz^[p] m ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a303255_R1_H2_R1.H1 := by
  intro h1 h2 m p hhi
  by_cases h : m ≤ 150
  · exact h1 m p h
  · exact h2 m p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a303255_R1_H2_R1_H1_R1
