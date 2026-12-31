import OMAReductions.R_oeis_a113702_R1_H1_R1

/-!
Bisect H1 band [7, 5003] at p = 2505.
-/

namespace OMA.R_oeis_a113702_R1_H1_R1_H1_R1

open OMA.S_oeis_a113702

def H1 : Prop :=
  ∀ p : ℕ, 7 ≤ p → p ≤ 2505 → p ≤ 10000 → traj p ≠ 10

def H2 : Prop :=
  ∀ p : ℕ, 2505 < p → p ≤ 5003 → p ≤ 10000 → traj p ≠ 10

theorem main : H1 → H2 → OMA.R_oeis_a113702_R1_H1_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 2505
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a113702_R1_H1_R1_H1_R1
