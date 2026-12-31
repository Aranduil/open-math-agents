import OMAReductions.R_oeis_a269363_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a269363_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a269363

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → Odd m → m % 4 = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → Odd m → m % 4 = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a269363_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a269363_R1_H1_R1_H2_R1_H2_R1
