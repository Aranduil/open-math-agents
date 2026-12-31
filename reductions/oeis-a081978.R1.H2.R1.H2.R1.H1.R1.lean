import OMAReductions.R_oeis_a081978_R1_H2_R1_H2_R1

/-!
Bisect H1 band (50, 350] at j = 200.
-/

namespace OMA.R_oeis_a081978_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a081978

def H1 : Prop :=
  ∀ j : ℕ, 50 < j → j ≤ 200 → ¬ j.Prime → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (2*u = v+1 ∨ v = 2*u+1) ∧ u.divisors.card * v.divisors.card = 2*j

def H2 : Prop :=
  ∀ j : ℕ, 200 < j → j ≤ 350 → ¬ j.Prime → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (2*u = v+1 ∨ v = 2*u+1) ∧ u.divisors.card * v.divisors.card = 2*j

theorem main : H1 → H2 → OMA.R_oeis_a081978_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 j hlo hhi
  by_cases h : j ≤ 200
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a081978_R1_H2_R1_H2_R1_H1_R1
