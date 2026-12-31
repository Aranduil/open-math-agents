import OMAReductions.R_mo_321773_R1_H2_R1_H1_R1

/-!
Bisect H1 at N = 75.
-/

namespace OMA.R_mo_321773_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_321773 (op period1 rows)

def H1 : Prop :=
  ∀ N B : ℕ, N ≤ 75 → N < 3 → 4 ≤ B → ∃ k : ℕ, B < period1 (2 ^ N * (2 * k + 1))

def H2 : Prop :=
  ∀ N B : ℕ, 75 < N → N ≤ 150 → N < 3 → 4 ≤ B → ∃ k : ℕ, B < period1 (2 ^ N * (2 * k + 1))

theorem main : H1 → H2 → OMA.R_mo_321773_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 N B hhi
  by_cases h : N ≤ 75
  · exact h1 N B h
  · exact h2 N B (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_321773_R1_H2_R1_H1_R1_H1_R1
