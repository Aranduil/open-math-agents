import OMAReductions.R_oeis_a393273_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1712.
-/

namespace OMA.R_oeis_a393273_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a393273

def H1 : Prop :=
  ∀ n : ℕ, 856 < n → n ≤ 1712 → ∀ j≤n, (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2 ≤ n / Nat.sqrt (Nat.sqrt n)

def H2 : Prop :=
  ∀ n : ℕ, 1712 < n → ∀ j≤n, (Nat.nth Nat.Prime (j+2) - Nat.nth Nat.Prime (j+1))/2 ≤ n / Nat.sqrt (Nat.sqrt n)

theorem main : H1 → H2 → OMA.R_oeis_a393273_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1712
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a393273_R1_H2_R1_H2_R1_H2_R1
