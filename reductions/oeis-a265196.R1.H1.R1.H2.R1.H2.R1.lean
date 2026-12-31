import OMAReductions.R_oeis_a265196_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1220.
-/

namespace OMA.R_oeis_a265196_R1_H1_R1_H2_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a265196

def H1 : Prop :=
  ∀ n : ℕ, 610 < n → n ≤ 1220 → ∀ k : ℕ, 2 * k ≤ (n + 1) ^ 2 - 1 → T n (3 * k + 1) ≤ 0

def H2 : Prop :=
  ∀ n : ℕ, 1220 < n → ∀ k : ℕ, 2 * k ≤ (n + 1) ^ 2 - 1 → T n (3 * k + 1) ≤ 0

theorem main : H1 → H2 → OMA.R_oeis_a265196_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1220
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a265196_R1_H1_R1_H2_R1_H2_R1
