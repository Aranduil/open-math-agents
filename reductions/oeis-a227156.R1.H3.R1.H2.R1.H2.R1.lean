import OMAReductions.R_oeis_a227156_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1216.
-/

namespace OMA.R_oeis_a227156_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a227156

def H1 : Prop :=
  ∀ n : ℕ, 608 < n → n ≤ 1216 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k

def H2 : Prop :=
  ∀ n : ℕ, 1216 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k

theorem main : H1 → H2 → OMA.R_oeis_a227156_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1216
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a227156_R1_H3_R1_H2_R1_H2_R1
