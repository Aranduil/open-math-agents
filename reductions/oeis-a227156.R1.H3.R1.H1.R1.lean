import OMAReductions.R_oeis_a227156_R1_H3_R1

/-!
Bisect H1 band (4, 304] at n = 154.
-/

namespace OMA.R_oeis_a227156_R1_H3_R1_H1_R1

open OMA.S_oeis_a227156

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 154 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k

def H2 : Prop :=
  ∀ n : ℕ, 154 < n → n ≤ 304 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k

theorem main : H1 → H2 → OMA.R_oeis_a227156_R1_H3_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 154
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a227156_R1_H3_R1_H1_R1
