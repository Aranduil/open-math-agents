import OMAReductions.R_oeis_a217671_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 500.
-/

namespace OMA.R_oeis_a217671_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a217671

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 500 → n ≤ 400 → 2 ≤ n → ∃ p : ℕ, Good n p

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 400 → 2 ≤ n → ∃ p : ℕ, Good n p

theorem main : H1 → H2 → OMA.R_oeis_a217671_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a217671_R1_H2_R1_H1_R1_H2_R1
