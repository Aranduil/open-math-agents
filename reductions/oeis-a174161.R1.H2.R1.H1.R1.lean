import OMAReductions.R_oeis_a174161_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a174161_R1_H2_R1_H1_R1

open OMA.S_oeis_a174161

def H1 : Prop :=
  ∀ n j : ℕ, n ≤ 150 → 2 ≤ n → 1 ≤ j → j ≤ k n → ∃ m : ℕ, 2 ≤ m ∧ k m = j

def H2 : Prop :=
  ∀ n j : ℕ, 150 < n → n ≤ 300 → 2 ≤ n → 1 ≤ j → j ≤ k n → ∃ m : ℕ, 2 ≤ m ∧ k m = j

theorem main : H1 → H2 → OMA.R_oeis_a174161_R1_H2_R1.H1 := by
  intro h1 h2 n j hhi
  by_cases h : n ≤ 150
  · exact h1 n j h
  · exact h2 n j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a174161_R1_H2_R1_H1_R1
