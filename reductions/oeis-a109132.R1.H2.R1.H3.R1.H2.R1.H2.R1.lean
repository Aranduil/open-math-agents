import OMAReductions.R_oeis_a109132_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 3200.
-/

namespace OMA.R_oeis_a109132_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a109132

def H1 : Prop :=
  ∀ n : ℕ, 1600 < n → n ≤ 3200 → ¬ (n + 1).Prime → IsFactorialChenPrime (n.factorial + 1) → n ≤ 77

def H2 : Prop :=
  ∀ n : ℕ, 3200 < n → ¬ (n + 1).Prime → IsFactorialChenPrime (n.factorial + 1) → n ≤ 77

theorem main : H1 → H2 → OMA.R_oeis_a109132_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 3200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a109132_R1_H2_R1_H3_R1_H2_R1_H2_R1
