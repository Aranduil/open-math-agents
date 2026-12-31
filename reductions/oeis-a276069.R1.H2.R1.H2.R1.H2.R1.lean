import OMAReductions.R_oeis_a276069_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 8096.
-/

namespace OMA.R_oeis_a276069_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a276069

def H1 : Prop :=
  ∀ n : ℕ, 4048 < n → n ≤ 8096 → HasDecomposition n

def H2 : Prop :=
  ∀ n : ℕ, 8096 < n → HasDecomposition n

theorem main : H1 → H2 → OMA.R_oeis_a276069_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8096
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a276069_R1_H2_R1_H2_R1_H2_R1
