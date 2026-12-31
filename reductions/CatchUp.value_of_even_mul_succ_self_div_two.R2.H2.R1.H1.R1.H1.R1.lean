import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1_H1_R1

/-!
Bisect H1 band [11, 311] at N = 161.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1_H1_R1_H1_R1

open CatchUp
open OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2

def H1 : Prop :=
  ∀ N : ℕ, 11 ≤ N → N ≤ 161 → Even (N * (N + 1) / 2) →
    ∀ x : ℕ, 4 ≤ x → x ≤ N →
      valueAux (((Finset.Icc 3 N).erase x).erase (x - 1)) 0 0 false ≠ .win

def H2 : Prop :=
  ∀ N : ℕ, 161 < N → N ≤ 311 → Even (N * (N + 1) / 2) →
    ∀ x : ℕ, 4 ≤ x → x ≤ N →
      valueAux (((Finset.Icc 3 N).erase x).erase (x - 1)) 0 0 false ≠ .win

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 N hlo hhi
  by_cases h : N ≤ 161
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1_H1_R1_H1_R1
