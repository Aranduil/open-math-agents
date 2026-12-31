import OMAStatements.S_oeis_a005562
import Mathlib

open OMA.S_oeis_a005562 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005562.main := by
  intro n hn
  obtain ⟨i,rfl|rfl|rfl⟩ : ∃ i, n=6 ∨ n=2*i+7 ∨ n=2*i+8 := ⟨(n-7)/2,by omega⟩
  · norm_num [a,column,Nat.choose]
  all_goals
    simp (disch := omega) [a,column,add_assoc,Nat.mul_add_div, Nat.cast_choose,
      show ∀ k, 4+(2*i+k)=2*i+(k+4) by omega, Nat.sub_add_eq,
      show ∀ k, 2*i+k-i=i+k by omega,Nat.factorial_succ]
    field_simp
    ring
