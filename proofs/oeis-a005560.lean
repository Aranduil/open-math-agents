import OMAStatements.S_oeis_a005560
import Mathlib

open OMA.S_oeis_a005560 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005560.main := by
  intro n hn
  obtain ⟨i,rfl|rfl|rfl⟩ : ∃ i, n=4 ∨ n=2*i+5 ∨ n=2*i+6 := ⟨(n-5)/2,by omega⟩
  · norm_num [a,column,Nat.choose]
  all_goals
    simp (disch := omega) [a,column,add_assoc,Nat.mul_add_div, Nat.cast_choose,
      show ∀ k, 2+(2*i+k)=2*i+(k+2) by omega, Nat.sub_add_eq,
      show ∀ k, 2*i+k-i=i+k by omega,Nat.factorial_succ]
    field_simp
    ring
