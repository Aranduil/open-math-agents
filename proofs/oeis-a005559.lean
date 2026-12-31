import OMAStatements.S_oeis_a005559
import Mathlib

open OMA.S_oeis_a005559

/-! Split `n` by parity, expand the binomial coefficients of the formula into factorials,
reduce them all to `(2 i)!` and `i!`, and clear denominators. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a005559.main := by
  intro n hn
  obtain ⟨i,rfl|rfl|rfl⟩ : ∃ i, n=3 ∨ n=2*i+4 ∨ n=2*i+5 := ⟨(n-4)/2,by omega⟩
  all_goals
    simp (disch := omega) [a, add_assoc, Nat.mul_add_div, Nat.cast_choose, Nat.factorial_succ,
      Nat.sub_add_eq, show ∀ i k, 2 * i + k - i = i + k by omega]
    field_simp
    ring
