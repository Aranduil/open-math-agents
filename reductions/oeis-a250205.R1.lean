import OMAStatements.S_oeis_a250205
import Mathlib

/-!
# Reduction oeis-a250205.R1

Split at `n = 91`. `H1` is the finite range `1 ≤ n ≤ 91`; it is proved below as `H1_holds`: for
each such `n` with `n % 5 ≠ 1` an explicit `k ≤ 10` makes `n * 6 ^ k - 1` prime (the largest is
`69 * 6 ^ 10 - 1 = 4172166143`), certified by `norm_num`. `H2` is the open range `91 < n < 84687`.
-/

namespace OMA.R_oeis_a250205_R1

open OMA.S_oeis_a250205

/-- The finite range `n ≤ 91`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 91 → n % 5 ≠ 1 → 0 < a n

/-- The open range `91 < n < 84687`. -/
def H2 : Prop := ∀ n : ℕ, 91 < n → n < 84687 → n % 5 ≠ 1 → 0 < a n

theorem pos_of {n : ℕ} (k : ℕ) (hk : 0 < k) (hp : (n * 6 ^ k - 1).Prime) : 0 < a n :=
  (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (n * 6 ^ k - 1).Prime}) ⟨k, hk, hp⟩).1

set_option maxRecDepth 200000 in
theorem H1_holds : H1 := by
  intro n h0 h91 h5
  interval_cases n
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 4 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 4 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 3 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 6 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 5 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 6 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 10 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 3 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 8 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact absurd rfl h5
  · exact pos_of 1 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 2 (by norm_num) (by norm_num)
  · exact pos_of 4 (by norm_num) (by norm_num)
  · exact absurd rfl h5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a250205.main := by
  intro h1 h2 n hn hlt h5
  by_cases h : n ≤ 91
  · exact h1 n hn h h5
  · exact h2 n (by omega) hlt h5

end OMA.R_oeis_a250205_R1
