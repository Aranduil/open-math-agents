import OMAStatements.S_oeis_a061243
import Mathlib

open OMA.S_oeis_a061243 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a061243.main := by
  intro n _
  have h (r : ℕ) : (∏ i ∈ Icc 1 r, (n + i)) ≡ r.factorial [MOD n] := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [prod_Icc_succ_top (by omega), Nat.factorial_succ, mul_comm (r + 1)]
      exact ih.mul (Nat.add_mod_left n _)
  simp_rw [a, kempner, (h _).dvd_iff dvd_rfl]
