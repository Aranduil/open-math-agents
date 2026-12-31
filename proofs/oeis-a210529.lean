import OMAStatements.S_oeis_a210529
import Mathlib

open OMA.S_oeis_a210529 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a210529.main := fun n _ => by
  classical
  let p := primeAt n
  have P := prime_nth_prime (n-1)
  have ⟨q, hq, Q, he⟩ := forall_exists_prime_gt_and_modEq p (factorial_ne_zero (p - 1))
    (P.coprime_factorial_of_lt (Nat.pred_lt P.ne_zero))
  exact ⟨_, (show (Candidates p).Nonempty from ⟨q, Or.inr Q, hq.ne', fun r R hr =>
    (he.of_dvd (dvd_factorial R.pos (by have := Nat.le_self_pow (by decide : 2 ≠ 0) r; omega))).pow 2⟩).isLeast_natFind⟩
