import OMAReductions.R_oeis_a338566_c2_R1

/-!
# Composite gap products in A338566 (`R1.H1`)

For an odd prime `p >= 3`, with `q = nextPrime p` and `r = nextPrime q`, both `r - p` and `r - q`
are positive even integers, hence at least `2`. When `(r - p) * (r - q) < r`, we have
`(p * q) % r = (r - p) * (r - q)`, which is a product of two integers at least `2` and therefore
composite.
-/

open OMA.S_oeis_a338566_c2 OMA.R_oeis_a338566_c2_R1

theorem OMA.solution : OMA.R_oeis_a338566_c2_R1.H1 := by
  intro p hp hp3 hlt
  rw [mul_mod_nextPrime_eq, Nat.mod_eq_of_lt hlt]
  have hq := nextPrime_spec p
  have hr := nextPrime_spec (nextPrime p)
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : nextPrime p % 2 = 1 := hq.2.eq_two_or_odd.resolve_left (by omega)
  have hr_odd : nextPrime (nextPrime p) % 2 = 1 := hr.2.eq_two_or_odd.resolve_left (by omega)
  have hd1 : 2 ≤ nextPrime (nextPrime p) - p := by omega
  have hd2 : 2 ≤ nextPrime (nextPrime p) - nextPrime p := by omega
  exact Nat.not_prime_mul (by omega) (by omega)
