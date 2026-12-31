import OMAStatements.S_oeis_a088982

-- Shortening of the proof by @caa1982. The two outer indices are odd primes,
-- so the next index after the smaller one lies strictly between them.
open Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a088982.main := by
  intro x hx
  have hsm := nth_strictMono (p := Nat.Prime) infinite_setOfPred_prime
  have h2 := hsm (show 0 < x - 1 by omega)
  have hab := hsm (show x - 1 < x by omega)
  have := (prime_nth_prime (x - 1)).eq_two_or_odd
  have := (prime_nth_prime x).eq_two_or_odd
  rw [nth_prime_zero_eq_two] at h2
  simp only [OMA.S_oeis_a088982.prime, Nat.add_sub_cancel]
  refine ⟨_, prime_nth_prime (nth Nat.Prime (x - 1)), hsm ?_, hsm ?_⟩ <;> omega
