import OMAReductions.R_oeis_a332018_c2_R1

/-!
# Eventual periodicity of A332018 for `1 <= n <= 50` (`R1.H2`)

Every positive integer `n <= 50` reaches the fixed point `1` (`a 1 = 1`) in at most seven steps.
The `2`-adic and `3`-adic valuations are computed from the list of prime factors.
-/

section

open OMA.S_oeis_a332018_c2

private lemma removeTwoThree_eq (n : ℕ) : removeTwoThree n =
    n / (2 ^ n.primeFactorsList.count 2 * 3 ^ n.primeFactorsList.count 3) := by
  simp [removeTwoThree, Nat.primeFactorsList_count_eq, Nat.factorization_def, Nat.prime_two,
    Nat.prime_three]

theorem OMA.solution : OMA.R_oeis_a332018_c2_R1.H2 := by
  intro n hn hle
  refine ⟨7, 1, one_pos, ?_⟩
  interval_cases n <;> simp [a, removeTwoThree_eq, Function.iterate_succ_apply]

end
