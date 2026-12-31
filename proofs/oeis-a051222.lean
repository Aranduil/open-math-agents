import OMAStatements.S_oeis_a051222

-- b = 4: the denominator of B_4 = -1/30 is 30, yet the right side holds, since q^4 = 1 mod 12 for primes q >= 5
-- and r = (p + q^4) / 2 prime forces r = 1 or 5 mod 6, so p = 2r - q^4 = 1 or 9 mod 12, and 9 would mean p = 3.
open OMA.S_oeis_a051222 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a051222.main) := fun h => by
  have h := (h 4).2 fun p q u v x y w => by
    have := u.eq_one_or_self_of_dvd 3
    have := v.eq_one_or_self_of_dvd 2; have := v.eq_one_or_self_of_dvd 3
    have := w.eq_one_or_self_of_dvd 2; have := w.eq_one_or_self_of_dvd 3
    have : q^4 % 12 = 1 := by
      rcases (by omega : q % 12 = 1 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 11) with h|h|h|h <;> simp [Nat.pow_mod, h]
    have : q ≤ q ^ 4 := Nat.le_pow (by lia)
    have : (p + q^4) / 2 % 6 = 1 ∨ (p + q^4) / 2 % 6 = 5 := by omega
    omega
  norm_num [bernoulli_eq_bernoulli'_of_ne_one (by lia : 4 ≠ 1), bernoulli'_four] at h
