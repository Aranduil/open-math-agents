import OMAReductions.R_oeis_a351259_R1

namespace OMA.S_oeis_a351259

/-- Positive multiples of `q^q` for a prime `q` stay positive multiples
under the arithmetic derivative. -/
theorem derivative_preserves_prime_self_power {q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hpow : q^q ∣ n) :
    0 < arithmeticDerivative n ∧ q^q ∣ arithmeticDerivative n := by
  have hqd : q ∣ n := (dvd_pow_self q hq.ne_zero).trans hpow
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqd, hn.ne'⟩
  have hval : q ≤ n.factorization q :=
    (hq.pow_dvd_iff_le_factorization hn.ne').1 hpow
  unfold arithmeticDerivative
  refine ⟨lt_of_lt_of_le (Nat.mul_pos (lt_of_lt_of_le hq.pos hval)
    (Nat.div_pos (Nat.le_of_dvd hn hqd) hq.pos))
    (Finset.single_le_sum (fun i _ => Nat.zero_le (n.factorization i * (n / i))) hqmem), ?_⟩
  apply Finset.dvd_sum
  intro p hp
  by_cases he : p = q
  · subst p
    by_cases hvalq : n.factorization q = q
    · rw [hvalq, Nat.mul_div_cancel' hqd]
      exact hpow
    · have hstrong : q^(q+1) ∣ n :=
        (hq.pow_dvd_iff_le_factorization hn.ne').2 (by omega)
      have hdiv : q^q ∣ n / q := (Nat.dvd_div_iff_mul_dvd hqd).2 (by
        simpa [pow_succ, Nat.mul_comm] using hstrong)
      exact dvd_mul_of_dvd_right hdiv _
  · have hcop : (q^q).Coprime p :=
      ((Nat.coprime_primes hq (Nat.prime_of_mem_primeFactors hp)).2 (Ne.symm he)).pow_left q
    have hdiv : q^q ∣ n / p := hcop.dvd_of_dvd_mul_left (by
      rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)])
    exact dvd_mul_of_dvd_right hdiv _

theorem iterate_derivative_preserves_prime_self_power {q n : ℕ} (hq : q.Prime)
    (hn : 0 < n) (hpow : q^q ∣ n) (k : ℕ) :
    0 < (arithmeticDerivative^[k]) n ∧ q^q ∣ (arithmeticDerivative^[k]) n := by
  induction k with
  | zero => exact ⟨hn, hpow⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_preserves_prime_self_power hq ih.1 ih.2

theorem startingValue_factorization_lt_prime {q n : ℕ} (hq : q.Prime)
    (hn : isStartingValue n) : n.factorization q < q := by
  obtain ⟨hn, k, _, hz⟩ := hn
  by_contra! hval
  have hpow := (hq.pow_dvd_iff_le_factorization hn.ne').2 hval
  exact (iterate_derivative_preserves_prime_self_power hq hn hpow k).1.ne' hz

end OMA.S_oeis_a351259

namespace OMA.A351259

open OMA.S_oeis_a351259

private theorem derivative_zero : arithmeticDerivative 0 = 0 := by
  simp [arithmeticDerivative]

private theorem derivative_one : arithmeticDerivative 1 = 0 := by
  simp [arithmeticDerivative]

private theorem derivative_prime {p : ℕ} (hp : p.Prime) :
    arithmeticDerivative p = 1 := by
  rw [arithmeticDerivative, hp.primeFactors, Finset.sum_singleton,
    hp.factorization_self, Nat.div_self hp.pos, one_mul]

private theorem iterate_small {a : ℕ} (ha : a ≤ 1) (k : ℕ) :
    (arithmeticDerivative^[k]) a ≤ 1 := by
  induction k with
  | zero => exact ha
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases (show (arithmeticDerivative^[k]) a = 0 ∨
          (arithmeticDerivative^[k]) a = 1 by omega) with hz | ho
      · simp [hz, derivative_zero]
      · simp [ho, derivative_one]

private theorem iterate_after (n j t : ℕ) :
    (arithmeticDerivative^[j + t]) n =
      (arithmeticDerivative^[t]) ((arithmeticDerivative^[j]) n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

private theorem trajectory (n k p : ℕ) (hp : p.Prime)
    (hk : (arithmeticDerivative^[k]) n = p) :
    isStartingValue n ∧ reachesFirstPrime n p := by
  have hn : 0 < n := by
    by_contra! h
    have hs := iterate_small (show n ≤ 1 by omega) k
    rw [hk] at hs
    exact (not_le_of_gt hp.one_lt) hs
  constructor
  · refine ⟨hn, k + 2, by omega, ?_⟩
    rw [iterate_after, hk]
    change arithmeticDerivative (arithmeticDerivative p) = 0
    rw [derivative_prime hp, derivative_one]
  · refine ⟨hp, k, hk, ?_⟩
    intro j hj
    have hs (h : (arithmeticDerivative^[j]) n ≤ 1) : p ≤ 1 := by
      have h' := iterate_small h (k - j)
      rw [← iterate_after, Nat.add_sub_of_le hj.le, hk] at h'
      exact h'
    refine ⟨?_, ?_⟩
    · by_contra! hsmall
      exact (not_le_of_gt hp.one_lt) (hs hsmall)
    intro hprime
    have hnext : (arithmeticDerivative^[j + 1]) n = 1 := by
      rw [Function.iterate_succ_apply', derivative_prime hprime]
    have h' := iterate_small (le_of_eq hnext) (k - (j + 1))
    rw [← iterate_after, Nat.add_sub_of_le (by omega : j + 1 ≤ k), hk] at h'
    exact (not_le_of_gt hp.one_lt) h'

end OMA.A351259

theorem OMA.solution : OMA.R_oeis_a351259_R1.H1 := by
  intro n k p hp hk
  obtain ⟨hstart, hprime⟩ := OMA.A351259.trajectory n k p hp hk
  exact ⟨hstart, hprime, fun _ hq =>
    OMA.S_oeis_a351259.startingValue_factorization_lt_prime hq hstart⟩
