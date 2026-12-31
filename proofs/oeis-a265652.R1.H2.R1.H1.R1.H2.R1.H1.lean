import OMAReductions.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1

-- Adapted from merged sibling proofs/oeis-a265652.R1.H2.R1.H1.R1.H1.lean by @MonMothma1ABY.

namespace PrimePairWindow2

private def P101 : ℕ := 232862364358497360900063316880507363070

private lemma prime_of_gcd {p : ℕ} (lo : 102 < p) (hi : p < 103 * 103)
    (test : p.gcd P101 = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩
  intro d hd hds hdvd
  have hs : Nat.sqrt p < 103 := Nat.sqrt_lt.2 hi
  have hd_le : d ≤ 102 := by omega
  have hfac : ∀ k ≤ 102, 2 ≤ k → ¬ (k.Coprime P101) := by decide +kernel
  have hcop : d.Coprime P101 := by
    refine Nat.coprime_of_dvd (fun q hqp hqd hqP => ?_)
    have hqp_dvd : q ∣ p := dvd_trans hqd hdvd
    have h1 : q ∣ p.gcd P101 := Nat.dvd_gcd hqp_dvd hqP
    rw [test] at h1
    exact hqp.not_dvd_one h1
  exact hfac d hd_le hd hcop

private lemma sum_prime {p : ℕ} (hp : p.Prime) :
    (∑ a ∈ p.divisors, a) = p + 1 := by
  simp [hp.divisors, hp.ne_one.symm, add_comm]

private def small : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 109, 127, 139, 157, 173]

private lemma small_primes : ∀ q ∈ small, Nat.Prime q ∧ q ≤ 173 := by decide +kernel

private lemma all_window :
    ∀ i : Fin 2623, small.any (fun q => Nat.beq ((5246 + 2 * i.val - q).gcd P101) 1) = true := by
  decide +kernel

lemma pair {m : ℕ} (lo : 5246 < m) (hi : m ≤ 10492) (odd : m % 2 = 1) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ p ∧ p.Coprime q ∧
      (∑ a ∈ p.divisors, a) + (∑ a ∈ q.divisors, a) = m + 1 := by
  obtain ⟨q, hq, test⟩ := List.any_eq_true.mp (all_window ⟨(m - 5247) / 2, by omega⟩)
  obtain ⟨pq, le⟩ := small_primes q hq
  let p := 5246 + 2 * ((m - 5247) / 2) - q
  have pp : p.Prime := prime_of_gcd (by unfold p; omega) (by unfold p; omega)
    (Nat.eq_of_beq_eq_true test)
  have lt : q < p := by unfold p; omega
  refine ⟨p, q, pq.pos, lt.le, (Nat.coprime_primes pp pq).2 lt.ne', ?_⟩
  rw [sum_prime pp, sum_prime pq]
  unfold p
  omega

end PrimePairWindow2

theorem OMA.solution : OMA.R_oeis_a265652_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi odd no_pair
  exact (no_pair (PrimePairWindow2.pair lo hi odd)).elim
