import OMAReductions.R_oeis_a370115_R2_H1_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb74912043ce2329f3881289b7e88fd0ea7bb917/proofs/oeis-a370115.R2.H1.R1.H1.lean
-- Credit: @max-otc
-- Adapted the arithmetic lemmas for 301 through 600.
-- Extended to 601 through 1200 (same five-prime digit formula; no exceptional rows).

open OMA.S_oeis_a370115 Finset

private lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 7)

private lemma nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 11)

private lemma expAux_zero : ∀ fuel i, expAux fuel i 0 = 1 := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    simp [expAux, ih]

private def primExpFast (m : ℕ) : ℕ :=
  2 ^ (m % 2) * 3 ^ ((m / 2) % 3) * 5 ^ ((m / 6) % 5) *
    7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11)

private lemma primExpFast_pos (m : ℕ) : 0 < primExpFast m := by
  unfold primExpFast
  positivity

private lemma primExp_eq_fast {m : ℕ} (hm0 : 0 < m) (hm600 : m ≤ 1200) :
    primExp m = primExpFast m := by
  unfold primExp primExpFast
  by_cases hm5 : 5 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    simp only [expAux, Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, nth_prime_three, nth_prime_four]
    have hdiv6 : (k + 5) / 2 / 3 = (k + 5) / 6 := by omega
    have hdiv30 : (k + 5) / 2 / 3 / 5 = (k + 5) / 30 := by omega
    have hdiv210 : (k + 5) / 2 / 3 / 5 / 7 = (k + 5) / 210 := by omega
    have hdiv0 : (k + 5) / 2 / 3 / 5 / 7 / 11 = 0 := by omega
    rw [hdiv0, expAux_zero, mul_one, hdiv210, hdiv30, hdiv6]
    ring
  · interval_cases m <;>
      simp [expAux, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five]

private lemma arithDeriv_ge_two_mul_div {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hsq : p * p ∣ n) : 2 * (n / p) ≤ arithDeriv n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_left p p) hsq, hn⟩
  have hfac : 2 ≤ n.factorization p := by
    rw [← sq] at hsq
    exact (hp.pow_dvd_iff_le_factorization hn).mp hsq
  have hterm : n / p * n.factorization p ≤ arithDeriv n :=
    Finset.single_le_sum (f := fun q => n / q * n.factorization q)
      (fun _ _ => Nat.zero_le _) hmem
  have hmul : 2 * (n / p) ≤ n / p * n.factorization p := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ hfac
  exact le_trans hmul hterm

private lemma arithDeriv_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  unfold arithDeriv
  rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos, hp.factorization_self, mul_one]

private lemma arithDeriv_prime_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p * p) = 2 * p := by
  unfold arithDeriv
  rw [← sq, Nat.primeFactors_pow p (by decide : 2 ≠ 0), hp.primeFactors, Finset.sum_singleton]
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, sq, Nat.mul_div_cancel_left p hp.pos]
  ring

private lemma arithDeriv_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    arithDeriv (a * b) = arithDeriv a * b + a * arithDeriv b := by
  unfold arithDeriv
  rw [hcop.primeFactors_mul]
  have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.sum_union hdisj, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro q hq
    have hq_dvd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    have hq_not : q ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hq
    have hfb : b.factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [← Nat.support_factorization] at hq_not)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hfb, add_zero,
      Nat.mul_div_right_comm hq_dvd]
    ring
  · apply Finset.sum_congr rfl
    intro q hq
    have hq_dvd : q ∣ b := Nat.dvd_of_mem_primeFactors hq
    have hq_not : q ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hq
    have hfa : a.factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [← Nat.support_factorization] at hq_not)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hfa, zero_add,
      Nat.mul_div_assoc a hq_dvd]
    ring


-- Checking divisibility first lets us cover composite divisors too.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem bound_table :
    (List.range 1201).all (fun d =>
      decide (d ≤ 600) || (List.range (d+1)).all (fun p =>
        d % p != 0 || decide (p < 2) ||
        decide (d < 2 * (Nat.lcm (p*p) (primExpFast d) / p)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a370115_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro d p lo hi hd hp dvd
  rw [primExp_eq_fast hd hi]
  have row := List.all_eq_true.mp bound_table d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.not_le.mpr lo, false_or] at row
  have le := Nat.le_of_dvd hd dvd
  have col := List.all_eq_true.mp row p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.mod_eq_zero_of_dvd dvd,
    bne_iff_ne, ne_eq, not_true_eq_false, Nat.not_lt.mpr hp.two_le, false_or] at col
  have nz := Nat.lcm_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) (primExpFast_pos d).ne'
  have lb := arithDeriv_ge_two_mul_div nz hp (Nat.dvd_lcm_left (p*p) (primExpFast d))
  exact ne_of_gt (lt_of_lt_of_le col lb)
