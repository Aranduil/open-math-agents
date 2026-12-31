import OMAReductions.R_oeis_a347391_R1_H2_R1_H1_R1

/-
Source: https://oeis.org/A347391

Removing the prescribed powers of 5 and 29 leaves the equation
  88009573 σ(d) = 85887453 A003961(d).
Every prime divisor of d is at least 127. The prime on the left
forces the preceding prime 88009567 into d. Its exponent e is even,
lies between 6 and 362424, and avoids four residue classes.

Remove that power as well. Its divisor sum is coprime to the remaining
coefficient on the right. In particular 88009567 is a quadratic
nonresidue modulo 88009573, so the latter prime cannot divide the
divisor sum of an even power of the former.

The remaining bound concerns only those shifted prime powers that
must draw factors from several divisor sums. The general finiteness
theorem in H1 allows any number of other primes.

The auxiliary estimates on the divisor sum and prime shift are due to
@pRizz, building on the Doudna tree lemmas of @Air-crypto.
-/

namespace OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a347391 OMA.R_oeis_a347391_R1
open ArithmeticFunction Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L15-L26 (via LTS Wiki)
private theorem geom_succ_le (p e : ℕ) :
    (∑ i ∈ range (e + 1 + 1), p ^ i) ≤ (p + 1) * (∑ i ∈ range (e + 1), p ^ i) := by
  let s := ∑ i ∈ range (e + 1), p ^ i
  have hs : 1 ≤ s := by
    simpa [s] using (single_le_sum (f := fun i : ℕ => p ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.succ_pos e) : 0 ∈ range (e + 1)))
  calc
    (∑ i ∈ range (e + 1 + 1), p ^ i) = p * s + 1 := by
      rw [sum_range_succ', mul_sum]
      simp [pow_succ']
    _ ≤ p * s + s := Nat.add_le_add_left hs _
    _ = (p + 1) * s := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L28-L33 (via LTS Wiki)
theorem geom_le_shifted_pow (p e : ℕ) :
    (∑ i ∈ range (e + 1), p ^ i) ≤ (p + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    exact (geom_succ_le p e).trans ((Nat.mul_le_mul_left _ ih).trans_eq (pow_succ' _ _).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L35-L40 (via LTS Wiki)
theorem sigma_le_shift {m : ℕ} (hm : m ≠ 0) : sigma 1 m ≤ A003961 m := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm, shift_prod]
  refine prod_le_prod' fun p hp => ?_
  simp only [Nat.mul_one]
  exact (geom_le_shifted_pow p _).trans
    (Nat.pow_le_pow_left (lt_nextPrime (Nat.prime_of_mem_primeFactors hp)) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L75-L79 (via LTS Wiki)
private theorem primeShift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  unfold A003961
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L81-L85 (via LTS Wiki)
theorem primeShift_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    A003961 (p^e) = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^e := by
  unfold A003961
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L96-L98 (via LTS Wiki)
private theorem next_thirty_one : Nat.nth Nat.Prime (Nat.count Nat.Prime 29 + 1) = 31 := by
  have hc : Nat.count Nat.Prime 29 + 1 = Nat.count Nat.Prime 31 := by decide
  rw [hc, Nat.nth_count (by decide : Nat.Prime 31)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L166-L173 (via LTS Wiki)
private theorem shift_is_odd (m : ℕ) : ¬2 ∣ A003961 m := by
  rw [shift_prod]
  intro h
  obtain ⟨q, hq, hdiv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hnext := lt_nextPrime hqprime
  have htwo := hqprime.two_le
  rcases (Nat.dvd_prime (nextPrime_prime q)).mp (Nat.prime_two.dvd_of_dvd_pow hdiv) with h | h <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L175-L183 (via LTS Wiki)
private theorem sigma_mod_two_prime_pow {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (a : ℕ) :
    sigma 1 (p^a) % 2 = (a+1) % 2 := by
  rw [sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, ho, one_pow]
    simp [Nat.add_mod]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L185-L191 (via LTS Wiki)
theorem sigma_power_dvd {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 (p ^ m.factorization p) ∣ sigma 1 m := by
  have hs : sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)]
  rw [hs]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L193-L197 (via LTS Wiki)
private theorem even_exponent_of_odd_sigma {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (ho : p % 2 = 1) (hs : ¬2 ∣ sigma 1 m) : Even (m.factorization p) := by
  have hc : ¬2 ∣ sigma 1 (p ^ m.factorization p) := fun h => hs (h.trans (sigma_power_dvd hm hp))
  rw [Nat.dvd_iff_mod_eq_zero, sigma_mod_two_prime_pow hp ho] at hc
  exact Nat.even_iff.mpr (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L199-L217 (via LTS Wiki)
theorem local_ratio_bound {m p C M : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hratio : M * sigma 1 m = C * A003961 m) :
    C * (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^m.factorization p ≤
      M * sigma 1 (p ^ m.factorization p) := by
  let core := ordCompl[p] m
  let x := p^m.factorization p
  have hcore : core ≠ 0 := (Nat.ordCompl_pos p hm).ne'
  have hx : x ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hs : sigma 1 m = sigma 1 x * sigma 1 core := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)]
  have ht : A003961 m = A003961 x * A003961 core := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [primeShift_mul hx hcore]
  rw [hs, ht, ← mul_assoc, ← mul_assoc] at hratio
  have hle := hratio.symm.le.trans (Nat.mul_le_mul_left _ (sigma_le_shift hcore))
  have hc := Nat.le_of_mul_le_mul_right hle (shift_pos core)
  rwa [show A003961 x = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^m.factorization p
    from primeShift_prime_pow hp _] at hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L219-L233 (via LTS Wiki)
private theorem ratio_obstruction {p r C M b a : ℕ} (hp : p.Prime) (hr : p+1 ≤ r) (hb : b ≤ a)
    (hbad : M * sigma 1 (p^b) < C * r^b) : M * sigma 1 (p^a) < C * r^a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction k with
  | zero => simpa using hbad
  | succ k ih =>
    have hstep : sigma 1 (p^(b+k+1)) ≤ r * sigma 1 (p^(b+k)) := by
      simp only [sigma_apply_prime_pow hp, Nat.mul_one]
      exact (geom_succ_le p (b+k)).trans (Nat.mul_le_mul_right _ hr)
    calc
      M * sigma 1 (p^(b+(k+1))) ≤ M * (r * sigma 1 (p^(b+k))) := Nat.mul_le_mul_left _ hstep
      _ = r * (M * sigma 1 (p^(b+k))) := by ring
      _ < r * (C * r^(b+k)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = C * r^(b+(k+1)) := by rw [← Nat.add_assoc, pow_succ']; ring

theorem split_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) ∧
    A003961 m = A003961 (p ^ m.factorization p) * A003961 (ordCompl[p] m) := by
  constructor
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact primeShift_mul (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos p hm).ne'

theorem prime_gap {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    p + 2 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
  have hlt := lt_nextPrime hp
  have hp2 := hp.two_le
  have hnext := (nextPrime_prime p).odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at ho hnext
  omega

set_option maxHeartbeats 1200000 in
private theorem input_prime : Nat.Prime 88009573 := by norm_num

set_option maxHeartbeats 1200000 in
private theorem predecessor_prime : Nat.Prime 88009567 := by norm_num

private theorem consecutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hgap : ∀ x : ℕ, p < x → x < q → ¬ x.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have hle := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (show Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q from
      Nat.count_strict_mono hp hlt)
  rw [Nat.nth_count hq] at hle
  exact le_antisymm hle (le_of_not_gt (fun e => hgap _ (lt_nextPrime hp) e (nextPrime_prime p)))

private theorem successor_of_277 : Nat.nth Nat.Prime (Nat.count Nat.Prime 277 + 1) = 281 := by
  apply consecutive (by norm_num) (by norm_num) (by decide)
  intro x hx hx'
  interval_cases x <;> norm_num

private theorem successor_of_large : Nat.nth Nat.Prime (Nat.count Nat.Prime 88009567 + 1) = 88009573 := by
  apply consecutive predecessor_prime input_prime (by decide)
  intro x hx hx'
  interval_cases x <;> norm_num

private theorem next_seven : Nat.nth Nat.Prime (Nat.count Nat.Prime 5 + 1) = 7 := by
  rw [show Nat.count Nat.Prime 5 + 1 = Nat.count Nat.Prime 7 by decide,
    Nat.nth_count (by decide : Nat.Prime 7)]

theorem residual {m : ℕ} (ho : Odd m) (h5 : m.factorization 5 = 2)
    (h29 : m.factorization 29 = 6) (h : 7 * sigma 1 m = 3 * A003961 m) :
    ∃ d : ℕ, Odd d ∧ 88009573 * sigma 1 d = 85887453 * A003961 d ∧
      5^2 * 29^6 * d = m := by
  have hm : m ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have p5 := Nat.prime_five
  have p29 : Nat.Prime 29 := by decide
  let t := ordCompl[5] m
  let d := ordCompl[29] t
  have ht : t ≠ 0 := (Nat.ordCompl_pos 5 hm).ne'
  have he : t.factorization 29 = 6 := by
    unfold t
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : (29 : ℕ) ≠ 5), h29]
  have hod : Odd d := (ho.of_dvd_nat (Nat.ordCompl_dvd m 5)).of_dvd_nat (Nat.ordCompl_dvd t 29)
  refine ⟨d, hod, ?_, ?_⟩
  · obtain ⟨hs₅, ht₅⟩ := split_prime hm p5
    obtain ⟨hs₂₉, ht₂₉⟩ := split_prime ht p29
    rw [hs₅, ht₅, hs₂₉, ht₂₉] at h
    change 7 * (sigma 1 (5 ^ m.factorization 5) *
      (sigma 1 (29 ^ t.factorization 29) * sigma 1 d)) =
      3 * (A003961 (5 ^ m.factorization 5) * (A003961 (29 ^ t.factorization 29) * A003961 d)) at h
    rw [h5, he, primeShift_prime_pow p5, primeShift_prime_pow p29, next_seven,
      next_thirty_one, sigma_apply_prime_pow p5, sigma_apply_prime_pow p29] at h
    norm_num [sum_range_succ] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1519)
    simp only [← mul_assoc] at h ⊢
    exact h
  · have h₁ : 5 ^ m.factorization 5 * t = m := Nat.ordProj_mul_ordCompl_eq_self m 5
    have h₂ : 29 ^ t.factorization 29 * d = t := Nat.ordProj_mul_ordCompl_eq_self t 29
    rw [mul_assoc, ← he, h₂, ← h5, h₁]

private theorem local_obstruction {p e r : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hr : p + 1 ≤ r) (h : 85887453 * r ^ e ≤ 88009573 * sigma 1 (p ^ e)) :
    85887453 * r ^ 2 ≤ 88009573 * (p ^ 2 + p + 1) := by
  have hs : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_apply_prime_pow hp]
    norm_num [sum_range_succ]
    ring
  rw [← hs]
  exact le_of_not_gt fun hbad => (not_lt_of_ge h) (ratio_obstruction hp hr he hbad)

private theorem upper_quadratic {p : ℕ} (hp : p.Prime)
    (h : 85887453 * (p + 2) ^ 2 ≤ 88009573 * (p ^ 2 + p + 1)) : 127 ≤ p := by
  have h122 : 122 ≤ p := by
    by_contra! hlt
    nlinarith only [h, hlt, Nat.mul_le_mul_left p (show p ≤ 121 by omega)]
  by_contra! hlt
  interval_cases p <;> norm_num at hp

private theorem odd_sigma {d : ℕ} (h : 88009573 * sigma 1 d = 85887453 * A003961 d) :
    ¬ 2 ∣ sigma 1 d := by
  intro h2
  have hh : 2 ∣ 85887453 * A003961 d := by
    rw [← h]
    exact dvd_mul_of_dvd_right h2 _
  exact shift_is_odd d ((Nat.prime_two.dvd_mul.mp hh).resolve_left (by decide))

private theorem even_ge_two {e : ℕ} (hp : 0 < e) (he : Even e) : 2 ≤ e := by
  rw [Nat.even_iff] at he
  omega

private theorem small_gap {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (bound : 85887453 * (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ 2 ≤
      88009573 * (p^2 + p + 1)) : 127 ≤ p ∧ p ≠ 277 := by
  refine ⟨upper_quadratic hp ?_, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prime_gap hp ho) _)).trans bound
  · intro eq
    rw [eq, successor_of_277] at bound
    exact (by decide : ¬ 85887453 * 281 ^ 2 ≤ 88009573 * (277 ^ 2 + 277 + 1)) bound

theorem residual_prime {d : ℕ} (ho : Odd d)
    (h : 88009573 * sigma 1 d = 85887453 * A003961 d) {p : ℕ} (hp : p ∈ d.primeFactors) :
    127 ≤ p ∧ Even (d.factorization p) ∧ p ≠ 277 := by
  obtain ⟨hprime, hdvd, hd⟩ := Nat.mem_primeFactors.mp hp
  have hopen := ho.of_dvd_nat hdvd
  have he := even_exponent_of_odd_sigma hd hprime (Nat.odd_iff.mp hopen) (odd_sigma h)
  have he2 := even_ge_two (hprime.factorization_pos_of_dvd hd hdvd) he
  have hr := local_ratio_bound (C := 85887453) (M := 88009573) hd hprime h
  have bound := local_obstruction hprime he2 (lt_nextPrime hprime) hr
  exact ⟨(small_gap hprime hopen bound).1, he, (small_gap hprime hopen bound).2⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L100-L114 (via LTS Wiki)
private theorem shiftPrime_dvd_iff {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ∣ A003961 m ↔ p ∣ m := by
  let r := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
  refine ⟨?_, shift_prime_dvd hm hp⟩
  change r ∣ A003961 m → p ∣ m
  rw [shift_prod]
  intro h
  obtain ⟨q, hq, hd⟩ := ((nextPrime_prime p).prime.dvd_finsetProd_iff _).mp h
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hdiv := (nextPrime_prime p).dvd_of_dvd_pow hd
  have he := (Nat.prime_dvd_prime_iff_eq (nextPrime_prime p) (nextPrime_prime q)).mp hdiv
  have hec := Nat.nth_injective Nat.infinite_setOfPred_prime he
  have hqcount : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by omega
  have heq := (Nat.nth_count hp).symm.trans (hqcount ▸ Nat.nth_count hqprime)
  exact heq ▸ Nat.dvd_of_mem_primeFactors hq

private theorem forced_large {d : ℕ} (hd : d ≠ 0)
    (h : 88009573 * sigma 1 d = 85887453 * A003961 d) :
    88009567 ∈ d.primeFactors := by
  have hdv : 88009573 ∣ 85887453 * A003961 d := by
    rw [← h]
    exact dvd_mul_right _ _
  have hdv' := (input_prime.dvd_mul.mp hdv).resolve_left (by decide)
  rw [← successor_of_large] at hdv'
  exact Nat.mem_primeFactors.mpr
    ⟨predecessor_prime, (shiftPrime_dvd_iff hd predecessor_prime).mp hdv', hd⟩

private theorem prohibited_sigma {d q : ℕ} (ho : Odd d)
    (h : 88009573 * sigma 1 d = 85887453 * A003961 d)
    (hq : q.Prime) (hM : ¬ q ∣ 85887453) (hsmall : q ≤ 127 ∨ q = 281) :
    ¬ q ∣ sigma 1 d := by
  intro hdiv
  have hv : q ∣ 85887453 * A003961 d := by
    rw [← h]
    exact dvd_mul_of_dvd_right hdiv _
  have ht := (hq.dvd_mul.mp hv).resolve_left hM
  rcases hsmall with hs | rfl
  · rw [shift_prod] at ht
    obtain ⟨p, hp, hq'⟩ := (hq.prime.dvd_finsetProd_iff _).mp ht
    have he := (Nat.prime_dvd_prime_iff_eq hq (nextPrime_prime p)).mp
      (hq.dvd_of_dvd_pow hq')
    have hlt := lt_nextPrime (Nat.prime_of_mem_primeFactors hp)
    exact (not_lt_of_ge (hs.trans (residual_prime ho h hp).1)) (he.symm ▸ hlt)
  · have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
    rw [← successor_of_277] at ht
    have hp : Nat.Prime 277 := by norm_num
    have hp' := Nat.mem_primeFactors.mpr ⟨hp, (shiftPrime_dvd_iff hd hp).mp ht, hd⟩
    exact (residual_prime ho h hp').2.2 rfl

/-
If k divides e + 1, any prime dividing the geometric sum of length k
must also divide the sum of length e + 1. We use the moduli 7, 281,
53 and 107 to rule out k equal to 3, 5, 13 and 53 respectively.
-/
private theorem prohibited_order {d p q k : ℕ} (hd : d ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (h₁ : ¬ q ∣ p - 1)
    (hk : q ∣ p ^ k - 1) (hs : ¬ q ∣ sigma 1 d) : ¬ k ∣ d.factorization p + 1 := by
  intro hdiv
  apply hs
  refine dvd_trans ?_ (sigma_power_dvd hd hp)
  rw [sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  have hmul : q ∣ (∑ i ∈ range (d.factorization p + 1), p ^ i) * (p - 1) := by
    rw [geom_sum_mul_of_one_le hp.one_lt.le]
    exact hk.trans (Nat.pow_sub_one_dvd_pow_sub_one p hdiv)
  exact (hq.dvd_mul.mp hmul).resolve_right h₁

theorem large_orders {d : ℕ} (ho : Odd d)
    (h : 88009573 * sigma 1 d = 85887453 * A003961 d) :
    (¬ 3 ∣ d.factorization 88009567 + 1) ∧ (¬ 5 ∣ d.factorization 88009567 + 1) ∧
    (¬ 13 ∣ d.factorization 88009567 + 1) ∧ (¬ 53 ∣ d.factorization 88009567 + 1) := by
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact prohibited_order hd predecessor_prime (q := 7) (by decide) (by decide) (by decide)
      (prohibited_sigma ho h (by norm_num) (by decide) (by decide))
  · exact prohibited_order hd predecessor_prime (q := 281) (by norm_num) (by decide) (by decide)
      (prohibited_sigma ho h (by norm_num) (by decide) (by decide))
  · exact prohibited_order hd predecessor_prime (q := 53) (by decide) (by decide) (by decide)
      (prohibited_sigma ho h (by norm_num) (by decide) (by decide))
  · exact prohibited_order hd predecessor_prime (q := 107) (by decide) (by decide) (by decide)
      (prohibited_sigma ho h (by norm_num) (by decide) (by decide))

/-
The gap of six in this particular pair of consecutive primes yields
a useful linear bound for the exponent by Bernoulli's inequality.
-/
private theorem linear_bound (p e : ℕ) : (p + 6 * e) * p ^ e ≤ p * (p + 6) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      _ ≤ (p + 6 * e) * p ^ e * (p + 6) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (36 * e * p ^ e)]
      _ ≤ p * (p + 6) ^ e * (p + 6) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

private theorem sharp_bound {M C p e : ℕ} (hp : p.Prime)
    (hr : M * (p + 6) ^ e ≤ C * sigma 1 (p ^ e)) :
    M * (p - 1) * (p + 6 * e) ≤ C * p ^ 2 := by
  have hs : sigma 1 (p ^ e) * (p - 1) ≤ p ^ (e+1) := by
    rw [sigma_apply_prime_pow hp]
    simp only [Nat.mul_one, geom_sum_mul_of_one_le hp.one_lt.le]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos e)
  calc
    _ = M * (p - 1) * ((p + 6 * e) * p ^ e) := mul_assoc _ _ _
    _ ≤ M * (p - 1) * (p * (p + 6) ^ e) := Nat.mul_le_mul_left _ (linear_bound p e)
    _ = (M * (p + 6) ^ e) * ((p - 1) * p) := by ring
    _ ≤ C * sigma 1 (p ^ e) * ((p - 1) * p) := Nat.mul_le_mul_right _ hr
    _ = C * (sigma 1 (p ^ e) * (p - 1)) * p := by ring
    _ ≤ C * p ^ (e + 1) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = C * p ^ 2 * p ^ e := by ring

private theorem integer_bounds {e : ℕ} (he : Even e) (hpos : 0 < e)
    (h₃ : ¬ 3 ∣ e + 1) (h₅ : ¬ 5 ∣ e + 1)
    (h : 85887453 * (88009567 - 1) * (88009567 + 6 * e) ≤ 88009573 * 88009567 ^ 2) :
    6 ≤ e ∧ e ≤ 362424 := by
  rw [Nat.even_iff] at he
  constructor
  · by_contra! h6
    have : e = 2 ∨ e = 4 := by omega
    rcases this with rfl | rfl
    · exact h₃ (by decide)
    · exact h₅ (by decide)
  · norm_num at h
    omega

theorem large_bounds {d : ℕ} (ho : Odd d)
    (h : 88009573 * sigma 1 d = 85887453 * A003961 d) :
    6 ≤ d.factorization 88009567 ∧ d.factorization 88009567 ≤ 362424 := by
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  have hp := forced_large hd h
  have he := (residual_prime ho h hp).2.1
  have hpos := predecessor_prime.factorization_pos_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)
  have hr := local_ratio_bound hd predecessor_prime h
  rw [successor_of_large] at hr
  obtain ⟨h₃, h₅, _, _⟩ := large_orders ho h
  exact integer_bounds he hpos h₃ h₅ (sharp_bound predecessor_prime hr)

private theorem power_mod {q p e : ℕ} (hp : p.Prime) (hd : q ∣ sigma 1 (p ^ e)) :
    (p : ZMod q) ^ (e + 1) = 1 := by
  rw [sigma_apply_prime_pow hp] at hd
  simp only [Nat.mul_one] at hd
  have hv : q ∣ p ^ (e + 1) - 1 := by
    rw [← geom_sum_mul_of_one_le hp.one_lt.le]
    exact dvd_mul_of_dvd_left hd _
  rw [← Nat.cast_pow, show (1 : ZMod q) = ((1 : ℕ) : ZMod q) by simp,
    ZMod.natCast_eq_natCast_iff]
  exact ((Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_lt.le)).mpr hv).symm

private theorem no_large_divisor {e : ℕ} (he : Even e) :
    ¬ 88009573 ∣ sigma 1 (88009567 ^ e) := by
  intro h
  have hn : ¬ IsSquare (88009567 : ZMod 88009573) := by
    have hj := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := 88009567) (b := 88009573)
      (by norm_num)
    simpa using hj
  have hs := (he.add even_two).isSquare_pow (88009567 : ZMod 88009573)
  have hpow := power_mod predecessor_prime h
  norm_num only [Nat.cast_ofNat] at hpow
  rw [show e + 2 = (e + 1) + 1 by rfl, pow_succ, hpow, one_mul] at hs
  exact hn hs

private theorem no_three {e : ℕ} (h₃ : ¬ 3 ∣ e + 1) :
    ¬ 3 ∣ sigma 1 (88009567 ^ e) := by
  intro h
  rw [sigma_apply_prime_pow predecessor_prime] at h
  simp only [Nat.mul_one] at h
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hc : (88009567 : ZMod 3) = 1 := by decide
  rw [Nat.cast_sum] at hh
  simp only [Nat.cast_pow, Nat.cast_ofNat, hc, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one] at hh
  exact h₃ ((ZMod.natCast_eq_zero_iff _ _).mp hh)

private theorem no_thirty_one {e : ℕ} (h₃ : ¬ 3 ∣ e + 1) :
    ¬ 31 ∣ sigma 1 (88009567 ^ e) := by
  intro h
  have hpow := power_mod predecessor_prime h
  have h₁₅ : (88009567 : ZMod 31) ^ 15 = 1 := by decide
  have h₅ : (88009567 : ZMod 31) ^ 5 ≠ 1 := by decide
  norm_num only [Nat.cast_ofNat] at hpow
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm.of_dvd_left
    (orderOf_dvd_of_pow_eq_one hpow)
  apply h₅
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one h₁₅)

theorem residual_coprime {e : ℕ} (he : Even e) (h₃ : ¬ 3 ∣ e + 1) :
    (sigma 1 (88009567 ^ e)).Coprime (85887453 * 88009573 ^ (e - 1)) := by
  rw [show (85887453 : ℕ) = 3 * 31 ^ 5 by decide]
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
  · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (no_three h₃)).symm
  · have hp : Nat.Prime 31 := by decide
    exact Nat.Coprime.pow_right _ (hp.coprime_iff_not_dvd.mpr (no_thirty_one h₃)).symm
  · exact Nat.Coprime.pow_right _ (input_prime.coprime_iff_not_dvd.mpr (no_large_divisor he)).symm

private theorem cancel_one_power {q M C X Y e : ℕ} (hq : 0 < q) (he : 1 ≤ e)
    (h : q * (C * X) = M * (q ^ e * Y)) : C * X = (M * q ^ (e - 1)) * Y := by
  apply Nat.eq_of_mul_eq_mul_left hq
  have heq : q ^ e = q * q ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
  rw [h, heq]
  ring

private theorem common_factor {C M X Y : ℕ} (hc : C.Coprime M) (hC : 0 < C)
    (h : C * X = M * Y) : ∃ t : ℕ, X = M * t ∧ Y = C * t := by
  have hh : C ∣ M * Y := by rw [← h]; exact dvd_mul_right _ _
  obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left hh
  refine ⟨t, Nat.eq_of_mul_eq_mul_left hC ?_, ht⟩
  rw [h, ht]
  ring

private theorem strip_large {d : ℕ} (ho : Odd d)
    (h : 88009573 * sigma 1 d = 85887453 * A003961 d) :
    ∃ e z : ℕ, 6 ≤ e ∧ e ≤ 362424 ∧ Even e ∧
      (¬ 3 ∣ e + 1) ∧ (¬ 5 ∣ e + 1) ∧ (¬ 13 ∣ e + 1) ∧ (¬ 53 ∣ e + 1) ∧
      Odd z ∧ (¬ 88009567 ∣ z) ∧
      (∀ p ∈ z.primeFactors, 127 ≤ p ∧ Even (z.factorization p) ∧ p ≠ 277) ∧
      (∃ t : ℕ, sigma 1 z = 85887453 * 88009573 ^ (e - 1) * t ∧
        A003961 z = sigma 1 (88009567 ^ e) * t) ∧ 88009567 ^ e * z = d := by
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  let e := d.factorization 88009567
  let z := ordCompl[88009567] d
  have hp := forced_large hd h
  have he := (residual_prime ho h hp).2.1
  obtain ⟨hmin, hmax⟩ := large_bounds ho h
  obtain ⟨h₃, h₅, h₁₃, h₅₃⟩ := large_orders ho h
  refine ⟨e, z, hmin, hmax, he, h₃, h₅, h₁₃, h₅₃,
    ho.of_dvd_nat (Nat.ordCompl_dvd _ _), Nat.not_dvd_ordCompl predecessor_prime hd,
    ?_, ?_, Nat.ordProj_mul_ordCompl_eq_self d _⟩
  · intro p hpm
    have herase : z.primeFactors = d.primeFactors.erase 88009567 := by
      change (ordCompl[88009567] d).factorization.support = d.factorization.support.erase 88009567
      rw [Nat.factorization_ordCompl, Finsupp.support_erase]
    rw [herase, mem_erase] at hpm
    unfold z
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hpm.1]
    exact residual_prime ho h hpm.2
  · obtain ⟨hs, ht⟩ := split_prime hd predecessor_prime
    rw [hs, ht, primeShift_prime_pow predecessor_prime, successor_of_large] at h
    have hpos : 1 ≤ e := le_trans (by decide : 1 ≤ 6) hmin
    exact common_factor (residual_coprime he h₃)
      (sigma_pos _ _ (pow_ne_zero _ predecessor_prime.ne_zero))
      (cancel_one_power input_prime.pos hpos h)

private theorem recover_ratio {C M X Y t : ℕ} (hx : X = M * t) (hy : Y = C * t) :
    C * X = M * Y := by
  rw [hx, hy]
  ring

/-
Finiteness with a bound on the number of exceptions.
Outside S, each shifted prime power divides either the coefficient C or
one individual prime power divisor sum. The primes and exponents in S
may be arbitrarily large.
-/
def H1 : Prop := ∀ k C M : ℕ, 0 < M →
  {d : ℕ | Odd d ∧ C * sigma 1 d = M * A003961 d ∧
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ p ∈ d.primeFactors, p ∉ S →
      A003961 (p ^ d.factorization p) ∣ C ∨
      ∃ r ∈ d.primeFactors, A003961 (p ^ d.factorization p) ∣ sigma 1 (r ^ d.factorization r)}.Finite

/-
After removing the forced prime powers, bound just the number of
exceptions to the divisibility condition. The bound can depend on e.
-/
def H2 : Prop := ∀ e : ℕ, 6 ≤ e → e ≤ 362424 → Even e →
  (¬ 3 ∣ e + 1) → (¬ 5 ∣ e + 1) → (¬ 13 ∣ e + 1) → (¬ 53 ∣ e + 1) →
  ∃ k : ℕ, ∀ z t : ℕ, Odd z → (¬ 88009567 ∣ z) →
    (∀ p ∈ z.primeFactors, 127 ≤ p ∧ Even (z.factorization p) ∧ p ≠ 277) →
    sigma 1 z = 85887453 * 88009573 ^ (e - 1) * t →
    A003961 z = sigma 1 (88009567 ^ e) * t →
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ p ∈ z.primeFactors, p ∉ S →
      A003961 (p ^ z.factorization p) ∣ sigma 1 (88009567 ^ e) ∨
      ∃ r ∈ z.primeFactors, A003961 (p ^ z.factorization p) ∣ sigma 1 (r ^ z.factorization r)

theorem main : H1 → H2 → OMA.R_oeis_a347391_R1_H2_R1_H1_R1.H2 := by
  intro finite bound
  let E := {e : ℕ | 6 ≤ e ∧ e ≤ 362424 ∧ Even e ∧
    (¬ 3 ∣ e + 1) ∧ (¬ 5 ∣ e + 1) ∧ (¬ 13 ∣ e + 1) ∧ (¬ 53 ∣ e + 1)}
  let tails (e : ℕ) := {z : ℕ | Odd z ∧ (¬ 88009567 ∣ z) ∧
    (∀ p ∈ z.primeFactors, 127 ≤ p ∧ Even (z.factorization p) ∧ p ≠ 277) ∧
    ∃ t : ℕ, sigma 1 z = 85887453 * 88009573 ^ (e - 1) * t ∧
      A003961 z = sigma 1 (88009567 ^ e) * t}
  have hE : E.Finite := (Set.finite_Icc 6 362424).subset fun _ he => ⟨he.1, he.2.1⟩
  have hfin : (⋃ e ∈ E, (fun z => 5^2 * 29^6 * (88009567 ^ e * z)) '' tails e).Finite := by
    refine hE.biUnion ?_
    rintro e ⟨hl, hu, he, h₃, h₅, h₁₃, h₅₃⟩
    obtain ⟨k, hk⟩ := bound e hl hu he h₃ h₅ h₁₃ h₅₃
    apply Set.Finite.image
    refine (finite k (sigma 1 (88009567 ^ e)) (85887453 * 88009573 ^ (e - 1))
      (by positivity)).subset ?_
    rintro z ⟨ho, hn, hp, t, hs, ht⟩
    exact ⟨ho, recover_ratio hs ht, hk z t ho hn hp hs ht⟩
  refine hfin.subset ?_
  rintro m ⟨ho, h₅, h₂₉, h⟩
  obtain ⟨d, hod, hr, hm⟩ := residual ho h₅ h₂₉ h
  obtain ⟨e, z, hl, hu, he, h₃, hf, h₁₃, h₅₃, hz, hn, hp, ht, hd⟩ := strip_large hod hr
  exact Set.mem_iUnion₂.mpr ⟨e, ⟨hl, hu, he, h₃, hf, h₁₃, h₅₃⟩, z,
    ⟨hz, hn, hp, ht⟩, (congrArg (fun a : ℕ => 5^2 * 29^6 * a) hd).trans hm⟩

end OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H2_R1
