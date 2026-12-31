import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1

/-!
Credit: @samuelmichelich for the square-block exclusion, squarefreeness,
prime-divisor bound, and 2-adic restrictions (project desk notes 1489077,
1489216, 1594202, 1599844, 1599990, 1599996, 1602606, 1602608).
Credit: @sunidhiashtekar for the modulo-three filter on prime bases and
on the prime divisors of the companion, using the totient product.
-/
namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R1

open OMA.S_oeis_a376338

private theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q * r).totient ≤ (q - 1) * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    by_cases hdiv : q ∣ r
    · obtain ⟨b, rfl⟩ := hdiv
      have hb : 0 < b := Nat.pos_of_ne_zero (fun h => hr (by simp [h]))
      have hlt : b < q * b := by nlinarith only [hb, hq.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q b)]
      exact (Nat.mul_le_mul_left q (ih b hlt)).trans_eq (by ring)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq hdiv]
      exact Nat.mul_le_mul_left _ (Nat.totient_le r)

theorem base_lt_prime_divisor {p P m q : ℕ} (hp : 7 ≤ p) (hP : p ^ 2 ≤ P)
    (hm : 2 * m = p * P + 1) (heq : P * (p - 1) = 2 * m.totient + 2)
    (hq : q.Prime) (hqd : q ∣ m) : p < q := by
  have ht : q * m.totient ≤ (q - 1) * m := by
    obtain ⟨r, rfl⟩ := hqd
    exact (Nat.mul_le_mul_left q (totient_mul_prime_le hq r)).trans_eq (by ring)
  have hp1 : p - 1 + 1 = p := by omega
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.one_le
  have hqt := Nat.mul_le_mul_left 2 ht
  have hdiff : p * P + 1 ≤ q * (P + 3) := by
    nlinarith only [hqt, congrArg (q * ·) heq, congrArg ((q - 1) * ·) hm,
      congrArg ((q * P) * ·) hp1, congrArg ((p * P + 1) * ·) hq1]
  have hne : q ≠ p := by
    intro hqp
    subst q
    have hd : p ∣ p * P + 1 := hm ▸ hqd.trans (dvd_mul_left m 2)
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p P)).2 hd
    have hone := Nat.dvd_one.mp h1
    omega
  by_contra h
  have hqle : q ≤ p - 1 := by omega
  have hb := Nat.mul_le_mul_right (P + 3) hqle
  have hprod := congrArg ((P + 3) * ·) hp1
  nlinarith only [hdiff, hb, hprod, hP, hp]

/-- If every prime divisor of `m` exceeds `p`, the totient identity makes `m` squarefree. -/
theorem squarefree_of_totient_relation {p P m : ℕ} (hp : p % 4 = 3)
    (hm : 2 * m = p * P + 1) (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ m → p < q) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hsq
  have hqm : q ∣ m := (dvd_mul_right q q).trans hsq
  have hqp := hlarge q hq hqm
  have hφ := Nat.totient_dvd_of_dvd hsq
  rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_refl q)] at hφ
  have hqφ : q ∣ 2 * m.totient :=
    (dvd_mul_right q q.totient).trans (hφ.trans (dvd_mul_left _ 2))
  have hq2m := hqm.trans (dvd_mul_left m 2)
  have hpP : P * (p - 1) + P = p * P := by
    calc
      P * (p - 1) + P = P * ((p - 1) + 1) := by simp [Nat.mul_add]
      _ = p * P := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mul_comm]
  have hsum : 2 * m = 2 * m.totient + (P + 3) := by omega
  have hqP : q ∣ P + 3 := (Nat.dvd_add_iff_right hqφ).2 (hsum ▸ hq2m)
  have hqsum : q ∣ (p * P + 1) + (3 * p - 1) := by
    have hd := dvd_mul_of_dvd_right hqP p
    rw [Nat.mul_add, Nat.mul_comm p 3] at hd
    exact (show p * P + 3 * p = (p * P + 1) + (3 * p - 1) by omega) ▸ hd
  have hq3p : q ∣ 3 * p - 1 := (Nat.dvd_add_iff_right (hm ▸ hq2m)).2 hqsum
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hc : (2 ^ 2).Coprime q := hodd.coprime_two_left.pow_left 2
  have hfour : 3 * p - 1 = 2 ^ 2 * ((3 * p - 1) / 4) := by omega
  have hqd : q ∣ (3 * p - 1) / 4 := hc.symm.dvd_of_dvd_mul_left (hfour ▸ hq3p)
  have hpos : 0 < (3 * p - 1) / 4 := by omega
  have hle := Nat.le_of_dvd hpos hqd
  omega

/-- With `P ≥ 2p²`, even two distinct prime factors cannot give the required totient. -/
theorem not_two_prime_factors {p P m q r : ℕ} (hp : 7 ≤ p) (hP : 2 * p ^ 2 ≤ P)
    (hm : 2 * m = p * P + 1) (ht : P * (p - 1) = 2 * m.totient + 2)
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hpq : p < q) (hpr : p < r)
    (hmul : m = q * r) : False := by
  rw [hmul] at hm ht
  rw [Nat.totient_mul ((Nat.coprime_primes hq hr).2 hqr),
    Nat.totient_prime hq, Nat.totient_prime hr] at ht
  have hq1 := Nat.sub_add_cancel hq.one_le
  have hr1 := Nat.sub_add_cancel hr.one_le
  have hp1 : p - 1 + 1 = p := by omega
  have hprod : (q - 1) * (r - 1) + q + r = q * r + 1 := by
    nlinarith only [congrArg ((r - 1) * ·) hq1, congrArg (q * ·) hr1, hr1]
  have hsum : 2 * (q + r) = P + 5 := by
    nlinarith only [hm, ht, hprod, congrArg (P * ·) hp1]
  have hsub : r - (p + 1) + (p + 1) = r := Nat.sub_add_cancel (by omega)
  have hcross : (p + 1) * (q + r) ≤ q * r + (p + 1) ^ 2 := by
    have hle := Nat.mul_le_mul_right (r - (p + 1)) (show p + 1 ≤ q by omega)
    nlinarith only [hle, congrArg ((p + 1) * ·) hsub, congrArg (q * ·) hsub]
  nlinarith only [hP, hp, hm, hcross, congrArg ((p + 1) * ·) hsum]

/-- A solution has at least three distinct prime divisors in its odd half. -/
theorem three_le_primeFactors_card {p P m : ℕ} (hp : 7 ≤ p) (hp4 : p % 4 = 3)
    (hP : 2 * p ^ 2 ≤ P) (hm : 2 * m = p * P + 1)
    (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ m → p < q) : 3 ≤ m.primeFactors.card := by
  have hs := squarefree_of_totient_relation hp4 hm ht hlarge
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hp_le : P * (p - 1) ≤ p * P := by
    simpa only [Nat.mul_comm P p] using Nat.mul_le_mul_left P (Nat.sub_le p 1)
  have hP_le : P ≤ p * P := by
    simpa using Nat.mul_le_mul_right P (show 1 ≤ p by omega)
  by_contra h
  have hcases : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 :=
    by omega
  rcases hcases with hz | ho | ht₂
  · have hempty := Finset.card_eq_zero.mp hz
    have hm1 : m = 1 := by simpa [hempty] using hprod.symm
    nlinarith only [hm1, hm, hP_le, hP, hp]
  · obtain ⟨q, hqS⟩ := Finset.card_eq_one.mp ho
    have hqMem : q ∈ m.primeFactors := by simp [hqS]
    have hq := Nat.prime_of_mem_primeFactors hqMem
    have hqm : m = q := by simpa [hqS] using hprod.symm
    rw [hqm, Nat.totient_prime hq] at ht
    rw [hqm] at hm
    have := hq.two_le
    omega
  · obtain ⟨q, r, hqr, hqrS⟩ := Finset.card_eq_two.mp ht₂
    have hqMem : q ∈ m.primeFactors := by simp [hqrS]
    have hrMem : r ∈ m.primeFactors := by simp [hqrS]
    have hq := Nat.prime_of_mem_primeFactors hqMem
    have hr := Nat.prime_of_mem_primeFactors hrMem
    exact not_two_prime_factors hp hP hm ht hq hr hqr
      (hlarge q hq (Nat.dvd_of_mem_primeFactors hqMem))
      (hlarge r hr (Nat.dvd_of_mem_primeFactors hrMem))
      (by simpa [hqrS, hqr] using hprod.symm)

/-- Divisibility shared by the prime divisors' predecessors occurs at least cubed in the totient. -/
theorem cube_dvd_totient_relation {p P m d : ℕ} (hp : 7 ≤ p) (hp4 : p % 4 = 3)
    (hP : 2 * p ^ 2 ≤ P) (hm : 2 * m = p * P + 1)
    (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ m → p < q)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ m → d ∣ q - 1) : d ^ 3 ∣ m.totient := by
  have hs := squarefree_of_totient_relation hp4 hm ht hlarge
  have hc := three_le_primeFactors_card hp hp4 hP hm ht hlarge
  have hprod := Nat.totient_mul_prod_primeFactors m
  rw [Nat.prod_primeFactors_of_squarefree hs, Nat.mul_comm m] at hprod
  have hφ := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs.ne_zero) hprod
  have hd : d ^ m.primeFactors.card ∣ ∏ q ∈ m.primeFactors, (q - 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq =>
      hdiv q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  exact (pow_dvd_pow d hc).trans (hφ.symm ▸ hd)

theorem two_pow_succ_dvd_sub_one_of_pow_add_one {p q k s : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hd : q ∣ p ^ (2 ^ s * k) + 1) :
    2 ^ (s + 1) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨hq2⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let z : ZMod q := (p : ZMod q) ^ k
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hneg : z ^ (2 ^ s) = -1 := by
    change ((p : ZMod q) ^ k) ^ (2 ^ s) = -1
    rw [← pow_mul, Nat.mul_comm k]
    exact eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using hcast)
  have hno : z ^ (2 ^ s) ≠ 1 := hneg ▸ ZMod.neg_one_ne_one
  have hy : z ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ (2 : ℕ) s, pow_mul, hneg, neg_one_sq]
  have hz : z ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ two_ne_zero)] at hy
    exact zero_ne_one hy
  rw [← orderOf_eq_prime_pow hno hy]
  exact ZMod.orderOf_dvd_card_sub_one hz

theorem dvd_base_add_one_of_totient_relation {p a t e : ℕ} (hp : 1 ≤ p) (hpo : Odd p)
    (ha : 1 ≤ a) (hae : Even a) (ht : p ^ (a - 1) * (p - 1) = 2 * t + 2)
    (hd : 2 ^ (e + 1) ∣ 2 * t) : 2 ^ (e + 1) ∣ p + 1 := by
  have hao : Odd (a - 1) := by
    apply Nat.odd_iff.mpr
    have := Nat.even_iff.mp hae
    omega
  let P := p ^ (a - 1)
  obtain ⟨d, hD⟩ : p + 1 ∣ P + 1 := by
    simpa only [P, one_pow] using hao.nat_add_dvd_pow_add_pow p 1
  have hpred : p - 1 + 1 = p := by omega
  have hmul : (p + 1) * P = 2 * t + (p + 1) * (2 * d) := by
    change P * (p - 1) = 2 * t + 2 at ht
    nlinarith [congrArg (P * ·) hpred]
  have hle : 2 * d ≤ P := by
    have hh : (p + 1) * (2 * d) ≤ (p + 1) * P := by omega
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  have heq : (p + 1) * (P - 2 * d) = 2 * t := by rw [Nat.mul_sub, hmul]; omega
  have ho : Odd (P - 2 * d) := by
    have hpodd : Odd P := hpo.pow
    exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hpodd; omega)
  exact (ho.coprime_two_left.pow_left _).dvd_of_dvd_mul_right (heq.symm ▸ hd)

theorem stronger_base_add_one_dvd {p a s : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    (ha : 3 ≤ a) (hs : 1 ≤ s) (hsa : 2 ^ s ∣ a) (ht : IsTerm (p ^ a)) :
    2 ^ (3 * s + 4) ∣ p + 1 := by
  have he : Even a := even_iff_two_dvd.mpr
    ((show 2 ∣ (2 : ℕ) ^ s by simpa using pow_dvd_pow (2 : ℕ) hs).trans hsa)
  obtain ⟨k, hk⟩ := he
  have hlarge : 7 ≤ p := by omega
  have hsq : p ^ 2 % 16 = 1 := by
    have hr : p % 16 = 7 ∨ p % 16 = 15 := by omega
    rw [Nat.pow_mod]
    rcases hr with hr | hr <;> norm_num [hr]
  have hpow16 (j : ℕ) : (p ^ 2) ^ j % 16 = 1 := by
    rw [Nat.pow_mod, hsq, one_pow]
    decide
  have hmod : p ^ a % 16 = 1 := by
    rw [show a = 2 * k by omega, pow_mul]
    exact hpow16 k
  let m := (p ^ a + 1) / 2
  have hm : 2 * m = p ^ a + 1 := by dsimp [m]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  let P := p ^ (a - 1)
  have ha4 : 4 ≤ a := by omega
  have hP₃ : p ^ 3 ≤ P := Nat.pow_le_pow_right hp.one_le (by omega)
  have hP : 2 * p ^ 2 ≤ P := by
    calc
      2 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ 3 := (pow_succ' p 2).symm
      _ ≤ P := hP₃
  have hsplit : p ^ a = p * P := by
    dsimp [P]
    nth_rw 1 [show a = a - 1 + 1 by omega]
    rw [pow_succ']
  have htot : (p ^ a + 1).totient = m.totient := by
    rw [← hm, Nat.totient_two_mul_of_odd hmOdd]
  have heq : P * (p - 1) = 2 * m.totient + 2 := by
    have h := ht.2
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), htot] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by
      dsimp [P]
      linarith
    exact_mod_cast h'
  have hm' : 2 * m = p * P + 1 := hsplit ▸ hm
  have hq_large (q : ℕ) (hq : q.Prime) (hqd : q ∣ m) : p < q := by
    have hP₂ : p ^ 2 ≤ P := (by omega : p ^ 2 ≤ 2 * p ^ 2).trans hP
    exact base_lt_prime_divisor hlarge hP₂ hm' heq hq hqd
  have htot_dvd := cube_dvd_totient_relation (d := 2 ^ (s + 1)) hlarge
    (by omega : p % 4 = 3) hP hm' heq hq_large
    (fun q hq hqd => by
      have hq2 : 2 < q := by
        have hne : q ≠ 2 := fun h => hmOdd.not_two_dvd_nat (h ▸ hqd)
        have := hq.two_le
        omega
      obtain ⟨j, hj⟩ := hsa
      have hd : q ∣ p ^ (2 ^ s * j) + 1 := by
        rw [← hj, ← hm]
        exact hqd.trans (dvd_mul_left m 2)
      exact two_pow_succ_dvd_sub_one_of_pow_add_one hq hq2 hd)
  have hd : 2 ^ (3 * s + 4) ∣ 2 * m.totient := by
    have h := Nat.mul_dvd_mul (dvd_refl 2) htot_dvd
    rw [← pow_mul, ← pow_succ', show (s + 1) * 3 + 1 = 3 * s + 4 by omega] at h
    exact h
  exact dvd_base_add_one_of_totient_relation hp.one_le (Nat.odd_iff.mpr (by omega))
    (by omega) (by exact ⟨k, hk⟩) heq hd

/-- The odd half of `p² + 1` cannot divide a candidate odd half when `P + 1` is divisible by `p + 1`. -/
theorem no_square_block {p P m q : ℕ} (hp : 7 ≤ p) (hodd : Odd p)
    (hq : 2 * q = p ^ 2 + 1) (hqm : q ∣ m) (hP : p + 1 ∣ P + 1)
    (ht : P * (p - 1) = 2 * m.totient + 2)
    (hlarge : ∀ r : ℕ, r.Prime → r ∣ m → p < r) : False := by
  have hp_sq : 49 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hq_pos : 0 < q := by omega
  have hq_prime : q.Prime := by
    by_contra hn
    have hr := Nat.minFac_prime (show q ≠ 1 by omega)
    have hrp := hlarge q.minFac hr ((Nat.minFac_dvd q).trans hqm)
    have hrq := Nat.minFac_sq_le_self hq_pos hn
    have hple : p ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left hrp.le 2
    omega
  obtain ⟨u, hu⟩ := hodd
  have hsub : q - 1 + 1 = q := by omega
  have hpd : p + 1 ∣ q - 1 := by
    refine ⟨u, ?_⟩
    nlinarith only [hq, hu, hsub, congrArg ((p + 1) * ·) hu]
  have hφ : q - 1 ∣ m.totient := by
    rw [← Nat.totient_prime hq_prime]
    exact Nat.totient_dvd_of_dvd hqm
  have hdouble : 2 * (p + 1) ∣ 2 * m.totient :=
    Nat.mul_dvd_mul (dvd_refl 2) (hpd.trans hφ)
  have htwo : 2 ∣ p - 1 := ⟨u, by omega⟩
  have hproduct : 2 * (p + 1) ∣ (P + 1) * (p - 1) := by
    rw [Nat.mul_comm (P + 1)]
    exact Nat.mul_dvd_mul htwo hP
  have heq : (P + 1) * (p - 1) = 2 * m.totient + (p + 1) := by
    rw [Nat.add_mul, Nat.one_mul, ht]
    omega
  have hbad : 2 * (p + 1) ∣ p + 1 := (Nat.dvd_add_iff_right hdouble).2 (heq ▸ hproduct)
  have := Nat.le_of_dvd (Nat.succ_pos p) hbad
  omega

/-- No exponent congruent to two modulo four occurs in the remaining prime-power branch. -/
theorem not_isTerm_of_exponent_mod_four_eq_two {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    (ha : 3 ≤ a) (ha4 : a % 4 = 2) : ¬ IsTerm (p ^ a) := by
  intro ht
  let k := a / 2
  have hak : a = 2 * k := by dsimp [k]; omega
  have hk : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have hp4 : p % 4 = 3 := by omega
  have hp2 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hp4]
  have hmod : p ^ a % 4 = 1 := by
    rw [hak, pow_mul, Nat.pow_mod, hp2, one_pow]
    decide
  let m := (p ^ a + 1) / 2
  let q := (p ^ 2 + 1) / 2
  let P := p ^ (a - 1)
  have hm : 2 * m = p ^ a + 1 := by dsimp [m]; omega
  have hq : 2 * q = p ^ 2 + 1 := by dsimp [q]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hsplit : p ^ a = p * P := by
    change p ^ a = p * p ^ (a - 1)
    nth_rw 1 [show a = a - 1 + 1 by omega]
    rw [pow_succ']
  have htot : (p ^ a + 1).totient = m.totient := by
    rw [← hm, Nat.totient_two_mul_of_odd hmOdd]
  have heq : P * (p - 1) = 2 * m.totient + 2 := by
    have h := ht.2
    change (↑(p ^ a).totient : ℚ) / 2 - 1 = ↑(p ^ a + 1).totient at h
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), htot] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by
      dsimp [P]
      linarith only [h]
    exact_mod_cast h'
  have hqdiv : q ∣ m := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hq, hm, hak, pow_mul]
    simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (p ^ 2) 1
  have hPplus : p + 1 ∣ P + 1 := by
    have hoa : Odd (a - 1) := Nat.odd_iff.mpr (by omega)
    simpa only [P, one_pow] using hoa.nat_add_dvd_pow_add_pow p 1
  have hp7 : 7 ≤ p := by omega
  have hP₂ : p ^ 2 ≤ P := Nat.pow_le_pow_right hp.one_le (by omega)
  exact no_square_block hp7 (Nat.odd_iff.mpr (by omega)) hq hqdiv hPplus heq
    (fun r hr hrd => base_lt_prime_divisor hp7 hP₂ (hsplit ▸ hm) heq hr hrd)

private theorem product_residue {s : Finset ℕ}
    (h : ∀ q ∈ s, (q - 1) % 3 = 0 ∨ (q - 1) % 3 = 1) :
    (∏ q ∈ s, (q - 1)) % 3 = 0 ∨ (∏ q ∈ s, (q - 1)) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hs := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    have hq' := h q (Finset.mem_insert_self q s)
    rw [Finset.prod_insert hq, Nat.mul_mod]
    rcases hq' with hq' | hq' <;> rcases hs with hs | hs <;> simp [hq', hs]

theorem totient_mod_three {m : ℕ} (hm : Squarefree m) (h3 : ¬ 3 ∣ m) :
    m.totient % 3 = 0 ∨ m.totient % 3 = 1 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hm,
    Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul]
  apply product_residue
  intro q hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hq3 : q % 3 ≠ 0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans hqd)
  omega

private theorem base_and_factor_mod_three {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    (ha : 3 ≤ a) (he : Even a) (ht : IsTerm (p ^ a)) :
    p % 3 = 2 ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ (p ^ a + 1) / 2 ∧ q % 3 = 1 := by
  let m := (p ^ a + 1) / 2
  let P := p ^ (a - 1)
  have hp7 : 7 ≤ p := by omega
  have hp4 : p % 4 = 3 := by omega
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have h' := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨j, hj⟩ := he
  have hp2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
  have hpmod : p ^ a % 4 = 1 := by
    rw [show a = 2 * j by omega, pow_mul, Nat.pow_mod, hp2, one_pow]
    decide
  have hm : 2 * m = p ^ a + 1 := by dsimp [m]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hsplit : p ^ a = p * P := by
    dsimp [P]
    nth_rw 1 [show a = a - 1 + 1 by omega]
    rw [pow_succ']
  have htot : (p ^ a + 1).totient = m.totient := by
    rw [← hm, Nat.totient_two_mul_of_odd hmOdd]
  have heq : P * (p - 1) = 2 * m.totient + 2 := by
    have h := ht.2
    change (↑(p ^ a).totient : ℚ) / 2 - 1 = ↑(p ^ a + 1).totient at h
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), htot] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by
      dsimp [P]; linarith only [h]
    exact_mod_cast h'
  have hlarge (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : p < q := base_lt_prime_divisor hp7
    (show p ^ 2 ≤ P from Nat.pow_le_pow_right hp.one_le (by omega))
    (hsplit ▸ hm) heq hq hd
  have hs := squarefree_of_totient_relation hp4 (hsplit ▸ hm) heq hlarge
  have h3m : ¬ 3 ∣ m := fun hd => by have := hlarge 3 Nat.prime_three hd; omega
  have hres := totient_mod_three hs h3m
  have hpRes : p % 3 = 2 := by
    by_contra hn
    have hd : 3 ∣ p - 1 := by omega
    have hd' : 3 ∣ 2 * m.totient + 2 := heq ▸ dvd_mul_of_dvd_right hd P
    omega
  refine ⟨hpRes, ?_⟩
  have hPmod : P % 3 = 2 := by
    obtain ⟨i,hi⟩ : Odd (a - 1) := Nat.odd_iff.mpr (by omega)
    have hf := (show Odd (a - 1) from ⟨i,hi⟩).nat_add_dvd_pow_add_pow p 1
    have hd : 3 ∣ p + 1 := by omega
    have h : 3 ∣ P + 1 := by simpa [P] using hd.trans hf
    omega
  have hφ : m.totient % 3 = 0 := by
    have heq' := congrArg (· % 3) heq
    rw [Nat.mul_mod, hPmod, show (p-1)%3=1 by omega] at heq'
    omega
  have hprod : (∏ q ∈ m.primeFactors, (q-1)) % 3 = 0 := by
    rwa [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul] at hφ
  have hd : 3 ∣ ∏ q ∈ m.primeFactors, (q-1) := Nat.dvd_of_mod_eq_zero hprod
  obtain ⟨q,hq,hqd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q : ℕ => q - 1)).mp hd
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hdiv := Nat.dvd_of_mem_primeFactors hq
  have hbig := hlarge q hprime hdiv
  exact ⟨q,hprime,hbig,hdiv,by omega⟩

-- The power-block transfer follows @samuelmichelich, project desk note 1594205.
theorem base_lt_prime_divisor_of_power_block {p q s k : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 7) (hs : 1 ≤ s) (hk : Odd k) (ha : 3 ≤ 2 ^ s * k)
    (hq : q.Prime) (hq2 : 2 < q) (hd : q ∣ p ^ (2 ^ s) + 1)
    (ht : IsTerm (p ^ (2 ^ s * k))) : p < q := by
  let a := 2 ^ s * k
  let m := (p ^ a + 1) / 2
  let P := p ^ (a - 1)
  have hlarge : 7 ≤ p := by omega
  have he : Even a := by
    apply even_iff_two_dvd.mpr
    have h : 2 ∣ (2 : ℕ) ^ s := by simpa using pow_dvd_pow (2 : ℕ) hs
    exact h.trans (dvd_mul_right _ k)
  obtain ⟨j, hj⟩ := he
  have hp2 : p ^ 2 % 4 = 1 := by
    have hp4 : p % 4 = 3 := by omega
    rw [Nat.pow_mod, hp4]
  have hmod : p ^ a % 4 = 1 := by
    rw [show a = 2 * j by omega, pow_mul, Nat.pow_mod, hp2, one_pow]
    decide
  have hm : 2 * m = p ^ a + 1 := by dsimp [m]; omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hP : p ^ 2 ≤ P := Nat.pow_le_pow_right hp.one_le (by omega)
  have hsplit : p ^ a = p * P := by
    change p ^ a = p * p ^ (a - 1)
    nth_rw 1 [show a = a - 1 + 1 by omega]
    rw [pow_succ']
  have htot : (p ^ a + 1).totient = m.totient := by
    rw [← hm, Nat.totient_two_mul_of_odd hmOdd]
  have heq : P * (p - 1) = 2 * m.totient + 2 := by
    have h := ht.2
    change (↑(p ^ a).totient : ℚ) / 2 - 1 = ↑(p ^ a + 1).totient at h
    rw [Nat.totient_prime_pow hp (by omega : 0 < a), htot] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by
      dsimp [P]
      linarith only [h]
    exact_mod_cast h'
  have hqd : q ∣ 2 * m := by
    rw [hm, show a = 2 ^ s * k by rfl, pow_mul]
    exact hd.trans (by simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow (p ^ (2 ^ s)) 1)
  have hqdm : q ∣ m := by
    rcases hq.dvd_mul.mp hqd with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · exact h
  exact base_lt_prime_divisor hlarge hP (by rwa [hsplit] at hm) heq hq hqdm


private theorem factor_certificate (k : Fin 40) :
    let p := 24576 * k.val + 24575
    ¬p.Prime ∨ ∃ q ∈ [17, 257, 43457], q ≤ p ∧ q ∣ p^8+1 := by
  fin_cases k
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide)
  · right; exact ⟨257, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 197) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 103) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · right; exact ⟨43457, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 421) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)
  · right; exact ⟨17, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · right; exact ⟨17, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · right; exact ⟨17, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 211) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide)
  · right; exact ⟨17, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 41) (by decide) (by decide) (by decide)
  · right; exact ⟨17, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · right; exact ⟨17, by decide, by decide, by decide⟩
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 149) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 73) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · left; exact Nat.not_prime_of_dvd_of_lt (m := 241) (by decide) (by decide) (by decide)

/-- In the allowed base class, every exponent of valuation three is excluded through one million. -/
theorem no_small_valuation_three {p a : ℕ} (hp : p.Prime) (hb : p % 24576 = 24575)
    (hlim : p ≤ 1000000) (ha : a % 16 = 8) : ¬ IsTerm (p ^ a) := by
  let k : Fin 40 := ⟨p / 24576, by omega⟩
  have heq : 24576 * k.val + 24575 = p := by dsimp [k]; omega
  have hc := factor_certificate k
  dsimp only at hc
  rw [heq] at hc
  obtain ⟨q, hq, hle, hd⟩ := hc.resolve_left (not_not.mpr hp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hprime : q.Prime := by rcases hq with rfl | rfl | rfl <;> norm_num
  have hq2 : 2 < q := by rcases hq with rfl | rfl | rfl <;> decide
  let j := a / 8
  have hj : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
  have haj : a = 2^3 * j := by dsimp [j]; omega
  intro ht
  have hlt := base_lt_prime_divisor_of_power_block (s := 3) (k := j) hp
    (by omega) (by decide) hj (by omega) hprime hq2 hd (haj ▸ ht)
  omega

private theorem unique_small_prime {p : ℕ} (hp : p.Prime) (hlim : p ≤ 1000000)
    (hd : 196608 ∣ p+1) : p = 786431 := by
  obtain ⟨i,hi⟩ := hd
  have hi1 : 1 ≤ i := by omega
  have hi5 : i ≤ 5 := by omega
  interval_cases i
  · obtain rfl : p = 196607 := by omega
    exact (Nat.not_prime_of_dvd_of_lt (m := 421) (by decide) (by decide) (by decide) hp).elim
  · obtain rfl : p = 393215 := by omega
    exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · obtain rfl : p = 589823 := by omega
    exact (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp).elim
  · omega
  · obtain rfl : p = 983039 := by omega
    exact (Nat.not_prime_of_dvd_of_lt (m := 241) (by decide) (by decide) (by decide) hp).elim

set_option maxHeartbeats 800000 in
/-- In the eight-divisible branch higher valuations either force a very large
base directly or leave a single prime base with a small factor obstruction. -/
private theorem million_lt_base {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    (ha : 3 ≤ a) (h8 : 8 ∣ a) (h3 : p % 3 = 2) (ht : IsTerm (p ^ a)) : 1000000 < p := by
  by_contra hlim
  by_cases h16 : 16 ∣ a
  · by_cases h32 : 32 ∣ a
    · have hd := stronger_base_add_one_dvd hp hp8 ha (s := 5) (by decide) h32 ht
      norm_num at hd
      have hb := (show Nat.Coprime 3 524288 by decide).mul_dvd_of_dvd_of_dvd
        (show 3 ∣ p+1 by omega) hd
      change 1572864 ∣ p+1 at hb
      omega
    · have hd := stronger_base_add_one_dvd hp hp8 ha (s := 4) (by decide) h16 ht
      norm_num at hd
      have hb := (show Nat.Coprime 3 65536 by decide).mul_dvd_of_dvd_of_dvd
        (show 3 ∣ p+1 by omega) hd
      change 196608 ∣ p+1 at hb
      have base := unique_small_prime hp (by omega : p ≤ 1000000) hb
      let j := a / 16
      have hj : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
      have haj : a = 2^4 * j := by dsimp [j]; omega
      have hlt := base_lt_prime_divisor_of_power_block (s := 4) (k := j) hp hp8
        (by decide) hj (by omega) (show Nat.Prime 97 by decide) (by decide)
        (show 97 ∣ p^(2^4)+1 by rw [base]; decide) (haj ▸ ht)
      omega
  · have hd := stronger_base_add_one_dvd hp hp8 ha (s := 3) (by decide) h8 ht
    norm_num at hd
    exact no_small_valuation_three hp (by omega) (by omega) (by omega) ht

/-- Exponents of valuation two and their necessary base and factor residues. -/
def H1 : Prop := ∀ p a : ℕ, p.Prime → p % 3072 = 3071 → 3 ≤ a → a % 8 = 4 →
    (∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ (p ^ a + 1) / 2 ∧ q % 3 = 1) → ¬ IsTerm (p ^ a)

/-- Exponents divisible by eight require the stronger base congruence. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → p % 24576 = 24575 → 1000000 < p → 3 ≤ a → 8 ∣ a →
    (∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ (p ^ a + 1) / 2 ∧ q % 3 = 1) → ¬ IsTerm (p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H2 := by
  intro h1 h2 p a hp hp8 ha he ht
  obtain ⟨h3,hw⟩ := base_and_factor_mod_three hp hp8 ha he ht
  by_cases h4 : 4 ∣ a
  · by_cases h8 : 8 ∣ a
    · have h := stronger_base_add_one_dvd hp hp8 ha (s := 3) (by decide) h8 ht
      norm_num at h
      exact h2 p a hp (by omega) (million_lt_base hp hp8 ha h8 h3 ht) ha h8 hw ht
    · have h := stronger_base_add_one_dvd hp hp8 ha (s := 2) (by decide) h4 ht
      norm_num at h
      exact h1 p a hp (by omega) ha (by omega) hw ht
  · have := Nat.even_iff.mp he
    exact not_isTerm_of_exponent_mod_four_eq_two hp hp8 ha (by omega) ht

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R1
