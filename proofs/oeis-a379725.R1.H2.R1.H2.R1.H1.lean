import OMAReductions.R_oeis_a379725_R1_H2_R1_H2_R1

-- Step oeis-a379725.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a379725.R1.H2.R1.H2.R1
-- Credit: @huurou

private def sqMod : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => a % m
  | n + 1, a, m => sqMod n ((a * a) % m) m

private lemma sqMod_eq_pow_mod : ∀ (n a m : ℕ), sqMod n a m = a ^ (2 ^ n) % m := by
  intro n
  induction n with
  | zero =>
    intro a m
    simp [sqMod]
  | succ n ih =>
    intro a m
    simp only [sqMod, ih]
    rw [← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

private lemma sqMod_three_eq_nine_of_prime {n : ℕ} (hn : 4 ≤ n) (hp : (2 ^ n - 1).Prime) :
    sqMod n 3 (2 ^ n - 1) = 9 := by
  rw [sqMod_eq_pow_mod]
  set M := 2 ^ n - 1
  have h2n : 16 ≤ 2 ^ n := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hM : 15 ≤ M := by omega
  have hMsub : M - 1 + 2 = 2 ^ n := by omega
  have : Fact M.Prime := ⟨hp⟩
  have h3ne : (3 : ZMod M) ≠ 0 := by
    intro h0
    have hdvd : M ∣ 3 := (ZMod.natCast_eq_zero_iff 3 M).mp h0
    have hle : M ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hflt : (3 : ZMod M) ^ (M - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3ne
  have hpow : (3 : ZMod M) ^ (2 ^ n) = (9 : ZMod M) := by
    rw [← hMsub, pow_add, hflt, one_mul]
    norm_num
  have hcast : ((3 ^ (2 ^ n) : ℕ) : ZMod M) = ((9 : ℕ) : ZMod M) := by
    push_cast
    exact hpow
  have hmod : 3 ^ (2 ^ n) ≡ 9 [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  rw [Nat.ModEq] at hmod
  rw [hmod, Nat.mod_eq_of_lt (by omega)]

private lemma not_prime_two_pow_sub_one_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n)
    (hdvd : d ∣ n) : ¬ (2 ^ n - 1).Prime := by
  rcases hdvd with ⟨q, rfl⟩
  have h1 : 1 < 2 ^ d - 1 := by
    have : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : 2 ^ d - 1 < 2 ^ (d * q) - 1 := by
    have hlt : 2 ^ d < 2 ^ (d * q) := Nat.pow_lt_pow_right (by norm_num) hdn
    omega
  have h3 : 2 ^ d - 1 ∣ 2 ^ (d * q) - 1 := by
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 q
  intro hp
  rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega

private def hasSmallFactor (n : ℕ) : Bool :=
  n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 ||
  n % 11 == 0 || n % 13 == 0 || n % 17 == 0 || n % 19 == 0 || n % 23 == 0

private lemma not_prime_of_hasSmallFactor {n : ℕ} (hn : 24 ≤ n)
    (hs : hasSmallFactor n = true) : ¬ (2 ^ n - 1).Prime := by
  unfold hasSmallFactor at hs
  simp only [Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)
  · exact not_prime_two_pow_sub_one_of_dvd (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    (lo == 521 || hasSmallFactor lo || sqMod lo 3 (2 ^ lo - 1) != 9) &&
    checkRange (lo + 1) len

private lemma checkRange_sound : ∀ (len lo : ℕ), checkRange lo len = true →
    ∀ n : ℕ, lo ≤ n → n < lo + len →
      n = 521 ∨ hasSmallFactor n = true ∨ sqMod n 3 (2 ^ n - 1) ≠ 9 := by
  intro len
  induction len with
  | zero =>
    intro lo _ n h1 h2
    omega
  | succ len ih =>
    intro lo hc n h1 h2
    simp only [checkRange, Bool.and_eq_true] at hc
    by_cases he : n = lo
    · subst he
      have h := hc.1
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact ih (lo + 1) hc.2 n (by omega) (by omega)

private lemma checkRange_302_601 : checkRange 302 300 = true := by
  decide +kernel

private lemma eq_520_of_mersenne_prime {k : ℕ} (hlo : 300 < k) (hhi : k ≤ 600)
    (hp : (2 ^ (k + 1) - 1).Prime) : k = 520 := by
  have h := checkRange_sound 300 302 checkRange_302_601 (k + 1) (by omega) (by omega)
  rcases h with h521 | hsf | hsq
  · omega
  · exact absurd hp (not_prime_of_hasSmallFactor (by omega) hsf)
  · exact absurd (sqMod_three_eq_nine_of_prime (by omega) hp) hsq

/-! Odd perfect number structure and cardinality bound for `k = s + 12`. -/

private lemma sigma_prod_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) fun i j => Nat.Coprime (f i) (f j)) :
    ArithmeticFunction.sigma 1 (∏ i ∈ s, f i) =
      ∏ i ∈ s, ArithmeticFunction.sigma 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hca : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hca,
      ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private lemma sigma_prime_pow (p a : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private lemma even_sum_pow_iff (p : ℕ) (hp : Odd p) :
    ∀ a : ℕ, Even (∑ i ∈ Finset.range (a + 1), p ^ i) ↔ Odd a := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.even_add]
    have hpow : ¬ Even (p ^ (a + 1)) := Nat.not_even_iff_odd.mpr hp.pow
    rw [ih]
    constructor
    · intro h
      have hna : ¬ Odd a := fun ho => hpow (h.mp ho)
      exact Nat.odd_iff.mpr (by have := Nat.odd_iff.not.mp hna; omega)
    · intro h
      have hna : ¬ Odd a := by
        rw [Nat.odd_iff] at h ⊢
        omega
      exact ⟨fun ho => absurd ho hna, fun he => absurd he hpow⟩

private lemma odd_prod_of_forall_odd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma odd_perfect_decomp {m : ℕ} (hm_odd : Odd m)
    (hm_sig : ∑ d ∈ m.divisors, d = 2 * m) :
    ∃ q e b : ℕ, q.Prime ∧ 3 ≤ q ∧ Odd e ∧ Odd b ∧
      m = q ^ e * b ^ 2 ∧
      ArithmeticFunction.sigma 1 (q ^ e) * ArithmeticFunction.sigma 1 (b ^ 2) = 2 * m := by
  classical
  have hm0 : m ≠ 0 := by
    rcases hm_odd with ⟨r, rfl⟩
    omega
  have hm_prod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    have h := Nat.prod_factorization_pow_eq_self hm0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hcop_all : Set.Pairwise (m.primeFactors : Set ℕ)
      (fun p q => Nat.Coprime (p ^ (m.factorization p)) (q ^ (m.factorization q))) := by
    intro p hp q hq hne
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact ((Nat.coprime_primes hp' hq').mpr hne).pow _ _
  have hsig_prod :
      ArithmeticFunction.sigma 1 m =
        ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ (m.factorization p)) := by
    conv_lhs => rw [← hm_prod]
    exact sigma_prod_coprime m.primeFactors (fun p => p ^ (m.factorization p)) hcop_all
  have hsig_eq : ArithmeticFunction.sigma 1 m = 2 * m := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact hm_sig
  have hprime_odd : ∀ p ∈ m.primeFactors, Odd p := by
    intro p hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    by_contra hno
    have hev : Even p := Nat.not_odd_iff_even.mp hno
    have h2m : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp hev) hdvd
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
  have heven_fac : ∀ p ∈ m.primeFactors,
      Even (ArithmeticFunction.sigma 1 (p ^ (m.factorization p))) ↔ Odd (m.factorization p) := by
    intro p hp
    rw [sigma_prime_pow p (m.factorization p) (Nat.prime_of_mem_primeFactors hp)]
    exact even_sum_pow_iff p (hprime_odd p hp) (m.factorization p)
  have hex : ∃ q ∈ m.primeFactors, Odd (m.factorization q) := by
    by_contra hnone
    push Not at hnone
    have hall_odd : ∀ p ∈ m.primeFactors,
        Odd (ArithmeticFunction.sigma 1 (p ^ (m.factorization p))) := by
      intro p hp
      exact Nat.not_even_iff_odd.mp (mt (heven_fac p hp).mp (hnone p hp))
    have hprod_odd : Odd (ArithmeticFunction.sigma 1 m) := by
      rw [hsig_prod]
      exact odd_prod_of_forall_odd _ _ hall_odd
    rw [hsig_eq] at hprod_odd
    exact (Nat.not_even_iff_odd.mpr hprod_odd) ⟨m, by omega⟩
  rcases hex with ⟨q, hq_mem, hq_odd_e⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hprime_odd q hq_mem
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := hq_prime.two_le
    rcases hq_odd with ⟨r, hr⟩
    omega
  have huniq : ∀ p ∈ m.primeFactors.erase q, ¬ Odd (m.factorization p) := by
    intro p hp hpo
    have hp_mem : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
    have h2q : 2 ∣ ArithmeticFunction.sigma 1 (q ^ (m.factorization q)) :=
      even_iff_two_dvd.mp ((heven_fac q hq_mem).mpr hq_odd_e)
    have h2p : 2 ∣ ArithmeticFunction.sigma 1 (p ^ (m.factorization p)) :=
      even_iff_two_dvd.mp ((heven_fac p hp_mem).mpr hpo)
    have hsplit : 2 * m =
        ArithmeticFunction.sigma 1 (q ^ (m.factorization q)) *
          (ArithmeticFunction.sigma 1 (p ^ (m.factorization p)) *
            ∏ r ∈ (m.primeFactors.erase q).erase p,
              ArithmeticFunction.sigma 1 (r ^ (m.factorization r))) := by
      rw [← hsig_eq, hsig_prod, ← Finset.mul_prod_erase _ _ hq_mem,
        ← Finset.mul_prod_erase _ _ hp]
    rcases h2q with ⟨a, ha⟩
    rcases h2p with ⟨c, hc⟩
    rw [ha, hc] at hsplit
    have h2m : 2 ∣ m := ⟨a * (c * ∏ r ∈ (m.primeFactors.erase q).erase p,
      ArithmeticFunction.sigma 1 (r ^ (m.factorization r))), by linarith⟩
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
  set e := m.factorization q
  set b := ∏ p ∈ m.primeFactors.erase q, p ^ (m.factorization p / 2)
  have hb2 : b ^ 2 = ∏ p ∈ m.primeFactors.erase q, p ^ (m.factorization p) := by
    dsimp only [b]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul]
    congr 1
    have hev : Even (m.factorization p) := Nat.not_odd_iff_even.mp (huniq p hp)
    rcases hev with ⟨t, ht⟩
    omega
  have hm_eq : m = q ^ e * b ^ 2 := by
    calc m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := hm_prod.symm
      _ = q ^ e * ∏ p ∈ m.primeFactors.erase q, p ^ (m.factorization p) :=
          (Finset.mul_prod_erase m.primeFactors (fun p => p ^ (m.factorization p)) hq_mem).symm
      _ = q ^ e * b ^ 2 := by rw [hb2]
  have hb_odd : Odd b := by
    by_contra hno
    have h2b : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)
    have h2m : 2 ∣ m := by
      rw [hm_eq]
      exact dvd_mul_of_dvd_right (dvd_pow h2b (by norm_num)) _
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
  have hcop_qb : Nat.Coprime (q ^ e) (b ^ 2) := by
    have hqb : Nat.Coprime q b := by
      dsimp only [b]
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hne : q ≠ p := (Finset.ne_of_mem_erase hp).symm
      exact ((Nat.coprime_primes hq_prime hp_prime).mpr hne).pow_right _
    exact hqb.pow e 2
  have hsig_split :
      ArithmeticFunction.sigma 1 (q ^ e) * ArithmeticFunction.sigma 1 (b ^ 2) = 2 * m := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qb, ← hm_eq, hsig_eq]
  exact ⟨q, e, b, hq_prime, hq3, hq_odd_e, hb_odd, hm_eq, hsig_split⟩

private lemma sigma_mul_lt_of_lt {a c e : ℕ} (ha : a.Prime) (hc : c.Prime)
    (hac : a < c) (he : 1 ≤ e) :
    ArithmeticFunction.sigma 1 (c ^ e) * a ^ e <
      ArithmeticFunction.sigma 1 (a ^ e) * c ^ e := by
  rw [sigma_prime_pow a e ha, sigma_prime_pow c e hc, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun i hi => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · have hie : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : c ^ i * a ^ e = (c ^ i * a ^ i) * a ^ (e - i) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hie]
    have h2 : a ^ i * c ^ e = (c ^ i * a ^ i) * c ^ (e - i) := by
      rw [mul_comm (c ^ i), mul_assoc, ← pow_add, Nat.add_sub_of_le hie]
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hac) (e - i))
  · simp only [pow_zero, one_mul]
    exact Nat.pow_lt_pow_left hac (by omega)

private lemma prime_unique_of_sigma_eq {q₁ q₂ e b : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (he : 1 ≤ e) (hb : 1 ≤ b)
    (h1 : ArithmeticFunction.sigma 1 (q₁ ^ e) * ArithmeticFunction.sigma 1 (b ^ 2) =
      2 * (q₁ ^ e * b ^ 2))
    (h2 : ArithmeticFunction.sigma 1 (q₂ ^ e) * ArithmeticFunction.sigma 1 (b ^ 2) =
      2 * (q₂ ^ e * b ^ 2)) :
    q₁ = q₂ := by
  have hb2_pos : 0 < ArithmeticFunction.sigma 1 (b ^ 2) := by
    rw [ArithmeticFunction.sigma_one_apply]
    have h1mem : 1 ∈ (b ^ 2).divisors := Nat.one_mem_divisors.mpr (by positivity)
    have hle : 1 ≤ ∑ d ∈ (b ^ 2).divisors, d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1mem
    omega
  have heq :
      ArithmeticFunction.sigma 1 (q₁ ^ e) * q₂ ^ e * ArithmeticFunction.sigma 1 (b ^ 2) =
        ArithmeticFunction.sigma 1 (q₂ ^ e) * q₁ ^ e * ArithmeticFunction.sigma 1 (b ^ 2) := by
    calc ArithmeticFunction.sigma 1 (q₁ ^ e) * q₂ ^ e * ArithmeticFunction.sigma 1 (b ^ 2)
        = (ArithmeticFunction.sigma 1 (q₁ ^ e) * ArithmeticFunction.sigma 1 (b ^ 2)) * q₂ ^ e := by ring
      _ = 2 * (q₁ ^ e * b ^ 2) * q₂ ^ e := by rw [h1]
      _ = 2 * (q₂ ^ e * b ^ 2) * q₁ ^ e := by ring
      _ = (ArithmeticFunction.sigma 1 (q₂ ^ e) * ArithmeticFunction.sigma 1 (b ^ 2)) * q₁ ^ e := by rw [h2]
      _ = ArithmeticFunction.sigma 1 (q₂ ^ e) * q₁ ^ e * ArithmeticFunction.sigma 1 (b ^ 2) := by ring
  have hcross : ArithmeticFunction.sigma 1 (q₁ ^ e) * q₂ ^ e =
      ArithmeticFunction.sigma 1 (q₂ ^ e) * q₁ ^ e :=
    Nat.eq_of_mul_eq_mul_right hb2_pos heq
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · have := sigma_mul_lt_of_lt hq₁ hq₂ hlt he
    omega
  · rfl
  · have := sigma_mul_lt_of_lt hq₂ hq₁ hgt he
    omega

private lemma even_perfect_card_le (k : ℕ) :
    Set.ncard {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
        m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) ∧ Even m} ≤ k + 1 := by
  have hsub :
      {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
          m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) ∧ Even m} ⊆
        (((Finset.range (k + 1)).image (fun j => 2 ^ j * mersenne (j + 1)) : Finset ℕ) : Set ℕ) := by
    rintro m ⟨⟨⟨hm1, hms⟩, hmP⟩, he⟩
    have hperf : m.Perfect := (Nat.perfect_iff_sum_divisors_eq_two_mul (by omega)).2 hms
    obtain ⟨j, -, rfl⟩ :=
      OMA.R_oeis_a379725_R1.eq_two_pow_mul_prime_mersenne_of_even_perfect he hperf
    rw [Finset.coe_image, Finset.coe_range]
    refine ⟨j, ?_, rfl⟩
    rw [Set.mem_Iio]
    by_contra hj
    have h1 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : mersenne (k + 1) ≤ mersenne (j + 1) := mersenne_le_mersenne.2 (by omega)
    have h4 : 2 ^ k * 2 * mersenne (k + 1) ≤ 2 ^ j * mersenne (j + 1) := by
      rw [← pow_succ]
      exact Nat.mul_le_mul h1 h2
    have h5 : 0 < 2 ^ k * mersenne (k + 1) := by
      have hmpos : 0 < mersenne (k + 1) := by
        rw [mersenne]
        exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))
      exact Nat.mul_pos (Nat.pow_pos (by decide)) hmpos
    have h6 : 2 ^ k * mersenne (k + 1) < 2 ^ k * 2 * mersenne (k + 1) := by
      have hmul : 2 ^ k * 2 * mersenne (k + 1) = 2 * (2 ^ k * mersenne (k + 1)) := by ring
      rw [hmul]
      exact lt_two_mul_self h5
    have hmP' : 2 ^ j * mersenne (j + 1) ≤ 2 ^ k * mersenne (k + 1) := hmP
    exact not_le_of_gt h6 (le_trans h4 hmP')
  calc _ ≤ ((((Finset.range (k + 1)).image (fun j => 2 ^ j * mersenne (j + 1)) : Finset ℕ)
          : Set ℕ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range (k + 1)).image (fun j => 2 ^ j * mersenne (j + 1))).card :=
        Set.ncard_coe_finset _
    _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
    _ = k + 1 := Finset.card_range _

private lemma bound_c_of_pow_three {s c e a v : ℕ}
    (ha : a ≤ e) (h3 : 2 ^ (23 - 2 * v) < 3 ^ a) (hv : 2 * v ≤ 23)
    (hlt : 3 ^ e * (2 * c + 1) ^ 2 < 2 ^ (2 * s + 25)) :
    c < 2 ^ (s + v) := by
  by_contra hge
  push Not at hge
  have h1 : 2 ^ (s + v + 1) ≤ 2 * c + 1 := by
    have h2c : 2 * 2 ^ (s + v) ≤ 2 * c := Nat.mul_le_mul_left 2 hge
    rw [← pow_succ'] at h2c
    exact le_trans h2c (Nat.le_succ _)
  have h2 : 2 ^ (2 * s + 2 * v + 2) ≤ (2 * c + 1) ^ 2 := by
    calc 2 ^ (2 * s + 2 * v + 2) = (2 ^ (s + v + 1)) ^ 2 := by
          rw [← pow_mul]; congr 1; omega
      _ ≤ (2 * c + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3e : 3 ^ a ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) ha
  have hbig : 2 ^ (2 * s + 25) < 3 ^ e * (2 * c + 1) ^ 2 := by
    calc 2 ^ (2 * s + 25) = 2 ^ (23 - 2 * v) * 2 ^ (2 * s + 2 * v + 2) := by
          rw [← pow_add]; congr 1; omega
      _ < 3 ^ a * 2 ^ (2 * s + 2 * v + 2) :=
          Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by decide))
      _ ≤ 3 ^ e * (2 * c + 1) ^ 2 := Nat.mul_le_mul h3e h2
  exact absurd (lt_trans hlt hbig) (lt_irrefl _)

private def oddBox (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 ^ (s + 11))) ×ˢ {1}) ∪
  ((Finset.range (2 ^ (s + 10))) ×ˢ {3}) ∪
  ((Finset.range (2 ^ (s + 8))) ×ˢ (Finset.Ico 5 15)) ∪
  ((Finset.range (2 ^ s)) ×ˢ (Finset.Ico 15 (2 * s + 25)))

private lemma mem_oddBox_of_decomp {s q e b : ℕ} (hq3 : 3 ≤ q) (he_odd : Odd e)
    (hb_odd : Odd b) (hmlt : q ^ e * b ^ 2 < 2 ^ (2 * s + 25)) :
    (b / 2, e) ∈ oddBox s := by
  have hb_eq : 2 * (b / 2) + 1 = b := by
    rcases hb_odd with ⟨r, rfl⟩
    omega
  have h3eb : 3 ^ e * (2 * (b / 2) + 1) ^ 2 < 2 ^ (2 * s + 25) := by
    rw [hb_eq]
    calc 3 ^ e * b ^ 2 ≤ q ^ e * b ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq3 e)
      _ < 2 ^ (2 * s + 25) := hmlt
  have he_lt : e < 2 * s + 25 := by
    by_contra hge
    push Not at hge
    have h1 : 2 ^ (2 * s + 25) ≤ 3 ^ e := by
      calc 2 ^ (2 * s + 25) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
        _ ≤ 3 ^ e := Nat.pow_le_pow_left (by decide) e
    have h2 : 0 < (2 * (b / 2) + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    have h3 : 3 ^ e ≤ 3 ^ e * (2 * (b / 2) + 1) ^ 2 := Nat.le_mul_of_pos_right _ h2
    exact absurd (lt_of_le_of_lt (le_trans h1 h3) h3eb) (lt_irrefl _)
  have he_cases : e = 1 ∨ e = 3 ∨ (5 ≤ e ∧ e < 15) ∨ (15 ≤ e ∧ e < 2 * s + 25) := by
    rcases he_odd with ⟨r, rfl⟩
    omega
  unfold oddBox
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range,
    Finset.mem_singleton, Finset.mem_Ico]
  rcases he_cases with rfl | rfl | ⟨he5, he15⟩ | ⟨he15, hehi⟩
  · have hc : b / 2 < 2 ^ (s + 11) :=
      bound_c_of_pow_three (s := s) (a := 1) (v := 11) (by norm_num) (by norm_num) (by norm_num) h3eb
    exact Or.inl (Or.inl (Or.inl ⟨hc, rfl⟩))
  · have hc : b / 2 < 2 ^ (s + 10) :=
      bound_c_of_pow_three (s := s) (a := 3) (v := 10) (by norm_num) (by norm_num) (by norm_num) h3eb
    exact Or.inl (Or.inl (Or.inr ⟨hc, rfl⟩))
  · have hc : b / 2 < 2 ^ (s + 8) :=
      bound_c_of_pow_three (s := s) (a := 5) (v := 8) he5 (by norm_num) (by norm_num) h3eb
    exact Or.inl (Or.inr ⟨hc, he5, he15⟩)
  · have hc : b / 2 < 2 ^ s := by
      simpa using
        bound_c_of_pow_three (s := s) (a := 15) (v := 0) he15 (by norm_num) (by norm_num) h3eb
    exact Or.inr ⟨hc, he15, hehi⟩

private lemma card_oddBox_le (s : ℕ) : (oddBox s).card ≤ (5642 + 2 * s) * 2 ^ s := by
  let A1 : Finset (ℕ × ℕ) := (Finset.range (2 ^ (s + 11))) ×ˢ {1}
  let A2 : Finset (ℕ × ℕ) := (Finset.range (2 ^ (s + 10))) ×ˢ {3}
  let A3 : Finset (ℕ × ℕ) := (Finset.range (2 ^ (s + 8))) ×ˢ (Finset.Ico 5 15)
  let A4 : Finset (ℕ × ℕ) := (Finset.range (2 ^ s)) ×ˢ (Finset.Ico 15 (2 * s + 25))
  have hu : (oddBox s).card ≤ A1.card + A2.card + A3.card + A4.card := by
    change (A1 ∪ A2 ∪ A3 ∪ A4).card ≤ _
    calc (A1 ∪ A2 ∪ A3 ∪ A4).card
        ≤ (A1 ∪ A2 ∪ A3).card + A4.card := Finset.card_union_le _ _
      _ ≤ (A1 ∪ A2).card + A3.card + A4.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ A1.card + A2.card + A3.card + A4.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have h1 : A1.card = 2048 * 2 ^ s := by
    dsimp only [A1]
    rw [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one, pow_add]
    ring
  have h2 : A2.card = 1024 * 2 ^ s := by
    dsimp only [A2]
    rw [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one, pow_add]
    ring
  have h3 : A3.card = 2560 * 2 ^ s := by
    dsimp only [A3]
    rw [Finset.card_product, Finset.card_range, Nat.card_Ico, pow_add]
    ring
  have h4 : A4.card = (2 * s + 10) * 2 ^ s := by
    dsimp only [A4]
    rw [Finset.card_product, Finset.card_range, Nat.card_Ico, mul_comm]
    rfl
  rw [h1, h2, h3, h4] at hu
  linarith

private lemma odd_perfect_card_le (s : ℕ) :
    Set.ncard {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
        m ≤ 2 ^ (s + 12) * (2 ^ (s + 12 + 1) - 1)) ∧ Odd m} ≤
      (5642 + 2 * s) * 2 ^ s := by
  classical
  set X := 2 ^ (s + 12) * (2 ^ (s + 12 + 1) - 1)
  set S_odd : Set ℕ := {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ X) ∧ Odd m}
  have hfin : S_odd.Finite := (Set.finite_Iic X).subset (fun _ hm => hm.1.2)
  have hXlt : X < 2 ^ (2 * s + 25) := by
    have h1 : 2 ^ (s + 12 + 1) - 1 < 2 ^ (s + 12 + 1) :=
      Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
    calc X = 2 ^ (s + 12) * (2 ^ (s + 12 + 1) - 1) := rfl
      _ < 2 ^ (s + 12) * 2 ^ (s + 12 + 1) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
      _ = 2 ^ (2 * s + 25) := by rw [← pow_add]; congr 1; omega
  have hex : ∀ m ∈ hfin.toFinset,
      ∃ q e b : ℕ, q.Prime ∧ 3 ≤ q ∧ Odd e ∧ Odd b ∧
        m = q ^ e * b ^ 2 ∧
        ArithmeticFunction.sigma 1 (q ^ e) * ArithmeticFunction.sigma 1 (b ^ 2) = 2 * m := by
    intro m hm
    have hm' : m ∈ S_odd := hfin.mem_toFinset.mp hm
    exact odd_perfect_decomp hm'.2 hm'.1.1.2
  choose q e b hq hq3 he_odd hb_odd hm_eq hsig using hex
  let φ : ℕ → ℕ × ℕ := fun m =>
    if hm : m ∈ hfin.toFinset then (b m hm / 2, e m hm) else (0, 0)
  have hmaps : ∀ m ∈ hfin.toFinset, φ m ∈ oddBox s := by
    intro m hm
    simp only [φ, dif_pos hm]
    have hmX : m ≤ X := (hfin.mem_toFinset.mp hm).1.2
    have hmlt : q m hm ^ e m hm * b m hm ^ 2 < 2 ^ (2 * s + 25) :=
      (hm_eq m hm) ▸ lt_of_le_of_lt hmX hXlt
    exact mem_oddBox_of_decomp (hq3 m hm) (he_odd m hm) (hb_odd m hm) hmlt
  have hinj : Set.InjOn φ (hfin.toFinset : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    have hm₁' : m₁ ∈ hfin.toFinset := Finset.mem_coe.mp hm₁
    have hm₂' : m₂ ∈ hfin.toFinset := Finset.mem_coe.mp hm₂
    simp only [φ, dif_pos hm₁', dif_pos hm₂', Prod.mk.injEq] at hEq
    have he_eq : e m₁ hm₁' = e m₂ hm₂' := hEq.2
    have hb_eq : b m₁ hm₁' = b m₂ hm₂' := by
      have hdiv : b m₁ hm₁' / 2 = b m₂ hm₂' / 2 := hEq.1
      rcases hb_odd m₁ hm₁' with ⟨r₁, hr₁⟩
      rcases hb_odd m₂ hm₂' with ⟨r₂, hr₂⟩
      omega
    have he1 : 1 ≤ e m₁ hm₁' := by rcases he_odd m₁ hm₁' with ⟨r, hr⟩; omega
    have hb1 : 1 ≤ b m₁ hm₁' := by rcases hb_odd m₁ hm₁' with ⟨r, hr⟩; omega
    have hs1 : ArithmeticFunction.sigma 1 (q m₁ hm₁' ^ e m₁ hm₁') *
        ArithmeticFunction.sigma 1 (b m₁ hm₁' ^ 2) =
        2 * (q m₁ hm₁' ^ e m₁ hm₁' * b m₁ hm₁' ^ 2) :=
      (hsig m₁ hm₁').trans (congrArg (2 * ·) (hm_eq m₁ hm₁'))
    have hs2 : ArithmeticFunction.sigma 1 (q m₂ hm₂' ^ e m₁ hm₁') *
        ArithmeticFunction.sigma 1 (b m₁ hm₁' ^ 2) =
        2 * (q m₂ hm₂' ^ e m₁ hm₁' * b m₁ hm₁' ^ 2) := by
      have h := (hsig m₂ hm₂').trans (congrArg (2 * ·) (hm_eq m₂ hm₂'))
      rwa [← he_eq, ← hb_eq] at h
    have hq_eq : q m₁ hm₁' = q m₂ hm₂' :=
      prime_unique_of_sigma_eq (hq m₁ hm₁') (hq m₂ hm₂') he1 hb1 hs1 hs2
    calc m₁ = q m₁ hm₁' ^ e m₁ hm₁' * b m₁ hm₁' ^ 2 := hm_eq m₁ hm₁'
      _ = q m₂ hm₂' ^ e m₂ hm₂' * b m₂ hm₂' ^ 2 := by rw [hq_eq, he_eq, hb_eq]
      _ = m₂ := (hm_eq m₂ hm₂').symm
  have hcard_le : hfin.toFinset.card ≤ (oddBox s).card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Set.ncard_eq_toFinset_card S_odd hfin]
  exact le_trans hcard_le (card_oddBox_le s)

private lemma not_dvd_of_shift (s : ℕ) (hs : 3 * s + 5656 < 8192)
    (hodd : ∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧
      m ≤ 2 ^ (s + 12) * (2 ^ (s + 12 + 1) - 1)) :
    ¬ (2 ^ (s + 12 + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
        m ≤ 2 ^ (s + 12) * (2 ^ (s + 12 + 1) - 1)} := by
  set X := 2 ^ (s + 12) * (2 ^ (s + 12 + 1) - 1)
  set S : Set ℕ := {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ X}
  set S_even : Set ℕ := {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ X) ∧ Even m}
  set S_odd : Set ℕ := {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ X) ∧ Odd m}
  have hfin : S.Finite := (Set.finite_Iic X).subset (fun _ hm => hm.2)
  have hpos : 0 < S.ncard := by
    rcases hodd with ⟨m₀, hm₀_odd, hm₀_sig, hm₀_le⟩
    have hm₀_ge : 1 ≤ m₀ := by rcases hm₀_odd with ⟨r, rfl⟩; omega
    exact (Set.ncard_pos hfin).mpr ⟨m₀, ⟨hm₀_ge, hm₀_sig⟩, hm₀_le⟩
  have hsub : S ⊆ S_even ∪ S_odd := by
    intro m hm
    rcases Nat.even_or_odd m with he | ho
    · exact Or.inl ⟨hm, he⟩
    · exact Or.inr ⟨hm, ho⟩
  have hfin_u : (S_even ∪ S_odd).Finite :=
    ((Set.finite_Iic X).subset (fun _ hm => hm.1.2)).union
      ((Set.finite_Iic X).subset (fun _ hm => hm.1.2))
  have hcard_sum : S.ncard ≤ S_even.ncard + S_odd.ncard :=
    le_trans (Set.ncard_le_ncard hsub hfin_u) (Set.ncard_union_le S_even S_odd)
  have heven_le : S_even.ncard ≤ s + 13 := even_perfect_card_le (s + 12)
  have hodd_le : S_odd.ncard ≤ (5642 + 2 * s) * 2 ^ s := odd_perfect_card_le s
  have hlt : S.ncard < 2 ^ (s + 12 + 1) - 1 := by
    have hp13 : 2 ^ (s + 12 + 1) = 8192 * 2 ^ s := by
      rw [show s + 12 + 1 = s + 13 by omega, pow_add]
      ring
    have h2pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have hbound1 : s + 14 ≤ (s + 14) * 2 ^ s := Nat.le_mul_of_pos_right _ (by omega)
    have hbound2 : (3 * s + 5656) * 2 ^ s < 8192 * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right hs (by omega)
    have hsum : S.ncard + 1 ≤ (3 * s + 5656) * 2 ^ s := by
      have : S.ncard + 1 ≤ (s + 14) + (5642 + 2 * s) * 2 ^ s := by omega
      calc S.ncard + 1 ≤ (s + 14) + (5642 + 2 * s) * 2 ^ s := this
        _ ≤ (s + 14) * 2 ^ s + (5642 + 2 * s) * 2 ^ s := Nat.add_le_add_right hbound1 _
        _ = (3 * s + 5656) * 2 ^ s := by ring
    rw [hp13]
    omega
  intro hdvd
  have hle := Nat.le_of_dvd hpos hdvd
  exact not_le_of_gt hlt hle

private lemma not_dvd_of_ge_12 (k s : ℕ) (hks : k = s + 12) (hs : 3 * s + 5656 < 8192)
    (hodd : ∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧
      m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) :
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
        m ≤ 2 ^ k * (2 ^ (k + 1) - 1)} := by
  subst hks
  exact not_dvd_of_shift s hs hodd

theorem OMA.solution : OMA.R_oeis_a379725_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a379725_R1_H2_R1_H2_R1.H1
  intro k hlo hhi hp hodd
  have hk : k = 520 := eq_520_of_mersenne_prime hlo hhi hp
  exact not_dvd_of_ge_12 k 508 (by omega) (by decide) hodd
