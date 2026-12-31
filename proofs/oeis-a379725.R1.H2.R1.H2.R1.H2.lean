import OMAReductions.R_oeis_a379725_R1_H2_R1_H2_R1

-- Step oeis-a379725.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a379725.R1.H2.R1.H2.R1
-- Credit: @huurou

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

private noncomputable def oddPairs (M : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.range M ×ˢ Finset.range M).filter (fun p => 3 ^ p.1 * p.2 < M ∧ Odd p.2)

private lemma mem_oddPairs_iff {M : ℕ} {p : ℕ × ℕ} :
    p ∈ oddPairs M ↔ 3 ^ p.1 * p.2 < M ∧ Odd p.2 := by
  classical
  unfold oddPairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hlt, hb⟩
  have hb1 : 1 ≤ p.2 := by rcases hb with ⟨r, hr⟩; omega
  have h3pos : 1 ≤ 3 ^ p.1 := Nat.one_le_pow _ _ (by decide)
  have hjlt : p.1 < 3 ^ p.1 := Nat.lt_pow_self (by decide)
  have h3le : 3 ^ p.1 ≤ 3 ^ p.1 * p.2 := Nat.le_mul_of_pos_right _ (by omega)
  have hble : p.2 ≤ 3 ^ p.1 * p.2 := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨lt_of_lt_of_le hjlt (le_of_lt (lt_of_le_of_lt h3le hlt)), lt_of_le_of_lt hble hlt⟩

private lemma card_oddPairs_le : ∀ M : ℕ, (oddPairs M).card ≤ M := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM : M < 2
    · have hempty : oddPairs M = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases mem_oddPairs_iff.mp hp with ⟨hlt, hb⟩
        have hb1 : 1 ≤ p.2 := by rcases hb with ⟨r, hr⟩; omega
        have h3pos : 1 ≤ 3 ^ p.1 := Nat.one_le_pow _ _ (by decide)
        have h1 : 1 ≤ 3 ^ p.1 * p.2 := Nat.mul_le_mul h3pos hb1
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · push Not at hM
      let A := (oddPairs M).filter (fun p => p.1 = 0)
      let B := (oddPairs M).filter (fun p => p.1 ≠ 0)
      have hsub : oddPairs M ⊆ A ∪ B := by
        intro p hp
        rw [Finset.mem_union]
        by_cases h0 : p.1 = 0
        · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h0⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hp, h0⟩)
      have hcard_split : (oddPairs M).card ≤ A.card + B.card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
      have hA : A.card ≤ M / 2 := by
        have hmaps : ∀ p ∈ A, p.2 / 2 ∈ Finset.range (M / 2) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp', h0⟩
          rcases mem_oddPairs_iff.mp hp' with ⟨hlt, hb⟩
          rw [h0, pow_zero, one_mul] at hlt
          rw [Finset.mem_range]
          rcases hb with ⟨r, hr⟩
          omega
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 / 2) (A : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ hEq
          dsimp only at hEq
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨hp₁', h0₁⟩
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨hp₂', h0₂⟩
          rcases (mem_oddPairs_iff.mp hp₁').2 with ⟨r₁, hr₁⟩
          rcases (mem_oddPairs_iff.mp hp₂').2 with ⟨r₂, hr₂⟩
          exact Prod.ext (h0₁.trans h0₂.symm) (by omega)
        calc A.card ≤ (Finset.range (M / 2)).card :=
              Finset.card_le_card_of_injOn (fun p => p.2 / 2) hmaps hinj
          _ = M / 2 := Finset.card_range _
      have hB : B.card ≤ (M + 2) / 3 := by
        have hmaps : ∀ p ∈ B, (p.1 - 1, p.2) ∈ oddPairs ((M + 2) / 3) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp', hne⟩
          rcases mem_oddPairs_iff.mp hp' with ⟨hlt, hb⟩
          rw [mem_oddPairs_iff]
          dsimp only
          refine ⟨?_, hb⟩
          have hpow : 3 ^ p.1 = 3 * 3 ^ (p.1 - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
            rw [pow_succ']
          rw [hpow, mul_assoc] at hlt
          omega
        have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 - 1, p.2)) (B : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ hEq
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨_, hne₁⟩
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨_, hne₂⟩
          simp only [Prod.mk.injEq] at hEq
          exact Prod.ext (by omega) hEq.2
        calc B.card ≤ (oddPairs ((M + 2) / 3)).card :=
              Finset.card_le_card_of_injOn (fun p => (p.1 - 1, p.2)) hmaps hinj
          _ ≤ (M + 2) / 3 := ih ((M + 2) / 3) (by omega)
      omega

private lemma odd_perfect_card_le (k : ℕ) :
    Set.ncard {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧
        m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) ∧ Odd m} ≤ 2 ^ k := by
  classical
  set X := 2 ^ k * (2 ^ (k + 1) - 1)
  set S_odd : Set ℕ := {m : ℕ | ((1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ X) ∧ Odd m}
  have hfin : S_odd.Finite := (Set.finite_Iic X).subset (fun _ hm => hm.1.2)
  have hXlt : X < 2 * (2 ^ k) ^ 2 := by
    have h1 : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) :=
      Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
    calc X = 2 ^ k * (2 ^ (k + 1) - 1) := rfl
      _ < 2 ^ k * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
      _ = 2 * (2 ^ k) ^ 2 := by rw [pow_succ]; ring
  have hex : ∀ m ∈ hfin.toFinset,
      ∃ q e b : ℕ, q.Prime ∧ 3 ≤ q ∧ Odd e ∧ Odd b ∧
        m = q ^ e * b ^ 2 ∧
        ArithmeticFunction.sigma 1 (q ^ e) * ArithmeticFunction.sigma 1 (b ^ 2) = 2 * m := by
    intro m hm
    have hm' : m ∈ S_odd := hfin.mem_toFinset.mp hm
    exact odd_perfect_decomp hm'.2 hm'.1.1.2
  choose q e b hq hq3 he_odd hb_odd hm_eq hsig using hex
  let φ : ℕ → ℕ × ℕ := fun m =>
    if hm : m ∈ hfin.toFinset then (e m hm / 2, b m hm) else (0, 0)
  have hmaps : ∀ m ∈ hfin.toFinset, φ m ∈ oddPairs (2 ^ k) := by
    intro m hm
    simp only [φ, dif_pos hm]
    rw [mem_oddPairs_iff]
    dsimp only
    refine ⟨?_, hb_odd m hm⟩
    have hmX : m ≤ X := (hfin.mem_toFinset.mp hm).1.2
    have he_eq : 2 * (e m hm / 2) + 1 = e m hm := by
      rcases he_odd m hm with ⟨r, hr⟩
      omega
    have h3sq : 3 * (3 ^ (e m hm / 2) * b m hm) ^ 2 < 2 * (2 ^ k) ^ 2 := by
      have hpow : 3 * (3 ^ (e m hm / 2) * b m hm) ^ 2 = 3 ^ (e m hm) * b m hm ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (e m hm / 2) 2, ← mul_assoc, ← pow_succ', he_eq]
      rw [hpow]
      calc 3 ^ (e m hm) * b m hm ^ 2
          ≤ q m hm ^ (e m hm) * b m hm ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hq3 m hm) _)
        _ = m := (hm_eq m hm).symm
        _ ≤ X := hmX
        _ < 2 * (2 ^ k) ^ 2 := hXlt
    by_contra hge
    push Not at hge
    have hsq : (2 ^ k) ^ 2 ≤ (3 ^ (e m hm / 2) * b m hm) ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  have hinj : Set.InjOn φ (hfin.toFinset : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    have hm₁' : m₁ ∈ hfin.toFinset := Finset.mem_coe.mp hm₁
    have hm₂' : m₂ ∈ hfin.toFinset := Finset.mem_coe.mp hm₂
    simp only [φ, dif_pos hm₁', dif_pos hm₂', Prod.mk.injEq] at hEq
    have he_eq : e m₁ hm₁' = e m₂ hm₂' := by
      have hdiv : e m₁ hm₁' / 2 = e m₂ hm₂' / 2 := hEq.1
      rcases he_odd m₁ hm₁' with ⟨r₁, hr₁⟩
      rcases he_odd m₂ hm₂' with ⟨r₂, hr₂⟩
      omega
    have hb_eq : b m₁ hm₁' = b m₂ hm₂' := hEq.2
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
  have hcard_le : hfin.toFinset.card ≤ (oddPairs (2 ^ k)).card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Set.ncard_eq_toFinset_card S_odd hfin]
  exact le_trans hcard_le (card_oddPairs_le (2 ^ k))

private lemma add_two_lt_two_pow : ∀ {k : ℕ}, 3 ≤ k → k + 2 < 2 ^ k := by
  intro k
  induction k with
  | zero => omega
  | succ n ih =>
    intro hk
    by_cases hn : 3 ≤ n
    · have := ih hn
      rw [pow_succ]
      omega
    · have : n = 2 := by omega
      subst this
      norm_num

theorem OMA.solution : OMA.R_oeis_a379725_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a379725_R1_H2_R1_H2_R1.H2
  intro k hk _ hodd
  set X := 2 ^ k * (2 ^ (k + 1) - 1)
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
  have heven_le : S_even.ncard ≤ k + 1 := even_perfect_card_le k
  have hodd_le : S_odd.ncard ≤ 2 ^ k := odd_perfect_card_le k
  have hk2 : k + 2 < 2 ^ k := add_two_lt_two_pow (by omega)
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hlt : S.ncard < 2 ^ (k + 1) - 1 := by omega
  intro hdvd
  have hle := Nat.le_of_dvd hpos hdvd
  exact not_le_of_gt hlt hle
