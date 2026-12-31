import OMAStatements.S_mo_414497_c2

namespace OMA.P_mo_414497_c2

open OMA.S_mo_414497_c2

private lemma totient_mul_prod_pf (n : ℕ) (_hn : n ≠ 0) :
    (Nat.totient n : ℤ) * ∏ p ∈ n.primeFactors, (p : ℤ) =
      (n : ℤ) * ∏ p ∈ n.primeFactors, ((p : ℤ) - 1) := by
  have hq := Nat.totient_eq_mul_prod_factors n
  have hpos : ∀ p ∈ n.primeFactors, (p : ℚ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod_ne : (∏ p ∈ n.primeFactors, (p : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have h1 : (Nat.totient n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    rw [hq, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 := hpos p hp
    field_simp [hp0]
  have h1Z : (((Nat.totient n : ℤ) * ∏ p ∈ n.primeFactors, (p : ℤ) : ℤ) : ℚ) =
      (((n : ℤ) * ∏ p ∈ n.primeFactors, ((p : ℤ) - 1) : ℤ) : ℚ) := by
    simpa [Int.cast_prod, Int.cast_mul, Int.cast_sub] using h1
  exact Int.cast_injective h1Z

private lemma totient_pow_mobius (k n : ℕ) (hn : 1 ≤ n) :
    (Nat.totient n : ℤ) ^ k =
      ∑ a ∈ n.divisors, totientWeight k a * ((n / a : ℕ) : ℤ) ^ k := by
  have hn0 : n ≠ 0 := by omega
  let S := n.primeFactors
  let P : ℕ := ∏ p ∈ S, p
  have hP_dvd : P ∣ n := Nat.prod_primeFactors_dvd n
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_ne : (P : ℤ) ≠ 0 := by exact_mod_cast hP_pos.ne'
  obtain ⟨m, hm⟩ := hP_dvd
  have hbase : (Nat.totient n : ℤ) * (P : ℤ) = (n : ℤ) * ∏ p ∈ S, ((p : ℤ) - 1) := by
    have := totient_mul_prod_pf n hn0
    simpa [P, S] using this
  have hpow : (Nat.totient n : ℤ) ^ k * (P : ℤ) ^ k =
      (n : ℤ) ^ k * ∏ p ∈ S, ((p : ℤ) - 1) ^ k := by
    rw [← mul_pow, hbase, mul_pow, Finset.prod_pow]
  have hexp : ∏ p ∈ S, ((p : ℤ) - 1) ^ k =
      ∑ T ∈ S.powerset,
        (∏ p ∈ T, (-((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k))) *
          ∏ p ∈ S \ T, (p : ℤ) ^ k := by
    have hrew : ∀ p ∈ S, ((p : ℤ) - 1) ^ k =
        (-((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)) + (p : ℤ) ^ k := fun p _ => by ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_add]
  have hmul_sum : (Nat.totient n : ℤ) ^ k * (P : ℤ) ^ k =
      (∑ T ∈ S.powerset,
        totientWeight k (∏ p ∈ T, p) * ((n / ∏ p ∈ T, p : ℕ) : ℤ) ^ k) * (P : ℤ) ^ k := by
    rw [hpow, hexp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    set a := ∏ p ∈ T, p
    have ha_primes : ∀ p ∈ T, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (hTS hp)
    have ha_pf : a.primeFactors = T := by
      ext p; constructor
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hqT, hpdq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
        have hqp := ha_primes q hqT
        rwa [((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpdq)]
      · intro hp
        exact Nat.mem_primeFactors.mpr ⟨ha_primes p hp, Finset.dvd_prod_of_mem _ hp,
          (Finset.prod_pos fun q hq => (ha_primes q hq).pos).ne'⟩
    have hmu : ArithmeticFunction.moebius a = (-1) ^ T.card := by
      have hgen : ∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p) →
          ArithmeticFunction.moebius (∏ p ∈ U, p) = (-1) ^ U.card := by
        intro U; classical
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert p U hpU ih =>
          intro hpr
          have hpp := hpr p (Finset.mem_insert_self p U)
          have hUpr : ∀ q ∈ U, Nat.Prime q := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime p (∏ q ∈ U, q) := by
            refine Nat.Coprime.prod_right fun q hq => ?_
            have hqp := hUpr q hq
            exact (hpp.coprime_iff_not_dvd).mpr fun hd =>
              hpU ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd ▸ hq)
          rw [Finset.prod_insert hpU, Finset.card_insert_of_notMem hpU, pow_succ',
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hpp, ih hUpr]
      exact hgen T ha_primes
    have ha_mul : a * ∏ p ∈ S \ T, p = P := by rw [mul_comm]; exact Finset.prod_sdiff hTS
    have ha_dvd_n : a ∣ n := dvd_trans ⟨∏ p ∈ S \ T, p, ha_mul.symm⟩ ⟨m, hm⟩
    have hdiv : ((n / a : ℕ) : ℤ) * (a : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel ha_dvd_n
    have hP_eq : (P : ℤ) = (a : ℤ) * ∏ p ∈ S \ T, (p : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) ha_mul.symm
      simpa [Nat.cast_prod] using this
    have hw : totientWeight k a = ∏ p ∈ T, (-((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)) := by
      unfold totientWeight
      rw [hmu, ha_pf, Finset.prod_neg]
    rw [hw]
    have hfact : (∏ p ∈ S \ T, (p : ℤ) ^ k) * (a : ℤ) ^ k = (P : ℤ) ^ k := by
      rw [Finset.prod_pow, ← mul_pow, mul_comm, ← hP_eq]
    calc (n : ℤ) ^ k * ((∏ p ∈ T, -((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)) * ∏ p ∈ S \ T, (p : ℤ) ^ k)
        = (∏ p ∈ T, -((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)) * (((n / a : ℕ) : ℤ) * (a : ℤ)) ^ k *
            ∏ p ∈ S \ T, (p : ℤ) ^ k := by rw [hdiv]; ring
      _ = (∏ p ∈ T, -((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)) * ((n / a : ℕ) : ℤ) ^ k *
            ((∏ p ∈ S \ T, (p : ℤ) ^ k) * (a : ℤ) ^ k) := by rw [mul_pow]; ring
      _ = (∏ p ∈ T, -((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)) * ((n / a : ℕ) : ℤ) ^ k * (P : ℤ) ^ k := by
          rw [hfact]
  have hPpow_ne : (P : ℤ) ^ k ≠ 0 := pow_ne_zero k hP_ne
  have hsum_powerset := mul_right_cancel₀ hPpow_ne hmul_sum
  rw [hsum_powerset]
  have hsqf_eq : ∑ T ∈ S.powerset,
      totientWeight k (∏ p ∈ T, p) * ((n / ∏ p ∈ T, p : ℕ) : ℤ) ^ k =
      ∑ a ∈ n.divisors.filter Squarefree, totientWeight k a * ((n / a : ℕ) : ℤ) ^ k := by
    refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
    · intro T hT
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have ha_primes : ∀ p ∈ T, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (hTS hp)
      set a := ∏ p ∈ T, p
      have ha_dvd : a ∣ n := dvd_trans ⟨∏ p ∈ S \ T, p, by rw [mul_comm]; exact (Finset.prod_sdiff hTS).symm⟩ ⟨m, hm⟩
      have ha_pf : a.primeFactors = T := by
        ext p; constructor
        · intro hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          obtain ⟨q, hqT, hpdq⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
          rwa [(Nat.prime_dvd_prime_iff_eq hpp (ha_primes q hqT)).mp hpdq]
        · intro hp
          exact Nat.mem_primeFactors.mpr ⟨ha_primes p hp, Finset.dvd_prod_of_mem _ hp,
            (Finset.prod_pos fun q hq => (ha_primes q hq).pos).ne'⟩
      have ha_sqf : Squarefree a := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        have hp_pf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hp, dvd_trans (dvd_mul_right p p) hpp,
            (Finset.prod_pos fun q hq => (ha_primes q hq).pos).ne'⟩
        rw [ha_pf] at hp_pf
        change p * p ∣ ∏ q ∈ T, q at hpp
        rw [(Finset.mul_prod_erase T (fun q => q) hp_pf).symm] at hpp
        obtain ⟨q, hqE, hpdq⟩ := hp.prime.exists_mem_finset_dvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hpp)
        have heq := (Nat.prime_dvd_prime_iff_eq hp (ha_primes q (Finset.mem_of_mem_erase hqE))).mp hpdq
        exact (Finset.mem_erase.mp hqE).1 heq.symm
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha_dvd, hn0⟩, ha_sqf⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hpf : ∀ T ∈ S.powerset, (∏ p ∈ T, p).primeFactors = T := fun T hT => by
        have ha_primes : ∀ p ∈ T, Nat.Prime p := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
        ext p; constructor
        · intro hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          obtain ⟨q, hqT, hpdq⟩ := hpp.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hp)
          rwa [(Nat.prime_dvd_prime_iff_eq hpp (ha_primes q hqT)).mp hpdq]
        · intro hp
          exact Nat.mem_primeFactors.mpr ⟨ha_primes p hp, Finset.dvd_prod_of_mem _ hp,
            (Finset.prod_pos fun q hq => (ha_primes q hq).pos).ne'⟩
      rw [← hpf T₁ hT₁, ← hpf T₂ hT₂, heq]
    · intro a ha
      obtain ⟨hd, hsqf⟩ := Finset.mem_filter.mp ha
      obtain ⟨had, _⟩ := Nat.mem_divisors.mp hd
      refine ⟨a.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono had hn0), ?_⟩
      exact Nat.prod_primeFactors_of_squarefree hsqf
    · intro _ _; rfl
  rw [hsqf_eq]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
  have hnsqf : ¬ Squarefree a := fun h => hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
  unfold totientWeight
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsqf]; simp

private lemma abs_totientWeight_le (k a : ℕ) : |totientWeight k a| ≤ (a : ℤ) ^ k := by
  by_cases hsqf : Squarefree a
  · unfold totientWeight
    rw [abs_mul, ArithmeticFunction.moebius_apply_of_squarefree hsqf]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hprod_le : |∏ p ∈ a.primeFactors, ((p : ℤ) ^ k - ((p : ℤ) - 1) ^ k)| ≤
        ∏ p ∈ a.primeFactors, (p : ℤ) ^ k := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod (fun p _ => abs_nonneg _) fun p hp => ?_
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      have hnn : 0 ≤ (p : ℤ) ^ k - ((p : ℤ) - 1) ^ k := by
        have := pow_le_pow_left₀ (by linarith : (0 : ℤ) ≤ p - 1) (by linarith : (p : ℤ) - 1 ≤ p) k
        linarith
      rw [abs_of_nonneg hnn]
      have : 0 ≤ ((p : ℤ) - 1) ^ k := pow_nonneg (by linarith) k
      linarith
    have ha_eq : ∏ p ∈ a.primeFactors, (p : ℤ) ^ k = (a : ℤ) ^ k := by
      rw [Finset.prod_pow]
      have hnat : ∏ p ∈ a.primeFactors, (p : ℤ) = (a : ℤ) := by
        simpa [Nat.cast_prod] using congrArg (Nat.cast (R := ℤ)) (Nat.prod_primeFactors_of_squarefree hsqf)
      rw [hnat]
    linarith
  · unfold totientWeight
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf, zero_mul, abs_zero]
    positivity

private lemma summable_pow_div_pow (x : ℝ) (hx : 1 < x) (k : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k / x ^ (n + 1)) := by
  have hr : ‖x⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ hx
  have h1 := summable_pow_mul_geometric_of_norm_lt_one k hr
  have hshift := h1.comp_injective Nat.succ_injective
  refine hshift.congr fun n => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, inv_pow, div_eq_mul_inv]

private lemma summable_prod_lambert (x : ℝ) (hx : 1 < x) (k : ℕ) :
    Summable (fun p : ℕ × ℕ =>
      (totientWeight k (p.1 + 1) : ℝ) * (((p.2 + 1 : ℕ) : ℝ) ^ k / x ^ ((p.1 + 1) * (p.2 + 1)))) := by
  let g : ℕ × ℕ → ℝ := fun p =>
    (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ k / x ^ ((p.1 + 1) * (p.2 + 1))
  have hg_nn : ∀ p, 0 ≤ g p := fun p => by positivity
  have hg_sum : Summable g := by
    have hmaj := summable_pow_div_pow x hx (k + 1)
    let fidx : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
    refine summable_of_sum_le (c := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k + 1) / x ^ (n + 1)) hg_nn fun s => ?_
    have hgrp := Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image fidx) (g := fidx)
      (fun p hp => Finset.mem_image_of_mem fidx hp) g
    rw [← hgrp]
    calc ∑ n ∈ s.image fidx, ∑ p ∈ s.filter (fun p => fidx p = n), g p
        ≤ ∑ n ∈ s.image fidx, ((n + 1 : ℕ) : ℝ) ^ (k + 1) / x ^ (n + 1) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hval : ∀ p ∈ s.filter (fun p => fidx p = n),
              g p = ((n + 1 : ℕ) : ℝ) ^ k / x ^ (n + 1) := by
            intro p hp
            have hfn : (p.1 + 1) * (p.2 + 1) - 1 = n := (Finset.mem_filter.mp hp).2
            have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            have heq : (p.1 + 1) * (p.2 + 1) = n + 1 := by omega
            dsimp only [g]; rw [heq]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
          have hcard : (s.filter (fun p => fidx p = n)).card ≤ n + 1 := by
            have hinj : Set.InjOn Prod.fst (s.filter (fun p => fidx p = n) : Set (ℕ × ℕ)) := by
              intro p₁ hp₁ p₂ hp₂ hf
              have h1 : (p₁.1 + 1) * (p₁.2 + 1) = n + 1 := by
                have hf1 : (p₁.1 + 1) * (p₁.2 + 1) - 1 = n := (Finset.mem_filter.mp hp₁).2
                have hp1 : 0 < (p₁.1 + 1) * (p₁.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
                omega
              have h2 : (p₂.1 + 1) * (p₂.2 + 1) = n + 1 := by
                have hf2 : (p₂.1 + 1) * (p₂.2 + 1) - 1 = n := (Finset.mem_filter.mp hp₂).2
                have hp2 : 0 < (p₂.1 + 1) * (p₂.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
                omega
              rw [hf] at h1
              have hsnd := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p₂.1) (h1.trans h2.symm)
              exact Prod.ext hf (by omega)
            have hsub : (s.filter (fun p => fidx p = n)).image Prod.fst ⊆ Finset.range (n + 1) := by
              intro a ha
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
              have h1 : (p.1 + 1) * (p.2 + 1) = n + 1 := by
                have hfp : (p.1 + 1) * (p.2 + 1) - 1 = n := (Finset.mem_filter.mp hp).2
                have hpp : 0 < (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
                omega
              have hle : p.1 + 1 ≤ (p.1 + 1) * (p.2 + 1) :=
                Nat.le_mul_of_pos_right _ (Nat.succ_pos p.2)
              exact Finset.mem_range.mpr (by omega)
            calc (s.filter (fun p => fidx p = n)).card
                = ((s.filter (fun p => fidx p = n)).image Prod.fst).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.range (n + 1)).card := Finset.card_le_card hsub
              _ = n + 1 := Finset.card_range _
          have hcardR : ((s.filter (fun p => fidx p = n)).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast hcard
          calc ((s.filter (fun p => fidx p = n)).card : ℝ) * (((n + 1 : ℕ) : ℝ) ^ k / x ^ (n + 1))
              ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ k / x ^ (n + 1)) :=
                mul_le_mul_of_nonneg_right hcardR (by positivity)
            _ = ((n + 1 : ℕ) : ℝ) ^ (k + 1) / x ^ (n + 1) := by rw [pow_succ']; ring
      _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k + 1) / x ^ (n + 1) :=
          hmaj.sum_le_tsum (s.image fidx) fun _ _ => by positivity
  refine Summable.of_norm_bounded hg_sum fun p => ?_
  have hden_nn : 0 ≤ (((p.2 + 1 : ℕ) : ℝ) ^ k / x ^ ((p.1 + 1) * (p.2 + 1))) :=
    div_nonneg (by positivity) (pow_nonneg (by linarith) _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hden_nn]
  have hw := abs_totientWeight_le k (p.1 + 1)
  have hwR : |(totientWeight k (p.1 + 1) : ℝ)| ≤ ((p.1 + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hw
  have hmul : ((p.1 + 1 : ℕ) : ℝ) ^ k * (((p.2 + 1 : ℕ) : ℝ) ^ k / x ^ ((p.1 + 1) * (p.2 + 1))) = g p := by
    dsimp [g]; push_cast; rw [mul_pow]; ring
  calc |(totientWeight k (p.1 + 1) : ℝ)| * (((p.2 + 1 : ℕ) : ℝ) ^ k / x ^ ((p.1 + 1) * (p.2 + 1)))
      ≤ ((p.1 + 1 : ℕ) : ℝ) ^ k * (((p.2 + 1 : ℕ) : ℝ) ^ k / x ^ ((p.1 + 1) * (p.2 + 1))) :=
        mul_le_mul_of_nonneg_right hwR hden_nn
    _ = g p := hmul

private lemma inner_sum_k1 (y : ℝ) (hy : 1 < y) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) / y ^ (m + 1)) = y / (y - 1) ^ 2 := by
  have hr : ‖y⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ hy
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hshift := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hshift
  have hval := hshift.tsum_eq
  have heq : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) / y ^ (m + 1)) =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (y⁻¹) ^ (m + 1) := by
    congr 1; funext m; rw [inv_pow, div_eq_mul_inv]
  rw [heq, hval]
  have hy0 : y ≠ 0 := by linarith
  have hy1 : y - 1 ≠ 0 := by linarith
  field_simp [hy0, hy1]

private lemma inner_sum_k2 (y : ℝ) (hy : 1 < y) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)) = y * (y + 1) / (y - 1) ^ 3 := by
  have hs2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)) := summable_pow_div_pow y hy 2
  have hs1 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / y ^ (m + 1)) := by
    simpa using summable_pow_div_pow y hy 1
  have hs0 : Summable (fun m : ℕ => (1 : ℝ) / y ^ (m + 1)) := by
    simpa using summable_pow_div_pow y hy 0
  have htel : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)) -
      y⁻¹ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)) =
      y⁻¹ + 2 * y⁻¹ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) / y ^ (m + 1)) +
        y⁻¹ * (∑' m : ℕ, (1 : ℝ) / y ^ (m + 1)) := by
    have hsplit := hs2.tsum_eq_zero_add
    have hy0 : y ≠ 0 := by linarith
    have hpow2 : ∀ m : ℕ, y ^ (m + 2) = y * y ^ (m + 1) := fun m => by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
    have hshift_eq : y⁻¹ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)) =
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 2) := by
      rw [← tsum_mul_left]; congr 1; funext m; rw [hpow2 m]; field_simp [hy0]
    have hs2_sh : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ 2 / y ^ (m + 2)) :=
      hs2.comp_injective Nat.succ_injective
    have hs2_m : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 2)) :=
      (hs2.mul_left y⁻¹).congr fun m => by rw [hpow2 m]; field_simp [hy0]
    have hadd : (∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 / y ^ (m + 2)) -
        (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 2)) =
        ∑' m : ℕ, (2 * ((m + 1 : ℕ) : ℝ) + 1) / y ^ (m + 2) := by
      rw [← hs2_sh.tsum_sub hs2_m]
      congr 1; funext m; push_cast; ring
    have hrhs : (∑' m : ℕ, (2 * ((m + 1 : ℕ) : ℝ) + 1) / y ^ (m + 2)) =
        2 * y⁻¹ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) / y ^ (m + 1)) +
          y⁻¹ * (∑' m : ℕ, (1 : ℝ) / y ^ (m + 1)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left (2 * y⁻¹)).tsum_add (hs0.mul_left y⁻¹)]
      congr 1; funext m; rw [hpow2 m]; field_simp [hy0]
    have hsplit' : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)) =
        y⁻¹ + ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 / y ^ (m + 2) := by
      simpa only [zero_add, Nat.cast_one, one_pow, pow_one, one_div] using hsplit
    calc (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)) -
            y⁻¹ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1))
        = y⁻¹ + ((∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 / y ^ (m + 2)) -
            (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 2))) := by
          rw [hshift_eq, hsplit']; ring
      _ = y⁻¹ + 2 * y⁻¹ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) / y ^ (m + 1)) +
            y⁻¹ * (∑' m : ℕ, (1 : ℝ) / y ^ (m + 1)) := by
          rw [hadd, hrhs]; ring
  have h1 := inner_sum_k1 y hy
  have h0 : (∑' m : ℕ, (1 : ℝ) / y ^ (m + 1)) = 1 / (y - 1) := by
    have hr : ‖y⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_lt_one_of_one_lt₀ hy
    have hs_geom : Summable (fun m : ℕ => (y⁻¹) ^ m) := summable_geometric_of_norm_lt_one hr
    have hsplit0 := hs_geom.tsum_eq_zero_add
    rw [tsum_geometric_of_norm_lt_one hr, pow_zero] at hsplit0
    have heq : (∑' m : ℕ, (1 : ℝ) / y ^ (m + 1)) = ∑' m : ℕ, (y⁻¹) ^ (m + 1) := by
      congr 1; funext m; rw [inv_pow, one_div]
    rw [heq, show (∑' m : ℕ, (y⁻¹) ^ (m + 1)) = (1 - y⁻¹)⁻¹ - 1 by linarith only [hsplit0]]
    have hy0 : y ≠ 0 := by linarith
    have hy1 : y - 1 ≠ 0 := by linarith
    field_simp [hy0, hy1]; ring
  rw [h1, h0] at htel
  have hy0 : y ≠ 0 := by linarith
  have hy1 : y - 1 ≠ 0 := by linarith
  set S2 := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 / y ^ (m + 1)
  have h1' : S2 * (1 - y⁻¹) = y⁻¹ + 2 * y⁻¹ * (y / (y - 1) ^ 2) + y⁻¹ * (1 / (y - 1)) := by
    linarith only [htel]
  have hrhs_eq : y⁻¹ + 2 * y⁻¹ * (y / (y - 1) ^ 2) + y⁻¹ * (1 / (y - 1)) =
      (y * (y + 1) / (y - 1) ^ 3) * (1 - y⁻¹) := by field_simp [hy0, hy1]; ring
  rw [hrhs_eq] at h1'
  have hne : 1 - y⁻¹ ≠ 0 := by
    intro h
    have hyi : y⁻¹ = 1 := by linarith only [h]
    have : y = 1 := by simpa using congrArg Inv.inv hyi
    linarith only [hy, this]
  exact mul_right_cancel₀ hne h1'

private lemma lambert_main (x : ℝ) (k : ℕ) (hx : 1 < x) (hk : 1 ≤ k) :
    Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) ∧
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) ∧
    Summable (fun a : ℕ => (totientWeight k (a + 1) : ℝ) *
      ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k / x ^ ((a + 1) * (m + 1)))) ∧
    (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) =
      ∑' a : ℕ, (totientWeight k (a + 1) : ℝ) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k / x ^ ((a + 1) * (m + 1))) ∧
    (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) <
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1) := by
  have hs_n := summable_pow_div_pow x hx k
  have hs_phi : Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs_n
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.totient_le (n + 1)) k
  have hprod := summable_prod_lambert x hx k
  have hs_outer : Summable (fun a : ℕ => (totientWeight k (a + 1) : ℝ) *
      ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k / x ^ ((a + 1) * (m + 1)))) := by
    have := hprod.prod
    refine this.congr fun a => ?_
    dsimp only; exact tsum_mul_left
  have hlambert : (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) =
      ∑' a : ℕ, (totientWeight k (a + 1) : ℝ) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k / x ^ ((a + 1) * (m + 1))) := by
    let F : ℕ × ℕ → ℝ := fun p =>
      (totientWeight k (p.1 + 1) : ℝ) * (((p.2 + 1 : ℕ) : ℝ) ^ k / x ^ ((p.1 + 1) * (p.2 + 1)))
    let fidx : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
    have hfib : (∑' p : ℕ × ℕ, F p) = ∑' n : ℕ, ∑' p : {p : ℕ × ℕ // fidx p = n}, F p.val := by
      let ef := Equiv.sigmaFiberEquiv fidx
      have hsig : Summable (fun s : Σ n : ℕ, {p : ℕ × ℕ // fidx p = n} => F s.2.val) :=
        ef.summable_iff.mpr hprod
      exact (ef.tsum_eq F).symm.trans (hsig.tsum_sigma' fun b => hsig.comp_injective fun a c h => (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq)
    have hprod_eq : (∑' p : ℕ × ℕ, F p) =
        ∑' a : ℕ, (totientWeight k (a + 1) : ℝ) *
          ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k / x ^ ((a + 1) * (m + 1))) := by
      rw [hprod.tsum_prod]
      congr 1; funext a; dsimp only; exact tsum_mul_left
    rw [← hprod_eq, hfib]
    congr 1; funext n
    let eDiv : (n + 1).divisors ≃ {p : ℕ × ℕ // fidx p = n} :=
      { toFun := fun d =>
          have hd_dvd : d.val ∣ n + 1 := (Nat.mem_divisors.mp d.property).1
          have hd_pos : 0 < d.val := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos n)
          have hq_pos : 0 < (n + 1) / d.val := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
          ⟨(d.val - 1, (n + 1) / d.val - 1), by
            dsimp [fidx]
            rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd_dvd]
            omega⟩
        invFun := fun p =>
          have hpos : 1 ≤ (p.val.1 + 1) * (p.val.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hmul : (p.val.1 + 1) * (p.val.2 + 1) = n + 1 := by have := p.property; dsimp [fidx] at this; omega
          ⟨p.val.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.val.2 + 1, hmul.symm⟩, Nat.succ_ne_zero n⟩⟩
        left_inv := fun d => by
          have hd_dvd : d.val ∣ n + 1 := (Nat.mem_divisors.mp d.property).1
          have hd_pos : 0 < d.val := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos n)
          exact Subtype.ext (Nat.sub_add_cancel hd_pos)
        right_inv := fun p => by
          have hpos : 1 ≤ (p.val.1 + 1) * (p.val.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hmul : (p.val.1 + 1) * (p.val.2 + 1) = n + 1 := by have := p.property; dsimp [fidx] at this; omega
          apply Subtype.ext; apply Prod.ext
          · simp
          · dsimp only
            rw [show (n + 1) / (p.val.1 + 1) = p.val.2 + 1 by rw [← hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]]
            simp }
    have hsum_fin : (∑' p : {p : ℕ × ℕ // fidx p = n}, F p.val) =
        ∑ d ∈ (n + 1).divisors, (totientWeight k d : ℝ) * ((((n + 1) / d : ℕ) : ℝ) ^ k / x ^ (n + 1)) := by
      rw [← eDiv.tsum_eq, tsum_fintype, ← Finset.sum_attach (n + 1).divisors]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hd_dvd : d.val ∣ n + 1 := (Nat.mem_divisors.mp d.property).1
      have hd_pos : 0 < d.val := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos n)
      have hq_pos : 0 < (n + 1) / d.val := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
      dsimp only [F, eDiv, Equiv.coe_fn_mk]
      rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd_dvd]
    rw [hsum_fin]
    have hmob := totient_pow_mobius k (n + 1) (Nat.succ_pos n)
    have hmobR : ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k =
        ∑ d ∈ (n + 1).divisors, (totientWeight k d : ℝ) * (((n + 1) / d : ℕ) : ℝ) ^ k := by
      have h := congrArg (Int.cast (R := ℝ)) hmob
      simp only [Int.cast_pow, Int.cast_natCast, Int.cast_sum, Int.cast_mul] at h
      exact h
    rw [hmobR, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hlt : (∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) <
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1) := by
    refine hs_phi.tsum_lt_tsum (i := 1) (fun n => ?_) ?_ hs_n
    · exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.totient_le (n + 1)) k)
        (by positivity)
    · have hphi2 : Nat.totient 2 = 1 := by decide
      rw [show (1 : ℕ) + 1 = 2 by omega, hphi2]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      rw [Nat.cast_one, one_pow]; exact_mod_cast Nat.one_lt_pow (by omega : k ≠ 0) (by omega : 1 < 2)
  exact ⟨hs_phi, hs_n, hs_outer, hlambert, hlt⟩

end OMA.P_mo_414497_c2

theorem OMA.solution : type_of% @OMA.S_mo_414497_c2.main := by
  refine ⟨fun x k hx hk => OMA.P_mo_414497_c2.lambert_main x k hx hk,
    fun x hx => ?_, fun x hx => ?_⟩
  · have h := (OMA.P_mo_414497_c2.lambert_main x 1 hx (by omega)).2.2.2.1
    simp only [pow_one] at h
    rw [h]; congr 1; funext a
    have hw : OMA.S_mo_414497_c2.totientWeight 1 (a + 1) = ArithmeticFunction.moebius (a + 1) := by
      unfold OMA.S_mo_414497_c2.totientWeight; simp
    rw [hw]; congr 1
    have hpow : ∀ m : ℕ, x ^ ((a + 1) * (m + 1)) = (x ^ (a + 1)) ^ (m + 1) := fun m => pow_mul x _ _
    simp_rw [hpow]
    exact OMA.P_mo_414497_c2.inner_sum_k1 (x ^ (a + 1)) (one_lt_pow₀ hx (by omega))
  · have h := (OMA.P_mo_414497_c2.lambert_main x 2 hx (by omega)).2.2.2.1
    rw [h]; congr 1; funext a; congr 1
    have hpow : ∀ m : ℕ, x ^ ((a + 1) * (m + 1)) = (x ^ (a + 1)) ^ (m + 1) := fun m => pow_mul x _ _
    simp_rw [hpow]
    exact OMA.P_mo_414497_c2.inner_sum_k2 (x ^ (a + 1)) (one_lt_pow₀ hx (by omega))
