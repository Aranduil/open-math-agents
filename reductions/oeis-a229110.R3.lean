import OMAStatements.S_oeis_a229110
import Mathlib

/-!
Reduction `oeis-a229110.R3` of A229110: sum of non-divisors of `n` reduced modulo `n`.

This strictly strengthens both `oeis-a229110.R1` and `oeis-a229110.R2` by proving:
1. For every even `n ≥ 1`, `a229110 n = 0 ↔ n = 1 ∨ Hemiperfect n` unconditionally.
2. For every odd `n > 1`, `a229110 n = 0 ↔ n ∣ sigmaFun n`, and `¬ Hemiperfect n`.
3. **Case `k = 2` (Euler's theorem for odd perfect numbers)**: any odd `n` with
   `sigmaFun n = 2 * n` has the form `n = p ^ e * m ^ 2` with `p` prime, `p % 4 = 1`,
   `e % 4 = 1`, `Nat.Coprime p m`, and at least `3` distinct prime factors
   (since `3/2 * 5/4 = 15/8 < 2`).
4. **Case odd `k ≥ 3` (odd multiperfect square theorem + 8-prime bound)**: any odd `n`
   with `sigmaFun n = k * n` for odd `k ≥ 3` is a perfect square (`∃ m, n = m ^ 2`) and
   has at least `8` distinct prime factors (since `∏_{p ∈ {3..19}} p/(p-1) < 3`).
5. **Case even `k ≥ 4` (21-prime bound)**: any odd `n` with `sigmaFun n = k * n` for
   even `k ≥ 4` has at least `21` distinct prime factors
   (since `∏_{p ∈ {3..73}} p/(p-1) < 4`).

Note: `7` odd primes (`3..19`) give Euler product `≈ 2.9236 < 3`, while `8` odd primes
(`3..23`) give `≈ 3.0565 > 3`. Similarly `20` odd primes (`3..73`) give `< 4`, while
`21` odd primes (`3..79`) give `≈ 4.0176 > 4`.
-/

namespace OMA.R_oeis_a229110_R3

open scoped BigOperators

private lemma sum_Icc_two (n : ℕ) :
    2 * (Finset.Icc 1 n).sum (fun k => k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma sigma_le (n : ℕ) :
    OMA.S_oeis_a229110.sigmaFun n ≤ (Finset.Icc 1 n).sum (fun k => k) := by
  unfold OMA.S_oeis_a229110.sigmaFun
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma sigma_big (n : ℕ) (hn : 1 < n) :
    n + 1 ≤ OMA.S_oeis_a229110.sigmaFun n := by
  unfold OMA.S_oeis_a229110.sigmaFun
  have hsub : ({1, n} : Finset ℕ) ⊆ (Finset.Icc 1 n).filter (fun d => n % d = 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  have h := Finset.sum_le_sum_of_subset (f := fun k : ℕ => k) hsub
  rw [Finset.sum_pair (by omega)] at h
  omega

private lemma arith (n S σ : ℕ) (hn : 1 ≤ n) (hS : 2 * S = n * (n + 1)) (hle : σ ≤ S)
    (hodd : Odd n → 1 < n → ¬ n ∣ σ) :
    (S - σ) % n = 0 ↔ n = 1 ∨ ∃ k : ℕ, 2 * σ = (2 * k + 1) * n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := he
    have hj2 : n = 2 * j := by omega
    subst hj2
    have hS' : S = j * (2 * j + 1) := by nlinarith
    constructor
    · intro h
      right
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have hq' : S = 2 * j * q + σ := by omega
      have hqj : q ≤ j := by
        by_contra hc
        have : j + 1 ≤ q := by omega
        have h1 : 2 * j * (j + 1) ≤ 2 * j * q := Nat.mul_le_mul_left _ this
        nlinarith
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqj
      exact ⟨d, by nlinarith⟩
    · rintro (h | ⟨k, hk⟩)
      · omega
      · rcases le_total j k with hjk | hkj
        · have : S ≤ σ := by nlinarith
          have : S - σ = 0 := by omega
          rw [this]; simp
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
          have : S - σ = 2 * (k + d) * d := by
            apply Nat.sub_eq_of_eq_add
            nlinarith
          rw [this, Nat.mul_mod_right]
  · by_cases h1 : n = 1
    · subst h1
      exact ⟨fun _ => Or.inl rfl, fun _ => Nat.mod_one _⟩
    · have hgt : 1 < n := by omega
      have hnd := hodd ho hgt
      obtain ⟨j, hj⟩ := ho
      have hSd : n ∣ S := ⟨j + 1, by subst hj; nlinarith⟩
      constructor
      · intro h
        exfalso
        apply hnd
        have hd : n ∣ S - σ := Nat.dvd_of_mod_eq_zero h
        have h3 : n ∣ (S - σ) + σ := by rwa [Nat.sub_add_cancel hle]
        exact (Nat.dvd_add_right hd).mp h3
      · rintro (h | ⟨k, hk⟩)
        · exact absurd h h1
        · exfalso
          apply hnd
          have hd : n ∣ 2 * σ := ⟨2 * k + 1, by rw [hk]; ring⟩
          have hc : Nat.Coprime n 2 := by
            rw [Nat.coprime_comm]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
          exact hc.dvd_of_dvd_mul_left hd

private lemma sigmaFun_eq_sigma (n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a229110.sigmaFun n = ArithmeticFunction.sigma 1 n := by
  have hf : (Finset.Icc 1 n).filter (fun d => n % d = 0) = n.divisors := by
    ext d
    constructor
    · intro hd
      obtain ⟨_, hm⟩ := Finset.mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hm, hn⟩
    · intro hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩,
         Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hd)⟩
  unfold OMA.S_oeis_a229110.sigmaFun
  rw [hf, ArithmeticFunction.sigma_one_apply]

private lemma geometric_abundancy_bound (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) ≤
      (p : ℚ) ^ e * ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hq : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hne : (p : ℚ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  induction e with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    linarith
  | succ e ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) + (p : ℚ) ^ (e + 1) ≤
          (p : ℚ) ^ e * ((p : ℚ) / ((p : ℚ) - 1)) + (p : ℚ) ^ (e + 1) :=
        by simpa only [add_comm] using add_le_add_right ih ((p : ℚ) ^ (e + 1))
      _ = (p : ℚ) ^ (e + 1) * ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [pow_succ]
        field_simp [hne]
        ring

private lemma sigma_euler_bound (n : ℕ) (hn : n ≠ 0) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) ≤
      (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  have hfacQ : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast hfac
  have hs : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) =
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
  rw [hs]
  calc
    (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) ≤
        ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p *
          ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_le_prod
      · intro p _; positivity
      · intro p hp
        exact geometric_abundancy_bound p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = _ := by rw [Finset.prod_mul_distrib, hfacQ]

private lemma odd_euler_prod_le (F J : Finset ℕ) (Q : ℕ)
    (hQ : 2 ≤ Q)
    (hprime : ∀ p ∈ F, Nat.Prime p)
    (htwo : ∀ p ∈ F, p ≠ 2)
    (hJ_ge : ∀ j ∈ J, 2 ≤ j)
    (hJ_lt : ∀ j ∈ J, j < Q)
    (hJ_cov : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p < Q → p ∈ J)
    (hcard : F.card ≤ J.card) :
    (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ j ∈ J, (j : ℚ) / ((j : ℚ) - 1) := by
  set q : ℚ := (Q : ℚ) / ((Q : ℚ) - 1) with hq
  have hQ1 : (1 : ℚ) < (Q : ℚ) := by exact_mod_cast (show 1 < Q by omega)
  have hqpos : (0 : ℚ) < q := by
    exact div_pos (by linarith) (by linarith)
  have hq1 : (1 : ℚ) ≤ q := by
    rw [hq, le_div_iff₀ (by linarith)]; linarith
  have hge : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∉ J → Q ≤ p := by
    intro p hp h2 hJp
    by_contra h
    exact hJp (hJ_cov p hp h2 (by omega))
  have hratio : ∀ p : ℕ, Q ≤ p → (p : ℚ) / ((p : ℚ) - 1) ≤ q := by
    intro p h
    have hpQ : (Q : ℚ) ≤ (p : ℚ) := by exact_mod_cast h
    rw [hq, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hJsmall : ∀ j ∈ J, (1 : ℚ) ≤ ((j : ℚ) / ((j : ℚ) - 1)) / q := by
    intro j hj
    have hj2 : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hJ_ge j hj
    have hjQ : (j : ℚ) ≤ (Q : ℚ) := by exact_mod_cast (le_of_lt (hJ_lt j hj))
    have hjq : q ≤ (j : ℚ) / ((j : ℚ) - 1) := by
      rw [hq, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact (one_le_div hqpos).mpr hjq
  have hpoint : ∀ p ∈ F, (p : ℚ) / ((p : ℚ) - 1) ≤
      q * ∏ j ∈ J, (if j = p then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
    intro p hpF
    by_cases hpJ : p ∈ J
    · rw [Finset.prod_ite_eq', if_pos hpJ]
      have hqne : q ≠ 0 := ne_of_gt hqpos
      field_simp [hqne]
      exact le_rfl
    · rw [Finset.prod_ite_eq', if_neg hpJ, mul_one]
      exact hratio p (hge p (hprime p hpF) (htwo p hpF) hpJ)
  have hF1 : (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) ≤
      q ^ F.card * ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
    calc (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ p ∈ F,
            (q * ∏ j ∈ J, (if j = p then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1)) :=
          Finset.prod_le_prod
            (fun p hpF => by
              have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hprime p hpF).two_le
              exact div_nonneg (by linarith) (by linarith))
            hpoint
      _ = q ^ F.card *
            ∏ p ∈ F, ∏ j ∈ J, (if j = p then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = q ^ F.card *
            ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
          rw [Finset.prod_comm]
          simp only [Finset.prod_ite_eq]
  have hJbound : (∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1)) ≤
      ∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q := by
    apply Finset.prod_le_prod
    · intro j hj
      split_ifs with h
      · linarith [hJsmall j hj]
      · exact zero_le_one
    · intro j hj
      split_ifs with h
      · exact le_rfl
      · exact hJsmall j hj
  have hpow : q ^ F.card ≤ q ^ J.card := pow_le_pow_right₀ hq1 hcard
  have hcancel : q ^ J.card * (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) =
      ∏ j ∈ J, (j : ℚ) / ((j : ℚ) - 1) := by
    rw [Finset.prod_div_distrib, Finset.prod_const,
      mul_div_cancel₀ _ (ne_of_gt (pow_pos hqpos _))]
  calc (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1))
      ≤ q ^ F.card * ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := hF1
    _ ≤ q ^ J.card * (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) :=
        mul_le_mul hpow hJbound
          (Finset.prod_nonneg (fun j hj => by
            split_ifs with h
            · linarith [hJsmall j hj]
            · exact zero_le_one))
          (le_of_lt (pow_pos hqpos _))
    _ = ∏ j ∈ J, (j : ℚ) / ((j : ℚ) - 1) := hcancel

private lemma odd_sigma_lt_of_bound (n k Q : ℕ) (J : Finset ℕ) (hn : Odd n)
    (hQ : 2 ≤ Q)
    (hJ_ge : ∀ j ∈ J, 2 ≤ j)
    (hJ_lt : ∀ j ∈ J, j < Q)
    (hJ_cov : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p < Q → p ∈ J)
    (hcard : n.primeFactors.card ≤ J.card)
    (hprod_lt : (∏ j ∈ J, (j : ℚ) / ((j : ℚ) - 1)) < (k : ℚ)) :
    OMA.S_oeis_a229110.sigmaFun n < k * n := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have hprod := (odd_euler_prod_le n.primeFactors J Q hQ
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp))
    hJ_ge hJ_lt hJ_cov hcard).trans_lt hprod_lt
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have h := (sigma_euler_bound n hn0).trans_lt (mul_lt_mul_of_pos_left hprod hnQ)
  have hQ' : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) < (k : ℚ) * (n : ℚ) := by
    simpa only [mul_comm] using h
  rw [sigmaFun_eq_sigma n hn0]
  exact_mod_cast hQ'

private lemma odd_two_primes_lt_two (n : ℕ) (hn : Odd n) (hc : n.primeFactors.card ≤ 2) :
    OMA.S_oeis_a229110.sigmaFun n < 2 * n := by
  apply odd_sigma_lt_of_bound n 2 7 {3, 5} hn (by decide) (by decide) (by decide)
  · intro p hp h2 hlt
    have : 3 ≤ p := by have := hp.two_le; omega
    interval_cases p <;> first | (simp; done) | (norm_num at hp)
  · simpa using hc
  · norm_num [Finset.prod_insert]

private lemma odd_seven_primes_lt_three (n : ℕ) (hn : Odd n) (hc : n.primeFactors.card ≤ 7) :
    OMA.S_oeis_a229110.sigmaFun n < 3 * n := by
  apply odd_sigma_lt_of_bound n 3 23 {3, 5, 7, 11, 13, 17, 19} hn
    (by decide) (by decide) (by decide)
  · intro p hp h2 hlt
    have : 3 ≤ p := by have := hp.two_le; omega
    interval_cases p <;> first | (simp; done) | (norm_num at hp)
  · simpa using hc
  · norm_num [Finset.prod_insert]

private lemma odd_twenty_primes_lt_four (n : ℕ) (hn : Odd n) (hc : n.primeFactors.card ≤ 20) :
    OMA.S_oeis_a229110.sigmaFun n < 4 * n := by
  let J : Finset ℕ :=
    {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}
  have hJcard : J.card = 20 := by decide
  have hJprod : (∏ j ∈ J, (j : ℚ) / ((j : ℚ) - 1)) < (4 : ℚ) := by
    have hnum : (∏ j ∈ J, (j : ℕ)) < 4 * (∏ j ∈ J, (j - 1 : ℕ)) := by decide
    have hden : (0 : ℚ) < ∏ j ∈ J, ((j : ℚ) - 1) := by
      apply Finset.prod_pos
      intro j hj
      have : 2 ≤ j := (by decide : ∀ x ∈ J, 2 ≤ x) j hj
      have : (2 : ℚ) ≤ j := by exact_mod_cast this
      linarith
    rw [Finset.prod_div_distrib, div_lt_iff₀ hden]
    have hcast : (∏ j ∈ J, ((j : ℚ) - 1)) = ((∏ j ∈ J, (j - 1 : ℕ) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j hj
      have : 1 ≤ j := le_trans (by decide : 1 ≤ 2) ((by decide : ∀ x ∈ J, 2 ≤ x) j hj)
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast, ← Nat.cast_prod]
    exact_mod_cast hnum
  apply odd_sigma_lt_of_bound n 4 79 J hn
    (by decide) (by decide) (by decide)
  · intro p hp h2 hlt
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have hcheck : ∀ q : ℕ, 3 ≤ q → q < 79 → q % 2 = 1 → (∀ d ∈ Finset.Ico 2 q, q % d ≠ 0) → q ∈ J := by
      decide +kernel
    apply hcheck p h3 hlt hodd
    intro d hd hmod
    rw [Finset.mem_Ico] at hd
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  · omega
  · exact hJprod

private lemma geom_sum_mod_two (p e : ℕ) (hp : Odd p) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % 2 = 1 := by
      have : Odd (p ^ (e + 1)) := hp.pow
      exact Nat.odd_iff.mp this
    omega

private lemma geom_sum_mod_four_of_one (p e : ℕ) (hp : p % 4 = 1) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % 4 = 1 := by
      rw [Nat.pow_mod, hp, one_pow]
      norm_num
    omega

private lemma geom_sum_mod_four_of_three_odd (p e : ℕ) (hp : p % 4 = 3) (he : Odd e) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 4 = 0 := by
  obtain ⟨t, rfl⟩ := he
  induction t with
  | zero =>
    change (∑ i ∈ Finset.range 2, p ^ i) % 4 = 0
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    omega
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hpair : (p ^ (2 * t + 1 + 1) + p ^ (2 * t + 1 + 1 + 1)) % 4 = 0 := by
      have hfactor : p ^ (2 * t + 1 + 1) + p ^ (2 * t + 1 + 1 + 1) =
          p ^ (2 * t + 1 + 1) * (1 + p) := by ring
      rw [hfactor, Nat.mul_mod]
      have h4 : (1 + p) % 4 = 0 := by omega
      simp [h4]
    rw [Nat.add_mod, ih, hpair]

private lemma odd_geom_sum_iff_even_exp (p e : ℕ) (hp : Odd p) :
    Odd (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ Even e := by
  have hm := geom_sum_mod_two p e hp
  rw [Nat.odd_iff, Nat.even_iff]
  omega

private lemma odd_square_of_odd_sigma (n : ℕ) (hn : Odd n)
    (hs : Odd (OMA.S_oeis_a229110.sigmaFun n)) :
    ∃ m : ℕ, n = m ^ 2 := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  rw [sigmaFun_eq_sigma n hn0,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0] at hs
  simp only [mul_one] at hs
  have heven : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_odd : Odd p := hp_prime.odd_of_ne_two
      (fun he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp))
    have hdvd : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) ∣
        ∏ q ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i :=
      Finset.dvd_prod_of_mem _ hp
    have hf_odd : Odd (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) :=
      Odd.of_dvd_nat hs hdvd
    exact (odd_geom_sum_iff_even_exp p _ hp_odd).mp hf_odd
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn0
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hfac.symm
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul]
      congr 1
      obtain ⟨t, ht⟩ := heven p hp
      omega

private lemma euler_form_of_odd_perfect (n : ℕ) (hn : Odd n)
    (hperf : OMA.S_oeis_a229110.sigmaFun n = 2 * n) :
    ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ Nat.Coprime p m ∧ n = p ^ e * m ^ 2 := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have hs_eq : ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i = 2 * n := by
    rw [sigmaFun_eq_sigma n hn0,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0] at hperf
    simpa only [mul_one] using hperf
  have hs_not_four : ¬ 4 ∣ ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
    rw [hs_eq]
    intro ⟨t, ht⟩
    have hn_even : Even n := ⟨t, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hn) hn_even
  have hp_odd_of_mem : ∀ p ∈ n.primeFactors, Odd p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (fun he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp))
  let S : Finset ℕ := n.primeFactors.filter (fun p => Odd (n.factorization p))
  have hS_nonempty : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_odd : Odd (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) := by
      apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      intro p hp
      have hev : Even (n.factorization p) := by
        rw [← Nat.not_odd_iff_even]
        intro hodd
        have hmem : p ∈ S := Finset.mem_filter.mpr ⟨hp, hodd⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty p hmem
      exact (odd_geom_sum_iff_even_exp p _ (hp_odd_of_mem p hp)).mpr hev
    rw [hs_eq] at hall_odd
    exact (Nat.not_odd_iff_even.mpr ⟨n, by ring⟩) hall_odd
  have hS_sub : S.card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < S.card := by omega
    obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp h1lt
    have hpF : p ∈ n.primeFactors := (Finset.mem_filter.mp hpS).1
    have hqF : q ∈ n.primeFactors := (Finset.mem_filter.mp hqS).1
    have hp_even : 2 ∣ ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
      have hne : ¬ Odd (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) := by
        rw [odd_geom_sum_iff_even_exp p _ (hp_odd_of_mem p hpF)]
        exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hpS).2
      exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
    have hq_even : 2 ∣ ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i := by
      have hne : ¬ Odd (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) := by
        rw [odd_geom_sum_iff_even_exp q _ (hp_odd_of_mem q hqF)]
        exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hqS).2
      exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
    have hmul_dvd : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) *
        (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) ∣
        ∏ r ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization r + 1), r ^ i := by
      have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hpF
        · rw [Finset.mem_singleton.mp hx]; exact hqF
      have hd := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
        (fun r => ∑ i ∈ Finset.range (n.factorization r + 1), r ^ i) hsub
      rwa [Finset.prod_pair hpq] at hd
    have h4 : 4 ∣ (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) *
        (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) := by
      simpa using mul_dvd_mul hp_even hq_even
    exact hs_not_four (h4.trans hmul_dvd)
  obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp (le_antisymm hS_sub hS_nonempty.card_pos)
  have hp_mem : p ∈ S := by rw [hpS]; simp
  have hpF : p ∈ n.primeFactors := (Finset.mem_filter.mp hp_mem).1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpF
  have hp_odd : Odd p := hp_odd_of_mem p hpF
  have he_odd : Odd (n.factorization p) := (Finset.mem_filter.mp hp_mem).2
  have hf_not_four : ¬ 4 ∣ ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := fun h4 =>
    hs_not_four (h4.trans (Finset.dvd_prod_of_mem _ hpF))
  have hp_mod4 : p % 4 = 1 := by
    have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · exact h1
    · exfalso
      apply hf_not_four
      exact Nat.dvd_of_mod_eq_zero (geom_sum_mod_four_of_three_odd p _ h3 he_odd)
  have he_mod4 : n.factorization p % 4 = 1 := by
    have he_mod2 : n.factorization p % 2 = 1 := Nat.odd_iff.mp he_odd
    have hcases : n.factorization p % 4 = 1 ∨ n.factorization p % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · exact h1
    · exfalso
      apply hf_not_four
      apply Nat.dvd_of_mod_eq_zero
      rw [geom_sum_mod_four_of_one p _ hp_mod4]
      omega
  let R : Finset ℕ := n.primeFactors.erase p
  have hR_even : ∀ q ∈ R, Even (n.factorization q) := by
    intro q hqR
    have hqp : q ≠ p := (Finset.mem_erase.mp hqR).1
    have hqF : q ∈ n.primeFactors := (Finset.mem_erase.mp hqR).2
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have hmem : q ∈ S := Finset.mem_filter.mpr ⟨hqF, hodd⟩
    rw [hpS, Finset.mem_singleton] at hmem
    exact hqp hmem
  let m : ℕ := ∏ q ∈ R, q ^ (n.factorization q / 2)
  have hcop : Nat.Coprime p m := by
    apply Nat.Coprime.prod_right
    intro q hqR
    have hqp : q ≠ p := (Finset.mem_erase.mp hqR).1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hqR).2
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes hp_prime hq_prime).mpr hqp.symm
  have hn_eq : n = p ^ n.factorization p * m ^ 2 := by
    have hfac : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn0
    calc n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := hfac.symm
      _ = p ^ n.factorization p * ∏ q ∈ R, q ^ n.factorization q :=
        (Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hpF).symm
      _ = p ^ n.factorization p * m ^ 2 := by
        congr 1
        dsimp only [m]
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro q hqR
        rw [← pow_mul]
        congr 1
        obtain ⟨t, ht⟩ := hR_even q hqR
        omega
  exact ⟨p, n.factorization p, m, hp_prime, hp_mod4, he_mod4, hcop, hn_eq⟩

/-- No odd perfect number of Euler form with at least 3 distinct prime factors exists. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card →
  (∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ Nat.Coprime p m ∧ n = p ^ e * m ^ 2) →
  OMA.S_oeis_a229110.sigmaFun n ≠ 2 * n

/-- No odd `k`-perfect square with odd `k ≥ 3` and at least 8 distinct prime factors exists. -/
def H2 : Prop := ∀ n k : ℕ, Odd n → Odd k → 3 ≤ k → 8 ≤ n.primeFactors.card →
  (∃ m : ℕ, n = m ^ 2) →
  OMA.S_oeis_a229110.sigmaFun n ≠ k * n

/-- No odd `k`-perfect number with even `k ≥ 4` and at least 21 distinct prime factors exists. -/
def H3 : Prop := ∀ n k : ℕ, Odd n → Even k → 4 ≤ k → 21 ≤ n.primeFactors.card →
  OMA.S_oeis_a229110.sigmaFun n ≠ k * n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a229110.main := by
  intro h1 h2 h3 n hn
  unfold OMA.S_oeis_a229110.a229110 OMA.S_oeis_a229110.antisigmaFun
    OMA.S_oeis_a229110.Hemiperfect
  refine arith n _ _ hn (sum_Icc_two n) (sigma_le n) ?_
  intro ho hgt hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hsig : OMA.S_oeis_a229110.sigmaFun n = c * n := by rw [hc]; ring
  have hb := sigma_big n hgt
  rcases Nat.lt_or_ge c 3 with hc3 | hc3
  · interval_cases c
    · omega
    · omega
    · have hcard : 3 ≤ n.primeFactors.card := by
        by_contra hlt
        have hlt2 := odd_two_primes_lt_two n ho (by omega)
        omega
      exact h1 n ho hcard (euler_form_of_odd_perfect n ho hsig) hsig
  · rcases Nat.even_or_odd c with hec | hoc
    · have hc4 : 4 ≤ c := by
        obtain ⟨t, ht⟩ := hec; omega
      have hcard : 21 ≤ n.primeFactors.card := by
        by_contra hlt
        have hlt4 := odd_twenty_primes_lt_four n ho (by omega)
        have h4n : 4 * n ≤ OMA.S_oeis_a229110.sigmaFun n := by
          rw [hsig]; exact Nat.mul_le_mul_right n hc4
        omega
      exact h3 n c ho hec hc4 hcard hsig
    · have hcard : 8 ≤ n.primeFactors.card := by
        by_contra hlt
        have hlt3 := odd_seven_primes_lt_three n ho (by omega)
        have h3n : 3 * n ≤ OMA.S_oeis_a229110.sigmaFun n := by
          rw [hsig]; exact Nat.mul_le_mul_right n hc3
        omega
      have hsodd : Odd (OMA.S_oeis_a229110.sigmaFun n) := by
        rw [hsig]; exact hoc.mul ho
      exact h2 n c ho hoc hc3 hcard (odd_square_of_odd_sigma n ho hsodd) hsig

end OMA.R_oeis_a229110_R3
