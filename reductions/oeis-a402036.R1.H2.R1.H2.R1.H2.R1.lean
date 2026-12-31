import OMAReductions.R_oeis_a402036_R1_H2_R1_H2_R1

/-!
A nondecreasing odd square has at least three distinct prime factors. When it
has exactly three, they are 3, 5, and one of 7, 11, or 13. The Euler product
estimate follows the earlier A402036 divisor-sum reduction. Factored divisor
sums give a separate kernel check for all odd squares up to one million.
-/

namespace OMA.R_oeis_a402036_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a402036
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem sigma_chowla {n : ℕ} (hn : 1 < n) : σ 1 n = chowla n + n + 1 := by
  have he : n.properDivisors.filter (1 < ·) = n.properDivisors.erase 1 := by
    ext d
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h⟩
    · rintro ⟨h, h'⟩
      have := Nat.pos_of_mem_properDivisors h'
      exact ⟨h', by omega⟩
  change σ 1 n = (∑ d ∈ n.properDivisors.filter (1 < ·), d) + n + 1
  rw [he, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hh := sum_erase_add n.properDivisors id
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  change (∑ x ∈ n.properDivisors.erase 1, x) + 1 = ∑ x ∈ n.properDivisors, x at hh
  omega

private noncomputable def eulerFactor (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)

private theorem factor_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ eulerFactor p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  exact sub_nonneg.mpr (div_le_one_of_le₀ hp' (by linarith))

private theorem factor_mono {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    eulerFactor p ≤ eulerFactor q := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  exact sub_le_sub_left (one_div_le_one_div_of_le hp' (by exact_mod_cast hpq)) 1

private theorem sigma_euler_bound {n : ℕ} (hn : n ≠ 0) :
    (σ 1 n : ℝ) * (∏ q ∈ n.primeFactors, eulerFactor q) ≤ n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod,
    ← prod_mul_distrib]
  have hterm (q : ℕ) (hq : q ∈ n.primeFactors) :
      (↑(∑ i ∈ range (n.factorization q + 1), q ^ (i * 1)) : ℝ) * eulerFactor q ≤
        (q : ℝ) ^ n.factorization q := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    push_cast
    simp only [mul_one, eulerFactor]
    rw [show (1 : ℝ) - 1 / q = ((q : ℝ) - 1) / q by field_simp,
      ← mul_div_assoc, geom_sum_mul, div_le_iff₀ hq', pow_succ]
    linarith
  refine (prod_le_prod (fun q hq => mul_nonneg (Nat.cast_nonneg _)
    (factor_nonneg (Nat.prime_of_mem_primeFactors hq).one_lt.le)) hterm).trans_eq ?_
  have hf := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hf
  exact_mod_cast hf

private theorem factor_three {a b c p q r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hap : a ≤ p) (hbq : b ≤ q) (hcr : c ≤ r) :
    eulerFactor a * (eulerFactor b * eulerFactor c) ≤
      eulerFactor p * (eulerFactor q * eulerFactor r) :=
  mul_le_mul (factor_mono ha hap)
    (mul_le_mul (factor_mono hb hbq) (factor_mono hc hcr)
      (factor_nonneg hc) (factor_nonneg (hb.trans hbq)))
    (mul_nonneg (factor_nonneg hb) (factor_nonneg hc)) (factor_nonneg (ha.trans hap))

private theorem small_support {n : ℕ} (hn : 1 < n) (hodd : Odd n) (hstep : n ≤ chowla n) :
    4 ≤ n.primeFactors.card ∨
      n.primeFactors = {3, 5, 7} ∨ n.primeFactors = {3, 5, 11} ∨ n.primeFactors = {3, 5, 13} := by
  let ps := n.primeFactors.sort (· ≤ ·)
  have hcard : ps.length = n.primeFactors.card := length_sort _
  have hsorted : ps.Pairwise (· < ·) :=
    (pairwise_sort _ (· ≤ ·)).imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne) (sort_nodup _ _)
  have hpOdd : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1 := by
    intro p hp
    have hm : p ∈ n.primeFactors := (mem_sort _).mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm,
      Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hm))⟩
  have hprod : (ps.map eulerFactor).prod < 1 / 2 := by
    rw [← List.prod_toFinset _ (sort_nodup _ _), sort_toFinset]
    have hσ : (2 * n : ℝ) < σ 1 n := by
      exact_mod_cast (show 2 * n < σ 1 n by rw [sigma_chowla hn]; omega)
    by_contra! hhalf
    have hh := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (σ 1 n))
    have hb := hh.trans (sigma_euler_bound (by omega : n ≠ 0))
    linarith
  have hps : ps.toFinset = n.primeFactors := sort_toFinset _ _
  rcases he : ps with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, rest⟩⟩⟩⟩
  · norm_num [he] at hprod
  · have hp := hpOdd p (by simp [he])
    have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
    simp only [he, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    have h : (1 / 2 : ℝ) ≤ eulerFactor p := by
      exact (show (1 / 2 : ℝ) ≤ eulerFactor 3 by norm_num [eulerFactor]).trans
        (factor_mono (by decide) hp3)
    exact (not_lt_of_ge h hprod).elim
  · have hp := hpOdd p (by simp [he])
    have hq := hpOdd q (by simp [he])
    have hpq : p < q := by simpa [he] using hsorted
    have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
    have hq5 : 5 ≤ q := by omega
    simp only [he, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    have h : (1 / 2 : ℝ) ≤ eulerFactor p * eulerFactor q := by
      refine (show (1 / 2 : ℝ) ≤ eulerFactor 3 * eulerFactor 5 by norm_num [eulerFactor]).trans ?_
      exact mul_le_mul (factor_mono (by decide) hp3) (factor_mono (by decide) hq5)
        (factor_nonneg (by decide)) (factor_nonneg (by omega))
    exact (not_lt_of_ge h hprod).elim
  · have hp := hpOdd p (by simp [he])
    have hq := hpOdd q (by simp [he])
    have hr := hpOdd r (by simp [he])
    have hpq : p < q := (List.pairwise_cons.mp (he ▸ hsorted)).1 q (by simp)
    have hqr : q < r := (List.pairwise_cons.mp (List.pairwise_cons.mp (he ▸ hsorted)).2).1 r (by simp)
    have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
    have hq5 : 5 ≤ q := by omega
    have hr7 : 7 ≤ r := by omega
    simp only [he, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    have hp_lt : p < 5 := by
      by_contra! h
      have hb := factor_three (a := 5) (b := 7) (c := 9) (by decide) (by decide) (by decide)
        h (by omega : 7 ≤ q) (by omega : 9 ≤ r)
      have hhalf : (1 / 2 : ℝ) ≤ eulerFactor 5 * (eulerFactor 7 * eulerFactor 9) := by
        norm_num [eulerFactor]
      exact not_lt_of_ge (hhalf.trans hb) hprod
    have hq_lt : q < 7 := by
      by_contra! h
      have hb := factor_three (a := 3) (b := 7) (c := 9) (by decide) (by decide) (by decide)
        hp3 h (by omega : 9 ≤ r)
      have hhalf : (1 / 2 : ℝ) ≤ eulerFactor 3 * (eulerFactor 7 * eulerFactor 9) := by
        norm_num [eulerFactor]
      exact not_lt_of_ge (hhalf.trans hb) hprod
    have hr_lt : r < 17 := by
      by_contra! h
      have hb := factor_three (a := 3) (b := 5) (c := 17) (by decide) (by decide) (by decide)
        hp3 hq5 h
      have hhalf : (1 / 2 : ℝ) ≤ eulerFactor 3 * (eulerFactor 5 * eulerFactor 17) := by
        norm_num [eulerFactor]
      exact not_lt_of_ge (hhalf.trans hb) hprod
    have hp_eq : p = 3 := by omega
    have hq_eq : q = 5 := by omega
    rw [he, hp_eq, hq_eq] at hps
    simp only [List.toFinset_cons, List.toFinset_nil] at hps
    have hrP := hr.1
    have hr_cases : r = 7 ∨ r = 11 ∨ r = 13 := by
      interval_cases r <;> norm_num at hrP <;> norm_num
    rcases hr_cases with hr_eq | hr_eq | hr_eq <;> rw [hr_eq] at hps
    · exact Or.inr (Or.inl hps.symm)
    · exact Or.inr (Or.inr (Or.inl hps.symm))
    · exact Or.inr (Or.inr (Or.inr hps.symm))
  · exact Or.inl (by simp [he] at hcard; omega)

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := n.primeFactorsList
    ∏ p ∈ ps.toFinset, ∑ i ∈ range (ps.count p + 1), p ^ i

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases h : n = 0
  · simp [h, sigmaFast]
  · simp only [sigmaFast, if_neg h, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
    rw [sigma_one_apply, Nat.sum_divisors h]

private def chowlaFast (n : ℕ) : ℕ := sigmaFast n - n - 1

private theorem chowlaFast_eq : chowlaFast = chowla := by
  funext n
  by_cases hn : 1 < n
  · rw [chowlaFast, sigmaFast_eq, sigma_chowla hn]
    omega
  · interval_cases n <;> decide +kernel

private def checkStart (k : ℕ) : Bool :=
  let n := (2 * k + 1) ^ 2
  decide (chowlaFast n < n) || decide (chowlaFast^[18] n = 0)

private def checkBlock (j : ℕ) : Bool := (List.range' (25 * j) 25).all checkStart

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked_blocks (j : ℕ) (hj : j < 20) : checkBlock j = true := by
  interval_cases j <;> decide +kernel

private theorem small_checked {n : ℕ} (hodd : Odd n) (hs : IsSquare n) (hn : n ≤ 1000000)
    (hstep : n ≤ chowla n) : ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n := by
  obtain ⟨r, rfl⟩ := hs
  have hr : Odd r := hodd.of_dvd_nat (dvd_mul_right r r)
  obtain ⟨k, rfl⟩ := hr
  have hk : k < 500 := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self (show 1001 ≤ 2 * k + 1 by omega)
    omega
  have hcheck := List.all_eq_true.mp (checked_blocks (k / 25) (by omega)) k
    (List.mem_range'_1.mpr (by omega))
  simp only [checkStart, chowlaFast_eq, pow_two, Bool.or_eq_true, decide_eq_true_eq] at hcheck
  have hz := hcheck.resolve_left (not_lt_of_ge hstep)
  refine ⟨18, 1, by decide, ?_⟩
  rw [Function.iterate_succ_apply', hz]
  decide +kernel

/-- The remaining odd squares with at least four distinct prime divisors. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → Odd n → IsSquare n → n ≤ chowla n →
  4 ≤ n.primeFactors.card → ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

/-- The three exceptional supports among odd squares with three prime divisors. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → Odd n → IsSquare n → n ≤ chowla n →
  (n.primeFactors = {3, 5, 7} ∨ n.primeFactors = {3, 5, 11} ∨ n.primeFactors = {3, 5, 13}) →
  ∃ i p : ℕ, 0 < p ∧ chowla^[i + p] n = chowla^[i] n

theorem main : H1 → H2 → OMA.R_oeis_a402036_R1_H2_R1_H2_R1.H2 := by
  intro largeSupport threeSupport n hn hodd hs hstep
  by_cases hsmall : n ≤ 1000000
  · exact small_checked hodd hs hsmall hstep
  · rcases small_support (by omega : 1 < n) hodd hstep with h | h
    · exact largeSupport n (by omega) hodd hs hstep h
    · exact threeSupport n (by omega) hodd hs hstep h

end OMA.R_oeis_a402036_R1_H2_R1_H2_R1_H2_R1
