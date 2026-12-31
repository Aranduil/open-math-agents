import OMAReductions.R_oeis_a386425_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.ByContra

-- Credit: @Jinxboy
-- Source: https://oeis.org/A386425 and Conjecture 1 of https://oeis.org/A386424
-- Parent reduction by @adavidzh in PR 421693.
-- The multiplier approach builds on @survexman's PR 249150.
-- For any square in the sequence, write sigma(k) = r*k. The largest
-- possible Euler product for a given support size uses the smallest
-- admissible primes. The three finite products below are checked as
-- integer inequalities. No upper limit on k or on its exponents is used.

namespace OMA.R_oeis_a386425_R1_H2_R1

open OMA.S_oeis_a386425

-- Credit: @survexman for the divisor-sum and powerful-part lemmas and coprimality argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249150
lemma sigma_pow_odd (p e : ℕ) (hp : p.Prime) (h : p = 2 ∨ Even e) :
    Odd (ArithmeticFunction.sigma 1 (p ^ e)) := by
  rcases hp.eq_two_or_odd' with rfl | hpo
  · rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Finset.sum_range_succ',
      pow_zero]
    refine ⟨∑ i ∈ Finset.range e, 2 ^ i, ?_⟩
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · have he : Even e := by
      rcases h with h | h
      · subst h; exact absurd hpo (by decide)
      · exact h
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.odd_iff, Finset.sum_nat_mod]
    have hone : ∀ i ∈ Finset.range (e + 1), p ^ i % 2 = 1 := fun i _ => by
      rw [Nat.pow_mod, Nat.odd_iff.1 hpo, one_pow]; norm_num
    rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    obtain ⟨r, hr⟩ := he
    omega

lemma sigma_odd (n : ℕ) (hn : n ≠ 0) (h : ∀ p, p.Prime → p ≠ 2 → Even (n.factorization p)) :
    Odd (ArithmeticFunction.sigma 1 n) := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1)
    ArithmeticFunction.isMultiplicative_sigma hn, Nat.odd_iff, Finsupp.prod, Finset.prod_nat_mod]
  have hone : ∀ p ∈ n.factorization.support,
      ArithmeticFunction.sigma 1 (p ^ n.factorization p) % 2 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hp)
    apply Nat.odd_iff.1
    apply sigma_pow_odd p _ hpp
    by_cases h2 : p = 2
    · exact Or.inl h2
    · exact Or.inr (h p hpp h2)
  rw [Finset.prod_congr rfl hone, Finset.prod_const_one]; norm_num

/-- The exponent of `p` in the powerful part. -/
lemma pp_factorization {n : ℕ} (_hn : n ≠ 0) (p : ℕ) :
    (OMA.S_oeis_a386425.powerfulPart n).factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 := by
  unfold OMA.S_oeis_a386425.powerfulPart
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).ne_zero)]
  rw [Finset.sum_apply']
  have hterm : ∀ q ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q),
      (q ^ n.factorization q).factorization p = if q = p then n.factorization p else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
    rw [hqp.factorization_pow, Finsupp.single_apply]
    split_ifs with h <;> simp_all
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases h2 : 2 ≤ n.factorization p
  · have hpmem : p ∈ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) := by
      refine Finset.mem_filter.2 ⟨?_, h2⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    simp [hpmem, h2]
  · have hpmem : p ∉ n.primeFactors.filter (fun q => 2 ≤ n.factorization q) := by
      intro h
      exact h2 (Finset.mem_filter.1 h).2
    simp [hpmem, h2]

lemma pp_ne_zero (n : ℕ) : OMA.S_oeis_a386425.powerfulPart n ≠ 0 := by
  unfold OMA.S_oeis_a386425.powerfulPart
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).ne_zero

lemma pp_dvd {n : ℕ} (hn : n ≠ 0) : OMA.S_oeis_a386425.powerfulPart n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pp_ne_zero n) hn]
  intro p
  rw [pp_factorization hn]
  split_ifs <;> omega

lemma one_lt_sigma_div {k : ℕ} (hk : 1 < k) : k < ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ k.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hk
  have := Finset.single_le_sum (f := fun d => d) (fun d _ => Nat.zero_le d) h1
  omega

/-- A square in A386425 would be multiperfect with a squarefree multiplier. -/
theorem ratio {k : ℕ} (hk : InA386425 k) (hs : IsSquare k) :
    ∃ r : ℕ, ArithmeticFunction.sigma 1 k = r*k ∧ Odd r ∧ 3 ≤ r ∧ Nat.Coprime r k ∧ Squarefree r := by
  obtain ⟨_, hk1, _, hpp⟩ := hk
  obtain ⟨m, rfl⟩ := hs
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk1
  have hk0 : m * m ≠ 0 := by positivity
  set s := ArithmeticFunction.sigma 1 (m * m) with hs
  have hfk : ∀ p, Even ((m * m).factorization p) := by
    intro p
    rw [Nat.factorization_mul hm0 hm0, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  have hs_odd : Odd s := sigma_odd _ hk0 (fun p _ _ => hfk p)
  have hs0 : s ≠ 0 := by obtain ⟨t, ht⟩ := hs_odd; omega
  -- the powerful part of the square is the square itself
  have hppk : OMA.S_oeis_a386425.powerfulPart (m * m) = m * m := by
    apply Nat.eq_of_factorization_eq (pp_ne_zero _) hk0
    intro p
    rw [pp_factorization hk0]
    obtain ⟨t, ht⟩ := hfk p
    split_ifs <;> omega
  rw [hppk] at hpp
  -- exponent comparison
  have hexp : ∀ p, (m * m).factorization p = if 2 ≤ s.factorization p then s.factorization p else 0 := by
    intro p
    rw [← pp_factorization hs0, hpp]
  obtain ⟨r, hr⟩ : m * m ∣ s := hpp ▸ pp_dvd hs0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hs0 hr
  have hsr : ∀ p, s.factorization p = (m * m).factorization p + r.factorization p := by
    intro p
    rw [hr, Nat.factorization_mul hk0 hr0, Finsupp.add_apply]
  have hcop : Nat.Coprime r (m * m) := by
    apply Nat.coprime_of_dvd
    intro p hp hpr hpk
    have hvr : 1 ≤ r.factorization p :=
      (hp.dvd_iff_one_le_factorization hr0).1 hpr
    have hvk : 1 ≤ (m * m).factorization p :=
      (hp.dvd_iff_one_le_factorization hk0).1 hpk
    have h1 := hexp p
    have h2 := hsr p
    obtain ⟨t, ht⟩ := hfk p
    split_ifs at h1 <;> omega
  have hr_odd : Odd r := by
    rw [hr] at hs_odd
    exact (Nat.odd_mul.1 hs_odd).2
  have hlt := one_lt_sigma_div hk1
  rw [← hs, hr] at hlt
  have hr2 : 2 ≤ r := by
    by_contra h
    have hr1 : r = 1 := by omega
    rw [hr1, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hr3 : 3 ≤ r := by
    obtain ⟨t, ht⟩ := hr_odd
    omega
  refine ⟨r, ?_, hr_odd, hr3, hcop, ?_⟩
  · exact hr.trans (Nat.mul_comm _ _)
  · apply Nat.squarefree_of_factorization_le_one hr0
    intro p
    have hp := hexp p
    have he := hsr p
    split_ifs at hp <;> omega

open Finset

/-- Replacing large factors by smaller missing ones increases the Euler bound. -/
theorem compare_ratio (S T : Finset ℕ) (b : ℕ) (hb : 2 ≤ b)
    (_hS : ∀ p ∈ S, 2 ≤ p) (hT : ∀ p ∈ T, 2 ≤ p ∧ p ≤ b)
    (hmem : ∀ p ∈ S, p < b → p ∈ T) (hcard : S.card ≤ T.card) :
    (∏ p ∈ S, p) * (∏ p ∈ T, (p-1)) ≤ (∏ p ∈ T, p) * (∏ p ∈ S, (p-1)) := by
  let A := S \ T
  let B := T \ S
  have hAB : A.card ≤ B.card := card_sdiff_le_card_sdiff_iff.mpr hcard
  have cross (p q : ℕ) (hpq : p ≤ q) : q * (p-1) ≤ p * (q-1) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm q p]
    omega
  have ha : (∏ p ∈ A, p) * (b - 1)^A.card ≤ b^A.card * (∏ p ∈ A, (p-1)) := by
    rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨h, hn⟩ := mem_sdiff.mp hp
    exact cross b p (le_of_not_gt fun hlt => hn (hmem p h hlt))
  have hc : b^B.card * (∏ p ∈ B, (p-1)) ≤ (∏ p ∈ B, p) * (b-1)^B.card := by
    rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => cross p b (hT p (mem_sdiff.mp hp).1).2)
  have he : b^A.card * (b-1)^B.card ≤ (b-1)^A.card * b^B.card := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hAB
    rw [hd, pow_add, pow_add, ← mul_assoc, ← mul_assoc, Nat.mul_comm (b^A.card)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hab : (∏ p ∈ A, p) * (∏ p ∈ B, (p-1)) ≤ (∏ p ∈ B, p) * (∏ p ∈ A, (p-1)) := by
    have hpos : 0 < (b-1)^A.card * b^B.card :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = ((∏ p ∈ A, p) * (b-1)^A.card) * (b^B.card * (∏ p ∈ B, (p-1))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul ha hc
      _ = ((∏ p ∈ B, p) * (∏ p ∈ A, (p-1))) * (b^A.card * (b-1)^B.card) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ he
  have split (U V : Finset ℕ) (f : ℕ → ℕ) :
      (∏ p ∈ U, f p) = (∏ p ∈ U \ V, f p) * ∏ p ∈ U ∩ V, f p := by
    rw [← prod_union (disjoint_sdiff_inter U V), sdiff_union_inter]
  rw [split S T (fun p => p), split T S (fun p => p-1),
    split T S (fun p => p), split S T (fun p => p-1), inter_comm T S]
  change ((∏ p ∈ A, p) * _) * ((∏ p ∈ B, (p-1)) * _) ≤
    ((∏ p ∈ B, p) * _) * ((∏ p ∈ A, (p-1)) * _)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ p ∈ B, p)]
  exact Nat.mul_le_mul_right _ hab

-- The Euler product argument follows the indicated bound, using the
-- geometric sum identity directly and retaining only a weak inequality.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1fe0c35c72d2d39bbdc4fea54c6ab6269e2f340a/proofs/integral-abundancy-quotient-consecutive-integers.R1.H3.R1.H1.lean#L614-L638 (via LTS Wiki)
theorem euler_bound {n r : ℕ} (hn : 0 < n) (hr : ArithmeticFunction.sigma 1 n = r*n) :
    r * (∏ p ∈ n.primeFactors, (p-1)) ≤ ∏ p ∈ n.primeFactors, p := by
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, Nat.mul_comm n r, ← hr]
  have hs := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hs
  calc
    _ = ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) * (p-1) := by
        rw [prod_mul_distrib, ← hs]
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p * p := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro p hp
        have pr := Nat.prime_of_mem_primeFactors hp
        rw [ArithmeticFunction.sigma_one_apply_prime_pow pr,
          geom_sum_mul_of_one_le pr.one_lt.le, pow_succ]
        exact Nat.sub_le _ _
    _ = _ := by rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']

/-- Primes above 50 are coprime to 50 factorial. This sieve allows
finite checks without invoking an external primality test. Only inclusion
of all admissible primes below b in the comparison set is needed. -/
theorem support_size {n r : ℕ} (hn : 0 < n) (ho : Odd n)
    (hr : ArithmeticFunction.sigma 1 n = r*n)
    (b skip m c : ℕ) (hb : 2 ≤ b) (hskip : ∀ p ∈ n.primeFactors, p ≠ skip)
    (hm : m ≤ r)
    (cert : let T := (range b).filter fun p => 2 ≤ p ∧ p ≠ 2 ∧ p ≠ skip ∧
              (if p ≤ 50 then p.Prime else p.Coprime (Nat.factorial 50))
            T.card = c ∧ (∏ p ∈ T, p) < m * (∏ p ∈ T, (p-1))) :
    c + 1 ≤ n.primeFactors.card := by
  let S := n.primeFactors
  let T := (range b).filter fun p => 2 ≤ p ∧ p ≠ 2 ∧ p ≠ skip ∧
      (if p ≤ 50 then p.Prime else p.Coprime (Nat.factorial 50))
  have hS : ∀ p ∈ S, 2 ≤ p := fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hT : ∀ p ∈ T, 2 ≤ p ∧ p ≤ b := by
    intro p hp
    obtain ⟨h, hpr, _⟩ := mem_filter.mp hp
    exact ⟨hpr, (mem_range.mp h).le⟩
  have inc : ∀ p ∈ S, p < b → p ∈ T := by
    intro p hp pb
    refine mem_filter.mpr ⟨mem_range.mpr pb, (Nat.prime_of_mem_primeFactors hp).two_le, ?_, hskip p hp, ?_⟩
    · intro he
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [he] at hd
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    · have hpr := Nat.prime_of_mem_primeFactors hp
      split
      · exact hpr
      · exact hpr.coprime_factorial_of_lt (by omega)
  by_contra! hsmall
  have ct : S.card ≤ T.card := by rw [show T.card = c from cert.1]; exact Nat.le_of_lt_succ hsmall
  have hcomp := compare_ratio S T b hb hS hT inc ct
  have pos : 0 < ∏ p ∈ S, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hS p hp)
  have upper : (∏ p ∈ T, p) < m * (∏ p ∈ T, (p-1)) := cert.2
  have lower := Nat.mul_le_mul_right (∏ p ∈ T, (p-1))
    ((Nat.mul_le_mul_right _ hm).trans (euler_bound hn hr))
  apply (not_lt_of_ge (lower.trans hcomp))
  rw [mul_right_comm m]
  exact Nat.mul_lt_mul_of_pos_right upper pos

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem certificate_3 :
    let T := (range 140).filter fun p => 2 ≤ p ∧ p ≠ 2 ∧ p ≠ 3 ∧
      (if p ≤ 50 then p.Prime else p.Coprime (Nat.factorial 50))
    T.card = 32 ∧ (∏ p ∈ T, p) < 3 * (∏ p ∈ T, (p-1)) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem certificate_5 :
    let T := (range 1070).filter fun p => 2 ≤ p ∧ p ≠ 2 ∧ p ≠ 5 ∧
      (if p ≤ 50 then p.Prime else p.Coprime (Nat.factorial 50))
    T.card = 178 ∧ (∏ p ∈ T, p) < 5 * (∏ p ∈ T, (p-1)) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem certificate_7 :
    let T := (range 2544).filter fun p => 2 ≤ p ∧ p ≠ 2 ∧ p ≠ 1 ∧
      (if p ≤ 50 then p.Prime else p.Coprime (Nat.factorial 50))
    T.card = 371 ∧ (∏ p ∈ T, p) < 7 * (∏ p ∈ T, (p-1)) := by
  decide +kernel

/-- Unconditional restrictions on every possible square in A386425. -/
theorem square_profile {k : ℕ} (hk : InA386425 k) (sq : IsSquare k) :
    (ArithmeticFunction.sigma 1 k = 3*k ∧ Nat.Coprime 3 k ∧ 33 ≤ k.primeFactors.card) ∨
    (ArithmeticFunction.sigma 1 k = 5*k ∧ Nat.Coprime 5 k ∧ 179 ≤ k.primeFactors.card) ∨
    (∃ r : ℕ, ArithmeticFunction.sigma 1 k = r*k ∧ Odd r ∧ 7 ≤ r ∧
      Nat.Coprime r k ∧ Squarefree r ∧ 372 ≤ k.primeFactors.card) := by
  obtain ⟨r, hr, odd, lo, cop, sf⟩ := ratio hk sq
  have ho := hk.1
  have hk1 := hk.2.1
  have pos : 0 < k := by omega
  have exclude (h : Nat.Coprime r k) (p : ℕ) (hp : p ∈ k.primeFactors) : p ≠ r := by
    intro he
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [he] at hd
    have := h.eq_one_of_dvd hd
    omega
  have hx := exclude cop
  rcases (show r = 3 ∨ r = 5 ∨ 7 ≤ r by have := Nat.odd_iff.mp odd; omega) with h | h | h
  · subst r
    exact Or.inl ⟨hr, cop,
      support_size pos ho hr 140 3 3 32 (by decide) hx le_rfl certificate_3⟩
  · subst r
    exact Or.inr (Or.inl ⟨hr, cop,
      support_size pos ho hr 1070 5 5 178 (by decide) hx le_rfl certificate_5⟩)
  · exact Or.inr (Or.inr ⟨r, hr, odd, h, cop, sf,
      support_size pos ho hr 2544 1 7 371 (by decide)
        (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_one) h certificate_7⟩)

/-- In particular no odd composite square with at most 32 distinct
prime divisors can belong to the sequence. -/
theorem support_lower_bound {k : ℕ} (hk : InA386425 k) (sq : IsSquare k) :
    33 ≤ k.primeFactors.card := by
  rcases square_profile hk sq with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> omega

/-- The coprime triperfect case after the prime support bound. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 1 < k → IsSquare k → Nat.Coprime 3 k →
    33 ≤ k.primeFactors.card → ArithmeticFunction.sigma 1 k ≠ 3*k

/-- The coprime fivefold case excludes 5 from the Euler product. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 1 < k → IsSquare k → Nat.Coprime 5 k →
    179 ≤ k.primeFactors.card → ArithmeticFunction.sigma 1 k ≠ 5*k

/-- Larger odd multipliers must also be squarefree and coprime to k. -/
def H3 : Prop :=
  ∀ k r : ℕ, Odd k → 1 < k → IsSquare k → Odd r → 7 ≤ r →
    Nat.Coprime r k → Squarefree r → 372 ≤ k.primeFactors.card →
    ArithmeticFunction.sigma 1 k ≠ r*k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a386425_R1.H2 := by
  intro h3 h5 h7 k _ hk sq
  rcases square_profile hk sq with ⟨he, hc, hn⟩ | ⟨he, hc, hn⟩ | ⟨r, he, ho, hl, hc, sf, hn⟩
  · exact h3 k hk.1 hk.2.1 sq hc hn he
  · exact h5 k hk.1 hk.2.1 sq hc hn he
  · exact h7 k r hk.1 hk.2.1 sq ho hl hc sf hn he

end OMA.R_oeis_a386425_R1_H2_R1
