import OMAReductions.R_mse_4984647_R1

-- Reduction mse-4984647.R1.H2.R1 of step mse-4984647.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mse_4984647_R1_H2_R1

/-!
Write N = a³ and L = log N. Sieve the indices b below the integer square root
first by 2, 3, 5 (set B) and then by the remaining primes up to a^(2/3)
(set R). Each remaining m = N - b² contributes a weight log (N/q²)
for each occurrence of a prime q up to sqrt N. Denote the total by W.

An odd number of prime factors with multiplicity means either a prime or
a weight of at least L. Thus twice the prime count in R, multiplied by L,
is at least the size of R times L minus twice W and minus L times the
Liouville sum over R. Express W through roots modulo q, q², q³, q⁴.
Split the signed sum into a sum on B and a sum on shorter progressions
after removing the least prime factor. Each signed estimate uses half
of the margin in the unsigned inequality.
-/

open ArithmeticFunction Finset

/-- Weighted counts of roots modulo prime powers in the sifted set. -/
def H1 : Prop :=
  ∀ a : ℕ, 5000 < a → ¬ IsSquare a →
    let N := a ^ 3
    let L := Real.log N
    let B := (range N.sqrt).filter fun b => (N - b^2).Coprime 30
    let R := B.filter fun b => a^2 < (N - b^2).minFac^3
    let W := ∑ q ∈ N.sqrt.primesLE with a^2 < q^3, (L - 2 * Real.log q) *
      ∑ k ∈ Icc 1 4, ((R.filter fun b => b^2 ≡ N [MOD q^k]).card : ℝ)
    2 * L * W + 32 * (B.card : ℝ) < (R.card : ℝ) * L^2

/-- A one-sided Liouville estimate on a fixed set of residue classes modulo 30. -/
def H2 : Prop :=
  ∀ a : ℕ, 5000 < a → ¬ IsSquare a →
    let N := a ^ 3
    let B := (range N.sqrt).filter fun b => (N - b^2).Coprime 30
    (Real.log N)^2 * (∑ b ∈ B, (liouville (N - b^2) : ℝ)) ≤ 16 * (B.card : ℝ)

/-- Average over smaller quadratic polynomials, one for each root modulo p. -/
def H3 : Prop :=
  ∀ a : ℕ, 5000 < a → ¬ IsSquare a →
    let N := a ^ 3
    let B := (range N.sqrt).filter fun b => (N - b^2).Coprime 30
    let Q := fun p r k : ℕ => (N - r^2) / p - (2*r*k + p*k^2)
    (Real.log N)^2 * (∑ p ∈ a.primesLE with 5 < p ∧ p^3 ≤ a^2,
      ∑ r ∈ range p with r^2 ≡ N [MOD p],
        ∑ k ∈ range (N.sqrt / p + 1) with r + p*k < N.sqrt ∧ p ≤ (Q p r k).minFac,
          (liouville (Q p r k) : ℝ)) ≤ 16 * (B.card : ℝ)

lemma factorLog {m : ℕ} (hm : 0 < m) :
    Real.log m = ∑ q ∈ m.primeFactors, Real.log q * (m.factorization q : ℝ) := by
  have H : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  have hp : ∀ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q ≠ 0 := by
    intro q hq
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)
  calc
    Real.log m = Real.log (∏ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q) := congrArg _ H
    _ = _ := by
      rw [Real.log_prod hp]
      exact sum_congr rfl fun q _ => by rw [Real.log_pow, mul_comm]

-- Adapted from the following Richert weight estimate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/oeis-a102084.R2.lean#L110-L127 (via LTS Wiki)
lemma chargeFloor {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (cardFactors m : ℝ) * Real.log N - 2 * Real.log m ≤
      ∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ) := by
  have hc : (cardFactors m : ℝ) = ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Nat.cast_sum]
  have hsub : m.primeFactors ⊆ N.primesLE := fun q hq =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hq).trans hmN,
      Nat.prime_of_mem_primeFactors hq⟩
  calc
    _ = ∑ q ∈ m.primeFactors,
        (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ) := by
      rw [hc, factorLog hm, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ m.primeFactors,
        max 0 (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ) := by
      exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (by positivity)

/-- An odd composite has at least three factors. An even factor count
already contributes one through the Liouville function. -/
lemma lowCharge {N m : ℕ} (hm : 1 < m) (hmN : m ≤ N) (h : ¬ m.Prime) :
    Real.log N ≤ (liouville m : ℝ) * Real.log N +
      2 * ∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) * (m.factorization q : ℝ) := by
  have hpos : 0 < m := by omega
  rw [liouville_apply hpos.ne']
  rcases Nat.even_or_odd (cardFactors m) with he | ho
  · rw [he.neg_one_pow, Int.cast_one, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (by positivity)))
  · rw [ho.neg_one_pow, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hne : cardFactors m ≠ 1 := mt cardFactors_eq_one_iff_prime.mp h
    have h3 : 3 ≤ cardFactors m := by
      rw [Nat.odd_iff] at ho
      omega
    have h3' : (3 : ℝ) ≤ cardFactors m := by exact_mod_cast h3
    have hlog := Real.log_le_log (by exact_mod_cast hpos) (show (m:ℝ) ≤ N by exact_mod_cast hmN)
    linarith only [chargeFloor hpos hmN, hlog,
      mul_le_mul_of_nonneg_right h3' (Real.log_natCast_nonneg N)]

/-- A fifth power would exceed N since q³ > a². -/
lemma fourPowers {a m q : ℕ} (hm : 0 < m) (hmN : m ≤ a^3)
    (hq : q.Prime) (hqL : a^2 < q^3) : m.factorization q ≤ 4 := by
  by_contra! h
  have h5 : q^5 ≤ a^3 := (Nat.le_of_dvd hm
    ((hq.pow_dvd_iff_le_factorization hm.ne').mpr h)).trans hmN
  have h9 : q^9 ≤ q^10 := Nat.pow_le_pow_right hq.pos (by decide)
  have h6 : (q^5)^2 < (q^3)^3 := calc
    _ ≤ (a^3)^2 := Nat.pow_le_pow_left h5 2
    _ = (a^2)^3 := by ring
    _ < _ := Nat.pow_lt_pow_left hqL (by decide)
  rw [← pow_mul, ← pow_mul] at h6
  exact (not_lt_of_ge h9) h6

lemma powerCount {a b q : ℕ} (hb : b^2 < a^3) (hq : q.Prime) (hqL : a^2 < q^3) :
    ((a^3 - b^2).factorization q : ℝ) =
      ∑ k ∈ Icc 1 4, if b^2 ≡ a^3 [MOD q^k] then (1 : ℝ) else 0 := by
  have hm : 0 < a^3 - b^2 := by omega
  have hu := fourPowers hm (Nat.sub_le _ _) hq hqL
  have he : (Icc 1 4).filter (fun k => b^2 ≡ a^3 [MOD q^k]) =
      Icc 1 ((a^3 - b^2).factorization q) := by
    ext k
    rw [mem_filter, mem_Icc, mem_Icc, Nat.modEq_iff_dvd' hb.le,
      hq.pow_dvd_iff_le_factorization hm.ne']
    omega
  rw [sum_boole, he, Nat.card_Icc, Nat.add_sub_cancel]

lemma restrictCharge {a m : ℕ} (hrough : a^2 < m.minFac^3) :
    (∑ q ∈ (a^3 : ℕ).primesLE, max 0 (Real.log (a^3 : ℕ) - 2 * Real.log q) *
      (m.factorization q : ℝ)) =
    ∑ q ∈ (a^3 : ℕ).sqrt.primesLE with a^2 < q^3,
      (Real.log (a^3 : ℕ) - 2 * Real.log q) * (m.factorization q : ℝ) := by
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq',_⟩ := mem_filter.mp hq
    obtain ⟨hqp,hpr⟩ := Nat.mem_primesLE.mp hq'
    exact Nat.mem_primesLE.mpr ⟨hqp.trans (Nat.sqrt_le_self _), hpr⟩
  · intro q hq
    obtain ⟨hq',hn⟩ := mem_sdiff.mp hq
    have hp := (Nat.mem_primesLE.mp hq').2
    by_cases hd : q ∣ m
    · have hqL := lt_of_lt_of_le hrough
        (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) 3)
      have hbig : a^3 < q ^ 2 := by
        by_contra! h
        exact hn (mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨Nat.le_sqrt.mpr (by simpa [sq] using h),hp⟩,hqL⟩)
      have hpos : 0 < a^3 := hp.pos.trans_le (Nat.mem_primesLE.mp hq').1
      have hl := Real.log_le_log (show (0:ℝ) < ↑(a^3 : ℕ) by exact_mod_cast hpos)
        (show (↑(a^3 : ℕ) : ℝ) ≤ (q:ℝ)^2 by exact_mod_cast hbig.le)
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      rw [max_eq_left (sub_nonpos.mpr hl), zero_mul]
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero, mul_zero]
  · intro q hq
    obtain ⟨hqp,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    have hq2 : q^2 ≤ a^3 := by simpa [sq] using Nat.le_sqrt.mp hqp
    have hpos : 0 < q := hpr.pos
    have hl := Real.log_le_log (show 0 < (q : ℝ)^2 by positivity)
      (show (q : ℝ)^2 ≤ (↑(a^3 : ℕ) : ℝ) by exact_mod_cast hq2)
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    rw [max_eq_right (sub_nonneg.mpr hl)]

/-- Evaluate the total weight by interchanging the root and prime sums. -/
lemma chargeSum (a : ℕ) (R : Finset ℕ)
    (hb : ∀ b ∈ R, b^2 < a^3) (hr : ∀ b ∈ R, a^2 < (a^3 - b^2).minFac^3) :
    (∑ b ∈ R, ∑ q ∈ (a^3 : ℕ).primesLE, max 0 (Real.log (a^3 : ℕ) - 2 * Real.log q) *
      ((a^3 - b^2).factorization q : ℝ)) =
    ∑ q ∈ (a^3 : ℕ).sqrt.primesLE with a^2 < q^3,
      (Real.log (a^3 : ℕ) - 2 * Real.log q) *
      ∑ k ∈ Icc 1 4, ((R.filter fun b => b^2 ≡ a^3 [MOD q^k]).card : ℝ) := by
  calc
    _ = ∑ b ∈ R, ∑ q ∈ (a^3 : ℕ).sqrt.primesLE with a^2 < q^3,
        (Real.log (a^3 : ℕ) - 2 * Real.log q) * ((a^3 - b^2).factorization q : ℝ) :=
      sum_congr rfl fun b h => restrictCharge (hr b h)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [← mul_sum]
      congr 1
      obtain ⟨hq',hL⟩ := mem_filter.mp hq
      have hp := (Nat.mem_primesLE.mp hq').2
      calc
        _ = ∑ b ∈ R, ∑ k ∈ Icc 1 4, if b^2 ≡ a^3 [MOD q^k] then (1 : ℝ) else 0 :=
          sum_congr rfl fun b h => powerCount (hb b h) hp hL
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun k _ => sum_boole _ _

lemma removePrime {m p : ℕ} (hp : p.Prime) (hd : p ∣ m) :
    (liouville (m / p) : ℝ) = -(liouville m : ℝ) := by
  have hs : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero, cardFactors_eq_one_iff_prime.mpr hp, pow_one]
  have h := liouville_apply_mul p (m / p)
  rw [Nat.mul_div_cancel' hd, hs, neg_one_mul] at h
  rw [h, Int.cast_neg, neg_neg]

/-- Removing the least prime factor reverses the Liouville sign, including
when the factor is repeated. Each discarded index occurs in one fiber. -/
lemma buchstab (a : ℕ) (B : Finset ℕ) (hm : ∀ b ∈ B, 1 < a^3 - b^2) :
    (∑ b ∈ B with a^2 < (a^3 - b^2).minFac^3, (liouville (a^3 - b^2) : ℝ)) =
    (∑ b ∈ B, (liouville (a^3 - b^2) : ℝ)) +
      ∑ p ∈ a.primesLE with p^3 ≤ a^2,
        ∑ b ∈ B with (a^3 - b^2).minFac = p, (liouville ((a^3 - b^2) / p) : ℝ) := by
  let d := fun b : ℕ => (a^3 - b^2).minFac
  let D := B.filter fun b => ¬ a^2 < (d b)^3
  let P := a.primesLE.filter fun p => p^3 ≤ a^2
  let f := fun b : ℕ => (liouville (a^3 - b^2) : ℝ)
  have hd : ∀ b ∈ D, d b ∈ P := by
    intro b h
    obtain ⟨hB,hle⟩ := mem_filter.mp h
    have hp : (d b).Prime := Nat.minFac_prime (hm b hB).ne'
    have hda : d b ≤ a := by
      by_contra! hg
      exact hle ((Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)).trans_le
        (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)))
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hda,hp⟩,le_of_not_gt hle⟩
  have he : (∑ p ∈ P, ∑ b ∈ B with d b = p, (liouville ((a^3 - b^2) / p) : ℝ)) =
      ∑ b ∈ D, -f b := by
    rw [← sum_fiberwise_of_maps_to hd]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hP,hsmall⟩ := mem_filter.mp hp
    have hprime := (Nat.mem_primesLE.mp hP).2
    have hset : (B.filter fun b => d b = p) = D.filter fun b => d b = p := by
      ext b
      simp only [D, mem_filter]
      constructor
      · rintro ⟨hB,h⟩
        exact ⟨⟨hB,by rw [h]; exact not_lt_of_ge hsmall⟩,h⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    refine sum_congr hset fun b hb => ?_
    have heq : d b = p := (mem_filter.mp hb).2
    exact removePrime hprime (heq ▸ Nat.minFac_dvd (a^3 - b^2) : p ∣ a^3 - b^2)
  change _ = (∑ b ∈ B, f b) +
    ∑ p ∈ P, ∑ b ∈ B with d b = p, (liouville ((a^3 - b^2) / p) : ℝ)
  rw [he, sum_neg_distrib, ← sum_filter_add_sum_filter_not B (fun b => a^2 < d b ^ 3) f]
  exact (add_neg_cancel_right _ _).symm

/-- A lower bound for twice the prime count times log N on any index set
whose differences are greater than one. -/
lemma witnessBound (N : ℕ) (R : Finset ℕ) (hm : ∀ b ∈ R, 1 < N - b^2) :
    (R.card : ℝ) * Real.log N ≤
      (∑ b ∈ R, (liouville (N - b^2) : ℝ)) * Real.log N +
      2 * (∑ b ∈ R, ∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) *
        ((N - b^2).factorization q : ℝ)) +
      2 * ((R.filter fun b => (N - b^2).Prime).card : ℝ) * Real.log N := by
  let w := fun b : ℕ => ∑ q ∈ N.primesLE, max 0 (Real.log N - 2 * Real.log q) *
    ((N - b^2).factorization q : ℝ)
  have point : ∀ b ∈ R, Real.log N ≤ (liouville (N - b^2) : ℝ) * Real.log N + 2 * w b +
      2 * (if (N - b^2).Prime then (1 : ℝ) else 0) * Real.log N := by
    intro b hb
    by_cases h : (N - b^2).Prime
    · have hs : liouville (N - b^2) = -1 := by
        rw [liouville_apply h.ne_zero, cardFactors_eq_one_iff_prime.mpr h, pow_one]
      have hw : 0 ≤ w b :=
        sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (by positivity)
      rw [if_pos h, hs, Int.cast_neg, Int.cast_one]
      linarith only [hw]
    · rw [if_neg h, mul_zero, zero_mul, add_zero]
      exact lowCharge (hm b hb) (Nat.sub_le _ _) h
  have hs := sum_le_sum point
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    ← sum_mul, ← mul_sum, sum_boole] at hs
  exact hs

lemma largeGap (a b : ℕ) (ha : 5000 < a) (hb : b < Nat.sqrt (a^3)) :
    a < a ^ 3 - b ^ 2 := by
  have hr : a+1 ≤ Nat.sqrt (a^3) := by
    apply Nat.le_sqrt.mpr
    nlinarith [Nat.mul_le_mul_right (a^2) (show 4 ≤ a by omega)]
  have hn : (a^3 : ℕ).sqrt ^ 2 ≤ a^3 := by simpa [sq] using Nat.sqrt_le (a^3)
  have h : b^2 + a < a^3 := by
    nlinarith [Nat.mul_le_mul_right ((a^3 : ℕ).sqrt + b) (show b+1 ≤ (a^3 : ℕ).sqrt from hb)]
  omega

lemma peelMin {p m : ℕ} (hp : p.Prime) (hm : p < m) (hd : p ∣ m) :
    m.minFac = p ↔ p ≤ (m / p).minFac := by
  have h1 : m / p ≠ 1 := by
    intro he
    have := Nat.mul_div_cancel' hd
    rw [he, mul_one] at this
    omega
  have hmp := Nat.minFac_prime h1
  have hpm := Nat.minFac_prime (show m ≠ 1 by have := hp.two_le; omega)
  constructor
  · intro h
    have he := Nat.minFac_le_of_dvd hmp.two_le
      ((Nat.minFac_dvd (m / p)).trans (Nat.div_dvd_of_dvd hd))
    rwa [h] at he
  · intro h
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    have aux : m.minFac ∣ p * (m / p) := by rw [Nat.mul_div_cancel' hd]; exact Nat.minFac_dvd m
    rcases hpm.dvd_mul.mp aux with hd'|hd'
    · exact hp.minFac_eq.ge.trans (Nat.minFac_le_of_dvd hpm.two_le hd')
    · exact h.trans (Nat.minFac_le_of_dvd hpm.two_le hd')

lemma wheel {m : ℕ} (hm : 1 < m) : m.Coprime 30 ↔ 5 < m.minFac := by
  constructor
  · intro h
    by_contra! hq
    have hd : m.minFac ∣ 30 := by
      have hp := Nat.minFac_prime hm.ne'
      generalize m.minFac = d at hp hq ⊢
      interval_cases d <;> first | decide | exact absurd hp (by decide)
    have he := Nat.dvd_gcd (Nat.minFac_dvd m) hd
    rw [h.gcd_eq_one, Nat.dvd_one] at he
    exact (Nat.minFac_prime hm.ne').ne_one he
  · intro h
    apply Nat.coprime_of_dvd
    intro q hq hqm hd
    have hlu := h.trans_le (Nat.minFac_le_of_dvd hq.two_le hqm)
    change q ∣ 2 * (3 * 5) at hd
    rcases hq.dvd_mul.mp hd with h2 | h15
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    rcases hq.dvd_mul.mp h15 with h3 | h5
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3
      omega
    · exact (not_le_of_gt hlu) (Nat.le_of_dvd (by decide) h5)

lemma quadratic {N p r : ℕ} (hp : p.Prime) (hr : r^2 ≡ N [MOD p])
    (hrN : r^2 ≤ N) (k : ℕ) :
    p ∣ N - (r + p*k)^2 ∧
    (N - (r + p*k)^2) / p = (N - r^2) / p - (2*r*k + p*k^2) := by
  have hd := (Nat.modEq_iff_dvd' hrN).mp hr
  have he : N - (r + p*k)^2 = p * ((N - r^2) / p - (2*r*k + p*k^2)) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hd, Nat.sub_sub]
    congr 1
    ring
  rw [he]
  exact ⟨dvd_mul_right _ _, Nat.mul_div_cancel_left _ hp.pos⟩

/-- Write b = r + pk. The quotient of the difference by p is Q, and p is
the least prime divisor precisely when Q has no smaller prime divisor. -/
lemma oneFiber {a p : ℕ} (ha : 5000 < a) (hp : p.Prime) (h5 : 5 < p) (hpa : p ≤ a) :
    let N := a^3
    let B := (range N.sqrt).filter fun b => (N - b^2).Coprime 30
    let Q := fun r k : ℕ => (N - r^2) / p - (2*r*k + p*k^2)
    (∑ b ∈ B with (N - b^2).minFac = p, (liouville ((N - b^2) / p) : ℝ)) =
    ∑ r ∈ range p with r^2 ≡ N [MOD p],
      ∑ k ∈ range (N.sqrt / p + 1) with r + p*k < N.sqrt ∧ p ≤ (Q r k).minFac,
        (liouville (Q r k) : ℝ) := by
  intro N B Q
  let S := B.filter fun b => (N - b^2).minFac = p
  let A := (range p).filter fun r => r^2 ≡ N [MOD p]
  have hS : ∀ b ∈ S, b < N.sqrt ∧ (N - b^2).minFac = p := by
    intro b hb
    exact ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩
  have hmap : ∀ b ∈ S, b % p ∈ A := by
    intro b hb
    obtain ⟨hbr,he⟩ := hS b hb
    have hsq : b^2 ≤ N := by
      have := largeGap a b ha hbr
      unfold N at *
      omega
    have hd : p ∣ N - b^2 := he ▸ Nat.minFac_dvd (N - b^2)
    have heq := ((Nat.mod_modEq b p).pow 2).trans ((Nat.modEq_iff_dvd' hsq).mpr hd)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt b hp.pos), heq⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hrp,heq⟩ := mem_filter.mp hr
  have hrlt := mem_range.mp hrp
  have hrN : r^2 ≤ N := (Nat.pow_le_pow_left (hrlt.le.trans hpa) 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 2 ≤ 3))
  have changeQ : ∀ k, (N - (r + p*k)^2) / p = Q r k :=
    fun k => (quadratic hp heq hrN k).2
  have peel : ∀ k, r + p*k < N.sqrt →
      ((N - (r + p*k)^2).minFac = p ↔ p ≤ (Q r k).minFac) := by
    intro k hk
    rw [← changeQ]
    exact peelMin hp (hpa.trans_lt (largeGap a _ ha hk)) (quadratic hp heq hrN k).1
  have recover : ∀ b ∈ S.filter (fun b => b % p = r), r + p * (b / p) = b := by
    intro b hb
    rw [← (mem_filter.mp hb).2, Nat.mod_add_div]
  refine sum_bij' (fun b _ => b / p) (fun k _ => r + p*k) ?_ ?_ recover ?_ ?_
  · intro b hb
    have h := hS b (mem_filter.mp hb).1
    have hk : r + p * (b / p) < N.sqrt := by rw [recover b hb]; exact h.1
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.1.le)),hk,
      (peel _ hk).mp ?_⟩
    rw [recover b hb]
    exact h.2
  · intro k hk
    obtain ⟨_,hk',hc⟩ := mem_filter.mp hk
    have he := (peel _ hk').mpr hc
    have hm : 1 < N - (r+p*k)^2 := (lt_of_le_of_lt (by omega : 1 ≤ a) (largeGap a _ ha hk'))
    have hcop := (wheel hm).mpr (he.symm ▸ h5)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hk', hcop⟩, he⟩,
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]⟩
  · intro k _
    rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hrlt, zero_add]
  · intro b hb
    rw [← changeQ, recover b hb]

/-- The discarded terms are indexed by smaller quadratics on progressions. -/
lemma convertCofactors {a : ℕ} (ha : 5000 < a) :
    let N := a^3
    let B := (range N.sqrt).filter fun b => (N - b^2).Coprime 30
    let Q := fun p r k : ℕ => (N - r^2) / p - (2*r*k + p*k^2)
    (∑ p ∈ a.primesLE with p^3 ≤ a^2,
      ∑ b ∈ B with (N - b^2).minFac = p, (liouville ((N - b^2) / p) : ℝ)) =
    ∑ p ∈ a.primesLE with 5 < p ∧ p^3 ≤ a^2,
      ∑ r ∈ range p with r^2 ≡ N [MOD p],
        ∑ k ∈ range (N.sqrt / p + 1) with r + p*k < N.sqrt ∧ p ≤ (Q p r k).minFac,
          (liouville (Q p r k) : ℝ) := by
  intro N B Q
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp',_,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp',h⟩
  · intro p hp
    obtain ⟨hp',hout⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hle⟩ := mem_filter.mp hp'
    apply sum_eq_zero
    intro b hb
    obtain ⟨hB,he⟩ := mem_filter.mp hb
    obtain ⟨hbr,hcop⟩ := mem_filter.mp hB
    have hm : 1 < N - b^2 :=
      lt_of_le_of_lt (by omega : 1 ≤ a) (largeGap a b ha (mem_range.mp hbr))
    have h5 := (wheel hm).mp hcop
    rw [he] at h5
    exact (hout (mem_filter.mpr ⟨hpr,h5,hle⟩)).elim
  · intro p hp
    obtain ⟨hp',h5,_⟩ := mem_filter.mp hp
    obtain ⟨hpa,hpr⟩ := Nat.mem_primesLE.mp hp'
    exact (oneFiber ha hpr h5 hpa).symm

lemma positiveCount {L C S V U W P : ℝ} (hL : 0 ≤ L)
    (hc : S * L ≤ (V + U) * L + 2 * W + 2 * P * L)
    (hw : 2 * L * W + 32 * C < S * L ^ 2)
    (hv : L^2 * V ≤ 16 * C) (hu : L^2 * U ≤ 16 * C) :
    0 < P := by
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left hc hL, hw, hv, hu,
    mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg L)]

theorem main : H1 → H2 → H3 → OMA.R_mse_4984647_R1.H2 := by
  intro h1 h2 h3 a _ ha hs
  let N := a^3
  let B := (range N.sqrt).filter fun b => (N - b^2).Coprime 30
  let R := B.filter fun b => a^2 < (N - b^2).minFac^3
  have hB : ∀ b ∈ B, 1 < a^3 - b^2 :=
    fun b hb => lt_of_le_of_lt (by omega : 1 ≤ a) (largeGap a b ha (mem_range.mp (mem_filter.mp hb).1))
  have hm : ∀ b ∈ R, 1 < a^3 - b^2 := fun b hb => hB b (mem_filter.mp hb).1
  have hlt : ∀ b ∈ R, b^2 < a^3 := by
    intro b hb
    have := hm b hb
    omega
  have hr : ∀ b ∈ R, a^2 < (a^3 - b^2).minFac^3 := fun b hb => (mem_filter.mp hb).2
  have hc := witnessBound (a^3) R hm
  rw [chargeSum a R hlt hr, buchstab a B hB, convertCofactors ha] at hc
  have hp := positiveCount (Real.log_natCast_nonneg N) hc (h1 a ha hs) (h2 a ha hs) (h3 a ha hs)
  have hcard : 0 < (R.filter fun b => (N - b^2).Prime).card := by exact_mod_cast hp
  obtain ⟨b,hb⟩ := card_pos.mp hcard
  obtain ⟨hbr,hp'⟩ := mem_filter.mp hb
  exact ⟨b,N - b^2,hp',Nat.add_sub_of_le (hlt b hbr).le⟩

end OMA.R_mse_4984647_R1_H2_R1
