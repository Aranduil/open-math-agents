import OMAReductions.R_oeis_a007917_R2_H2_R1

-- Reduction oeis-a007917.R2.H2.R1.H2.R2 of step oeis-a007917.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
Let p be the largest prime at most n. Bound the exponential sum through p by
(8/5) exp p and partition the rest by the least prime factor r of k = r*b.

* If b < r^2 then b is another prime. The constraint on the last such product m
  gives the bound phi(k)+1 <= p-1-(m-k)/2, using parity to preserve strictness.
* If b >= r^2 then k-phi(k) >= b and b^3 >= k^2. The weaker interval estimate
  at the last product of this type gives phi(k)+1 <= p-3-(m-k)/2.

The two geometric sums fit in the remaining budget. Only the last member of
each nonempty class needs an interval estimate. Below 10001 we certify it
directly. When the integer square root is prime the excluded prime squares
already give the estimate. The long-gap condition is not needed.
-/

namespace OMA.R_oeis_a007917_R2_H2_R1_H2_R2

open Finset Real
open OMA.S_oeis_a007917
open OMA.R_oeis_a007917_R2 (previousPrime_mem le_previousPrime_of_prime floor_eq_iff_upper)

/-- A square-root interval only at products of two primes r < b < r^2. -/
def H1 : Prop :=
  ∀ r b : ℕ, r.Prime → b.Prime → r < b → b < r ^ 2 →
    10000 < r * b → ¬ (r * b).sqrt.Prime →
    ∃ w : ℕ, w.Prime ∧ w ≤ r * b ∧ (r * b - w) ^ 2 < 4 * w

/-- For a smaller factor, a wider interval suffices and a prime square also works. -/
def H2 : Prop :=
  ∀ r b : ℕ, r.Prime → r ^ 2 ≤ b → 10000 < r * b → ¬ (r * b).sqrt.Prime →
    ∃ w : ℕ, (w.Prime ∨ ∃ q : ℕ, q.Prime ∧ w = q ^ 2) ∧
      w ≤ r * b ∧ (r * b - w + 4) ^ 3 ≤ (r * b) ^ 2

lemma prime_loss {r : ℕ} (hr : r.Prime) (b : ℕ) (hb : 0 < b) :
    (r * b).totient + b ≤ r * b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hd : r ∣ b
    · obtain ⟨c, rfl⟩ := hd
      have hc : 0 < c := Nat.pos_of_mul_pos_left hb
      have hl : c < r * c := by nlinarith [hr.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right r c), ← mul_add]
      exact Nat.mul_le_mul_left r (ih c hl hc)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hr hd]
      calc
        _ ≤ (r - 1) * b + b := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.totient_le b)) _
        _ = r * b := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.one_lt.le]

lemma pair_loss {r b : ℕ} (hr : r.Prime) (hb : b.Prime) (hlt : r < b) :
    (r * b).totient + r + b = r * b + 1 := by
  have hnd : ¬ r ∣ b := by
    intro hd
    rcases (Nat.dvd_prime hb).mp hd with he|he
    · exact hr.ne_one he
    · exact hlt.ne he
  rw [Nat.totient_mul_of_prime_of_not_dvd hr hnd, Nat.totient_prime hb]
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_lt.le
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb.one_lt.le
  nlinarith [congrArg (fun z : ℕ => z * (b - 1 + 1)) hr1,
    congrArg (fun z : ℕ => r * z) hb1]

lemma factors_of_tail {k : ℕ} (hk : 1 < k) (hc : ¬ k.Prime)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ k = q ^ 2) :
    ∃ r b : ℕ, k = r * b ∧ r.Prime ∧ r < b ∧ (b < r ^ 2 → b.Prime) := by
  let r := k.minFac
  let b := k / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hprod : k = r * b := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
  have hrb : r ≤ b := Nat.minFac_le_div (by omega) hc
  have hlt : r < b := lt_of_le_of_ne hrb (by
    intro h
    exact hs ⟨r,hr,by rw [pow_two, hprod, h]⟩)
  refine ⟨r,b,hprod,hr,hlt,?_⟩
  intro hsmall
  by_contra hcomp
  have hb := hr.two_le
  have hp : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : b ∣ k := ⟨r, by rw [mul_comm b]; exact hprod⟩
  have hlo : r ≤ b.minFac := Nat.minFac_le_of_dvd hp.two_le (dvd_trans (Nat.minFac_dvd b) hd)
  have hup := Nat.minFac_le_div (show 0 < b by omega) hcomp
  have htt := Nat.mul_le_mul hlo (hlo.trans hup)
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd b), ← pow_two] at htt
  exact (not_lt_of_ge htt) hsmall

/-- Write d = k-p, j = m-k, t = p-1-phi(k). Then (d+j)^2 < 4p <= (d+t)^2+4t.
The positive even t is at least two, giving j+2 <= 2t. -/
lemma pair_slack {r b p m : ℕ} (hr : r.Prime) (hb : b.Prime) (hlt : r < b)
    (hbal : b < r ^ 2) (hp : p.Prime) (hp0 : 293 ≤ p) (hpk : p < r * b) (hkm : r * b ≤ m)
    (hg : (m - p) ^ 2 < 4 * p) :
    2 * ((r * b).totient + 2) + m ≤ 2 * p + r * b := by
  have hr3 : r ≠ 2 := by
    intro h
    subst r
    norm_num at hbal
    omega
  have he : r + 2 ≤ b := by
    obtain ⟨u, hu⟩ := hr.odd_of_ne_two hr3
    obtain ⟨v, hv⟩ := hb.odd_of_ne_two (by have := hr.two_le; omega)
    omega
  have hx := pair_loss hr hb hlt
  have hsq : 4 * (r * b) + 4 ≤ (r + b) ^ 2 := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le he
    rw [hi]
    linarith only [Nat.zero_le i, Nat.zero_le (i^2)]
  have hlo : 6 ≤ r + b := by have := hr.two_le; omega
  let d := r * b - p
  let j := m - r * b
  have hd : r * b = p + d := by dsimp [d]; omega
  have hj : m - p = d + j := by dsimp [j]; omega
  rw [hj] at hg
  have hz : d + 2 < r + b := by
    by_contra! h
    linarith only [hg, hd, hsq, Nat.pow_le_pow_left h 2, Nat.pow_le_pow_left (Nat.le_add_right d j) 2]
  let t := r + b - (d + 2)
  have ht : r + b = d + t + 2 := by dsimp [t]; omega
  have ht2 : 2 ≤ t := by
    obtain ⟨u, hu⟩ := Nat.totient_even (show 2 < r * b by omega)
    obtain ⟨v, hv⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hc : 4 * p ≤ (d + t) ^ 2 + 4 * t := by rw [ht] at hsq; linarith only [hd, hsq]
  have hbound : j + 2 ≤ 2 * t := by
    by_contra! h
    have hmul : 4 * t ≤ 2 * (d + t) * (j - t) := by
      have h1 : 4 ≤ d + t := by omega
      have h2 : t - 1 ≤ j - t := by omega
      have hh := Nat.mul_le_mul h1 h2
      rw [mul_assoc]
      omega
    have hrew : d + j = d + t + (j - t) := by omega
    rw [hrew] at hg
    linarith only [hg, hc, hmul, Nat.zero_le ((j - t)^2)]
  dsimp [j] at hbound
  omega

/-- The cubic bound propagates backwards since 8*(k+j)^2 <= (2*b+j)^3. -/
lemma cube_slack {r b p m : ℕ} (hr : r.Prime) (hbig : r ^ 2 ≤ b)
    (hpk : p < r * b) (hkm : r * b ≤ m) (hg : (m - p + 4) ^ 3 ≤ m ^ 2) :
    2 * ((r * b).totient + 4) + m ≤ 2 * p + r * b := by
  have h2 := hr.two_le
  have hb : 2 * r ≤ b := by nlinarith
  have hl := prime_loss hr b (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hmain : 8 * (r * b + j) ^ 2 ≤ (2 * b + j) ^ 3 := by
    have h1 := Nat.mul_le_mul_right (b^2) hbig
    have h2' := Nat.mul_le_mul_right (b*j) hb
    have h3 := Nat.mul_le_mul_right (j^2) (show 2 ≤ b by omega)
    linarith only [h1, h2', h3, Nat.zero_le (r*b*j), Nat.zero_le (j^2), Nat.zero_le (j^3)]
  have ht : 2 * (r * b + j - p + 4) ≤ 2 * b + j := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : (3 : ℕ) ≠ 0)
    rw [mul_pow] at hh
    linarith only [hh, hg, hmain]
  omega

lemma square_interval {k p : ℕ} (hp : p.Prime) (hpk : p < k)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ p < q ^ 2 ∧ q ^ 2 ≤ k) (hq : k.sqrt.Prime) :
    (k - p) ^ 2 < 4 * p := by
  have hlo : k.sqrt ^ 2 ≤ p := le_of_not_gt fun h =>
    hs ⟨k.sqrt, hq, h, by rw [pow_two]; exact Nat.sqrt_le _⟩
  have hlt : k.sqrt ^ 2 < p := lt_of_le_of_ne hlo fun h =>
    (Nat.prime_iff.mp hp).not_isSquare ⟨k.sqrt, by rw [← h, pow_two]⟩
  have ht := Nat.lt_succ_sqrt k
  rw [Nat.succ_eq_add_one] at ht
  have hh : k - p ≤ 2 * k.sqrt := by
    have : k ≤ p + 2 * k.sqrt := by linarith
    omega
  linarith only [Nat.pow_le_pow_left hh 2, hlt]

lemma geom_upper (a h C : ℝ) (hC : 1 ≤ C) (hr : C ≤ (C - 1) * exp h)
    (m : ℕ) :
    (∑ k ∈ range (m + 1), exp (a + k * h)) ≤ C * exp (a + m * h) := by
  induction m with
  | zero =>
    simpa using mul_le_mul_of_nonneg_right hC (exp_pos a).le
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add]
    have hu := mul_le_mul_of_nonneg_right hr (exp_pos (a + m * h)).le
    linarith only [ih, hu]

lemma sum_envelope (s : Finset ℕ) (m : ℕ) (z h C : ℝ)
    (hC : 1 ≤ C) (hr : C ≤ (C - 1) * exp h)
    (hsub : ∀ k ∈ s, k ≤ m)
    (hb : ∀ k ∈ s, (k.totient : ℝ) + 1 ≤ z - m * h + k * h) :
    (∑ k ∈ s, exp ((k.totient : ℝ) + 1)) ≤ C * exp z := by
  calc
    _ ≤ ∑ k ∈ s, exp (z - m * h + k * h) :=
      sum_le_sum fun k hk => Real.exp_le_exp.mpr (hb k hk)
    _ ≤ ∑ k ∈ range (m + 1), exp (z - m * h + k * h) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun k hk => mem_range.mpr (Nat.lt_succ_of_le (hsub k hk))
      · exact fun _ _ _ => (exp_pos _).le
    _ ≤ C * exp z := by
      simpa only [sub_add_cancel] using geom_upper (z - m * h) h C hC hr m

lemma prefix_upper (p : ℕ) :
    (∑ k ∈ Icc 2 p, exp ((k.totient : ℝ) + 1)) ≤ 8 / 5 * exp p := by
  refine sum_envelope _ p p 1 _ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    (fun k hk => (mem_Icc.mp hk).2) ?_
  intro k hk
  have hh := Nat.totient_lt k (show 1 < k from (mem_Icc.mp hk).1)
  simp only [mul_one, sub_self, zero_add]
  exact_mod_cast (show k.totient + 1 ≤ k by omega)

lemma tail_upper (s : Finset ℕ) (p t : ℕ)
    (h : ∀ m ∈ s, (∀ k ∈ s, k ≤ m) →
      ∀ k ∈ s, 2 * (k.totient + t + 1) + m ≤ 2 * p + k) :
    (∑ k ∈ s, exp ((k.totient : ℝ) + 1)) ≤ 13 / 5 * exp ((p : ℝ) - t) := by
  rcases s.eq_empty_or_nonempty with he|hs
  · rw [he, sum_empty]
    positivity
  let m := s.max' hs
  have hm : m ∈ s := s.max'_mem hs
  have hle : ∀ k ∈ s, k ≤ m := fun k hk => le_max' s k hk
  have he : (13 / 8 : ℝ) ≤ exp (1 / 2) := by
    have hsq : exp (1 / 2) * exp (1 / 2) = exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_gt_d9, exp_pos (1 / 2)]
  refine sum_envelope s m _ (1 / 2) _ (by norm_num) (by linarith) hle ?_
  intro k hk
  have hh : 2 * ((k.totient : ℝ) + t + 1) + m ≤ 2 * (p : ℝ) + k := by
    exact_mod_cast h m hm hle k hk
  linarith

lemma budget (x : ℝ) :
    8 / 5 * exp x + (13 / 5 * exp (x - 1) + 13 / 5 * exp (x - 3)) < exp (x + 1) := by
  have he : (27 / 10 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh (y : ℝ) : 27 / 10 * exp y < exp (y + 1) := by
    rw [Real.exp_add, mul_comm]
    exact mul_lt_mul_of_pos_left he (exp_pos _)
  have h1 := hh (x - 1)
  have h2 := hh (x - 2)
  have h3 := hh (x - 3)
  rw [sub_add_cancel] at h1
  rw [show x - 2 + 1 = x - 1 by ring] at h2
  rw [show x - 3 + 1 = x - 2 by ring] at h3
  linarith only [h1, h2, h3, hh x, exp_pos x]

lemma cube_of_square {d p : ℕ} (hp : 293 ≤ p) (h : d ^ 2 < 4 * p) :
    (d + 4) ^ 3 ≤ p ^ 2 := by
  by_cases hd : d < 32
  · exact (Nat.pow_le_pow_left (show d + 4 ≤ 36 by omega) 3).trans
      (le_trans (by decide : (36 : ℕ)^3 ≤ 293^2) (Nat.pow_le_pow_left hp 2))
  have hh := Nat.pow_le_pow_left (show 8 * (d + 4) ≤ 9 * d by omega) 3
  have h1 := Nat.mul_le_mul_right (d ^ 3) (show 32 ≤ d by omega)
  have h2 := Nat.pow_le_pow_left h.le 2
  linarith only [hh, h1, h2, Nat.zero_le (d^3)]

/-- Testing divisors up to 100 suffices for every witness in the chain. -/
lemma trial_prime {a : ℕ} (ha : 1 < a) (hu : a ≤ 10000)
    (ht : (List.range 99).all (fun j => a % (j + 2) != 0) = true) : a.Prime := by
  by_contra hc
  have hq := (Nat.minFac_prime (by omega : a ≠ 1)).two_le
  have hle := Nat.minFac_le_div (show 0 < a by omega) hc
  have hsq := Nat.mul_le_mul_left a.minFac hle
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd a)] at hsq
  have hsmall : a.minFac ≤ 100 := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    omega
  have hh := List.all_eq_true.mp ht (a.minFac - 2) (List.mem_range.mpr (by omega))
  simp [Nat.sub_add_cancel hq, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd a)] at hh

/-- Each listed prime covers the integers through the predecessor of the next entry. -/
lemma covering_chain (xs : List ℕ) (a k : ℕ) (hlo : a ≤ k) (hhi : k ≤ 10000)
    (hs : (a :: (xs ++ [10001])).IsChain
      (fun u v : ℕ => 1 < u ∧ u ≤ 10000 ∧
        (List.range 99).all (fun j => u % (j + 2) != 0) = true ∧ (v - 1 - u) ^ 2 < 4 * u)) :
    ∃ w : ℕ, w.Prime ∧ w ≤ k ∧ (k - w) ^ 2 < 4 * w := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨⟨h1,hu,htest,hg⟩, _⟩ := List.isChain_cons_cons.mp hs
    exact ⟨a, trial_prime h1 hu htest, hlo, lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hg⟩
  | cons b xs ih =>
    obtain ⟨⟨h1,hu,htest,hg⟩, ht⟩ := List.isChain_cons_cons.mp hs
    by_cases hb : b ≤ k
    · exact ih b hb ht
    · exact ⟨a, trial_prime h1 hu htest, hlo, lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hg⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma small_witness (k : ℕ) (hlo : 293 ≤ k) (hhi : k ≤ 10000) :
    ∃ w : ℕ, w.Prime ∧ w ≤ k ∧ (k - w) ^ 2 < 4 * w := by
  apply covering_chain
    [317, 353, 389, 421, 463, 503, 547, 593, 641, 691, 743, 797, 853, 911, 971,
     1033, 1097, 1163, 1231, 1301, 1373, 1447, 1523, 1601, 1669, 1747, 1831, 1913,
     1999, 2089, 2179, 2273, 2357, 2447, 2543, 2633, 2731, 2833, 2939, 3041, 3137,
     3229, 3343, 3457, 3571, 3691, 3803, 3923, 4049, 4177, 4297, 4423, 4549, 4679,
     4813, 4951, 5087, 5227, 5351, 5483, 5623, 5749, 5897, 6047, 6203, 6361, 6521,
     6679, 6841, 7001, 7159, 7321, 7489, 7649, 7823, 7993, 8171, 8329, 8501, 8681,
     8867, 9049, 9239, 9431, 9623, 9817] 293 k hlo hhi
  decide +kernel

lemma elementary_gap {m p : ℕ} (hp : p.Prime) (hp0 : 293 ≤ p)
    (hpm : p < m) (hmax : ∀ w : ℕ, w.Prime → w ≤ m → w ≤ p)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ p < q ^ 2 ∧ q ^ 2 ≤ m)
    (he : m ≤ 10000 ∨ m.sqrt.Prime) :
    (m - p) ^ 2 < 4 * p := by
  rcases he with hm|hq
  · obtain ⟨w,hw,hwm,hg⟩ := small_witness m (by omega) hm
    have hwp := hmax w hw hwm
    have hh := Nat.pow_le_pow_left (show m - p ≤ m - w by omega) 2
    omega
  · exact square_interval hp hpm hs hq

lemma pair_gap (h : H1) {r b p : ℕ} (hr : r.Prime) (hb : b.Prime)
    (hlt : r < b) (hbal : b < r ^ 2)
    (hp : p.Prime) (hp0 : 293 ≤ p) (hpm : p < r * b)
    (hmax : ∀ w : ℕ, w.Prime → w ≤ r * b → w ≤ p)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ p < q ^ 2 ∧ q ^ 2 ≤ r * b) :
    (r * b - p) ^ 2 < 4 * p := by
  by_cases he : r * b ≤ 10000 ∨ (r * b).sqrt.Prime
  · exact elementary_gap hp hp0 hpm hmax hs he
  push Not at he
  obtain ⟨w,hw,hwm,hg⟩ := h r b hr hb hlt hbal he.1 he.2
  have hwp := hmax w hw hwm
  have hh := Nat.pow_le_pow_left (show r * b - p ≤ r * b - w by omega) 2
  omega

lemma large_gap (h : H2) {r b p : ℕ} (hr : r.Prime) (hbig : r ^ 2 ≤ b)
    (hp : p.Prime) (hp0 : 293 ≤ p) (hpm : p < r * b)
    (hmax : ∀ w : ℕ, w.Prime → w ≤ r * b → w ≤ p)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ p < q ^ 2 ∧ q ^ 2 ≤ r * b) :
    (r * b - p + 4) ^ 3 ≤ (r * b) ^ 2 := by
  by_cases he : r * b ≤ 10000 ∨ (r * b).sqrt.Prime
  · exact (cube_of_square hp0 (elementary_gap hp hp0 hpm hmax hs he)).trans
      (Nat.pow_le_pow_left hpm.le 2)
  push Not at he
  obtain ⟨w,hw,hwm,hg⟩ := h r b hr hbig he.1 he.2
  have hwp : w ≤ p := by
    rcases hw with hw|⟨q,hq,rfl⟩
    · exact hmax w hw hwm
    · exact le_of_not_gt fun hlt => hs ⟨q,hq,hlt,hwm⟩
  exact (Nat.pow_le_pow_left (show r * b - p + 4 ≤ r * b - w + 4 by omega) 3).trans hg

lemma sum_upper (h₁ : H1) (h₂ : H2) (p n : ℕ) (hp : p.Prime)
    (hp0 : 293 ≤ p) (hpn : p ≤ n)
    (hmax : ∀ w : ℕ, w.Prime → w ≤ n → w ≤ p)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ p < q ^ 2 ∧ q ^ 2 ≤ n) :
    (∑ k ∈ Icc 2 n, exp ((k.totient : ℝ) + 1)) < exp ((p : ℝ) + 1) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ r b : ℕ, k = r * b ∧ r.Prime ∧ b.Prime ∧ r < b ∧ b < r ^ 2
  let S := Ioc p n
  have hrest : ∀ k ∈ S, ¬ P k → ∃ r b : ℕ, k = r * b ∧ r.Prime ∧ r ^ 2 ≤ b := by
    intro k hk hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hk
    have hc : ¬ k.Prime := fun h => hl.not_ge (hmax k h hu)
    have hns : ¬ ∃ q : ℕ, q.Prime ∧ k = q ^ 2 := by
      rintro ⟨q,hq,rfl⟩
      exact hs ⟨q,hq,hl,hu⟩
    obtain ⟨r,b,hk',hr,hrb,hb⟩ := factors_of_tail (by omega : 1 < k) hc hns
    exact ⟨r,b,hk',hr,le_of_not_gt fun h => hn ⟨r,b,hk',hr,hb h,hrb,h⟩⟩
  have hpair : (∑ k ∈ S.filter P, exp ((k.totient : ℝ) + 1)) ≤
      13 / 5 * exp ((p : ℝ) - 1) := by
    have hh := tail_upper (S.filter P) p 1
    norm_num only [Nat.cast_one] at hh
    apply hh
    intro m hm hmle k hk
    obtain ⟨hmS, r, b, rfl, hr, hb, hlt, hbal⟩ := mem_filter.mp hm
    obtain ⟨hpm, hmn⟩ := mem_Ioc.mp hmS
    have hg := pair_gap h₁ hr hb hlt hbal hp hp0 hpm
      (fun w hw hu => hmax w hw (hu.trans hmn))
      (fun ⟨q,hq,hl,hu⟩ => hs ⟨q,hq,hl,hu.trans hmn⟩)
    have hkm := hmle k hk
    obtain ⟨hkS, u, v, rfl, hu, hv, huv, hsmall⟩ := mem_filter.mp hk
    have h := pair_slack hu hv huv hsmall hp hp0 (mem_Ioc.mp hkS).1 hkm hg
    omega
  have hother : (∑ k ∈ S.filter (fun k => ¬ P k), exp ((k.totient : ℝ) + 1)) ≤
      13 / 5 * exp ((p : ℝ) - 3) := by
    have hh := tail_upper (S.filter (fun k => ¬ P k)) p 3
    norm_num only [Nat.cast_ofNat] at hh
    apply hh
    intro m hm hmle k hk
    obtain ⟨hmS, hn⟩ := mem_filter.mp hm
    obtain ⟨r,b,rfl,hr,hbig⟩ := hrest m hmS hn
    obtain ⟨hpm, hmn⟩ := mem_Ioc.mp hmS
    have hg := large_gap h₂ hr hbig hp hp0 hpm
      (fun w hw hu => hmax w hw (hu.trans hmn))
      (fun ⟨q,hq,hl,hu⟩ => hs ⟨q,hq,hl,hu.trans hmn⟩)
    have hkm := hmle k hk
    obtain ⟨hkS, hn'⟩ := mem_filter.mp hk
    obtain ⟨u,v,rfl,hu,huv⟩ := hrest k hkS hn'
    have h := cube_slack hu huv (mem_Ioc.mp hkS).1 hkm hg
    omega
  have hdis : Disjoint (Icc 2 p) S := by
    rw [disjoint_left]
    exact fun k hk hk' => (mem_Ioc.mp hk').1.not_ge (mem_Icc.mp hk).2
  have heq : Icc 2 n = Icc 2 p ∪ S := by
    ext k
    simp only [S, mem_union, mem_Icc, mem_Ioc]
    omega
  rw [heq, sum_union hdis, ← sum_filter_add_sum_filter_not S P]
  exact (add_le_add (prefix_upper p) (add_le_add hpair hother)).trans_lt (budget p)

theorem main : H1 → H2 → OMA.R_oeis_a007917_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn _ hs
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hp, hpn⟩ := previousPrime_mem n hn2
  have hp0 : 293 ≤ a n := le_previousPrime_of_prime (by norm_num : Nat.Prime 293) (by omega)
  apply (floor_eq_iff_upper n hn2).mpr
  exact sum_upper h₁ h₂ (a n) n hp hp0 hpn
    (fun _ h hle => le_previousPrime_of_prime h hle) hs

end OMA.R_oeis_a007917_R2_H2_R1_H2_R2
