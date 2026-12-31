import OMAReductions.R_oeis_a238881_R1

-- Reduction oeis-a238881.R1.H2.R1 of step oeis-a238881.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a238881_R1_H2_R1

open OMA.S_oeis_a238881
open Finset

-- Put m = nk and v = pr(m) + m. Count the k with 2 ≤ k ≤ n,
-- 2k - 1 prime and m even. They form three disjoint classes.
--   * The least prime factor d of v satisfies d³ ≤ 10v.
--   * v is a product of two primes d ≤ r with 10r < d².
--   * v is prime.
-- The first two counts are bounded separately. The common threshold
-- T = floor(π(2n) * (n / φ(n)) * (n² / pr(n²))) uses only n.
-- Both estimates are conjectural. Integer sieving tested them for 501 ≤ n ≤ 7000.
-- Earlier observations on witnesses and parity appear in desk notes
-- 1122381 by @liuyd07 and 1655765 by @flash631.

-- Bound the first class by summing over small prime divisors after sieving
-- out every smaller prime. The desired margin is T + 2.
def H1 : Prop := ∀ n : ℕ, 500 < n →
    (∑ d ∈ {d ∈ Icc 3 (Nat.nthRoot 3 (10 * (pr (n ^ 2) + n ^ 2))) | d.Prime},
      Set.ncard {k : ℕ | 2 ≤ k ∧ k ≤ n ∧ (2 * k - 1).Prime ∧ 2 ∣ n * k ∧
        d ^ 3 ≤ 10 * (pr (n * k) + n * k) ∧ ¬ d ∣ n * k ∧ d ∣ pr (n * k) + n * k ∧
        ∀ q : ℕ, q.Prime → q < d → ¬ q ∣ pr (n * k) + n * k}) +
    n ^ 3 * Nat.primeCounting (2 * n) / (n.totient * pr (n ^ 2)) + 2 ≤
    #{k ∈ Icc 2 n | (2 * k - 1).Prime ∧ 2 ∣ n * k}

-- Bound the second class by T. Count products via the prime x of rank nk
-- using x + π(x) = d r. Include prime squares once by allowing d = r.
def H2 : Prop := ∀ n : ℕ, 500 < n →
    Set.ncard {z : ℕ × ℕ |
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ 10 * z.2 < z.1 ^ 2 ∧
      Nat.Coprime (z.1 * z.2) n ∧
      ∃ x : ℕ, x.Prime ∧ x + Nat.primeCounting x = z.1 * z.2 ∧
        n ∣ Nat.primeCounting x ∧ Nat.primeCounting x ≤ n ^ 2 ∧
        (2 * (Nat.primeCounting x / n) - 1).Prime} ≤
    n ^ 3 * Nat.primeCounting (2 * n) / (n.totient * pr (n ^ 2))

lemma index_of_multiplier (n k : ℕ) (hk : 2 ≤ k) :
    n * (2 * k - 1 + 1) / 2 = n * k := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), mul_left_comm,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma multiplier_iff (n k : ℕ) (hk : 2 ≤ k) :
    P n (2 * k - 1) ↔ (2 * k - 1).Prime ∧ k ≤ n ∧ (pr (n * k) + n * k).Prime := by
  have ho : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  unfold P
  rw [index_of_multiplier n k hk]
  exact ⟨fun h => ⟨h.1, by have := h.2.2.1; omega, h.2.2.2⟩,
         fun h => ⟨h.1, ho, by have := h.2.1; omega, h.2.2⟩⟩

lemma index_lt_prime (m : ℕ) (hm : 0 < m) : m < pr m := by
  unfold pr
  have := Nat.add_two_le_nth_prime (m - 1)
  omega

lemma coprime_to_index (m : ℕ) (hm : 0 < m) : Nat.Coprime (pr m + m) m := by
  have hp : (pr m).Prime := Nat.prime_nth_prime (m - 1)
  have hl := index_lt_prime m hm
  exact (Nat.coprime_add_self_left.mpr (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hm hl)))

-- The upper endpoint k = n corresponds to the allowed p = 2n - 1.
lemma count_multipliers (n : ℕ) :
    a n = #{k ∈ Icc 2 n | (2 * k - 1).Prime ∧ (pr (n * k) + n * k).Prime} := by
  let s := {k ∈ Icc 2 n | (2 * k - 1).Prime ∧ (pr (n * k) + n * k).Prime}
  have hs : {p | P n p} = (↑(s.image (fun k => 2 * k - 1)) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_coe, mem_image, s, mem_filter, mem_Icc]
    constructor
    · intro h
      have hp := h.1.odd_iff.mp h.2.1
      obtain ⟨b, hb⟩ := h.2.1
      have hk : 2 ≤ b + 1 := by omega
      have he : 2 * (b + 1) - 1 = p := by omega
      rw [← he, multiplier_iff n (b + 1) hk] at h
      exact ⟨b + 1, ⟨⟨hk, h.2.1⟩, h.1, h.2.2⟩, he⟩
    · rintro ⟨k, ⟨⟨h2, hn⟩, hp, hv⟩, rfl⟩
      exact (multiplier_iff n k h2).mpr ⟨hp, hn, hv⟩
  have hi : Set.InjOn (fun k : ℕ => 2 * k - 1) ↑s := by
    intro x hx y hy hxy
    have hx2 := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hy2 := (mem_Icc.mp (mem_filter.mp hy).1).1
    dsimp at hxy
    omega
  unfold a
  rw [hs, Set.ncard_coe_finset, card_image_of_injOn hi]

-- Write v = d r with d the least prime factor. A composite r would give
-- d² ≤ r, contradicting 10 r < d².
lemma split_large {v : ℕ} (hv : 1 < v) (hc : ¬ v.Prime) (hs : 10 * v < v.minFac ^ 3) :
    v.minFac.Prime ∧ (v / v.minFac).Prime ∧ v.minFac ≤ v / v.minFac ∧
    10 * (v / v.minFac) < v.minFac ^ 2 ∧ v.minFac * (v / v.minFac) = v := by
  have hd := Nat.minFac_prime (by omega : v ≠ 1)
  have he := Nat.minFac_le_div (by omega : 0 < v) hc
  have hm := Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have ht : 10 * (v / v.minFac) < v.minFac ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := v.minFac)
    rw [mul_left_comm, hm, ← pow_succ']
    exact hs
  refine ⟨hd, ?_, he, ht, hm⟩
  have hd2 := hd.two_le
  by_contra hp
  have hlo := Nat.minFac_prime (by omega : v / v.minFac ≠ 1)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v / v.minFac) hp
  have hdiv : (v / v.minFac).minFac ∣ v :=
    dvd_trans (Nat.minFac_dvd _) (Dvd.intro_left _ hm)
  have bound := Nat.minFac_le_of_dvd hlo.two_le hdiv
  have := Nat.pow_le_pow_left bound 2
  omega

lemma recover_factors {d r : ℕ} (hd : d.Prime) (hr : r.Prime) (hle : d ≤ r)
    (hb : 10 * r < d ^ 2) :
    ¬ (d * r).Prime ∧ 10 * (d * r) < (d * r).minFac ^ 3 ∧ (d * r).minFac = d ∧
      d * r / (d * r).minFac = r := by
  have h2 := hd.two_le
  have h4 : 1 < d * r := by nlinarith
  have hp := Nat.minFac_prime (by omega : d * r ≠ 1)
  have h : (d * r).minFac = d := by
    have hu := Nat.minFac_le_of_dvd hd.two_le (dvd_mul_right d r)
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (d * r)) with h | h
    · exact (hd.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one
    · have := (hr.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one
      omega
  refine ⟨Nat.not_prime_mul hd.ne_one hr.ne_one, ?_, h, ?_⟩
  · rw [h, mul_left_comm, pow_succ']
    exact (Nat.mul_lt_mul_left hd.pos).mpr hb
  · rw [h, Nat.mul_div_cancel_left _ hd.pos]

lemma rank_of_prime {m : ℕ} (hm : 0 < m) : Nat.primeCounting (pr m) = m := by
  have hp : (pr m).Prime := Nat.prime_nth_prime _
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hp,
    pr, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  omega

lemma prime_at_rank {x : ℕ} (hx : x.Prime) : pr (Nat.primeCounting x) = x := by
  rw [pr, Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hx,
    Nat.add_sub_cancel, Nat.nth_count hx]

lemma endpoint_strictMono (n : ℕ) (hn : 0 < n) :
    StrictMono (fun k => pr (n * k) + n * k) := by
  intro k l hkl
  have h := (Nat.mul_lt_mul_left hn).mpr hkl
  exact Nat.add_lt_add_of_le_of_lt
    (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le_sub_right h.le 1)) h

lemma four_le_endpoint {n k : ℕ} (hn : 500 < n) (hk : 2 ≤ k) :
    4 ≤ pr (n * k) + n * k := by
  have : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
  omega

-- Recover k from the prime rank in one direction, and take the ordered
-- factors of v in the other. Strict increase prevents two k giving one pair.
lemma switched_count (n : ℕ) (hn : 500 < n) :
    #{k ∈ Icc 2 n | (2 * k - 1).Prime ∧
      10 * (pr (n * k) + n * k) < (pr (n * k) + n * k).minFac ^ 3 ∧ ¬ (pr (n * k) + n * k).Prime} =
    Set.ncard {z : ℕ × ℕ |
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ 10 * z.2 < z.1 ^ 2 ∧
      Nat.Coprime (z.1 * z.2) n ∧
      ∃ x : ℕ, x.Prime ∧ x + Nat.primeCounting x = z.1 * z.2 ∧
        n ∣ Nat.primeCounting x ∧ Nat.primeCounting x ≤ n ^ 2 ∧
        (2 * (Nat.primeCounting x / n) - 1).Prime} := by
  let v := fun k => pr (n * k) + n * k
  let c := {k ∈ Icc 2 n | (2 * k - 1).Prime ∧ 10 * v k < (v k).minFac ^ 3 ∧ ¬ (v k).Prime}
  let f := fun k => ((v k).minFac, v k / (v k).minFac)
  have hpos : 0 < n := by omega
  have eq : {z : ℕ × ℕ |
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ 10 * z.2 < z.1 ^ 2 ∧
      Nat.Coprime (z.1 * z.2) n ∧
      ∃ x : ℕ, x.Prime ∧ x + Nat.primeCounting x = z.1 * z.2 ∧
        n ∣ Nat.primeCounting x ∧ Nat.primeCounting x ≤ n ^ 2 ∧
        (2 * (Nat.primeCounting x / n) - 1).Prime} = f '' (↑c : Set ℕ) := by
    ext ⟨d, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, c, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, hr, hle, hb, _, x, hx, hprod, hdv, hsz, hp⟩
      let k := Nat.primeCounting x / n
      change (2 * k - 1).Prime at hp
      have hp2 := hp.two_le
      have hk : 2 ≤ k := by omega
      have he : n * k = Nat.primeCounting x := Nat.mul_div_cancel' hdv
      have hkn : k ≤ n := by
        apply Nat.le_of_mul_le_mul_left _ hpos
        rw [he, ← pow_two]
        exact hsz
      have hv : v k = d * r := by
        dsimp [v]
        rw [he, prime_at_rank hx, hprod]
      obtain ⟨hc, hs, hl, hq⟩ := recover_factors hd hr hle hb
      refine ⟨k, ⟨⟨hk, hkn⟩, hp, ?_, ?_⟩, ?_⟩
      · rw [hv]; exact hs
      · rw [hv]; exact hc
      · dsimp [f]
        rw [hv, hq, hl]
    · rintro ⟨k, ⟨⟨hk, hkn⟩, hp, hs, hc⟩, hpair⟩
      have h4 : 4 ≤ v k := four_le_endpoint hn hk
      obtain ⟨hd, hr, hle, hb, hm⟩ := split_large (by omega : 1 < v k) hc hs
      have hmk : 0 < n * k := Nat.mul_pos hpos (by omega)
      have hcop : Nat.Coprime (v k) n :=
        (coprime_to_index (n * k) hmk).coprime_dvd_right (dvd_mul_right n k)
      have hdx : (v k).minFac = d := congrArg Prod.fst hpair
      have hrx : v k / (v k).minFac = r := congrArg Prod.snd hpair
      subst d r
      refine ⟨hd, hr, hle, hb, hm.symm ▸ hcop, pr (n * k), Nat.prime_nth_prime _, ?_⟩
      rw [rank_of_prime hmk, Nat.mul_div_cancel_left _ hpos, pow_two]
      exact ⟨hm.symm, dvd_mul_right n k, Nat.mul_le_mul_left n hkn, hp⟩
  have inj : Set.InjOn f (↑c : Set ℕ) := by
    intro i _ j _ h
    have he := congrArg (fun z : ℕ × ℕ => z.1 * z.2) h
    dsimp [f] at he
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd _), Nat.mul_div_cancel' (Nat.minFac_dvd _)] at he
    exact (endpoint_strictMono n hpos).injective he
  rw [eq, Set.InjOn.ncard_image inj, Set.ncard_coe_finset]

lemma parity {m : ℕ} (hm : 2 ≤ m) : 2 ∣ m ↔ ¬ 2 ∣ pr m + m := by
  have hp : (pr m).Prime := Nat.prime_nth_prime _
  have hl := index_lt_prime m (by omega)
  have := hp.eq_two_or_odd
  omega

lemma first_divisor {m d : ℕ} (hm : 0 < m) (hd : d.Prime) :
    (pr m + m).minFac = d ↔
    ¬ d ∣ m ∧ d ∣ pr m + m ∧ ∀ q : ℕ, q.Prime → q < d → ¬ q ∣ pr m + m := by
  have hpr : (pr m).Prime := Nat.prime_nth_prime _
  have := hpr.two_le
  have hp := Nat.minFac_prime (by omega : pr m + m ≠ 1)
  have hv := Nat.minFac_dvd (pr m + m)
  constructor
  · intro he
    rw [he] at hv
    refine ⟨?_, hv, ?_⟩
    · intro hm'
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, hd, hv, hm'⟩) (coprime_to_index m hm)
    · intro q hq hlt hdiv
      have := Nat.minFac_le_of_dvd hq.two_le hdiv
      omega
  · rintro ⟨_, hdiv, hmin⟩
    have hu := Nat.minFac_le_of_dvd hd.two_le hdiv
    exact hu.eq_or_lt.resolve_right (fun h => hmin _ hp h hv)

-- Every prime endpoint passes the cutoff. Classify the other survivors.
lemma sieve_identity (n : ℕ) (hn : 500 < n) :
    #{k ∈ Icc 2 n | (2 * k - 1).Prime ∧
      10 * (pr (n * k) + n * k) < (pr (n * k) + n * k).minFac ^ 3} =
    a n + Set.ncard {z : ℕ × ℕ |
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ 10 * z.2 < z.1 ^ 2 ∧
      Nat.Coprime (z.1 * z.2) n ∧
      ∃ x : ℕ, x.Prime ∧ x + Nat.primeCounting x = z.1 * z.2 ∧
        n ∣ Nat.primeCounting x ∧ Nat.primeCounting x ≤ n ^ 2 ∧
        (2 * (Nat.primeCounting x / n) - 1).Prime} := by
  let v := fun k => pr (n * k) + n * k
  let s := {k ∈ Icc 2 n | (2 * k - 1).Prime ∧ 10 * v k < (v k).minFac ^ 3}
  have hP : s.filter (fun k => (v k).Prime) =
      {k ∈ Icc 2 n | (2 * k - 1).Prime ∧ (v k).Prime} := by
    ext k
    simp only [s, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk, hp, _⟩, hv⟩
      exact ⟨hk, hp, hv⟩
    · rintro ⟨hk, hp, hv⟩
      have h4 : 4 ≤ v k := four_le_endpoint hn hk.1
      refine ⟨⟨hk, hp, ?_⟩, hv⟩
      rw [hv.minFac_eq, pow_succ]
      exact (Nat.mul_lt_mul_right (by omega : 0 < v k)).mpr (by nlinarith)
  have hC : s.filter (fun k => ¬ (v k).Prime) =
      {k ∈ Icc 2 n | (2 * k - 1).Prime ∧ 10 * v k < (v k).minFac ^ 3 ∧ ¬ (v k).Prime} := by
    ext k
    simp only [s, mem_filter]
    tauto
  change #s = _
  rw [← card_filter_add_card_filter_not (s := s)
    (fun k => (v k).Prime), hP, hC, count_multipliers, ← switched_count n hn]

-- Count each removed k under exactly one modulus, even if several divide v.
lemma sieve_partition (n : ℕ) (hn : 500 < n) :
    #{k ∈ Icc 2 n | (2 * k - 1).Prime ∧
      10 * (pr (n * k) + n * k) < (pr (n * k) + n * k).minFac ^ 3} +
    (∑ d ∈ {d ∈ Icc 3 (Nat.nthRoot 3 (10 * (pr (n ^ 2) + n ^ 2))) | d.Prime},
      Set.ncard {k : ℕ | 2 ≤ k ∧ k ≤ n ∧ (2 * k - 1).Prime ∧ 2 ∣ n * k ∧
        d ^ 3 ≤ 10 * (pr (n * k) + n * k) ∧ ¬ d ∣ n * k ∧ d ∣ pr (n * k) + n * k ∧
        ∀ q : ℕ, q.Prime → q < d → ¬ q ∣ pr (n * k) + n * k}) =
    #{k ∈ Icc 2 n | (2 * k - 1).Prime ∧ 2 ∣ n * k} := by
  let v := fun k => pr (n * k) + n * k
  let e := {k ∈ Icc 2 n | (2 * k - 1).Prime ∧ 2 ∣ n * k}
  let c := {k ∈ e | ¬ 10 * v k < (v k).minFac ^ 3}
  let D := {d ∈ Icc 3 (Nat.nthRoot 3 (10 * (pr (n ^ 2) + n ^ 2))) | d.Prime}
  have hpos : 0 < n := by omega
  have hmk : ∀ k, 2 ≤ k → 2 ≤ n * k := by
    intro k hk
    have := Nat.le_mul_of_pos_right n (by omega : 0 < k)
    omega
  have hs : {k ∈ Icc 2 n | (2 * k - 1).Prime ∧ 10 * v k < (v k).minFac ^ 3} =
      {k ∈ e | 10 * v k < (v k).minFac ^ 3} := by
    ext k
    simp only [e, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hk, hp, hl⟩
      refine ⟨⟨hk, hp, (parity (hmk k hk.1)).mpr ?_⟩, hl⟩
      intro hd
      have hv : 4 ≤ v k := four_le_endpoint hn hk.1
      have : (v k).minFac ^ 3 ≤ 2 ^ 3 :=
        Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide) hd) 3
      omega
    · rintro ⟨⟨hk, hp, _⟩, hl⟩
      exact ⟨hk, hp, hl⟩
  have maps : Set.MapsTo (fun k => (v k).minFac) (↑c : Set ℕ) ↑D := by
    intro k hk
    obtain ⟨hk, hl⟩ := mem_filter.mp hk
    obtain ⟨hk, _, he⟩ := mem_filter.mp hk
    obtain ⟨hk, hu⟩ := mem_Icc.mp hk
    have hv : 4 ≤ v k := four_le_endpoint hn hk
    have hp := Nat.minFac_prime (by omega : v k ≠ 1)
    have h3 : 3 ≤ (v k).minFac := by
      have htwo := hp.two_le
      have hne : (v k).minFac ≠ 2 := by
        intro heq
        have := Nat.minFac_dvd (v k)
        rw [heq] at this
        exact (parity (hmk k hk)).mp he this
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h3, ?_⟩, hp⟩
    apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    have hu' : v k ≤ v n := (endpoint_strictMono n hpos).monotone hu
    rw [pow_two]
    exact (le_of_not_gt hl).trans (Nat.mul_le_mul_left 10 hu')
  have hc : #c = (∑ d ∈ {d ∈ Icc 3 (Nat.nthRoot 3 (10 * (pr (n ^ 2) + n ^ 2))) | d.Prime},
      Set.ncard {k : ℕ | 2 ≤ k ∧ k ≤ n ∧ (2 * k - 1).Prime ∧ 2 ∣ n * k ∧
        d ^ 3 ≤ 10 * (pr (n * k) + n * k) ∧ ¬ d ∣ n * k ∧ d ∣ pr (n * k) + n * k ∧
        ∀ q : ℕ, q.Prime → q < d → ¬ q ∣ pr (n * k) + n * k}) := by
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro d hd
    have hdp := (mem_filter.mp hd).2
    rw [← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext k
    simp only [mem_coe, mem_filter, mem_Icc, Set.mem_ofPred_eq, c, e, not_lt]
    constructor
    · rintro ⟨⟨⟨⟨hk, hu⟩, hp, he⟩, hl⟩, heq⟩
      rw [heq] at hl
      exact ⟨hk, hu, hp, he, hl, (first_divisor (Nat.mul_pos hpos (by omega : 0 < k)) hdp).mp heq⟩
    · rintro ⟨hk, hu, hp, he, hl, hdv⟩
      have heq : (v k).minFac = d :=
        (first_divisor (Nat.mul_pos hpos (by omega : 0 < k)) hdp).mpr hdv
      refine ⟨⟨⟨⟨hk, hu⟩, hp, he⟩, ?_⟩, heq⟩
      rw [heq]
      exact hl
  rw [hs, ← hc]
  exact card_filter_add_card_filter_not (s := e) (fun k => 10 * v k < (v k).minFac ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a238881_R1.H2 := by
  intro h₁ h₂ n hn
  have h := sieve_partition n hn
  rw [sieve_identity n hn] at h
  have hsmall := h₁ n hn
  have hlarge := h₂ n hn
  have ha : 2 ≤ a n := by omega
  exact ⟨fun _ => by omega, fun he => by omega⟩

end OMA.R_oeis_a238881_R1_H2_R1
