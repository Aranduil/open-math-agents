import OMAReductions.R_oeis_a237839_R1_H3_R1_H2_R1

-- Step oeis-a237839.R1.H3.R1.H2.R1.H1
-- Certifies the twin-prime count inequality on [n, n^2] for all 404 < n <= 808.
-- Uses a GMP geometric-series bitmask prime sieve up to 652866, SWAR popcount on
-- slices between the 139 twin-prime-rank intervals, and a packed witness table of
-- up to 5 multiples k*n per n.

namespace OMA.A237839Med

open OMA.S_oeis_a237839

private def geomMask (q m : ℕ) : ℕ :=
  ((1 <<< (m * q)) - 1) / ((1 <<< q) - 1)

private def multMask (N q : ℕ) : ℕ :=
  (geomMask q (N / q - 1)) <<< (2 * q)

private def sievePrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]

private def sieveMask (N : ℕ) : ℕ :=
  sievePrimes.foldl (fun acc q => acc ||| multMask N q) 3

private def primeBits : ℕ :=
  let all := (1 <<< 652867) - 1
  all ^^^ (sieveMask 652866 &&& all)

private def twinBits : ℕ :=
  primeBits &&& (primeBits >>> 2)

private def swarMask (w B : ℕ) : ℕ :=
  ((1 <<< w) - 1) * geomMask (2 * w) B

private def swarRec : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | r + 1, w, x =>
    let m := swarMask w (1 <<< r)
    swarRec r (2 * w) ((x &&& m) + ((x >>> w) &&& m))

private def countSlice (lo len : ℕ) : ℕ :=
  swarRec 15 1 ((twinBits >>> lo) &&& ((1 <<< len) - 1))

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => P lo
  | d + 1, lo => allRange P d lo && allRange P d (lo + (1 <<< d))

private theorem allRange_spec (P : ℕ → Bool) :
    ∀ d lo k, lo ≤ k → k < lo + 2 ^ d → allRange P d lo = true → P k = true
  | 0, lo, k, h1, h2, h => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, k, h1, h2, h => by
    simp only [allRange, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hk : k < lo + 2 ^ d
    · exact allRange_spec P d lo k h1 hk h.1
    · exact allRange_spec P d (lo + 2 ^ d) k (by omega) (by rw [pow_succ'] at h2; omega) h.2

private theorem shiftLeft_one (n : ℕ) : (1 : ℕ) <<< n = 2 ^ n := by
  simp [Nat.shiftLeft_eq]

private theorem geomMask_eq (q m : ℕ) : geomMask q m = (2 ^ (m * q) - 1) / (2 ^ q - 1) := by
  simp [geomMask, shiftLeft_one]

private theorem geomMask_zero (q : ℕ) : geomMask q 0 = 0 := by
  simp [geomMask_eq]

private theorem geomMask_succ {q : ℕ} (hq : 0 < q) (m : ℕ) :
    geomMask q (m + 1) = geomMask q m + 2 ^ (m * q) := by
  rw [geomMask_eq, geomMask_eq]
  have hd_pos : 0 < 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    omega
  have h1 : 1 ≤ 2 ^ (m * q) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 1 ≤ 2 ^ q := Nat.one_le_pow _ 2 (by decide)
  have hnum : 2 ^ ((m + 1) * q) - 1 = (2 ^ (m * q) - 1) + 2 ^ (m * q) * (2 ^ q - 1) := by
    have hexp : 2 ^ ((m + 1) * q) = 2 ^ (m * q) * 2 ^ q := by
      rw [Nat.add_mul, one_mul, pow_add]
    rw [hexp, Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ (m * q) ≤ 2 ^ (m * q) * 2 ^ q := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hnum, Nat.add_mul_div_right _ _ hd_pos]

private theorem geomMask_lt (q m : ℕ) :
    geomMask q m < 2 ^ (m * q) := by
  rw [geomMask_eq]
  have h1 : 1 ≤ 2 ^ (m * q) := Nat.one_le_pow _ 2 (by decide)
  have hle : (2 ^ (m * q) - 1) / (2 ^ q - 1) ≤ 2 ^ (m * q) - 1 := Nat.div_le_self _ _
  omega

private theorem testBit_add_mul_two_pow {a b n k : ℕ} (ha : a < 2 ^ n) :
    (a + b * 2 ^ n).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hk
  · have hpow : 2 ^ n = 2 ^ k * (2 * 2 ^ (n - k - 1)) := by
      rw [← pow_succ', ← pow_add, show k + (n - k - 1 + 1) = n by omega]
    have hpos : 0 < 2 ^ k := by positivity
    rw [hpow, ← mul_assoc, mul_comm b (2 ^ k), mul_assoc, Nat.add_mul_div_left _ _ hpos]
    have heven : (b * (2 * 2 ^ (n - k - 1))) % 2 = 0 := by
      rw [show b * (2 * 2 ^ (n - k - 1)) = 2 * (b * 2 ^ (n - k - 1)) by ring]
      exact Nat.mul_mod_right 2 _
    rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
  · have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by
      rw [← pow_add, show n + (k - n) = k by omega]
    have hpos : 0 < 2 ^ n := by positivity
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_geomMask {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ∀ k : ℕ, (geomMask q m).testBit k = true ↔ k < m * q ∧ q ∣ k := by
  induction m with
  | zero =>
    intro k
    simp [geomMask_zero]
  | succ m ih =>
    intro k
    rw [geomMask_succ hq m]
    have hlt := geomMask_lt q m
    have htb := testBit_add_mul_two_pow (b := 1) hlt (k := k)
    rw [one_mul] at htb
    rw [htb]
    split_ifs with hk
    · rw [ih k]
      constructor
      · intro ⟨_, hd⟩; exact ⟨by nlinarith, hd⟩
      · intro ⟨_, hd⟩; exact ⟨hk, hd⟩
    · have h1 : (1 : ℕ).testBit (k - m * q) = true ↔ k - m * q = 0 := by
        cases hdiff : k - m * q with
        | zero => simp
        | succ d => simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (show 1 < 2 ^ (d + 1) by
            have : 2 ≤ 2 ^ (d + 1) := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega)]
      rw [h1]
      constructor
      · intro hdiff
        have hkeq : k = m * q := by omega
        subst hkeq
        exact ⟨by nlinarith, dvd_mul_left q m⟩
      · intro ⟨hkl, hd⟩
        obtain ⟨t, ht⟩ := hd
        have h1' : m * q ≤ q * t := by omega
        have h2' : q * t < (m + 1) * q := by omega
        have ht_eq : t = m := by nlinarith
        rw [ht, ht_eq, mul_comm]
        exact Nat.sub_self _

private theorem testBit_foldl_lor (f : ℕ → ℕ) :
    ∀ (L : List ℕ) (init k : ℕ),
      (L.foldl (fun acc q => acc ||| f q) init).testBit k = true ↔
        init.testBit k = true ∨ ∃ q ∈ L, (f q).testBit k = true
  | [], init, k => by simp
  | q :: rest, init, k => by
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [testBit_foldl_lor f rest (init ||| f q) k, Nat.testBit_or, Bool.or_eq_true]
    tauto

private def sievePrimeCheck (q : ℕ) : Bool :=
  if q ≤ 808 then decide (q.Prime ↔ q ∈ sievePrimes) else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem sievePrimeCheck_ok : allRange sievePrimeCheck 10 0 = true := by
  decide +kernel

private theorem sievePrimes_spec {q : ℕ} (hq : q ≤ 808) : q.Prime ↔ q ∈ sievePrimes := by
  have h := allRange_spec sievePrimeCheck 10 0 q (by omega) (by omega) sievePrimeCheck_ok
  simpa [sievePrimeCheck, hq] using h

private theorem sievePrimes_mem_le : ∀ q ∈ sievePrimes, q ≤ 808 := by
  decide +kernel

private theorem sievePrimes_mem_prime : ∀ q ∈ sievePrimes, q.Prime := by
  intro q hq
  exact (sievePrimes_spec (sievePrimes_mem_le q hq)).mpr hq

private theorem testBit_sieveMask {k : ℕ} (hk : k ≤ 652866) :
    (sieveMask 652866).testBit k = true ↔ ¬ k.Prime := by
  unfold sieveMask
  rw [testBit_foldl_lor (multMask 652866) sievePrimes 3 k]
  constructor
  · rintro (h3 | ⟨q, hq, hm⟩)
    · have hk2 : k < 2 := by
        by_contra hge
        have hlt3 : (3 : ℕ) < 2 ^ 2 := by decide
        have hge2 : 2 ≤ k := by omega
        have hpow : 3 < 2 ^ k := lt_of_lt_of_le hlt3 (Nat.pow_le_pow_right (by decide) hge2)
        have hfalse : (3 : ℕ).testBit k = false := by
          simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hpow]
        rw [hfalse] at h3
        exact Bool.false_ne_true h3
      intro hp
      have := hp.two_le
      omega
    · have hqp : q.Prime := sievePrimes_mem_prime q hq
      have hq2 : 2 ≤ q := hqp.two_le
      unfold multMask at hm
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨h2q, hgm⟩ := hm
      rw [testBit_geomMask (by omega) _ _] at hgm
      obtain ⟨_, hdvd⟩ := hgm
      have hqk : q ∣ k := by
        have hsub : k = (k - 2 * q) + 2 * q := by omega
        rw [hsub]
        exact dvd_add hdvd (dvd_mul_left q 2)
      intro hkp
      rcases hkp.eq_one_or_self_of_dvd q hqk with h1 | hself
      · omega
      · omega
  · intro hnp
    by_cases hk2 : k < 2
    · left
      interval_cases k <;> decide
    · right
      set q := k.minFac
      have hqp : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ k := Nat.minFac_dvd k
      have hqsq : q ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
      have hqle : q ≤ 808 := by nlinarith
      have hqmem : q ∈ sievePrimes := (sievePrimes_spec hqle).mp hqp
      refine ⟨q, hqmem, ?_⟩
      unfold multMask
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hq2 : 2 ≤ q := hqp.two_le
      have h2q : 2 * q ≤ k := by nlinarith
      refine ⟨h2q, ?_⟩
      rw [testBit_geomMask (by omega)]
      obtain ⟨t, ht⟩ := hqdvd
      have ht_ge2 : 2 ≤ t := by nlinarith
      have ht_le : t ≤ 652866 / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have hdiff : k - 2 * q = (t - 2) * q := by
        rw [Nat.sub_mul, ht, mul_comm]
      refine ⟨?_, ?_⟩
      · rw [hdiff]
        have : t - 2 < 652866 / q - 1 := by omega
        exact Nat.mul_lt_mul_of_pos_right this (by omega)
      · rw [hdiff]
        exact dvd_mul_left q (t - 2)

private theorem testBit_primeBits {k : ℕ} (hk : k ≤ 652866) :
    primeBits.testBit k = true ↔ k.Prime := by
  unfold primeBits
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, shiftLeft_one, Nat.testBit_two_pow_sub_one]
  have hk2 : k < 652867 := by omega
  simp only [hk2, decide_true, Bool.and_true, Bool.true_xor, Bool.not_eq_true']
  constructor
  · intro hf
    by_contra hnp
    have ht := (testBit_sieveMask hk).mpr hnp
    rw [ht] at hf
    exact Bool.noConfusion hf
  · intro hp
    cases hb : (sieveMask 652866).testBit k with
    | false => rfl
    | true => exact absurd hp ((testBit_sieveMask hk).mp hb)

private theorem testBit_twinBits {k : ℕ} (hk : k ≤ 652864) :
    twinBits.testBit k = true ↔ k.Prime ∧ (k + 2).Prime := by
  unfold twinBits
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
    show 2 + k = k + 2 by omega, testBit_primeBits (by omega), testBit_primeBits (by omega)]

private theorem testBit_swarMask {w : ℕ} (hw : 0 < w) (B : ℕ) :
    ∀ k : ℕ, (swarMask w B).testBit k = true ↔ k < B * (2 * w) ∧ k % (2 * w) < w := by
  induction B with
  | zero =>
    intro k
    simp [swarMask, geomMask_zero]
  | succ B ih =>
    intro k
    have hstep : swarMask w (B + 1) = swarMask w B + (2 ^ w - 1) * 2 ^ (B * (2 * w)) := by
      unfold swarMask
      rw [shiftLeft_one, geomMask_succ (by omega : 0 < 2 * w) B, mul_add]
    have hlt : swarMask w B < 2 ^ (B * (2 * w)) := by
      unfold swarMask
      rw [shiftLeft_one]
      have hgm : geomMask (2 * w) B * (2 ^ (2 * w) - 1) ≤ 2 ^ (B * (2 * w)) - 1 := by
        rw [geomMask_eq]
        exact Nat.div_mul_le_self _ _
      have hle : 2 ^ w - 1 ≤ 2 ^ (2 * w) - 1 := by
        have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hprod : (2 ^ w - 1) * geomMask (2 * w) B ≤ geomMask (2 * w) B * (2 ^ (2 * w) - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hle
      have h1 : 1 ≤ 2 ^ (B * (2 * w)) := Nat.one_le_pow _ 2 (by decide)
      omega
    rw [hstep, testBit_add_mul_two_pow hlt]
    split_ifs with hk
    · rw [ih k]
      constructor
      · intro ⟨_, hmod⟩; exact ⟨by nlinarith, hmod⟩
      · intro ⟨_, hmod⟩; exact ⟨hk, hmod⟩
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      have hB1 : (B + 1) * (2 * w) = B * (2 * w) + 2 * w := by ring
      constructor
      · intro hdiff
        have hlt2 : k < (B + 1) * (2 * w) := by omega
        have hmod : k % (2 * w) = k - B * (2 * w) := by
          have hk_eq : k = (k - B * (2 * w)) + B * (2 * w) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨hlt2, by omega⟩
      · intro ⟨hlt2, hmod⟩
        have hlt_rem : k - B * (2 * w) < 2 * w := by omega
        have hmod_eq : k % (2 * w) = k - B * (2 * w) := by
          have hk_eq : k = (k - B * (2 * w)) + B * (2 * w) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_rem]
        omega

private def chunk (x w j : ℕ) : ℕ := (x / 2 ^ (j * w)) % 2 ^ w

private def chunkSum (x w : ℕ) : ℕ → ℕ
  | 0 => 0
  | B + 1 => chunkSum x w B + chunk x w B

private theorem testBit_chunk (x w j i : ℕ) :
    (chunk x w j).testBit i = (decide (i < w) && x.testBit (j * w + i)) := by
  unfold chunk
  rw [Nat.testBit_mod_two_pow]
  congr 1
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← pow_add]

private theorem add_div_pow_eq_of_no_carry {a b Q : ℕ} (hQ : 0 < Q)
    (hnc : ∀ j : ℕ, (a / Q ^ j) % Q + (b / Q ^ j) % Q < Q) :
    ∀ j : ℕ, (a + b) / Q ^ j = a / Q ^ j + b / Q ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := add_div_pow_eq_of_no_carry hQ hnc j
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    set u := a / Q ^ j
    set v := b / Q ^ j
    have hu : u = Q * (u / Q) + u % Q := (Nat.div_add_mod u Q).symm
    have hv : v = Q * (v / Q) + v % Q := (Nat.div_add_mod v Q).symm
    have hrem : u % Q + v % Q < Q := hnc j
    have hsum : u + v = (u % Q + v % Q) + Q * (u / Q + v / Q) := by linarith
    rw [hsum, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hrem, Nat.zero_add]

private theorem chunk_add_of_no_carry {a b W : ℕ}
    (hnc : ∀ j : ℕ, chunk a W j + chunk b W j < 2 ^ W) (j : ℕ) :
    chunk (a + b) W j = chunk a W j + chunk b W j := by
  have hQ : 0 < 2 ^ W := by positivity
  have hpow : ∀ t : ℕ, 2 ^ (t * W) = (2 ^ W) ^ t := fun t => by rw [mul_comm, pow_mul]
  have hnc' : ∀ t : ℕ, (a / (2 ^ W) ^ t) % 2 ^ W + (b / (2 ^ W) ^ t) % 2 ^ W < 2 ^ W := by
    intro t
    have := hnc t
    unfold chunk at this
    rwa [hpow t] at this
  have hdiv := add_div_pow_eq_of_no_carry hQ hnc' j
  unfold chunk
  rw [hpow j, hdiv, Nat.add_mod, Nat.mod_eq_of_lt (hnc' j)]

private theorem chunk_land_swarMask {x w B j : ℕ} (hw : 0 < w) (hj : j < B) :
    chunk (x &&& swarMask w B) (2 * w) j = chunk x w (2 * j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_chunk, testBit_chunk, Nat.testBit_and]
  by_cases hi : i < w
  · have hi2 : i < 2 * w := by omega
    simp only [hi, hi2, decide_true, Bool.true_and]
    have hmk : (swarMask w B).testBit (j * (2 * w) + i) = true := by
      rw [testBit_swarMask hw B]
      refine ⟨by nlinarith, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi2]
      exact hi
    rw [hmk, Bool.and_true]
    congr 1; ring
  · simp only [hi, decide_false, Bool.false_and]
    by_cases hi2 : i < 2 * w
    · simp only [hi2, decide_true, Bool.true_and]
      have hmk : (swarMask w B).testBit (j * (2 * w) + i) = false := by
        cases hb : (swarMask w B).testBit (j * (2 * w) + i) with
        | false => rfl
        | true =>
          exfalso
          have h := (testBit_swarMask hw B _).mp hb
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi2] at h
          omega
      rw [hmk, Bool.and_false]
    · simp [hi2]

private theorem chunk_shiftRight_land_swarMask {x w B j : ℕ} (hw : 0 < w) (hj : j < B) :
    chunk ((x >>> w) &&& swarMask w B) (2 * w) j = chunk x w (2 * j + 1) := by
  rw [chunk_land_swarMask hw hj]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_chunk, testBit_chunk, Nat.testBit_shiftRight]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    congr 1; ring
  · simp [hi]

private theorem land_swarMask_lt {x w B : ℕ} (hw : 0 < w) :
    x &&& swarMask w B < 2 ^ (B * (2 * w)) := by
  have hmk : swarMask w B < 2 ^ (B * (2 * w)) := by
    unfold swarMask
    rw [shiftLeft_one]
    have hgm : geomMask (2 * w) B * (2 ^ (2 * w) - 1) ≤ 2 ^ (B * (2 * w)) - 1 := by
      rw [geomMask_eq]; exact Nat.div_mul_le_self _ _
    have hle : 2 ^ w - 1 ≤ 2 ^ (2 * w) - 1 := by
      have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hprod : (2 ^ w - 1) * geomMask (2 * w) B ≤ geomMask (2 * w) B * (2 ^ (2 * w) - 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hle
    have h1 : 1 ≤ 2 ^ (B * (2 * w)) := Nat.one_le_pow _ 2 (by decide)
    omega
  exact lt_of_le_of_lt Nat.and_le_right hmk

private theorem chunkSum_pair {x y w : ℕ} : ∀ B : ℕ,
    (∀ j < B, chunk y (2 * w) j = chunk x w (2 * j) + chunk x w (2 * j + 1)) →
    chunkSum y (2 * w) B = chunkSum x w (2 * B)
  | 0, _ => rfl
  | B + 1, h => by
    have ih := chunkSum_pair B (fun j hj => h j (by omega))
    simp only [chunkSum, ih, h B (by omega)]
    have h2 : 2 * (B + 1) = 2 * B + 1 + 1 := by omega
    rw [h2, chunkSum, chunkSum]
    omega

private theorem swarRec_eq : ∀ (r w x : ℕ), 0 < w →
    x < 2 ^ (2 ^ r * w) →
    (∀ j < 2 ^ r, chunk x w j ≤ w) →
    swarRec r w x = chunkSum x w (2 ^ r)
  | 0, w, x, _, hx, _ => by
    simp only [swarRec, pow_zero, one_mul, chunkSum, chunk, zero_mul, pow_zero, Nat.div_one,
      Nat.zero_add] at hx ⊢
    exact (Nat.mod_eq_of_lt hx).symm
  | r + 1, w, x, hw, hx, hbound => by
    unfold swarRec
    rw [shiftLeft_one]
    set B := 2 ^ r
    set a := x &&& swarMask w B
    set b := (x >>> w) &&& swarMask w B
    have ha_lt : a < 2 ^ (B * (2 * w)) := land_swarMask_lt hw
    have hb_lt : b < 2 ^ (B * (2 * w)) := land_swarMask_lt hw
    have hnc : ∀ j : ℕ, chunk a (2 * w) j + chunk b (2 * w) j < 2 ^ (2 * w) := by
      intro j
      by_cases hj : j < B
      · rw [chunk_land_swarMask hw hj, chunk_shiftRight_land_swarMask hw hj]
        have h1 : chunk x w (2 * j) ≤ w := hbound (2 * j) (by rw [pow_succ']; omega)
        have h2 : chunk x w (2 * j + 1) ≤ w := hbound (2 * j + 1) (by rw [pow_succ']; omega)
        have hlt : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
        omega
      · have ha0 : chunk a (2 * w) j = 0 := by
          unfold chunk
          have hpow : 2 ^ (B * (2 * w)) ≤ 2 ^ (j * (2 * w)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha_lt hpow)]; simp
        have hb0 : chunk b (2 * w) j = 0 := by
          unfold chunk
          have hpow : 2 ^ (B * (2 * w)) ≤ 2 ^ (j * (2 * w)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le hb_lt hpow)]; simp
        rw [ha0, hb0]; positivity
    have hchunk : ∀ j < B, chunk (a + b) (2 * w) j = chunk x w (2 * j) + chunk x w (2 * j + 1) := by
      intro j hj
      rw [chunk_add_of_no_carry hnc j, chunk_land_swarMask hw hj, chunk_shiftRight_land_swarMask hw hj]
    have hab_bound : ∀ j < B, chunk (a + b) (2 * w) j ≤ 2 * w := by
      intro j hj
      rw [hchunk j hj]
      have h1 : chunk x w (2 * j) ≤ w := hbound (2 * j) (by rw [pow_succ']; omega)
      have h2 : chunk x w (2 * j + 1) ≤ w := hbound (2 * j + 1) (by rw [pow_succ']; omega)
      omega
    have hab_lt : a + b < 2 ^ (B * (2 * w)) := by
      have hQ : 0 < 2 ^ (2 * w) := by positivity
      have hpow : ∀ t : ℕ, 2 ^ (t * (2 * w)) = (2 ^ (2 * w)) ^ t := fun t => by rw [mul_comm, pow_mul]
      have hnc' : ∀ t : ℕ, (a / (2 ^ (2 * w)) ^ t) % 2 ^ (2 * w) +
          (b / (2 ^ (2 * w)) ^ t) % 2 ^ (2 * w) < 2 ^ (2 * w) := by
        intro t; have := hnc t; unfold chunk at this; rwa [hpow t] at this
      have hdiv0 : (a + b) / (2 ^ (2 * w)) ^ B = 0 := by
        rw [add_div_pow_eq_of_no_carry hQ hnc' B, ← hpow B,
          Nat.div_eq_of_lt ha_lt, Nat.div_eq_of_lt hb_lt]
      rw [hpow B]
      by_contra hge
      have hge' : (2 ^ (2 * w)) ^ B ≤ a + b := by omega
      have hpos : 0 < (a + b) / (2 ^ (2 * w)) ^ B :=
        Nat.div_pos hge' (by positivity)
      omega
    rw [swarRec_eq r (2 * w) (a + b) (by omega) hab_lt hab_bound]
    rw [chunkSum_pair B hchunk]
    congr 1; rw [pow_succ']

private theorem chunkSum_one_eq_count (x : ℕ) : ∀ n : ℕ,
    chunkSum x 1 n = Nat.count (fun k => x.testBit k = true) n
  | 0 => rfl
  | n + 1 => by
    rw [chunkSum, chunkSum_one_eq_count x n, Nat.count_succ]
    congr 1
    unfold chunk
    rw [mul_one, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (x / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : (x / 2 ^ n) % 2 = 1
    · simp [h]
    · simp [h]; omega

private theorem count_eq_card_filter (P : ℕ → Prop) [DecidablePred P] :
    ∀ N : ℕ, Nat.count P N = ((Finset.range N).filter P).card
  | 0 => by simp
  | N + 1 => by
    rw [Nat.count_succ, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), count_eq_card_filter P N]
    · exact count_eq_card_filter P N

private theorem T_zero : T 0 = 0 := by
  decide

private theorem T_succ (x : ℕ) :
    T (x + 1) = T x + if (x + 1).Prime ∧ (x + 1 + 2).Prime then 1 else 0 := by
  unfold T
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private theorem T_mono {a b : ℕ} (hab : a ≤ b) : T a ≤ T b := by
  unfold T
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

private theorem T_add_eq_filter (lo : ℕ) : ∀ len : ℕ,
    T (lo + len) = T lo + ((Finset.range len).filter (fun d => (lo + 1 + d).Prime ∧ (lo + 1 + d + 2).Prime)).card
  | 0 => by simp
  | len + 1 => by
    rw [show lo + (len + 1) = lo + len + 1 by omega, T_succ, T_add_eq_filter lo len,
      Finset.range_add_one, Finset.filter_insert]
    have hEq : lo + len + 1 = lo + 1 + len := by omega
    rw [hEq]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · omega

private theorem T_add_eq_countSlice {lo len : ℕ} (hlen : len ≤ 2 ^ 15) (hhi : lo + len ≤ 652864) :
    T (lo + len) = T lo + countSlice (lo + 1) len := by
  rw [T_add_eq_filter]
  congr 1
  unfold countSlice
  set x := (twinBits >>> (lo + 1)) &&& ((1 <<< len) - 1)
  have hx_lt : x < 2 ^ (2 ^ 15 * 1) := by
    have h1 : x ≤ (1 <<< len) - 1 := Nat.and_le_right
    rw [shiftLeft_one] at h1
    have h2 : 2 ^ len ≤ 2 ^ (2 ^ 15 * 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 ≤ 2 ^ len := Nat.one_le_pow _ 2 (by decide)
    omega
  have hx_bound : ∀ j < 2 ^ 15, chunk x 1 j ≤ 1 := by
    intro j _
    unfold chunk
    have : (x / 2 ^ (j * 1)) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [swarRec_eq 15 1 x (by decide) hx_lt hx_bound, chunkSum_one_eq_count, count_eq_card_filter]
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  change (d < len ∧ (lo + 1 + d).Prime ∧ (lo + 1 + d + 2).Prime) ↔
    (d < 2 ^ 15 ∧ x.testBit d = true)
  have htb : x.testBit d = true ↔ d < len ∧ (lo + 1 + d).Prime ∧ (lo + 1 + d + 2).Prime := by
    dsimp only [x]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, shiftLeft_one, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ht, hd⟩
      exact ⟨hd, (testBit_twinBits (by omega)).mp ht⟩
    · rintro ⟨hd, hp⟩
      exact ⟨(testBit_twinBits (by omega)).mpr hp, hd⟩
  rw [htb]
  constructor
  · rintro ⟨hd, hp⟩; exact ⟨by omega, hd, hp⟩
  · rintro ⟨_, hd, hp⟩; exact ⟨hd, hp⟩

private theorem zero_slice_no_twins {lo len : ℕ}
    (hz : (twinBits >>> lo) &&& ((1 <<< len) - 1) = 0) :
    ∀ x : ℕ, lo ≤ x → x < lo + len → twinBits.testBit x = false := by
  intro x hlo hhi
  have h := congrArg (fun z => z.testBit (x - lo)) hz
  rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight, shiftLeft_one,
    Nat.testBit_two_pow_sub_one, show lo + (x - lo) = x by omega,
    decide_eq_true (show x - lo < len by omega), Bool.and_true] at h
  exact h

private theorem T_eq_of_zero_slice {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 652864)
    (hz : (twinBits >>> (a + 1)) &&& ((1 <<< (b - a)) - 1) = 0) :
    T b = T a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [T_succ, ih (by omega) (by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit, Nat.testBit_and, shiftLeft_one, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < b - a
      · simp only [hi, decide_true, Bool.and_true]
        rw [Nat.testBit_shiftRight]
        exact zero_slice_no_twins hz (a + 1 + i) (by omega) (by omega)
      · simp [hi])]
    have hno : ¬ ((b + 1).Prime ∧ (b + 1 + 2).Prime) := by
      intro hp
      have ht := (testBit_twinBits hb).mpr hp
      have hf := zero_slice_no_twins hz (b + 1) (by omega) (by omega)
      rw [hf] at ht
      exact Bool.false_ne_true ht
    simp [hno]

private def ivPacked : ℕ :=
  0x533a483619014f39a6f6130233390d3607018b3142358f03473005b57d008f2e9b756500a72c203541012b2a4cf529003b21b1749f00d71e87746f0017169033eb0077118db39d01f710b9739100b30dba336705030b7d33430077028db2bf00d7020232b3006afe60f27101defa013229003af94af21d00bef30d71c30076f0d431a50016ef19b181015aea74f145000ae58830f1035ee06ff0af01a2dfb9b0a300d6de68309100b2dde6708503fadd09f0790166d8cbf03d00fad72d301f0196d443affb00eed1d46fd1006ad074afb3002ecf6e2fa1018acb19af5900caca4f2f4d003ac5ff2f0b0022c474aeed0106c0f6aeb7018abb1e6e570046b538adfd014eb3206de501a2b1ffadd30052b1412dc7012aad9e6d8b003aad57ed850136a8d06d3d0112a7abed2b0016a703ed1f00eea4baed010346a262ece30196a037ecb90076a0072cb3005e9c17ec5f014e9950ec2f000a92b96bb7005290e32b9902928690eaf1009a85d92ae50016828faaa900b281b26a970106808c6a7f006a7e8aaa6100167a6e6a1f014e77f629f5003a6e25a94d018a6c02292300226a3ae90500b2674e68db001665ce68bd001660a8a85d00ca60142851018a5ec2a83f002e5d82682700d65d54a82100225a26e7eb002258cde7cd01ea56a2e79d003a55f2a78b002e52a02755012a5240274f00fa4d42e6fb00464a2ba6b900224919e6a100be47b96683005244ef665302624431a64701123e0ce5cf01ae3d8765c900be3bd0a5ab005e3aee2593000a35a2252700b234dfe515003a341fe50901de3386e4fd01f6311864cd003a2d88647f003a2abaa44301662952a425007628b16419005228012407009a2777e3fb012a20ec637100be1fd26359012a1e43633b01d21dbea33501361d09e329012a16ace293012a15aba281006a14b4e269024a13f1e257003a1272a2390052107ce20901660e42e1cd00d60d28e1af00820ca961a3004609fb215b008e08b5a137000a07ae6119003a071c210d009a05f020ef0112058ae0e3000a049ae0c5003a046660bf00760404e0b300b2031ae095001602c0e089004601ff606b008201e16065005201246047002200f1603b009a008fe02900220050201d003a001de01100160011200b00160003a005000a00016003

private def ivSlot (i : ℕ) : ℕ := (ivPacked >>> (48 * i)) &&& 0xffffffffffff

private def qAt (i : ℕ) : ℕ := ivSlot i &&& 0x1fff

private def aAt (i : ℕ) : ℕ := (ivSlot i >>> 13) &&& 0xfffff

private def bAt (i : ℕ) : ℕ := aAt i + ((ivSlot i >>> 33) &&& 0x3ff)

private def ivCheck (i : ℕ) : Bool :=
  if i < 139 then
    let prevA := if i = 0 then 0 else aAt (i - 1)
    let prevQ := if i = 0 then 0 else qAt (i - 1)
    let prevB := if i = 0 then 0 else bAt (i - 1)
    let q := qAt i
    let a := aAt i
    let b := bAt i
    decide (prevB < a ∧ a ≤ b ∧ b < 652864 ∧ prevQ < q ∧ q ≤ 5730 ∧ a - prevA < 32768) &&
    decide (countSlice (prevA + 1) (a - prevA) = q - prevQ) &&
    decide (((twinBits >>> (a + 1)) &&& ((1 <<< (b - a)) - 1)) = 0) &&
    twinBits.testBit a &&
    twinBits.testBit (b + 1) &&
    twinBits.testBit q &&
    decide (((twinBits >>> (prevQ + 1)) &&& ((1 <<< (q - prevQ - 1)) - 1)) = 0)
  else true

private def tailCheck : Bool :=
  decide (bAt 138 < 652864 ∧ 652864 - bAt 138 < 32768 ∧ qAt 138 ≤ 5730) &&
  decide (countSlice (bAt 138 + 1) (652864 - bAt 138) = 5730 - qAt 138) &&
  decide (((twinBits >>> (qAt 138 + 1)) &&& ((1 <<< (5730 - qAt 138)) - 1)) = 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem ivCheck_ok0 : allRange ivCheck 7 0 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem ivCheck_ok1 : allRange ivCheck 7 128 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem tailCheck_ok : tailCheck = true := by
  decide +kernel

private theorem ivCheck_spec {i : ℕ} (hi : i < 139) : ivCheck i = true := by
  by_cases h128 : i < 128
  · exact allRange_spec ivCheck 7 0 i (by omega) (by omega) ivCheck_ok0
  · exact allRange_spec ivCheck 7 128 i (by omega) (by omega) ivCheck_ok1

private theorem T_aAt : ∀ i < 139, T (aAt i) = qAt i
  | 0, _ => by
    have h := ivCheck_spec (by decide : 0 < 139)
    unfold ivCheck at h
    simp only [show (0 : ℕ) < 139 by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := T_add_eq_countSlice (lo := 0) (len := aAt 0) (by omega) (by omega)
    rw [Nat.zero_add, T_zero, Nat.zero_add] at h1
    rw [h1]
    have hc : countSlice 1 (aAt 0) = qAt 0 := by simpa using h.1.1.1.1.1.2
    exact hc
  | i + 1, hi => by
    have ih := T_aAt i (by omega)
    have h := ivCheck_spec hi
    unfold ivCheck at h
    simp only [hi, ↓reduceIte, show i + 1 ≠ 0 by omega, Nat.add_sub_cancel, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have hprev_le : aAt i ≤ bAt i := by
      have h' := ivCheck_spec (by omega : i < 139)
      unfold ivCheck at h'
      simp only [show i < 139 by omega, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact h'.1.1.1.1.1.1.2.1
    have hlt : aAt i ≤ aAt (i + 1) := by omega
    have h1 := T_add_eq_countSlice (lo := aAt i) (len := aAt (i + 1) - aAt i) (by omega) (by omega)
    rw [show aAt i + (aAt (i + 1) - aAt i) = aAt (i + 1) by omega, ih] at h1
    have hc := h.1.1.1.1.1.2
    omega

private theorem T_bAt {i : ℕ} (hi : i < 139) : T (bAt i) = qAt i := by
  have h := ivCheck_spec hi
  unfold ivCheck at h
  simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [T_eq_of_zero_slice h.1.1.1.1.1.1.2.1 (by omega) h.1.1.1.1.2, T_aAt i hi]

private theorem T_aAt_pred {i : ℕ} (hi : i < 139) : T (aAt i - 1) = qAt i - 1 := by
  have h := ivCheck_spec hi
  unfold ivCheck at h
  simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha_pos : 0 < aAt i := by
    have := h.1.1.1.1.1.1.1; omega
  have htw : (aAt i).Prime ∧ (aAt i + 2).Prime :=
    (testBit_twinBits (by omega)).mp h.1.1.1.2
  have hsucc := T_succ (aAt i - 1)
  rw [show aAt i - 1 + 1 = aAt i by omega, T_aAt i hi] at hsucc
  simp only [htw, and_self, ↓reduceIte] at hsucc
  omega

private theorem T_bAt_succ {i : ℕ} (hi : i < 139) : T (bAt i + 1) = qAt i + 1 := by
  have h := ivCheck_spec hi
  unfold ivCheck at h
  simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  have htw : (bAt i + 1).Prime ∧ (bAt i + 1 + 2).Prime :=
    (testBit_twinBits (by omega)).mp h.1.1.2
  rw [T_succ, T_bAt hi]
  simp only [htw, and_self, ↓reduceIte]

private theorem qAt_twins {i : ℕ} (hi : i < 139) : (qAt i).Prime ∧ (qAt i + 2).Prime := by
  have h := ivCheck_spec hi
  unfold ivCheck at h
  simp only [hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (testBit_twinBits (by omega)).mp h.1.2

private theorem T_top : T 652864 = 5730 := by
  have h := tailCheck_ok
  unfold tailCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := T_add_eq_countSlice (lo := bAt 138) (len := 652864 - bAt 138) (by omega) (by omega)
  rw [show bAt 138 + (652864 - bAt 138) = 652864 by omega, T_bAt (by decide)] at h1
  omega

private theorem good_mem_interval {x : ℕ} (hx : x ≤ 652864)
    (hgood : (T x).Prime ∧ (T x + 2).Prime) :
    ∃ i < 139, aAt i ≤ x ∧ x ≤ bAt i := by
  have htx_le : T x ≤ 5730 := by rw [← T_top]; exact T_mono hx
  have htx_pos : 0 < T x := by have := hgood.1.two_le; omega
  have htx_bit : twinBits.testBit (T x) = true := (testBit_twinBits (by omega)).mpr hgood
  let S := (Finset.range 139).filter (fun i => aAt i ≤ x)
  by_cases hne : S.Nonempty
  · set i := S.max' hne
    have hi_mem := Finset.max'_mem S hne
    obtain ⟨hi_r, ha_le⟩ := Finset.mem_filter.mp hi_mem
    have hi : i < 139 := Finset.mem_range.mp hi_r
    refine ⟨i, hi, ha_le, ?_⟩
    by_contra hgt
    push Not at hgt
    by_cases hlast : i = 138
    · rw [hlast] at hgt
      have hlo : qAt 138 + 1 ≤ T x := by
        rw [← T_bAt_succ (by decide)]; exact T_mono (by omega)
      have ht := tailCheck_ok
      unfold tailCheck at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have hf := zero_slice_no_twins ht.2 (T x) (by omega) (by omega)
      rw [hf] at htx_bit; exact Bool.false_ne_true htx_bit
    · have hi1 : i + 1 < 139 := by omega
      have hnot : i + 1 ∉ S := fun hm => by
        have := Finset.le_max' S (i + 1) hm; omega
      have hx_lt : x < aAt (i + 1) := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, by omega⟩)
      have hlo : qAt i + 1 ≤ T x := by
        rw [← T_bAt_succ hi]; exact T_mono (by omega)
      have hhi : T x ≤ qAt (i + 1) - 1 := by
        rw [← T_aAt_pred hi1]; exact T_mono (by omega)
      have hc := ivCheck_spec hi1
      unfold ivCheck at hc
      simp only [hi1, ↓reduceIte, show i + 1 ≠ 0 by omega, Nat.add_sub_cancel, Bool.and_eq_true,
        decide_eq_true_eq] at hc
      have hf := zero_slice_no_twins hc.2 (T x) (by omega) (by omega)
      rw [hf] at htx_bit; exact Bool.false_ne_true htx_bit
  · have hx_lt : x < aAt 0 := by
      by_contra hge
      exact hne ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), by omega⟩⟩
    have hhi : T x ≤ qAt 0 - 1 := by
      rw [← T_aAt_pred (by decide)]; exact T_mono (by omega)
    have hc := ivCheck_spec (by decide : 0 < 139)
    unfold ivCheck at hc
    simp only [show (0 : ℕ) < 139 by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hf := zero_slice_no_twins hc.2 (T x) (by omega) (by omega)
    rw [hf] at htx_bit; exact (Bool.false_ne_true htx_bit).elim

private def coarseSumAux (bound : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => coarseSumAux bound i + if aAt i ≤ bound then bAt i + 1 - aAt i else 0

private def coarseSum (bound : ℕ) : ℕ := coarseSumAux bound 139

private theorem coarseSumAux_eq_sum (bound : ℕ) : ∀ m : ℕ,
    coarseSumAux bound m = ∑ i ∈ (Finset.range m).filter (fun i => aAt i ≤ bound), (bAt i + 1 - aAt i)
  | 0 => by simp [coarseSumAux]
  | m + 1 => by
    rw [coarseSumAux, coarseSumAux_eq_sum bound m, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp)]; omega
    · omega

private theorem coarseSum_ge_card {n : ℕ} (hn : n ≤ 808) :
    ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card ≤ coarseSum (n * n) := by
  have hsq : n ^ 2 = n * n := sq n
  rw [hsq, coarseSum, coarseSumAux_eq_sum]
  have hsub : ((Finset.Icc n (n * n)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)) ⊆
      ((Finset.range 139).filter (fun i => aAt i ≤ n * n)).biUnion (fun i => Finset.Icc (aAt i) (bAt i)) := by
    intro x hx
    obtain ⟨hxI, hgood⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hx_le⟩ := Finset.mem_Icc.mp hxI
    have hx652 : x ≤ 652864 := by nlinarith
    obtain ⟨i, hi, hai, hbi⟩ := good_mem_interval hx652 hgood
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by omega⟩,
      Finset.mem_Icc.mpr ⟨hai, hbi⟩⟩
  calc ((Finset.Icc n (n * n)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card
      ≤ (((Finset.range 139).filter (fun i => aAt i ≤ n * n)).biUnion (fun i => Finset.Icc (aAt i) (bAt i))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ (Finset.range 139).filter (fun i => aAt i ≤ n * n), (Finset.Icc (aAt i) (bAt i)).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ (Finset.range 139).filter (fun i => aAt i ≤ n * n), (bAt i + 1 - aAt i) := by
        refine Finset.sum_congr rfl (fun i _ => Nat.card_Icc _ _)

private def witPacked : ℕ :=
  0x108f5362f0c8ad30270703700ecdc2a20c98691c0dc28070098692013468330b020280700845120134784a1a0cc2c0800784a1a0cc642f180a82c080088541f130743a1a0cc2c0800e4d31f130743a1a0cc2c08008c651d0e86c351a0cc2c0800ecde3127ca884261a82c0800e0d3322bca47e261a82c080121343f3c0c09e291f82c0801498a4f5693958413dc2c080100f43b37cbc9a201382c0800804e1e12c7038160882c08007c4d1e12c703817094582200784b1c0e05c25160881c0300a47f261ac7c4d170941c0300b089261ac6834170941c0300c8b1312846834170941c0300b8992a218743b1a0d01c0300a886241a0743b1a0d01c0300a4801a0d05421140681c03006834180ac54210e0301c0300986c2319c88562013c1c0300c0a12e268986c1e1301c0300a8871f138784c080141c0300ece32a21c7c4e080141c0300a4811f1387039080141c0300c4a3292047039080141c0300d8c330288946b1c0e420050104fd30288986d1305c200500c8b42a220986d1305c20050080501d0f068351305c200500a48220140743c1a0d42005007c4f1e134743c1a0d4200500784d1a0d45c261608c2005006c371a0d45c261608c200500a8891a0d45c261608c2005012d5647494986e231a45c2600c8b630290b89d2920c5c2600c8b62c234ac8b2920c602c0088582115480511c0e8441300bca02a228906b20144703a00dccf30294a88a251b43c0f007c501e1385422100403c0f00784e1d0f45422100403c0f00a4841f140743d100403c0f00bca1271cc6836100403c0f00c8b830298a88b1a0d83c0f00ecea3837888591a0d83c0f0084561b0e068361406c3c0f00a485261c080521a0d83c0f00a485261c08c6b201486432011925332ecc8b93029ca88c00dcd22a2307c511e13c703b00784f1c0ec5c270d030300b00a486241b45c270d030300b00602d1709c58240d030300b0084571d0f85c2716090300b009871231b05c2716090300b00c8bb312a89c752014c683700c8bb2f290b0912014c683700d0c5302a4a4871a0dc4c1800906e1f14878501a0dc4c18007c521e1406c391a0dc4c1800c8bc2f29498721f148683700b092231b4885b1c0f0542300885b21160703c190cc542301050a3b3c0c8bd29220703c00c8bd312b0a88f20150743f00bca62a23c947120150743f01050b3b3c4c0ab2c24c987300c8be2e29098731f14c785100c4ad292248c6e1f14c785100a489221707c531a0e05c2800a8902217084591a0e05c2800c8bf2c2506c3a1a0e05c280098741a0e05c2816094501c00987420154703d1a0e0582500a89129228703d1609444140119303b3d0c8c02a244703d00b0951f15078521d100643400dcda221747c541e148744000c0ae2f2a4a48b251cc845a00ccc332304a8922922c9875011932383a4dcdb2a248a08100ecf62c2588c7020158542400c0af2f2a880561a0e4542400fd0a383a8d8d3323086839007c551b0ec6839180bc40110078531c0f86839100443c100078531c0f86839100443c10005c291306440110f0402c09007441170a44c190f0402c09008057170a44c190f0402c09008057190d45c290f0402c0900a083261dc58260f0402c0900885f1f15858260f0402c0900885f1f15858260f0402c0900845c1f15878541a0e82c0900c0b22c26478541a0e82c0900e8f92b25c6c3c1a0e82c090080581c0fc683a1407428080074421c0fc683a14074280800c0b32a258a48f1d108603000f91034344c8c7231cc886000ecfd383c0c8c71f15c542500c0b4211747c571e154542501215f2a25c98791e154643600c8c82c26ca897292405c2a012160464f5051a201645c2a00c0b5231d080591a0ec5c2a00a086221846c3d1a0ec5c2a00987a1d10c70401a0ec340d0074431c100683b11054340d00c0b61f16078561a0ec5827014dce47518c8ca1e158582700ed0137394c4b82a2648c7500b09d2a264a49220168300c00987b251e4886220168300c00e0f537398c8cb13068300c007c59190dc4c1a0c030240600b8b02a2687c590c03024060078571d11070411a0f02406006c3e1a0f054261205c24060070411a0f05c2b15098240600805b1a0f05c2b14078240600bcb42a26ca4941a0f05c2b00ed05312ecac9d292505c2b01011e3233884601f168401200c0ba261f4947b1f168401200b0a02a2707c5a1e160401200a4951e1606032160a0401200805c1d1146438160a03c110070421a0f458280f044380e00a89d261f870421a0f43c11000000261f884611a0f43c110000002822c7c5b1a0f43c110000003b4247c5b1a0f43c110000002a27888651e1643c110000002a2788865201743c11000000261fc947d201745c2c0000002f2e0a497170b054270000002a27c7446170b054270000001f17074461c10c5c2c0000001a0f864391306c44160000001e168683e1306c4416000000241f0785a1a0f84c1b0000002a280805e1a0f8501f0000002b28884631a0f85829000000292649c85160a410010000003030098811f17410010000002219c7c5d1d11c10010000002219c785b1d11c100100000029268785b1c11010010000001b104683f170b410010000001a0fc5c2d0801810010000001a0fc5c2d080181001000000180d05c2d080181001000000150a020060600c10010000001e17020060600c10010000001d12020060600c10010000001d12020060600c10010000000d03820060600c10010000000b02820060600c10010000001004c2c0a0801810010000001004c2c0a0801810010000001a10040130b028100100000020184785d1a1002c0a0000001a1005020130702c0a000000170b84c1c0f0482c0a000000170b83c120c0342c0a000000170b83c120c0342c0a0000001c1185c2e0f048300d000000150a444170f048300d0000001e1786c43150a43c12000000262188c801a1043c1200000030320886b1a1043c120000002c2b07c611a104643c0000001d1286841160ac380f0000002b2a898871d128582b0000001e17c7047160ac280900000029284a0951c11c60360000002a2a4a4a1221b05c2f00000032380c0ca1b1105c2f000000262207c621a1085c2f000000232087c621a1085c2f0000002019078601d12c68420000001e180744b1a10850210000002c2bc9889221b468420000002928c98891c120542a0000002928c7c631c1204c1d0000002f31cb8c41f18c4c1d00000030334846a201946c450000001a10c6037160b014020000001d1306843160b014020000001d1306843170c014020000001a10c5c301005014020000001a10c5c301005014020000001c1245c301005014020000002019878621c12414020000002421c786211060140200000030340a4a61b11814020000001f194744d1a11014020000001a110542b0f04c14020000001a11060380f04c1402000000140883c130d03c1402000000160b43c130d03c1402000000190fc582d0f04c1402000000170c4582d0f04c14020000001b11c5c310f04c1402000000201a0744e170c414020000001d13868451307814020000001a1144c1e0701014020000002827468450701014020000001a11460390701014020000001a114300e070101402000000201a4300e070101402000000150b0300e0701014020000000c03824070701014020000000c0382407070101402000000160b824070701014020000000b02c24070701014020000000b02c24070701014020000001c13068460b02c14020000002523c44190b02c14020000001d14040150b02c14020000001b12440150b02c1402000000201ac40150b02c14020000002524068470b02c14020000001e19c704d1a11c14020000001a11c542d1307c14020000001a11c5c331307c14020000001f1a87451170cc582f0000001d1445c33160bc3c140000001e1a0603b170cc3c14000000221d884721e1a03c14000000252487c6b1a1203c140000001f1ac704e1a1203c14000000201b4704e1a1203c140000001d1486848140903c14000000221dc84731e1a474520000003037ca4b21f1b06c4b000000170d0542e0d040280a000000170d0542e0d040280a0000001a124603c170d058300000001a1245c34160c0481c0000001f1b474531a124441a0000003138c7c6d1d14c6849000000201bc7c6d130802007000000221e46c4c1308020070000002f37098981e1ac20070000001c14064441005820070000001a12840160e0442007000000180f45c35100582007000000150bc5025100582007000000160c4542f0c03c20070000001b13458310c03c2007000000242548c931f1bc300f000000201c47c6f1c144300f000000211dc74551c144684b0000001e1b474551a12c3c150000002626c786d1a12c3c150000001f1c0684b180f83c150000001f1c06c4e170d83c15000000232547052170d83c150000001c1485c36130843c15000000160c85430130843c150000001a1306446160c8441b000000232588479201cc684c000000292ec949b1a13050260000002728c786f1b13c2c0c0000001e1bc7053180fc2c0c0000001f1c874571c14c2c0c0000001d15c684d170dc2c0c0000002627c684d170dc2c0c0000001a1345c371005c2c0c0000001a13440170d0442c0c000000160cc54311005c2c0c0000001d1607054160cc4017000000303bca8c81d1606040000000222007c741e1c4684e000000201d87c741a1384c220000001a13864481409c4c220000001b144684e170e038120000001e1c874591c1545c380000001e1c87459170e03c16000000201dc7c75110703c160000001a13c6041160d03c160000001a13c5834150c83c160000001e1cc684f0f05830100000001d16870560f05830100000002930c745a0f05830100000002220c5c390c04024080000001e1d06850170e424080000001a1405c390a02c24080000001f1dc68501810824080000001c15c6c531a1404c230000002a33c98a6160d44c230000001e1d45835150cc40180000002931888851f1e040180000002629c88851a14440180000001d17070581a1445c3a0000001c1606c541a1445c3a0000001e1d8644b1810c5c3a0000002a348a4c8272b8441d000000466e505882120834120000001e1dc6852160d834120000001d17470591a14858360000001a1485434140a43c17000000262a88483170ec3c17000000181105c3b130903c17000000170ec4c240f05c2c0d0000001d17868530f05c2c0d0000001c16868530f05c2c0d000000201f87c7c1a14c2c0d000000201f87c7c1e1e42c0d00000029334644d160dc2c0d00000023294745f150d42c0d0000001a1505c3c1006420080000001a1505c3c1006420080000001006430110802018040000001107830110802018040000001d18030110802018040000001a1544c25080201804000000160e04c250802018040000001b1606855160e020080000001f1fc6855170f454360000001f1fc787c1d1845c3d000000252b8888d1d1845c3d0000002a374705d1a1583c180000001e1f46c591a1583c180000001811c502b0f0601c050000001a1583c180d04c1c050000001d18858390f0601c05000000170f858390f0601c050000001a15c5c3e150dc1c05000000242b86857130981c050000001107c401a0a0301c050000001e1fc6048100681c05000000262d4705f100681c050000002c3a0a8e22021468580000001f20c6858170fc583a0000001a1605c3f160e8502c00000029364a0c9170fc5438000000202187c841c1806049000000222487c841e20468590000001d1946c5c1a16464520000001d19468590c0482c0e0000001309c3c190c0482c0e0000000f06430120b0382409000000160ec3c190b0382409000000150e43c190b0382409000000140b43c190b03824090000002937878831c188685a0000002124080891c188401b0000001a16c5c411006c34140000001a16c5c411006c34140000001a16c645417104583c000000293807c881c18c685b000000262f47c881e214543a0000002124874681a1704c280000002022c7c891a1704c280000001c190685c17108502e0000001e21870641a1705c420000001f228746917108583d0000001b180685d160f444210000002226478871a1743c1a0000001c194685d150ec3c1a0000001f22c746a181343c1a0000002125478881710c3c1a0000001710c4824100703c1a000000160f84c29100703013000000140bc401c0c04c20090000002023c30130a03420090000001a17c604e150f020090000001c19c685f1711020090000001c19c685f1711020090000001a17c5c440d0542009000000160fc44220b03c20090000001a180583f0b03c20090000001d1b470681a1802c0f000000150f45030130a82c0f000000171144c2a0f06c2c0f0000001a1845c450f06c2c0f0000001d1b870691a1843c1b0000001a1845840100743c1b0000002126c7c91100743c1b0000001c1a86c6519168401d0000001c1a8686217118543e000000212707c921a1885c460000002330888a21a18860510000001c1ac6c66161044c2b0000001c1ac6863161044c2b0000001e24068631209830140000001e24068631711c30140000001711c543f0c050240a0000001d1c4706c1a190240a000000000003c1c0d058240a0000000000050320f0701403000000000005c480f0701403000000130b0401e0f0701403000000130b0401e0f07014030000001d1cc6865110901403

private def witSlot (t j : ℕ) : ℕ × ℕ :=
  let w := (witPacked >>> (96 * t + 18 * j)) &&& 0x3ffff
  (w &&& 1023, w >>> 10)

private def witList (t : ℕ) : List (ℕ × ℕ) :=
  ([0, 1, 2, 3, 4].map (witSlot t)).filter (fun p => 0 < p.1)

private def witCheck (t : ℕ) : Bool :=
  if t < 404 then
    let n := 405 + t
    let ws := witList t
    decide (coarseSum (n * n) ≤ 4 * n * ws.length) &&
    decide ((ws.map Prod.fst).Pairwise (· < ·)) &&
    ws.all (fun p => decide (p.2 < 139 ∧ 1 ≤ p.1 ∧ p.1 ≤ n ∧ aAt p.2 ≤ p.1 * n ∧ p.1 * n ≤ bAt p.2))
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem witCheck_ok : allRange witCheck 9 0 = true := by
  decide +kernel

private theorem interval_good {i x : ℕ} (hi : i < 139) (ha : aAt i ≤ x) (hb : x ≤ bAt i) :
    (T x).Prime ∧ (T x + 2).Prime := by
  have h1 : qAt i ≤ T x := by rw [← T_aAt i hi]; exact T_mono ha
  have h2 : T x ≤ qAt i := by rw [← T_bAt hi]; exact T_mono hb
  have heq : T x = qAt i := le_antisymm h2 h1
  rw [heq]
  exact qAt_twins hi

end OMA.A237839Med

open OMA.A237839Med OMA.S_oeis_a237839 in
theorem OMA.solution : OMA.R_oeis_a237839_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  set t := n - 405
  have ht : t < 404 := by omega
  have hneq : 405 + t = n := by omega
  have hw := allRange_spec witCheck 9 0 t (by omega) (by omega) witCheck_ok
  unfold witCheck at hw
  simp only [ht, ↓reduceIte, hneq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨hbound, hpair⟩, hall⟩ := hw
  set ws := witList t
  set xs := ws.map (fun p => p.1 * n)
  have hnodup : xs.Nodup := by
    have hlt_pw : xs.Pairwise (· < ·) := by
      rw [show xs = (ws.map Prod.fst).map (fun k => k * n) by simp [xs, List.map_map]]
      exact List.Pairwise.map (fun k => k * n) (fun a b hab => Nat.mul_lt_mul_of_pos_right hab (by omega)) hpair
    exact hlt_pw.imp (fun h => ne_of_lt h)
  have hcard : ws.length ≤ ((Finset.Icc n (n ^ 2)).filter
      (fun x => n ∣ x ∧ (T x).Prime ∧ (T x + 2).Prime)).card := by
    have hlen : ws.length = xs.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rw [hlen]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨hi, hk1, hkn, ha, hb⟩ := hall p hp
    have hlo_x : n ≤ p.1 * n := Nat.le_mul_of_pos_left n hk1
    have hhi_x : p.1 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hkn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo_x, hhi_x⟩, dvd_mul_left n p.1,
      interval_good hi ha hb⟩
  exact le_trans (coarseSum_ge_card hhi) (le_trans hbound (Nat.mul_le_mul_left (4 * n) hcard))
