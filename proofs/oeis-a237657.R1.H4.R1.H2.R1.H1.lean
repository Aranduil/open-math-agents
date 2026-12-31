import OMAReductions.R_oeis_a237657_R1_H4_R1_H2_R1

/-
Certify the 3-witness cover p in {353, 593, 709} for 320 < n <= 640.
We compute the prime bitmask up to 709^2 = 502681 via geometric-series
bitmask sieving over the 127 primes <= 709, then count primes up to
353^2 = 124609, 593^2 = 351649, and 709^2 = 502681 via 19-step SWAR popcount.
-/

namespace PrimeCountSieve709

private def geomMask (q m : ℕ) : ℕ :=
  ((1 <<< (m * q)) - 1) / ((1 <<< q) - 1)

private def multMask (N q : ℕ) : ℕ :=
  (geomMask q (N / q - 1)) <<< (2 * q)

private def sievePrimes : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
    127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
    199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
    383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
    467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
    577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709
  ]

private def sieveMask (N : ℕ) : ℕ :=
  sievePrimes.foldl (fun acc q => acc ||| multMask N q) 3

private def primeBits : ℕ :=
  let all := (1 <<< 502682) - 1
  all ^^^ (sieveMask 502681 &&& all)

private def swarMask (w B : ℕ) : ℕ :=
  ((1 <<< w) - 1) * geomMask (2 * w) B

private def swarRec : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | r + 1, w, x =>
    let m := swarMask w (1 <<< r)
    swarRec r (2 * w) ((x &&& m) + ((x >>> w) &&& m))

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
      · intro ⟨hkm, hd⟩; exact ⟨by nlinarith, hd⟩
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

private theorem sievePrimes_spec : ∀ q : Fin 710, q.val.Prime ↔ q.val ∈ sievePrimes := by
  decide +kernel

private theorem sievePrimes_mem_le : ∀ q ∈ sievePrimes, q ≤ 709 := by
  decide +kernel

private theorem sievePrimes_mem_prime : ∀ q ∈ sievePrimes, q.Prime := by
  intro q hq
  have hle : q ≤ 709 := sievePrimes_mem_le q hq
  exact (sievePrimes_spec ⟨q, by omega⟩).mpr hq

private theorem testBit_sieveMask {k : ℕ} (hk : k ≤ 502681) :
    (sieveMask 502681).testBit k = true ↔ ¬ k.Prime := by
  unfold sieveMask
  rw [testBit_foldl_lor (multMask 502681) sievePrimes 3 k]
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
      have hqle : q ≤ 709 := by nlinarith
      have hqmem : q ∈ sievePrimes := (sievePrimes_spec ⟨q, by omega⟩).mp hqp
      refine ⟨q, hqmem, ?_⟩
      unfold multMask
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      have hq2 : 2 ≤ q := hqp.two_le
      have h2q : 2 * q ≤ k := by nlinarith
      refine ⟨h2q, ?_⟩
      rw [testBit_geomMask (by omega)]
      obtain ⟨t, ht⟩ := hqdvd
      have ht_ge2 : 2 ≤ t := by nlinarith
      have ht_le : t ≤ 502681 / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have hdiff : k - 2 * q = (t - 2) * q := by
        rw [Nat.sub_mul, ht, mul_comm]
      refine ⟨?_, ?_⟩
      · rw [hdiff]
        have : t - 2 < 502681 / q - 1 := by omega
        exact Nat.mul_lt_mul_of_pos_right this (by omega)
      · rw [hdiff]
        exact dvd_mul_left q (t - 2)

private theorem testBit_primeBits_and {M k : ℕ} (hM : M ≤ 502681) :
    (primeBits &&& ((1 <<< (M + 1)) - 1)).testBit k = true ↔ k ≤ M ∧ k.Prime := by
  unfold primeBits
  dsimp only
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, shiftLeft_one, shiftLeft_one,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hk : k ≤ M
  · have hk1 : k < M + 1 := by omega
    have hk2 : k < 502682 := by omega
    simp only [hk1, hk2, decide_true, Bool.and_true, Bool.true_xor, Bool.not_eq_true']
    constructor
    · intro hf
      refine ⟨hk, ?_⟩
      by_contra hnp
      have ht := (testBit_sieveMask (by omega : k ≤ 502681)).mpr hnp
      rw [ht] at hf
      exact Bool.noConfusion hf
    · intro ⟨_, hp⟩
      cases hb : (sieveMask 502681).testBit k with
      | false => rfl
      | true => exact absurd hp ((testBit_sieveMask (by omega)).mp hb)
  · have hk1 : ¬ (k < M + 1) := by omega
    simp [hk1, hk]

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

private theorem primeCounting_eq_swar {M : ℕ} (hM : M ≤ 502681) :
    Nat.primeCounting M = swarRec 19 1 (primeBits &&& ((1 <<< (M + 1)) - 1)) := by
  set x := primeBits &&& ((1 <<< (M + 1)) - 1)
  have hx_lt : x < 2 ^ (2 ^ 19 * 1) := by
    have h1 : x ≤ (1 <<< (M + 1)) - 1 := Nat.and_le_right
    rw [shiftLeft_one] at h1
    have h2 : 2 ^ (M + 1) ≤ 2 ^ (2 ^ 19 * 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 ≤ 2 ^ (M + 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hx_bound : ∀ j < 2 ^ 19, chunk x 1 j ≤ 1 := by
    intro j _
    unfold chunk
    have : (x / 2 ^ (j * 1)) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [swarRec_eq 19 1 x (by decide) hx_lt hx_bound, chunkSum_one_eq_count]
  unfold Nat.primeCounting Nat.primeCounting'
  have hcount : ∀ n : ℕ, n ≤ 2 ^ 19 →
      Nat.count (fun k => x.testBit k = true) n = Nat.count Nat.Prime (min n (M + 1)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Nat.count_succ, ih (by omega)]
      by_cases hlt : n < M + 1
      · have hmin1 : min (n + 1) (M + 1) = n + 1 := by omega
        have hmin2 : min n (M + 1) = n := by omega
        rw [hmin1, hmin2, Nat.count_succ]
        have hiff : x.testBit n = true ↔ n.Prime := by
          rw [testBit_primeBits_and hM]
          exact ⟨fun h => h.2, fun hp => ⟨by omega, hp⟩⟩
        simp only [hiff]
      · have hmin1 : min (n + 1) (M + 1) = M + 1 := by omega
        have hmin2 : min n (M + 1) = M + 1 := by omega
        rw [hmin1, hmin2]
        have hf : ¬ (x.testBit n = true) := by
          rw [testBit_primeBits_and hM]; omega
        simp [hf]
  have := hcount (2 ^ 19) le_rfl
  rw [show min (2 ^ 19) (M + 1) = M + 1 by omega] at this
  exact this.symm

private theorem swar_353 :
    swarRec 19 1 (primeBits &&& ((1 <<< (124609 + 1)) - 1)) = 11701 := by
  decide +kernel

private theorem swar_593 :
    swarRec 19 1 (primeBits &&& ((1 <<< (351649 + 1)) - 1)) = 30103 := by
  decide +kernel

private theorem swar_709 :
    swarRec 19 1 (primeBits &&& ((1 <<< (502681 + 1)) - 1)) = 41737 := by
  decide +kernel

private theorem pi_353_sq : Nat.primeCounting (353 ^ 2) = 11701 := by
  rw [show (353 : ℕ) ^ 2 = 124609 by decide, primeCounting_eq_swar (by decide)]
  exact swar_353

private theorem pi_593_sq : Nat.primeCounting (593 ^ 2) = 30103 := by
  rw [show (593 : ℕ) ^ 2 = 351649 by decide, primeCounting_eq_swar (by decide)]
  exact swar_593

private theorem pi_709_sq : Nat.primeCounting (709 ^ 2) = 41737 := by
  rw [show (709 : ℕ) ^ 2 = 502681 by decide, primeCounting_eq_swar (by decide)]
  exact swar_709

private theorem prime_of_gcd_fact204 {n : ℕ} (hlo : 204 < n) (hhi : n ≤ 42024)
    (hg : Nat.gcd n (Nat.factorial 204) = 1) : n.Prime := by
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩
  intro d hd hs hv
  have : n.sqrt < 205 := Nat.sqrt_lt.mpr (by omega)
  have div := Nat.dvd_gcd hv (Nat.dvd_factorial (by omega) (by omega : d ≤ 204))
  rw [hg, Nat.dvd_one] at div
  omega

private theorem prime_353 : (353 : ℕ).Prime :=
  prime_of_gcd_fact204 (by decide) (by decide) (by decide +kernel)

private theorem prime_593 : (593 : ℕ).Prime :=
  prime_of_gcd_fact204 (by decide) (by decide) (by decide +kernel)

private theorem prime_709 : (709 : ℕ).Prime :=
  prime_of_gcd_fact204 (by decide) (by decide) (by decide +kernel)

private theorem prime_11701 : (11701 : ℕ).Prime :=
  prime_of_gcd_fact204 (by decide) (by decide) (by decide +kernel)

private theorem prime_30103 : (30103 : ℕ).Prime :=
  prime_of_gcd_fact204 (by decide) (by decide) (by decide +kernel)

private theorem prime_41737 : (41737 : ℕ).Prime :=
  prime_of_gcd_fact204 (by decide) (by decide) (by decide +kernel)

end PrimeCountSieve709

open PrimeCountSieve709 in
theorem OMA.solution : OMA.R_oeis_a237657_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h1 : n < 353
  · refine ⟨353, prime_353, h1, by omega, ?_⟩
    rw [pi_353_sq]; exact prime_11701
  · by_cases h2 : n < 593
    · refine ⟨593, prime_593, h2, by omega, ?_⟩
      rw [pi_593_sq]; exact prime_30103
    · refine ⟨709, prime_709, by omega, by omega, ?_⟩
      rw [pi_709_sq]; exact prime_41737
