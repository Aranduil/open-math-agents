import OMAReductions.R_OeisA238585_conjecture_5_R1_H2_R1_H1_R1

namespace OMA_P5_A238585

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
    283, 293, 307, 311, 313, 317, 331
  ]

private def sieveMask (N : ℕ) : ℕ :=
  sievePrimes.foldl (fun acc q => acc ||| multMask N q) 3

private def primeBits : ℕ :=
  let all := (1 <<< 110598) - 1
  all ^^^ (sieveMask 110597 &&& all)

private def swarMask (w B : ℕ) : ℕ :=
  ((1 <<< w) - 1) * geomMask (2 * w) B

private def swarRec : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | r + 1, w, x =>
    let m := swarMask w (1 <<< r)
    swarRec r (2 * w) ((x &&& m) + ((x >>> w) &&& m))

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
  if q ≤ 332 then decide (q.Prime ↔ q ∈ sievePrimes) else true

private theorem sievePrimeCheck_ok : allRange sievePrimeCheck 9 0 = true := by
  decide +kernel

private theorem sievePrimes_spec {q : ℕ} (hq : q ≤ 332) : q.Prime ↔ q ∈ sievePrimes := by
  have h := allRange_spec sievePrimeCheck 9 0 q (by omega) (by omega) sievePrimeCheck_ok
  simpa [sievePrimeCheck, hq] using h

private theorem sievePrimes_mem_le : ∀ q ∈ sievePrimes, q ≤ 332 := by
  decide +kernel

private theorem sievePrimes_mem_prime : ∀ q ∈ sievePrimes, q.Prime := by
  intro q hq
  exact (sievePrimes_spec (sievePrimes_mem_le q hq)).mpr hq

private theorem testBit_sieveMask {k : ℕ} (hk : k ≤ 110597) :
    (sieveMask 110597).testBit k = true ↔ ¬ k.Prime := by
  unfold sieveMask
  rw [testBit_foldl_lor (multMask 110597) sievePrimes 3 k]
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
      have hqle : q ≤ 332 := by nlinarith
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
      have ht_le : t ≤ 110597 / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have hdiff : k - 2 * q = (t - 2) * q := by
        rw [Nat.sub_mul, ht, mul_comm]
      refine ⟨?_, ?_⟩
      · rw [hdiff]
        have : t - 2 < 110597 / q - 1 := by omega
        exact Nat.mul_lt_mul_of_pos_right this (by omega)
      · rw [hdiff]
        exact dvd_mul_left q (t - 2)

private theorem testBit_primeBits {k : ℕ} (hk : k ≤ 110597) :
    primeBits.testBit k = true ↔ k.Prime := by
  unfold primeBits
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, shiftLeft_one, Nat.testBit_two_pow_sub_one]
  have hk2 : k < 110598 := by omega
  simp only [hk2, decide_true, Bool.and_true, Bool.true_xor, Bool.not_eq_true']
  constructor
  · intro hf
    by_contra hnp
    have ht := (testBit_sieveMask hk).mpr hnp
    rw [ht] at hf
    exact Bool.noConfusion hf
  · intro hp
    cases hb : (sieveMask 110597).testBit k with
    | false => rfl
    | true => exact absurd hp ((testBit_sieveMask hk).mp hb)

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

private theorem count_prime_eq_swar {r M : ℕ} (hM1 : M ≤ 110598) (hM2 : M ≤ 2 ^ r) :
    Nat.count Nat.Prime M = swarRec r 1 (primeBits &&& ((1 <<< M) - 1)) := by
  set x := primeBits &&& ((1 <<< M) - 1)
  have hx_lt : x < 2 ^ (2 ^ r * 1) := by
    have h1 : x ≤ (1 <<< M) - 1 := Nat.and_le_right
    rw [shiftLeft_one] at h1
    have h2 : 2 ^ M ≤ 2 ^ (2 ^ r * 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 ≤ 2 ^ M := Nat.one_le_pow _ 2 (by decide)
    omega
  have hx_bound : ∀ j < 2 ^ r, chunk x 1 j ≤ 1 := by
    intro j _
    unfold chunk
    have : (x / 2 ^ (j * 1)) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [swarRec_eq r 1 x (by decide) hx_lt hx_bound, chunkSum_one_eq_count]
  have hcount : ∀ n : ℕ, n ≤ 2 ^ r →
      Nat.count (fun k => x.testBit k = true) n = Nat.count Nat.Prime (min n M) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Nat.count_succ, ih (by omega)]
      by_cases hlt : n < M
      · have hmin1 : min (n + 1) M = n + 1 := by omega
        have hmin2 : min n M = n := by omega
        rw [hmin1, hmin2, Nat.count_succ]
        have hiff : x.testBit n = true ↔ n.Prime := by
          unfold x
          rw [Nat.testBit_and, shiftLeft_one, Nat.testBit_two_pow_sub_one,
            decide_eq_true hlt, Bool.and_true]
          exact testBit_primeBits (by omega)
        simp only [hiff]
      · have hmin1 : min (n + 1) M = M := by omega
        have hmin2 : min n M = M := by omega
        rw [hmin1, hmin2]
        have hf : ¬ (x.testBit n = true) := by
          unfold x
          rw [Nat.testBit_and, shiftLeft_one, Nat.testBit_two_pow_sub_one]
          simp [hlt]
        simp [hf]
  have := hcount (2 ^ r) le_rfl
  rw [show min (2 ^ r) M = M by omega] at this
  exact this.symm

private theorem swar17_104743 :
    swarRec 17 1 (primeBits &&& ((1 <<< 104743) - 1)) = 10000 := by
  decide +kernel

private theorem count_104743 : Nat.count Nat.Prime 104743 = 10000 := by
  rw [count_prime_eq_swar (r := 17) (by decide) (by decide)]
  exact swar17_104743

private theorem count_eq_of_no_prime {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 110598)
    (hz : (primeBits >>> a) &&& ((1 <<< (b - a)) - 1) = 0) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  have haux : ∀ d : ℕ, d ≤ b - a → Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, Nat.count_succ, ih (by omega)]
      have hnp : ¬ (a + d).Prime := by
        intro hp
        have htb := (testBit_primeBits (by omega : a + d ≤ 110597)).mpr hp
        have hbit : ((primeBits >>> a) &&& ((1 <<< (b - a)) - 1)).testBit d = true := by
          rw [Nat.testBit_and, Nat.testBit_shiftRight, shiftLeft_one,
            Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]
          exact htb
        rw [hz] at hbit
        simp at hbit
      simp [hnp]
  have := haux (b - a) le_rfl
  rwa [show a + (b - a) = b by omega] at this

private def qDeltaPacked : ℕ :=
  0xb6f5b52d9d6c6b615b02d796b6b545a7ad31680b3f59d2cd1666b2a590ac7d638b1657c2bb95ccae55702b595a2acd565ab1d584abb55caacd540a95542aa014dca6753229894bca58528293547ca315142895438a1950a284541ca0a502a7f93f29f84fb27d53e09ef4f527913ba9db4e4270d3729b74d0a6713369904c3a61930297b4bba5d12e496c4b1257d2ba9544a9a53928293c49da4cd26492d494a49122e9144892439210906481a3d91e28ed47423951b88d6467a30d1748b545a229914a8a044d225d12c893446a22110888143aa1c10d286342ba14509884242020f507883741b20d105a82a413a08903681840b205502680f4061fe8fee7ee3f61fa4fd07dd3ec9f50f9c7c83df9ef8f5e7a13cf1e6cf307823bd1dccee276b3b39d94ebe7583ab1d54e887433a09ce0e5e72b3929c68e327103851c20de66ef3769bb0dc86e036c1b44d986c93631b08d7a6bc35d1ad8d5a6a234f1a70d266923449a10cf667133799a0cc66623301970ca664e32218fcc7063631618a4c4261d30d1854c1c60c3059818be85ed2f59794bbc5db2e8173cb9a5c62e19700b705ac2d4967cb325962ca162cb045672b31554aa454b2a49514a4a51b28c1458a2450a28193d09e24ef27313889b44d1266932c9884be256929894849b24d125491e48c245921490647923991948bc45622a914c89e44922090e887042b214109884642220f904080a3fe1fe0fec7e03ed1f60fa87cc3e01ee8f507a43cf1e48f0c7803bf1de8ee47663ae1d58ea87383841c18e046fc36f1b40d5c6ac3511a68d2868a34219d8ce065e32c1950c9c64631a18a8c5061c30c1848c186002ff17e8bdc5dc2e21708b7c5b82d31690b3c58c2b51590ac45562a81500a1450827e13d89cc4d826913309904ba258128892448c24211d08d046021f10c88044001fd0fc07bc3d81df0ed07583a21ce0e3871436c1b30d806b43341970c7862c3121880c185fc2f817a0bb05a82c215b0a6052428e14309f04ec27013509a04ac252126091048021610708203fc1fc0f807983c81d40e406b83501900c505b02c4148093048023011408003d01c80d8069033017c0ae054025011007e03601a80b005401e00e805c02400f0048020000

private def qAt (i : ℕ) : ℕ := 104743 + ((qDeltaPacked >>> (13 * i)) &&& 8191)

private def qCheck (pb i : ℕ) : Bool :=
  if i < 500 then
    let q := qAt i
    let baseOk := decide (q ≤ 110597 ∧ pb.testBit q = true)
    let gapOk :=
      if i + 1 < 500 then
        let qn := qAt (i + 1)
        decide (q < qn ∧ ((pb >>> (q + 1)) &&& ((1 <<< (qn - q - 1)) - 1)) = 0)
      else true
    baseOk && gapOk
  else true

private theorem qCheck_ok : allRange (qCheck primeBits) 9 0 = true := by
  decide +kernel

private theorem qAt_zero : qAt 0 = 104743 := by decide

private theorem qAt_prime {i : ℕ} (hi : i < 500) : (qAt i).Prime := by
  have h := allRange_spec (qCheck primeBits) 9 0 i (by omega) (by omega) qCheck_ok
  simp only [qCheck, hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (testBit_primeBits h.1.1).mp h.1.2

private theorem qAt_le {i : ℕ} (hi : i < 500) : qAt i ≤ 110597 := by
  have h := allRange_spec (qCheck primeBits) 9 0 i (by omega) (by omega) qCheck_ok
  simp only [qCheck, hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private theorem count_qAt : ∀ i : ℕ, i < 500 → Nat.count Nat.Prime (qAt i) = 10000 + i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [qAt_zero, count_104743]
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have h := allRange_spec (qCheck primeBits) 9 0 i (by omega) (by omega) qCheck_ok
    simp only [qCheck, show i < 500 by omega, show i + 1 < 500 by omega, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hle, hbit⟩, hlt, hgap⟩ := h
    have hqn_le : qAt (i + 1) ≤ 110597 := qAt_le hi
    have hgap' : (primeBits >>> (qAt i + 1)) &&& ((1 <<< (qAt (i + 1) - (qAt i + 1))) - 1) = 0 := by
      rwa [show qAt (i + 1) - (qAt i + 1) = qAt (i + 1) - qAt i - 1 by omega]
    rw [count_eq_of_no_prime (by omega) (by omega) hgap', Nat.count_succ]
    have hp : (qAt i).Prime := (testBit_primeBits hle).mp hbit
    simp only [hp, ↓reduceIte, hprev]
    omega

private theorem nth_prime_qAt {i : ℕ} (hi : i < 500) :
    Nat.nth Nat.Prime (10000 + i) = qAt i := by
  rw [← count_qAt i hi]
  exact Nat.nth_count (qAt_prime hi)

private def smallPsPacked : ℕ :=
  0xc1e5c951fe835bc4f274a7224ad25cfb37d7f6ec711944731d0d454672fc83184ef2d4d30343522c6d00d6107c4941c6b14c430ec290bc59094b36341d05c0b04ca30ac070443d0151b

private def smallRsPacked : ℕ :=
  0x124f83235b162cacd35a1911cb8f7c60a4071b698f4b02a5761289a44461612609aecdf62332408b8c3fa5db21f94440520f118e895c00a94d03f85bcd0a24b0d7852c22a0b3069873413a42754f81b40a601f0218f1c17e01101d846c016737

private def smallP (j : ℕ) : ℕ := (smallPsPacked >>> (10 * j)) &&& 1023

private def smallR (j : ℕ) : ℕ := (smallRsPacked >>> (13 * j)) &&& 8191

private def smallCheck (pb j : ℕ) : Bool :=
  if j < 59 then
    let p := smallP j
    let r := smallR j
    decide (1 ≤ p ∧ p ≤ 10000 ∧ r ≤ 8192 ∧ pb.testBit p = true ∧ pb.testBit r = true ∧
      swarRec 13 1 (pb &&& ((1 <<< r) - 1)) = p - 1)
  else true

private theorem smallCheck_ok : allRange (smallCheck primeBits) 6 0 = true := by
  decide +kernel

private theorem smallP_spec {j : ℕ} (hj : j < 59) :
    smallP j ≤ 10000 ∧ (smallP j).Prime ∧ Nat.nth Nat.Prime (smallP j - 1) = smallR j := by
  have h := allRange_spec (smallCheck primeBits) 6 0 j (by omega) (by omega) smallCheck_ok
  simp only [smallCheck, hj, ↓reduceIte, decide_eq_true_eq] at h
  obtain ⟨hp1, hple, hrle, hpb, hrb, hsw⟩ := h
  have hpp : (smallP j).Prime := (testBit_primeBits (by omega)).mp hpb
  have hrp : (smallR j).Prime := (testBit_primeBits (by omega)).mp hrb
  have hcnt : Nat.count Nat.Prime (smallR j) = smallP j - 1 := by
    rw [count_prime_eq_swar (r := 13) (by omega) (by omega)]
    exact hsw
  refine ⟨hple, hpp, ?_⟩
  rw [← hcnt]
  exact Nat.nth_count hrp

private def powModAcc (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, a, e, acc =>
    if e = 0 then acc % m
    else
      powModAcc m fuel ((a * a) % m) (e / 2)
        (if e % 2 = 1 then (acc * a) % m else acc)

private theorem powModAcc_eq (m : ℕ) :
    ∀ (fuel a e acc : ℕ), e < 2 ^ fuel →
      powModAcc m fuel a e acc = (acc * a ^ e) % m
  | 0, a, e, acc, he => by
    have he0 : e = 0 := by omega
    subst he0; simp [powModAcc]
  | fuel + 1, a, e, acc, he => by
    unfold powModAcc
    split_ifs with h0 hodd
    · subst h0; simp
    · rw [powModAcc_eq m fuel _ _ _ (by rw [pow_succ'] at he; omega)]
      have h1 : (acc * a) % m ≡ acc * a [MOD m] := Nat.mod_modEq _ _
      have h2 : ((a * a) % m) ^ (e / 2) ≡ (a * a) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).pow _
      have h3 := h1.mul h2
      change (((acc * a) % m) * ((a * a) % m) ^ (e / 2)) % m = _ at h3
      rw [h3]
      congr 1
      have he_eq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he_eq, pow_succ, pow_mul, sq]
      ring
    · rw [powModAcc_eq m fuel _ _ _ (by rw [pow_succ'] at he; omega)]
      have h1 : acc ≡ acc [MOD m] := rfl
      have h2 : ((a * a) % m) ^ (e / 2) ≡ (a * a) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).pow _
      have h3 := h1.mul h2
      change (acc * ((a * a) % m) ^ (e / 2)) % m = _ at h3
      rw [h3]
      congr 1
      have he_eq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he_eq, pow_mul, sq]

private theorem zmod_pow_eq_one_of_powMod {M a e : ℕ} (hM2 : 2 ≤ M) (he : e < 2 ^ 35)
    (h : powModAcc M 35 a e 1 = 1) : ((a : ZMod M) ^ e) = 1 := by
  rw [powModAcc_eq M 35 a e 1 he, one_mul] at h
  have h1 : (a ^ e : ℕ) % M = 1 % M := by rw [h, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((a ^ e : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
  simpa using h2

private theorem zmod_pow_ne_one_of_powMod {M a e : ℕ} (hM2 : 2 ≤ M) (he : e < 2 ^ 35)
    (h : powModAcc M 35 a e 1 ≠ 1) : ((a : ZMod M) ^ e) ≠ 1 := by
  rw [powModAcc_eq M 35 a e 1 he, one_mul] at h
  intro heq
  have h2 : ((a ^ e : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by simpa using heq
  have h1 : (a ^ e : ℕ) % M = 1 % M := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
  rw [Nat.mod_eq_of_lt (show 1 < M by omega)] at h1
  exact h h1

private def checkFacs (pb M a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, prod => decide (prod = M - 1)
  | nf + 1, facBits, prod =>
    let q := facBits &&& 131071
    let e := (facBits >>> 17) &&& 127
    decide (q ≤ 110597 ∧ pb.testBit q = true ∧ powModAcc M 35 a ((M - 1) / q) 1 ≠ 1) &&
      checkFacs pb M a nf (facBits >>> 24) (prod * q ^ e)

private theorem checkFacs_spec {M a : ℕ} (hM2 : 2 ≤ M) (hMlt : M < 2 ^ 35) :
    ∀ (nf facBits prod : ℕ),
      checkFacs primeBits M a nf facBits prod = true →
      ∃ rem : ℕ, prod * rem = M - 1 ∧
        ∀ q : ℕ, q.Prime → q ∣ rem → ((a : ZMod M) ^ ((M - 1) / q)) ≠ 1
  | 0, _, prod, h => by
    simp only [checkFacs, decide_eq_true_eq] at h
    refine ⟨1, by omega, fun q hq hdvd => ?_⟩
    exact absurd hdvd hq.not_dvd_one
  | nf + 1, facBits, prod, h => by
    simp only [checkFacs, Bool.and_eq_true, decide_eq_true_eq] at h
    set q0 := facBits &&& 131071
    set e0 := (facBits >>> 17) &&& 127
    obtain ⟨⟨hq0le, hq0b, hpow⟩, hrest⟩ := h
    have hq0p : q0.Prime := (testBit_primeBits hq0le).mp hq0b
    have hne : ((a : ZMod M) ^ ((M - 1) / q0)) ≠ 1 :=
      zmod_pow_ne_one_of_powMod hM2 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) hpow
    obtain ⟨rem', hprod', hrem'⟩ := checkFacs_spec hM2 hMlt nf (facBits >>> 24) (prod * q0 ^ e0) hrest
    refine ⟨q0 ^ e0 * rem', by rw [← mul_assoc]; exact hprod', fun q hq hdvd => ?_⟩
    rcases hq.dvd_mul.mp hdvd with hq1 | hq2
    · have hqq0 : q ∣ q0 := hq.dvd_of_dvd_pow hq1
      have heq : q = q0 := (Nat.prime_dvd_prime_iff_eq hq hq0p).mp hqq0
      subst heq
      exact hne
    · exact hrem' q hq hq2

private def certPacked : ℕ :=
  0x200f1020095020053020013060003060002635c000000000000000000000000020a9f02003502001102000d0200030e000265ca000000000000000000000000000000020a6f02009d0200050c000306000251c800000000000000000000000000000000000002be5b02146b020003080002428d000000000000000000000000022ecd02003d02002902001102000306000261c700000000000000000000000000000002136d02025702001306000306000252cf00000000000000000000000000000000000002cc9102065504000308000241470000000000000000000000000000000309db02042d020007020003060002535d000000000000000000000000000000022fab02003d0200130600030a0002534500000000000000000000000000000002308502096b02001102000306000251f300000000000000000000000002025104002502001302000b0400030600026147000000000000000000000000000000020f53020d5502001302000308000252c5000000000000000000000000000000039ba30200470200110200030a000255c70000000000000000000000000000000000000204e10201a30c00030a000241c700000000000000000000000000000003447302009d02000d0400030600025551000000000000000000000000000000020b3f0201370200470200030c000251f700000000000000000000000002118d02004902001f04000502000308000262c1000000000000000000000000020d3f02006d02000b060005020003060002634e00000000000000000000000000000002018d02002504001f0600030a000251c70000000000000000000000000205030202a502000d020005060003060002698a00000000000000000000000000000002163d02029502000508000306000254c800000000000000000000000000000003616902004f02004702000306000251c700000000000000000000000002657d02004702000b040005020003060002635d000000000000000000000000000000026c830200b302001104000308000252fa00000000000000000000000002017f0201150200ef0200050200030a0002634500000000000002010f02001d02001702001102000b0200050400030600028f4f0000000000000000000200bf020043020029020017020007040003080002744900000000000000000000000000000002f11b02033502000502000308000251c800000000000000000000000000000002b96302009d0200110200030a00025144000000000000000000000000000000000000023d3f022a1304000306000241c40000000000000000000205ad02003502001702000d02000b02000308000271d10000000000000000000000000222b702008b02002902000502000308000263410000000000000000000000000000000265f30200df02001d04000306000252a8000000000000000000000000000000021d9f020b5702001702000306000251d200000000000000000000000002416b02007f02001102000702000308000263490000000000000000000000000000000000000234570224df0200030a000243cc0000000000000000000000000201eb0200c702001704000506000306000261ca000000000000000000000000000000022f81022077020005020003060002534a0000000000000000000000000203df02030102001102000d04000306000262c900000000000000000000000000000000000002804b021e07020003080002444a00000000000000000000000000000002025102011b02002f020003120002534700000000000000000000000000000003a6bf02003502000b0200030c000253930000000000000000000000000201f70201bb02009702000504000306000261c8000000000000000000000000000000021d870206850200050200030c000251d200000000000000000000000000000002c3e90201f70200050200030a000257da000000000000000000000000000000028af10200a302001d040003060002515b0000000000000000000000000201df0200e30200890200110200030800026179000000000000000000000000000000028d41020107020035020003060002529700000000000000000000000002025102005902002b02002504000308000261c40000000000000000000000000000000227a70200c50200070600030a0002516c0000000000000000000204eb02001f02001702001102000b04000306000274cf0000000000000000000000000000000202e70202d70200e90200030a000251d60000000000000000000000000000000223530200470400070200030e0002535d0000000000000000000000000000000202650200610400170200030e000251440000000000000000000000000000000000000247fb02238f040003060002415900000000000000000000000000000002e83102069d020005020003060002535d000000000000000000000000000000026dcd02009d02001304000308000251c300000000000000000000000000000002020902007102005904000310000252d30000000000000000000000000213d502011b020007040005020003080002634f00000000000000000000000002159702033b02000b02000502000308000261d30000000000000000000000000208050200b502002902000b040003060002650700000000000000000000000000000002aa8302015d02000b040003060002534800000000000000000002028302006102001f02000d0200050200030a00027448000000000000000000000000000000021525020aab02001102000308000252c400000000000000000000000000000003a8090201cf020005020003080002534100000000000000000000000000000002044f02026b0200170200031000025e89000000000000000000000000000000024c0102009702001306000306000252c30000000000000000000000000000000201610200f10200290600030e000251c8000000000000000000000000000000028c8902015d0200050200030c00025b9200000000000000000000000000000002e0710206d302000502000306000251c300000000000000000000000000000002adf50200bf02003b02000306000252cc00000000000000000000000000000000000002b46502153702000308000241d600000000000000000000000000000002d48d0201a302000b020003080002529100000000000000000000000000000003311502001f02001706000306000251ca000000000000000000000000000000026d0d0200c102001f0400030600025299000000000000000000000000000000021f850200170400050800030a000252f7000000000000000000000000000000021ac90201e704000504000308000253b200000000000000000000000002201d0203a902000d02000502000306000262c5000000000000000000000000000000021d39020c7302000704000306000252d70000000000000000000000000000000276690201670200170200030800025384000000000000000000000000000000020e590205fb02005902000306000252c8000000000000000000000000000000021bbf0205810400050200030800025383000000000000000000000000000000021a2302010d02008b02000308000251da000000000000000000000000020fa3020df3020007020005020003060002635d0000000000000000000000000200f10200e90200830200110200030a000261560000000000000000000000000000000000000324b5021a110200030600024168000000000000000000000000020e7502004f02001302000506000308000261c30000000000000000000000000000000000000225190216d90600030600024443000000000000000000000000020c9d02009702002904000502000306000261d00000000000000000000000000000000210a30201b102010f02000306000251da00000000000000000000000000000002bc450205c902000702000306000253d700000000000000000000000002783d02003b02000b04000502000306000263500000000000000000000000000000000000000210210205d50a000306000241d100000000000000000002021d0200ad02006102000b02000502000306000271d30000000000000000000000000000000202c502023b020089060003060002558500000000000000000002031d0200c102003b02000b020005020003060002775c00000000000000000000000002037102019902011502000502000306000262c300000000000000000000000000000000000002a6910216db02000308000241dc000000000000000000000000000000020e170200710200110600030c000251440000000000000000000000000000000203df0203b902000b0400030e0002514d000000000000000000000000000000029053020a8b020005020003060002538300000000000000000000000003281102001702000d02000b0200030800026151000000000000000000000000000000030ba902006104000504000306000252c800000000000000000000000000000000000002768502402b020003060002497800000000000000000000000000000000000002279d0217ff0200030c00024171000000000000000000000000000000020b1b02062b02002504000306000251c800000000000000000000000000000002019102012502009d08000306000251c4000000000000000000000000020d8102006102000b02000508000306000265cf000000000000000000000000000000020a7f0201390200250200030e000254450000000000000000000000000000000212d102013d0200a3020003080002515700000000000000000000000000000000000002df130208830200030a000244450000000000000000000000000000000203a10200ad02002b0600030c000257d7000000000000000000000000000000000000022e37020049060003120002415900000000000000000000000002050902004f02002502000b0400030a0002614700000000000000000000000000000002413b02061f02001302000306000253630000000000000000000000000000000000000358b102000b02000318000241e40000000000000000000000000000000217270200170200050e00030600025477000000000000000000000000022b9902004702001302000b040003060002644200000000000000000000000000000002417b02004f06000504000306000252d30000000000000000000000000000000205db02050902010102000306000254490000000000000000000000000205030200d302008302000702000308000264d70000000000000000000000000000000215830200c702009704000306000253e7000000000000000000000000020a3d02013904000b020005020003060002639c000000000000000000000000000000021f7502181302000502000308000251d000000000000000000000000000000002077302004f02003d08000308000251ca00000000000000000000000000000002611306000b020005040003060002574e000000000000000000000000000000020ec3020b6502000506000306000251c10000000000000000000000000000000202cf0200a30400170200030c00025284000000000000000000000000000000024ac50207c902000d020003060002528d00000000000000000000000000000002092f020419020043040003060002514d0000000000000000000000000210870201cf02001702000b02000306000264cd0000000000000000000000000000000208db02065302000508000306000251c10000000000000000000000000000000202c502026502023b02000308000251760000000000000000000000000000000278850205b302000b02000306000251c8000000000000000000000000000000022ccf0201a302006702000306000251d100000000000000000000000002122b02002b02000b04000506000306000265e20000000000000000000000000205cb0204eb020035020005020003060002635c000000000000000000000000000000000000022f6f0201f70a0003060002414900000000000000000000000000000002267b02037102001304000306000253470000000000000000000000000000000213d902008902004f06000306000252f500000000000000000000000000000002bcf3020199040005020003060002545a00000000000000000000000000000002652f02013902003d02000306000251560000000000000000000000000000000000000230550204e102000310000241c40000000000000000000000000000000000000247870600050800030c000241c800000000000000000000000000000003129102021d02000d02000306000253880000000000000000000000000000000204a90202a50200110600030a000251ca00000000000000000000000000000002d04b02014b0200070200030a0002528900000000000000000000000000000002565f0200bf02000d06000306000252f00000000000000000000000000000000219b502011502010f020003060002538300000000000000000000000000000003215702001302000d08000306000251440000000000000000000000000203350201c10200430200050200030a000262c50000000000000000000000000000000261570201cd02002b020003060002537000000000000000000000000002078d02056502002502000502000306000262c80000000000000000000000000000000000000248f702089b0400030a000243c4000000000000000000000000000000030c9f02001702000d0400030c000251ca00000000000000000000000000000002100302006b06000506000306000252c80000000000000000000000000000000000000298e302106904000306000241da00000000000000000000000002018502006b02004f04000504000308000264da00000000000000000000000002163302001702000b060007020003060002634f0000000000000000000000000000000203470202590200a3040003080002535700000000000000000000000000000002591b020871020005020003080002535d00000000000000000000000000000002f60b020139040005020003060002534300000000000000000000000000000003185102006d020007060003060002544900000000000000000000000000000002341302007f02006104000306000252c400000000000000000000000000000000000002d1710223e3020003060002415400000000000000000000000000000002b3e102002504001102000306000252c40000000000000000000000000000000219b5020cb502001702000306000251440000000000000000000000000000000256230200ad02002b04000306000252dd000000000000000000000000000000020aab02090502000d04000308000251c40000000000000000000000000000000000000321d90206790200030a00024159000000000000000000000000000000020a7f0200970200650400030a0002514200000000000000000000000000000002286702015b02008902000306000255c90000000000000000000000000203df02010d02006102001302000306000261d3000000000000000000000000000000020af30200950400070400030c00025e8900000000000000000002025102011b02001302000b02000702000308000272a9000000000000000000000000000000020b5d0201bb02007f04000306000252c10000000000000000000202f902006102001302000704000502000308000272cf000000000000000000000000000000021229020a9302000d0400030600025388000000000000000000000000000000000000031135020923040003060002434200000000000000000000000000000000000003545102000b0200031800024350000000000000000000000000000000022429020ae502001302000306000253430000000000000000000000000204ff0202b3020025020005040003060002658500000000000000000000000000000000000002804702074b0200030c0002414400000000000000000000000000000002107b0202090200df020003060002538300000000000000000000000000000002a29b02009d040005040003060002535d00000000000000000000000000000000000003acfb02116f020003060002434a0000000000000000000200c70200a302003502001302000504000306000275cf0000000000000000000000000000000000000327fd02006502000312000244490000000000000000000000000000000214990202a102001704000308000251ca00000000000000000002102502002b02001d02001302000502000306000273430000000000000000000000000000000000000268ef0217b904000306000241c4000000000000000000000000000000036f37020089020013020003080002538500000000000000000000000000000003207702003506000502000306000254c10000000000000000000000000202590201330200f102000b0200030600026448000000000000000000000000000000022f570204a302001102000308000253b400000000000000000000000000000002dc9f0201fd020011020003060002534400000000000000000000000000000002312102037302000b0200030a0002514d000000000000000000000000000000028c990200b504000504000306000254ca0000000000000000000000000221a102006702001d02001302000306000261c300000000000000000000000002048b02003d0200110200050a000306000264ca00000000000000000000000000000002a7e302040902000b020003060002574a000000000000000000000000000000000000024a89020b1b06000306000244410000000000000000000000000000000207370202410200e502000308000252c800000000000000000000000000000000000002e4b50202090200030e0002416300000000000000000000000000000000000003aba9021169020003060002434f0000000000000000000000000221e50200250200130200050200030e000265a000000000000000000000000000000000000003886b02025f0200030c000241c70000000000000000000000000000000201190400ad02001d0200030800025d700000000000000000000000000000000239910219db0200050200030600025a4a00000000000000000000000000000000000002526d02006b0800030c000242cf00000000000000000000000000000000000002bb970213d502000308000244e400000000000000000000000000000002160902017b0200130400030a000251c400000000000000000000000000000002213502113902000d02000306000251c40000000000000000000000000000000226f50203d104000502000308000255500000000000000000000200a702006102003d02001d020011020003060002794e000000000000000000000000000000025dad0203c702000704000306000254570000000000000000000200b302006502002502000d0200070200030c000274690000000000000000000000000222750200ad02001d02000b02000306000263910000000000000000000000000000000228210203a102001104000306000252e4000000000000000000000000000000000000022a4f021d3f040003080002444d0000000000000000000000000233f102003b02001f0200050200030a000261f300000000000000000000000000000002f97102001102000702000312000252cf000000000000000000000000000000033e8f02010f02000b02000308000256880000000000000000000000000000000295e302006702002904000306000252a8000000000000000000000000000000038c6b0201df02000502000308000254520000000000000000000000000000000295b702017502001102000308000251440000000000000000000000000206fb02020b02000d0200050200030c00026385000000000000000000000000000000037e4302014b02000504000306000259720000000000000000000000000211390201df020017020005020003080002634a000000000000000000000000025abb02007102002502000502000306000261d000000000000000000000000000000002157f02075502002f02000306000252c400000000000000000000000002564d02004902002b020007020003060002616e0000000000000000000000000000000000000232090200250200031a000241c300000000000000000000000000000002156b02123102001302000306000252b10000000000000000000000000000000232ad02010d02008b02000306000251590000000000000000000000000000000223290201c10200050400030c000252f00000000000000000000000000000000202690200ef0200890400030c00025157000000000000000000000000000000000000027e9b02011508000308000241590000000000000000000000000000000236d1020a6102000d02000306000251590000000000000000000000000000000208050204c70200c1020003060002594800000000000000000000000002059302028d02000d0200050200030c000262c800000000000000000000000000000002546d02003502002f06000306000252d30000000000000000000000000000000206a102006d02006108000306000252c8000000000000000000000000020e8702007f02002904000502000306000261c1000000000000000000000000000000025b4902009502008b020003060002528900000000000000000000000000000002127102009502002b0200030e000252c100000000000000000002007102001f02001102000d08000502000306000278ca0000000000000000000000000000000202870202590201370200030a00025159000000000000000000000000000000023c0104002502001702000306000253440000000000000000000000000000000368130204190200050200030600025392000000000000000000000000000000023d790203df02001f02000306000254c800000000000000000000000000000002ba6502013302000b04000306000251ca00000000000000000000000000000000000003af5f0205b304000306000242e700000000000000000000000002092f02007102006b02001102000306000262dd00000000000000000000000000000000000002bee702269f020003060002444a0000000000000000000202b302002902001f02000b040005020003080002744800000000000000000000000000000000000003650102024b060003060002428d0000000000000000000000000000000000000249e702109d04000308000244d7000000000000000000000000000000021d8702015b0200170200030c000251ef00000000000000000000000002008304006d02001f02000502000308000261c800000000000000000000000000000000000002d369021169020003080002428d00000000000000000000000000000000000002b1050214cb020003080002458c0000000000000000000000000202330201cf02002504000502000308000261d00000000000000000000000000000000219810201250200070600030a000252890000000000000000000000000000000261790200c10400050200030a000252cf000000000000000000000000000000020b5d02021d02001106000308000253c70000000000000000000000000000000228bb02041902000b0200030a000251c8000000000000000000000000000000020e8f0200bf04000d0200030a000251ca000000000000000000000000000000024c0f02004702001d0400030a0002515900000000000000000000000000000002a24d02033b02000702000308000254d700000000000000000002013d0200fb02001f02000d02000504000306000274ca000000000000000000000000000000020b6f0204550200250200030a0002516800000000000000000000000000000002259f0208db02000b020003080002516e00000000000000000000000000000002283d02246b02000502000306000255d2000000000000000000000000000000021e0b02017f0200a30200030600025297000000000000000000000000000000020cb30201250200070600030c000255e90000000000000000000000000000000204c10201f70400070200030e00025289000000000000000000000000000000022cff02071302001702000306000252c40000000000000000000000000000000000000208410200c506000314000241c40000000000000000000000000000000206830200430200350a0003060002544f0000000000000000000000000211a702028302000b02000504000306000269c80000000000000000000000000204eb02026b02002902000504000306000261c80000000000000000000000000000000289db02016f02002502000306000251d600000000000000000000000000000002330702068302000b020003080002535200000000000000000000000000000002f8ef0200a702000506000306000251d0000000000000000000000000000000000000032b6b02186702000306000242d100000000000000000000000002208902004302000d02000b040003080002614d0000000000000000000201fd02006b02002f02001102000b020003060002734a00000000000000000000000002282106000b020007020005020003060002645d00000000000000000000000000000002fcc50201850200130200030600025147000000000000000000000000000000020a7f0201cd0200c1020003080002558f000000000000000000000000000000000000035edb0214cb02000306000244d100000000000000000000000000000002b0e902083f02000502000306000254ed000000000000000000000000000000024c0d0400130200110200030a00025347000000000000000000000000000000023b9b02187702000502000306000251c10000000000000000000000000000000000000211ab0200a30a00030c0002444e00000000000000000000000000000002d7570206c502000502000306000254ca0000000000000000000000000000000204550202ab02027702000306000254ec000000000000000000000000000000027f150200e902000706000306000252cf0000000000000000000000000000000208330200b30200350400030c0002536b000000000000000000000000020d870201cd02001702000d02000306000261ca0000000000000000000204fd02005902001302001102000d0200030600027384000000000000000000000000020551020191020017020013020003080002616a00000000000000000000000000000002438d02044f04000502000306000253480000000000000000000000000213ff02005302001102000b0400030800026387000000000000000000000000000000023d750202e30200290200030600025ac700000000000000000000000000000002055d02023b02001302000310000251c20000000000000000000000000000000000000221c70205fb0600030a000241cd00000000000000000000000000000002243d0201a502003d0200030800025168000000000000000000000000020c6d020095020043020005040003060002635000000000000000000002007f02002f04001302001102000d02000306000271440000000000000000000000000000000202690201b702012504000308000252840000000000000000000000000000000322ad02002902000d0400030a0002515900000000000000000000000000000002863902011504000502000308000251d30000000000000000000000000000000337c902010f02000b02000308000252a90000000000000000000000000000000254f70200070a000502000306000252dd0000000000000000000000000281a702003d02002f02000502000306000261d300000000000000000000000000000002811d02018502002502000306000251440000000000000000000000000000000217b30200ad020097040003060002515900000000000000000002028302009702005902000b02000502000306000271d00000000000000000000000000000000227ef0205570200110200030800025289000000000000000000000000000000022f4d0202410200110200030a0002514400000000000000000000000002501d02007102002902000502000306000262dd000000000000000000000000000000027b7702025904000502000306000254c10000000000000000000000000000000201b70200b50200530600030c000252a80000000000000000000000000219330202bd020007020005040003060002658f00000000000000000000000002173302004f02001702000b0200030a0002636200000000000000000000000000000002e83d02063d02000502000306000251da00000000000000000000000000000000000003889f020313040003080002439c000000000000000000000000000000000000022d43020d550400030a0002444400000000000000000000000000000000000003429f0201670200030e00024156000000000000000000000000000000026d7302069d0200050200030800025543000000000000000000000000000000020a990203590200110400030a000255c7000000000000000000000000029d6102006b02000b02000502000308000265c8000000000000000000000000020cf702006b02005902000504000306000261d300000000000000000000000000000000000002ec29021ea102000306000242cf00000000000000000000000000000002109302094902002f020003060002554400000000000000000000000000000002073702010d02003506000308000254dd00000000000000000000000000000000000002366d02162504000308000241c400000000000000000000000000000002c45502035902000b020003060002534800000000000000000000000000000002928d02003d02001706000306000251560000000000000000000000000000000382470201df02000502000308000251ca0000000000000000000000000000000212730201f3020043040003060002546700000000000000000000000000000000000002723b023f3d02000306000241e4000000000000000000000000000000020cc702013302009d04000306000251d000000000000000000000000002568902003d020007040005020003080002634e000000000000000000000000000000000000023b9b02285b04000306000243410000000000000000000000000000000287c502038b02000504000306000252dd00000000000000000002084102002502001f02000d0200050400030600027ac500000000000000000000000000000002a5a902035902000d02000306000251490000000000000000000205f302003d02001702001102000d020003060002729f00000000000000000000000002363b0200b302001302000502000308000262cf00000000000000000000000000000000000002eb07020f5302000308000244c40000000000000000000000000000000304ad02028302000b020003060002515100000000000000000000000000000000000003a1a902089f0200030800024151000000000000000000000000000000000000023ba502283d04000306000241ca00000000000000000000000002033d02013702003d020005040003080002635200000000000000000000000002027702003502002b0200290200030c000263810000000000000000000000000000000217bf02092f02000b04000306000253870000000000000000000000000000000218670208ef02000b040003060002568800000000000000000000000000000003499902009702002502000306000253c7000000000000000000000000000000000000029793020bdd0200030a0002414700000000000000000000000002448302015d02000b020007020003060002635d00000000000000000000000002164f02006502002b0200130200030600026544000000000000000000000000020d0f02010f02000d0200050200030c0002674a000000000000000000000000000000024d3302030102001f02000306000254660000000000000000000000000000000223ad0200bf02000508000308000254dd0000000000000000000000000000000295bd0200530200250200030a000251c3000000000000000000000000000000029e2d0200130200110600030a000252960000000000000000000000000000000216d302040902000d04000308000251c800000000000000000000000002025102023302002f02000504000308000261ca00000000000000000000000002882102004902002502000502000306000262d00000000000000000000000000000000000000237f102156504000308000242c1000000000000000000000000000000022f4d020dcd02000b0200030600025361000000000000000000000000031b2d02003b02000b02000502000308000267d20000000000000000000000000200b502008902001f0200110600030a0002616500000000000000000000000002032902011902002f02000b0200030a0002636400000000000000000000000000000000000003898b02091d020003080002434800000000000000000000000002040f02006102003502000b0200030c0002644f000000000000000000000000000000000000038fb90205fb04000306000241c300000000000000000000000000000002441702025702000506000306000254da000000000000000000000000000000020f4f0201c102005904000306000251c50000000000000000000000000000000345210200530200110200030a000255c700000000000000000000000000000002b70502010102000d040003060002514400000000000000000000000002094d0201f302004f02000502000306000265430000000000000000000000000000000240eb0200b502000d0400030a000251490000000000000000000000000205650203290200070200050400030a000262dd00000000000000000000000002060d02031d0200130200050200030a00026383000000000000000000000000023b5f02003d02001702000b02000308000261630000000000000000000000000000000000000251a7020e9b04000308000241dc00000000000000000000000000000003192302011b020017020003060002514d0000000000000000000000000206d302006d0200290200050400030a000262c800000000000000000000000000000002d3210206c5020005020003060002535d000000000000000000000000000000000000026d7302026b08000306000241c8000000000000000000000000000000000000029a91022e37020003060002415700000000000000000000000000000003772b0201bb02000b020003060002514d000000000000000000000000000000024a4102017502000b04000308000251c8000000000000000000000000000000000000022c17020a1f0200030e000241c20000000000000000000000000000000287cb02013902002b02000306000253410000000000000000000000000000000220b10213d902000b0200030600025147000000000000000000000000000000000000022b8d0228f70200030a000241da0000000000000000000000000225810200e902001302000b02000306000261c70000000000000000000000000000000000000394950211a1020003060002415b000000000000000000000000000000000000026b4102427d020003060002469d00000000000000000000000000000003a9f902035902000502000306000251c800000000000000000000000002763d02003d02001702000b02000306000264d300000000000000000000000000000002621d020e8702000502000306000251e2000000000000000000000000000000021069020175020095020003080002515700000000000000000000000002711502001f02000d0200050200030c000261ca0000000000000000000000000000000205570201010200530200030e000252dd000000000000000000000000000000023635020d1f0200050200030800025588000000000000000000000000020e350200bf02003d02000b02000306000265610000000000000000000000000000000284e30200890400050200030a000251dc00000000000000000000000002046902011502009502000502000308000261dc0000000000000000000000000000000205e70203fd020097020003080002536000000000000000000000000000000002454102008b02000708000306000251490000000000000000000000000000000269170200670200070400030c000252c900000000000000000000000000000002c91f0200710200050200030e000251d000000000000000000000000000000000000002be27020c73040003060002415f0000000000000000000000000000000000000396e10205d104000306000244d20000000000000000000000000000000000000226c3020f430400030a000243430000000000000000000200b502003502001f0200170200110200030a0002768a0000000000000000000000000000000211d102033d020029040003060002534700000000000000000000000000000002c3a702001d02000502000312000251c300000000000000000000000002161502006502002502000b02000308000264d00000000000000000000000000202cf02025702005302000d02000306000261d10000000000000000000000000231090202a102000b020005020003060002634a00000000000000000000000000000002001d0200130400110e00030a0002515b000000000000000000000000000000020de502013902008b04000306000251c5000000000000000000000000000000022c17020101020005020003100002534a000000000000000000000000020b2902006b02001702000b040003080002644a00000000000000000000000000000002183b02137b02000504000306000251c1000000000000000000000000000000000000034e49020a97020003080002429700000000000000000000000002051102037102001d020007020003080002644e000000000000000000000000021afb02002504000b02000504000306000261c800000000000000000000000000000002917b02025102000704000306000251490000000000000000000000000000000206070205b302006702000308000251d1000000000000000000000000000000021b370209490200070200030a00025354000000000000000000000000000000034bd302001f02000b0200030e0002534a00000000000000000000000002112d02004f02001d020017020003080002645e0000000000000000000000000000000218b902006b0200130600030a000252c300000000000000000000000000000002b38702059f02000702000306000252cf0000000000000000000000000000000213190201070200050600030c0002599d000000000000000000000000000000000000025f950212790200030a00024149000000000000000000000000000000023e770201f302001d02000308000252db00000000000000000002019902013302004302000b020005020003060002745c0000000000000000000205d102002502001302001102000d02000308000273db00000000000000000000000000000002576d02075702000b020003060002514d00000000000002002f02002502001f02000d02000b0200050400030a0002854800000000000000000000000000000002036d02017f0200110a0003060002568900000000000000000000000002901702006d02001702000502000306000264da0000000000000000000000000000000000000258970227d10200030800024a5600000000000000000000000000000002903b0201390200050200030c000251c3000000000000000000000000000000039a2702004702001f02000308000252d900000000000000000000000000000002bacb02078d02000502000306000251c3000000000000000000000000000000000000022fcf0224d90200030a000241590000000000000000000000000000000000000294a50217b302000308000241c20000000000000000000000000000000224d9020b3f0200110200030600025147000000000000000000000000021a1102013902001102000d0200030600026144000000000000000000000000000000024e5302047f0200050200030a000252c3000000000000000000000000020a6f0201bb02000d020005040003080002658800000000000000000002004702004302003d020035020005040003080002738a00000000000000000000000000000002305502004f02003b0200030c000251cd0000000000000000000000000250a102006d02002902000502000306000266880000000000000000000000000205150201f702002f02000504000306000265d800000000000000000000000000000000000002d53702083f0200030a0002434e0000000000000000000000000226050200590200130200070200030a00026157000000000000000000000000000000025b670200c102001104000308000251560000000000000000000000000000000295b70200c502003d02000306000251cd00000000000000000000000000000002d96d02002f02000b0200030e000251d50000000000000000000000000000000000000297d3020f6b04000306000242c10000000000000000000000000000000228610200590600050200030a00025448000000000000000000000000000000020be10204cd02002904000306000251c800000000000000000000000000000000000003325b0216e502000306000242d40000000000000000000000000000000202bd02028d0200fb0200030a000252d3000000000000000000000000020df302020902001302000d02000306000261c4000000000000000000000000000000038683020397020005020003060002534a000000000000000000000000000000000000031975020c7302000308000244520000000000000000000000000203e502004702002f02001704000308000263510000000000000000000000000209050201c902001d02000504000306000262d00000000000000000000000000000000000000245ad0203b908000306000241c10000000000000000000000000000000000000252c902019108000308000242cf00000000000000000000000000000000000002d03302010d020003100002468e00000000000000000000000000000002307902064702001702000306000251440000000000000000000000000207f702004f02004902000d04000306000261cd000000000000000000000000000000026ac902021d02001f02000306000252cc0000000000000000000000000000000352050200350400050200030a000251cb00000000000000000000000000000000000002b8270200050c00030c0002468a0000000000000000000000000000000212cd020815020017020003080002534900000000000000000000000000000000000002586f024f0902000306000241c7000000000000000000000000000000027ead0201610200050200030c000257c800000000000000000000000000000002187d04001f0200130200030a00025147000000000000000000000000000000021835020dbd02000704000306000253c6000000000000000000000000022ccf02006502004f0200050200030600026383000000000000000000000000000000022881020161060005020003060002534500000000000000000000000002043f02006b02001702001306000306000261c4000000000000000000000000000000000000024ee9022c3902000308000241c3000000000000000000000000000000000000025761024fdb02000306000242c200000000000000000000000000000002892302020904000502000306000251c100000000000000000000000000000002366b02017502000b0200030c00025140

private def certCheck (pb i : ℕ) : Bool :=
  if i < 500 then
    let entry := certPacked >>> (256 * i)
    let pIdx := entry &&& 63
    let a := (entry >>> 6) &&& 63
    let nf := (entry >>> 12) &&& 15
    let r := smallR pIdx
    let qn := qAt i
    let M := r * r + qn * qn - 1
    decide (pIdx < 59 ∧ 2 ≤ M ∧ M < 2 ^ 35 ∧ powModAcc M 35 a (M - 1) 1 = 1) &&
      checkFacs pb M a nf (entry >>> 16) 1
  else true

private theorem certCheck_ok : allRange (certCheck primeBits) 9 0 = true := by
  decide +kernel

end OMA_P5_A238585

open OMA_P5_A238585 in
theorem OMA.solution : OMA.R_OeisA238585_conjecture_5_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi _
  set i := n - 10001
  have hi : i < 500 := by omega
  have hc := allRange_spec (certCheck primeBits) 9 0 i (by omega) (by omega) certCheck_ok
  simp only [certCheck, hi, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
  set entry := certPacked >>> (256 * i)
  set pIdx := entry &&& 63
  set a := (entry >>> 6) &&& 63
  set nf := (entry >>> 12) &&& 15
  set M := smallR pIdx * smallR pIdx + qAt i * qAt i - 1
  obtain ⟨⟨hpIdx, hM2, hMlt, hpow1⟩, hfacs⟩ := hc
  obtain ⟨hple, hpp, hnr⟩ := smallP_spec hpIdx
  have hnq : Nat.nth Nat.Prime (n - 1) = qAt i := by
    have hidx : n - 1 = 10000 + i := by omega
    rw [hidx]
    exact nth_prime_qAt hi
  refine ⟨smallP pIdx, by omega, hpp, ?_⟩
  rw [hnr, hnq, sq, sq]
  change M.Prime
  obtain ⟨rem, hrem_eq, hrem_ne⟩ := checkFacs_spec hM2 hMlt nf (entry >>> 16) 1 hfacs
  rw [one_mul] at hrem_eq
  have ha1 : ((a : ZMod M) ^ (M - 1)) = 1 :=
    zmod_pow_eq_one_of_powMod hM2 (by omega) hpow1
  exact lucas_primality M (a : ZMod M) ha1 (fun q hq hdvd => hrem_ne q hq (hrem_eq ▸ hdvd))
