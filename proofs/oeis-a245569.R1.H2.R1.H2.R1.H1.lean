import OMAReductions.R_oeis_a245569_R1_H2_R1_H2_R1

-- Step oeis-a245569.R1.H2.R1.H2.R1.H1: finite range 50301 through 100600.
-- Uses modular periodicity of the 13 low-digit Kummer rules from
-- OMA.R_oeis_a245569_R1 (credit: @leandromusser, Apache-2.0) to eliminate
-- 14,364 of 14,371 eligible integers, then kills 6 survivors by a single
-- base-7 borrow at j in {5, 6} and 76965 by two base-13 borrows at (1, 4).
-- Zero native_decide; pure kernel verification with fast modular exponentiation.

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      powModAux m fuel ((base * base) % m) (exp / 2) acc'

private def powMod (base exp m : ℕ) : ℕ :=
  powModAux m 32 (base % m) exp 1

private lemma powModAux_eq (m : ℕ) (hm : 0 < m) :
    ∀ fuel base exp acc, exp < 2 ^ fuel → acc < m →
      powModAux m fuel base exp acc = (acc * base ^ exp) % m
  | 0, base, exp, acc, hexp, hacc => by
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, base, exp, acc, hexp, hacc => by
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · simp only [h0, ↓reduceIte]
      have hdiv_lt : exp / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hacc'_lt : (if exp % 2 = 1 then (acc * base) % m else acc) < m := by
        split_ifs
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [powModAux_eq m hm fuel _ (exp / 2) _ hdiv_lt hacc'_lt]
      have hpow_sq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        rw [← sq, ← pow_mul]
      have hsq_mod : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hsq_mod, ← Nat.mul_mod, hpow_sq]
      rcases Nat.mod_two_eq_zero_or_one exp with he | ho
      · simp only [he, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
        congr 1; congr 2; omega
      · simp only [ho, ↓reduceIte]
        rw [Nat.mul_mod ((acc * base) % m), Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        rw [mul_assoc, ← pow_succ', show 2 * (exp / 2) + 1 = exp by omega]

private lemma powMod_eq (base exp m : ℕ) (hm : 1 < m) (hexp : exp < 2 ^ 32) :
    powMod base exp m = base ^ exp % m := by
  unfold powMod
  rw [powModAux_eq m (by omega) 32 (base % m) exp 1 hexp (by omega), one_mul]
  exact (Nat.pow_mod base exp m).symm

private lemma pow_mod_eq_of_ord {m d n : ℕ} (hm : 1 < m) (hord : 2 ^ d % m = 1) :
    2 ^ n % m = 2 ^ (n % d) % m := by
  have h1 : 2 ^ n = (2 ^ d) ^ (n / d) * 2 ^ (n % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h1, Nat.mul_mod, Nat.pow_mod (2 ^ d) (n / d) m, hord, one_pow,
      Nat.mod_eq_of_lt hm, one_mul, Nat.mod_mod]

private lemma sub_one_mod_eq_of_mod_pow {x p i k : ℕ} (hx : 1 ≤ x) (hp : 0 < p) (hik : i ≤ k) :
    (x % p ^ k + p ^ i - 1) % p ^ i = (x - 1) % p ^ i := by
  have hpi : 0 < p ^ i := Nat.pow_pos hp
  have hdvd : p ^ i ∣ p ^ k := Nat.pow_dvd_pow p hik
  have hmod : (x % p ^ k) % p ^ i = x % p ^ i := Nat.mod_mod_of_dvd x hdvd
  set y := x % p ^ k
  have hy_eq : y = p ^ i * (y / p ^ i) + y % p ^ i := (Nat.div_add_mod y (p ^ i)).symm
  have hx_eq : x = p ^ i * (x / p ^ i) + x % p ^ i := (Nat.div_add_mod x (p ^ i)).symm
  by_cases h0 : x % p ^ i = 0
  · have hy0 : y % p ^ i = 0 := by rw [hmod, h0]
    have hxq : 1 ≤ x / p ^ i := by
      rcases Nat.eq_zero_or_pos (x / p ^ i) with hz | hpos
      · rw [hz, mul_zero, h0] at hx_eq; omega
      · exact hpos
    have hL : y + p ^ i - 1 = p ^ i * (y / p ^ i) + (p ^ i - 1) := by
      rw [hy0, Nat.add_zero] at hy_eq; omega
    have hR : x - 1 = p ^ i * (x / p ^ i - 1) + (p ^ i - 1) := by
      rw [h0, Nat.add_zero] at hx_eq
      have hmul : p ^ i * (x / p ^ i - 1) = p ^ i * (x / p ^ i) - p ^ i := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : p ^ i ≤ p ^ i * (x / p ^ i) := by
        calc p ^ i = p ^ i * 1 := (mul_one _).symm
          _ ≤ p ^ i * (x / p ^ i) := Nat.mul_le_mul_left _ hxq
      omega
    rw [hL, hR, Nat.mul_add_mod, Nat.mul_add_mod]
  · have hpos : 1 ≤ x % p ^ i := Nat.pos_of_ne_zero h0
    have hL : y + p ^ i - 1 = p ^ i * (y / p ^ i + 1) + (x % p ^ i - 1) := by
      rw [hmod] at hy_eq
      have hmul : p ^ i * (y / p ^ i + 1) = p ^ i * (y / p ^ i) + p ^ i := by
        rw [mul_add, mul_one]
      omega
    have hR : x - 1 = p ^ i * (x / p ^ i) + (x % p ^ i - 1) := by omega
    rw [hL, hR, Nat.mul_add_mod, Nat.mul_add_mod]

private lemma borrow_of_mod_lt {n v p i k : ℕ} (hp : 0 < p) (hik : i ≤ k)
    (hv : v = 2 ^ n % p ^ k)
    (hlt : (v + p ^ i - 1) % p ^ i < n % p ^ i) :
    (2 ^ n - 1) % p ^ i < n % p ^ i := by
  have hx : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [hv, sub_one_mod_eq_of_mod_pow hx hp hik] at hlt
  exact hlt

private lemma borrow_of_powMod {n p i : ℕ} (hp : 0 < p) (hpi : 1 < p ^ i) (hn : n < 2 ^ 32)
    (hlt : (powMod 2 n (p ^ i) + p ^ i - 1) % p ^ i < n % p ^ i) :
    (2 ^ n - 1) % p ^ i < n % p ^ i :=
  borrow_of_mod_lt hp le_rfl (powMod_eq 2 n (p ^ i) hpi hn) hlt

private def hasTwoBorrows (n v p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, cnt => decide (2 ≤ cnt)
  | rem + 1, pk, cnt =>
    let pk' := pk * p
    let c' := if (v + pk' - 1) % pk' < n % pk' then cnt + 1 else cnt
    if 2 ≤ c' then true else hasTwoBorrows n v p rem pk' c'

private lemma hasTwoBorrows_sound (n v p k : ℕ) (hp : 0 < p) (hv : v = 2 ^ n % p ^ k) :
    ∀ rem idx cnt, idx + rem = k →
      (1 ≤ cnt → ∃ a, 1 ≤ a ∧ a ≤ idx ∧ (2 ^ n - 1) % p ^ a < n % p ^ a) →
      (2 ≤ cnt → ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ idx ∧
        (2 ^ n - 1) % p ^ a < n % p ^ a ∧ (2 ^ n - 1) % p ^ b < n % p ^ b) →
      hasTwoBorrows n v p rem (p ^ idx) cnt = true →
      ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ k ∧
        (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j
  | 0, idx, cnt, hsum, _, h2, hrun => by
    simp only [hasTwoBorrows, decide_eq_true_eq] at hrun
    obtain ⟨a, b, ha, hab, hb, hba, hbb⟩ := h2 hrun
    exact ⟨a, b, ha, hab, by omega, hba, hbb⟩
  | rem + 1, idx, cnt, hsum, h1, h2, hrun => by
    unfold hasTwoBorrows at hrun
    have hpk_eq : p ^ idx * p = p ^ (idx + 1) := by rw [pow_succ]
    simp only [hpk_eq] at hrun
    by_cases hhit : (v + p ^ (idx + 1) - 1) % p ^ (idx + 1) < n % p ^ (idx + 1)
    · have hb_new : (2 ^ n - 1) % p ^ (idx + 1) < n % p ^ (idx + 1) :=
        borrow_of_mod_lt hp (by omega) hv hhit
      simp only [hhit, ↓reduceIte] at hrun
      by_cases hc2 : 2 ≤ cnt + 1
      · by_cases hcnt2 : 2 ≤ cnt
        · obtain ⟨a, b, ha, hab, hb, hba, hbb⟩ := h2 hcnt2
          exact ⟨a, b, ha, hab, by omega, hba, hbb⟩
        · obtain ⟨a, ha, ha_le, hba⟩ := h1 (by omega)
          exact ⟨a, idx + 1, ha, by omega, by omega, hba, hb_new⟩
      · simp only [hc2, ↓reduceIte] at hrun
        refine hasTwoBorrows_sound n v p k hp hv rem (idx + 1) (cnt + 1) (by omega) ?_ ?_ hrun
        · intro _; exact ⟨idx + 1, by omega, le_rfl, hb_new⟩
        · intro hge; omega
    · simp only [hhit, ↓reduceIte] at hrun
      by_cases hc2 : 2 ≤ cnt
      · obtain ⟨a, b, ha, hab, hb, hba, hbb⟩ := h2 hc2
        exact ⟨a, b, ha, hab, by omega, hba, hbb⟩
      · simp only [hc2, ↓reduceIte] at hrun
        refine hasTwoBorrows_sound n v p k hp hv rem (idx + 1) cnt (by omega) ?_ ?_ hrun
        · intro hc1
          obtain ⟨a, ha, ha_le, hba⟩ := h1 hc1
          exact ⟨a, ha, by omega, hba⟩
        · intro hge; omega

private def bad3 (n v : ℕ) : Bool := hasTwoBorrows n v 3 7 1 0
private def bad5 (n v : ℕ) : Bool := hasTwoBorrows n v 5 4 1 0
private def bad7 (n v : ℕ) : Bool := hasTwoBorrows n v 7 4 1 0

private def bad2 (n v p : ℕ) : Bool :=
  let p2 := p * p
  decide ((v + p - 1) % p < n % p ∧ (v + p2 - 1) % p2 < n % p2)

private lemma badK_sound {n v p k : ℕ} (hp : 0 < p) (hv : v = 2 ^ n % p ^ k)
    (h : hasTwoBorrows n v p k 1 0 = true) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ k ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j := by
  have h1 : hasTwoBorrows n v p k (p ^ 0) 0 = true := by simpa using h
  exact hasTwoBorrows_sound n v p k hp hv k 0 0 (by omega)
    (fun h0 => absurd h0 (by omega))
    (fun h0 => absurd h0 (by omega)) h1

private lemma bad2_sound {n v p : ℕ} (hp : 0 < p) (hv : v = 2 ^ n % p ^ 2)
    (h : bad2 n v p = true) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 2 ∧
      (2 ^ n - 1) % p ^ i < n % p ^ i ∧ (2 ^ n - 1) % p ^ j < n % p ^ j := by
  unfold bad2 at h
  simp only [decide_eq_true_eq] at h
  have h1 : (2 ^ n - 1) % p ^ 1 < n % p ^ 1 :=
    borrow_of_mod_lt hp (by decide) hv (by simpa using h.1)
  have h2 : (2 ^ n - 1) % p ^ 2 < n % p ^ 2 :=
    borrow_of_mod_lt hp (by decide) hv (by simpa [sq] using h.2)
  exact ⟨1, 2, le_rfl, by decide, le_rfl, h1, h2⟩

-- Divide-and-conquer mask verifier (recursion depth <= 12)
private def checkMask (m M step : ℕ) (bad : ℕ → ℕ → Bool) (f : ℕ → ℕ) :
    ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | k, 1, p => !(m.testBit k) || bad (f k) p
  | k, n + 2, p =>
    let half := (n + 2) / 2
    checkMask m M step bad f k half p &&
    checkMask m M step bad f (k + half) (n + 2 - half) ((p * powMod step half M) % M)

private lemma checkMask_sound (m M step : ℕ) (hM : 1 < M) (bad : ℕ → ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n k p, n < 2 ^ 32 → p < M →
      checkMask m M step bad f k n p = true →
      ∀ j, j < n → m.testBit (k + j) = true →
        bad (f (k + j)) ((p * step ^ j) % M) = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k p hn hp hrun j hj hbit
    match n with
    | 0 => omega
    | 1 =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.add_zero, pow_zero, mul_one, Nat.mod_eq_of_lt hp]
      simp only [Nat.add_zero] at hbit
      unfold checkMask at hrun
      rw [hbit] at hrun
      simpa using hrun
    | n' + 2 =>
      unfold checkMask at hrun
      rw [Bool.and_eq_true] at hrun
      set half := (n' + 2) / 2
      have hhalf_lt : half < n' + 2 := by omega
      have hrem_lt : n' + 2 - half < n' + 2 := by omega
      by_cases hlt : j < half
      · exact ih half hhalf_lt k p (by omega) hp hrun.1 j hlt hbit
      · have hj' : j - half < n' + 2 - half := by omega
        have hk_eq : k + half + (j - half) = k + j := by omega
        have hres := ih (n' + 2 - half) hrem_lt (k + half) ((p * powMod step half M) % M)
          (by omega) (Nat.mod_lt _ (by omega)) hrun.2 (j - half) hj' (by rwa [hk_eq])
        rw [hk_eq] at hres
        have hpm : powMod step half M = step ^ half % M := powMod_eq step half M hM (by omega)
        rw [hpm] at hres
        have heq_mod : (p * (step ^ half % M) % M * step ^ (j - half)) % M =
            (p * step ^ j) % M := by
          have hj_eq : step ^ j = step ^ half * step ^ (j - half) := by
            rw [← pow_add, show half + (j - half) = j by omega]
          rw [hj_eq, ← mul_assoc]
          simp only [Nat.mul_mod, Nat.mod_mod]
        rwa [heq_mod] at hres

-- Exact precomputed tables for p = 3, 5, 7
private def nonbad3 : List ℕ :=
[
  1, 3, 7, 9, 11, 15, 19, 21, 27, 29, 31, 43, 45, 47, 51, 55, 57, 63,
  69, 81, 83, 85, 87, 91, 99, 101, 105, 115, 123, 127, 129, 135, 137, 139, 151, 153,
  163, 165, 171, 177, 189, 243, 245, 247, 249, 253, 255, 261, 263, 267, 271, 277, 279, 285,
  289, 291, 297, 299, 301, 313, 315, 331, 339, 343, 369, 379, 381, 405, 407, 409, 411, 429,
  439, 447, 451, 459, 487, 489, 495, 497, 501, 507, 513, 517, 529, 531, 549, 567, 573, 577,
  587, 625, 637, 639, 663, 729, 731, 733, 735, 739, 747, 749, 753, 757, 759, 763, 765, 771,
  783, 785, 787, 799, 801, 811, 817, 821, 825, 829, 837, 853, 855, 865, 867, 873, 891, 893,
  895, 897, 911, 915, 925, 937, 945, 961, 981, 987, 1003, 1017, 1027, 1035, 1063, 1071, 1107, 1111,
  1123, 1125, 1135, 1137, 1149, 1215, 1217, 1219, 1221, 1233, 1249, 1251, 1257, 1261, 1263, 1311, 1341, 1351,
  1377, 1383, 1459, 1461, 1467, 1469, 1473, 1477, 1479, 1485, 1487, 1501, 1503, 1509, 1515, 1539, 1543, 1545,
  1559, 1563, 1573, 1593, 1635, 1647, 1701, 1707, 1711, 1719, 1721, 1725, 1729, 1757, 1759, 1773, 1801, 1827,
  1863, 1867, 1869, 1897, 1917, 1953, 1959, 1975, 2035, 2083, 2187, 2189, 2191, 2193, 2197, 2199, 2203, 2205,
  2207, 2211, 2215, 2217, 2221, 2223, 2229, 2233, 2235, 2241, 2243, 2245, 2247, 2257, 2259, 2269, 2271, 2275,
  2279, 2283, 2287, 2295, 2311, 2313, 2323, 2325, 2331, 2349, 2351, 2353, 2355, 2359, 2369, 2373, 2383, 2391,
  2395, 2403, 2419, 2431, 2433, 2439, 2441, 2445, 2451, 2459, 2461, 2473, 2475, 2485, 2493, 2511, 2517, 2521,
  2529, 2531, 2565, 2569, 2581, 2583, 2593, 2595, 2607, 2619, 2673, 2675, 2677, 2679, 2691, 2697, 2701, 2707,
  2709, 2715, 2719, 2721, 2729, 2769, 2799, 2809, 2835, 2841, 2917, 2919, 2925, 2927, 2931, 2935, 2937, 2943,
  2945, 2959, 2961, 2963, 2967, 2973, 2979, 2997, 2999, 3001, 3003, 3017, 3021, 3031, 3045, 3051, 3067, 3069,
  3079, 3087, 3093, 3105, 3159, 3165, 3169, 3171, 3177, 3179, 3183, 3187, 3205, 3207, 3213, 3215, 3217, 3231,
  3259, 3285, 3321, 3325, 3327, 3355, 3363, 3375, 3403, 3405, 3411, 3413, 3417, 3423, 3433, 3445, 3483, 3489,
  3493, 3503, 3541, 3579, 3645, 3647, 3649, 3651, 3663, 3679, 3681, 3687, 3699, 3715, 3727, 3733, 3741, 3753,
  3769, 3771, 3781, 3783, 3789, 3807, 3809, 3813, 3831, 3853, 3897, 3903, 3933, 3951, 4023, 4039, 4041, 4051,
  4065, 4131, 4137, 4177, 4179, 4257
]

private def mask3 : ℕ := 0x7fffffffffffffefffffffffcffffedfffffffefde7f7ffffffff7fbfff6fffffbff7fa7fb3cfefbb7dfdf67f7c3fffffffdffffbffff7adffffbef699fff7ddfff2ffffbffdfff7e33fd4cb7fffffefb779fdbf7afc3fdb47e6533ffffffffedffef7ffeffffee59adf0ffffffdf7cf3ebfffceb7fbbcf9da67dfdd77af43fd9e7f7553cf0cb25121ffffffffffffdfffffdfffffff7f6ffffbfefff97fffdffefffbf3ffea75bffffff7dffffeffbd7e5ffdb3f3299fffffffff6fff7bfff7fffff2cfef87fffffffbe79f5ffff77ffddefdfdbfefeefbd7e1fecf3fbaade7c7d929d0ffffffff7ff3effffdeb7fbfcfada67ffdd77bfc3ff9efff5dfcf8cb35321ffffffbed9e7c65de9d0fb651f1944
private def mask5 : ℕ := 0x3fff6f5bdcf9bf7e7f37f37cffdfd7a1fddfdff795687e03fffde7781680a4af7f5b04e3386b561fcdfcdffff7f5fc7f77f7fde57f1f90fffff9df45a4292bdfd6d139ce1ad585f07e1386bde5481fddffff7b5fd7f53ffffe77f5ed4e4af7fdb54f7386b5f9fc5fcce1af7d5287f53f6bde5481280fffffddfd7b73d2bfff6d53dcf9ad7e7f17f33c6bdf56a1fd4fdaf795204e03debde5681280a08
private def mask7_0 : ℕ := 0x1fffffbfffffffffbffffffdbfffe7fffffffffff7ffffbffff89fffffffeffcefffffffe7fe57fb786ff3bfbbff7ebffddff77e1e5bfb2fff8fdffffff7ffcfcfd77fdbf127e7bfffddf9dbf3ffffc7fca9f6e0cf837f77fefd7ffbbf2a7c38b3f05f811ffffffffffffffffeffffe67fffffffbff3bfffffff9fff7fede1bffefffffdfaffff7ffdfcfd6fecbffe3f7fffffdfff3f3ffdff7fc49ffeffff7fe76fffffff1ff2b7db833e9dfddffbf5ffeefcabf0f2cfc17e447efffffbbf2a7c7cbbf8df813e1c1ffeffffffffffffffffffffd6fffbfffff7ebfffdfff7f3ffffb3fff8fdfffffffffcfffff7fdff137ffbfffdff9dbffffffcffcaff6f0cfa77f77fefd7ffbbf2afc3cb7f05ff71fbffffeeffb9f1f2effb7e24fcf57ffbbf3b7e7ebff8df953e1c19f00
private def mask7_1 : ℕ := 0x1fffffffefdffffeffffd7efdfff6ffffbffffbfbfffe9fbf5f99ff77efff7feefff2f7edbf7f2ef952f5ebfffffffdfbf5f9dff77af9b3fce8ffbf7efbf7f6ffb42f7ebb3176ee9ffe5fddffe56fdb2ecc1db285c897f7fff97bf7cbb3976ca17265d981fffeffffffefffff7efdfe77ffdfbffdfffbffdbdfbffdfcbbf74bd7affffffff7efd7e77fddebe6cfffa3fefdfbefdfdbfed4bdfaecc7dbba7ff97f77ff97bf6dfb3877ca17a25fffffedefdfaece5dbb85c997e647fdfbf7cbb3b7fca17b65d981a640fff7ffefff6f7efff7f3efdd3f5ebfffffffdfbfff9dfff7afdb3ffecffff7ffff7f6fffd2f7ebf33feefdffe5fddffe5efdb7efe1df285ebd7fffffb7bf7ebb39f6ee1f265f991ff7efdf7ecedff285ed9766269913ffcbfbbffcad7b65d983b650b910

private def restPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def restKilled (n : ℕ) : Bool :=
  restPrimes.any (fun p => bad2 n (powMod 2 n (p * p)) p)

private def survivors : List ℕ := [52935, 60675, 65133, 66015, 72375, 76965, 80955]

private def candOk (q r : ℕ) : Bool :=
  let n := 4374 * q + r
  if !(50300 < n && n ≤ 100600) then true
  else if !(n % 6 == 3 || (n % 6 == 1 && 2 ≤ n % 7)) then true
  else if mask5.testBit ((n % 2500) / 2) then true
  else if (if n % 3 == 0 then mask7_0.testBit ((n / 3) % 2401) else mask7_1.testBit ((n / 3) % 2401)) then true
  else if restKilled n then true
  else decide (n ∈ survivors)

-- Kernel verifications (modular periodic tables + 12 candidate chunks)
private theorem ord3 : 2 ^ 1458 % 2187 = 1 := by decide +kernel
private theorem ord5 : 2 ^ 500 % 625 = 1 := by decide +kernel
private theorem ord7 : 8 ^ 343 % 2401 = 1 := by decide +kernel

private theorem check_mask3_ok :
    checkMask mask3 2187 4 bad3 (fun k => 2 * k + 1) 0 2187 2 = true := by decide +kernel

private theorem check_mask5_ok :
    checkMask mask5 625 4 bad5 (fun k => 2 * k + 1) 0 1250 2 = true := by decide +kernel

private theorem check_mask7_0_ok :
    checkMask mask7_0 2401 8 bad7 (fun k => 3 * k) 0 2401 1 = true := by decide +kernel

private theorem check_mask7_1_ok :
    checkMask mask7_1 2401 8 bad7 (fun k => 3 * k + 1) 0 2401 2 = true := by decide +kernel

private theorem cover3_ok :
    nonbad3.foldl (fun m r => m ||| (1 <<< (r / 2))) mask3 = (1 <<< 2187) - 1 := by
  decide +kernel

private theorem nonbad3_odd : nonbad3.all (fun r => decide (r % 2 = 1)) = true := by
  decide +kernel

private theorem check_q11_ok : nonbad3.all (candOk 11) = true := by decide +kernel
private theorem check_q12_ok : nonbad3.all (candOk 12) = true := by decide +kernel
private theorem check_q13_ok : nonbad3.all (candOk 13) = true := by decide +kernel
private theorem check_q14_ok : nonbad3.all (candOk 14) = true := by decide +kernel
private theorem check_q15_ok : nonbad3.all (candOk 15) = true := by decide +kernel
private theorem check_q16_ok : nonbad3.all (candOk 16) = true := by decide +kernel
private theorem check_q17_ok : nonbad3.all (candOk 17) = true := by decide +kernel
private theorem check_q18_ok : nonbad3.all (candOk 18) = true := by decide +kernel
private theorem check_q19_ok : nonbad3.all (candOk 19) = true := by decide +kernel
private theorem check_q20_ok : nonbad3.all (candOk 20) = true := by decide +kernel
private theorem check_q21_ok : nonbad3.all (candOk 21) = true := by decide +kernel
private theorem check_q22_ok : nonbad3.all (candOk 22) = true := by decide +kernel

private lemma foldl_or_testBit (rs : List ℕ) :
    ∀ (m k : ℕ), (rs.foldl (fun acc r => acc ||| (1 <<< (r / 2))) m).testBit k = true →
      m.testBit k = true ∨ ∃ r ∈ rs, r / 2 = k := by
  induction rs with
  | nil => intro m k h; exact Or.inl h
  | cons r rs ih =>
    intro m k h
    rcases ih (m ||| (1 <<< (r / 2))) k h with h1 | ⟨r', hr', hk⟩
    · rw [Nat.testBit_or] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hm | hshift
      · exact Or.inl hm
      · right
        rw [Nat.testBit_shiftLeft] at hshift
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshift
        have : k - r / 2 = 0 := by
          have hb := hshift.2
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hb
          exact hb
        exact ⟨r, List.mem_cons_self .., by omega⟩
    · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', hk⟩

private lemma hasTwoBorrows_congr {r n v p : ℕ} :
    ∀ rem idx cnt,
      (∀ i, idx < i → i ≤ idx + rem → r % p ^ i = n % p ^ i) →
      hasTwoBorrows r v p rem (p ^ idx) cnt = hasTwoBorrows n v p rem (p ^ idx) cnt
  | 0, _, _, _ => rfl
  | rem + 1, idx, cnt, hmod => by
    unfold hasTwoBorrows
    have hpk_eq : p ^ idx * p = p ^ (idx + 1) := by rw [pow_succ]
    simp only [hpk_eq]
    have h1 : r % p ^ (idx + 1) = n % p ^ (idx + 1) := hmod (idx + 1) (by omega) (by omega)
    rw [h1]
    split_ifs <;> first
      | rfl
      | exact hasTwoBorrows_congr rem (idx + 1) _ (fun i hi1 hi2 => hmod i (by omega) (by omega))

private lemma bad3_of_mask3 {n : ℕ} (hodd : n % 2 = 1) (hbit : mask3.testBit ((n % 4374) / 2) = true) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 7 ∧
      (2 ^ n - 1) % 3 ^ i < n % 3 ^ i ∧ (2 ^ n - 1) % 3 ^ j < n % 3 ^ j := by
  set k := (n % 4374) / 2
  have hk_lt : k < 2187 := by omega
  have hrun := checkMask_sound mask3 2187 4 (by decide) bad3 (fun k => 2 * k + 1)
    2187 0 2 (by decide) (by decide) check_mask3_ok k hk_lt (by rw [Nat.zero_add]; exact hbit)
  simp only [Nat.zero_add] at hrun
  set r := 2 * k + 1
  have hr_eq : r = n % 4374 := by omega
  have hpow : (2 * 4 ^ k) % 2187 = 2 ^ r % 2187 := by
    have : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
      have : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [this, pow_succ']
    rw [this]
  have h2n : 2 ^ r % 2187 = 2 ^ n % 2187 := by
    rw [pow_mod_eq_of_ord (by decide : 1 < 2187) ord3,
        pow_mod_eq_of_ord (by decide : 1 < 2187) ord3 (n := n)]
    congr 2
    rw [hr_eq, Nat.mod_mod_of_dvd n (show 1458 ∣ 4374 by decide)]
  have hmod_n : ∀ i, 1 ≤ i → i ≤ 7 → r % 3 ^ i = n % 3 ^ i := by
    intro i _ hi
    have hd1 : 3 ^ i ∣ 2187 := by
      rw [show (2187 : ℕ) = 3 ^ 7 by decide]
      exact Nat.pow_dvd_pow 3 hi
    have hd2 : 3 ^ i ∣ 4374 := dvd_trans hd1 (by decide)
    rw [hr_eq, Nat.mod_mod_of_dvd n hd2]
  rw [hpow, h2n] at hrun
  unfold bad3 at hrun
  rw [← pow_zero 3, hasTwoBorrows_congr (n := n) 7 0 0 (fun i hi1 hi2 => hmod_n i (by omega) (by omega)), pow_zero] at hrun
  exact badK_sound (p := 3) (k := 7) (by decide) (by rfl : 2 ^ n % 2187 = 2 ^ n % 3 ^ 7) hrun

private lemma bad5_of_mask5 {n : ℕ} (hodd : n % 2 = 1) (hbit : mask5.testBit ((n % 2500) / 2) = true) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 4 ∧
      (2 ^ n - 1) % 5 ^ i < n % 5 ^ i ∧ (2 ^ n - 1) % 5 ^ j < n % 5 ^ j := by
  set k := (n % 2500) / 2
  have hk_lt : k < 1250 := by omega
  have hrun := checkMask_sound mask5 625 4 (by decide) bad5 (fun k => 2 * k + 1)
    1250 0 2 (by decide) (by decide) check_mask5_ok k hk_lt (by rw [Nat.zero_add]; exact hbit)
  simp only [Nat.zero_add] at hrun
  set r := 2 * k + 1
  have hr_eq : r = n % 2500 := by omega
  have hpow : (2 * 4 ^ k) % 625 = 2 ^ r % 625 := by
    have : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
      have : (4 : ℕ) ^ k = 2 ^ (2 * k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [this, pow_succ']
    rw [this]
  have h2n : 2 ^ r % 625 = 2 ^ n % 625 := by
    rw [pow_mod_eq_of_ord (by decide : 1 < 625) ord5,
        pow_mod_eq_of_ord (by decide : 1 < 625) ord5 (n := n)]
    congr 2
    rw [hr_eq, Nat.mod_mod_of_dvd n (show 500 ∣ 2500 by decide)]
  have hmod_n : ∀ i, 1 ≤ i → i ≤ 4 → r % 5 ^ i = n % 5 ^ i := by
    intro i _ hi
    have hd1 : 5 ^ i ∣ 625 := by
      rw [show (625 : ℕ) = 5 ^ 4 by decide]
      exact Nat.pow_dvd_pow 5 hi
    have hd2 : 5 ^ i ∣ 2500 := dvd_trans hd1 (by decide)
    rw [hr_eq, Nat.mod_mod_of_dvd n hd2]
  rw [hpow, h2n] at hrun
  unfold bad5 at hrun
  rw [← pow_zero 5, hasTwoBorrows_congr (n := n) 4 0 0 (fun i hi1 hi2 => hmod_n i (by omega) (by omega)), pow_zero] at hrun
  exact badK_sound (p := 5) (k := 4) (by decide) (by rfl : 2 ^ n % 625 = 2 ^ n % 5 ^ 4) hrun

private lemma pow8_mod_of_ord {q : ℕ} : 8 ^ q % 2401 = 8 ^ (q % 343) % 2401 := by
  have h1 : 8 ^ q = (8 ^ 343) ^ (q / 343) * 8 ^ (q % 343) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h1, Nat.mul_mod, Nat.pow_mod (8 ^ 343) (q / 343) 2401, ord7, one_pow,
      Nat.mod_eq_of_lt (by decide : 1 < 2401), one_mul, Nat.mod_mod]

private lemma bad7_0_of_mask {n : ℕ} (h3 : n % 3 = 0)
    (hbit : mask7_0.testBit ((n / 3) % 2401) = true) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 4 ∧
      (2 ^ n - 1) % 7 ^ i < n % 7 ^ i ∧ (2 ^ n - 1) % 7 ^ j < n % 7 ^ j := by
  set k := (n / 3) % 2401
  have hk_lt : k < 2401 := Nat.mod_lt _ (by decide)
  have hrun := checkMask_sound mask7_0 2401 8 (by decide) bad7 (fun k => 3 * k)
    2401 0 1 (by decide) (by decide) check_mask7_0_ok k hk_lt (by rw [Nat.zero_add]; exact hbit)
  simp only [Nat.zero_add, one_mul] at hrun
  set r := 3 * k
  have h2n : 8 ^ k % 2401 = 2 ^ n % 2401 := by
    have hn_eq : n = 3 * (n / 3) := by omega
    rw [hn_eq, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide,
        pow8_mod_of_ord (q := k), pow8_mod_of_ord (q := n / 3)]
    congr 2
    exact Nat.mod_mod_of_dvd (n / 3) (by decide)
  have hmod_n : ∀ i, 1 ≤ i → i ≤ 4 → r % 7 ^ i = n % 7 ^ i := by
    intro i _ hi
    have hd : 7 ^ i ∣ 2401 := by
      rw [show (2401 : ℕ) = 7 ^ 4 by decide]
      exact Nat.pow_dvd_pow 7 hi
    have hn_eq : n = 3 * (n / 3) := by omega
    calc r % 7 ^ i = (3 * ((n / 3) % 2401)) % 7 ^ i := rfl
      _ = (3 * ((n / 3) % 2401 % 7 ^ i)) % 7 ^ i := by rw [Nat.mul_mod, Nat.mul_mod 3]; simp
      _ = (3 * ((n / 3) % 7 ^ i)) % 7 ^ i := by rw [Nat.mod_mod_of_dvd (n / 3) hd]
      _ = (3 * (n / 3)) % 7 ^ i := by rw [Nat.mul_mod, Nat.mul_mod 3]; simp
      _ = n % 7 ^ i := by rw [← hn_eq]
  rw [h2n] at hrun
  unfold bad7 at hrun
  rw [← pow_zero 7, hasTwoBorrows_congr (n := n) 4 0 0 (fun i hi1 hi2 => hmod_n i (by omega) (by omega)), pow_zero] at hrun
  exact badK_sound (p := 7) (k := 4) (by decide) (by rfl : 2 ^ n % 2401 = 2 ^ n % 7 ^ 4) hrun

private lemma bad7_1_of_mask {n : ℕ} (h3 : n % 3 = 1)
    (hbit : mask7_1.testBit ((n / 3) % 2401) = true) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 4 ∧
      (2 ^ n - 1) % 7 ^ i < n % 7 ^ i ∧ (2 ^ n - 1) % 7 ^ j < n % 7 ^ j := by
  set k := (n / 3) % 2401
  have hk_lt : k < 2401 := Nat.mod_lt _ (by decide)
  have hrun := checkMask_sound mask7_1 2401 8 (by decide) bad7 (fun k => 3 * k + 1)
    2401 0 2 (by decide) (by decide) check_mask7_1_ok k hk_lt (by rw [Nat.zero_add]; exact hbit)
  simp only [Nat.zero_add] at hrun
  set r := 3 * k + 1
  have h2n : (2 * 8 ^ k) % 2401 = 2 ^ n % 2401 := by
    have hn_eq : n = 3 * (n / 3) + 1 := by omega
    rw [hn_eq, pow_succ', pow_mul, show (2 : ℕ) ^ 3 = 8 by decide,
        Nat.mul_mod 2 (8 ^ (n / 3)), pow8_mod_of_ord (q := n / 3), ← Nat.mul_mod,
        Nat.mul_mod 2 (8 ^ k), pow8_mod_of_ord (q := k), ← Nat.mul_mod]
    congr 2
    rw [show k % 343 = (n / 3) % 343 from Nat.mod_mod_of_dvd (n / 3) (by decide)]
  have hmod_n : ∀ i, 1 ≤ i → i ≤ 4 → r % 7 ^ i = n % 7 ^ i := by
    intro i _ hi
    have hd : 7 ^ i ∣ 2401 := by
      rw [show (2401 : ℕ) = 7 ^ 4 by decide]
      exact Nat.pow_dvd_pow 7 hi
    have hn_eq : n = 3 * (n / 3) + 1 := by omega
    calc r % 7 ^ i = (3 * ((n / 3) % 2401) + 1) % 7 ^ i := rfl
      _ = ((3 * ((n / 3) % 2401)) % 7 ^ i + 1) % 7 ^ i := by rw [Nat.add_mod, Nat.add_mod]; simp
      _ = ((3 * (n / 3)) % 7 ^ i + 1) % 7 ^ i := by
          have hm : (3 * ((n / 3) % 2401)) % 7 ^ i = (3 * (n / 3)) % 7 ^ i := by
            rw [Nat.mul_mod, Nat.mod_mod_of_dvd (n / 3) hd, ← Nat.mul_mod]
          rw [hm]
      _ = (3 * (n / 3) + 1) % 7 ^ i := by rw [Nat.add_mod, Nat.add_mod]; simp
      _ = n % 7 ^ i := by rw [← hn_eq]
  rw [h2n] at hrun
  unfold bad7 at hrun
  rw [← pow_zero 7, hasTwoBorrows_congr (n := n) 4 0 0 (fun i hi1 hi2 => hmod_n i (by omega) (by omega)), pow_zero] at hrun
  exact badK_sound (p := 7) (k := 4) (by decide) (by rfl : 2 ^ n % 2401 = 2 ^ n % 7 ^ 4) hrun

private lemma bad_of_restKilled {n : ℕ} (hn : n < 2 ^ 32) (h : restKilled n = true) :
    ∃ pk ∈ ([(3, 7), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2)] : List (ℕ × ℕ)),
      ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ pk.2 ∧
        (2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j := by
  unfold restKilled at h
  obtain ⟨p, hp_mem, hbad⟩ := List.any_eq_true.mp h
  have hp_pos : 0 < p := by
    have : ∀ q ∈ restPrimes, 0 < q := by decide
    exact this p hp_mem
  have hp_gt1 : 1 < p ^ 2 := by
    have : ∀ q ∈ restPrimes, 1 < q ^ 2 := by decide
    exact this p hp_mem
  have hp_in : (p, 2) ∈ ([(3, 7), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2)] : List (ℕ × ℕ)) := by
    have : ∀ q ∈ restPrimes, (q, 2) ∈ ([(3, 7), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2)] : List (ℕ × ℕ)) := by decide
    exact this p hp_mem
  have hv : powMod 2 n (p * p) = 2 ^ n % p ^ 2 := by
    rw [← sq]; exact powMod_eq 2 n (p ^ 2) hp_gt1 hn
  exact ⟨(p, 2), hp_in, bad2_sound hp_pos hv hbad⟩

private lemma mod4374_mem_nonbad3 {n : ℕ} (hodd : n % 2 = 1)
    (hlow : ∀ pk ∈ ([(3, 7), (5, 4), (7, 4), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2)] : List (ℕ × ℕ)),
      ∀ i j, 1 ≤ i → i < j → j ≤ pk.2 →
        ¬ ((2 ^ n - 1) % pk.1 ^ i < n % pk.1 ^ i ∧ (2 ^ n - 1) % pk.1 ^ j < n % pk.1 ^ j)) :
    n % 4374 ∈ nonbad3 := by
  set k := (n % 4374) / 2
  have hk_lt : k < 2187 := by omega
  have hfull : ((1 <<< 2187) - 1).testBit k = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hk_lt
  rw [← cover3_ok] at hfull
  rcases foldl_or_testBit nonbad3 mask3 k hfull with hm | ⟨r, hr, hk_eq⟩
  · obtain ⟨i, j, hi, hij, hj, hbi, hbj⟩ := bad3_of_mask3 hodd hm
    exact absurd ⟨hbi, hbj⟩ (hlow (3, 7) (by decide) i j hi hij hj)
  · have hr_odd : r % 2 = 1 := of_decide_eq_true (List.all_eq_true.mp nonbad3_odd r hr)
    have hr_eq : n % 4374 = r := by omega
    rwa [hr_eq]

private lemma candOk_of_range {q r : ℕ} (hq1 : 11 ≤ q) (hq2 : q ≤ 22) (hr : r ∈ nonbad3) :
    candOk q r = true := by
  by_cases hq11 : q = 11
  · subst hq11; exact List.all_eq_true.mp check_q11_ok r hr
  by_cases hq12 : q = 12
  · subst hq12; exact List.all_eq_true.mp check_q12_ok r hr
  by_cases hq13 : q = 13
  · subst hq13; exact List.all_eq_true.mp check_q13_ok r hr
  by_cases hq14 : q = 14
  · subst hq14; exact List.all_eq_true.mp check_q14_ok r hr
  by_cases hq15 : q = 15
  · subst hq15; exact List.all_eq_true.mp check_q15_ok r hr
  by_cases hq16 : q = 16
  · subst hq16; exact List.all_eq_true.mp check_q16_ok r hr
  by_cases hq17 : q = 17
  · subst hq17; exact List.all_eq_true.mp check_q17_ok r hr
  by_cases hq18 : q = 18
  · subst hq18; exact List.all_eq_true.mp check_q18_ok r hr
  by_cases hq19 : q = 19
  · subst hq19; exact List.all_eq_true.mp check_q19_ok r hr
  by_cases hq20 : q = 20
  · subst hq20; exact List.all_eq_true.mp check_q20_ok r hr
  by_cases hq21 : q = 21
  · subst hq21; exact List.all_eq_true.mp check_q21_ok r hr
  by_cases hq22 : q = 22
  · subst hq22; exact List.all_eq_true.mp check_q22_ok r hr
  omega

private lemma kill_7_of_powMod {n j : ℕ} (hj1 : 1 ≤ j) (hj_ne : j ≠ (if 3 ∣ n then padicValNat 7 n + 1 else 1))
    (hn : n < 2 ^ 32) (hpow : (powMod 2 n (7 ^ j) + 7 ^ j - 1) % 7 ^ j < n % 7 ^ j) :
    ∃ j' : ℕ, 1 ≤ j' ∧ j' ≠ (if 3 ∣ n then padicValNat 7 n + 1 else 1) ∧
      (2 ^ n - 1) % 7 ^ j' < n % 7 ^ j' := by
  have hpi : 1 < 7 ^ j := one_lt_pow₀ (by decide) (by omega)
  exact ⟨j, hj1, hj_ne, borrow_of_powMod (by decide) hpi hn hpow⟩

private lemma hit_52935 : (powMod 2 52935 (7 ^ 6) + 7 ^ 6 - 1) % 7 ^ 6 < 52935 % 7 ^ 6 := by decide +kernel
private lemma hit_60675 : (powMod 2 60675 (7 ^ 5) + 7 ^ 5 - 1) % 7 ^ 5 < 60675 % 7 ^ 5 := by decide +kernel
private lemma hit_65133 : (powMod 2 65133 (7 ^ 5) + 7 ^ 5 - 1) % 7 ^ 5 < 65133 % 7 ^ 5 := by decide +kernel
private lemma hit_66015 : (powMod 2 66015 (7 ^ 5) + 7 ^ 5 - 1) % 7 ^ 5 < 66015 % 7 ^ 5 := by decide +kernel
private lemma hit_72375 : (powMod 2 72375 (7 ^ 5) + 7 ^ 5 - 1) % 7 ^ 5 < 72375 % 7 ^ 5 := by decide +kernel
private lemma hit_80955 : (powMod 2 80955 (7 ^ 5) + 7 ^ 5 - 1) % 7 ^ 5 < 80955 % 7 ^ 5 := by decide +kernel
private lemma hit_76965_1 : (powMod 2 76965 (13 ^ 1) + 13 ^ 1 - 1) % 13 ^ 1 < 76965 % 13 ^ 1 := by decide +kernel
private lemma hit_76965_4 : (powMod 2 76965 (13 ^ 4) + 13 ^ 4 - 1) % 13 ^ 4 < 76965 % 13 ^ 4 := by decide +kernel

private lemma v7_80955 : padicValNat 7 80955 = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [show (80955 : ℕ) = 7 * 11565 by decide]
  rw [padicValNat.mul (by decide) (by decide), padicValNat.self (by decide : 1 < 7),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 11565)]

theorem OMA.solution : OMA.R_oeis_a245569_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hres _ _ _ _ hlow
  have hodd : n % 2 = 1 := by
    rcases hres with h | ⟨h, _⟩ <;> omega
  have hr_mem : n % 4374 ∈ nonbad3 := mod4374_mem_nonbad3 hodd hlow
  have hq1 : 11 ≤ n / 4374 := by omega
  have hq2 : n / 4374 ≤ 22 := by omega
  have hok := candOk_of_range hq1 hq2 hr_mem
  unfold candOk at hok
  have hne : 4374 * (n / 4374) + n % 4374 = n := Nat.div_add_mod n 4374
  simp only [hne] at hok
  have hrange_b : (decide (50300 < n) && decide (n ≤ 100600)) = true := by
    simp [hlo, hhi]
  have hres_b : (n % 6 == 3 || (n % 6 == 1 && decide (2 ≤ n % 7))) = true := by
    rcases hres with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
  simp only [hrange_b, Bool.not_true] at hok
  by_cases h5 : mask5.testBit ((n % 2500) / 2) = true
  · obtain ⟨i, j, hi, hij, hj, hbi, hbj⟩ := bad5_of_mask5 hodd h5
    exact absurd ⟨hbi, hbj⟩ (hlow (5, 4) (by decide) i j hi hij hj)
  · simp only [show (n % 6 == 3 || (n % 6 == 1 && decide (2 ≤ n % 7))) = true from hres_b,
      Bool.not_true,
      show mask5.testBit ((n % 2500) / 2) = false by cases hb : mask5.testBit ((n % 2500) / 2) <;> simp_all] at hok
    have h7false : (if n % 3 == 0 then mask7_0.testBit ((n / 3) % 2401) else mask7_1.testBit ((n / 3) % 2401)) = false := by
      by_cases h3 : n % 3 = 0
      · simp only [h3, beq_self_eq_true, ↓reduceIte]
        cases hb : mask7_0.testBit ((n / 3) % 2401) with
        | false => rfl
        | true =>
          obtain ⟨i, j, hi, hij, hj, hbi, hbj⟩ := bad7_0_of_mask h3 hb
          exact absurd ⟨hbi, hbj⟩ (hlow (7, 4) (by decide) i j hi hij hj)
      · have h31 : n % 3 = 1 := by rcases hres with h | ⟨h, _⟩ <;> omega
        simp only [show (n % 3 == 0) = false by simp [h31]]
        cases hb : mask7_1.testBit ((n / 3) % 2401) with
        | false => rfl
        | true =>
          obtain ⟨i, j, hi, hij, hj, hbi, hbj⟩ := bad7_1_of_mask h31 hb
          exact absurd ⟨hbi, hbj⟩ (hlow (7, 4) (by decide) i j hi hij hj)
    simp only [h7false, Bool.false_eq_true, ↓reduceIte] at hok
    have hrestfalse : restKilled n = false := by
      cases hb : restKilled n with
      | false => rfl
      | true =>
        obtain ⟨pk, hpk, i, j, hi, hij, hj, hbi, hbj⟩ := bad_of_restKilled (by omega) hb
        exact absurd ⟨hbi, hbj⟩ (hlow pk hpk i j hi hij hj)
    simp only [hrestfalse, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hok
    rcases hok with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left
      have hv0 : padicValNat 7 52935 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact kill_7_of_powMod (j := 6) (by decide) (by simp [hv0]) (by decide) hit_52935
    · left
      have hv0 : padicValNat 7 60675 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact kill_7_of_powMod (j := 5) (by decide) (by simp [hv0]) (by decide) hit_60675
    · left
      have hv0 : padicValNat 7 65133 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact kill_7_of_powMod (j := 5) (by decide) (by simp [hv0]) (by decide) hit_65133
    · left
      have hv0 : padicValNat 7 66015 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact kill_7_of_powMod (j := 5) (by decide) (by simp [hv0]) (by decide) hit_66015
    · left
      have hv0 : padicValNat 7 72375 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact kill_7_of_powMod (j := 5) (by decide) (by simp [hv0]) (by decide) hit_72375
    · right
      exact ⟨13, 1, 4, by decide, by decide, by decide,
        borrow_of_powMod (p := 13) (i := 1) (by decide) (by decide) (by decide) hit_76965_1,
        borrow_of_powMod (p := 13) (i := 4) (by decide) (by decide) (by decide) hit_76965_4⟩
    · left
      exact kill_7_of_powMod (j := 5) (by decide) (by simp [v7_80955]) (by decide) hit_80955
