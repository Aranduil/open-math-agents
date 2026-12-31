import OMAReductions.R_oeis_a211200_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: OEIS A211200, formalized by @max-otc. Harmonic comparison in R1 by @tarnhold.
-- Related lower bands by @tarnhold, @Pampasgras, @survexman, @justinehler and @Cameron-Lyons.

/-!
Compare against a prime POWER. For n > 5003, choose b so that
5003^b < n ≤ (5003^2)^b. A single list of primes in [5003, 5003^2)
with gaps of at most 1% then supplies m = q^b < n with n/m ≤ 1.01^b.
This covers arbitrarily large exponents with the same small certificate.

The harmonic increment is at most b/100, while H(m) ≥ 8b. Thus
log H(n) / log H(m) ≤ 1601/1600. Both H(n)/n and exp(H(n))/n decrease.
Since σ(m)/m ≤ 5001/5000 and (1601/1600)(5001/5000) < 1201/1200,
an index with σ(n)/n ≥ 1201/1200 cannot be a record.
-/

namespace OMA.P_oeis_a211200_R1_H1_R1_H2_R1_H2_R1_H1

-- Evaluate 5000! in blocks to keep kernel stack use small.
private def blocks : ℕ → ℕ
  | 0 => 1
  | k+1 => blocks k * (50*k+1).ascFactorial 50

private theorem blocks_eq (k : ℕ) : blocks k = (50*k).factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blocks, ih, Nat.factorial_mul_ascFactorial, Nat.mul_succ]

private def gaps : ℕ → List ℕ → Bool
  | r, [] => decide (100 * (5003^2) ≤ 101*r)
  | r, s :: ss => decide (r < s) && decide (s ≤ 5000^2) &&
      decide (100*s ≤ 101*r) && gaps s ss

set_option maxRecDepth 5000 in
private def grid : List ℕ := [
    5051, 5101, 5147, 5197, 5237, 5281, 5333, 5381, 5431, 5483,
    5531, 5581, 5623, 5669, 5717, 5749, 5801, 5857, 5903, 5953,
    6011, 6067, 6121, 6173, 6229, 6287, 6343, 6397, 6451, 6491,
    6553, 6607, 6673, 6737, 6803, 6871, 6917, 6983, 7043, 7109,
    7177, 7247, 7309, 7369, 7433, 7507, 7577, 7649, 7723, 7793,
    7867, 7937, 8011, 8089, 8167, 8243, 8317, 8389, 8467, 8543,
    8627, 8713, 8783, 8867, 8951, 9029, 9109, 9199, 9283, 9371,
    9463, 9551, 9643, 9739, 9833, 9931, 10009, 10103, 10193, 10289,
    10391, 10487, 10589, 10691, 10789, 10891, 10993, 11093, 11197, 11299,
    11411, 11519, 11633, 11743, 11839, 11953, 12071, 12163, 12281, 12401,
    12517, 12641, 12763, 12889, 13009, 13127, 13249, 13381, 13513, 13633,
    13763, 13883, 14011, 14149, 14281, 14423, 14563, 14699, 14843, 14983,
    15131, 15277, 15427, 15581, 15733, 15889, 16033, 16193, 16349, 16493,
    16657, 16823, 16987, 17137, 17299, 17471, 17627, 17791, 17959, 18133,
    18313, 18493, 18671, 18839, 19013, 19183, 19373, 19559, 19753, 19949,
    20147, 20347, 20549, 20753, 20959, 21163, 21347, 21559, 21773, 21977,
    22193, 22409, 22621, 22817, 23041, 23269, 23497, 23719, 23929, 24151,
    24391, 24631, 24877, 25121, 25367, 25609, 25849, 26107, 26357, 26597,
    26861, 27127, 27397, 27653, 27919, 28183, 28463, 28729, 29009, 29297,
    29587, 29881, 30169, 30469, 30773, 31079, 31387, 31699, 32009, 32327,
    32647, 32971, 33289, 33619, 33941, 34273, 34613, 34949, 35291, 35617,
    35969, 36319, 36677, 37039, 37409, 37783, 38153, 38501, 38873, 39251,
    39631, 40013, 40387, 40787, 41189, 41597, 41999, 42409, 42829, 43237,
    43669, 44101, 44537, 44971, 45413, 45863, 46309, 46771, 47237, 47701,
    48163, 48623, 49109, 49597, 50087, 50587, 51071, 51581, 52081, 52583,
    53101, 53629, 54163, 54679, 55219, 55763, 56311, 56873, 57427, 57991,
    58567, 59149, 59729, 60317, 60919, 61519, 62131, 62743, 63367, 63997,
    64633, 65269, 65921, 66571, 67231, 67901, 68567, 69247, 69931, 70627,
    71333, 72043, 72763, 73483, 74209, 74941, 75689, 76441, 77201, 77969,
    78737, 79493, 80287, 81083, 81883, 82699, 83497, 84319, 85159, 85999,
    86857, 87721, 88591, 89459, 90353, 91253, 92153, 93059, 93983, 94907,
    95819, 96769, 97729, 98689, 99667, 100649, 101653, 102667, 103687, 104723,
    105769, 106823, 107881, 108959, 110039, 111127, 112237, 113359, 114487, 115631,
    116747, 117911, 119089, 120277, 121469, 122663, 123887, 125119, 126359, 127609,
    128879, 130147, 131447, 132761, 134087, 135427, 136777, 138143, 139511, 140897,
    142297, 143719, 145139, 146581, 148021, 149497, 150991, 152461, 153953, 155473,
    157019, 158581, 160163, 161761, 163367, 164999, 166643, 168293, 169957, 171653,
    173359, 175081, 176819, 178571, 180347, 182141, 183959, 185797, 187651, 189523,
    191413, 193327, 195259, 197207, 199153, 201139, 203141, 205171, 207199, 209269,
    211349, 213461, 215587, 217739, 219911, 222109, 224327, 226553, 228799, 231079,
    233371, 235699, 238039, 240379, 242779, 245183, 247633, 250109, 252607, 255133,
    257671, 260231, 262819, 265427, 268069, 270749, 273433, 276151, 278911, 281683,
    284489, 287333, 290201, 293099, 296027, 298943, 301927, 304943, 307969, 311041,
    314137, 317269, 320431, 323623, 326831, 330097, 333397, 336727, 340079, 343433,
    346867, 350293, 353783, 357319, 360869, 364471, 368111, 371779, 375481, 379207,
    382999, 386809, 390673, 394579, 398509, 402487, 406507, 410561, 414653, 418799,
    422969, 427181, 431449, 435763, 440101, 444487, 448927, 453379, 457903, 462481,
    467101, 471769, 476479, 481231, 486043, 490891, 495799, 500741, 505727, 510773,
    515873, 521023, 526231, 531481, 536791, 542153, 547567, 553037, 558563, 564133,
    569773, 575441, 581183, 586981, 592849, 598777, 604759, 610801, 616909, 623071,
    629281, 635567, 641909, 648317, 654799, 661343, 667949, 674603, 681341, 688147,
    695021, 701969, 708979, 716063, 723221, 730451, 737753, 745117, 752527, 760043,
    767633, 775309, 783043, 790871, 798773, 806737, 814799, 822907, 831109, 839413,
    847789, 856249, 864811, 873437, 882169, 890969, 899863, 908861, 917927, 927097,
    936361, 945701, 955153, 964703, 974329, 984059, 993893, 1003819, 1013851, 1023977,
    1034207, 1044529, 1054957, 1065503, 1076143, 1086901, 1097743, 1108717, 1119799, 1130981,
    1142287, 1153687, 1165223, 1176871, 1188637, 1200509, 1212487, 1224599, 1236827, 1249187,
    1261649, 1274249, 1286983, 1299841, 1312823, 1325941, 1339199, 1352557, 1366031, 1379681,
    1393471, 1407397, 1421461, 1435669, 1450021, 1464503, 1479139, 1493929, 1508867, 1523953,
    1539149, 1554529, 1570073, 1585769, 1601623, 1617619, 1633789, 1650109, 1666607, 1683271,
    1700099, 1717099, 1734247, 1751587, 1769101, 1786787, 1804643, 1822673, 1840877, 1859281,
    1877873, 1896647, 1915609, 1934761, 1954097, 1973633, 1993367, 2013299, 2033429, 2053757,
    2074279, 2095021, 2115961, 2137117, 2158483, 2180051, 2201839, 2223857, 2246077, 2268517,
    2291197, 2314097, 2337233, 2360597, 2384197, 2408011, 2432077, 2456383, 2480927, 2505707,
    2530751, 2556041, 2581597, 2607403, 2633473, 2659801, 2686393, 2713253, 2740379, 2767771,
    2795437, 2823389, 2851621, 2880131, 2908931, 2938009, 2967389, 2997031, 3027001, 3057253,
    3087811, 3118673, 3149851, 3181349, 3213151, 3245267, 3277699, 3310469, 3343559, 3376993,
    3410753, 3444851, 3479249, 3514013, 3549137, 3584617, 3620443, 3656641, 3693203, 3730093,
    3767389, 3805057, 3843107, 3881509, 3920311, 3959507, 3999067, 4039051, 4079431, 4120223,
    4161419, 4203019, 4245029, 4287473, 4330343, 4373623, 4417351, 4461493, 4506053, 4551103,
    4596607, 4642549, 4688951, 4735823, 4783169, 4830967, 4879267, 4928029, 4977263, 5027023,
    5077283, 5128037, 5179303, 5231089, 5283389, 5336209, 5389543, 5443429, 5497861, 5552819,
    5608331, 5664401, 5721041, 5778251, 5836027, 5894377, 5953319, 6012847, 6072973, 6133669,
    6195001, 6256951, 6319513, 6382699, 6446513, 6510967, 6576067, 6641827, 6708227, 6775273,
    6843019, 6911447, 6980551, 7050353, 7120847, 7192043, 7263959, 7336577, 7409921, 7484011,
    7558843, 7634387, 7710719, 7787803, 7865657, 7944301, 8023739, 8103971, 8184977, 8266807,
    8349433, 8432923, 8517233, 8602397, 8688409, 8775287, 8863037, 8951659, 9041173, 9131579,
    9222887, 9315109, 9408257, 9502333, 9597349, 9693317, 9790229, 9888127, 9987001, 10086871,
    10187711, 10289563, 10392427, 10496351, 10601309, 10707299, 10814359, 10922501, 11031719, 11142029,
    11253449, 11365961, 11479619, 11594411, 11710339, 11827433, 11945707, 12065153, 12185779, 12307627,
    12430703, 12554981, 12680513, 12807317, 12935369, 13064719, 13195363, 13327297, 13460527, 13595129,
    13731071, 13868369, 14007011, 14147069, 14288539, 14431421, 14575727, 14721479, 14868671, 15017351,
    15167513, 15319181, 15472367, 15627089, 15783353, 15941179, 16100561, 16261561, 16424171, 16588409,
    16754293, 16921823, 17091037, 17261939, 17434541, 17608867, 17784947, 17962759, 18142381, 18323797,
    18507011, 18692059, 18878939, 19067723, 19258357, 19450931, 19645433, 19841869, 20040259, 20240653,
    20443039, 20647453, 20853923, 21062453, 21273073, 21485803, 21700649, 21917639, 22136801, 22358153,
    22581707, 22807471, 23035517, 23265871, 23498513, 23733497, 23970827, 24210497, 24452599, 24697097,
    24944063]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1200000 in
private theorem ready : gaps 5003 grid = true ∧
    (5003 :: grid).prod.Coprime (Nat.factorial 5000) := by
  constructor
  · rfl
  · rw [show Nat.factorial 5000 = blocks 100 from (blocks_eq 100).symm]
    show Nat.gcd _ _ = 1
    rfl

private lemma grid_prime {r : ℕ} (h : 5003 ≤ r) (hu : r ≤ 5000^2)
    (hc : r.Coprime (Nat.factorial 5000)) : r.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < r) hn
  have hl : r.minFac ≤ 5000 := by nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd r) (Nat.dvd_factorial (Nat.minFac_pos r) hl)
  rw [hc.gcd_eq_one] at hd
  exact (Nat.minFac_prime (by omega : r ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)

-- Consecutive powers inherit a multiplicative gap, including the final interval.
private lemma cover {n b : ℕ} (hn : n ≤ (5003^2)^b) (rs : List ℕ) (r : ℕ)
    (hr : 5003 ≤ r) (hu : r ≤ 5000^2) (lo : r^b < n)
    (hc : (r :: rs).prod.Coprime (Nat.factorial 5000)) (hg : gaps r rs = true) :
    ∃ q : ℕ, q.Prime ∧ 5003 ≤ q ∧ q^b < n ∧ 100^b * n ≤ (101*q)^b := by
  induction rs generalizing r with
  | nil =>
    rw [gaps, decide_eq_true_eq] at hg
    refine ⟨r, grid_prime hr hu (by simpa using hc), hr, lo, ?_⟩
    exact (Nat.mul_le_mul_left (100^b) hn).trans (by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hg _)
  | cons s ss ih =>
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨hrs, hs⟩, hgap⟩, hnext⟩ := hg
    rw [List.prod_cons, Nat.coprime_mul_iff_left] at hc
    rcases lt_or_ge (s^b) n with h | h
    · exact ih s (by omega) hs h hc.2 hnext
    refine ⟨r, grid_prime hr hu hc.1, hr, lo, ?_⟩
    exact (Nat.mul_le_mul_left (100^b) h).trans (by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hgap _)

private lemma comparison_power {n : ℕ} (hn : 5003 < n) :
    ∃ b q : ℕ, 0 < b ∧ q.Prime ∧ 5003 ≤ q ∧ q^b < n ∧ 100^b * n ≤ (101*q)^b := by
  let b := Nat.log 5003 (n-1)
  have hb : 0 < b := Nat.log_pos (by norm_num) (by omega)
  have h1 : 5003^b < n := by
    have h : 5003^b ≤ n-1 := Nat.pow_log_le_self _ (by omega)
    omega
  have h2 : n ≤ (5003^2)^b := by
    rw [← pow_mul]
    have h : n-1 < 5003^(b+1) := Nat.lt_pow_succ_log_self (by norm_num) (n-1)
    exact (show n ≤ 5003^(b+1) by omega).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact ⟨b, (cover h2 grid 5003 le_rfl (by norm_num) h1 ready.2 ready.1).imp
    (fun _ h => ⟨hb, h⟩)⟩

open OMA.S_oeis_a211200
open ArithmeticFunction

private lemma small_sigma {q : ℕ} (hq : q.Prime) (hl : 5003 ≤ q) (b : ℕ) :
    5000 * (sigma 1 (q^b) : ℝ) ≤ 5001 * ((q^b : ℕ) : ℝ) := by
  have h : (sigma 1 (q^b) : ℝ) * ((q:ℝ) - 1) = (q:ℝ)^b * q - 1 := by
    rw [sigma_one_apply_prime_pow hq, Nat.cast_sum]
    simp only [Nat.cast_pow]
    rw [geom_sum_mul, pow_succ]
  have hl' : (5003:ℝ) ≤ q := by exact_mod_cast hl
  rw [Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < q - (1:ℝ) by linarith)
  rw [mul_assoc, h]
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) q) b)
    (show (0:ℝ) ≤ q - (5001:ℝ) by linarith)]

private lemma large_sigma {p a : ℕ} (hp : p.Prime) (hu : p ≤ 1200) (ha : 2 ≤ a) :
    1201 * ((p^a : ℕ) : ℝ) ≤ 1200 * (sigma 1 (p^a) : ℝ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hh : p ^ t + p ^ (t+1) ≤ sigma 1 (p^(t+1)) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ]
    omega
  have hh' : p ^ (t+1) ≤ 1200 * p ^ t := by
    rw [pow_succ, mul_comm 1200]
    exact Nat.mul_le_mul_left _ hu
  exact_mod_cast (show 1201*p^(t+1) ≤ 1200*sigma 1 (p^(t+1)) by omega)

private lemma H_eq (n : ℕ) : H n = harmonic n := by
  simp only [H, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

private lemma harmonic_gap {m n : ℕ} (hm : 0 < m) (h : m < n) :
    H n - H m ≤ Real.log n - Real.log m := by
  have ht := Real.strictAnti_eulerMascheroniSeq' h
  simp only [Real.eulerMascheroniSeq', hm.ne', (hm.trans h).ne', ↓reduceIte, ← H_eq] at ht
  linarith

private lemma log_bound {n q b : ℕ} (hb : 0 < b) (hl : 5003 ≤ q)
    (h : q^b < n) (hr : 100^b * n ≤ (101*q)^b) :
    1 ≤ H (q^b) ∧ 2 ≤ Real.log (H (q^b)) ∧
      Real.log (H n) ≤ (1601/1600) * Real.log (H (q^b)) := by
  have hq : 0 < q := by omega
  have hm : 0 < q^b := pow_pos hq _
  have hn := hm.trans h
  have h8 : 8 ≤ Real.log (q:ℝ) := by
    have ht : (2:ℝ)^12 ≤ q := by exact_mod_cast (show 2^12 ≤ q by omega)
    have hu := Real.log_le_log (by positivity) ht
    rw [Real.log_pow] at hu
    norm_num at hu
    linarith [Real.log_two_gt_d9]
  have hH : 8 * (b:ℝ) ≤ H (q^b) := by
    rw [H_eq]
    refine le_trans ?_ (log_add_one_le_harmonic _)
    have ht : Real.log ((q:ℝ)^b) ≤ Real.log ((q^b+1 : ℕ):ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    rw [Real.log_pow] at ht
    exact le_trans (by rw [mul_comm]; gcongr) ht
  have hH8 : 8 ≤ H (q^b) := by linarith [show (1:ℝ) ≤ b by exact_mod_cast hb]
  have hL : 2 ≤ Real.log (H (q^b)) := by
    have ht := Real.log_le_log (by positivity : (0:ℝ) < 2^3)
      (show (2:ℝ)^3 ≤ H (q^b) by linarith)
    rw [Real.log_pow] at ht
    norm_num at ht
    linarith [Real.log_two_gt_d9]
  have hu : H n - H (q^b) ≤ b / (100:ℝ) := by
    refine (harmonic_gap hm h).trans ?_
    have h1 : (100:ℝ)^b * n ≤ (101*(q:ℝ))^b := by exact_mod_cast hr
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 101 / 100 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h3
    rw [Nat.cast_pow, Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) b)]
  refine ⟨by linarith, hL, ?_⟩
  have hn' : 0 < H n := by
    rw [H_eq]
    exact lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n+1 by omega)))
      (log_add_one_le_harmonic n)
  have hle : H n ≤ 801/800 * H (q^b) := by linarith
  have ht := Real.log_le_log hn' hle
  rw [Real.log_mul (by norm_num) (by linarith)] at ht
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 801/800 by norm_num)]

private lemma numerator {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (hH : 1 ≤ H m) (hL : 2 ≤ Real.log (H m))
    (hlog : Real.log (H n) ≤ (1601/1600) * Real.log (H m)) :
    (H n + Real.exp (H n) * Real.log (H n)) * m ≤
      (1601/1600) * (H m + Real.exp (H m) * Real.log (H m)) * n := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hm.trans hlt
  have hr : 1 ≤ (n:ℝ) / m := (one_le_div hm').mpr (by exact_mod_cast hlt.le)
  have hg := harmonic_gap hm hlt
  rw [← Real.log_div hn'.ne' hm'.ne'] at hg
  have he := Real.exp_le_exp.mpr hg
  rw [Real.exp_sub, Real.exp_log (by positivity), div_le_div_iff₀ (Real.exp_pos _) hm'] at he
  have hh : H n * m ≤ H m * n := by
    have ha := Real.log_le_sub_one_of_pos (show (0:ℝ) < n / (m:ℝ) by positivity)
    have hb : H n ≤ H m * ((n:ℝ) / m) := by nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hm'] at hb
    exact hb
  have h1 := mul_le_mul_of_nonneg_left hlog (mul_nonneg (Real.exp_pos (H n)).le hm'.le)
  have h2 := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 1601/1600 * Real.log (H m) by linarith)
  have h3 : 0 ≤ H m * n := mul_nonneg (by linarith) hn'.le
  linarith only [h1,h2,h3,hh]

private lemma compare {m n : ℕ} (hm : 0 < m) (hlt : m < n)
    (hH : 1 ≤ H m) (hL : 2 ≤ Real.log (H m))
    (hlog : Real.log (H n) ≤ (1601/1600) * Real.log (H m))
    (hsm : 5000 * (sigma 1 m : ℝ) ≤ 5001 * m)
    (hsn : 1201 * (n:ℝ) ≤ 1200 * (sigma 1 n : ℝ)) : f n ≤ f m := by
  have hs : (0:ℝ) < sigma 1 m := by exact_mod_cast (sigma_pos_iff.mpr hm : 0 < sigma 1 m)
  have ht : (0:ℝ) < sigma 1 n := by
    exact_mod_cast (sigma_pos_iff.mpr (hm.trans hlt) : 0 < sigma 1 n)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h : (1601/1600:ℝ) * n * (sigma 1 m : ℝ) ≤ (sigma 1 n : ℝ) * m := by
    have h1 := mul_le_mul_of_nonneg_left hsm (Nat.cast_nonneg (α := ℝ) n)
    have h2 := mul_le_mul_of_nonneg_right hsn hm'.le
    linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm'.le]
  have hu : 0 ≤ H m + Real.exp (H m) * Real.log (H m) :=
    add_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le (by linarith))
  unfold f
  apply Nat.floor_mono
  rw [div_le_div_iff₀ ht hs]
  apply le_of_mul_le_mul_right _ hm'
  linarith only [mul_le_mul_of_nonneg_right (numerator hm hlt hH hL hlog) hs.le,
    mul_le_mul_of_nonneg_left h hu]

/-- The same comparison works for every index whose relative divisor sum
is large enough. The floor is only taken after comparing the real values. -/
theorem not_record {n : ℕ} (hn : 5003 < n)
    (hs : 1201 * (n:ℝ) ≤ 1200 * (sigma 1 n : ℝ)) : ¬ IsRecordIndex n := by
  obtain ⟨b,q,hb,hq,hl,hlt,hr⟩ := comparison_power hn
  obtain ⟨hH,hL,hlog⟩ := log_bound hb hl hlt hr
  have hm := pow_pos hq.pos b
  exact fun recd => (recd.2 _ hm hlt).not_ge
    (compare hm hlt hH hL hlog (small_sigma hq hl b) hs)

theorem band {p a : ℕ} (hl : 600 < p) (hu : p ≤ 1200) (hp : p.Prime) (ha : 2 ≤ a) :
    ¬ IsRecordIndex (p^a) := by
  apply not_record _ (large_sigma hp hu ha)
  calc
    5003 < 601^2 := by norm_num
    _ ≤ p^2 := Nat.pow_le_pow_left hl _
    _ ≤ p^a := Nat.pow_le_pow_right hp.pos ha

end OMA.P_oeis_a211200_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a211200_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p a hl hu hp _ ha _
  exact OMA.P_oeis_a211200_R1_H1_R1_H2_R1_H2_R1_H1.band hl hu hp ha
