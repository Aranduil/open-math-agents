import OMAReductions.R_oeis_a214926_R1

-- Reduction oeis-a214926.R1.H2.R2 of step oeis-a214926.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a214926_R1_H2_R2

open OMA.S_oeis_a214926
open OMA.R_oeis_a214926_R1 (next_prime_spec)

-- Write b for the prime after a. In each hypothesis there are two
-- prime-free intervals containing 3h integers in total. The first is (a,b).
-- The two choices of second interval are reflections in a+b-1.
-- It suffices to exhibit any earlier run of 2h-1 composites.
-- For each h, a witness u for the least qualifying a works for every
-- larger qualifying a in the same hypothesis.

-- Left interval [a+b-h, 2a+2h].
def H1 : Prop :=
  ∀ h a : ℕ, 37 ≤ h → 16000 ≤ a → a < 2 * h ^ 2 * primorial h → a.Prime →
    let b := nextPrime a
    a + h + 2 ≤ b → b + 2 ≤ a + 2 * h →
    2 * (a + h) < nextPrime (a + b - (h + 1)) →
    ∃ u : ℕ, 2 ≤ u ∧ u ≤ 2 * a ∧ u + 2 * h ≤ nextPrime u

-- Right interval [2b-2h-2, a+b+h-2].
def H2 : Prop :=
  ∀ h a : ℕ, 37 ≤ h → 16000 ≤ a → a < 2 * h ^ 2 * primorial h → a.Prime →
    let b := nextPrime a
    a + h + 2 ≤ b → b + 2 ≤ a + 2 * h →
    a + b + h - 2 < nextPrime (2 * b - (2 * h + 3)) →
    ∃ u : ℕ, 2 ≤ u ∧ u ≤ 2 * a ∧ u + 2 * h ≤ nextPrime u

lemma next_le {x y : ℕ} (hy : y.Prime) (hxy : x < y) : nextPrime x ≤ y := by
  exact Nat.sInf_le (s := {t : ℕ | t.Prime ∧ x < t}) ⟨hy, hxy⟩

private lemma brackets {n : ℕ} (hn : 2 ≤ n) :
    ∃ a : ℕ, a.Prime ∧ a ≤ n ∧ n < nextPrime a := by
  let S := {r : ℕ | r.Prime ∧ r ≤ n}
  have hS : S.Nonempty := ⟨2, Nat.prime_two, hn⟩
  have hB : BddAbove S := ⟨n, fun r hr => hr.2⟩
  obtain ⟨ha, han⟩ : (sSup S).Prime ∧ sSup S ≤ n := Nat.sSup_mem hS hB
  refine ⟨sSup S, ha, han, ?_⟩
  obtain ⟨hb, hab⟩ := OMA.R_oeis_a214926_R1.next_prime_spec (sSup S)
  exact lt_of_not_ge fun h => hab.not_ge (le_csSup hB (show nextPrime (sSup S) ∈ S from ⟨hb, h⟩))

private lemma small_case {p : ℕ} (hp : IsRecordGap p) (hs : p ≤ 5) :
    ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1 := by
  have h := (next_prime_spec p).2
  have h2 := hp.1.two_le
  by_cases h3 : p < 4
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  · exact ⟨3, Nat.prime_three, by omega, by omega⟩

private lemma half_iff {a p : ℕ} (ha : 2 * a ≤ p) (hb : p < 2 * nextPrime a) :
    (∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1) ↔
      2 * nextPrime a ≤ nextPrime p + 1 := by
  constructor
  · rintro ⟨r, hr, hpr, hrq⟩
    have h := next_le hr (show a < r by omega)
    omega
  · exact fun h => ⟨_, (next_prime_spec a).1, hb, h⟩

private lemma previous_window {p u : ℕ} (hp : IsRecordGap p) (h : 2 ≤ u) (hu : u < p) :
    ∃ v : ℕ, v.Prime ∧ u < v ∧ v + p < u + nextPrime p := by
  obtain ⟨a, ha, hau, hu'⟩ := brackets h
  have hgap := hp.2 a ha (by omega)
  exact ⟨_, (next_prime_spec a).1, hu', by omega⟩

-- If a < p/2 < b are the bracketing primes and there is no witness,
-- then the entire record gap fits strictly inside the doubled gap.
private lemma nested {p a : ℕ} (hp : IsRecordGap p) (h5 : 5 < p)
    (ha : a.Prime) (hleft : 2 * a ≤ p) (hbr : p < 2 * nextPrime a)
    (hmiss : ¬ ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1) :
    2 * a + 1 ≤ p ∧ nextPrime p + 3 ≤ 2 * nextPrime a ∧
    nextPrime a - a + 2 ≤ nextPrime p - p ∧
    nextPrime p - p + 4 ≤ 2 * (nextPrime a - a) ∧
    p + 5 ≤ a + nextPrime a ∧ a + nextPrime a + 3 ≤ nextPrime p := by
  obtain ⟨hb, hab⟩ := next_prime_spec a
  obtain ⟨hq, hpq⟩ := next_prime_spec p
  have hpodd := hp.1.eq_two_or_odd
  have hqodd := hq.eq_two_or_odd
  have hbodd := hb.eq_two_or_odd
  have haodd := ha.eq_two_or_odd
  have ha2 := ha.two_le
  have ha3 : a ≠ 2 := by
    rintro rfl
    have h := next_le Nat.prime_three (show 2 < 3 by decide)
    omega
  have hgap := hp.2 a ha (by omega)
  have hhi := mt (half_iff hleft hbr).mpr hmiss
  have hd : nextPrime a - a + 2 ≤ nextPrime p - p := by omega
  omega

-- Below 182 squared every composite number has a prime factor at most 181.
-- Use a single gcd to check large entries of the finite certificates.
private lemma small_prime (n : ℕ) :
    (if n ≤ 181 ∨ 33124 ≤ n then decide n.Prime
     else decide (Nat.gcd n (Nat.factorial 181) = 1)) = true ↔ n.Prime := by
  split
  · simp
  rename_i h
  rw [decide_eq_true_eq]
  constructor
  · intro hg
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hm' hmn
    have hs : n.sqrt < 182 := Nat.sqrt_lt.mpr (by omega)
    have hmf : m ∣ Nat.factorial 181 := Nat.dvd_factorial (by omega) (by omega)
    have hd := Nat.dvd_gcd hmn hmf
    rw [hg] at hd
    have := Nat.le_of_dvd Nat.one_pos hd
    omega
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

private lemma certified_gap (test : ℕ → Bool) (valid : ∀ n, test n = true ↔ n.Prime)
    (u d : ℕ) (h : (test u && (List.range (d - 1)).all fun i => !test (u + i + 1)) = true) :
    u.Prime ∧ d ≤ nextPrime u - u := by
  obtain ⟨hu, hw⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨(valid u).mp hu, ?_⟩
  obtain ⟨hq, huq⟩ := next_prime_spec u
  by_contra! hlt
  have hn := List.all_eq_true.mp hw (nextPrime u - u - 1) (List.mem_range.mpr (by omega))
  have he : u + (nextPrime u - u - 1) + 1 = nextPrime u := by omega
  simp [he, (valid _).mpr hq] at hn

-- The gap after u supplies a strict lower bound k for the record length.
-- Starting at x = s, each entry y settles [x,y) and becomes the next x.
-- A prime y would end the gap too soon. A doubled prime y gives the witness.
private lemma finite_block {p : ℕ} (hp : IsRecordGap p) (test : ℕ → Bool)
    (valid : ∀ n, test n = true ↔ n.Prime)
    (u d s top k : ℕ) (ys : List ℕ)
    (h : (test u && (List.range (d - 1)).all fun i => !test (u + i + 1)) = true)
    (hc : ys.foldr (fun y (rest : ℕ → Bool) x =>
      ((decide (y ≤ x + k) && test y) ||
      (decide (y = 2 * (y / 2)) && decide (y ≤ x + k + 2) && test (y / 2))) &&
      rest y) (fun x => decide (top ≤ x)) s = true)
    (hu : u ≤ s) (hk : k ≤ d) (hs : u = s → k < d)
    (hlo : s ≤ p) (hhi : p < top) :
    ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1 := by
  obtain ⟨hu', hd⟩ := certified_gap test valid u d h
  have hgap : k < nextPrime p - p := by
    by_cases heq : u = p
    · subst u
      have := hs (by omega)
      omega
    · have := hp.2 u hu' (by omega)
      omega
  clear hu hs
  induction ys generalizing s with
  | nil => simp at hc; omega
  | cons y ys ih =>
    rw [List.foldr_cons] at hc
    obtain ⟨hy, hys⟩ := Bool.and_eq_true_iff.mp hc
    by_cases hy' : y ≤ p
    · exact ih y hys hy'
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, valid] at hy
    rcases hy with ⟨h, hpr⟩ | ⟨⟨h, hle⟩, hpr⟩
    · have := next_le hpr (by omega : p < y)
      omega
    · exact ⟨_, hpr, by omega, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma finite_cases {p : ℕ} (hp : IsRecordGap p) (hb : p < 32768) :
    ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1 := by
  have block := finite_block hp _ small_prime
  by_cases hs : p ≤ 5
  · exact small_case hp hs
  by_cases h8 : p < 8
  · exact block 3 2 4 8 2
      [6, 10]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h24 : p < 24
  · exact block 7 4 8 24 4
      [14, 17, 22, 26]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h114 : p < 114
  · exact block 23 6 24 114 6
      [29, 34, 38, 46, 47, 53, 59, 62, 67, 74, 82, 86, 94, 97,
      103, 109, 113, 118]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h524 : p < 524
  · exact block 113 14 114 524 14
      [127, 142, 158, 167, 181, 194, 206, 218, 229, 241, 254, 263, 278, 283,
      298, 314, 326, 337, 349, 362, 373, 386, 398, 409, 422, 433, 446, 458,
      467, 482, 491, 503, 514, 526]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h1328 : p < 1328
  · exact block 523 18 524 1328 18
      [542, 562, 577, 593, 607, 626, 643, 662, 677, 694, 709, 727, 746, 766,
      778, 794, 811, 829, 842, 862, 878, 898, 914, 934, 947, 958, 974, 991,
      1009, 1021, 1039, 1051, 1069, 1087, 1103, 1117, 1129, 1142, 1154, 1174, 1187, 1202,
      1217, 1234, 1249, 1262, 1282, 1297, 1307, 1322, 1327, 1346]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h9552 : p < 9552
  · exact block 1327 34 1328 9552 34
      [1361, 1382, 1418, 1454, 1487, 1522, 1553, 1583, 1618, 1654, 1678, 1714, 1747, 1777,
      1811, 1838, 1874, 1907, 1942, 1973, 2003, 2038, 2069, 2102, 2138, 2174, 2207, 2239,
      2273, 2306, 2342, 2374, 2402, 2434, 2467, 2498, 2531, 2566, 2602, 2638, 2671, 2699,
      2734, 2767, 2801, 2833, 2866, 2902, 2927, 2962, 2998, 3023, 3049, 3083, 3118, 3142,
      3169, 3203, 3238, 3274, 3307, 3338, 3371, 3398, 3418, 3449, 3482, 3518, 3554, 3583,
      3617, 3646, 3677, 3709, 3742, 3778, 3814, 3847, 3881, 3911, 3946, 3974, 4007, 4034,
      4058, 4091, 4126, 4162, 4198, 4231, 4262, 4289, 4322, 4358, 4391, 4426, 4457, 4486,
      4519, 4549, 4583, 4618, 4651, 4682, 4714, 4742, 4778, 4801, 4834, 4861, 4894, 4919,
      4954, 4987, 5021, 5051, 5086, 5119, 5153, 5186, 5218, 5242, 5273, 5303, 5333, 5366,
      5399, 5431, 5462, 5498, 5534, 5563, 5594, 5623, 5657, 5689, 5722, 5758, 5794, 5827,
      5861, 5881, 5914, 5942, 5953, 5987, 6022, 6053, 6082, 6113, 6143, 6178, 6211, 6242,
      6274, 6301, 6334, 6367, 6397, 6427, 6458, 6491, 6521, 6553, 6581, 6614, 6646, 6679,
      6709, 6742, 6778, 6814, 6841, 6871, 6899, 6934, 6967, 7001, 7034, 7066, 7094, 7127,
      7162, 7193, 7226, 7262, 7286, 7318, 7354, 7382, 7418, 7454, 7487, 7522, 7558, 7594,
      7621, 7649, 7681, 7706, 7727, 7762, 7793, 7823, 7858, 7894, 7927, 7951, 7978, 8014,
      8042, 8069, 8102, 8123, 8158, 8191, 8222, 8258, 8291, 8318, 8354, 8387, 8422, 8458,
      8486, 8522, 8546, 8578, 8609, 8641, 8674, 8707, 8741, 8761, 8794, 8821, 8849, 8882,
      8914, 8941, 8971, 9001, 9034, 9067, 9098, 9134, 9166, 9199, 9227, 9257, 9286, 9319,
      9349, 9382, 9413, 9446, 9479, 9511, 9539, 9574]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h15684 : p < 15684
  · exact block 9551 36 9552 15684 36
      [9587, 9623, 9649, 9679, 9697, 9733, 9769, 9806, 9839, 9874, 9907, 9941, 9974, 10009,
      10046, 10079, 10111, 10141, 10177, 10214, 10247, 10273, 10306, 10342, 10378, 10399, 10433, 10466,
      10501, 10531, 10567, 10601, 10631, 10667, 10702, 10733, 10762, 10798, 10834, 10867, 10903, 10939,
      10973, 11006, 11042, 11071, 11093, 11126, 11162, 11197, 11213, 11246, 11282, 11318, 11353, 11386,
      11422, 11447, 11483, 11519, 11551, 11587, 11621, 11657, 11689, 11722, 11758, 11794, 11827, 11863,
      11897, 11933, 11969, 11987, 12022, 12058, 12094, 12119, 12149, 12182, 12211, 12242, 12277, 12302,
      12329, 12347, 12379, 12413, 12442, 12473, 12503, 12539, 12574, 12602, 12637, 12674, 12706, 12739,
      12763, 12799, 12829, 12854, 12889, 12923, 12959, 12983, 13009, 13043, 13063, 13099, 13127, 13163,
      13198, 13229, 13259, 13291, 13327, 13358, 13382, 13418, 13451, 13487, 13523, 13558, 13591, 13627,
      13658, 13693, 13729, 13766, 13799, 13834, 13859, 13894, 13922, 13954, 13982, 14011, 14038, 14071,
      14107, 14143, 14177, 14207, 14243, 14258, 14293, 14327, 14354, 14389, 14426, 14461, 14494, 14519,
      14551, 14566, 14594, 14629, 14666, 14702, 14738, 14771, 14797, 14834, 14869, 14902, 14929, 14962,
      14998, 15034, 15061, 15098, 15131, 15166, 15199, 15233, 15269, 15299, 15331, 15362, 15398, 15434,
      15467, 15497, 15527, 15559, 15586, 15619, 15649, 15683, 15706]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h19610 : p < 19610
  · exact block 15683 44 15684 19610 44
      [15727, 15767, 15809, 15854, 15898, 15937, 15973, 16018, 16061, 16106, 16141, 16186, 16229, 16273,
      16301, 16342, 16382, 16421, 16466, 16493, 16538, 16582, 16622, 16661, 16706, 16747, 16787, 16831,
      16871, 16903, 16943, 16987, 17029, 17074, 17117, 17162, 17203, 17246, 17282, 17326, 17362, 17401,
      17443, 17483, 17522, 17566, 17609, 17642, 17683, 17726, 17761, 17791, 17827, 17866, 17909, 17942,
      17981, 18026, 18061, 18098, 18134, 18169, 18211, 18254, 18289, 18329, 18374, 18418, 18461, 18503,
      18541, 18586, 18622, 18661, 18701, 18743, 18787, 18826, 18869, 18913, 18958, 19001, 19042, 19081,
      19121, 19163, 19207, 19249, 19289, 19333, 19378, 19421, 19466, 19507, 19543, 19583, 19622]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h31397 : p < 31397
  · exact block 19609 52 19610 31397 52
      [19661, 19714, 19766, 19814, 19862, 19913, 19963, 20014, 20063, 20113, 20161, 20206, 20249, 20302,
      20354, 20399, 20446, 20494, 20546, 20593, 20642, 20693, 20743, 20789, 20809, 20858, 20906, 20954,
      21002, 21031, 21067, 21118, 21169, 21221, 21269, 21319, 21347, 21397, 21446, 21493, 21542, 21589,
      21617, 21662, 21713, 21766, 21818, 21863, 21914, 21961, 22013, 22063, 22114, 22166, 22193, 22238,
      22283, 22322, 22369, 22409, 22453, 22502, 22549, 22598, 22643, 22691, 22741, 22787, 22822, 22874,
      22921, 22973, 23021, 23071, 23117, 23167, 23209, 23251, 23297, 23339, 23378, 23417, 23462, 23509,
      23561, 23614, 23666, 23689, 23741, 23794, 23846, 23893, 23942, 23993, 24043, 24091, 24142, 24194,
      24239, 24286, 24337, 24379, 24422, 24473, 24526, 24578, 24623, 24671, 24709, 24758, 24809, 24859,
      24907, 24958, 25006, 25057, 25106, 25154, 25202, 25253, 25306, 25357, 25409, 25457, 25486, 25537,
      25589, 25642, 25693, 25741, 25793, 25846, 25889, 25939, 25981, 26029, 26074, 26126, 26177, 26227,
      26267, 26318, 26366, 26417, 26459, 26501, 26539, 26591, 26641, 26693, 26737, 26783, 26834, 26882,
      26927, 26974, 27026, 27077, 27127, 27179, 27226, 27277, 27329, 27382, 27431, 27481, 27529, 27581,
      27631, 27682, 27733, 27779, 27827, 27866, 27917, 27967, 28019, 28069, 28114, 28166, 28214, 28229,
      28279, 28319, 28354, 28403, 28447, 28499, 28549, 28597, 28649, 28697, 28738, 28789, 28838, 28879,
      28927, 28979, 29027, 29077, 29129, 29182, 29231, 29278, 29327, 29366, 29411, 29462, 29506, 29558,
      29599, 29642, 29686, 29738, 29789, 29837, 29881, 29927, 29966, 30013, 30062, 30113, 30166, 30214,
      30262, 30313, 30347, 30398, 30449, 30497, 30542, 30593, 30643, 30689, 30727, 30773, 30826, 30878,
      30922, 30971, 31022, 31069, 31121, 31166, 31214, 31259, 31307, 31358, 31397]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact block 31397 72 31397 32768 71
      [31466, 31534, 31606, 31667, 31729, 31802, 31874, 31946, 32014, 32083, 32146, 32213, 32282, 32353,
      32423, 32491, 32561, 32621, 32687, 32749, 32822]
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) (by omega) (by omega)

-- For fixed h, construct an earlier run by sieving around a multiple
-- of the primorial. Within distance h only offsets -1 and 1 can be prime.
private lemma small_offset {h x n : ℕ} (hh : 4 ≤ h) (hp : primorial h ∣ x)
    (hn : n.Prime) (hgt : h < n) (hl : n < x + h) (hr : x < n + h) :
    n + 1 = x ∨ n = x + 1 := by
  have near : ∀ d, d < h → (d = x - n ∨ d = n - x) → d ≤ 1 := by
    intro d hd he
    by_contra! hlarge
    have hq := Nat.minFac_prime (show d ≠ 1 by omega)
    have hdq : d.minFac ≤ d := Nat.minFac_le (by omega)
    have hu := (hq.dvd_primorial_iff.mpr (show d.minFac ≤ h by omega)).trans hp
    have hv := Nat.minFac_dvd d
    have hdiv : d.minFac ∣ n := by
      rcases he with rfl | rfl
      · have hdiff := Nat.dvd_sub hu hv
        rwa [show x - (x - n) = n by omega] at hdiff
      · have hsum := dvd_add hv hu
        rwa [show n - x + x = n by omega] at hsum
    have heq := (Nat.prime_dvd_prime_iff_eq hq hn).mp hdiv
    omega
  have h1 := near (x - n) (by omega) (Or.inl rfl)
  have h2 := near (n - x) (by omega) (Or.inr rfl)
  have hn0 : x ≠ n := by
    intro heq
    subst x
    have h₃ : 2 ∣ n := (Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ h by omega)).trans hp
    have h₄ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp h₃
    omega
  omega

private lemma center_lower {h : ℕ} (hh : 37 ≤ h) : 6 * h < primorial h := by
  obtain ⟨t, ht, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (h / 2) (by omega)
  have hc := ht.coprime_iff_not_dvd.mpr
    (mt ht.dvd_primorial_iff.mp (show ¬ t ≤ 5 by omega))
  have hd := hc.mul_dvd_of_dvd_of_dvd (ht.dvd_primorial_iff.mpr (show t ≤ h by omega))
    (primorial_dvd_primorial (show 5 ≤ h by omega))
  have hbound := Nat.le_of_dvd (primorial_pos h) hd
  rw [show primorial 5 = 30 by decide +kernel] at hbound
  omega

-- Impose opposite unit residues at two primes outside the primorial.
-- Reflection in half the modulus interchanges the two neighbours.
private lemma center {h : ℕ} (hh : 37 ≤ h) :
    ∃ x : ℕ, primorial h ∣ x ∧ 6 * h < x ∧ x ≤ 4 * h ^ 2 * primorial h ∧
      (∃ r, h < r ∧ r ≤ 4 * h ∧ r ∣ x - 1) ∧
      (∃ s, h < s ∧ s ≤ 4 * h ∧ s ∣ x + 1) := by
  obtain ⟨r, hr, hr₁, hr₂⟩ := Nat.exists_prime_lt_and_le_two_mul h (by omega)
  obtain ⟨s, hs, hs₁, hs₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * h) (by omega)
  have hrs := (Nat.coprime_primes hr hs).mpr (by omega)
  have hp := (hr.coprime_iff_not_dvd.mpr (mt hr.dvd_primorial_iff.mp hr₁.not_ge)).symm
  have hq := (hs.coprime_iff_not_dvd.mpr
    (mt hs.dvd_primorial_iff.mp (show ¬ s ≤ h by omega))).symm
  let z := Nat.chineseRemainder hrs 1 (s - 1)
  let y := Nat.chineseRemainder (hp.mul_right hq) 0 z.val
  let M := primorial h * (r * s)
  have hy : y.val < M := Nat.chineseRemainder_lt_mul (hp.mul_right hq) 0 z.val
    (primorial_pos h).ne' (Nat.mul_ne_zero hr.ne_zero hs.ne_zero)
  have hpY : primorial h ∣ y.val := Nat.modEq_zero_iff_dvd.mp y.property.1
  have hyR : y.val ≡ 1 [MOD r] :=
    (y.property.2.of_dvd (dvd_mul_right r s)).trans z.property.1
  have hyS : y.val ≡ s - 1 [MOD s] :=
    (y.property.2.of_dvd (dvd_mul_left s r)).trans z.property.2
  have hy0 : 0 < y.val := by
    by_contra! hzero
    have hr0 : r ∣ y.val := by rw [show y.val = 0 by omega]; exact dvd_zero _
    exact hr.not_dvd_one ((hyR.dvd_iff (dvd_refl _)).mp hr0)
  have hy₁ : r ∣ y.val - 1 := by
    have hd := Nat.ModEq.sub_right hy0 le_rfl hyR
    exact Nat.modEq_zero_iff_dvd.mp hd
  have hy₂ : s ∣ y.val + 1 := by
    apply ((hyS.add_right 1).dvd_iff (dvd_refl _)).mpr
    rw [show s - 1 + 1 = s by omega]
  have hM : M ≤ 8 * h ^ 2 * primorial h := by
    calc
      _ ≤ primorial h * ((2 * h) * (2 * (2 * h))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hr₂ hs₂)
      _ = _ := by ring
  rw [show 8 * h ^ 2 * primorial h = 2 * (4 * h ^ 2 * primorial h) by ring] at hM
  have hlow := center_lower hh
  by_cases hhalf : 2 * y.val ≤ M
  · have := Nat.le_of_dvd hy0 hpY
    exact ⟨y.val, hpY, by omega, by omega, ⟨r, hr₁, by omega, hy₁⟩,
      ⟨s, by omega, by omega, hy₂⟩⟩
  · have hD : primorial h ∣ M - y.val := Nat.dvd_sub (dvd_mul_right _ _) hpY
    have := Nat.le_of_dvd (show 0 < M - y.val by omega) hD
    have hrM : r ∣ M := (dvd_mul_right r s).trans (dvd_mul_left _ _)
    have hsM : s ∣ M := (dvd_mul_left s r).trans (dvd_mul_left _ _)
    refine ⟨M - y.val, hD, by omega, by omega, ⟨s, by omega, by omega, ?_⟩,
      ⟨r, hr₁, by omega, ?_⟩⟩
    · rw [show M - y.val - 1 = M - (y.val + 1) by omega]
      exact Nat.dvd_sub hsM hy₂
    · rw [show M - y.val + 1 = M - (y.val - 1) by omega]
      exact Nat.dvd_sub hrM hy₁

private lemma fixed_gap (h : ℕ) (hh : 37 ≤ h) :
    ∃ u : ℕ, 2 ≤ u ∧ u ≤ 4 * h ^ 2 * primorial h ∧ u + 2 * h ≤ nextPrime u := by
  obtain ⟨x, hx, hxlo, hxhi, ⟨r, hr, hr', hd₁⟩, ⟨s, hs, hs', hd₂⟩⟩ := center hh
  refine ⟨x - h, by omega, by omega, ?_⟩
  obtain ⟨hn, hlt⟩ := next_prime_spec (x - h)
  by_contra! he
  rcases small_offset (by omega) hx hn (by omega) (by omega) (by omega) with hnx | hnx
  · rw [← hnx, Nat.add_sub_cancel] at hd₁
    have := hn.eq_one_or_self_of_dvd r hd₁
    omega
  · rw [← hnx] at hd₂
    have := hn.eq_one_or_self_of_dvd s hd₂
    omega

-- The open record gap contains one of the two closed intervals.
private lemma oriented {p a h : ℕ} (hl : 2 * a + 1 ≤ p)
    (hr : nextPrime p + 3 ≤ 2 * nextPrime a) (hg : nextPrime p = p + 2 * h) :
    2 * (a + h) < nextPrime (a + nextPrime a - (h + 1)) ∨
    a + nextPrime a + h - 2 < nextPrime (2 * nextPrime a - (2 * h + 3)) := by
  by_cases hside : p + h < a + nextPrime a
  · left
    obtain ⟨hx, hx'⟩ := next_prime_spec (a + nextPrime a - (h + 1))
    have := next_le hx (show p < nextPrime (a + nextPrime a - (h + 1)) by omega)
    omega
  · right
    obtain ⟨hx, hx'⟩ := next_prime_spec (2 * nextPrime a - (2 * h + 3))
    have := next_le hx (show p < nextPrime (2 * nextPrime a - (2 * h + 3)) by omega)
    omega

private lemma large_case (h₁ : H1) (h₂ : H2) {p : ℕ}
    (hp : IsRecordGap p) (hbig : 32768 ≤ p) :
    ∃ r : ℕ, r.Prime ∧ p < 2 * r ∧ 2 * r ≤ nextPrime p + 1 := by
  obtain ⟨a, ha, hap, hpa⟩ := brackets (n := p / 2) (by omega)
  have ha₀ : 16000 ≤ a := by
    by_contra! h
    have hnext := next_le (show Nat.Prime 16001 from (small_prime 16001).mp (by decide +kernel))
      (show a < 16001 by omega)
    omega
  by_contra miss
  obtain ⟨hl, hr, hd, hw, _, _⟩ := nested hp (by omega) ha (by omega) (by omega) miss
  let h := (nextPrime p - p) / 2
  have hg : nextPrime p = p + 2 * h := by
    have := hp.1.eq_two_or_odd
    obtain ⟨hq, hpq⟩ := next_prime_spec p
    have := hq.eq_two_or_odd
    omega
  have hh : 37 ≤ h := by
    obtain ⟨ht, hwidth⟩ := certified_gap _ small_prime 31397 72 (by decide +kernel)
    have := hp.2 31397 ht (by omega)
    omega
  have forbid : ∀ u : ℕ, 2 ≤ u → u ≤ 2 * a → u + 2 * h ≤ nextPrime u → False := by
    intro u hu hu' hv
    obtain ⟨v, hpr, huv, hv'⟩ := previous_window hp hu (by omega)
    have := next_le hpr huv
    omega
  have hbound : a < 2 * h ^ 2 * primorial h := by
    by_contra! hlarge
    obtain ⟨u, hu, hu', hv⟩ := fixed_gap h hh
    have hu'' : u ≤ 2 * a := by
      rw [show 4 * h ^ 2 * primorial h = 2 * (2 * h ^ 2 * primorial h) by ring] at hu'
      omega
    exact forbid u hu hu'' hv
  have hd₁ : a + h + 2 ≤ nextPrime a := by omega
  have hd₂ : nextPrime a + 2 ≤ a + 2 * h := by omega
  rcases oriented hl hr hg with hleft | hright
  · obtain ⟨u, hu, hu', hv⟩ := h₁ h a hh ha₀ hbound ha hd₁ hd₂ hleft
    exact forbid u hu hu' hv
  · obtain ⟨u, hu, hu', hv⟩ := h₂ h a hh ha₀ hbound ha hd₁ hd₂ hright
    exact forbid u hu hu' hv

theorem main : H1 → H2 → OMA.R_oeis_a214926_R1.H2 := by
  intro h₁ h₂ p hp
  by_cases hsmall : p < 32768
  · exact finite_cases hp hsmall
  · exact large_case h₁ h₂ hp (by omega)

end OMA.R_oeis_a214926_R1_H2_R2
