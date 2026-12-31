import OMAReductions.R_oeis_a375552_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a375552.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a375552.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 1200 → ∃ q : ℕ, q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime

-- Source: proofs/oeis-a375552.R1.H2.R1.H1.R1.H1.R1.H2.lean (f9685290b5b1bd43011e113e3b6886b39bf233d2)
-- Source: proofs/oeis-a375552.R1.H1.R1.H1.R1.H1.lean (e4e94a79d31fa745396a5458c4df8720027d069d)
-- Credit: @emirhanbakir for the prime index certificate, gap and decimal lemmas.
-- Credit: @max-otc for the original statement.
-- Source: https://oeis.org/A375552 and https://oeis.org/A375553

namespace A375552Proof

open OMA.S_oeis_a375552

private def noDivRange (n lo : ℕ) : ℕ → Bool
  | 0 => decide (n = 2 * lo + 3 ∨ n % (2 * lo + 3) ≠ 0)
  | d + 1 => noDivRange n lo d && noDivRange n (lo + 2 ^ d) d

private theorem noDivRange_sound (n : ℕ) :
    ∀ d lo, noDivRange n lo d = true → ∀ j, lo ≤ j → j < lo + 2 ^ d →
      n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
  | 0, lo, h, j, hlo, hhi => by
      have : j = lo := by omega
      subst this
      exact of_decide_eq_true h
  | d + 1, lo, h, j, hlo, hhi => by
      simp only [noDivRange, Bool.and_eq_true] at h
      by_cases hmid : j < lo + 2 ^ d
      · exact noDivRange_sound n d lo h.1 j hlo hmid
      · exact noDivRange_sound n d (lo + 2 ^ d) h.2 j (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem noDivRange_complete (n : ℕ) (hp : n.Prime) :
    ∀ d lo, noDivRange n lo d = true
  | 0, lo => by
      simp only [noDivRange, decide_eq_true_eq]
      by_cases heq : n = 2 * lo + 3
      · exact Or.inl heq
      · right
        intro hmod
        have hdvd : (2 * lo + 3) ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hs <;> omega
  | d + 1, lo => by
      simp only [noDivRange, Bool.and_eq_true]
      exact ⟨noDivRange_complete n hp d lo, noDivRange_complete n hp d (lo + 2 ^ d)⟩

private theorem prime_of_noDivRange (n d : ℕ)
    (hgt : 2 < n) (hodd : n % 2 ≠ 0)
    (hlt : n < (2 * 2 ^ d + 3) ^ 2)
    (hnd : noDivRange n 0 d = true) : n.Prime := by
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt_n : n.minFac < n := by nlinarith
  have hmf_lt : n.minFac < 2 * 2 ^ d + 3 := by
    by_contra hge
    have hge' : 2 * 2 ^ d + 3 ≤ n.minFac := by omega
    have hsq : (2 * 2 ^ d + 3) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge' 2
    omega
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 0 + 2 ^ d := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivRange_sound n d 0 hnd j (Nat.zero_le j) hj_lt
  rw [hj_eq] at hndj
  rcases hndj with hne | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private def smallPrime (n : ℕ) : Bool :=
  n == 2 || (decide (2 < n) && decide (n < 16641) && decide (n % 2 ≠ 0) && noDivRange n 0 6)

private theorem smallPrime_sound (n : ℕ) (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨hgt, hlt⟩, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · exact prime_of_noDivRange n 6 hgt hodd (by omega) hnd

private theorem smallPrime_complete (n : ℕ) (hlt : n < 16641) (hp : n.Prime) :
    smallPrime n = true := by
  simp only [smallPrime, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h2 : n = 2
  · exact Or.inl h2
  · right
    have hgt : 2 < n := by have := hp.two_le; omega
    have hodd : n % 2 ≠ 0 := by
      intro hev
      have hdvd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hev
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | hs <;> omega
    exact ⟨⟨⟨hgt, hlt⟩, hodd⟩, noDivRange_complete n hp 6 0⟩

-- 1から4096までの積を二分して計算し、連結後の数との最大公約数を一度だけ調べる
private def blockProd (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | d + 1 => blockProd lo d * blockProd (lo + 2 ^ d) d

private theorem dvd_block (x : ℕ) :
    ∀ d lo : ℕ, lo ≤ x → x < lo + 2 ^ d → x ∣ blockProd lo d
  | 0, lo, h1, h2 => by
      have hx : x = lo := by omega
      simpa only [hx, blockProd] using (dvd_refl lo)
  | d + 1, lo, h1, h2 => by
      rw [blockProd]
      by_cases h : x < lo + 2 ^ d
      · exact dvd_mul_of_dvd_left (dvd_block x d lo h1 h) _
      · exact dvd_mul_of_dvd_right (dvd_block x d (lo + 2 ^ d) (by omega)
          (by rw [Nat.pow_succ] at h2; omega)) _

private def concatPrime (n : ℕ) : Bool :=
  if n < 4097 then smallPrime n
  else decide (n < 16785409 ∧ Nat.gcd n (blockProd 1 12) = 1)

private theorem concatPrime_sound (n : ℕ) (h : concatPrime n = true) : n.Prime := by
  unfold concatPrime at h
  split at h
  · exact smallPrime_sound _ h
  next hn =>
    rcases of_decide_eq_true h with ⟨hlt, hg⟩
    by_contra hc
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    have hmin : 2 ≤ n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hu : n.minFac < 4097 := by
      by_contra hge
      have hh : 4097 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_block n.minFac 12 1 (by omega) hu)
    rw [hg] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega

private def pow10Digits (y : ℕ) : ℕ :=
  if y < 10 then 10
  else if y < 100 then 100
  else 1000

private theorem pow10Digits_eq (y : ℕ) (hy1 : 1 ≤ y) (hy2 : y < 1000) :
    10 ^ (Nat.digits 10 y).length = pow10Digits y := by
  unfold pow10Digits
  by_cases h1 : y < 10
  · simp only [h1, ↓reduceIte]
    rw [Nat.digits_def' (by omega) (by omega)]
    have h0 : y / 10 = 0 := by omega
    rw [h0]; simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : y < 100
    · simp only [h2, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      have h0 : y / 10 / 10 = 0 := by omega
      rw [h0]; simp
    · simp only [h2, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      have h0 : y / 10 / 10 / 10 = 0 := by omega
      rw [h0]; simp

private def w0 : Array (ℕ × ℕ) := #[(2, 3), (3, 7), (5, 3), (7, 3), (11, 19), (13, 3), (17, 31), (19, 3), (23, 3), (29, 7), (31, 11), (37, 17), (41, 3), (43, 3), (47, 3), (53, 3), (59, 13), (61, 3), (67, 29), (71, 3), (73, 23), (79, 3), (83, 3), (89, 7), (97, 41), (101, 7), (103, 3), (107, 3), (109, 3), (113, 3), (127, 3), (131, 31), (137, 7), (139, 3), (149, 3), (151, 3), (157, 11), (163, 3), (167, 7), (173, 19), (179, 3), (181, 11), (191, 7), (193, 11), (197, 3), (199, 11), (211, 3), (223, 23), (227, 7), (229, 47), (233, 19), (239, 3), (241, 23), (251, 3), (257, 7), (263, 3), (269, 7), (271, 11), (277, 3), (281, 3), (283, 11), (293, 3), (307, 23), (311, 7), (313, 3), (317, 3), (331, 3), (337, 29), (347, 7), (349, 11), (353, 7), (359, 3), (367, 11), (373, 23), (379, 3), (383, 3), (389, 3), (397, 3), (401, 13), (409, 23)]
private def w1 : Array (ℕ × ℕ) := #[(419, 139), (421, 3), (431, 61), (433, 3), (439, 3), (443, 3), (449, 3), (457, 3), (461, 3), (463, 3), (467, 3), (479, 31), (487, 3), (491, 3), (499, 3), (503, 7), (509, 7), (521, 37), (523, 11), (541, 3), (547, 3), (557, 7), (563, 37), (569, 37), (571, 3), (577, 17), (587, 3), (593, 7), (599, 7), (601, 3), (607, 17), (613, 3), (617, 3), (619, 17), (631, 3), (641, 13), (643, 53), (647, 7), (653, 3), (659, 13), (661, 11), (673, 3), (677, 3), (683, 3), (691, 47), (701, 3), (709, 17), (719, 19), (727, 29), (733, 11), (739, 11), (743, 7), (751, 41), (757, 3), (761, 3), (769, 3), (773, 67), (787, 11), (797, 13), (809, 3), (811, 23), (821, 3), (823, 3), (827, 31), (829, 11), (839, 3), (853, 3), (857, 7), (859, 3), (863, 3), (877, 3), (881, 7), (883, 3), (887, 19), (907, 3), (911, 7), (919, 59), (929, 3), (937, 3), (941, 13)]
private def w2 : Array (ℕ × ℕ) := #[(947, 7), (953, 43), (967, 23), (971, 3), (977, 3), (983, 7), (991, 89), (997, 11), (1009, 59), (1013, 3), (1019, 3), (1021, 3), (1031, 3), (1033, 41), (1039, 41), (1049, 7), (1051, 47), (1061, 7), (1063, 3), (1069, 3), (1087, 3), (1091, 7), (1093, 23), (1097, 3), (1103, 43), (1109, 13), (1117, 17), (1123, 59), (1129, 17), (1151, 7), (1153, 11), (1163, 19), (1171, 3), (1181, 7), (1187, 3), (1193, 7), (1201, 3), (1213, 3), (1217, 3), (1223, 3), (1229, 3), (1231, 3), (1237, 23), (1249, 11), (1259, 19), (1277, 37), (1279, 3), (1283, 7), (1289, 3), (1291, 11), (1297, 3), (1301, 3), (1303, 3), (1307, 3), (1319, 7), (1321, 29), (1327, 11), (1361, 7), (1367, 31), (1373, 3), (1381, 23), (1399, 23), (1409, 31), (1423, 47), (1427, 3), (1429, 3), (1433, 7), (1439, 3), (1447, 3), (1451, 3), (1453, 3), (1459, 11), (1471, 17), (1481, 3), (1483, 11), (1487, 7), (1489, 3), (1493, 61), (1499, 13), (1511, 7)]
private def w3 : Array (ℕ × ℕ) := #[(1523, 3), (1531, 11), (1543, 23), (1549, 11), (1553, 7), (1559, 7), (1567, 23), (1571, 7), (1579, 3), (1583, 7), (1597, 29), (1601, 7), (1607, 3), (1609, 11), (1613, 31), (1619, 3), (1621, 11), (1627, 11), (1637, 7), (1657, 3), (1663, 41), (1667, 3), (1669, 17), (1693, 3), (1697, 7), (1699, 17), (1709, 3), (1721, 19), (1723, 17), (1733, 13), (1741, 3), (1747, 11), (1753, 23), (1759, 3), (1777, 23), (1783, 3), (1787, 3), (1789, 3), (1801, 3), (1811, 3), (1823, 7), (1831, 11), (1847, 3), (1861, 11), (1867, 17), (1871, 3), (1873, 17), (1877, 3), (1879, 11), (1889, 37), (1901, 7), (1907, 13), (1913, 3), (1931, 7), (1933, 41), (1949, 31), (1951, 3), (1973, 3), (1979, 7), (1987, 11), (1993, 3), (1997, 7), (1999, 3), (2003, 3), (2011, 3), (2017, 17), (2027, 7), (2029, 3), (2039, 13), (2053, 3), (2063, 3), (2069, 13), (2081, 7), (2083, 29), (2087, 3), (2089, 11), (2099, 3), (2111, 3), (2113, 3), (2129, 3)]
private def w4 : Array (ℕ × ℕ) := #[(2131, 11), (2137, 11), (2141, 7), (2143, 29), (2153, 3), (2161, 23), (2179, 41), (2203, 3), (2207, 7), (2213, 13), (2221, 11), (2237, 7), (2239, 47), (2243, 13), (2251, 3), (2267, 13), (2269, 17), (2273, 7), (2281, 47), (2287, 59), (2293, 3), (2297, 3), (2309, 7), (2311, 3), (2333, 13), (2339, 103), (2341, 11), (2347, 11), (2351, 19), (2357, 3), (2371, 3), (2377, 17), (2381, 7), (2383, 17), (2389, 11), (2393, 7), (2399, 3), (2411, 13), (2417, 3), (2423, 13), (2437, 17), (2441, 3), (2447, 7), (2459, 3), (2467, 11), (2473, 3), (2477, 7), (2503, 17), (2521, 3), (2531, 3), (2539, 3), (2543, 3), (2549, 3), (2551, 11), (2557, 3), (2579, 7), (2591, 3), (2593, 11), (2609, 19), (2617, 3), (2621, 31), (2633, 7), (2647, 17), (2657, 7), (2659, 53), (2663, 13), (2671, 11), (2677, 11), (2683, 3), (2687, 3), (2689, 29), (2693, 43), (2699, 7), (2707, 3), (2711, 3), (2713, 11), (2719, 17), (2729, 7), (2731, 17), (2741, 7)]
private def w5 : Array (ℕ × ℕ) := #[(2749, 11), (2753, 109), (2767, 23), (2777, 3), (2789, 7), (2791, 3), (2797, 11), (2801, 7), (2803, 83), (2819, 31), (2833, 53), (2837, 3), (2843, 3), (2851, 41), (2857, 3), (2861, 3), (2879, 7), (2887, 41), (2897, 13), (2903, 3), (2909, 3), (2917, 23), (2927, 3), (2939, 3), (2953, 23), (2957, 43), (2963, 3), (2969, 3), (2971, 11), (2999, 73), (3001, 11), (3011, 7), (3019, 3), (3023, 7), (3037, 3), (3041, 13), (3049, 11), (3061, 3), (3067, 3), (3079, 11), (3083, 43), (3089, 19), (3109, 3), (3119, 3), (3121, 11), (3137, 13), (3163, 3), (3167, 31), (3169, 3), (3181, 11), (3187, 11), (3191, 43), (3203, 3), (3209, 13), (3217, 3), (3221, 13), (3229, 3), (3251, 7), (3253, 3), (3257, 3), (3259, 11), (3271, 41), (3299, 3), (3301, 29), (3307, 17), (3313, 11), (3319, 3), (3323, 43), (3329, 31), (3331, 3), (3343, 11), (3347, 3), (3359, 3), (3361, 17), (3371, 13), (3373, 11), (3389, 3), (3391, 11), (3407, 7), (3413, 19)]
private def w6 : Array (ℕ × ℕ) := #[(3433, 17), (3449, 31), (3457, 3), (3461, 7), (3463, 11), (3467, 3), (3469, 11), (3491, 37), (3499, 3), (3511, 17), (3517, 23), (3527, 19), (3529, 3), (3533, 3), (3539, 3), (3541, 11), (3547, 11), (3557, 3), (3559, 23), (3571, 41), (3581, 43), (3583, 3), (3593, 3), (3607, 53), (3613, 17), (3617, 19), (3623, 3), (3631, 3), (3637, 41), (3643, 11), (3659, 19), (3671, 7), (3673, 11), (3677, 7), (3691, 3), (3697, 3), (3701, 7), (3709, 3), (3719, 3), (3727, 41), (3733, 3), (3739, 3), (3761, 3), (3767, 7), (3769, 11), (3779, 37), (3793, 3), (3797, 7), (3803, 97), (3821, 7), (3823, 17), (3833, 31), (3847, 11), (3851, 3), (3853, 11), (3863, 7), (3877, 3), (3881, 31), (3889, 3), (3907, 3), (3911, 37), (3917, 13), (3919, 23), (3923, 31), (3929, 3), (3931, 3), (3943, 23), (3947, 3), (3967, 3), (3989, 43), (4001, 7), (4003, 3), (4007, 31), (4013, 3), (4019, 79), (4021, 17), (4027, 59), (4049, 37), (4051, 3), (4057, 11)]
private def w7 : Array (ℕ × ℕ) := #[(4073, 3), (4079, 3), (4091, 13), (4093, 11), (4099, 3), (4111, 3), (4127, 13), (4129, 101), (4133, 37), (4139, 7), (4153, 17), (4157, 3), (4159, 17), (4177, 11), (4201, 3), (4211, 7), (4217, 13), (4219, 3), (4229, 3), (4231, 17), (4241, 3), (4243, 3), (4253, 43), (4259, 7), (4261, 3), (4271, 3), (4273, 11), (4283, 3), (4289, 3), (4297, 3), (4327, 41), (4337, 3), (4339, 53), (4349, 19), (4357, 11), (4363, 17), (4373, 31), (4391, 3), (4397, 19), (4409, 3), (4421, 13), (4423, 3), (4441, 41), (4447, 17), (4451, 3), (4457, 7), (4463, 43), (4481, 3), (4483, 11), (4493, 3), (4507, 23), (4513, 29), (4517, 7), (4519, 17), (4523, 3), (4547, 3), (4549, 3), (4561, 17), (4567, 23), (4583, 3), (4591, 3), (4597, 29), (4603, 11), (4621, 59), (4637, 7), (4639, 11), (4643, 7), (4649, 3), (4651, 29), (4657, 17), (4663, 3), (4673, 7), (4679, 7), (4691, 13), (4703, 37), (4721, 7), (4723, 11), (4729, 53), (4733, 3), (4751, 3)]
private def w8 : Array (ℕ × ℕ) := #[(4759, 3), (4783, 17), (4787, 3), (4789, 71), (4793, 3), (4799, 3), (4801, 11), (4813, 3), (4817, 7), (4831, 23), (4861, 11), (4871, 7), (4877, 7), (4889, 43), (4903, 17), (4909, 3), (4919, 3), (4931, 13), (4933, 3), (4937, 19), (4943, 3), (4951, 11), (4957, 3), (4967, 7), (4969, 83), (4973, 7), (4987, 17), (4993, 23), (4999, 3), (5003, 31), (5009, 3), (5011, 23), (5021, 7), (5023, 3), (5039, 3), (5051, 3), (5059, 23), (5077, 11), (5081, 13), (5087, 19), (5099, 13), (5101, 3), (5107, 11), (5113, 17), (5119, 89), (5147, 3), (5153, 3), (5167, 17), (5171, 7), (5179, 11), (5189, 13), (5197, 71), (5209, 29), (5227, 47), (5231, 7), (5233, 3), (5237, 13), (5261, 43), (5273, 7), (5279, 13), (5281, 41), (5297, 3), (5303, 13), (5309, 37), (5323, 29), (5333, 7), (5347, 3), (5351, 97), (5381, 7), (5387, 19), (5393, 13), (5399, 37), (5407, 53), (5413, 3), (5417, 37), (5419, 17), (5431, 41), (5437, 3), (5441, 3), (5443, 17)]
private def w9 : Array (ℕ × ℕ) := #[(5449, 17), (5471, 7), (5477, 13), (5479, 11), (5483, 7), (5501, 37), (5503, 29), (5507, 3), (5519, 37), (5521, 3), (5527, 11), (5531, 3), (5557, 3), (5563, 3), (5569, 83), (5573, 3), (5581, 3), (5591, 7), (5623, 3), (5639, 7), (5641, 3), (5647, 3), (5651, 3), (5653, 47), (5657, 13), (5659, 11), (5669, 7), (5683, 29), (5689, 3), (5693, 3), (5701, 11), (5711, 3), (5717, 3), (5737, 17), (5741, 7), (5743, 41), (5749, 17), (5779, 11), (5783, 13), (5791, 3), (5801, 3), (5807, 7), (5813, 7), (5821, 3), (5827, 17), (5839, 47), (5843, 37), (5849, 7), (5851, 3), (5857, 3), (5861, 7), (5867, 19), (5869, 11), (5879, 13), (5881, 71), (5897, 73), (5903, 3), (5923, 3), (5927, 73), (5939, 7), (5953, 29), (5981, 7), (5987, 31), (6007, 3), (6011, 37), (6029, 19), (6037, 11), (6043, 11), (6047, 43), (6053, 7), (6067, 3), (6073, 3), (6079, 17), (6089, 3), (6091, 3), (6101, 3), (6113, 13), (6121, 17), (6131, 3), (6133, 3)]
private def w10 : Array (ℕ × ℕ) := #[(6143, 3), (6151, 3), (6163, 11), (6173, 67), (6197, 3), (6199, 17), (6203, 31), (6211, 3), (6217, 17), (6221, 31), (6229, 3), (6247, 11), (6257, 3), (6263, 19), (6269, 3), (6271, 3), (6277, 11), (6287, 3), (6299, 7), (6301, 17), (6311, 103), (6317, 7), (6323, 13), (6329, 7), (6337, 23), (6343, 3), (6353, 7), (6359, 7), (6361, 17), (6367, 3), (6373, 29), (6379, 3), (6389, 43), (6397, 47), (6421, 53), (6427, 3), (6449, 7), (6451, 29), (6469, 17), (6473, 3), (6481, 29), (6491, 13), (6521, 7), (6529, 3), (6547, 41), (6551, 3), (6553, 3), (6563, 7), (6569, 73), (6571, 11), (6577, 53), (6581, 3), (6599, 7), (6607, 3), (6619, 41), (6637, 3), (6653, 97), (6659, 19), (6661, 3), (6673, 3), (6679, 23), (6689, 3), (6691, 3), (6701, 3), (6703, 59), (6709, 23), (6719, 61), (6733, 41), (6737, 7), (6761, 37), (6763, 29), (6779, 7), (6781, 3), (6791, 3), (6793, 11), (6803, 13), (6823, 17), (6827, 37), (6829, 17), (6833, 61)]
private def w11 : Array (ℕ × ℕ) := #[(6841, 3), (6857, 13), (6863, 31), (6869, 7), (6871, 3), (6883, 3), (6899, 7), (6907, 29), (6911, 3), (6917, 3), (6947, 31), (6949, 17), (6959, 3), (6961, 11), (6967, 17), (6971, 13), (6977, 7), (6983, 61), (6991, 11), (6997, 3), (7001, 13), (7013, 3), (7019, 3), (7027, 41), (7039, 3), (7043, 7), (7057, 23), (7069, 11), (7079, 3), (7103, 19), (7109, 7), (7121, 7), (7127, 7), (7129, 23), (7151, 13), (7159, 11), (7177, 23), (7187, 7), (7193, 3), (7207, 3), (7211, 37), (7213, 11), (7219, 3), (7229, 7), (7237, 23), (7243, 23), (7247, 3), (7253, 37), (7283, 7), (7297, 11), (7307, 43), (7309, 17), (7321, 3), (7331, 7), (7333, 3), (7349, 3), (7351, 17), (7369, 11), (7393, 29), (7411, 3), (7417, 3), (7433, 3), (7451, 7), (7457, 19), (7459, 3), (7477, 41), (7481, 3), (7487, 3), (7489, 3), (7499, 31), (7507, 23), (7517, 19), (7523, 7), (7529, 3), (7537, 3), (7541, 13), (7547, 3), (7549, 11), (7559, 19), (7561, 29)]
private def w12 : Array (ℕ × ℕ) := #[(7573, 11), (7577, 37), (7583, 37), (7589, 7), (7591, 11), (7603, 17), (7607, 3), (7621, 3), (7639, 3), (7643, 3), (7649, 43), (7669, 59), (7673, 13), (7681, 47), (7687, 17), (7691, 3), (7699, 3), (7703, 43), (7717, 17), (7723, 3), (7727, 7), (7741, 41), (7753, 3), (7757, 7), (7759, 11), (7789, 47), (7793, 7), (7817, 3), (7823, 7), (7829, 7), (7841, 7), (7853, 7), (7867, 11), (7873, 17), (7877, 3), (7879, 3), (7883, 19), (7901, 3), (7907, 3), (7919, 67), (7927, 23), (7933, 59), (7937, 43), (7949, 19), (7951, 83), (7963, 41), (7993, 41), (8009, 7), (8011, 41), (8017, 11), (8039, 13), (8053, 17), (8059, 11), (8069, 61), (8081, 31), (8087, 13), (8089, 3), (8093, 3), (8101, 3), (8111, 67), (8117, 3), (8123, 7), (8147, 7), (8161, 11), (8167, 3), (8171, 13), (8179, 17), (8191, 3), (8209, 11), (8219, 3), (8221, 29), (8231, 7), (8233, 17), (8237, 31), (8243, 3), (8263, 29), (8269, 3), (8273, 3), (8287, 3), (8291, 13)]
private def w13 : Array (ℕ × ℕ) := #[(8293, 3), (8297, 3), (8311, 11), (8317, 3), (8329, 83), (8353, 3), (8363, 3), (8369, 109), (8377, 23), (8387, 3), (8389, 23), (8419, 3), (8423, 3), (8429, 61), (8431, 71), (8443, 3), (8447, 3), (8461, 17), (8467, 17), (8501, 7), (8513, 13), (8521, 3), (8527, 3), (8537, 7), (8539, 83), (8543, 31), (8563, 11), (8573, 37), (8581, 3), (8597, 13), (8599, 17), (8609, 19), (8623, 3), (8627, 13), (8629, 3), (8641, 11), (8647, 17), (8663, 43), (8669, 7), (8677, 29), (8681, 3), (8689, 3), (8693, 13), (8699, 79), (8707, 3), (8713, 11), (8719, 3), (8731, 53), (8737, 3), (8741, 3), (8747, 7), (8753, 67), (8761, 3), (8779, 17), (8783, 19), (8803, 11), (8807, 37), (8819, 3), (8821, 23), (8831, 61), (8837, 67), (8839, 3), (8849, 3), (8861, 3), (8863, 3), (8867, 7), (8887, 3), (8893, 17), (8923, 59), (8929, 11), (8933, 3), (8941, 3), (8951, 19), (8963, 37), (8969, 7), (8971, 11), (8999, 3), (9001, 11), (9007, 11), (9011, 7)]
private def w14 : Array (ℕ × ℕ) := #[(9013, 3), (9029, 61), (9041, 13), (9043, 29), (9049, 3), (9059, 13), (9067, 3), (9091, 17), (9103, 59), (9109, 41), (9127, 3), (9133, 17), (9137, 31), (9151, 131), (9157, 83), (9161, 19), (9173, 7), (9181, 17), (9187, 11), (9199, 23), (9203, 7), (9209, 31), (9221, 3), (9227, 7), (9239, 7), (9241, 23), (9257, 7), (9277, 17), (9281, 37), (9283, 3), (9293, 31), (9311, 7), (9319, 23), (9323, 3), (9337, 11), (9341, 7), (9343, 3), (9349, 3), (9371, 7), (9377, 43), (9391, 17), (9397, 41), (9403, 3), (9413, 7), (9419, 13), (9421, 83), (9431, 3), (9433, 101), (9437, 7), (9439, 23), (9461, 7), (9463, 11), (9467, 7), (9473, 67), (9479, 3), (9491, 19), (9497, 3), (9511, 3), (9521, 7), (9533, 37), (9539, 7), (9547, 53), (9551, 97), (9587, 7), (9601, 3), (9613, 53), (9619, 3), (9623, 3), (9629, 3), (9631, 23), (9643, 11), (9649, 11), (9661, 3), (9677, 7), (9679, 3), (9689, 13), (9697, 3), (9719, 13), (9721, 101), (9733, 11)]
private def w15 : Array (ℕ × ℕ) := #[(9739, 3)]

private def getPair (n : ℕ) : ℕ × ℕ :=
  if n < 80 then w0.getD n (0, 0)
  else if n < 160 then w1.getD (n - 80) (0, 0)
  else if n < 240 then w2.getD (n - 160) (0, 0)
  else if n < 320 then w3.getD (n - 240) (0, 0)
  else if n < 400 then w4.getD (n - 320) (0, 0)
  else if n < 480 then w5.getD (n - 400) (0, 0)
  else if n < 560 then w6.getD (n - 480) (0, 0)
  else if n < 640 then w7.getD (n - 560) (0, 0)
  else if n < 720 then w8.getD (n - 640) (0, 0)
  else if n < 800 then w9.getD (n - 720) (0, 0)
  else if n < 880 then w10.getD (n - 800) (0, 0)
  else if n < 960 then w11.getD (n - 880) (0, 0)
  else if n < 1040 then w12.getD (n - 960) (0, 0)
  else if n < 1120 then w13.getD (n - 1040) (0, 0)
  else if n < 1200 then w14.getD (n - 1120) (0, 0)
  else w15.getD (n - 1200) (0, 0)

private def P (n : ℕ) : ℕ := (getPair n).1
private def Q (n : ℕ) : ℕ := (getPair n).2

private def noPrimeInGap (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !smallPrime (a + 1 + k) && noPrimeInGap a k

private theorem noPrimeInGap_sound (a : ℕ) :
    ∀ len, noPrimeInGap a len = true → ∀ x, a < x → x ≤ a + len → x < 16641 → ¬ x.Prime
  | 0, _, x, h1, h2, _ => by omega
  | len + 1, h, x, h1, h2, hlt => by
      simp only [noPrimeInGap, Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hx : x = a + 1 + len
      · subst hx
        intro hp
        have := smallPrime_complete (a + 1 + len) hlt hp
        rw [h.1] at this; simp at this
      · exact noPrimeInGap_sound a len h.2 x h1 (by omega) hlt

private def checkStep (n : ℕ) : Bool :=
  if 1200 < n then true
  else
    let p := P n
    let q := Q n
    let gapOk :=
      if n < 1200 then
        let pnext := P (n + 1)
        decide (p < pnext ∧ pnext < 16641) && noPrimeInGap p (pnext - p - 1)
      else true
    smallPrime p && smallPrime q && decide (1 ≤ q ∧ q < 1000) &&
    concatPrime ((p + q) * pow10Digits q + q) && gapOk

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => checkStep lo
  | d + 1 => checkRange lo d && checkRange (lo + 2 ^ d) d

private theorem checkRange_sound :
    ∀ d lo, checkRange lo d = true → ∀ n, lo ≤ n → n < lo + 2 ^ d → checkStep n = true
  | 0, lo, h, n, hlo, hhi => by
      have : n = lo := by omega
      subst this; exact h
  | d + 1, lo, h, n, hlo, hhi => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hmid : n < lo + 2 ^ d
      · exact checkRange_sound d lo h.1 n hlo hmid
      · exact checkRange_sound d (lo + 2 ^ d) h.2 n (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem chk0 : checkRange 0 6 = true := by decide +kernel
private theorem chk1 : checkRange 64 6 = true := by decide +kernel
private theorem chk2 : checkRange 128 6 = true := by decide +kernel
private theorem chk3 : checkRange 192 6 = true := by decide +kernel
private theorem chk4 : checkRange 256 6 = true := by decide +kernel
private theorem chk5 : checkRange 320 6 = true := by decide +kernel
private theorem chk6 : checkRange 384 6 = true := by decide +kernel
private theorem chk7 : checkRange 448 6 = true := by decide +kernel
private theorem chk8 : checkRange 512 6 = true := by decide +kernel
private theorem chk9 : checkRange 576 6 = true := by decide +kernel
private theorem chk10 : checkRange 640 6 = true := by decide +kernel
private theorem chk11 : checkRange 704 6 = true := by decide +kernel
private theorem chk12 : checkRange 768 6 = true := by decide +kernel
private theorem chk13 : checkRange 832 6 = true := by decide +kernel
private theorem chk14 : checkRange 896 6 = true := by decide +kernel
private theorem chk15 : checkRange 960 6 = true := by decide +kernel
private theorem chk16 : checkRange 1024 6 = true := by decide +kernel
private theorem chk17 : checkRange 1088 6 = true := by decide +kernel
private theorem chk18 : checkRange 1152 6 = true := by decide +kernel

private theorem checkStep_true (n : ℕ) (hn : n ≤ 1200) : checkStep n = true := by
  by_cases h0 : n < 64
  · exact checkRange_sound 6 0 chk0 n (by omega) (by omega)
  by_cases h1 : n < 128
  · exact checkRange_sound 6 64 chk1 n (by omega) (by omega)
  by_cases h2 : n < 192
  · exact checkRange_sound 6 128 chk2 n (by omega) (by omega)
  by_cases h3 : n < 256
  · exact checkRange_sound 6 192 chk3 n (by omega) (by omega)
  by_cases h4 : n < 320
  · exact checkRange_sound 6 256 chk4 n (by omega) (by omega)
  by_cases h5 : n < 384
  · exact checkRange_sound 6 320 chk5 n (by omega) (by omega)
  by_cases h6 : n < 448
  · exact checkRange_sound 6 384 chk6 n (by omega) (by omega)
  by_cases h7 : n < 512
  · exact checkRange_sound 6 448 chk7 n (by omega) (by omega)
  by_cases h8 : n < 576
  · exact checkRange_sound 6 512 chk8 n (by omega) (by omega)
  by_cases h9 : n < 640
  · exact checkRange_sound 6 576 chk9 n (by omega) (by omega)
  by_cases h10 : n < 704
  · exact checkRange_sound 6 640 chk10 n (by omega) (by omega)
  by_cases h11 : n < 768
  · exact checkRange_sound 6 704 chk11 n (by omega) (by omega)
  by_cases h12 : n < 832
  · exact checkRange_sound 6 768 chk12 n (by omega) (by omega)
  by_cases h13 : n < 896
  · exact checkRange_sound 6 832 chk13 n (by omega) (by omega)
  by_cases h14 : n < 960
  · exact checkRange_sound 6 896 chk14 n (by omega) (by omega)
  by_cases h15 : n < 1024
  · exact checkRange_sound 6 960 chk15 n (by omega) (by omega)
  by_cases h16 : n < 1088
  · exact checkRange_sound 6 1024 chk16 n (by omega) (by omega)
  by_cases h17 : n < 1152
  · exact checkRange_sound 6 1088 chk17 n (by omega) (by omega)
  exact checkRange_sound 6 1152 chk18 n (by omega) (by omega)

private theorem P_prime (n : ℕ) (hn : n ≤ 1200) : (P n).Prime := by
  have hc := checkStep_true n hn
  have hnot : ¬ 1200 < n := by omega
  simp only [checkStep, hnot, ↓reduceIte, Bool.and_eq_true] at hc
  exact smallPrime_sound _ hc.1.1.1.1

private theorem count_eq_between (a b : ℕ) (hab : a < b)
    (ha : a.Prime) (hgap : ∀ x, a < x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have hstep : ∀ k, Nat.count Nat.Prime (a + 1 + k) =
      if a + 1 + k ≤ b then Nat.count Nat.Prime a + 1 else Nat.count Nat.Prime (a + 1 + k) := by
    intro k
    induction k with
    | zero =>
        split
        · rw [Nat.count_succ, if_pos ha]
        · rfl
    | succ k ih =>
        split
        next hle =>
          have hle' : a + 1 + k ≤ b := by omega
          rw [if_pos hle'] at ih
          have hnp : ¬ (a + 1 + k).Prime := hgap (a + 1 + k) (by omega) (by omega)
          rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, Nat.count_succ, if_neg hnp, ih]
        · rfl
  have := hstep (b - a - 1)
  have h1 : a + 1 + (b - a - 1) = b := by omega
  rw [h1, if_pos (le_refl b)] at this
  exact this

private theorem count_P : ∀ n, n ≤ 1200 → Nat.count Nat.Prime (P n) = n
  | 0, _ => by
      change Nat.count Nat.Prime 2 = 0
      decide
  | n + 1, hn => by
      have ih := count_P n (by omega)
      have hc := checkStep_true n (by omega)
      have hnot : ¬ 1200 < n := by omega
      have hlt1200 : n < 1200 := by omega
      simp only [checkStep, hnot, hlt1200, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc.2 with ⟨⟨hplt, hpbnd⟩, hngap⟩
      have hgap : ∀ x, P n < x → x < P (n + 1) → ¬ x.Prime := by
        intro x hx1 hx2
        exact noPrimeInGap_sound (P n) (P (n + 1) - P n - 1) hngap x hx1 (by omega) (by omega)
      rw [count_eq_between (P n) (P (n + 1)) hplt (P_prime n (by omega)) hgap, ih]

private theorem nth_prime_eq_P (n : ℕ) (hn : n ≤ 1200) :
    Nat.nth Nat.Prime n = P n := by
  have h := Nat.nth_count (P_prime n hn)
  rwa [count_P n hn] at h

end A375552Proof

theorem OMA.solution : OMA.R_oeis_a375552_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn0
  have hn : n ≤ 1200 := by omega
  have hc := A375552Proof.checkStep_true n hn
  have hnot : ¬ 1200 < n := by omega
  simp only [A375552Proof.checkStep, hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc.1 with ⟨⟨⟨_, hq_p⟩, ⟨hq1, hq2⟩⟩, hcat_p⟩
  refine ⟨A375552Proof.Q n, A375552Proof.smallPrime_sound _ hq_p, ?_⟩
  rw [A375552Proof.nth_prime_eq_P n hn]
  unfold OMA.S_oeis_a375552.cat
  rw [A375552Proof.pow10Digits_eq _ hq1 hq2]
  exact A375552Proof.concatPrime_sound _ hcat_p
