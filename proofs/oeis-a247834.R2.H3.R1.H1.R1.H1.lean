import OMAReductions.R_oeis_a247834_R2_H3_R1_H1_R1

namespace OMA.P_a247834_H1

open OMA.S_oeis_a247834

private def noOddDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (decide (n ≤ d) || (n % d != 0)) && noOddDiv n (d + 2) k

private lemma noOddDiv_sound (n d k : ℕ) (h : noOddDiv n d k = true) :
    ∀ j < k, d + 2 * j < n → ¬ (d + 2 * j ∣ n) := by
  induction k generalizing d with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [noOddDiv, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at h
    intro j hj hlt
    cases j with
    | zero =>
      rcases h.1 with hle | hmod
      · omega
      · simpa [Nat.dvd_iff_mod_eq_zero] using hmod
    | succ j =>
      have heq : d + 2 * (j + 1) = d + 2 + 2 * j := by omega
      rw [heq] at hlt ⊢
      exact ih (d + 2) h.2 j (by omega) hlt

private lemma prime_of_noOddDiv (n k : ℕ) (hn : 3 ≤ n) (hodd : n % 2 ≠ 0)
    (hdiv : noOddDiv n 3 k = true) (hbound : n < (3 + 2 * k) ^ 2) : n.Prime := by
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hne2 : n.minFac ≠ 2 := by
    intro h2; rw [h2] at hdvd; exact hodd (Nat.mod_eq_zero_of_dvd hdvd)
  have h3 : 3 ≤ n.minFac := by have := hmp.two_le; omega
  have hmod2 : n.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h2 | h1
    · exact absurd h2 hne2
    · exact h1
  have hlt : n.minFac < 3 + 2 * k := by
    by_contra hge; push Not at hge
    have : (3 + 2 * k) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  have hmf_lt_n : n.minFac < n := by nlinarith
  let j := (n.minFac - 3) / 2
  have hj : j < k := by omega
  have heq : 3 + 2 * j = n.minFac := by omega
  exact noOddDiv_sound n 3 k hdiv j hj (by omega) (heq ▸ hdvd)

private def isPrimeSmall (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDiv n 3 34 && decide (n < 71 * 71))

private lemma prime_of_isPrimeSmall (n : ℕ) (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨⟨h3, hodd⟩, hdiv⟩, hlt⟩
  · exact Nat.prime_two
  · exact prime_of_noOddDiv n 34 h3 hodd hdiv (by simpa using hlt)

private def hasOddDiv (n d : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (decide (d < n) && (n % d == 0)) || hasOddDiv n (d + 2) k

private lemma hasOddDiv_sound (n d k : ℕ) (hd : 2 ≤ d) (h : hasOddDiv n d k = true) :
    ¬ n.Prime := by
  induction k generalizing d with
  | zero => simp [hasOddDiv] at h
  | succ k ih =>
    simp only [hasOddDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hdt, hmod⟩ | hrest
    · intro hp
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih (d + 2) (by omega) hrest

private def isNotPrimeSmall (n : ℕ) : Bool :=
  decide (n < 2) || (decide (2 < n) && (n % 2 == 0)) || hasOddDiv n 3 34

private lemma not_prime_of_isNotPrimeSmall (n : ℕ) (h : isNotPrimeSmall n = true) :
    ¬ n.Prime := by
  simp only [isNotPrimeSmall, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with (h2 | ⟨hgt, hmod⟩) | hodd
  · intro hp; have := hp.two_le; omega
  · intro hp
    have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | hself <;> omega
  · exact hasOddDiv_sound n 3 34 (by omega) hodd

private def checkCompRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => isNotPrimeSmall start && checkCompRange (start + 1) len

private lemma checkCompRange_primeCounting' (start len : ℕ)
    (h : checkCompRange start len = true) :
    Nat.primeCounting' (start + len) = Nat.primeCounting' start := by
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    simp only [checkCompRange, Bool.and_eq_true] at h
    have hnp : ¬ start.Prime := not_prime_of_isNotPrimeSmall start h.1
    have hstep : Nat.primeCounting' (start + 1) = Nat.primeCounting' start := by
      change Nat.count Nat.Prime (start + 1) = Nat.count Nat.Prime start
      rw [Nat.count_succ, if_neg hnp, add_zero]
    have htail := ih (start + 1) h.2
    have heq : start + (len + 1) = start + 1 + len := by omega
    rw [heq, htail, hstep]

private def checkPrimeList (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (start ≤ p) && checkCompRange start (p - start) &&
    isPrimeSmall p && checkPrimeList (p + 1) rest

private lemma checkPrimeList_spec (start idx : ℕ) (L : List ℕ)
    (hidx : Nat.primeCounting' start = idx) (h : checkPrimeList start L = true) :
    ∀ j, j < L.length → (L.getD j 0).Prime ∧ Nat.primeCounting' (L.getD j 0) = idx + j := by
  induction L generalizing start idx with
  | nil => intro j hj; simp at hj
  | cons p rest ih =>
    simp only [checkPrimeList, Bool.and_eq_true, decide_eq_true_eq] at h
    have hsp : start ≤ p := h.1.1.1
    have hcomp := checkCompRange_primeCounting' start (p - start) h.1.1.2
    have hpcnt : Nat.primeCounting' p = idx := by
      have heq : start + (p - start) = p := by omega
      rw [heq] at hcomp; omega
    have hp : p.Prime := prime_of_isPrimeSmall p h.1.2
    have hp1cnt : Nat.primeCounting' (p + 1) = idx + 1 := by
      change Nat.count Nat.Prime (p + 1) = idx + 1
      rw [Nat.count_succ, if_pos hp]
      exact congrArg (· + 1) hpcnt
    intro j hj
    cases j with
    | zero => exact ⟨hp, by simpa using hpcnt⟩
    | succ j =>
      simp only [List.length_cons] at hj
      have hres := ih (p + 1) (idx + 1) hp1cnt h.2 j (by omega)
      exact ⟨hres.1, by change Nat.primeCounting' (rest.getD j 0) = idx + (j + 1); omega⟩

private def P : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
  983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
  1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
  1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
  1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
  2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
  2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
  2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557,
  2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
  2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
  2791, 2797, 2801
]

private lemma P_ok : checkPrimeList 0 P = true := by decide +kernel

private lemma P_len : P.length = 408 := by decide +kernel

private lemma P_spec (j : ℕ) (hj : j < 408) :
    (P.getD j 0).Prime ∧ Nat.primeCounting' (P.getD j 0) = j := by
  have h := checkPrimeList_spec 0 0 P rfl P_ok j (by rw [P_len]; exact hj)
  simpa using h

private lemma P_strictMono {i j : ℕ} (hij : i < j) (hj : j < 408) :
    P.getD i 0 < P.getD j 0 := by
  by_contra hle
  push Not at hle
  have h1 := (P_spec i (by omega)).2
  have h2 := (P_spec j hj).2
  have hm := Nat.monotone_primeCounting' hle
  omega

private lemma P_mono {i j : ℕ} (hij : i ≤ j) (hj : j < 408) :
    P.getD i 0 ≤ P.getD j 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (P_strictMono hlt hj).le

private lemma P_mem_of_prime {p u : ℕ} (hp : p.Prime) (hu : u < 408)
    (hlt : p < P.getD u 0) : ∃ i < u, P.getD i 0 = p := by
  let i := p.primeCounting'
  have hp1 : Nat.primeCounting' (p + 1) = i + 1 := by
    change Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1
    rw [Nat.count_succ, if_pos hp]
  have hi_lt : i < u := by
    have hm := Nat.monotone_primeCounting' (show p + 1 ≤ P.getD u 0 by omega)
    have hcu := (P_spec u hu).2
    omega
  refine ⟨i, hi_lt, ?_⟩
  have hpi := P_spec i (by omega)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have hpi1 : Nat.primeCounting' (P.getD i 0 + 1) = i + 1 := by
      change Nat.count Nat.Prime (P.getD i 0 + 1) = i + 1
      rw [Nat.count_succ, if_pos hpi.1]
      exact congrArg (· + 1) hpi.2
    have hm := Nat.monotone_primeCounting' (show P.getD i 0 + 1 ≤ p by omega)
    omega
  · have hm := Nat.monotone_primeCounting' (show p + 1 ≤ P.getD i 0 by omega)
    omega

private def checkGap (k i : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    let pi := P.getD i 0
    let pik := P.getD (i + k) 0
    decide (pik ≤ pi * pi) && checkGap k (i + 1) len

private lemma checkGap_spec (k start len : ℕ) (h : checkGap k start len = true) :
    ∀ i, start ≤ i → i < start + len → P.getD (i + k) 0 ≤ (P.getD i 0) ^ 2 := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i h1 h2
    by_cases heq : i = start
    · subst heq; simpa [sq] using h.1
    · exact ih (start + 1) h.2 i (by omega) (by omega)

private def checkEntry (k imax ja jb jc : ℕ) : Bool :=
  decide (imax < 15) &&
  decide (ja ≤ jb) &&
  decide (jb ≤ jc) &&
  decide (jc < 408) &&
  decide (ja + k < 408) &&
  decide (imax + k < 408) &&
  checkGap k (imax + 1) (15 - (imax + 1)) &&
  (let a := P.getD ja 0
   let b := P.getD jb 0
   let c := P.getD jc 0
   let prod := a * b * c
   let pbound := P.getD (imax + k) 0
   let plo := P.getD (ja + k - 1) 0
   let phi := P.getD (ja + k) 0
   decide (pbound * pbound ≤ prod) &&
   decide (plo * plo ≤ prod) &&
   decide (prod < phi * phi))

private def checkTable : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | k, (imax, ja, jb, jc) :: rest => checkEntry k imax ja jb jc && checkTable (k + 1) rest

private lemma checkTable_spec (start : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
    (h : checkTable start L = true) :
    ∀ k, start ≤ k → k < start + L.length →
      ∃ imax ja jb jc,
        imax < 15 ∧ ja ≤ jb ∧ jb ≤ jc ∧ jc < 408 ∧
        ja + k < 408 ∧ imax + k < 408 ∧
        (∀ i, imax < i → i < 15 → P.getD (i + k) 0 ≤ (P.getD i 0) ^ 2) ∧
        (P.getD (imax + k) 0) ^ 2 ≤ P.getD ja 0 * P.getD jb 0 * P.getD jc 0 ∧
        (P.getD (ja + k - 1) 0) ^ 2 ≤ P.getD ja 0 * P.getD jb 0 * P.getD jc 0 ∧
        P.getD ja 0 * P.getD jb 0 * P.getD jc 0 < (P.getD (ja + k) 0) ^ 2 := by
  induction L generalizing start with
  | nil => intro k h1 h2; simp at h2; omega
  | cons e rest ih =>
    rcases e with ⟨imax, ja, jb, jc⟩
    simp only [checkTable, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases heq : k = start
    · subst heq
      have he := h.1
      simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at he
      refine ⟨imax, ja, jb, jc,
        he.1.1.1.1.1.1.1, he.1.1.1.1.1.1.2, he.1.1.1.1.1.2, he.1.1.1.1.2,
        he.1.1.1.2, he.1.1.2, ?_, ?_, ?_, ?_⟩
      · intro i hi1 hi2
        exact checkGap_spec k (imax + 1) (15 - (imax + 1)) he.1.2 i (by omega) (by omega)
      · simpa [sq] using he.2.1.1
      · simpa [sq] using he.2.1.2
      · simpa [sq] using he.2.2
    · apply ih (start + 1) h.2 k (by omega)
      simp only [List.length_cons] at h2
      omega

private def table : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 1, 1, 2), (1, 2, 2, 2), (1, 2, 2, 4), (1, 2, 2, 5),
  (1, 2, 2, 7), (2, 3, 3, 7), (2, 3, 3, 8), (2, 3, 3, 10),
  (2, 3, 3, 11), (2, 3, 3, 13), (3, 4, 5, 8), (3, 4, 4, 9),
  (3, 4, 4, 11), (3, 4, 4, 12), (3, 4, 4, 13), (3, 4, 4, 14),
  (3, 4, 4, 15), (3, 4, 4, 17), (3, 4, 4, 20), (3, 4, 4, 22),
  (3, 4, 5, 20), (3, 4, 4, 23), (3, 4, 4, 24), (3, 4, 4, 26),
  (4, 5, 5, 25), (4, 5, 5, 28), (4, 5, 5, 29), (4, 5, 5, 31),
  (4, 5, 6, 26), (4, 5, 5, 33), (4, 5, 5, 36), (4, 5, 5, 37),
  (5, 6, 6, 28), (5, 6, 6, 29), (5, 6, 7, 28), (5, 6, 6, 30),
  (5, 6, 6, 31), (5, 6, 6, 32), (5, 6, 6, 35), (5, 6, 6, 38),
  (5, 6, 6, 39), (5, 6, 6, 41), (5, 6, 7, 38), (5, 6, 6, 44),
  (5, 6, 6, 45), (5, 6, 6, 46), (5, 6, 6, 48), (5, 6, 6, 51),
  (5, 6, 6, 52), (5, 6, 6, 53), (5, 6, 6, 55), (5, 6, 6, 57),
  (5, 6, 6, 58), (6, 7, 7, 54), (6, 7, 7, 55), (6, 7, 7, 57),
  (6, 7, 7, 58), (6, 7, 7, 61), (6, 7, 7, 64), (6, 7, 7, 66),
  (6, 7, 7, 67), (6, 7, 8, 60), (6, 7, 7, 70), (7, 8, 8, 55),
  (7, 8, 8, 57), (7, 8, 8, 58), (7, 8, 8, 60), (7, 8, 8, 61),
  (7, 8, 9, 52), (7, 8, 8, 64), (7, 8, 8, 66), (7, 8, 13, 40),
  (7, 8, 8, 69), (7, 8, 8, 70), (7, 8, 8, 71), (7, 8, 8, 72),
  (7, 8, 8, 74), (7, 8, 8, 76), (7, 8, 8, 78), (7, 8, 11, 53),
  (7, 8, 8, 79), (7, 8, 8, 83), (7, 8, 8, 85), (7, 8, 8, 86),
  (7, 8, 8, 90), (7, 8, 9, 74), (7, 8, 8, 92), (7, 8, 8, 96),
  (7, 8, 9, 79), (8, 9, 9, 70), (8, 9, 9, 72), (8, 9, 9, 73),
  (8, 9, 9, 75), (8, 9, 14, 51), (8, 9, 9, 76), (8, 9, 9, 79),
  (8, 9, 10, 76), (8, 9, 9, 81), (8, 9, 10, 78), (8, 9, 9, 83),
  (8, 9, 9, 85), (8, 9, 9, 86), (8, 9, 13, 62), (8, 9, 9, 90),
  (8, 9, 9, 92), (8, 9, 9, 93), (8, 9, 10, 89), (8, 9, 9, 95),
  (8, 9, 9, 96), (8, 9, 12, 72), (8, 9, 9, 98), (8, 9, 9, 99),
  (8, 9, 9, 100), (8, 9, 9, 102), (8, 9, 9, 105), (8, 9, 9, 107),
  (8, 9, 9, 111), (8, 9, 9, 113), (8, 9, 9, 114), (8, 9, 9, 117),
  (8, 9, 9, 118), (8, 9, 9, 120), (8, 9, 9, 122), (8, 9, 9, 123),
  (8, 9, 9, 125), (8, 9, 9, 126), (8, 9, 9, 129), (8, 9, 9, 132),
  (8, 9, 9, 136), (8, 9, 16, 75), (8, 9, 9, 138), (8, 9, 10, 132),
  (8, 9, 9, 140), (8, 9, 10, 134), (8, 9, 9, 144), (9, 10, 10, 134),
  (9, 10, 11, 116), (9, 10, 10, 136), (9, 10, 10, 138), (9, 10, 11, 121),
  (9, 10, 10, 140), (9, 10, 11, 123), (9, 10, 10, 146), (9, 10, 10, 149),
  (9, 10, 10, 150), (9, 10, 10, 153), (9, 10, 10, 155), (9, 10, 10, 156),
  (9, 10, 10, 157)
]

private lemma table_ok : checkTable 2 table = true := by decide +kernel

private lemma table_len : table.length = 149 := by decide +kernel

private lemma pow_length_le_prod (p : ℕ) (L : List ℕ) (h : ∀ q ∈ L, p ≤ q) :
    p ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun q hq => h q (by simp [hq])))

private lemma triple_mem_candidates (k ja jb jc : ℕ) (hk : 2 ≤ k)
    (hab : ja ≤ jb) (hbc : jb ≤ jc) (hjc : jc < 408) (hjak : ja + k < 408)
    (hlo : (P.getD (ja + k - 1) 0) ^ 2 ≤ P.getD ja 0 * P.getD jb 0 * P.getD jc 0)
    (hhi : P.getD ja 0 * P.getD jb 0 * P.getD jc 0 < (P.getD (ja + k) 0) ^ 2) :
    P.getD ja 0 * P.getD jb 0 * P.getD jc 0 ∈ candidates k := by
  set a := P.getD ja 0
  set b := P.getD jb 0
  set c := P.getD jc 0
  set n := a * b * c
  have ha := (P_spec ja (by omega)).1
  have hb := (P_spec jb (by omega)).1
  have hc := (P_spec jc hjc).1
  have hale : a ≤ b := P_mono hab (by omega)
  have hble : b ≤ c := P_mono hbc hjc
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hc2 : 2 ≤ c := hc.two_le
  have hn1 : 1 < n := by
    have : 2 * 2 * 2 ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha2 hb2) hc2
    omega
  have hnp : ¬ n.Prime :=
    Nat.not_prime_mul (by have : 2 * 2 ≤ a * b := Nat.mul_le_mul ha2 hb2; omega) hc.ne_one
  have hmin : n.minFac = a := by
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hle : n.minFac ≤ a :=
      Nat.minFac_le_of_dvd ha2 (dvd_mul_of_dvd_left (dvd_mul_right a b) c)
    have hdvd : n.minFac ∣ a * b * c := Nat.minFac_dvd n
    rcases hmp.dvd_mul.mp hdvd with hab_d | hc_d
    · rcases hmp.dvd_mul.mp hab_d with ha_d | hb_d
      · exact (Nat.prime_dvd_prime_iff_eq hmp ha).mp ha_d
      · have := (Nat.prime_dvd_prime_iff_eq hmp hb).mp hb_d; omega
    · have := (Nat.prime_dvd_prime_iff_eq hmp hc).mp hc_d; omega
  have hroot : n.minFac ≤ n.sqrt := by
    rw [hmin]
    exact Nat.le_sqrt'.2 (by
      have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a hale
      have h2 : a * b ≤ a * b * c := Nat.le_mul_of_pos_right _ hc.pos
      simpa [sq] using h1.trans h2)
  have hcnt_lo : ja + k ≤ n.sqrt.primeCounting := by
    have hsq_lo : P.getD (ja + k - 1) 0 ≤ n.sqrt := Nat.le_sqrt'.2 hlo
    have hpm := P_spec (ja + k - 1) (by omega)
    have hpc : (P.getD (ja + k - 1) 0).primeCounting = ja + k := by
      change Nat.count Nat.Prime (P.getD (ja + k - 1) 0 + 1) = ja + k
      rw [Nat.count_succ, if_pos hpm.1]
      have := hpm.2
      change Nat.count Nat.Prime (P.getD (ja + k - 1) 0) = ja + k - 1 at this
      omega
    exact hpc ▸ Nat.monotone_primeCounting hsq_lo
  have hcnt_hi : n.sqrt.primeCounting ≤ ja + k := by
    have hsq_hi : n.sqrt < P.getD (ja + k) 0 := Nat.sqrt_lt'.2 hhi
    have hm := Nat.monotone_primeCounting' (show n.sqrt + 1 ≤ P.getD (ja + k) 0 by omega)
    have hpc := (P_spec (ja + k) hjak).2
    change Nat.primeCounting' (n.sqrt + 1) ≤ ja + k
    omega
  have hcard : ((Nat.primesLE n.sqrt).filter (fun p => n.minFac ≤ p)).card = k := by
    rw [OMA.R_oeis_a247834_R2.rank_eq hroot, hmin, Nat.primeCounting_sub_one]
    have ha_cnt : a.primeCounting' = ja := (P_spec ja (by omega)).2
    omega
  have hn2 : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
    rw [OMA.R_oeis_a247834_R2.semiprime_iff hn1, hmin]
    have hdiv : a * b * c / a = b * c := by
      rw [Nat.mul_assoc]; exact Nat.mul_div_cancel_left (b * c) ha.pos
    rw [hdiv]
    exact Nat.not_prime_mul hb.ne_one hc.ne_one
  exact ⟨hn1, hnp, hroot, hcard, hn2⟩

private lemma prove_main : OMA.R_oeis_a247834_R2_H3_R1_H1_R1.H1 := by
  intro k m hhi hlo hm _ hcap h4
  set p := m.minFac
  have hm1 : 1 < m := hm.1
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp4 : p ^ 4 ≤ m := by
    have hall : ∀ q ∈ m.primeFactorsList, p ≤ q := fun q hq =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
        (Nat.dvd_of_mem_primeFactorsList hq)
    have h1 := pow_length_le_prod p m.primeFactorsList hall
    have h2 : p ^ 4 ≤ p ^ m.primeFactorsList.length := Nat.pow_le_pow_right hp.pos h4
    have h3 : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
    omega
  by_cases hk1 : k = 1
  · subst hk1
    have hle8 : m ≤ 8 := OMA.R_oeis_a247834_R2.smallest_class.2 hm
    have hp2 : 2 ≤ m.minFac := (Nat.minFac_prime (by have := hm.1; omega)).two_le
    have h16 : 2 ^ 4 ≤ m := le_trans (Nat.pow_le_pow_left hp2 4) hp4
    omega
  have hk2 : 2 ≤ k := by omega
  have hm_lt : m < 64 ^ 7 := by
    have h64 : 64 * k ^ 3 ≤ 64 ^ 7 := by
      have : k ^ 3 ≤ 300 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    omega
  have hp_lt_1451 : p < 1451 := by
    by_contra hge; push Not at hge
    have : 1451 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hge 4
    omega
  have hp2_le_sqrt : p ^ 2 ≤ m.sqrt :=
    Nat.le_sqrt'.2 (by calc (p ^ 2) ^ 2 = p ^ 4 := by ring
      _ ≤ m := hp4)
  have hrank_sub : m.sqrt.primeCounting - p.primeCounting' = k := by
    have hr := OMA.R_oeis_a247834_R2.rank_eq hm.2.2.1
    rw [Nat.primeCounting_sub_one] at hr
    exact hr.symm.trans hm.2.2.2.1
  have hpc_le : p.primeCounting' ≤ m.sqrt.primeCounting := by
    have h1 : p - 1 ≤ m.sqrt := le_trans (Nat.sub_le p 1) hm.2.2.1
    have h2 := Nat.monotone_primeCounting h1
    rwa [Nat.primeCounting_sub_one] at h2
  have hrank : m.sqrt.primeCounting = p.primeCounting' + k := by omega
  have hp_small : p < P.getD 15 0 := by
    have hP_icap : P.getD 15 0 = 53 := by decide +kernel
    rw [hP_icap]
    by_contra hge; push Not at hge
    have hsq : 2809 ≤ m.sqrt := by
      have : 53 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      omega
    have hP_cap : P.getD 407 0 = 2801 := by decide +kernel
    have hP_229 : P.getD 229 0 = 1451 := by decide +kernel
    have hcnt_lo : 408 ≤ m.sqrt.primeCounting := by
      have h1 : P.getD 407 0 ≤ m.sqrt := by omega
      have hspec := P_spec 407 (by omega)
      have hpc : (P.getD 407 0).primeCounting = 408 := by
        change Nat.count Nat.Prime (P.getD 407 0 + 1) = 408
        rw [Nat.count_succ, if_pos hspec.1]
        exact congrArg (· + 1) hspec.2
      exact hpc ▸ Nat.monotone_primeCounting h1
    have hcnt_hi : p.primeCounting' ≤ 229 := by
      have h1 := Nat.monotone_primeCounting' (show p ≤ P.getD 229 0 by omega)
      have h2 := (P_spec 229 (by omega)).2
      omega
    omega
  obtain ⟨i, hi_lt, hPi⟩ := P_mem_of_prime hp (by omega) hp_small
  obtain ⟨imax, ja, jb, jc, himax, hab, hbc, hjc, hjak, himaxk, hgap, hbound, hlo_t, hhi_t⟩ :=
    checkTable_spec 2 table table_ok k hk2 (by rw [table_len]; omega)
  have hsqrt_lt : m.sqrt < P.getD (i + k) 0 := by
    by_contra hge; push Not at hge
    have hspec := P_spec (i + k) (by omega)
    have hpc : (P.getD (i + k) 0).primeCounting = i + k + 1 := by
      change Nat.count Nat.Prime (P.getD (i + k) 0 + 1) = i + k + 1
      rw [Nat.count_succ, if_pos hspec.1]
      exact congrArg (· + 1) hspec.2
    have hm_cnt := Nat.monotone_primeCounting hge
    have hp_cnt : p.primeCounting' = i := by rw [← hPi]; exact (P_spec i (by omega)).2
    omega
  have hi_le : i ≤ imax := by
    by_contra hgt; push Not at hgt
    have hg := hgap i hgt hi_lt
    rw [hPi] at hg
    omega
  have hsqrt_lt_bound : m.sqrt < P.getD (imax + k) 0 :=
    lt_of_lt_of_le hsqrt_lt (P_mono (by omega) himaxk)
  have hm_lt_bound : m < (P.getD (imax + k) 0) ^ 2 := Nat.sqrt_lt'.1 hsqrt_lt_bound
  refine ⟨P.getD ja 0, P.getD jb 0, P.getD jc 0,
    (P_spec ja (by omega)).1, (P_spec jb (by omega)).1, (P_spec jc hjc).1,
    P_mono hab (by omega), P_mono hbc hjc, ?_, ?_⟩
  · omega
  · exact triple_mem_candidates k ja jb jc hk2 hab hbc hjc hjak hlo_t hhi_t

end OMA.P_a247834_H1

theorem OMA.solution : OMA.R_oeis_a247834_R2_H3_R1_H1_R1.H1 := OMA.P_a247834_H1.prove_main
