import OMAReductions.R_oeis_a050216_R1_H2_R1_H2_R1

-- Proof oeis-a050216.R1.H2.R1.H2.R1.H1:
-- Every n ∈ (200, 400] has 4 explicit primes q₁ < q₂ < q₃ < q₄ strictly between
-- prime(n)^2 and prime(n+1)^2 (max q₄ = 7513147 < 2749^2), certified via 28 prime-count blocks
-- and 8 trial-division prime chunks (≤ 2741) in 20 chunks of 10 (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a050216

private def basePrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
private def isPrimeBase (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 2800) && basePrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))
private lemma isPrimeBase_iff {p : ℕ} (hp : p ≤ 2800) : isPrimeBase p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 53 := by
      by_contra hgt
      have : (53 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ basePrimes := by
      have : ∀ q : ℕ, q ≤ 53 → q ∈ basePrimes ∨ ¬ q.Prime := by
        intro q hq; interval_cases q <;> decide
      exact (this p.minFac hm_le).resolve_right (not_not.mpr hm_prime)
    rcases hall p.minFac hm_mem with heq | hmod
    · rw [← heq] at hm_sq; nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro h
    simp only [isPrimeBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨h.two_le, hp⟩, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    · refine Or.inr ?_
      have hqp : q.Prime := (by decide : ∀ r ∈ basePrimes, r.Prime) q hq
      intro hmod
      rcases h.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · have := hqp.two_le; omega
      · exact heq h2.symm

private def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
private def sp1 : List ℕ := [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]
private def sp2 : List ℕ := [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]
private def sp3 : List ℕ := [877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]
private def sp4 : List ℕ := [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583]
private def sp5 : List ℕ := [1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]
private def sp6 : List ℕ := [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357]
private def sp7 : List ℕ := [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]
private lemma cov_0 : (List.range' 0 100).all (fun q => !isPrimeBase q || (sp0.any (· == q))) = true := by decide
private lemma cov_1 : (List.range' 100 100).all (fun q => !isPrimeBase q || (sp0.any (· == q))) = true := by decide
private lemma cov_2 : (List.range' 200 100).all (fun q => !isPrimeBase q || (sp0.any (· == q) || sp1.any (· == q))) = true := by decide
private lemma cov_3 : (List.range' 300 100).all (fun q => !isPrimeBase q || (sp1.any (· == q))) = true := by decide
private lemma cov_4 : (List.range' 400 100).all (fun q => !isPrimeBase q || (sp1.any (· == q))) = true := by decide
private lemma cov_5 : (List.range' 500 100).all (fun q => !isPrimeBase q || (sp1.any (· == q) || sp2.any (· == q))) = true := by decide
private lemma cov_6 : (List.range' 600 100).all (fun q => !isPrimeBase q || (sp2.any (· == q))) = true := by decide
private lemma cov_7 : (List.range' 700 100).all (fun q => !isPrimeBase q || (sp2.any (· == q))) = true := by decide
private lemma cov_8 : (List.range' 800 100).all (fun q => !isPrimeBase q || (sp2.any (· == q) || sp3.any (· == q))) = true := by decide
private lemma cov_9 : (List.range' 900 100).all (fun q => !isPrimeBase q || (sp3.any (· == q))) = true := by decide
private lemma cov_10 : (List.range' 1000 100).all (fun q => !isPrimeBase q || (sp3.any (· == q))) = true := by decide
private lemma cov_11 : (List.range' 1100 100).all (fun q => !isPrimeBase q || (sp3.any (· == q))) = true := by decide
private lemma cov_12 : (List.range' 1200 100).all (fun q => !isPrimeBase q || (sp3.any (· == q) || sp4.any (· == q))) = true := by decide
private lemma cov_13 : (List.range' 1300 100).all (fun q => !isPrimeBase q || (sp4.any (· == q))) = true := by decide
private lemma cov_14 : (List.range' 1400 100).all (fun q => !isPrimeBase q || (sp4.any (· == q))) = true := by decide
private lemma cov_15 : (List.range' 1500 100).all (fun q => !isPrimeBase q || (sp4.any (· == q) || sp5.any (· == q))) = true := by decide
private lemma cov_16 : (List.range' 1600 100).all (fun q => !isPrimeBase q || (sp5.any (· == q))) = true := by decide
private lemma cov_17 : (List.range' 1700 100).all (fun q => !isPrimeBase q || (sp5.any (· == q))) = true := by decide
private lemma cov_18 : (List.range' 1800 100).all (fun q => !isPrimeBase q || (sp5.any (· == q))) = true := by decide
private lemma cov_19 : (List.range' 1900 100).all (fun q => !isPrimeBase q || (sp5.any (· == q) || sp6.any (· == q))) = true := by decide
private lemma cov_20 : (List.range' 2000 100).all (fun q => !isPrimeBase q || (sp6.any (· == q))) = true := by decide
private lemma cov_21 : (List.range' 2100 100).all (fun q => !isPrimeBase q || (sp6.any (· == q))) = true := by decide
private lemma cov_22 : (List.range' 2200 100).all (fun q => !isPrimeBase q || (sp6.any (· == q))) = true := by decide
private lemma cov_23 : (List.range' 2300 100).all (fun q => !isPrimeBase q || (sp6.any (· == q) || sp7.any (· == q))) = true := by decide
private lemma cov_24 : (List.range' 2400 100).all (fun q => !isPrimeBase q || (sp7.any (· == q))) = true := by decide
private lemma cov_25 : (List.range' 2500 100).all (fun q => !isPrimeBase q || (sp7.any (· == q))) = true := by decide
private lemma cov_26 : (List.range' 2600 100).all (fun q => !isPrimeBase q || (sp7.any (· == q))) = true := by decide
private lemma cov_27 : (List.range' 2700 49).all (fun q => !isPrimeBase q || (sp7.any (· == q))) = true := by decide
private def noDivChunk (l : List ℕ) (n : ℕ) : Bool := l.all (fun q => decide (n % q ≠ 0))
private lemma nd_iff {l : List ℕ} {n : ℕ} : noDivChunk l n = true ↔ ∀ q ∈ l, n % q ≠ 0 := by simp [noDivChunk]
private def isPrimeBig (n : ℕ) : Bool := decide (2750 ≤ n ∧ n ≤ 7513147) && noDivChunk sp0 n && noDivChunk sp1 n && noDivChunk sp2 n && noDivChunk sp3 n && noDivChunk sp4 n && noDivChunk sp5 n && noDivChunk sp6 n && noDivChunk sp7 n
private lemma isPrimeBig_prime {n : ℕ} (h : isPrimeBig n = true) : n.Prime := by
  simp only [isPrimeBig, Bool.and_eq_true, decide_eq_true_eq, nd_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : n.minFac ≤ 2748 := by
    by_contra hgt
    have : (2748 + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm_base : isPrimeBase n.minFac = true := (isPrimeBase_iff (by omega)).mpr hm_prime
  have hm_mem : n.minFac ∈ sp0 ∨ n.minFac ∈ sp1 ∨ n.minFac ∈ sp2 ∨ n.minFac ∈ sp3 ∨
      n.minFac ∈ sp4 ∨ n.minFac ∈ sp5 ∨ n.minFac ∈ sp6 ∨ n.minFac ∈ sp7 := by
    have hblk : n.minFac / 100 < 28 := by omega
    interval_cases hbn : n.minFac / 100
    · have hc := List.all_eq_true.mp cov_0 n.minFac (List.mem_range'.mpr ⟨n.minFac - 0, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inl hr
    · have hc := List.all_eq_true.mp cov_1 n.minFac (List.mem_range'.mpr ⟨n.minFac - 100, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inl hr
    · have hc := List.all_eq_true.mp cov_2 n.minFac (List.mem_range'.mpr ⟨n.minFac - 200, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
    · have hc := List.all_eq_true.mp cov_3 n.minFac (List.mem_range'.mpr ⟨n.minFac - 300, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inl hr)
    · have hc := List.all_eq_true.mp cov_4 n.minFac (List.mem_range'.mpr ⟨n.minFac - 400, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inl hr)
    · have hc := List.all_eq_true.mp cov_5 n.minFac (List.mem_range'.mpr ⟨n.minFac - 500, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl hr))
    · have hc := List.all_eq_true.mp cov_6 n.minFac (List.mem_range'.mpr ⟨n.minFac - 600, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inl hr))
    · have hc := List.all_eq_true.mp cov_7 n.minFac (List.mem_range'.mpr ⟨n.minFac - 700, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inl hr))
    · have hc := List.all_eq_true.mp cov_8 n.minFac (List.mem_range'.mpr ⟨n.minFac - 800, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · have hc := List.all_eq_true.mp cov_9 n.minFac (List.mem_range'.mpr ⟨n.minFac - 900, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · have hc := List.all_eq_true.mp cov_10 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1000, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · have hc := List.all_eq_true.mp cov_11 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1100, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · have hc := List.all_eq_true.mp cov_12 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1200, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · have hc := List.all_eq_true.mp cov_13 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1300, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · have hc := List.all_eq_true.mp cov_14 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1400, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · have hc := List.all_eq_true.mp cov_15 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1500, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
    · have hc := List.all_eq_true.mp cov_16 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1600, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
    · have hc := List.all_eq_true.mp cov_17 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1700, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
    · have hc := List.all_eq_true.mp cov_18 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1800, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
    · have hc := List.all_eq_true.mp cov_19 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1900, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
    · have hc := List.all_eq_true.mp cov_20 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2000, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
    · have hc := List.all_eq_true.mp cov_21 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2100, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
    · have hc := List.all_eq_true.mp cov_22 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2200, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
    · have hc := List.all_eq_true.mp cov_23 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2300, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr)))))))
    · have hc := List.all_eq_true.mp cov_24 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2400, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr)))))))
    · have hc := List.all_eq_true.mp cov_25 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2500, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr)))))))
    · have hc := List.all_eq_true.mp cov_26 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2600, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr)))))))
    · have hc := List.all_eq_true.mp cov_27 n.minFac (List.mem_range'.mpr ⟨n.minFac - 2700, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr)))))))
  have hmod0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hm_mem with h | h | h | h | h | h | h | h
  · exact h0 _ h hmod0
  · exact h1 _ h hmod0
  · exact h2 _ h hmod0
  · exact h3 _ h hmod0
  · exact h4 _ h hmod0
  · exact h5 _ h hmod0
  · exact h6 _ h hmod0
  · exact h7 _ h hmod0

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 2800) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + (List.range' lo len).countP isPrimeBase := by
  induction len generalizing lo with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.countP_cons, show lo + (k + 1) = (lo + 1) + k by omega, ih (lo + 1) (by omega), Nat.count_succ]
    by_cases hp : isPrimeBase lo = true
    · have hpr : lo.Prime := (isPrimeBase_iff (by omega)).mp hp
      simp [hp, hpr]; omega
    · have hnp : ¬ lo.Prime := fun hpr => hp ((isPrimeBase_iff (by omega)).mpr hpr)
      simp [hp, hnp]

private lemma step_pc (lo len c : ℕ) (hc : (List.range' lo len).countP isPrimeBase = c) (hhi : lo + len ≤ 2800) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by rw [count_add_eq lo len hhi, hc]

private lemma pc_0 : (List.range' 0 100).countP isPrimeBase = 25 := by decide
private lemma pc_1 : (List.range' 100 100).countP isPrimeBase = 21 := by decide
private lemma pc_2 : (List.range' 200 100).countP isPrimeBase = 16 := by decide
private lemma pc_3 : (List.range' 300 100).countP isPrimeBase = 16 := by decide
private lemma pc_4 : (List.range' 400 100).countP isPrimeBase = 17 := by decide
private lemma pc_5 : (List.range' 500 100).countP isPrimeBase = 14 := by decide
private lemma pc_6 : (List.range' 600 100).countP isPrimeBase = 16 := by decide
private lemma pc_7 : (List.range' 700 100).countP isPrimeBase = 14 := by decide
private lemma pc_8 : (List.range' 800 100).countP isPrimeBase = 15 := by decide
private lemma pc_9 : (List.range' 900 100).countP isPrimeBase = 14 := by decide
private lemma pc_10 : (List.range' 1000 100).countP isPrimeBase = 16 := by decide
private lemma pc_11 : (List.range' 1100 100).countP isPrimeBase = 12 := by decide
private lemma pc_12 : (List.range' 1200 100).countP isPrimeBase = 15 := by decide
private lemma pc_13 : (List.range' 1300 100).countP isPrimeBase = 11 := by decide
private lemma pc_14 : (List.range' 1400 100).countP isPrimeBase = 17 := by decide
private lemma pc_15 : (List.range' 1500 100).countP isPrimeBase = 12 := by decide
private lemma pc_16 : (List.range' 1600 100).countP isPrimeBase = 15 := by decide
private lemma pc_17 : (List.range' 1700 100).countP isPrimeBase = 12 := by decide
private lemma pc_18 : (List.range' 1800 100).countP isPrimeBase = 12 := by decide
private lemma pc_19 : (List.range' 1900 100).countP isPrimeBase = 13 := by decide
private lemma pc_20 : (List.range' 2000 100).countP isPrimeBase = 14 := by decide
private lemma pc_21 : (List.range' 2100 100).countP isPrimeBase = 10 := by decide
private lemma pc_22 : (List.range' 2200 100).countP isPrimeBase = 15 := by decide
private lemma pc_23 : (List.range' 2300 100).countP isPrimeBase = 15 := by decide
private lemma pc_24 : (List.range' 2400 100).countP isPrimeBase = 10 := by decide
private lemma pc_25 : (List.range' 2500 100).countP isPrimeBase = 11 := by decide
private lemma pc_26 : (List.range' 2600 100).countP isPrimeBase = 15 := by decide
private lemma pc_27 : (List.range' 2700 100).countP isPrimeBase = 14 := by decide
private lemma count_0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
private lemma count_100 : Nat.count Nat.Prime 100 = 25 := by rw [step_pc 0 100 25 pc_0 (by omega), count_0]
private lemma count_200 : Nat.count Nat.Prime 200 = 46 := by rw [step_pc 100 100 21 pc_1 (by omega), count_100]
private lemma count_300 : Nat.count Nat.Prime 300 = 62 := by rw [step_pc 200 100 16 pc_2 (by omega), count_200]
private lemma count_400 : Nat.count Nat.Prime 400 = 78 := by rw [step_pc 300 100 16 pc_3 (by omega), count_300]
private lemma count_500 : Nat.count Nat.Prime 500 = 95 := by rw [step_pc 400 100 17 pc_4 (by omega), count_400]
private lemma count_600 : Nat.count Nat.Prime 600 = 109 := by rw [step_pc 500 100 14 pc_5 (by omega), count_500]
private lemma count_700 : Nat.count Nat.Prime 700 = 125 := by rw [step_pc 600 100 16 pc_6 (by omega), count_600]
private lemma count_800 : Nat.count Nat.Prime 800 = 139 := by rw [step_pc 700 100 14 pc_7 (by omega), count_700]
private lemma count_900 : Nat.count Nat.Prime 900 = 154 := by rw [step_pc 800 100 15 pc_8 (by omega), count_800]
private lemma count_1000 : Nat.count Nat.Prime 1000 = 168 := by rw [step_pc 900 100 14 pc_9 (by omega), count_900]
private lemma count_1100 : Nat.count Nat.Prime 1100 = 184 := by rw [step_pc 1000 100 16 pc_10 (by omega), count_1000]
private lemma count_1200 : Nat.count Nat.Prime 1200 = 196 := by rw [step_pc 1100 100 12 pc_11 (by omega), count_1100]
private lemma count_1300 : Nat.count Nat.Prime 1300 = 211 := by rw [step_pc 1200 100 15 pc_12 (by omega), count_1200]
private lemma count_1400 : Nat.count Nat.Prime 1400 = 222 := by rw [step_pc 1300 100 11 pc_13 (by omega), count_1300]
private lemma count_1500 : Nat.count Nat.Prime 1500 = 239 := by rw [step_pc 1400 100 17 pc_14 (by omega), count_1400]
private lemma count_1600 : Nat.count Nat.Prime 1600 = 251 := by rw [step_pc 1500 100 12 pc_15 (by omega), count_1500]
private lemma count_1700 : Nat.count Nat.Prime 1700 = 266 := by rw [step_pc 1600 100 15 pc_16 (by omega), count_1600]
private lemma count_1800 : Nat.count Nat.Prime 1800 = 278 := by rw [step_pc 1700 100 12 pc_17 (by omega), count_1700]
private lemma count_1900 : Nat.count Nat.Prime 1900 = 290 := by rw [step_pc 1800 100 12 pc_18 (by omega), count_1800]
private lemma count_2000 : Nat.count Nat.Prime 2000 = 303 := by rw [step_pc 1900 100 13 pc_19 (by omega), count_1900]
private lemma count_2100 : Nat.count Nat.Prime 2100 = 317 := by rw [step_pc 2000 100 14 pc_20 (by omega), count_2000]
private lemma count_2200 : Nat.count Nat.Prime 2200 = 327 := by rw [step_pc 2100 100 10 pc_21 (by omega), count_2100]
private lemma count_2300 : Nat.count Nat.Prime 2300 = 342 := by rw [step_pc 2200 100 15 pc_22 (by omega), count_2200]
private lemma count_2400 : Nat.count Nat.Prime 2400 = 357 := by rw [step_pc 2300 100 15 pc_23 (by omega), count_2300]
private lemma count_2500 : Nat.count Nat.Prime 2500 = 367 := by rw [step_pc 2400 100 10 pc_24 (by omega), count_2400]
private lemma count_2600 : Nat.count Nat.Prime 2600 = 378 := by rw [step_pc 2500 100 11 pc_25 (by omega), count_2500]
private lemma count_2700 : Nat.count Nat.Prime 2700 = 393 := by rw [step_pc 2600 100 15 pc_26 (by omega), count_2600]
private lemma count_2800 : Nat.count Nat.Prime 2800 = 407 := by rw [step_pc 2700 100 14 pc_27 (by omega), count_2700]
private def blks : List ℕ := [0, 25, 46, 62, 78, 95, 109, 125, 139, 154, 168, 184, 196, 211, 222, 239, 251, 266, 278, 290, 303, 317, 327, 342, 357, 367, 378, 393, 407]
private lemma count_blk (b : ℕ) (hb : b ≤ 28) : Nat.count Nat.Prime (100 * b) = blks.getD b 0 := by
  interval_cases b
  · exact count_0
  · exact count_100
  · exact count_200
  · exact count_300
  · exact count_400
  · exact count_500
  · exact count_600
  · exact count_700
  · exact count_800
  · exact count_900
  · exact count_1000
  · exact count_1100
  · exact count_1200
  · exact count_1300
  · exact count_1400
  · exact count_1500
  · exact count_1600
  · exact count_1700
  · exact count_1800
  · exact count_1900
  · exact count_2000
  · exact count_2100
  · exact count_2200
  · exact count_2300
  · exact count_2400
  · exact count_2500
  · exact count_2600
  · exact count_2700
  · exact count_2800

private def countP50 (lo r : ℕ) : ℕ :=
  if r ≤ 50 then (List.range' lo r).countP isPrimeBase
  else (List.range' lo 50).countP isPrimeBase + (List.range' (lo + 50) (r - 50)).countP isPrimeBase
private lemma countP50_eq (lo r : ℕ) : countP50 lo r = (List.range' lo r).countP isPrimeBase := by
  unfold countP50
  split_ifs with h
  · rfl
  · have hsp : List.range' lo r = List.range' lo 50 ++ List.range' (lo + 50) (r - 50) := by
      have : r = 50 + (r - 50) := by omega
      conv_lhs => rw [this, ← List.range'_append]
    rw [hsp, List.countP_append]

private def checkEntry (n pn pn1 q1 q2 q3 q4 : ℕ) : Bool :=
  decide (pn ≤ 2800 ∧ pn1 ≤ 2800 ∧ pn * pn < q1 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4 ∧ q4 < pn1 * pn1 ∧
    blks.getD (pn / 100) 0 + countP50 (100 * (pn / 100)) (pn % 100) = n - 1 ∧
    blks.getD (pn1 / 100) 0 + countP50 (100 * (pn1 / 100)) (pn1 % 100) = n) &&
  isPrimeBase pn && isPrimeBase pn1 &&
  isPrimeBig q1 && isPrimeBig q2 && isPrimeBig q3 && isPrimeBig q4

private def checkChunk : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, pn, pn1, q1, q2, q3, q4) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n pn pn1 q1 q2 q3 q4 && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ q₁ q₂ q₃ q₄ : ℕ, q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧ q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
      pr n ^ 2 < q₁ ∧ q₄ < pr (n + 1) ^ 2 := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', pn, pn1, q1, q2, q3, q4⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]; unfold checkEntry at hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨⟨⟨⟨hpnle, hpn1le, hlt0, h12, h23, h34, hlt4, hcn, hcn1⟩, hpnb⟩, hpn1b⟩, hq1⟩, hq2⟩, hq3⟩, hq4⟩ := hw
        have hpn : pn.Prime := (isPrimeBase_iff hpnle).mp hpnb
        have hpn1 : pn1.Prime := (isPrimeBase_iff hpn1le).mp hpn1b
        have hcntn : Nat.count Nat.Prime pn = n' - 1 := by
          have hadd := count_add_eq (100 * (pn / 100)) (pn % 100) (by omega)
          rw [show 100 * (pn / 100) + pn % 100 = pn by omega, count_blk (pn / 100) (by omega), ← countP50_eq, hcn] at hadd
          exact hadd
        have hcntn1 : Nat.count Nat.Prime pn1 = n' := by
          have hadd := count_add_eq (100 * (pn1 / 100)) (pn1 % 100) (by omega)
          rw [show 100 * (pn1 / 100) + pn1 % 100 = pn1 by omega, count_blk (pn1 / 100) (by omega), ← countP50_eq, hcn1] at hadd
          exact hadd
        have hprn : pr n' = pn := by change Nat.nth Nat.Prime (n' - 1) = pn; rw [← hcntn]; exact Nat.nth_count hpn
        have hprn1 : pr (n' + 1) = pn1 := by change Nat.nth Nat.Prime n' = pn1; rw [← hcntn1]; exact Nat.nth_count hpn1
        exact ⟨q1, q2, q3, q4, h12, h23, h34, isPrimeBig_prime hq1, isPrimeBig_prime hq2, isPrimeBig_prime hq3, isPrimeBig_prime hq4, by rw [hprn, sq]; exact hlt0, by rw [hprn1, sq]; exact hlt4⟩
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(201,1229,1231,1510469,1510477,1510489,1510493), (202,1231,1237,1515377,1515391,1515413,1515419), (203,1237,1249,1530173,1530197,1530227,1530229), (204,1249,1259,1560007,1560011,1560023,1560037), (205,1259,1277,1585093,1585127,1585147,1585201), (206,1277,1279,1630763,1630771,1630777,1630781), (207,1279,1283,1635863,1635889,1635899,1635913), (208,1283,1289,1646101,1646107,1646111,1646143), (209,1289,1291,1661549,1661557,1661567,1661587), (210,1291,1297,1666711,1666727,1666729,1666733)]
private def tbl1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(211,1297,1301,1682237,1682249,1682251,1682257), (212,1301,1303,1692629,1692637,1692641,1692667), (213,1303,1307,1697827,1697833,1697867,1697869), (214,1307,1319,1708283,1708307,1708321,1708339), (215,1319,1321,1739767,1739791,1739807,1739821), (216,1321,1327,1745057,1745077,1745087,1745111), (217,1327,1361,1760947,1760953,1760959,1760981), (218,1361,1367,1852327,1852363,1852373,1852393), (219,1367,1373,1868693,1868701,1868717,1868719), (220,1373,1381,1885151,1885153,1885159,1885171)]
private def tbl2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(221,1381,1399,1907189,1907203,1907209,1907231), (222,1399,1409,1957243,1957283,1957289,1957301), (223,1409,1423,1985287,1985293,1985303,1985317), (224,1423,1427,2024933,2024977,2025029,2025043), (225,1427,1429,2036339,2036341,2036357,2036387), (226,1429,1433,2042059,2042077,2042083,2042107), (227,1433,1439,2053507,2053517,2053529,2053553), (228,1439,1447,2070737,2070749,2070781,2070793), (229,1447,1451,2093813,2093821,2093827,2093837), (230,1451,1453,2105407,2105413,2105417,2105419)]
private def tbl3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(231,1453,1459,2111231,2111251,2111267,2111303), (232,1459,1471,2128697,2128727,2128733,2128747), (233,1471,1481,2163851,2163859,2163869,2163881), (234,1481,1483,2193371,2193383,2193413,2193419), (235,1483,1487,2199299,2199311,2199313,2199361), (236,1487,1489,2211179,2211211,2211217,2211227), (237,1489,1493,2217143,2217181,2217199,2217211), (238,1493,1499,2229083,2229089,2229103,2229107), (239,1499,1511,2247019,2247029,2247053,2247067), (240,1511,1523,2283137,2283139,2283191,2283227)]
private def tbl4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(241,1523,1531,2319533,2319553,2319593,2319613), (242,1531,1543,2343967,2343989,2343997,2344019), (243,1543,1549,2380853,2380877,2380897,2380907), (244,1549,1553,2399407,2399461,2399477,2399479), (245,1553,1559,2411821,2411833,2411837,2411867), (246,1559,1567,2430487,2430503,2430523,2430539), (247,1567,1571,2455499,2455507,2455511,2455513), (248,1571,1579,2468047,2468069,2468099,2468101), (249,1579,1583,2493259,2493289,2493301,2493329), (250,1583,1597,2505901,2505917,2505983,2505989)]
private def tbl5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(251,1597,1601,2550437,2550467,2550469,2550479), (252,1601,1607,2563207,2563217,2563229,2563237), (253,1607,1609,2582491,2582501,2582543,2582551), (254,1609,1613,2588893,2588897,2588899,2588923), (255,1613,1619,2601773,2601787,2601817,2601821), (256,1619,1621,2621167,2621197,2621207,2621219), (257,1621,1627,2627657,2627671,2627689,2627693), (258,1627,1637,2647133,2647157,2647159,2647163), (259,1637,1657,2679773,2679811,2679841,2679847), (260,1657,1663,2745661,2745697,2745719,2745731)]
private def tbl6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(261,1663,1667,2765579,2765591,2765597,2765617), (262,1667,1669,2778901,2778907,2778911,2778913), (263,1669,1693,2785577,2785579,2785589,2785591), (264,1693,1697,2866261,2866267,2866271,2866277), (265,1697,1699,2879819,2879837,2879843,2879857), (266,1699,1709,2886607,2886619,2886643,2886649), (267,1709,1721,2920691,2920693,2920739,2920751), (268,1721,1723,2961851,2961863,2961877,2961899), (269,1723,1733,2968733,2968747,2968753,2968781), (270,1733,1741,3003307,3003323,3003331,3003337)]
private def tbl7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(271,1741,1747,3031103,3031121,3031129,3031141), (272,1747,1753,3052033,3052037,3052069,3052073), (273,1753,1759,3073013,3073027,3073033,3073051), (274,1759,1777,3094099,3094111,3094123,3094129), (275,1777,1783,3157751,3157771,3157783,3157807), (276,1783,1787,3179107,3179117,3179147,3179173), (277,1787,1789,3193381,3193397,3193423,3193429), (278,1789,1801,3200543,3200551,3200557,3200579), (279,1801,1811,3243613,3243629,3243637,3243649), (280,1811,1823,3279737,3279743,3279763,3279767)]
private def tbl8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(281,1823,1831,3323399,3323447,3323473,3323497), (282,1831,1847,3352571,3352627,3352633,3352639), (283,1847,1861,3411433,3411461,3411493,3411503), (284,1861,1867,3463333,3463357,3463367,3463381), (285,1867,1871,3485701,3485737,3485743,3485753), (286,1871,1873,3500671,3500687,3500689,3500699), (287,1873,1877,3508139,3508147,3508163,3508189), (288,1877,1879,3523141,3523147,3523153,3523159), (289,1879,1889,3530647,3530669,3530671,3530677), (290,1889,1901,3568337,3568361,3568399,3568403)]
private def tbl9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(291,1901,1907,3613807,3613811,3613837,3613847), (292,1907,1913,3636667,3636683,3636709,3636757), (293,1913,1931,3659587,3659611,3659627,3659629), (294,1931,1933,3728779,3728789,3728821,3728861), (295,1933,1949,3736501,3736507,3736541,3736543), (296,1949,1951,3798629,3798631,3798637,3798643), (297,1951,1973,3806423,3806437,3806447,3806501), (298,1973,1979,3892741,3892751,3892753,3892789), (299,1979,1987,3916453,3916459,3916469,3916481), (300,1987,1993,3948173,3948179,3948187,3948223)]
private def tbl10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(301,1993,1997,3972071,3972091,3972103,3972107), (302,1997,1999,3988021,3988027,3988069,3988073), (303,1999,2003,3996007,3996017,3996059,3996067), (304,2003,2011,4012013,4012033,4012037,4012067), (305,2011,2017,4044179,4044217,4044223,4044241), (306,2017,2027,4068301,4068313,4068319,4068329), (307,2027,2029,4108757,4108763,4108801,4108837), (308,2029,2039,4116857,4116887,4116899,4116911), (309,2039,2053,4157563,4157591,4157603,4157611), (310,2053,2063,4214851,4214867,4214879,4214891)]
private def tbl11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(311,2063,2069,4255987,4255997,4256003,4256009), (312,2069,2081,4280767,4280827,4280873,4280879), (313,2081,2083,4330567,4330583,4330589,4330603), (314,2083,2087,4338913,4338923,4338937,4338949), (315,2087,2089,4355573,4355581,4355623,4355639), (316,2089,2099,4363927,4363943,4363969,4363973), (317,2099,2111,4405829,4405831,4405867,4405871), (318,2111,2113,4456327,4456339,4456349,4456357), (319,2113,2129,4464781,4464793,4464799,4464821), (320,2129,2131,4532653,4532657,4532663,4532669)]
private def tbl12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(321,2131,2137,4541183,4541191,4541203,4541219), (322,2137,2141,4566781,4566797,4566803,4566823), (323,2141,2143,4583899,4583903,4583911,4583933), (324,2143,2153,4592453,4592519,4592521,4592531), (325,2153,2161,4635437,4635439,4635457,4635473), (326,2161,2179,4669949,4669961,4669963,4669979), (327,2179,2203,4748047,4748063,4748071,4748077), (328,2203,2207,4853243,4853249,4853273,4853287), (329,2207,2213,4870861,4870867,4870907,4870919), (330,2213,2221,4897379,4897381,4897391,4897397)]
private def tbl13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(331,2221,2237,4932853,4932859,4932881,4932883), (332,2237,2239,5004193,5004217,5004221,5004227), (333,2239,2243,5013133,5013137,5013139,5013179), (334,2243,2251,5031071,5031101,5031121,5031127), (335,2251,2267,5067047,5067079,5067089,5067109), (336,2267,2269,5139301,5139319,5139341,5139347), (337,2269,2273,5148371,5148379,5148463,5148497), (338,2273,2281,5166541,5166563,5166619,5166631), (339,2281,2287,5202971,5202973,5203001,5203039), (340,2287,2293,5230387,5230397,5230399,5230403)]
private def tbl14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(341,2293,2297,5257877,5257883,5257907,5257933), (342,2297,2309,5276233,5276261,5276263,5276279), (343,2309,2311,5331493,5331499,5331511,5331541), (344,2311,2333,5340743,5340749,5340763,5340781), (345,2333,2339,5442893,5442901,5442917,5442937), (346,2339,2341,5470943,5470951,5470961,5470963), (347,2341,2347,5480287,5480291,5480297,5480311), (348,2347,2351,5508469,5508497,5508511,5508551), (349,2351,2357,5527213,5527237,5527241,5527243), (350,2357,2371,5555461,5555491,5555497,5555507)]
private def tbl15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(351,2371,2377,5621653,5621687,5621731,5621753), (352,2377,2381,5650133,5650187,5650189,5650193), (353,2381,2383,5669189,5669203,5669207,5669221), (354,2383,2389,5678713,5678737,5678767,5678773), (355,2389,2393,5707357,5707397,5707399,5707447), (356,2393,2399,5726459,5726477,5726507,5726519), (357,2399,2411,5755207,5755219,5755237,5755261), (358,2411,2417,5812927,5812931,5812943,5812957), (359,2417,2423,5841907,5841961,5841989,5841991), (360,2423,2437,5870939,5870959,5870987,5870993)]
private def tbl16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(361,2437,2441,5938993,5939009,5939023,5939033), (362,2441,2447,5958499,5958503,5958521,5958527), (363,2447,2459,5987819,5987873,5987897,5987899), (364,2459,2467,6046697,6046709,6046727,6046751), (365,2467,2473,6086117,6086123,6086131,6086147), (366,2473,2477,6115741,6115783,6115787,6115807), (367,2477,2503,6135533,6135539,6135553,6135581), (368,2503,2521,6265019,6265067,6265093,6265097), (369,2521,2531,6355457,6355477,6355487,6355493), (370,2531,2539,6405979,6405989,6406051,6406067)]
private def tbl17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(371,2539,2543,6446533,6446569,6446591,6446593), (372,2543,2549,6466853,6466883,6466921,6466937), (373,2549,2551,6497441,6497453,6497461,6497471), (374,2551,2557,6507619,6507623,6507649,6507661), (375,2557,2579,6538267,6538289,6538297,6538309), (376,2579,2591,6651251,6651277,6651317,6651319), (377,2591,2593,6713321,6713323,6713363,6713383), (378,2593,2609,6723667,6723697,6723709,6723719), (379,2609,2617,6806893,6806897,6806903,6806923), (380,2617,2621,6848701,6848707,6848711,6848717)]
private def tbl18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(381,2621,2633,6869647,6869671,6869677,6869689), (382,2633,2647,6932693,6932707,6932743,6932749), (383,2647,2657,7006621,7006627,7006633,7006639), (384,2657,2659,7059683,7059691,7059707,7059719), (385,2659,2663,7070291,7070311,7070333,7070341), (386,2663,2671,7091587,7091599,7091621,7091627), (387,2671,2677,7134251,7134263,7134307,7134311), (388,2677,2683,7166339,7166353,7166371,7166377), (389,2683,2687,7198523,7198537,7198553,7198561), (390,2687,2689,7219973,7219997,7220027,7220033)]
private def tbl19 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(391,2689,2693,7230731,7230749,7230761,7230767), (392,2693,2699,7252253,7252303,7252327,7252363), (393,2699,2707,7284617,7284623,7284631,7284647), (394,2707,2711,7327861,7327871,7327877,7327897), (395,2711,2713,7349527,7349533,7349539,7349609), (396,2713,2719,7360411,7360459,7360469,7360471), (397,2719,2729,7392967,7392991,7393003,7393013), (398,2729,2731,7447459,7447483,7447493,7447499), (399,2731,2741,7458379,7458389,7458403,7458419), (400,2741,2749,7513123,7513139,7513141,7513147)]
private lemma chk0 : checkChunk tbl0 201 10 = true := by decide
private lemma chk1 : checkChunk tbl1 211 10 = true := by decide
private lemma chk2 : checkChunk tbl2 221 10 = true := by decide
private lemma chk3 : checkChunk tbl3 231 10 = true := by decide
private lemma chk4 : checkChunk tbl4 241 10 = true := by decide
private lemma chk5 : checkChunk tbl5 251 10 = true := by decide
private lemma chk6 : checkChunk tbl6 261 10 = true := by decide
private lemma chk7 : checkChunk tbl7 271 10 = true := by decide
private lemma chk8 : checkChunk tbl8 281 10 = true := by decide
private lemma chk9 : checkChunk tbl9 291 10 = true := by decide
private lemma chk10 : checkChunk tbl10 301 10 = true := by decide
private lemma chk11 : checkChunk tbl11 311 10 = true := by decide
private lemma chk12 : checkChunk tbl12 321 10 = true := by decide
private lemma chk13 : checkChunk tbl13 331 10 = true := by decide
private lemma chk14 : checkChunk tbl14 341 10 = true := by decide
private lemma chk15 : checkChunk tbl15 351 10 = true := by decide
private lemma chk16 : checkChunk tbl16 361 10 = true := by decide
private lemma chk17 : checkChunk tbl17 371 10 = true := by decide
private lemma chk18 : checkChunk tbl18 381 10 = true := by decide
private lemma chk19 : checkChunk tbl19 391 10 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a050216_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  if h_0_9 : n ≤ 300 then
    if h_0_4 : n ≤ 250 then
      if h_0_2 : n ≤ 230 then
        if h_0_1 : n ≤ 220 then
          if h_0_0 : n ≤ 210 then
            exact exists_of_checkChunk tbl0 201 10 chk0 n (by omega) (by omega)
          else
            exact exists_of_checkChunk tbl1 211 10 chk1 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl2 221 10 chk2 n (by omega) (by omega)
      else
        if h_3_3 : n ≤ 240 then
          exact exists_of_checkChunk tbl3 231 10 chk3 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl4 241 10 chk4 n (by omega) (by omega)
    else
      if h_5_7 : n ≤ 280 then
        if h_5_6 : n ≤ 270 then
          if h_5_5 : n ≤ 260 then
            exact exists_of_checkChunk tbl5 251 10 chk5 n (by omega) (by omega)
          else
            exact exists_of_checkChunk tbl6 261 10 chk6 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl7 271 10 chk7 n (by omega) (by omega)
      else
        if h_8_8 : n ≤ 290 then
          exact exists_of_checkChunk tbl8 281 10 chk8 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl9 291 10 chk9 n (by omega) (by omega)
  else
    if h_10_14 : n ≤ 350 then
      if h_10_12 : n ≤ 330 then
        if h_10_11 : n ≤ 320 then
          if h_10_10 : n ≤ 310 then
            exact exists_of_checkChunk tbl10 301 10 chk10 n (by omega) (by omega)
          else
            exact exists_of_checkChunk tbl11 311 10 chk11 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl12 321 10 chk12 n (by omega) (by omega)
      else
        if h_13_13 : n ≤ 340 then
          exact exists_of_checkChunk tbl13 331 10 chk13 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl14 341 10 chk14 n (by omega) (by omega)
    else
      if h_15_17 : n ≤ 380 then
        if h_15_16 : n ≤ 370 then
          if h_15_15 : n ≤ 360 then
            exact exists_of_checkChunk tbl15 351 10 chk15 n (by omega) (by omega)
          else
            exact exists_of_checkChunk tbl16 361 10 chk16 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl17 371 10 chk17 n (by omega) (by omega)
      else
        if h_18_18 : n ≤ 390 then
          exact exists_of_checkChunk tbl18 381 10 chk18 n (by omega) (by omega)
        else
          exact exists_of_checkChunk tbl19 391 10 chk19 n (by omega) (by omega)
