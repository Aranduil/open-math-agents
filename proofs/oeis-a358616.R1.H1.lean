import OMAReductions.R_oeis_a358616_R1

/-!
# First Zeros in the Gilbreath Array for Positions 2 through 10

We certify the first 338 primes (`p_0 = 2` through `p_337 = 2273`) via exact
trial division by the 16 primes `≤ 53` (`53^2 = 2809 > 2273`), and then step
the Gilbreath difference array through checkpoints up to row `328` via
`decide +kernel` to exhibit explicit first-zero witness rows
`n = 2, 3, 16, 19, 24, 94, 74, 8, 328` for positions `k = 2, ..., 10`.
-/

namespace OeisA358616H1

private def smallPrimes16 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def noDiv (k : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs =>
    if k < q * q then true
    else if k % q == 0 then false
    else noDiv k qs

private def isPrime16 (k : ℕ) : Bool :=
  decide (2 ≤ k) && noDiv k smallPrimes16

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSorted (b :: rest)

private lemma pairwise_of_isSorted : ∀ L : List ℕ, isSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := pairwise_of_isSorted (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, hrest⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp hrest).1 x hx')

private theorem smallPrimes16_sorted_chk : isSorted smallPrimes16 = true := by
  decide +kernel

private theorem smallPrimes16_ge2_chk : smallPrimes16.all (fun q => decide (2 ≤ q)) = true := by
  decide +kernel

private theorem smallPrimes16_complete_chk :
    (List.range' 2 52).all (fun d =>
      decide (d ∈ smallPrimes16) ||
      smallPrimes16.any (fun q => decide (q < d) && decide (d % q = 0))) = true := by
  decide +kernel

private lemma noDiv_spec (k : ℕ) (qs : List ℕ) (hsorted : qs.Pairwise (· < ·))
    (hnd : noDiv k qs = true) :
    ∀ q ∈ qs, q * q ≤ k → k % q ≠ 0 := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    unfold noDiv at hnd
    have hlt_all : ∀ r ∈ rest, q < r := (List.pairwise_cons.mp hsorted).1
    have hrest_sorted : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hsorted).2
    by_cases hbig : k < q * q
    · intro r hr hr2
      rcases List.mem_cons.mp hr with rfl | hr'
      · omega
      · have hqr := hlt_all r hr'
        have hsq : q * q ≤ r * r := Nat.mul_le_mul hqr.le hqr.le
        omega
    · rw [if_neg hbig] at hnd
      by_cases hmod : k % q = 0
      · simp [hmod] at hnd
      · simp only [beq_iff_eq, hmod, ↓reduceIte] at hnd
        intro r hr hr2
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hmod
        · exact ih hrest_sorted hnd r hr' hr2

private lemma noDiv_of_prime (k : ℕ) (hk : k.Prime) (qs : List ℕ)
    (hge2 : ∀ q ∈ qs, 2 ≤ q) : noDiv k qs = true := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    unfold noDiv
    by_cases hbig : k < q * q
    · rw [if_pos hbig]
    · rw [if_neg hbig]
      have hq2 : 2 ≤ q := hge2 q (List.mem_cons_self ..)
      have hqk : q < k := by
        have h2 : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq2
        omega
      have hndvd : ¬ q ∣ k := fun hd => by
        rcases hk.eq_one_or_self_of_dvd q hd with h1 | h2 <;> omega
      have hmod : k % q ≠ 0 := fun hm => hndvd (Nat.dvd_of_mod_eq_zero hm)
      simp only [beq_iff_eq, hmod, ↓reduceIte]
      exact ih (fun r hr => hge2 r (List.mem_cons_of_mem q hr))

private lemma prime_mem_smallPrimes16 {p : ℕ} (hp : p.Prime) (hlt : p < 54) :
    p ∈ smallPrimes16 := by
  have hmem : p ∈ List.range' 2 52 := by
    rw [List.mem_range']
    have := hp.two_le
    exact ⟨p - 2, by omega, by omega⟩
  have h := List.all_eq_true.mp smallPrimes16_complete_chk p hmem
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hin | hany
  · exact hin
  · exfalso
    rw [List.any_eq_true] at hany
    obtain ⟨q, hq_mem, hq_cond⟩ := hany
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq_cond
    have hq2 : 2 ≤ q :=
      decide_eq_true_eq.mp (List.all_eq_true.mp smallPrimes16_ge2_chk q hq_mem)
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hq_cond.2
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h2 <;> omega

private lemma isPrime16_iff {k : ℕ} (hk : k < 2809) :
    isPrime16 k = true ↔ k.Prime := by
  unfold isPrime16
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hk2, hnd⟩
    by_contra hnp
    let q := k.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ k := Nat.minFac_dvd k
    have hq_sq : q * q ≤ k := by simpa [sq, q] using Nat.minFac_sq_le_self (by omega) hnp
    have hq_lt : q < 54 := by
      by_contra h
      have h54 : 54 * 54 ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hq_in : q ∈ smallPrimes16 := prime_mem_smallPrimes16 hq_prime hq_lt
    have hmod := noDiv_spec k smallPrimes16 (pairwise_of_isSorted _ smallPrimes16_sorted_chk)
      hnd q hq_in hq_sq
    exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)
  · intro hp
    refine ⟨hp.two_le, noDiv_of_prime k hp smallPrimes16 ?_⟩
    intro q hq
    exact decide_eq_true_eq.mp (List.all_eq_true.mp smallPrimes16_ge2_chk q hq)

private def pList : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
    811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
    1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
    1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
    1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
    1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
    1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
    1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
    1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
    2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273
  ]

private def checkPrimesList (cur : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (cur ≤ p) &&
    decide (p < 2809) &&
    isPrime16 p &&
    (List.range' cur (p - cur)).all (fun x => !isPrime16 x) &&
    checkPrimesList (p + 1) rest

private theorem pList_ok : checkPrimesList 0 pList = true := by
  decide +kernel

private theorem pList_len : pList.length = 338 := by
  decide +kernel

private lemma count_prime_eq_of_none (a b : ℕ) (hab : a ≤ b)
    (hnone : ∀ x, a ≤ x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases hlt : a ≤ b
    · rw [Nat.count_succ, if_neg (hnone b hlt (by omega)), add_zero]
      exact ih hlt (fun x hx1 hx2 => hnone x hx1 (by omega))
    · have : a = b + 1 := by omega
      subst this; rfl

private lemma checkPrimesList_spec :
    ∀ (ps : List ℕ) (cur c : ℕ),
      Nat.count Nat.Prime cur = c →
      checkPrimesList cur ps = true →
      ∀ i < ps.length, Nat.nth Nat.Prime (c + i) = ps.getD i 0 := by
  intro ps
  induction ps with
  | nil =>
    intro cur c _ _ i hi
    simp at hi
  | cons p rest ih =>
    intro cur c hc hchk i hi
    simp only [checkPrimesList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hcur_p, hp_lt⟩, hp_chk⟩, hnone_chk⟩, hrest_chk⟩
    have hp : p.Prime := (isPrime16_iff hp_lt).mp hp_chk
    have hnone : ∀ x, cur ≤ x → x < p → ¬ x.Prime := by
      intro x hx1 hx2 hxp
      have hx_mem : x ∈ List.range' cur (p - cur) := by
        rw [List.mem_range']
        exact ⟨x - cur, by omega, by omega⟩
      have hf := List.all_eq_true.mp hnone_chk x hx_mem
      rw [Bool.not_eq_true'] at hf
      have ht := (isPrime16_iff (by omega)).mpr hxp
      rw [hf] at ht
      exact Bool.false_ne_true ht
    have hcp : Nat.count Nat.Prime p = c :=
      (count_prime_eq_of_none cur p hcur_p hnone).trans hc
    cases i with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      rw [← hcp]
      exact Nat.nth_count hp
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ]
      have hc_succ : Nat.count Nat.Prime (p + 1) = c + 1 := by
        rw [Nat.count_succ, if_pos hp, hcp]
      have hrec := ih (p + 1) (c + 1) hc_succ hrest_chk j (by omega)
      rw [show c + (j + 1) = (c + 1) + j by omega]
      exact hrec

private lemma nth_prime_eq_pList {i : ℕ} (hi : i < 338) :
    Nat.nth Nat.Prime i = pList.getD i 0 := by
  have h := checkPrimesList_spec pList 0 0 (by simp) pList_ok i (by rw [pList_len]; exact hi)
  simpa using h

private def diffRow : List ℕ → List ℕ
  | a :: b :: rest => Nat.dist b a :: diffRow (b :: rest)
  | _ => []

private lemma diffRow_length : ∀ L : List ℕ, (diffRow L).length = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [diffRow, List.length_cons]
    have ih := diffRow_length (b :: rest)
    simp only [List.length_cons] at ih
    omega

private lemma diffRow_getD :
    ∀ (L : List ℕ) (j : ℕ), j + 1 < L.length →
      (diffRow L).getD j 0 = Nat.dist (L.getD (j + 1) 0) (L.getD j 0)
  | [], _, hj => by simp at hj
  | [_], _, hj => by simp at hj
  | a :: b :: rest, 0, _ => by simp [diffRow]
  | a :: b :: rest, j + 1, hj => by
    simp only [diffRow, List.getD_cons_succ]
    simp only [List.length_cons] at hj
    exact diffRow_getD (b :: rest) j (by simp only [List.length_cons]; omega)

private def gRow : ℕ → List ℕ → List ℕ
  | 0, L => L
  | n + 1, L => gRow n (diffRow L)

private lemma gRow_add (m n : ℕ) : ∀ L : List ℕ, gRow (m + n) L = gRow n (gRow m L) := by
  induction m with
  | zero => intro L; simp [gRow]
  | succ m ih =>
    intro L
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact ih (diffRow L)

private lemma gRow_succ (n : ℕ) (L : List ℕ) : gRow (n + 1) L = diffRow (gRow n L) := by
  rw [gRow_add n 1 L]
  rfl

private lemma gRow_length (n : ℕ) : ∀ L : List ℕ, (gRow n L).length = L.length - n := by
  induction n with
  | zero => intro L; simp [gRow]
  | succ n ih =>
    intro L
    rw [gRow_succ, diffRow_length, ih]
    omega

private lemma gRow_getD (n : ℕ) :
    ∀ j : ℕ, n + j < 338 → (gRow n pList).getD j 0 = OMA.S_oeis_a358616.row n j := by
  induction n with
  | zero =>
    intro j hj
    simp only [gRow, OMA.S_oeis_a358616.row]
    exact (nth_prime_eq_pList (by omega)).symm
  | succ n ih =>
    intro j hj
    rw [gRow_succ, diffRow_getD]
    · rw [ih (j + 1) (by omega), ih j (by omega)]
      rfl
    · rw [gRow_length, pList_len]
      omega

private def checkFirstZero (k : ℕ) (r : List ℕ) : Bool :=
  (r.getD (k - 1) 1 == 0) &&
  (List.range (k - 1)).all (fun j => r.getD j 0 != 0)

private lemma witness_of_check {n k : ℕ} {r : List ℕ}
    (hr : gRow n pList = r) (hbound : n + k ≤ 338) (hk : 1 ≤ k)
    (hchk : checkFirstZero k r = true) :
    OMA.S_oeis_a358616.row n (k - 1) = 0 ∧
      ∀ j : ℕ, j < k - 1 → OMA.S_oeis_a358616.row n j ≠ 0 := by
  simp only [checkFirstZero, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, ne_eq] at hchk
  rcases hchk with ⟨hz, hne⟩
  constructor
  · rw [← gRow_getD n (k - 1) (by omega), hr]
    have hlt : k - 1 < r.length := by
      rw [← hr, gRow_length, pList_len]; omega
    rw [List.getD_eq_getElem _ _ hlt] at hz ⊢
    exact hz
  · intro j hj
    rw [← gRow_getD n j (by omega), hr]
    exact hne j hj

private def row2 : List ℕ :=
  [
    1, 0, 2, 2, 2, 2, 2, 2, 4, 4, 2, 2, 2, 2, 0, 4, 4, 2, 2, 4, 2, 2, 2, 4,
    2, 2, 2, 2, 10, 10, 2, 4, 8, 8, 4, 0, 2, 2, 0, 4, 8, 8, 2, 2, 10, 0, 8, 2,
    2, 2, 4, 8, 4, 0, 0, 4, 4, 2, 2, 8, 4, 10, 2, 2, 10, 8, 4, 8, 2, 2, 2, 2,
    0, 2, 2, 2, 4, 4, 2, 8, 8, 8, 4, 2, 2, 2, 4, 2, 2, 8, 4, 4, 4, 4, 2, 6,
    10, 16, 12, 4, 4, 0, 4, 4, 4, 4, 0, 4, 4, 0, 2, 2, 10, 2, 8, 2, 2, 0, 4, 10,
    8, 2, 2, 2, 2, 2, 2, 2, 0, 2, 4, 2, 2, 4, 4, 10, 4, 2, 10, 8, 8, 2, 2, 8,
    4, 10, 2, 2, 10, 10, 2, 2, 16, 16, 4, 2, 2, 4, 2, 0, 8, 10, 2, 0, 2, 2, 6, 8,
    2, 4, 8, 8, 4, 4, 8, 8, 8, 4, 12, 14, 2, 2, 2, 0, 2, 2, 0, 16, 20, 8, 2, 2,
    4, 0, 2, 4, 8, 2, 0, 4, 4, 6, 2, 8, 16, 2, 2, 4, 4, 2, 2, 2, 8, 10, 4, 28,
    28, 0, 2, 10, 8, 4, 10, 2, 2, 2, 2, 4, 2, 4, 6, 2, 8, 2, 2, 2, 2, 6, 0, 4,
    4, 6, 2, 2, 2, 4, 4, 4, 10, 10, 2, 4, 2, 2, 4, 4, 4, 10, 14, 2, 2, 22, 20, 2,
    8, 2, 10, 8, 2, 2, 0, 0, 12, 12, 2, 2, 10, 2, 2, 4, 8, 2, 8, 2, 2, 2, 2, 8,
    2, 6, 0, 12, 16, 14, 14, 20, 16, 2, 2, 2, 2, 2, 4, 2, 4, 8, 8, 4, 4, 4, 6, 10,
    2, 2, 8, 2, 10, 14, 14, 4, 2, 2, 8, 2, 10, 6, 20, 2, 2, 8, 14, 2, 4, 8, 14, 2
  ]

private theorem step_2 : gRow 2 pList = row2 := by
  decide +kernel

private theorem gRow_2_eq : gRow 2 pList = row2 := step_2

private def row3 : List ℕ :=
  [
    1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 4, 0, 2, 0, 2, 2, 0, 0, 2, 2,
    0, 0, 0, 8, 0, 8, 2, 4, 0, 4, 4, 2, 0, 2, 4, 4, 0, 6, 0, 8, 10, 8, 6, 0,
    0, 2, 4, 4, 4, 0, 4, 0, 2, 0, 6, 4, 6, 8, 0, 8, 2, 4, 4, 6, 0, 0, 0, 2,
    2, 0, 0, 2, 0, 2, 6, 0, 0, 4, 2, 0, 0, 2, 2, 0, 6, 4, 0, 0, 0, 2, 4, 4,
    6, 4, 8, 0, 4, 4, 0, 0, 0, 4, 4, 0, 4, 2, 0, 8, 8, 6, 6, 0, 2, 4, 6, 2,
    6, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 6, 6, 2, 8, 2, 0, 6, 0, 6, 4,
    6, 8, 0, 8, 0, 8, 0, 14, 0, 12, 2, 0, 2, 2, 2, 8, 2, 8, 2, 2, 0, 4, 2, 6,
    2, 4, 0, 4, 0, 4, 0, 0, 4, 8, 2, 12, 0, 0, 2, 2, 0, 2, 16, 4, 12, 6, 0, 2,
    4, 2, 2, 4, 6, 2, 4, 0, 2, 4, 6, 8, 14, 0, 2, 0, 2, 0, 0, 6, 2, 6, 24, 0,
    28, 2, 8, 2, 4, 6, 8, 0, 0, 0, 2, 2, 2, 2, 4, 6, 6, 0, 0, 0, 4, 6, 4, 0,
    2, 4, 0, 0, 2, 0, 0, 6, 0, 8, 2, 2, 0, 2, 0, 0, 6, 4, 12, 0, 20, 2, 18, 6,
    6, 8, 2, 6, 0, 2, 0, 12, 0, 10, 0, 8, 8, 0, 2, 4, 6, 6, 6, 0, 0, 0, 6, 6,
    4, 6, 12, 4, 2, 0, 6, 4, 14, 0, 0, 0, 0, 2, 2, 2, 4, 0, 4, 0, 0, 2, 4, 8,
    0, 6, 6, 8, 4, 0, 10, 2, 0, 6, 6, 8, 4, 14, 18, 0, 6, 6, 12, 2, 4, 6, 12
  ]

private theorem step_3 : gRow 1 row2 = row3 := by
  decide +kernel

private theorem gRow_3_eq : gRow 3 pList = row3 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, gRow_add, gRow_2_eq, step_3]

private def row8 : List ℕ :=
  [
    1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 4, 6,
    8, 6, 2, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 4, 2, 2, 0, 0, 2, 0,
    2, 2, 4, 2, 2, 2, 2, 0, 0, 2, 6, 4, 4, 0, 2, 0, 2, 4, 0, 2, 2, 0, 0, 2,
    0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2,
    2, 0, 0, 4, 4, 4, 4, 4, 2, 2, 4, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 0, 4,
    6, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 4, 4, 2, 6, 6,
    6, 0, 6, 6, 4, 2, 4, 4, 4, 6, 4, 4, 6, 6, 6, 4, 2, 4, 0, 2, 2, 2, 0, 0,
    2, 0, 4, 0, 0, 2, 2, 0, 8, 8, 10, 10, 2, 8, 8, 6, 8, 0, 2, 2, 4, 2, 0, 0,
    2, 2, 2, 0, 2, 0, 2, 4, 4, 0, 8, 4, 12, 2, 0, 2, 2, 10, 6, 0, 6, 16, 14, 14,
    16, 4, 2, 2, 2, 0, 4, 0, 0, 0, 2, 0, 2, 2, 2, 4, 0, 2, 0, 2, 0, 2, 0, 0,
    0, 0, 2, 0, 2, 2, 2, 4, 2, 0, 0, 0, 0, 2, 0, 2, 0, 4, 4, 4, 4, 6, 8, 2,
    0, 0, 4, 6, 8, 8, 0, 4, 2, 4, 2, 2, 4, 2, 4, 2, 0, 6, 6, 2, 2, 0, 0, 0,
    0, 0, 2, 0, 4, 6, 2, 10, 12, 0, 0, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 2, 4,
    2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 4, 2, 2, 2, 4, 0, 2, 0
  ]

private theorem step_8 : gRow 5 row3 = row8 := by
  decide +kernel

private theorem gRow_8_eq : gRow 8 pList = row8 := by
  rw [show (8 : ℕ) = 3 + 5 by decide, gRow_add, gRow_3_eq, step_8]

private def row16 : List ℕ :=
  [
    1, 2, 2, 0, 2, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0,
    2, 0, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0,
    2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 0, 2,
    2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2,
    0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 2,
    0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 2, 2,
    2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0,
    2, 0, 2, 2, 2, 2, 2, 2, 4, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0,
    2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2,
    0, 0, 0, 2, 0, 2, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0,
    2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 4, 2,
    2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 2, 2, 2,
    0, 0, 2, 2, 2, 2, 2, 8, 10, 2, 0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2,
    2, 2, 2, 0, 0, 0, 2, 2, 2, 0
  ]

private theorem step_16 : gRow 8 row8 = row16 := by
  decide +kernel

private theorem gRow_16_eq : gRow 16 pList = row16 := by
  rw [show (16 : ℕ) = 8 + 8 by decide, gRow_add, gRow_8_eq, step_16]

private def row19 : List ℕ :=
  [
    1, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2,
    0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0,
    2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2,
    0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0,
    2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0,
    2, 2, 0, 0, 0, 2, 0, 2, 4, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2,
    2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 2,
    2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 2,
    0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0,
    0, 2, 0, 0, 6, 2, 2, 0, 6, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0,
    2, 0, 2, 2, 0, 2, 2
  ]

private theorem step_19 : gRow 3 row16 = row19 := by
  decide +kernel

private theorem gRow_19_eq : gRow 19 pList = row19 := by
  rw [show (19 : ℕ) = 16 + 3 by decide, gRow_add, gRow_16_eq, step_19]

private def row24 : List ℕ :=
  [
    1, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0,
    0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0,
    0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0,
    0, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0,
    2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2,
    2, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0, 0, 2,
    0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2,
    2, 0, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 0, 2,
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 0, 2,
    0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2,
    0, 0, 2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0,
    0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2,
    2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0,
    0, 2
  ]

private theorem step_24 : gRow 5 row19 = row24 := by
  decide +kernel

private theorem gRow_24_eq : gRow 24 pList = row24 := by
  rw [show (24 : ℕ) = 19 + 5 by decide, gRow_add, gRow_19_eq, step_24]

private def row74 : List ℕ :=
  [
    1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0,
    2, 2, 2, 2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2,
    0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 2, 0,
    0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2,
    0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2,
    2, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 2,
    0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2,
    2, 0, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 0,
    0, 2, 0, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2,
    0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0,
    0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2
  ]

private theorem step_74 : gRow 50 row24 = row74 := by
  decide +kernel

private theorem gRow_74_eq : gRow 74 pList = row74 := by
  rw [show (74 : ℕ) = 24 + 50 by decide, gRow_add, gRow_24_eq, step_74]

private def row94 : List ℕ :=
  [
    1, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 0, 2, 0, 2,
    2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 2,
    2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2,
    0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0,
    0, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 0,
    0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0, 0, 2, 0,
    2, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 0,
    0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2,
    0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0,
    2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 2,
    0, 2, 0, 2
  ]

private theorem step_94 : gRow 20 row74 = row94 := by
  decide +kernel

private theorem gRow_94_eq : gRow 94 pList = row94 := by
  rw [show (94 : ℕ) = 74 + 20 by decide, gRow_add, gRow_74_eq, step_94]

private def row170 : List ℕ :=
  [
    1, 2, 2, 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2,
    2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0,
    2, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 2,
    2, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0,
    0, 0, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2, 2,
    0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 0, 2, 0, 2, 0, 2, 2,
    0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2
  ]

private theorem step_170 : gRow 76 row94 = row170 := by
  decide +kernel

private theorem gRow_170_eq : gRow 170 pList = row170 := by
  rw [show (170 : ℕ) = 94 + 76 by decide, gRow_add, gRow_94_eq, step_170]

private def row250 : List ℕ :=
  [
    1, 0, 2, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0,
    0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0,
    0, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2
  ]

private theorem step_250 : gRow 80 row170 = row250 := by
  decide +kernel

private theorem gRow_250_eq : gRow 250 pList = row250 := by
  rw [show (250 : ℕ) = 170 + 80 by decide, gRow_add, gRow_170_eq, step_250]

private def row328 : List ℕ :=
  [
    1, 2, 2, 2, 2, 2, 2, 2, 2, 0
  ]

private theorem step_328 : gRow 78 row250 = row328 := by
  decide +kernel

private theorem gRow_328_eq : gRow 328 pList = row328 := by
  rw [show (328 : ℕ) = 250 + 78 by decide, gRow_add, gRow_250_eq, step_328]

private theorem chk_k2 : checkFirstZero 2 row2 = true := by
  decide +kernel

private theorem chk_k3 : checkFirstZero 3 row3 = true := by
  decide +kernel

private theorem chk_k4 : checkFirstZero 4 row16 = true := by
  decide +kernel

private theorem chk_k5 : checkFirstZero 5 row19 = true := by
  decide +kernel

private theorem chk_k6 : checkFirstZero 6 row24 = true := by
  decide +kernel

private theorem chk_k7 : checkFirstZero 7 row94 = true := by
  decide +kernel

private theorem chk_k8 : checkFirstZero 8 row74 = true := by
  decide +kernel

private theorem chk_k9 : checkFirstZero 9 row8 = true := by
  decide +kernel

private theorem chk_k10 : checkFirstZero 10 row328 = true := by
  decide +kernel

end OeisA358616H1

theorem OMA.solution : OMA.R_oeis_a358616_R1.H1 := by
  intro k hk1 hk2
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
    omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, OeisA358616H1.witness_of_check OeisA358616H1.gRow_2_eq (by omega) (by omega) OeisA358616H1.chk_k2⟩
  · exact ⟨3, OeisA358616H1.witness_of_check OeisA358616H1.gRow_3_eq (by omega) (by omega) OeisA358616H1.chk_k3⟩
  · exact ⟨16, OeisA358616H1.witness_of_check OeisA358616H1.gRow_16_eq (by omega) (by omega) OeisA358616H1.chk_k4⟩
  · exact ⟨19, OeisA358616H1.witness_of_check OeisA358616H1.gRow_19_eq (by omega) (by omega) OeisA358616H1.chk_k5⟩
  · exact ⟨24, OeisA358616H1.witness_of_check OeisA358616H1.gRow_24_eq (by omega) (by omega) OeisA358616H1.chk_k6⟩
  · exact ⟨94, OeisA358616H1.witness_of_check OeisA358616H1.gRow_94_eq (by omega) (by omega) OeisA358616H1.chk_k7⟩
  · exact ⟨74, OeisA358616H1.witness_of_check OeisA358616H1.gRow_74_eq (by omega) (by omega) OeisA358616H1.chk_k8⟩
  · exact ⟨8, OeisA358616H1.witness_of_check OeisA358616H1.gRow_8_eq (by omega) (by omega) OeisA358616H1.chk_k9⟩
  · exact ⟨328, OeisA358616H1.witness_of_check OeisA358616H1.gRow_328_eq (by omega) (by omega) OeisA358616H1.chk_k10⟩
