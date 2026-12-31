import OMAReductions.R_oeis_a214196_R1_H1_R1_H1_R1

-- Step oeis-a214196.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a214196.R1.H1.R1.H1.R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d035e8fcb607408d32390cd6fa4c1bc8f6eefea0/reductions/oeis-a214196.R1.H1.R1.H1.R1.lean
-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://lefttosolve.com/r/169735
-- Source: https://lefttosolve.com/r/136245
-- Credit: Zhi-Wei Sun (statement)
-- Source: https://oeis.org/A214196
-- Credit: @para1lel (R1 prime table argument)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b094f58ed819de1ff0777182568bb0cbb4a816f/reductions/oeis-a214196.R1.lean
-- Credit: Gemini Neon (proof draft), GPT-6 (data, review and corrections)

namespace OMA_oeis_a214196_H1

private def primes254 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,
   127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,
   251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,
   389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,
   541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,
   677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,
   839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,
   1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,
   1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,
   1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,
   1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,
   1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609]

/-! ### 1. Constructive primality checker -/

private def hasNoDivisorFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else hasNoDivisorFrom n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else hasNoDivisorFrom n 2 n

private lemma hasNoDivisorFrom_eq_true (n : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → n ≤ d + fuel →
      hasNoDivisorFrom n d fuel = true →
      ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, hd, hle, _, m, hdm, hmm => by
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    have : d < d * d := by nlinarith
    omega
  | fuel + 1, d, hd, hle, h, m, hdm, hmm => by
    unfold hasNoDivisorFrom at h
    split_ifs at h with h1 h2
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · by_cases hmd : m = d
      · subst hmd
        intro hdvd
        have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact hasNoDivisorFrom_eq_true n fuel (d + 1) (by omega) (by omega) h m (by omega) hmm

private lemma hasNoDivisorFrom_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → hasNoDivisorFrom n d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    unfold hasNoDivisorFrom
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdd : d * d ≤ n := Nat.le_of_not_lt h1
      have hdn : d < n := by nlinarith
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      exact (Nat.prime_def_lt'.mp hn).2 d hd hdn hdvd
    · exact hasNoDivisorFrom_of_prime hn fuel (d + 1) (by omega)

private lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    unfold isPrimeB at h
    split_ifs at h with hlt
    · rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm2 hmn hdvd => ?_⟩
      obtain ⟨k, rfl⟩ := hdvd
      have hk2 : 2 ≤ k := by
        by_contra hk
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> omega
      by_cases hmk : m ≤ k
      · exact hasNoDivisorFrom_eq_true (m * k) (m * k) 2 (by omega) (by omega) h m hm2
          (Nat.mul_le_mul_left m hmk) (dvd_mul_right m k)
      · exact hasNoDivisorFrom_eq_true (m * k) (m * k) 2 (by omega) (by omega) h k hk2
          (Nat.mul_le_mul_right k (by omega)) (dvd_mul_left k m)
  · intro hn
    unfold isPrimeB
    have h2 : ¬ n < 2 := by have := hn.two_le; omega
    simp [h2]
    exact hasNoDivisorFrom_of_prime hn n 2 (by omega)

/-! ### 2. Constructive certification of `Nat.nth Nat.Prime` for `primes254` -/

private def checkPrimes : List ℕ → ℕ → ℕ → Bool
  | ps, 0, _ => ps.isEmpty
  | [], _ + 1, _ => true
  | p :: rest, fuel + 1, n =>
    if n < p then
      !isPrimeB n && checkPrimes (p :: rest) fuel (n + 1)
    else if n == p then
      isPrimeB n && checkPrimes rest fuel (n + 1)
    else
      false

private lemma checkPrimes_spec :
    ∀ (fuel : ℕ) (ps : List ℕ) (n : ℕ),
      checkPrimes ps fuel n = true →
      ∀ k < ps.length, Nat.nth Nat.Prime (Nat.count Nat.Prime n + k) = ps[k]!
  | 0, ps, _, h, k, hk => by
    simp [checkPrimes] at h
    subst h
    simp at hk
  | fuel + 1, [], _, _, k, hk => by
    simp at hk
  | fuel + 1, p :: rest, n, h, k, hk => by
    unfold checkPrimes at h
    split_ifs at h with hlt heq
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      have hnp : ¬ n.Prime := by
        intro hp
        have := (isPrimeB_iff n).mpr hp
        rw [h.1] at this
        simp at this
      have hcnt : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n := by
        rw [Nat.count_succ, if_neg hnp, add_zero]
      rw [← hcnt]
      exact checkPrimes_spec fuel (p :: rest) (n + 1) h.2 k hk
    · simp only [Bool.and_eq_true] at h
      have hnp : n = p := by simpa using heq
      have hp : n.Prime := (isPrimeB_iff n).mp h.1
      have hcnt : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 := by
        rw [Nat.count_succ, if_pos hp]
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem!_cons_zero]
        rw [Nat.nth_count hp, hnp]
      | succ k' =>
        have hk' : k' < rest.length := by simpa using hk
        have heq_idx : Nat.count Nat.Prime n + (k' + 1) = Nat.count Nat.Prime (n + 1) + k' := by
          omega
        rw [heq_idx]
        simpa using checkPrimes_spec fuel rest (n + 1) h.2 k' hk'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma checkPrimes_primes254 : checkPrimes primes254 1610 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
private lemma primes254_length : primes254.length = 254 := by decide +kernel

private lemma nth_prime_eq_primes254 (k : ℕ) (hk : k < 254) :
    Nat.nth Nat.Prime k = primes254[k]! := by
  have h := checkPrimes_spec 1610 primes254 0 checkPrimes_primes254 k
    (by rw [primes254_length]; exact hk)
  simpa [Nat.count_zero] using h

/-! ### 3. Prefix products mod `q` and distinctness certification -/

private def prefixModsAux (q : ℕ) : ℕ → List ℕ → List ℕ
  | acc, [] => [acc]
  | acc, p :: rest => acc :: prefixModsAux q ((acc * p) % q) rest

private def prefixMods (ps : List ℕ) (q hi : ℕ) : List ℕ :=
  prefixModsAux q (1 % q) ((ps.drop 1).take (hi - 1))

private def noDupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupB xs

private lemma noDupB_spec :
    ∀ (l : List ℕ), noDupB l = true →
      ∀ a b, a < b → b < l.length → l[a]! ≠ l[b]!
  | [], _, _, _, _, hb => by simp at hb
  | x :: xs, h, a, b, hab, hb => by
    simp only [noDupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
        intro heq
        have hb' : b' < xs.length := by simpa using hb
        have hmem : xs[b']! ∈ xs := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hb']
          simp [List.getElem_mem]
        rw [← heq] at hmem
        have : xs.contains x = true := List.contains_iff_mem.mpr hmem
        rw [h.1] at this
        simp at this
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.getElem!_cons_succ]
        exact noDupB_spec xs h.2 a' b' (by omega) (by simpa using hb)

private lemma prefixModsAux_length (q : ℕ) :
    ∀ (acc : ℕ) (l : List ℕ), (prefixModsAux q acc l).length = l.length + 1
  | _, [] => rfl
  | acc, p :: rest => by
    simp [prefixModsAux, prefixModsAux_length]

private lemma prefixModsAux_get (q : ℕ) :
    ∀ (l : List ℕ) (x m : ℕ), m ≤ l.length →
      (prefixModsAux q (x % q) l)[m]! =
        (x * ∏ k ∈ Finset.range m, l[k]!) % q
  | [], x, m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [prefixModsAux]
  | p :: rest, x, 0, _ => by
    simp [prefixModsAux]
  | p :: rest, x, m + 1, hm => by
    simp only [prefixModsAux, List.getElem!_cons_succ]
    rw [Nat.mod_mul_mod]
    have hm' : m ≤ rest.length := by simpa using hm
    rw [prefixModsAux_get q rest (x * p) m hm']
    rw [Finset.prod_range_succ']
    simp [mul_assoc, mul_comm, mul_left_comm]

private lemma prefixMods_get (q hi m : ℕ) (hhi : 1 ≤ hi) (hhi254 : hi ≤ 254) (hm : m < hi) :
    (prefixMods primes254 q hi)[m]! =
      (∏ k ∈ Finset.Ico 1 (m + 1), Nat.nth Nat.Prime k) % q := by
  unfold prefixMods
  set l := (primes254.drop 1).take (hi - 1)
  have hl_len : l.length = hi - 1 := by
    simp [l, primes254_length]
    omega
  have hm_le : m ≤ l.length := by omega
  rw [prefixModsAux_get q l 1 m hm_le, one_mul]
  congr 1
  have hprod : ∏ k ∈ Finset.range m, l[k]! =
      ∏ k ∈ Finset.range m, Nat.nth Nat.Prime (k + 1) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hk1 : k + 1 < 254 := by omega
    rw [nth_prime_eq_primes254 (k + 1) hk1]
    have hkl : k < hi - 1 := by omega
    simp [l, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hkl]
  rw [hprod]
  clear hprod hm hm_le hl_len
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Finset.prod_range_succ, Finset.prod_Ico_succ_top (by omega : 1 ≤ m' + 1), ih]

private lemma no_subprod_one_of_noDup (q hi : ℕ) (hhi : 1 ≤ hi) (hhi254 : hi ≤ 254)
    (hnd : noDupB (prefixMods primes254 q hi) = true) :
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ hi →
      ¬ (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD q] := by
  intro i j hi1 hij hjhi hmod
  have hlen : (prefixMods primes254 q hi).length = hi := by
    unfold prefixMods
    rw [prefixModsAux_length]
    simp [primes254_length]
    omega
  have hne := noDupB_spec _ hnd (i - 1) (j - 1) (by omega) (by omega)
  rw [prefixMods_get q hi (i - 1) hhi hhi254 (by omega),
      prefixMods_get q hi (j - 1) hhi hhi254 (by omega)] at hne
  have hi_eq : i - 1 + 1 = i := by omega
  have hj_eq : j - 1 + 1 = j := by omega
  rw [hi_eq, hj_eq] at hne
  apply hne
  have hsplit : (∏ k ∈ Finset.Ico 1 i, Nat.nth Nat.Prime k) *
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) =
      ∏ k ∈ Finset.Ico 1 j, Nat.nth Nat.Prime k :=
    Finset.prod_Ico_consecutive (fun k => Nat.nth Nat.Prime k) hi1 (by omega)
  rw [← hsplit]
  have h1 : (∏ k ∈ Finset.Ico 1 i, Nat.nth Nat.Prime k) *
      (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡
      (∏ k ∈ Finset.Ico 1 i, Nat.nth Nat.Prime k) * 1 [MOD q] :=
    hmod.mul_left _
  simpa [Nat.ModEq] using h1.symm

/-! ### 4. Interval helper -/

private lemma check_interval {lo hi q logVal : ℕ}
    (hlo1 : 1 ≤ lo) (hhi254 : hi ≤ 254)
    (hq_prime : isPrimeB q = true)
    (hq_ge : (primes254.take hi).all (· ≤ q) = true)
    (hq_le : q ≤ lo ^ 2 / (logVal + 1))
    (hnd : noDupB (prefixMods primes254 q hi) = true)
    (hlog : ∀ n, lo ≤ n → n ≤ hi → n.log2 = logVal) :
    ∀ n, lo ≤ n → n ≤ hi →
      ∃ q' : ℕ, q'.Prime ∧ Nat.nth Nat.Prime (n - 1) ≤ q' ∧
        q' ≤ n ^ 2 / (n.log2 + 1) ∧
        ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
          ¬ (∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k) ≡ 1 [MOD q'] := by
  intro n hlo hhi
  refine ⟨q, (isPrimeB_iff q).mp hq_prime, ?_, ?_, ?_⟩
  · rw [nth_prime_eq_primes254 (n - 1) (by omega)]
    have hlt : n - 1 < (primes254.take hi).length := by
      simp [primes254_length]; omega
    have hmem : (primes254.take hi)[n - 1] ∈ primes254.take hi := List.getElem_mem hlt
    have hall := List.all_eq_true.mp hq_ge _ hmem
    have hget : primes254[n - 1]! = (primes254.take hi)[n - 1] := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [primes254_length]; omega : n - 1 < primes254.length)]
    rw [hget]
    simpa using hall
  · rw [hlog n hlo hhi]
    exact le_trans hq_le (Nat.div_le_div_right (Nat.pow_le_pow_left hlo 2))
  · intro i j hi1 hij hjn
    exact no_subprod_one_of_noDup q hi (by omega) hhi254 hnd i j hi1 hij (le_trans hjn hhi)

private lemma log2_eq_6 {n : ℕ} (h1 : 64 ≤ n) (h2 : n < 128) : n.log2 = 6 := by
  have hge : 6 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlt : n.log2 < 7 := (Nat.log2_lt (by omega)).mpr (by omega)
  omega

private lemma log2_eq_7 {n : ℕ} (h1 : 128 ≤ n) (h2 : n < 256) : n.log2 = 7 := by
  have hge : 7 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlt : n.log2 < 8 := (Nat.log2_lt (by omega)).mpr (by omega)
  omega

end OMA_oeis_a214196_H1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a214196_R1_H1_R1_H1_R1.H1 := by
  intro n h104 h254
  by_cases h1 : n ≤ 112
  · exact OMA_oeis_a214196_H1.check_interval (lo := 104) (hi := 112) (q := 1531) (logVal := 6)
      (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_6 (by omega) (by omega)) n h104 h1
  · by_cases h2 : n ≤ 127
    · exact OMA_oeis_a214196_H1.check_interval (lo := 113) (hi := 127) (q := 1747) (logVal := 6)
        (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_6 (by omega) (by omega)) n (by omega) h2
    · by_cases h3 : n ≤ 147
      · exact OMA_oeis_a214196_H1.check_interval (lo := 128) (hi := 147) (q := 1747) (logVal := 7)
          (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_7 (by omega) (by omega)) n (by omega) h3
      · by_cases h4 : n ≤ 167
        · exact OMA_oeis_a214196_H1.check_interval (lo := 148) (hi := 167) (q := 2671) (logVal := 7)
            (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_7 (by omega) (by omega)) n (by omega) h4
        · by_cases h5 : n ≤ 190
          · exact OMA_oeis_a214196_H1.check_interval (lo := 168) (hi := 190) (q := 2953) (logVal := 7)
              (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_7 (by omega) (by omega)) n (by omega) h5
          · by_cases h6 : n ≤ 209
            · exact OMA_oeis_a214196_H1.check_interval (lo := 191) (hi := 209) (q := 4259) (logVal := 7)
                (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_7 (by omega) (by omega)) n (by omega) h6
            · by_cases h7 : n ≤ 232
              · exact OMA_oeis_a214196_H1.check_interval (lo := 210) (hi := 232) (q := 5419) (logVal := 7)
                  (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                  (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_7 (by omega) (by omega)) n (by omega) h7
              · by_cases h8 : n ≤ 238
                · exact OMA_oeis_a214196_H1.check_interval (lo := 233) (hi := 238) (q := 5839) (logVal := 7)
                    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_7 (by omega) (by omega)) n (by omega) h8
                · exact OMA_oeis_a214196_H1.check_interval (lo := 239) (hi := 254) (q := 7013) (logVal := 7)
                    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
                    (fun _ ha hb => OMA_oeis_a214196_H1.log2_eq_7 (by omega) (by omega)) n (by omega) h254
