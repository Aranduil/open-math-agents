import OMAReductions.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1_H2_R1

-- Proof OeisA233544.conjecture_3.R1.H2.R1.H2.R1.H2.R1.H1:
-- Every odd n ∈ (701, 1402] (350 values) has an explicit r ≥ 1 and k ∈ {r^2, 2r^2}
-- with k + 2 < n and σ₁(k) + φ(n - k)^2 prime (≤ 1865959), certified via
-- sorted factorizations and 5 trial-division prime chunks (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def basePrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
private def isPrimeBase (p : ℕ) : Bool := decide (2 ≤ p ∧ p ≤ 1367) && basePrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))
private lemma isPrimeBase_iff {p : ℕ} (hp : p ≤ 1367) : isPrimeBase p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 37 := by
      by_contra hgt
      have : (37 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ basePrimes := by
      have : ∀ q : ℕ, q ≤ 37 → q ∈ basePrimes ∨ ¬ q.Prime := by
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

private def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193]
private def sp1 : List ℕ := [197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457]
private def sp2 : List ℕ := [461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743]
private def sp3 : List ℕ := [751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]
private def sp4 : List ℕ := [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367]
private lemma cov_0 : (List.range' 0 100).all (fun q => !isPrimeBase q || (sp0.any (· == q))) = true := by decide
private lemma cov_1 : (List.range' 100 100).all (fun q => !isPrimeBase q || (sp0.any (· == q) || sp1.any (· == q))) = true := by decide
private lemma cov_2 : (List.range' 200 100).all (fun q => !isPrimeBase q || (sp1.any (· == q))) = true := by decide
private lemma cov_3 : (List.range' 300 100).all (fun q => !isPrimeBase q || (sp1.any (· == q))) = true := by decide
private lemma cov_4 : (List.range' 400 100).all (fun q => !isPrimeBase q || (sp1.any (· == q) || sp2.any (· == q))) = true := by decide
private lemma cov_5 : (List.range' 500 100).all (fun q => !isPrimeBase q || (sp2.any (· == q))) = true := by decide
private lemma cov_6 : (List.range' 600 100).all (fun q => !isPrimeBase q || (sp2.any (· == q))) = true := by decide
private lemma cov_7 : (List.range' 700 100).all (fun q => !isPrimeBase q || (sp2.any (· == q) || sp3.any (· == q))) = true := by decide
private lemma cov_8 : (List.range' 800 100).all (fun q => !isPrimeBase q || (sp3.any (· == q))) = true := by decide
private lemma cov_9 : (List.range' 900 100).all (fun q => !isPrimeBase q || (sp3.any (· == q))) = true := by decide
private lemma cov_10 : (List.range' 1000 100).all (fun q => !isPrimeBase q || (sp3.any (· == q) || sp4.any (· == q))) = true := by decide
private lemma cov_11 : (List.range' 1100 100).all (fun q => !isPrimeBase q || (sp4.any (· == q))) = true := by decide
private lemma cov_12 : (List.range' 1200 100).all (fun q => !isPrimeBase q || (sp4.any (· == q))) = true := by decide
private lemma cov_13 : (List.range' 1300 68).all (fun q => !isPrimeBase q || (sp4.any (· == q))) = true := by decide
private def noDivChunk (l : List ℕ) (n : ℕ) : Bool := l.all (fun q => decide (n % q ≠ 0))
private lemma nd_iff {l : List ℕ} {n : ℕ} : noDivChunk l n = true ↔ ∀ q ∈ l, n % q ≠ 0 := by simp [noDivChunk]
private def isPrimeBig (n : ℕ) : Bool := decide (1368 ≤ n ∧ n ≤ 1865959) && noDivChunk sp0 n && noDivChunk sp1 n && noDivChunk sp2 n && noDivChunk sp3 n && noDivChunk sp4 n
private lemma isPrimeBig_prime {n : ℕ} (h : isPrimeBig n = true) : n.Prime := by
  simp only [isPrimeBig, Bool.and_eq_true, decide_eq_true_eq, nd_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : n.minFac ≤ 1367 := by
    by_contra hgt
    have : (1367 + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm_base : isPrimeBase n.minFac = true := (isPrimeBase_iff hm_le).mpr hm_prime
  have hm_mem : n.minFac ∈ sp0 ∨ n.minFac ∈ sp1 ∨ n.minFac ∈ sp2 ∨ n.minFac ∈ sp3 ∨ n.minFac ∈ sp4 := by
    have hblk : n.minFac / 100 < 14 := by omega
    interval_cases hbn : n.minFac / 100
    · have hc := List.all_eq_true.mp cov_0 n.minFac (List.mem_range'.mpr ⟨n.minFac - 0, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inl hr
    · have hc := List.all_eq_true.mp cov_1 n.minFac (List.mem_range'.mpr ⟨n.minFac - 100, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
    · have hc := List.all_eq_true.mp cov_2 n.minFac (List.mem_range'.mpr ⟨n.minFac - 200, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inl hr)
    · have hc := List.all_eq_true.mp cov_3 n.minFac (List.mem_range'.mpr ⟨n.minFac - 300, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inl hr)
    · have hc := List.all_eq_true.mp cov_4 n.minFac (List.mem_range'.mpr ⟨n.minFac - 400, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl hr))
    · have hc := List.all_eq_true.mp cov_5 n.minFac (List.mem_range'.mpr ⟨n.minFac - 500, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inl hr))
    · have hc := List.all_eq_true.mp cov_6 n.minFac (List.mem_range'.mpr ⟨n.minFac - 600, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inl hr))
    · have hc := List.all_eq_true.mp cov_7 n.minFac (List.mem_range'.mpr ⟨n.minFac - 700, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · have hc := List.all_eq_true.mp cov_8 n.minFac (List.mem_range'.mpr ⟨n.minFac - 800, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · have hc := List.all_eq_true.mp cov_9 n.minFac (List.mem_range'.mpr ⟨n.minFac - 900, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    · have hc := List.all_eq_true.mp cov_10 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1000, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hr))))
    · have hc := List.all_eq_true.mp cov_11 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1100, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (hr))))
    · have hc := List.all_eq_true.mp cov_12 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1200, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (hr))))
    · have hc := List.all_eq_true.mp cov_13 n.minFac (List.mem_range'.mpr ⟨n.minFac - 1300, by omega, by omega⟩)
      simp only [hm_base, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨r, hr, rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (hr))))
  have hmod0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
  rcases hm_mem with h | h | h | h | h
  · exact h0 _ h hmod0
  · exact h1 _ h hmod0
  · exact h2 _ h hmod0
  · exact h3 _ h hmod0
  · exact h4 _ h hmod0

private def isPrimeAny (n : ℕ) : Bool := if n ≤ 1367 then isPrimeBase n else isPrimeBig n
private lemma prime_of_isPrimeAny {n : ℕ} (h : isPrimeAny n = true) : n.Prime := by
  unfold isPrimeAny at h; split_ifs at h with hle
  · exact (isPrimeBase_iff hle).mp h
  · exact isPrimeBig_prime h

private def prodList : List (ℕ × ℕ) → ℕ | [] => 1 | (p, e) :: r => p ^ e * prodList r
private def phiList : List (ℕ × ℕ) → ℕ | [] => 1 | (p, e) :: r => (p - 1) * p ^ (e - 1) * phiList r
private def sigList : List (ℕ × ℕ) → ℕ | [] => 1 | (p, e) :: r => ((List.range (e + 1)).map (fun i => p ^ i)).sum * sigList r
private def okFact (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: r => decide (lo < p ∧ 0 < e) && isPrimeBase p && okFact p r
private lemma coprime_prodList {q : ℕ} (hq : q.Prime) :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), q ≤ lo → okFact lo fs = true → Nat.Coprime q (prodList fs)
  | _, [], _, _ => Nat.coprime_one_right q
  | lo, (p, e) :: r, hqlo, hok => by
    simp only [okFact, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hlt, _⟩, hpb⟩, hr⟩ := hok
    have hp : p.Prime := (isPrimeBase_iff (by simp [isPrimeBase, Bool.and_eq_true, decide_eq_true_eq] at hpb; exact hpb.1.2)).mp hpb
    exact Nat.Coprime.mul_right (((Nat.coprime_primes hq hp).mpr (by omega)).pow_right e) (coprime_prodList hq p r (by omega) hr)
private lemma phiList_eq :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), okFact lo fs = true → Nat.totient (prodList fs) = phiList fs
  | _, [], _ => by simp [prodList, phiList]
  | lo, (p, e) :: r, hok => by
    simp only [okFact, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨_, he⟩, hpb⟩, hr⟩ := hok
    have hp : p.Prime := (isPrimeBase_iff (by simp [isPrimeBase, Bool.and_eq_true, decide_eq_true_eq] at hpb; exact hpb.1.2)).mp hpb
    have hcop : Nat.Coprime (p ^ e) (prodList r) := (coprime_prodList hp p r (le_refl p) hr).pow_left e
    simp only [prodList, phiList]
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp he, phiList_eq p r hr, mul_comm (p ^ (e - 1)) (p - 1)]
private lemma sigma_prime_pow_eq {p e : ℕ} (hp : p.Prime) :
    σ 1 (p ^ e) = ((List.range (e + 1)).map (fun i => p ^ i)).sum := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k, p ^ i = ((List.range k).map (fun i => p ^ i)).sum := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  simpa using hsum (e + 1)
private lemma sigList_eq :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), okFact lo fs = true → σ 1 (prodList fs) = sigList fs
  | _, [], _ => by simp [prodList, sigList]
  | lo, (p, e) :: r, hok => by
    simp only [okFact, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨_, _⟩, hpb⟩, hr⟩ := hok
    have hp : p.Prime := (isPrimeBase_iff (by simp [isPrimeBase, Bool.and_eq_true, decide_eq_true_eq] at hpb; exact hpb.1.2)).mp hpb
    have hcop : Nat.Coprime (p ^ e) (prodList r) := (coprime_prodList hp p r (le_refl p) hr).pow_left e
    simp only [prodList, sigList]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime_pow_eq hp, sigList_eq p r hr]

private def checkEntry (n tag r : ℕ) (fk fnk : List (ℕ × ℕ)) : Bool :=
  let k := if tag == 0 then r * r else 2 * r * r
  decide (0 < r ∧ k + 2 < n ∧ prodList fk = k ∧ prodList fnk = n - k) &&
  okFact 0 fk && okFact 0 fnk && isPrimeAny (sigList fk + phiList fnk * phiList fnk)

private def checkChunk : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, tag, r, fk, fnk) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n tag r fk fnk && checkChunk rest (lo + 2) c
  | _, _, _ => false

private lemma ok_of_checkChunk (l : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + 2 * len) (hpar : n % 2 = lo % 2) :
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 → Odd (σ 1 k + (n - k).totient ^ 2) → Nat.Prime (σ 1 k + (n - k).totient ^ 2)) := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', tag, r, fk, fnk⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]; unfold checkEntry at hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨hr0, hklt, hpk, hpnk⟩, hokk⟩, hoknk⟩, hpr⟩ := hw
        let k := if tag == 0 then r * r else 2 * r * r
        have hkd : k = r ^ 2 ∨ k = 2 * r ^ 2 := by
          dsimp only [k]
          split_ifs
          · exact Or.inl (by ring)
          · exact Or.inr (by ring)
        have hsig : σ 1 k = sigList fk := by dsimp only [k]; rw [← hpk]; exact sigList_eq 0 fk hokk
        have hphi : (n' - k).totient = phiList fnk := by dsimp only [k]; rw [← hpnk]; exact phiList_eq 0 fnk hoknk
        exact ⟨k, r, hr0, hkd, hklt, fun _ _ => by rw [hsig, hphi, sq]; exact prime_of_isPrimeAny hpr⟩
      · exact ih (n' + 2) c hrest (by omega) (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(703,1,1,[(2,1)],[(701,1)]), (705,1,5,[(2,1), (5,2)],[(5,1), (131,1)]), (707,1,1,[(2,1)],[(3,1), (5,1), (47,1)]), (709,0,2,[(2,2)],[(3,1), (5,1), (47,1)]), (711,0,1,[],[(2,1), (5,1), (71,1)]), (713,0,2,[(2,2)],[(709,1)]), (715,0,2,[(2,2)],[(3,2), (79,1)]), (717,0,4,[(2,4)],[(701,1)]), (719,0,5,[(5,2)],[(2,1), (347,1)]), (721,0,5,[(5,2)],[(2,3), (3,1), (29,1)]), (723,0,3,[(3,2)],[(2,1), (3,1), (7,1), (17,1)]), (725,0,12,[(2,4), (3,2)],[(7,1), (83,1)]), (727,1,1,[(2,1)],[(5,2), (29,1)]), (729,0,3,[(3,2)],[(2,4), (3,2), (5,1)]), (731,0,4,[(2,4)],[(5,1), (11,1), (13,1)]), (733,0,1,[],[(2,2), (3,1), (61,1)]), (735,0,3,[(3,2)],[(2,1), (3,1), (11,2)]), (737,1,3,[(2,1), (3,2)],[(719,1)]), (739,0,1,[],[(2,1), (3,2), (41,1)]), (741,0,10,[(2,2), (5,2)],[(641,1)]), (743,0,2,[(2,2)],[(739,1)]), (745,0,1,[],[(2,3), (3,1), (31,1)]), (747,1,5,[(2,1), (5,2)],[(17,1), (41,1)]), (749,0,5,[(5,2)],[(2,2), (181,1)]), (751,0,4,[(2,4)],[(3,1), (5,1), (7,2)])]
private def tbl1 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(753,1,9,[(2,1), (3,4)],[(3,1), (197,1)]), (755,1,6,[(2,3), (3,2)],[(683,1)]), (757,0,2,[(2,2)],[(3,1), (251,1)]), (759,0,2,[(2,2)],[(5,1), (151,1)]), (761,1,1,[(2,1)],[(3,1), (11,1), (23,1)]), (763,0,2,[(2,2)],[(3,1), (11,1), (23,1)]), (765,0,4,[(2,4)],[(7,1), (107,1)]), (767,0,3,[(3,2)],[(2,1), (379,1)]), (769,0,1,[],[(2,8), (3,1)]), (771,0,1,[],[(2,1), (5,1), (7,1), (11,1)]), (773,0,1,[],[(2,2), (193,1)]), (775,0,2,[(2,2)],[(3,1), (257,1)]), (777,0,1,[],[(2,3), (97,1)]), (779,0,2,[(2,2)],[(5,2), (31,1)]), (781,0,4,[(2,4)],[(3,2), (5,1), (17,1)]), (783,1,1,[(2,1)],[(11,1), (71,1)]), (785,0,11,[(11,2)],[(2,3), (83,1)]), (787,0,1,[],[(2,1), (3,1), (131,1)]), (789,0,3,[(3,2)],[(2,2), (3,1), (5,1), (13,1)]), (791,1,1,[(2,1)],[(3,1), (263,1)]), (793,0,1,[],[(2,3), (3,2), (11,1)]), (795,0,1,[],[(2,1), (397,1)]), (797,0,1,[],[(2,2), (199,1)]), (799,0,4,[(2,4)],[(3,3), (29,1)]), (801,1,1,[(2,1)],[(17,1), (47,1)])]
private def tbl2 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(803,0,1,[],[(2,1), (401,1)]), (805,0,1,[],[(2,2), (3,1), (67,1)]), (807,1,2,[(2,3)],[(17,1), (47,1)]), (809,0,1,[],[(2,3), (101,1)]), (811,0,4,[(2,4)],[(3,1), (5,1), (53,1)]), (813,0,2,[(2,2)],[(809,1)]), (815,0,4,[(2,4)],[(17,1), (47,1)]), (817,0,1,[],[(2,4), (3,1), (17,1)]), (819,0,4,[(2,4)],[(11,1), (73,1)]), (821,0,3,[(3,2)],[(2,2), (7,1), (29,1)]), (823,0,4,[(2,4)],[(3,1), (269,1)]), (825,0,6,[(2,2), (3,2)],[(3,1), (263,1)]), (827,1,3,[(2,1), (3,2)],[(809,1)]), (829,0,1,[],[(2,2), (3,2), (23,1)]), (831,1,4,[(2,5)],[(17,1), (47,1)]), (833,0,1,[],[(2,6), (13,1)]), (835,1,2,[(2,3)],[(827,1)]), (837,0,3,[(3,2)],[(2,2), (3,2), (23,1)]), (839,0,2,[(2,2)],[(5,1), (167,1)]), (841,0,4,[(2,4)],[(3,1), (5,2), (11,1)]), (843,0,1,[],[(2,1), (421,1)]), (845,0,1,[],[(2,2), (211,1)]), (847,0,3,[(3,2)],[(2,1), (419,1)]), (849,0,3,[(3,2)],[(2,3), (3,1), (5,1), (7,1)]), (851,0,3,[(3,2)],[(2,1), (421,1)])]
private def tbl3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(853,0,1,[],[(2,2), (3,1), (71,1)]), (855,0,2,[(2,2)],[(23,1), (37,1)]), (857,1,3,[(2,1), (3,2)],[(839,1)]), (859,0,1,[],[(2,1), (3,1), (11,1), (13,1)]), (861,1,3,[(2,1), (3,2)],[(3,1), (281,1)]), (863,0,1,[],[(2,1), (431,1)]), (865,1,1,[(2,1)],[(863,1)]), (867,1,4,[(2,5)],[(5,1), (167,1)]), (869,0,2,[(2,2)],[(5,1), (173,1)]), (871,0,1,[],[(2,1), (3,1), (5,1), (29,1)]), (873,0,5,[(5,2)],[(2,4), (53,1)]), (875,0,1,[],[(2,1), (19,1), (23,1)]), (877,0,4,[(2,4)],[(3,1), (7,1), (41,1)]), (879,0,2,[(2,2)],[(5,3), (7,1)]), (881,1,1,[(2,1)],[(3,1), (293,1)]), (883,0,2,[(2,2)],[(3,1), (293,1)]), (885,0,1,[],[(2,2), (13,1), (17,1)]), (887,0,11,[(11,2)],[(2,1), (383,1)]), (889,1,4,[(2,5)],[(857,1)]), (891,0,2,[(2,2)],[(887,1)]), (893,0,1,[],[(2,2), (223,1)]), (895,0,4,[(2,4)],[(3,1), (293,1)]), (897,0,1,[],[(2,7), (7,1)]), (899,1,3,[(2,1), (3,2)],[(881,1)]), (901,0,1,[],[(2,2), (3,2), (5,2)])]
private def tbl4 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(903,0,1,[],[(2,1), (11,1), (41,1)]), (905,0,7,[(7,2)],[(2,3), (107,1)]), (907,0,1,[],[(2,1), (3,1), (151,1)]), (909,1,2,[(2,3)],[(17,1), (53,1)]), (911,0,6,[(2,2), (3,2)],[(5,3), (7,1)]), (913,0,2,[(2,2)],[(3,2), (101,1)]), (915,0,4,[(2,4)],[(29,1), (31,1)]), (917,1,4,[(2,5)],[(3,1), (5,1), (59,1)]), (919,0,4,[(2,4)],[(3,1), (7,1), (43,1)]), (921,0,4,[(2,4)],[(5,1), (181,1)]), (923,0,9,[(3,4)],[(2,1), (421,1)]), (925,0,1,[],[(2,2), (3,1), (7,1), (11,1)]), (927,0,4,[(2,4)],[(911,1)]), (929,0,8,[(2,6)],[(5,1), (173,1)]), (931,0,1,[],[(2,1), (3,1), (5,1), (31,1)]), (933,0,1,[],[(2,2), (233,1)]), (935,0,1,[],[(2,1), (467,1)]), (937,0,2,[(2,2)],[(3,1), (311,1)]), (939,0,1,[],[(2,1), (7,1), (67,1)]), (941,0,2,[(2,2)],[(937,1)]), (943,0,3,[(3,2)],[(2,1), (467,1)]), (945,0,1,[],[(2,4), (59,1)]), (947,0,1,[],[(2,1), (11,1), (43,1)]), (949,0,10,[(2,2), (5,2)],[(3,1), (283,1)]), (951,0,2,[(2,2)],[(947,1)])]
private def tbl5 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(953,0,1,[],[(2,3), (7,1), (17,1)]), (955,0,3,[(3,2)],[(2,1), (11,1), (43,1)]), (957,0,7,[(7,2)],[(2,2), (227,1)]), (959,1,1,[(2,1)],[(3,1), (11,1), (29,1)]), (961,0,1,[],[(2,6), (3,1), (5,1)]), (963,0,4,[(2,4)],[(947,1)]), (965,0,12,[(2,4), (3,2)],[(821,1)]), (967,0,1,[],[(2,1), (3,1), (7,1), (23,1)]), (969,0,1,[],[(2,3), (11,2)]), (971,0,1,[],[(2,1), (5,1), (97,1)]), (973,1,1,[(2,1)],[(971,1)]), (975,0,3,[(3,2)],[(2,1), (3,1), (7,1), (23,1)]), (977,0,2,[(2,2)],[(7,1), (139,1)]), (979,0,4,[(2,4)],[(3,2), (107,1)]), (981,0,2,[(2,2)],[(977,1)]), (983,0,1,[],[(2,1), (491,1)]), (985,1,5,[(2,1), (5,2)],[(5,1), (11,1), (17,1)]), (987,1,1,[(2,1)],[(5,1), (197,1)]), (989,0,3,[(3,2)],[(2,2), (5,1), (7,2)]), (991,0,1,[],[(2,1), (3,2), (5,1), (11,1)]), (993,1,2,[(2,3)],[(5,1), (197,1)]), (995,0,1,[],[(2,1), (7,1), (71,1)]), (997,1,3,[(2,1), (3,2)],[(11,1), (89,1)]), (999,0,2,[(2,2)],[(5,1), (199,1)]), (1001,0,1,[],[(2,3), (5,3)])]
private def tbl6 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1003,0,3,[(3,2)],[(2,1), (7,1), (71,1)]), (1005,0,4,[(2,4)],[(23,1), (43,1)]), (1007,0,2,[(2,2)],[(17,1), (59,1)]), (1009,0,11,[(11,2)],[(2,3), (3,1), (37,1)]), (1011,0,1,[],[(2,1), (5,1), (101,1)]), (1013,0,1,[],[(2,2), (11,1), (23,1)]), (1015,0,3,[(3,2)],[(2,1), (503,1)]), (1017,0,2,[(2,2)],[(1013,1)]), (1019,0,5,[(5,2)],[(2,1), (7,1), (71,1)]), (1021,0,1,[],[(2,2), (3,1), (5,1), (17,1)]), (1023,0,2,[(2,2)],[(1019,1)]), (1025,0,2,[(2,2)],[(1021,1)]), (1027,0,2,[(2,2)],[(3,1), (11,1), (31,1)]), (1029,0,2,[(2,2)],[(5,2), (41,1)]), (1031,0,2,[(2,2)],[(13,1), (79,1)]), (1033,1,5,[(2,1), (5,2)],[(983,1)]), (1035,0,5,[(5,2)],[(2,1), (5,1), (101,1)]), (1037,1,3,[(2,1), (3,2)],[(1019,1)]), (1039,0,11,[(11,2)],[(2,1), (3,3), (17,1)]), (1041,0,1,[],[(2,4), (5,1), (13,1)]), (1043,1,3,[(2,1), (3,2)],[(5,2), (41,1)]), (1045,0,2,[(2,2)],[(3,1), (347,1)]), (1047,1,9,[(2,1), (3,4)],[(3,1), (5,1), (59,1)]), (1049,1,2,[(2,3)],[(3,1), (347,1)]), (1051,0,1,[],[(2,1), (3,1), (5,2), (7,1)])]
private def tbl7 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1053,0,2,[(2,2)],[(1049,1)]), (1055,1,6,[(2,3), (3,2)],[(983,1)]), (1057,0,5,[(5,2)],[(2,3), (3,1), (43,1)]), (1059,0,6,[(2,2), (3,2)],[(3,1), (11,1), (31,1)]), (1061,1,1,[(2,1)],[(3,1), (353,1)]), (1063,0,4,[(2,4)],[(3,1), (349,1)]), (1065,0,5,[(5,2)],[(2,4), (5,1), (13,1)]), (1067,1,1,[(2,1)],[(3,1), (5,1), (71,1)]), (1069,0,5,[(5,2)],[(2,2), (3,2), (29,1)]), (1071,0,4,[(2,4)],[(5,1), (211,1)]), (1073,1,4,[(2,5)],[(3,1), (347,1)]), (1075,0,4,[(2,4)],[(3,1), (353,1)]), (1077,0,1,[],[(2,2), (269,1)]), (1079,0,1,[],[(2,1), (7,2), (11,1)]), (1081,0,2,[(2,2)],[(3,1), (359,1)]), (1083,0,2,[(2,2)],[(13,1), (83,1)]), (1085,0,2,[(2,2)],[(23,1), (47,1)]), (1087,0,3,[(3,2)],[(2,1), (7,2), (11,1)]), (1089,1,2,[(2,3)],[(23,1), (47,1)]), (1091,0,2,[(2,2)],[(1087,1)]), (1093,0,6,[(2,2), (3,2)],[(7,1), (151,1)]), (1095,0,5,[(5,2)],[(2,1), (5,1), (107,1)]), (1097,0,1,[],[(2,3), (137,1)]), (1099,1,3,[(2,1), (3,2)],[(23,1), (47,1)]), (1101,0,1,[],[(2,2), (5,2), (11,1)])]
private def tbl8 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1103,0,2,[(2,2)],[(7,1), (157,1)]), (1105,1,1,[(2,1)],[(1103,1)]), (1107,0,7,[(7,2)],[(2,1), (23,2)]), (1109,0,11,[(11,2)],[(2,2), (13,1), (19,1)]), (1111,0,5,[(5,2)],[(2,1), (3,1), (181,1)]), (1113,1,1,[(2,1)],[(11,1), (101,1)]), (1115,0,1,[],[(2,1), (557,1)]), (1117,0,11,[(11,2)],[(2,2), (3,1), (83,1)]), (1119,0,7,[(7,2)],[(2,1), (5,1), (107,1)]), (1121,0,1,[],[(2,5), (5,1), (7,1)]), (1123,0,2,[(2,2)],[(3,1), (373,1)]), (1125,0,2,[(2,2)],[(19,1), (59,1)]), (1127,1,3,[(2,1), (3,2)],[(1109,1)]), (1129,0,2,[(2,2)],[(3,2), (5,3)]), (1131,1,8,[(2,7)],[(17,1), (59,1)]), (1133,0,3,[(3,2)],[(2,2), (281,1)]), (1135,0,3,[(3,2)],[(2,1), (563,1)]), (1137,0,2,[(2,2)],[(11,1), (103,1)]), (1139,0,5,[(5,2)],[(2,1), (557,1)]), (1141,0,5,[(5,2)],[(2,2), (3,2), (31,1)]), (1143,0,1,[],[(2,1), (571,1)]), (1145,0,3,[(3,2)],[(2,4), (71,1)]), (1147,1,5,[(2,1), (5,2)],[(1097,1)]), (1149,0,2,[(2,2)],[(5,1), (229,1)]), (1151,0,1,[],[(2,1), (5,2), (23,1)])]
private def tbl9 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1153,0,1,[],[(2,7), (3,2)]), (1155,0,1,[],[(2,1), (577,1)]), (1157,0,1,[],[(2,2), (17,2)]), (1159,0,1,[],[(2,1), (3,1), (193,1)]), (1161,0,6,[(2,2), (3,2)],[(3,2), (5,3)]), (1163,0,7,[(7,2)],[(2,1), (557,1)]), (1165,0,1,[],[(2,2), (3,1), (97,1)]), (1167,1,4,[(2,5)],[(5,1), (227,1)]), (1169,0,1,[],[(2,4), (73,1)]), (1171,0,4,[(2,4)],[(3,1), (5,1), (7,1), (11,1)]), (1173,0,1,[],[(2,2), (293,1)]), (1175,1,1,[(2,1)],[(3,1), (17,1), (23,1)]), (1177,1,1,[(2,1)],[(5,2), (47,1)]), (1179,0,2,[(2,2)],[(5,2), (47,1)]), (1181,0,1,[],[(2,2), (5,1), (59,1)]), (1183,0,5,[(5,2)],[(2,1), (3,1), (193,1)]), (1185,0,1,[],[(2,5), (37,1)]), (1187,0,2,[(2,2)],[(7,1), (13,2)]), (1189,0,3,[(3,2)],[(2,2), (5,1), (59,1)]), (1191,0,1,[],[(2,1), (5,1), (7,1), (17,1)]), (1193,0,4,[(2,4)],[(11,1), (107,1)]), (1195,0,1,[],[(2,1), (3,1), (199,1)]), (1197,0,4,[(2,4)],[(1181,1)]), (1199,1,5,[(2,1), (5,2)],[(3,1), (383,1)]), (1201,1,2,[(2,3)],[(1193,1)])]
private def tbl10 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1203,0,6,[(2,2), (3,2)],[(3,1), (389,1)]), (1205,1,4,[(2,5)],[(3,1), (17,1), (23,1)]), (1207,0,1,[],[(2,1), (3,2), (67,1)]), (1209,0,6,[(2,2), (3,2)],[(3,1), (17,1), (23,1)]), (1211,0,1,[],[(2,1), (5,1), (11,2)]), (1213,0,1,[],[(2,2), (3,1), (101,1)]), (1215,0,5,[(5,2)],[(2,1), (5,1), (7,1), (17,1)]), (1217,0,1,[],[(2,6), (19,1)]), (1219,0,11,[(11,2)],[(2,1), (3,2), (61,1)]), (1221,0,2,[(2,2)],[(1217,1)]), (1223,0,8,[(2,6)],[(19,1), (61,1)]), (1225,0,1,[],[(2,3), (3,2), (17,1)]), (1227,0,2,[(2,2)],[(1223,1)]), (1229,0,5,[(5,2)],[(2,2), (7,1), (43,1)]), (1231,1,2,[(2,3)],[(1223,1)]), (1233,0,12,[(2,4), (3,2)],[(3,2), (11,2)]), (1235,0,3,[(3,2)],[(2,1), (613,1)]), (1237,0,3,[(3,2)],[(2,2), (307,1)]), (1239,0,2,[(2,2)],[(5,1), (13,1), (19,1)]), (1241,0,2,[(2,2)],[(1237,1)]), (1243,0,1,[],[(2,1), (3,3), (23,1)]), (1245,0,2,[(2,2)],[(17,1), (73,1)]), (1247,0,3,[(3,2)],[(2,1), (619,1)]), (1249,0,1,[],[(2,5), (3,1), (13,1)]), (1251,0,12,[(2,4), (3,2)],[(3,3), (41,1)])]
private def tbl11 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1253,0,4,[(2,4)],[(1237,1)]), (1255,0,2,[(2,2)],[(3,2), (139,1)]), (1257,1,1,[(2,1)],[(5,1), (251,1)]), (1259,0,1,[],[(2,1), (17,1), (37,1)]), (1261,0,2,[(2,2)],[(3,1), (419,1)]), (1263,0,6,[(2,2), (3,2)],[(3,1), (409,1)]), (1265,0,2,[(2,2)],[(13,1), (97,1)]), (1267,0,1,[],[(2,1), (3,1), (211,1)]), (1269,1,5,[(2,1), (5,2)],[(23,1), (53,1)]), (1271,1,7,[(2,1), (7,2)],[(3,1), (17,1), (23,1)]), (1273,0,2,[(2,2)],[(3,3), (47,1)]), (1275,0,3,[(3,2)],[(2,1), (3,1), (211,1)]), (1277,0,12,[(2,4), (3,2)],[(11,1), (103,1)]), (1279,0,1,[],[(2,1), (3,2), (71,1)]), (1281,0,2,[(2,2)],[(1277,1)]), (1283,1,3,[(2,1), (3,2)],[(5,1), (11,1), (23,1)]), (1285,1,2,[(2,3)],[(1277,1)]), (1287,0,3,[(3,2)],[(2,1), (3,2), (71,1)]), (1289,0,2,[(2,2)],[(5,1), (257,1)]), (1291,1,2,[(2,3)],[(1283,1)]), (1293,0,1,[],[(2,2), (17,1), (19,1)]), (1295,0,1,[],[(2,1), (647,1)]), (1297,0,4,[(2,4)],[(3,1), (7,1), (61,1)]), (1299,0,2,[(2,2)],[(5,1), (7,1), (37,1)]), (1301,0,6,[(2,2), (3,2)],[(5,1), (11,1), (23,1)])]
private def tbl12 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1303,0,2,[(2,2)],[(3,1), (433,1)]), (1305,0,8,[(2,6)],[(17,1), (73,1)]), (1307,0,8,[(2,6)],[(11,1), (113,1)]), (1309,0,4,[(2,4)],[(3,1), (431,1)]), (1311,0,6,[(2,2), (3,2)],[(3,1), (5,2), (17,1)]), (1313,0,10,[(2,2), (5,2)],[(1213,1)]), (1315,0,2,[(2,2)],[(3,1), (19,1), (23,1)]), (1317,0,7,[(7,2)],[(2,2), (317,1)]), (1319,0,2,[(2,2)],[(5,1), (263,1)]), (1321,0,11,[(11,2)],[(2,4), (3,1), (5,2)]), (1323,0,4,[(2,4)],[(1307,1)]), (1325,0,5,[(5,2)],[(2,2), (5,2), (13,1)]), (1327,0,1,[],[(2,1), (3,1), (13,1), (17,1)]), (1329,1,20,[(2,5), (5,2)],[(23,2)]), (1331,0,2,[(2,2)],[(1327,1)]), (1333,1,1,[(2,1)],[(11,3)]), (1335,0,11,[(11,2)],[(2,1), (607,1)]), (1337,1,1,[(2,1)],[(3,1), (5,1), (89,1)]), (1339,0,1,[],[(2,1), (3,1), (223,1)]), (1341,0,4,[(2,4)],[(5,2), (53,1)]), (1343,0,4,[(2,4)],[(1327,1)]), (1345,0,1,[],[(2,6), (3,1), (7,1)]), (1347,0,4,[(2,4)],[(11,3)]), (1349,0,2,[(2,2)],[(5,1), (269,1)]), (1351,0,4,[(2,4)],[(3,1), (5,1), (89,1)])]
private def tbl13 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [(1353,0,4,[(2,4)],[(7,1), (191,1)]), (1355,0,2,[(2,2)],[(7,1), (193,1)]), (1357,0,2,[(2,2)],[(3,1), (11,1), (41,1)]), (1359,0,1,[],[(2,1), (7,1), (97,1)]), (1361,0,2,[(2,2)],[(23,1), (59,1)]), (1363,1,4,[(2,5)],[(11,3)]), (1365,1,2,[(2,3)],[(23,1), (59,1)]), (1367,1,4,[(2,5)],[(3,1), (5,1), (89,1)]), (1369,1,1,[(2,1)],[(1367,1)]), (1371,0,1,[],[(2,1), (5,1), (137,1)]), (1373,0,9,[(3,4)],[(2,2), (17,1), (19,1)]), (1375,0,2,[(2,2)],[(3,1), (457,1)]), (1377,1,1,[(2,1)],[(5,3), (11,1)]), (1379,0,3,[(3,2)],[(2,1), (5,1), (137,1)]), (1381,0,2,[(2,2)],[(3,4), (17,1)]), (1383,0,1,[],[(2,1), (691,1)]), (1385,1,1,[(2,1)],[(3,1), (461,1)]), (1387,0,2,[(2,2)],[(3,1), (461,1)]), (1389,0,11,[(11,2)],[(2,2), (317,1)]), (1391,1,7,[(2,1), (7,2)],[(3,1), (431,1)]), (1393,1,3,[(2,1), (3,2)],[(5,3), (11,1)]), (1395,0,6,[(2,2), (3,2)],[(3,2), (151,1)]), (1397,0,1,[],[(2,2), (349,1)]), (1399,0,1,[],[(2,1), (3,1), (233,1)]), (1401,0,10,[(2,2), (5,2)],[(1301,1)])]
private lemma chk0 : checkChunk tbl0 703 25 = true := by decide
private lemma chk1 : checkChunk tbl1 753 25 = true := by decide
private lemma chk2 : checkChunk tbl2 803 25 = true := by decide
private lemma chk3 : checkChunk tbl3 853 25 = true := by decide
private lemma chk4 : checkChunk tbl4 903 25 = true := by decide
private lemma chk5 : checkChunk tbl5 953 25 = true := by decide
private lemma chk6 : checkChunk tbl6 1003 25 = true := by decide
private lemma chk7 : checkChunk tbl7 1053 25 = true := by decide
private lemma chk8 : checkChunk tbl8 1103 25 = true := by decide
private lemma chk9 : checkChunk tbl9 1153 25 = true := by decide
private lemma chk10 : checkChunk tbl10 1203 25 = true := by decide
private lemma chk11 : checkChunk tbl11 1253 25 = true := by decide
private lemma chk12 : checkChunk tbl12 1303 25 = true := by decide
private lemma chk13 : checkChunk tbl13 1353 25 = true := by decide

theorem OMA.solution :
    OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd
  have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
  if h_0 : n ≤ 751 then
    exact ok_of_checkChunk tbl0 703 25 chk0 n (by omega) (by omega) (by omega)
  else
  if h_1 : n ≤ 801 then
    exact ok_of_checkChunk tbl1 753 25 chk1 n (by omega) (by omega) (by omega)
  else
  if h_2 : n ≤ 851 then
    exact ok_of_checkChunk tbl2 803 25 chk2 n (by omega) (by omega) (by omega)
  else
  if h_3 : n ≤ 901 then
    exact ok_of_checkChunk tbl3 853 25 chk3 n (by omega) (by omega) (by omega)
  else
  if h_4 : n ≤ 951 then
    exact ok_of_checkChunk tbl4 903 25 chk4 n (by omega) (by omega) (by omega)
  else
  if h_5 : n ≤ 1001 then
    exact ok_of_checkChunk tbl5 953 25 chk5 n (by omega) (by omega) (by omega)
  else
  if h_6 : n ≤ 1051 then
    exact ok_of_checkChunk tbl6 1003 25 chk6 n (by omega) (by omega) (by omega)
  else
  if h_7 : n ≤ 1101 then
    exact ok_of_checkChunk tbl7 1053 25 chk7 n (by omega) (by omega) (by omega)
  else
  if h_8 : n ≤ 1151 then
    exact ok_of_checkChunk tbl8 1103 25 chk8 n (by omega) (by omega) (by omega)
  else
  if h_9 : n ≤ 1201 then
    exact ok_of_checkChunk tbl9 1153 25 chk9 n (by omega) (by omega) (by omega)
  else
  if h_10 : n ≤ 1251 then
    exact ok_of_checkChunk tbl10 1203 25 chk10 n (by omega) (by omega) (by omega)
  else
  if h_11 : n ≤ 1301 then
    exact ok_of_checkChunk tbl11 1253 25 chk11 n (by omega) (by omega) (by omega)
  else
  if h_12 : n ≤ 1351 then
    exact ok_of_checkChunk tbl12 1303 25 chk12 n (by omega) (by omega) (by omega)
  else
  exact ok_of_checkChunk tbl13 1353 25 chk13 n (by omega) (by omega) (by omega)
