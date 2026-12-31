import OMAReductions.R_oeis_a334353_R1_H3_R1_H2_R1

-- Step oeis-a334353.R1.H3.R1.H2.R1.H1: for every m in (300, 600],
-- we exhibit a squarefree coprime witness b = prod ps such that
-- sigma(m * b) = sigma(m) * prod (p + 1) = r^12.

namespace OMA_oeis_a334353_R1_H3_R1_H2_R1_H1

private def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDiv n k (d + 2)

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else if 157609 ≤ n then false
  else noDiv n 197 3

private lemma prime_of_no_small_dvd (n : ℕ) (h2 : 2 ≤ n)
    (h : ∀ d, 2 ≤ d → d * d ≤ n → ¬ d ∣ n) : Nat.Prime n := by
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hmin_le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hmin_lt : n.minFac < n := lt_of_le_of_ne hmin_le hne
  have hmin_ge : 2 ≤ n.minFac := Nat.Prime.two_le (Nat.minFac_prime (by omega))
  have hsq : n.minFac * n.minFac ≤ n := by
    obtain ⟨q, hq⟩ := Nat.minFac_dvd n
    have hq_ge : n.minFac ≤ q := by
      have hq1 : q ≠ 1 := by intro h1; rw [h1, mul_one] at hq; omega
      have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
      have hqmin : q.minFac ∣ n := dvd_trans (Nat.minFac_dvd q) ⟨n.minFac, by linarith⟩
      have hle1 : n.minFac ≤ q.minFac :=
        Nat.minFac_le_of_dvd (Nat.Prime.two_le (Nat.minFac_prime hq1)) hqmin
      exact le_trans hle1 (Nat.minFac_le (by omega))
    nlinarith
  exact h n.minFac hmin_ge hsq (Nat.minFac_dvd n)

private lemma noDiv_sound (n k d : ℕ) (hd : Odd d) (h3 : 3 ≤ d)
    (hnd : noDiv n k d = true) (hcov : n < (d + 2 * k) * (d + 2 * k)) :
    ∀ q, d ≤ q → Odd q → q * q ≤ n → ¬ q ∣ n := by
  induction k generalizing d with
  | zero =>
    simp only [mul_zero, add_zero] at hcov
    intro q hq _ hqq
    have : d * d ≤ q * q := Nat.mul_le_mul hq hq
    omega
  | succ k ih =>
    unfold noDiv at hnd
    by_cases h1 : d * d > n
    · intro q hq _ hqq
      have : d * d ≤ q * q := Nat.mul_le_mul hq hq
      omega
    · simp only [h1, ↓reduceIte] at hnd
      by_cases h2 : n % d = 0
      · simp [h2] at hnd
      · simp only [h2, ↓reduceIte] at hnd
        intro q hq hodd hqq hdvd
        have hne : q ≠ d := by
          intro heq; subst heq
          exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        have hge : d + 2 ≤ q := by
          obtain ⟨a, ha⟩ := hd
          obtain ⟨b, hb⟩ := hodd
          omega
        exact ih (d + 2) (by obtain ⟨a, ha⟩ := hd; exact ⟨a + 1, by omega⟩) (by omega) hnd
          (by convert hcov using 2 <;> ring) q hge hodd hqq hdvd

private lemma isPrimeB_sound (n : ℕ) (h : isPrimeB n = true) : Nat.Prime n := by
  unfold isPrimeB at h
  by_cases h1 : n < 2
  · simp [h1] at h
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : n = 2
  · subst h2; exact Nat.prime_two
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : n % 2 = 0
  · simp [h3] at h
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : 157609 ≤ n
  · simp [h4] at h
  simp only [h4, ↓reduceIte] at h
  refine prime_of_no_small_dvd n (by omega) ?_
  intro d hd2 hdd hdvd
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
  · have h2d : 2 ∣ d := ⟨k, by omega⟩
    exact h3 (Nat.mod_eq_zero_of_dvd (dvd_trans h2d hdvd))
  · have hd3 : 3 ≤ d := by obtain ⟨k, hk⟩ := hodd; omega
    exact noDiv_sound n 197 3 ⟨1, rfl⟩ (by omega) h (by omega) d hd3 hodd hdd hdvd

private inductive PTree
  | leaf (p : ℕ)
  | node (l r : PTree)

private def PTree.get : PTree → ℕ → ℕ
  | .leaf p, _ => p
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

private def PTree.allPrime : PTree → Bool
  | .leaf p => isPrimeB p
  | .node l r => l.allPrime && r.allPrime

private lemma PTree.get_prime (t : PTree) (ht : t.allPrime = true) (i : ℕ) :
    Nat.Prime (t.get i) := by
  induction t generalizing i with
  | leaf p => exact isPrimeB_sound p ht
  | node l r ihl ihr =>
    simp only [PTree.allPrime, Bool.and_eq_true] at ht
    simp only [PTree.get]
    split_ifs
    · exact ihl ht.1 _
    · exact ihr ht.2 _

private def poolTree : PTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2) (.leaf 8849)) (.node (.leaf 1409) (.leaf 2))) (.node (.node (.leaf 463) (.leaf 21221)) (.node (.leaf 3719) (.leaf 2)))) (.node (.node (.node (.leaf 139) (.leaf 13007)) (.node (.leaf 2339) (.leaf 2))) (.node (.node (.leaf 859) (.leaf 39023)) (.node (.leaf 5639) (.leaf 2))))) (.node (.node (.node (.node (.leaf 59) (.leaf 10223)) (.node (.leaf 1823) (.leaf 2))) (.node (.node (.leaf 647) (.leaf 27431)) (.node (.leaf 4447) (.leaf 2)))) (.node (.node (.node (.leaf 263) (.leaf 16487)) (.node (.leaf 2861) (.leaf 2))) (.node (.node (.leaf 1061) (.leaf 65951)) (.node (.leaf 6983) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 23) (.leaf 9539)) (.node (.leaf 1579) (.leaf 2))) (.node (.node (.leaf 557) (.leaf 23003)) (.node (.leaf 4127) (.leaf 2)))) (.node (.node (.node (.leaf 197) (.leaf 14549)) (.node (.leaf 2549) (.leaf 2))) (.node (.node (.leaf 953) (.leaf 50867)) (.node (.leaf 6367) (.leaf 2))))) (.node (.node (.node (.node (.leaf 101) (.leaf 11789)) (.node (.leaf 2039) (.leaf 2))) (.node (.node (.leaf 751) (.leaf 31649)) (.node (.leaf 5003) (.leaf 2)))) (.node (.node (.node (.leaf 359) (.leaf 18959)) (.node (.leaf 3391) (.leaf 2))) (.node (.node (.leaf 1223) (.leaf 132623)) (.node (.leaf 8039) (.leaf 2))))))) (.node (.node (.node (.node (.node (.node (.leaf 11) (.leaf 9419)) (.node (.leaf 1523) (.leaf 2))) (.node (.node (.leaf 491) (.leaf 22409)) (.node (.leaf 3929) (.leaf 2)))) (.node (.node (.node (.leaf 167) (.leaf 13399)) (.node (.leaf 2459) (.leaf 2))) (.node (.node (.leaf 919) (.leaf 46049)) (.node (.leaf 6263) (.leaf 2))))) (.node (.node (.node (.node (.leaf 73) (.leaf 11119)) (.node (.leaf 1907) (.leaf 2))) (.node (.node (.leaf 709) (.leaf 28319)) (.node (.leaf 4877) (.leaf 2)))) (.node (.node (.node (.leaf 311) (.leaf 17909)) (.node (.leaf 3251) (.leaf 2))) (.node (.node (.leaf 1109) (.leaf 82889)) (.node (.leaf 7583) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 41) (.leaf 10007)) (.node (.leaf 1667) (.leaf 2))) (.node (.node (.leaf 607) (.leaf 23879)) (.node (.leaf 4259) (.leaf 2)))) (.node (.node (.node (.leaf 229) (.leaf 15227)) (.node (.leaf 2719) (.leaf 2))) (.node (.node (.leaf 1019) (.leaf 56519)) (.node (.leaf 6857) (.leaf 2))))) (.node (.node (.node (.node (.leaf 113) (.leaf 12329)) (.node (.leaf 2129) (.leaf 2))) (.node (.node (.leaf 821) (.leaf 33359)) (.node (.leaf 5309) (.leaf 2)))) (.node (.node (.node (.leaf 409) (.leaf 20549)) (.node (.leaf 3539) (.leaf 2))) (.node (.node (.leaf 1319) (.leaf 2)) (.node (.leaf 8599) (.leaf 2)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5) (.leaf 9209)) (.node (.leaf 1487) (.leaf 2))) (.node (.node (.leaf 479) (.leaf 21491)) (.node (.leaf 3797) (.leaf 2)))) (.node (.node (.node (.leaf 157) (.leaf 13121)) (.node (.leaf 2411) (.leaf 2))) (.node (.node (.leaf 887) (.leaf 42443)) (.node (.leaf 5903) (.leaf 2))))) (.node (.node (.node (.node (.leaf 67) (.leaf 10979)) (.node (.leaf 1871) (.leaf 2))) (.node (.node (.leaf 683) (.leaf 27479)) (.node (.leaf 4639) (.leaf 2)))) (.node (.node (.node (.leaf 271) (.leaf 17749)) (.node (.leaf 2927) (.leaf 2))) (.node (.node (.leaf 1097) (.leaf 81023)) (.node (.leaf 7103) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 31) (.leaf 9839)) (.node (.leaf 1607) (.leaf 2))) (.node (.node (.leaf 569) (.leaf 23549)) (.node (.leaf 4219) (.leaf 2)))) (.node (.node (.node (.leaf 223) (.leaf 14639)) (.node (.leaf 2609) (.leaf 2))) (.node (.node (.leaf 983) (.leaf 54959)) (.node (.leaf 6449) (.leaf 2))))) (.node (.node (.node (.node (.leaf 107) (.leaf 11939)) (.node (.leaf 2069) (.leaf 2))) (.node (.node (.leaf 773) (.leaf 32159)) (.node (.leaf 5087) (.leaf 2)))) (.node (.node (.node (.leaf 379) (.leaf 19763)) (.node (.leaf 3449) (.leaf 2))) (.node (.node (.leaf 1277) (.leaf 2)) (.node (.leaf 8219) (.leaf 2))))))) (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 9439)) (.node (.leaf 1559) (.leaf 2))) (.node (.node (.leaf 509) (.leaf 22787)) (.node (.leaf 4019) (.leaf 2)))) (.node (.node (.node (.leaf 179) (.leaf 14159)) (.node (.leaf 2539) (.leaf 2))) (.node (.node (.leaf 941) (.leaf 48779)) (.node (.leaf 6329) (.leaf 2))))) (.node (.node (.node (.node (.leaf 83) (.leaf 11393)) (.node (.leaf 1951) (.leaf 2))) (.node (.node (.leaf 739) (.leaf 29311)) (.node (.leaf 4931) (.leaf 2)))) (.node (.node (.node (.leaf 347) (.leaf 18287)) (.node (.leaf 3329) (.leaf 2))) (.node (.node (.leaf 1187) (.leaf 87803)) (.node (.leaf 7829) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 47) (.leaf 10151)) (.node (.leaf 1709) (.leaf 2))) (.node (.node (.leaf 619) (.leaf 26189)) (.node (.leaf 4373) (.leaf 2)))) (.node (.node (.node (.leaf 239) (.leaf 15551)) (.node (.leaf 2819) (.leaf 2))) (.node (.node (.leaf 1039) (.leaf 58943)) (.node (.leaf 6949) (.leaf 2))))) (.node (.node (.node (.node (.leaf 131) (.leaf 12689)) (.node (.leaf 2207) (.leaf 2))) (.node (.node (.leaf 829) (.leaf 34687)) (.node (.leaf 5479) (.leaf 2)))) (.node (.node (.node (.leaf 439) (.leaf 20849)) (.node (.leaf 3617) (.leaf 2))) (.node (.node (.leaf 1367) (.leaf 2)) (.node (.leaf 8747) (.leaf 2))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 8963)) (.node (.leaf 1471) (.leaf 2))) (.node (.node (.leaf 467) (.leaf 21247)) (.node (.leaf 3767) (.leaf 2)))) (.node (.node (.node (.leaf 151) (.leaf 13099)) (.node (.leaf 2357) (.leaf 2))) (.node (.node (.leaf 863) (.leaf 40639)) (.node (.leaf 5651) (.leaf 2))))) (.node (.node (.node (.node (.leaf 61) (.leaf 10853)) (.node (.leaf 1831) (.leaf 2))) (.node (.node (.leaf 659) (.leaf 27449)) (.node (.leaf 4481) (.leaf 2)))) (.node (.node (.node (.leaf 269) (.leaf 16879)) (.node (.leaf 2909) (.leaf 2))) (.node (.node (.leaf 1087) (.leaf 73679)) (.node (.leaf 7079) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 29) (.leaf 9551)) (.node (.leaf 1583) (.leaf 2))) (.node (.node (.leaf 563) (.leaf 23279)) (.node (.leaf 4139) (.leaf 2)))) (.node (.node (.node (.leaf 211) (.leaf 14633)) (.node (.leaf 2579) (.leaf 2))) (.node (.node (.leaf 971) (.leaf 54799)) (.node (.leaf 6389) (.leaf 2))))) (.node (.node (.node (.node (.leaf 103) (.leaf 11839)) (.node (.leaf 2063) (.leaf 2))) (.node (.node (.leaf 761) (.leaf 31859)) (.node (.leaf 5023) (.leaf 2)))) (.node (.node (.node (.leaf 367) (.leaf 19727)) (.node (.leaf 3407) (.leaf 2))) (.node (.node (.leaf 1229) (.leaf 153499)) (.node (.leaf 8191) (.leaf 2))))))) (.node (.node (.node (.node (.node (.node (.leaf 13) (.leaf 9431)) (.node (.leaf 1549) (.leaf 2))) (.node (.node (.leaf 503) (.leaf 22751)) (.node (.leaf 3967) (.leaf 2)))) (.node (.node (.node (.leaf 173) (.leaf 13967)) (.node (.leaf 2531) (.leaf 2))) (.node (.node (.leaf 929) (.leaf 48767)) (.node (.leaf 6287) (.leaf 2))))) (.node (.node (.node (.node (.leaf 79) (.leaf 11279)) (.node (.leaf 1949) (.leaf 2))) (.node (.node (.leaf 719) (.leaf 28439)) (.node (.leaf 4919) (.leaf 2)))) (.node (.node (.node (.leaf 317) (.leaf 18089)) (.node (.leaf 3319) (.leaf 2))) (.node (.node (.leaf 1163) (.leaf 86719)) (.node (.leaf 7759) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 43) (.leaf 10111)) (.node (.leaf 1699) (.leaf 2))) (.node (.node (.leaf 613) (.leaf 24659)) (.node (.leaf 4349) (.leaf 2)))) (.node (.node (.node (.leaf 233) (.leaf 15349)) (.node (.leaf 2789) (.leaf 2))) (.node (.node (.leaf 1031) (.leaf 57149)) (.node (.leaf 6869) (.leaf 2))))) (.node (.node (.node (.node (.leaf 127) (.leaf 12659)) (.node (.leaf 2143) (.leaf 2))) (.node (.node (.leaf 827) (.leaf 33911)) (.node (.leaf 5419) (.leaf 2)))) (.node (.node (.node (.leaf 419) (.leaf 20749)) (.node (.leaf 3581) (.leaf 2))) (.node (.node (.leaf 1327) (.leaf 2)) (.node (.leaf 8699) (.leaf 2)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 7) (.leaf 9311)) (.node (.leaf 1493) (.leaf 2))) (.node (.node (.leaf 487) (.leaf 22193)) (.node (.leaf 3833) (.leaf 2)))) (.node (.node (.node (.leaf 163) (.leaf 13151)) (.node (.leaf 2447) (.leaf 2))) (.node (.node (.leaf 911) (.leaf 44207)) (.node (.leaf 6029) (.leaf 2))))) (.node (.node (.node (.node (.leaf 71) (.leaf 11069)) (.node (.leaf 1879) (.leaf 2))) (.node (.node (.leaf 701) (.leaf 27799)) (.node (.leaf 4643) (.leaf 2)))) (.node (.node (.node (.leaf 281) (.leaf 17791)) (.node (.leaf 3049) (.leaf 2))) (.node (.node (.leaf 1103) (.leaf 81299)) (.node (.leaf 7109) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 37) (.leaf 9949)) (.node (.leaf 1663) (.leaf 2))) (.node (.node (.leaf 593) (.leaf 23599)) (.node (.leaf 4229) (.leaf 2)))) (.node (.node (.node (.leaf 227) (.leaf 14939)) (.node (.leaf 2663) (.leaf 2))) (.node (.node (.leaf 991) (.leaf 55259)) (.node (.leaf 6659) (.leaf 2))))) (.node (.node (.node (.node (.leaf 109) (.leaf 11987)) (.node (.leaf 2087) (.leaf 2))) (.node (.node (.leaf 809) (.leaf 32749)) (.node (.leaf 5237) (.leaf 2)))) (.node (.node (.node (.leaf 389) (.leaf 19919)) (.node (.leaf 3491) (.leaf 2))) (.node (.node (.leaf 1289) (.leaf 2)) (.node (.leaf 8243) (.leaf 2))))))) (.node (.node (.node (.node (.node (.node (.leaf 19) (.leaf 9479)) (.node (.leaf 1571) (.leaf 2))) (.node (.node (.leaf 521) (.leaf 22859)) (.node (.leaf 4099) (.leaf 2)))) (.node (.node (.node (.leaf 191) (.leaf 14327)) (.node (.leaf 2543) (.leaf 2))) (.node (.node (.leaf 947) (.leaf 49463)) (.node (.leaf 6359) (.leaf 2))))) (.node (.node (.node (.node (.leaf 89) (.leaf 11447)) (.node (.leaf 1997) (.leaf 2))) (.node (.node (.leaf 743) (.leaf 30671)) (.node (.leaf 4967) (.leaf 2)))) (.node (.node (.node (.leaf 349) (.leaf 18839)) (.node (.leaf 3347) (.leaf 2))) (.node (.node (.leaf 1193) (.leaf 113039)) (.node (.leaf 7949) (.leaf 2)))))) (.node (.node (.node (.node (.node (.leaf 53) (.leaf 10159)) (.node (.leaf 1759) (.leaf 2))) (.node (.node (.leaf 631) (.leaf 26687)) (.node (.leaf 4391) (.leaf 2)))) (.node (.node (.node (.leaf 251) (.leaf 15919)) (.node (.leaf 2843) (.leaf 2))) (.node (.node (.leaf 1049) (.leaf 63299)) (.node (.leaf 6959) (.leaf 2))))) (.node (.node (.node (.node (.leaf 137) (.leaf 12743)) (.node (.leaf 2213) (.leaf 2))) (.node (.node (.leaf 839) (.leaf 37097)) (.node (.leaf 5503) (.leaf 2)))) (.node (.node (.node (.leaf 443) (.leaf 20959)) (.node (.leaf 3659) (.leaf 2))) (.node (.node (.leaf 1373) (.leaf 2)) (.node (.leaf 8783) (.leaf 2))))))))))

private lemma poolTree_allPrime : poolTree.allPrime = true := by decide +kernel

private def sumDivRange (m : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if 0 < lo ∧ m % lo = 0 then lo else 0
  | d + 1, lo => sumDivRange m d lo + sumDivRange m d (lo + 2 ^ d)

private lemma sumDivRange_eq (m d lo : ℕ) :
    sumDivRange m d lo =
      ∑ x ∈ (Finset.Ico lo (lo + 2 ^ d)).filter (fun x => 0 < x ∧ x ∣ m), x := by
  induction d generalizing lo with
  | zero =>
    simp only [sumDivRange, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    have hdiv : (m % lo = 0) ↔ lo ∣ m := ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
    by_cases h : 0 < lo ∧ lo ∣ m
    · have h' : 0 < lo ∧ m % lo = 0 := ⟨h.1, hdiv.mpr h.2⟩
      simp [h, h']
    · have h' : ¬(0 < lo ∧ m % lo = 0) := fun x => h ⟨x.1, hdiv.mp x.2⟩
      simp [h, h']
  | succ d ih =>
    simp only [sumDivRange, ih]
    have hsplit : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union]
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d))
        (Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]

private lemma sumDivRange_ten (m : ℕ) (hm0 : 0 < m) (hm : m ≤ 600) :
    sumDivRange m 10 0 = ∑ a ∈ m.divisors, a := by
  rw [sumDivRange_eq]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨_, _, hxd⟩
    exact ⟨hxd, hm0.ne'⟩
  · rintro ⟨hxd, _⟩
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hxd hm0
    have hxle : x ≤ m := Nat.le_of_dvd hm0 hxd
    exact ⟨⟨Nat.zero_le _, by omega⟩, hx0, hxd⟩

private lemma coprime_prod_of_prime_not_mem (p : ℕ) (hp : Nat.Prime p) (L : List ℕ)
    (hnot : p ∉ L) (hL : ∀ q ∈ L, Nat.Prime q) : p.Coprime L.prod := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    have hq : Nat.Prime q := hL q (by simp)
    have hne : p ≠ q := fun h => hnot (by simp [h])
    exact ((Nat.coprime_primes hp hq).mpr hne).mul_right
      (ih (fun h => hnot (by simp [h])) (fun r hr => hL r (by simp [hr])))

private lemma sigma_mul_prime_prod (m : ℕ) (L : List ℕ) (_hm : 0 < m)
    (hnd : L.Nodup) (hp : ∀ p ∈ L, Nat.Prime p) (hcop : ∀ p ∈ L, ¬ p ∣ m) :
    0 < L.prod ∧ L.prod.Coprime m ∧
    ∑ a ∈ (m * L.prod).divisors, a = (∑ a ∈ m.divisors, a) * (L.map (· + 1)).prod := by
  induction L with
  | nil => simp
  | cons p tl ih =>
    rw [List.nodup_cons] at hnd
    have hp_p : Nat.Prime p := hp p (by simp)
    have hcop_pm : p.Coprime m := hp_p.coprime_iff_not_dvd.mpr (hcop p (by simp))
    have htl := ih hnd.2 (fun q hq => hp q (by simp [hq])) (fun q hq => hcop q (by simp [hq]))
    have hcop_ptl : p.Coprime tl.prod :=
      coprime_prod_of_prime_not_mem p hp_p tl hnd.1 (fun q hq => hp q (by simp [hq]))
    refine ⟨Nat.mul_pos hp_p.pos htl.1, hcop_pm.mul_left htl.2.1, ?_⟩
    have hcop_all : (m * tl.prod).Coprime p :=
      hcop_pm.symm.mul_left hcop_ptl.symm
    rw [List.prod_cons, show m * (p * tl.prod) = (m * tl.prod) * p by ring,
        hcop_all.sum_divisors_mul, htl.2.2, hp_p.divisors,
        Finset.sum_pair hp_p.ne_one.symm, List.map_cons, List.prod_cons]
    ring

private def strictInc : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => decide (prev < x) && strictInc x xs

private lemma strictInc_gt {prev : ℕ} {xs : List ℕ} (h : strictInc prev xs = true) :
    ∀ y ∈ xs, prev < y := by
  induction xs generalizing prev with
  | nil => intro y hy; simp at hy
  | cons x xs ih =>
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact lt_trans h.1 (ih h.2 y hy)

private lemma strictInc_nodup {prev : ℕ} {xs : List ℕ} (h : strictInc prev xs = true) :
    xs.Nodup := by
  induction xs generalizing prev with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons]
    exact ⟨fun hx => lt_irrefl x (strictInc_gt h.2 x hx), ih h.2⟩

private def checkEntry (m : ℕ) (idxs : List ℕ) (r : ℕ) : Bool :=
  let ps := idxs.map (poolTree.get)
  strictInc 0 ps &&
  ps.all (fun p => decide (m % p ≠ 0)) &&
  decide (sumDivRange m 10 0 * (ps.map (· + 1)).prod = r ^ 12)

private lemma checkEntry_sound (m : ℕ) (hm0 : 0 < m) (hm : m ≤ 600)
    (idxs : List ℕ) (r : ℕ) (hc : checkEntry m idxs r = true) :
    ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧ ∃ r' : ℕ, ∑ a ∈ (m * b).divisors, a = r' ^ 12 := by
  unfold checkEntry at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  set ps := idxs.map poolTree.get
  have hnd : ps.Nodup := strictInc_nodup hc.1.1
  have hp : ∀ p ∈ ps, Nat.Prime p := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact PTree.get_prime poolTree poolTree_allPrime i
  have hcop : ∀ p ∈ ps, ¬ p ∣ m := by
    intro p hp hdvd
    exact hc.1.2 p hp (Nat.mod_eq_zero_of_dvd hdvd)
  obtain ⟨hpos, hcopm, hsig⟩ := sigma_mul_prime_prod m ps hm0 hnd hp hcop
  refine ⟨ps.prod, hpos, hcopm, r, ?_⟩
  rw [hsig, ← sumDivRange_ten m hm0 hm, hc.2]

private def checkBlock : ℕ → List (List ℕ × ℕ) → Bool
  | _, [] => true
  | m, (idxs, r) :: rest => checkEntry m idxs r && checkBlock (m + 1) rest

private lemma checkBlock_sound (start : ℕ) (L : List (List ℕ × ℕ))
    (hc : checkBlock start L = true) :
    ∀ m, start ≤ m → m < start + L.length → 0 < m → m ≤ 600 →
      ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧ ∃ r : ℕ, ∑ a ∈ (m * b).divisors, a = r ^ 12 := by
  induction L generalizing start with
  | nil => intro m h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨idxs, r⟩
    simp only [checkBlock, Bool.and_eq_true] at hc
    intro m h1 h2 hm0 hm
    by_cases heq : m = start
    · subst heq
      exact checkEntry_sound m hm0 hm idxs r hc.1
    · exact ih (start + 1) hc.2 m (by omega) (by simp at h2; omega) hm0 hm

private def blk1 : List (List ℕ × ℕ) := [
  ([0, 1, 2, 7, 9, 10, 14, 16, 21, 23, 27, 30, 38, 40, 46, 48, 62, 75, 81, 118, 124, 137, 143], 15840),
  ([1, 3, 7, 9, 10, 11, 16, 21, 23, 28, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([0, 3, 7, 9, 16, 18, 21, 50, 70, 108, 113, 120, 141, 152, 163, 168, 172], 4080),
  ([1, 2, 4, 6, 9, 10, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([0, 1, 6, 7, 9, 15, 16, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192, 197], 22320),
  ([2, 7, 9, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 9360),
  ([0, 5, 6, 7, 9, 12, 13, 15, 16, 22, 27, 30, 32, 36, 40, 42, 47, 48, 55, 61, 62, 69, 75, 81, 95, 105, 118, 124, 137], 332640),
  ([5, 7, 9, 12, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95, 254], 5040),
  ([2, 6, 7, 9, 16, 21, 23, 38, 45, 52, 59, 65, 83, 110, 134, 139, 146, 149, 160], 9360),
  ([1, 6, 15, 105], 6),
  ([1, 2, 6, 7, 9, 16, 21, 23, 25, 38, 45, 59, 65, 83, 110, 134, 139, 146, 149, 160], 9360),
  ([3, 6, 7, 9, 12, 15, 16, 19, 21, 22, 32, 36, 42, 47, 55, 61, 69, 80, 95, 111], 5040),
  ([1, 3, 7, 9, 16, 21, 23, 38, 102, 193, 217, 225, 249, 260, 311, 330, 349, 360, 364, 375], 226080),
  ([1, 2, 4, 6, 7, 9, 16, 21, 23, 38, 46, 79, 103, 136, 175, 243, 244, 263, 269, 312, 325, 341], 113760),
  ([6, 7, 9, 10, 14, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 18720),
  ([3, 5, 6, 7, 9, 12, 15, 16, 22, 23, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 2, 3, 4, 6, 7, 9, 14, 15, 16, 21, 23, 38, 41, 46, 49, 104, 148, 167, 176, 184, 218, 231, 247, 264, 279], 228960),
  ([2, 80, 97], 6),
  ([0, 1, 2, 6, 7, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([3, 4, 7, 9, 10, 14, 16, 21, 23, 38, 89, 132, 166, 236, 271, 310, 327, 336, 353, 357, 365], 182880),
  ([0, 3, 4, 6, 105], 6),
  ([2, 4, 15, 105], 6),
  ([9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91, 97], 360),
  ([3, 4, 5, 7, 9, 10, 12, 13, 16, 22, 27, 30, 32, 36, 40, 42, 47, 48, 55, 61, 62, 69, 75, 81, 95, 118, 124], 110880),
  ([1, 3, 7, 9, 12, 16, 17, 21, 22, 23, 32, 36, 38, 42, 46, 47, 49, 55, 56, 61, 66, 69, 72, 78, 85, 87, 95, 101, 107, 111, 130, 133, 173, 183, 192], 18748800),
  ([7, 9, 16, 21, 60, 68, 106, 121, 159, 164, 199, 206, 213, 226, 266, 275], 14760),
  ([0, 6, 7, 9, 13, 16, 21, 23, 30, 38, 40, 46, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([1, 2, 4, 5, 6, 7, 9, 14, 15, 16, 21, 22, 26, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([0, 1, 2, 6, 206], 6),
  ([15, 19, 80], 6),
  ([0, 2, 3, 4, 6, 7, 9, 16, 21, 26, 94, 125, 131, 181, 209, 257, 299, 315, 317, 321, 324], 59760),
  ([3, 5, 6, 7, 9, 12, 15, 16, 21, 23, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([2, 6, 7, 9, 16, 21, 25, 28, 33, 43, 45, 52, 58, 59, 65, 74, 76, 82, 83, 99, 110, 126, 134, 139, 142, 144, 146, 149, 206], 2134080),
  ([1, 2, 4, 5, 6, 7, 8, 9, 12, 16, 21, 22, 23, 32, 42, 47, 55, 61, 69, 80, 95, 111], 5040),
  ([3, 7, 9, 16, 21, 24, 50, 70, 108, 113, 120, 141, 152, 163, 168, 172, 249], 8160),
  ([4, 6, 7, 8, 9, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([1, 3, 7, 9, 10, 16, 21, 23, 25, 38, 45, 46, 49, 52, 56, 59, 65, 83, 110, 134, 139, 146], 18720),
  ([7, 9, 16, 21, 23, 38, 46, 67, 114, 150, 178, 179, 191, 207, 249, 255, 274, 298, 314], 87840),
  ([0, 3, 7, 9, 10, 11, 16, 21, 23, 33, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([4, 5, 7, 9, 12, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 80, 95], 5040),
  ([0, 1, 2, 6, 206], 6),
  ([2, 6, 9, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 9360),
  ([1, 2, 6, 7, 9, 15, 16, 21, 23, 38, 46, 49, 56, 66, 105], 360),
  ([1, 2, 3, 6, 7, 9, 16, 21, 23, 27, 30, 38, 40, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([0, 6, 19, 105], 6),
  ([1, 2, 4, 6, 7, 9, 10, 16, 21, 54, 64, 71, 155, 170, 205, 210, 228, 239, 246, 253], 20880),
  ([0, 1, 3, 4, 6, 7, 8, 9, 16, 21, 37, 64, 71, 155, 170, 205, 210, 228, 239, 246, 253], 20880),
  ([2, 5, 7, 12, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 80, 95], 5040),
  ([0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 21, 22, 23, 32, 36, 42, 47, 61, 69, 95, 111], 5040),
  ([4, 6, 7, 8, 9, 16, 17, 19, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320)
]

private def blk2 : List (List ℕ × ℕ) := [
  ([3, 7, 9, 12, 16, 21, 22, 29, 32, 36, 42, 47, 55, 61, 69, 95, 111], 1680),
  ([3, 5, 6, 7, 9, 12, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([2, 7, 112, 188, 206, 220, 241, 256, 262, 287, 294, 331, 340, 345], 21240),
  ([2, 4, 6, 7, 9, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([0, 3, 4, 6, 105], 6),
  ([3, 5, 6, 7, 9, 12, 15, 16, 21, 22, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([2, 4, 15, 105], 6),
  ([1, 2, 4, 6, 7, 9, 16, 21, 23, 46, 49, 56, 66, 85, 91], 360),
  ([0, 1, 2, 4, 6, 7, 9, 16, 21, 23, 38, 46, 49, 66, 85, 91], 360),
  ([7, 9, 16, 21, 23, 25, 38, 45, 52, 59, 65, 83, 97, 110, 134, 139, 146, 149], 9360),
  ([2, 9, 16, 21, 23, 38, 46, 89, 132, 166, 236, 271, 310, 327, 336, 353, 357, 365], 91440),
  ([5, 7, 9, 12, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 134, 139, 146, 149, 249], 262080),
  ([2, 3, 5, 7, 8, 9, 11, 12, 14, 16, 21, 22, 28, 32, 33, 36, 42, 43, 47, 55, 58, 61, 69, 74, 76, 82, 95, 99, 126, 142], 383040),
  ([6, 7, 9, 12, 15, 16, 21, 22, 23, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 3, 4, 6, 7, 9, 14, 15, 16, 21, 23, 26, 38, 46, 63, 86, 98, 116, 151, 171, 182, 235, 242, 281, 283], 159840),
  ([2, 6, 7, 9, 15, 16, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192, 197], 22320),
  ([0, 4, 7, 9, 15, 16, 21, 23, 31, 38, 44, 93, 100, 115, 129, 154, 158, 186, 201, 215], 16560),
  ([3, 6, 7, 9, 14, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([2, 3, 5, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 111, 134, 139, 146, 149], 131040),
  ([7, 8, 9, 15, 16, 21, 23, 26, 28, 33, 38, 43, 46, 49, 56, 58, 74, 76, 80, 82, 99, 126, 142, 144], 82080),
  ([1, 2, 4, 6, 105], 6),
  ([2, 3, 4, 5, 6, 7, 9, 12, 14, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 10080),
  ([2, 3, 7, 13, 18, 24, 27, 30, 40, 48, 50, 62, 70, 75, 81, 108, 113, 118, 120, 124, 137, 141, 152, 163, 168], 269280),
  ([15, 19, 97], 6),
  ([0, 3, 7, 8, 9, 14, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 18720),
  ([6, 7, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 105], 360),
  ([0, 2, 4, 6, 7, 8, 12, 14, 15, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([7, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 290], 360),
  ([1, 2, 7, 9, 11, 16, 21, 23, 28, 29, 33, 38, 43, 46, 49, 56, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([3, 5, 6, 9, 12, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95, 105], 5040),
  ([3], 2),
  ([2, 4, 15, 105], 6),
  ([0, 1, 2, 6, 206], 6),
  ([3, 7, 9, 10, 16, 18, 21, 24, 50, 70, 108, 113, 120, 141, 152, 163, 168], 4080),
  ([1, 6, 15, 105], 6),
  ([1, 7, 9, 10, 16, 21, 23, 38, 117, 177, 187, 219, 240, 245, 259, 293, 296, 329, 334], 69840),
  ([0, 3, 4, 6, 7, 8, 9, 15, 25, 27, 30, 40, 45, 48, 52, 59, 62, 65, 75, 81, 83, 110, 118, 124, 134, 137, 139, 143, 146, 149], 1235520),
  ([1, 2, 4, 5, 6, 7, 9, 12, 14, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 49, 55, 61], 5040),
  ([1, 2, 6, 7, 9, 16, 21, 23, 25, 38, 45, 52, 65, 83, 110, 134, 139, 146, 149, 160], 9360),
  ([7, 9, 12, 15, 16, 19, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 97, 111], 5040),
  ([0, 2, 3, 15, 80], 6),
  ([1, 2, 7, 8, 9, 11, 16, 21, 23, 28, 33, 38, 43, 46, 49, 58, 74, 76, 82, 99, 126, 142], 13680),
  ([0, 6, 7, 9, 13, 16, 21, 23, 27, 38, 40, 46, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([2, 4, 7, 9, 13, 16, 21, 23, 27, 30, 38, 46, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([0, 1, 4, 6, 7, 9, 16, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([5, 7, 9, 12, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 134, 139, 146, 149], 131040),
  ([0, 2, 3, 6, 7, 8, 9, 16, 21, 23, 38, 119, 189, 232, 265, 267, 282, 295, 303, 308, 322, 332], 143280),
  ([2, 6, 7, 8, 9, 15, 16, 21, 23, 26, 38, 46, 49, 56, 66], 360),
  ([0, 2, 9, 10, 14, 16, 19, 21, 23, 38, 46, 49, 56, 66, 85, 91], 720),
  ([3, 6, 7, 9, 14, 16, 17, 21, 23, 38, 46, 72, 78, 80, 87, 101, 107, 130, 133, 173, 183], 22320)
]

private def blk3 : List (List ℕ × ℕ) := [
  ([1, 2, 7, 9, 16, 21, 23, 29, 138, 157, 162, 190, 198, 227, 248, 273, 292, 309, 346], 48240),
  ([3, 7, 9, 16, 21, 24, 50, 70, 108, 113, 120, 141, 152, 163, 168, 172], 4080),
  ([0, 2, 3, 4, 7, 9, 12, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111, 206], 5040),
  ([1, 2, 4, 5, 7, 8, 9, 12, 16, 18, 21, 22, 23, 32, 36, 38, 42, 46, 47, 49, 50, 55, 56, 61, 66, 69, 70, 85, 95, 108, 113, 120, 141, 152, 163, 168, 172], 20563200),
  ([0, 3, 7, 9, 13, 16, 21, 23, 27, 29, 30, 38, 40, 46, 48, 49, 62, 75, 81, 118, 124], 7920),
  ([4, 7, 15, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([3, 7, 9, 10, 16, 21, 23, 28, 33, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([4, 7, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 105], 360),
  ([0, 7, 9, 16, 21, 35, 68, 106, 121, 159, 164, 199, 206, 213, 226, 266, 275], 14760),
  ([3, 5, 6, 7, 8, 9, 15, 16, 19, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([0, 2, 3, 4, 7, 8, 9, 14, 16, 21, 23, 38, 44, 57, 93, 100, 115, 129, 154, 158, 186, 201, 215], 33120),
  ([5, 7, 12, 22, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 134, 139, 146, 149, 160, 249], 262080),
  ([0, 4, 7, 9, 15, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([3, 6, 7, 9, 16, 21, 23, 25, 29, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 18720),
  ([0, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 21, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([3, 4, 6, 7, 9, 12, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 4, 5, 6, 7, 8, 9, 12, 15, 16, 19, 21, 22, 23, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([1, 2, 6, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 21, 22, 23, 32, 36, 42, 47, 55, 69, 95, 111], 5040),
  ([5, 7, 9, 12, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95, 206], 5040),
  ([0, 7, 9, 16, 21, 165, 194, 202, 206, 230, 278, 285, 305, 326, 344, 367, 370], 75960),
  ([1, 2, 4, 6, 7, 9, 14, 16, 21, 23, 26, 38, 46, 49, 53, 104, 148, 167, 176, 184, 218, 231, 247, 264, 279], 228960),
  ([2, 3, 6, 7, 9, 10, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 18720),
  ([4, 6, 7, 9, 16, 19, 21, 23, 38, 46, 49, 56, 66, 85], 360),
  ([0, 3, 4, 7, 8, 9, 16, 17, 19, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([2, 4, 15, 80], 6),
  ([7, 9, 16, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192, 197, 254], 22320),
  ([3, 5, 6, 7, 9, 12, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 2, 6, 7, 8, 9, 12, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 80, 95, 111], 5040),
  ([4, 7, 9, 16, 21, 23, 27, 30, 38, 40, 46, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([1, 2, 4, 6, 105], 6),
  ([2, 3, 4, 6, 7, 9, 15, 16, 17, 19, 21, 23, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([0, 1, 3, 4, 5, 6, 7, 12, 17, 22, 32, 36, 42, 47, 55, 61, 69, 72, 78, 87, 95, 101, 107, 130, 133, 173, 183, 192], 312480),
  ([4, 15, 206], 6),
  ([0, 4, 6, 7, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([3, 5, 7, 9, 12, 13, 22, 30, 32, 36, 40, 42, 47, 48, 55, 61, 62, 69, 75, 81, 95, 118, 124, 137, 143], 110880),
  ([0, 4, 6, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([3, 6, 7, 8, 9, 14, 16, 21, 23, 38, 46, 63, 86, 98, 116, 151, 171, 182, 206, 235, 242, 281, 283], 159840),
  ([0, 2, 4, 7, 9, 13, 16, 21, 23, 27, 30, 38, 40, 46, 48, 75, 81, 118, 124, 137, 143], 7920),
  ([6, 7, 9, 16, 21, 23, 38, 46, 49, 56, 66, 80, 85], 360),
  ([0, 2, 4, 6, 7, 9, 11, 15, 16, 19, 21, 25, 28, 33, 43, 45, 52, 58, 59, 65, 74, 76, 82, 83, 99, 110, 126, 134, 139, 142, 146, 149], 2134080),
  ([2, 7, 9, 12, 15, 16, 19, 21, 22, 23, 32, 36, 39, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([1, 7, 9, 16, 20, 21, 23, 38, 46, 86, 98, 116, 151, 171, 182, 235, 242, 281, 283], 26640),
  ([2, 3, 4, 5, 7, 9, 12, 16, 21, 22, 28, 32, 33, 36, 42, 43, 47, 55, 58, 61, 69, 74, 76, 82, 95, 99, 126, 142, 144], 383040),
  ([0, 1, 4, 6, 7, 9, 16, 21, 38, 46, 49, 56, 66, 85, 91], 360),
  ([1, 2, 4, 5, 6, 7, 8, 9, 12, 16, 21, 22, 23, 32, 36, 47, 55, 61, 69, 80, 95, 111], 5040),
  ([0, 2, 4, 6, 7, 9, 15, 16, 19, 21, 23, 38, 46, 49, 56, 66], 360),
  ([2, 4, 7, 9, 10, 14, 16, 21, 23, 38, 89, 132, 166, 236, 271, 310, 327, 336, 353, 357, 365], 182880),
  ([0, 1, 2, 4, 6, 7, 8, 9, 15, 16, 21, 23, 38, 46, 49, 56, 66], 360),
  ([4, 7, 15, 17, 25, 45, 52, 59, 65, 72, 78, 83, 87, 101, 107, 110, 130, 133, 134, 139, 146, 149, 173, 183, 192, 206], 1740960)
]

private def blk4 : List (List ℕ × ℕ) := [
  ([0, 2, 5, 6, 7, 8, 9, 14, 15, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([1, 2, 3, 4, 5, 7, 9, 11, 12, 16, 21, 22, 32, 33, 36, 42, 43, 47, 55, 58, 61, 69, 74, 76, 82, 95, 99, 126, 142, 144], 383040),
  ([0, 3, 7, 9, 10, 11, 16, 21, 23, 28, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([1, 3, 7, 9, 10, 11, 16, 21, 23, 28, 33, 38, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([1, 4, 7, 8, 9, 12, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111, 206], 5040),
  ([2, 9, 15, 16, 21, 23, 38, 46, 49, 56, 66, 80, 85], 360),
  ([0, 2, 3, 6, 7, 9, 15, 16, 21, 23, 38, 46, 49, 56, 127, 145, 237, 251, 304, 338, 342, 351, 359, 362, 368], 989280),
  ([4, 7, 9, 15, 16, 21, 23, 31, 38, 57, 93, 100, 115, 129, 154, 158, 186, 201, 215], 16560),
  ([0, 7, 9, 15, 16, 21, 23, 26, 38, 46, 49, 56, 66, 85], 360),
  ([5, 7, 9, 12, 15, 16, 21, 22, 23, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 2, 5, 6, 7, 9, 12, 13, 15, 16, 22, 26, 27, 30, 32, 36, 40, 42, 47, 48, 55, 61, 62, 69, 75, 81, 95, 118, 124, 137], 332640),
  ([6, 26, 105], 6),
  ([0, 1, 3, 4, 6, 7, 8, 9, 16, 21, 37, 54, 71, 155, 170, 205, 210, 228, 239, 246, 253], 20880),
  ([1, 2, 4, 6, 7, 10, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([0, 6, 15, 105], 6),
  ([3, 6, 7, 9, 16, 21, 23, 25, 38, 52, 59, 65, 83, 110, 134, 139, 146, 149, 160], 9360),
  ([1, 2, 6, 7, 9, 16, 21, 23, 25, 38, 45, 52, 59, 83, 110, 134, 139, 146, 149, 160], 9360),
  ([4, 7, 9, 12, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 134, 139, 146, 149], 131040),
  ([0, 1, 7, 9, 16, 21, 24, 50, 70, 108, 113, 120, 141, 152, 163, 168, 172], 4080),
  ([1, 6, 15, 80], 6),
  ([0, 2, 4, 6, 7, 9, 16, 21, 23, 38, 46, 79, 103, 136, 175, 243, 244, 263, 269, 312, 325, 341], 113760),
  ([3, 6, 7, 9, 15, 21, 23, 26, 38, 46, 49, 56, 66, 85], 360),
  ([0, 2, 7, 9, 16, 21, 23, 27, 30, 38, 40, 46, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([2, 4, 6, 7, 9, 16, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([0, 3, 4, 6, 9, 10, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([5, 7, 9, 12, 15, 16, 21, 22, 23, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([2, 7, 9, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 9360),
  ([1, 2, 4, 6, 7, 9, 16, 21, 23, 38, 49, 56, 66, 85, 91], 360),
  ([0, 1, 2, 4, 6, 7, 9, 16, 21, 23, 38, 46, 49, 56, 85, 91], 360),
  ([5, 7, 9, 12, 15, 16, 19, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 2, 7, 9, 12, 22, 28, 32, 33, 36, 42, 43, 47, 55, 58, 61, 69, 74, 76, 82, 95, 99, 111, 126, 142, 144], 191520),
  ([1, 2, 7, 9, 13, 16, 21, 23, 27, 29, 30, 38, 40, 46, 48, 49, 62, 75, 81, 118, 124], 7920),
  ([0, 6, 15, 105], 6),
  ([1, 5, 6, 7, 9, 11, 12, 16, 21, 22, 23, 28, 32, 33, 36, 42, 43, 47, 55, 58, 61, 69, 74, 76, 82, 99, 126, 142], 191520),
  ([0, 4, 5, 6, 7, 9, 12, 14, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 49, 55, 61, 69], 5040),
  ([5, 7, 9, 12, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 134, 139, 146, 149], 131040),
  ([0, 2, 3, 4, 7, 9, 16, 21, 23, 114, 150, 178, 179, 191, 207, 255, 274, 298, 314, 337], 43920),
  ([3, 6, 7, 9, 15, 16, 21, 23, 26, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192, 197], 22320),
  ([0, 3, 4, 6, 7, 9, 14, 15, 16, 21, 60, 68, 106, 121, 159, 164, 199, 213, 226, 266, 275], 29520),
  ([7, 9, 11, 15, 16, 21, 23, 28, 33, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 290], 41040),
  ([0, 7, 9, 16, 21, 35, 60, 106, 121, 159, 164, 199, 206, 213, 226, 266, 275], 14760),
  ([2, 5, 7, 9, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 80, 95], 5040),
  ([7, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91, 97], 360),
  ([1, 2, 4, 6, 8, 9, 12, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 80, 95, 111], 5040),
  ([3, 6, 7, 9, 16, 21, 23, 25, 29, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 18720),
  ([1, 2, 4, 6, 7, 9, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([0, 2, 4, 6, 105], 6),
  ([3, 5, 6, 7, 8, 9, 12, 15, 16, 21, 23, 26, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([1, 7, 9, 16, 21, 23, 38, 46, 49, 56], 60),
  ([5, 7, 9, 12, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 134, 139, 146, 149], 131040)
]

private def blk5 : List (List ℕ × ℕ) := [
  ([0, 4, 5, 6, 7, 8, 9, 12, 15, 16, 19, 21, 22, 23, 32, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([1, 2, 4, 5, 6, 7, 8, 9, 12, 16, 21, 22, 23, 32, 36, 42, 55, 61, 69, 80, 95, 111], 5040),
  ([0, 2, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 95, 111], 5040),
  ([4, 7, 9, 15, 16, 21, 23, 25, 38, 45, 52, 59, 65, 83, 110, 134, 139, 146, 149], 9360),
  ([3, 7, 9, 16, 18, 21, 50, 70, 108, 113, 120, 141, 152, 163, 168, 172, 249], 8160),
  ([1, 2, 6, 15, 26], 6),
  ([3, 7, 8, 9, 10, 16, 21, 23, 38, 46, 67, 114, 150, 178, 179, 191, 207, 255, 274, 298, 314], 87840),
  ([1, 2, 4, 5, 6, 7, 9, 12, 14, 16, 21, 22, 23, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 10080),
  ([0, 1, 3, 7, 9, 16, 18, 21, 24, 50, 108, 113, 120, 141, 152, 163, 168, 172], 4080),
  ([4, 8, 15, 26], 6),
  ([0, 2, 4, 6, 7, 9, 14, 15, 16, 21, 23, 26, 38, 46, 63, 86, 98, 116, 151, 171, 182, 235, 242, 281, 283], 159840),
  ([2, 6, 7, 8, 9, 13, 15, 17, 19, 27, 30, 40, 48, 62, 72, 75, 78, 81, 87, 101, 107, 118, 124, 130, 133, 137, 173, 183, 192], 1473120),
  ([0, 6, 9, 15, 16, 21, 23, 26, 38, 46, 49, 56, 66, 85], 360),
  ([3, 6, 7, 9, 16, 21, 23, 90, 96, 105, 109, 123, 153, 169, 200, 211, 223, 234, 252], 30960),
  ([1, 6, 7, 9, 16, 21, 23, 38, 45, 52, 59, 65, 83, 110, 134, 139, 146, 149, 160], 9360),
  ([5, 7, 9, 12, 22, 27, 30, 32, 36, 40, 42, 47, 48, 55, 61, 62, 69, 75, 81, 95, 118, 124, 137, 143, 249], 221760),
  ([0, 1, 2, 15, 105], 6),
  ([1, 7, 9, 10, 16, 21, 23, 28, 33, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([0, 3, 4, 6, 7, 8, 9, 16, 21, 54, 64, 71, 155, 170, 205, 210, 228, 239, 246, 253], 20880),
  ([1, 3, 6, 7, 9, 12, 15, 16, 19, 21, 22, 26, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([0, 1, 3, 4, 6, 7, 8, 9, 16, 21, 37, 54, 64, 155, 170, 205, 210, 228, 239, 246, 253], 20880),
  ([2, 6, 7, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 9360),
  ([0, 2, 7, 9, 15, 16, 21, 135, 161, 196, 229, 261, 280, 289, 319, 320, 347, 354], 47160),
  ([3, 5, 7, 9, 12, 13, 22, 27, 32, 36, 40, 42, 47, 48, 55, 61, 62, 69, 75, 81, 95, 118, 124, 137, 143], 110880),
  ([4, 6, 7, 8, 9, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([2, 4, 7, 9, 13, 16, 21, 23, 27, 30, 38, 40, 46, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([0, 1, 2, 15, 105], 6),
  ([3, 6, 7, 8, 9, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([1, 2, 3, 5, 6, 7, 9, 12, 16, 22, 32, 34, 36, 42, 47, 55, 61, 69, 79, 95, 103, 136, 175, 243, 244, 263, 269, 312, 325], 1592640),
  ([3, 6, 8, 80], 6),
  ([0, 2, 6, 7, 9, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 9360),
  ([5, 6, 9, 12, 15, 16, 21, 22, 23, 26, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 2, 4, 6, 7, 8, 9, 14, 15, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([2, 4, 6, 7, 9, 16, 21, 38, 46, 49, 56, 66, 85, 91], 360),
  ([0, 3, 4, 6, 80], 6),
  ([1, 7, 9, 16, 24, 29, 50, 70, 108, 113, 120, 141, 152, 163, 168, 172], 4080),
  ([0, 2, 4, 6, 7, 9, 16, 21, 23, 46, 49, 56, 66, 85, 91], 360),
  ([1, 2, 4, 6, 7, 9, 16, 21, 23, 38, 46, 56, 66, 85, 91], 360),
  ([7, 9, 11, 16, 21, 23, 28, 33, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 249], 27360),
  ([3, 5, 6, 7, 9, 12, 15, 16, 21, 22, 23, 26, 32, 36, 38, 42, 47, 55, 61, 69, 95], 5040),
  ([1, 2, 7, 9, 16, 21, 23, 29, 38, 46, 180, 212, 221, 288, 297, 350, 352, 358, 371, 373, 374], 390240),
  ([1, 3, 7, 9, 16, 18, 21, 24, 70, 108, 113, 120, 141, 152, 163, 168, 172], 4080),
  ([3, 5, 7, 8, 9, 10, 12, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 134, 139, 146, 149], 262080),
  ([3, 4, 5, 7, 9, 12, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 4, 7, 9, 13, 16, 21, 23, 30, 38, 40, 46, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([2, 7, 9, 12, 15, 16, 19, 21, 22, 23, 26, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([0, 2, 3, 4, 6, 7, 9, 14, 16, 21, 92, 214, 222, 250, 284, 291, 313, 316, 323, 333, 361], 98640),
  ([2, 3, 5, 7, 8, 10, 12, 22, 32, 36, 42, 44, 47, 55, 57, 61, 69, 93, 95, 100, 115, 129, 154, 158, 186, 201, 215], 463680),
  ([3, 7, 10, 25, 45, 52, 59, 65, 72, 78, 83, 87, 101, 107, 110, 130, 133, 134, 139, 146, 149, 173, 183, 192, 197, 249], 2321280),
  ([3, 6, 7, 9, 10, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320)
]

private def blk6 : List (List ℕ × ℕ) := [
  ([0, 1, 2, 4, 6, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([7, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 254], 360),
  ([0, 4, 7, 9, 15, 16, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([3, 4, 7, 9, 16, 21, 29, 140, 208, 216, 238, 268, 276, 307, 318, 335, 339, 348], 66720),
  ([7, 9, 16, 21, 23, 28, 29, 33, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([3, 5, 6, 7, 9, 12, 15, 16, 21, 22, 23, 26, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 1, 2, 6, 7, 9, 15, 16, 17, 21, 23, 38, 78, 87, 101, 107, 130, 133, 173, 183, 192, 197], 22320),
  ([2, 3, 4, 7, 8, 9, 16, 21, 23, 25, 38, 45, 46, 52, 59, 65, 83, 110, 134, 139, 146, 149], 18720),
  ([1, 3, 12, 22, 27, 30, 32, 36, 40, 42, 47, 48, 55, 61, 62, 69, 75, 81, 95, 111, 118, 124, 137, 143], 110880),
  ([4, 7, 9, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192, 302], 22320),
  ([2, 15, 19, 26], 6),
  ([1, 2, 3, 7, 9, 10, 16, 21, 23, 73, 88, 128, 147, 174, 203, 224, 270, 277, 286, 300], 33840),
  ([0, 2, 3, 7, 9, 16, 21, 23, 29, 51, 88, 128, 147, 174, 203, 224, 270, 277, 286, 300], 33840),
  ([5, 7, 9, 12, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95, 206], 5040),
  ([1, 7, 9, 11, 16, 21, 23, 29, 33, 38, 43, 46, 49, 56, 58, 74, 76, 82, 99, 126, 142, 144], 27360),
  ([1, 7, 9, 16, 21, 23, 84, 122, 156, 185, 195, 204, 233, 272, 306, 328, 343], 25560),
  ([2, 4, 7, 9, 10, 13, 16, 21, 23, 27, 30, 38, 40, 46, 48, 49, 62, 75, 81, 118, 124], 7920),
  ([4, 6, 7, 9, 15, 16, 21, 23, 38, 46, 49, 56, 66, 85], 360),
  ([1, 2, 7, 9, 11, 16, 21, 23, 28, 29, 33, 38, 43, 46, 49, 56, 58, 76, 82, 99, 126, 142, 144], 27360),
  ([4, 6, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([1, 2, 4, 6, 7, 9, 13, 16, 25, 27, 30, 40, 45, 48, 52, 59, 62, 65, 75, 81, 83, 97, 110, 118, 124, 134, 137, 139, 146, 149], 1235520),
  ([6, 7, 9, 12, 15, 16, 19, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95], 5040),
  ([0, 6, 15, 105], 6),
  ([2, 5, 6, 7, 8, 9, 15, 16, 19, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([3, 6, 7, 9, 14, 15, 16, 17, 21, 23, 38, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320),
  ([3, 6, 7, 15, 25, 26, 45, 52, 59, 65, 83, 89, 110, 132, 134, 139, 146, 149, 166, 236, 271, 310, 327, 336, 353, 357, 365], 14264640),
  ([0, 4, 7, 9, 16, 18, 21, 23, 24, 38, 46, 50, 70, 108, 113, 120, 141, 152, 163, 206], 12240),
  ([2, 7, 15, 19, 26, 77, 258, 301, 355, 356, 363, 366, 369, 372, 376, 377], 110520),
  ([3, 4, 7, 9, 16, 21, 23, 38, 117, 177, 187, 219, 240, 245, 259, 293, 296, 329, 334], 69840),
  ([3, 5, 6, 7, 12, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 55, 61, 69, 95, 105], 5040),
  ([0, 2, 5, 6, 7, 8, 9, 12, 15, 16, 19, 21, 23, 32, 36, 42, 47, 55, 61, 69, 95, 111], 5040),
  ([4, 5, 7, 8, 9, 12, 15, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 49, 55, 61, 69], 5040),
  ([0, 6, 19, 97], 6),
  ([1, 3, 7, 9, 16, 21, 23, 38, 63, 86, 98, 116, 151, 171, 182, 235, 242, 249, 281, 283], 53280),
  ([3, 12, 22, 25, 32, 36, 42, 45, 47, 52, 55, 59, 61, 65, 69, 83, 95, 110, 111, 134, 139, 146, 149], 131040),
  ([1, 2, 4, 5, 7, 9, 12, 16, 19, 21, 22, 23, 32, 36, 38, 42, 46, 47, 49, 55, 61, 69], 5040),
  ([0, 2, 3, 4, 5, 6, 7, 9, 12, 16, 21, 22, 23, 32, 36, 38, 42, 46, 47, 49, 55, 61, 69], 5040),
  ([4, 5, 7, 9, 10, 11, 12, 14, 16, 21, 22, 28, 32, 33, 36, 42, 43, 47, 55, 58, 61, 69, 74, 76, 82, 95, 99, 126, 142], 383040),
  ([0, 2, 3, 4, 8, 9, 14, 16, 21, 23, 38, 46, 49, 56, 66, 85, 91], 720),
  ([1, 4, 6, 7, 9, 21, 23, 38, 46, 49, 56, 66, 85, 91], 360),
  ([0, 6, 7, 9, 13, 16, 21, 23, 27, 30, 38, 46, 48, 62, 75, 81, 118, 124, 137, 143], 7920),
  ([7, 9, 16, 17, 28, 33, 43, 58, 72, 74, 76, 78, 82, 87, 99, 101, 107, 126, 130, 133, 142, 144, 173, 183, 192, 249], 1696320),
  ([0, 2, 4, 7, 9, 13, 16, 21, 23, 27, 30, 38, 40, 46, 48, 62, 81, 118, 124, 137, 143], 7920),
  ([7, 9, 16, 21, 23, 38, 46, 49, 56, 66, 85, 254], 360),
  ([0, 8, 15, 80], 6),
  ([2, 4, 5, 6, 7, 9, 12, 14, 15, 16, 19, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 95], 5040),
  ([0, 2, 6, 7, 9, 15, 16, 21, 23, 38, 46, 49, 56, 66, 80], 360),
  ([1, 2, 4, 6, 7, 9, 12, 16, 21, 22, 23, 32, 36, 42, 47, 55, 61, 69, 80, 95, 111], 5040),
  ([0, 2, 4, 6, 7, 9, 15, 16, 19, 21, 23, 38, 46, 49, 56, 66], 360),
  ([3, 6, 7, 9, 14, 15, 16, 17, 19, 21, 23, 72, 78, 87, 101, 107, 130, 133, 173, 183, 192], 22320)
]

private lemma blk1_ok : checkBlock 301 blk1 = true := by decide +kernel
private lemma blk2_ok : checkBlock 351 blk2 = true := by decide +kernel
private lemma blk3_ok : checkBlock 401 blk3 = true := by decide +kernel
private lemma blk4_ok : checkBlock 451 blk4 = true := by decide +kernel
private lemma blk5_ok : checkBlock 501 blk5 = true := by decide +kernel
private lemma blk6_ok : checkBlock 551 blk6 = true := by decide +kernel

private lemma blk1_len : blk1.length = 50 := rfl
private lemma blk2_len : blk2.length = 50 := rfl
private lemma blk3_len : blk3.length = 50 := rfl
private lemma blk4_len : blk4.length = 50 := rfl
private lemma blk5_len : blk5.length = 50 := rfl
private lemma blk6_len : blk6.length = 50 := rfl

end OMA_oeis_a334353_R1_H3_R1_H2_R1_H1

open OMA_oeis_a334353_R1_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a334353_R1_H3_R1_H2_R1.H1 := by
  intro m hlo hhi
  have hm0 : 0 < m := by omega
  by_cases h1 : m ≤ 350
  · exact checkBlock_sound 301 blk1 blk1_ok m (by omega) (by rw [blk1_len]; omega) hm0 hhi
  by_cases h2 : m ≤ 400
  · exact checkBlock_sound 351 blk2 blk2_ok m (by omega) (by rw [blk2_len]; omega) hm0 hhi
  by_cases h3 : m ≤ 450
  · exact checkBlock_sound 401 blk3 blk3_ok m (by omega) (by rw [blk3_len]; omega) hm0 hhi
  by_cases h4 : m ≤ 500
  · exact checkBlock_sound 451 blk4 blk4_ok m (by omega) (by rw [blk4_len]; omega) hm0 hhi
  by_cases h5 : m ≤ 550
  · exact checkBlock_sound 501 blk5 blk5_ok m (by omega) (by rw [blk5_len]; omega) hm0 hhi
  exact checkBlock_sound 551 blk6 blk6_ok m (by omega) (by rw [blk6_len]; omega) hm0 hhi
