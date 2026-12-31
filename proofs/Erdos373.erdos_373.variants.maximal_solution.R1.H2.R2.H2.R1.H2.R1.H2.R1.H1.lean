import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos373.erdos_373.variants.maximal_solution.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @benfavre

private def isPrime600 (m : ℕ) : Bool :=
  2 ≤ m && (List.range' 2 24).all fun d => m < d * d || m % d != 0

private lemma isPrime600_prime {m : ℕ} (hm : m ≤ 600) (h : isPrime600 m = true) : m.Prime := by
  unfold isPrime600 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨hm2, hall⟩ := h
  rw [Nat.prime_def_lt']
  refine ⟨hm2, fun d hd2 hdm hdvd => ?_⟩
  let q := m / d
  have hmul : d * q = m := Nat.mul_div_cancel' hdvd
  have hq2 : 2 ≤ q := by
    by_contra hq
    have hq1 : q ≤ 1 := by omega
    nlinarith
  have hq_dvd : q ∣ m := ⟨d, by linarith⟩
  let r := min d q
  have hr2 : 2 ≤ r := le_min hd2 hq2
  have hrr : r * r ≤ m := by
    rcases le_total d q with hdq | hqd
    · have : r = d := min_eq_left hdq
      rw [this]; nlinarith
    · have : r = q := min_eq_right hqd
      rw [this]; nlinarith
  have hr25 : r < 26 := by nlinarith
  have hr_mem : r ∈ List.range' 2 24 := by
    rw [List.mem_range']
    exact ⟨r - 2, by omega, by omega⟩
  have hr_dvd : r ∣ m := by
    change min d q ∣ m
    rcases le_total d q with hdq | hqd
    · rw [min_eq_left hdq]; exact hdvd
    · rw [min_eq_right hqd]; exact hq_dvd
  have hmod : m % r = 0 := Nat.mod_eq_zero_of_dvd hr_dvd
  rcases hall r hr_mem with hlt | hne
  · omega
  · exact hne hmod

private def v2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m % 2 = 0 then 1 + v2Fuel fuel (m / 2) else 0

private lemma factorization_two_le_v2Fuel :
    ∀ (fuel m : ℕ), m ≠ 0 → m < 2 ^ fuel → m.factorization 2 ≤ v2Fuel fuel m
  | 0, m, hm0, hm => by simp at hm; omega
  | fuel + 1, m, hm0, hm => by
    unfold v2Fuel
    split_ifs with h2
    · have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero h2
      have hdiv0 : m / 2 ≠ 0 := by omega
      have hdiv_lt : m / 2 < 2 ^ fuel := by rw [pow_succ] at hm; omega
      have hmul : 2 * (m / 2) = m := Nat.mul_div_cancel' hm2
      have hfac : m.factorization 2 = 1 + (m / 2).factorization 2 := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul (by decide) hdiv0, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two]
      have ih := factorization_two_le_v2Fuel fuel (m / 2) hdiv0 hdiv_lt
      omega
    · have hnd : ¬ 2 ∣ m := fun h => h2 (Nat.mod_eq_zero_of_dvd h)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]

private def psTail : List ℕ :=
  [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
   397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]

private def checkGapList : List ℕ → Bool
  | p :: q :: rest =>
      isPrime600 p && decide (p < q) && decide (q - p ≤ 18) &&
        decide (((List.range' (p + 1) (q - p - 1)).map (v2Fuel 10)).sum ≤ 17) &&
        checkGapList (q :: rest)
  | _ => true

private lemma checkGapList_ps : checkGapList (293 :: psTail) = true := by decide

private lemma exists_gap_of_checkGapList :
    ∀ (l : List ℕ) (p : ℕ), checkGapList (p :: l) = true →
      ∀ n, p ≤ n → n < l.getLastD p →
        ∃ a b, isPrime600 a = true ∧ a ≤ n ∧ n < b ∧ b - a ≤ 18 ∧
          ((List.range' (a + 1) (b - a - 1)).map (v2Fuel 10)).sum ≤ 17
  | [], p, _, n, hp, hlt => by simp at hlt; omega
  | q :: rest, p, hchk, n, hp, hlt => by
    unfold checkGapList at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hpr, hpq⟩, hdiff⟩, hv2⟩, hrest⟩ := hchk
    by_cases hnq : n < q
    · exact ⟨p, q, hpr, hp, hnq, hdiff, hv2⟩
    · have hlast : (q :: rest).getLastD p = rest.getLastD q := by
        cases rest with
        | nil => rfl
        | cons r rs =>
          simp only [List.getLastD, List.getLast?_cons_cons]
          cases h : (r :: rs).getLast? with
          | none => simp at h
          | some x => rfl
      rw [hlast] at hlt
      exact exists_gap_of_checkGapList rest q hrest n (by omega) hlt

private lemma sum_Ioc_eq_range' (f : ℕ → ℕ) :
    ∀ (d a : ℕ), ∑ m ∈ Finset.Ioc a (a + d), f m = ((List.range' (a + 1) d).map f).sum
  | 0, a => by simp
  | d + 1, a => by
    have hIoc : Finset.Ioc a (a + (d + 1)) = insert (a + 1) (Finset.Ioc (a + 1) ((a + 1) + d)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : a + 1 ∉ Finset.Ioc (a + 1) ((a + 1) + d) := by simp
    rw [hIoc, Finset.sum_insert hnot, sum_Ioc_eq_range' f d (a + 1), List.range'_succ]
    simp [Nat.add_assoc]

private def stripPrime : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | fuel + 1, p, m => if m % p = 0 then stripPrime fuel p (m / p) else m

private lemma stripPrime_dvd : ∀ (fuel p m : ℕ), stripPrime fuel p m ∣ m
  | 0, _, m => dvd_refl m
  | fuel + 1, p, m => by
    unfold stripPrime
    split_ifs with h
    · exact dvd_trans (stripPrime_dvd fuel p (m / p)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h))
    · exact dvd_refl m

private lemma stripPrime_not_dvd :
    ∀ (fuel p m : ℕ), 2 ≤ p → 0 < m → m < p ^ fuel → ¬ p ∣ stripPrime fuel p m
  | 0, p, m, _, hm0, hm => by simp at hm; omega
  | fuel + 1, p, m, hp, hm0, hm => by
    unfold stripPrime
    split_ifs with h
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero h
      have hdiv0 : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) (by omega)
      have hdiv_lt : m / p < p ^ fuel := by
        rw [pow_succ] at hm
        exact Nat.div_lt_of_lt_mul (by linarith)
      exact stripPrime_not_dvd fuel p (m / p) hp hdiv0 hdiv_lt
    · exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)

private def smooth19 (m : ℕ) : Bool :=
  let m := stripPrime 10 2 m
  let m := stripPrime 7 3 m
  let m := stripPrime 5 5 m
  let m := stripPrime 4 7 m
  let m := stripPrime 3 11 m
  let m := stripPrime 3 13 m
  let m := stripPrime 3 17 m
  let m := stripPrime 3 19 m
  decide (m = 1)

private lemma smooth19_of_factors {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 600)
    (h : ∀ p, p.Prime → p ∣ m → p ≤ 19) : smooth19 m = true := by
  unfold smooth19
  simp only [decide_eq_true_eq]
  set m1 := stripPrime 10 2 m
  set m2 := stripPrime 7 3 m1
  set m3 := stripPrime 5 5 m2
  set m4 := stripPrime 4 7 m3
  set m5 := stripPrime 3 11 m4
  set m6 := stripPrime 3 13 m5
  set m7 := stripPrime 3 17 m6
  set m8 := stripPrime 3 19 m7
  have d1 : m1 ∣ m := stripPrime_dvd 10 2 m
  have d2 : m2 ∣ m1 := stripPrime_dvd 7 3 m1
  have d3 : m3 ∣ m2 := stripPrime_dvd 5 5 m2
  have d4 : m4 ∣ m3 := stripPrime_dvd 4 7 m3
  have d5 : m5 ∣ m4 := stripPrime_dvd 3 11 m4
  have d6 : m6 ∣ m5 := stripPrime_dvd 3 13 m5
  have d7 : m7 ∣ m6 := stripPrime_dvd 3 17 m6
  have d8 : m8 ∣ m7 := stripPrime_dvd 3 19 m7
  have dm1 : m1 ≤ 600 := le_trans (Nat.le_of_dvd hm0 d1) hm
  have hm1 : 0 < m1 := Nat.pos_of_dvd_of_pos d1 hm0
  have dm2 : m2 ≤ 600 := le_trans (Nat.le_of_dvd hm1 d2) dm1
  have hm2 : 0 < m2 := Nat.pos_of_dvd_of_pos d2 hm1
  have dm3 : m3 ≤ 600 := le_trans (Nat.le_of_dvd hm2 d3) dm2
  have hm3 : 0 < m3 := Nat.pos_of_dvd_of_pos d3 hm2
  have dm4 : m4 ≤ 600 := le_trans (Nat.le_of_dvd hm3 d4) dm3
  have hm4 : 0 < m4 := Nat.pos_of_dvd_of_pos d4 hm3
  have dm5 : m5 ≤ 600 := le_trans (Nat.le_of_dvd hm4 d5) dm4
  have hm5 : 0 < m5 := Nat.pos_of_dvd_of_pos d5 hm4
  have dm6 : m6 ≤ 600 := le_trans (Nat.le_of_dvd hm5 d6) dm5
  have hm6 : 0 < m6 := Nat.pos_of_dvd_of_pos d6 hm5
  have dm7 : m7 ≤ 600 := le_trans (Nat.le_of_dvd hm6 d7) dm6
  have hm7 : 0 < m7 := Nat.pos_of_dvd_of_pos d7 hm6
  have n2 : ¬ 2 ∣ m1 := stripPrime_not_dvd 10 2 m (by omega) hm0 (by omega)
  have n3 : ¬ 3 ∣ m2 := stripPrime_not_dvd 7 3 m1 (by omega) hm1 (by omega)
  have n5 : ¬ 5 ∣ m3 := stripPrime_not_dvd 5 5 m2 (by omega) hm2 (by omega)
  have n7 : ¬ 7 ∣ m4 := stripPrime_not_dvd 4 7 m3 (by omega) hm3 (by omega)
  have n11 : ¬ 11 ∣ m5 := stripPrime_not_dvd 3 11 m4 (by omega) hm4 (by omega)
  have n13 : ¬ 13 ∣ m6 := stripPrime_not_dvd 3 13 m5 (by omega) hm5 (by omega)
  have n17 : ¬ 17 ∣ m7 := stripPrime_not_dvd 3 17 m6 (by omega) hm6 (by omega)
  have n19 : ¬ 19 ∣ m8 := stripPrime_not_dvd 3 19 m7 (by omega) hm7 (by omega)
  by_contra hne
  have hp : m8.minFac.Prime := Nat.minFac_prime hne
  have hpd : m8.minFac ∣ m8 := Nat.minFac_dvd m8
  have hpm : m8.minFac ∣ m :=
    dvd_trans hpd (dvd_trans d8 (dvd_trans d7 (dvd_trans d6
      (dvd_trans d5 (dvd_trans d4 (dvd_trans d3 (dvd_trans d2 d1)))))))
  have hple : m8.minFac ≤ 19 := h m8.minFac hp hpm
  have hcases : m8.minFac = 2 ∨ m8.minFac = 3 ∨ m8.minFac = 5 ∨ m8.minFac = 7 ∨
      m8.minFac = 11 ∨ m8.minFac = 13 ∨ m8.minFac = 17 ∨ m8.minFac = 19 := by
    have h2 := hp.two_le
    interval_cases hval : m8.minFac <;> first | omega | (exfalso; norm_num at hp)
  rcases hcases with he | he | he | he | he | he | he | he <;> rw [he] at hpd
  · exact n2 (dvd_trans hpd (dvd_trans d8 (dvd_trans d7 (dvd_trans d6 (dvd_trans d5 (dvd_trans d4 (dvd_trans d3 d2)))))))
  · exact n3 (dvd_trans hpd (dvd_trans d8 (dvd_trans d7 (dvd_trans d6 (dvd_trans d5 (dvd_trans d4 d3))))))
  · exact n5 (dvd_trans hpd (dvd_trans d8 (dvd_trans d7 (dvd_trans d6 (dvd_trans d5 d4)))))
  · exact n7 (dvd_trans hpd (dvd_trans d8 (dvd_trans d7 (dvd_trans d6 d5))))
  · exact n11 (dvd_trans hpd (dvd_trans d8 (dvd_trans d7 d6)))
  · exact n13 (dvd_trans hpd (dvd_trans d8 d7))
  · exact n17 (dvd_trans hpd d8)
  · exact n19 hpd

private def smoothPairs : List ℕ :=
  [324, 325, 343, 351, 352, 361, 364, 375, 385, 400, 441, 442, 456, 476, 495, 513, 540, 561, 595]

private def checkSmoothChunk (start : ℕ) : Bool :=
  (List.range' start 30).all fun n =>
    !(smooth19 n && smooth19 (n - 1)) || smoothPairs.any (fun x => decide (x = n))

private def checkAllSmooth : Bool :=
  (List.range' 0 10).all fun j => checkSmoothChunk (301 + 30 * j)

private lemma checkAllSmooth_eq : checkAllSmooth = true := by decide

private def checkTriples : Bool :=
  smoothPairs.all fun n =>
    (List.range' 2 16).all fun k =>
      !((List.range k).all fun i => smooth19 (n - i)) ||
        (List.range' 7 15).all fun b =>
          !(decide (k < b)) ||
            decide (n.descFactorial k % b.factorial ≠ 0) ||
            (decide (n = 352) && decide (k = 3) && decide (b = 7)) ||
            (decide (n = 442) && decide (k = 3) && decide (b = 7))

private lemma checkTriples_eq : checkTriples = true := by decide

theorem OMA.solution :
    OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k b t e h300 h600 _ hk2 hkb hb7 hbnk hch ht htfac _
  exfalso
  have hlast : psTail.getLastD 293 = 601 := by decide
  obtain ⟨q, qnext, hq_isprime, hq_le, hn_lt_qnext, hqdiff, hv2_sum⟩ :=
    exists_gap_of_checkGapList psTail 293 checkGapList_ps n (by omega) (by omega)
  have hq_prime : q.Prime := isPrime600_prime (by omega) hq_isprime
  have hdesc_eq : n.descFactorial k = b.factorial * t := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n k
    rw [h1, ht, ← mul_assoc, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))]
  have hq_le_nk : q ≤ n - k := by
    by_contra hlt
    have hnk_lt_q : n - k < q := by omega
    have hkq : k < q := by omega
    have hq_dvd_desc : q ∣ n.descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      have hmem : n - q ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hsub : n - (n - q) = q := by omega
      rw [← hsub]
      exact Finset.dvd_prod_of_mem (fun i => n - i) hmem
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hq_dvd_desc
    rcases hq_prime.dvd_mul.mp hq_dvd_desc with hkf | hchq
    · have := hq_prime.dvd_factorial.mp hkf
      omega
    · have := hch q hq_prime hchq
      omega
  have hk17 : k ≤ 17 := by omega
  have hb21 : b ≤ 21 := by
    by_contra hb22
    have h22 : 22 ≤ b := by omega
    have h2_22 : 2 ^ 19 ∣ Nat.factorial 22 := ⟨2143861251406875, by norm_num⟩
    have h2_desc : 2 ^ 19 ∣ n.descFactorial k :=
      dvd_trans h2_22 (dvd_trans (Nat.factorial_dvd_factorial h22) ⟨t, hdesc_eq⟩)
    have hdesc_ne : n.descFactorial k ≠ 0 :=
      (Nat.descFactorial_pos.mpr (by omega)).ne'
    have h19_le : 19 ≤ (n.descFactorial k).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hdesc_ne).mp h2_desc
    have hprod_eq : n.descFactorial k = ∏ m ∈ Finset.Ioc (n - k) n, m := by
      rw [Nat.descFactorial_eq_prod_range]
      refine Finset.prod_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Ioc]
        omega
      · intro i1 hi1 i2 hi2 heq
        rw [Finset.mem_range] at hi1 hi2
        omega
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        rfl
    have hfac_prod : (n.descFactorial k).factorization 2 =
        ∑ m ∈ Finset.Ioc (n - k) n, m.factorization 2 := by
      rw [hprod_eq, Nat.factorization_prod (fun m hm => by
        rw [Finset.mem_Ioc] at hm; omega), Finsupp.finsetSum_apply]
    have hle_fuel : ∑ m ∈ Finset.Ioc (n - k) n, m.factorization 2 ≤
        ∑ m ∈ Finset.Ioc (n - k) n, v2Fuel 10 m := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Ioc] at hm
      exact factorization_two_le_v2Fuel 10 m (by omega) (by omega)
    have hsub : Finset.Ioc (n - k) n ⊆ Finset.Ioc q (q + (qnext - q - 1)) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm ⊢
      omega
    have hle_Ioc : ∑ m ∈ Finset.Ioc (n - k) n, v2Fuel 10 m ≤
        ∑ m ∈ Finset.Ioc q (q + (qnext - q - 1)), v2Fuel 10 m :=
      Finset.sum_le_sum_of_subset hsub
    have hIoc_eq := sum_Ioc_eq_range' (v2Fuel 10) (qnext - q - 1) q
    omega
  have hsmooth_all : ∀ i < k, smooth19 (n - i) = true := by
    intro i hi
    refine smooth19_of_factors (by omega) (by omega) (fun p hp hpm => ?_)
    have hp_desc : p ∣ n.descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      exact dvd_trans hpm (Finset.dvd_prod_of_mem (fun j => n - j) (Finset.mem_range.mpr hi))
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hp_desc
    have hple21 : p ≤ 21 := by
      rcases hp.dvd_mul.mp hp_desc with hkf | hchp
      · have := hp.dvd_factorial.mp hkf
        omega
      · have := hch p hp hchp
        omega
    by_contra hgt
    have hp20 : p = 20 ∨ p = 21 := by omega
    rcases hp20 with rfl | rfl <;> norm_num at hp
  have hn_sp : n ∈ smoothPairs := by
    let j := (n - 301) / 30
    have hj_mem : j ∈ List.range' 0 10 := by
      rw [List.mem_range']
      exact ⟨j, by omega, by omega⟩
    have hchunk := List.all_eq_true.mp checkAllSmooth_eq j hj_mem
    have hn_chunk : n ∈ List.range' (301 + 30 * j) 30 := by
      rw [List.mem_range']
      exact ⟨(n - 301) % 30, by omega, by omega⟩
    have hsp := List.all_eq_true.mp hchunk n hn_chunk
    have hs0 := hsmooth_all 0 (by omega)
    have hs1 := hsmooth_all 1 (by omega)
    simp only [Nat.sub_zero] at hs0
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      List.any_eq_true, decide_eq_true_eq] at hsp
    rcases hsp with (h0 | h1) | ⟨x, hxmem, hxeq⟩
    · rw [hs0] at h0; cases h0
    · rw [hs1] at h1; cases h1
    · rwa [← hxeq]
  have htri1 := List.all_eq_true.mp checkTriples_eq n hn_sp
  have hk_mem : k ∈ List.range' 2 16 := by
    rw [List.mem_range']
    exact ⟨k - 2, by omega, by omega⟩
  have htri2 := List.all_eq_true.mp htri1 k hk_mem
  have hall_smooth : ((List.range k).all fun i => smooth19 (n - i)) = true := by
    rw [List.all_eq_true]
    intro i hi
    exact hsmooth_all i (List.mem_range.mp hi)
  have hb_mem : b ∈ List.range' 7 15 := by
    rw [List.mem_range']
    exact ⟨b - 7, by omega, by omega⟩
  simp only [hall_smooth, Bool.not_true, Bool.false_or] at htri2
  have htri3 := List.all_eq_true.mp htri2 b hb_mem
  have hmod0 : n.descFactorial k % b.factorial = 0 := by
    rw [hdesc_eq]
    exact Nat.mul_mod_right _ _
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_false_iff_not, decide_eq_true_eq] at htri3
  rcases htri3 with (((hnkb | hne) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
  · exact hnkb hkb
  · exact hne hmod0
  · have ht_val : t = 8580 := by
      have hd : Nat.descFactorial 352 3 = 43243200 := by decide
      have hf : Nat.factorial 7 = 5040 := by decide
      rw [hd, hf] at hdesc_eq
      omega
    subst ht_val
    have h13 : Nat.factorial 13 ∣ 8580 := htfac 13 (by norm_num) ⟨660, by norm_num⟩
    have hle : Nat.factorial 13 ≤ 8580 := Nat.le_of_dvd (by norm_num) h13
    have hgt : 8580 < Nat.factorial 13 := by norm_num [Nat.factorial]
    omega
  · have ht_val : t = 17017 := by
      have hd : Nat.descFactorial 442 3 = 85765680 := by decide
      have hf : Nat.factorial 7 = 5040 := by decide
      rw [hd, hf] at hdesc_eq
      omega
    subst ht_val
    have h17 : Nat.factorial 17 ∣ 17017 := htfac 17 (by norm_num) ⟨1001, by norm_num⟩
    have hle : Nat.factorial 17 ≤ 17017 := Nat.le_of_dvd (by norm_num) h17
    have hgt : 17017 < Nat.factorial 17 := by norm_num [Nat.factorial]
    omega
