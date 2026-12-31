import OMAReductions.R_oeis_a069482_R1_H2_R1_H2_R1

-- Proof oeis-a069482.R1.H2.R1.H2.R1.H1:
-- Every m ∈ (45, 90] has an explicit witness n ∈ [1, 766] (p_n < p_{n+1} ≤ 5843)
-- with sopfr(p_{n+1} - p_n) + sopfr(p_{n+1} + p_n) = m, verified via 100-element
-- prime count blocks and explicit prime factorizations (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a069482

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 11686) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 11686) : isPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 108 := by
      by_contra hgt
      have : (108 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ smallPrimes := by
      have : ∀ q : ℕ, q ≤ 108 → (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89 ∨ q = 97 ∨ q = 101 ∨ q = 103 ∨ q = 107) ∨ ¬ q.Prime := by
        intro q hq; interval_cases q <;> decide
      rcases this p.minFac hm_le with hm | hnot
      · simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]; exact hm
      · exact absurd hm_prime hnot
    rcases hall p.minFac hm_mem with heq | hmod
    · rw [← heq] at hm_sq; nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨h.two_le, hp⟩, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    · refine Or.inr ?_
      have hqp : q.Prime := by
        have : ∀ r ∈ smallPrimes, r.Prime := by decide
        exact this q hq
      intro hmod
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases h.eq_one_or_self_of_dvd q hdvd with h1 | h2
      · have := hqp.two_le; omega
      · exact heq h2.symm

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 11686) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + (List.range' lo len).countP isPrimeB := by
  induction len generalizing lo with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.countP_cons, show lo + (k + 1) = (lo + 1) + k by omega, ih (lo + 1) (by omega),
        Nat.count_succ]
    by_cases hp : isPrimeB lo = true
    · have hpr : lo.Prime := (isPrimeB_iff (by omega)).mp hp
      simp [hp, hpr]; omega
    · have hnp : ¬ lo.Prime := fun hpr => hp ((isPrimeB_iff (by omega)).mpr hpr)
      simp [hp, hnp]

private lemma step_pc (lo len c : ℕ) (hc : (List.range' lo len).countP isPrimeB = c)
    (hhi : lo + len ≤ 11686) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by
  rw [count_add_eq lo len hhi, hc]

private lemma nth_of_consec (p1 p2 k1 : ℕ) (hc1 : Nat.count Nat.Prime p1 = k1)
    (hp1 : isPrimeB p1 = true) (hp2 : isPrimeB p2 = true)
    (hgap : (List.range' (p1 + 1) (p2 - (p1 + 1))).countP isPrimeB = 0)
    (hlt : p1 < p2) (hhi : p2 ≤ 11686) :
    prime (k1 + 2) = p2 := by
  have hpr1 : p1.Prime := (isPrimeB_iff (by omega)).mp hp1
  have hpr2 : p2.Prime := (isPrimeB_iff hhi).mp hp2
  have hc2 : Nat.count Nat.Prime p2 = k1 + 1 := by
    have h1 : Nat.count Nat.Prime (p1 + 1) = k1 + 1 := by rw [Nat.count_succ, if_pos hpr1, hc1]
    have h2 := count_add_eq (p1 + 1) (p2 - (p1 + 1)) (by omega)
    rw [show p1 + 1 + (p2 - (p1 + 1)) = p2 by omega, h1, hgap, add_zero] at h2
    exact h2
  change Nat.nth Nat.Prime (k1 + 2 - 1) = p2
  rw [show k1 + 2 - 1 = k1 + 1 by omega, ← hc2]
  exact Nat.nth_count hpr2

private lemma sopfr_of_list (n : ℕ) (fs : List ℕ) (hprod : fs.prod = n)
    (hpr : fs.all isPrimeB = true) (hhi : n ≤ 11686) :
    sopfr n = fs.sum := by
  have hprimes : ∀ q ∈ fs, q.Prime := fun q hq => by
    have hqb := List.all_eq_true.mp hpr q hq
    have hpos : 0 < n := by
      rw [← hprod]
      exact List.prod_pos (fun r hr => by
        have := List.all_eq_true.mp hpr r hr
        simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at this
        omega)
    have hle : q ≤ n := hprod ▸ Nat.le_of_dvd (hprod ▸ hpos) (List.dvd_prod hq)
    exact (isPrimeB_iff (by omega)).mp hqb
  have hperm : fs.Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique hprod hprimes
  rw [sopfr, ← hperm.sum_eq]

private lemma pc_0 : (List.range' 0 100).countP isPrimeB = 25 := by decide
private lemma pc_1 : (List.range' 100 100).countP isPrimeB = 21 := by decide
private lemma pc_2 : (List.range' 200 100).countP isPrimeB = 16 := by decide
private lemma pc_3 : (List.range' 300 100).countP isPrimeB = 16 := by decide
private lemma pc_4 : (List.range' 400 100).countP isPrimeB = 17 := by decide
private lemma pc_5 : (List.range' 500 100).countP isPrimeB = 14 := by decide
private lemma pc_6 : (List.range' 600 100).countP isPrimeB = 16 := by decide
private lemma pc_7 : (List.range' 700 100).countP isPrimeB = 14 := by decide
private lemma pc_8 : (List.range' 800 100).countP isPrimeB = 15 := by decide
private lemma pc_9 : (List.range' 900 100).countP isPrimeB = 14 := by decide
private lemma pc_10 : (List.range' 1000 100).countP isPrimeB = 16 := by decide
private lemma pc_11 : (List.range' 1100 100).countP isPrimeB = 12 := by decide
private lemma pc_12 : (List.range' 1200 100).countP isPrimeB = 15 := by decide
private lemma pc_13 : (List.range' 1300 100).countP isPrimeB = 11 := by decide
private lemma pc_14 : (List.range' 1400 100).countP isPrimeB = 17 := by decide
private lemma pc_15 : (List.range' 1500 100).countP isPrimeB = 12 := by decide
private lemma pc_16 : (List.range' 1600 100).countP isPrimeB = 15 := by decide
private lemma pc_17 : (List.range' 1700 100).countP isPrimeB = 12 := by decide
private lemma pc_18 : (List.range' 1800 100).countP isPrimeB = 12 := by decide
private lemma pc_19 : (List.range' 1900 100).countP isPrimeB = 13 := by decide
private lemma pc_20 : (List.range' 2000 100).countP isPrimeB = 14 := by decide
private lemma pc_21 : (List.range' 2100 100).countP isPrimeB = 10 := by decide
private lemma pc_22 : (List.range' 2200 100).countP isPrimeB = 15 := by decide
private lemma pc_23 : (List.range' 2300 100).countP isPrimeB = 15 := by decide
private lemma pc_24 : (List.range' 2400 100).countP isPrimeB = 10 := by decide
private lemma pc_25 : (List.range' 2500 100).countP isPrimeB = 11 := by decide
private lemma pc_26 : (List.range' 2600 100).countP isPrimeB = 15 := by decide
private lemma pc_27 : (List.range' 2700 100).countP isPrimeB = 14 := by decide
private lemma pc_28 : (List.range' 2800 100).countP isPrimeB = 12 := by decide
private lemma pc_29 : (List.range' 2900 100).countP isPrimeB = 11 := by decide
private lemma pc_30 : (List.range' 3000 100).countP isPrimeB = 12 := by decide
private lemma pc_31 : (List.range' 3100 100).countP isPrimeB = 10 := by decide
private lemma pc_32 : (List.range' 3200 100).countP isPrimeB = 11 := by decide
private lemma pc_33 : (List.range' 3300 100).countP isPrimeB = 15 := by decide
private lemma pc_34 : (List.range' 3400 100).countP isPrimeB = 11 := by decide
private lemma pc_35 : (List.range' 3500 100).countP isPrimeB = 14 := by decide
private lemma pc_36 : (List.range' 3600 100).countP isPrimeB = 13 := by decide
private lemma pc_37 : (List.range' 3700 100).countP isPrimeB = 12 := by decide
private lemma pc_38 : (List.range' 3800 100).countP isPrimeB = 11 := by decide
private lemma pc_39 : (List.range' 3900 100).countP isPrimeB = 11 := by decide
private lemma pc_40 : (List.range' 4000 100).countP isPrimeB = 15 := by decide
private lemma pc_41 : (List.range' 4100 100).countP isPrimeB = 9 := by decide
private lemma pc_42 : (List.range' 4200 100).countP isPrimeB = 16 := by decide
private lemma pc_43 : (List.range' 4300 100).countP isPrimeB = 9 := by decide
private lemma pc_44 : (List.range' 4400 100).countP isPrimeB = 11 := by decide
private lemma pc_45 : (List.range' 4500 100).countP isPrimeB = 12 := by decide
private lemma pc_46 : (List.range' 4600 100).countP isPrimeB = 12 := by decide
private lemma pc_47 : (List.range' 4700 100).countP isPrimeB = 12 := by decide
private lemma pc_48 : (List.range' 4800 100).countP isPrimeB = 8 := by decide
private lemma pc_49 : (List.range' 4900 100).countP isPrimeB = 15 := by decide
private lemma pc_50 : (List.range' 5000 100).countP isPrimeB = 12 := by decide
private lemma pc_51 : (List.range' 5100 100).countP isPrimeB = 11 := by decide
private lemma pc_52 : (List.range' 5200 100).countP isPrimeB = 10 := by decide
private lemma pc_53 : (List.range' 5300 100).countP isPrimeB = 10 := by decide
private lemma pc_54 : (List.range' 5400 100).countP isPrimeB = 13 := by decide
private lemma pc_55 : (List.range' 5500 100).countP isPrimeB = 13 := by decide
private lemma pc_56 : (List.range' 5600 100).countP isPrimeB = 12 := by decide
private lemma pc_57 : (List.range' 5700 100).countP isPrimeB = 10 := by decide
private lemma pc_58 : (List.range' 5800 43).countP isPrimeB = 6 := by decide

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
private lemma count_2900 : Nat.count Nat.Prime 2900 = 419 := by rw [step_pc 2800 100 12 pc_28 (by omega), count_2800]
private lemma count_3000 : Nat.count Nat.Prime 3000 = 430 := by rw [step_pc 2900 100 11 pc_29 (by omega), count_2900]
private lemma count_3100 : Nat.count Nat.Prime 3100 = 442 := by rw [step_pc 3000 100 12 pc_30 (by omega), count_3000]
private lemma count_3200 : Nat.count Nat.Prime 3200 = 452 := by rw [step_pc 3100 100 10 pc_31 (by omega), count_3100]
private lemma count_3300 : Nat.count Nat.Prime 3300 = 463 := by rw [step_pc 3200 100 11 pc_32 (by omega), count_3200]
private lemma count_3400 : Nat.count Nat.Prime 3400 = 478 := by rw [step_pc 3300 100 15 pc_33 (by omega), count_3300]
private lemma count_3500 : Nat.count Nat.Prime 3500 = 489 := by rw [step_pc 3400 100 11 pc_34 (by omega), count_3400]
private lemma count_3600 : Nat.count Nat.Prime 3600 = 503 := by rw [step_pc 3500 100 14 pc_35 (by omega), count_3500]
private lemma count_3700 : Nat.count Nat.Prime 3700 = 516 := by rw [step_pc 3600 100 13 pc_36 (by omega), count_3600]
private lemma count_3800 : Nat.count Nat.Prime 3800 = 528 := by rw [step_pc 3700 100 12 pc_37 (by omega), count_3700]
private lemma count_3900 : Nat.count Nat.Prime 3900 = 539 := by rw [step_pc 3800 100 11 pc_38 (by omega), count_3800]
private lemma count_4000 : Nat.count Nat.Prime 4000 = 550 := by rw [step_pc 3900 100 11 pc_39 (by omega), count_3900]
private lemma count_4100 : Nat.count Nat.Prime 4100 = 565 := by rw [step_pc 4000 100 15 pc_40 (by omega), count_4000]
private lemma count_4200 : Nat.count Nat.Prime 4200 = 574 := by rw [step_pc 4100 100 9 pc_41 (by omega), count_4100]
private lemma count_4300 : Nat.count Nat.Prime 4300 = 590 := by rw [step_pc 4200 100 16 pc_42 (by omega), count_4200]
private lemma count_4400 : Nat.count Nat.Prime 4400 = 599 := by rw [step_pc 4300 100 9 pc_43 (by omega), count_4300]
private lemma count_4500 : Nat.count Nat.Prime 4500 = 610 := by rw [step_pc 4400 100 11 pc_44 (by omega), count_4400]
private lemma count_4600 : Nat.count Nat.Prime 4600 = 622 := by rw [step_pc 4500 100 12 pc_45 (by omega), count_4500]
private lemma count_4700 : Nat.count Nat.Prime 4700 = 634 := by rw [step_pc 4600 100 12 pc_46 (by omega), count_4600]
private lemma count_4800 : Nat.count Nat.Prime 4800 = 646 := by rw [step_pc 4700 100 12 pc_47 (by omega), count_4700]
private lemma count_4900 : Nat.count Nat.Prime 4900 = 654 := by rw [step_pc 4800 100 8 pc_48 (by omega), count_4800]
private lemma count_5000 : Nat.count Nat.Prime 5000 = 669 := by rw [step_pc 4900 100 15 pc_49 (by omega), count_4900]
private lemma count_5100 : Nat.count Nat.Prime 5100 = 681 := by rw [step_pc 5000 100 12 pc_50 (by omega), count_5000]
private lemma count_5200 : Nat.count Nat.Prime 5200 = 692 := by rw [step_pc 5100 100 11 pc_51 (by omega), count_5100]
private lemma count_5300 : Nat.count Nat.Prime 5300 = 702 := by rw [step_pc 5200 100 10 pc_52 (by omega), count_5200]
private lemma count_5400 : Nat.count Nat.Prime 5400 = 712 := by rw [step_pc 5300 100 10 pc_53 (by omega), count_5300]
private lemma count_5500 : Nat.count Nat.Prime 5500 = 725 := by rw [step_pc 5400 100 13 pc_54 (by omega), count_5400]
private lemma count_5600 : Nat.count Nat.Prime 5600 = 738 := by rw [step_pc 5500 100 13 pc_55 (by omega), count_5500]
private lemma count_5700 : Nat.count Nat.Prime 5700 = 750 := by rw [step_pc 5600 100 12 pc_56 (by omega), count_5600]
private lemma count_5800 : Nat.count Nat.Prime 5800 = 760 := by rw [step_pc 5700 100 10 pc_57 (by omega), count_5700]
private lemma count_5843 : Nat.count Nat.Prime 5843 = 766 := by rw [step_pc 5800 43 6 pc_58 (by omega), count_5800]

private lemma wit_46 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 46 := by
  have hc1 : Nat.count Nat.Prime 109 = 28 := by
    have := count_add_eq 100 (109 - 100) (by omega)
    rw [show 100 + (109 - 100) = 109 by omega, count_100] at this
    rw [this]; exact by decide
  have h1 : prime 29 = 109 := by
    change Nat.nth Nat.Prime (29 - 1) = 109
    rw [show 29 - 1 = 28 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (29 + 1) = 113 :=
    nth_of_consec 109 113 28 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨29, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 222 [2, 3, 37] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_47 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 47 := by
  have hc1 : Nat.count Nat.Prime 211 = 46 := by
    have := count_add_eq 200 (211 - 200) (by omega)
    rw [show 200 + (211 - 200) = 211 by omega, count_200] at this
    rw [this]; exact by decide
  have h1 : prime 47 = 211 := by
    change Nat.nth Nat.Prime (47 - 1) = 211
    rw [show 47 - 1 = 46 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (47 + 1) = 223 :=
    nth_of_consec 211 223 46 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨47, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 434 [2, 7, 31] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_48 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 48 := by
  have hc1 : Nat.count Nat.Prime 1039 = 174 := by
    have := count_add_eq 1000 (1039 - 1000) (by omega)
    rw [show 1000 + (1039 - 1000) = 1039 by omega, count_1000] at this
    rw [this]; exact by decide
  have h1 : prime 175 = 1039 := by
    change Nat.nth Nat.Prime (175 - 1) = 1039
    rw [show 175 - 1 = 174 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (175 + 1) = 1049 :=
    nth_of_consec 1039 1049 174 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨175, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide) (by omega),
      sopfr_of_list 2088 [2, 2, 2, 3, 3, 29] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_49 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 49 := by
  have hc1 : Nat.count Nat.Prime 1621 = 256 := by
    have := count_add_eq 1600 (1621 - 1600) (by omega)
    rw [show 1600 + (1621 - 1600) = 1621 by omega, count_1600] at this
    rw [this]; exact by decide
  have h1 : prime 257 = 1621 := by
    change Nat.nth Nat.Prime (257 - 1) = 1621
    rw [show 257 - 1 = 256 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (257 + 1) = 1627 :=
    nth_of_consec 1621 1627 256 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨257, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 3248 [2, 2, 2, 2, 7, 29] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_50 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 50 := by
  have hc1 : Nat.count Nat.Prime 863 = 149 := by
    have := count_add_eq 800 (863 - 800) (by omega)
    rw [show 800 + (863 - 800) = 863 by omega, count_800] at this
    rw [this]; exact by decide
  have h1 : prime 150 = 863 := by
    change Nat.nth Nat.Prime (150 - 1) = 863
    rw [show 150 - 1 = 149 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (150 + 1) = 877 :=
    nth_of_consec 863 877 149 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨150, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 14 [2, 7] (by decide) (by decide) (by omega),
      sopfr_of_list 1740 [2, 2, 3, 5, 29] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_51 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 51 := by
  have hc1 : Nat.count Nat.Prime 367 = 72 := by
    have := count_add_eq 300 (367 - 300) (by omega)
    rw [show 300 + (367 - 300) = 367 by omega, count_300] at this
    rw [this]; exact by decide
  have h1 : prime 73 = 367 := by
    change Nat.nth Nat.Prime (73 - 1) = 367
    rw [show 73 - 1 = 72 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (73 + 1) = 373 :=
    nth_of_consec 367 373 72 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨73, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 740 [2, 2, 5, 37] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_52 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 52 := by
  have hc1 : Nat.count Nat.Prime 83 = 22 := by
    have := count_add_eq 0 (83 - 0) (by omega)
    rw [show 0 + (83 - 0) = 83 by omega, count_0] at this
    rw [this]; exact by decide
  have h1 : prime 23 = 83 := by
    change Nat.nth Nat.Prime (23 - 1) = 83
    rw [show 23 - 1 = 22 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (23 + 1) = 89 :=
    nth_of_consec 83 89 22 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨23, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 172 [2, 2, 43] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_53 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 53 := by
  have hc1 : Nat.count Nat.Prime 1361 = 217 := by
    have := count_add_eq 1300 (1361 - 1300) (by omega)
    rw [show 1300 + (1361 - 1300) = 1361 by omega, count_1300] at this
    rw [this]; exact by decide
  have h1 : prime 218 = 1361 := by
    change Nat.nth Nat.Prime (218 - 1) = 1361
    rw [show 218 - 1 = 217 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (218 + 1) = 1367 :=
    nth_of_consec 1361 1367 217 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨218, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 2728 [2, 2, 2, 11, 31] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_54 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 54 := by
  have hc1 : Nat.count Nat.Prime 1181 = 193 := by
    have := count_add_eq 1100 (1181 - 1100) (by omega)
    rw [show 1100 + (1181 - 1100) = 1181 by omega, count_1100] at this
    rw [this]; exact by decide
  have h1 : prime 194 = 1181 := by
    change Nat.nth Nat.Prime (194 - 1) = 1181
    rw [show 194 - 1 = 193 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (194 + 1) = 1187 :=
    nth_of_consec 1181 1187 193 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨194, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 2368 [2, 2, 2, 2, 2, 2, 37] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_55 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 55 := by
  have hc1 : Nat.count Nat.Prime 199 = 45 := by
    have := count_add_eq 100 (199 - 100) (by omega)
    rw [show 100 + (199 - 100) = 199 by omega, count_100] at this
    rw [this]; exact by decide
  have h1 : prime 46 = 199 := by
    change Nat.nth Nat.Prime (46 - 1) = 199
    rw [show 46 - 1 = 45 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (46 + 1) = 211 :=
    nth_of_consec 199 211 45 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨46, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 410 [2, 5, 41] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_56 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 56 := by
  have hc1 : Nat.count Nat.Prime 281 = 59 := by
    have := count_add_eq 200 (281 - 200) (by omega)
    rw [show 200 + (281 - 200) = 281 by omega, count_200] at this
    rw [this]; exact by decide
  have h1 : prime 60 = 281 := by
    change Nat.nth Nat.Prime (60 - 1) = 281
    rw [show 60 - 1 = 59 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (60 + 1) = 283 :=
    nth_of_consec 281 283 59 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨60, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide) (by omega),
      sopfr_of_list 564 [2, 2, 3, 47] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_57 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 57 := by
  have hc1 : Nat.count Nat.Prime 571 = 104 := by
    have := count_add_eq 500 (571 - 500) (by omega)
    rw [show 500 + (571 - 500) = 571 by omega, count_500] at this
    rw [this]; exact by decide
  have h1 : prime 105 = 571 := by
    change Nat.nth Nat.Prime (105 - 1) = 571
    rw [show 105 - 1 = 104 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (105 + 1) = 577 :=
    nth_of_consec 571 577 104 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨105, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 1148 [2, 2, 7, 41] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_58 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 58 := by
  have hc1 : Nat.count Nat.Prime 2039 = 308 := by
    have := count_add_eq 2000 (2039 - 2000) (by omega)
    rw [show 2000 + (2039 - 2000) = 2039 by omega, count_2000] at this
    rw [this]; exact by decide
  have h1 : prime 309 = 2039 := by
    change Nat.nth Nat.Prime (309 - 1) = 2039
    rw [show 309 - 1 = 308 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (309 + 1) = 2053 :=
    nth_of_consec 2039 2053 308 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨309, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 14 [2, 7] (by decide) (by decide) (by omega),
      sopfr_of_list 4092 [2, 2, 3, 11, 31] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_59 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 59 := by
  have hc1 : Nat.count Nat.Prime 3319 = 466 := by
    have := count_add_eq 3300 (3319 - 3300) (by omega)
    rw [show 3300 + (3319 - 3300) = 3319 by omega, count_3300] at this
    rw [this]; exact by decide
  have h1 : prime 467 = 3319 := by
    change Nat.nth Nat.Prime (467 - 1) = 3319
    rw [show 467 - 1 = 466 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (467 + 1) = 3323 :=
    nth_of_consec 3319 3323 466 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨467, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 6642 [2, 3, 3, 3, 3, 41] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_60 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 60 := by
  have hc1 : Nat.count Nat.Prime 373 = 73 := by
    have := count_add_eq 300 (373 - 300) (by omega)
    rw [show 300 + (373 - 300) = 373 by omega, count_300] at this
    rw [this]; exact by decide
  have h1 : prime 74 = 373 := by
    change Nat.nth Nat.Prime (74 - 1) = 373
    rw [show 74 - 1 = 73 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (74 + 1) = 379 :=
    nth_of_consec 373 379 73 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨74, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 752 [2, 2, 2, 2, 47] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_61 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 61 := by
  have hc1 : Nat.count Nat.Prime 661 = 120 := by
    have := count_add_eq 600 (661 - 600) (by omega)
    rw [show 600 + (661 - 600) = 661 by omega, count_600] at this
    rw [this]; exact by decide
  have h1 : prime 121 = 661 := by
    change Nat.nth Nat.Prime (121 - 1) = 661
    rw [show 121 - 1 = 120 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (121 + 1) = 673 :=
    nth_of_consec 661 673 120 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨121, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 1334 [2, 23, 29] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_62 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 62 := by
  have hc1 : Nat.count Nat.Prime 2707 = 393 := by
    have := count_add_eq 2700 (2707 - 2700) (by omega)
    rw [show 2700 + (2707 - 2700) = 2707 by omega, count_2700] at this
    rw [this]; exact by decide
  have h1 : prime 394 = 2707 := by
    change Nat.nth Nat.Prime (394 - 1) = 2707
    rw [show 394 - 1 = 393 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (394 + 1) = 2711 :=
    nth_of_consec 2707 2711 393 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨394, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 5418 [2, 3, 3, 7, 43] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_63 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 63 := by
  have hc1 : Nat.count Nat.Prime 467 = 90 := by
    have := count_add_eq 400 (467 - 400) (by omega)
    rw [show 400 + (467 - 400) = 467 by omega, count_400] at this
    rw [this]; exact by decide
  have h1 : prime 91 = 467 := by
    change Nat.nth Nat.Prime (91 - 1) = 467
    rw [show 91 - 1 = 90 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (91 + 1) = 479 :=
    nth_of_consec 467 479 90 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨91, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 946 [2, 11, 43] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_64 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 64 := by
  have hc1 : Nat.count Nat.Prime 1499 = 238 := by
    have := count_add_eq 1400 (1499 - 1400) (by omega)
    rw [show 1400 + (1499 - 1400) = 1499 by omega, count_1400] at this
    rw [this]; exact by decide
  have h1 : prime 239 = 1499 := by
    change Nat.nth Nat.Prime (239 - 1) = 1499
    rw [show 239 - 1 = 238 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (239 + 1) = 1511 :=
    nth_of_consec 1499 1511 238 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨239, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 3010 [2, 5, 7, 43] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_65 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 65 := by
  have hc1 : Nat.count Nat.Prime 983 = 165 := by
    have := count_add_eq 900 (983 - 900) (by omega)
    rw [show 900 + (983 - 900) = 983 by omega, count_900] at this
    rw [this]; exact by decide
  have h1 : prime 166 = 983 := by
    change Nat.nth Nat.Prime (166 - 1) = 983
    rw [show 166 - 1 = 165 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (166 + 1) = 991 :=
    nth_of_consec 983 991 165 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨166, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 1974 [2, 3, 7, 47] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_66 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 66 := by
  have hc1 : Nat.count Nat.Prime 839 = 145 := by
    have := count_add_eq 800 (839 - 800) (by omega)
    rw [show 800 + (839 - 800) = 839 by omega, count_800] at this
    rw [this]; exact by decide
  have h1 : prime 146 = 839 := by
    change Nat.nth Nat.Prime (146 - 1) = 839
    rw [show 146 - 1 = 145 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (146 + 1) = 853 :=
    nth_of_consec 839 853 145 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨146, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 14 [2, 7] (by decide) (by decide) (by omega),
      sopfr_of_list 1692 [2, 2, 3, 3, 47] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_67 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 67 := by
  have hc1 : Nat.count Nat.Prime 1549 = 243 := by
    have := count_add_eq 1500 (1549 - 1500) (by omega)
    rw [show 1500 + (1549 - 1500) = 1549 by omega, count_1500] at this
    rw [this]; exact by decide
  have h1 : prime 244 = 1549 := by
    change Nat.nth Nat.Prime (244 - 1) = 1549
    rw [show 244 - 1 = 243 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (244 + 1) = 1553 :=
    nth_of_consec 1549 1553 243 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨244, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 3102 [2, 3, 11, 47] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_68 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 68 := by
  have hc1 : Nat.count Nat.Prime 1429 = 225 := by
    have := count_add_eq 1400 (1429 - 1400) (by omega)
    rw [show 1400 + (1429 - 1400) = 1429 by omega, count_1400] at this
    rw [this]; exact by decide
  have h1 : prime 226 = 1429 := by
    change Nat.nth Nat.Prime (226 - 1) = 1429
    rw [show 226 - 1 = 225 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (226 + 1) = 1433 :=
    nth_of_consec 1429 1433 225 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨226, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 2862 [2, 3, 3, 3, 53] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_69 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 69 := by
  have hc1 : Nat.count Nat.Prime 631 = 114 := by
    have := count_add_eq 600 (631 - 600) (by omega)
    rw [show 600 + (631 - 600) = 631 by omega, count_600] at this
    rw [this]; exact by decide
  have h1 : prime 115 = 631 := by
    change Nat.nth Nat.Prime (115 - 1) = 631
    rw [show 115 - 1 = 114 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (115 + 1) = 641 :=
    nth_of_consec 631 641 114 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨115, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide) (by omega),
      sopfr_of_list 1272 [2, 2, 2, 3, 53] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_70 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 70 := by
  have hc1 : Nat.count Nat.Prime 233 = 50 := by
    have := count_add_eq 200 (233 - 200) (by omega)
    rw [show 200 + (233 - 200) = 233 by omega, count_200] at this
    rw [this]; exact by decide
  have h1 : prime 51 = 233 := by
    change Nat.nth Nat.Prime (51 - 1) = 233
    rw [show 51 - 1 = 50 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (51 + 1) = 239 :=
    nth_of_consec 233 239 50 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨51, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 472 [2, 2, 2, 59] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_71 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 71 := by
  have hc1 : Nat.count Nat.Prime 1061 = 177 := by
    have := count_add_eq 1000 (1061 - 1000) (by omega)
    rw [show 1000 + (1061 - 1000) = 1061 by omega, count_1000] at this
    rw [this]; exact by decide
  have h1 : prime 178 = 1061 := by
    change Nat.nth Nat.Prime (178 - 1) = 1061
    rw [show 178 - 1 = 177 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (178 + 1) = 1063 :=
    nth_of_consec 1061 1063 177 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨178, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide) (by omega),
      sopfr_of_list 2124 [2, 2, 3, 3, 59] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_72 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 72 := by
  have hc1 : Nat.count Nat.Prime 2579 = 375 := by
    have := count_add_eq 2500 (2579 - 2500) (by omega)
    rw [show 2500 + (2579 - 2500) = 2579 by omega, count_2500] at this
    rw [this]; exact by decide
  have h1 : prime 376 = 2579 := by
    change Nat.nth Nat.Prime (376 - 1) = 2579
    rw [show 376 - 1 = 375 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (376 + 1) = 2591 :=
    nth_of_consec 2579 2591 375 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨376, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 5170 [2, 5, 11, 47] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_73 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 73 := by
  have hc1 : Nat.count Nat.Prime 587 = 106 := by
    have := count_add_eq 500 (587 - 500) (by omega)
    rw [show 500 + (587 - 500) = 587 by omega, count_500] at this
    rw [this]; exact by decide
  have h1 : prime 107 = 587 := by
    change Nat.nth Nat.Prime (107 - 1) = 587
    rw [show 107 - 1 = 106 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (107 + 1) = 593 :=
    nth_of_consec 587 593 106 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨107, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 1180 [2, 2, 5, 59] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_74 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 74 := by
  have hc1 : Nat.count Nat.Prime 941 = 159 := by
    have := count_add_eq 900 (941 - 900) (by omega)
    rw [show 900 + (941 - 900) = 941 by omega, count_900] at this
    rw [this]; exact by decide
  have h1 : prime 160 = 941 := by
    change Nat.nth Nat.Prime (160 - 1) = 941
    rw [show 160 - 1 = 159 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (160 + 1) = 947 :=
    nth_of_consec 941 947 159 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨160, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 1888 [2, 2, 2, 2, 2, 59] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_75 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 75 := by
  have hc1 : Nat.count Nat.Prime 607 = 110 := by
    have := count_add_eq 600 (607 - 600) (by omega)
    rw [show 600 + (607 - 600) = 607 by omega, count_600] at this
    rw [this]; exact by decide
  have h1 : prime 111 = 607 := by
    change Nat.nth Nat.Prime (111 - 1) = 607
    rw [show 111 - 1 = 110 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (111 + 1) = 613 :=
    nth_of_consec 607 613 110 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨111, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 1220 [2, 2, 5, 61] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_76 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 76 := by
  have hc1 : Nat.count Nat.Prime 131 = 31 := by
    have := count_add_eq 100 (131 - 100) (by omega)
    rw [show 100 + (131 - 100) = 131 by omega, count_100] at this
    rw [this]; exact by decide
  have h1 : prime 32 = 131 := by
    change Nat.nth Nat.Prime (32 - 1) = 131
    rw [show 32 - 1 = 31 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (32 + 1) = 137 :=
    nth_of_consec 131 137 31 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨32, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 268 [2, 2, 67] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_77 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 77 := by
  have hc1 : Nat.count Nat.Prime 911 = 155 := by
    have := count_add_eq 900 (911 - 900) (by omega)
    rw [show 900 + (911 - 900) = 911 by omega, count_900] at this
    rw [this]; exact by decide
  have h1 : prime 156 = 911 := by
    change Nat.nth Nat.Prime (156 - 1) = 911
    rw [show 156 - 1 = 155 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (156 + 1) = 919 :=
    nth_of_consec 911 919 155 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨156, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 1830 [2, 3, 5, 61] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_78 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 78 := by
  have hc1 : Nat.count Nat.Prime 3989 = 549 := by
    have := count_add_eq 3900 (3989 - 3900) (by omega)
    rw [show 3900 + (3989 - 3900) = 3989 by omega, count_3900] at this
    rw [this]; exact by decide
  have h1 : prime 550 = 3989 := by
    change Nat.nth Nat.Prime (550 - 1) = 3989
    rw [show 550 - 1 = 549 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (550 + 1) = 4001 :=
    nth_of_consec 3989 4001 549 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨550, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 7990 [2, 5, 17, 47] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_79 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 79 := by
  have hc1 : Nat.count Nat.Prime 1409 = 222 := by
    have := count_add_eq 1400 (1409 - 1400) (by omega)
    rw [show 1400 + (1409 - 1400) = 1409 by omega, count_1400] at this
    rw [this]; exact by decide
  have h1 : prime 223 = 1409 := by
    change Nat.nth Nat.Prime (223 - 1) = 1409
    rw [show 223 - 1 = 222 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (223 + 1) = 1423 :=
    nth_of_consec 1409 1423 222 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨223, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 14 [2, 7] (by decide) (by decide) (by omega),
      sopfr_of_list 2832 [2, 2, 2, 2, 3, 59] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_80 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 80 := by
  have hc1 : Nat.count Nat.Prime 1607 = 252 := by
    have := count_add_eq 1600 (1607 - 1600) (by omega)
    rw [show 1600 + (1607 - 1600) = 1607 by omega, count_1600] at this
    rw [this]; exact by decide
  have h1 : prime 253 = 1607 := by
    change Nat.nth Nat.Prime (253 - 1) = 1607
    rw [show 253 - 1 = 252 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (253 + 1) = 1609 :=
    nth_of_consec 1607 1609 252 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨253, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide) (by omega),
      sopfr_of_list 3216 [2, 2, 2, 2, 3, 67] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_81 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 81 := by
  have hc1 : Nat.count Nat.Prime 1637 = 258 := by
    have := count_add_eq 1600 (1637 - 1600) (by omega)
    rw [show 1600 + (1637 - 1600) = 1637 by omega, count_1600] at this
    rw [this]; exact by decide
  have h1 : prime 259 = 1637 := by
    change Nat.nth Nat.Prime (259 - 1) = 1637
    rw [show 259 - 1 = 258 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (259 + 1) = 1657 :=
    nth_of_consec 1637 1657 258 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨259, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 20 [2, 2, 5] (by decide) (by decide) (by omega),
      sopfr_of_list 3294 [2, 3, 3, 3, 61] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_82 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 82 := by
  have hc1 : Nat.count Nat.Prime 5839 = 765 := by
    have := count_add_eq 5800 (5839 - 5800) (by omega)
    rw [show 5800 + (5839 - 5800) = 5839 by omega, count_5800] at this
    rw [this]; exact by decide
  have h1 : prime 766 = 5839 := by
    change Nat.nth Nat.Prime (766 - 1) = 5839
    rw [show 766 - 1 = 765 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (766 + 1) = 5843 :=
    nth_of_consec 5839 5843 765 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨766, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 4 [2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 11682 [2, 3, 3, 11, 59] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_83 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 83 := by
  have hc1 : Nat.count Nat.Prime 1277 = 205 := by
    have := count_add_eq 1200 (1277 - 1200) (by omega)
    rw [show 1200 + (1277 - 1200) = 1277 by omega, count_1200] at this
    rw [this]; exact by decide
  have h1 : prime 206 = 1277 := by
    change Nat.nth Nat.Prime (206 - 1) = 1277
    rw [show 206 - 1 = 205 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (206 + 1) = 1279 :=
    nth_of_consec 1277 1279 205 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨206, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 2 [2] (by decide) (by decide) (by omega),
      sopfr_of_list 2556 [2, 2, 3, 3, 71] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_84 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 84 := by
  have hc1 : Nat.count Nat.Prime 4567 = 618 := by
    have := count_add_eq 4500 (4567 - 4500) (by omega)
    rw [show 4500 + (4567 - 4500) = 4567 by omega, count_4500] at this
    rw [this]; exact by decide
  have h1 : prime 619 = 4567 := by
    change Nat.nth Nat.Prime (619 - 1) = 4567
    rw [show 619 - 1 = 618 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (619 + 1) = 4583 :=
    nth_of_consec 4567 4583 618 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨619, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 16 [2, 2, 2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 9150 [2, 3, 5, 5, 61] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_85 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 85 := by
  have hc1 : Nat.count Nat.Prime 421 = 81 := by
    have := count_add_eq 400 (421 - 400) (by omega)
    rw [show 400 + (421 - 400) = 421 by omega, count_400] at this
    rw [this]; exact by decide
  have h1 : prime 82 = 421 := by
    change Nat.nth Nat.Prime (82 - 1) = 421
    rw [show 82 - 1 = 81 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (82 + 1) = 431 :=
    nth_of_consec 421 431 81 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨82, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide) (by omega),
      sopfr_of_list 852 [2, 2, 3, 71] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_86 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 86 := by
  have hc1 : Nat.count Nat.Prime 3011 = 431 := by
    have := count_add_eq 3000 (3011 - 3000) (by omega)
    rw [show 3000 + (3011 - 3000) = 3011 by omega, count_3000] at this
    rw [this]; exact by decide
  have h1 : prime 432 = 3011 := by
    change Nat.nth Nat.Prime (432 - 1) = 3011
    rw [show 432 - 1 = 431 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (432 + 1) = 3019 :=
    nth_of_consec 3011 3019 431 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨432, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 8 [2, 2, 2] (by decide) (by decide) (by omega),
      sopfr_of_list 6030 [2, 3, 3, 5, 67] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_87 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 87 := by
  have hc1 : Nat.count Nat.Prime 727 = 128 := by
    have := count_add_eq 700 (727 - 700) (by omega)
    rw [show 700 + (727 - 700) = 727 by omega, count_700] at this
    rw [this]; exact by decide
  have h1 : prime 129 = 727 := by
    change Nat.nth Nat.Prime (129 - 1) = 727
    rw [show 129 - 1 = 128 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (129 + 1) = 733 :=
    nth_of_consec 727 733 128 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨129, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 1460 [2, 2, 5, 73] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_88 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 88 := by
  have hc1 : Nat.count Nat.Prime 4691 = 633 := by
    have := count_add_eq 4600 (4691 - 4600) (by omega)
    rw [show 4600 + (4691 - 4600) = 4691 by omega, count_4600] at this
    rw [this]; exact by decide
  have h1 : prime 634 = 4691 := by
    change Nat.nth Nat.Prime (634 - 1) = 4691
    rw [show 634 - 1 = 633 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (634 + 1) = 4703 :=
    nth_of_consec 4691 4703 633 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨634, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 12 [2, 2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 9394 [2, 7, 11, 61] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_89 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 89 := by
  have hc1 : Nat.count Nat.Prime 1699 = 265 := by
    have := count_add_eq 1600 (1699 - 1600) (by omega)
    rw [show 1600 + (1699 - 1600) = 1699 by omega, count_1600] at this
    rw [this]; exact by decide
  have h1 : prime 266 = 1699 := by
    change Nat.nth Nat.Prime (266 - 1) = 1699
    rw [show 266 - 1 = 265 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (266 + 1) = 1709 :=
    nth_of_consec 1699 1709 265 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨266, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 10 [2, 5] (by decide) (by decide) (by omega),
      sopfr_of_list 3408 [2, 2, 2, 2, 3, 71] (by decide) (by decide) (by omega)]
  norm_num
private lemma wit_90 : ∃ n : ℕ, 1 ≤ n ∧ sopfr (prime (n + 1) - prime n) + sopfr (prime (n + 1) + prime n) = 90 := by
  have hc1 : Nat.count Nat.Prime 2333 = 344 := by
    have := count_add_eq 2300 (2333 - 2300) (by omega)
    rw [show 2300 + (2333 - 2300) = 2333 by omega, count_2300] at this
    rw [this]; exact by decide
  have h1 : prime 345 = 2333 := by
    change Nat.nth Nat.Prime (345 - 1) = 2333
    rw [show 345 - 1 = 344 by omega, ← hc1]
    exact Nat.nth_count ((isPrimeB_iff (by omega)).mp (by decide))
  have h2 : prime (345 + 1) = 2339 :=
    nth_of_consec 2333 2339 344 hc1 (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨345, by omega, ?_⟩
  rw [h1, h2, sopfr_of_list 6 [2, 3] (by decide) (by decide) (by omega),
      sopfr_of_list 4672 [2, 2, 2, 2, 2, 2, 73] (by decide) (by decide) (by omega)]
  norm_num

theorem OMA.solution :
    OMA.R_oeis_a069482_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  interval_cases m
  · exact wit_46
  · exact wit_47
  · exact wit_48
  · exact wit_49
  · exact wit_50
  · exact wit_51
  · exact wit_52
  · exact wit_53
  · exact wit_54
  · exact wit_55
  · exact wit_56
  · exact wit_57
  · exact wit_58
  · exact wit_59
  · exact wit_60
  · exact wit_61
  · exact wit_62
  · exact wit_63
  · exact wit_64
  · exact wit_65
  · exact wit_66
  · exact wit_67
  · exact wit_68
  · exact wit_69
  · exact wit_70
  · exact wit_71
  · exact wit_72
  · exact wit_73
  · exact wit_74
  · exact wit_75
  · exact wit_76
  · exact wit_77
  · exact wit_78
  · exact wit_79
  · exact wit_80
  · exact wit_81
  · exact wit_82
  · exact wit_83
  · exact wit_84
  · exact wit_85
  · exact wit_86
  · exact wit_87
  · exact wit_88
  · exact wit_89
  · exact wit_90
