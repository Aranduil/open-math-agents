import OMAReductions.R_oeis_a239328_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a239328.R1.H2.R1.H2.R1.H2.R1.H1:
-- Every n ∈ (324, 648] has an explicit prime p < n such that
-- π((p+1)*n) - π(p*n) is prime (max (p+1)*n = 43724), certified via
-- 438 kernel-verified 100-element prime-count blocks in 18 chunks of 18
-- (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]
private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11, 13]
private def isTinyPrimeB (p : ℕ) : Bool := decide (2 ≤ p ∧ p ≤ 211) && tinyPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))
private lemma isTinyPrimeB_iff {p : ℕ} (hp : p ≤ 211) : isTinyPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isTinyPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 14 := by
      by_contra hgt
      have : (14 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ tinyPrimes := by
      have : ∀ q : ℕ, q ≤ 14 → q ∈ tinyPrimes ∨ ¬ q.Prime := by intro q hq; interval_cases q <;> decide
      exact (this p.minFac hm_le).resolve_right (not_not.mpr hm_prime)
    rcases hall p.minFac hm_mem with heq | hmod
    · rw [← heq] at hm_sq; nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro h
    simp only [isTinyPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨h.two_le, hp⟩, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    · refine Or.inr ?_
      have hqp : q.Prime := (by decide : ∀ r ∈ tinyPrimes, r.Prime) q hq
      intro hmod
      rcases h.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · have := hqp.two_le; omega
      · exact heq h2.symm

private lemma smallPrimes_cov : (List.range' 0 212).all (fun q => !isTinyPrimeB q || decide (q ∈ smallPrimes)) = true := by decide
private lemma smallPrimes_all_prime : smallPrimes.all isTinyPrimeB = true := by decide

private def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p ∧ p ≤ 43800) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))
private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 43800) : isPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 211 := by
      by_contra hgt
      have : (211 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ smallPrimes := by
      have hc := List.all_eq_true.mp smallPrimes_cov p.minFac (List.mem_range'.mpr ⟨p.minFac, by omega, by omega⟩)
      have hb : isTinyPrimeB p.minFac = true := (isTinyPrimeB_iff hm_le).mpr hm_prime
      simp only [hb, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
      exact hc
    rcases hall p.minFac hm_mem with heq | hmod
    · rw [← heq] at hm_sq; nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨h.two_le, hp⟩, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    · refine Or.inr ?_
      have htb : isTinyPrimeB q = true := List.all_eq_true.mp smallPrimes_all_prime q hq
      have hqle : q ≤ 211 := by
        simp only [isTinyPrimeB, Bool.and_eq_true, decide_eq_true_eq] at htb; exact htb.1.2
      have hqp : q.Prime := (isTinyPrimeB_iff hqle).mp htb
      intro hmod
      rcases h.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · have := hqp.two_le; omega
      · exact heq h2.symm

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 43800) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + (List.range' lo len).countP isPrimeB := by
  induction len generalizing lo with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.countP_cons, show lo + (k + 1) = (lo + 1) + k by omega, ih (lo + 1) (by omega), Nat.count_succ]
    by_cases hp : isPrimeB lo = true
    · have hpr : lo.Prime := (isPrimeB_iff (by omega)).mp hp
      simp [hp, hpr]; omega
    · have hnp : ¬ lo.Prime := fun hpr => hp ((isPrimeB_iff (by omega)).mpr hpr)
      simp [hp, hnp]

private lemma step_pc (lo len c : ℕ) (hc : (List.range' lo len).countP isPrimeB = c) (hhi : lo + len ≤ 43800) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by rw [count_add_eq lo len hhi, hc]

private lemma pc_0a : (List.range' 0 50).countP isPrimeB = 15 := by decide
private lemma pc_0b : (List.range' 50 50).countP isPrimeB = 10 := by decide
private lemma pc_1a : (List.range' 100 50).countP isPrimeB = 10 := by decide
private lemma pc_1b : (List.range' 150 50).countP isPrimeB = 11 := by decide
private lemma pc_2a : (List.range' 200 50).countP isPrimeB = 7 := by decide
private lemma pc_2b : (List.range' 250 50).countP isPrimeB = 9 := by decide
private lemma pc_3a : (List.range' 300 50).countP isPrimeB = 8 := by decide
private lemma pc_3b : (List.range' 350 50).countP isPrimeB = 8 := by decide
private lemma pc_4a : (List.range' 400 50).countP isPrimeB = 9 := by decide
private lemma pc_4b : (List.range' 450 50).countP isPrimeB = 8 := by decide
private lemma pc_5a : (List.range' 500 50).countP isPrimeB = 6 := by decide
private lemma pc_5b : (List.range' 550 50).countP isPrimeB = 8 := by decide
private lemma pc_6a : (List.range' 600 50).countP isPrimeB = 9 := by decide
private lemma pc_6b : (List.range' 650 50).countP isPrimeB = 7 := by decide
private lemma pc_7a : (List.range' 700 50).countP isPrimeB = 7 := by decide
private lemma pc_7b : (List.range' 750 50).countP isPrimeB = 7 := by decide
private lemma pc_8a : (List.range' 800 50).countP isPrimeB = 7 := by decide
private lemma pc_8b : (List.range' 850 50).countP isPrimeB = 8 := by decide
private lemma pc_9a : (List.range' 900 50).countP isPrimeB = 7 := by decide
private lemma pc_9b : (List.range' 950 50).countP isPrimeB = 7 := by decide
private lemma pc_10a : (List.range' 1000 50).countP isPrimeB = 8 := by decide
private lemma pc_10b : (List.range' 1050 50).countP isPrimeB = 8 := by decide
private lemma pc_11a : (List.range' 1100 50).countP isPrimeB = 5 := by decide
private lemma pc_11b : (List.range' 1150 50).countP isPrimeB = 7 := by decide
private lemma pc_12a : (List.range' 1200 50).countP isPrimeB = 8 := by decide
private lemma pc_12b : (List.range' 1250 50).countP isPrimeB = 7 := by decide
private lemma pc_13a : (List.range' 1300 50).countP isPrimeB = 6 := by decide
private lemma pc_13b : (List.range' 1350 50).countP isPrimeB = 5 := by decide
private lemma pc_14a : (List.range' 1400 50).countP isPrimeB = 7 := by decide
private lemma pc_14b : (List.range' 1450 50).countP isPrimeB = 10 := by decide
private lemma pc_15a : (List.range' 1500 50).countP isPrimeB = 5 := by decide
private lemma pc_15b : (List.range' 1550 50).countP isPrimeB = 7 := by decide
private lemma pc_16a : (List.range' 1600 50).countP isPrimeB = 8 := by decide
private lemma pc_16b : (List.range' 1650 50).countP isPrimeB = 7 := by decide
private lemma pc_17a : (List.range' 1700 50).countP isPrimeB = 6 := by decide
private lemma pc_17b : (List.range' 1750 50).countP isPrimeB = 6 := by decide
private lemma pc_18a : (List.range' 1800 50).countP isPrimeB = 5 := by decide
private lemma pc_18b : (List.range' 1850 50).countP isPrimeB = 7 := by decide
private lemma pc_19a : (List.range' 1900 50).countP isPrimeB = 6 := by decide
private lemma pc_19b : (List.range' 1950 50).countP isPrimeB = 7 := by decide
private lemma pc_20a : (List.range' 2000 50).countP isPrimeB = 6 := by decide
private lemma pc_20b : (List.range' 2050 50).countP isPrimeB = 8 := by decide
private lemma pc_21a : (List.range' 2100 50).countP isPrimeB = 7 := by decide
private lemma pc_21b : (List.range' 2150 50).countP isPrimeB = 3 := by decide
private lemma pc_22a : (List.range' 2200 50).countP isPrimeB = 7 := by decide
private lemma pc_22b : (List.range' 2250 50).countP isPrimeB = 8 := by decide
private lemma pc_23a : (List.range' 2300 50).countP isPrimeB = 6 := by decide
private lemma pc_23b : (List.range' 2350 50).countP isPrimeB = 9 := by decide
private lemma pc_24a : (List.range' 2400 50).countP isPrimeB = 6 := by decide
private lemma pc_24b : (List.range' 2450 50).countP isPrimeB = 4 := by decide
private lemma pc_25a : (List.range' 2500 50).countP isPrimeB = 6 := by decide
private lemma pc_25b : (List.range' 2550 50).countP isPrimeB = 5 := by decide
private lemma pc_26a : (List.range' 2600 50).countP isPrimeB = 5 := by decide
private lemma pc_26b : (List.range' 2650 50).countP isPrimeB = 10 := by decide
private lemma pc_27a : (List.range' 2700 50).countP isPrimeB = 8 := by decide
private lemma pc_27b : (List.range' 2750 50).countP isPrimeB = 6 := by decide
private lemma pc_28a : (List.range' 2800 50).countP isPrimeB = 6 := by decide
private lemma pc_28b : (List.range' 2850 50).countP isPrimeB = 6 := by decide
private lemma pc_29a : (List.range' 2900 50).countP isPrimeB = 5 := by decide
private lemma pc_29b : (List.range' 2950 50).countP isPrimeB = 6 := by decide
private lemma pc_30a : (List.range' 3000 50).countP isPrimeB = 7 := by decide
private lemma pc_30b : (List.range' 3050 50).countP isPrimeB = 5 := by decide
private lemma pc_31a : (List.range' 3100 50).countP isPrimeB = 4 := by decide
private lemma pc_31b : (List.range' 3150 50).countP isPrimeB = 6 := by decide
private lemma pc_32a : (List.range' 3200 50).countP isPrimeB = 5 := by decide
private lemma pc_32b : (List.range' 3250 50).countP isPrimeB = 6 := by decide
private lemma pc_33a : (List.range' 3300 50).countP isPrimeB = 9 := by decide
private lemma pc_33b : (List.range' 3350 50).countP isPrimeB = 6 := by decide
private lemma pc_34a : (List.range' 3400 50).countP isPrimeB = 4 := by decide
private lemma pc_34b : (List.range' 3450 50).countP isPrimeB = 7 := by decide
private lemma pc_35a : (List.range' 3500 50).countP isPrimeB = 8 := by decide
private lemma pc_35b : (List.range' 3550 50).countP isPrimeB = 6 := by decide
private lemma pc_36a : (List.range' 3600 50).countP isPrimeB = 7 := by decide
private lemma pc_36b : (List.range' 3650 50).countP isPrimeB = 6 := by decide
private lemma pc_37a : (List.range' 3700 50).countP isPrimeB = 6 := by decide
private lemma pc_37b : (List.range' 3750 50).countP isPrimeB = 6 := by decide
private lemma pc_38a : (List.range' 3800 50).countP isPrimeB = 5 := by decide
private lemma pc_38b : (List.range' 3850 50).countP isPrimeB = 6 := by decide
private lemma pc_39a : (List.range' 3900 50).countP isPrimeB = 9 := by decide
private lemma pc_39b : (List.range' 3950 50).countP isPrimeB = 2 := by decide
private lemma pc_40a : (List.range' 4000 50).countP isPrimeB = 8 := by decide
private lemma pc_40b : (List.range' 4050 50).countP isPrimeB = 7 := by decide
private lemma pc_41a : (List.range' 4100 50).countP isPrimeB = 5 := by decide
private lemma pc_41b : (List.range' 4150 50).countP isPrimeB = 4 := by decide
private lemma pc_42a : (List.range' 4200 50).countP isPrimeB = 8 := by decide
private lemma pc_42b : (List.range' 4250 50).countP isPrimeB = 8 := by decide
private lemma pc_43a : (List.range' 4300 50).countP isPrimeB = 4 := by decide
private lemma pc_43b : (List.range' 4350 50).countP isPrimeB = 5 := by decide
private lemma pc_44a : (List.range' 4400 50).countP isPrimeB = 5 := by decide
private lemma pc_44b : (List.range' 4450 50).countP isPrimeB = 6 := by decide
private lemma pc_45a : (List.range' 4500 50).countP isPrimeB = 7 := by decide
private lemma pc_45b : (List.range' 4550 50).countP isPrimeB = 5 := by decide
private lemma pc_46a : (List.range' 4600 50).countP isPrimeB = 6 := by decide
private lemma pc_46b : (List.range' 4650 50).countP isPrimeB = 6 := by decide
private lemma pc_47a : (List.range' 4700 50).countP isPrimeB = 5 := by decide
private lemma pc_47b : (List.range' 4750 50).countP isPrimeB = 7 := by decide
private lemma pc_48a : (List.range' 4800 50).countP isPrimeB = 4 := by decide
private lemma pc_48b : (List.range' 4850 50).countP isPrimeB = 4 := by decide
private lemma pc_49a : (List.range' 4900 50).countP isPrimeB = 7 := by decide
private lemma pc_49b : (List.range' 4950 50).countP isPrimeB = 8 := by decide
private lemma pc_50a : (List.range' 5000 50).countP isPrimeB = 6 := by decide
private lemma pc_50b : (List.range' 5050 50).countP isPrimeB = 6 := by decide
private lemma pc_51a : (List.range' 5100 50).countP isPrimeB = 5 := by decide
private lemma pc_51b : (List.range' 5150 50).countP isPrimeB = 6 := by decide
private lemma pc_52a : (List.range' 5200 50).countP isPrimeB = 5 := by decide
private lemma pc_52b : (List.range' 5250 50).countP isPrimeB = 5 := by decide
private lemma pc_53a : (List.range' 5300 50).countP isPrimeB = 5 := by decide
private lemma pc_53b : (List.range' 5350 50).countP isPrimeB = 5 := by decide
private lemma pc_54a : (List.range' 5400 50).countP isPrimeB = 9 := by decide
private lemma pc_54b : (List.range' 5450 50).countP isPrimeB = 4 := by decide
private lemma pc_55a : (List.range' 5500 50).countP isPrimeB = 7 := by decide
private lemma pc_55b : (List.range' 5550 50).countP isPrimeB = 6 := by decide
private lemma pc_56a : (List.range' 5600 50).countP isPrimeB = 4 := by decide
private lemma pc_56b : (List.range' 5650 50).countP isPrimeB = 8 := by decide
private lemma pc_57a : (List.range' 5700 50).countP isPrimeB = 7 := by decide
private lemma pc_57b : (List.range' 5750 50).countP isPrimeB = 3 := by decide
private lemma pc_58a : (List.range' 5800 50).countP isPrimeB = 8 := by decide
private lemma pc_58b : (List.range' 5850 50).countP isPrimeB = 8 := by decide
private lemma pc_59a : (List.range' 5900 50).countP isPrimeB = 4 := by decide
private lemma pc_59b : (List.range' 5950 50).countP isPrimeB = 3 := by decide
private lemma pc_60a : (List.range' 6000 50).countP isPrimeB = 6 := by decide
private lemma pc_60b : (List.range' 6050 50).countP isPrimeB = 6 := by decide
private lemma pc_61a : (List.range' 6100 50).countP isPrimeB = 6 := by decide
private lemma pc_61b : (List.range' 6150 50).countP isPrimeB = 5 := by decide
private lemma pc_62a : (List.range' 6200 50).countP isPrimeB = 6 := by decide
private lemma pc_62b : (List.range' 6250 50).countP isPrimeB = 7 := by decide
private lemma pc_63a : (List.range' 6300 50).countP isPrimeB = 7 := by decide
private lemma pc_63b : (List.range' 6350 50).countP isPrimeB = 8 := by decide
private lemma pc_64a : (List.range' 6400 50).countP isPrimeB = 3 := by decide
private lemma pc_64b : (List.range' 6450 50).countP isPrimeB = 5 := by decide
private lemma pc_65a : (List.range' 6500 50).countP isPrimeB = 3 := by decide
private lemma pc_65b : (List.range' 6550 50).countP isPrimeB = 8 := by decide
private lemma pc_66a : (List.range' 6600 50).countP isPrimeB = 3 := by decide
private lemma pc_66b : (List.range' 6650 50).countP isPrimeB = 7 := by decide
private lemma pc_67a : (List.range' 6700 50).countP isPrimeB = 6 := by decide
private lemma pc_67b : (List.range' 6750 50).countP isPrimeB = 6 := by decide
private lemma pc_68a : (List.range' 6800 50).countP isPrimeB = 6 := by decide
private lemma pc_68b : (List.range' 6850 50).countP isPrimeB = 6 := by decide
private lemma pc_69a : (List.range' 6900 50).countP isPrimeB = 5 := by decide
private lemma pc_69b : (List.range' 6950 50).countP isPrimeB = 8 := by decide
private lemma pc_70a : (List.range' 7000 50).countP isPrimeB = 6 := by decide
private lemma pc_70b : (List.range' 7050 50).countP isPrimeB = 3 := by decide
private lemma pc_71a : (List.range' 7100 50).countP isPrimeB = 5 := by decide
private lemma pc_71b : (List.range' 7150 50).countP isPrimeB = 5 := by decide
private lemma pc_72a : (List.range' 7200 50).countP isPrimeB = 8 := by decide
private lemma pc_72b : (List.range' 7250 50).countP isPrimeB = 3 := by decide
private lemma pc_73a : (List.range' 7300 50).countP isPrimeB = 6 := by decide
private lemma pc_73b : (List.range' 7350 50).countP isPrimeB = 3 := by decide
private lemma pc_74a : (List.range' 7400 50).countP isPrimeB = 3 := by decide
private lemma pc_74b : (List.range' 7450 50).countP isPrimeB = 8 := by decide
private lemma pc_75a : (List.range' 7500 50).countP isPrimeB = 8 := by decide
private lemma pc_75b : (List.range' 7550 50).countP isPrimeB = 7 := by decide
private lemma pc_76a : (List.range' 7600 50).countP isPrimeB = 6 := by decide
private lemma pc_76b : (List.range' 7650 50).countP isPrimeB = 6 := by decide
private lemma pc_77a : (List.range' 7700 50).countP isPrimeB = 5 := by decide
private lemma pc_77b : (List.range' 7750 50).countP isPrimeB = 5 := by decide
private lemma pc_78a : (List.range' 7800 50).countP isPrimeB = 4 := by decide
private lemma pc_78b : (List.range' 7850 50).countP isPrimeB = 6 := by decide
private lemma pc_79a : (List.range' 7900 50).countP isPrimeB = 7 := by decide
private lemma pc_79b : (List.range' 7950 50).countP isPrimeB = 3 := by decide
private lemma pc_80a : (List.range' 8000 50).countP isPrimeB = 4 := by decide
private lemma pc_80b : (List.range' 8050 50).countP isPrimeB = 7 := by decide
private lemma pc_81a : (List.range' 8100 50).countP isPrimeB = 5 := by decide
private lemma pc_81b : (List.range' 8150 50).countP isPrimeB = 5 := by decide
private lemma pc_82a : (List.range' 8200 50).countP isPrimeB = 7 := by decide
private lemma pc_82b : (List.range' 8250 50).countP isPrimeB = 7 := by decide
private lemma pc_83a : (List.range' 8300 50).countP isPrimeB = 3 := by decide
private lemma pc_83b : (List.range' 8350 50).countP isPrimeB = 6 := by decide
private lemma pc_84a : (List.range' 8400 50).countP isPrimeB = 6 := by decide
private lemma pc_84b : (List.range' 8450 50).countP isPrimeB = 2 := by decide
private lemma pc_85a : (List.range' 8500 50).countP isPrimeB = 7 := by decide
private lemma pc_85b : (List.range' 8550 50).countP isPrimeB = 5 := by decide
private lemma pc_86a : (List.range' 8600 50).countP isPrimeB = 6 := by decide
private lemma pc_86b : (List.range' 8650 50).countP isPrimeB = 7 := by decide
private lemma pc_87a : (List.range' 8700 50).countP isPrimeB = 7 := by decide
private lemma pc_87b : (List.range' 8750 50).countP isPrimeB = 4 := by decide
private lemma pc_88a : (List.range' 8800 50).countP isPrimeB = 8 := by decide
private lemma pc_88b : (List.range' 8850 50).countP isPrimeB = 5 := by decide
private lemma pc_89a : (List.range' 8900 50).countP isPrimeB = 4 := by decide
private lemma pc_89b : (List.range' 8950 50).countP isPrimeB = 5 := by decide
private lemma pc_90a : (List.range' 9000 50).countP isPrimeB = 8 := by decide
private lemma pc_90b : (List.range' 9050 50).countP isPrimeB = 3 := by decide
private lemma pc_91a : (List.range' 9100 50).countP isPrimeB = 5 := by decide
private lemma pc_91b : (List.range' 9150 50).countP isPrimeB = 7 := by decide
private lemma pc_92a : (List.range' 9200 50).countP isPrimeB = 6 := by decide
private lemma pc_92b : (List.range' 9250 50).countP isPrimeB = 5 := by decide
private lemma pc_93a : (List.range' 9300 50).countP isPrimeB = 7 := by decide
private lemma pc_93b : (List.range' 9350 50).countP isPrimeB = 4 := by decide
private lemma pc_94a : (List.range' 9400 50).countP isPrimeB = 8 := by decide
private lemma pc_94b : (List.range' 9450 50).countP isPrimeB = 7 := by decide
private lemma pc_95a : (List.range' 9500 50).countP isPrimeB = 5 := by decide
private lemma pc_95b : (List.range' 9550 50).countP isPrimeB = 2 := by decide
private lemma pc_96a : (List.range' 9600 50).countP isPrimeB = 8 := by decide
private lemma pc_96b : (List.range' 9650 50).countP isPrimeB = 5 := by decide
private lemma pc_97a : (List.range' 9700 50).countP isPrimeB = 6 := by decide
private lemma pc_97b : (List.range' 9750 50).countP isPrimeB = 5 := by decide
private lemma pc_98a : (List.range' 9800 50).countP isPrimeB = 6 := by decide
private lemma pc_98b : (List.range' 9850 50).countP isPrimeB = 6 := by decide
private lemma pc_99a : (List.range' 9900 50).countP isPrimeB = 7 := by decide
private lemma pc_99b : (List.range' 9950 50).countP isPrimeB = 2 := by decide
private lemma pc_100a : (List.range' 10000 50).countP isPrimeB = 4 := by decide
private lemma pc_100b : (List.range' 10050 50).countP isPrimeB = 7 := by decide
private lemma pc_101a : (List.range' 10100 50).countP isPrimeB = 5 := by decide
private lemma pc_101b : (List.range' 10150 50).countP isPrimeB = 7 := by decide
private lemma pc_102a : (List.range' 10200 50).countP isPrimeB = 4 := by decide
private lemma pc_102b : (List.range' 10250 50).countP isPrimeB = 6 := by decide
private lemma pc_103a : (List.range' 10300 50).countP isPrimeB = 8 := by decide
private lemma pc_103b : (List.range' 10350 50).countP isPrimeB = 4 := by decide
private lemma pc_104a : (List.range' 10400 50).countP isPrimeB = 3 := by decide
private lemma pc_104b : (List.range' 10450 50).countP isPrimeB = 7 := by decide
private lemma pc_105a : (List.range' 10500 50).countP isPrimeB = 4 := by decide
private lemma pc_105b : (List.range' 10550 50).countP isPrimeB = 4 := by decide
private lemma pc_106a : (List.range' 10600 50).countP isPrimeB = 6 := by decide
private lemma pc_106b : (List.range' 10650 50).countP isPrimeB = 6 := by decide
private lemma pc_107a : (List.range' 10700 50).countP isPrimeB = 6 := by decide
private lemma pc_107b : (List.range' 10750 50).countP isPrimeB = 5 := by decide
private lemma pc_108a : (List.range' 10800 50).countP isPrimeB = 3 := by decide
private lemma pc_108b : (List.range' 10850 50).countP isPrimeB = 7 := by decide
private lemma pc_109a : (List.range' 10900 50).countP isPrimeB = 5 := by decide
private lemma pc_109b : (List.range' 10950 50).countP isPrimeB = 5 := by decide
private lemma pc_110a : (List.range' 11000 50).countP isPrimeB = 3 := by decide
private lemma pc_110b : (List.range' 11050 50).countP isPrimeB = 7 := by decide
private lemma pc_111a : (List.range' 11100 50).countP isPrimeB = 5 := by decide
private lemma pc_111b : (List.range' 11150 50).countP isPrimeB = 6 := by decide
private lemma pc_112a : (List.range' 11200 50).countP isPrimeB = 3 := by decide
private lemma pc_112b : (List.range' 11250 50).countP isPrimeB = 7 := by decide
private lemma pc_113a : (List.range' 11300 50).countP isPrimeB = 4 := by decide
private lemma pc_113b : (List.range' 11350 50).countP isPrimeB = 6 := by decide
private lemma pc_114a : (List.range' 11400 50).countP isPrimeB = 5 := by decide
private lemma pc_114b : (List.range' 11450 50).countP isPrimeB = 6 := by decide
private lemma pc_115a : (List.range' 11500 50).countP isPrimeB = 4 := by decide
private lemma pc_115b : (List.range' 11550 50).countP isPrimeB = 5 := by decide
private lemma pc_116a : (List.range' 11600 50).countP isPrimeB = 3 := by decide
private lemma pc_116b : (List.range' 11650 50).countP isPrimeB = 5 := by decide
private lemma pc_117a : (List.range' 11700 50).countP isPrimeB = 5 := by decide
private lemma pc_117b : (List.range' 11750 50).countP isPrimeB = 4 := by decide
private lemma pc_118a : (List.range' 11800 50).countP isPrimeB = 8 := by decide
private lemma pc_118b : (List.range' 11850 50).countP isPrimeB = 4 := by decide
private lemma pc_119a : (List.range' 11900 50).countP isPrimeB = 7 := by decide
private lemma pc_119b : (List.range' 11950 50).countP isPrimeB = 6 := by decide
private lemma pc_120a : (List.range' 12000 50).countP isPrimeB = 6 := by decide
private lemma pc_120b : (List.range' 12050 50).countP isPrimeB = 3 := by decide
private lemma pc_121a : (List.range' 12100 50).countP isPrimeB = 7 := by decide
private lemma pc_121b : (List.range' 12150 50).countP isPrimeB = 4 := by decide
private lemma pc_122a : (List.range' 12200 50).countP isPrimeB = 5 := by decide
private lemma pc_122b : (List.range' 12250 50).countP isPrimeB = 7 := by decide
private lemma pc_123a : (List.range' 12300 50).countP isPrimeB = 5 := by decide
private lemma pc_123b : (List.range' 12350 50).countP isPrimeB = 4 := by decide
private lemma pc_124a : (List.range' 12400 50).countP isPrimeB = 6 := by decide
private lemma pc_124b : (List.range' 12450 50).countP isPrimeB = 7 := by decide
private lemma pc_125a : (List.range' 12500 50).countP isPrimeB = 7 := by decide
private lemma pc_125b : (List.range' 12550 50).countP isPrimeB = 5 := by decide
private lemma pc_126a : (List.range' 12600 50).countP isPrimeB = 7 := by decide
private lemma pc_126b : (List.range' 12650 50).countP isPrimeB = 5 := by decide
private lemma pc_127a : (List.range' 12700 50).countP isPrimeB = 5 := by decide
private lemma pc_127b : (List.range' 12750 50).countP isPrimeB = 5 := by decide
private lemma pc_128a : (List.range' 12800 50).countP isPrimeB = 5 := by decide
private lemma pc_128b : (List.range' 12850 50).countP isPrimeB = 4 := by decide
private lemma pc_129a : (List.range' 12900 50).countP isPrimeB = 6 := by decide
private lemma pc_129b : (List.range' 12950 50).countP isPrimeB = 6 := by decide
private lemma pc_130a : (List.range' 13000 50).countP isPrimeB = 8 := by decide
private lemma pc_130b : (List.range' 13050 50).countP isPrimeB = 3 := by decide
private lemma pc_131a : (List.range' 13100 50).countP isPrimeB = 5 := by decide
private lemma pc_131b : (List.range' 13150 50).countP isPrimeB = 7 := by decide
private lemma pc_132a : (List.range' 13200 50).countP isPrimeB = 5 := by decide
private lemma pc_132b : (List.range' 13250 50).countP isPrimeB = 4 := by decide
private lemma pc_133a : (List.range' 13300 50).countP isPrimeB = 6 := by decide
private lemma pc_133b : (List.range' 13350 50).countP isPrimeB = 4 := by decide
private lemma pc_134a : (List.range' 13400 50).countP isPrimeB = 4 := by decide
private lemma pc_134b : (List.range' 13450 50).countP isPrimeB = 7 := by decide
private lemma pc_135a : (List.range' 13500 50).countP isPrimeB = 3 := by decide
private lemma pc_135b : (List.range' 13550 50).countP isPrimeB = 5 := by decide
private lemma pc_136a : (List.range' 13600 50).countP isPrimeB = 5 := by decide
private lemma pc_136b : (List.range' 13650 50).countP isPrimeB = 7 := by decide
private lemma pc_137a : (List.range' 13700 50).countP isPrimeB = 5 := by decide
private lemma pc_137b : (List.range' 13750 50).countP isPrimeB = 7 := by decide
private lemma pc_138a : (List.range' 13800 50).countP isPrimeB = 4 := by decide
private lemma pc_138b : (List.range' 13850 50).countP isPrimeB = 5 := by decide
private lemma pc_139a : (List.range' 13900 50).countP isPrimeB = 7 := by decide
private lemma pc_139b : (List.range' 13950 50).countP isPrimeB = 4 := by decide
private lemma pc_140a : (List.range' 14000 50).countP isPrimeB = 4 := by decide
private lemma pc_140b : (List.range' 14050 50).countP isPrimeB = 6 := by decide
private lemma pc_141a : (List.range' 14100 50).countP isPrimeB = 3 := by decide
private lemma pc_141b : (List.range' 14150 50).countP isPrimeB = 5 := by decide
private lemma pc_142a : (List.range' 14200 50).countP isPrimeB = 4 := by decide
private lemma pc_142b : (List.range' 14250 50).countP isPrimeB = 3 := by decide
private lemma pc_143a : (List.range' 14300 50).countP isPrimeB = 6 := by decide
private lemma pc_143b : (List.range' 14350 50).countP isPrimeB = 3 := by decide
private lemma pc_144a : (List.range' 14400 50).countP isPrimeB = 9 := by decide
private lemma pc_144b : (List.range' 14450 50).countP isPrimeB = 3 := by decide
private lemma pc_145a : (List.range' 14500 50).countP isPrimeB = 6 := by decide
private lemma pc_145b : (List.range' 14550 50).countP isPrimeB = 6 := by decide
private lemma pc_146a : (List.range' 14600 50).countP isPrimeB = 5 := by decide
private lemma pc_146b : (List.range' 14650 50).countP isPrimeB = 5 := by decide
private lemma pc_147a : (List.range' 14700 50).countP isPrimeB = 7 := by decide
private lemma pc_147b : (List.range' 14750 50).countP isPrimeB = 7 := by decide
private lemma pc_148a : (List.range' 14800 50).countP isPrimeB = 5 := by decide
private lemma pc_148b : (List.range' 14850 50).countP isPrimeB = 7 := by decide
private lemma pc_149a : (List.range' 14900 50).countP isPrimeB = 4 := by decide
private lemma pc_149b : (List.range' 14950 50).countP isPrimeB = 4 := by decide
private lemma pc_150a : (List.range' 15000 50).countP isPrimeB = 3 := by decide
private lemma pc_150b : (List.range' 15050 50).countP isPrimeB = 6 := by decide
private lemma pc_151a : (List.range' 15100 50).countP isPrimeB = 7 := by decide
private lemma pc_151b : (List.range' 15150 50).countP isPrimeB = 5 := by decide
private lemma pc_152a : (List.range' 15200 50).countP isPrimeB = 4 := by decide
private lemma pc_152b : (List.range' 15250 50).countP isPrimeB = 8 := by decide
private lemma pc_153a : (List.range' 15300 50).countP isPrimeB = 6 := by decide
private lemma pc_153b : (List.range' 15350 50).countP isPrimeB = 6 := by decide
private lemma pc_154a : (List.range' 15400 50).countP isPrimeB = 5 := by decide
private lemma pc_154b : (List.range' 15450 50).countP isPrimeB = 6 := by decide
private lemma pc_155a : (List.range' 15500 50).countP isPrimeB = 3 := by decide
private lemma pc_155b : (List.range' 15550 50).countP isPrimeB = 5 := by decide
private lemma pc_156a : (List.range' 15600 50).countP isPrimeB = 8 := by decide
private lemma pc_156b : (List.range' 15650 50).countP isPrimeB = 5 := by decide
private lemma pc_157a : (List.range' 15700 50).countP isPrimeB = 6 := by decide
private lemma pc_157b : (List.range' 15750 50).countP isPrimeB = 6 := by decide
private lemma pc_158a : (List.range' 15800 50).countP isPrimeB = 4 := by decide
private lemma pc_158b : (List.range' 15850 50).countP isPrimeB = 5 := by decide
private lemma pc_159a : (List.range' 15900 50).countP isPrimeB = 6 := by decide
private lemma pc_159b : (List.range' 15950 50).countP isPrimeB = 4 := by decide
private lemma pc_160a : (List.range' 16000 50).countP isPrimeB = 3 := by decide
private lemma pc_160b : (List.range' 16050 50).countP isPrimeB = 9 := by decide
private lemma pc_161a : (List.range' 16100 50).countP isPrimeB = 5 := by decide
private lemma pc_161b : (List.range' 16150 50).countP isPrimeB = 4 := by decide
private lemma pc_162a : (List.range' 16200 50).countP isPrimeB = 5 := by decide
private lemma pc_162b : (List.range' 16250 50).countP isPrimeB = 3 := by decide
private lemma pc_163a : (List.range' 16300 50).countP isPrimeB = 5 := by decide
private lemma pc_163b : (List.range' 16350 50).countP isPrimeB = 4 := by decide
private lemma pc_164a : (List.range' 16400 50).countP isPrimeB = 6 := by decide
private lemma pc_164b : (List.range' 16450 50).countP isPrimeB = 6 := by decide
private lemma pc_165a : (List.range' 16500 50).countP isPrimeB = 3 := by decide
private lemma pc_165b : (List.range' 16550 50).countP isPrimeB = 4 := by decide
private lemma pc_166a : (List.range' 16600 50).countP isPrimeB = 6 := by decide
private lemma pc_166b : (List.range' 16650 50).countP isPrimeB = 7 := by decide
private lemma pc_167a : (List.range' 16700 50).countP isPrimeB = 4 := by decide
private lemma pc_167b : (List.range' 16750 50).countP isPrimeB = 3 := by decide
private lemma pc_168a : (List.range' 16800 50).countP isPrimeB = 5 := by decide
private lemma pc_168b : (List.range' 16850 50).countP isPrimeB = 4 := by decide
private lemma pc_169a : (List.range' 16900 50).countP isPrimeB = 7 := by decide
private lemma pc_169b : (List.range' 16950 50).countP isPrimeB = 5 := by decide
private lemma pc_170a : (List.range' 17000 50).countP isPrimeB = 7 := by decide
private lemma pc_170b : (List.range' 17050 50).countP isPrimeB = 4 := by decide
private lemma pc_171a : (List.range' 17100 50).countP isPrimeB = 4 := by decide
private lemma pc_171b : (List.range' 17150 50).countP isPrimeB = 5 := by decide
private lemma pc_172a : (List.range' 17200 50).countP isPrimeB = 5 := by decide
private lemma pc_172b : (List.range' 17250 50).countP isPrimeB = 4 := by decide
private lemma pc_173a : (List.range' 17300 50).countP isPrimeB = 5 := by decide
private lemma pc_173b : (List.range' 17350 50).countP isPrimeB = 7 := by decide
private lemma pc_174a : (List.range' 17400 50).countP isPrimeB = 6 := by decide
private lemma pc_174b : (List.range' 17450 50).countP isPrimeB = 7 := by decide
private lemma pc_175a : (List.range' 17500 50).countP isPrimeB = 3 := by decide
private lemma pc_175b : (List.range' 17550 50).countP isPrimeB = 7 := by decide
private lemma pc_176a : (List.range' 17600 50).countP isPrimeB = 3 := by decide
private lemma pc_176b : (List.range' 17650 50).countP isPrimeB = 5 := by decide
private lemma pc_177a : (List.range' 17700 50).countP isPrimeB = 6 := by decide
private lemma pc_177b : (List.range' 17750 50).countP isPrimeB = 4 := by decide
private lemma pc_178a : (List.range' 17800 50).countP isPrimeB = 4 := by decide
private lemma pc_178b : (List.range' 17850 50).countP isPrimeB = 4 := by decide
private lemma pc_179a : (List.range' 17900 50).countP isPrimeB = 7 := by decide
private lemma pc_179b : (List.range' 17950 50).countP isPrimeB = 7 := by decide
private lemma pc_180a : (List.range' 18000 50).countP isPrimeB = 5 := by decide
private lemma pc_180b : (List.range' 18050 50).countP isPrimeB = 5 := by decide
private lemma pc_181a : (List.range' 18100 50).countP isPrimeB = 7 := by decide
private lemma pc_181b : (List.range' 18150 50).countP isPrimeB = 4 := by decide
private lemma pc_182a : (List.range' 18200 50).countP isPrimeB = 5 := by decide
private lemma pc_182b : (List.range' 18250 50).countP isPrimeB = 6 := by decide
private lemma pc_183a : (List.range' 18300 50).countP isPrimeB = 6 := by decide
private lemma pc_183b : (List.range' 18350 50).countP isPrimeB = 5 := by decide
private lemma pc_184a : (List.range' 18400 50).countP isPrimeB = 6 := by decide
private lemma pc_184b : (List.range' 18450 50).countP isPrimeB = 5 := by decide
private lemma pc_185a : (List.range' 18500 50).countP isPrimeB = 6 := by decide
private lemma pc_185b : (List.range' 18550 50).countP isPrimeB = 4 := by decide
private lemma pc_186a : (List.range' 18600 50).countP isPrimeB = 2 := by decide
private lemma pc_186b : (List.range' 18650 50).countP isPrimeB = 4 := by decide
private lemma pc_187a : (List.range' 18700 50).countP isPrimeB = 6 := by decide
private lemma pc_187b : (List.range' 18750 50).countP isPrimeB = 5 := by decide
private lemma pc_188a : (List.range' 18800 50).countP isPrimeB = 2 := by decide
private lemma pc_188b : (List.range' 18850 50).countP isPrimeB = 3 := by decide
private lemma pc_189a : (List.range' 18900 50).countP isPrimeB = 5 := by decide
private lemma pc_189b : (List.range' 18950 50).countP isPrimeB = 3 := by decide
private lemma pc_190a : (List.range' 19000 50).countP isPrimeB = 5 := by decide
private lemma pc_190b : (List.range' 19050 50).countP isPrimeB = 6 := by decide
private lemma pc_191a : (List.range' 19100 50).countP isPrimeB = 3 := by decide
private lemma pc_191b : (List.range' 19150 50).countP isPrimeB = 4 := by decide
private lemma pc_192a : (List.range' 19200 50).countP isPrimeB = 7 := by decide
private lemma pc_192b : (List.range' 19250 50).countP isPrimeB = 4 := by decide
private lemma pc_193a : (List.range' 19300 50).countP isPrimeB = 4 := by decide
private lemma pc_193b : (List.range' 19350 50).countP isPrimeB = 5 := by decide
private lemma pc_194a : (List.range' 19400 50).countP isPrimeB = 9 := by decide
private lemma pc_194b : (List.range' 19450 50).countP isPrimeB = 7 := by decide
private lemma pc_195a : (List.range' 19500 50).countP isPrimeB = 5 := by decide
private lemma pc_195b : (List.range' 19550 50).countP isPrimeB = 6 := by decide
private lemma pc_196a : (List.range' 19600 50).countP isPrimeB = 2 := by decide
private lemma pc_196b : (List.range' 19650 50).countP isPrimeB = 5 := by decide
private lemma pc_197a : (List.range' 19700 50).countP isPrimeB = 4 := by decide
private lemma pc_197b : (List.range' 19750 50).countP isPrimeB = 6 := by decide
private lemma pc_198a : (List.range' 19800 50).countP isPrimeB = 5 := by decide
private lemma pc_198b : (List.range' 19850 50).countP isPrimeB = 5 := by decide
private lemma pc_199a : (List.range' 19900 50).countP isPrimeB = 5 := by decide
private lemma pc_199b : (List.range' 19950 50).countP isPrimeB = 7 := by decide
private lemma pc_200a : (List.range' 20000 50).countP isPrimeB = 5 := by decide
private lemma pc_200b : (List.range' 20050 50).countP isPrimeB = 4 := by decide
private lemma pc_201a : (List.range' 20100 50).countP isPrimeB = 9 := by decide
private lemma pc_201b : (List.range' 20150 50).countP isPrimeB = 4 := by decide
private lemma pc_202a : (List.range' 20200 50).countP isPrimeB = 5 := by decide
private lemma pc_202b : (List.range' 20250 50).countP isPrimeB = 4 := by decide
private lemma pc_203a : (List.range' 20300 50).countP isPrimeB = 5 := by decide
private lemma pc_203b : (List.range' 20350 50).countP isPrimeB = 7 := by decide
private lemma pc_204a : (List.range' 20400 50).countP isPrimeB = 5 := by decide
private lemma pc_204b : (List.range' 20450 50).countP isPrimeB = 3 := by decide
private lemma pc_205a : (List.range' 20500 50).countP isPrimeB = 6 := by decide
private lemma pc_205b : (List.range' 20550 50).countP isPrimeB = 4 := by decide
private lemma pc_206a : (List.range' 20600 50).countP isPrimeB = 4 := by decide
private lemma pc_206b : (List.range' 20650 50).countP isPrimeB = 3 := by decide
private lemma pc_207a : (List.range' 20700 50).countP isPrimeB = 7 := by decide
private lemma pc_207b : (List.range' 20750 50).countP isPrimeB = 5 := by decide
private lemma pc_208a : (List.range' 20800 50).countP isPrimeB = 3 := by decide
private lemma pc_208b : (List.range' 20850 50).countP isPrimeB = 6 := by decide
private lemma pc_209a : (List.range' 20900 50).countP isPrimeB = 5 := by decide
private lemma pc_209b : (List.range' 20950 50).countP isPrimeB = 4 := by decide
private lemma pc_210a : (List.range' 21000 50).countP isPrimeB = 7 := by decide
private lemma pc_210b : (List.range' 21050 50).countP isPrimeB = 4 := by decide
private lemma pc_211a : (List.range' 21100 50).countP isPrimeB = 6 := by decide
private lemma pc_211b : (List.range' 21150 50).countP isPrimeB = 7 := by decide
private lemma pc_212a : (List.range' 21200 50).countP isPrimeB = 4 := by decide
private lemma pc_212b : (List.range' 21250 50).countP isPrimeB = 3 := by decide
private lemma pc_213a : (List.range' 21300 50).countP isPrimeB = 6 := by decide
private lemma pc_213b : (List.range' 21350 50).countP isPrimeB = 5 := by decide
private lemma pc_214a : (List.range' 21400 50).countP isPrimeB = 4 := by decide
private lemma pc_214b : (List.range' 21450 50).countP isPrimeB = 6 := by decide
private lemma pc_215a : (List.range' 21500 50).countP isPrimeB = 5 := by decide
private lemma pc_215b : (List.range' 21550 50).countP isPrimeB = 8 := by decide
private lemma pc_216a : (List.range' 21600 50).countP isPrimeB = 6 := by decide
private lemma pc_216b : (List.range' 21650 50).countP isPrimeB = 3 := by decide
private lemma pc_217a : (List.range' 21700 50).countP isPrimeB = 5 := by decide
private lemma pc_217b : (List.range' 21750 50).countP isPrimeB = 6 := by decide
private lemma pc_218a : (List.range' 21800 50).countP isPrimeB = 5 := by decide
private lemma pc_218b : (List.range' 21850 50).countP isPrimeB = 6 := by decide
private lemma pc_219a : (List.range' 21900 50).countP isPrimeB = 4 := by decide
private lemma pc_219b : (List.range' 21950 50).countP isPrimeB = 4 := by decide
private lemma pc_220a : (List.range' 22000 50).countP isPrimeB = 6 := by decide
private lemma pc_220b : (List.range' 22050 50).countP isPrimeB = 7 := by decide
private lemma pc_221a : (List.range' 22100 50).countP isPrimeB = 6 := by decide
private lemma pc_221b : (List.range' 22150 50).countP isPrimeB = 6 := by decide
private lemma pc_222a : (List.range' 22200 50).countP isPrimeB = 2 := by decide
private lemma pc_222b : (List.range' 22250 50).countP isPrimeB = 7 := by decide
private lemma pc_223a : (List.range' 22300 50).countP isPrimeB = 4 := by decide
private lemma pc_223b : (List.range' 22350 50).countP isPrimeB = 5 := by decide
private lemma pc_224a : (List.range' 22400 50).countP isPrimeB = 4 := by decide
private lemma pc_224b : (List.range' 22450 50).countP isPrimeB = 4 := by decide
private lemma pc_225a : (List.range' 22500 50).countP isPrimeB = 6 := by decide
private lemma pc_225b : (List.range' 22550 50).countP isPrimeB = 3 := by decide
private lemma pc_226a : (List.range' 22600 50).countP isPrimeB = 6 := by decide
private lemma pc_226b : (List.range' 22650 50).countP isPrimeB = 6 := by decide
private lemma pc_227a : (List.range' 22700 50).countP isPrimeB = 6 := by decide
private lemma pc_227b : (List.range' 22750 50).countP isPrimeB = 5 := by decide
private lemma pc_228a : (List.range' 22800 50).countP isPrimeB = 3 := by decide
private lemma pc_228b : (List.range' 22850 50).countP isPrimeB = 5 := by decide
private lemma pc_229a : (List.range' 22900 50).countP isPrimeB = 5 := by decide
private lemma pc_229b : (List.range' 22950 50).countP isPrimeB = 4 := by decide
private lemma pc_230a : (List.range' 23000 50).countP isPrimeB = 8 := by decide
private lemma pc_230b : (List.range' 23050 50).countP isPrimeB = 8 := by decide
private lemma pc_231a : (List.range' 23100 50).countP isPrimeB = 3 := by decide
private lemma pc_231b : (List.range' 23150 50).countP isPrimeB = 5 := by decide
private lemma pc_232a : (List.range' 23200 50).countP isPrimeB = 4 := by decide
private lemma pc_232b : (List.range' 23250 50).countP isPrimeB = 6 := by decide
private lemma pc_233a : (List.range' 23300 50).countP isPrimeB = 5 := by decide
private lemma pc_233b : (List.range' 23350 50).countP isPrimeB = 4 := by decide
private lemma pc_234a : (List.range' 23400 50).countP isPrimeB = 3 := by decide
private lemma pc_234b : (List.range' 23450 50).countP isPrimeB = 3 := by decide
private lemma pc_235a : (List.range' 23500 50).countP isPrimeB = 5 := by decide
private lemma pc_235b : (List.range' 23550 50).countP isPrimeB = 7 := by decide
private lemma pc_236a : (List.range' 23600 50).countP isPrimeB = 6 := by decide
private lemma pc_236b : (List.range' 23650 50).countP isPrimeB = 6 := by decide
private lemma pc_237a : (List.range' 23700 50).countP isPrimeB = 4 := by decide
private lemma pc_237b : (List.range' 23750 50).countP isPrimeB = 5 := by decide
private lemma pc_238a : (List.range' 23800 50).countP isPrimeB = 6 := by decide
private lemma pc_238b : (List.range' 23850 50).countP isPrimeB = 7 := by decide
private lemma pc_239a : (List.range' 23900 50).countP isPrimeB = 4 := by decide
private lemma pc_239b : (List.range' 23950 50).countP isPrimeB = 5 := by decide
private lemma pc_240a : (List.range' 24000 50).countP isPrimeB = 7 := by decide
private lemma pc_240b : (List.range' 24050 50).countP isPrimeB = 6 := by decide
private lemma pc_241a : (List.range' 24100 50).countP isPrimeB = 7 := by decide
private lemma pc_241b : (List.range' 24150 50).countP isPrimeB = 5 := by decide
private lemma pc_242a : (List.range' 24200 50).countP isPrimeB = 5 := by decide
private lemma pc_242b : (List.range' 24250 50).countP isPrimeB = 2 := by decide
private lemma pc_243a : (List.range' 24300 50).countP isPrimeB = 3 := by decide
private lemma pc_243b : (List.range' 24350 50).countP isPrimeB = 5 := by decide
private lemma pc_244a : (List.range' 24400 50).countP isPrimeB = 6 := by decide
private lemma pc_244b : (List.range' 24450 50).countP isPrimeB = 4 := by decide
private lemma pc_245a : (List.range' 24500 50).countP isPrimeB = 5 := by decide
private lemma pc_245b : (List.range' 24550 50).countP isPrimeB = 3 := by decide
private lemma pc_246a : (List.range' 24600 50).countP isPrimeB = 3 := by decide
private lemma pc_246b : (List.range' 24650 50).countP isPrimeB = 6 := by decide
private lemma pc_247a : (List.range' 24700 50).countP isPrimeB = 3 := by decide
private lemma pc_247b : (List.range' 24750 50).countP isPrimeB = 5 := by decide
private lemma pc_248a : (List.range' 24800 50).countP isPrimeB = 4 := by decide
private lemma pc_248b : (List.range' 24850 50).countP isPrimeB = 4 := by decide
private lemma pc_249a : (List.range' 24900 50).countP isPrimeB = 5 := by decide
private lemma pc_249b : (List.range' 24950 50).countP isPrimeB = 6 := by decide
private lemma pc_250a : (List.range' 25000 50).countP isPrimeB = 4 := by decide
private lemma pc_250b : (List.range' 25050 50).countP isPrimeB = 4 := by decide
private lemma pc_251a : (List.range' 25100 50).countP isPrimeB = 5 := by decide
private lemma pc_251b : (List.range' 25150 50).countP isPrimeB = 6 := by decide
private lemma pc_252a : (List.range' 25200 50).countP isPrimeB = 5 := by decide
private lemma pc_252b : (List.range' 25250 50).countP isPrimeB = 2 := by decide
private lemma pc_253a : (List.range' 25300 50).countP isPrimeB = 8 := by decide
private lemma pc_253b : (List.range' 25350 50).countP isPrimeB = 4 := by decide
private lemma pc_254a : (List.range' 25400 50).countP isPrimeB = 5 := by decide
private lemma pc_254b : (List.range' 25450 50).countP isPrimeB = 5 := by decide
private lemma pc_255a : (List.range' 25500 50).countP isPrimeB = 3 := by decide
private lemma pc_255b : (List.range' 25550 50).countP isPrimeB = 5 := by decide
private lemma pc_256a : (List.range' 25600 50).countP isPrimeB = 7 := by decide
private lemma pc_256b : (List.range' 25650 50).countP isPrimeB = 5 := by decide
private lemma pc_257a : (List.range' 25700 50).countP isPrimeB = 5 := by decide
private lemma pc_257b : (List.range' 25750 50).countP isPrimeB = 5 := by decide
private lemma pc_258a : (List.range' 25800 50).countP isPrimeB = 5 := by decide
private lemma pc_258b : (List.range' 25850 50).countP isPrimeB = 3 := by decide
private lemma pc_259a : (List.range' 25900 50).countP isPrimeB = 7 := by decide
private lemma pc_259b : (List.range' 25950 50).countP isPrimeB = 5 := by decide
private lemma pc_260a : (List.range' 26000 50).countP isPrimeB = 5 := by decide
private lemma pc_260b : (List.range' 26050 50).countP isPrimeB = 3 := by decide
private lemma pc_261a : (List.range' 26100 50).countP isPrimeB = 5 := by decide
private lemma pc_261b : (List.range' 26150 50).countP isPrimeB = 6 := by decide
private lemma pc_262a : (List.range' 26200 50).countP isPrimeB = 5 := by decide
private lemma pc_262b : (List.range' 26250 50).countP isPrimeB = 6 := by decide
private lemma pc_263a : (List.range' 26300 50).countP isPrimeB = 5 := by decide
private lemma pc_263b : (List.range' 26350 50).countP isPrimeB = 5 := by decide
private lemma pc_264a : (List.range' 26400 50).countP isPrimeB = 6 := by decide
private lemma pc_264b : (List.range' 26450 50).countP isPrimeB = 4 := by decide
private lemma pc_265a : (List.range' 26500 50).countP isPrimeB = 3 := by decide
private lemma pc_265b : (List.range' 26550 50).countP isPrimeB = 5 := by decide
private lemma pc_266a : (List.range' 26600 50).countP isPrimeB = 4 := by decide
private lemma pc_266b : (List.range' 26650 50).countP isPrimeB = 6 := by decide
private lemma pc_267a : (List.range' 26700 50).countP isPrimeB = 8 := by decide
private lemma pc_267b : (List.range' 26750 50).countP isPrimeB = 3 := by decide
private lemma pc_268a : (List.range' 26800 50).countP isPrimeB = 6 := by decide
private lemma pc_268b : (List.range' 26850 50).countP isPrimeB = 6 := by decide
private lemma pc_269a : (List.range' 26900 50).countP isPrimeB = 4 := by decide
private lemma pc_269b : (List.range' 26950 50).countP isPrimeB = 6 := by decide
private lemma pc_270a : (List.range' 27000 50).countP isPrimeB = 4 := by decide
private lemma pc_270b : (List.range' 27050 50).countP isPrimeB = 6 := by decide
private lemma pc_271a : (List.range' 27100 50).countP isPrimeB = 5 := by decide
private lemma pc_271b : (List.range' 27150 50).countP isPrimeB = 3 := by decide
private lemma pc_272a : (List.range' 27200 50).countP isPrimeB = 3 := by decide
private lemma pc_272b : (List.range' 27250 50).countP isPrimeB = 7 := by decide
private lemma pc_273a : (List.range' 27300 50).countP isPrimeB = 2 := by decide
private lemma pc_273b : (List.range' 27350 50).countP isPrimeB = 3 := by decide
private lemma pc_274a : (List.range' 27400 50).countP isPrimeB = 6 := by decide
private lemma pc_274b : (List.range' 27450 50).countP isPrimeB = 4 := by decide
private lemma pc_275a : (List.range' 27500 50).countP isPrimeB = 5 := by decide
private lemma pc_275b : (List.range' 27550 50).countP isPrimeB = 3 := by decide
private lemma pc_276a : (List.range' 27600 50).countP isPrimeB = 4 := by decide
private lemma pc_276b : (List.range' 27650 50).countP isPrimeB = 5 := by decide
private lemma pc_277a : (List.range' 27700 50).countP isPrimeB = 6 := by decide
private lemma pc_277b : (List.range' 27750 50).countP isPrimeB = 8 := by decide
private lemma pc_278a : (List.range' 27800 50).countP isPrimeB = 6 := by decide
private lemma pc_278b : (List.range' 27850 50).countP isPrimeB = 3 := by decide
private lemma pc_279a : (List.range' 27900 50).countP isPrimeB = 6 := by decide
private lemma pc_279b : (List.range' 27950 50).countP isPrimeB = 5 := by decide
private lemma pc_280a : (List.range' 28000 50).countP isPrimeB = 4 := by decide
private lemma pc_280b : (List.range' 28050 50).countP isPrimeB = 7 := by decide
private lemma pc_281a : (List.range' 28100 50).countP isPrimeB = 3 := by decide
private lemma pc_281b : (List.range' 28150 50).countP isPrimeB = 4 := by decide
private lemma pc_282a : (List.range' 28200 50).countP isPrimeB = 4 := by decide
private lemma pc_282b : (List.range' 28250 50).countP isPrimeB = 5 := by decide
private lemma pc_283a : (List.range' 28300 50).countP isPrimeB = 4 := by decide
private lemma pc_283b : (List.range' 28350 50).countP isPrimeB = 3 := by decide
private lemma pc_284a : (List.range' 28400 50).countP isPrimeB = 7 := by decide
private lemma pc_284b : (List.range' 28450 50).countP isPrimeB = 4 := by decide
private lemma pc_285a : (List.range' 28500 50).countP isPrimeB = 6 := by decide
private lemma pc_285b : (List.range' 28550 50).countP isPrimeB = 6 := by decide
private lemma pc_286a : (List.range' 28600 50).countP isPrimeB = 8 := by decide
private lemma pc_286b : (List.range' 28650 50).countP isPrimeB = 6 := by decide
private lemma pc_287a : (List.range' 28700 50).countP isPrimeB = 4 := by decide
private lemma pc_287b : (List.range' 28750 50).countP isPrimeB = 6 := by decide
private lemma pc_288a : (List.range' 28800 50).countP isPrimeB = 5 := by decide
private lemma pc_288b : (List.range' 28850 50).countP isPrimeB = 4 := by decide
private lemma pc_289a : (List.range' 28900 50).countP isPrimeB = 6 := by decide
private lemma pc_289b : (List.range' 28950 50).countP isPrimeB = 2 := by decide
private lemma pc_290a : (List.range' 29000 50).countP isPrimeB = 6 := by decide
private lemma pc_290b : (List.range' 29050 50).countP isPrimeB = 3 := by decide
private lemma pc_291a : (List.range' 29100 50).countP isPrimeB = 6 := by decide
private lemma pc_291b : (List.range' 29150 50).countP isPrimeB = 5 := by decide
private lemma pc_292a : (List.range' 29200 50).countP isPrimeB = 6 := by decide
private lemma pc_292b : (List.range' 29250 50).countP isPrimeB = 4 := by decide
private lemma pc_293a : (List.range' 29300 50).countP isPrimeB = 6 := by decide
private lemma pc_293b : (List.range' 29350 50).countP isPrimeB = 5 := by decide
private lemma pc_294a : (List.range' 29400 50).countP isPrimeB = 6 := by decide
private lemma pc_294b : (List.range' 29450 50).countP isPrimeB = 3 := by decide
private lemma pc_295a : (List.range' 29500 50).countP isPrimeB = 4 := by decide
private lemma pc_295b : (List.range' 29550 50).countP isPrimeB = 6 := by decide
private lemma pc_296a : (List.range' 29600 50).countP isPrimeB = 4 := by decide
private lemma pc_296b : (List.range' 29650 50).countP isPrimeB = 4 := by decide
private lemma pc_297a : (List.range' 29700 50).countP isPrimeB = 3 := by decide
private lemma pc_297b : (List.range' 29750 50).countP isPrimeB = 4 := by decide
private lemma pc_298a : (List.range' 29800 50).countP isPrimeB = 4 := by decide
private lemma pc_298b : (List.range' 29850 50).countP isPrimeB = 6 := by decide
private lemma pc_299a : (List.range' 29900 50).countP isPrimeB = 4 := by decide
private lemma pc_299b : (List.range' 29950 50).countP isPrimeB = 3 := by decide
private lemma pc_300a : (List.range' 30000 50).countP isPrimeB = 4 := by decide
private lemma pc_300b : (List.range' 30050 50).countP isPrimeB = 5 := by decide
private lemma pc_301a : (List.range' 30100 50).countP isPrimeB = 7 := by decide
private lemma pc_301b : (List.range' 30150 50).countP isPrimeB = 5 := by decide
private lemma pc_302a : (List.range' 30200 50).countP isPrimeB = 4 := by decide
private lemma pc_302b : (List.range' 30250 50).countP isPrimeB = 5 := by decide
private lemma pc_303a : (List.range' 30300 50).countP isPrimeB = 6 := by decide
private lemma pc_303b : (List.range' 30350 50).countP isPrimeB = 3 := by decide
private lemma pc_304a : (List.range' 30400 50).countP isPrimeB = 4 := by decide
private lemma pc_304b : (List.range' 30450 50).countP isPrimeB = 5 := by decide
private lemma pc_305a : (List.range' 30500 50).countP isPrimeB = 4 := by decide
private lemma pc_305b : (List.range' 30550 50).countP isPrimeB = 5 := by decide
private lemma pc_306a : (List.range' 30600 50).countP isPrimeB = 4 := by decide
private lemma pc_306b : (List.range' 30650 50).countP isPrimeB = 5 := by decide
private lemma pc_307a : (List.range' 30700 50).countP isPrimeB = 4 := by decide
private lemma pc_307b : (List.range' 30750 50).countP isPrimeB = 4 := by decide
private lemma pc_308a : (List.range' 30800 50).countP isPrimeB = 6 := by decide
private lemma pc_308b : (List.range' 30850 50).countP isPrimeB = 7 := by decide
private lemma pc_309a : (List.range' 30900 50).countP isPrimeB = 5 := by decide
private lemma pc_309b : (List.range' 30950 50).countP isPrimeB = 3 := by decide
private lemma pc_310a : (List.range' 31000 50).countP isPrimeB = 4 := by decide
private lemma pc_310b : (List.range' 31050 50).countP isPrimeB = 6 := by decide
private lemma pc_311a : (List.range' 31100 50).countP isPrimeB = 4 := by decide
private lemma pc_311b : (List.range' 31150 50).countP isPrimeB = 8 := by decide
private lemma pc_312a : (List.range' 31200 50).countP isPrimeB = 6 := by decide
private lemma pc_312b : (List.range' 31250 50).countP isPrimeB = 5 := by decide
private lemma pc_313a : (List.range' 31300 50).countP isPrimeB = 6 := by decide
private lemma pc_313b : (List.range' 31350 50).countP isPrimeB = 6 := by decide
private lemma pc_314a : (List.range' 31400 50).countP isPrimeB = 0 := by decide
private lemma pc_314b : (List.range' 31450 50).countP isPrimeB = 4 := by decide
private lemma pc_315a : (List.range' 31500 50).countP isPrimeB = 7 := by decide
private lemma pc_315b : (List.range' 31550 50).countP isPrimeB = 3 := by decide
private lemma pc_316a : (List.range' 31600 50).countP isPrimeB = 5 := by decide
private lemma pc_316b : (List.range' 31650 50).countP isPrimeB = 5 := by decide
private lemma pc_317a : (List.range' 31700 50).countP isPrimeB = 5 := by decide
private lemma pc_317b : (List.range' 31750 50).countP isPrimeB = 5 := by decide
private lemma pc_318a : (List.range' 31800 50).countP isPrimeB = 3 := by decide
private lemma pc_318b : (List.range' 31850 50).countP isPrimeB = 4 := by decide
private lemma pc_319a : (List.range' 31900 50).countP isPrimeB = 1 := by decide
private lemma pc_319b : (List.range' 31950 50).countP isPrimeB = 5 := by decide
private lemma pc_320a : (List.range' 32000 50).countP isPrimeB = 4 := by decide
private lemma pc_320b : (List.range' 32050 50).countP isPrimeB = 9 := by decide
private lemma pc_321a : (List.range' 32100 50).countP isPrimeB = 4 := by decide
private lemma pc_321b : (List.range' 32150 50).countP isPrimeB = 5 := by decide
private lemma pc_322a : (List.range' 32200 50).countP isPrimeB = 4 := by decide
private lemma pc_322b : (List.range' 32250 50).countP isPrimeB = 5 := by decide
private lemma pc_323a : (List.range' 32300 50).countP isPrimeB = 6 := by decide
private lemma pc_323b : (List.range' 32350 50).countP isPrimeB = 7 := by decide
private lemma pc_324a : (List.range' 32400 50).countP isPrimeB = 7 := by decide
private lemma pc_324b : (List.range' 32450 50).countP isPrimeB = 4 := by decide
private lemma pc_325a : (List.range' 32500 50).countP isPrimeB = 5 := by decide
private lemma pc_325b : (List.range' 32550 50).countP isPrimeB = 6 := by decide
private lemma pc_326a : (List.range' 32600 50).countP isPrimeB = 6 := by decide
private lemma pc_326b : (List.range' 32650 50).countP isPrimeB = 3 := by decide
private lemma pc_327a : (List.range' 32700 50).countP isPrimeB = 5 := by decide
private lemma pc_327b : (List.range' 32750 50).countP isPrimeB = 5 := by decide
private lemma pc_328a : (List.range' 32800 50).countP isPrimeB = 6 := by decide
private lemma pc_328b : (List.range' 32850 50).countP isPrimeB = 2 := by decide
private lemma pc_329a : (List.range' 32900 50).countP isPrimeB = 6 := by decide
private lemma pc_329b : (List.range' 32950 50).countP isPrimeB = 7 := by decide
private lemma pc_330a : (List.range' 33000 50).countP isPrimeB = 5 := by decide
private lemma pc_330b : (List.range' 33050 50).countP isPrimeB = 5 := by decide
private lemma pc_331a : (List.range' 33100 50).countP isPrimeB = 4 := by decide
private lemma pc_331b : (List.range' 33150 50).countP isPrimeB = 6 := by decide
private lemma pc_332a : (List.range' 33200 50).countP isPrimeB = 4 := by decide
private lemma pc_332b : (List.range' 33250 50).countP isPrimeB = 2 := by decide
private lemma pc_333a : (List.range' 33300 50).countP isPrimeB = 8 := by decide
private lemma pc_333b : (List.range' 33350 50).countP isPrimeB = 4 := by decide
private lemma pc_334a : (List.range' 33400 50).countP isPrimeB = 4 := by decide
private lemma pc_334b : (List.range' 33450 50).countP isPrimeB = 6 := by decide
private lemma pc_335a : (List.range' 33500 50).countP isPrimeB = 5 := by decide
private lemma pc_335b : (List.range' 33550 50).countP isPrimeB = 7 := by decide
private lemma pc_336a : (List.range' 33600 50).countP isPrimeB = 9 := by decide
private lemma pc_336b : (List.range' 33650 50).countP isPrimeB = 1 := by decide
private lemma pc_337a : (List.range' 33700 50).countP isPrimeB = 5 := by decide
private lemma pc_337b : (List.range' 33750 50).countP isPrimeB = 7 := by decide
private lemma pc_338a : (List.range' 33800 50).countP isPrimeB = 4 := by decide
private lemma pc_338b : (List.range' 33850 50).countP isPrimeB = 6 := by decide
private lemma pc_339a : (List.range' 33900 50).countP isPrimeB = 5 := by decide
private lemma pc_339b : (List.range' 33950 50).countP isPrimeB = 3 := by decide
private lemma pc_340a : (List.range' 34000 50).countP isPrimeB = 4 := by decide
private lemma pc_340b : (List.range' 34050 50).countP isPrimeB = 2 := by decide
private lemma pc_341a : (List.range' 34100 50).countP isPrimeB = 5 := by decide
private lemma pc_341b : (List.range' 34150 50).countP isPrimeB = 4 := by decide
private lemma pc_342a : (List.range' 34200 50).countP isPrimeB = 4 := by decide
private lemma pc_342b : (List.range' 34250 50).countP isPrimeB = 7 := by decide
private lemma pc_343a : (List.range' 34300 50).countP isPrimeB = 6 := by decide
private lemma pc_343b : (List.range' 34350 50).countP isPrimeB = 5 := by decide
private lemma pc_344a : (List.range' 34400 50).countP isPrimeB = 4 := by decide
private lemma pc_344b : (List.range' 34450 50).countP isPrimeB = 6 := by decide
private lemma pc_345a : (List.range' 34500 50).countP isPrimeB = 7 := by decide
private lemma pc_345b : (List.range' 34550 50).countP isPrimeB = 3 := by decide
private lemma pc_346a : (List.range' 34600 50).countP isPrimeB = 5 := by decide
private lemma pc_346b : (List.range' 34650 50).countP isPrimeB = 6 := by decide
private lemma pc_347a : (List.range' 34700 50).countP isPrimeB = 5 := by decide
private lemma pc_347b : (List.range' 34750 50).countP isPrimeB = 4 := by decide
private lemma pc_348a : (List.range' 34800 50).countP isPrimeB = 6 := by decide
private lemma pc_348b : (List.range' 34850 50).countP isPrimeB = 4 := by decide
private lemma pc_349a : (List.range' 34900 50).countP isPrimeB = 4 := by decide
private lemma pc_349b : (List.range' 34950 50).countP isPrimeB = 3 := by decide
private lemma pc_350a : (List.range' 35000 50).countP isPrimeB = 2 := by decide
private lemma pc_350b : (List.range' 35050 50).countP isPrimeB = 8 := by decide
private lemma pc_351a : (List.range' 35100 50).countP isPrimeB = 6 := by decide
private lemma pc_351b : (List.range' 35150 50).countP isPrimeB = 3 := by decide
private lemma pc_352a : (List.range' 35200 50).countP isPrimeB = 3 := by decide
private lemma pc_352b : (List.range' 35250 50).countP isPrimeB = 6 := by decide
private lemma pc_353a : (List.range' 35300 50).countP isPrimeB = 5 := by decide
private lemma pc_353b : (List.range' 35350 50).countP isPrimeB = 4 := by decide
private lemma pc_354a : (List.range' 35400 50).countP isPrimeB = 7 := by decide
private lemma pc_354b : (List.range' 35450 50).countP isPrimeB = 2 := by decide
private lemma pc_355a : (List.range' 35500 50).countP isPrimeB = 8 := by decide
private lemma pc_355b : (List.range' 35550 50).countP isPrimeB = 5 := by decide
private lemma pc_356a : (List.range' 35600 50).countP isPrimeB = 2 := by decide
private lemma pc_356b : (List.range' 35650 50).countP isPrimeB = 2 := by decide
private lemma pc_357a : (List.range' 35700 50).countP isPrimeB = 3 := by decide
private lemma pc_357b : (List.range' 35750 50).countP isPrimeB = 4 := by decide
private lemma pc_358a : (List.range' 35800 50).countP isPrimeB = 6 := by decide
private lemma pc_358b : (List.range' 35850 50).countP isPrimeB = 6 := by decide
private lemma pc_359a : (List.range' 35900 50).countP isPrimeB = 3 := by decide
private lemma pc_359b : (List.range' 35950 50).countP isPrimeB = 7 := by decide
private lemma pc_360a : (List.range' 36000 50).countP isPrimeB = 5 := by decide
private lemma pc_360b : (List.range' 36050 50).countP isPrimeB = 5 := by decide
private lemma pc_361a : (List.range' 36100 50).countP isPrimeB = 4 := by decide
private lemma pc_361b : (List.range' 36150 50).countP isPrimeB = 4 := by decide
private lemma pc_362a : (List.range' 36200 50).countP isPrimeB = 4 := by decide
private lemma pc_362b : (List.range' 36250 50).countP isPrimeB = 6 := by decide
private lemma pc_363a : (List.range' 36300 50).countP isPrimeB = 5 := by decide
private lemma pc_363b : (List.range' 36350 50).countP isPrimeB = 4 := by decide
private lemma pc_364a : (List.range' 36400 50).countP isPrimeB = 1 := by decide
private lemma pc_364b : (List.range' 36450 50).countP isPrimeB = 8 := by decide
private lemma pc_365a : (List.range' 36500 50).countP isPrimeB = 4 := by decide
private lemma pc_365b : (List.range' 36550 50).countP isPrimeB = 7 := by decide
private lemma pc_366a : (List.range' 36600 50).countP isPrimeB = 4 := by decide
private lemma pc_366b : (List.range' 36650 50).countP isPrimeB = 6 := by decide
private lemma pc_367a : (List.range' 36700 50).countP isPrimeB = 5 := by decide
private lemma pc_367b : (List.range' 36750 50).countP isPrimeB = 7 := by decide
private lemma pc_368a : (List.range' 36800 50).countP isPrimeB = 4 := by decide
private lemma pc_368b : (List.range' 36850 50).countP isPrimeB = 5 := by decide
private lemma pc_369a : (List.range' 36900 50).countP isPrimeB = 8 := by decide
private lemma pc_369b : (List.range' 36950 50).countP isPrimeB = 3 := by decide
private lemma pc_370a : (List.range' 37000 50).countP isPrimeB = 6 := by decide
private lemma pc_370b : (List.range' 37050 50).countP isPrimeB = 4 := by decide
private lemma pc_371a : (List.range' 37100 50).countP isPrimeB = 3 := by decide
private lemma pc_371b : (List.range' 37150 50).countP isPrimeB = 5 := by decide
private lemma pc_372a : (List.range' 37200 50).countP isPrimeB = 4 := by decide
private lemma pc_372b : (List.range' 37250 50).countP isPrimeB = 3 := by decide
private lemma pc_373a : (List.range' 37300 50).countP isPrimeB = 6 := by decide
private lemma pc_373b : (List.range' 37350 50).countP isPrimeB = 6 := by decide
private lemma pc_374a : (List.range' 37400 50).countP isPrimeB = 4 := by decide
private lemma pc_374b : (List.range' 37450 50).countP isPrimeB = 4 := by decide
private lemma pc_375a : (List.range' 37500 50).countP isPrimeB = 8 := by decide
private lemma pc_375b : (List.range' 37550 50).countP isPrimeB = 7 := by decide
private lemma pc_376a : (List.range' 37600 50).countP isPrimeB = 5 := by decide
private lemma pc_376b : (List.range' 37650 50).countP isPrimeB = 5 := by decide
private lemma pc_377a : (List.range' 37700 50).countP isPrimeB = 2 := by decide
private lemma pc_377b : (List.range' 37750 50).countP isPrimeB = 3 := by decide
private lemma pc_378a : (List.range' 37800 50).countP isPrimeB = 4 := by decide
private lemma pc_378b : (List.range' 37850 50).countP isPrimeB = 6 := by decide
private lemma pc_379a : (List.range' 37900 50).countP isPrimeB = 1 := by decide
private lemma pc_379b : (List.range' 37950 50).countP isPrimeB = 8 := by decide
private lemma pc_380a : (List.range' 38000 50).countP isPrimeB = 3 := by decide
private lemma pc_380b : (List.range' 38050 50).countP isPrimeB = 3 := by decide
private lemma pc_381a : (List.range' 38100 50).countP isPrimeB = 3 := by decide
private lemma pc_381b : (List.range' 38150 50).countP isPrimeB = 6 := by decide
private lemma pc_382a : (List.range' 38200 50).countP isPrimeB = 5 := by decide
private lemma pc_382b : (List.range' 38250 50).countP isPrimeB = 5 := by decide
private lemma pc_383a : (List.range' 38300 50).countP isPrimeB = 6 := by decide
private lemma pc_383b : (List.range' 38350 50).countP isPrimeB = 4 := by decide
private lemma pc_384a : (List.range' 38400 50).countP isPrimeB = 3 := by decide
private lemma pc_384b : (List.range' 38450 50).countP isPrimeB = 3 := by decide
private lemma pc_385a : (List.range' 38500 50).countP isPrimeB = 2 := by decide
private lemma pc_385b : (List.range' 38550 50).countP isPrimeB = 5 := by decide
private lemma pc_386a : (List.range' 38600 50).countP isPrimeB = 5 := by decide
private lemma pc_386b : (List.range' 38650 50).countP isPrimeB = 7 := by decide
private lemma pc_387a : (List.range' 38700 50).countP isPrimeB = 8 := by decide
private lemma pc_387b : (List.range' 38750 50).countP isPrimeB = 3 := by decide
private lemma pc_388a : (List.range' 38800 50).countP isPrimeB = 4 := by decide
private lemma pc_388b : (List.range' 38850 50).countP isPrimeB = 5 := by decide
private lemma pc_389a : (List.range' 38900 50).countP isPrimeB = 5 := by decide
private lemma pc_389b : (List.range' 38950 50).countP isPrimeB = 5 := by decide
private lemma pc_390a : (List.range' 39000 50).countP isPrimeB = 5 := by decide
private lemma pc_390b : (List.range' 39050 50).countP isPrimeB = 3 := by decide
private lemma pc_391a : (List.range' 39100 50).countP isPrimeB = 6 := by decide
private lemma pc_391b : (List.range' 39150 50).countP isPrimeB = 6 := by decide
private lemma pc_392a : (List.range' 39200 50).countP isPrimeB = 7 := by decide
private lemma pc_392b : (List.range' 39250 50).countP isPrimeB = 2 := by decide
private lemma pc_393a : (List.range' 39300 50).countP isPrimeB = 6 := by decide
private lemma pc_393b : (List.range' 39350 50).countP isPrimeB = 6 := by decide
private lemma pc_394a : (List.range' 39400 50).countP isPrimeB = 4 := by decide
private lemma pc_394b : (List.range' 39450 50).countP isPrimeB = 3 := by decide
private lemma pc_395a : (List.range' 39500 50).countP isPrimeB = 5 := by decide
private lemma pc_395b : (List.range' 39550 50).countP isPrimeB = 4 := by decide
private lemma pc_396a : (List.range' 39600 50).countP isPrimeB = 4 := by decide
private lemma pc_396b : (List.range' 39650 50).countP isPrimeB = 4 := by decide
private lemma pc_397a : (List.range' 39700 50).countP isPrimeB = 6 := by decide
private lemma pc_397b : (List.range' 39750 50).countP isPrimeB = 5 := by decide
private lemma pc_398a : (List.range' 39800 50).countP isPrimeB = 6 := by decide
private lemma pc_398b : (List.range' 39850 50).countP isPrimeB = 6 := by decide
private lemma pc_399a : (List.range' 39900 50).countP isPrimeB = 3 := by decide
private lemma pc_399b : (List.range' 39950 50).countP isPrimeB = 5 := by decide
private lemma pc_400a : (List.range' 40000 50).countP isPrimeB = 5 := by decide
private lemma pc_400b : (List.range' 40050 50).countP isPrimeB = 4 := by decide
private lemma pc_401a : (List.range' 40100 50).countP isPrimeB = 4 := by decide
private lemma pc_401b : (List.range' 40150 50).countP isPrimeB = 7 := by decide
private lemma pc_402a : (List.range' 40200 50).countP isPrimeB = 4 := by decide
private lemma pc_402b : (List.range' 40250 50).countP isPrimeB = 4 := by decide
private lemma pc_403a : (List.range' 40300 50).countP isPrimeB = 1 := by decide
private lemma pc_403b : (List.range' 40350 50).countP isPrimeB = 4 := by decide
private lemma pc_404a : (List.range' 40400 50).countP isPrimeB = 4 := by decide
private lemma pc_404b : (List.range' 40450 50).countP isPrimeB = 6 := by decide
private lemma pc_405a : (List.range' 40500 50).countP isPrimeB = 5 := by decide
private lemma pc_405b : (List.range' 40550 50).countP isPrimeB = 5 := by decide
private lemma pc_406a : (List.range' 40600 50).countP isPrimeB = 4 := by decide
private lemma pc_406b : (List.range' 40650 50).countP isPrimeB = 3 := by decide
private lemma pc_407a : (List.range' 40700 50).countP isPrimeB = 2 := by decide
private lemma pc_407b : (List.range' 40750 50).countP isPrimeB = 5 := by decide
private lemma pc_408a : (List.range' 40800 50).countP isPrimeB = 8 := by decide
private lemma pc_408b : (List.range' 40850 50).countP isPrimeB = 5 := by decide
private lemma pc_409a : (List.range' 40900 50).countP isPrimeB = 5 := by decide
private lemma pc_409b : (List.range' 40950 50).countP isPrimeB = 3 := by decide
private lemma pc_410a : (List.range' 41000 50).countP isPrimeB = 5 := by decide
private lemma pc_410b : (List.range' 41050 50).countP isPrimeB = 4 := by decide
private lemma pc_411a : (List.range' 41100 50).countP isPrimeB = 6 := by decide
private lemma pc_411b : (List.range' 41150 50).countP isPrimeB = 5 := by decide
private lemma pc_412a : (List.range' 41200 50).countP isPrimeB = 8 := by decide
private lemma pc_412b : (List.range' 41250 50).countP isPrimeB = 5 := by decide
private lemma pc_413a : (List.range' 41300 50).countP isPrimeB = 2 := by decide
private lemma pc_413b : (List.range' 41350 50).countP isPrimeB = 6 := by decide
private lemma pc_414a : (List.range' 41400 50).countP isPrimeB = 3 := by decide
private lemma pc_414b : (List.range' 41450 50).countP isPrimeB = 4 := by decide
private lemma pc_415a : (List.range' 41500 50).countP isPrimeB = 7 := by decide
private lemma pc_415b : (List.range' 41550 50).countP isPrimeB = 3 := by decide
private lemma pc_416a : (List.range' 41600 50).countP isPrimeB = 8 := by decide
private lemma pc_416b : (List.range' 41650 50).countP isPrimeB = 5 := by decide
private lemma pc_417a : (List.range' 41700 50).countP isPrimeB = 3 := by decide
private lemma pc_417b : (List.range' 41750 50).countP isPrimeB = 4 := by decide
private lemma pc_418a : (List.range' 41800 50).countP isPrimeB = 5 := by decide
private lemma pc_418b : (List.range' 41850 50).countP isPrimeB = 6 := by decide
private lemma pc_419a : (List.range' 41900 50).countP isPrimeB = 5 := by decide
private lemma pc_419b : (List.range' 41950 50).countP isPrimeB = 7 := by decide
private lemma pc_420a : (List.range' 42000 50).countP isPrimeB = 5 := by decide
private lemma pc_420b : (List.range' 42050 50).countP isPrimeB = 5 := by decide
private lemma pc_421a : (List.range' 42100 50).countP isPrimeB = 3 := by decide
private lemma pc_421b : (List.range' 42150 50).countP isPrimeB = 7 := by decide
private lemma pc_422a : (List.range' 42200 50).countP isPrimeB = 5 := by decide
private lemma pc_422b : (List.range' 42250 50).countP isPrimeB = 5 := by decide
private lemma pc_423a : (List.range' 42300 50).countP isPrimeB = 5 := by decide
private lemma pc_423b : (List.range' 42350 50).countP isPrimeB = 5 := by decide
private lemma pc_424a : (List.range' 42400 50).countP isPrimeB = 6 := by decide
private lemma pc_424b : (List.range' 42450 50).countP isPrimeB = 9 := by decide
private lemma pc_425a : (List.range' 42500 50).countP isPrimeB = 2 := by decide
private lemma pc_425b : (List.range' 42550 50).countP isPrimeB = 5 := by decide
private lemma pc_426a : (List.range' 42600 50).countP isPrimeB = 4 := by decide
private lemma pc_426b : (List.range' 42650 50).countP isPrimeB = 5 := by decide
private lemma pc_427a : (List.range' 42700 50).countP isPrimeB = 7 := by decide
private lemma pc_427b : (List.range' 42750 50).countP isPrimeB = 6 := by decide
private lemma pc_428a : (List.range' 42800 50).countP isPrimeB = 4 := by decide
private lemma pc_428b : (List.range' 42850 50).countP isPrimeB = 4 := by decide
private lemma pc_429a : (List.range' 42900 50).countP isPrimeB = 5 := by decide
private lemma pc_429b : (List.range' 42950 50).countP isPrimeB = 5 := by decide
private lemma pc_430a : (List.range' 43000 50).countP isPrimeB = 5 := by decide
private lemma pc_430b : (List.range' 43050 50).countP isPrimeB = 4 := by decide
private lemma pc_431a : (List.range' 43100 50).countP isPrimeB = 3 := by decide
private lemma pc_431b : (List.range' 43150 50).countP isPrimeB = 4 := by decide
private lemma pc_432a : (List.range' 43200 50).countP isPrimeB = 4 := by decide
private lemma pc_432b : (List.range' 43250 50).countP isPrimeB = 4 := by decide
private lemma pc_433a : (List.range' 43300 50).countP isPrimeB = 4 := by decide
private lemma pc_433b : (List.range' 43350 50).countP isPrimeB = 3 := by decide
private lemma pc_434a : (List.range' 43400 50).countP isPrimeB = 4 := by decide
private lemma pc_434b : (List.range' 43450 50).countP isPrimeB = 5 := by decide
private lemma pc_435a : (List.range' 43500 50).countP isPrimeB = 3 := by decide
private lemma pc_435b : (List.range' 43550 50).countP isPrimeB = 5 := by decide
private lemma pc_436a : (List.range' 43600 50).countP isPrimeB = 6 := by decide
private lemma pc_436b : (List.range' 43650 50).countP isPrimeB = 4 := by decide
private lemma pc_437a : (List.range' 43700 50).countP isPrimeB = 3 := by decide
private lemma pc_437b : (List.range' 43750 50).countP isPrimeB = 8 := by decide
private lemma count_0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero Nat.Prime
private lemma count_50 : Nat.count Nat.Prime 50 = 15 := by rw [step_pc 0 50 15 pc_0a (by omega), count_0]
private lemma count_100 : Nat.count Nat.Prime 100 = 25 := by rw [step_pc 50 50 10 pc_0b (by omega), count_50]
private lemma count_150 : Nat.count Nat.Prime 150 = 35 := by rw [step_pc 100 50 10 pc_1a (by omega), count_100]
private lemma count_200 : Nat.count Nat.Prime 200 = 46 := by rw [step_pc 150 50 11 pc_1b (by omega), count_150]
private lemma count_250 : Nat.count Nat.Prime 250 = 53 := by rw [step_pc 200 50 7 pc_2a (by omega), count_200]
private lemma count_300 : Nat.count Nat.Prime 300 = 62 := by rw [step_pc 250 50 9 pc_2b (by omega), count_250]
private lemma count_350 : Nat.count Nat.Prime 350 = 70 := by rw [step_pc 300 50 8 pc_3a (by omega), count_300]
private lemma count_400 : Nat.count Nat.Prime 400 = 78 := by rw [step_pc 350 50 8 pc_3b (by omega), count_350]
private lemma count_450 : Nat.count Nat.Prime 450 = 87 := by rw [step_pc 400 50 9 pc_4a (by omega), count_400]
private lemma count_500 : Nat.count Nat.Prime 500 = 95 := by rw [step_pc 450 50 8 pc_4b (by omega), count_450]
private lemma count_550 : Nat.count Nat.Prime 550 = 101 := by rw [step_pc 500 50 6 pc_5a (by omega), count_500]
private lemma count_600 : Nat.count Nat.Prime 600 = 109 := by rw [step_pc 550 50 8 pc_5b (by omega), count_550]
private lemma count_650 : Nat.count Nat.Prime 650 = 118 := by rw [step_pc 600 50 9 pc_6a (by omega), count_600]
private lemma count_700 : Nat.count Nat.Prime 700 = 125 := by rw [step_pc 650 50 7 pc_6b (by omega), count_650]
private lemma count_750 : Nat.count Nat.Prime 750 = 132 := by rw [step_pc 700 50 7 pc_7a (by omega), count_700]
private lemma count_800 : Nat.count Nat.Prime 800 = 139 := by rw [step_pc 750 50 7 pc_7b (by omega), count_750]
private lemma count_850 : Nat.count Nat.Prime 850 = 146 := by rw [step_pc 800 50 7 pc_8a (by omega), count_800]
private lemma count_900 : Nat.count Nat.Prime 900 = 154 := by rw [step_pc 850 50 8 pc_8b (by omega), count_850]
private lemma count_950 : Nat.count Nat.Prime 950 = 161 := by rw [step_pc 900 50 7 pc_9a (by omega), count_900]
private lemma count_1000 : Nat.count Nat.Prime 1000 = 168 := by rw [step_pc 950 50 7 pc_9b (by omega), count_950]
private lemma count_1050 : Nat.count Nat.Prime 1050 = 176 := by rw [step_pc 1000 50 8 pc_10a (by omega), count_1000]
private lemma count_1100 : Nat.count Nat.Prime 1100 = 184 := by rw [step_pc 1050 50 8 pc_10b (by omega), count_1050]
private lemma count_1150 : Nat.count Nat.Prime 1150 = 189 := by rw [step_pc 1100 50 5 pc_11a (by omega), count_1100]
private lemma count_1200 : Nat.count Nat.Prime 1200 = 196 := by rw [step_pc 1150 50 7 pc_11b (by omega), count_1150]
private lemma count_1250 : Nat.count Nat.Prime 1250 = 204 := by rw [step_pc 1200 50 8 pc_12a (by omega), count_1200]
private lemma count_1300 : Nat.count Nat.Prime 1300 = 211 := by rw [step_pc 1250 50 7 pc_12b (by omega), count_1250]
private lemma count_1350 : Nat.count Nat.Prime 1350 = 217 := by rw [step_pc 1300 50 6 pc_13a (by omega), count_1300]
private lemma count_1400 : Nat.count Nat.Prime 1400 = 222 := by rw [step_pc 1350 50 5 pc_13b (by omega), count_1350]
private lemma count_1450 : Nat.count Nat.Prime 1450 = 229 := by rw [step_pc 1400 50 7 pc_14a (by omega), count_1400]
private lemma count_1500 : Nat.count Nat.Prime 1500 = 239 := by rw [step_pc 1450 50 10 pc_14b (by omega), count_1450]
private lemma count_1550 : Nat.count Nat.Prime 1550 = 244 := by rw [step_pc 1500 50 5 pc_15a (by omega), count_1500]
private lemma count_1600 : Nat.count Nat.Prime 1600 = 251 := by rw [step_pc 1550 50 7 pc_15b (by omega), count_1550]
private lemma count_1650 : Nat.count Nat.Prime 1650 = 259 := by rw [step_pc 1600 50 8 pc_16a (by omega), count_1600]
private lemma count_1700 : Nat.count Nat.Prime 1700 = 266 := by rw [step_pc 1650 50 7 pc_16b (by omega), count_1650]
private lemma count_1750 : Nat.count Nat.Prime 1750 = 272 := by rw [step_pc 1700 50 6 pc_17a (by omega), count_1700]
private lemma count_1800 : Nat.count Nat.Prime 1800 = 278 := by rw [step_pc 1750 50 6 pc_17b (by omega), count_1750]
private lemma count_1850 : Nat.count Nat.Prime 1850 = 283 := by rw [step_pc 1800 50 5 pc_18a (by omega), count_1800]
private lemma count_1900 : Nat.count Nat.Prime 1900 = 290 := by rw [step_pc 1850 50 7 pc_18b (by omega), count_1850]
private lemma count_1950 : Nat.count Nat.Prime 1950 = 296 := by rw [step_pc 1900 50 6 pc_19a (by omega), count_1900]
private lemma count_2000 : Nat.count Nat.Prime 2000 = 303 := by rw [step_pc 1950 50 7 pc_19b (by omega), count_1950]
private lemma count_2050 : Nat.count Nat.Prime 2050 = 309 := by rw [step_pc 2000 50 6 pc_20a (by omega), count_2000]
private lemma count_2100 : Nat.count Nat.Prime 2100 = 317 := by rw [step_pc 2050 50 8 pc_20b (by omega), count_2050]
private lemma count_2150 : Nat.count Nat.Prime 2150 = 324 := by rw [step_pc 2100 50 7 pc_21a (by omega), count_2100]
private lemma count_2200 : Nat.count Nat.Prime 2200 = 327 := by rw [step_pc 2150 50 3 pc_21b (by omega), count_2150]
private lemma count_2250 : Nat.count Nat.Prime 2250 = 334 := by rw [step_pc 2200 50 7 pc_22a (by omega), count_2200]
private lemma count_2300 : Nat.count Nat.Prime 2300 = 342 := by rw [step_pc 2250 50 8 pc_22b (by omega), count_2250]
private lemma count_2350 : Nat.count Nat.Prime 2350 = 348 := by rw [step_pc 2300 50 6 pc_23a (by omega), count_2300]
private lemma count_2400 : Nat.count Nat.Prime 2400 = 357 := by rw [step_pc 2350 50 9 pc_23b (by omega), count_2350]
private lemma count_2450 : Nat.count Nat.Prime 2450 = 363 := by rw [step_pc 2400 50 6 pc_24a (by omega), count_2400]
private lemma count_2500 : Nat.count Nat.Prime 2500 = 367 := by rw [step_pc 2450 50 4 pc_24b (by omega), count_2450]
private lemma count_2550 : Nat.count Nat.Prime 2550 = 373 := by rw [step_pc 2500 50 6 pc_25a (by omega), count_2500]
private lemma count_2600 : Nat.count Nat.Prime 2600 = 378 := by rw [step_pc 2550 50 5 pc_25b (by omega), count_2550]
private lemma count_2650 : Nat.count Nat.Prime 2650 = 383 := by rw [step_pc 2600 50 5 pc_26a (by omega), count_2600]
private lemma count_2700 : Nat.count Nat.Prime 2700 = 393 := by rw [step_pc 2650 50 10 pc_26b (by omega), count_2650]
private lemma count_2750 : Nat.count Nat.Prime 2750 = 401 := by rw [step_pc 2700 50 8 pc_27a (by omega), count_2700]
private lemma count_2800 : Nat.count Nat.Prime 2800 = 407 := by rw [step_pc 2750 50 6 pc_27b (by omega), count_2750]
private lemma count_2850 : Nat.count Nat.Prime 2850 = 413 := by rw [step_pc 2800 50 6 pc_28a (by omega), count_2800]
private lemma count_2900 : Nat.count Nat.Prime 2900 = 419 := by rw [step_pc 2850 50 6 pc_28b (by omega), count_2850]
private lemma count_2950 : Nat.count Nat.Prime 2950 = 424 := by rw [step_pc 2900 50 5 pc_29a (by omega), count_2900]
private lemma count_3000 : Nat.count Nat.Prime 3000 = 430 := by rw [step_pc 2950 50 6 pc_29b (by omega), count_2950]
private lemma count_3050 : Nat.count Nat.Prime 3050 = 437 := by rw [step_pc 3000 50 7 pc_30a (by omega), count_3000]
private lemma count_3100 : Nat.count Nat.Prime 3100 = 442 := by rw [step_pc 3050 50 5 pc_30b (by omega), count_3050]
private lemma count_3150 : Nat.count Nat.Prime 3150 = 446 := by rw [step_pc 3100 50 4 pc_31a (by omega), count_3100]
private lemma count_3200 : Nat.count Nat.Prime 3200 = 452 := by rw [step_pc 3150 50 6 pc_31b (by omega), count_3150]
private lemma count_3250 : Nat.count Nat.Prime 3250 = 457 := by rw [step_pc 3200 50 5 pc_32a (by omega), count_3200]
private lemma count_3300 : Nat.count Nat.Prime 3300 = 463 := by rw [step_pc 3250 50 6 pc_32b (by omega), count_3250]
private lemma count_3350 : Nat.count Nat.Prime 3350 = 472 := by rw [step_pc 3300 50 9 pc_33a (by omega), count_3300]
private lemma count_3400 : Nat.count Nat.Prime 3400 = 478 := by rw [step_pc 3350 50 6 pc_33b (by omega), count_3350]
private lemma count_3450 : Nat.count Nat.Prime 3450 = 482 := by rw [step_pc 3400 50 4 pc_34a (by omega), count_3400]
private lemma count_3500 : Nat.count Nat.Prime 3500 = 489 := by rw [step_pc 3450 50 7 pc_34b (by omega), count_3450]
private lemma count_3550 : Nat.count Nat.Prime 3550 = 497 := by rw [step_pc 3500 50 8 pc_35a (by omega), count_3500]
private lemma count_3600 : Nat.count Nat.Prime 3600 = 503 := by rw [step_pc 3550 50 6 pc_35b (by omega), count_3550]
private lemma count_3650 : Nat.count Nat.Prime 3650 = 510 := by rw [step_pc 3600 50 7 pc_36a (by omega), count_3600]
private lemma count_3700 : Nat.count Nat.Prime 3700 = 516 := by rw [step_pc 3650 50 6 pc_36b (by omega), count_3650]
private lemma count_3750 : Nat.count Nat.Prime 3750 = 522 := by rw [step_pc 3700 50 6 pc_37a (by omega), count_3700]
private lemma count_3800 : Nat.count Nat.Prime 3800 = 528 := by rw [step_pc 3750 50 6 pc_37b (by omega), count_3750]
private lemma count_3850 : Nat.count Nat.Prime 3850 = 533 := by rw [step_pc 3800 50 5 pc_38a (by omega), count_3800]
private lemma count_3900 : Nat.count Nat.Prime 3900 = 539 := by rw [step_pc 3850 50 6 pc_38b (by omega), count_3850]
private lemma count_3950 : Nat.count Nat.Prime 3950 = 548 := by rw [step_pc 3900 50 9 pc_39a (by omega), count_3900]
private lemma count_4000 : Nat.count Nat.Prime 4000 = 550 := by rw [step_pc 3950 50 2 pc_39b (by omega), count_3950]
private lemma count_4050 : Nat.count Nat.Prime 4050 = 558 := by rw [step_pc 4000 50 8 pc_40a (by omega), count_4000]
private lemma count_4100 : Nat.count Nat.Prime 4100 = 565 := by rw [step_pc 4050 50 7 pc_40b (by omega), count_4050]
private lemma count_4150 : Nat.count Nat.Prime 4150 = 570 := by rw [step_pc 4100 50 5 pc_41a (by omega), count_4100]
private lemma count_4200 : Nat.count Nat.Prime 4200 = 574 := by rw [step_pc 4150 50 4 pc_41b (by omega), count_4150]
private lemma count_4250 : Nat.count Nat.Prime 4250 = 582 := by rw [step_pc 4200 50 8 pc_42a (by omega), count_4200]
private lemma count_4300 : Nat.count Nat.Prime 4300 = 590 := by rw [step_pc 4250 50 8 pc_42b (by omega), count_4250]
private lemma count_4350 : Nat.count Nat.Prime 4350 = 594 := by rw [step_pc 4300 50 4 pc_43a (by omega), count_4300]
private lemma count_4400 : Nat.count Nat.Prime 4400 = 599 := by rw [step_pc 4350 50 5 pc_43b (by omega), count_4350]
private lemma count_4450 : Nat.count Nat.Prime 4450 = 604 := by rw [step_pc 4400 50 5 pc_44a (by omega), count_4400]
private lemma count_4500 : Nat.count Nat.Prime 4500 = 610 := by rw [step_pc 4450 50 6 pc_44b (by omega), count_4450]
private lemma count_4550 : Nat.count Nat.Prime 4550 = 617 := by rw [step_pc 4500 50 7 pc_45a (by omega), count_4500]
private lemma count_4600 : Nat.count Nat.Prime 4600 = 622 := by rw [step_pc 4550 50 5 pc_45b (by omega), count_4550]
private lemma count_4650 : Nat.count Nat.Prime 4650 = 628 := by rw [step_pc 4600 50 6 pc_46a (by omega), count_4600]
private lemma count_4700 : Nat.count Nat.Prime 4700 = 634 := by rw [step_pc 4650 50 6 pc_46b (by omega), count_4650]
private lemma count_4750 : Nat.count Nat.Prime 4750 = 639 := by rw [step_pc 4700 50 5 pc_47a (by omega), count_4700]
private lemma count_4800 : Nat.count Nat.Prime 4800 = 646 := by rw [step_pc 4750 50 7 pc_47b (by omega), count_4750]
private lemma count_4850 : Nat.count Nat.Prime 4850 = 650 := by rw [step_pc 4800 50 4 pc_48a (by omega), count_4800]
private lemma count_4900 : Nat.count Nat.Prime 4900 = 654 := by rw [step_pc 4850 50 4 pc_48b (by omega), count_4850]
private lemma count_4950 : Nat.count Nat.Prime 4950 = 661 := by rw [step_pc 4900 50 7 pc_49a (by omega), count_4900]
private lemma count_5000 : Nat.count Nat.Prime 5000 = 669 := by rw [step_pc 4950 50 8 pc_49b (by omega), count_4950]
private lemma count_5050 : Nat.count Nat.Prime 5050 = 675 := by rw [step_pc 5000 50 6 pc_50a (by omega), count_5000]
private lemma count_5100 : Nat.count Nat.Prime 5100 = 681 := by rw [step_pc 5050 50 6 pc_50b (by omega), count_5050]
private lemma count_5150 : Nat.count Nat.Prime 5150 = 686 := by rw [step_pc 5100 50 5 pc_51a (by omega), count_5100]
private lemma count_5200 : Nat.count Nat.Prime 5200 = 692 := by rw [step_pc 5150 50 6 pc_51b (by omega), count_5150]
private lemma count_5250 : Nat.count Nat.Prime 5250 = 697 := by rw [step_pc 5200 50 5 pc_52a (by omega), count_5200]
private lemma count_5300 : Nat.count Nat.Prime 5300 = 702 := by rw [step_pc 5250 50 5 pc_52b (by omega), count_5250]
private lemma count_5350 : Nat.count Nat.Prime 5350 = 707 := by rw [step_pc 5300 50 5 pc_53a (by omega), count_5300]
private lemma count_5400 : Nat.count Nat.Prime 5400 = 712 := by rw [step_pc 5350 50 5 pc_53b (by omega), count_5350]
private lemma count_5450 : Nat.count Nat.Prime 5450 = 721 := by rw [step_pc 5400 50 9 pc_54a (by omega), count_5400]
private lemma count_5500 : Nat.count Nat.Prime 5500 = 725 := by rw [step_pc 5450 50 4 pc_54b (by omega), count_5450]
private lemma count_5550 : Nat.count Nat.Prime 5550 = 732 := by rw [step_pc 5500 50 7 pc_55a (by omega), count_5500]
private lemma count_5600 : Nat.count Nat.Prime 5600 = 738 := by rw [step_pc 5550 50 6 pc_55b (by omega), count_5550]
private lemma count_5650 : Nat.count Nat.Prime 5650 = 742 := by rw [step_pc 5600 50 4 pc_56a (by omega), count_5600]
private lemma count_5700 : Nat.count Nat.Prime 5700 = 750 := by rw [step_pc 5650 50 8 pc_56b (by omega), count_5650]
private lemma count_5750 : Nat.count Nat.Prime 5750 = 757 := by rw [step_pc 5700 50 7 pc_57a (by omega), count_5700]
private lemma count_5800 : Nat.count Nat.Prime 5800 = 760 := by rw [step_pc 5750 50 3 pc_57b (by omega), count_5750]
private lemma count_5850 : Nat.count Nat.Prime 5850 = 768 := by rw [step_pc 5800 50 8 pc_58a (by omega), count_5800]
private lemma count_5900 : Nat.count Nat.Prime 5900 = 776 := by rw [step_pc 5850 50 8 pc_58b (by omega), count_5850]
private lemma count_5950 : Nat.count Nat.Prime 5950 = 780 := by rw [step_pc 5900 50 4 pc_59a (by omega), count_5900]
private lemma count_6000 : Nat.count Nat.Prime 6000 = 783 := by rw [step_pc 5950 50 3 pc_59b (by omega), count_5950]
private lemma count_6050 : Nat.count Nat.Prime 6050 = 789 := by rw [step_pc 6000 50 6 pc_60a (by omega), count_6000]
private lemma count_6100 : Nat.count Nat.Prime 6100 = 795 := by rw [step_pc 6050 50 6 pc_60b (by omega), count_6050]
private lemma count_6150 : Nat.count Nat.Prime 6150 = 801 := by rw [step_pc 6100 50 6 pc_61a (by omega), count_6100]
private lemma count_6200 : Nat.count Nat.Prime 6200 = 806 := by rw [step_pc 6150 50 5 pc_61b (by omega), count_6150]
private lemma count_6250 : Nat.count Nat.Prime 6250 = 812 := by rw [step_pc 6200 50 6 pc_62a (by omega), count_6200]
private lemma count_6300 : Nat.count Nat.Prime 6300 = 819 := by rw [step_pc 6250 50 7 pc_62b (by omega), count_6250]
private lemma count_6350 : Nat.count Nat.Prime 6350 = 826 := by rw [step_pc 6300 50 7 pc_63a (by omega), count_6300]
private lemma count_6400 : Nat.count Nat.Prime 6400 = 834 := by rw [step_pc 6350 50 8 pc_63b (by omega), count_6350]
private lemma count_6450 : Nat.count Nat.Prime 6450 = 837 := by rw [step_pc 6400 50 3 pc_64a (by omega), count_6400]
private lemma count_6500 : Nat.count Nat.Prime 6500 = 842 := by rw [step_pc 6450 50 5 pc_64b (by omega), count_6450]
private lemma count_6550 : Nat.count Nat.Prime 6550 = 845 := by rw [step_pc 6500 50 3 pc_65a (by omega), count_6500]
private lemma count_6600 : Nat.count Nat.Prime 6600 = 853 := by rw [step_pc 6550 50 8 pc_65b (by omega), count_6550]
private lemma count_6650 : Nat.count Nat.Prime 6650 = 856 := by rw [step_pc 6600 50 3 pc_66a (by omega), count_6600]
private lemma count_6700 : Nat.count Nat.Prime 6700 = 863 := by rw [step_pc 6650 50 7 pc_66b (by omega), count_6650]
private lemma count_6750 : Nat.count Nat.Prime 6750 = 869 := by rw [step_pc 6700 50 6 pc_67a (by omega), count_6700]
private lemma count_6800 : Nat.count Nat.Prime 6800 = 875 := by rw [step_pc 6750 50 6 pc_67b (by omega), count_6750]
private lemma count_6850 : Nat.count Nat.Prime 6850 = 881 := by rw [step_pc 6800 50 6 pc_68a (by omega), count_6800]
private lemma count_6900 : Nat.count Nat.Prime 6900 = 887 := by rw [step_pc 6850 50 6 pc_68b (by omega), count_6850]
private lemma count_6950 : Nat.count Nat.Prime 6950 = 892 := by rw [step_pc 6900 50 5 pc_69a (by omega), count_6900]
private lemma count_7000 : Nat.count Nat.Prime 7000 = 900 := by rw [step_pc 6950 50 8 pc_69b (by omega), count_6950]
private lemma count_7050 : Nat.count Nat.Prime 7050 = 906 := by rw [step_pc 7000 50 6 pc_70a (by omega), count_7000]
private lemma count_7100 : Nat.count Nat.Prime 7100 = 909 := by rw [step_pc 7050 50 3 pc_70b (by omega), count_7050]
private lemma count_7150 : Nat.count Nat.Prime 7150 = 914 := by rw [step_pc 7100 50 5 pc_71a (by omega), count_7100]
private lemma count_7200 : Nat.count Nat.Prime 7200 = 919 := by rw [step_pc 7150 50 5 pc_71b (by omega), count_7150]
private lemma count_7250 : Nat.count Nat.Prime 7250 = 927 := by rw [step_pc 7200 50 8 pc_72a (by omega), count_7200]
private lemma count_7300 : Nat.count Nat.Prime 7300 = 930 := by rw [step_pc 7250 50 3 pc_72b (by omega), count_7250]
private lemma count_7350 : Nat.count Nat.Prime 7350 = 936 := by rw [step_pc 7300 50 6 pc_73a (by omega), count_7300]
private lemma count_7400 : Nat.count Nat.Prime 7400 = 939 := by rw [step_pc 7350 50 3 pc_73b (by omega), count_7350]
private lemma count_7450 : Nat.count Nat.Prime 7450 = 942 := by rw [step_pc 7400 50 3 pc_74a (by omega), count_7400]
private lemma count_7500 : Nat.count Nat.Prime 7500 = 950 := by rw [step_pc 7450 50 8 pc_74b (by omega), count_7450]
private lemma count_7550 : Nat.count Nat.Prime 7550 = 958 := by rw [step_pc 7500 50 8 pc_75a (by omega), count_7500]
private lemma count_7600 : Nat.count Nat.Prime 7600 = 965 := by rw [step_pc 7550 50 7 pc_75b (by omega), count_7550]
private lemma count_7650 : Nat.count Nat.Prime 7650 = 971 := by rw [step_pc 7600 50 6 pc_76a (by omega), count_7600]
private lemma count_7700 : Nat.count Nat.Prime 7700 = 977 := by rw [step_pc 7650 50 6 pc_76b (by omega), count_7650]
private lemma count_7750 : Nat.count Nat.Prime 7750 = 982 := by rw [step_pc 7700 50 5 pc_77a (by omega), count_7700]
private lemma count_7800 : Nat.count Nat.Prime 7800 = 987 := by rw [step_pc 7750 50 5 pc_77b (by omega), count_7750]
private lemma count_7850 : Nat.count Nat.Prime 7850 = 991 := by rw [step_pc 7800 50 4 pc_78a (by omega), count_7800]
private lemma count_7900 : Nat.count Nat.Prime 7900 = 997 := by rw [step_pc 7850 50 6 pc_78b (by omega), count_7850]
private lemma count_7950 : Nat.count Nat.Prime 7950 = 1004 := by rw [step_pc 7900 50 7 pc_79a (by omega), count_7900]
private lemma count_8000 : Nat.count Nat.Prime 8000 = 1007 := by rw [step_pc 7950 50 3 pc_79b (by omega), count_7950]
private lemma count_8050 : Nat.count Nat.Prime 8050 = 1011 := by rw [step_pc 8000 50 4 pc_80a (by omega), count_8000]
private lemma count_8100 : Nat.count Nat.Prime 8100 = 1018 := by rw [step_pc 8050 50 7 pc_80b (by omega), count_8050]
private lemma count_8150 : Nat.count Nat.Prime 8150 = 1023 := by rw [step_pc 8100 50 5 pc_81a (by omega), count_8100]
private lemma count_8200 : Nat.count Nat.Prime 8200 = 1028 := by rw [step_pc 8150 50 5 pc_81b (by omega), count_8150]
private lemma count_8250 : Nat.count Nat.Prime 8250 = 1035 := by rw [step_pc 8200 50 7 pc_82a (by omega), count_8200]
private lemma count_8300 : Nat.count Nat.Prime 8300 = 1042 := by rw [step_pc 8250 50 7 pc_82b (by omega), count_8250]
private lemma count_8350 : Nat.count Nat.Prime 8350 = 1045 := by rw [step_pc 8300 50 3 pc_83a (by omega), count_8300]
private lemma count_8400 : Nat.count Nat.Prime 8400 = 1051 := by rw [step_pc 8350 50 6 pc_83b (by omega), count_8350]
private lemma count_8450 : Nat.count Nat.Prime 8450 = 1057 := by rw [step_pc 8400 50 6 pc_84a (by omega), count_8400]
private lemma count_8500 : Nat.count Nat.Prime 8500 = 1059 := by rw [step_pc 8450 50 2 pc_84b (by omega), count_8450]
private lemma count_8550 : Nat.count Nat.Prime 8550 = 1066 := by rw [step_pc 8500 50 7 pc_85a (by omega), count_8500]
private lemma count_8600 : Nat.count Nat.Prime 8600 = 1071 := by rw [step_pc 8550 50 5 pc_85b (by omega), count_8550]
private lemma count_8650 : Nat.count Nat.Prime 8650 = 1077 := by rw [step_pc 8600 50 6 pc_86a (by omega), count_8600]
private lemma count_8700 : Nat.count Nat.Prime 8700 = 1084 := by rw [step_pc 8650 50 7 pc_86b (by omega), count_8650]
private lemma count_8750 : Nat.count Nat.Prime 8750 = 1091 := by rw [step_pc 8700 50 7 pc_87a (by omega), count_8700]
private lemma count_8800 : Nat.count Nat.Prime 8800 = 1095 := by rw [step_pc 8750 50 4 pc_87b (by omega), count_8750]
private lemma count_8850 : Nat.count Nat.Prime 8850 = 1103 := by rw [step_pc 8800 50 8 pc_88a (by omega), count_8800]
private lemma count_8900 : Nat.count Nat.Prime 8900 = 1108 := by rw [step_pc 8850 50 5 pc_88b (by omega), count_8850]
private lemma count_8950 : Nat.count Nat.Prime 8950 = 1112 := by rw [step_pc 8900 50 4 pc_89a (by omega), count_8900]
private lemma count_9000 : Nat.count Nat.Prime 9000 = 1117 := by rw [step_pc 8950 50 5 pc_89b (by omega), count_8950]
private lemma count_9050 : Nat.count Nat.Prime 9050 = 1125 := by rw [step_pc 9000 50 8 pc_90a (by omega), count_9000]
private lemma count_9100 : Nat.count Nat.Prime 9100 = 1128 := by rw [step_pc 9050 50 3 pc_90b (by omega), count_9050]
private lemma count_9150 : Nat.count Nat.Prime 9150 = 1133 := by rw [step_pc 9100 50 5 pc_91a (by omega), count_9100]
private lemma count_9200 : Nat.count Nat.Prime 9200 = 1140 := by rw [step_pc 9150 50 7 pc_91b (by omega), count_9150]
private lemma count_9250 : Nat.count Nat.Prime 9250 = 1146 := by rw [step_pc 9200 50 6 pc_92a (by omega), count_9200]
private lemma count_9300 : Nat.count Nat.Prime 9300 = 1151 := by rw [step_pc 9250 50 5 pc_92b (by omega), count_9250]
private lemma count_9350 : Nat.count Nat.Prime 9350 = 1158 := by rw [step_pc 9300 50 7 pc_93a (by omega), count_9300]
private lemma count_9400 : Nat.count Nat.Prime 9400 = 1162 := by rw [step_pc 9350 50 4 pc_93b (by omega), count_9350]
private lemma count_9450 : Nat.count Nat.Prime 9450 = 1170 := by rw [step_pc 9400 50 8 pc_94a (by omega), count_9400]
private lemma count_9500 : Nat.count Nat.Prime 9500 = 1177 := by rw [step_pc 9450 50 7 pc_94b (by omega), count_9450]
private lemma count_9550 : Nat.count Nat.Prime 9550 = 1182 := by rw [step_pc 9500 50 5 pc_95a (by omega), count_9500]
private lemma count_9600 : Nat.count Nat.Prime 9600 = 1184 := by rw [step_pc 9550 50 2 pc_95b (by omega), count_9550]
private lemma count_9650 : Nat.count Nat.Prime 9650 = 1192 := by rw [step_pc 9600 50 8 pc_96a (by omega), count_9600]
private lemma count_9700 : Nat.count Nat.Prime 9700 = 1197 := by rw [step_pc 9650 50 5 pc_96b (by omega), count_9650]
private lemma count_9750 : Nat.count Nat.Prime 9750 = 1203 := by rw [step_pc 9700 50 6 pc_97a (by omega), count_9700]
private lemma count_9800 : Nat.count Nat.Prime 9800 = 1208 := by rw [step_pc 9750 50 5 pc_97b (by omega), count_9750]
private lemma count_9850 : Nat.count Nat.Prime 9850 = 1214 := by rw [step_pc 9800 50 6 pc_98a (by omega), count_9800]
private lemma count_9900 : Nat.count Nat.Prime 9900 = 1220 := by rw [step_pc 9850 50 6 pc_98b (by omega), count_9850]
private lemma count_9950 : Nat.count Nat.Prime 9950 = 1227 := by rw [step_pc 9900 50 7 pc_99a (by omega), count_9900]
private lemma count_10000 : Nat.count Nat.Prime 10000 = 1229 := by rw [step_pc 9950 50 2 pc_99b (by omega), count_9950]
private lemma count_10050 : Nat.count Nat.Prime 10050 = 1233 := by rw [step_pc 10000 50 4 pc_100a (by omega), count_10000]
private lemma count_10100 : Nat.count Nat.Prime 10100 = 1240 := by rw [step_pc 10050 50 7 pc_100b (by omega), count_10050]
private lemma count_10150 : Nat.count Nat.Prime 10150 = 1245 := by rw [step_pc 10100 50 5 pc_101a (by omega), count_10100]
private lemma count_10200 : Nat.count Nat.Prime 10200 = 1252 := by rw [step_pc 10150 50 7 pc_101b (by omega), count_10150]
private lemma count_10250 : Nat.count Nat.Prime 10250 = 1256 := by rw [step_pc 10200 50 4 pc_102a (by omega), count_10200]
private lemma count_10300 : Nat.count Nat.Prime 10300 = 1262 := by rw [step_pc 10250 50 6 pc_102b (by omega), count_10250]
private lemma count_10350 : Nat.count Nat.Prime 10350 = 1270 := by rw [step_pc 10300 50 8 pc_103a (by omega), count_10300]
private lemma count_10400 : Nat.count Nat.Prime 10400 = 1274 := by rw [step_pc 10350 50 4 pc_103b (by omega), count_10350]
private lemma count_10450 : Nat.count Nat.Prime 10450 = 1277 := by rw [step_pc 10400 50 3 pc_104a (by omega), count_10400]
private lemma count_10500 : Nat.count Nat.Prime 10500 = 1284 := by rw [step_pc 10450 50 7 pc_104b (by omega), count_10450]
private lemma count_10550 : Nat.count Nat.Prime 10550 = 1288 := by rw [step_pc 10500 50 4 pc_105a (by omega), count_10500]
private lemma count_10600 : Nat.count Nat.Prime 10600 = 1292 := by rw [step_pc 10550 50 4 pc_105b (by omega), count_10550]
private lemma count_10650 : Nat.count Nat.Prime 10650 = 1298 := by rw [step_pc 10600 50 6 pc_106a (by omega), count_10600]
private lemma count_10700 : Nat.count Nat.Prime 10700 = 1304 := by rw [step_pc 10650 50 6 pc_106b (by omega), count_10650]
private lemma count_10750 : Nat.count Nat.Prime 10750 = 1310 := by rw [step_pc 10700 50 6 pc_107a (by omega), count_10700]
private lemma count_10800 : Nat.count Nat.Prime 10800 = 1315 := by rw [step_pc 10750 50 5 pc_107b (by omega), count_10750]
private lemma count_10850 : Nat.count Nat.Prime 10850 = 1318 := by rw [step_pc 10800 50 3 pc_108a (by omega), count_10800]
private lemma count_10900 : Nat.count Nat.Prime 10900 = 1325 := by rw [step_pc 10850 50 7 pc_108b (by omega), count_10850]
private lemma count_10950 : Nat.count Nat.Prime 10950 = 1330 := by rw [step_pc 10900 50 5 pc_109a (by omega), count_10900]
private lemma count_11000 : Nat.count Nat.Prime 11000 = 1335 := by rw [step_pc 10950 50 5 pc_109b (by omega), count_10950]
private lemma count_11050 : Nat.count Nat.Prime 11050 = 1338 := by rw [step_pc 11000 50 3 pc_110a (by omega), count_11000]
private lemma count_11100 : Nat.count Nat.Prime 11100 = 1345 := by rw [step_pc 11050 50 7 pc_110b (by omega), count_11050]
private lemma count_11150 : Nat.count Nat.Prime 11150 = 1350 := by rw [step_pc 11100 50 5 pc_111a (by omega), count_11100]
private lemma count_11200 : Nat.count Nat.Prime 11200 = 1356 := by rw [step_pc 11150 50 6 pc_111b (by omega), count_11150]
private lemma count_11250 : Nat.count Nat.Prime 11250 = 1359 := by rw [step_pc 11200 50 3 pc_112a (by omega), count_11200]
private lemma count_11300 : Nat.count Nat.Prime 11300 = 1366 := by rw [step_pc 11250 50 7 pc_112b (by omega), count_11250]
private lemma count_11350 : Nat.count Nat.Prime 11350 = 1370 := by rw [step_pc 11300 50 4 pc_113a (by omega), count_11300]
private lemma count_11400 : Nat.count Nat.Prime 11400 = 1376 := by rw [step_pc 11350 50 6 pc_113b (by omega), count_11350]
private lemma count_11450 : Nat.count Nat.Prime 11450 = 1381 := by rw [step_pc 11400 50 5 pc_114a (by omega), count_11400]
private lemma count_11500 : Nat.count Nat.Prime 11500 = 1387 := by rw [step_pc 11450 50 6 pc_114b (by omega), count_11450]
private lemma count_11550 : Nat.count Nat.Prime 11550 = 1391 := by rw [step_pc 11500 50 4 pc_115a (by omega), count_11500]
private lemma count_11600 : Nat.count Nat.Prime 11600 = 1396 := by rw [step_pc 11550 50 5 pc_115b (by omega), count_11550]
private lemma count_11650 : Nat.count Nat.Prime 11650 = 1399 := by rw [step_pc 11600 50 3 pc_116a (by omega), count_11600]
private lemma count_11700 : Nat.count Nat.Prime 11700 = 1404 := by rw [step_pc 11650 50 5 pc_116b (by omega), count_11650]
private lemma count_11750 : Nat.count Nat.Prime 11750 = 1409 := by rw [step_pc 11700 50 5 pc_117a (by omega), count_11700]
private lemma count_11800 : Nat.count Nat.Prime 11800 = 1413 := by rw [step_pc 11750 50 4 pc_117b (by omega), count_11750]
private lemma count_11850 : Nat.count Nat.Prime 11850 = 1421 := by rw [step_pc 11800 50 8 pc_118a (by omega), count_11800]
private lemma count_11900 : Nat.count Nat.Prime 11900 = 1425 := by rw [step_pc 11850 50 4 pc_118b (by omega), count_11850]
private lemma count_11950 : Nat.count Nat.Prime 11950 = 1432 := by rw [step_pc 11900 50 7 pc_119a (by omega), count_11900]
private lemma count_12000 : Nat.count Nat.Prime 12000 = 1438 := by rw [step_pc 11950 50 6 pc_119b (by omega), count_11950]
private lemma count_12050 : Nat.count Nat.Prime 12050 = 1444 := by rw [step_pc 12000 50 6 pc_120a (by omega), count_12000]
private lemma count_12100 : Nat.count Nat.Prime 12100 = 1447 := by rw [step_pc 12050 50 3 pc_120b (by omega), count_12050]
private lemma count_12150 : Nat.count Nat.Prime 12150 = 1454 := by rw [step_pc 12100 50 7 pc_121a (by omega), count_12100]
private lemma count_12200 : Nat.count Nat.Prime 12200 = 1458 := by rw [step_pc 12150 50 4 pc_121b (by omega), count_12150]
private lemma count_12250 : Nat.count Nat.Prime 12250 = 1463 := by rw [step_pc 12200 50 5 pc_122a (by omega), count_12200]
private lemma count_12300 : Nat.count Nat.Prime 12300 = 1470 := by rw [step_pc 12250 50 7 pc_122b (by omega), count_12250]
private lemma count_12350 : Nat.count Nat.Prime 12350 = 1475 := by rw [step_pc 12300 50 5 pc_123a (by omega), count_12300]
private lemma count_12400 : Nat.count Nat.Prime 12400 = 1479 := by rw [step_pc 12350 50 4 pc_123b (by omega), count_12350]
private lemma count_12450 : Nat.count Nat.Prime 12450 = 1485 := by rw [step_pc 12400 50 6 pc_124a (by omega), count_12400]
private lemma count_12500 : Nat.count Nat.Prime 12500 = 1492 := by rw [step_pc 12450 50 7 pc_124b (by omega), count_12450]
private lemma count_12550 : Nat.count Nat.Prime 12550 = 1499 := by rw [step_pc 12500 50 7 pc_125a (by omega), count_12500]
private lemma count_12600 : Nat.count Nat.Prime 12600 = 1504 := by rw [step_pc 12550 50 5 pc_125b (by omega), count_12550]
private lemma count_12650 : Nat.count Nat.Prime 12650 = 1511 := by rw [step_pc 12600 50 7 pc_126a (by omega), count_12600]
private lemma count_12700 : Nat.count Nat.Prime 12700 = 1516 := by rw [step_pc 12650 50 5 pc_126b (by omega), count_12650]
private lemma count_12750 : Nat.count Nat.Prime 12750 = 1521 := by rw [step_pc 12700 50 5 pc_127a (by omega), count_12700]
private lemma count_12800 : Nat.count Nat.Prime 12800 = 1526 := by rw [step_pc 12750 50 5 pc_127b (by omega), count_12750]
private lemma count_12850 : Nat.count Nat.Prime 12850 = 1531 := by rw [step_pc 12800 50 5 pc_128a (by omega), count_12800]
private lemma count_12900 : Nat.count Nat.Prime 12900 = 1535 := by rw [step_pc 12850 50 4 pc_128b (by omega), count_12850]
private lemma count_12950 : Nat.count Nat.Prime 12950 = 1541 := by rw [step_pc 12900 50 6 pc_129a (by omega), count_12900]
private lemma count_13000 : Nat.count Nat.Prime 13000 = 1547 := by rw [step_pc 12950 50 6 pc_129b (by omega), count_12950]
private lemma count_13050 : Nat.count Nat.Prime 13050 = 1555 := by rw [step_pc 13000 50 8 pc_130a (by omega), count_13000]
private lemma count_13100 : Nat.count Nat.Prime 13100 = 1558 := by rw [step_pc 13050 50 3 pc_130b (by omega), count_13050]
private lemma count_13150 : Nat.count Nat.Prime 13150 = 1563 := by rw [step_pc 13100 50 5 pc_131a (by omega), count_13100]
private lemma count_13200 : Nat.count Nat.Prime 13200 = 1570 := by rw [step_pc 13150 50 7 pc_131b (by omega), count_13150]
private lemma count_13250 : Nat.count Nat.Prime 13250 = 1575 := by rw [step_pc 13200 50 5 pc_132a (by omega), count_13200]
private lemma count_13300 : Nat.count Nat.Prime 13300 = 1579 := by rw [step_pc 13250 50 4 pc_132b (by omega), count_13250]
private lemma count_13350 : Nat.count Nat.Prime 13350 = 1585 := by rw [step_pc 13300 50 6 pc_133a (by omega), count_13300]
private lemma count_13400 : Nat.count Nat.Prime 13400 = 1589 := by rw [step_pc 13350 50 4 pc_133b (by omega), count_13350]
private lemma count_13450 : Nat.count Nat.Prime 13450 = 1593 := by rw [step_pc 13400 50 4 pc_134a (by omega), count_13400]
private lemma count_13500 : Nat.count Nat.Prime 13500 = 1600 := by rw [step_pc 13450 50 7 pc_134b (by omega), count_13450]
private lemma count_13550 : Nat.count Nat.Prime 13550 = 1603 := by rw [step_pc 13500 50 3 pc_135a (by omega), count_13500]
private lemma count_13600 : Nat.count Nat.Prime 13600 = 1608 := by rw [step_pc 13550 50 5 pc_135b (by omega), count_13550]
private lemma count_13650 : Nat.count Nat.Prime 13650 = 1613 := by rw [step_pc 13600 50 5 pc_136a (by omega), count_13600]
private lemma count_13700 : Nat.count Nat.Prime 13700 = 1620 := by rw [step_pc 13650 50 7 pc_136b (by omega), count_13650]
private lemma count_13750 : Nat.count Nat.Prime 13750 = 1625 := by rw [step_pc 13700 50 5 pc_137a (by omega), count_13700]
private lemma count_13800 : Nat.count Nat.Prime 13800 = 1632 := by rw [step_pc 13750 50 7 pc_137b (by omega), count_13750]
private lemma count_13850 : Nat.count Nat.Prime 13850 = 1636 := by rw [step_pc 13800 50 4 pc_138a (by omega), count_13800]
private lemma count_13900 : Nat.count Nat.Prime 13900 = 1641 := by rw [step_pc 13850 50 5 pc_138b (by omega), count_13850]
private lemma count_13950 : Nat.count Nat.Prime 13950 = 1648 := by rw [step_pc 13900 50 7 pc_139a (by omega), count_13900]
private lemma count_14000 : Nat.count Nat.Prime 14000 = 1652 := by rw [step_pc 13950 50 4 pc_139b (by omega), count_13950]
private lemma count_14050 : Nat.count Nat.Prime 14050 = 1656 := by rw [step_pc 14000 50 4 pc_140a (by omega), count_14000]
private lemma count_14100 : Nat.count Nat.Prime 14100 = 1662 := by rw [step_pc 14050 50 6 pc_140b (by omega), count_14050]
private lemma count_14150 : Nat.count Nat.Prime 14150 = 1665 := by rw [step_pc 14100 50 3 pc_141a (by omega), count_14100]
private lemma count_14200 : Nat.count Nat.Prime 14200 = 1670 := by rw [step_pc 14150 50 5 pc_141b (by omega), count_14150]
private lemma count_14250 : Nat.count Nat.Prime 14250 = 1674 := by rw [step_pc 14200 50 4 pc_142a (by omega), count_14200]
private lemma count_14300 : Nat.count Nat.Prime 14300 = 1677 := by rw [step_pc 14250 50 3 pc_142b (by omega), count_14250]
private lemma count_14350 : Nat.count Nat.Prime 14350 = 1683 := by rw [step_pc 14300 50 6 pc_143a (by omega), count_14300]
private lemma count_14400 : Nat.count Nat.Prime 14400 = 1686 := by rw [step_pc 14350 50 3 pc_143b (by omega), count_14350]
private lemma count_14450 : Nat.count Nat.Prime 14450 = 1695 := by rw [step_pc 14400 50 9 pc_144a (by omega), count_14400]
private lemma count_14500 : Nat.count Nat.Prime 14500 = 1698 := by rw [step_pc 14450 50 3 pc_144b (by omega), count_14450]
private lemma count_14550 : Nat.count Nat.Prime 14550 = 1704 := by rw [step_pc 14500 50 6 pc_145a (by omega), count_14500]
private lemma count_14600 : Nat.count Nat.Prime 14600 = 1710 := by rw [step_pc 14550 50 6 pc_145b (by omega), count_14550]
private lemma count_14650 : Nat.count Nat.Prime 14650 = 1715 := by rw [step_pc 14600 50 5 pc_146a (by omega), count_14600]
private lemma count_14700 : Nat.count Nat.Prime 14700 = 1720 := by rw [step_pc 14650 50 5 pc_146b (by omega), count_14650]
private lemma count_14750 : Nat.count Nat.Prime 14750 = 1727 := by rw [step_pc 14700 50 7 pc_147a (by omega), count_14700]
private lemma count_14800 : Nat.count Nat.Prime 14800 = 1734 := by rw [step_pc 14750 50 7 pc_147b (by omega), count_14750]
private lemma count_14850 : Nat.count Nat.Prime 14850 = 1739 := by rw [step_pc 14800 50 5 pc_148a (by omega), count_14800]
private lemma count_14900 : Nat.count Nat.Prime 14900 = 1746 := by rw [step_pc 14850 50 7 pc_148b (by omega), count_14850]
private lemma count_14950 : Nat.count Nat.Prime 14950 = 1750 := by rw [step_pc 14900 50 4 pc_149a (by omega), count_14900]
private lemma count_15000 : Nat.count Nat.Prime 15000 = 1754 := by rw [step_pc 14950 50 4 pc_149b (by omega), count_14950]
private lemma count_15050 : Nat.count Nat.Prime 15050 = 1757 := by rw [step_pc 15000 50 3 pc_150a (by omega), count_15000]
private lemma count_15100 : Nat.count Nat.Prime 15100 = 1763 := by rw [step_pc 15050 50 6 pc_150b (by omega), count_15050]
private lemma count_15150 : Nat.count Nat.Prime 15150 = 1770 := by rw [step_pc 15100 50 7 pc_151a (by omega), count_15100]
private lemma count_15200 : Nat.count Nat.Prime 15200 = 1775 := by rw [step_pc 15150 50 5 pc_151b (by omega), count_15150]
private lemma count_15250 : Nat.count Nat.Prime 15250 = 1779 := by rw [step_pc 15200 50 4 pc_152a (by omega), count_15200]
private lemma count_15300 : Nat.count Nat.Prime 15300 = 1787 := by rw [step_pc 15250 50 8 pc_152b (by omega), count_15250]
private lemma count_15350 : Nat.count Nat.Prime 15350 = 1793 := by rw [step_pc 15300 50 6 pc_153a (by omega), count_15300]
private lemma count_15400 : Nat.count Nat.Prime 15400 = 1799 := by rw [step_pc 15350 50 6 pc_153b (by omega), count_15350]
private lemma count_15450 : Nat.count Nat.Prime 15450 = 1804 := by rw [step_pc 15400 50 5 pc_154a (by omega), count_15400]
private lemma count_15500 : Nat.count Nat.Prime 15500 = 1810 := by rw [step_pc 15450 50 6 pc_154b (by omega), count_15450]
private lemma count_15550 : Nat.count Nat.Prime 15550 = 1813 := by rw [step_pc 15500 50 3 pc_155a (by omega), count_15500]
private lemma count_15600 : Nat.count Nat.Prime 15600 = 1818 := by rw [step_pc 15550 50 5 pc_155b (by omega), count_15550]
private lemma count_15650 : Nat.count Nat.Prime 15650 = 1826 := by rw [step_pc 15600 50 8 pc_156a (by omega), count_15600]
private lemma count_15700 : Nat.count Nat.Prime 15700 = 1831 := by rw [step_pc 15650 50 5 pc_156b (by omega), count_15650]
private lemma count_15750 : Nat.count Nat.Prime 15750 = 1837 := by rw [step_pc 15700 50 6 pc_157a (by omega), count_15700]
private lemma count_15800 : Nat.count Nat.Prime 15800 = 1843 := by rw [step_pc 15750 50 6 pc_157b (by omega), count_15750]
private lemma count_15850 : Nat.count Nat.Prime 15850 = 1847 := by rw [step_pc 15800 50 4 pc_158a (by omega), count_15800]
private lemma count_15900 : Nat.count Nat.Prime 15900 = 1852 := by rw [step_pc 15850 50 5 pc_158b (by omega), count_15850]
private lemma count_15950 : Nat.count Nat.Prime 15950 = 1858 := by rw [step_pc 15900 50 6 pc_159a (by omega), count_15900]
private lemma count_16000 : Nat.count Nat.Prime 16000 = 1862 := by rw [step_pc 15950 50 4 pc_159b (by omega), count_15950]
private lemma count_16050 : Nat.count Nat.Prime 16050 = 1865 := by rw [step_pc 16000 50 3 pc_160a (by omega), count_16000]
private lemma count_16100 : Nat.count Nat.Prime 16100 = 1874 := by rw [step_pc 16050 50 9 pc_160b (by omega), count_16050]
private lemma count_16150 : Nat.count Nat.Prime 16150 = 1879 := by rw [step_pc 16100 50 5 pc_161a (by omega), count_16100]
private lemma count_16200 : Nat.count Nat.Prime 16200 = 1883 := by rw [step_pc 16150 50 4 pc_161b (by omega), count_16150]
private lemma count_16250 : Nat.count Nat.Prime 16250 = 1888 := by rw [step_pc 16200 50 5 pc_162a (by omega), count_16200]
private lemma count_16300 : Nat.count Nat.Prime 16300 = 1891 := by rw [step_pc 16250 50 3 pc_162b (by omega), count_16250]
private lemma count_16350 : Nat.count Nat.Prime 16350 = 1896 := by rw [step_pc 16300 50 5 pc_163a (by omega), count_16300]
private lemma count_16400 : Nat.count Nat.Prime 16400 = 1900 := by rw [step_pc 16350 50 4 pc_163b (by omega), count_16350]
private lemma count_16450 : Nat.count Nat.Prime 16450 = 1906 := by rw [step_pc 16400 50 6 pc_164a (by omega), count_16400]
private lemma count_16500 : Nat.count Nat.Prime 16500 = 1912 := by rw [step_pc 16450 50 6 pc_164b (by omega), count_16450]
private lemma count_16550 : Nat.count Nat.Prime 16550 = 1915 := by rw [step_pc 16500 50 3 pc_165a (by omega), count_16500]
private lemma count_16600 : Nat.count Nat.Prime 16600 = 1919 := by rw [step_pc 16550 50 4 pc_165b (by omega), count_16550]
private lemma count_16650 : Nat.count Nat.Prime 16650 = 1925 := by rw [step_pc 16600 50 6 pc_166a (by omega), count_16600]
private lemma count_16700 : Nat.count Nat.Prime 16700 = 1932 := by rw [step_pc 16650 50 7 pc_166b (by omega), count_16650]
private lemma count_16750 : Nat.count Nat.Prime 16750 = 1936 := by rw [step_pc 16700 50 4 pc_167a (by omega), count_16700]
private lemma count_16800 : Nat.count Nat.Prime 16800 = 1939 := by rw [step_pc 16750 50 3 pc_167b (by omega), count_16750]
private lemma count_16850 : Nat.count Nat.Prime 16850 = 1944 := by rw [step_pc 16800 50 5 pc_168a (by omega), count_16800]
private lemma count_16900 : Nat.count Nat.Prime 16900 = 1948 := by rw [step_pc 16850 50 4 pc_168b (by omega), count_16850]
private lemma count_16950 : Nat.count Nat.Prime 16950 = 1955 := by rw [step_pc 16900 50 7 pc_169a (by omega), count_16900]
private lemma count_17000 : Nat.count Nat.Prime 17000 = 1960 := by rw [step_pc 16950 50 5 pc_169b (by omega), count_16950]
private lemma count_17050 : Nat.count Nat.Prime 17050 = 1967 := by rw [step_pc 17000 50 7 pc_170a (by omega), count_17000]
private lemma count_17100 : Nat.count Nat.Prime 17100 = 1971 := by rw [step_pc 17050 50 4 pc_170b (by omega), count_17050]
private lemma count_17150 : Nat.count Nat.Prime 17150 = 1975 := by rw [step_pc 17100 50 4 pc_171a (by omega), count_17100]
private lemma count_17200 : Nat.count Nat.Prime 17200 = 1980 := by rw [step_pc 17150 50 5 pc_171b (by omega), count_17150]
private lemma count_17250 : Nat.count Nat.Prime 17250 = 1985 := by rw [step_pc 17200 50 5 pc_172a (by omega), count_17200]
private lemma count_17300 : Nat.count Nat.Prime 17300 = 1989 := by rw [step_pc 17250 50 4 pc_172b (by omega), count_17250]
private lemma count_17350 : Nat.count Nat.Prime 17350 = 1994 := by rw [step_pc 17300 50 5 pc_173a (by omega), count_17300]
private lemma count_17400 : Nat.count Nat.Prime 17400 = 2001 := by rw [step_pc 17350 50 7 pc_173b (by omega), count_17350]
private lemma count_17450 : Nat.count Nat.Prime 17450 = 2007 := by rw [step_pc 17400 50 6 pc_174a (by omega), count_17400]
private lemma count_17500 : Nat.count Nat.Prime 17500 = 2014 := by rw [step_pc 17450 50 7 pc_174b (by omega), count_17450]
private lemma count_17550 : Nat.count Nat.Prime 17550 = 2017 := by rw [step_pc 17500 50 3 pc_175a (by omega), count_17500]
private lemma count_17600 : Nat.count Nat.Prime 17600 = 2024 := by rw [step_pc 17550 50 7 pc_175b (by omega), count_17550]
private lemma count_17650 : Nat.count Nat.Prime 17650 = 2027 := by rw [step_pc 17600 50 3 pc_176a (by omega), count_17600]
private lemma count_17700 : Nat.count Nat.Prime 17700 = 2032 := by rw [step_pc 17650 50 5 pc_176b (by omega), count_17650]
private lemma count_17750 : Nat.count Nat.Prime 17750 = 2038 := by rw [step_pc 17700 50 6 pc_177a (by omega), count_17700]
private lemma count_17800 : Nat.count Nat.Prime 17800 = 2042 := by rw [step_pc 17750 50 4 pc_177b (by omega), count_17750]
private lemma count_17850 : Nat.count Nat.Prime 17850 = 2046 := by rw [step_pc 17800 50 4 pc_178a (by omega), count_17800]
private lemma count_17900 : Nat.count Nat.Prime 17900 = 2050 := by rw [step_pc 17850 50 4 pc_178b (by omega), count_17850]
private lemma count_17950 : Nat.count Nat.Prime 17950 = 2057 := by rw [step_pc 17900 50 7 pc_179a (by omega), count_17900]
private lemma count_18000 : Nat.count Nat.Prime 18000 = 2064 := by rw [step_pc 17950 50 7 pc_179b (by omega), count_17950]
private lemma count_18050 : Nat.count Nat.Prime 18050 = 2069 := by rw [step_pc 18000 50 5 pc_180a (by omega), count_18000]
private lemma count_18100 : Nat.count Nat.Prime 18100 = 2074 := by rw [step_pc 18050 50 5 pc_180b (by omega), count_18050]
private lemma count_18150 : Nat.count Nat.Prime 18150 = 2081 := by rw [step_pc 18100 50 7 pc_181a (by omega), count_18100]
private lemma count_18200 : Nat.count Nat.Prime 18200 = 2085 := by rw [step_pc 18150 50 4 pc_181b (by omega), count_18150]
private lemma count_18250 : Nat.count Nat.Prime 18250 = 2090 := by rw [step_pc 18200 50 5 pc_182a (by omega), count_18200]
private lemma count_18300 : Nat.count Nat.Prime 18300 = 2096 := by rw [step_pc 18250 50 6 pc_182b (by omega), count_18250]
private lemma count_18350 : Nat.count Nat.Prime 18350 = 2102 := by rw [step_pc 18300 50 6 pc_183a (by omega), count_18300]
private lemma count_18400 : Nat.count Nat.Prime 18400 = 2107 := by rw [step_pc 18350 50 5 pc_183b (by omega), count_18350]
private lemma count_18450 : Nat.count Nat.Prime 18450 = 2113 := by rw [step_pc 18400 50 6 pc_184a (by omega), count_18400]
private lemma count_18500 : Nat.count Nat.Prime 18500 = 2118 := by rw [step_pc 18450 50 5 pc_184b (by omega), count_18450]
private lemma count_18550 : Nat.count Nat.Prime 18550 = 2124 := by rw [step_pc 18500 50 6 pc_185a (by omega), count_18500]
private lemma count_18600 : Nat.count Nat.Prime 18600 = 2128 := by rw [step_pc 18550 50 4 pc_185b (by omega), count_18550]
private lemma count_18650 : Nat.count Nat.Prime 18650 = 2130 := by rw [step_pc 18600 50 2 pc_186a (by omega), count_18600]
private lemma count_18700 : Nat.count Nat.Prime 18700 = 2134 := by rw [step_pc 18650 50 4 pc_186b (by omega), count_18650]
private lemma count_18750 : Nat.count Nat.Prime 18750 = 2140 := by rw [step_pc 18700 50 6 pc_187a (by omega), count_18700]
private lemma count_18800 : Nat.count Nat.Prime 18800 = 2145 := by rw [step_pc 18750 50 5 pc_187b (by omega), count_18750]
private lemma count_18850 : Nat.count Nat.Prime 18850 = 2147 := by rw [step_pc 18800 50 2 pc_188a (by omega), count_18800]
private lemma count_18900 : Nat.count Nat.Prime 18900 = 2150 := by rw [step_pc 18850 50 3 pc_188b (by omega), count_18850]
private lemma count_18950 : Nat.count Nat.Prime 18950 = 2155 := by rw [step_pc 18900 50 5 pc_189a (by omega), count_18900]
private lemma count_19000 : Nat.count Nat.Prime 19000 = 2158 := by rw [step_pc 18950 50 3 pc_189b (by omega), count_18950]
private lemma count_19050 : Nat.count Nat.Prime 19050 = 2163 := by rw [step_pc 19000 50 5 pc_190a (by omega), count_19000]
private lemma count_19100 : Nat.count Nat.Prime 19100 = 2169 := by rw [step_pc 19050 50 6 pc_190b (by omega), count_19050]
private lemma count_19150 : Nat.count Nat.Prime 19150 = 2172 := by rw [step_pc 19100 50 3 pc_191a (by omega), count_19100]
private lemma count_19200 : Nat.count Nat.Prime 19200 = 2176 := by rw [step_pc 19150 50 4 pc_191b (by omega), count_19150]
private lemma count_19250 : Nat.count Nat.Prime 19250 = 2183 := by rw [step_pc 19200 50 7 pc_192a (by omega), count_19200]
private lemma count_19300 : Nat.count Nat.Prime 19300 = 2187 := by rw [step_pc 19250 50 4 pc_192b (by omega), count_19250]
private lemma count_19350 : Nat.count Nat.Prime 19350 = 2191 := by rw [step_pc 19300 50 4 pc_193a (by omega), count_19300]
private lemma count_19400 : Nat.count Nat.Prime 19400 = 2196 := by rw [step_pc 19350 50 5 pc_193b (by omega), count_19350]
private lemma count_19450 : Nat.count Nat.Prime 19450 = 2205 := by rw [step_pc 19400 50 9 pc_194a (by omega), count_19400]
private lemma count_19500 : Nat.count Nat.Prime 19500 = 2212 := by rw [step_pc 19450 50 7 pc_194b (by omega), count_19450]
private lemma count_19550 : Nat.count Nat.Prime 19550 = 2217 := by rw [step_pc 19500 50 5 pc_195a (by omega), count_19500]
private lemma count_19600 : Nat.count Nat.Prime 19600 = 2223 := by rw [step_pc 19550 50 6 pc_195b (by omega), count_19550]
private lemma count_19650 : Nat.count Nat.Prime 19650 = 2225 := by rw [step_pc 19600 50 2 pc_196a (by omega), count_19600]
private lemma count_19700 : Nat.count Nat.Prime 19700 = 2230 := by rw [step_pc 19650 50 5 pc_196b (by omega), count_19650]
private lemma count_19750 : Nat.count Nat.Prime 19750 = 2234 := by rw [step_pc 19700 50 4 pc_197a (by omega), count_19700]
private lemma count_19800 : Nat.count Nat.Prime 19800 = 2240 := by rw [step_pc 19750 50 6 pc_197b (by omega), count_19750]
private lemma count_19850 : Nat.count Nat.Prime 19850 = 2245 := by rw [step_pc 19800 50 5 pc_198a (by omega), count_19800]
private lemma count_19900 : Nat.count Nat.Prime 19900 = 2250 := by rw [step_pc 19850 50 5 pc_198b (by omega), count_19850]
private lemma count_19950 : Nat.count Nat.Prime 19950 = 2255 := by rw [step_pc 19900 50 5 pc_199a (by omega), count_19900]
private lemma count_20000 : Nat.count Nat.Prime 20000 = 2262 := by rw [step_pc 19950 50 7 pc_199b (by omega), count_19950]
private lemma count_20050 : Nat.count Nat.Prime 20050 = 2267 := by rw [step_pc 20000 50 5 pc_200a (by omega), count_20000]
private lemma count_20100 : Nat.count Nat.Prime 20100 = 2271 := by rw [step_pc 20050 50 4 pc_200b (by omega), count_20050]
private lemma count_20150 : Nat.count Nat.Prime 20150 = 2280 := by rw [step_pc 20100 50 9 pc_201a (by omega), count_20100]
private lemma count_20200 : Nat.count Nat.Prime 20200 = 2284 := by rw [step_pc 20150 50 4 pc_201b (by omega), count_20150]
private lemma count_20250 : Nat.count Nat.Prime 20250 = 2289 := by rw [step_pc 20200 50 5 pc_202a (by omega), count_20200]
private lemma count_20300 : Nat.count Nat.Prime 20300 = 2293 := by rw [step_pc 20250 50 4 pc_202b (by omega), count_20250]
private lemma count_20350 : Nat.count Nat.Prime 20350 = 2298 := by rw [step_pc 20300 50 5 pc_203a (by omega), count_20300]
private lemma count_20400 : Nat.count Nat.Prime 20400 = 2305 := by rw [step_pc 20350 50 7 pc_203b (by omega), count_20350]
private lemma count_20450 : Nat.count Nat.Prime 20450 = 2310 := by rw [step_pc 20400 50 5 pc_204a (by omega), count_20400]
private lemma count_20500 : Nat.count Nat.Prime 20500 = 2313 := by rw [step_pc 20450 50 3 pc_204b (by omega), count_20450]
private lemma count_20550 : Nat.count Nat.Prime 20550 = 2319 := by rw [step_pc 20500 50 6 pc_205a (by omega), count_20500]
private lemma count_20600 : Nat.count Nat.Prime 20600 = 2323 := by rw [step_pc 20550 50 4 pc_205b (by omega), count_20550]
private lemma count_20650 : Nat.count Nat.Prime 20650 = 2327 := by rw [step_pc 20600 50 4 pc_206a (by omega), count_20600]
private lemma count_20700 : Nat.count Nat.Prime 20700 = 2330 := by rw [step_pc 20650 50 3 pc_206b (by omega), count_20650]
private lemma count_20750 : Nat.count Nat.Prime 20750 = 2337 := by rw [step_pc 20700 50 7 pc_207a (by omega), count_20700]
private lemma count_20800 : Nat.count Nat.Prime 20800 = 2342 := by rw [step_pc 20750 50 5 pc_207b (by omega), count_20750]
private lemma count_20850 : Nat.count Nat.Prime 20850 = 2345 := by rw [step_pc 20800 50 3 pc_208a (by omega), count_20800]
private lemma count_20900 : Nat.count Nat.Prime 20900 = 2351 := by rw [step_pc 20850 50 6 pc_208b (by omega), count_20850]
private lemma count_20950 : Nat.count Nat.Prime 20950 = 2356 := by rw [step_pc 20900 50 5 pc_209a (by omega), count_20900]
private lemma count_21000 : Nat.count Nat.Prime 21000 = 2360 := by rw [step_pc 20950 50 4 pc_209b (by omega), count_20950]
private lemma count_21050 : Nat.count Nat.Prime 21050 = 2367 := by rw [step_pc 21000 50 7 pc_210a (by omega), count_21000]
private lemma count_21100 : Nat.count Nat.Prime 21100 = 2371 := by rw [step_pc 21050 50 4 pc_210b (by omega), count_21050]
private lemma count_21150 : Nat.count Nat.Prime 21150 = 2377 := by rw [step_pc 21100 50 6 pc_211a (by omega), count_21100]
private lemma count_21200 : Nat.count Nat.Prime 21200 = 2384 := by rw [step_pc 21150 50 7 pc_211b (by omega), count_21150]
private lemma count_21250 : Nat.count Nat.Prime 21250 = 2388 := by rw [step_pc 21200 50 4 pc_212a (by omega), count_21200]
private lemma count_21300 : Nat.count Nat.Prime 21300 = 2391 := by rw [step_pc 21250 50 3 pc_212b (by omega), count_21250]
private lemma count_21350 : Nat.count Nat.Prime 21350 = 2397 := by rw [step_pc 21300 50 6 pc_213a (by omega), count_21300]
private lemma count_21400 : Nat.count Nat.Prime 21400 = 2402 := by rw [step_pc 21350 50 5 pc_213b (by omega), count_21350]
private lemma count_21450 : Nat.count Nat.Prime 21450 = 2406 := by rw [step_pc 21400 50 4 pc_214a (by omega), count_21400]
private lemma count_21500 : Nat.count Nat.Prime 21500 = 2412 := by rw [step_pc 21450 50 6 pc_214b (by omega), count_21450]
private lemma count_21550 : Nat.count Nat.Prime 21550 = 2417 := by rw [step_pc 21500 50 5 pc_215a (by omega), count_21500]
private lemma count_21600 : Nat.count Nat.Prime 21600 = 2425 := by rw [step_pc 21550 50 8 pc_215b (by omega), count_21550]
private lemma count_21650 : Nat.count Nat.Prime 21650 = 2431 := by rw [step_pc 21600 50 6 pc_216a (by omega), count_21600]
private lemma count_21700 : Nat.count Nat.Prime 21700 = 2434 := by rw [step_pc 21650 50 3 pc_216b (by omega), count_21650]
private lemma count_21750 : Nat.count Nat.Prime 21750 = 2439 := by rw [step_pc 21700 50 5 pc_217a (by omega), count_21700]
private lemma count_21800 : Nat.count Nat.Prime 21800 = 2445 := by rw [step_pc 21750 50 6 pc_217b (by omega), count_21750]
private lemma count_21850 : Nat.count Nat.Prime 21850 = 2450 := by rw [step_pc 21800 50 5 pc_218a (by omega), count_21800]
private lemma count_21900 : Nat.count Nat.Prime 21900 = 2456 := by rw [step_pc 21850 50 6 pc_218b (by omega), count_21850]
private lemma count_21950 : Nat.count Nat.Prime 21950 = 2460 := by rw [step_pc 21900 50 4 pc_219a (by omega), count_21900]
private lemma count_22000 : Nat.count Nat.Prime 22000 = 2464 := by rw [step_pc 21950 50 4 pc_219b (by omega), count_21950]
private lemma count_22050 : Nat.count Nat.Prime 22050 = 2470 := by rw [step_pc 22000 50 6 pc_220a (by omega), count_22000]
private lemma count_22100 : Nat.count Nat.Prime 22100 = 2477 := by rw [step_pc 22050 50 7 pc_220b (by omega), count_22050]
private lemma count_22150 : Nat.count Nat.Prime 22150 = 2483 := by rw [step_pc 22100 50 6 pc_221a (by omega), count_22100]
private lemma count_22200 : Nat.count Nat.Prime 22200 = 2489 := by rw [step_pc 22150 50 6 pc_221b (by omega), count_22150]
private lemma count_22250 : Nat.count Nat.Prime 22250 = 2491 := by rw [step_pc 22200 50 2 pc_222a (by omega), count_22200]
private lemma count_22300 : Nat.count Nat.Prime 22300 = 2498 := by rw [step_pc 22250 50 7 pc_222b (by omega), count_22250]
private lemma count_22350 : Nat.count Nat.Prime 22350 = 2502 := by rw [step_pc 22300 50 4 pc_223a (by omega), count_22300]
private lemma count_22400 : Nat.count Nat.Prime 22400 = 2507 := by rw [step_pc 22350 50 5 pc_223b (by omega), count_22350]
private lemma count_22450 : Nat.count Nat.Prime 22450 = 2511 := by rw [step_pc 22400 50 4 pc_224a (by omega), count_22400]
private lemma count_22500 : Nat.count Nat.Prime 22500 = 2515 := by rw [step_pc 22450 50 4 pc_224b (by omega), count_22450]
private lemma count_22550 : Nat.count Nat.Prime 22550 = 2521 := by rw [step_pc 22500 50 6 pc_225a (by omega), count_22500]
private lemma count_22600 : Nat.count Nat.Prime 22600 = 2524 := by rw [step_pc 22550 50 3 pc_225b (by omega), count_22550]
private lemma count_22650 : Nat.count Nat.Prime 22650 = 2530 := by rw [step_pc 22600 50 6 pc_226a (by omega), count_22600]
private lemma count_22700 : Nat.count Nat.Prime 22700 = 2536 := by rw [step_pc 22650 50 6 pc_226b (by omega), count_22650]
private lemma count_22750 : Nat.count Nat.Prime 22750 = 2542 := by rw [step_pc 22700 50 6 pc_227a (by omega), count_22700]
private lemma count_22800 : Nat.count Nat.Prime 22800 = 2547 := by rw [step_pc 22750 50 5 pc_227b (by omega), count_22750]
private lemma count_22850 : Nat.count Nat.Prime 22850 = 2550 := by rw [step_pc 22800 50 3 pc_228a (by omega), count_22800]
private lemma count_22900 : Nat.count Nat.Prime 22900 = 2555 := by rw [step_pc 22850 50 5 pc_228b (by omega), count_22850]
private lemma count_22950 : Nat.count Nat.Prime 22950 = 2560 := by rw [step_pc 22900 50 5 pc_229a (by omega), count_22900]
private lemma count_23000 : Nat.count Nat.Prime 23000 = 2564 := by rw [step_pc 22950 50 4 pc_229b (by omega), count_22950]
private lemma count_23050 : Nat.count Nat.Prime 23050 = 2572 := by rw [step_pc 23000 50 8 pc_230a (by omega), count_23000]
private lemma count_23100 : Nat.count Nat.Prime 23100 = 2580 := by rw [step_pc 23050 50 8 pc_230b (by omega), count_23050]
private lemma count_23150 : Nat.count Nat.Prime 23150 = 2583 := by rw [step_pc 23100 50 3 pc_231a (by omega), count_23100]
private lemma count_23200 : Nat.count Nat.Prime 23200 = 2588 := by rw [step_pc 23150 50 5 pc_231b (by omega), count_23150]
private lemma count_23250 : Nat.count Nat.Prime 23250 = 2592 := by rw [step_pc 23200 50 4 pc_232a (by omega), count_23200]
private lemma count_23300 : Nat.count Nat.Prime 23300 = 2598 := by rw [step_pc 23250 50 6 pc_232b (by omega), count_23250]
private lemma count_23350 : Nat.count Nat.Prime 23350 = 2603 := by rw [step_pc 23300 50 5 pc_233a (by omega), count_23300]
private lemma count_23400 : Nat.count Nat.Prime 23400 = 2607 := by rw [step_pc 23350 50 4 pc_233b (by omega), count_23350]
private lemma count_23450 : Nat.count Nat.Prime 23450 = 2610 := by rw [step_pc 23400 50 3 pc_234a (by omega), count_23400]
private lemma count_23500 : Nat.count Nat.Prime 23500 = 2613 := by rw [step_pc 23450 50 3 pc_234b (by omega), count_23450]
private lemma count_23550 : Nat.count Nat.Prime 23550 = 2618 := by rw [step_pc 23500 50 5 pc_235a (by omega), count_23500]
private lemma count_23600 : Nat.count Nat.Prime 23600 = 2625 := by rw [step_pc 23550 50 7 pc_235b (by omega), count_23550]
private lemma count_23650 : Nat.count Nat.Prime 23650 = 2631 := by rw [step_pc 23600 50 6 pc_236a (by omega), count_23600]
private lemma count_23700 : Nat.count Nat.Prime 23700 = 2637 := by rw [step_pc 23650 50 6 pc_236b (by omega), count_23650]
private lemma count_23750 : Nat.count Nat.Prime 23750 = 2641 := by rw [step_pc 23700 50 4 pc_237a (by omega), count_23700]
private lemma count_23800 : Nat.count Nat.Prime 23800 = 2646 := by rw [step_pc 23750 50 5 pc_237b (by omega), count_23750]
private lemma count_23850 : Nat.count Nat.Prime 23850 = 2652 := by rw [step_pc 23800 50 6 pc_238a (by omega), count_23800]
private lemma count_23900 : Nat.count Nat.Prime 23900 = 2659 := by rw [step_pc 23850 50 7 pc_238b (by omega), count_23850]
private lemma count_23950 : Nat.count Nat.Prime 23950 = 2663 := by rw [step_pc 23900 50 4 pc_239a (by omega), count_23900]
private lemma count_24000 : Nat.count Nat.Prime 24000 = 2668 := by rw [step_pc 23950 50 5 pc_239b (by omega), count_23950]
private lemma count_24050 : Nat.count Nat.Prime 24050 = 2675 := by rw [step_pc 24000 50 7 pc_240a (by omega), count_24000]
private lemma count_24100 : Nat.count Nat.Prime 24100 = 2681 := by rw [step_pc 24050 50 6 pc_240b (by omega), count_24050]
private lemma count_24150 : Nat.count Nat.Prime 24150 = 2688 := by rw [step_pc 24100 50 7 pc_241a (by omega), count_24100]
private lemma count_24200 : Nat.count Nat.Prime 24200 = 2693 := by rw [step_pc 24150 50 5 pc_241b (by omega), count_24150]
private lemma count_24250 : Nat.count Nat.Prime 24250 = 2698 := by rw [step_pc 24200 50 5 pc_242a (by omega), count_24200]
private lemma count_24300 : Nat.count Nat.Prime 24300 = 2700 := by rw [step_pc 24250 50 2 pc_242b (by omega), count_24250]
private lemma count_24350 : Nat.count Nat.Prime 24350 = 2703 := by rw [step_pc 24300 50 3 pc_243a (by omega), count_24300]
private lemma count_24400 : Nat.count Nat.Prime 24400 = 2708 := by rw [step_pc 24350 50 5 pc_243b (by omega), count_24350]
private lemma count_24450 : Nat.count Nat.Prime 24450 = 2714 := by rw [step_pc 24400 50 6 pc_244a (by omega), count_24400]
private lemma count_24500 : Nat.count Nat.Prime 24500 = 2718 := by rw [step_pc 24450 50 4 pc_244b (by omega), count_24450]
private lemma count_24550 : Nat.count Nat.Prime 24550 = 2723 := by rw [step_pc 24500 50 5 pc_245a (by omega), count_24500]
private lemma count_24600 : Nat.count Nat.Prime 24600 = 2726 := by rw [step_pc 24550 50 3 pc_245b (by omega), count_24550]
private lemma count_24650 : Nat.count Nat.Prime 24650 = 2729 := by rw [step_pc 24600 50 3 pc_246a (by omega), count_24600]
private lemma count_24700 : Nat.count Nat.Prime 24700 = 2735 := by rw [step_pc 24650 50 6 pc_246b (by omega), count_24650]
private lemma count_24750 : Nat.count Nat.Prime 24750 = 2738 := by rw [step_pc 24700 50 3 pc_247a (by omega), count_24700]
private lemma count_24800 : Nat.count Nat.Prime 24800 = 2743 := by rw [step_pc 24750 50 5 pc_247b (by omega), count_24750]
private lemma count_24850 : Nat.count Nat.Prime 24850 = 2747 := by rw [step_pc 24800 50 4 pc_248a (by omega), count_24800]
private lemma count_24900 : Nat.count Nat.Prime 24900 = 2751 := by rw [step_pc 24850 50 4 pc_248b (by omega), count_24850]
private lemma count_24950 : Nat.count Nat.Prime 24950 = 2756 := by rw [step_pc 24900 50 5 pc_249a (by omega), count_24900]
private lemma count_25000 : Nat.count Nat.Prime 25000 = 2762 := by rw [step_pc 24950 50 6 pc_249b (by omega), count_24950]
private lemma count_25050 : Nat.count Nat.Prime 25050 = 2766 := by rw [step_pc 25000 50 4 pc_250a (by omega), count_25000]
private lemma count_25100 : Nat.count Nat.Prime 25100 = 2770 := by rw [step_pc 25050 50 4 pc_250b (by omega), count_25050]
private lemma count_25150 : Nat.count Nat.Prime 25150 = 2775 := by rw [step_pc 25100 50 5 pc_251a (by omega), count_25100]
private lemma count_25200 : Nat.count Nat.Prime 25200 = 2781 := by rw [step_pc 25150 50 6 pc_251b (by omega), count_25150]
private lemma count_25250 : Nat.count Nat.Prime 25250 = 2786 := by rw [step_pc 25200 50 5 pc_252a (by omega), count_25200]
private lemma count_25300 : Nat.count Nat.Prime 25300 = 2788 := by rw [step_pc 25250 50 2 pc_252b (by omega), count_25250]
private lemma count_25350 : Nat.count Nat.Prime 25350 = 2796 := by rw [step_pc 25300 50 8 pc_253a (by omega), count_25300]
private lemma count_25400 : Nat.count Nat.Prime 25400 = 2800 := by rw [step_pc 25350 50 4 pc_253b (by omega), count_25350]
private lemma count_25450 : Nat.count Nat.Prime 25450 = 2805 := by rw [step_pc 25400 50 5 pc_254a (by omega), count_25400]
private lemma count_25500 : Nat.count Nat.Prime 25500 = 2810 := by rw [step_pc 25450 50 5 pc_254b (by omega), count_25450]
private lemma count_25550 : Nat.count Nat.Prime 25550 = 2813 := by rw [step_pc 25500 50 3 pc_255a (by omega), count_25500]
private lemma count_25600 : Nat.count Nat.Prime 25600 = 2818 := by rw [step_pc 25550 50 5 pc_255b (by omega), count_25550]
private lemma count_25650 : Nat.count Nat.Prime 25650 = 2825 := by rw [step_pc 25600 50 7 pc_256a (by omega), count_25600]
private lemma count_25700 : Nat.count Nat.Prime 25700 = 2830 := by rw [step_pc 25650 50 5 pc_256b (by omega), count_25650]
private lemma count_25750 : Nat.count Nat.Prime 25750 = 2835 := by rw [step_pc 25700 50 5 pc_257a (by omega), count_25700]
private lemma count_25800 : Nat.count Nat.Prime 25800 = 2840 := by rw [step_pc 25750 50 5 pc_257b (by omega), count_25750]
private lemma count_25850 : Nat.count Nat.Prime 25850 = 2845 := by rw [step_pc 25800 50 5 pc_258a (by omega), count_25800]
private lemma count_25900 : Nat.count Nat.Prime 25900 = 2848 := by rw [step_pc 25850 50 3 pc_258b (by omega), count_25850]
private lemma count_25950 : Nat.count Nat.Prime 25950 = 2855 := by rw [step_pc 25900 50 7 pc_259a (by omega), count_25900]
private lemma count_26000 : Nat.count Nat.Prime 26000 = 2860 := by rw [step_pc 25950 50 5 pc_259b (by omega), count_25950]
private lemma count_26050 : Nat.count Nat.Prime 26050 = 2865 := by rw [step_pc 26000 50 5 pc_260a (by omega), count_26000]
private lemma count_26100 : Nat.count Nat.Prime 26100 = 2868 := by rw [step_pc 26050 50 3 pc_260b (by omega), count_26050]
private lemma count_26150 : Nat.count Nat.Prime 26150 = 2873 := by rw [step_pc 26100 50 5 pc_261a (by omega), count_26100]
private lemma count_26200 : Nat.count Nat.Prime 26200 = 2879 := by rw [step_pc 26150 50 6 pc_261b (by omega), count_26150]
private lemma count_26250 : Nat.count Nat.Prime 26250 = 2884 := by rw [step_pc 26200 50 5 pc_262a (by omega), count_26200]
private lemma count_26300 : Nat.count Nat.Prime 26300 = 2890 := by rw [step_pc 26250 50 6 pc_262b (by omega), count_26250]
private lemma count_26350 : Nat.count Nat.Prime 26350 = 2895 := by rw [step_pc 26300 50 5 pc_263a (by omega), count_26300]
private lemma count_26400 : Nat.count Nat.Prime 26400 = 2900 := by rw [step_pc 26350 50 5 pc_263b (by omega), count_26350]
private lemma count_26450 : Nat.count Nat.Prime 26450 = 2906 := by rw [step_pc 26400 50 6 pc_264a (by omega), count_26400]
private lemma count_26500 : Nat.count Nat.Prime 26500 = 2910 := by rw [step_pc 26450 50 4 pc_264b (by omega), count_26450]
private lemma count_26550 : Nat.count Nat.Prime 26550 = 2913 := by rw [step_pc 26500 50 3 pc_265a (by omega), count_26500]
private lemma count_26600 : Nat.count Nat.Prime 26600 = 2918 := by rw [step_pc 26550 50 5 pc_265b (by omega), count_26550]
private lemma count_26650 : Nat.count Nat.Prime 26650 = 2922 := by rw [step_pc 26600 50 4 pc_266a (by omega), count_26600]
private lemma count_26700 : Nat.count Nat.Prime 26700 = 2928 := by rw [step_pc 26650 50 6 pc_266b (by omega), count_26650]
private lemma count_26750 : Nat.count Nat.Prime 26750 = 2936 := by rw [step_pc 26700 50 8 pc_267a (by omega), count_26700]
private lemma count_26800 : Nat.count Nat.Prime 26800 = 2939 := by rw [step_pc 26750 50 3 pc_267b (by omega), count_26750]
private lemma count_26850 : Nat.count Nat.Prime 26850 = 2945 := by rw [step_pc 26800 50 6 pc_268a (by omega), count_26800]
private lemma count_26900 : Nat.count Nat.Prime 26900 = 2951 := by rw [step_pc 26850 50 6 pc_268b (by omega), count_26850]
private lemma count_26950 : Nat.count Nat.Prime 26950 = 2955 := by rw [step_pc 26900 50 4 pc_269a (by omega), count_26900]
private lemma count_27000 : Nat.count Nat.Prime 27000 = 2961 := by rw [step_pc 26950 50 6 pc_269b (by omega), count_26950]
private lemma count_27050 : Nat.count Nat.Prime 27050 = 2965 := by rw [step_pc 27000 50 4 pc_270a (by omega), count_27000]
private lemma count_27100 : Nat.count Nat.Prime 27100 = 2971 := by rw [step_pc 27050 50 6 pc_270b (by omega), count_27050]
private lemma count_27150 : Nat.count Nat.Prime 27150 = 2976 := by rw [step_pc 27100 50 5 pc_271a (by omega), count_27100]
private lemma count_27200 : Nat.count Nat.Prime 27200 = 2979 := by rw [step_pc 27150 50 3 pc_271b (by omega), count_27150]
private lemma count_27250 : Nat.count Nat.Prime 27250 = 2982 := by rw [step_pc 27200 50 3 pc_272a (by omega), count_27200]
private lemma count_27300 : Nat.count Nat.Prime 27300 = 2989 := by rw [step_pc 27250 50 7 pc_272b (by omega), count_27250]
private lemma count_27350 : Nat.count Nat.Prime 27350 = 2991 := by rw [step_pc 27300 50 2 pc_273a (by omega), count_27300]
private lemma count_27400 : Nat.count Nat.Prime 27400 = 2994 := by rw [step_pc 27350 50 3 pc_273b (by omega), count_27350]
private lemma count_27450 : Nat.count Nat.Prime 27450 = 3000 := by rw [step_pc 27400 50 6 pc_274a (by omega), count_27400]
private lemma count_27500 : Nat.count Nat.Prime 27500 = 3004 := by rw [step_pc 27450 50 4 pc_274b (by omega), count_27450]
private lemma count_27550 : Nat.count Nat.Prime 27550 = 3009 := by rw [step_pc 27500 50 5 pc_275a (by omega), count_27500]
private lemma count_27600 : Nat.count Nat.Prime 27600 = 3012 := by rw [step_pc 27550 50 3 pc_275b (by omega), count_27550]
private lemma count_27650 : Nat.count Nat.Prime 27650 = 3016 := by rw [step_pc 27600 50 4 pc_276a (by omega), count_27600]
private lemma count_27700 : Nat.count Nat.Prime 27700 = 3021 := by rw [step_pc 27650 50 5 pc_276b (by omega), count_27650]
private lemma count_27750 : Nat.count Nat.Prime 27750 = 3027 := by rw [step_pc 27700 50 6 pc_277a (by omega), count_27700]
private lemma count_27800 : Nat.count Nat.Prime 27800 = 3035 := by rw [step_pc 27750 50 8 pc_277b (by omega), count_27750]
private lemma count_27850 : Nat.count Nat.Prime 27850 = 3041 := by rw [step_pc 27800 50 6 pc_278a (by omega), count_27800]
private lemma count_27900 : Nat.count Nat.Prime 27900 = 3044 := by rw [step_pc 27850 50 3 pc_278b (by omega), count_27850]
private lemma count_27950 : Nat.count Nat.Prime 27950 = 3050 := by rw [step_pc 27900 50 6 pc_279a (by omega), count_27900]
private lemma count_28000 : Nat.count Nat.Prime 28000 = 3055 := by rw [step_pc 27950 50 5 pc_279b (by omega), count_27950]
private lemma count_28050 : Nat.count Nat.Prime 28050 = 3059 := by rw [step_pc 28000 50 4 pc_280a (by omega), count_28000]
private lemma count_28100 : Nat.count Nat.Prime 28100 = 3066 := by rw [step_pc 28050 50 7 pc_280b (by omega), count_28050]
private lemma count_28150 : Nat.count Nat.Prime 28150 = 3069 := by rw [step_pc 28100 50 3 pc_281a (by omega), count_28100]
private lemma count_28200 : Nat.count Nat.Prime 28200 = 3073 := by rw [step_pc 28150 50 4 pc_281b (by omega), count_28150]
private lemma count_28250 : Nat.count Nat.Prime 28250 = 3077 := by rw [step_pc 28200 50 4 pc_282a (by omega), count_28200]
private lemma count_28300 : Nat.count Nat.Prime 28300 = 3082 := by rw [step_pc 28250 50 5 pc_282b (by omega), count_28250]
private lemma count_28350 : Nat.count Nat.Prime 28350 = 3086 := by rw [step_pc 28300 50 4 pc_283a (by omega), count_28300]
private lemma count_28400 : Nat.count Nat.Prime 28400 = 3089 := by rw [step_pc 28350 50 3 pc_283b (by omega), count_28350]
private lemma count_28450 : Nat.count Nat.Prime 28450 = 3096 := by rw [step_pc 28400 50 7 pc_284a (by omega), count_28400]
private lemma count_28500 : Nat.count Nat.Prime 28500 = 3100 := by rw [step_pc 28450 50 4 pc_284b (by omega), count_28450]
private lemma count_28550 : Nat.count Nat.Prime 28550 = 3106 := by rw [step_pc 28500 50 6 pc_285a (by omega), count_28500]
private lemma count_28600 : Nat.count Nat.Prime 28600 = 3112 := by rw [step_pc 28550 50 6 pc_285b (by omega), count_28550]
private lemma count_28650 : Nat.count Nat.Prime 28650 = 3120 := by rw [step_pc 28600 50 8 pc_286a (by omega), count_28600]
private lemma count_28700 : Nat.count Nat.Prime 28700 = 3126 := by rw [step_pc 28650 50 6 pc_286b (by omega), count_28650]
private lemma count_28750 : Nat.count Nat.Prime 28750 = 3130 := by rw [step_pc 28700 50 4 pc_287a (by omega), count_28700]
private lemma count_28800 : Nat.count Nat.Prime 28800 = 3136 := by rw [step_pc 28750 50 6 pc_287b (by omega), count_28750]
private lemma count_28850 : Nat.count Nat.Prime 28850 = 3141 := by rw [step_pc 28800 50 5 pc_288a (by omega), count_28800]
private lemma count_28900 : Nat.count Nat.Prime 28900 = 3145 := by rw [step_pc 28850 50 4 pc_288b (by omega), count_28850]
private lemma count_28950 : Nat.count Nat.Prime 28950 = 3151 := by rw [step_pc 28900 50 6 pc_289a (by omega), count_28900]
private lemma count_29000 : Nat.count Nat.Prime 29000 = 3153 := by rw [step_pc 28950 50 2 pc_289b (by omega), count_28950]
private lemma count_29050 : Nat.count Nat.Prime 29050 = 3159 := by rw [step_pc 29000 50 6 pc_290a (by omega), count_29000]
private lemma count_29100 : Nat.count Nat.Prime 29100 = 3162 := by rw [step_pc 29050 50 3 pc_290b (by omega), count_29050]
private lemma count_29150 : Nat.count Nat.Prime 29150 = 3168 := by rw [step_pc 29100 50 6 pc_291a (by omega), count_29100]
private lemma count_29200 : Nat.count Nat.Prime 29200 = 3173 := by rw [step_pc 29150 50 5 pc_291b (by omega), count_29150]
private lemma count_29250 : Nat.count Nat.Prime 29250 = 3179 := by rw [step_pc 29200 50 6 pc_292a (by omega), count_29200]
private lemma count_29300 : Nat.count Nat.Prime 29300 = 3183 := by rw [step_pc 29250 50 4 pc_292b (by omega), count_29250]
private lemma count_29350 : Nat.count Nat.Prime 29350 = 3189 := by rw [step_pc 29300 50 6 pc_293a (by omega), count_29300]
private lemma count_29400 : Nat.count Nat.Prime 29400 = 3194 := by rw [step_pc 29350 50 5 pc_293b (by omega), count_29350]
private lemma count_29450 : Nat.count Nat.Prime 29450 = 3200 := by rw [step_pc 29400 50 6 pc_294a (by omega), count_29400]
private lemma count_29500 : Nat.count Nat.Prime 29500 = 3203 := by rw [step_pc 29450 50 3 pc_294b (by omega), count_29450]
private lemma count_29550 : Nat.count Nat.Prime 29550 = 3207 := by rw [step_pc 29500 50 4 pc_295a (by omega), count_29500]
private lemma count_29600 : Nat.count Nat.Prime 29600 = 3213 := by rw [step_pc 29550 50 6 pc_295b (by omega), count_29550]
private lemma count_29650 : Nat.count Nat.Prime 29650 = 3217 := by rw [step_pc 29600 50 4 pc_296a (by omega), count_29600]
private lemma count_29700 : Nat.count Nat.Prime 29700 = 3221 := by rw [step_pc 29650 50 4 pc_296b (by omega), count_29650]
private lemma count_29750 : Nat.count Nat.Prime 29750 = 3224 := by rw [step_pc 29700 50 3 pc_297a (by omega), count_29700]
private lemma count_29800 : Nat.count Nat.Prime 29800 = 3228 := by rw [step_pc 29750 50 4 pc_297b (by omega), count_29750]
private lemma count_29850 : Nat.count Nat.Prime 29850 = 3232 := by rw [step_pc 29800 50 4 pc_298a (by omega), count_29800]
private lemma count_29900 : Nat.count Nat.Prime 29900 = 3238 := by rw [step_pc 29850 50 6 pc_298b (by omega), count_29850]
private lemma count_29950 : Nat.count Nat.Prime 29950 = 3242 := by rw [step_pc 29900 50 4 pc_299a (by omega), count_29900]
private lemma count_30000 : Nat.count Nat.Prime 30000 = 3245 := by rw [step_pc 29950 50 3 pc_299b (by omega), count_29950]
private lemma count_30050 : Nat.count Nat.Prime 30050 = 3249 := by rw [step_pc 30000 50 4 pc_300a (by omega), count_30000]
private lemma count_30100 : Nat.count Nat.Prime 30100 = 3254 := by rw [step_pc 30050 50 5 pc_300b (by omega), count_30050]
private lemma count_30150 : Nat.count Nat.Prime 30150 = 3261 := by rw [step_pc 30100 50 7 pc_301a (by omega), count_30100]
private lemma count_30200 : Nat.count Nat.Prime 30200 = 3266 := by rw [step_pc 30150 50 5 pc_301b (by omega), count_30150]
private lemma count_30250 : Nat.count Nat.Prime 30250 = 3270 := by rw [step_pc 30200 50 4 pc_302a (by omega), count_30200]
private lemma count_30300 : Nat.count Nat.Prime 30300 = 3275 := by rw [step_pc 30250 50 5 pc_302b (by omega), count_30250]
private lemma count_30350 : Nat.count Nat.Prime 30350 = 3281 := by rw [step_pc 30300 50 6 pc_303a (by omega), count_30300]
private lemma count_30400 : Nat.count Nat.Prime 30400 = 3284 := by rw [step_pc 30350 50 3 pc_303b (by omega), count_30350]
private lemma count_30450 : Nat.count Nat.Prime 30450 = 3288 := by rw [step_pc 30400 50 4 pc_304a (by omega), count_30400]
private lemma count_30500 : Nat.count Nat.Prime 30500 = 3293 := by rw [step_pc 30450 50 5 pc_304b (by omega), count_30450]
private lemma count_30550 : Nat.count Nat.Prime 30550 = 3297 := by rw [step_pc 30500 50 4 pc_305a (by omega), count_30500]
private lemma count_30600 : Nat.count Nat.Prime 30600 = 3302 := by rw [step_pc 30550 50 5 pc_305b (by omega), count_30550]
private lemma count_30650 : Nat.count Nat.Prime 30650 = 3306 := by rw [step_pc 30600 50 4 pc_306a (by omega), count_30600]
private lemma count_30700 : Nat.count Nat.Prime 30700 = 3311 := by rw [step_pc 30650 50 5 pc_306b (by omega), count_30650]
private lemma count_30750 : Nat.count Nat.Prime 30750 = 3315 := by rw [step_pc 30700 50 4 pc_307a (by omega), count_30700]
private lemma count_30800 : Nat.count Nat.Prime 30800 = 3319 := by rw [step_pc 30750 50 4 pc_307b (by omega), count_30750]
private lemma count_30850 : Nat.count Nat.Prime 30850 = 3325 := by rw [step_pc 30800 50 6 pc_308a (by omega), count_30800]
private lemma count_30900 : Nat.count Nat.Prime 30900 = 3332 := by rw [step_pc 30850 50 7 pc_308b (by omega), count_30850]
private lemma count_30950 : Nat.count Nat.Prime 30950 = 3337 := by rw [step_pc 30900 50 5 pc_309a (by omega), count_30900]
private lemma count_31000 : Nat.count Nat.Prime 31000 = 3340 := by rw [step_pc 30950 50 3 pc_309b (by omega), count_30950]
private lemma count_31050 : Nat.count Nat.Prime 31050 = 3344 := by rw [step_pc 31000 50 4 pc_310a (by omega), count_31000]
private lemma count_31100 : Nat.count Nat.Prime 31100 = 3350 := by rw [step_pc 31050 50 6 pc_310b (by omega), count_31050]
private lemma count_31150 : Nat.count Nat.Prime 31150 = 3354 := by rw [step_pc 31100 50 4 pc_311a (by omega), count_31100]
private lemma count_31200 : Nat.count Nat.Prime 31200 = 3362 := by rw [step_pc 31150 50 8 pc_311b (by omega), count_31150]
private lemma count_31250 : Nat.count Nat.Prime 31250 = 3368 := by rw [step_pc 31200 50 6 pc_312a (by omega), count_31200]
private lemma count_31300 : Nat.count Nat.Prime 31300 = 3373 := by rw [step_pc 31250 50 5 pc_312b (by omega), count_31250]
private lemma count_31350 : Nat.count Nat.Prime 31350 = 3379 := by rw [step_pc 31300 50 6 pc_313a (by omega), count_31300]
private lemma count_31400 : Nat.count Nat.Prime 31400 = 3385 := by rw [step_pc 31350 50 6 pc_313b (by omega), count_31350]
private lemma count_31450 : Nat.count Nat.Prime 31450 = 3385 := by rw [step_pc 31400 50 0 pc_314a (by omega), count_31400]
private lemma count_31500 : Nat.count Nat.Prime 31500 = 3389 := by rw [step_pc 31450 50 4 pc_314b (by omega), count_31450]
private lemma count_31550 : Nat.count Nat.Prime 31550 = 3396 := by rw [step_pc 31500 50 7 pc_315a (by omega), count_31500]
private lemma count_31600 : Nat.count Nat.Prime 31600 = 3399 := by rw [step_pc 31550 50 3 pc_315b (by omega), count_31550]
private lemma count_31650 : Nat.count Nat.Prime 31650 = 3404 := by rw [step_pc 31600 50 5 pc_316a (by omega), count_31600]
private lemma count_31700 : Nat.count Nat.Prime 31700 = 3409 := by rw [step_pc 31650 50 5 pc_316b (by omega), count_31650]
private lemma count_31750 : Nat.count Nat.Prime 31750 = 3414 := by rw [step_pc 31700 50 5 pc_317a (by omega), count_31700]
private lemma count_31800 : Nat.count Nat.Prime 31800 = 3419 := by rw [step_pc 31750 50 5 pc_317b (by omega), count_31750]
private lemma count_31850 : Nat.count Nat.Prime 31850 = 3422 := by rw [step_pc 31800 50 3 pc_318a (by omega), count_31800]
private lemma count_31900 : Nat.count Nat.Prime 31900 = 3426 := by rw [step_pc 31850 50 4 pc_318b (by omega), count_31850]
private lemma count_31950 : Nat.count Nat.Prime 31950 = 3427 := by rw [step_pc 31900 50 1 pc_319a (by omega), count_31900]
private lemma count_32000 : Nat.count Nat.Prime 32000 = 3432 := by rw [step_pc 31950 50 5 pc_319b (by omega), count_31950]
private lemma count_32050 : Nat.count Nat.Prime 32050 = 3436 := by rw [step_pc 32000 50 4 pc_320a (by omega), count_32000]
private lemma count_32100 : Nat.count Nat.Prime 32100 = 3445 := by rw [step_pc 32050 50 9 pc_320b (by omega), count_32050]
private lemma count_32150 : Nat.count Nat.Prime 32150 = 3449 := by rw [step_pc 32100 50 4 pc_321a (by omega), count_32100]
private lemma count_32200 : Nat.count Nat.Prime 32200 = 3454 := by rw [step_pc 32150 50 5 pc_321b (by omega), count_32150]
private lemma count_32250 : Nat.count Nat.Prime 32250 = 3458 := by rw [step_pc 32200 50 4 pc_322a (by omega), count_32200]
private lemma count_32300 : Nat.count Nat.Prime 32300 = 3463 := by rw [step_pc 32250 50 5 pc_322b (by omega), count_32250]
private lemma count_32350 : Nat.count Nat.Prime 32350 = 3469 := by rw [step_pc 32300 50 6 pc_323a (by omega), count_32300]
private lemma count_32400 : Nat.count Nat.Prime 32400 = 3476 := by rw [step_pc 32350 50 7 pc_323b (by omega), count_32350]
private lemma count_32450 : Nat.count Nat.Prime 32450 = 3483 := by rw [step_pc 32400 50 7 pc_324a (by omega), count_32400]
private lemma count_32500 : Nat.count Nat.Prime 32500 = 3487 := by rw [step_pc 32450 50 4 pc_324b (by omega), count_32450]
private lemma count_32550 : Nat.count Nat.Prime 32550 = 3492 := by rw [step_pc 32500 50 5 pc_325a (by omega), count_32500]
private lemma count_32600 : Nat.count Nat.Prime 32600 = 3498 := by rw [step_pc 32550 50 6 pc_325b (by omega), count_32550]
private lemma count_32650 : Nat.count Nat.Prime 32650 = 3504 := by rw [step_pc 32600 50 6 pc_326a (by omega), count_32600]
private lemma count_32700 : Nat.count Nat.Prime 32700 = 3507 := by rw [step_pc 32650 50 3 pc_326b (by omega), count_32650]
private lemma count_32750 : Nat.count Nat.Prime 32750 = 3512 := by rw [step_pc 32700 50 5 pc_327a (by omega), count_32700]
private lemma count_32800 : Nat.count Nat.Prime 32800 = 3517 := by rw [step_pc 32750 50 5 pc_327b (by omega), count_32750]
private lemma count_32850 : Nat.count Nat.Prime 32850 = 3523 := by rw [step_pc 32800 50 6 pc_328a (by omega), count_32800]
private lemma count_32900 : Nat.count Nat.Prime 32900 = 3525 := by rw [step_pc 32850 50 2 pc_328b (by omega), count_32850]
private lemma count_32950 : Nat.count Nat.Prime 32950 = 3531 := by rw [step_pc 32900 50 6 pc_329a (by omega), count_32900]
private lemma count_33000 : Nat.count Nat.Prime 33000 = 3538 := by rw [step_pc 32950 50 7 pc_329b (by omega), count_32950]
private lemma count_33050 : Nat.count Nat.Prime 33050 = 3543 := by rw [step_pc 33000 50 5 pc_330a (by omega), count_33000]
private lemma count_33100 : Nat.count Nat.Prime 33100 = 3548 := by rw [step_pc 33050 50 5 pc_330b (by omega), count_33050]
private lemma count_33150 : Nat.count Nat.Prime 33150 = 3552 := by rw [step_pc 33100 50 4 pc_331a (by omega), count_33100]
private lemma count_33200 : Nat.count Nat.Prime 33200 = 3558 := by rw [step_pc 33150 50 6 pc_331b (by omega), count_33150]
private lemma count_33250 : Nat.count Nat.Prime 33250 = 3562 := by rw [step_pc 33200 50 4 pc_332a (by omega), count_33200]
private lemma count_33300 : Nat.count Nat.Prime 33300 = 3564 := by rw [step_pc 33250 50 2 pc_332b (by omega), count_33250]
private lemma count_33350 : Nat.count Nat.Prime 33350 = 3572 := by rw [step_pc 33300 50 8 pc_333a (by omega), count_33300]
private lemma count_33400 : Nat.count Nat.Prime 33400 = 3576 := by rw [step_pc 33350 50 4 pc_333b (by omega), count_33350]
private lemma count_33450 : Nat.count Nat.Prime 33450 = 3580 := by rw [step_pc 33400 50 4 pc_334a (by omega), count_33400]
private lemma count_33500 : Nat.count Nat.Prime 33500 = 3586 := by rw [step_pc 33450 50 6 pc_334b (by omega), count_33450]
private lemma count_33550 : Nat.count Nat.Prime 33550 = 3591 := by rw [step_pc 33500 50 5 pc_335a (by omega), count_33500]
private lemma count_33600 : Nat.count Nat.Prime 33600 = 3598 := by rw [step_pc 33550 50 7 pc_335b (by omega), count_33550]
private lemma count_33650 : Nat.count Nat.Prime 33650 = 3607 := by rw [step_pc 33600 50 9 pc_336a (by omega), count_33600]
private lemma count_33700 : Nat.count Nat.Prime 33700 = 3608 := by rw [step_pc 33650 50 1 pc_336b (by omega), count_33650]
private lemma count_33750 : Nat.count Nat.Prime 33750 = 3613 := by rw [step_pc 33700 50 5 pc_337a (by omega), count_33700]
private lemma count_33800 : Nat.count Nat.Prime 33800 = 3620 := by rw [step_pc 33750 50 7 pc_337b (by omega), count_33750]
private lemma count_33850 : Nat.count Nat.Prime 33850 = 3624 := by rw [step_pc 33800 50 4 pc_338a (by omega), count_33800]
private lemma count_33900 : Nat.count Nat.Prime 33900 = 3630 := by rw [step_pc 33850 50 6 pc_338b (by omega), count_33850]
private lemma count_33950 : Nat.count Nat.Prime 33950 = 3635 := by rw [step_pc 33900 50 5 pc_339a (by omega), count_33900]
private lemma count_34000 : Nat.count Nat.Prime 34000 = 3638 := by rw [step_pc 33950 50 3 pc_339b (by omega), count_33950]
private lemma count_34050 : Nat.count Nat.Prime 34050 = 3642 := by rw [step_pc 34000 50 4 pc_340a (by omega), count_34000]
private lemma count_34100 : Nat.count Nat.Prime 34100 = 3644 := by rw [step_pc 34050 50 2 pc_340b (by omega), count_34050]
private lemma count_34150 : Nat.count Nat.Prime 34150 = 3649 := by rw [step_pc 34100 50 5 pc_341a (by omega), count_34100]
private lemma count_34200 : Nat.count Nat.Prime 34200 = 3653 := by rw [step_pc 34150 50 4 pc_341b (by omega), count_34150]
private lemma count_34250 : Nat.count Nat.Prime 34250 = 3657 := by rw [step_pc 34200 50 4 pc_342a (by omega), count_34200]
private lemma count_34300 : Nat.count Nat.Prime 34300 = 3664 := by rw [step_pc 34250 50 7 pc_342b (by omega), count_34250]
private lemma count_34350 : Nat.count Nat.Prime 34350 = 3670 := by rw [step_pc 34300 50 6 pc_343a (by omega), count_34300]
private lemma count_34400 : Nat.count Nat.Prime 34400 = 3675 := by rw [step_pc 34350 50 5 pc_343b (by omega), count_34350]
private lemma count_34450 : Nat.count Nat.Prime 34450 = 3679 := by rw [step_pc 34400 50 4 pc_344a (by omega), count_34400]
private lemma count_34500 : Nat.count Nat.Prime 34500 = 3685 := by rw [step_pc 34450 50 6 pc_344b (by omega), count_34450]
private lemma count_34550 : Nat.count Nat.Prime 34550 = 3692 := by rw [step_pc 34500 50 7 pc_345a (by omega), count_34500]
private lemma count_34600 : Nat.count Nat.Prime 34600 = 3695 := by rw [step_pc 34550 50 3 pc_345b (by omega), count_34550]
private lemma count_34650 : Nat.count Nat.Prime 34650 = 3700 := by rw [step_pc 34600 50 5 pc_346a (by omega), count_34600]
private lemma count_34700 : Nat.count Nat.Prime 34700 = 3706 := by rw [step_pc 34650 50 6 pc_346b (by omega), count_34650]
private lemma count_34750 : Nat.count Nat.Prime 34750 = 3711 := by rw [step_pc 34700 50 5 pc_347a (by omega), count_34700]
private lemma count_34800 : Nat.count Nat.Prime 34800 = 3715 := by rw [step_pc 34750 50 4 pc_347b (by omega), count_34750]
private lemma count_34850 : Nat.count Nat.Prime 34850 = 3721 := by rw [step_pc 34800 50 6 pc_348a (by omega), count_34800]
private lemma count_34900 : Nat.count Nat.Prime 34900 = 3725 := by rw [step_pc 34850 50 4 pc_348b (by omega), count_34850]
private lemma count_34950 : Nat.count Nat.Prime 34950 = 3729 := by rw [step_pc 34900 50 4 pc_349a (by omega), count_34900]
private lemma count_35000 : Nat.count Nat.Prime 35000 = 3732 := by rw [step_pc 34950 50 3 pc_349b (by omega), count_34950]
private lemma count_35050 : Nat.count Nat.Prime 35050 = 3734 := by rw [step_pc 35000 50 2 pc_350a (by omega), count_35000]
private lemma count_35100 : Nat.count Nat.Prime 35100 = 3742 := by rw [step_pc 35050 50 8 pc_350b (by omega), count_35050]
private lemma count_35150 : Nat.count Nat.Prime 35150 = 3748 := by rw [step_pc 35100 50 6 pc_351a (by omega), count_35100]
private lemma count_35200 : Nat.count Nat.Prime 35200 = 3751 := by rw [step_pc 35150 50 3 pc_351b (by omega), count_35150]
private lemma count_35250 : Nat.count Nat.Prime 35250 = 3754 := by rw [step_pc 35200 50 3 pc_352a (by omega), count_35200]
private lemma count_35300 : Nat.count Nat.Prime 35300 = 3760 := by rw [step_pc 35250 50 6 pc_352b (by omega), count_35250]
private lemma count_35350 : Nat.count Nat.Prime 35350 = 3765 := by rw [step_pc 35300 50 5 pc_353a (by omega), count_35300]
private lemma count_35400 : Nat.count Nat.Prime 35400 = 3769 := by rw [step_pc 35350 50 4 pc_353b (by omega), count_35350]
private lemma count_35450 : Nat.count Nat.Prime 35450 = 3776 := by rw [step_pc 35400 50 7 pc_354a (by omega), count_35400]
private lemma count_35500 : Nat.count Nat.Prime 35500 = 3778 := by rw [step_pc 35450 50 2 pc_354b (by omega), count_35450]
private lemma count_35550 : Nat.count Nat.Prime 35550 = 3786 := by rw [step_pc 35500 50 8 pc_355a (by omega), count_35500]
private lemma count_35600 : Nat.count Nat.Prime 35600 = 3791 := by rw [step_pc 35550 50 5 pc_355b (by omega), count_35550]
private lemma count_35650 : Nat.count Nat.Prime 35650 = 3793 := by rw [step_pc 35600 50 2 pc_356a (by omega), count_35600]
private lemma count_35700 : Nat.count Nat.Prime 35700 = 3795 := by rw [step_pc 35650 50 2 pc_356b (by omega), count_35650]
private lemma count_35750 : Nat.count Nat.Prime 35750 = 3798 := by rw [step_pc 35700 50 3 pc_357a (by omega), count_35700]
private lemma count_35800 : Nat.count Nat.Prime 35800 = 3802 := by rw [step_pc 35750 50 4 pc_357b (by omega), count_35750]
private lemma count_35850 : Nat.count Nat.Prime 35850 = 3808 := by rw [step_pc 35800 50 6 pc_358a (by omega), count_35800]
private lemma count_35900 : Nat.count Nat.Prime 35900 = 3814 := by rw [step_pc 35850 50 6 pc_358b (by omega), count_35850]
private lemma count_35950 : Nat.count Nat.Prime 35950 = 3817 := by rw [step_pc 35900 50 3 pc_359a (by omega), count_35900]
private lemma count_36000 : Nat.count Nat.Prime 36000 = 3824 := by rw [step_pc 35950 50 7 pc_359b (by omega), count_35950]
private lemma count_36050 : Nat.count Nat.Prime 36050 = 3829 := by rw [step_pc 36000 50 5 pc_360a (by omega), count_36000]
private lemma count_36100 : Nat.count Nat.Prime 36100 = 3834 := by rw [step_pc 36050 50 5 pc_360b (by omega), count_36050]
private lemma count_36150 : Nat.count Nat.Prime 36150 = 3838 := by rw [step_pc 36100 50 4 pc_361a (by omega), count_36100]
private lemma count_36200 : Nat.count Nat.Prime 36200 = 3842 := by rw [step_pc 36150 50 4 pc_361b (by omega), count_36150]
private lemma count_36250 : Nat.count Nat.Prime 36250 = 3846 := by rw [step_pc 36200 50 4 pc_362a (by omega), count_36200]
private lemma count_36300 : Nat.count Nat.Prime 36300 = 3852 := by rw [step_pc 36250 50 6 pc_362b (by omega), count_36250]
private lemma count_36350 : Nat.count Nat.Prime 36350 = 3857 := by rw [step_pc 36300 50 5 pc_363a (by omega), count_36300]
private lemma count_36400 : Nat.count Nat.Prime 36400 = 3861 := by rw [step_pc 36350 50 4 pc_363b (by omega), count_36350]
private lemma count_36450 : Nat.count Nat.Prime 36450 = 3862 := by rw [step_pc 36400 50 1 pc_364a (by omega), count_36400]
private lemma count_36500 : Nat.count Nat.Prime 36500 = 3870 := by rw [step_pc 36450 50 8 pc_364b (by omega), count_36450]
private lemma count_36550 : Nat.count Nat.Prime 36550 = 3874 := by rw [step_pc 36500 50 4 pc_365a (by omega), count_36500]
private lemma count_36600 : Nat.count Nat.Prime 36600 = 3881 := by rw [step_pc 36550 50 7 pc_365b (by omega), count_36550]
private lemma count_36650 : Nat.count Nat.Prime 36650 = 3885 := by rw [step_pc 36600 50 4 pc_366a (by omega), count_36600]
private lemma count_36700 : Nat.count Nat.Prime 36700 = 3891 := by rw [step_pc 36650 50 6 pc_366b (by omega), count_36650]
private lemma count_36750 : Nat.count Nat.Prime 36750 = 3896 := by rw [step_pc 36700 50 5 pc_367a (by omega), count_36700]
private lemma count_36800 : Nat.count Nat.Prime 36800 = 3903 := by rw [step_pc 36750 50 7 pc_367b (by omega), count_36750]
private lemma count_36850 : Nat.count Nat.Prime 36850 = 3907 := by rw [step_pc 36800 50 4 pc_368a (by omega), count_36800]
private lemma count_36900 : Nat.count Nat.Prime 36900 = 3912 := by rw [step_pc 36850 50 5 pc_368b (by omega), count_36850]
private lemma count_36950 : Nat.count Nat.Prime 36950 = 3920 := by rw [step_pc 36900 50 8 pc_369a (by omega), count_36900]
private lemma count_37000 : Nat.count Nat.Prime 37000 = 3923 := by rw [step_pc 36950 50 3 pc_369b (by omega), count_36950]
private lemma count_37050 : Nat.count Nat.Prime 37050 = 3929 := by rw [step_pc 37000 50 6 pc_370a (by omega), count_37000]
private lemma count_37100 : Nat.count Nat.Prime 37100 = 3933 := by rw [step_pc 37050 50 4 pc_370b (by omega), count_37050]
private lemma count_37150 : Nat.count Nat.Prime 37150 = 3936 := by rw [step_pc 37100 50 3 pc_371a (by omega), count_37100]
private lemma count_37200 : Nat.count Nat.Prime 37200 = 3941 := by rw [step_pc 37150 50 5 pc_371b (by omega), count_37150]
private lemma count_37250 : Nat.count Nat.Prime 37250 = 3945 := by rw [step_pc 37200 50 4 pc_372a (by omega), count_37200]
private lemma count_37300 : Nat.count Nat.Prime 37300 = 3948 := by rw [step_pc 37250 50 3 pc_372b (by omega), count_37250]
private lemma count_37350 : Nat.count Nat.Prime 37350 = 3954 := by rw [step_pc 37300 50 6 pc_373a (by omega), count_37300]
private lemma count_37400 : Nat.count Nat.Prime 37400 = 3960 := by rw [step_pc 37350 50 6 pc_373b (by omega), count_37350]
private lemma count_37450 : Nat.count Nat.Prime 37450 = 3964 := by rw [step_pc 37400 50 4 pc_374a (by omega), count_37400]
private lemma count_37500 : Nat.count Nat.Prime 37500 = 3968 := by rw [step_pc 37450 50 4 pc_374b (by omega), count_37450]
private lemma count_37550 : Nat.count Nat.Prime 37550 = 3976 := by rw [step_pc 37500 50 8 pc_375a (by omega), count_37500]
private lemma count_37600 : Nat.count Nat.Prime 37600 = 3983 := by rw [step_pc 37550 50 7 pc_375b (by omega), count_37550]
private lemma count_37650 : Nat.count Nat.Prime 37650 = 3988 := by rw [step_pc 37600 50 5 pc_376a (by omega), count_37600]
private lemma count_37700 : Nat.count Nat.Prime 37700 = 3993 := by rw [step_pc 37650 50 5 pc_376b (by omega), count_37650]
private lemma count_37750 : Nat.count Nat.Prime 37750 = 3995 := by rw [step_pc 37700 50 2 pc_377a (by omega), count_37700]
private lemma count_37800 : Nat.count Nat.Prime 37800 = 3998 := by rw [step_pc 37750 50 3 pc_377b (by omega), count_37750]
private lemma count_37850 : Nat.count Nat.Prime 37850 = 4002 := by rw [step_pc 37800 50 4 pc_378a (by omega), count_37800]
private lemma count_37900 : Nat.count Nat.Prime 37900 = 4008 := by rw [step_pc 37850 50 6 pc_378b (by omega), count_37850]
private lemma count_37950 : Nat.count Nat.Prime 37950 = 4009 := by rw [step_pc 37900 50 1 pc_379a (by omega), count_37900]
private lemma count_38000 : Nat.count Nat.Prime 38000 = 4017 := by rw [step_pc 37950 50 8 pc_379b (by omega), count_37950]
private lemma count_38050 : Nat.count Nat.Prime 38050 = 4020 := by rw [step_pc 38000 50 3 pc_380a (by omega), count_38000]
private lemma count_38100 : Nat.count Nat.Prime 38100 = 4023 := by rw [step_pc 38050 50 3 pc_380b (by omega), count_38050]
private lemma count_38150 : Nat.count Nat.Prime 38150 = 4026 := by rw [step_pc 38100 50 3 pc_381a (by omega), count_38100]
private lemma count_38200 : Nat.count Nat.Prime 38200 = 4032 := by rw [step_pc 38150 50 6 pc_381b (by omega), count_38150]
private lemma count_38250 : Nat.count Nat.Prime 38250 = 4037 := by rw [step_pc 38200 50 5 pc_382a (by omega), count_38200]
private lemma count_38300 : Nat.count Nat.Prime 38300 = 4042 := by rw [step_pc 38250 50 5 pc_382b (by omega), count_38250]
private lemma count_38350 : Nat.count Nat.Prime 38350 = 4048 := by rw [step_pc 38300 50 6 pc_383a (by omega), count_38300]
private lemma count_38400 : Nat.count Nat.Prime 38400 = 4052 := by rw [step_pc 38350 50 4 pc_383b (by omega), count_38350]
private lemma count_38450 : Nat.count Nat.Prime 38450 = 4055 := by rw [step_pc 38400 50 3 pc_384a (by omega), count_38400]
private lemma count_38500 : Nat.count Nat.Prime 38500 = 4058 := by rw [step_pc 38450 50 3 pc_384b (by omega), count_38450]
private lemma count_38550 : Nat.count Nat.Prime 38550 = 4060 := by rw [step_pc 38500 50 2 pc_385a (by omega), count_38500]
private lemma count_38600 : Nat.count Nat.Prime 38600 = 4065 := by rw [step_pc 38550 50 5 pc_385b (by omega), count_38550]
private lemma count_38650 : Nat.count Nat.Prime 38650 = 4070 := by rw [step_pc 38600 50 5 pc_386a (by omega), count_38600]
private lemma count_38700 : Nat.count Nat.Prime 38700 = 4077 := by rw [step_pc 38650 50 7 pc_386b (by omega), count_38650]
private lemma count_38750 : Nat.count Nat.Prime 38750 = 4085 := by rw [step_pc 38700 50 8 pc_387a (by omega), count_38700]
private lemma count_38800 : Nat.count Nat.Prime 38800 = 4088 := by rw [step_pc 38750 50 3 pc_387b (by omega), count_38750]
private lemma count_38850 : Nat.count Nat.Prime 38850 = 4092 := by rw [step_pc 38800 50 4 pc_388a (by omega), count_38800]
private lemma count_38900 : Nat.count Nat.Prime 38900 = 4097 := by rw [step_pc 38850 50 5 pc_388b (by omega), count_38850]
private lemma count_38950 : Nat.count Nat.Prime 38950 = 4102 := by rw [step_pc 38900 50 5 pc_389a (by omega), count_38900]
private lemma count_39000 : Nat.count Nat.Prime 39000 = 4107 := by rw [step_pc 38950 50 5 pc_389b (by omega), count_38950]
private lemma count_39050 : Nat.count Nat.Prime 39050 = 4112 := by rw [step_pc 39000 50 5 pc_390a (by omega), count_39000]
private lemma count_39100 : Nat.count Nat.Prime 39100 = 4115 := by rw [step_pc 39050 50 3 pc_390b (by omega), count_39050]
private lemma count_39150 : Nat.count Nat.Prime 39150 = 4121 := by rw [step_pc 39100 50 6 pc_391a (by omega), count_39100]
private lemma count_39200 : Nat.count Nat.Prime 39200 = 4127 := by rw [step_pc 39150 50 6 pc_391b (by omega), count_39150]
private lemma count_39250 : Nat.count Nat.Prime 39250 = 4134 := by rw [step_pc 39200 50 7 pc_392a (by omega), count_39200]
private lemma count_39300 : Nat.count Nat.Prime 39300 = 4136 := by rw [step_pc 39250 50 2 pc_392b (by omega), count_39250]
private lemma count_39350 : Nat.count Nat.Prime 39350 = 4142 := by rw [step_pc 39300 50 6 pc_393a (by omega), count_39300]
private lemma count_39400 : Nat.count Nat.Prime 39400 = 4148 := by rw [step_pc 39350 50 6 pc_393b (by omega), count_39350]
private lemma count_39450 : Nat.count Nat.Prime 39450 = 4152 := by rw [step_pc 39400 50 4 pc_394a (by omega), count_39400]
private lemma count_39500 : Nat.count Nat.Prime 39500 = 4155 := by rw [step_pc 39450 50 3 pc_394b (by omega), count_39450]
private lemma count_39550 : Nat.count Nat.Prime 39550 = 4160 := by rw [step_pc 39500 50 5 pc_395a (by omega), count_39500]
private lemma count_39600 : Nat.count Nat.Prime 39600 = 4164 := by rw [step_pc 39550 50 4 pc_395b (by omega), count_39550]
private lemma count_39650 : Nat.count Nat.Prime 39650 = 4168 := by rw [step_pc 39600 50 4 pc_396a (by omega), count_39600]
private lemma count_39700 : Nat.count Nat.Prime 39700 = 4172 := by rw [step_pc 39650 50 4 pc_396b (by omega), count_39650]
private lemma count_39750 : Nat.count Nat.Prime 39750 = 4178 := by rw [step_pc 39700 50 6 pc_397a (by omega), count_39700]
private lemma count_39800 : Nat.count Nat.Prime 39800 = 4183 := by rw [step_pc 39750 50 5 pc_397b (by omega), count_39750]
private lemma count_39850 : Nat.count Nat.Prime 39850 = 4189 := by rw [step_pc 39800 50 6 pc_398a (by omega), count_39800]
private lemma count_39900 : Nat.count Nat.Prime 39900 = 4195 := by rw [step_pc 39850 50 6 pc_398b (by omega), count_39850]
private lemma count_39950 : Nat.count Nat.Prime 39950 = 4198 := by rw [step_pc 39900 50 3 pc_399a (by omega), count_39900]
private lemma count_40000 : Nat.count Nat.Prime 40000 = 4203 := by rw [step_pc 39950 50 5 pc_399b (by omega), count_39950]
private lemma count_40050 : Nat.count Nat.Prime 40050 = 4208 := by rw [step_pc 40000 50 5 pc_400a (by omega), count_40000]
private lemma count_40100 : Nat.count Nat.Prime 40100 = 4212 := by rw [step_pc 40050 50 4 pc_400b (by omega), count_40050]
private lemma count_40150 : Nat.count Nat.Prime 40150 = 4216 := by rw [step_pc 40100 50 4 pc_401a (by omega), count_40100]
private lemma count_40200 : Nat.count Nat.Prime 40200 = 4223 := by rw [step_pc 40150 50 7 pc_401b (by omega), count_40150]
private lemma count_40250 : Nat.count Nat.Prime 40250 = 4227 := by rw [step_pc 40200 50 4 pc_402a (by omega), count_40200]
private lemma count_40300 : Nat.count Nat.Prime 40300 = 4231 := by rw [step_pc 40250 50 4 pc_402b (by omega), count_40250]
private lemma count_40350 : Nat.count Nat.Prime 40350 = 4232 := by rw [step_pc 40300 50 1 pc_403a (by omega), count_40300]
private lemma count_40400 : Nat.count Nat.Prime 40400 = 4236 := by rw [step_pc 40350 50 4 pc_403b (by omega), count_40350]
private lemma count_40450 : Nat.count Nat.Prime 40450 = 4240 := by rw [step_pc 40400 50 4 pc_404a (by omega), count_40400]
private lemma count_40500 : Nat.count Nat.Prime 40500 = 4246 := by rw [step_pc 40450 50 6 pc_404b (by omega), count_40450]
private lemma count_40550 : Nat.count Nat.Prime 40550 = 4251 := by rw [step_pc 40500 50 5 pc_405a (by omega), count_40500]
private lemma count_40600 : Nat.count Nat.Prime 40600 = 4256 := by rw [step_pc 40550 50 5 pc_405b (by omega), count_40550]
private lemma count_40650 : Nat.count Nat.Prime 40650 = 4260 := by rw [step_pc 40600 50 4 pc_406a (by omega), count_40600]
private lemma count_40700 : Nat.count Nat.Prime 40700 = 4263 := by rw [step_pc 40650 50 3 pc_406b (by omega), count_40650]
private lemma count_40750 : Nat.count Nat.Prime 40750 = 4265 := by rw [step_pc 40700 50 2 pc_407a (by omega), count_40700]
private lemma count_40800 : Nat.count Nat.Prime 40800 = 4270 := by rw [step_pc 40750 50 5 pc_407b (by omega), count_40750]
private lemma count_40850 : Nat.count Nat.Prime 40850 = 4278 := by rw [step_pc 40800 50 8 pc_408a (by omega), count_40800]
private lemma count_40900 : Nat.count Nat.Prime 40900 = 4283 := by rw [step_pc 40850 50 5 pc_408b (by omega), count_40850]
private lemma count_40950 : Nat.count Nat.Prime 40950 = 4288 := by rw [step_pc 40900 50 5 pc_409a (by omega), count_40900]
private lemma count_41000 : Nat.count Nat.Prime 41000 = 4291 := by rw [step_pc 40950 50 3 pc_409b (by omega), count_40950]
private lemma count_41050 : Nat.count Nat.Prime 41050 = 4296 := by rw [step_pc 41000 50 5 pc_410a (by omega), count_41000]
private lemma count_41100 : Nat.count Nat.Prime 41100 = 4300 := by rw [step_pc 41050 50 4 pc_410b (by omega), count_41050]
private lemma count_41150 : Nat.count Nat.Prime 41150 = 4306 := by rw [step_pc 41100 50 6 pc_411a (by omega), count_41100]
private lemma count_41200 : Nat.count Nat.Prime 41200 = 4311 := by rw [step_pc 41150 50 5 pc_411b (by omega), count_41150]
private lemma count_41250 : Nat.count Nat.Prime 41250 = 4319 := by rw [step_pc 41200 50 8 pc_412a (by omega), count_41200]
private lemma count_41300 : Nat.count Nat.Prime 41300 = 4324 := by rw [step_pc 41250 50 5 pc_412b (by omega), count_41250]
private lemma count_41350 : Nat.count Nat.Prime 41350 = 4326 := by rw [step_pc 41300 50 2 pc_413a (by omega), count_41300]
private lemma count_41400 : Nat.count Nat.Prime 41400 = 4332 := by rw [step_pc 41350 50 6 pc_413b (by omega), count_41350]
private lemma count_41450 : Nat.count Nat.Prime 41450 = 4335 := by rw [step_pc 41400 50 3 pc_414a (by omega), count_41400]
private lemma count_41500 : Nat.count Nat.Prime 41500 = 4339 := by rw [step_pc 41450 50 4 pc_414b (by omega), count_41450]
private lemma count_41550 : Nat.count Nat.Prime 41550 = 4346 := by rw [step_pc 41500 50 7 pc_415a (by omega), count_41500]
private lemma count_41600 : Nat.count Nat.Prime 41600 = 4349 := by rw [step_pc 41550 50 3 pc_415b (by omega), count_41550]
private lemma count_41650 : Nat.count Nat.Prime 41650 = 4357 := by rw [step_pc 41600 50 8 pc_416a (by omega), count_41600]
private lemma count_41700 : Nat.count Nat.Prime 41700 = 4362 := by rw [step_pc 41650 50 5 pc_416b (by omega), count_41650]
private lemma count_41750 : Nat.count Nat.Prime 41750 = 4365 := by rw [step_pc 41700 50 3 pc_417a (by omega), count_41700]
private lemma count_41800 : Nat.count Nat.Prime 41800 = 4369 := by rw [step_pc 41750 50 4 pc_417b (by omega), count_41750]
private lemma count_41850 : Nat.count Nat.Prime 41850 = 4374 := by rw [step_pc 41800 50 5 pc_418a (by omega), count_41800]
private lemma count_41900 : Nat.count Nat.Prime 41900 = 4380 := by rw [step_pc 41850 50 6 pc_418b (by omega), count_41850]
private lemma count_41950 : Nat.count Nat.Prime 41950 = 4385 := by rw [step_pc 41900 50 5 pc_419a (by omega), count_41900]
private lemma count_42000 : Nat.count Nat.Prime 42000 = 4392 := by rw [step_pc 41950 50 7 pc_419b (by omega), count_41950]
private lemma count_42050 : Nat.count Nat.Prime 42050 = 4397 := by rw [step_pc 42000 50 5 pc_420a (by omega), count_42000]
private lemma count_42100 : Nat.count Nat.Prime 42100 = 4402 := by rw [step_pc 42050 50 5 pc_420b (by omega), count_42050]
private lemma count_42150 : Nat.count Nat.Prime 42150 = 4405 := by rw [step_pc 42100 50 3 pc_421a (by omega), count_42100]
private lemma count_42200 : Nat.count Nat.Prime 42200 = 4412 := by rw [step_pc 42150 50 7 pc_421b (by omega), count_42150]
private lemma count_42250 : Nat.count Nat.Prime 42250 = 4417 := by rw [step_pc 42200 50 5 pc_422a (by omega), count_42200]
private lemma count_42300 : Nat.count Nat.Prime 42300 = 4422 := by rw [step_pc 42250 50 5 pc_422b (by omega), count_42250]
private lemma count_42350 : Nat.count Nat.Prime 42350 = 4427 := by rw [step_pc 42300 50 5 pc_423a (by omega), count_42300]
private lemma count_42400 : Nat.count Nat.Prime 42400 = 4432 := by rw [step_pc 42350 50 5 pc_423b (by omega), count_42350]
private lemma count_42450 : Nat.count Nat.Prime 42450 = 4438 := by rw [step_pc 42400 50 6 pc_424a (by omega), count_42400]
private lemma count_42500 : Nat.count Nat.Prime 42500 = 4447 := by rw [step_pc 42450 50 9 pc_424b (by omega), count_42450]
private lemma count_42550 : Nat.count Nat.Prime 42550 = 4449 := by rw [step_pc 42500 50 2 pc_425a (by omega), count_42500]
private lemma count_42600 : Nat.count Nat.Prime 42600 = 4454 := by rw [step_pc 42550 50 5 pc_425b (by omega), count_42550]
private lemma count_42650 : Nat.count Nat.Prime 42650 = 4458 := by rw [step_pc 42600 50 4 pc_426a (by omega), count_42600]
private lemma count_42700 : Nat.count Nat.Prime 42700 = 4463 := by rw [step_pc 42650 50 5 pc_426b (by omega), count_42650]
private lemma count_42750 : Nat.count Nat.Prime 42750 = 4470 := by rw [step_pc 42700 50 7 pc_427a (by omega), count_42700]
private lemma count_42800 : Nat.count Nat.Prime 42800 = 4476 := by rw [step_pc 42750 50 6 pc_427b (by omega), count_42750]
private lemma count_42850 : Nat.count Nat.Prime 42850 = 4480 := by rw [step_pc 42800 50 4 pc_428a (by omega), count_42800]
private lemma count_42900 : Nat.count Nat.Prime 42900 = 4484 := by rw [step_pc 42850 50 4 pc_428b (by omega), count_42850]
private lemma count_42950 : Nat.count Nat.Prime 42950 = 4489 := by rw [step_pc 42900 50 5 pc_429a (by omega), count_42900]
private lemma count_43000 : Nat.count Nat.Prime 43000 = 4494 := by rw [step_pc 42950 50 5 pc_429b (by omega), count_42950]
private lemma count_43050 : Nat.count Nat.Prime 43050 = 4499 := by rw [step_pc 43000 50 5 pc_430a (by omega), count_43000]
private lemma count_43100 : Nat.count Nat.Prime 43100 = 4503 := by rw [step_pc 43050 50 4 pc_430b (by omega), count_43050]
private lemma count_43150 : Nat.count Nat.Prime 43150 = 4506 := by rw [step_pc 43100 50 3 pc_431a (by omega), count_43100]
private lemma count_43200 : Nat.count Nat.Prime 43200 = 4510 := by rw [step_pc 43150 50 4 pc_431b (by omega), count_43150]
private lemma count_43250 : Nat.count Nat.Prime 43250 = 4514 := by rw [step_pc 43200 50 4 pc_432a (by omega), count_43200]
private lemma count_43300 : Nat.count Nat.Prime 43300 = 4518 := by rw [step_pc 43250 50 4 pc_432b (by omega), count_43250]
private lemma count_43350 : Nat.count Nat.Prime 43350 = 4522 := by rw [step_pc 43300 50 4 pc_433a (by omega), count_43300]
private lemma count_43400 : Nat.count Nat.Prime 43400 = 4525 := by rw [step_pc 43350 50 3 pc_433b (by omega), count_43350]
private lemma count_43450 : Nat.count Nat.Prime 43450 = 4529 := by rw [step_pc 43400 50 4 pc_434a (by omega), count_43400]
private lemma count_43500 : Nat.count Nat.Prime 43500 = 4534 := by rw [step_pc 43450 50 5 pc_434b (by omega), count_43450]
private lemma count_43550 : Nat.count Nat.Prime 43550 = 4537 := by rw [step_pc 43500 50 3 pc_435a (by omega), count_43500]
private lemma count_43600 : Nat.count Nat.Prime 43600 = 4542 := by rw [step_pc 43550 50 5 pc_435b (by omega), count_43550]
private lemma count_43650 : Nat.count Nat.Prime 43650 = 4548 := by rw [step_pc 43600 50 6 pc_436a (by omega), count_43600]
private lemma count_43700 : Nat.count Nat.Prime 43700 = 4552 := by rw [step_pc 43650 50 4 pc_436b (by omega), count_43650]
private lemma count_43750 : Nat.count Nat.Prime 43750 = 4555 := by rw [step_pc 43700 50 3 pc_437a (by omega), count_43700]
private lemma count_43800 : Nat.count Nat.Prime 43800 = 4563 := by rw [step_pc 43750 50 8 pc_437b (by omega), count_43750]
private def bc0 : List ℕ := [0, 25, 46, 62, 78, 95, 109, 125, 139, 154, 168, 184, 196, 211, 222, 239, 251, 266, 278, 290, 303, 317, 327, 342, 357, 367, 378, 393, 407, 419, 430, 442, 452, 463, 478, 489, 503, 516, 528, 539, 550, 565, 574, 590, 599, 610, 622, 634, 646, 654]
private def bc1 : List ℕ := [669, 681, 692, 702, 712, 725, 738, 750, 760, 776, 783, 795, 806, 819, 834, 842, 853, 863, 875, 887, 900, 909, 919, 930, 939, 950, 965, 977, 987, 997, 1007, 1018, 1028, 1042, 1051, 1059, 1071, 1084, 1095, 1108, 1117, 1128, 1140, 1151, 1162, 1177, 1184, 1197, 1208, 1220]
private def bc2 : List ℕ := [1229, 1240, 1252, 1262, 1274, 1284, 1292, 1304, 1315, 1325, 1335, 1345, 1356, 1366, 1376, 1387, 1396, 1404, 1413, 1425, 1438, 1447, 1458, 1470, 1479, 1492, 1504, 1516, 1526, 1535, 1547, 1558, 1570, 1579, 1589, 1600, 1608, 1620, 1632, 1641, 1652, 1662, 1670, 1677, 1686, 1698, 1710, 1720, 1734, 1746]
private def bc3 : List ℕ := [1754, 1763, 1775, 1787, 1799, 1810, 1818, 1831, 1843, 1852, 1862, 1874, 1883, 1891, 1900, 1912, 1919, 1932, 1939, 1948, 1960, 1971, 1980, 1989, 2001, 2014, 2024, 2032, 2042, 2050, 2064, 2074, 2085, 2096, 2107, 2118, 2128, 2134, 2145, 2150, 2158, 2169, 2176, 2187, 2196, 2212, 2223, 2230, 2240, 2250]
private def bc4 : List ℕ := [2262, 2271, 2284, 2293, 2305, 2313, 2323, 2330, 2342, 2351, 2360, 2371, 2384, 2391, 2402, 2412, 2425, 2434, 2445, 2456, 2464, 2477, 2489, 2498, 2507, 2515, 2524, 2536, 2547, 2555, 2564, 2580, 2588, 2598, 2607, 2613, 2625, 2637, 2646, 2659, 2668, 2681, 2693, 2700, 2708, 2718, 2726, 2735, 2743, 2751]
private def bc5 : List ℕ := [2762, 2770, 2781, 2788, 2800, 2810, 2818, 2830, 2840, 2848, 2860, 2868, 2879, 2890, 2900, 2910, 2918, 2928, 2939, 2951, 2961, 2971, 2979, 2989, 2994, 3004, 3012, 3021, 3035, 3044, 3055, 3066, 3073, 3082, 3089, 3100, 3112, 3126, 3136, 3145, 3153, 3162, 3173, 3183, 3194, 3203, 3213, 3221, 3228, 3238]
private def bc6 : List ℕ := [3245, 3254, 3266, 3275, 3284, 3293, 3302, 3311, 3319, 3332, 3340, 3350, 3362, 3373, 3385, 3389, 3399, 3409, 3419, 3426, 3432, 3445, 3454, 3463, 3476, 3487, 3498, 3507, 3517, 3525, 3538, 3548, 3558, 3564, 3576, 3586, 3598, 3608, 3620, 3630, 3638, 3644, 3653, 3664, 3675, 3685, 3695, 3706, 3715, 3725]
private def bc7 : List ℕ := [3732, 3742, 3751, 3760, 3769, 3778, 3791, 3795, 3802, 3814, 3824, 3834, 3842, 3852, 3861, 3870, 3881, 3891, 3903, 3912, 3923, 3933, 3941, 3948, 3960, 3968, 3983, 3993, 3998, 4008, 4017, 4023, 4032, 4042, 4052, 4058, 4065, 4077, 4088, 4097, 4107, 4115, 4127, 4136, 4148, 4155, 4164, 4172, 4183, 4195]
private def bc8 : List ℕ := [4203, 4212, 4223, 4231, 4236, 4246, 4256, 4263, 4270, 4283, 4291, 4300, 4311, 4324, 4332, 4339, 4349, 4362, 4369, 4380, 4392, 4402, 4412, 4422, 4432, 4447, 4454, 4463, 4476, 4484, 4494, 4503, 4510, 4518, 4525, 4534, 4542, 4552, 4563]
private def getBlk (b : ℕ) : ℕ :=
  if b < 250 then
    if b < 150 then
      if b < 100 then
        if b < 50 then
          bc0.getD (b - 0) 0
        else
          bc1.getD (b - 50) 0
      else
        bc2.getD (b - 100) 0
    else
      if b < 200 then
        bc3.getD (b - 150) 0
      else
        bc4.getD (b - 200) 0
  else
    if b < 350 then
      if b < 300 then
        bc5.getD (b - 250) 0
      else
        bc6.getD (b - 300) 0
    else
      if b < 400 then
        bc7.getD (b - 350) 0
      else
        bc8.getD (b - 400) 0
private lemma count_blk_0 (b : ℕ) (hlo : 0 ≤ b) (hhi : b ≤ 49) : Nat.count Nat.Prime (100 * b) = getBlk b := by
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
  · exact count_2900
  · exact count_3000
  · exact count_3100
  · exact count_3200
  · exact count_3300
  · exact count_3400
  · exact count_3500
  · exact count_3600
  · exact count_3700
  · exact count_3800
  · exact count_3900
  · exact count_4000
  · exact count_4100
  · exact count_4200
  · exact count_4300
  · exact count_4400
  · exact count_4500
  · exact count_4600
  · exact count_4700
  · exact count_4800
  · exact count_4900
private lemma count_blk_1 (b : ℕ) (hlo : 50 ≤ b) (hhi : b ≤ 99) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_5000
  · exact count_5100
  · exact count_5200
  · exact count_5300
  · exact count_5400
  · exact count_5500
  · exact count_5600
  · exact count_5700
  · exact count_5800
  · exact count_5900
  · exact count_6000
  · exact count_6100
  · exact count_6200
  · exact count_6300
  · exact count_6400
  · exact count_6500
  · exact count_6600
  · exact count_6700
  · exact count_6800
  · exact count_6900
  · exact count_7000
  · exact count_7100
  · exact count_7200
  · exact count_7300
  · exact count_7400
  · exact count_7500
  · exact count_7600
  · exact count_7700
  · exact count_7800
  · exact count_7900
  · exact count_8000
  · exact count_8100
  · exact count_8200
  · exact count_8300
  · exact count_8400
  · exact count_8500
  · exact count_8600
  · exact count_8700
  · exact count_8800
  · exact count_8900
  · exact count_9000
  · exact count_9100
  · exact count_9200
  · exact count_9300
  · exact count_9400
  · exact count_9500
  · exact count_9600
  · exact count_9700
  · exact count_9800
  · exact count_9900
private lemma count_blk_2 (b : ℕ) (hlo : 100 ≤ b) (hhi : b ≤ 149) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_10000
  · exact count_10100
  · exact count_10200
  · exact count_10300
  · exact count_10400
  · exact count_10500
  · exact count_10600
  · exact count_10700
  · exact count_10800
  · exact count_10900
  · exact count_11000
  · exact count_11100
  · exact count_11200
  · exact count_11300
  · exact count_11400
  · exact count_11500
  · exact count_11600
  · exact count_11700
  · exact count_11800
  · exact count_11900
  · exact count_12000
  · exact count_12100
  · exact count_12200
  · exact count_12300
  · exact count_12400
  · exact count_12500
  · exact count_12600
  · exact count_12700
  · exact count_12800
  · exact count_12900
  · exact count_13000
  · exact count_13100
  · exact count_13200
  · exact count_13300
  · exact count_13400
  · exact count_13500
  · exact count_13600
  · exact count_13700
  · exact count_13800
  · exact count_13900
  · exact count_14000
  · exact count_14100
  · exact count_14200
  · exact count_14300
  · exact count_14400
  · exact count_14500
  · exact count_14600
  · exact count_14700
  · exact count_14800
  · exact count_14900
private lemma count_blk_3 (b : ℕ) (hlo : 150 ≤ b) (hhi : b ≤ 199) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_15000
  · exact count_15100
  · exact count_15200
  · exact count_15300
  · exact count_15400
  · exact count_15500
  · exact count_15600
  · exact count_15700
  · exact count_15800
  · exact count_15900
  · exact count_16000
  · exact count_16100
  · exact count_16200
  · exact count_16300
  · exact count_16400
  · exact count_16500
  · exact count_16600
  · exact count_16700
  · exact count_16800
  · exact count_16900
  · exact count_17000
  · exact count_17100
  · exact count_17200
  · exact count_17300
  · exact count_17400
  · exact count_17500
  · exact count_17600
  · exact count_17700
  · exact count_17800
  · exact count_17900
  · exact count_18000
  · exact count_18100
  · exact count_18200
  · exact count_18300
  · exact count_18400
  · exact count_18500
  · exact count_18600
  · exact count_18700
  · exact count_18800
  · exact count_18900
  · exact count_19000
  · exact count_19100
  · exact count_19200
  · exact count_19300
  · exact count_19400
  · exact count_19500
  · exact count_19600
  · exact count_19700
  · exact count_19800
  · exact count_19900
private lemma count_blk_4 (b : ℕ) (hlo : 200 ≤ b) (hhi : b ≤ 249) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_20000
  · exact count_20100
  · exact count_20200
  · exact count_20300
  · exact count_20400
  · exact count_20500
  · exact count_20600
  · exact count_20700
  · exact count_20800
  · exact count_20900
  · exact count_21000
  · exact count_21100
  · exact count_21200
  · exact count_21300
  · exact count_21400
  · exact count_21500
  · exact count_21600
  · exact count_21700
  · exact count_21800
  · exact count_21900
  · exact count_22000
  · exact count_22100
  · exact count_22200
  · exact count_22300
  · exact count_22400
  · exact count_22500
  · exact count_22600
  · exact count_22700
  · exact count_22800
  · exact count_22900
  · exact count_23000
  · exact count_23100
  · exact count_23200
  · exact count_23300
  · exact count_23400
  · exact count_23500
  · exact count_23600
  · exact count_23700
  · exact count_23800
  · exact count_23900
  · exact count_24000
  · exact count_24100
  · exact count_24200
  · exact count_24300
  · exact count_24400
  · exact count_24500
  · exact count_24600
  · exact count_24700
  · exact count_24800
  · exact count_24900
private lemma count_blk_5 (b : ℕ) (hlo : 250 ≤ b) (hhi : b ≤ 299) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_25000
  · exact count_25100
  · exact count_25200
  · exact count_25300
  · exact count_25400
  · exact count_25500
  · exact count_25600
  · exact count_25700
  · exact count_25800
  · exact count_25900
  · exact count_26000
  · exact count_26100
  · exact count_26200
  · exact count_26300
  · exact count_26400
  · exact count_26500
  · exact count_26600
  · exact count_26700
  · exact count_26800
  · exact count_26900
  · exact count_27000
  · exact count_27100
  · exact count_27200
  · exact count_27300
  · exact count_27400
  · exact count_27500
  · exact count_27600
  · exact count_27700
  · exact count_27800
  · exact count_27900
  · exact count_28000
  · exact count_28100
  · exact count_28200
  · exact count_28300
  · exact count_28400
  · exact count_28500
  · exact count_28600
  · exact count_28700
  · exact count_28800
  · exact count_28900
  · exact count_29000
  · exact count_29100
  · exact count_29200
  · exact count_29300
  · exact count_29400
  · exact count_29500
  · exact count_29600
  · exact count_29700
  · exact count_29800
  · exact count_29900
private lemma count_blk_6 (b : ℕ) (hlo : 300 ≤ b) (hhi : b ≤ 349) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_30000
  · exact count_30100
  · exact count_30200
  · exact count_30300
  · exact count_30400
  · exact count_30500
  · exact count_30600
  · exact count_30700
  · exact count_30800
  · exact count_30900
  · exact count_31000
  · exact count_31100
  · exact count_31200
  · exact count_31300
  · exact count_31400
  · exact count_31500
  · exact count_31600
  · exact count_31700
  · exact count_31800
  · exact count_31900
  · exact count_32000
  · exact count_32100
  · exact count_32200
  · exact count_32300
  · exact count_32400
  · exact count_32500
  · exact count_32600
  · exact count_32700
  · exact count_32800
  · exact count_32900
  · exact count_33000
  · exact count_33100
  · exact count_33200
  · exact count_33300
  · exact count_33400
  · exact count_33500
  · exact count_33600
  · exact count_33700
  · exact count_33800
  · exact count_33900
  · exact count_34000
  · exact count_34100
  · exact count_34200
  · exact count_34300
  · exact count_34400
  · exact count_34500
  · exact count_34600
  · exact count_34700
  · exact count_34800
  · exact count_34900
private lemma count_blk_7 (b : ℕ) (hlo : 350 ≤ b) (hhi : b ≤ 399) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_35000
  · exact count_35100
  · exact count_35200
  · exact count_35300
  · exact count_35400
  · exact count_35500
  · exact count_35600
  · exact count_35700
  · exact count_35800
  · exact count_35900
  · exact count_36000
  · exact count_36100
  · exact count_36200
  · exact count_36300
  · exact count_36400
  · exact count_36500
  · exact count_36600
  · exact count_36700
  · exact count_36800
  · exact count_36900
  · exact count_37000
  · exact count_37100
  · exact count_37200
  · exact count_37300
  · exact count_37400
  · exact count_37500
  · exact count_37600
  · exact count_37700
  · exact count_37800
  · exact count_37900
  · exact count_38000
  · exact count_38100
  · exact count_38200
  · exact count_38300
  · exact count_38400
  · exact count_38500
  · exact count_38600
  · exact count_38700
  · exact count_38800
  · exact count_38900
  · exact count_39000
  · exact count_39100
  · exact count_39200
  · exact count_39300
  · exact count_39400
  · exact count_39500
  · exact count_39600
  · exact count_39700
  · exact count_39800
  · exact count_39900
private lemma count_blk_8 (b : ℕ) (hlo : 400 ≤ b) (hhi : b ≤ 438) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  interval_cases b
  · exact count_40000
  · exact count_40100
  · exact count_40200
  · exact count_40300
  · exact count_40400
  · exact count_40500
  · exact count_40600
  · exact count_40700
  · exact count_40800
  · exact count_40900
  · exact count_41000
  · exact count_41100
  · exact count_41200
  · exact count_41300
  · exact count_41400
  · exact count_41500
  · exact count_41600
  · exact count_41700
  · exact count_41800
  · exact count_41900
  · exact count_42000
  · exact count_42100
  · exact count_42200
  · exact count_42300
  · exact count_42400
  · exact count_42500
  · exact count_42600
  · exact count_42700
  · exact count_42800
  · exact count_42900
  · exact count_43000
  · exact count_43100
  · exact count_43200
  · exact count_43300
  · exact count_43400
  · exact count_43500
  · exact count_43600
  · exact count_43700
  · exact count_43800
private lemma count_blk (b : ℕ) (hb : b ≤ 438) : Nat.count Nat.Prime (100 * b) = getBlk b := by
  if h_0 : b ≤ 49 then exact count_blk_0 b (by omega) h_0 else
  if h_1 : b ≤ 99 then exact count_blk_1 b (by omega) h_1 else
  if h_2 : b ≤ 149 then exact count_blk_2 b (by omega) h_2 else
  if h_3 : b ≤ 199 then exact count_blk_3 b (by omega) h_3 else
  if h_4 : b ≤ 249 then exact count_blk_4 b (by omega) h_4 else
  if h_5 : b ≤ 299 then exact count_blk_5 b (by omega) h_5 else
  if h_6 : b ≤ 349 then exact count_blk_6 b (by omega) h_6 else
  if h_7 : b ≤ 399 then exact count_blk_7 b (by omega) h_7 else
  exact count_blk_8 b (by omega) hb

private def countP50 (lo r : ℕ) : ℕ :=
  if r ≤ 50 then (List.range' lo r).countP isPrimeB
  else (List.range' lo 50).countP isPrimeB + (List.range' (lo + 50) (r - 50)).countP isPrimeB
private lemma countP50_eq (lo r : ℕ) : countP50 lo r = (List.range' lo r).countP isPrimeB := by
  unfold countP50
  split_ifs with h
  · rfl
  · have hsp : List.range' lo r = List.range' lo 50 ++ List.range' (lo + 50) (r - 50) := by
      have : r = 50 + (r - 50) := by omega
      conv_lhs => rw [this, ← List.range'_append]
    rw [hsp, List.countP_append]

private def piFast (x : ℕ) : ℕ :=
  let y := x + 1
  getBlk (y / 100) + countP50 (100 * (y / 100)) (y % 100)
private lemma piFast_eq {x : ℕ} (hx : x < 43800) : Nat.primeCounting x = piFast x := by
  rw [Nat.primeCounting, Nat.primeCounting']
  unfold piFast
  have hadd := count_add_eq (100 * ((x + 1) / 100)) ((x + 1) % 100) (by omega)
  rw [show 100 * ((x + 1) / 100) + (x + 1) % 100 = x + 1 by omega, count_blk ((x + 1) / 100) (by omega), ← countP50_eq] at hadd
  exact hadd

private def checkEntry (n p c : ℕ) : Bool :=
  decide (p < n ∧ p ≤ 43800 ∧ c ≤ 43800 ∧ (p + 1) * n < 43800) &&
  isPrimeB p && isPrimeB c && decide (piFast ((p + 1) * n) - piFast (p * n) = c)

private def checkChunk : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, p, c) :: rest, lo, k + 1 => decide (n = lo) && checkEntry n p c && checkChunk rest (lo + 1) k
  | _, _, _ => false

private lemma ok_of_checkChunk (l : List (ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ p, p < n ∧ p.Prime ∧ (Nat.primeCounting ((p + 1) * n) - Nat.primeCounting (p * n)).Prime := by
  induction l generalizing lo len with
  | nil => cases len with | zero => omega | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ k =>
      obtain ⟨n', p, c⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]; unfold checkEntry at hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨hpn, hple, hcle, hhi_m⟩, hpb⟩, hcb⟩, heqc⟩ := hw
        have h1 := piFast_eq hhi_m
        have h2 := piFast_eq (show p * n' < 43800 by nlinarith)
        refine ⟨p, hpn, (isPrimeB_iff hple).mp hpb, ?_⟩
        rw [h1, h2, heqc]; exact (isPrimeB_iff hcle).mp hcb
      · exact ih (n' + 1) k hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ) := [(325,3,47), (326,2,47), (327,11,41), (328,2,47), (329,2,47), (330,11,41), (331,19,37), (332,13,37), (333,2,47), (334,2,47), (335,2,47), (336,2,47), (337,2,47), (338,3,47), (339,2,47), (340,5,43), (341,5,43), (342,3,47)]
private def tbl1 : List (ℕ × ℕ × ℕ) := [(343,3,47), (344,3,47), (345,5,43), (346,3,47), (347,5,43), (348,13,37), (349,31,37), (350,11,41), (351,11,41), (352,29,37), (353,29,37), (354,7,43), (355,17,47), (356,31,37), (357,2,53), (358,2,53), (359,2,53), (360,5,47)]
private def tbl2 : List (ℕ × ℕ × ℕ) := [(361,5,47), (362,5,47), (363,2,53), (364,2,53), (365,11,43), (366,37,41), (367,53,37), (368,5,47), (369,19,37), (370,3,47), (371,11,43), (372,23,43), (373,13,43), (374,11,43), (375,5,47), (376,31,41), (377,53,41), (378,11,43)]
private def tbl3 : List (ℕ × ℕ × ℕ) := [(379,11,43), (380,11,43), (381,53,37), (382,17,43), (383,3,53), (384,13,41), (385,11,43), (386,23,41), (387,13,41), (388,19,47), (389,3,53), (390,23,43), (391,3,53), (392,17,47), (393,5,53), (394,5,53), (395,19,47), (396,19,47)]
private def tbl4 : List (ℕ × ℕ × ℕ) := [(397,19,47), (398,29,41), (399,13,47), (400,11,47), (401,5,53), (402,19,43), (403,17,47), (404,7,47), (405,17,43), (406,19,43), (407,3,59), (408,2,59), (409,2,59), (410,17,43), (411,17,41), (412,2,59), (413,11,47), (414,2,59)]
private def tbl5 : List (ℕ × ℕ × ℕ) := [(415,7,47), (416,7,47), (417,2,59), (418,2,59), (419,2,59), (420,2,59), (421,2,59), (422,2,59), (423,2,59), (424,2,59), (425,2,59), (426,19,43), (427,3,59), (428,2,61), (429,3,59), (430,37,41), (431,2,61), (432,3,59)]
private def tbl6 : List (ℕ × ℕ × ℕ) := [(433,2,61), (434,31,47), (435,5,53), (436,31,47), (437,19,47), (438,37,41), (439,3,59), (440,3,59), (441,43,41), (442,37,43), (443,31,43), (444,37,41), (445,31,41), (446,3,59), (447,89,43), (448,3,61), (449,3,61), (450,3,61)]
private def tbl7 : List (ℕ × ℕ × ℕ) := [(451,23,43), (452,19,53), (453,5,61), (454,7,59), (455,7,59), (456,5,61), (457,5,61), (458,13,53), (459,5,61), (460,7,59), (461,3,61), (462,11,53), (463,23,47), (464,7,61), (465,5,61), (466,7,59), (467,11,53), (468,13,53)]
private def tbl8 : List (ℕ × ℕ × ℕ) := [(469,13,53), (470,37,47), (471,5,61), (472,7,61), (473,3,67), (474,3,67), (475,47,47), (476,7,59), (477,7,59), (478,5,61), (479,7,59), (480,7,59), (481,7,59), (482,5,61), (483,2,67), (484,2,67), (485,5,61), (486,2,67)]
private def tbl9 : List (ℕ × ℕ × ℕ) := [(487,11,59), (488,7,59), (489,2,67), (490,2,67), (491,5,61), (492,2,67), (493,2,67), (494,37,47), (495,59,47), (496,11,59), (497,31,53), (498,2,71), (499,23,53), (500,2,71), (501,2,71), (502,2,71), (503,2,71), (504,83,53)]
private def tbl10 : List (ℕ × ℕ × ℕ) := [(505,2,71), (506,2,71), (507,3,67), (508,2,71), (509,2,71), (510,11,59), (511,3,67), (512,3,67), (513,3,67), (514,11,59), (515,2,71), (516,47,41), (517,3,67), (518,2,71), (519,2,71), (520,2,71), (521,2,71), (522,2,71)]
private def tbl11 : List (ℕ × ℕ × ℕ) := [(523,5,67), (524,2,73), (525,7,61), (526,2,71), (527,23,59), (528,2,73), (529,2,73), (530,2,73), (531,5,67), (532,2,71), (533,43,53), (534,2,73), (535,5,67), (536,2,73), (537,5,67), (538,7,67), (539,11,59), (540,17,61)]
private def tbl12 : List (ℕ × ℕ × ℕ) := [(541,17,61), (542,11,61), (543,11,61), (544,11,61), (545,11,61), (546,13,61), (547,31,59), (548,23,59), (549,23,59), (550,23,59), (551,29,53), (552,23,59), (553,23,59), (554,11,61), (555,17,61), (556,19,59), (557,19,59), (558,5,67)]
private def tbl13 : List (ℕ × ℕ × ℕ) := [(559,13,61), (560,17,59), (561,3,71), (562,3,71), (563,5,67), (564,37,59), (565,3,71), (566,7,67), (567,5,67), (568,3,71), (569,5,67), (570,3,71), (571,19,59), (572,3,73), (573,3,73), (574,2,79), (575,3,73), (576,2,79)]
private def tbl14 : List (ℕ × ℕ × ℕ) := [(577,3,73), (578,2,79), (579,2,79), (580,2,79), (581,3,73), (582,2,79), (583,5,67), (584,3,73), (585,3,73), (586,5,67), (587,13,61), (588,17,61), (589,11,67), (590,5,71), (591,5,71), (592,5,71), (593,5,71), (594,5,71)]
private def tbl15 : List (ℕ × ℕ × ℕ) := [(595,19,59), (596,5,71), (597,7,67), (598,5,73), (599,47,61), (600,3,79), (601,11,67), (602,5,73), (603,3,79), (604,2,83), (605,2,83), (606,2,83), (607,29,61), (608,2,83), (609,3,79), (610,17,61), (611,2,83), (612,53,61)]
private def tbl16 : List (ℕ × ℕ × ℕ) := [(613,29,67), (614,17,61), (615,7,67), (616,7,67), (617,37,59), (618,7,71), (619,3,83), (620,13,67), (621,3,83), (622,3,83), (623,7,71), (624,2,83), (625,2,83), (626,7,73), (627,3,79), (628,3,79), (629,3,79), (630,13,71)]
private def tbl17 : List (ℕ × ℕ × ℕ) := [(631,3,79), (632,3,79), (633,11,71), (634,3,79), (635,41,59), (636,31,67), (637,29,53), (638,17,67), (639,11,67), (640,17,67), (641,5,79), (642,11,71), (643,67,53), (644,13,73), (645,13,73), (646,5,79), (647,43,59), (648,59,61)]
private lemma chk0 : checkChunk tbl0 325 18 = true := by decide
private lemma chk1 : checkChunk tbl1 343 18 = true := by decide
private lemma chk2 : checkChunk tbl2 361 18 = true := by decide
private lemma chk3 : checkChunk tbl3 379 18 = true := by decide
private lemma chk4 : checkChunk tbl4 397 18 = true := by decide
private lemma chk5 : checkChunk tbl5 415 18 = true := by decide
private lemma chk6 : checkChunk tbl6 433 18 = true := by decide
private lemma chk7 : checkChunk tbl7 451 18 = true := by decide
private lemma chk8 : checkChunk tbl8 469 18 = true := by decide
private lemma chk9 : checkChunk tbl9 487 18 = true := by decide
private lemma chk10 : checkChunk tbl10 505 18 = true := by decide
private lemma chk11 : checkChunk tbl11 523 18 = true := by decide
private lemma chk12 : checkChunk tbl12 541 18 = true := by decide
private lemma chk13 : checkChunk tbl13 559 18 = true := by decide
private lemma chk14 : checkChunk tbl14 577 18 = true := by decide
private lemma chk15 : checkChunk tbl15 595 18 = true := by decide
private lemma chk16 : checkChunk tbl16 613 18 = true := by decide
private lemma chk17 : checkChunk tbl17 631 18 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a239328_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  if h_0_8 : n ≤ 486 then
    if h_0_4 : n ≤ 414 then
      if h_0_2 : n ≤ 378 then
        if h_0_1 : n ≤ 360 then
          if h_0_0 : n ≤ 342 then
            exact ok_of_checkChunk tbl0 325 18 chk0 n (by omega) (by omega)
          else
            exact ok_of_checkChunk tbl1 343 18 chk1 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl2 361 18 chk2 n (by omega) (by omega)
      else
        if h_3_3 : n ≤ 396 then
          exact ok_of_checkChunk tbl3 379 18 chk3 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl4 397 18 chk4 n (by omega) (by omega)
    else
      if h_5_6 : n ≤ 450 then
        if h_5_5 : n ≤ 432 then
          exact ok_of_checkChunk tbl5 415 18 chk5 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl6 433 18 chk6 n (by omega) (by omega)
      else
        if h_7_7 : n ≤ 468 then
          exact ok_of_checkChunk tbl7 451 18 chk7 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl8 469 18 chk8 n (by omega) (by omega)
  else
    if h_9_13 : n ≤ 576 then
      if h_9_11 : n ≤ 540 then
        if h_9_10 : n ≤ 522 then
          if h_9_9 : n ≤ 504 then
            exact ok_of_checkChunk tbl9 487 18 chk9 n (by omega) (by omega)
          else
            exact ok_of_checkChunk tbl10 505 18 chk10 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl11 523 18 chk11 n (by omega) (by omega)
      else
        if h_12_12 : n ≤ 558 then
          exact ok_of_checkChunk tbl12 541 18 chk12 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl13 559 18 chk13 n (by omega) (by omega)
    else
      if h_14_15 : n ≤ 612 then
        if h_14_14 : n ≤ 594 then
          exact ok_of_checkChunk tbl14 577 18 chk14 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl15 595 18 chk15 n (by omega) (by omega)
      else
        if h_16_16 : n ≤ 630 then
          exact ok_of_checkChunk tbl16 613 18 chk16 n (by omega) (by omega)
        else
          exact ok_of_checkChunk tbl17 631 18 chk17 n (by omega) (by omega)
