import OMAReductions.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1

-- Proof oeis-a232502.R1.H3.R1.H2.R1.H2.R1.H1:
-- Every n ∈ (320, 640] has an explicit witness k ∈ [1, 44] with 2k < n and
-- 2 * prime (n - k) + prime k prime (≤ 9461), certified via kernel-verified
-- 100-element prime count blocks in 8 chunks (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a232502

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 9461) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 9461) : isPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 97 := by
      by_contra hgt
      have : (97 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ smallPrimes := by
      have : ∀ q : ℕ, q ≤ 97 → (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨ q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89 ∨ q = 97) ∨ ¬ q.Prime := by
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

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 9461) :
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
    (hhi : lo + len ≤ 9461) :
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo + c := by
  rw [count_add_eq lo len hhi, hc]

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

private def blks : List ℕ := [0, 25, 46, 62, 78, 95, 109, 125, 139, 154, 168, 184, 196, 211, 222, 239, 251, 266, 278, 290, 303, 317, 327, 342, 357, 367, 378, 393, 407, 419, 430, 442, 452, 463, 478, 489, 503, 516, 528, 539, 550, 565, 574, 590, 599, 610, 622, 634]

private lemma count_blk (b : ℕ) (hb : b ≤ 47) :
    Nat.count Nat.Prime (100 * b) = blks.getD b 0 := by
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

private def countP50 (lo r : ℕ) : ℕ :=
  if r ≤ 50 then (List.range' lo r).countP isPrimeB
  else (List.range' lo 50).countP isPrimeB + (List.range' (lo + 50) (r - 50)).countP isPrimeB

private lemma countP50_eq (lo r : ℕ) :
    countP50 lo r = (List.range' lo r).countP isPrimeB := by
  unfold countP50
  split_ifs with h
  · rfl
  · have hsp : List.range' lo r = List.range' lo 50 ++ List.range' (lo + 50) (r - 50) := by
      have : r = 50 + (r - 50) := by omega
      conv_lhs => rw [this, ← List.range'_append]
    rw [hsp, List.countP_append]

private def checkEntry (n k p1 p2 : ℕ) : Bool :=
  decide (0 < k ∧ 2 * k < n ∧ p1 ≤ 4729 ∧ p2 ≤ 300 ∧ 2 * p1 + p2 ≤ 9461) &&
  isPrimeB p1 && isPrimeB p2 && isPrimeB (2 * p1 + p2) &&
  decide (blks.getD (p1 / 100) 0 + countP50 (100 * (p1 / 100)) (p1 % 100) = n - k - 1) &&
  decide (blks.getD (p2 / 100) 0 + countP50 (100 * (p2 / 100)) (p2 % 100) = k - 1)

private def checkChunk : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (n, k, p1, p2) :: rest, lo, c + 1 =>
    decide (n = lo) && checkEntry n k p1 p2 && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma exists_of_checkChunk (l : List (ℕ × ℕ × ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + len) :
    ∃ k, 0 < k ∧ 2 * k < n ∧ (2 * prime (n - k) + prime k).Prime := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨n', k, p1, p2⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hw⟩, hrest⟩ := hc
      by_cases heq : n = n'
      · rw [heq]
        unfold checkEntry at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨⟨⟨hk0, h2k, hp1_le, hp2_le, hq_le⟩, hp1b⟩, hp2b⟩, hqb⟩, hc1⟩, hc2⟩ := hw
        have hp1 : p1.Prime := (isPrimeB_iff (by omega)).mp hp1b
        have hp2 : p2.Prime := (isPrimeB_iff (by omega)).mp hp2b
        have hq : (2 * p1 + p2).Prime := (isPrimeB_iff hq_le).mp hqb
        have hcnt1 : Nat.count Nat.Prime p1 = n' - k - 1 := by
          have hb_le : p1 / 100 ≤ 47 := by omega
          have hadd := count_add_eq (100 * (p1 / 100)) (p1 % 100) (by omega)
          rw [show 100 * (p1 / 100) + p1 % 100 = p1 by omega, count_blk (p1 / 100) hb_le, ← countP50_eq, hc1] at hadd
          exact hadd
        have hcnt2 : Nat.count Nat.Prime p2 = k - 1 := by
          have hb_le : p2 / 100 ≤ 47 := by omega
          have hadd := count_add_eq (100 * (p2 / 100)) (p2 % 100) (by omega)
          rw [show 100 * (p2 / 100) + p2 % 100 = p2 by omega, count_blk (p2 / 100) hb_le, ← countP50_eq, hc2] at hadd
          exact hadd
        have hpr1 : prime (n' - k) = p1 := by
          change Nat.nth Nat.Prime (n' - k - 1) = p1
          rw [← hcnt1]; exact Nat.nth_count hp1
        have hpr2 : prime k = p2 := by
          change Nat.nth Nat.Prime (k - 1) = p2
          rw [← hcnt2]; exact Nat.nth_count hp2
        exact ⟨k, hk0, h2k, by rw [hpr1, hpr2]; exact hq⟩
      · exact ih (n' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ × ℕ × ℕ) := [(321,2,2113,3), (322,2,2129,3), (323,6,2099,13), (324,16,2029,53), (325,8,2099,19), (326,2,2143,3), (327,4,2141,7), (328,11,2099,31), (329,3,2161,5), (330,2,2203,3), (331,9,2137,23), (332,16,2089,53), (333,4,2207,7), (334,3,2221,5), (335,2,2239,3), (336,3,2239,5), (337,13,2143,41), (338,3,2251,5), (339,13,2161,41), (340,2,2273,3), (341,11,2213,31), (342,3,2281,5), (343,10,2239,29), (344,2,2297,3), (345,2,2309,3), (346,5,2293,11), (347,7,2287,17), (348,7,2293,17), (349,4,2333,7), (350,10,2287,29), (351,6,2333,13), (352,6,2339,13), (353,16,2269,53), (354,4,2357,7), (355,3,2377,5), (356,14,2297,43), (357,8,2351,19), (358,2,2393,3), (359,2,2399,3), (360,4,2393,7)]
private def tbl1 : List (ℕ × ℕ × ℕ × ℕ) := [(361,7,2383,17), (362,6,2393,13), (363,2,2437,3), (364,9,2389,23), (365,8,2399,19), (366,4,2441,7), (367,2,2467,3), (368,17,2371,59), (369,2,2477,3), (370,2,2503,3), (371,3,2503,5), (372,7,2467,17), (373,2,2539,3), (374,9,2467,23), (375,2,2549,3), (376,7,2521,17), (377,3,2551,5), (378,3,2557,5), (379,5,2551,11), (380,2,2593,3), (381,4,2591,7), (382,2,2617,3), (383,5,2593,11), (384,13,2539,41), (385,2,2647,3), (386,4,2633,7), (387,8,2609,19), (388,3,2659,5), (389,8,2621,19), (390,3,2671,5), (391,13,2593,41), (392,8,2657,19), (393,2,2689,3), (394,4,2687,7), (395,10,2659,29), (396,2,2707,3), (397,3,2707,5), (398,6,2693,13), (399,2,2719,3), (400,3,2719,5)]
private def tbl2 : List (ℕ × ℕ × ℕ × ℕ) := [(401,5,2713,11), (402,5,2719,11), (403,2,2749,3), (404,3,2749,5), (405,9,2713,23), (406,2,2777,3), (407,2,2789,3), (408,6,2753,13), (409,19,2687,67), (410,9,2749,23), (411,6,2789,13), (412,2,2819,3), (413,2,2833,3), (414,21,2699,73), (415,2,2843,3), (416,6,2819,13), (417,2,2857,3), (418,7,2833,17), (419,13,2791,41), (420,8,2837,19), (421,3,2887,5), (422,13,2803,41), (423,2,2909,3), (424,4,2903,7), (425,2,2927,3), (426,2,2939,3), (427,4,2927,7), (428,32,2713,131), (429,6,2927,13), (430,44,2663,193), (431,9,2917,23), (432,6,2957,13), (433,6,2963,13), (434,3,3001,5), (435,14,2909,43), (436,3,3019,5), (437,14,2927,43), (438,3,3037,5), (439,2,3049,3), (440,4,3041,7)]
private def tbl3 : List (ℕ × ℕ × ℕ × ℕ) := [(441,11,2999,31), (442,7,3037,17), (443,3,3079,5), (444,8,3041,19), (445,2,3109,3), (446,7,3067,17), (447,11,3041,31), (448,2,3137,3), (449,2,3163,3), (450,2,3167,3), (451,13,3061,41), (452,3,3169,5), (453,3,3181,5), (454,3,3187,5), (455,5,3181,11), (456,2,3209,3), (457,7,3181,17), (458,9,3169,23), (459,10,3169,29), (460,4,3221,7), (461,29,3011,109), (462,5,3229,11), (463,2,3259,3), (464,4,3257,7), (465,3,3271,5), (466,5,3259,11), (467,3,3301,5), (468,3,3307,5), (469,30,3067,113), (470,15,3217,47), (471,2,3329,3), (472,4,3323,7), (473,2,3343,3), (474,3,3343,5), (475,5,3331,11), (476,4,3347,7), (477,7,3331,17), (478,7,3343,17), (479,2,3389,3), (480,9,3343,23)]
private def tbl4 : List (ℕ × ℕ × ℕ × ℕ) := [(481,8,3359,19), (482,2,3413,3), (483,2,3433,3), (484,3,3433,5), (485,2,3457,3), (486,14,3347,43), (487,8,3407,19), (488,6,3449,13), (489,21,3323,73), (490,8,3449,19), (491,2,3499,3), (492,5,3469,11), (493,3,3511,5), (494,2,3527,3), (495,17,3391,59), (496,2,3533,3), (497,7,3511,17), (498,5,3529,11), (499,10,3499,29), (500,6,3533,13), (501,2,3559,3), (502,4,3557,7), (503,16,3469,53), (504,5,3559,11), (505,15,3511,47), (506,11,3539,31), (507,2,3613,3), (508,2,3617,3), (509,14,3539,43), (510,5,3613,11), (511,4,3623,7), (512,6,3617,13), (513,2,3659,3), (514,8,3617,19), (515,2,3673,3), (516,3,3673,5), (517,6,3659,13), (518,9,3637,23), (519,9,3643,23), (520,5,3691,11)]
private def tbl5 : List (ℕ × ℕ × ℕ × ℕ) := [(521,18,3593,61), (522,2,3727,3), (523,3,3727,5), (524,2,3739,3), (525,6,3719,13), (526,2,3767,3), (527,2,3769,3), (528,2,3779,3), (529,2,3793,3), (530,3,3793,5), (531,8,3761,19), (532,10,3739,29), (533,2,3823,3), (534,2,3833,3), (535,12,3761,37), (536,3,3847,5), (537,11,3779,31), (538,14,3767,43), (539,2,3877,3), (540,3,3877,5), (541,11,3821,31), (542,2,3907,3), (543,10,3847,29), (544,5,3889,11), (545,2,3919,3), (546,4,3917,7), (547,11,3863,31), (548,4,3923,7), (549,3,3931,5), (550,8,3917,19), (551,2,3967,3), (552,4,3947,7), (553,7,3931,17), (554,2,4003,3), (555,2,4007,3), (556,7,3967,17), (557,5,4003,11), (558,23,3853,83), (559,10,3967,29), (560,2,4049,3)]
private def tbl6 : List (ℕ × ℕ × ℕ × ℕ) := [(561,5,4021,11), (562,2,4057,3), (563,7,4021,17), (564,2,4079,3), (565,21,3923,73), (566,8,4049,19), (567,3,4093,5), (568,6,4079,13), (569,14,4019,43), (570,5,4099,11), (571,2,4133,3), (572,15,4027,47), (573,4,4133,7), (574,2,4157,3), (575,8,4127,19), (576,5,4153,11), (577,22,4019,79), (578,5,4159,11), (579,12,4127,37), (580,4,4211,7), (581,2,4229,3), (582,7,4201,17), (583,3,4231,5), (584,16,4129,53), (585,10,4201,29), (586,2,4259,3), (587,4,4253,7), (588,3,4261,5), (589,8,4241,19), (590,17,4159,59), (591,2,4289,3), (592,2,4297,3), (593,3,4297,5), (594,2,4337,3), (595,2,4339,3), (596,4,4337,7), (597,8,4289,19), (598,3,4357,5), (599,3,4363,5), (600,8,4337,19)]
private def tbl7 : List (ℕ × ℕ × ℕ × ℕ) := [(601,4,4373,7), (602,2,4409,3), (603,10,4339,29), (604,2,4423,3), (605,4,4421,7), (606,3,4441,5), (607,16,4327,53), (608,5,4441,11), (609,2,4463,3), (610,12,4391,37), (611,2,4483,3), (612,3,4483,5), (613,14,4397,43), (614,2,4513,3), (615,13,4423,41), (616,2,4519,3), (617,2,4523,3), (618,12,4457,37), (619,5,4519,11), (620,3,4549,5), (621,2,4567,3), (622,5,4549,11), (623,5,4561,11), (624,3,4591,5), (625,2,4603,3), (626,7,4567,17), (627,2,4637,3), (628,2,4639,3), (629,3,4639,5), (630,14,4547,43), (631,4,4643,7), (632,12,4583,37), (633,3,4657,5), (634,2,4673,3), (635,16,4567,53), (636,5,4663,11), (637,12,4637,37), (638,7,4663,17), (639,4,4703,7), (640,2,4729,3)]

private lemma chk0 : checkChunk tbl0 321 40 = true := by decide
private lemma chk1 : checkChunk tbl1 361 40 = true := by decide
private lemma chk2 : checkChunk tbl2 401 40 = true := by decide
private lemma chk3 : checkChunk tbl3 441 40 = true := by decide
private lemma chk4 : checkChunk tbl4 481 40 = true := by decide
private lemma chk5 : checkChunk tbl5 521 40 = true := by decide
private lemma chk6 : checkChunk tbl6 561 40 = true := by decide
private lemma chk7 : checkChunk tbl7 601 40 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a232502_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  if h_0 : n ≤ 360 then
    exact exists_of_checkChunk tbl0 321 40 chk0 n (by omega) (by omega)
  else
  if h_1 : n ≤ 400 then
    exact exists_of_checkChunk tbl1 361 40 chk1 n (by omega) (by omega)
  else
  if h_2 : n ≤ 440 then
    exact exists_of_checkChunk tbl2 401 40 chk2 n (by omega) (by omega)
  else
  if h_3 : n ≤ 480 then
    exact exists_of_checkChunk tbl3 441 40 chk3 n (by omega) (by omega)
  else
  if h_4 : n ≤ 520 then
    exact exists_of_checkChunk tbl4 481 40 chk4 n (by omega) (by omega)
  else
  if h_5 : n ≤ 560 then
    exact exists_of_checkChunk tbl5 521 40 chk5 n (by omega) (by omega)
  else
  if h_6 : n ≤ 600 then
    exact exists_of_checkChunk tbl6 561 40 chk6 n (by omega) (by omega)
  else
  exact exists_of_checkChunk tbl7 601 40 chk7 n (by omega) (by omega)
