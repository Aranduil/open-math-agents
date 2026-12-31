import OMAReductions.R_oeis_a237595_R1_H1_R1_H2_R1

-- Proof oeis-a237595.R1.H1.R1.H2.R1.H1:
-- A 14-element set of k values ({2,3,4,6,7,10,13,14,17,29,32,37,43,44}) covers
-- every n ∈ (304, 608] (in fact all composite n in the range) with n + π(k^2) prime.
-- Since max(44^2, 608 + 295) = 1936 < 47^2 = 2209, trial division by the 14 primes
-- ≤ 43 gives an exact Bool primality test `isP` on [0, 2208], certifying both every
-- prime count π(k^2) (summed in 100-element blocks) and every prime n + π(k^2).
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isP (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all fun d => n ≤ d || n % d != 0

private lemma smallPrimes_complete : ∀ d : ℕ, d ≤ 43 → d.Prime → d ∈ smallPrimes := by
  have hc : (List.range 44).all (fun d =>
      d ∈ smallPrimes || (List.range 8).any (fun k => 2 ≤ k && k < d && d % k == 0) || d < 2) = true := by
    decide
  intro d hd hp
  have h := List.all_eq_true.mp hc d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (hmem | ⟨k, _, ⟨hk2, hkd⟩, hmod⟩) | hlt2
  · exact hmem
  · have hdiv : k ∣ d := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd k hdiv with rfl | rfl <;> omega
  · have := hp.two_le; omega

private lemma isP_sound {n : ℕ} (hn : n ≤ 2208) (h : isP n = true) : n.Prime := by
  unfold isP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : n.minFac ≤ 43 := by
    by_contra hgt
    have h47 : 47 ≤ n.minFac := by
      have : n.minFac ≠ 44 ∧ n.minFac ≠ 45 ∧ n.minFac ≠ 46 := by
        refine ⟨?_, ?_, ?_⟩ <;> intro he <;> rw [he] at hm_prime <;> exact absurd hm_prime (by decide)
      omega
    nlinarith
  have hm_lt : n.minFac < n := by nlinarith [hm_prime.two_le]
  have hmem := smallPrimes_complete n.minFac hm_le hm_prime
  rcases h.2 n.minFac hmem with hle | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hm_dvd)

private lemma isP_complete {n : ℕ} (hp : n.Prime) : isP n = true := by
  unfold isP
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_cases hle : n ≤ d
  · exact Or.inl hle
  · right
    intro hmod
    have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | rfl
    · have : 1 ∈ smallPrimes := by assumption
      exact absurd this (by decide)
    · omega

private lemma isP_iff {n : ℕ} (hn : n ≤ 2208) : isP n = true ↔ n.Prime := by
  constructor
  · exact isP_sound hn
  · exact isP_complete

private def countRange (lo len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | k + 1 => (if isP (lo + k) then 1 else 0) + countRange lo k

private lemma countRange_spec (lo : ℕ) :
    ∀ len, lo + len ≤ 2209 →
      Nat.primeCounting' (lo + len) = Nat.primeCounting' lo + countRange lo len
  | 0, _ => by simp [countRange]
  | k + 1, hle => by
    have hadd : lo + (k + 1) = (lo + k) + 1 := by omega
    rw [hadd]
    change Nat.count Nat.Prime ((lo + k) + 1) = Nat.primeCounting' lo + countRange lo (k + 1)
    rw [Nat.count_succ, show Nat.count Nat.Prime (lo + k) = Nat.primeCounting' (lo + k) from rfl,
      countRange_spec lo k (by omega)]
    rw [countRange]
    have hp : (isP (lo + k) = true) ↔ (lo + k).Prime := isP_iff (by omega)
    by_cases h : isP (lo + k) = true
    · simp only [h, ↓reduceIte, hp.mp h]; omega
    · have hnp : ¬ (lo + k).Prime := mt hp.mpr h
      simp only [h, Bool.false_eq_true, ↓reduceIte, hnp, add_zero, zero_add]

private lemma countRange_add (lo a b : ℕ) (h : lo + a + b ≤ 2209) :
    Nat.primeCounting' (lo + a + b) = Nat.primeCounting' lo + countRange lo a + countRange (lo + a) b := by
  rw [countRange_spec (lo + a) b (by omega), countRange_spec lo a (by omega)]

private lemma pc0 : Nat.primeCounting' 0 = 0 := rfl
private lemma cr_0_100 : countRange 0 100 = 25 := by decide
private lemma cr_100_100 : countRange 100 100 = 21 := by decide
private lemma cr_200_100 : countRange 200 100 = 16 := by decide
private lemma cr_300_100 : countRange 300 100 = 16 := by decide
private lemma cr_400_100 : countRange 400 100 = 17 := by decide
private lemma cr_500_100 : countRange 500 100 = 14 := by decide
private lemma cr_600_100 : countRange 600 100 = 16 := by decide
private lemma cr_700_100 : countRange 700 100 = 14 := by decide
private lemma cr_800_100 : countRange 800 100 = 15 := by decide
private lemma cr_900_100 : countRange 900 100 = 14 := by decide
private lemma cr_1000_100 : countRange 1000 100 = 16 := by decide
private lemma cr_1100_100 : countRange 1100 100 = 12 := by decide
private lemma cr_1200_100 : countRange 1200 100 = 15 := by decide
private lemma cr_1300_100 : countRange 1300 100 = 11 := by decide
private lemma cr_1400_100 : countRange 1400 100 = 17 := by decide
private lemma cr_1500_100 : countRange 1500 100 = 12 := by decide
private lemma cr_1600_100 : countRange 1600 100 = 15 := by decide
private lemma cr_1700_100 : countRange 1700 100 = 12 := by decide
private lemma cr_1800_100 : countRange 1800 100 = 12 := by decide
private lemma cr_1900_37 : countRange 1900 37 = 5 := by decide

private lemma step_pc {a b c d e f : ℕ} (ha : Nat.primeCounting' a = c)
    (hb : countRange a b = d) (he : a + b = e) (hf : c + d = f) (h : e ≤ 2209) :
    Nat.primeCounting' e = f := by
  rw [← he, ← hf, countRange_spec a b (by omega), ha, hb]

private lemma pi_2 : Nat.primeCounting (2 ^ 2) = 2 :=
  step_pc pc0 (by decide : countRange 0 5 = 2) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_3 : Nat.primeCounting (3 ^ 2) = 4 :=
  step_pc pc0 (by decide : countRange 0 10 = 4) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_4 : Nat.primeCounting (4 ^ 2) = 6 :=
  step_pc pc0 (by decide : countRange 0 17 = 6) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_6 : Nat.primeCounting (6 ^ 2) = 11 :=
  step_pc pc0 (by decide : countRange 0 37 = 11) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_7 : Nat.primeCounting (7 ^ 2) = 15 :=
  step_pc pc0 (by decide : countRange 0 50 = 15) (by norm_num) (by norm_num) (by norm_num)

private lemma pc100 : Nat.primeCounting' 100 = 25 := step_pc pc0 cr_0_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc200 : Nat.primeCounting' 200 = 46 := step_pc pc100 cr_100_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc300 : Nat.primeCounting' 300 = 62 := step_pc pc200 cr_200_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc400 : Nat.primeCounting' 400 = 78 := step_pc pc300 cr_300_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc500 : Nat.primeCounting' 500 = 95 := step_pc pc400 cr_400_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc600 : Nat.primeCounting' 600 = 109 := step_pc pc500 cr_500_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc700 : Nat.primeCounting' 700 = 125 := step_pc pc600 cr_600_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc800 : Nat.primeCounting' 800 = 139 := step_pc pc700 cr_700_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc900 : Nat.primeCounting' 900 = 154 := step_pc pc800 cr_800_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1000 : Nat.primeCounting' 1000 = 168 := step_pc pc900 cr_900_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1100 : Nat.primeCounting' 1100 = 184 := step_pc pc1000 cr_1000_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1200 : Nat.primeCounting' 1200 = 196 := step_pc pc1100 cr_1100_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1300 : Nat.primeCounting' 1300 = 211 := step_pc pc1200 cr_1200_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1400 : Nat.primeCounting' 1400 = 222 := step_pc pc1300 cr_1300_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1500 : Nat.primeCounting' 1500 = 239 := step_pc pc1400 cr_1400_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1600 : Nat.primeCounting' 1600 = 251 := step_pc pc1500 cr_1500_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1700 : Nat.primeCounting' 1700 = 266 := step_pc pc1600 cr_1600_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1800 : Nat.primeCounting' 1800 = 278 := step_pc pc1700 cr_1700_100 (by norm_num) (by norm_num) (by norm_num)
private lemma pc1900 : Nat.primeCounting' 1900 = 290 := step_pc pc1800 cr_1800_100 (by norm_num) (by norm_num) (by norm_num)

private lemma pi_10 : Nat.primeCounting (10 ^ 2) = 25 :=
  step_pc pc100 (by decide : countRange 100 1 = 0) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_13 : Nat.primeCounting (13 ^ 2) = 39 :=
  step_pc pc100 (by decide : countRange 100 70 = 14) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_14 : Nat.primeCounting (14 ^ 2) = 44 :=
  step_pc pc100 (by decide : countRange 100 97 = 19) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_17 : Nat.primeCounting (17 ^ 2) = 61 :=
  step_pc pc200 (by decide : countRange 200 90 = 15) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_29 : Nat.primeCounting (29 ^ 2) = 146 :=
  step_pc pc800 (by decide : countRange 800 42 = 7) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_32 : Nat.primeCounting (32 ^ 2) = 172 :=
  step_pc pc1000 (by decide : countRange 1000 25 = 4) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_37 : Nat.primeCounting (37 ^ 2) = 219 :=
  step_pc pc1300 (by decide : countRange 1300 70 = 8) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_43 : Nat.primeCounting (43 ^ 2) = 283 :=
  step_pc pc1800 (by decide : countRange 1800 50 = 5) (by norm_num) (by norm_num) (by norm_num)
private lemma pi_44 : Nat.primeCounting (44 ^ 2) = 295 :=
  step_pc pc1900 cr_1900_37 (by norm_num) (by norm_num) (by norm_num)

private def ks : List (ℕ × ℕ) :=
  [(2, 2), (3, 4), (4, 6), (6, 11), (7, 15), (10, 25), (13, 39),
   (14, 44), (17, 61), (29, 146), (32, 172), (37, 219), (43, 283), (44, 295)]

private lemma ks_spec : ∀ t ∈ ks, 2 ≤ t.1 ∧ t.1 ≤ 44 ∧ Nat.primeCounting (t.1 ^ 2) = t.2 ∧ t.2 ≤ 295 := by
  intro t ht
  simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num, pi_2, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_3, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_4, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_6, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_7, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_10, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_13, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_14, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_17, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_29, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_32, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_37, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_43, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, pi_44, by norm_num⟩

private def checkN (n : ℕ) : Bool :=
  isP n || ks.any fun t => isP (n + t.2)

private lemma cov0 : (List.range 105).all (fun i => checkN (305 + i)) = true := by decide
private lemma cov1 : (List.range 100).all (fun i => checkN (410 + i)) = true := by decide
private lemma cov2 : (List.range 99).all (fun i => checkN (510 + i)) = true := by decide

end OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a237595_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hnp
  have hchk : OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.checkN n = true := by
    by_cases h1 : n < 410
    · have := List.all_eq_true.mp OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.cov0 (n - 305) (List.mem_range.mpr (by omega))
      simpa [show 305 + (n - 305) = n by omega] using this
    · by_cases h2 : n < 510
      · have := List.all_eq_true.mp OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.cov1 (n - 410) (List.mem_range.mpr (by omega))
        simpa [show 410 + (n - 410) = n by omega] using this
      · have := List.all_eq_true.mp OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.cov2 (n - 510) (List.mem_range.mpr (by omega))
        simpa [show 510 + (n - 510) = n by omega] using this
  unfold OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.checkN at hchk
  have hnotp : OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.isP n = false := by
    cases h : OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.isP n
    · rfl
    · exact absurd (OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.isP_sound (by omega) h) hnp
  simp only [hnotp, Bool.false_or, List.any_eq_true] at hchk
  obtain ⟨⟨k, pk⟩, hmem, hp⟩ := hchk
  obtain ⟨hk2, hkle, hpi, hpk⟩ := OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.ks_spec (k, pk) hmem
  exact ⟨k, hk2, by omega, by rw [hpi]; exact OMA.P_oeis_a237595_R1_H1_R1_H2_R1_H1.isP_sound (by omega) hp⟩
