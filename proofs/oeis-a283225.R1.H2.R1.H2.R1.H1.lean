import OMAReductions.R_oeis_a283225_R1_H2_R1_H2_R1

-- Proof oeis-a283225.R1.H2.R1.H2.R1.H1:
-- Vacuous: for every k ∈ (300, 600], we have 1993 ≤ pr k ≤ 4423 and
-- every prime p ∈ [1993, 4423] has at least 3 primes in [p, p + 45),
-- so pr (k + 2) - pr k ≤ 44, giving (pr (k + 2) - pr k)^2 ≤ 1936 < 1993 ≤ pr k.
-- All prime counts and windows are kernel-verified in blocks of 100 (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a283225

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 4468) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 4468) : isPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 66 := by
      by_contra hgt
      have : 67 ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ smallPrimes := by
      have : ∀ q : ℕ, q ≤ 66 → (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61) ∨ ¬ q.Prime := by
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

private lemma count_add_eq (lo len : ℕ) (hhi : lo + len ≤ 4468) :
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
    (hhi : lo + len ≤ 4468) :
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
private lemma pc_19 : (List.range' 1900 93).countP isPrimeB = 10 := by decide

private lemma pch_0 : (List.range' 1993 100).countP isPrimeB = 16 := by decide
private lemma pch_1 : (List.range' 2093 100).countP isPrimeB = 11 := by decide
private lemma pch_2 : (List.range' 2193 100).countP isPrimeB = 13 := by decide
private lemma pch_3 : (List.range' 2293 100).countP isPrimeB = 15 := by decide
private lemma pch_4 : (List.range' 2393 100).countP isPrimeB = 12 := by decide
private lemma pch_5 : (List.range' 2493 100).countP isPrimeB = 10 := by decide
private lemma pch_6 : (List.range' 2593 100).countP isPrimeB = 14 := by decide
private lemma pch_7 : (List.range' 2693 100).countP isPrimeB = 15 := by decide
private lemma pch_8 : (List.range' 2793 100).countP isPrimeB = 12 := by decide
private lemma pch_9 : (List.range' 2893 100).countP isPrimeB = 11 := by decide
private lemma pch_10 : (List.range' 2993 100).countP isPrimeB = 13 := by decide
private lemma pch_11 : (List.range' 3093 100).countP isPrimeB = 10 := by decide
private lemma pch_12 : (List.range' 3193 100).countP isPrimeB = 10 := by decide
private lemma pch_13 : (List.range' 3293 100).countP isPrimeB = 16 := by decide
private lemma pch_14 : (List.range' 3393 100).countP isPrimeB = 10 := by decide
private lemma pch_15 : (List.range' 3493 100).countP isPrimeB = 14 := by decide
private lemma pch_16 : (List.range' 3593 100).countP isPrimeB = 13 := by decide
private lemma pch_17 : (List.range' 3693 100).countP isPrimeB = 11 := by decide
private lemma pch_18 : (List.range' 3793 100).countP isPrimeB = 13 := by decide
private lemma pch_19 : (List.range' 3893 100).countP isPrimeB = 11 := by decide
private lemma pch_20 : (List.range' 3993 100).countP isPrimeB = 13 := by decide
private lemma pch_21 : (List.range' 4093 100).countP isPrimeB = 11 := by decide
private lemma pch_22 : (List.range' 4193 100).countP isPrimeB = 15 := by decide
private lemma pch_23 : (List.range' 4293 100).countP isPrimeB = 9 := by decide
private lemma pch_24 : (List.range' 4393 30).countP isPrimeB = 3 := by decide

private lemma win_0 : (List.range' 1993 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_1 : (List.range' 2093 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_2 : (List.range' 2193 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_3 : (List.range' 2293 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_4 : (List.range' 2393 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_5 : (List.range' 2493 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_6 : (List.range' 2593 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_7 : (List.range' 2693 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_8 : (List.range' 2793 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_9 : (List.range' 2893 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_10 : (List.range' 2993 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_11 : (List.range' 3093 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_12 : (List.range' 3193 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_13 : (List.range' 3293 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_14 : (List.range' 3393 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_15 : (List.range' 3493 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_16 : (List.range' 3593 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_17 : (List.range' 3693 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_18 : (List.range' 3793 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_19 : (List.range' 3893 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_20 : (List.range' 3993 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_21 : (List.range' 4093 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_22 : (List.range' 4193 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_23 : (List.range' 4293 100).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide
private lemma win_24 : (List.range' 4393 31).all (fun x => !isPrimeB x || decide (3 ≤ (List.range' x 45).countP isPrimeB)) = true := by decide

private lemma count_1993 : Nat.count Nat.Prime 1993 = 300 := by
  have h0 := step_pc 0 100 25 pc_0 (by omega)
  have h1 := step_pc 100 100 21 pc_1 (by omega)
  have h2 := step_pc 200 100 16 pc_2 (by omega)
  have h3 := step_pc 300 100 16 pc_3 (by omega)
  have h4 := step_pc 400 100 17 pc_4 (by omega)
  have h5 := step_pc 500 100 14 pc_5 (by omega)
  have h6 := step_pc 600 100 16 pc_6 (by omega)
  have h7 := step_pc 700 100 14 pc_7 (by omega)
  have h8 := step_pc 800 100 15 pc_8 (by omega)
  have h9 := step_pc 900 100 14 pc_9 (by omega)
  have h10 := step_pc 1000 100 16 pc_10 (by omega)
  have h11 := step_pc 1100 100 12 pc_11 (by omega)
  have h12 := step_pc 1200 100 15 pc_12 (by omega)
  have h13 := step_pc 1300 100 11 pc_13 (by omega)
  have h14 := step_pc 1400 100 17 pc_14 (by omega)
  have h15 := step_pc 1500 100 12 pc_15 (by omega)
  have h16 := step_pc 1600 100 15 pc_16 (by omega)
  have h17 := step_pc 1700 100 12 pc_17 (by omega)
  have h18 := step_pc 1800 100 12 pc_18 (by omega)
  have h19 := step_pc 1900 93 10 pc_19 (by omega)
  have c0 : Nat.count Nat.Prime 100 = 25 := by rw [h0, Nat.count_zero]
  have c1 : Nat.count Nat.Prime 200 = 46 := by rw [h1, c0]
  have c2 : Nat.count Nat.Prime 300 = 62 := by rw [h2, c1]
  have c3 : Nat.count Nat.Prime 400 = 78 := by rw [h3, c2]
  have c4 : Nat.count Nat.Prime 500 = 95 := by rw [h4, c3]
  have c5 : Nat.count Nat.Prime 600 = 109 := by rw [h5, c4]
  have c6 : Nat.count Nat.Prime 700 = 125 := by rw [h6, c5]
  have c7 : Nat.count Nat.Prime 800 = 139 := by rw [h7, c6]
  have c8 : Nat.count Nat.Prime 900 = 154 := by rw [h8, c7]
  have c9 : Nat.count Nat.Prime 1000 = 168 := by rw [h9, c8]
  have c10 : Nat.count Nat.Prime 1100 = 184 := by rw [h10, c9]
  have c11 : Nat.count Nat.Prime 1200 = 196 := by rw [h11, c10]
  have c12 : Nat.count Nat.Prime 1300 = 211 := by rw [h12, c11]
  have c13 : Nat.count Nat.Prime 1400 = 222 := by rw [h13, c12]
  have c14 : Nat.count Nat.Prime 1500 = 239 := by rw [h14, c13]
  have c15 : Nat.count Nat.Prime 1600 = 251 := by rw [h15, c14]
  have c16 : Nat.count Nat.Prime 1700 = 266 := by rw [h16, c15]
  have c17 : Nat.count Nat.Prime 1800 = 278 := by rw [h17, c16]
  have c18 : Nat.count Nat.Prime 1900 = 290 := by rw [h18, c17]
  have c19 : Nat.count Nat.Prime 1993 = 300 := by rw [h19, c18]
  exact c19

private lemma count_4423 : Nat.count Nat.Prime 4423 = 601 := by
  have c19 : Nat.count Nat.Prime 1993 = 300 := count_1993
  have hh0 := step_pc 1993 100 16 pch_0 (by omega)
  have hh1 := step_pc 2093 100 11 pch_1 (by omega)
  have hh2 := step_pc 2193 100 13 pch_2 (by omega)
  have hh3 := step_pc 2293 100 15 pch_3 (by omega)
  have hh4 := step_pc 2393 100 12 pch_4 (by omega)
  have hh5 := step_pc 2493 100 10 pch_5 (by omega)
  have hh6 := step_pc 2593 100 14 pch_6 (by omega)
  have hh7 := step_pc 2693 100 15 pch_7 (by omega)
  have hh8 := step_pc 2793 100 12 pch_8 (by omega)
  have hh9 := step_pc 2893 100 11 pch_9 (by omega)
  have hh10 := step_pc 2993 100 13 pch_10 (by omega)
  have hh11 := step_pc 3093 100 10 pch_11 (by omega)
  have hh12 := step_pc 3193 100 10 pch_12 (by omega)
  have hh13 := step_pc 3293 100 16 pch_13 (by omega)
  have hh14 := step_pc 3393 100 10 pch_14 (by omega)
  have hh15 := step_pc 3493 100 14 pch_15 (by omega)
  have hh16 := step_pc 3593 100 13 pch_16 (by omega)
  have hh17 := step_pc 3693 100 11 pch_17 (by omega)
  have hh18 := step_pc 3793 100 13 pch_18 (by omega)
  have hh19 := step_pc 3893 100 11 pch_19 (by omega)
  have hh20 := step_pc 3993 100 13 pch_20 (by omega)
  have hh21 := step_pc 4093 100 11 pch_21 (by omega)
  have hh22 := step_pc 4193 100 15 pch_22 (by omega)
  have hh23 := step_pc 4293 100 9 pch_23 (by omega)
  have hh24 := step_pc 4393 30 3 pch_24 (by omega)
  have ch0 : Nat.count Nat.Prime 2093 = 316 := by rw [hh0, c19]
  have ch1 : Nat.count Nat.Prime 2193 = 327 := by rw [hh1, ch0]
  have ch2 : Nat.count Nat.Prime 2293 = 340 := by rw [hh2, ch1]
  have ch3 : Nat.count Nat.Prime 2393 = 355 := by rw [hh3, ch2]
  have ch4 : Nat.count Nat.Prime 2493 = 367 := by rw [hh4, ch3]
  have ch5 : Nat.count Nat.Prime 2593 = 377 := by rw [hh5, ch4]
  have ch6 : Nat.count Nat.Prime 2693 = 391 := by rw [hh6, ch5]
  have ch7 : Nat.count Nat.Prime 2793 = 406 := by rw [hh7, ch6]
  have ch8 : Nat.count Nat.Prime 2893 = 418 := by rw [hh8, ch7]
  have ch9 : Nat.count Nat.Prime 2993 = 429 := by rw [hh9, ch8]
  have ch10 : Nat.count Nat.Prime 3093 = 442 := by rw [hh10, ch9]
  have ch11 : Nat.count Nat.Prime 3193 = 452 := by rw [hh11, ch10]
  have ch12 : Nat.count Nat.Prime 3293 = 462 := by rw [hh12, ch11]
  have ch13 : Nat.count Nat.Prime 3393 = 478 := by rw [hh13, ch12]
  have ch14 : Nat.count Nat.Prime 3493 = 488 := by rw [hh14, ch13]
  have ch15 : Nat.count Nat.Prime 3593 = 502 := by rw [hh15, ch14]
  have ch16 : Nat.count Nat.Prime 3693 = 515 := by rw [hh16, ch15]
  have ch17 : Nat.count Nat.Prime 3793 = 526 := by rw [hh17, ch16]
  have ch18 : Nat.count Nat.Prime 3893 = 539 := by rw [hh18, ch17]
  have ch19 : Nat.count Nat.Prime 3993 = 550 := by rw [hh19, ch18]
  have ch20 : Nat.count Nat.Prime 4093 = 563 := by rw [hh20, ch19]
  have ch21 : Nat.count Nat.Prime 4193 = 574 := by rw [hh21, ch20]
  have ch22 : Nat.count Nat.Prime 4293 = 589 := by rw [hh22, ch21]
  have ch23 : Nat.count Nat.Prime 4393 = 598 := by rw [hh23, ch22]
  have ch24 : Nat.count Nat.Prime 4423 = 601 := by rw [hh24, ch23]
  exact ch24

private lemma win_ok (p : ℕ) (hlo : 1993 ≤ p) (hhi : p ≤ 4423) (hp : p.Prime) :
    3 ≤ (List.range' p 45).countP isPrimeB := by
  have hcheck : (!isPrimeB p || decide (3 ≤ (List.range' p 45).countP isPrimeB)) = true := by
    if hw0 : p < 2093 then
      exact List.all_eq_true.mp win_0 p (List.mem_range'.mpr ⟨p - 1993, by omega, by omega⟩)
    else
    if hw1 : p < 2193 then
      exact List.all_eq_true.mp win_1 p (List.mem_range'.mpr ⟨p - 2093, by omega, by omega⟩)
    else
    if hw2 : p < 2293 then
      exact List.all_eq_true.mp win_2 p (List.mem_range'.mpr ⟨p - 2193, by omega, by omega⟩)
    else
    if hw3 : p < 2393 then
      exact List.all_eq_true.mp win_3 p (List.mem_range'.mpr ⟨p - 2293, by omega, by omega⟩)
    else
    if hw4 : p < 2493 then
      exact List.all_eq_true.mp win_4 p (List.mem_range'.mpr ⟨p - 2393, by omega, by omega⟩)
    else
    if hw5 : p < 2593 then
      exact List.all_eq_true.mp win_5 p (List.mem_range'.mpr ⟨p - 2493, by omega, by omega⟩)
    else
    if hw6 : p < 2693 then
      exact List.all_eq_true.mp win_6 p (List.mem_range'.mpr ⟨p - 2593, by omega, by omega⟩)
    else
    if hw7 : p < 2793 then
      exact List.all_eq_true.mp win_7 p (List.mem_range'.mpr ⟨p - 2693, by omega, by omega⟩)
    else
    if hw8 : p < 2893 then
      exact List.all_eq_true.mp win_8 p (List.mem_range'.mpr ⟨p - 2793, by omega, by omega⟩)
    else
    if hw9 : p < 2993 then
      exact List.all_eq_true.mp win_9 p (List.mem_range'.mpr ⟨p - 2893, by omega, by omega⟩)
    else
    if hw10 : p < 3093 then
      exact List.all_eq_true.mp win_10 p (List.mem_range'.mpr ⟨p - 2993, by omega, by omega⟩)
    else
    if hw11 : p < 3193 then
      exact List.all_eq_true.mp win_11 p (List.mem_range'.mpr ⟨p - 3093, by omega, by omega⟩)
    else
    if hw12 : p < 3293 then
      exact List.all_eq_true.mp win_12 p (List.mem_range'.mpr ⟨p - 3193, by omega, by omega⟩)
    else
    if hw13 : p < 3393 then
      exact List.all_eq_true.mp win_13 p (List.mem_range'.mpr ⟨p - 3293, by omega, by omega⟩)
    else
    if hw14 : p < 3493 then
      exact List.all_eq_true.mp win_14 p (List.mem_range'.mpr ⟨p - 3393, by omega, by omega⟩)
    else
    if hw15 : p < 3593 then
      exact List.all_eq_true.mp win_15 p (List.mem_range'.mpr ⟨p - 3493, by omega, by omega⟩)
    else
    if hw16 : p < 3693 then
      exact List.all_eq_true.mp win_16 p (List.mem_range'.mpr ⟨p - 3593, by omega, by omega⟩)
    else
    if hw17 : p < 3793 then
      exact List.all_eq_true.mp win_17 p (List.mem_range'.mpr ⟨p - 3693, by omega, by omega⟩)
    else
    if hw18 : p < 3893 then
      exact List.all_eq_true.mp win_18 p (List.mem_range'.mpr ⟨p - 3793, by omega, by omega⟩)
    else
    if hw19 : p < 3993 then
      exact List.all_eq_true.mp win_19 p (List.mem_range'.mpr ⟨p - 3893, by omega, by omega⟩)
    else
    if hw20 : p < 4093 then
      exact List.all_eq_true.mp win_20 p (List.mem_range'.mpr ⟨p - 3993, by omega, by omega⟩)
    else
    if hw21 : p < 4193 then
      exact List.all_eq_true.mp win_21 p (List.mem_range'.mpr ⟨p - 4093, by omega, by omega⟩)
    else
    if hw22 : p < 4293 then
      exact List.all_eq_true.mp win_22 p (List.mem_range'.mpr ⟨p - 4193, by omega, by omega⟩)
    else
    if hw23 : p < 4393 then
      exact List.all_eq_true.mp win_23 p (List.mem_range'.mpr ⟨p - 4293, by omega, by omega⟩)
    else
    exact List.all_eq_true.mp win_24 p (List.mem_range'.mpr ⟨p - 4393, by omega, by omega⟩)
  have hpb : isPrimeB p = true := (isPrimeB_iff (by omega)).mpr hp
  simp [hpb] at hcheck
  exact hcheck

theorem OMA.solution :
    OMA.R_oeis_a283225_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hsq _
  set p := pr k
  have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hcp : Nat.count Nat.Prime p = k - 1 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hp_ge : 1993 ≤ p := by
    by_contra hlt
    have : Nat.count Nat.Prime p < Nat.count Nat.Prime 1993 := by
      have h1 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime 1993 := Nat.count_monotone Nat.Prime (by omega)
      rw [Nat.count_succ, if_pos hp_prime] at h1
      omega
    rw [hcp, count_1993] at this
    omega
  have hp_le : p ≤ 4423 := by
    by_contra hgt
    have : Nat.count Nat.Prime 4423 < Nat.count Nat.Prime p := by
      have h1 : Nat.count Nat.Prime (4423 + 1) ≤ Nat.count Nat.Prime p := Nat.count_monotone Nat.Prime (by omega)
      rw [Nat.count_succ, if_pos (by norm_num : Nat.Prime 4423)] at h1
      omega
    rw [hcp, count_4423] at this
    omega
  have hw : 3 ≤ (List.range' p 45).countP isPrimeB := win_ok p hp_ge hp_le hp_prime
  have hc45 : k + 2 ≤ Nat.count Nat.Prime (p + 45) := by
    rw [count_add_eq p 45 (by omega), hcp]
    omega
  have hpr2_lt : pr (k + 2) < p + 45 := by
    by_contra hge
    have hm : Nat.count Nat.Prime (p + 45) ≤ Nat.count Nat.Prime (pr (k + 2)) :=
      Nat.count_monotone Nat.Prime (Nat.le_of_not_lt hge)
    have hcnt2 : Nat.count Nat.Prime (pr (k + 2)) = k + 1 := by
      change Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 2 - 1)) = k + 1
      rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 2 - 1)]
      omega
    rw [hcnt2] at hm
    omega
  have hgap : pr (k + 2) - p ≤ 44 := by omega
  have hgap_sq : (pr (k + 2) - p) ^ 2 ≤ 44 ^ 2 := Nat.pow_le_pow_left hgap 2
  norm_num at hgap_sq
  omega
