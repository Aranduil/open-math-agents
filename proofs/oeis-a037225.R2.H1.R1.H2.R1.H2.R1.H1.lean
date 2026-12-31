import OMAReductions.R_oeis_a037225_R2_H1_R1_H2_R1_H2_R1

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def divOut (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 1)
  | fuel + 1, m =>
    if m % p == 0 then
      let m' := m / p
      let res := divOut p fuel m'
      if m' % p == 0 then (res.1, p * res.2) else (res.1, (p - 1) * res.2)
    else (m, 1)

private def stripList : List ℕ → ℕ → ℕ × ℕ
  | [], m => (m, 1)
  | p :: ps, m =>
    let r1 := divOut p 8 m
    let r2 := stripList ps r1.1
    (r2.1, r1.2 * r2.2)

private lemma divOut_totient (p : ℕ) (hp : p.Prime) :
    ∀ fuel m : ℕ, m.totient = (divOut p fuel m).1.totient * (divOut p fuel m).2
  | 0, m => by simp [divOut]
  | fuel + 1, m => by
    simp only [divOut]
    split
    · rename_i hmod
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hm : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      have ih := divOut_totient p hp fuel (m / p)
      split
      · rename_i hmod'
        have hdvd' : p ∣ m / p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod')
        conv_lhs => rw [hm]
        rw [Nat.totient_mul_of_prime_of_dvd hp hdvd', ih]
        ring
      · rename_i hmod'
        have hndvd' : ¬ p ∣ m / p := fun h => hmod' (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        conv_lhs => rw [hm]
        rw [Nat.totient_mul_of_prime_of_not_dvd hp hndvd', ih]
        ring
    · simp

private lemma divOut_dvd (p : ℕ) : ∀ fuel m : ℕ, (divOut p fuel m).1 ∣ m
  | 0, m => dvd_refl m
  | fuel + 1, m => by
    simp only [divOut]
    split
    · rename_i hmod
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have h1 : (divOut p fuel (m / p)).1 ∣ m / p := divOut_dvd p fuel (m / p)
      have h2 : m / p ∣ m := Nat.div_dvd_of_dvd hdvd
      split <;> exact dvd_trans h1 h2
    · exact dvd_refl m

private lemma stripList_totient :
    ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) →
      ∀ m : ℕ, m.totient = (stripList ps m).1.totient * (stripList ps m).2
  | [], _, m => by simp [stripList]
  | p :: ps, hps, m => by
    simp only [stripList]
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have h1 := divOut_totient p hp 8 m
    have h2 := stripList_totient ps hps' (divOut p 8 m).1
    rw [h1, h2]
    ring

private lemma stripList_dvd : ∀ ps : List ℕ, ∀ m : ℕ, (stripList ps m).1 ∣ m
  | [], m => dvd_refl m
  | p :: ps, m =>
    dvd_trans (stripList_dvd ps (divOut p 8 m).1) (divOut_dvd p 8 m)

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma odd_prime_le_49_mem :
    ∀ d : Fin 50, d.1.Prime → d.1 ≠ 2 → d.1 ∈ smallPrimes := by decide

private def checkOne (k : ℕ) : Bool :=
  let n := 601 + k
  let m := 2 * n + 1
  let res := stripList smallPrimes m
  let q := res.1
  let φ := res.2
  let okQ := smallPrimes.all (fun p => q % p != 0)
  let phi := if q == 1 then φ else (q - 1) * φ
  okQ && (q == m || (2 * n) % phi != 0)

private def checkInterval : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if hi ≤ lo then true else checkOne lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if lo + 1 == hi then checkOne lo
    else
      let mid := (lo + hi) / 2
      checkInterval fuel lo mid && checkInterval fuel mid hi

private lemma checkInterval_spec : ∀ fuel lo hi k : ℕ,
    checkInterval fuel lo hi = true → hi - lo ≤ 2 ^ fuel → lo ≤ k → k < hi → checkOne k = true
  | 0, lo, hi, k, h, hlen, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk
    simp only [checkInterval, show ¬ hi ≤ k by omega, ↓reduceIte] at h
    exact h
  | fuel + 1, lo, hi, k, h, hlen, hlo, hhi => by
    simp only [checkInterval] at h
    split_ifs at h with h1 h2
    · omega
    · have hk : k = lo := by
        have := beq_iff_eq.mp h2
        omega
      subst hk
      exact h
    · simp only [Bool.and_eq_true] at h
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by ring
      by_cases hlt : k < (lo + hi) / 2
      · exact checkInterval_spec fuel lo ((lo + hi) / 2) k h.1 (by omega) hlo hlt
      · exact checkInterval_spec fuel ((lo + hi) / 2) hi k h.2 (by omega) (by omega) hhi

private lemma check_0_100 : checkInterval 7 0 100 = true := by decide
private lemma check_100_200 : checkInterval 7 100 200 = true := by decide
private lemma check_200_300 : checkInterval 7 200 300 = true := by decide
private lemma check_300_400 : checkInterval 7 300 400 = true := by decide
private lemma check_400_500 : checkInterval 7 400 500 = true := by decide
private lemma check_500_600 : checkInterval 7 500 600 = true := by decide

private lemma checkOne_all (k : ℕ) (hk : k < 600) : checkOne k = true := by
  by_cases h1 : k < 100
  · exact checkInterval_spec 7 0 100 k check_0_100 (by norm_num) (by omega) h1
  · by_cases h2 : k < 200
    · exact checkInterval_spec 7 100 200 k check_100_200 (by norm_num) (by omega) h2
    · by_cases h3 : k < 300
      · exact checkInterval_spec 7 200 300 k check_200_300 (by norm_num) (by omega) h3
      · by_cases h4 : k < 400
        · exact checkInterval_spec 7 300 400 k check_300_400 (by norm_num) (by omega) h4
        · by_cases h5 : k < 500
          · exact checkInterval_spec 7 400 500 k check_400_500 (by norm_num) (by omega) h5
          · exact checkInterval_spec 7 500 600 k check_500_600 (by norm_num) (by omega) hk

theorem OMA.solution : OMA.R_oeis_a037225_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hcomp
  rcases hcomp with ⟨d, hd_dvd, hd1, hdm⟩
  have hchk := checkOne_all (n - 601) (by omega)
  have hn_eq : 601 + (n - 601) = n := by omega
  dsimp only [checkOne] at hchk
  rw [hn_eq] at hchk
  generalize hm_def : 2 * n + 1 = m at hchk hd_dvd hdm ⊢
  have hm_le : m ≤ 2401 := by omega
  have hm_ge : 1203 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by omega
  have hst := stripList_totient smallPrimes smallPrimes_prime m
  have hqdvd := stripList_dvd smallPrimes m
  generalize hres : stripList smallPrimes m = res at hchk hst hqdvd
  rcases res with ⟨q, φ⟩
  dsimp only at hchk hst hqdvd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  have hokQ : ∀ p ∈ smallPrimes, ¬ p ∣ q := by
    intro p hp hdvd
    have h1 := List.all_eq_true.mp hchk.1 p hp
    simp only [bne_iff_ne, ne_eq] at h1
    exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  have hm_not_prime : ¬ m.Prime := by
    intro hpr
    rcases hpr.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega
  have hqm : q ≠ m := by
    have hmf_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmf_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm_not_prime
    have hmf_lt : m.minFac < 50 := by nlinarith
    have hmf_ne2 : m.minFac ≠ 2 := by
      intro h2
      rw [h2] at hmf_dvd
      omega
    have hmf_mem : m.minFac ∈ smallPrimes :=
      odd_prime_le_49_mem ⟨m.minFac, hmf_lt⟩ hmf_prime hmf_ne2
    intro heq
    rw [heq] at hokQ
    exact hokQ m.minFac hmf_mem hmf_dvd
  have hmod : (2 * n) % (if q = 1 then φ else (q - 1) * φ) ≠ 0 := by
    rcases hchk.2 with heq | hmod
    · exact absurd heq hqm
    · exact hmod
  have htot : m.totient = if q = 1 then φ else (q - 1) * φ := by
    by_cases hq1 : q = 1
    · subst hq1
      simpa using hst
    · have hq0 : q ≠ 0 := by
        intro h0
        rw [h0, zero_dvd_iff] at hqdvd
        omega
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) hqdvd
      have hq_prime : q.Prime := by
        by_contra hqnp
        have hf_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
        have hf_dvd : q.minFac ∣ q := Nat.minFac_dvd q
        have hf_sq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hqnp
        have hf_lt : q.minFac < 50 := by nlinarith
        have hf_ne2 : q.minFac ≠ 2 := by
          intro h2
          rw [h2] at hf_dvd
          have h2m : 2 ∣ m := dvd_trans hf_dvd hqdvd
          omega
        have hf_mem : q.minFac ∈ smallPrimes :=
          odd_prime_le_49_mem ⟨q.minFac, hf_lt⟩ hf_prime hf_ne2
        exact hokQ q.minFac hf_mem hf_dvd
      rw [if_neg hq1, hst, Nat.totient_prime hq_prime]
  rw [htot]
  intro hdvd
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
