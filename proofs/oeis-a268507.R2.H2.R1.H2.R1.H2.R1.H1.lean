import OMAReductions.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1

-- Proof oeis-a268507.R2.H2.R1.H2.R1.H2.R1.H1:
-- Only 46 values n = 24*t + 23 (t ∈ [46, 91]) lie in (1115, 2230].
-- For each, an explicit c with c^2 ≤ 3*n ≤ 5*c^2/4 and a certified prime factorization
-- of 3*n - c^2 verify that every prime q ≡ 3 (mod 4) occurs with even exponent.
-- Verified in a single kernel-checked table (zero native_decide, zero set_option).
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 1220) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma prime_of_isPrimeB {p : ℕ} (hp : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨h2, _⟩, hall⟩ := hp
  by_contra hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm_le : p.minFac ≤ 34 := by
    by_contra hgt
    have : (34 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm_mem : p.minFac ∈ smallPrimes := by
    have : ∀ q : ℕ, q ≤ 34 → (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31) ∨ ¬ q.Prime := by
      intro q hq; interval_cases q <;> decide
    rcases this p.minFac hm_le with hm | hnot
    · simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]; exact hm
    · exact absurd hm_prime hnot
  rcases hall p.minFac hm_mem with heq | hmod
  · rw [← heq] at hm_sq; nlinarith
  · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private def prodList : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodList rest

private def fsOk (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    isPrimeB p && decide (lo < p ∧ 1 ≤ e ∧ (p % 4 = 3 → e % 2 = 0)) && fsOk p rest

private lemma not_dvd_prodList {q lo : ℕ} (hq : q.Prime) (hqle : q ≤ lo) :
    ∀ fs : List (ℕ × ℕ), fsOk lo fs = true → ¬ q ∣ prodList fs
  | [], _ => by simp [prodList]; exact hq.ne_one
  | (p, e) :: rest, hs => by
    simp only [fsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hpb, hlop, _, _⟩, hrest⟩ := hs
    have hp : p.Prime := prime_of_isPrimeB hpb
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have := hq.dvd_of_dvd_pow h1
      rcases hp.eq_one_or_self_of_dvd q this with rfl | heq
      · exact hq.ne_one rfl
      · omega
    · exact not_dvd_prodList hq (by omega) rest hrest h2

private lemma padic_ok_of_fsOk :
    ∀ (lo : ℕ) (fs : List (ℕ × ℕ)), fsOk lo fs = true →
      ∀ q ∈ (prodList fs).primeFactors, q % 4 = 3 → Even (padicValNat q (prodList fs))
  | _, [], _ => by simp [prodList]
  | lo, (p, e) :: rest, hs => by
    simp only [fsOk, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hpb, hlop, _, he_even⟩, hrest⟩ := hs
    have hp : p.Prime := prime_of_isPrimeB hpb
    have : Fact p.Prime := ⟨hp⟩
    have hrest_pos : prodList rest ≠ 0 := by
      have : ∀ (l : ℕ) (xs : List (ℕ × ℕ)), fsOk l xs = true → prodList xs ≠ 0 := by
        intro l xs hxs
        induction xs generalizing l with
        | nil => simp [prodList]
        | cons hd tl ih =>
          obtain ⟨r, k⟩ := hd
          simp only [fsOk, Bool.and_eq_true, decide_eq_true_eq] at hxs
          have hr : r.Prime := prime_of_isPrimeB hxs.1.1
          exact mul_ne_zero (pow_ne_zero k hr.ne_zero) (ih r hxs.2)
      exact this p rest hrest
    have hp_ndvd : ¬ p ∣ prodList rest := not_dvd_prodList hp le_rfl rest hrest
    intro q hq hq3
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqp⟩
    have hqdvd : q ∣ p ^ e * prodList rest := Nat.dvd_of_mem_primeFactors hq
    rw [prodList, padicValNat.mul (pow_ne_zero e hp.ne_zero) hrest_pos]
    rcases hqp.dvd_mul.mp hqdvd with h1 | h2
    · have hqp_eq : q = p := by
        have := hqp.dvd_of_dvd_pow h1
        exact (hp.eq_one_or_self_of_dvd q this).resolve_left hqp.ne_one
      subst hqp_eq
      have hv_rest : padicValNat q (prodList rest) = 0 :=
        padicValNat.eq_zero_of_not_dvd hp_ndvd
      rw [padicValNat.prime_pow, hv_rest, add_zero]
      exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (he_even hq3))
    · have hq_ne_p : q ≠ p := fun heq => hp_ndvd (heq ▸ h2)
      have hv_pow : padicValNat q (p ^ e) = 0 :=
        padicValNat.eq_zero_of_not_dvd (fun hd => hq_ne_p ((hp.eq_one_or_self_of_dvd q (hqp.dvd_of_dvd_pow hd)).resolve_left hqp.ne_one))
      rw [hv_pow, zero_add]
      have hq_mem : q ∈ (prodList rest).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqp, h2, hrest_pos⟩
      exact padic_ok_of_fsOk p rest hrest q hq_mem hq3

private def checkTbl : List (ℕ × ℕ × List (ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (t, c, fs) :: rest, lo, k + 1 =>
    let n := 24 * t + 23
    decide (t = lo ∧ c ^ 2 ≤ 3 * n ∧ 12 * n ≤ 5 * c ^ 2 ∧ prodList fs = 3 * n - c ^ 2) &&
    fsOk 0 fs && checkTbl rest (lo + 1) k
  | _, _, _ => false

private lemma exists_of_checkTbl (l : List (ℕ × ℕ × List (ℕ × ℕ))) (lo len : ℕ)
    (hc : checkTbl l lo len = true) (t : ℕ) (hlo : lo ≤ t) (hhi : t < lo + len) :
    ∃ c : ℕ, c ^ 2 ≤ 3 * (24 * t + 23) ∧ 12 * (24 * t + 23) ≤ 5 * c ^ 2 ∧
      ∀ q ∈ (3 * (24 * t + 23) - c ^ 2).primeFactors, q % 4 = 3 →
        Even (padicValNat q (3 * (24 * t + 23) - c ^ 2)) := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkTbl] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkTbl] at hc
    | succ k =>
      obtain ⟨t', c, fs⟩ := hd
      simp only [checkTbl, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hc1, hc2, hprod⟩, hfs⟩, hrest⟩ := hc
      by_cases heq : t = t'
      · rw [heq]
        refine ⟨c, hc1, hc2, ?_⟩
        rw [← hprod]
        exact padic_ok_of_fsOk 0 fs hfs
      · exact ih (t' + 1) k hrest (by omega) (by omega)

private def tbl : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(46, 55, [(2,2),(89,1)]),
  (47, 56, [(317,1)]),
  (48, 55, [(2,2),(5,3)]),
  (49, 56, [(461,1)]),
  (50, 56, [(13,1),(41,1)]),
  (51, 56, [(5,1),(11,2)]),
  (52, 56, [(677,1)]),
  (53, 58, [(521,1)]),
  (54, 58, [(593,1)]),
  (55, 59, [(2,2),(137,1)]),
  (56, 62, [(257,1)]),
  (57, 58, [(809,1)]),
  (58, 62, [(401,1)]),
  (59, 61, [(2,2),(149,1)]),
  (60, 62, [(5,1),(109,1)]),
  (61, 61, [(2,2),(5,1),(37,1)]),
  (62, 62, [(13,1),(53,1)]),
  (63, 61, [(2,2),(13,1),(17,1)]),
  (64, 62, [(7,2),(17,1)]),
  (65, 62, [(5,1),(181,1)]),
  (66, 64, [(5,2),(29,1)]),
  (67, 64, [(797,1)]),
  (68, 65, [(2,2),(5,1),(37,1)]),
  (69, 64, [(941,1)]),
  (70, 64, [(1013,1)]),
  (71, 67, [(2,2),(173,1)]),
  (72, 65, [(2,2),(257,1)]),
  (73, 68, [(701,1)]),
  (74, 68, [(773,1)]),
  (75, 67, [(2,2),(5,1),(7,2)]),
  (76, 70, [(641,1)]),
  (77, 74, [(137,1)]),
  (78, 68, [(1061,1)]),
  (79, 70, [(857,1)]),
  (80, 70, [(929,1)]),
  (81, 74, [(5,2),(17,1)]),
  (82, 70, [(29,1),(37,1)]),
  (83, 70, [(5,1),(229,1)]),
  (84, 70, [(1217,1)]),
  (85, 77, [(2,2),(5,1),(13,1)]),
  (86, 71, [(2,2),(5,1),(61,1)]),
  (87, 74, [(857,1)]),
  (88, 73, [(2,2),(269,1)]),
  (89, 76, [(701,1)]),
  (90, 73, [(2,2),(5,1),(61,1)]),
  (91, 74, [(5,1),(229,1)])]

private lemma chk : checkTbl tbl 46 46 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a268507_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hmod
  have heq : n = 24 * (n / 24) + 23 := by omega
  rw [heq]
  exact exists_of_checkTbl tbl 46 46 chk (n / 24) (by omega) (by omega)
