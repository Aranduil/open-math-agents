import FormalConjectures.ErdosProblems.«727»

/-! Balakran’s theorem with bounded witness ratios.

Based on the prime-pair construction in
https://github.com/lefttosolve2/open-math-agents/blob/207e1eb6174a4c7633d7edc0d12cc6368f8322f0/proofs/Erdos727.erdos_727.variants.k_1.lean
We use a single carry test for both odd primes and the digit-sum form of
Kummer for 2. Working in a fixed shell gives bounded ratios between witnesses.

-/

private lemma cp {x y : ℕ} (i j : ℕ) (hx : x.Prime) (hy : y.Prime) (h : x ≠ y) :
    (x ^ i).Coprime (y ^ j) := Nat.Coprime.pow i j ((Nat.coprime_primes hx hy).2 h)

-- The first two digits of n both produce carries in n+n.
private lemma squared {p m n : ℕ} (hp : p.Prime) (hn : n + 1 = p * m)
    (d : ℕ) (hl : (2 * d + 1) * p < 2 * m) (hu : m ≤ (d + 1) * p) :
    p ^ 2 ∣ (n + n).choose n := by
  have hp2 := hp.two_le
  have lo := Nat.mul_le_mul_left p (show (2 * d + 1) * p + 1 ≤ 2 * m from hl)
  have hi := Nat.mul_le_mul_left p hu
  have hd : n / p ^ 2 = d := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have mod := Nat.div_add_mod n (p ^ 2)
  rw [hd] at mod
  have second : p ^ 2 ≤ 2 * (n % p ^ 2) := by nlinarith
  have first := (Nat.mod_eq_sub_iff (by decide : 0 < 1) (by omega : 1 ≤ p)).2 ⟨m, hn⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne', padicValNat_choose' (lt_add_one _)]
  have hlog := Nat.le_log_of_pow_le hp.one_lt
    (by have := Nat.mod_le n (p ^ 2); omega : p ^ 2 ≤ n + n)
  apply le_trans (show 2 ≤ ({1, 2} : Finset ℕ).card by decide)
  apply Finset.card_le_card
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter,
    Finset.mem_Ico, pow_one]
  omega

private lemma oneBit (w : ℕ) (hw : 0 < w) (hs : (Nat.digits 2 w).sum ≤ 1) :
    (Nat.digits 2 w).sum = 1 ∧ ∃ j : ℕ, w = 2 ^ j := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases h : w = 1
    · subst w; exact ⟨by decide, 0, rfl⟩
    rw [Nat.digits_def' one_lt_two hw, List.sum_cons] at hs ⊢
    obtain ⟨he, j, hj⟩ := ih (w / 2) (by omega) (by omega) (by omega)
    exact ⟨by omega, j + 1, by rw [pow_succ]; omega⟩

private lemma binary {w n : ℕ} (hw : 0 < w) (hn : n = 4 * w + 3)
    (hno : ∀ j : ℕ, w ≠ 2 ^ j) : 2 ^ 4 ∣ (n + n).choose n := by
  have hs : 2 ≤ (Nat.digits 2 w).sum := by
    by_contra! h
    obtain ⟨_, j, hj⟩ := oneBit w hw (by omega)
    exact hno j hj
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (n := n) (k := n)
  have hd : Nat.digits 2 (n + n) = 0 :: Nat.digits 2 n := by
    rw [← two_mul, Nat.digits_base_mul one_lt_two (by omega)]
  have he : Nat.digits 2 n = 1 :: 1 :: Nat.digits 2 w := by
    rw [show n = 1 + 2 * (1 + 2 * w) by omega,
      Nat.digits_add 2 one_lt_two 1 _ one_lt_two (by simp),
      Nat.digits_add 2 one_lt_two 1 _ one_lt_two (by simp)]
  simp only [hd, he, List.sum_cons] at h
  rw [padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne']
  omega

-- In this shell, adding one to a power of two introduces a factor 3 or 5.
private lemma avoid {a b m : ℕ} (ha : a.Prime) (hb : b.Prime) (ha5 : 5 < a) (hb5 : 5 < b)
    (hl : 16 ^ m < a * b - 1) (hu : a * b < 16 ^ (m + 1)) (k : ℕ) (hk : a * b - 1 = 2 ^ k) : False := by
  have small {r : ℕ} (hr : r.Prime) (hr5 : r ≤ 5) (hd : r ∣ a * b) : False := by
    rcases hr.dvd_mul.1 hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr ha).1 h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hb).1 h; omega
  have h : 2 ^ (4 * m) < 2 ^ k ∧ 2 ^ k < 2 ^ (4 * (m + 1)) := by
    rw [pow_mul, pow_mul, ← hk]
    exact ⟨hl, by change a * b - 1 < 16 ^ (m + 1); omega⟩
  rw [Nat.pow_lt_pow_iff_right one_lt_two, Nat.pow_lt_pow_iff_right one_lt_two] at h
  have h3 : 16 ^ m % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h5 : 16 ^ m % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  obtain rfl | rfl | rfl : k = 4 * m + 1 ∨ k = 4 * m + 2 ∨ k = 4 * m + 3 := by omega
  · rw [pow_add, pow_mul] at hk
    exact small Nat.prime_three (by decide) (by norm_num at hk; omega)
  · rw [pow_add, pow_mul] at hk
    exact small Nat.prime_five le_rfl (by norm_num at hk; omega)
  · rw [pow_add, pow_mul] at hk
    exact small Nat.prime_three (by decide) (by norm_num at hk; omega)

/-- The desired witnesses already occur in each interval (N, 768N] for N ≥ 16. -/
theorem OMA.nearby (N : ℕ) (hN : 16 ≤ N) :
    ∃ n : ℕ, N < n ∧ n ≤ 768 * N ∧ (n + 1).factorial ^ 2 ∣ (2 * n).factorial := by
  -- Put X² at the first power of 16 above N.
  let m := Nat.log 16 N + 1
  let X := 4 ^ m
  have hnX : N < 16 ^ m := Nat.lt_pow_succ_log_self (by norm_num) N
  have hXm : 16 ^ m ≤ 16 * N := by
    rw [show 16 ^ m = 16 * 16 ^ Nat.log 16 N from pow_succ' ..]
    exact Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 16 (by omega))
  have hX : 16 ^ m = X * X := by unfold X; rw [← mul_pow]; rfl
  have h5 : 5 ≤ X := by nlinarith
  obtain ⟨p, hp, hXp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul X (by omega)
  -- Bertrand on either side of the last prime up to 11p/8 yields a usable ratio.
  have hpair : ∃ a b, a.Prime ∧ b.Prime ∧ p ≤ a ∧ 8 * a ≤ 11 * p ∧
      ((3 * a < 2 * b ∧ b < 2 * a) ∨ (11 * a < 8 * b ∧ 2 * b < 3 * a)) := by
    have hle : p ≤ 11 * p / 8 := by omega
    let q := Nat.findGreatest Nat.Prime (11 * p / 8)
    have hq : q.Prime := Nat.findGreatest_spec hle hp
    have hpq : p ≤ q := Nat.le_findGreatest hle hp
    have hqle : q ≤ 11 * p / 8 := Nat.findGreatest_le _
    obtain ⟨q', hq', hlt, hle2⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
    have hbig : 11 * p / 8 < q' := by_contra fun hc => Nat.findGreatest_is_greatest hlt (not_lt.1 hc) hq'
    obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨w, hw⟩ := hq'.odd_of_ne_two (by omega)
    by_cases hc : q' < 2 * p
    · exact ⟨p, q', hp, hq', le_rfl, by omega, by omega⟩
    · exact ⟨q, q', hq, hq', hpq, by omega, by omega⟩
  obtain ⟨a, b, ha, hb, hpa, hap, hcase⟩ := hpair
  have base : 16 ^ m < a * b - 1 := by
    have : X + 1 ≤ a := by omega
    have := Nat.mul_le_mul this (show X + 1 ≤ b by omega)
    have : 16 ^ m + 2 ≤ a * b := by nlinarith
    omega
  have small : a * a ≤ 8 * 16 ^ m := by
    have h : 4 * a ≤ 11 * X := by omega
    nlinarith [Nat.mul_le_mul h h]
  suffices ∃ n, N < n ∧ n ≤ 768 * N ∧ (n + 1) ^ 2 ∣ (n + n).choose n by
    obtain ⟨n, hn, hu, c, hc⟩ := this
    refine ⟨n, hn, hu, c, ?_⟩
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + n by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [two_mul, ← h1, hc, Nat.factorial_succ]; ring
  -- Ratios above 3/2 work directly. In the smaller range we need a factor of 4.
  rcases hcase with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · let n := a * b - 1
    have hn : n + 1 = a * b := by omega
    have := Nat.mul_le_mul_left a hi.le
    refine ⟨n, by omega, by nlinarith, ?_⟩
    rw [hn, mul_pow]
    exact (cp 2 2 ha hb (by omega)).mul_dvd_of_dvd_of_dvd
      (squared ha hn 1 (by omega) (by omega))
      (squared hb (m := a) (hn.trans (mul_comm _ _)) 0 (by omega) (by omega))
  · let n := 4 * (a * b) - 1
    have hn : n + 1 = 4 * (a * b) := by omega
    have upper : a * b ≤ 12 * 16 ^ m := by nlinarith [Nat.mul_le_mul_left a hi.le]
    have hT : 2 ^ 4 ∣ (n + n).choose n :=
      binary (w := a * b - 1) (by omega) (by omega)
        (avoid ha hb (by omega) (by omega) base (by rw [pow_succ]; omega))
    refine ⟨n, by omega, by omega, ?_⟩
    rw [show (n + 1) ^ 2 = 2 ^ 4 * (a ^ 2 * b ^ 2) by rw [hn]; ring]
    apply ((cp 4 2 Nat.prime_two ha (by omega)).mul_right
      (cp 4 2 Nat.prime_two hb (by omega))).mul_dvd_of_dvd_of_dvd hT
    exact (cp 2 2 ha hb (by omega)).mul_dvd_of_dvd_of_dvd
      (squared ha (m := 4 * b) (by rw [hn]; ring) 5 (by omega) (by omega))
      (squared hb (m := 4 * a) (by rw [hn]; ring) 2 (by omega) (by omega))

theorem OMA.solution : type_of% @Erdos727.erdos_727.variants.k_1 := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, _, hd⟩ := OMA.nearby (N + 16) (by omega)
  exact ⟨n, hd, by omega⟩
