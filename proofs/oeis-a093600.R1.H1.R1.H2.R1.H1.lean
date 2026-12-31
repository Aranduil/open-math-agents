import OMAReductions.R_oeis_a093600_R1_H1_R1_H2_R1

-- Step oeis-a093600.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a093600.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n e : ℕ, 300 < n → n ≤ 600 → 3 ≤ n → 4 ≤ e → (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n →     (n : ℤ) ^ (e - 3) ∣       (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),         (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

/-!
Vacuous proof of `OMA.R_oeis_a093600_R1_H1_R1_H2_R1.H1`:
for every `300 < n ≤ 600`, `(n : ℤ)^4` never divides `OMA.S_oeis_a093600.a n`.

By reflection (`OMA.R_oeis_a093600_R1.sum_reflect`),
`∑_{k ∈ S} 1/k = n * ∑_{k ∈ S_-} 1/(k*(n-k))`, where `S_- = {1 ≤ k < n/2 | gcd(k, n) = 1}`.
Accumulating `∑_{k ∈ S_-} 1/(k*(n-k))` via `(num, den) ↦ (num * v + den, den * v)` gives
`p.2 * a(n) = Q.den * n * p.1`, so `n^4 ∣ a(n)` forces `n^3 ∣ p.1` since `gcd(Q.den, n) = 1`.
Direct modular evaluation shows `p.1 % n^3 ≠ 0` for all `301 ≤ n ≤ 600`.
-/

private def fastGcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | _, 0, b => b
  | fuel + 1, a, b => fastGcdAux fuel (b % a) a

private lemma fastGcdAux_eq_gcd (fuel a b : ℕ) (h : a ≤ fuel) :
    fastGcdAux fuel a b = Nat.gcd a b := by
  induction fuel generalizing a b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    subst ha
    simp [fastGcdAux]
  | succ fuel ih =>
    cases a with
    | zero => simp [fastGcdAux]
    | succ a =>
      change fastGcdAux fuel (b % (a + 1)) (a + 1) = Nat.gcd (a + 1) b
      have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.succ_pos a)
      rw [ih (b % (a + 1)) (a + 1) (by omega)]
      exact (Nat.gcd_rec (a + 1) b).symm

private def accModLoop (n m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, num, _ => num
  | k + 1, num, den =>
    if fastGcdAux (k + 1) (k + 1) n == 1 then
      let v := (k + 1) * (n - (k + 1))
      accModLoop n m k ((num * v + den) % m) ((den * v) % m)
    else
      accModLoop n m k num den

private def accLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, num, den => (num, den)
  | k + 1, num, den =>
    if Nat.Coprime (k + 1) n then
      let v := (k + 1) * (n - (k + 1))
      accLoop n k (num * v + den) (den * v)
    else
      accLoop n k num den

private lemma accModLoop_eq (n m k num den : ℕ) :
    accModLoop n m k (num % m) (den % m) = (accLoop n k num den).1 % m := by
  induction k generalizing num den with
  | zero => rfl
  | succ k ih =>
    unfold accModLoop accLoop
    rw [fastGcdAux_eq_gcd (k + 1) (k + 1) n le_rfl]
    by_cases h : Nat.Coprime (k + 1) n
    · have hb : (Nat.gcd (k + 1) n == 1) = true := beq_iff_eq.mpr h
      rw [hb, if_pos rfl, if_pos h]
      dsimp only
      have h1 : (num % m * ((k + 1) * (n - (k + 1))) + den % m) % m =
          (num * ((k + 1) * (n - (k + 1))) + den) % m := by
        simp [Nat.add_mod, Nat.mul_mod]
      have h2 : (den % m * ((k + 1) * (n - (k + 1)))) % m =
          (den * ((k + 1) * (n - (k + 1)))) % m := by
        simp [Nat.mul_mod]
      rw [h1, h2]
      exact ih _ _
    · have hb : (Nat.gcd (k + 1) n == 1) = false := beq_false_of_ne h
      rw [hb, if_neg Bool.false_ne_true, if_neg h]
      exact ih _ _

private def halfSet (n k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter (fun j => Nat.Coprime j n)

private lemma halfSet_zero (n : ℕ) : halfSet n 0 = ∅ := by
  ext j
  simp [halfSet]

private lemma halfSet_succ (n k : ℕ) :
    halfSet n (k + 1) =
      if Nat.Coprime (k + 1) n then insert (k + 1) (halfSet n k) else halfSet n k := by
  ext j
  split_ifs with h
  · simp only [halfSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, by omega⟩, hc⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hc⟩)
      · exact ⟨⟨by omega, le_rfl⟩, h⟩
      · exact ⟨⟨h1, by omega⟩, hc⟩
  · simp only [halfSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      have hne : j ≠ k + 1 := fun heq => h (heq ▸ hc)
      exact ⟨⟨h1, by omega⟩, hc⟩
    · rintro ⟨⟨h1, h2⟩, hc⟩
      exact ⟨⟨h1, by omega⟩, hc⟩

private lemma not_mem_halfSet (n k : ℕ) : k + 1 ∉ halfSet n k := by
  simp only [halfSet, Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma accLoop_snd (n k num den : ℕ) :
    (accLoop n k num den).2 = den * ∏ j ∈ halfSet n k, (j * (n - j)) := by
  induction k generalizing num den with
  | zero => simp [accLoop, halfSet_zero]
  | succ k ih =>
    unfold accLoop
    rw [halfSet_succ]
    split_ifs with h
    · rw [ih, Finset.prod_insert (not_mem_halfSet n k)]
      ring
    · exact ih num den

private lemma accLoop_rat (n k num den : ℕ) (hk : k < n) :
    ((accLoop n k num den).1 : ℚ) =
      (num : ℚ) * ((∏ j ∈ halfSet n k, (j * (n - j)) : ℕ) : ℚ) +
        ((accLoop n k num den).2 : ℚ) *
          ∑ j ∈ halfSet n k, (1 : ℚ) / ((j * (n - j) : ℕ) : ℚ) := by
  induction k generalizing num den with
  | zero => simp [accLoop, halfSet_zero]
  | succ k ih =>
    unfold accLoop
    rw [halfSet_succ]
    split_ifs with h
    · set v := (k + 1) * (n - (k + 1))
      rw [ih (num * v + den) (den * v) (by omega)]
      rw [accLoop_snd n k (num * v + den) (den * v)]
      rw [Finset.prod_insert (not_mem_halfSet n k),
          Finset.sum_insert (not_mem_halfSet n k)]
      have hvq : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      rw [mul_add]
      have hterm : ((den * v * ∏ j ∈ halfSet n k, (j * (n - j)) : ℕ) : ℚ) * ((1 : ℚ) / (v : ℚ)) =
          (den : ℚ) * ((∏ j ∈ halfSet n k, (j * (n - j)) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_mul]
        field_simp [hvq]
      rw [hterm]
      simp only [v, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    · exact ih num den (by omega)

private lemma halfSet_eq_filter (n : ℕ) :
    halfSet n ((n - 1) / 2) =
      (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n) := by
  ext k
  simp only [halfSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    exact ⟨⟨h1, by omega⟩, hc, by omega⟩
  · rintro ⟨⟨h1, h2⟩, hc, h2k⟩
    exact ⟨⟨h1, by omega⟩, hc⟩

private lemma sum_S1_eq_halfSet (n : ℕ) (hn : 3 ≤ n) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / (k : ℚ) =
      (n : ℚ) * ∑ k ∈ halfSet n ((n - 1) / 2), (1 : ℚ) / ((k * (n - k) : ℕ) : ℚ) := by
  rw [OMA.R_oeis_a093600_R1.sum_reflect hn (fun k => (1 : ℚ) / (k : ℚ))]
  rw [halfSet_eq_filter n, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  obtain ⟨⟨hk1, hkn⟩, _, h2k⟩ := hk
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hkn
  have hnk0 : (n : ℚ) - (k : ℚ) ≠ 0 := by
    rw [← hcast]
    exact Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [hcast]
  field_simp
  ring

private def checkOne (n : ℕ) : Bool :=
  let m := n ^ 3
  accModLoop n m ((n - 1) / 2) (0 % m) (1 % m) != 0

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 => checkOne start && checkRange (start + 1) len

private lemma checkRange_true (start len : ℕ) (h : checkRange start len = true) :
    ∀ n, start ≤ n → n < start + len → checkOne n = true := by
  induction len generalizing start with
  | zero =>
    intro n h1 h2
    omega
  | succ len ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro n h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (start + 1) h.2 n (by omega) (by omega)

private lemma dvd_implies_checkOne_false {n e : ℕ} (hn : 3 ≤ n) (he : 4 ≤ e)
    (hdvd : (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n) :
    checkOne n = false := by
  set Q : ℚ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / (k : ℚ)
  have hQ4 : (n : ℤ) ^ 4 ∣ Q.num :=
    dvd_trans (pow_dvd_pow (n : ℤ) he) hdvd
  set k0 := (n - 1) / 2
  set p := accLoop n k0 0 1
  have hp_rat :
      (p.1 : ℚ) = (p.2 : ℚ) * ∑ j ∈ halfSet n k0, (1 : ℚ) / ((j * (n - j) : ℕ) : ℚ) := by
    simpa [p] using accLoop_rat n k0 0 1 (by omega)
  have hQ_sum :
      Q = (n : ℚ) * ∑ k ∈ halfSet n k0, (1 : ℚ) / ((k * (n - k) : ℕ) : ℚ) :=
    sum_S1_eq_halfSet n hn
  have hQ_eq : (p.2 : ℚ) * Q = (n : ℚ) * (p.1 : ℚ) := by
    rw [hQ_sum, hp_rat]
    ring
  have h_int_q : (p.2 : ℚ) * (Q.num : ℚ) = (Q.den : ℚ) * (n : ℚ) * (p.1 : ℚ) := by
    calc (p.2 : ℚ) * (Q.num : ℚ) = (p.2 : ℚ) * (Q * (Q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = (Q.den : ℚ) * ((p.2 : ℚ) * Q) := by ring
      _ = (Q.den : ℚ) * ((n : ℚ) * (p.1 : ℚ)) := by rw [hQ_eq]
      _ = (Q.den : ℚ) * (n : ℚ) * (p.1 : ℚ) := by ring
  have h_int : (p.2 : ℤ) * Q.num = (Q.den : ℤ) * (n : ℤ) * (p.1 : ℤ) := by
    exact_mod_cast h_int_q
  have h_n4 : (n : ℤ) ^ 4 ∣ (Q.den : ℤ) * (n : ℤ) * (p.1 : ℤ) := by
    rw [← h_int]
    exact dvd_mul_of_dvd_right hQ4 _
  have h_n3_mul : (n : ℤ) ^ 3 ∣ (Q.den : ℤ) * (p.1 : ℤ) := by
    rcases h_n4 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hn0 : (n : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hn0
    linear_combination ht
  have hcop_den : Nat.Coprime Q.den n := OMA.R_oeis_a093600_R1.cop_S1 n
  have hcop_int : IsCoprime ((n : ℤ) ^ 3) (Q.den : ℤ) :=
    IsCoprime.pow_left (Nat.isCoprime_iff_coprime.mpr hcop_den.symm)
  have h_n3_int : (n : ℤ) ^ 3 ∣ (p.1 : ℤ) := hcop_int.dvd_of_dvd_mul_left h_n3_mul
  have h_n3_nat : n ^ 3 ∣ p.1 := by exact_mod_cast h_n3_int
  unfold checkOne
  dsimp only
  rw [accModLoop_eq n (n ^ 3) k0 0 1]
  have hzero : p.1 % n ^ 3 = 0 := Nat.mod_eq_zero_of_dvd h_n3_nat
  rw [hzero]
  rfl

private lemma check_301_350 : checkRange 301 50 = true := by decide +kernel
private lemma check_351_400 : checkRange 351 50 = true := by decide +kernel
private lemma check_401_450 : checkRange 401 50 = true := by decide +kernel
private lemma check_451_500 : checkRange 451 50 = true := by decide +kernel
private lemma check_501_550 : checkRange 501 50 = true := by decide +kernel
private lemma check_551_600 : checkRange 551 50 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a093600_R1_H1_R1_H2_R1.H1 := by
  intro n e hlo hhi hn3 he4 hdvd
  have hfalse : checkOne n = false := dvd_implies_checkOne_false hn3 he4 hdvd
  have htrue : checkOne n = true := by
    by_cases h1 : n < 351
    · exact checkRange_true 301 50 check_301_350 n (by omega) h1
    · by_cases h2 : n < 401
      · exact checkRange_true 351 50 check_351_400 n (by omega) h2
      · by_cases h3 : n < 451
        · exact checkRange_true 401 50 check_401_450 n (by omega) h3
        · by_cases h4 : n < 501
          · exact checkRange_true 451 50 check_451_500 n (by omega) h4
          · by_cases h5 : n < 551
            · exact checkRange_true 501 50 check_501_550 n (by omega) h5
            · exact checkRange_true 551 50 check_551_600 n (by omega) (by omega)
  rw [hfalse] at htrue
  exact False.elim (Bool.false_ne_true htrue)
