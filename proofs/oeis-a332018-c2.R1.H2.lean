import OMAReductions.R_oeis_a332018_c2_R1

/-!
# Eventual periodicity of A332018 for `1 <= n <= 50` (`R1.H2`)

Every positive integer `n <= 50` reaches the fixed point `1` (`a 1 = 1`) in a bounded number of
steps.
-/

open OMA.S_oeis_a332018_c2

private def strip2 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then strip2 fuel (n / 2) else n

private def strip3 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 3 = 0 then strip3 fuel (n / 3) else n

private def r23b (n : ℕ) : ℕ :=
  strip3 n (strip2 n n)

private def ab (n : ℕ) : ℕ :=
  if n % 2 = 0 ∨ n % 3 = 0 then r23b n else r23b (5 * n + 1)

private def reachesOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n => n == 1 || reachesOne fuel (ab n)

private lemma strip2_eq_div (fuel n : ℕ) (hn : 0 < n) (hfuel : padicValNat 2 n ≤ fuel) :
    strip2 fuel n = n / 2 ^ padicValNat 2 n := by
  induction fuel generalizing n with
  | zero =>
    have : padicValNat 2 n = 0 := by omega
    simp [strip2, this]
  | succ fuel ih =>
    unfold strip2
    by_cases h2 : n % 2 = 0
    · simp only [h2, ↓reduceIte]
      have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero h2
      have hpos : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn hd2) (by omega)
      have hv_eq : padicValNat 2 n = padicValNat 2 (n / 2) + 1 := by
        have hmul : 2 * (n / 2) = n := Nat.mul_div_cancel' hd2
        conv_lhs => rw [← hmul]
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [padicValNat.mul (by omega) (by omega)]
        simp [padicValNat.self]
        omega
      rw [ih (n / 2) hpos (by omega), hv_eq, pow_succ', Nat.div_div_eq_div_mul]
    · simp only [h2, ↓reduceIte]
      have hv0 : padicValNat 2 n = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      simp [hv0]

private lemma strip3_eq_div (fuel n : ℕ) (hn : 0 < n) (hfuel : padicValNat 3 n ≤ fuel) :
    strip3 fuel n = n / 3 ^ padicValNat 3 n := by
  induction fuel generalizing n with
  | zero =>
    have : padicValNat 3 n = 0 := by omega
    simp [strip3, this]
  | succ fuel ih =>
    unfold strip3
    by_cases h3 : n % 3 = 0
    · simp only [h3, ↓reduceIte]
      have hd3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero h3
      have hpos : 0 < n / 3 := Nat.div_pos (Nat.le_of_dvd hn hd3) (by omega)
      have hv_eq : padicValNat 3 n = padicValNat 3 (n / 3) + 1 := by
        have hmul : 3 * (n / 3) = n := Nat.mul_div_cancel' hd3
        conv_lhs => rw [← hmul]
        haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        rw [padicValNat.mul (by omega) (by omega)]
        simp [padicValNat.self]
        omega
      rw [ih (n / 3) hpos (by omega), hv_eq, pow_succ', Nat.div_div_eq_div_mul]
    · simp only [h3, ↓reduceIte]
      have hv0 : padicValNat 3 n = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        exact fun hd => h3 (Nat.mod_eq_zero_of_dvd hd)
      simp [hv0]

private lemma r23b_eq (n : ℕ) (hn : 0 < n) : r23b n = removeTwoThree n := by
  unfold r23b removeTwoThree
  have h2le : padicValNat 2 n ≤ n := by
    have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have h1 : 2 ^ padicValNat 2 n ≤ n := Nat.le_of_dvd hn hd
    have h2 : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_two_pow_self
    omega
  rw [strip2_eq_div n n hn h2le]
  set m := n / 2 ^ padicValNat 2 n
  have hd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd2) (by positivity)
  have hm_le : m ≤ n := Nat.div_le_self n _
  have hv3_eq : padicValNat 3 m = padicValNat 3 n := by
    have hmul : 2 ^ padicValNat 2 n * m = n := Nat.mul_div_cancel' hd2
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv2 : padicValNat 3 (2 ^ padicValNat 2 n) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hd
      norm_num at h32
    conv_rhs => rw [← hmul]
    rw [padicValNat.mul (by positivity) (by omega), hv2, zero_add]
  have h3le : padicValNat 3 m ≤ n := by
    have hd : 3 ^ padicValNat 3 m ∣ m := pow_padicValNat_dvd
    have h1 : 3 ^ padicValNat 3 m ≤ m := Nat.le_of_dvd hm_pos hd
    have h2 : padicValNat 3 m < 2 ^ padicValNat 3 m := Nat.lt_two_pow_self
    have h3 : 2 ^ padicValNat 3 m ≤ 3 ^ padicValNat 3 m := Nat.pow_le_pow_left (by omega) _
    omega
  rw [strip3_eq_div n m hm_pos h3le, hv3_eq, Nat.div_div_eq_div_mul]

private lemma ab_eq (n : ℕ) (hn : 0 < n) : ab n = a n := by
  unfold ab a
  split_ifs with h
  · exact r23b_eq n hn
  · exact r23b_eq (5 * n + 1) (by omega)

private lemma a_one : a 1 = 1 := by
  rw [← ab_eq 1 (by omega)]
  decide

private lemma reaches_of_bool (fuel n : ℕ) (hn : 0 < n) (hb : reachesOne fuel n = true) :
    ∃ k : ℕ, a^[k] n = 1 := by
  induction fuel generalizing n with
  | zero =>
    simp only [reachesOne, beq_iff_eq] at hb
    exact ⟨0, hb⟩
  | succ fuel ih =>
    simp only [reachesOne, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with rfl | hrest
    · exact ⟨0, rfl⟩
    · rw [ab_eq n hn] at hrest
      have hpos : 0 < a n := by
        unfold a
        split_ifs with h
        · exact OMA.R_oeis_a332018_c2_R1.removeTwoThree_pos hn
        · exact OMA.R_oeis_a332018_c2_R1.removeTwoThree_pos (by omega)
      obtain ⟨k, hk⟩ := ih (a n) hpos hrest
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, hk]

private lemma check_1_50 : (List.range' 1 50).all (reachesOne 60) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a332018_c2_R1.H2 := by
  intro n hn hle
  have hmem : n ∈ List.range' 1 50 := by
    rw [List.mem_range']; exact ⟨n - 1, by omega, by omega⟩
  have hb := List.all_eq_true.mp check_1_50 n hmem
  obtain ⟨k, hk⟩ := reaches_of_bool 60 n hn hb
  refine ⟨k, 1, by omega, ?_⟩
  rw [show k + 1 = 1 + k by omega, Function.iterate_add_apply, Function.iterate_one, hk, a_one]
