import OMAStatements.S_oeis_a402341

open Polynomial Submodule OMA.S_oeis_a402341

private def s (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma s2 (m : ℕ) : s (2 * m) = s m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [s]
  · unfold s; rw [Nat.digits_def' (by norm_num) (by omega)]; simp

private lemma s_add (a b : ℕ) : s (a + b) ≤ s a + s b := by
  have vf : ∀ n, padicValNat 2 n.factorial = n - s n := fun n => by
    simpa [s] using sub_one_mul_padicValNat_factorial (p := 2) n
  have h3 : padicValNat 2 (a.factorial * b.factorial) ≤ padicValNat 2 (a + b).factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1
      (pow_padicValNat_dvd.trans (Nat.factorial_mul_factorial_dvd_factorial_add a b))
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), vf, vf, vf] at h3
  have := Nat.digit_sum_le 2 a; have := Nat.digit_sum_le 2 b; have := Nat.digit_sum_le 2 (a + b)
  unfold s at h3 ⊢; omega

private lemma v_cent (m : ℕ) : padicValNat 2 ((2 * m).choose m) = s m := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := m) (n := m)
  have h2 : s (m + m) = s m := two_mul m ▸ s2 m
  unfold s at h2 ⊢; rw [two_mul]; omega

private noncomputable def gen (D J : ℕ) : ℤ[X] :=
  C ((2 : ℤ) ^ (s J + 1)) * (1 + X) ^ (2 * (D - J)) * X ^ J

private noncomputable def Tail (D : ℕ) : Submodule ℤ ℤ[X] :=
  span ℤ {p | ∃ J, 1 ≤ J ∧ J ≤ D ∧ p = gen D J}

private def Good (D : ℕ) (F : ℤ[X]) : Prop := ∃ T ∈ Tail D, F = (1 + X) ^ (2 * D) + T

private lemma tshift (D : ℕ) {E : ℕ} {T : ℤ[X]} (hT : T ∈ Tail E) : (1 + X) ^ (2 * D) * T ∈ Tail (D + E) := by
  induction hT using span_induction with
  | mem p hp =>
    obtain ⟨J, h1, h2, rfl⟩ := hp
    have h : (1 + X) ^ (2 * D) * gen E J = gen (D + E) J := by
      unfold gen; rw [show 2 * (D + E - J) = 2 * D + 2 * (E - J) by omega, pow_add]; ring
    exact h ▸ subset_span ⟨J, h1, by omega, rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [mul_smul_comm]; exact smul_mem _ r hx

private lemma tmul {D E : ℕ} {T U : ℤ[X]} (hT : T ∈ Tail D) (hU : U ∈ Tail E) : T * U ∈ Tail (D + E) := by
  have h : T * U ∈ Tail D * Tail E := mul_mem_mul hT hU
  simp only [Tail] at h; rw [span_mul_span] at h
  refine (span_le.2 ?_) h
  rintro _ ⟨_, ⟨a, ha1, ha2, rfl⟩, _, ⟨b, hb1, hb2, rfl⟩, rfl⟩
  have hs := s_add a b
  have e : C ((2 : ℤ) ^ (s a + 1)) * C (2 ^ (s b + 1)) =
      C (2 ^ (s a + s b + 1 - s (a + b))) * C (2 ^ (s (a + b) + 1)) := by
    rw [← C_mul, ← C_mul, ← pow_add, ← pow_add]; congr 2; omega
  have hgm : gen D a * gen E b = (2 : ℤ) ^ (s a + s b + 1 - s (a + b)) • gen (D + E) (a + b) := by
    unfold gen
    rw [smul_eq_C_mul, show 2 * (D + E - (a + b)) = 2 * (D - a) + 2 * (E - b) by omega,
      pow_add (1 + X : ℤ[X]) (2 * (D - a)) (2 * (E - b)), pow_add (X : ℤ[X]) a b]
    linear_combination ((1 + X) ^ (2 * (D - a)) * (1 + X) ^ (2 * (E - b)) * X ^ a * X ^ b) * e
  show gen D a * gen E b ∈ Tail (D + E)
  rw [hgm]; exact smul_mem _ _ (subset_span ⟨a + b, by omega, by omega, rfl⟩)

private lemma gmul {D E : ℕ} {F G : ℤ[X]} (hF : Good D F) (hG : Good E G) : Good (D + E) (F * G) := by
  obtain ⟨T, hT, rfl⟩ := hF; obtain ⟨U, hU, rfl⟩ := hG
  exact ⟨(1 + X) ^ (2 * D) * U + (1 + X) ^ (2 * E) * T + T * U,
    add_mem (add_mem (tshift D hU) (add_comm D E ▸ tshift E hT)) (tmul hT hU),
    by rw [mul_add 2 D E, pow_add]; ring⟩

private lemma gdbl {n : ℕ} (hn : s n = 1) (h : Good n ((1 + X ^ n) ^ 2)) :
    Good (2 * n) ((1 + X ^ (2 * n)) ^ 2) := by
  obtain ⟨T, hT, hE⟩ := h
  have hn0 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => by simp [h0, s] at hn
  have htx : C 4 * X ^ n * T ∈ Tail (2 * n) := by
    clear hE
    induction hT using span_induction with
    | mem p hp =>
      obtain ⟨J, h1, h2, rfl⟩ := hp
      have hs : s (n + J) ≤ 1 + s J := by have := s_add n J; omega
      have e : (C 4 : ℤ[X]) * C (2 ^ (s J + 1)) =
          C (2 ^ (s J + 2 - s (n + J))) * C (2 ^ (s (n + J) + 1)) := by
        rw [← C_mul, ← C_mul, ← pow_add,
          show s J + 2 - s (n + J) + (s (n + J) + 1) = (s J + 1) + 2 by omega, pow_add]
        congr 1; ring
      have h' : C 4 * X ^ n * gen n J = (2 : ℤ) ^ (s J + 2 - s (n + J)) • gen (2 * n) (n + J) := by
        unfold gen
        rw [smul_eq_C_mul, show 2 * (2 * n - (n + J)) = 2 * (n - J) by omega, pow_add (X : ℤ[X]) n J]
        linear_combination ((1 + X) ^ (2 * (n - J)) * X ^ n * X ^ J) * e
      exact h' ▸ smul_mem _ _ (subset_span ⟨n + J, by omega, by omega, rfl⟩)
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul r _ _ hx => rw [mul_smul_comm]; exact smul_mem _ r hx
  have hts : (1 + X) ^ (2 * n) * T ∈ Tail (2 * n) := by have h1 := tshift n hT; rwa [← two_mul] at h1
  have htt : T * T ∈ Tail (2 * n) := by have h1 := tmul hT hT; rwa [← two_mul] at h1
  refine ⟨((1 + X) ^ (2 * n) * T + (1 + X) ^ (2 * n) * T) + T * T - gen (2 * n) n
    - C 4 * X ^ n * T + gen (2 * n) (2 * n),
    add_mem (sub_mem (sub_mem (add_mem (add_mem hts hts) htt)
      (subset_span ⟨n, hn0, by omega, rfl⟩)) htx)
      (subset_span ⟨2 * n, by omega, le_rfl, rfl⟩), ?_⟩
  have e1 : gen (2 * n) n = C 4 * (1 + X) ^ (2 * n) * X ^ n := by
    unfold gen; rw [hn, show 2 * (2 * n - n) = 2 * n by omega]; norm_num
  have e2 : gen (2 * n) (2 * n) = C 4 * X ^ (2 * n) := by
    unfold gen; rw [s2, hn, Nat.sub_self]; norm_num
  have e3 : (1 + X ^ (2 * n) : ℤ[X]) ^ 2 = ((1 + X ^ n) ^ 2 - 2 * X ^ n) ^ 2 := by ring
  rw [e3, hE, e1, e2, show (C 4 : ℤ[X]) = 4 by simp]; ring

private lemma gP : Good 15 ((∑ k ∈ Finset.range 16, (X : ℤ[X]) ^ k) ^ 2) := by
  have g1 : Good 1 ((1 + X ^ 1) ^ 2) := ⟨0, zero_mem _, by ring⟩
  have g2 := gdbl (n := 1) (by norm_num [s]) g1; rw [show 2 * 1 = 2 from rfl] at g2
  have g4 := gdbl (n := 2) (by norm_num [s]) g2; rw [show 2 * 2 = 4 from rfl] at g4
  have g8 := gdbl (n := 4) (by norm_num [s]) g4; rw [show 2 * 4 = 8 from rfl] at g8
  rw [show (∑ k ∈ Finset.range 16, (X : ℤ[X]) ^ k) ^ 2 =
    (1 + X ^ 1) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X ^ 4) ^ 2 * (1 + X ^ 8) ^ 2 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring]
  show Good (1 + 2 + 4 + 8) _; exact gmul (gmul (gmul g1 g2) g4) g8

theorem OMA.solution : type_of% @OMA.S_oeis_a402341.main := by
  rintro _ ⟨t, rfl⟩
  set M := 15 * t with hM
  rw [← two_mul, show 15 * (2 * t) / 2 = M by omega]
  have gpow : ∀ k, Good (k * 15) (((∑ j ∈ Finset.range 16, (X : ℤ[X]) ^ j) ^ 2) ^ k) := fun k => by
    induction k with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ k ih => rw [pow_succ, Nat.succ_mul]; exact gmul ih gP
  obtain ⟨T, hT, hE⟩ := gpow t
  rw [mul_comm t 15, ← hM] at hT hE
  have h1 : (a (2 * t) : ℤ) = (((∑ k ∈ Finset.range 16, (X : ℤ[X]) ^ k) ^ 2) ^ t).coeff M := by
    have hmapG : geom16.map (Nat.castRingHom ℤ) = ∑ k ∈ Finset.range 16, (X : ℤ[X]) ^ k := by
      simp [geom16, Polynomial.map_sum]
    rw [a, show 15 * (2 * t) / 2 = M by omega, ← pow_mul, ← hmapG, ← Polynomial.map_pow, coeff_map]; simp
  have hc : (a (2 * t) : ℤ) = ((2 * M).choose M : ℤ) + T.coeff M := by
    rw [h1, hE, coeff_add, coeff_one_add_X_pow]
  have hTd : (2 : ℤ) ^ (s M + 1) ∣ T.coeff M := by
    clear hE hc
    induction hT using span_induction with
    | mem p hp =>
      obtain ⟨J, _, h2, rfl⟩ := hp
      have hcg : (gen M J).coeff M = 2 ^ (s J + 1) * ((2 * (M - J)).choose (M - J) : ℤ) := by
        have h : (gen M J).coeff ((M - J) + J) = 2 ^ (s J + 1) * ((2 * (M - J)).choose (M - J) : ℤ) := by
          rw [gen, coeff_mul_X_pow, coeff_C_mul, coeff_one_add_X_pow]
        rwa [Nat.sub_add_cancel h2] at h
      rw [hcg]
      have hs : s M ≤ s J + s (M - J) := by have h := s_add J (M - J); rwa [Nat.add_sub_cancel' h2] at h
      have h3 : (2 : ℤ) ^ (s M + 1) ∣ 2 ^ (s J + 1) * 2 ^ s (M - J) := by rw [← pow_add]; exact pow_dvd_pow 2 (by omega)
      have hdc : (2 : ℤ) ^ s (M - J) ∣ ((2 * (M - J)).choose (M - J) : ℤ) := by
        exact_mod_cast (v_cent (M - J) ▸ (pow_padicValNat_dvd : 2 ^ padicValNat 2 _ ∣ _))
      exact h3.trans (mul_dvd_mul_left _ hdc)
    | zero => simp
    | add _ _ _ _ hx hy => rw [coeff_add]; exact dvd_add hx hy
    | smul r _ _ hx => rw [coeff_smul, smul_eq_mul]; exact dvd_mul_of_dvd_right hx r
  have hv := v_cent M
  have hd1 : 2 ^ s M ∣ (2 * M).choose M := hv ▸ pow_padicValNat_dvd
  have hd2 : ¬ 2 ^ (s M + 1) ∣ (2 * M).choose M := hv ▸ pow_succ_padicValNat_not_dvd (Nat.choose_pos (by omega)).ne'
  have hA1 : 2 ^ s M ∣ a (2 * t) := by
    have : (2 : ℤ) ^ s M ∣ (a (2 * t) : ℤ) :=
      hc ▸ dvd_add (by exact_mod_cast hd1) ((pow_dvd_pow 2 (Nat.le_succ _)).trans hTd)
    exact_mod_cast this
  have hA2 : ¬ 2 ^ (s M + 1) ∣ a (2 * t) := fun h => by
    have h1 : (2 : ℤ) ^ (s M + 1) ∣ (a (2 * t) : ℤ) := by exact_mod_cast h
    have h' : (2 : ℤ) ^ (s M + 1) ∣ ((2 * M).choose M : ℤ) := by rw [hc] at h1; simpa using dvd_sub h1 hTd
    exact hd2 (by exact_mod_cast h')
  have hA0 : a (2 * t) ≠ 0 := fun h => hA2 (h ▸ dvd_zero _)
  have le1 := (padicValNat_dvd_iff_le hA0).1 hA1
  have le2 : ¬ s M + 1 ≤ padicValNat 2 (a (2 * t)) := fun h => hA2 ((padicValNat_dvd_iff_le hA0).2 h)
  change padicValNat 2 (a (2 * t)) = s M; omega
