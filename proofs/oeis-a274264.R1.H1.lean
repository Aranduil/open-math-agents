import OMAReductions.R_oeis_a274264_R1
import Mathlib

-- Step oeis-a274264.R1.H1 (reduction by @kaitsbox37-pixel): squarefree numbers congruent to 5 mod 8 have
-- density 1/pi^2. This is the merged parent proof proofs/oeis-a274264.lean by @asieke (PR #140256),
-- adapted from the classes {5, 6, 7} to the single class 5: only odd d contribute to the Moebius
-- expansion, d^2 = 1 mod 8 preserves the class, and (1/8) * sum over odd d of mu(d)/d^2 = (1/8)(8/pi^2).

namespace A274264H1

open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.Moebius

lemma sqf_ind {k K : ℕ} (hk : 0 < k) (hK : k < K) :
    ∑ d ∈ range K, (if d ^ 2 ∣ k then (μ d : ℝ) else 0) = if Squarefree k then 1 else 0 := by
  obtain ⟨a, b, ha, hb, rfl, hsq⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hsub : {d ∈ range K | d ^ 2 ∣ b ^ 2 * a} = b.divisors := by
    ext d
    rw [mem_filter, mem_range, Nat.mem_divisors]
    refine ⟨fun ⟨_, h⟩ => ⟨?_, hb.ne'⟩, fun ⟨h, _⟩ => ⟨?_, (pow_dvd_pow_of_dvd h 2).mul_right a⟩⟩
    · have hd : d ≠ 0 := by rintro rfl; simp [ha.ne', hb.ne'] at h
      refine (Nat.factorization_le_iff_dvd hd hb.ne').1 fun p => ?_
      have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) (by positivity)).2 h p
      simp [Nat.factorization_mul, hb.ne', ha.ne'] at h1
      have := hsq.natFactorization_le_one p
      omega
    · have := Nat.le_of_dvd hb h
      have := Nat.le_mul_of_pos_right (b ^ 2) ha
      nlinarith
  have := coe_mul_zeta_apply (f := (μ : ArithmeticFunction ℝ)) (x := b)
  simp only [coe_moebius_mul_coe_zeta, one_apply, intCoe_apply] at this
  rw [← sum_filter, hsub, ← this]
  refine if_congr ⟨?_, fun h => Nat.isUnit_iff.1 (h b (by rw [← sq]; apply dvd_mul_right))⟩ rfl rfl
  rintro rfl
  simpa

lemma c_formula (M : ℕ) : #{k ∈ Icc 1 M | k % 8 = 5} = (M + 3) / 8 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [card_filter, sum_Icc_succ_top (Nat.le_add_left 1 M), ← card_filter, ih]
    split_ifs <;> omega

lemma cnt (N d : ℕ) :
    #{k ∈ Icc 1 N | k % 8 = 5 ∧ d ^ 2 ∣ k} = if Odd d then (N / d ^ 2 + 3) / 8 else 0 := by
  split_ifs with hd
  · have hDpos : 0 < d ^ 2 := pow_pos hd.pos 2
    have hD : d ^ 2 % 8 = 1 := by
      obtain ⟨j, rfl⟩ := hd
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self j
      ring_nf at ht ⊢
      omega
    have h : {k ∈ Icc 1 N | k % 8 = 5 ∧ d ^ 2 ∣ k} =
        {m ∈ Icc 1 (N / d ^ 2) | m % 8 = 5}.image (d ^ 2 * ·) := by
      ext k
      simp only [mem_filter, mem_Icc, mem_image, Nat.le_div_iff_mul_le hDpos, mul_comm _ (d ^ 2)]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, m, rfl⟩
        rw [Nat.mul_mod, hD, one_mul, Nat.mod_mod] at h3
        exact ⟨m, ⟨⟨Nat.pos_of_mul_pos_left h1, h2⟩, h3⟩, rfl⟩
      · rintro ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hDpos h1, h2⟩, by rwa [Nat.mul_mod, hD, one_mul, Nat.mod_mod],
          dvd_mul_right _ _⟩
    rw [h, card_image_of_injective _ (mul_right_injective₀ hDpos.ne'), c_formula]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro k - ⟨hP, hdk⟩
    obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.1 hd
    have : 4 ∣ k := Dvd.dvd.trans ⟨j ^ 2, by ring⟩ hdk
    omega

lemma lim {D : ℕ} (hD : 0 < D) :
    Tendsto (fun N : ℕ => (((N / D + 3) / 8 : ℕ) : ℝ) / N) atTop (nhds (1 / (8 * D))) := by
  have e : ∀ N, (N / D + 3) / 8 = (N + 3 * D) / (8 * D) := fun N => by
    rw [mul_comm 8, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hD]
  have h0 : Tendsto (fun N : ℕ => ((((N + 3 * D) / (8 * D) : ℕ) : ℝ) * (8 * D) - N) / N)
      atTop (nhds 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := -(8 * D)) (B := 8 * D) (.of_forall fun N => ?_)
      (.of_forall fun N => ?_) tendsto_natCast_atTop_atTop
    all_goals
      have h1 : (((N + 3 * D) / (8 * D) : ℕ) : ℝ) * (8 * D) ≤ N + 3 * D := by
        exact_mod_cast Nat.div_mul_le_self (N + 3 * D) (8 * D)
      have h2 : (N + 3 * D : ℝ) < ((N + 3 * D) / (8 * D) : ℕ) * (8 * D) + 8 * D := by
        exact_mod_cast Nat.lt_div_mul_add (a := N + 3 * D) (b := 8 * D) (by omega)
      have : (0 : ℝ) ≤ D := D.cast_nonneg
      linarith
  have h := (h0.add_const 1).div_const (8 * D : ℝ)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [e]
  field_simp
  ring

lemma G_hasSum : HasSum (fun d : ℕ => if Odd d then (μ d : ℝ) / d ^ 2 / 8 else 0)
    (1 / Real.pi ^ 2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hS := (DirichletCharacter.LSeriesSummable_mul (1 : DirichletCharacter ℂ 2)
    (ArithmeticFunction.LSeriesSummable_moebius_iff.2 hs)).LSeriesHasSum
  have h := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ 2) hs
  have h2 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 2) 2 = _ :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (by norm_num)
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs, h2, riemannZeta_two,
    Nat.prime_two.primeFactors] at h
  generalize LSeries _ _ = S at h hS
  have e : S / 8 = ((1 / Real.pi ^ 2 : ℝ) : ℂ) := by
    simp [Complex.cpow_neg] at h ⊢
    field_simp
    linear_combination 8 * h
  rw [← Complex.hasSum_ofReal, ← e]
  refine (hS.div_const 8).congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases Nat.even_or_odd n with ho | ho
  · simp [LSeries.term_of_ne_zero hn, ho.natCast_zmod_two, Nat.not_odd_iff_even.2 ho,
      MulChar.map_zero]
  · simp [LSeries.term_of_ne_zero hn, ho.natCast_zmod_two, ho]

lemma main : Tendsto (fun N : ℕ => (#{k ∈ Icc 1 N | Squarefree k ∧ k % 8 = 5} : ℝ) / N)
    atTop (nhds (1 / Real.pi ^ 2)) := by
  have hF : Tendsto (fun N : ℕ => ∑' d : ℕ,
      (μ d : ℝ) * #{k ∈ Icc 1 N | k % 8 = 5 ∧ d ^ 2 ∣ k} / N) atTop (nhds (1 / Real.pi ^ 2)) := by
    rw [← G_hasSum.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (Real.summable_one_div_nat_pow.2 one_lt_two)
      (fun d => ?_) (.of_forall fun N d => ?_)
    · simp only [cnt]
      split_ifs with hd
      · convert (lim (pow_pos hd.pos 2)).const_mul (μ d : ℝ) using 2
        · ring
        · push_cast; ring
      · simp
    · have h : #{k ∈ Icc 1 N | k % 8 = 5 ∧ d ^ 2 ∣ k} ≤ N / d ^ 2 := by
        rw [cnt]; split_ifs <;> generalize N / d ^ 2 = M <;> omega
      rw [norm_div, norm_mul, Real.norm_natCast, Real.norm_natCast]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) ?_
      calc _ ≤ 1 * ((N : ℝ) / d ^ 2) := by
            gcongr
            · rw [Real.norm_eq_abs]; exact_mod_cast abs_moebius_le_one
            · exact (Nat.cast_le.2 h).trans (Nat.cast_div_le.trans_eq (by push_cast; rfl))
        _ = _ := by ring
  refine hF.congr fun N => ?_
  rw [tsum_eq_sum (s := range (N + 1)), ← sum_div]
  · congr 1
    simp only [card_filter, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    by_cases hp : k % 8 = 5
    · simp [hp, sqf_ind (K := N + 1) (show 0 < k by omega) (by omega)]
    · simp [hp]
  · intro d hd
    rw [mem_range, not_lt] at hd
    rw [cnt, Nat.div_eq_of_lt (show N < d ^ 2 by nlinarith)]
    simp

end A274264H1

theorem OMA.solution : OMA.R_oeis_a274264_R1.H1 := by
  exact A274264H1.main
