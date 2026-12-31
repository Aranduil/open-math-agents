import OMAStatements.S_mo_74976_c2

namespace OMA.P_mo_74976_c2

open OMA.S_mo_74976_c2 Filter Asymptotics intervalIntegral

lemma f_eq (t : ℝ) : f t = harmonic ⌊t⌋₊ - Real.log t := by
  simp [f, harmonic_eq_sum_Icc]

lemma F_nat (n : ℕ) (hn : 1 ≤ n) : F n / n = f n := by
  have e (m : ℕ) : ∑ k ∈ Finset.Icc 0 m, (k : ℝ)⁻¹ = harmonic m := by
    induction m <;> simp [Finset.sum_Icc_succ_top, *]
  have s (m : ℕ) : ∑ k ∈ Finset.Icc 0 m, (k : ℝ) * (k : ℝ)⁻¹ = m := by
    induction m <;> simp [Finset.sum_Icc_succ_top, Nat.cast_add_one_ne_zero, *]
  have h := sum_mul_eq_sub_integral_mul' (fun k : ℕ => (k : ℝ)⁻¹) (f := fun x => x) n
    (by simp) (by simp)
  simp only [deriv_id'', one_mul, e, s, ← integral_of_le n.cast_nonneg] at h
  have m : Monotone harmonic := monotone_nat_of_le_succ fun n => by simp; positivity
  have m' : Monotone fun t : ℝ => (harmonic ⌊t⌋₊ : ℝ) := Rat.cast_mono.comp (m.comp Nat.floor_mono)
  simp only [F, f_eq, Nat.floor_natCast]
  rw [integral_sub m'.intervalIntegrable intervalIntegrable_log', integral_log,
    div_eq_iff (by positivity)]
  linarith

/-- the remainder integral -/
noncomputable def R (m n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, bernoulliFun m x / ((n : ℝ) + x) ^ (m + 1)

lemma pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.uIcc (0 : ℝ) 1) : 0 < (n : ℝ) + x := by
  rw [Set.uIcc_of_le zero_le_one] at hx
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [hx.1]

lemma int_div (m j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IntervalIntegrable (fun x : ℝ => bernoulliFun m x / ((n : ℝ) + x) ^ j) MeasureTheory.volume 0 1 :=
  ((continuous_bernoulliFun m).continuousOn.div (by fun_prop)
    fun _ hx => pow_ne_zero _ (pos hn hx).ne').intervalIntegrable

lemma R_step (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    R m n = (bernoulliFun (m + 1) 1 / ((n : ℝ) + 1) ^ (m + 1)
      - bernoulliFun (m + 1) 0 / (n : ℝ) ^ (m + 1)) / (m + 1) + R (m + 1) n := by
  have key := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun x => bernoulliFun (m + 1) x / (m + 1) / ((n : ℝ) + x) ^ (m + 1))
    (f' := fun x => bernoulliFun m x / ((n : ℝ) + x) ^ (m + 1)
      - bernoulliFun (m + 1) x / ((n : ℝ) + x) ^ (m + 1 + 1))
    (fun x hx => by
      have hq := (pos hn hx).ne'
      refine ((antideriv_bernoulliFun m x).div (((hasDerivAt_id x).const_add (n : ℝ)).pow (m + 1))
        (pow_ne_zero _ hq)).congr_deriv ?_
      simp only [Pi.pow_apply, id, Nat.add_sub_cancel]
      generalize (n : ℝ) + x = y at hq ⊢
      push_cast
      field_simp
      ring)
    ((int_div m (m + 1) hn).sub (int_div (m + 1) (m + 1 + 1) hn))
  rw [integral_sub (int_div m (m + 1) hn) (int_div (m + 1) (m + 1 + 1) hn),
    sub_eq_iff_eq_add] at key
  unfold R
  rw [key]
  ring

lemma R_zero {n : ℕ} (hn : 1 ≤ n) : R 0 n = Real.log ((n : ℝ) + 1) - Real.log n := by
  have : (0 : ℝ) < n := by positivity
  simp [R, integral_comp_add_left (fun x : ℝ => x⁻¹)]
  rw [integral_inv_of_pos, Real.log_div] <;> positivity

lemma R_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |R m n| ≤ C / (n : ℝ) ^ (m + 1) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun m).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C, hC0, fun n hn => ?_⟩
  have : (0 : ℝ) < n := by positivity
  rw [R, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := C / (n : ℝ) ^ (m + 1)) fun x hx => ?_)
    (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hx
  have := hx.1
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + x) ^ (m + 1))]
  gcongr
  · exact hC x (Set.Ioc_subset_Icc_self hx)
  · linarith

lemma expansion_succ (K n : ℕ) : expansion (K + 1) n = expansion K n
    - (bernoulli (2 * K + 2) : ℝ) / (2 * K + 2) / (n : ℝ) ^ (2 * K + 2) := by
  simp [expansion, Finset.sum_Icc_succ_top, mul_add, sub_sub, div_div]

lemma incr (K : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (f (n + 1 : ℕ) - expansion K (n + 1)) - (f n - expansion K n) = - R (2 * K + 1) n := by
  induction K with
  | zero =>
    have h := R_step 0 hn
    simp [R_zero hn] at h
    simp [f_eq, expansion, Nat.floor_add_one]
    linear_combination -h
  | succ K ih =>
    have h1 := R_step (2 * K + 1) hn
    have h2 := R_step (2 * K + 1 + 1) hn
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero] at h1 h2
    rw [bernoulli_eq_zero_of_odd (n := 2 * K + 1 + 1 + 1) ⟨K + 1, by ring⟩ (by omega)] at h2
    simp only [Rat.cast_zero, zero_div, sub_zero, zero_add] at h2
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, expansion_succ, expansion_succ, ← h2]
    push_cast at h1 ih ⊢
    linear_combination ih - h1

lemma tail (A : ℕ → ℝ) (g C : ℝ) (M : ℕ) (hC : 0 ≤ C) (hA : Tendsto A atTop (nhds g))
    (h : ∀ n : ℕ, 1 ≤ n → |A (n + 1) - A n| ≤ C / (n : ℝ) ^ (M + 2)) {n : ℕ} (hn : 1 ≤ n) :
    |A n - g| ≤ C * 2 / (n : ℝ) ^ M := by
  refine le_of_tendsto (tendsto_const_nhds.sub hA).abs (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  refine (dist_le_Ico_sum_of_dist_le (f := A) (d := fun i : ℕ => C / (n : ℝ) ^ M * ((i : ℝ) ^ 2)⁻¹) hm
    fun {i} hi _ => ?_).trans ?_
  · rw [dist_comm, Real.dist_eq]
    refine (h i (hn.trans hi)).trans ?_
    rw [pow_add, ← div_div, div_eq_mul_inv]
    gcongr
  · rw [← Finset.mul_sum, mul_div_right_comm, show Finset.Ico n m = Finset.Ioo (n - 1) m by
      ext; simp; omega]
    gcongr
    exact (sum_Ioo_inv_sq_le _ m).trans (div_le_self zero_le_two (by simp))

lemma f_bigO (K : ℕ) :
    (fun n : ℕ => f n - Real.eulerMascheroniConstant - expansion K n)
        =O[atTop] fun n : ℕ => 1 / (n : ℝ) ^ (2 * K + 2) := by
  obtain ⟨C, hC, hR⟩ := R_bound (2 * (K + 1) + 1)
  have he := (tendsto_inv_atTop_nhds_zero_nat.mul_const (2⁻¹ : ℝ)).sub (tendsto_finsetSum
    (Finset.Icc 1 (K + 1)) fun k hk =>
      tendsto_const_div_pow ((bernoulli (2 * k) : ℝ) / (2 * k)) (2 * k) (by simp at hk; omega))
  have hlim : Tendsto (fun n : ℕ => f n - expansion (K + 1) n) atTop
      (nhds Real.eulerMascheroniConstant) := by
    simpa [f_eq, expansion, div_div] using Real.tendsto_harmonic_sub_log.sub he
  have h1 : (fun n : ℕ => f n - expansion (K + 1) n - Real.eulerMascheroniConstant)
      =O[atTop] fun n : ℕ => 1 / (n : ℝ) ^ (2 * K + 2) := by
    refine IsBigO.of_bound (C * 2) ((eventually_ge_atTop 1).mono fun n hn => ?_)
    rw [norm_div, norm_one, norm_pow, Real.norm_natCast, mul_one_div]
    exact tail _ _ C (2 * K + 2) hC hlim (fun m hm => by rw [incr _ hm, abs_neg]; exact hR m hm) hn
  refine (h1.sub (isBigO_const_mul_self ((bernoulli (2 * K + 2) : ℝ) / (2 * K + 2)) _ _)).congr_left
    fun n => ?_
  rw [expansion_succ]
  ring

end OMA.P_mo_74976_c2

open OMA.P_mo_74976_c2 OMA.S_mo_74976_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_74976_c2.main := by
  refine ⟨F_nat, fun K => ⟨f_bigO K, (f_bigO K).congr' ((Filter.eventually_ge_atTop 1).mono
    fun n hn => ?_) .rfl⟩⟩
  simp only [F_nat n hn]
