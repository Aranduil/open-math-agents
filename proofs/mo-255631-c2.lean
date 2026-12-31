import OMAStatements.S_mo_255631_c2

namespace OMA.P_mo_255631_c2

open OMA.S_mo_255631_c2

/-! ### Part 1: `(0)_k = 0` for all `k ≥ 1` and `ramanujanF2 = 0` -/

lemma poch_tendsto_zero (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun s : ℝ => Real.Gamma 1 / Real.Gamma (1 - s))
      (nhds (k : ℝ)) (nhds 0) := by
  have hev : (fun s : ℝ => Real.Gamma s * Real.sin (Real.pi * s) / Real.pi) =ᶠ[nhds (k : ℝ)]
      fun s : ℝ => Real.Gamma 1 / Real.Gamma (1 - s) := by
    have hmem : Set.Ioi (1 / 2 : ℝ) ∈ nhds (k : ℝ) :=
      Ioi_mem_nhds (by
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith)
    filter_upwards [hmem] with s hs
    have hs_gt : (1 / 2 : ℝ) < s := hs
    rw [Real.Gamma_one]
    by_cases hsin : Real.sin (Real.pi * s) = 0
    · rw [hsin, mul_zero, zero_div]
      rw [Real.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨m, hm⟩
      have hs_eq : s = m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have hm1 : (1 : ℤ) ≤ m := by
        have : (1 / 2 : ℝ) < m := by rwa [← hs_eq]
        have : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
        omega
      let n : ℕ := (m - 1).toNat
      have hn : 1 - s = -(n : ℝ) := by
        rw [hs_eq]
        have : (n : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
        have hcast : (n : ℝ) = (m : ℝ) - 1 := by exact_mod_cast this
        linarith
      rw [hn, Real.Gamma_neg_nat_eq_zero, div_zero]
    · have hrefl := Real.Gamma_mul_Gamma_one_sub s
      have hG1 : Real.Gamma (1 - s) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hrefl
        exact div_ne_zero Real.pi_ne_zero hsin hrefl.symm
      have hmul : Real.Gamma s * Real.Gamma (1 - s) * Real.sin (Real.pi * s) = Real.pi := by
        have := (eq_div_iff hsin).mp hrefl
        exact this
      field_simp [hG1, Real.pi_ne_zero]
      linarith only [hmul]
  have hcont : ContinuousAt (fun s : ℝ => Real.Gamma s * Real.sin (Real.pi * s) / Real.pi) (k : ℝ) := by
    have hG : ContinuousAt Real.Gamma (k : ℝ) :=
      Real.differentiableAt_Gamma (fun m hm => by
        have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have : -(m : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        linarith) |>.continuousAt
    have hS : ContinuousAt (fun s : ℝ => Real.sin (Real.pi * s)) (k : ℝ) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
    exact (hG.mul hS).div_const Real.pi
  have hval : Real.Gamma (k : ℝ) * Real.sin (Real.pi * (k : ℝ)) / Real.pi = 0 := by
    rw [mul_comm Real.pi (k : ℝ), Real.sin_nat_mul_pi, mul_zero, zero_div]
  have ht : Filter.Tendsto (fun s : ℝ => Real.Gamma s * Real.sin (Real.pi * s) / Real.pi)
      (nhds (k : ℝ)) (nhds 0) := by
    simpa [hval] using hcont.tendsto
  exact ht.congr' hev

lemma ramanujanF2_eq_zero (f : Polynomial ℝ) (N : ℕ) :
    ramanujanF2 f N = 0 := by
  unfold ramanujanF2
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpoch : pochZero k = 0 := (poch_tendsto_zero k hk1).limUnder_eq
  rw [hpoch, mul_zero]

/-! ### Part 2: `ramanujanF3 = ramanujanF4` (parent identity) -/

private lemma bernoulli_succ_eq (m : ℕ) :
    ((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) =
      if m = 0 then -1 / 2 else if m % 2 = 1 then bernoulli (m + 1) else 0 := by
  rw [Polynomial.bernoulli_eval_zero]
  cases m with
  | zero => simp [bernoulli_one]
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hodd : (r + 1) % 2 = 1
    · simp [hodd]
    · simp only [hodd, ↓reduceIte]
      exact bernoulli_eq_zero_of_odd (by refine ⟨(r + 1) / 2, by omega⟩) (by omega)

lemma ramanujanF3_eq_F4 (f : Polynomial ℝ) (N : ℕ) (hN : f.natDegree < N) :
    ramanujanF3 f N = ramanujanF4 f N := by
  unfold ramanujanF3 ramanujanF4
  have hzero : ∀ m : ℕ, f.natDegree < m → (Polynomial.derivative)^[m] f = 0 := by
    intro m hm
    have hdeg : ∀ t : ℕ, ((Polynomial.derivative)^[t] f).natDegree ≤ f.natDegree - t := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have := Polynomial.natDegree_derivative_le ((Polynomial.derivative)^[t] f)
        omega
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f.natDegree < m
      · rw [ih h, map_zero]
      · have hdm : ((Polynomial.derivative)^[m] f).natDegree = 0 := by have := hdeg m; omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdm, Polynomial.derivative_C]
  have hsum_eq : ∑ m ∈ Finset.range N,
      (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ) *
        (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ)) =
      ∑ m ∈ Finset.range (2 * N + 1),
      (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ) *
        (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ)) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range] at hm
    rw [hzero m (by omega)]; simp
  have hpair : ∀ K : ℕ, ∑ m ∈ Finset.range (2 * K),
      (((Polynomial.derivative)^[m + 1] f).eval 0 / ((m + 2).factorial : ℝ) *
        (((Polynomial.bernoulli (m + 2)).eval 0 : ℚ) : ℝ)) =
      ∑ j ∈ Finset.range K,
      ((bernoulli (2 * j + 2) : ℚ) : ℝ) / ((2 * j + 2).factorial : ℝ) *
        ((Polynomial.derivative)^[2 * j + 1] f).eval 0 := by
    intro K; induction K with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hodd : ((Polynomial.bernoulli (2 * k + 3)).eval 0 : ℚ) = 0 := by
        have := bernoulli_succ_eq (2 * k + 2)
        have hmod : (2 * k + 2) % 2 = 0 := by omega
        simpa [hmod] using this
      have heven : ((Polynomial.bernoulli (2 * k + 2)).eval 0 : ℚ) = bernoulli (2 * k + 2) := by
        have := bernoulli_succ_eq (2 * k + 1)
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        simpa [hmod] using this
      rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, hodd, Rat.cast_zero, mul_zero, add_zero, heven]
      ring
  rw [hsum_eq, Finset.sum_range_succ']
  simp only [Function.iterate_zero, id_eq, zero_add, Nat.factorial_one, Nat.cast_one, div_one,
    bernoulli_one, Polynomial.bernoulli_eval_zero] at hpair ⊢
  rw [show (∑ x ∈ Finset.range (2 * N),
      ((Polynomial.derivative)^[x + 1] f).eval 0 / ((x + 1 + 1).factorial : ℝ) *
        ((bernoulli (x + 1 + 1) : ℚ) : ℝ)) =
      ∑ j ∈ Finset.range N,
      ((bernoulli (2 * j + 2) : ℚ) : ℝ) / ((2 * j + 2).factorial : ℝ) *
        ((Polynomial.derivative)^[2 * j + 1] f).eval 0 from hpair N]
  push_cast; ring

/-! ### Part 3: `-ramanujanF1 = ramanujanF3` via uniqueness of polynomial anti-difference -/

private noncomputable def bernoulliR (n : ℕ) : Polynomial ℝ :=
  (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)

private lemma bernoulliR_diff (n : ℕ) :
    (bernoulliR n).comp (Polynomial.X + 1) - bernoulliR n =
      Polynomial.C (n : ℝ) * Polynomial.X ^ (n - 1) := by
  have hq : (Polynomial.bernoulli n).comp (Polynomial.X + 1) - Polynomial.bernoulli n =
      Polynomial.C (n : ℚ) * Polynomial.X ^ (n - 1) := by
    have h := Polynomial.bernoulli_comp_one_add_X n
    rw [add_comm (1 : Polynomial ℚ) Polynomial.X, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at h
    exact sub_eq_of_eq_add' h
  have hm := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hq
  simpa [bernoulliR, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X] using hm

private lemma bernoulliR_deriv (n : ℕ) :
    Polynomial.derivative (bernoulliR n) = Polynomial.C (n : ℝ) * bernoulliR (n - 1) := by
  have hq := Polynomial.derivative_bernoulli n
  have hm := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hq
  simpa [bernoulliR, Polynomial.derivative_map, Polynomial.map_mul, Polynomial.map_C] using hm

private lemma bernoulliR_integral_zero (m : ℕ) :
    ∫ x in (0 : ℝ)..1, (bernoulliR (m + 1)).eval x = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (bernoulliR (m + 2)).eval t / (m + 2 : ℝ))
      ((bernoulliR (m + 1)).eval x) x := by
    intro x
    have h2 := ((bernoulliR (m + 2)).hasDerivAt x).div_const (m + 2 : ℝ)
    refine h2.congr_deriv ?_
    rw [bernoulliR_deriv (m + 2)]
    simp only [show m + 2 - 1 = m + 1 by omega, Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_add,
      Nat.cast_ofNat]
    have hne : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]
  have hint : IntervalIntegrable (fun x : ℝ => (bernoulliR (m + 1)).eval x)
      MeasureTheory.volume 0 1 :=
    (bernoulliR (m + 1)).continuous.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
  have hdiff := congrArg (Polynomial.eval (0 : ℝ)) (bernoulliR_diff (m + 2))
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, zero_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hdiff
  rw [show m + 2 - 1 = m + 1 by omega, zero_pow (Nat.succ_ne_zero m), mul_zero] at hdiff
  rw [sub_eq_zero.mp hdiff, sub_self]

private noncomputable def antiDiff (f : Polynomial ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range N,
    Polynomial.C (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ)) *
      bernoulliR (m + 1)

private lemma poly_taylor (f : Polynomial ℝ) (N : ℕ) (hN : f.natDegree < N) :
    ∑ m ∈ Finset.range N,
      Polynomial.C (((Polynomial.derivative)^[m] f).eval 0 / (m.factorial : ℝ)) *
        Polynomial.X ^ m = f := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k (fun m _ hm => if_neg (Ne.symm hm))
      (fun h => absurd (Finset.mem_range.mpr hk) h)]
    simp only [↓reduceIte]
    have hdk : ((Polynomial.derivative)^[k] f).eval 0 = (k.factorial : ℝ) * f.coeff k := by
      have hiter : ∀ (g : Polynomial ℝ) (m : ℕ),
          ((Polynomial.derivative)^[m] g).coeff 0 = (m.factorial : ℝ) * g.coeff m := by
        intro g m; induction m generalizing g with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply, ih (Polynomial.derivative g), Polynomial.coeff_derivative,
              Nat.factorial_succ]
          push_cast; ring
      rw [← Polynomial.coeff_zero_eq_eval_zero, hiter f k]
    rw [hdk]
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hf]
  · rw [Finset.sum_eq_zero fun m hm => by rw [Finset.mem_range] at hm; exact if_neg (by omega)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma antiDiff_diff (f : Polynomial ℝ) (N : ℕ) (hN : f.natDegree < N) :
    ∀ x : ℝ, (antiDiff f N).eval (x + 1) - (antiDiff f N).eval x = f.eval x := by
  intro x
  unfold antiDiff
  have hpol : (∑ m ∈ Finset.range N,
      Polynomial.C (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ)) *
        bernoulliR (m + 1)).comp (Polynomial.X + 1) -
      ∑ m ∈ Finset.range N,
      Polynomial.C (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ)) *
        bernoulliR (m + 1) = f := by
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    trans ∑ m ∈ Finset.range N,
        Polynomial.C (((Polynomial.derivative)^[m] f).eval 0 / (m.factorial : ℝ)) *
          Polynomial.X ^ m
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, bernoulliR_diff (m + 1),
          Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
      congr 2
      rw [Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
    · exact poly_taylor f N hN
  have h := congrArg (Polynomial.eval x) hpol
  simpa only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] using h

private lemma antiDiff_integral_zero (f : Polynomial ℝ) (N : ℕ) :
    ∫ x in (0 : ℝ)..1, (antiDiff f N).eval x = 0 := by
  unfold antiDiff
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, bernoulliR_integral_zero m, mul_zero]
  · intro m _
    exact ((bernoulliR (m + 1)).continuous.const_mul _).intervalIntegrable 0 1

private lemma antiDiff_eval_zero (f : Polynomial ℝ) (N : ℕ) :
    (antiDiff f N).eval 0 = -ramanujanF3 f N := by
  unfold antiDiff ramanujanF3
  simp only [bernoulliR, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_map, Polynomial.eval₂_at_zero,
    Polynomial.coeff_zero_eq_eval_zero, neg_neg]
  rfl

private lemma unique_antiDiff (f g : Polynomial ℝ) (N : ℕ) (hN : f.natDegree < N)
    (hdiff : ∀ x : ℝ, g.eval (x + 1) - g.eval x = f.eval x)
    (hint : ∫ x in (0 : ℝ)..1, g.eval x = 0) :
    g.eval 0 = -ramanujanF3 f N := by
  let q := g - antiDiff f N
  have hper : ∀ x : ℝ, q.eval (x + 1) = q.eval x := fun x => by
    have h1 := hdiff x
    have h2 := antiDiff_diff f N hN x
    simp only [q, Polynomial.eval_sub] at *
    linarith
  have hnat : ∀ n : ℕ, (q - Polynomial.C (q.eval 0)).eval (n : ℝ) = 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.cast_succ, Polynomial.eval_sub, Polynomial.eval_C] at ih ⊢
      rw [hper]; exact ih
  have hq_const : q = Polynomial.C (q.eval 0) := by
    by_contra hne
    have hnz : q - Polynomial.C (q.eval 0) ≠ 0 := sub_ne_zero.mpr hne
    have hinf : Set.Infinite (Set.range (fun n : ℕ => (n : ℝ))) :=
      Set.infinite_range_of_injective Nat.cast_injective
    have hsub : Set.range (fun n : ℕ => (n : ℝ)) ⊆
        {x : ℝ | (q - Polynomial.C (q.eval 0)).eval x = 0} := by
      rintro _ ⟨n, rfl⟩; exact hnat n
    exact (hinf.mono hsub) (Polynomial.finite_setOfPred_isRoot hnz)
  have hq0 : q.eval 0 = 0 := by
    have hqi : ∫ x in (0 : ℝ)..1, q.eval x = 0 := by
      have h1 : (fun x : ℝ => q.eval x) = fun x => g.eval x - (antiDiff f N).eval x := by
        funext x; simp [q]
      rw [h1, intervalIntegral.integral_sub (g.continuous.intervalIntegrable 0 1)
          ((antiDiff f N).continuous.intervalIntegrable 0 1), hint, antiDiff_integral_zero, sub_self]
    rw [hq_const] at hqi
    simpa using hqi
  have hg0 : g.eval 0 = (antiDiff f N).eval 0 := by
    simp only [q, Polynomial.eval_sub] at hq0; linarith
  rw [hg0, antiDiff_eval_zero]

private noncomputable def descFactPoly (j : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))

private lemma descFactPoly_eval (j : ℕ) (x : ℝ) :
    (descFactPoly j).eval x = descFactR x j := by
  simp [descFactPoly, descFactR, Polynomial.eval_prod]

private lemma descFactPoly_monic (j : ℕ) : (descFactPoly j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (i : ℝ)

private lemma descFactPoly_natDegree (j : ℕ) : (descFactPoly j).natDegree = j := by
  unfold descFactPoly
  rw [Polynomial.natDegree_prod_of_monic (f := fun i : ℕ => Polynomial.X - Polynomial.C (i : ℝ))
    (Finset.range j) (fun i _ => Polynomial.monic_X_sub_C (i : ℝ))]
  have h1 : ∀ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ)).natDegree = 1 :=
    fun i _ => Polynomial.natDegree_X_sub_C (i : ℝ)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma descFactR_zero (r : ℕ) : descFactR 0 r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [descFactR]
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, descFactR]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos r)) (by simp)

private lemma descFactR_diff (j : ℕ) (x : ℝ) :
    descFactR (x + 1) (j + 1) - descFactR x (j + 1) = (j + 1 : ℝ) * descFactR x j := by
  have h1 : descFactR (x + 1) (j + 1) = (x + 1) * descFactR x j := by
    unfold descFactR
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by push_cast; ring
  have h2 : descFactR x (j + 1) = descFactR x j * (x - j) := by
    unfold descFactR; exact Finset.prod_range_succ _ j
  rw [h1, h2]; ring

private lemma deltaOp_descFact (m j : ℕ) :
    deltaOp^[m] (fun x : ℝ => descFactR x j) =
      fun x : ℝ => (j.descFactorial m : ℝ) * descFactR x (j - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    unfold deltaOp
    cases hjm : j - m with
    | zero =>
      have : j - (m + 1) = 0 := by omega
      rw [this]; simp [descFactR, hjm]
    | succ r =>
      have : j - (m + 1) = r := by omega
      rw [this, ← mul_sub, descFactR_diff r x, ← mul_assoc]
      congr 1
      have hd : j.descFactorial (m + 1) = (j - m) * j.descFactorial m := Nat.descFactorial_succ j m
      rw [hd, hjm]; push_cast; ring

private lemma descFact_basis_eq (j N : ℕ) (hj : j < N) :
    -ramanujanF1 (descFactPoly j) N = ramanujanF3 (descFactPoly j) N := by
  have hf1 : ramanujanF1 (descFactPoly j) N = -cauchy1 (j + 1) / (j + 1 : ℝ) := by
    unfold ramanujanF1
    have hfun : (fun x : ℝ => (descFactPoly j).eval x) = fun x => descFactR x j :=
      funext (descFactPoly_eval j)
    rw [hfun]
    rw [Finset.sum_eq_single (j + 1)]
    · rw [Nat.add_sub_cancel, deltaOp_descFact j j]
      simp only [Nat.sub_self, Nat.descFactorial_self, descFactR_zero, ↓reduceIte, mul_one]
      rw [Nat.factorial_succ]; push_cast
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hj1, hjf]
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [deltaOp_descFact (k - 1) j]
      dsimp only
      by_cases hlt : k - 1 < j
      · rw [descFactR_zero, if_neg (by omega), mul_zero, mul_zero, zero_div]
      · have hgt : j < k - 1 := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  let h : Polynomial ℝ := Polynomial.C (1 / (j + 1 : ℝ)) * descFactPoly (j + 1)
  let g : Polynomial ℝ := h - Polynomial.C (∫ t in (0 : ℝ)..1, h.eval t)
  have hdiff : ∀ x : ℝ, g.eval (x + 1) - g.eval x = (descFactPoly j).eval x := fun x => by
    simp only [g, h, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      descFactPoly_eval]
    rw [sub_sub_sub_cancel_right, ← mul_sub, descFactR_diff j x]
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj1]
  have hint : ∫ t in (0 : ℝ)..1, g.eval t = 0 := by
    have h1 : (fun t : ℝ => g.eval t) = fun t => h.eval t - ∫ u in (0 : ℝ)..1, h.eval u := by
      funext t; simp [g]
    rw [h1, intervalIntegral.integral_sub (h.continuous.intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const]
    simp
  have hdeg : (descFactPoly j).natDegree < N := by rw [descFactPoly_natDegree]; exact hj
  have hg0 := unique_antiDiff (descFactPoly j) g N hdeg hdiff hint
  have hgeval : g.eval 0 = -cauchy1 (j + 1) / (j + 1 : ℝ) := by
    have hh0 : h.eval 0 = 0 := by
      simp [h, descFactPoly_eval, descFactR_zero]
    have hhi : ∫ t in (0 : ℝ)..1, h.eval t = cauchy1 (j + 1) / (j + 1 : ℝ) := by
      have : (fun t : ℝ => h.eval t) = fun t => (1 / (j + 1 : ℝ)) * descFactR t (j + 1) := by
        funext t; simp [h, descFactPoly_eval]
      rw [this, intervalIntegral.integral_const_mul]
      unfold cauchy1; ring
    simp only [g, Polynomial.eval_sub, Polynomial.eval_C, hh0, hhi]; ring
  rw [hf1, ← hgeval, hg0, neg_neg]

private lemma deltaOp_add (m : ℕ) (f g : ℝ → ℝ) :
    deltaOp^[m] (fun x => f x + g x) = fun x => deltaOp^[m] f x + deltaOp^[m] g x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x; unfold deltaOp; ring

private lemma deltaOp_const_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    deltaOp^[m] (fun x => c * f x) = fun x => c * deltaOp^[m] f x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x; unfold deltaOp; ring

private lemma ramanujanF1_add (f g : Polynomial ℝ) (N : ℕ) :
    ramanujanF1 (f + g) N = ramanujanF1 f N + ramanujanF1 g N := by
  unfold ramanujanF1
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hfg : (fun x : ℝ => (f + g).eval x) = fun x => f.eval x + g.eval x := by funext x; simp
  rw [hfg, deltaOp_add]; ring

private lemma ramanujanF1_C_mul (c : ℝ) (f : Polynomial ℝ) (N : ℕ) :
    ramanujanF1 (Polynomial.C c * f) N = c * ramanujanF1 f N := by
  unfold ramanujanF1
  rw [mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hcf : (fun x : ℝ => (Polynomial.C c * f).eval x) = fun x => c * f.eval x := by funext x; simp
  rw [hcf, deltaOp_const_mul]; ring

private lemma ramanujanF3_add (f g : Polynomial ℝ) (N : ℕ) :
    ramanujanF3 (f + g) N = ramanujanF3 f N + ramanujanF3 g N := by
  unfold ramanujanF3
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  have hiter : ∀ (t : ℕ) (p q : Polynomial ℝ),
      (Polynomial.derivative)^[t] (p + q) = (Polynomial.derivative)^[t] p + (Polynomial.derivative)^[t] q := by
    intro t; induction t with
    | zero => intro p q; rfl
    | succ t ih => intro p q; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_add, ih]
  rw [hiter m f g, Polynomial.eval_add]; ring

private lemma ramanujanF3_C_mul (c : ℝ) (f : Polynomial ℝ) (N : ℕ) :
    ramanujanF3 (Polynomial.C c * f) N = c * ramanujanF3 f N := by
  unfold ramanujanF3
  rw [mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  have hiter : ∀ (t : ℕ) (p : Polynomial ℝ),
      (Polynomial.derivative)^[t] (Polynomial.C c * p) = Polynomial.C c * (Polynomial.derivative)^[t] p := by
    intro t; induction t with
    | zero => intro p; rfl
    | succ t ih =>
      intro p
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Polynomial.derivative_C_mul, ih]
  rw [hiter m f, Polynomial.eval_mul, Polynomial.eval_C]; ring

lemma main_F1_eq_neg_F3 (f : Polynomial ℝ) (N : ℕ) (hN : f.natDegree < N) :
    -ramanujanF1 f N = ramanujanF3 f N := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases hf0 : f = 0
    · subst hf0
      have hdz : ∀ m : ℕ, deltaOp^[m] (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm]; funext x; unfold deltaOp; ring
      simp [ramanujanF1, ramanujanF3, hdz]
    · let c : ℝ := f.leadingCoeff
      let r : Polynomial ℝ := f - Polynomial.C c * descFactPoly d
      have hf_eq : f = Polynomial.C c * descFactPoly d + r := by dsimp [r]; ring
      by_cases hr0 : r = 0
      · have hfeq : f = Polynomial.C c * descFactPoly d := by rw [hf_eq, hr0, add_zero]
        rw [hfeq, ramanujanF1_C_mul, ramanujanF3_C_mul, ← mul_neg,
            descFact_basis_eq d N (by omega)]
      · have hr_deg : r.natDegree < d := by
          have hd_pos : 0 < d := by
            by_contra h0
            have hd0 : d = 0 := by omega
            have hfc : f = Polynomial.C (f.coeff 0) :=
              Polynomial.eq_C_of_natDegree_eq_zero (by omega)
            have hlc : c = f.coeff 0 := by
              dsimp [c]; rw [Polynomial.leadingCoeff, hd, hd0]
            apply hr0; dsimp [r]; rw [hd0, hlc, descFactPoly]; simp [← hfc]
          have hcoeff : r.coeff d = 0 := by
            dsimp [r]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have h1 : (descFactPoly d).coeff d = 1 := by
              have hm := (descFactPoly_monic d).leadingCoeff
              rwa [Polynomial.leadingCoeff, descFactPoly_natDegree] at hm
            have h2 : f.coeff d = c := by dsimp [c]; rw [Polynomial.leadingCoeff, hd]
            rw [h1, h2, mul_one, sub_self]
          have hle : r.natDegree ≤ d := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            rw [descFactPoly_natDegree]
          refine lt_of_le_of_ne hle fun heq => ?_
          have hlc0 : r.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hcoeff]
          exact hr0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)
        rw [hf_eq, ramanujanF1_add, ramanujanF1_C_mul, ramanujanF3_add, ramanujanF3_C_mul,
            neg_add, ← mul_neg, descFact_basis_eq d N (by omega),
            ih r.natDegree hr_deg r (by omega) rfl]

lemma witness_one :
    ramanujanF1 1 1 = -1 / 2 ∧ ramanujanF2 1 1 = 0 ∧
      ramanujanF3 1 1 = 1 / 2 ∧ ramanujanF4 1 1 = 1 / 2 := by
  have hc1 : cauchy1 1 = 1 / 2 := by
    unfold cauchy1 descFactR
    simp [integral_id]
  have hf1 : ramanujanF1 1 1 = -1 / 2 := by
    unfold ramanujanF1
    norm_num [hc1]
  have hf2 : ramanujanF2 1 1 = 0 := ramanujanF2_eq_zero 1 1
  have hf3 : ramanujanF3 1 1 = 1 / 2 := by
    unfold ramanujanF3
    simp [Polynomial.bernoulli_eval_zero, bernoulli_one]; norm_num
  have hf4 : ramanujanF4 1 1 = 1 / 2 := by
    rw [← ramanujanF3_eq_F4 1 1 (by simp)]
    exact hf3
  exact ⟨hf1, hf2, hf3, hf4⟩

end OMA.P_mo_255631_c2

theorem OMA.solution : type_of% @OMA.S_mo_255631_c2.main := by
  refine ⟨OMA.P_mo_255631_c2.poch_tendsto_zero,
    fun f N hN => ⟨OMA.P_mo_255631_c2.ramanujanF2_eq_zero f N,
      OMA.P_mo_255631_c2.main_F1_eq_neg_F3 f N hN,
      OMA.P_mo_255631_c2.ramanujanF3_eq_F4 f N hN⟩,
    fun f N hN => ?_,
    OMA.P_mo_255631_c2.witness_one⟩
  have h1 := OMA.P_mo_255631_c2.main_F1_eq_neg_F3 f N hN
  have h2 := OMA.P_mo_255631_c2.ramanujanF2_eq_zero f N
  constructor <;> (constructor <;> intro h <;> linarith)
