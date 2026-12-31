import OMAStatements.S_mo_255631_c2

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.lim0 (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun s : ℝ => Real.Gamma 1 / Real.Gamma (1 - s)) (nhds (k : ℝ)) (nhds 0) := by
  have h : Continuous (fun s : ℝ => Real.Gamma 1 / Real.Gamma (1 - s)) := by
    have h2 : Continuous fun s : ℝ => ((Complex.Gamma ((1 - s : ℝ) : ℂ))⁻¹).re :=
      Complex.continuous_re.comp
        (Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop))
    refine h2.congr fun s => ?_
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re, Real.Gamma_one, one_div]
  have h3 := h.tendsto (k : ℝ)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : (1 : ℝ) - ((1 + j : ℕ) : ℝ) = -(j : ℝ) := by push_cast; ring
  rwa [this, Real.Gamma_neg_nat_eq_zero, div_zero] at h3

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.delta_eq (g : ℝ → ℝ) (k : ℕ) : deltaOp^[k] g = (fwdDiff 1)^[k] g := rfl

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.newton (F : ℝ[X]) (N : ℕ) (hF : F.natDegree ≤ N) (x : ℝ) :
    F.eval x = ∑ k ∈ Finset.range (N + 1),
      descFactR x k * ((deltaOp^[k] (fun x : ℝ => F.eval x)) 0 / (k.factorial : ℝ)) := by
  set a : ℕ → ℝ := fun k => (deltaOp^[k] (fun x : ℝ => F.eval x)) 0 / (k.factorial : ℝ) with ha
  let G : ℝ[X] := ∑ k ∈ Finset.range (N + 1), (∏ i ∈ Finset.range k, (X - C (i : ℝ))) * C (a k)
  have hG : ∀ y, G.eval y = ∑ k ∈ Finset.range (N + 1), descFactR y k * a k := by
    intro y
    simp [G, eval_finsetSum, eval_prod, descFactR]
  rw [← hG]
  congr 1
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨n, rfl⟩
  show F.eval (n : ℝ) = G.eval (n : ℝ)
  rw [hG]
  have h1 := shift_eq_sum_fwdDiff_iter (1 : ℝ) (fun x : ℝ => F.eval x) n 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have h2 : ∀ k, descFactR (n : ℝ) k * a k = (n.choose k : ℝ) * ((fwdDiff 1)^[k] (fun x : ℝ => F.eval x)) 0 := by
    intro k
    have h3 : descFactR (n : ℝ) k = (k.factorial : ℝ) * (n.choose k : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
      clear h1
      induction k with
      | zero => simp [descFactR]
      | succ k ih =>
        rw [descFactR, Finset.prod_range_succ, ← descFactR, ih, Nat.descFactorial_succ]
        rcases le_or_gt k n with h | h
        · rw [Nat.cast_mul, Nat.cast_sub h]; ring
        · rw [Nat.descFactorial_of_lt h]; simp
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [h3, ha]
    simp only [OMA.delta_eq]
    field_simp
  simp only [h2]
  trans ∑ k ∈ Finset.range (n + N + 1), (n.choose k : ℝ) * ((fwdDiff 1)^[k] (fun x : ℝ => F.eval x)) 0
  · refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp
  · symm
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    have := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := F) (n := k) (by simp at hk; omega)
    have h5 := congrFun this 0
    simp only [Pi.zero_apply] at h5
    rw [h5, mul_zero]

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.F1_eq (f F : ℝ[X]) (N : ℕ) (hF : F.natDegree ≤ N)
    (hd : ∀ x, F.eval (x + 1) - F.eval x = f.eval x) :
    -ramanujanF1 f N = (∫ x in (0 : ℝ)..1, F.eval x) - F.eval 0 := by
  have hc : ∀ k, Continuous fun x : ℝ => descFactR x k := by
    intro k; unfold descFactR; fun_prop
  have hI : (∫ x in (0 : ℝ)..1, F.eval x) = ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range (N + 1),
      descFactR x k * ((deltaOp^[k] (fun x : ℝ => F.eval x)) 0 / (k.factorial : ℝ)) :=
    congrArg (fun g : ℝ → ℝ => ∫ x in (0 : ℝ)..1, g x) (funext fun x => OMA.newton F N hF x)
  have hD : deltaOp (fun x : ℝ => F.eval x) = fun x : ℝ => f.eval x := funext hd
  rw [hI, intervalIntegral.integral_finsetSum
    (fun k _ => Continuous.intervalIntegrable (by have := hc k; fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_mul_const]
  rw [Finset.sum_range_succ', ramanujanF1, neg_neg, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun k => (∫ x in (0 : ℝ)..1, descFactR x k) *
      ((deltaOp^[k] (fun x : ℝ => F.eval x)) 0 / (k.factorial : ℝ))) 0 N 1]
  have h0 : (∫ x in (0 : ℝ)..1, descFactR x 0) = 1 := by simp [descFactR]
  rw [h0]
  simp only [Function.iterate_zero, id, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [Function.iterate_succ_apply, hD, Nat.add_sub_cancel, cauchy1, mul_div_assoc]

open Polynomial in
theorem OMA.bshift (n : ℕ) (x : ℝ) :
    ((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)).eval (x + 1)
      = ((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)).eval x + (n + 1) * x ^ n := by
  have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval x)
    (Polynomial.bernoulli_comp_one_add_X (n+1))
  simp [Polynomial.map_comp, eval_comp] at h
  rw [add_comm x 1]
  simpa using h

open Polynomial in
theorem OMA.bzero (n : ℕ) :
    ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval 0 = ((_root_.bernoulli n : ℚ) : ℝ) := by
  have := Polynomial.eval_map_algebraMap (Polynomial.bernoulli n) (0:ℝ)
  rw [← Polynomial.bernoulli_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  rfl

open Polynomial in
theorem OMA.bint (n : ℕ) :
    ∫ x in (0 : ℝ)..1, ((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)).eval x = 0 := by
  have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hd : ∀ x : ℝ, HasDerivAt
      (fun x => ((Polynomial.bernoulli (n+2)).map (algebraMap ℚ ℝ)).eval x / (n + 2))
      (((Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)).eval x) x := by
    intro x
    refine ((Polynomial.hasDerivAt _ x).div_const ((n:ℝ)+2)).congr_deriv ?_
    rw [Polynomial.derivative_map, Polynomial.derivative_bernoulli_add_one]
    simp
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Polynomial.continuous _).intervalIntegrable _ _)]
  have := OMA.bshift (n+1) 0
  simp only [zero_add] at this
  rw [this]; simp

open Polynomial in
theorem OMA.bdeg (n : ℕ) : ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).natDegree ≤ n := by
  refine natDegree_map_le.trans ?_
  rw [Polynomial.bernoulli]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_monomial_le _).trans ?_
  simp at hi; omega

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.ex (f : ℝ[X]) (N : ℕ) (hf : f.natDegree < N) : ∃ F : ℝ[X], F.natDegree ≤ N ∧
    (∀ x, F.eval (x + 1) - F.eval x = f.eval x) ∧ (∫ x in (0 : ℝ)..1, F.eval x) = 0 ∧
    -F.eval 0 = ramanujanF3 f N := by
  refine ⟨∑ m ∈ Finset.range N, C (f.coeff m / (m + 1)) *
    (Polynomial.bernoulli (m+1)).map (algebraMap ℚ ℝ), ?_, ?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_le _ _).trans ((OMA.bdeg _).trans ?_)
    simp at hi; omega
  · intro x
    rw [f.eval_eq_sum_range' hf, eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [eval_mul, eval_C]
    rw [OMA.bshift]
    field_simp
    ring
  · simp_rw [eval_finsetSum, eval_mul, eval_C]
    rw [intervalIntegral.integral_finsetSum
      (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp_rw [intervalIntegral.integral_const_mul, OMA.bint]
    simp
  · rw [ramanujanF3, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_mul, eval_C, OMA.bzero, Polynomial.bernoulli_eval_zero,
      ← coeff_zero_eq_eval_zero (derivative^[m] f), coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, Nat.factorial_succ]
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.F34 (f : ℝ[X]) (N : ℕ) (hf : f.natDegree < N) : ramanujanF3 f N = ramanujanF4 f N := by
  set g : ℕ → ℝ := fun m => (((Polynomial.derivative)^[m] f).eval 0 / ((m + 1).factorial : ℝ) *
      (((Polynomial.bernoulli (m + 1)).eval 0 : ℚ) : ℝ)) with hg
  have h1 : ramanujanF3 f N = -∑ m ∈ Finset.range (2 * N + 1), g m := by
    rw [ramanujanF3]
    congr 1
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [iterate_derivative_eq_zero (by simp at hk; omega)]; simp
  have h2 : ∀ M, ∑ m ∈ Finset.range (2 * M + 1), g m = g 0 + ∑ j ∈ Finset.range M, g (2 * j + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have : g (2 * M + 1 + 1) = 0 := by
        simp only [hg]
        rw [Polynomial.bernoulli_eval_zero,
          bernoulli_eq_zero_of_odd (⟨M + 1, by ring⟩) (by omega)]
        simp
      rw [this]; ring
  rw [h1, h2, ramanujanF4]
  have h0 : g 0 = -(f.eval 0 / 2) := by
    simp only [hg]
    rw [Polynomial.bernoulli_eval_zero]
    simp [_root_.bernoulli_one]
    ring
  rw [h0, neg_add, neg_neg, sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hg]
  rw [Polynomial.bernoulli_eval_zero]
  ring

open Polynomial OMA.S_mo_255631_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_255631_c2.main := by
  have hF2 : ∀ (f : ℝ[X]) (N : ℕ), ramanujanF2 f N = 0 := by
    intro f N
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [pochZero, (OMA.lim0 k (Finset.mem_Icc.1 hk).1).limUnder_eq, mul_zero]
  have hF1 : ∀ (f : ℝ[X]) (N : ℕ), f.natDegree < N → -ramanujanF1 f N = ramanujanF3 f N := by
    intro f N hf
    obtain ⟨F, h1, h2, h3, h4⟩ := OMA.ex f N hf
    rw [OMA.F1_eq f F N h1 h2, h3, ← h4]; ring
  have h11 : ramanujanF3 1 1 = 1 / 2 := by
    rw [ramanujanF3, Finset.sum_range_one, Polynomial.bernoulli_eval_zero]
    norm_num [_root_.bernoulli_one]
  have hd : (1 : ℝ[X]).natDegree < 1 := by simp
  refine ⟨OMA.lim0, fun f N hf => ⟨hF2 f N, hF1 f N hf, OMA.F34 f N hf⟩, fun f N hf => ⟨?_, ?_⟩,
    ?_, hF2 1 1, h11, ?_⟩
  · have := hF1 f N hf
    constructor <;> intro h <;> linarith
  · rw [hF2, eq_comm]
  · have := hF1 1 1 hd
    linarith
  · rw [← OMA.F34 1 1 hd, h11]
