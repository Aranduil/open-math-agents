import OMAStatements.S_arxiv_1907_00160_c2

-- Problem: arXiv 1907.00160, expected shares in a type-changing decomposable branching process
-- Upstream: open-math-agents statements/arxiv-1907.00160-c2.lean (declaration OMA.S_arxiv_1907_00160_c2.main)
-- Credit: @Qnia28
-- Counterexample from the statement's own remark: two mixed types and one exclusive type. The exact share curve
-- contains exp(3t) and exp(-3t) beside exp(t) and a constant, so two exponentials are not enough.
open Matrix OMA.S_arxiv_1907_00160_c2

def pr : Process 2 1 where
  changeRate := 1
  shareRate := 1
  changeRate_pos := one_pos
  shareRate_pos := one_pos
  changeMixed := !![0, 1; 1, 0]
  changeExclusive := !![1]
  offspringMixed := !![2, 2; 2, 2]
  offspringExclusive := !![2]
  offspringAcross := !![1; 0]
  changeMixed_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> simp
  changeExclusive_nonneg := by intro i j; fin_cases i; fin_cases j; simp
  changeMixed_substochastic := by intro i; fin_cases i <;> simp
  changeExclusive_substochastic := by intro i; fin_cases i; simp
  offspringMixed_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> simp
  offspringExclusive_nonneg := by intro i j; fin_cases i; fin_cases j; simp
  offspringAcross_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> simp
  decomposes := ⟨0, 0, by simp⟩
  mixedIrreducible := by
    intro i j
    apply Relation.ReflTransGen.single
    fin_cases i <;> fin_cases j <;> norm_num
  exclusiveIrreducible := by
    intro i j
    apply Relation.ReflTransGen.single
    fin_cases i; fin_cases j; norm_num

theorem genM (v : Fin 2 → ℝ) : pr.mixedGenerator *ᵥ v = ![3 * v 1, 3 * v 0] := by
  ext i
  fin_cases i <;>
    simp [Process.mixedGenerator, pr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem genE (v : Fin 1 → ℝ) : pr.exclusiveGenerator *ᵥ v = v := by
  ext i
  fin_cases i
  simp [Process.exclusiveGenerator, pr, Matrix.mulVec, dotProduct]
  ring

theorem rate {β : ℝ} (h : IsRate pr.mixedGenerator β) : β = 3 ∨ β = -3 := by
  obtain ⟨v, hv, h⟩ := h
  rw [genM] at h
  have h0 : 3 * v 1 = β * v 0 := congrFun h 0
  have h1 : 3 * v 0 = β * v 1 := congrFun h 1
  have a0 : (β ^ 2 - 9) * v 0 = 0 := by linear_combination (-β) * h0 - 3 * h1
  have a1 : (β ^ 2 - 9) * v 1 = 0 := by linear_combination (-β) * h1 - 3 * h0
  have : β ^ 2 - 9 = 0 := by
    by_contra hc
    apply hv
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 a0).resolve_left hc
    · exact (mul_eq_zero.1 a1).resolve_left hc
  have : (β - 3) * (β + 3) = 0 := by linear_combination this
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

noncomputable def y0 (t : ℝ) : ℝ :=
  -4/3 - 1/4 * Real.exp t + 5/3 * Real.exp (3 * t) - 1/12 * Real.exp (-3 * t)
noncomputable def y1 (t : ℝ) : ℝ :=
  -1 - 3/4 * Real.exp t + 5/3 * Real.exp (3 * t) + 1/12 * Real.exp (-3 * t)
noncomputable def z0 (t : ℝ) : ℝ := 2 * Real.exp t - 2

theorem dexp (c t : ℝ) : HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * t)) t := by
  have := ((hasDerivAt_id t).const_mul c).exp
  refine this.congr_deriv ?_
  simp [mul_comm]

theorem dy0 (t : ℝ) : HasDerivAt y0 (3 * y1 t + 5 + z0 t) t := by
  refine ((((Real.hasDerivAt_exp t).const_mul (1/4)).const_sub (-4/3)).add
    ((dexp 3 t).const_mul (5/3))).sub ((dexp (-3) t).const_mul (1/12)) |>.congr_deriv ?_
  simp only [y1, z0]; ring

theorem dy1 (t : ℝ) : HasDerivAt y1 (3 * y0 t + 4) t := by
  refine ((((Real.hasDerivAt_exp t).const_mul (3/4)).const_sub (-1)).add
    ((dexp 3 t).const_mul (5/3))).add ((dexp (-3) t).const_mul (1/12)) |>.congr_deriv ?_
  simp only [y0]; ring

theorem dz0 (t : ℝ) : HasDerivAt z0 (z0 t + 2) t := by
  refine ((Real.hasDerivAt_exp t).const_mul 2).sub_const 2 |>.congr_deriv ?_
  simp only [z0]; ring

theorem cy0 : Continuous y0 := by unfold y0; fun_prop
theorem cy1 : Continuous y1 := by unfold y1; fun_prop
theorem cz0 : Continuous z0 := by unfold z0; fun_prop

theorem renew (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) (h0 : f 0 = 0)
    (t : ℝ) : f t = ∫ s in (0:ℝ)..t, Real.exp (-(1 + 1) * s) * (g (t - s) + 2 * f (t - s)) := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => -(Real.exp (-(1 + 1) * s) * f (t - s)))
      (Real.exp (-(1 + 1) * s) * (g (t - s) + 2 * f (t - s))) s := by
    intro s _
    have h1 := (hf (t - s)).comp s ((hasDerivAt_id s).const_sub t)
    refine ((dexp (-(1 + 1)) s).mul h1).neg.congr_deriv ?_
    simp only [Function.comp, id]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [h0]

theorem shares : pr.expectedShares (fun t => ![y0 t, y1 t]) (fun t => ![z0 t]) := by
  refine ⟨fun i => ?_, fun i => ?_, fun t _ i => ?_, fun t _ i => ?_⟩
  · fin_cases i
    · exact cy0.continuousOn
    · exact cy1.continuousOn
  · fin_cases i
    exact cz0.continuousOn
  · fin_cases i
    · refine (renew y0 _ dy0 (by have := cy1; have := cz0; fun_prop) (by simp [y0]; norm_num) t).trans ?_
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [Process.mixedSource, pr, Fin.sum_univ_two]
      ring
    · refine (renew y1 _ dy1 (by have := cy0; fun_prop) (by simp [y1]; norm_num) t).trans ?_
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [Process.mixedSource, pr, Fin.sum_univ_two]
      ring
  · fin_cases i
    refine (renew z0 _ dz0 (by have := cz0; fun_prop) (by simp [z0]) t).trans ?_
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp [Process.exclusiveSource, pr]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_00160_c2.main) := by
  intro H
  obtain ⟨β, hβ, g, h, o, hy⟩ := H 2 1 two_pos one_pos pr 1 one_pos
    ⟨fun _ => 1, fun _ => one_pos, by rw [genE, one_smul]⟩
    ⟨3, by norm_num, ⟨fun _ => 1, fun _ => one_pos, by
      rw [genM]; ext i; fin_cases i <;> simp⟩, fun β hβ h0 => by
        rcases rate hβ with h | h
        · exact h
        · linarith⟩
    (fun β hβ => by rcases rate hβ with h | h <;> rw [h] <;> norm_num) _ _ shares
  have key : ∀ x : ℝ, 1 ≤ x → -4/3 - 1/4 * x + 5/3 * x ^ 3 - 1/12 * (x ^ 3)⁻¹ =
      g 0 + h 0 * x + o 0 * Real.exp (β * Real.log x) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have := hy (Real.log x) (Real.log_nonneg hx) 0
    have e3 : Real.exp (3 * Real.log x) = x ^ 3 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hx0]
    have e4 : Real.exp (-3 * Real.log x) = (x ^ 3)⁻¹ := by
      rw [neg_mul, Real.exp_neg, e3]
    simp only [Matrix.cons_val_zero, y0, e3, e4, one_mul, Real.exp_log hx0] at this
    exact this
  rcases rate hβ with rfl | rfl
  · have e : ∀ x : ℝ, 1 ≤ x → Real.exp (3 * Real.log x) = x ^ 3 := by
      intro x hx
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
    have k1 := key 1 le_rfl
    have k2 := key 2 (by norm_num)
    have k3 := key 3 (by norm_num)
    have k4 := key 4 (by norm_num)
    rw [e _ (by norm_num)] at k1 k2 k3 k4
    norm_num at k1 k2 k3 k4
    linarith
  · have e : ∀ x : ℝ, 1 ≤ x → Real.exp (-3 * Real.log x) = (x ^ 3)⁻¹ := by
      intro x hx
      rw [neg_mul, Real.exp_neg, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith)]
    have k1 := key 1 le_rfl
    have k2 := key 2 (by norm_num)
    have k3 := key 3 (by norm_num)
    have k4 := key 4 (by norm_num)
    rw [e _ (by norm_num)] at k1 k2 k3 k4
    norm_num at k1 k2 k3 k4
    linarith
