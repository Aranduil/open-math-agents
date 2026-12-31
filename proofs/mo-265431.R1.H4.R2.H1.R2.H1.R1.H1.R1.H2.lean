import OMAReductions.R_mo_265431_R1_H4_R2_H1_R2_H1_R1_H1_R1

-- Step mo-265431.R1.H4.R2.H1.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction mo-265431.R1.H4.R2.H1.R2.H1.R1.H1.R1
-- Credit: @PythonProgrammer77

/-!
# Angular quadrature stable under nonexpanding maps

Source https://mathoverflow.net/questions/265431, step H2 of @qtyan0721's
cyclic grid reduction. The bound below even permits different errors on
each cell. Only their arithmetic mean enters the estimate.
-/
open MeasureTheory Set Filter Topology OMA.S_mo_265431
open scoped Real ENNReal

private theorem angle_cells {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℝ → E) (hg : Continuous g) (n : ℕ) (hn : 0 < n)
    (v : ℕ → E) (b : ℕ → ℝ)
    (h : ∀ i < n, ∀ x ∈ Ioc ((i:ℝ)*(2*π/n)) (((i:ℝ)+1)*(2*π/n)),
      ‖v i - g x‖ ≤ b i) :
    ‖(n:ℝ)⁻¹ • (∑ i ∈ Finset.range n, v i) - ∫ x, g x ∂angleLaw‖ ≤
      (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, b i := by
  let d := 2*π/(n:ℝ)
  let a := fun i : ℕ => (i:ℝ)*d
  have hd : 0 < d := by unfold d; positivity
  have dn : (2*π)⁻¹ * d = (n:ℝ)⁻¹ := by
    unfold d
    rw [← mul_div_assoc, inv_mul_cancel₀ (by positivity), one_div]
  have cell (i : ℕ) (hi : i < n) :
      ‖d • v i - ∫ x in a i..a (i+1), g x‖ ≤ b i * d := by
    have inc : a (i+1) - a i = d := by simp [a,Nat.cast_succ,add_mul]
    have le : a i ≤ a (i+1) := sub_nonneg.mp (inc.symm ▸ hd.le)
    have est := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a i) (b := a (i+1)) (f := fun x => v i - g x) (C := b i) (by
        intro x hx
        rw [uIoc_of_le le] at hx
        apply h i hi x
        simpa only [a,Nat.cast_succ] using hx)
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), intervalIntegral.integral_const, inc,
      abs_of_pos hd] at est
    exact est
  have all := (norm_sum_le (Finset.range n)
    (fun i => d • v i - ∫ x in a i..a (i+1), g x)).trans
    (Finset.sum_le_sum (fun i hi => cell i (Finset.mem_range.mp hi)))
  have hn' : a n = 2 * π := mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  have hz : a 0 = 0 := by simp [a]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum,
    intervalIntegral.sum_integral_adjacent_intervals (a := a)
      (fun _ _ => hg.intervalIntegrable _ _), hz, hn', ← Finset.sum_mul] at all
  rw [angleLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
    ← dn, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left all (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq
    (by ring)

theorem OMA.solution : OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro E _ _ _ f hf ε hε
  have K := isCompact_Icc (a := (0:ℝ)) (b := 2*π)
  obtain ⟨δ, hd, uni⟩ := Metric.uniformContinuousOn_iff.mp
    ((K.prod K).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (2*π)).eventually (gt_mem_nhds hd)]
    with n hn small
  intro t ht φ hφ v r _ hv
  have lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul (by
    intro x y
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hφ x y)
  have ct : Continuous (fun x => φ (f t x)) :=
    lip.continuous.comp (hf.comp (continuous_const.prodMk continuous_id))
  refine (angle_cells _ ct n hn v (fun _ => ε+r) ?_).trans_eq ?_
  · intro i hi x hx
    let y := (i:ℝ)*(2*π/n)
    have hy := OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1_H1_R1.node_mem hi.le hn
    have hz := OMA.R_mo_265431_R1_H4_R2_H1_R2_H1_R1_H1_R1.node_mem hi hn
    rw [Nat.cast_succ] at hz
    have hx' : x ∈ Icc (0:ℝ) (2*π) := ⟨hy.1.trans hx.1.le, hx.2.trans hz.2⟩
    have dx : dist (t,y) (t,x) < δ := by
      rw [Prod.dist_eq]
      simp only [dist_self, Real.dist_eq]
      refine max_lt hd ?_
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      have hb := hx.2
      rw [add_mul, one_mul] at hb
      exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hb) small
    have e : ‖f t y - f t x‖ < ε := by
      rw [← dist_eq_norm]
      exact uni (t,y) ⟨ht,hy⟩ (t,x) ⟨ht,hx'⟩ dx
    have tri := dist_triangle (v i) (φ (f t y)) (φ (f t x))
    simp only [dist_eq_norm] at tri
    refine tri.trans ?_
    rw [add_comm ε]
    exact add_le_add (hv i hi) ((hφ _ _).trans e.le)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
