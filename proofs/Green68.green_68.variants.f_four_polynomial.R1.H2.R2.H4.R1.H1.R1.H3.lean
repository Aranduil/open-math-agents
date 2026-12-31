import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1

-- Credit: @sashaMSU
-- Along the segment from w to v, replace each initial score by its positive
-- part. The ordinary fourth power then majorizes the clipped fourth power,
-- with equality at zero, so only a polynomial needs to be differentiated.

open Finset Filter Topology in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2_H4_R1_H1_R1.H3 := by
  classical
  intro α β R A c μ hμ hR
  let S := Set.Icc (0 : α → ℝ) 1 ∩ {w | ∑ h ∈ R, w h = μ}
  have compact : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have ne : S.Nonempty := by
    refine ⟨fun _ => μ / R.card, ⟨fun i => div_nonneg hμ (by positivity), fun i => ?_⟩, ?_⟩
    · exact div_le_one_of_le₀ hR (by positivity)
    · change ∑ _ ∈ R, μ / (R.card : ℝ) = μ
      rw [sum_const, nsmul_eq_mul]
      by_cases h : (R.card : ℝ) = 0
      · rw [h, zero_mul]; linarith
      · exact mul_div_cancel₀ _ h
  let L (w : α → ℝ) (x : β) := ∑ h ∈ R, w h * c h x
  let F (w : α → ℝ) := ∑ x ∈ A, (max 0 (L w x))^4
  have hc : Continuous F := by unfold F L; fun_prop
  obtain ⟨w,⟨⟨hw,hw'⟩,hs⟩,hm⟩ := compact.exists_isMinOn ne hc.continuousOn
  change ∑ h ∈ R, w h = μ at hs
  refine ⟨w, fun h _ => ⟨hw h,hw' h⟩,hs,?_⟩
  intro v hv hv'
  let z x := max 0 (L w x)
  let P (t : ℝ) := ∑ x ∈ A, (z x + t*(L v x - z x))^4
  have low (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : P 0 ≤ P t := by
    let u h := if h ∈ R then (1-t)*w h + t*v h else 0
    have hu (h) (hh : h ∈ R) : u h = (1-t)*w h + t*v h := if_pos hh
    have box (h) : 0 ≤ u h ∧ u h ≤ 1 := by
      by_cases hh : h ∈ R
      · rw [hu h hh]
        have h₀ : 0 ≤ w h := hw h
        have h₁ : w h ≤ 1 := hw' h
        obtain ⟨h₂,h₃⟩ := hv h hh
        constructor <;> nlinarith
      · simp [u,hh]
    have mem : u ∈ S := by
      refine ⟨⟨fun h => (box h).1,fun h => (box h).2⟩,?_⟩
      change ∑ h ∈ R, u h = μ
      rw [sum_congr rfl hu, sum_add_distrib, ← mul_sum, ← mul_sum, hs, hv']
      ring
    have h0 : P 0 = F w := by simp [P,F,z]
    rw [h0]
    apply (hm mem).trans
    apply sum_le_sum
    intro x _
    have lu : L u x = (1-t)*L w x + t*L v x := by
      unfold L
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro h hh
      rw [hu h hh]
      ring
    change (max 0 (L u x))^4 ≤ (z x + t*(L v x - z x))^4
    rcases le_total (L u x) 0 with l | l
    · rw [max_eq_left l, zero_pow (by decide : 4 ≠ 0)]
      exact (show Even 4 by decide).pow_nonneg _
    · rw [max_eq_right l]
      apply pow_le_pow_left₀ l _ 4
      have hz : L w x ≤ z x := le_max_right _ _
      nlinarith
  have hd : HasDerivAt P (∑ x ∈ A, 4*z x^3*(L v x - z x)) 0 := by
    unfold P
    apply HasDerivAt.fun_sum
    intro x _
    simpa [Pi.pow_def] using! ((((hasDerivAt_id' (0 : ℝ)).mul_const (L v x - z x)).const_add (z x)).pow 4)
  have h : 0 ≤ ∑ x ∈ A, 4*z x^3*(L v x - z x) := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (low t ht.1 ht.2))
  have eq : (∑ x ∈ A, 4*z x^3*(L v x - z x)) =
      4*((∑ h ∈ R, v h * (∑ x ∈ A, z x^3*c h x)) - F w) := by
    simp_rw [mul_sum]
    rw [sum_comm (s := R) (t := A)]
    unfold F
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    change 4*z x^3*(L v x - z x) = 4*((∑ h ∈ R, v h * (z x^3*c h x)) - z x^4)
    have e : (∑ h ∈ R, v h * (z x^3*c h x)) = z x^3*L v x := by
      unfold L
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e]
    ring
  change F w ≤ ∑ h ∈ R, v h * (∑ x ∈ A, z x^3*c h x)
  linarith only [h,eq]
