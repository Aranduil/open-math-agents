import OMAReductions.R_mo_60880_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Use a primitive based at the lower left corner. Its derivative
-- at 4 is estimated by Cauchy on a disk of radius 1/2, after applying
-- the maximum principle to the primitive on the rectangle.

open Complex Metric MeasureTheory Set
open scoped Topology

theorem OMA.solution : OMA.R_mo_60880_R1.H3 := by
  intro G hg B hb he
  have hcont := hg.continuous
  let F (z : ℂ) := wedgeIntegral (-I) z G
  have hder (z : ℂ) : HasDerivAt F (G z) z := by
    have hl : z ∈ ball (-I) (dist z (-I) + 1) := by simp
    exact (hg.differentiableOn.isConservativeOn).hasDerivAt_wedgeIntegral
      hg.continuous.continuousOn hl
  have hF : Differentiable ℂ F := fun z => (hder z).differentiableAt
  let M := ∫ t : ℝ in (-1:ℝ)..1, ‖G (t * I)‖
  have hm : 0 ≤ M := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _
  have left (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      ‖∫ t : ℝ in (-1:ℝ)..y, G (t * I)‖ ≤ M := by
    refine (intervalIntegral.norm_integral_le_integral_norm hy.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_)
    exact (show Continuous (fun t : ℝ => ‖G (t * I)‖) by fun_prop).intervalIntegrable _ _
  have across (x : ℝ) (hx : x ∈ Icc (0:ℝ) 5) (y : ℝ) (hy : y = -1 ∨ y = 1) :
      ‖∫ t : ℝ in (0:ℝ)..x, G (t + y * I)‖ ≤ 5 * B := by
    have bound (t : ℝ) (ht : t ∈ uIoc 0 x) : ‖G (t + y * I)‖ ≤ B := by
      rw [uIoc_of_le hx.1] at ht
      apply he
      · simpa using (show t ∈ Icc (0:ℝ) 5 from ⟨ht.1.le,ht.2.trans hx.2⟩)
      · simp; rcases hy with rfl|rfl <;> norm_num
      · simp [hy]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans ?_
    rw [sub_zero,abs_of_nonneg hx.1,mul_comm]
    exact mul_le_mul_of_nonneg_right hx.2 hb
  have hright (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
      ‖∫ t : ℝ in (-1:ℝ)..y, G (5 + t * I)‖ ≤ 2 * B := by
    have bound (t : ℝ) (ht : t ∈ uIoc (-1) y) : ‖G (5 + t * I)‖ ≤ B := by
      rw [uIoc_of_le hy.1] at ht
      apply he
      · norm_num
      · simpa using (show t ∈ Icc (-1:ℝ) 1 from ⟨ht.1.le,ht.2.trans hy.2⟩)
      · norm_num
    refine (intervalIntegral.norm_integral_le_of_norm_le_const bound).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1),mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hy.2]) hb
  let U := Ioo (0:ℝ) 5 ×ℂ Ioo (-1:ℝ) 1
  have hbound (z : ℂ) (hz : z ∈ frontier U) : ‖F z‖ ≤ M + 7 * B := by
    unfold U at hz
    rw [frontier_reProdIm, closure_Ioo (by norm_num : (0:ℝ) ≠ 5),
      closure_Ioo (by norm_num : (-1:ℝ) ≠ 1),frontier_Ioo (by norm_num : (0:ℝ) < 5),
      frontier_Ioo (by norm_num : (-1:ℝ) < 1)] at hz
    rcases hz with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have hr : F z = - wedgeIntegral z (-I) G :=
        hg.differentiableOn.isConservativeOn _ _ (subset_univ _)
      have y : z.im ∈ Icc (-1:ℝ) 1 := by
        rcases (show z.im = -1 ∨ z.im = 1 from hy) with h|h <;> norm_num [h]
      rw [hr,norm_neg,wedgeIntegral]
      refine (norm_add_le _ _).trans ?_
      simp only [neg_re,I_re,neg_zero,ofReal_zero,zero_add,neg_im,I_im,norm_smul,norm_I,one_mul]
      rw [intervalIntegral.integral_symm 0 z.re,intervalIntegral.integral_symm (-1) z.im,norm_neg,norm_neg]
      exact (add_le_add (across z.re hx z.im hy) (left _ y)).trans (by linarith)
    · unfold F
      rw [wedgeIntegral]
      refine (norm_add_le _ _).trans ?_
      simp only [neg_re,I_re,neg_zero,neg_im,I_im,norm_smul,norm_I,one_mul]
      rcases (show z.re = 0 ∨ z.re = 5 from hx) with h|h
      · rw [h,intervalIntegral.integral_same,norm_zero,zero_add,ofReal_zero]
        simp only [zero_add]
        exact (left z.im hy).trans (le_add_of_nonneg_right (by positivity))
      · have ah := across 5 (by norm_num) (-1) (Or.inl rfl)
        rw [h]
        norm_num only [ofReal_ofNat]
        exact (add_le_add ah (hright z.im hy)).trans (by linarith)
  have hm' (z : ℂ) (hz : z ∈ sphere (4:ℂ) (1/2)) : ‖F z‖ ≤ M + 7 * B := by
    apply norm_le_of_forall_mem_frontier_norm_le
      ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hF.diffContOnCl hbound
    apply subset_closure
    have hr := abs_le.mp (abs_re_le_norm (z-4))
    have hi := abs_le.mp (abs_im_le_norm (z-4))
    rw [mem_sphere,dist_eq_norm] at hz
    norm_num [hz] at hr hi
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have h := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/2)
    hF.diffContOnCl hm'
  rw [(hder 4).deriv] at h
  change _ ≤ 2 * (M + 7 * B)
  linarith
