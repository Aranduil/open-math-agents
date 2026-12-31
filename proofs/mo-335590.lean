import OMAStatements.S_mo_335590

-- Problem: extension of a delta-subharmonic function (MathOverflow 335590)
-- Credit: @yhay81
-- Counterexample (from the comments, taken in dimension m = 1): B = ball 0 1, F = {0},
-- u = 0, s(x) = |x_1|. Then v = -|x_1| is affine near every point of B \ F, hence subharmonic
-- there, but its average over a ball centered at 0 is negative while v(0) = 0.

namespace OMA.P335590

open MeasureTheory Metric OMA.S_mo_335590

abbrev E := EuclideanSpace ℝ (Fin 1)

theorem dist_E (y z : E) : dist y z = |y 0 - z 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

theorem coord_cont : Continuous (fun y : E => y 0) := by fun_prop

theorem refl_mem (x y : E) (r : ℝ) : (2 • x - y) ∈ closedBall x r ↔ y ∈ closedBall x r := by
  rw [mem_closedBall, mem_closedBall, dist_E, dist_E]
  have : (2 • x - y) 0 = 2 * x 0 - y 0 := by simp
  rw [this, abs_sub_comm (y 0)]
  rw [show 2*x 0-y 0-x 0=x 0-y 0 by ring]

theorem vol_pos (x : E) {r : ℝ} (hr : 0 < r) : 0 < volume.real (closedBall x r) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne

theorem int_zero (x : E) (r : ℝ) :
    ∫ y, (closedBall x r).indicator (fun y : E => y 0 - x 0) y = 0 := by
  set g := (closedBall x r).indicator (fun y : E => y 0 - x 0) with hg
  have h : ∀ y, g (2 • x - y) = - g y := by
    intro y
    rw [hg]
    by_cases hm : y ∈ closedBall x r
    · rw [Set.indicator_of_mem ((refl_mem x y r).2 hm), Set.indicator_of_mem hm]
      simp
      ring
    · rw [Set.indicator_of_notMem (fun h => hm ((refl_mem x y r).1 h)),
        Set.indicator_of_notMem hm, neg_zero]
  have := integral_sub_left_eq_self g (volume : Measure E) (2 • x)
  simp_rw [h, integral_neg] at this
  linarith

theorem int_coord (x : E) (r : ℝ) :
    ∫ y in closedBall x r, y 0 = volume.real (closedBall x r) * x 0 := by
  have h := int_zero x r
  rw [integral_indicator measurableSet_closedBall] at h
  have hi : IntegrableOn (fun y : E => y 0) (closedBall x r) :=
    coord_cont.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  rw [integral_sub hi (integrableOn_const (measure_closedBall_lt_top.ne)), setIntegral_const] at h
  rw [sub_eq_zero] at h
  rw [h, smul_eq_mul]

theorem avg_coord (x : E) {r : ℝ} (hr : 0 < r) : ⨍ y in closedBall x r, y 0 = x 0 := by
  rw [setAverage_eq, int_coord, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (vol_pos x hr).ne',
    one_mul]

theorem abs_cont : Continuous (fun y : E => |y 0|) := continuous_abs.comp coord_cont

theorem hu : SubharmonicOn (fun _ : E => (0 : ℝ)) (ball 0 1) :=
  ⟨continuous_const.upperSemicontinuous.upperSemicontinuousOn _,
    fun x r _ _ => ⟨integrableOn_zero, by simp⟩⟩

theorem hs : SubharmonicOn (fun y : E => |y 0|) (ball 0 1) := by
  refine ⟨abs_cont.upperSemicontinuous.upperSemicontinuousOn _, fun x r hr _ => ⟨?_, ?_⟩⟩
  · exact abs_cont.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  · have e := avg_coord x hr
    rw [setAverage_eq, smul_eq_mul] at e
    have hab := abs_integral_le_integral_abs (f := fun y : E => y 0)
      (μ := volume.restrict (closedBall x r))
    show |x 0| ≤ _
    rw [setAverage_eq, smul_eq_mul]
    rw [← e, abs_mul, abs_of_pos (inv_pos.2 (vol_pos x hr))]
    exact mul_le_mul_of_nonneg_left hab (inv_pos.2 (vol_pos x hr)).le

theorem hv : SubharmonicOn (fun y : E => 0 - |y 0|) (ball 0 1 \ {0}) := by
  have hc : Continuous (fun y : E => 0 - |y 0|) := continuous_const.sub abs_cont
  refine ⟨hc.upperSemicontinuous.upperSemicontinuousOn _, fun x r hr hsub => ⟨?_, ?_⟩⟩
  · exact hc.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  · have h0 : (0 : E) ∉ closedBall x r := fun h => (hsub h).2 rfl
    rw [mem_closedBall,dist_E] at h0
    simp only [PiLp.zero_apply,zero_sub,abs_neg,not_le] at h0
    let c : ℝ := if x 0 ≤ 0 then 1 else -1
    have aff (y : E) (hy : y ∈ closedBall x r) : 0 - |y 0| = c * y 0 := by
      rw [mem_closedBall,dist_E,abs_le] at hy
      dsimp [c]
      split
      · rw [abs_of_nonpos (by assumption)] at h0
        rw [abs_of_nonpos (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith)] at h0
        rw [abs_of_nonneg (by linarith)]
        ring
    dsimp only
    rw [aff x (mem_closedBall_self hr.le), setAverage_eq, smul_eq_mul,
      setIntegral_congr_fun measurableSet_closedBall aff, integral_const_mul,int_coord,
      mul_left_comm,inv_mul_cancel_left₀ (vol_pos x hr).ne']

theorem int_pos : 0 < ∫ y in closedBall (0 : E) (1 / 2), |y 0| := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun y => abs_nonneg _)
    (abs_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
  apply lt_of_lt_of_le (measure_closedBall_pos volume (0:E) (by norm_num : (0:ℝ)<1/2))
  apply measure_mono_ae
  filter_upwards [volume.ae_ne (0:E)] with y hy
  intro h
  refine ⟨?_,h⟩
  have hn := dist_ne_zero.mpr hy
  rw [dist_E] at hn
  simpa using hn

end OMA.P335590

open MeasureTheory Metric OMA.S_mo_335590 OMA.P335590 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335590.main) := by
  intro h
  have key := h 1 0 1 (fun _ => 0) (fun y => |y 0|) {0} one_pos hu hs isClosed_singleton
    (Set.singleton_subset_iff.2 (subset_closure (mem_ball_self one_pos)))
    (interior_singleton _) hv
  have h2 := (key.2 0 (1 / 2) (by norm_num) (closedBall_subset_ball (by norm_num))).2
  rw [setAverage_eq, smul_eq_mul] at h2
  simp only [PiLp.zero_apply, abs_zero, sub_zero, zero_sub, integral_neg] at h2
  have := mul_pos (inv_pos.2 (vol_pos (0 : E) (by norm_num : (0 : ℝ) < 1 / 2))) int_pos
  linarith

