import OMAStatements.S_mo_464399
import Mathlib

-- Problem: mo-464399
-- Upstream: https://mathoverflow.net/questions/464399
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_464399

open Set MeasureTheory Real Metric InnerProductSpace
open OMA.S_mo_464399

noncomputable def p (z : ℂ) : ℂ := z / 10^24 + z^2 / 10^12 + z^3 / 10^4 + z^4

noncomputable def h (z : ℂ) : ℝ := (p z).re

noncomputable def F (z : ℂ) : ℝ := max 0 (5 + h z + 1e-64 * log (max (exp (-6e64)) ‖z‖))

lemma h_harm (z : ℂ) : HarmonicAt (fun w => 5 + h w) z :=
  (harmonicAt_const 5).add (show AnalyticAt ℂ p z by unfold p; fun_prop).harmonicAt_re

lemma F_cont : Continuous F := by
  unfold F h p
  fun_prop (disch := intro; positivity)

lemma h_bound {z : ℂ} {R : ℝ} (hR : ‖z‖ ≤ R) :
    |h z| ≤ R / 10^24 + R^2 / 10^12 + R^3 / 10^4 + R^4 := by
  refine (Complex.abs_re_le_norm _).trans (norm_add₄_le.trans ?_)
  norm_num
  gcongr

lemma F_ge {z : ℂ} (hz : 1e-18 ≤ ‖z‖) : 5 + h z - 1e-46 ≤ F z := by
  refine le_trans ?_ (le_max_right _ _)
  have := (neg_inv_le_log (by norm_num : (0:ℝ) ≤ 1e-18)).trans
    (log_le_log (by norm_num) (hz.trans (le_max_right (exp (-6e64)) _)))
  norm_num at this ⊢
  linarith

lemma F_subharm : ContinuousSubharmonic F := by
  refine ⟨F_cont, fun z => ?_⟩
  have key (L : ℂ → ℝ) (R : ℝ) (hR : 0 < R)
      (hL : ∀ w ∈ ball z R, HarmonicAt L w ∧ L w ≤ log (max (exp (-6e64)) ‖w‖))
      (hz : L z = log (max (exp (-6e64)) ‖z‖)) :
      ∃ d : ℝ, 0 < d ∧ ∀ r, 0 < r → r < d → F z ≤ circleAverage F z r := by
    refine ⟨R, hR, fun r hr hrR => max_le (circleAverage_nonneg_of_nonneg fun _ _ => le_max_left _ _) ?_⟩
    have hs : closedBall z |r| ⊆ ball z R := closedBall_subset_ball (by rwa [abs_of_pos hr])
    have hg : HarmonicOnNhd (fun w => 5 + h w + 1e-64 * L w) (closedBall z |r|) := fun w hw =>
      (h_harm w).add ((hL w (hs hw)).1.const_smul (c := (1e-64:ℝ)))
    rw [← hz]
    refine hg.circleAverage_eq.ge.trans (circleAverage_mono
      (hg.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
      F_cont.continuousOn.circleIntegrable' fun w hw => le_trans ?_ (le_max_right _ _))
    have := (hL w (hs (sphere_subset_closedBall hw))).2
    gcongr
  rcases le_or_gt ‖z‖ (exp (-6e64)) with hz | hz
  · exact key (fun _ => log (exp (-6e64))) 1 one_pos
      (fun _ _ => ⟨harmonicAt_const _, log_le_log (exp_pos _) (le_max_left _ _)⟩) (by rw [max_eq_left hz])
  · refine key (fun w => log ‖w‖) ‖z‖ ((exp_pos _).trans hz) (fun w hw => ?_) (by rw [max_eq_right hz.le])
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    exact ⟨analyticAt_id.harmonicAt_log_norm hw0, log_le_log (norm_pos_iff.2 hw0) (le_max_right _ _)⟩

lemma F_count (θ : ℝ) : count (radial F θ) (5 + 1e-41) = 1 := by
  have e (r : ℝ) (hr : 0 ≤ r) : ‖circleMap 0 r θ‖ = r :=
    (norm_circleMap_zero _ _).trans (abs_of_nonneg hr)
  refine le_antisymm (iSup₂_le fun n hn => ?_) (le_iSup₂_of_le 1 ?_ Nat.cast_one.ge)
  · obtain ⟨u, hu, hm, hc⟩ := hn
    norm_cast
    by_contra! hn
    have h1 : 5 + 1e-41 ≤ F (circleMap 0 (u 1) θ) := (hc 0 (by omega)).2
    have h2 : F (circleMap 0 (u 2) θ) = 0 := (hc 1 hn).1
    have u1 := hm 1 (by omega)
    have u2 := hm 2 (by omega)
    have h12 : u 1 < u 2 := hu (show 1 < 2*n by omega) (show 2 < 2*n by omega) one_lt_two
    have hcut : 1e-18 < u 1 := by
      by_contra! hh
      have H := (le_abs_self _).trans (h_bound ((e _ u1.1).trans_le hh))
      have := log_nonpos (le_max_of_le_left (exp_pos (-6e64)).le)
        (max_le (exp_le_one_iff.2 (by norm_num)) ((e _ u1.1).trans_le (hh.trans (by norm_num))))
      refine h1.not_gt (max_lt (by norm_num) ?_)
      norm_num at H this ⊢
      linarith
    have := F_ge (z := circleMap 0 (u 2) θ) (by rw [e _ u2.1]; linarith)
    have := (abs_le.1 (h_bound ((e _ u2.1).trans_le u2.2.le))).1
    norm_num at *
    linarith
  · have hcos : 1/20 ≤ cos θ ∨ 1/20 ≤ cos (2*θ) ∨ 1/20 ≤ cos (3*θ) ∨ 1/20 ≤ cos (4*θ) := by
      by_contra! ⟨h1, h2, h3, h4⟩
      rw [show 4*θ = 2*(2*θ) by ring, cos_two_mul] at h4
      rw [cos_two_mul] at h2 h4
      rw [cos_three_mul] at h3
      have : cos θ < -3/10 := by nlinarith [sq_nonneg (cos θ^2)]
      nlinarith
    obtain ⟨r, hr, hr1, hh⟩ : ∃ r : ℝ, 1e-18 ≤ r ∧ r < 1 ∧ 1e-40 ≤ h (circleMap 0 r θ) := by
      rcases hcos with H | H | H | H <;> [use 1e-14; use 1e-10; use 1e-6; use 1e-2] <;>
        norm_num [h, p, circleMap_zero_pow, circleMap_zero_re] <;>
        linarith [neg_one_le_cos θ, neg_one_le_cos (2*θ), neg_one_le_cos (3*θ), neg_one_le_cos (4*θ)]
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
    refine ⟨fun i => i * r, (Nat.strictMono_cast.mul_const hr0).strictMonoOn _,
      fun i hi => by interval_cases i <;> simp [hr0.le, hr1], fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    have := F_ge (hr.trans_eq (e _ hr0.le).symm)
    norm_num [radial] at *
    exact ⟨by norm_num [F, h, p, max_eq_left (exp_pos _).le], by linarith⟩

lemma F_boundary_average : circleAverage F 0 1 = 5 := by
  have ha : HarmonicOnNhd (fun z => 5 + h z) (closedBall 0 |1|) := fun z _ => h_harm z
  rw [circleAverage_congr_sphere (f₂ := fun z => 5 + h z), ha.circleAverage_eq]
  · norm_num [h, p]
  intro z hz
  replace hz : ‖z‖ = 1 := by simpa using hz
  have := (abs_le.1 (h_bound hz.le)).1
  rw [F, hz, max_eq_right (exp_le_one_iff.2 (by norm_num)), log_one, mul_zero, add_zero, max_eq_right]
  norm_num at this
  linarith

lemma count_var (g : ℝ → ℝ) (level : ℝ) :
    ENNReal.ofReal level * count g level ≤ eVariationOn g (Icc 0 1) := by
  simp only [count, ENNReal.mul_iSup, iSup_le_iff]
  rintro n ⟨u, hu, hm, hc⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  let d (j : ℕ) := edist (g (u (j+1))) (g (u j))
  calc _ ≤ ∑ i ∈ Finset.range n, d (2*i) := by
        rw [mul_comm, ← nsmul_eq_mul]
        simpa using Finset.card_nsmul_le_sum (Finset.range n) (fun i => d (2*i)) _ fun i hi => by
          obtain ⟨h0, h1⟩ := hc i (Finset.mem_range.1 hi)
          simp only [d, h0, edist_dist, Real.dist_eq, sub_zero]
          exact ENNReal.ofReal_le_ofReal (h1.trans (le_abs_self _))
    _ = ∑ j ∈ (Finset.range n).image (2 * ·), d j :=
      (Finset.sum_image (mul_right_injective₀ two_ne_zero).injOn).symm
    _ ≤ ∑ j ∈ Finset.range (2*n-1), d j :=
      Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun i hi => by simp at hi ⊢; omega)
    _ ≤ _ := eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn.mono (Iic_subset_Iio.2 (by omega)))
      fun i hi => Ico_subset_Icc_self (hm i (by omega))

end OMA.Aux_mo_464399

theorem OMA.solution : type_of% @OMA.S_mo_464399.main := by
  open OMA.S_mo_464399 OMA.Aux_mo_464399 Set MeasureTheory Real in
  constructor
  · refine ⟨F, 5 + 1e-41, F_subharm, fun _ => le_max_left _ _, by norm_num, F_count, ?_⟩
    simp only [F_boundary_average, F_count, lintegral_const, one_mul, angularMeasure,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    nlinarith [pi_pos]
  · intro f level _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun _ => count_var _ _
