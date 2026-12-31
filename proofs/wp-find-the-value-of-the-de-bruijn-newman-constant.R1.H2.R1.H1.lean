import OMAReductions.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R1
import Mathlib

-- Step wp-find-the-value-of-the-de-bruijn-newman-constant.R1.H2.R1.H1
-- Credit: @benfavre
-- Paired Dirichlet eta holomorphicity adapted from proofs/mo-142629.lean (Apache-2.0)
-- and functional-equation zero exclusion adapted from
-- proofs/DensityHypothesis.density_hypothesis_zeta_zeros.R1.H1.R1.H1.lean (Apache-2.0).
-- The identity theorem is applied on the convex set {0 < re, re - im < 1}, which avoids 1.

namespace OMA.Proof_deBruijnNewman_R1_H2_R1_H1

open Filter Topology Complex

private noncomputable def pair (w : ℂ) (k : ℕ) : ℂ :=
  ((2 * k + 1 : ℝ) : ℂ) ^ (-w) - ((2 * k + 1 + 1 : ℝ) : ℂ) ^ (-w)

private noncomputable def F (w : ℂ) : ℂ := ∑' k, pair w k

private lemma pair_bound (w : ℂ) (hw : 0 ≤ w.re) (k : ℕ) :
    ‖pair w k‖ ≤ ‖w‖ * (2 * k + 1 : ℝ) ^ (-(w.re + 1)) := by
  have ha : (0 : ℝ) < 2 * k + 1 := by positivity
  rw [pair, norm_sub_rev]
  simpa using norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => (t : ℂ) ^ (-w)) (a := (2 * k + 1 : ℝ)) (b := 2 * k + 1 + 1)
    (C := ‖w‖ * (2 * k + 1 : ℝ) ^ (-(w.re + 1)))
    (fun t ht => ((hasStrictDerivAt_cpow_const (c := -w)
      (ofReal_mem_slitPlane.2 (ha.trans_le ht.1))).hasDerivAt.comp_ofReal).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (ha.trans_le ht.1),
        show (-w - 1).re = -(w.re + 1) by simp; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith))
        (norm_nonneg w))
    _ (Set.right_mem_Icc.2 (by linarith))

private lemma summable_bound (σ R : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => R * (2 * k + 1 : ℝ) ^ (-(σ + 1))) := by
  have h := (Real.summable_nat_rpow.2 (show -(σ + 1) < -1 by linarith)).comp_injective
    (i := fun k => 2 * k + 1) fun a b h => by simpa using h
  simpa [Function.comp_def] using h.mul_left R

private lemma F_diff : DifferentiableOn ℂ F {z | 0 < z.re} := by
  intro w (hw : 0 < w.re)
  have hUo : IsOpen ({z : ℂ | w.re / 2 < z.re} ∩ {z : ℂ | ‖z‖ < ‖w‖ + 1}) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hd : DifferentiableOn ℂ F ({z : ℂ | w.re / 2 < z.re} ∩ {z : ℂ | ‖z‖ < ‖w‖ + 1}) := by
    refine differentiableOn_tsum_of_summable_norm (summable_bound (w.re / 2) (‖w‖ + 1)
      (half_pos hw)) (fun k => ?_) hUo fun k z hz => ?_
    · have h : ∀ a : ℝ, 0 < a → Differentiable ℂ fun w : ℂ => (a : ℂ) ^ (-w) := fun a ha =>
        differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.2 ha.ne'))
      exact ((h _ (by positivity)).sub (h _ (by positivity))).differentiableOn
    · have h1 : w.re / 2 < z.re := hz.1
      have h2 : (1 : ℝ) ≤ 2 * k + 1 := le_add_of_nonneg_left (by positivity)
      exact (pair_bound z (by linarith) k).trans (mul_le_mul hz.2.le
        (Real.rpow_le_rpow_of_exponent_le h2 (by linarith)) (by positivity) (by positivity))
  exact (hd.differentiableAt
    (hUo.mem_nhds ⟨half_lt_self hw, lt_add_one ‖w‖⟩)).differentiableWithinAt

private lemma F_eq_of_one_lt {w : ℂ} (hw : 1 < w.re) :
    F w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  set z : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ w with hz
  have hzs : Summable z := by
    simpa [hz] using (summable_nat_add_iff 1).2 (summable_one_div_nat_cpow.2 hw)
  have he : Summable fun k => z (2 * k) := hzs.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k => z (2 * k + 1) := hzs.comp_injective fun a b h => by simpa using h
  have hodd : ∑' k, z (2 * k + 1) = (2 : ℂ) ^ (-w) * ∑' n, z n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h := natCast_mul_natCast_cpow 2 (k + 1) w
    push_cast [hz] at h ⊢
    rw [cpow_neg, ← one_div, one_div_mul_one_div, ← h]
    ring_nf
  have hF : F w = ∑' k, z (2 * k) - ∑' k, z (2 * k + 1) := by
    refine (tsum_congr fun k => ?_).trans (he.tsum_sub ho)
    simp [pair, hz, cpow_neg]
  have h := tsum_even_add_odd he ho
  rw [show riemannZeta w = ∑' n, z n from zeta_eq_tsum_one_div_nat_add_one_cpow hw,
    sub_eq_add_neg (1 : ℂ) w, cpow_add _ _ two_ne_zero, cpow_one]
  linear_combination hF + h - 2 * hodd

private lemma riemannZeta_ofReal_ne_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta x ≠ 0 := by
  intro hz
  have hSo : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re - z.im < 1}) :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt (continuous_re.sub continuous_im) continuous_const)
  have hF : F x = (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta x := by
    refine ((F_diff.mono Set.inter_subset_left).analyticOnNhd hSo).eqOn_of_preconnected_of_eventuallyEq
      (g := fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) (z₀ := ⟨2, 2⟩)
      (DifferentiableOn.analyticOnNhd (fun z hz => ?_) hSo)
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_lt (reLm - imLm).isLinear 1)).isPreconnected
      (by norm_num) ?_ (by simpa using ⟨hx0, hx1⟩)
    · have : z ≠ 1 := by rintro rfl; norm_num at hz
      exact (((differentiableAt_const _).sub (((differentiableAt_const _).sub
        differentiableAt_id).const_cpow (Or.inl two_ne_zero))).mul
        (differentiableAt_riemannZeta this)).differentiableWithinAt
    · have : {z : ℂ | 1 < z.re} ∈ 𝓝 (⟨2, 2⟩ : ℂ) :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
      exact eventually_of_mem this fun z hz => F_eq_of_one_lt hz
  rw [hz, mul_zero] at hF
  have h : ∀ k, 0 < (pair x k).re := fun k => by
    have h1 : (0 : ℝ) < 2 * k + 1 := by positivity
    rw [pair, ← ofReal_neg, ← ofReal_cpow h1.le, ← ofReal_cpow (add_pos h1 one_pos).le,
      ← ofReal_sub, ofReal_re]
    exact sub_pos.2 (Real.rpow_lt_rpow_of_neg h1 (lt_add_one _) (neg_neg_of_pos hx0))
  have hsum : Summable (pair x) :=
    .of_norm_bounded (summable_bound x ‖(x : ℂ)‖ hx0) (pair_bound x hx0.le)
  have := (reCLM.summable hsum).tsum_pos (fun k => (h k).le) 0 (h 0)
  rw [← reCLM.map_tsum hsum, show ∑' k, pair x k = 0 from hF, map_zero] at this
  exact lt_irrefl _ this

end OMA.Proof_deBruijnNewman_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R1.H1 := by
  intro s _ hout hs0 htriv hs1
  have hs_ne0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hs0
  have hs_lt : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hs0
  have hs_pos : 0 < s.re := by
    by_contra! hle
    refine riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simpa using hle) ?_
    rw [riemannZeta_def_of_ne_zero hs_ne0, div_eq_zero_iff] at hs0
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.2 hs1.symm), completedRiemannZeta_one_sub,
      hs0.resolve_right fun h => ?_, zero_div]
    obtain ⟨_ | k, hn⟩ := Complex.Gammaℝ_eq_zero_iff.1 h
    · exact hs_ne0 (by simpa using hn)
    · exact htriv ⟨k, by rw [hn]; push_cast; ring⟩
  rcases hout with h | h | h
  · rw [← show (s.re : ℂ) = s from Complex.ext rfl h.symm] at hs0
    exact OMA.Proof_deBruijnNewman_R1_H2_R1_H1.riemannZeta_ofReal_ne_zero hs_pos hs_lt hs0
  all_goals linarith
