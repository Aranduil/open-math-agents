import OMAReductions.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Average the one-dimensional product rule over unit segments.
Translation invariance cancels the endpoint terms. Nonnegativity
then gives absolute integrability of the derivative term. -/

open OMA.S_lieb_thirring_semiclassical_gamma_one_three_dimensions
open MeasureTheory Set Filter

private noncomputable def unitMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

private lemma unit_mass : unitMeasure univ = 1 := by
  simp [unitMeasure]

private instance : IsProbabilityMeasure unitMeasure := ⟨unit_mass⟩

private lemma mean_translate (v : E3) (f : E3 → ℝ)
    (hf : Integrable (fun p : E3 × ℝ => f (p.1 + p.2 • v)) (volume.prod unitMeasure)) :
    (∫ x, ∫ t, f (x + t • v) ∂unitMeasure) = ∫ x, f x := by
  rw [integral_integral_swap (f := fun x t => f (x + t • v)) hf]
  simp_rw [integral_add_right_eq_self]
  simp

private lemma integrate_segments (v : E3) (L R B : E3 → ℝ)
    (ml : Measurable L) (mr : Measurable R) (ir : Integrable R) (ib : Integrable B)
    (pos : ∀ x, 0 ≤ L x)
    (il : ∀ x, Integrable (fun t : ℝ => L (x + t • v)) unitMeasure)
    (seg : ∀ x, (∫ t, L (x + t • v) ∂unitMeasure) =
      (B (x + v) - B x) + ∫ t, R (x + t • v) ∂unitMeasure) :
    Integrable L ∧ (∫ x, L x) = ∫ x, R x := by
  have trans : Measurable (fun p : E3 × ℝ => p.1 + p.2 • v) := by fun_prop
  have rprod : Integrable (fun p : E3 × ℝ => R (p.1 + p.2 • v))
      (volume.prod unitMeasure) := by
    refine (integrable_prod_iff' (mr.comp trans).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun t => ir.comp_add_right (t • v), ?_⟩
    change Integrable (fun t : ℝ => ∫ x, ‖R (x + t • v)‖) unitMeasure
    simp_rw [show ∀ t : ℝ, (∫ x, ‖R (x + t • v)‖) = ∫ x, ‖R x‖ from
      fun t => integral_add_right_eq_self (fun x => ‖R x‖) (t • v)]
    exact integrable_const _
  have rint : Integrable (fun x => ∫ t, R (x + t • v) ∂unitMeasure) :=
    rprod.integral_prod_left
  have endpts : Integrable (fun x => B (x + v) - B x) := (ib.comp_add_right v).sub ib
  have lprod : Integrable (fun p : E3 × ℝ => L (p.1 + p.2 • v))
      (volume.prod unitMeasure) := by
    refine (integrable_prod_iff (ml.comp trans).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall il, ?_⟩
    change Integrable (fun x => ∫ t, ‖L (x + t • v)‖ ∂unitMeasure)
    simp_rw [Real.norm_of_nonneg (pos _), seg]
    exact endpts.add rint
  obtain ⟨t, ht⟩ := ((integrable_prod_iff' lprod.aestronglyMeasurable).mp lprod).1.exists
  change Integrable (fun x => L (x + t • v)) at ht
  refine ⟨by simpa using ht.comp_add_right (-(t • v)), ?_⟩
  rw [← mean_translate v L lprod]
  simp_rw [seg]
  rw [integral_add endpts rint, integral_sub (ib.comp_add_right v) ib,
      integral_add_right_eq_self, sub_self, zero_add, mean_translate v R rprod]

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_lieb_thirring_semiclassical_gamma_one_three_dimensions_R1_H1_R1.H2 := by
  intro i Y d my md hy hd hs φ hc hk hφ
  let v : E3 := EuclideanSpace.single i 1
  let D := fun x => fderiv ℝ φ x v
  let L := fun x => φ x * d x
  let R := fun x => -Y x * D x
  let B := fun x => Y x * φ x
  obtain ⟨M, hM⟩ := hy
  have cD : Continuous D := (hc.continuous_fderiv (by decide)).clm_apply continuous_const
  have kD : HasCompactSupport D :=
    (hk.fderiv ℝ).comp_left (g := fun A : E3 →L[ℝ] ℝ => A v) rfl
  have ir : Integrable R :=
    (cD.integrable_of_hasCompactSupport kD).bdd_mul my.neg.aestronglyMeasurable
      (Eventually.of_forall fun x => show ‖-Y x‖ ≤ M by simpa using hM x)
  have ib : Integrable B :=
    (hc.continuous.integrable_of_hasCompactSupport hk).bdd_mul my.aestronglyMeasurable
      (Eventually.of_forall fun x => show ‖Y x‖ ≤ M from hM x)
  have cL (x : E3) : Continuous (fun t : ℝ => L (x + t • v)) :=
    (hc.continuous.comp (by fun_prop : Continuous (fun t : ℝ => x + t • v))).mul (hs x).1
  have dy (x : E3) (t : ℝ) :
      HasDerivAt (fun s : ℝ => Y (x + s • v)) (d (x + t • v)) t := by
    have h : HasDerivAt (fun s : ℝ => Y (x + t • v + s • v)) (d (x + t • v)) (t - t) :=
      sub_self t ▸ (hs (x + t • v)).2
    simpa only [add_assoc, ← add_smul, add_sub_cancel] using h.comp_sub_const t t
  have cR (x : E3) : Continuous (fun t : ℝ => R (x + t • v)) := by
    have cY : Continuous (fun t : ℝ => Y (x + t • v)) :=
      continuous_iff_continuousAt.mpr fun t => (dy x t).continuousAt
    exact cY.neg.mul (cD.comp (by fun_prop : Continuous (fun t : ℝ => x + t • v)))
  have seg (x : E3) : (∫ t, L (x + t • v) ∂unitMeasure) =
      (B (x + v) - B x) + ∫ t, R (x + t • v) ∂unitMeasure := by
    have dl (s : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add x
    have der (s : ℝ) : HasDerivAt (fun t : ℝ => B (x + t • v))
        (L (x + s • v) - R (x + s • v)) s := by
      have h := ((hc.differentiable (by simp)) (x + s • v)).hasFDerivAt.comp_hasDerivAt s (dl s)
      rw [show L (x + s • v) - R (x + s • v) =
        d (x + s • v) * φ (x + s • v) + Y (x + s • v) * D (x + s • v) by
          unfold L R
          ring]
      exact (dy x s).mul h
    have il := (cL x).intervalIntegrable (μ := volume) 0 1
    have jr := (cR x).intervalIntegrable (μ := volume) 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => der t) (il.sub jr)
    rw [intervalIntegral.integral_sub il jr, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, add_zero] at h
    exact sub_eq_iff_eq_add.mp h
  obtain ⟨il, heq⟩ := integrate_segments v L R B (hc.continuous.measurable.mul md)
    (my.neg.mul cD.measurable) ir ib (fun x => mul_nonneg (hφ x) (hd x))
    (fun x => (cL x).integrableOn_Ioc) seg
  exact ⟨il, ir, heq⟩
