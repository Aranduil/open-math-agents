import OMAStatements.S_mo_378388
import Mathlib

/-! A counterexample to a weighted bound for the Hilbert transform, as in the previous proof: the indicator of an interval, whose transform is at
least a constant over x. New here: with the interval [0, 1], the value 1/x is a constant lower bound of the integrand on the whole interval, so
the transform is at least 1/(π x) with no other estimate, and the contradiction is `not_integrableOn_Ioi_inv`. -/

open MeasureTheory Set Filter Real

theorem OMA.solution : type_of% @OMA.S_mo_378388.main := by
  intro δ d
  refine ⟨(Icc 0 1).indicator 1, ((Continuous.rpow_const (p := δ) (f := (1 + · ^ 2)) (by fun_prop) (by grind)).integrableOn_Icc.integrable_indicator (measurableSet_Icc (a := 0) (b := 1))).congr (.of_forall fun x ↦ by simp [indicator]), fun h ↦ not_integrableOn_Ioi_inv ((h.const_mul (π ^ 2)).integrableOn.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun x (z : 1 < x) ↦ ?_))⟩
  have l := setIntegral_ge_of_const_le (s := Icc 0 1) (μ := volume) (f := fun t ↦ (x - t)⁻¹) (c := x⁻¹) measurableSet_Icc (by simp) fun t h ↦ by gcongr <;> grind (ContinuousOn.inv₀ (by fun_prop) (by grind)).integrableOn_Icc
  rw [OMA.S_mo_378388.hilbertTransform, (EventuallyEq.tendsto (eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.2 z)) fun e h ↦ ?_)).limUnder_eq (x := ∫ t in Icc 0 1, (x - t)⁻¹), norm_of_nonneg (by positivity)]
  · grw [← rpow_le_rpow_of_exponent_le (by nlinarith) d, ← sqrt_eq_rpow, ← le_sqrt_of_sq_le (by simp : x ^ 2 ≤ _), ← l]
    simp [field]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_indicator measurableSet_Icc] <;> simp [indicator, ite_div]
  grind
