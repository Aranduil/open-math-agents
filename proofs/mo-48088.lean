import OMAStatements.S_mo_48088
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_48088.main := by
  intro X _ T μ _ hT hμ hS
  obtain ⟨S, hSm, hS0, hS1⟩ := hS
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨μ.map (fun x => (x, x)), Measure.isProbabilityMeasure_map hd.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map (hT.prodMap hT) hd]
    have : (Prod.map T T ∘ fun x : X => (x, x)) = (fun x => (x, x)) ∘ T := rfl
    rw [this, ← Measure.map_map hd hT, hμ]
  · rw [← Measure.map_prod_map μ μ hT hT, hμ]
  · intro h
    have h1 := congrArg (fun m : Measure (X × X) => m (S ×ˢ S)) h
    rw [Measure.map_apply hd (hSm.prod hSm), Measure.prod_prod] at h1
    have : (fun x : X => (x, x)) ⁻¹' (S ×ˢ S) = S := by ext x; simp
    rw [this] at h1
    have hne : μ S ≠ ⊤ := measure_ne_top μ S
    have : μ S * μ S < 1 * μ S := ENNReal.mul_lt_mul_left hS0.ne' hne hS1
    rw [one_mul, ← h1] at this
    exact lt_irrefl _ this
