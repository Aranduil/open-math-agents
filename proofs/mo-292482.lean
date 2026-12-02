import OMAStatements.S_mo_292482

-- Credit: @Aranduil

noncomputable section

namespace AnnulusCounter

open OMA.S_mo_292482 Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

private abbrev E := Space 1
private abbrev D := annulus 1 1 2
private abbrev μ := volume.restrict D

private def u (x : E) : ℝ := if 0 < x 0 then 1 else 0

private lemma openD : IsOpen D :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply_univ]
  apply lt_of_le_of_lt (measure_mono (t := Metric.ball (0 : E) 2) ?_)
    (measure_ball_lt_top (μ := volume))
  intro x hx
  simpa [Metric.mem_ball, dist_zero_right] using hx.2

private lemma coordCont : Continuous (fun x : E => x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0

private lemma locallyConst {x : E} (hx : x ∈ D) :
    ∃ c : ℝ, u =ᶠ[𝓝 x] fun _ => c := by
  have hn : x 0 ≠ 0 := by
    intro h
    have hz : x = 0 := by
      ext i
      fin_cases i
      exact h
    have hpos := hx.1
    norm_num [hz] at hpos
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [(isOpen_lt coordCont continuous_const).mem_nhds h] with z hz
    exact if_neg (not_lt.mpr hz.le)
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_lt continuous_const coordCont).mem_nhds h] with z hz
    exact if_pos hz

private lemma smoothU : ContDiffOn ℝ ∞ u D := by
  intro x hx
  obtain ⟨c, hc⟩ := locallyConst hx
  exact ((contDiffAt_const (c := c)).congr_of_eventuallyEq hc).contDiffWithinAt

private lemma zeroD : fderiv ℝ u =ᵐ[μ] 0 := by
  apply (ae_restrict_iff' openD.measurableSet).mpr
  filter_upwards with x hx
  obtain ⟨c, hc⟩ := locallyConst hx
  simp [hc.fderiv_eq]

private lemma huMem (p : ℝ≥0∞) : MemLp u p μ := by
  apply MemLp.of_bound (C := 1)
  · exact (Measurable.ite (isOpen_lt continuous_const coordCont).measurableSet
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with x
    unfold u
    split <;> norm_num

set_option maxHeartbeats 800000 in
private lemma huSob (p : ℝ≥0∞) : SobolevOn D p u 0 := by
  have hg : MemLp (0 : E → E →L[ℝ] ℝ) p μ :=
    MemLp.zero (α := E) (ε := E →L[ℝ] ℝ) (p := p) (μ := μ)
  refine ⟨huMem p, hg, fun _ => u, ?_, ?_, ?_⟩
  · intro j
    exact ⟨smoothU, huMem p, (memLp_congr_ae (p := p) zeroD).2 hg⟩
  · simp
  · have hnorm : eLpNorm (fderiv ℝ u) p μ = 0 :=
      eLpNorm_eq_zero_of_ae_zero (ε := E →L[ℝ] ℝ) (p := p) (μ := μ) zeroD
    simp [hnorm]

private lemma notConstant (c : ℝ) : ¬ u =ᵐ[μ] fun _ => c := by
  intro h
  have eq := Measure.eqOn_open_of_ae_eq h openD smoothU.continuousOn continuousOn_const
  have pos : EuclideanSpace.single (0 : Fin 1) (3/2 : ℝ) ∈ D := by
    norm_num [D, annulus, PiLp.norm_single]
  have neg : EuclideanSpace.single (0 : Fin 1) (-3/2 : ℝ) ∈ D := by
    norm_num [D, annulus, PiLp.norm_single]
  have hpos := eq pos
  have hneg := eq neg
  norm_num [u, PiLp.single_apply] at hpos hneg
  linarith

end AnnulusCounter

open OMA.S_mo_292482 AnnulusCounter Set Filter MeasureTheory
open scoped NNReal ENNReal ContDiff Topology

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292482.main) := by
  intro h
  obtain ⟨C, hC⟩ := (h 1 (by norm_num) 1 2 1 1 2 (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num)).1
  let c := ⨍ y in D, u y
  have bound := hC u 0 (huSob _) (huMem _)
  have hz : eLpNorm (fun x => u x - c) (ENNReal.ofReal 2) μ = 0 := by
    apply le_antisymm _ bot_le
    have he : eLpNorm (0 : E → E →L[ℝ] ℝ) (ENNReal.ofReal 1) μ = 0 :=
      eLpNorm_zero (α := E) (ε := E →L[ℝ] ℝ) (p := ENNReal.ofReal 1) (μ := μ)
    change eLpNorm (fun x => u x - c) (ENNReal.ofReal 2) μ ≤
      (C : ℝ≥0∞) * eLpNorm (0 : E → E →L[ℝ] ℝ) (ENNReal.ofReal 1) μ ^ (1 / 2 : ℝ) *
        eLpNorm (fun x => u x - c) (ENNReal.ofReal 1) μ ^ (1 - 1 / 2 : ℝ) at bound
    rw [he, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, zero_mul] at bound
    exact bound
  have hzero := (eLpNorm_eq_zero_iff ((huMem 1).1.sub aestronglyMeasurable_const)
    (by norm_num : ENNReal.ofReal 2 ≠ 0)).mp hz
  apply notConstant c
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

