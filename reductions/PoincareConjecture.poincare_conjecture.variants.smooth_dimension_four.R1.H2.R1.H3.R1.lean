-- Reduction of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H2.R1.H3
-- (Smooth 4D Poincare Conjecture core: existence of a smooth immersion M -> S^4):
-- (1) Unconditional smooth-atlas transport across any homeomorphism h : M ~=t S^4 onto the fixed
--     topological model S4 := {x : EuclideanSpace R (Fin 5) // ||x|| = 1}, producing a smooth
--     diffeomorphism M ~=m S4 and eliminating arbitrary types M, topologies, and homeomorphisms h;
-- (2) Unconditional closure of all smooth structures on S4 for which the canonical map
--     iota : S4 -> Metric.sphere 0 1 is already a smooth immersion (including the standard structure);
-- (3) Cerf-Milnor decomposition of remaining exotic smooth structures on S4 by whether iota is
--     smooth on the punctured sphere S4 \ {e_0} (twisted spheres vs exotic punctured R^4).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1_H3_R1

open Set Function Topology
open scoped Manifold ContDiff

section AtlasTransport

private abbrev UnitS4 : Type := {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1}

private abbrev StdS4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

private def unitS4ToStd : UnitS4 → StdS4 :=
  fun x => ⟨x.1, by simpa [Metric.mem_sphere, dist_zero_right] using x.2⟩

private def stdToUnitS4 : StdS4 → UnitS4 :=
  fun x => ⟨x.1, by have h := x.2; simp only [Metric.mem_sphere, dist_zero_right] at h; exact h⟩

private def stdEquivUnitS4 : StdS4 ≃ₜ UnitS4 where
  toFun := stdToUnitS4
  invFun := unitS4ToStd
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private noncomputable abbrev transportChartedSpace {H M N : Type*}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] (e : M ≃ₜ N) : ChartedSpace H N where
  atlas := (fun c : OpenPartialHomeomorph M H => e.symm.toOpenPartialHomeomorph.trans c) '' atlas H M
  chartAt y := e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))
  mem_chart_source y := by
    simp [mem_chart_source]
  chart_mem_atlas y := ⟨chartAt H (e.symm y), chart_mem_atlas H (e.symm y), rfl⟩

private lemma transport_symm_trans {H M N : Type*}
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (c₁ c₂ : OpenPartialHomeomorph M H) :
    (e.symm.toOpenPartialHomeomorph.trans c₁).symm.trans (e.symm.toOpenPartialHomeomorph.trans c₂) =
      c₁.symm.trans c₂ := by
  ext x
  · simp
  · simp
  · simp

private lemma transport_isManifold {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (e : M ≃ₜ N) :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N := transportChartedSpace e
    IsManifold (𝓡 4) ∞ N := by
  intro _
  refine { compatible := ?_ }
  rintro f₁ f₂ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  rw [transport_symm_trans e c₁ c₂]
  exact StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 4)) hc₁ hc₂

private lemma transport_homeo_contMDiff {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (e : M ≃ₜ N) :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N := transportChartedSpace e
    ContMDiff (𝓡 4) (𝓡 4) ∞ (e : M → N) := by
  intro _ x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  have hchart_on : ∀ z ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) x).target,
      (extChartAt (𝓡 4) (e x) ∘ e ∘ (extChartAt (𝓡 4) x).symm) z = z := by
    intro z hz
    change (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm (e x)))
      (e.symm (e ((chartAt (EuclideanSpace ℝ (Fin 4)) x).symm z))) = z
    rw [e.symm_apply_apply, e.symm_apply_apply, (chartAt (EuclideanSpace ℝ (Fin 4)) x).right_inv hz]
  have hx_mem : extChartAt (𝓡 4) x x ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) x).target :=
    (chartAt (EuclideanSpace ℝ (Fin 4)) x).map_source (mem_chart_source _ _)
  have hcd_target : ContDiffWithinAt ℝ ∞ (extChartAt (𝓡 4) (e x) ∘ e ∘ (extChartAt (𝓡 4) x).symm)
      ((chartAt (EuclideanSpace ℝ (Fin 4)) x).target) (extChartAt (𝓡 4) x x) :=
    contDiffWithinAt_id.congr hchart_on (hchart_on _ hx_mem)
  have hopen : IsOpen (chartAt (EuclideanSpace ℝ (Fin 4)) x).target :=
    (chartAt (EuclideanSpace ℝ (Fin 4)) x).open_target
  exact hcd_target.mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds hx_mem))

private lemma transport_symm_contMDiff {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (e : M ≃ₜ N) :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N := transportChartedSpace e
    ContMDiff (𝓡 4) (𝓡 4) ∞ (e.symm : N → M) := by
  intro _ y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have hchart_on : ∀ z ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).target,
      (extChartAt (𝓡 4) (e.symm y) ∘ e.symm ∘ (extChartAt (𝓡 4) y).symm) z = z := by
    intro z hz
    change (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y))
      (e.symm (e ((chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).symm z))) = z
    rw [e.symm_apply_apply, (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).right_inv hz]
  have hy_mem : extChartAt (𝓡 4) y y ∈ (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).target := by
    change (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)) (e.symm y) ∈
      (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).target
    exact (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).map_source (mem_chart_source _ _)
  have hcd_target : ContDiffWithinAt ℝ ∞ (extChartAt (𝓡 4) (e.symm y) ∘ e.symm ∘ (extChartAt (𝓡 4) y).symm)
      ((chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).target) (extChartAt (𝓡 4) y y) :=
    contDiffWithinAt_id.congr hchart_on (hchart_on _ hy_mem)
  have hopen : IsOpen (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).target :=
    (chartAt (EuclideanSpace ℝ (Fin 4)) (e.symm y)).open_target
  exact hcd_target.mono_of_mem_nhdsWithin (nhdsWithin_le_nhds (hopen.mem_nhds hy_mem))

private lemma transport_homeo_mfderiv_injective {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (e : M ≃ₜ N) (x : M) :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N := transportChartedSpace e
    Injective (mfderiv (𝓡 4) (𝓡 4) (e : M → N) x) := by
  intro _
  let _ : IsManifold (𝓡 4) ∞ N := transport_isManifold e
  have he_diff : MDifferentiableAt (𝓡 4) (𝓡 4) (e : M → N) x :=
    (transport_homeo_contMDiff e x).mdifferentiableAt (by simp)
  have hes_diff : MDifferentiableAt (𝓡 4) (𝓡 4) (e.symm : N → M) (e x) :=
    (transport_symm_contMDiff e (e x)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x hes_diff he_diff
  have hid : (e.symm ∘ e : M → M) = id := funext fun z => e.symm_apply_apply z
  rw [hid, mfderiv_id] at hcomp
  intro v₁ v₂ hv
  have h1 := congrArg (mfderiv (𝓡 4) (𝓡 4) (e.symm : N → M) (e x)) hv
  have h2 : ∀ v : TangentSpace (𝓡 4) x,
      (mfderiv (𝓡 4) (𝓡 4) (e.symm : N → M) (e x)) (mfderiv (𝓡 4) (𝓡 4) (e : M → N) x v) = v := by
    intro v
    exact congrArg (fun L => L v) hcomp.symm
  rw [h2 v₁, h2 v₂] at h1
  exact h1

end AtlasTransport

def H1 : Prop :=
  ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 4)) {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1}]
    [IsManifold (𝓡 4) ∞ {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1}],
    let ι : {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1} →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
      fun x => ⟨x.1, by simpa [Metric.mem_sphere, dist_zero_right] using x.2⟩
    ¬ (ContMDiff (𝓡 4) (𝓡 4) ∞ ι ∧
        ∀ x, Injective (mfderiv (𝓡 4) (𝓡 4) ι x)) →
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ ι {x | x.1 ≠ EuclideanSpace.single 0 1} →
    ∃ f : {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1} →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      ContMDiff (𝓡 4) (𝓡 4) ∞ f ∧ ∀ x, Injective (mfderiv (𝓡 4) (𝓡 4) f x)

def H2 : Prop :=
  ∀ [ChartedSpace (EuclideanSpace ℝ (Fin 4)) {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1}]
    [IsManifold (𝓡 4) ∞ {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1}],
    let ι : {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1} →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
      fun x => ⟨x.1, by simpa [Metric.mem_sphere, dist_zero_right] using x.2⟩
    ¬ (ContMDiff (𝓡 4) (𝓡 4) ∞ ι ∧
        ∀ x, Injective (mfderiv (𝓡 4) (𝓡 4) ι x)) →
    ¬ ContMDiffOn (𝓡 4) (𝓡 4) ∞ ι {x | x.1 ≠ EuclideanSpace.single 0 1} →
    ∃ f : {x : EuclideanSpace ℝ (Fin 5) // ‖x‖ = 1} →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      ContMDiff (𝓡 4) (𝓡 4) ∞ f ∧ ∀ x, Injective (mfderiv (𝓡 4) (𝓡 4) f x)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1.H3 := by
  intro h1 h2 M _ _ _ _ _ _ h
  let e : M ≃ₜ UnitS4 := h.trans stdEquivUnitS4
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) UnitS4 := transportChartedSpace e
  let _ : IsManifold (𝓡 4) ∞ UnitS4 := transport_isManifold e
  have hex_g : ∃ g : UnitS4 → StdS4, ContMDiff (𝓡 4) (𝓡 4) ∞ g ∧
      ∀ y, Injective (mfderiv (𝓡 4) (𝓡 4) g y) := by
    by_cases hstd : ContMDiff (𝓡 4) (𝓡 4) ∞ unitS4ToStd ∧
        ∀ y, Injective (mfderiv (𝓡 4) (𝓡 4) unitS4ToStd y)
    · exact ⟨unitS4ToStd, hstd.1, hstd.2⟩
    · by_cases hpunc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ unitS4ToStd {x | x.1 ≠ EuclideanSpace.single 0 1}
      · exact h1 hstd hpunc
      · exact h2 hstd hpunc
  obtain ⟨g, hg_sm, hg_inj⟩ := hex_g
  refine ⟨g ∘ e, hg_sm.comp (transport_homeo_contMDiff e), fun x => ?_⟩
  have hg_diff : MDifferentiableAt (𝓡 4) (𝓡 4) g (e x) := (hg_sm (e x)).mdifferentiableAt (by simp)
  have he_diff : MDifferentiableAt (𝓡 4) (𝓡 4) (e : M → UnitS4) x :=
    (transport_homeo_contMDiff e x).mdifferentiableAt (by simp)
  rw [mfderiv_comp x hg_diff he_diff]
  exact (hg_inj (e x)).comp (transport_homeo_mfderiv_injective e x)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H2_R1_H3_R1
