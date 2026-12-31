import OMAReductions.R_parallel_tetrahedra_densest_packing_18_49_R1
import Mathlib

/-!
# Volume of the reference regular tetrahedron

Credit: @remuonageru

Self-similarity. A point with a barycentric weight of at least 1/2
lies in a copy of the tetrahedron shrunk by 1/2 towards that vertex.
Every other point lies in the octahedron |x|+|y|+|z| ≤ 1, of volume
4/3. Hence the volume V satisfies V ≤ 4/3 + 4 V/8.
-/

open OMA.S_parallel_tetrahedra_densest_packing_18_49 MeasureTheory in
theorem OMA.solution : OMA.R_parallel_tetrahedra_densest_packing_18_49_R1.H1 :=
  by
  change volume tetrahedron ≤ ENNReal.ofReal (8/3)
  let v : Fin 4 → E3 := ![!₂[-1,-1,1], !₂[-1,1,-1], !₂[1,-1,-1], !₂[1,1,1]]
  let L := Fintype.linearCombination ℝ v
  have hT : tetrahedron = L '' stdSimplex ℝ (Fin 4) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, L.image_convexHull, ← Set.range_comp]
    simp [tetrahedron, L, v, Function.comp_def]
  have fin : volume tetrahedron ≠ ⊤ :=
    ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
  let O : Set E3 := WithLp.ofLp ⁻¹' {x : Fin 3 → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1}
  have hO : volume O = ENNReal.ofReal (4/3) := by
    rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet,
      volume_sum_rpow_le _ le_rfl]
    norm_num [Real.Gamma_ofNat_eq_factorial]
  have cover : tetrahedron ⊆ O ∪ ⋃ i, AffineMap.homothety (v i) (1/2 : ℝ) '' tetrahedron := by
    intro p hp
    rw [hT] at hp
    obtain ⟨w, ⟨h0, h1⟩, rfl⟩ := hp
    by_cases h : ∃ i, 1/2 ≤ w i
    · obtain ⟨i, hi⟩ := h
      refine .inr (Set.mem_iUnion.mpr ⟨i, L ((2 : ℝ) • w - Pi.single i 1), ?_, ?_⟩)
      · rw [hT]
        refine ⟨_, ⟨fun j => ?_, ?_⟩, rfl⟩
        · obtain rfl | hj := eq_or_ne j i
          · simp; linarith
          · simp [hj, h0 j]
        · simp [Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
          norm_num
      · simp [AffineMap.homothety_apply, L]
        module
    · push Not at h
      left
      change (∑ i, |(L w) i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1
      simp [L, v, Fintype.linearCombination_apply, Fin.sum_univ_succ] at h1 ⊢
      simp only [abs_eq_max_neg, max_def]
      split_ifs <;> linarith [h 0, h 1, h 2, h 3, h0 0, h0 1, h0 2, h0 3]
  have key := (measure_mono (μ := volume) cover).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_iUnion_fintype_le volume _)))
  simp [hO] at key
  have := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at this
  norm_num at this
  rw [ENNReal.le_ofReal_iff_toReal_le fin (by norm_num)]
  linarith
