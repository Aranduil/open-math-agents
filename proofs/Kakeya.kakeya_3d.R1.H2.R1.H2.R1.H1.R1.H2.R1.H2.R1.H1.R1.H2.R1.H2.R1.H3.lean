import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Narrow-Step Rescaling for 3D Kakeya (`Kakeya.kakeya_3d...H3`)

Author: Xavier Butler (with AI research assistance).

Proves `OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3`, the
narrow-angle rescaling step at scale `δ^σ` (`0 < σ < 1`) in the 3D Kakeya reduction tree:
assuming the unrestricted sticky estimate `Q ε` holds with loss `δ^ε`, any family whose
directions through each point have diameter at most `2 δ^σ` satisfies `Q ε₁` for every
`ε₁ > (1 - σ) * ε`.

## Proof Outline
1. Choose a dyadic level `j₀` with `r₀ := (1/2)^j₀ ∈ (δ^σ / 2, δ^σ]` and transverse scale
   `s := 64 * r₀`, partitioning `V` into fibers `F k` of the given tree `c j₀`.
2. Bound each single tube volume `volume (Y v) ≤ cTube * δ²` via a `δ`-net of the segment
   and `Measure.addHaar_closedBall`.
3. Bound the pointwise multiplicity of fibers `F k` through any `x ∈ ℝ³` by `7200 * δ^(-ζ)`
   via 2D `Int.floor` sphere-packing pigeonhole on `v₀^⊥`.
4. Split fibers into heavy and light, losing at most half of the total shading volume.
5. On each heavy fiber `F k`, apply the `(1/2)`-damped anisotropic linear rescaling
   `T x = (1/2) ⟨u', x⟩ u' + (s⁻¹ / 2) (x - ⟨u', x⟩ u')` (`det T = (1/8) s⁻²`), which maps
   each segment strictly inside a unit segment (no overshoot) and aligns both rescaled
   direction separation and tube thickness identically to `δ' = (1/2) s⁻¹ δ`.
6. Apply `Q ε` to each rescaled heavy fiber, unscale by `8 s²`, and sum against the
   pointwise multiplicity bound.
-/

namespace Kakeya3DNarrowH3Aux

open MeasureTheory Filter Metric Set Finset
open scoped ENNReal

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma exists_onb_with_first {u : E} (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = u := by
  have hcard : Module.finrank ℝ E = Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let v : Fin 3 → E := fun _ => u
  have horth : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).domRestrict v) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa only [Set.domRestrict_apply, v] using hu
    · exfalso
      have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
      have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
      exact hij (Subtype.ext (hi.trans hj.symm))
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private lemma onb_inner_eq (b : OrthonormalBasis (Fin 3) ℝ E) (i j : Fin 3) :
    inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  · rw [if_neg h]
    exact b.orthonormal.2 h

private lemma inner_unit_sub {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ u v = 1 - (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  have h := norm_sub_sq_real v u
  rw [hv, hu] at h
  rw [real_inner_comm]
  linarith

private lemma ortho_decomp_norm_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ‖x‖ ^ 2 = (inner ℝ u x) ^ 2 + ‖x - inner ℝ u x • u‖ ^ 2 := by
  have h1 : x = inner ℝ u x • u + (x - inner ℝ u x • u) := by abel
  have horth : inner ℝ (inner ℝ u x • u) (x - inner ℝ u x • u) = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  conv_lhs => rw [h1]
  rw [norm_add_sq_real, horth, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma ortho_proj_sub_norm_ge {u v w : E} {R : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvu : ‖v - u‖ ≤ R) (hwu : ‖w - u‖ ≤ R) (hR : R ≤ 1 / 6) :
    (3 / 4 : ℝ) * ‖v - w‖ ^ 2 ≤ ‖(v - w) - inner ℝ u (v - w) • u‖ ^ 2 := by
  have hdiff : inner ℝ u (v - w) = (1 / 2 : ℝ) * (‖w - u‖ ^ 2 - ‖v - u‖ ^ 2) := by
    rw [inner_sub_right, inner_unit_sub hu hv, inner_unit_sub hu hw]
    ring
  have habs_sub : |‖w - u‖ - ‖v - u‖| ≤ ‖v - w‖ := by
    have h1 := abs_norm_sub_norm_le (w - u) (v - u)
    have h2 : (w - u) - (v - u) = -(v - w) := by abel
    rw [h2, norm_neg] at h1
    exact h1
  have hsum_nonneg : 0 ≤ ‖w - u‖ + ‖v - u‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum_le : ‖w - u‖ + ‖v - u‖ ≤ 2 * R := by linarith
  have hinner_abs : |inner ℝ u (v - w)| ≤ R * ‖v - w‖ := by
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hfac : ‖w - u‖ ^ 2 - ‖v - u‖ ^ 2 = (‖w - u‖ - ‖v - u‖) * (‖w - u‖ + ‖v - u‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
    nlinarith [abs_nonneg (‖w - u‖ - ‖v - u‖)]
  have hR_nonneg : 0 ≤ R := (norm_nonneg _).trans hvu
  have hinner_sq : (inner ℝ u (v - w)) ^ 2 ≤ (1 / 4 : ℝ) * ‖v - w‖ ^ 2 := by
    have hsq : |inner ℝ u (v - w)| ^ 2 ≤ (R * ‖v - w‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hinner_abs 2
    rw [sq_abs] at hsq
    have hR2 : R ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg ‖v - w‖]
  have hdec := ortho_decomp_norm_sq hu (v - w)
  linarith

private noncomputable def anisoMap (u : E) (s : ℝ) : E →ₗ[ℝ] E :=
  (1 / 2 : ℝ) • LinearMap.smulRight (innerSL ℝ u).toLinearMap u +
    (s⁻¹ / 2 : ℝ) • (LinearMap.id - LinearMap.smulRight (innerSL ℝ u).toLinearMap u)

private lemma anisoMap_apply (u : E) (s : ℝ) (x : E) :
    anisoMap u s x =
      (1 / 2 : ℝ) • (inner ℝ u x • u) + (s⁻¹ / 2 : ℝ) • (x - inner ℝ u x • u) := by
  simp only [anisoMap, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]

private lemma anisoMap_inner_first {u : E} (hu : ‖u‖ = 1) (s : ℝ) (x : E) :
    inner ℝ u (anisoMap u s x) = (1 / 2 : ℝ) * inner ℝ u x := by
  rw [anisoMap_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

private lemma anisoMap_norm_sq {u : E} (hu : ‖u‖ = 1) (s : ℝ) (x : E) :
    ‖anisoMap u s x‖ ^ 2 =
      ((1 / 2 : ℝ) * inner ℝ u x) ^ 2 + (s⁻¹ / 2 : ℝ) ^ 2 * ‖x - inner ℝ u x • u‖ ^ 2 := by
  rw [anisoMap_apply]
  have horth : inner ℝ ((1 / 2 : ℝ) • (inner ℝ u x • u))
      ((s⁻¹ / 2 : ℝ) • (x - inner ℝ u x • u)) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    ring
  rw [norm_add_sq_real, horth, norm_smul, norm_smul, norm_smul, hu, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
  ring

private lemma anisoMap_norm_le {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (x : E) : ‖anisoMap u s x‖ ≤ (s⁻¹ / 2) * ‖x‖ := by
  have h1s : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).mpr hs1
  have hdec := ortho_decomp_norm_sq hu x
  have hsq : ‖anisoMap u s x‖ ^ 2 ≤ ((s⁻¹ / 2) * ‖x‖) ^ 2 := by
    rw [anisoMap_norm_sq hu s x, mul_pow (s⁻¹ / 2) ‖x‖, hdec]
    have hcoeff : (1 / 2 : ℝ) ^ 2 ≤ (s⁻¹ / 2 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (inner ℝ u x), sq_nonneg ‖x - inner ℝ u x • u‖]
  have hrhs : 0 ≤ (s⁻¹ / 2) * ‖x‖ := by positivity
  nlinarith [norm_nonneg (anisoMap u s x)]

private lemma anisoMap_det {u : E} (hu : ‖u‖ = 1) (s : ℝ) :
    LinearMap.det (anisoMap u s) = (1 / 8 : ℝ) * s⁻¹ ^ 2 := by
  obtain ⟨b, hb0⟩ := exists_onb_with_first hu
  rw [← LinearMap.det_toMatrix b.toBasis]
  let d : Fin 3 → ℝ := ![1 / 2, s⁻¹ / 2, s⁻¹ / 2]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (anisoMap u s) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rw [anisoMap_apply, ← hb0, onb_inner_eq b 0 j]
    by_cases hj0 : (0 : Fin 3) = j
    · subst hj0
      rw [if_pos rfl, one_smul, sub_self, smul_zero, add_zero, inner_smul_right, onb_inner_eq b i 0]
      by_cases hi0 : i = 0
      · subst hi0; rw [if_pos rfl, if_pos rfl, mul_one]; rfl
      · rw [if_neg hi0, if_neg hi0, mul_zero]
    · rw [if_neg hj0, zero_smul, smul_zero, sub_zero, zero_add, inner_smul_right, onb_inner_eq b i j]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, mul_one]
        fin_cases i
        · exact absurd rfl hj0
        · rfl
        · rfl
      · rw [if_neg hij, if_neg hij, mul_zero]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

private noncomputable def anisoInv (u : E) (s : ℝ) : E →ₗ[ℝ] E :=
  (2 : ℝ) • LinearMap.smulRight (innerSL ℝ u).toLinearMap u +
    (2 * s : ℝ) • (LinearMap.id - LinearMap.smulRight (innerSL ℝ u).toLinearMap u)

private lemma anisoInv_apply (u : E) (s : ℝ) (x : E) :
    anisoInv u s x =
      (2 : ℝ) • (inner ℝ u x • u) + (2 * s : ℝ) • (x - inner ℝ u x • u) := by
  simp only [anisoInv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]

private lemma anisoInv_comp_anisoMap {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (x : E) :
    anisoInv u s (anisoMap u s x) = x := by
  rw [anisoInv_apply, anisoMap_inner_first hu s x, anisoMap_apply]
  have h1 : (1 / 2 : ℝ) • (inner ℝ u x • u) + (s⁻¹ / 2 : ℝ) • (x - inner ℝ u x • u) -
      ((1 / 2 : ℝ) * inner ℝ u x) • u = (s⁻¹ / 2 : ℝ) • (x - inner ℝ u x • u) := by
    rw [smul_smul]
    abel
  rw [h1, smul_smul, smul_smul]
  have hc1 : (2 : ℝ) * ((1 / 2 : ℝ) * inner ℝ u x) = inner ℝ u x := by ring
  have hc2 : (2 * s : ℝ) * (s⁻¹ / 2 : ℝ) = 1 := by field_simp [hs]
  rw [hc1, hc2, one_smul]
  abel

private lemma anisoMap_comp_anisoInv {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs : s ≠ 0) (y : E) :
    anisoMap u s (anisoInv u s y) = y := by
  have hiu : inner ℝ u (anisoInv u s y) = 2 * inner ℝ u y := by
    rw [anisoInv_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  rw [anisoMap_apply, hiu, anisoInv_apply]
  have h1 : (2 : ℝ) • (inner ℝ u y • u) + (2 * s : ℝ) • (y - inner ℝ u y • u) -
      (2 * inner ℝ u y) • u = (2 * s : ℝ) • (y - inner ℝ u y • u) := by
    rw [smul_smul]
    abel
  rw [h1, smul_smul, smul_smul]
  have hc1 : (1 / 2 : ℝ) * (2 * inner ℝ u y) = inner ℝ u y := by ring
  have hc2 : (s⁻¹ / 2 : ℝ) * (2 * s : ℝ) = 1 := by field_simp [hs]
  rw [hc1, hc2, one_smul]
  abel

private lemma anisoAffine_measurableSet_image {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s)
    (p₀ : E) {S : Set E} (hS : MeasurableSet S) :
    MeasurableSet ((fun x => anisoMap u s (x - p₀)) '' S) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have heq : (fun x => anisoMap u s (x - p₀)) '' S = (fun y => anisoInv u s y + p₀) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_preimage, anisoInv_comp_anisoMap hu hs0, sub_add_cancel]
      exact hx
    · intro hy
      refine ⟨anisoInv u s y + p₀, hy, ?_⟩
      dsimp only
      rw [add_sub_cancel_right, anisoMap_comp_anisoInv hu hs0]
  rw [heq]
  exact hS.preimage ((anisoInv u s).continuous_of_finiteDimensional.add continuous_const).measurable

private lemma anisoAffine_volume_image {u : E} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s)
    (p₀ : E) (S : Set E) :
    volume ((fun x => anisoMap u s (x - p₀)) '' S) =
      ENNReal.ofReal ((1 / 8 : ℝ) * s⁻¹ ^ 2) * volume S := by
  have heq : (fun x => anisoMap u s (x - p₀)) '' S =
      (anisoMap u s) '' ((fun y => y + p₀) ⁻¹' S) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - p₀, by simpa only [Set.mem_preimage, sub_add_cancel] using hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y + p₀, hy, ?_⟩
      dsimp only
      rw [add_sub_cancel_right]
  rw [heq, Measure.addHaar_image_linearMap volume (anisoMap u s), anisoMap_det hu s,
    abs_of_nonneg (by positivity), measure_preimage_add_right]

private noncomputable def psi (u : E) (s : ℝ) (v : E) : E :=
  ‖anisoMap u s v‖⁻¹ • anisoMap u s v

private lemma anisoMap_unit_norm_bounds {u v : E} {r₀ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1 / 1000)
    (hvu : ‖v - u‖ ≤ r₀) :
    (499 / 1000 : ℝ) ≤ ‖anisoMap u (64 * r₀) v‖ ∧
      ‖anisoMap u (64 * r₀) v‖ ≤ 501 / 1000 := by
  have hinner : 999 / 1000 ≤ inner ℝ u v ∧ inner ℝ u v ≤ 1 := by
    rw [inner_unit_sub hu hv]
    constructor <;> nlinarith [norm_nonneg (v - u)]
  have hperp : ‖v - inner ℝ u v • u‖ ≤ r₀ := by
    have hsub : v - inner ℝ u v • u = (v - u) - inner ℝ u (v - u) • u := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]
      simp only [one_pow, sub_smul, one_smul]
      abel
    rw [hsub]
    have hdec := ortho_decomp_norm_sq hu (v - u)
    have hsq : ‖(v - u) - inner ℝ u (v - u) • u‖ ^ 2 ≤ r₀ ^ 2 := by
      nlinarith [sq_nonneg (inner ℝ u (v - u)), norm_nonneg (v - u)]
    nlinarith [norm_nonneg ((v - u) - inner ℝ u (v - u) • u)]
  have hscaled : (64 * r₀)⁻¹ / 2 * ‖v - inner ℝ u v • u‖ ≤ 1 / 128 := by
    have h1 : (64 * r₀)⁻¹ / 2 * ‖v - inner ℝ u v • u‖ ≤ (64 * r₀)⁻¹ / 2 * r₀ :=
      mul_le_mul_of_nonneg_left hperp (by positivity)
    have h2 : (64 * r₀)⁻¹ / 2 * r₀ = 1 / 128 := by field_simp [ne_of_gt hr0]; ring
    linarith
  have hnsq := anisoMap_norm_sq hu (64 * r₀) v
  have hterm_sq : ((64 * r₀)⁻¹ / 2) ^ 2 * ‖v - inner ℝ u v • u‖ ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hscaled 2
  have hlo : (499 / 1000 : ℝ) ^ 2 ≤ ‖anisoMap u (64 * r₀) v‖ ^ 2 := by
    rw [hnsq]
    nlinarith [sq_nonneg ((64 * r₀)⁻¹ / 2 * ‖v - inner ℝ u v • u‖)]
  have hhi : ‖anisoMap u (64 * r₀) v‖ ^ 2 ≤ (501 / 1000 : ℝ) ^ 2 := by
    rw [hnsq]
    nlinarith
  constructor <;> nlinarith [norm_nonneg (anisoMap u (64 * r₀) v)]

private lemma psi_unit_and_cap {u v : E} {r₀ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1 / 1000)
    (hvu : ‖v - u‖ ≤ r₀) :
    ‖psi u (64 * r₀) v‖ = 1 ∧ psi u (64 * r₀) v ∈ Metric.closedBall u (1 / 10 : ℝ) := by
  have hnb := anisoMap_unit_norm_bounds hu hv hr0 hr1 hvu
  have hpos : 0 < ‖anisoMap u (64 * r₀) v‖ := by linarith [hnb.1]
  have hnorm : ‖psi u (64 * r₀) v‖ = 1 := by
    rw [psi, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ (ne_of_gt hpos)]
  refine ⟨hnorm, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hinner_v : 999 / 1000 ≤ inner ℝ u v := by
    rw [inner_unit_sub hu hv]
    nlinarith [norm_nonneg (v - u)]
  have hinner_psi : inner ℝ u (psi u (64 * r₀) v) =
      ‖anisoMap u (64 * r₀) v‖⁻¹ * ((1 / 2 : ℝ) * inner ℝ u v) := by
    rw [psi, inner_smul_right, anisoMap_inner_first hu]
  have hge : 996 / 1000 ≤ inner ℝ u (psi u (64 * r₀) v) := by
    rw [hinner_psi, ← div_eq_inv_mul, le_div_iff₀ hpos]
    nlinarith [hnb.2, hinner_v]
  have hsq : ‖psi u (64 * r₀) v - u‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    have hsub := inner_unit_sub hu hnorm
    linarith only [hge, hsub]
  nlinarith [norm_nonneg (psi u (64 * r₀) v - u)]

private lemma psi_lip_upper {u v w : E} {r₀ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1 / 1000)
    (hvu : ‖v - u‖ ≤ r₀) (hwu : ‖w - u‖ ≤ r₀) :
    ‖psi u (64 * r₀) v - psi u (64 * r₀) w‖ ≤ 3 * (64 * r₀)⁻¹ * ‖v - w‖ := by
  have hs0 : 0 < 64 * r₀ := by positivity
  have hs1 : 64 * r₀ ≤ 1 := by linarith
  have hnv := anisoMap_unit_norm_bounds hu hv hr0 hr1 hvu
  have hnw := anisoMap_unit_norm_bounds hu hw hr0 hr1 hwu
  have hTv_pos : 0 < ‖anisoMap u (64 * r₀) v‖ := by linarith [hnv.1]
  have hTw_pos : 0 < ‖anisoMap u (64 * r₀) w‖ := by linarith [hnw.1]
  have hTdiff : ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ ≤
      ((64 * r₀)⁻¹ / 2) * ‖v - w‖ := by
    rw [← map_sub]
    exact anisoMap_norm_le hu hs0 hs1 (v - w)
  have hsplit : psi u (64 * r₀) v - psi u (64 * r₀) w =
      ‖anisoMap u (64 * r₀) v‖⁻¹ • (anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w) +
      (‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹) • anisoMap u (64 * r₀) w := by
    simp only [psi, smul_sub, sub_smul]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hTv_pos)]
  have hinv_diff : |‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹| *
      ‖anisoMap u (64 * r₀) w‖ =
      |‖anisoMap u (64 * r₀) w‖ - ‖anisoMap u (64 * r₀) v‖| / ‖anisoMap u (64 * r₀) v‖ := by
    have hsub : ‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹ =
        (‖anisoMap u (64 * r₀) w‖ - ‖anisoMap u (64 * r₀) v‖) /
          (‖anisoMap u (64 * r₀) v‖ * ‖anisoMap u (64 * r₀) w‖) := by
      field_simp [ne_of_gt hTv_pos, ne_of_gt hTw_pos]
    rw [hsub, abs_div, abs_of_pos (mul_pos hTv_pos hTw_pos)]
    field_simp [ne_of_gt hTv_pos, ne_of_gt hTw_pos]
  rw [hinv_diff, ← div_eq_inv_mul]
  have hrev : |‖anisoMap u (64 * r₀) w‖ - ‖anisoMap u (64 * r₀) v‖| ≤
      ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have hdiv_le : |‖anisoMap u (64 * r₀) w‖ - ‖anisoMap u (64 * r₀) v‖| / ‖anisoMap u (64 * r₀) v‖ ≤
      ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ / ‖anisoMap u (64 * r₀) v‖ :=
    div_le_div_of_nonneg_right hrev (le_of_lt hTv_pos)
  have hsum : ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ / ‖anisoMap u (64 * r₀) v‖ +
      |‖anisoMap u (64 * r₀) w‖ - ‖anisoMap u (64 * r₀) v‖| / ‖anisoMap u (64 * r₀) v‖ ≤
      (2 * ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖) / ‖anisoMap u (64 * r₀) v‖ := by
    have h2 : (2 * ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖) / ‖anisoMap u (64 * r₀) v‖ =
        ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ / ‖anisoMap u (64 * r₀) v‖ +
          ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ / ‖anisoMap u (64 * r₀) v‖ := by ring
    linarith only [hdiv_le, h2]
  refine hsum.trans ?_
  rw [div_le_iff₀ hTv_pos]
  have h1 : 2 * ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ ≤ (64 * r₀)⁻¹ * ‖v - w‖ := by
    linarith only [hTdiff]
  have h2 : (64 * r₀)⁻¹ * ‖v - w‖ ≤ 3 * (64 * r₀)⁻¹ * ‖v - w‖ * ‖anisoMap u (64 * r₀) v‖ := by
    have hpos_vw : 0 ≤ (64 * r₀)⁻¹ * ‖v - w‖ := by positivity
    nlinarith only [hnv.1, hpos_vw]
  exact h1.trans h2

private lemma psi_lip_lower {u v w : E} {r₀ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1 / 1000)
    (hvu : ‖v - u‖ ≤ r₀) (hwu : ‖w - u‖ ≤ r₀) :
    (1 / 2 : ℝ) * (64 * r₀)⁻¹ * ‖v - w‖ ≤ ‖psi u (64 * r₀) v - psi u (64 * r₀) w‖ := by
  have hs0 : 0 < 64 * r₀ := by positivity
  have hs1 : 64 * r₀ ≤ 1 := by linarith
  have hnv := anisoMap_unit_norm_bounds hu hv hr0 hr1 hvu
  have hnw := anisoMap_unit_norm_bounds hu hw hr0 hr1 hwu
  have hTv_pos : 0 < ‖anisoMap u (64 * r₀) v‖ := by linarith [hnv.1]
  have hTw_pos : 0 < ‖anisoMap u (64 * r₀) w‖ := by linarith [hnw.1]
  have hTdiff : ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ ≤
      ((64 * r₀)⁻¹ / 2) * ‖v - w‖ := by
    rw [← map_sub]
    exact anisoMap_norm_le hu hs0 hs1 (v - w)
  let Pperp : E → E := fun x => x - inner ℝ u x • u
  have hPnorm : ∀ x : E, ‖Pperp x‖ ≤ ‖x‖ := by
    intro x
    have hdec := ortho_decomp_norm_sq hu x
    have hsq : ‖Pperp x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      dsimp only [Pperp]; nlinarith only [hdec, sq_nonneg (inner ℝ u x)]
    nlinarith only [hsq, norm_nonneg (Pperp x), norm_nonneg x]
  have hP_aniso : ∀ x : E, Pperp (anisoMap u (64 * r₀) x) = ((64 * r₀)⁻¹ / 2 : ℝ) • Pperp x := by
    intro x
    dsimp only [Pperp]
    rw [anisoMap_inner_first hu, anisoMap_apply, smul_smul]
    abel
  have hP_psi : Pperp (psi u (64 * r₀) v - psi u (64 * r₀) w) =
      (‖anisoMap u (64 * r₀) v‖⁻¹ * ((64 * r₀)⁻¹ / 2)) • Pperp (v - w) +
      ((‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹) * ((64 * r₀)⁻¹ / 2)) • Pperp w := by
    have hlin : Pperp (psi u (64 * r₀) v - psi u (64 * r₀) w) =
        ‖anisoMap u (64 * r₀) v‖⁻¹ • Pperp (anisoMap u (64 * r₀) v) -
        ‖anisoMap u (64 * r₀) w‖⁻¹ • Pperp (anisoMap u (64 * r₀) w) := by
      dsimp only [Pperp, psi]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, sub_smul, smul_sub, smul_sub,
        smul_smul, smul_smul]
      abel
    have hPsub : Pperp (v - w) = Pperp v - Pperp w := by
      dsimp only [Pperp]
      rw [inner_sub_right, sub_smul]
      abel
    calc Pperp (psi u (64 * r₀) v - psi u (64 * r₀) w)
        = ‖anisoMap u (64 * r₀) v‖⁻¹ • Pperp (anisoMap u (64 * r₀) v) -
          ‖anisoMap u (64 * r₀) w‖⁻¹ • Pperp (anisoMap u (64 * r₀) w) := hlin
      _ = (‖anisoMap u (64 * r₀) v‖⁻¹ * ((64 * r₀)⁻¹ / 2)) • Pperp v -
          (‖anisoMap u (64 * r₀) w‖⁻¹ * ((64 * r₀)⁻¹ / 2)) • Pperp w := by
          rw [hP_aniso v, hP_aniso w, smul_smul, smul_smul]
      _ = (‖anisoMap u (64 * r₀) v‖⁻¹ * ((64 * r₀)⁻¹ / 2)) • (Pperp v - Pperp w) +
          ((‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹) * ((64 * r₀)⁻¹ / 2)) • Pperp w := by
          set pv : E := Pperp v
          set pw : E := Pperp w
          rw [smul_sub _ pv pw, sub_mul, sub_smul]
          abel
      _ = _ := by rw [hPsub]
  have hPw : ‖Pperp w‖ ≤ r₀ := by
    have hsub : Pperp w = Pperp (w - u) := by
      dsimp only [Pperp]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]
      simp only [one_pow, sub_smul, one_smul]
      abel
    rw [hsub]
    exact (hPnorm (w - u)).trans hwu
  have hPvw : (4 / 5 : ℝ) * ‖v - w‖ ≤ ‖Pperp (v - w)‖ := by
    have hsq := ortho_proj_sub_norm_ge hu hv hw hvu hwu (by linarith only [hr1])
    have hsq2 : ((4 / 5 : ℝ) * ‖v - w‖) ^ 2 ≤ ‖Pperp (v - w)‖ ^ 2 := by
      dsimp only [Pperp]; nlinarith only [hsq, sq_nonneg ‖v - w‖]
    nlinarith only [hsq2, norm_nonneg (Pperp (v - w)), norm_nonneg (v - w)]
  have hcoeff1 : (39 / 40 : ℝ) * (64 * r₀)⁻¹ ≤ ‖anisoMap u (64 * r₀) v‖⁻¹ * ((64 * r₀)⁻¹ / 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hTv_pos]
    nlinarith only [hnv.2, inv_pos.mpr hs0]
  have hterm1 : (39 / 50 : ℝ) * (64 * r₀)⁻¹ * ‖v - w‖ ≤
      ‖(‖anisoMap u (64 * r₀) v‖⁻¹ * ((64 * r₀)⁻¹ / 2)) • Pperp (v - w)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hm1 : ((39 / 40 : ℝ) * (64 * r₀)⁻¹) * ((4 / 5 : ℝ) * ‖v - w‖) ≤
        (‖anisoMap u (64 * r₀) v‖⁻¹ * ((64 * r₀)⁻¹ / 2)) * ‖Pperp (v - w)‖ :=
      mul_le_mul hcoeff1 hPvw (by positivity) (by positivity)
    linarith only [hm1]
  have hinv_le : |‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹| ≤
      (5 / 2 : ℝ) * (64 * r₀)⁻¹ * ‖v - w‖ := by
    have hsub : ‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹ =
        (‖anisoMap u (64 * r₀) w‖ - ‖anisoMap u (64 * r₀) v‖) /
          (‖anisoMap u (64 * r₀) v‖ * ‖anisoMap u (64 * r₀) w‖) := by
      field_simp [ne_of_gt hTv_pos, ne_of_gt hTw_pos]
    rw [hsub, abs_div, abs_of_pos (mul_pos hTv_pos hTw_pos), div_le_iff₀ (mul_pos hTv_pos hTw_pos)]
    have hrev : |‖anisoMap u (64 * r₀) w‖ - ‖anisoMap u (64 * r₀) v‖| ≤
        ‖anisoMap u (64 * r₀) v - anisoMap u (64 * r₀) w‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    have hprod : (499 / 1000 : ℝ) * (499 / 1000 : ℝ) ≤
        ‖anisoMap u (64 * r₀) v‖ * ‖anisoMap u (64 * r₀) w‖ :=
      mul_le_mul hnv.1 hnw.1 (by norm_num) (le_of_lt hTv_pos)
    have hpos_vw : 0 ≤ (64 * r₀)⁻¹ * ‖v - w‖ := by positivity
    nlinarith only [hrev, hTdiff, hprod, hpos_vw]
  have hterm2 : ‖((‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹) *
      ((64 * r₀)⁻¹ / 2)) • Pperp w‖ ≤ (1 / 50 : ℝ) * (64 * r₀)⁻¹ * ‖v - w‖ := by
    have hs2_pos : 0 < (64 * r₀)⁻¹ / 2 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs2_pos, mul_assoc]
    have hsr : ((64 * r₀)⁻¹ / 2) * ‖Pperp w‖ ≤ 1 / 128 := by
      have h1 : ((64 * r₀)⁻¹ / 2) * ‖Pperp w‖ ≤ ((64 * r₀)⁻¹ / 2) * r₀ :=
        mul_le_mul_of_nonneg_left hPw (le_of_lt hs2_pos)
      have h2 : ((64 * r₀)⁻¹ / 2) * r₀ = 1 / 128 := by field_simp [ne_of_gt hr0]; ring
      linarith only [h1, h2]
    have hmul : |‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹| *
        (((64 * r₀)⁻¹ / 2) * ‖Pperp w‖) ≤
        ((5 / 2 : ℝ) * (64 * r₀)⁻¹ * ‖v - w‖) * (1 / 128 : ℝ) :=
      mul_le_mul hinv_le hsr (by positivity) (by positivity)
    have hpos_vw : 0 ≤ (64 * r₀)⁻¹ * ‖v - w‖ := by positivity
    linarith only [hmul, hpos_vw]
  have hlowP : (1 / 2 : ℝ) * (64 * r₀)⁻¹ * ‖v - w‖ ≤
      ‖Pperp (psi u (64 * r₀) v - psi u (64 * r₀) w)‖ := by
    rw [hP_psi]
    set A : E := (‖anisoMap u (64 * r₀) v‖⁻¹ * ((64 * r₀)⁻¹ / 2)) • Pperp (v - w)
    set B : E := ((‖anisoMap u (64 * r₀) v‖⁻¹ - ‖anisoMap u (64 * r₀) w‖⁻¹) *
      ((64 * r₀)⁻¹ / 2)) • Pperp w
    have hadd := norm_add_le (A + B) (-B)
    rw [add_neg_cancel_right, norm_neg] at hadd
    have hpos_vw : 0 ≤ (64 * r₀)⁻¹ * ‖v - w‖ := by positivity
    linarith only [hadd, hterm1, hterm2, hpos_vw]
  exact hlowP.trans (hPnorm (psi u (64 * r₀) v - psi u (64 * r₀) w))

private lemma rescaled_tube_subset {u v p₀ a₀ : E} {r₀ δ : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1 / 1000)
    (hvu : ‖v - u‖ ≤ r₀) {Y : Set E}
    (hY : Y ⊆ Metric.thickening δ (affineSegment ℝ a₀ (a₀ + v))) :
    (fun x => anisoMap u (64 * r₀) (x - p₀)) '' Y ⊆
      Metric.thickening ((64 * r₀)⁻¹ / 2 * δ)
        (affineSegment ℝ (anisoMap u (64 * r₀) (a₀ - p₀))
          (anisoMap u (64 * r₀) (a₀ - p₀) + psi u (64 * r₀) v)) := by
  have hs0 : 0 < 64 * r₀ := by positivity
  have hs1 : 64 * r₀ ≤ 1 := by linarith
  have hnb := anisoMap_unit_norm_bounds hu hv hr0 hr1 hvu
  have hTv_pos : 0 < ‖anisoMap u (64 * r₀) v‖ := by linarith [hnb.1]
  rintro y ⟨x, hx, rfl⟩
  have hx' := hY hx
  rw [Metric.mem_thickening_iff, affineSegment_eq_segment, segment_eq_image'] at hx'
  rcases hx' with ⟨z, ⟨t, ⟨ht0, ht1⟩, rfl⟩, hdist⟩
  rw [add_sub_cancel_left] at hdist
  rw [Metric.mem_thickening_iff, affineSegment_eq_segment, segment_eq_image']
  refine ⟨anisoMap u (64 * r₀) (a₀ - p₀) + (t * ‖anisoMap u (64 * r₀) v‖) • psi u (64 * r₀) v,
    ?_, ?_⟩
  · refine ⟨t * ‖anisoMap u (64 * r₀) v‖, ⟨mul_nonneg ht0 (le_of_lt hTv_pos), ?_⟩, ?_⟩
    · nlinarith only [ht0, ht1, hnb.2]
    · rw [add_sub_cancel_left]
  · have hseg : (t * ‖anisoMap u (64 * r₀) v‖) • psi u (64 * r₀) v = t • anisoMap u (64 * r₀) v := by
      rw [psi, smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hTv_pos), mul_one]
    rw [hseg, dist_eq_norm]
    have hdiff : anisoMap u (64 * r₀) (x - p₀) -
        (anisoMap u (64 * r₀) (a₀ - p₀) + t • anisoMap u (64 * r₀) v) =
        anisoMap u (64 * r₀) (x - (a₀ + t • v)) := by
      rw [← map_smul, ← map_add, ← map_sub]
      congr 1
      abel
    rw [hdiff]
    have hnorm := anisoMap_norm_le hu hs0 hs1 (x - (a₀ + t • v))
    rw [dist_eq_norm] at hdist
    exact hnorm.trans_lt (mul_lt_mul_of_pos_left hdist (by positivity))

private noncomputable def cTube : ℝ :=
  24 * (volume (Metric.ball (0 : E) 1)).toReal + 1

private lemma cTube_pos : 0 < cTube := by
  dsimp only [cTube]
  positivity

private lemma tube_volume_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {a₀ v : E} (hv : ‖v‖ = 1)
    {Y : Set E} (hY : Y ⊆ Metric.thickening δ (affineSegment ℝ a₀ (a₀ + v))) :
    volume Y ≤ ENNReal.ofReal (cTube * δ ^ 2) := by
  let M : ℕ := Nat.ceil (1 / δ)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : 1 / δ ≤ (M : ℝ) := Nat.le_ceil (1 / δ)
  have hM_le : (M : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcov : Y ⊆ ⋃ m ∈ Finset.range (M + 1),
      Metric.closedBall (a₀ + ((m : ℝ) / (M : ℝ)) • v) (2 * δ) := by
    intro x hx
    have hx' := hY hx
    rw [Metric.mem_thickening_iff, affineSegment_eq_segment, segment_eq_image'] at hx'
    rcases hx' with ⟨z, ⟨t, ⟨ht0, ht1⟩, rfl⟩, hdist⟩
    rw [add_sub_cancel_left] at hdist
    let m : ℕ := Nat.floor (t * (M : ℝ))
    have hm_le : m ≤ M := by
      have : (m : ℝ) ≤ (M : ℝ) := (Nat.floor_le (by positivity)).trans (by nlinarith)
      exact_mod_cast this
    refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), ?_⟩
    rw [Metric.mem_closedBall]
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have htm_nonneg : 0 ≤ t - (m : ℝ) / (M : ℝ) := by
      have hfl : (m : ℝ) ≤ t * (M : ℝ) := Nat.floor_le (by positivity)
      rw [sub_nonneg, div_le_iff₀ hM_real]
      exact hfl
    have htm_le : t - (m : ℝ) / (M : ℝ) ≤ δ := by
      have hlt : t * (M : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hinv : (1 : ℝ) / (M : ℝ) ≤ δ := by
        rw [div_le_iff₀ hM_real]
        have := (div_le_iff₀ hδ0).mp hM_ge
        linarith
      have hstep : t - (m : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM_real]
        linarith
      exact hstep.trans hinv
    have hseg_dist : dist (a₀ + t • v) (a₀ + ((m : ℝ) / (M : ℝ)) • v) ≤ δ := by
      rw [dist_eq_norm]
      have hsub : (a₀ + t • v) - (a₀ + ((m : ℝ) / (M : ℝ)) • v) =
          (t - (m : ℝ) / (M : ℝ)) • v := by
        rw [sub_smul]
        abel
      rw [hsub, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg htm_nonneg]
      exact htm_le
    exact (dist_triangle x (a₀ + t • v) _).trans (by linarith)
  refine (measure_mono hcov).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hfin : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hball_vol : ∀ m : ℕ,
      volume (Metric.closedBall (a₀ + ((m : ℝ) / (M : ℝ)) • v) (2 * δ)) =
        ENNReal.ofReal ((2 * δ) ^ 3) * volume (Metric.ball (0 : E) 1) := by
    intro m
    rw [Measure.addHaar_closedBall volume _ (by positivity), hfin]
  simp only [hball_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlt_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ := ne_of_lt measure_ball_lt_top
  rw [← ENNReal.ofReal_toReal hlt_top, ← ENNReal.ofReal_natCast, ← mul_assoc,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hM1 : ((M + 1 : ℕ) : ℝ) ≤ 3 / δ := by
    rw [Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
    have h3 : (3 : ℝ) / δ = 3 * (1 / δ) := by ring
    linarith only [hM_le, h1, h3]
  have hB_nonneg : 0 ≤ (volume (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_nonneg
  have hprod : ((M + 1 : ℕ) : ℝ) * (2 * δ) ^ 3 * (volume (Metric.ball (0 : E) 1)).toReal ≤
      (3 / δ) * (8 * δ ^ 3) * (volume (Metric.ball (0 : E) 1)).toReal := by
    have h8 : (2 * δ) ^ 3 = 8 * δ ^ 3 := by ring
    rw [h8]
    gcongr
  have hsimp : (3 / δ) * (8 * δ ^ 3) * (volume (Metric.ball (0 : E) 1)).toReal =
      24 * (volume (Metric.ball (0 : E) 1)).toReal * δ ^ 2 := by
    field_simp [ne_of_gt hδ0]
    ring
  dsimp only [cTube]
  nlinarith [sq_nonneg δ]

private lemma sphere_cap_card_le {v₀ : E} {R δ : ℝ}
    (hv₀ : ‖v₀‖ = 1) (hδ : 0 < δ) (hR_ge : δ ≤ R) (hR_le : R ≤ 1 / 6)
    (W : Finset E)
    (hW_cap : ∀ w ∈ W, ‖w‖ = 1 ∧ ‖w - v₀‖ ≤ R)
    (hW_sep : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → δ ≤ ‖w₁ - w₂‖) :
    (W.card : ℝ) ≤ 200 * (R / δ) ^ 2 := by
  obtain ⟨b, hb0⟩ := exists_onb_with_first hv₀
  let f : E → ℤ × ℤ := fun w =>
    (Int.floor (4 * inner ℝ (b 1) w / δ), Int.floor (4 * inner ℝ (b 2) w / δ))
  let M : ℕ := Nat.ceil (4 * R / δ) + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hmaps : ∀ w ∈ W, f w ∈ box := by
    intro w hw
    have hwu : ‖w - v₀‖ ≤ R := (hW_cap w hw).2
    have hbound : ∀ i : Fin 3, i ≠ 0 → |inner ℝ (b i) w| ≤ R := by
      intro i hi
      have hbi0 : inner ℝ (b i) v₀ = 0 := by
        rw [← hb0, onb_inner_eq b i 0, if_neg hi]
      have hsub : inner ℝ (b i) w = inner ℝ (b i) (w - v₀) := by
        rw [inner_sub_right, hbi0, sub_zero]
      rw [hsub]
      calc |inner ℝ (b i) (w - v₀)|
          ≤ ‖b i‖ * ‖w - v₀‖ := abs_real_inner_le_norm _ _
        _ = ‖w - v₀‖ := by rw [b.orthonormal.1 i, one_mul]
        _ ≤ R := hwu
    have hcoord : ∀ i : Fin 3, i ≠ 0 →
        Int.floor (4 * inner ℝ (b i) w / δ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro i hi
      rw [Finset.mem_Icc]
      have habs : |4 * inner ℝ (b i) w / δ| ≤ 4 * R / δ := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hδ]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound i hi) (by norm_num)) (le_of_lt hδ)
      have hle_M : 4 * R / δ ≤ (M : ℝ) - 1 := by
        have := Nat.le_ceil (4 * R / δ)
        dsimp only [M]
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hbounds := abs_le.mp habs
      constructor
      · refine Int.le_floor.mpr ?_
        push_cast
        linarith
      · refine Int.le_of_lt_add_one (Int.floor_lt.mpr ?_)
        push_cast
        linarith
    exact Finset.mem_product.mpr ⟨hcoord 1 (by decide), hcoord 2 (by decide)⟩
  have hinj : Set.InjOn f W := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    by_contra hne
    have h1 : Int.floor (4 * inner ℝ (b 1) w₁ / δ) = Int.floor (4 * inner ℝ (b 1) w₂ / δ) :=
      congrArg Prod.fst hfeq
    have h2 : Int.floor (4 * inner ℝ (b 2) w₁ / δ) = Int.floor (4 * inner ℝ (b 2) w₂ / δ) :=
      congrArg Prod.snd hfeq
    have hgap : ∀ i : Fin 3,
        Int.floor (4 * inner ℝ (b i) w₁ / δ) = Int.floor (4 * inner ℝ (b i) w₂ / δ) →
        |inner ℝ (b i) (w₁ - w₂)| < δ / 4 := by
      intro i heq
      have hfl1 := Int.floor_le (4 * inner ℝ (b i) w₁ / δ)
      have hlt1 := Int.lt_floor_add_one (4 * inner ℝ (b i) w₁ / δ)
      have hfl2 := Int.floor_le (4 * inner ℝ (b i) w₂ / δ)
      have hlt2 := Int.lt_floor_add_one (4 * inner ℝ (b i) w₂ / δ)
      rw [heq] at hfl1 hlt1
      have hdiff_lt : |4 * inner ℝ (b i) w₁ / δ - 4 * inner ℝ (b i) w₂ / δ| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hrew : 4 * inner ℝ (b i) w₁ / δ - 4 * inner ℝ (b i) w₂ / δ =
          4 * inner ℝ (b i) (w₁ - w₂) / δ := by
        rw [inner_sub_right]
        ring
      rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hδ, div_lt_one hδ] at hdiff_lt
      linarith
    have hg1 := hgap 1 h1
    have hg2 := hgap 2 h2
    have hproj_norm : ‖(w₁ - w₂) - inner ℝ v₀ (w₁ - w₂) • v₀‖ ^ 2 =
        (inner ℝ (b 1) (w₁ - w₂)) ^ 2 + (inner ℝ (b 2) (w₁ - w₂)) ^ 2 := by
      have htot : ‖w₁ - w₂‖ ^ 2 = ∑ i : Fin 3, (inner ℝ (b i) (w₁ - w₂)) ^ 2 := by
        have hrepr := b.repr.norm_map (w₁ - w₂)
        rw [← hrepr, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        exact congrArg (· ^ 2) (b.repr_apply_apply (w₁ - w₂) i)
      rw [Fin.sum_univ_three, hb0] at htot
      have hdec := ortho_decomp_norm_sq hv₀ (w₁ - w₂)
      linarith
    have hge := ortho_proj_sub_norm_ge hv₀ (hW_cap w₁ hw₁).1 (hW_cap w₂ hw₂).1
      (hW_cap w₁ hw₁).2 (hW_cap w₂ hw₂).2 hR_le
    have hsep := hW_sep w₁ hw₁ w₂ hw₂ hne
    have hsq1 : (inner ℝ (b 1) (w₁ - w₂)) ^ 2 < (δ / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ hg1 (abs_nonneg _) (by norm_num)
    have hsq2 : (inner ℝ (b 2) (w₁ - w₂)) ^ 2 < (δ / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ hg2 (abs_nonneg _) (by norm_num)
    have hsep_sq : δ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := pow_le_pow_left₀ (le_of_lt hδ) hsep 2
    nlinarith
  have hcard_le : W.card ≤ box.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hbox_card : box.card = (2 * M + 1) ^ 2 := by
    dsimp only [box]
    rw [Finset.card_product, Int.card_Icc, sq]
    have hsub : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [hsub]
  rw [hbox_card] at hcard_le
  have hM_bound : (2 * (M : ℝ) + 1) ≤ 13 * (R / δ) := by
    have hR_pos : 0 < R := hδ.trans_le hR_ge
    have h1 : 1 ≤ R / δ := (one_le_div hδ).mpr hR_ge
    have hceil : (Nat.ceil (4 * R / δ) : ℝ) < 4 * R / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [M]
    rw [Nat.cast_add, Nat.cast_one]
    have hrew : 4 * R / δ = 4 * (R / δ) := by ring
    linarith
  have hcast : (W.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 2 := by
    have h1 : (W.card : ℝ) ≤ ((2 * M + 1) ^ 2 : ℕ) := by exact_mod_cast hcard_le
    push_cast at h1
    exact h1
  have h2M_nonneg : (0 : ℝ) ≤ 2 * (M : ℝ) + 1 := by
    have hMn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith only [hMn]
  have hsq : (2 * (M : ℝ) + 1) ^ 2 ≤ (13 * (R / δ)) ^ 2 :=
    pow_le_pow_left₀ h2M_nonneg hM_bound 2
  nlinarith [sq_nonneg (R / δ)]

private lemma exists_dyadic_scale {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ j₀ : ℕ, t / 2 < (1 / 2 : ℝ) ^ j₀ ∧ (1 / 2 : ℝ) ^ j₀ ≤ t := by
  have hex : ∃ j : ℕ, (1 / 2 : ℝ) ^ j ≤ t := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one ht0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨j, le_of_lt hj⟩
  classical
  let j₀ : ℕ := Nat.find hex
  have hle : (1 / 2 : ℝ) ^ j₀ ≤ t := Nat.find_spec hex
  have hj₀_ne : j₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hle
    linarith
  have hprev : t < (1 / 2 : ℝ) ^ (j₀ - 1) :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj₀_ne) Nat.one_pos))
  have hpow : (1 / 2 : ℝ) ^ j₀ = (1 / 2 : ℝ) ^ (j₀ - 1) / 2 := by
    have hsucc : j₀ = (j₀ - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀_ne)).symm
    conv_lhs => rw [hsucc, pow_succ]
    ring
  exact ⟨j₀, by linarith, hle⟩

private lemma exists_rpow_le_const {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ → δ ^ α ≤ c := by
  refine ⟨min (1 / 2) (c ^ α⁻¹), lt_min (by norm_num) (Real.rpow_pos_of_pos hc _), ?_⟩
  intro δ hδ0 hδ1
  have hle : δ ≤ c ^ α⁻¹ := (lt_of_lt_of_le hδ1 (min_le_right _ _)).le
  calc δ ^ α ≤ (c ^ α⁻¹) ^ α := Real.rpow_le_rpow (le_of_lt hδ0) hle (le_of_lt hα)
    _ = c ^ (α⁻¹ * α) := (Real.rpow_mul (le_of_lt hc) _ _).symm
    _ = c := by rw [inv_mul_cancel₀ (ne_of_gt hα), Real.rpow_one]

private lemma fiber_nest_shift {V : Finset E}
    {c : ℕ → E → (Fin 3 → ℤ) × (Fin 3 → ℤ)}
    (hc_nest : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w)
    (j₀ j : ℕ) {v w : E} (hv : v ∈ V) (hw : w ∈ V)
    (h : c (j + j₀) v = c (j + j₀) w) : c j₀ v = c j₀ w := by
  induction j with
  | zero => simpa only [Nat.zero_add] using h
  | succ j ih =>
    apply ih
    have hstep : j + 1 + j₀ = (j + j₀) + 1 := by omega
    rw [hstep] at h
    exact hc_nest (j + j₀) v hv w hw h

private lemma sum_fiber_volume_le
    {δ σ ζ : ℝ} (hδ : 0 < δ)
    (hδ_small : 3 * δ ^ σ ≤ 1 / 6) (hδ_r : δ ≤ 3 * δ ^ σ)
    {j₀ : ℕ} (hr₀_lo : δ ^ σ / 2 < (1 / 2 : ℝ) ^ j₀) (hr₀_hi : (1 / 2 : ℝ) ^ j₀ ≤ δ ^ σ)
    {V : Finset E} {Y : E → Set E}
    {c : ℕ → E → (Fin 3 → ℤ) × (Fin 3 → ℤ)}
    (hV_unit : ∀ v ∈ V, ‖v‖ = 1)
    (hV_sep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖)
    (hY_meas : ∀ v ∈ V, MeasurableSet (Y v))
    (hc_diam : ∀ v ∈ V, ∀ w ∈ V, c j₀ v = c j₀ w → ‖w - v‖ ≤ (1 / 2 : ℝ) ^ j₀)
    (hc_card : ∀ v ∈ V, δ ^ ζ * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2 ≤
      ({w | w ∈ V ∧ c j₀ w = c j₀ v}.ncard : ℝ))
    (hb : ∀ x : E, ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w → ‖v - w‖ ≤ 2 * δ ^ σ) :
    let keys := V.image (c j₀)
    let F := fun k => V.filter (fun v => c j₀ v = k)
    let U := fun k => ⋃ v ∈ F k, Y v
    ∑ k ∈ keys, volume (U k) ≤
      ENNReal.ofReal (7200 * δ ^ (-ζ)) * volume (⋃ v ∈ V, Y v) := by
  classical
  intro keys F U
  have hU_meas : ∀ k ∈ keys, MeasurableSet (U k) := fun k _ =>
    MeasurableSet.biUnion (Finset.countable_toSet (F k)) fun v hv =>
      hY_meas v (Finset.mem_filter.mp hv).1
  have hV_meas : MeasurableSet (⋃ v ∈ V, Y v) :=
    MeasurableSet.biUnion (Finset.countable_toSet V) fun v hv => hY_meas v hv
  have hpt : ∀ x : E,
      ∑ k ∈ keys, (U k).indicator (1 : E → ℝ≥0∞) x ≤
        ENNReal.ofReal (7200 * δ ^ (-ζ)) *
          (⋃ v ∈ V, Y v).indicator (1 : E → ℝ≥0∞) x := by
    intro x
    let Kx := keys.filter (fun k => x ∈ U k)
    have hsum_eq : ∑ k ∈ keys, (U k).indicator (1 : E → ℝ≥0∞) x = (Kx.card : ℝ≥0∞) := by
      have h1 : ∑ k ∈ Kx, (1 : ℝ≥0∞) = ∑ k ∈ keys, (U k).indicator (1 : E → ℝ≥0∞) x := by
        dsimp only [Kx]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hx : x ∈ U k
        · rw [if_pos hx, Set.indicator_of_mem hx]; rfl
        · rw [if_neg hx, Set.indicator_of_notMem hx]
      rw [← h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    by_cases hKx : Kx.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hKx
      have hxU₀ : x ∈ U k₀ := (Finset.mem_filter.mp hk₀).2
      rcases Set.mem_iUnion₂.mp hxU₀ with ⟨v₀, hv₀F, hxv₀⟩
      have hv₀V : v₀ ∈ V := (Finset.mem_filter.mp hv₀F).1
      have hxV : x ∈ ⋃ v ∈ V, Y v := Set.mem_iUnion₂.mpr ⟨v₀, hv₀V, hxv₀⟩
      rw [Set.indicator_of_mem hxV, Pi.one_apply, mul_one]
      let W : Finset E := Kx.biUnion F
      have hW_sub : W ⊆ V := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨k, _, hwk⟩
        exact (Finset.mem_filter.mp hwk).1
      have hW_cap : ∀ w ∈ W, ‖w‖ = 1 ∧ ‖w - v₀‖ ≤ 3 * δ ^ σ := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨k, hk, hwk⟩
        have hwV : w ∈ V := (Finset.mem_filter.mp hwk).1
        have hwk_eq : c j₀ w = k := (Finset.mem_filter.mp hwk).2
        have hxUk : x ∈ U k := (Finset.mem_filter.mp hk).2
        rcases Set.mem_iUnion₂.mp hxUk with ⟨vk, hvkF, hxvk⟩
        have hvkV : vk ∈ V := (Finset.mem_filter.mp hvkF).1
        have hvk_eq : c j₀ vk = k := (Finset.mem_filter.mp hvkF).2
        have h1 : ‖w - vk‖ ≤ (1 / 2 : ℝ) ^ j₀ := hc_diam vk hvkV w hwV (hvk_eq.trans hwk_eq.symm)
        have h2 : ‖vk - v₀‖ ≤ 2 * δ ^ σ := hb x vk hvkV v₀ hv₀V hxvk hxv₀
        have htri : ‖w - v₀‖ ≤ ‖w - vk‖ + ‖vk - v₀‖ := by
          have : w - v₀ = (w - vk) + (vk - v₀) := by abel
          rw [this]
          exact norm_add_le _ _
        exact ⟨hV_unit w hwV, by linarith⟩
      have hW_upper : (W.card : ℝ) ≤ 200 * (3 * δ ^ σ / δ) ^ 2 :=
        sphere_cap_card_le (hV_unit v₀ hv₀V) hδ hδ_r hδ_small W hW_cap
          (fun w₁ hw₁ w₂ hw₂ hne => hV_sep w₁ (hW_sub hw₁) w₂ (hW_sub hw₂) hne)
      have hdisj : (Kx : Set _).PairwiseDisjoint F := by
        intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
        exact (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
      have hW_card_sum : W.card = ∑ k ∈ Kx, (F k).card := Finset.card_biUnion hdisj
      have hF_lower : ∀ k ∈ Kx, δ ^ ζ * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2 ≤ ((F k).card : ℝ) := by
        intro k hk
        have hxUk : x ∈ U k := (Finset.mem_filter.mp hk).2
        rcases Set.mem_iUnion₂.mp hxUk with ⟨vk, hvkF, _⟩
        have hvkV : vk ∈ V := (Finset.mem_filter.mp hvkF).1
        have hvk_eq : c j₀ vk = k := (Finset.mem_filter.mp hvkF).2
        have hnc : ({w | w ∈ V ∧ c j₀ w = c j₀ vk}.ncard : ℝ) = ((F k).card : ℝ) := by
          have hset : {w | w ∈ V ∧ c j₀ w = c j₀ vk} = (F k : Set E) := by
            ext w
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, F, hvk_eq]
          rw [hset, Set.ncard_coe_finset]
        rw [← hnc]
        exact hc_card vk hvkV
      have hW_lower : (Kx.card : ℝ) * (δ ^ ζ * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2) ≤ (W.card : ℝ) := by
        rw [hW_card_sum, Nat.cast_sum]
        calc (Kx.card : ℝ) * (δ ^ ζ * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2)
            = ∑ _k ∈ Kx, (δ ^ ζ * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Kx, ((F k).card : ℝ) := Finset.sum_le_sum hF_lower
      have hratio_sq : (3 * δ ^ σ / δ) ^ 2 ≤ 36 * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2 := by
        have h1 : 3 * δ ^ σ / δ ≤ 6 * ((1 / 2 : ℝ) ^ j₀ / δ) := by
          have hnum : 3 * δ ^ σ ≤ 6 * (1 / 2 : ℝ) ^ j₀ := by linarith only [hr₀_lo]
          have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hδ)
          have hrew : 6 * (1 / 2 : ℝ) ^ j₀ / δ = 6 * ((1 / 2 : ℝ) ^ j₀ / δ) := by ring
          linarith only [hdiv, hrew]
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        linarith only [hsq]
      have hr_pos : 0 < ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2 := by positivity
      have hdz_pos : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ ζ
      have hKx_le : (Kx.card : ℝ) ≤ 7200 * δ ^ (-ζ) := by
        have h1 : (Kx.card : ℝ) * (δ ^ ζ * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2) ≤
            7200 * ((1 / 2 : ℝ) ^ j₀ / δ) ^ 2 := by linarith only [hW_lower, hW_upper, hratio_sq]
        have h2 : (Kx.card : ℝ) * δ ^ ζ ≤ 7200 := by nlinarith only [h1, hr_pos]
        rw [Real.rpow_neg (le_of_lt hδ), ← div_eq_mul_inv, le_div_iff₀ hdz_pos]
        exact h2
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hKx_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hKx, Finset.card_empty, Nat.cast_zero]
      exact bot_le
  have hint := lintegral_mono (μ := volume) hpt
  rw [lintegral_finsetSum keys (fun k hk => measurable_one.indicator (hU_meas k hk)),
    lintegral_const_mul _ (measurable_one.indicator hV_meas),
    lintegral_indicator_one hV_meas] at hint
  have hsum_ind : ∑ k ∈ keys, ∫⁻ a, (U k).indicator (1 : E → ℝ≥0∞) a =
      ∑ k ∈ keys, volume (U k) :=
    Finset.sum_congr rfl fun k hk => lintegral_indicator_one (hU_meas k hk)
  rwa [hsum_ind] at hint

private lemma heavy_fiber_unscale
    {ε σ δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {j₀ : ℕ} (hr₀_hi : (1 / 2 : ℝ) ^ j₀ ≤ δ ^ σ)
    {v₀ p₀ : E} (hu' : ‖v₀‖ = 1) {cardF : ℕ} {U : Set E}
    (hQ_res : ENNReal.ofReal (((64 * (1 / 2 : ℝ) ^ j₀)⁻¹ / 2 * δ) ^ ε * (cardF : ℝ) *
        ((64 * (1 / 2 : ℝ) ^ j₀)⁻¹ / 2 * δ) ^ 2) ≤
      volume ((fun x => anisoMap v₀ (64 * (1 / 2 : ℝ) ^ j₀) (x - p₀)) '' U)) :
    ENNReal.ofReal (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) * (cardF : ℝ) * δ ^ 2) ≤
      volume U := by
  set r₀ : ℝ := (1 / 2 : ℝ) ^ j₀
  set s : ℝ := 64 * r₀
  set δ' : ℝ := (s⁻¹ / 2) * δ
  have hr₀_pos : 0 < r₀ := by positivity
  have hs_pos : 0 < s := by positivity
  rw [anisoAffine_volume_image hu' hs_pos p₀] at hQ_res
  have hmul_scale : ENNReal.ofReal (8 * s ^ 2) * ENNReal.ofReal (δ' ^ ε * (cardF : ℝ) * δ' ^ 2) ≤
      ENNReal.ofReal (8 * s ^ 2) * (ENNReal.ofReal ((1 / 8 : ℝ) * s⁻¹ ^ 2) * volume U) :=
    mul_le_mul_of_nonneg_left hQ_res bot_le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hmul_scale
  have hcancel : (8 * s ^ 2) * ((1 / 8 : ℝ) * s⁻¹ ^ 2) = 1 := by
    field_simp [ne_of_gt hs_pos]
  rw [hcancel, ENNReal.ofReal_one, one_mul] at hmul_scale
  refine le_trans ?_ hmul_scale
  apply ENNReal.ofReal_le_ofReal
  have hδ'_ge : (1 / 128 : ℝ) * δ ^ (1 - σ) ≤ δ' := by
    have h1 : δ ^ (1 - σ) = δ / δ ^ σ := by rw [Real.rpow_sub hδ, Real.rpow_one]
    rw [h1]
    dsimp only [δ', s]
    have h2 : (1 / 128 : ℝ) * (δ / δ ^ σ) = δ / (128 * δ ^ σ) := by ring
    have h3 : (64 * r₀)⁻¹ / 2 * δ = δ / (128 * r₀) := by field_simp [ne_of_gt hr₀_pos]; ring
    rw [h2, h3]
    exact div_le_div_of_nonneg_left (le_of_lt hδ) (by positivity) (by linarith only [hr₀_hi])
  have hδ'_pow : (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) ≤ δ' ^ ε := by
    calc (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε)
        = (1 / 128 : ℝ) ^ ε * (δ ^ (1 - σ)) ^ ε := by rw [Real.rpow_mul (le_of_lt hδ)]
      _ = ((1 / 128 : ℝ) * δ ^ (1 - σ)) ^ ε :=
          (Real.mul_rpow (by norm_num) (le_of_lt (Real.rpow_pos_of_pos hδ _))).symm
      _ ≤ δ' ^ ε := Real.rpow_le_rpow (by positivity) hδ'_ge (le_of_lt hε)
  have hsq_eq : (8 * s ^ 2) * (δ' ^ ε * (cardF : ℝ) * δ' ^ 2) =
      2 * δ' ^ ε * (cardF : ℝ) * δ ^ 2 := by
    dsimp only [δ']
    field_simp [ne_of_gt hs_pos]
    ring
  rw [hsq_eq]
  have hnonneg : 0 ≤ 2 * (cardF : ℝ) * δ ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_right hδ'_pow hnonneg
  linarith only [hm]

private lemma heavy_fiber_volume_lower
    {ε ζ_ε η_ε δ₀_ε σ ζ η δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    {j₀ : ℕ} (hr₀_hi : (1 / 2 : ℝ) ^ j₀ ≤ δ ^ σ)
    (hr₀_small : (1 / 2 : ℝ) ^ j₀ ≤ 1 / 1000)
    (hδ'_lt : (64 * (1 / 2 : ℝ) ^ j₀)⁻¹ / 2 * δ < δ₀_ε)
    (hδ'_eta : ((64 * (1 / 2 : ℝ) ^ j₀)⁻¹ / 2 * δ) ^ η_ε ≤ δ ^ η / 4)
    (hδ'_zeta : ((64 * (1 / 2 : ℝ) ^ j₀)⁻¹ / 2 * δ) ^ ζ_ε ≤ δ ^ ζ / 16384)
    (hQ_est : ∀ δ' : ℝ, 0 < δ' → δ' < δ₀_ε →
      ∀ (u' : E) (V' : Finset E) (a' : E → E) (Y' : E → Set E)
        (c' : ℕ → E → (Fin 3 → ℤ) × (Fin 3 → ℤ)),
        ‖u'‖ = 1 →
        (∀ v ∈ V', ‖v‖ = 1 ∧ v ∈ Metric.closedBall u' (1 / 10 : ℝ)) →
        (∀ v ∈ V', ∀ w ∈ V', v ≠ w → δ' ≤ ‖v - w‖) →
        (∀ v ∈ V', a' v ∈ Metric.closedBall (0 : E) 2) →
        (∀ v ∈ V', MeasurableSet (Y' v) ∧
          Y' v ⊆ Metric.thickening δ' (affineSegment ℝ (a' v) (a' v + v))) →
        ENNReal.ofReal (δ' ^ η_ε * (V'.card : ℝ) * δ' ^ 2) ≤ ∑ v ∈ V', volume (Y' v) →
        (∀ j : ℕ, ∀ v ∈ V', ∀ w ∈ V', c' (j + 1) v = c' (j + 1) w → c' j v = c' j w) →
        (∀ j : ℕ, ∀ v ∈ V', ∀ w ∈ V', c' j v = c' j w →
          ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a' w - a' v‖ ≤ (1 / 2) ^ j) →
        (∀ j : ℕ, ∀ v ∈ V', δ' ^ ζ_ε * ((1 / 2) ^ j / δ') ^ 2 ≤
          ({w | w ∈ V' ∧ c' j w = c' j v}.ncard : ℝ)) →
        True → ENNReal.ofReal (δ' ^ ε * (V'.card : ℝ) * δ' ^ 2) ≤ volume (⋃ v ∈ V', Y' v))
    {V : Finset E} {a : E → E} {Y : E → Set E}
    {c : ℕ → E → (Fin 3 → ℤ) × (Fin 3 → ℤ)}
    (hV_unit : ∀ v ∈ V, ‖v‖ = 1)
    (hV_sep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧
      Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)))
    (hc_nest : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w)
    (hc_diam : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
      ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j)
    (hc_card : ∀ j : ℕ, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
      ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ))
    {k : (Fin 3 → ℤ) × (Fin 3 → ℤ)}
    (hk_ne : (V.filter (fun v => c j₀ v = k)).Nonempty)
    (hk_heavy : ENNReal.ofReal ((δ ^ η / 2) * ((V.filter (fun v => c j₀ v = k)).card : ℝ) * δ ^ 2) ≤
      ∑ v ∈ V.filter (fun v => c j₀ v = k), volume (Y v)) :
    ENNReal.ofReal (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) *
        ((V.filter (fun v => c j₀ v = k)).card : ℝ) * δ ^ 2) ≤
      volume (⋃ v ∈ V.filter (fun v => c j₀ v = k), Y v) := by
  classical
  set F : Finset E := V.filter (fun v => c j₀ v = k)
  set r₀ : ℝ := (1 / 2 : ℝ) ^ j₀
  set s : ℝ := 64 * r₀
  set δ' : ℝ := (s⁻¹ / 2) * δ
  have hr₀_pos : 0 < r₀ := by positivity
  have hs_pos : 0 < s := by positivity
  have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith only [hr₀_small]
  have hδ'_pos : 0 < δ' := by positivity
  obtain ⟨v₀, hv₀F⟩ := hk_ne
  have hv₀V : v₀ ∈ V := (Finset.mem_filter.mp hv₀F).1
  have hv₀_eq : c j₀ v₀ = k := (Finset.mem_filter.mp hv₀F).2
  have hu' : ‖v₀‖ = 1 := hV_unit v₀ hv₀V
  let p₀ : E := a v₀
  let Φ : E → E := fun x => anisoMap v₀ s (x - p₀)
  let ψ : E → E := psi v₀ s
  have hF_sub : ∀ v ∈ F, v ∈ V := fun v hv => (Finset.mem_filter.mp hv).1
  have hF_dist : ∀ v ∈ F, ‖v - v₀‖ ≤ r₀ ∧ ‖a v - p₀‖ ≤ r₀ := by
    intro v hv
    have heq : c j₀ v₀ = c j₀ v := hv₀_eq.trans (Finset.mem_filter.mp hv).2.symm
    exact hc_diam j₀ v₀ hv₀V v (hF_sub v hv) heq
  have hψ_inj : Set.InjOn ψ F := by
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    have hlow := psi_lip_lower hu' (hV_unit v₁ (hF_sub v₁ hv₁)) (hV_unit v₂ (hF_sub v₂ hv₂))
      hr₀_pos hr₀_small (hF_dist v₁ hv₁).1 (hF_dist v₂ hv₂).1
    have hsep := hV_sep v₁ (hF_sub v₁ hv₁) v₂ (hF_sub v₂ hv₂) hne
    have hnorm_pos : 0 < ‖v₁ - v₂‖ := hδ.trans_le hsep
    dsimp only [ψ, s] at heq
    rw [heq, sub_self, norm_zero] at hlow
    have hpos : 0 < (1 / 2 : ℝ) * (64 * r₀)⁻¹ * ‖v₁ - v₂‖ := by positivity
    linarith only [hlow, hpos]
  let F' : Finset E := F.image ψ
  have hcard_F' : F'.card = F.card := Finset.card_image_of_injOn hψ_inj
  let inv : E → E := fun w => if h : ∃ v ∈ F, ψ v = w then Classical.choose h else v₀
  have hinv_mem : ∀ w ∈ F', inv w ∈ F ∧ ψ (inv w) = w := by
    intro w hw
    have hex : ∃ v ∈ F, ψ v = w := Finset.mem_image.mp hw
    dsimp only [inv]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hinv_ψ : ∀ v ∈ F, inv (ψ v) = v := by
    intro v hv
    have hm := hinv_mem (ψ v) (Finset.mem_image_of_mem ψ hv)
    exact hψ_inj hm.1 hv hm.2
  let a' : E → E := fun w => anisoMap v₀ s (a (inv w) - p₀)
  let Y' : E → Set E := fun w => Φ '' Y (inv w)
  let c' : ℕ → E → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun j w => c (j + j₀) (inv w)
  have h1_cap : ∀ w ∈ F', ‖w‖ = 1 ∧ w ∈ Metric.closedBall v₀ (1 / 10 : ℝ) := by
    intro w hw
    obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hw
    exact psi_unit_and_cap hu' (hV_unit v (hF_sub v hvF)) hr₀_pos hr₀_small (hF_dist v hvF).1
  have h2_sep : ∀ w₁ ∈ F', ∀ w₂ ∈ F', w₁ ≠ w₂ → δ' ≤ ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂ hne
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
    have hvne : v₁ ≠ v₂ := fun h => hne (congrArg ψ h)
    have hlow := psi_lip_lower hu' (hV_unit v₁ (hF_sub v₁ hv₁)) (hV_unit v₂ (hF_sub v₂ hv₂))
      hr₀_pos hr₀_small (hF_dist v₁ hv₁).1 (hF_dist v₂ hv₂).1
    have hsep := hV_sep v₁ (hF_sub v₁ hv₁) v₂ (hF_sub v₂ hv₂) hvne
    dsimp only [δ', ψ, s]
    nlinarith only [hlow, hsep, inv_pos.mpr hs_pos]
  have h3_a' : ∀ w ∈ F', a' w ∈ Metric.closedBall (0 : E) 2 := by
    intro w hw
    have hm := hinv_mem w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := anisoMap_norm_le hu' hs_pos hs_le1 (a (inv w) - p₀)
    have h2 := (hF_dist (inv w) hm.1).2
    have h3 : (s⁻¹ / 2) * r₀ = 1 / 128 := by dsimp only [s]; field_simp [ne_of_gt hr₀_pos]; ring
    have h4 : (s⁻¹ / 2) * ‖a (inv w) - p₀‖ ≤ (s⁻¹ / 2) * r₀ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h1, h3, h4]
  have h4_Y' : ∀ w ∈ F', MeasurableSet (Y' w) ∧
      Y' w ⊆ Metric.thickening δ' (affineSegment ℝ (a' w) (a' w + w)) := by
    intro w hw
    have hm := hinv_mem w hw
    have hvV := hF_sub (inv w) hm.1
    refine ⟨anisoAffine_measurableSet_image hu' hs_pos p₀ (hY (inv w) hvV).1, ?_⟩
    have hsub := rescaled_tube_subset (p₀ := p₀) hu' (hV_unit (inv w) hvV) hr₀_pos hr₀_small
      (hF_dist (inv w) hm.1).1 (hY (inv w) hvV).2
    have hw_eq : psi v₀ (64 * (1 / 2 : ℝ) ^ j₀) (inv w) = w := hm.2
    simpa only [Y', Φ, a', δ', s, r₀, hw_eq] using hsub
  have h5_vol : ENNReal.ofReal (δ' ^ η_ε * (F'.card : ℝ) * δ' ^ 2) ≤ ∑ w ∈ F', volume (Y' w) := by
    have hsum : ∑ w ∈ F', volume (Y' w) =
        ENNReal.ofReal ((1 / 8 : ℝ) * s⁻¹ ^ 2) * ∑ v ∈ F, volume (Y v) := by
      rw [Finset.sum_image hψ_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      dsimp only [Y', Φ]
      rw [hinv_ψ v hv, anisoAffine_volume_image hu' hs_pos p₀ (Y v)]
    rw [hsum, hcard_F']
    have hmul : ENNReal.ofReal ((1 / 8 : ℝ) * s⁻¹ ^ 2) *
        ENNReal.ofReal ((δ ^ η / 2) * (F.card : ℝ) * δ ^ 2) ≤
        ENNReal.ofReal ((1 / 8 : ℝ) * s⁻¹ ^ 2) * ∑ v ∈ F, volume (Y v) :=
      mul_le_mul_of_nonneg_left hk_heavy bot_le
    refine le_trans ?_ hmul
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have halg : (1 / 8 : ℝ) * s⁻¹ ^ 2 * ((δ ^ η / 2) * (F.card : ℝ) * δ ^ 2) =
        (δ ^ η / 4) * (F.card : ℝ) * δ' ^ 2 := by dsimp only [δ']; ring
    rw [halg]
    have hfac : 0 ≤ (F.card : ℝ) * δ' ^ 2 := by positivity
    have hmul_r := mul_le_mul_of_nonneg_right hδ'_eta hfac
    linarith only [hmul_r]
  have h6_nest : ∀ j : ℕ, ∀ w₁ ∈ F', ∀ w₂ ∈ F',
      c' (j + 1) w₁ = c' (j + 1) w₂ → c' j w₁ = c' j w₂ := by
    intro j w₁ hw₁ w₂ hw₂ heq
    have hm1 := hinv_mem w₁ hw₁
    have hm2 := hinv_mem w₂ hw₂
    dsimp only [c'] at heq ⊢
    have hstep : j + 1 + j₀ = (j + j₀) + 1 := by omega
    rw [hstep] at heq
    exact hc_nest (j + j₀) (inv w₁) (hF_sub _ hm1.1) (inv w₂) (hF_sub _ hm2.1) heq
  have h7_diam : ∀ j : ℕ, ∀ w₁ ∈ F', ∀ w₂ ∈ F', c' j w₁ = c' j w₂ →
      ‖w₂ - w₁‖ ≤ (1 / 2 : ℝ) ^ j ∧ ‖a' w₂ - a' w₁‖ ≤ (1 / 2 : ℝ) ^ j := by
    intro j w₁ hw₁ w₂ hw₂ heq
    have hm1 := hinv_mem w₁ hw₁
    have hm2 := hinv_mem w₂ hw₂
    have hv1 := hF_sub (inv w₁) hm1.1
    have hv2 := hF_sub (inv w₂) hm2.1
    have hd := hc_diam (j + j₀) (inv w₁) hv1 (inv w₂) hv2 heq
    have hpow : (1 / 2 : ℝ) ^ (j + j₀) = (1 / 2 : ℝ) ^ j * r₀ := by rw [pow_add]
    rw [hpow] at hd
    constructor
    · have hup := psi_lip_upper hu' (hV_unit _ hv2) (hV_unit _ hv1) hr₀_pos hr₀_small
        (hF_dist _ hm2.1).1 (hF_dist _ hm1.1).1
      have hm1' : psi v₀ (64 * r₀) (inv w₁) = w₁ := hm1.2
      have hm2' : psi v₀ (64 * r₀) (inv w₂) = w₂ := hm2.2
      rw [hm2', hm1'] at hup
      have hsr : 3 * (64 * r₀)⁻¹ * ((1 / 2 : ℝ) ^ j * r₀) = (3 / 64 : ℝ) * (1 / 2 : ℝ) ^ j := by
        field_simp [ne_of_gt hr₀_pos]
      have h2 : 3 * (64 * r₀)⁻¹ * ‖inv w₂ - inv w₁‖ ≤ 3 * (64 * r₀)⁻¹ * ((1 / 2 : ℝ) ^ j * r₀) :=
        mul_le_mul_of_nonneg_left hd.1 (by positivity)
      have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      linarith only [hup, h2, hsr, hp0]
    · have hsub : a' w₂ - a' w₁ = anisoMap v₀ s (a (inv w₂) - a (inv w₁)) := by
        dsimp only [a']
        rw [← map_sub]
        congr 1
        abel
      rw [hsub]
      have h1 := anisoMap_norm_le hu' hs_pos hs_le1 (a (inv w₂) - a (inv w₁))
      have h2 : (s⁻¹ / 2) * ‖a (inv w₂) - a (inv w₁)‖ ≤ (s⁻¹ / 2) * ((1 / 2 : ℝ) ^ j * r₀) :=
        mul_le_mul_of_nonneg_left hd.2 (by positivity)
      have hsr : (s⁻¹ / 2) * ((1 / 2 : ℝ) ^ j * r₀) = (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ j := by
        dsimp only [s]; field_simp [ne_of_gt hr₀_pos]; ring
      have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      linarith only [h1, h2, hsr, hp0]
  have h8_card : ∀ j : ℕ, ∀ w ∈ F', δ' ^ ζ_ε * ((1 / 2 : ℝ) ^ j / δ') ^ 2 ≤
      ({w' | w' ∈ F' ∧ c' j w' = c' j w}.ncard : ℝ) := by
    intro j w hw
    have hm := hinv_mem w hw
    have hvF := hm.1
    have hvV := hF_sub (inv w) hvF
    have hset_eq : {w' | w' ∈ F' ∧ c' j w' = c' j w} =
        ψ '' {v | v ∈ V ∧ c (j + j₀) v = c (j + j₀) (inv w)} := by
      ext y
      constructor
      · rintro ⟨hyF', hyc⟩
        have hmy := hinv_mem y hyF'
        exact ⟨inv y, ⟨hF_sub _ hmy.1, hyc⟩, hmy.2⟩
      · rintro ⟨v, ⟨hvV', hvc⟩, rfl⟩
        have hvj0 : c j₀ v = c j₀ (inv w) := fiber_nest_shift hc_nest j₀ j hvV' hvV hvc
        have hvF' : v ∈ F :=
          Finset.mem_filter.mpr ⟨hvV', hvj0.trans (Finset.mem_filter.mp hvF).2⟩
        refine ⟨Finset.mem_image_of_mem ψ hvF', ?_⟩
        dsimp only [c']
        rw [hinv_ψ v hvF']
        exact hvc
    have hsub_F : {v | v ∈ V ∧ c (j + j₀) v = c (j + j₀) (inv w)} ⊆ (F : Set E) := by
      intro v hv
      have hvj0 := fiber_nest_shift hc_nest j₀ j hv.1 hvV hv.2
      exact Finset.mem_filter.mpr ⟨hv.1, hvj0.trans (Finset.mem_filter.mp hvF).2⟩
    rw [hset_eq, (hψ_inj.mono hsub_F).ncard_image]
    have hbase := hc_card (j + j₀) (inv w) hvV
    refine le_trans ?_ hbase
    have hpow : (1 / 2 : ℝ) ^ (j + j₀) = (1 / 2 : ℝ) ^ j * r₀ := by rw [pow_add]
    rw [hpow]
    have halg : ((1 / 2 : ℝ) ^ j * r₀ / δ) ^ 2 = (1 / 16384 : ℝ) * ((1 / 2 : ℝ) ^ j / δ') ^ 2 := by
      dsimp only [δ', s]
      field_simp [ne_of_gt hδ, ne_of_gt hr₀_pos]
      ring
    rw [halg]
    have hfac : 0 ≤ ((1 / 2 : ℝ) ^ j / δ') ^ 2 := by positivity
    have hm_r := mul_le_mul_of_nonneg_right hδ'_zeta hfac
    linarith only [hm_r]
  have hQ_res := hQ_est δ' hδ'_pos hδ'_lt v₀ F' a' Y' c' hu' h1_cap h2_sep h3_a' h4_Y' h5_vol
    h6_nest h7_diam h8_card trivial
  have hunion_eq : (⋃ w ∈ F', Y' w) = Φ '' (⋃ v ∈ F, Y v) := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, _, ⟨hw, rfl⟩, ⟨x, hx, rfl⟩⟩
      exact ⟨x, Set.mem_iUnion₂.mpr ⟨inv w, (hinv_mem w hw).1, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨v, hvF, hxv⟩
      refine Set.mem_iUnion₂.mpr ⟨ψ v, Finset.mem_image_of_mem ψ hvF, ?_⟩
      dsimp only [Y']
      rw [hinv_ψ v hvF]
      exact ⟨x, hxv, rfl⟩
  rw [hunion_eq, hcard_F'] at hQ_res
  exact heavy_fiber_unscale hε hδ hr₀_hi hu' hQ_res

private lemma heavy_split_card_lower
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ_le1 : δ ≤ 1)
    {V : Finset E} {a : E → E} {Y : E → Set E}
    {c : ℕ → E → (Fin 3 → ℤ) × (Fin 3 → ℤ)} (j₀ : ℕ)
    (hV_unit : ∀ v ∈ V, ‖v‖ = 1)
    (hY_sub : ∀ v ∈ V, Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)))
    (hvol : ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v)) :
    let keys := V.image (c j₀)
    let F := fun k => V.filter (fun v => c j₀ v = k)
    let H := keys.filter (fun k =>
      ENNReal.ofReal ((δ ^ η / 2) * ((F k).card : ℝ) * δ ^ 2) ≤ ∑ v ∈ F k, volume (Y v))
    (δ ^ η / (2 * cTube)) * (V.card : ℝ) ≤ ∑ k ∈ H, ((F k).card : ℝ) := by
  classical
  intro keys F H
  let L := keys.filter (fun k =>
    ¬ (ENNReal.ofReal ((δ ^ η / 2) * ((F k).card : ℝ) * δ ^ 2) ≤ ∑ v ∈ F k, volume (Y v)))
  have hpart_vol : ∑ v ∈ V, volume (Y v) = ∑ k ∈ keys, ∑ v ∈ F k, volume (Y v) := by
    simpa only [keys, F] using (Finset.sum_fiberwise_of_maps_to (s := V) (t := keys)
      (g := c j₀) (fun v hv => Finset.mem_image_of_mem (c j₀) hv) (fun v => volume (Y v))).symm
  have hpart_card : V.card = ∑ k ∈ keys, (F k).card := by
    simpa only [keys, F, Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_fiberwise_of_maps_to (s := V) (t := keys)
        (g := c j₀) (fun v hv => Finset.mem_image_of_mem (c j₀) hv) (fun _ => (1 : ℕ))).symm
  have hlight_le : ∑ k ∈ L, ∑ v ∈ F k, volume (Y v) ≤
      ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) := by
    calc ∑ k ∈ L, ∑ v ∈ F k, volume (Y v)
        ≤ ∑ k ∈ L, ENNReal.ofReal ((δ ^ η / 2) * ((F k).card : ℝ) * δ ^ 2) :=
          Finset.sum_le_sum fun k hk => le_of_not_ge (Finset.mem_filter.mp hk).2
      _ = ENNReal.ofReal (∑ k ∈ L, ((δ ^ η / 2) * ((F k).card : ℝ) * δ ^ 2)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
      _ ≤ ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hL_card : ∑ k ∈ L, ((F k).card : ℝ) ≤ (V.card : ℝ) := by
            rw [hpart_card, Nat.cast_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
          have hpull : (∑ k ∈ L, ((δ ^ η / 2) * ((F k).card : ℝ) * δ ^ 2)) =
              (δ ^ η / 2) * (∑ k ∈ L, ((F k).card : ℝ)) * δ ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hpull]
          have hfac : 0 ≤ (δ ^ η / 2) * δ ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_right hL_card hfac
          linarith only [hm]
  have hheavy_vol : ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) ≤
      ∑ k ∈ H, ∑ v ∈ F k, volume (Y v) := by
    have hsplit : ∑ k ∈ keys, ∑ v ∈ F k, volume (Y v) =
        (∑ k ∈ H, ∑ v ∈ F k, volume (Y v)) + ∑ k ∈ L, ∑ v ∈ F k, volume (Y v) :=
      (Finset.sum_filter_add_sum_filter_not keys _ _).symm
    have htot : ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) +
        ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) ≤
        (∑ k ∈ H, ∑ v ∈ F k, volume (Y v)) +
        ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) := by
      have hdouble : ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) +
          ENNReal.ofReal ((δ ^ η / 2) * (V.card : ℝ) * δ ^ 2) =
          ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      rw [hdouble]
      exact hvol.trans (by rw [hpart_vol, hsplit]; exact add_le_add le_rfl hlight_le)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htot
  have hcT := cTube_pos
  have hupper : ∑ k ∈ H, ∑ v ∈ F k, volume (Y v) ≤
      ENNReal.ofReal (cTube * (∑ k ∈ H, ((F k).card : ℝ)) * δ ^ 2) := by
    calc ∑ k ∈ H, ∑ v ∈ F k, volume (Y v)
        ≤ ∑ k ∈ H, ∑ _v ∈ F k, ENNReal.ofReal (cTube * δ ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun v hv =>
            tube_volume_le hδ0 hδ_le1 (hV_unit v (Finset.mem_filter.mp hv).1)
              (hY_sub v (Finset.mem_filter.mp hv).1)
      _ = ∑ k ∈ H, ENNReal.ofReal (cTube * ((F k).card : ℝ) * δ ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
      _ = ENNReal.ofReal (∑ k ∈ H, (cTube * ((F k).card : ℝ) * δ ^ 2)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
      _ = ENNReal.ofReal (cTube * (∑ k ∈ H, ((F k).card : ℝ)) * δ ^ 2) := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
  have hcomb := hheavy_vol.trans hupper
  have hsum_nonneg : (0 : ℝ) ≤ ∑ k ∈ H, ((F k).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (le_of_lt hcT) hsum_nonneg) (sq_nonneg δ))] at hcomb
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h1 : (δ ^ η / 2) * (V.card : ℝ) ≤ cTube * (∑ k ∈ H, ((F k).card : ℝ)) := by
    nlinarith only [hcomb, hδ2]
  have h2 : (δ ^ η / (2 * cTube)) * (V.card : ℝ) = ((δ ^ η / 2) * (V.card : ℝ)) / cTube := by
    field_simp [ne_of_gt hcT]
  rw [h2, div_le_iff₀ hcT]
  linarith only [h1]

end Kakeya3DNarrowH3Aux

theorem OMA.solution :
    OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  classical
  open Kakeya3DNarrowH3Aux MeasureTheory Filter Metric Set Finset in
  intro ε hε hQ σ hσ0 hσ1 ε₁ hε₁
  rcases hQ with ⟨ζ_ε, hζ_ε, η_ε, hη_ε, δ₀_ε, hδ₀_ε, hQ_est⟩
  let gap : ℝ := ε₁ - (1 - σ) * ε
  have hgap : 0 < gap := sub_pos.mpr hε₁
  let ζ : ℝ := min ((1 - σ) * ζ_ε / 2) (gap / 4)
  let η : ℝ := min ((1 - σ) * η_ε / 2) (gap / 4)
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hζ_pos : 0 < ζ := lt_min (by positivity) (by positivity)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_rpow_le_const hσ0 (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_rpow_le_const h1σ (half_pos hδ₀_ε)
  have hη_diff : 0 < (1 - σ) * η_ε - η := by
    have hle : η ≤ (1 - σ) * η_ε / 2 := min_le_left _ _
    have hpos : 0 < (1 - σ) * η_ε := mul_pos h1σ hη_ε
    linarith only [hle, hpos]
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := exists_rpow_le_const hη_diff (by norm_num : (0 : ℝ) < 1 / 4)
  have hζ_diff : 0 < (1 - σ) * ζ_ε - ζ := by
    have hle : ζ ≤ (1 - σ) * ζ_ε / 2 := min_le_left _ _
    have hpos : 0 < (1 - σ) * ζ_ε := mul_pos h1σ hζ_ε
    linarith only [hle, hpos]
  obtain ⟨δ₄, hδ₄_pos, hδ₄⟩ := exists_rpow_le_const hζ_diff (by norm_num : (0 : ℝ) < 1 / 16384)
  let C_final : ℝ := (1 / 128 : ℝ) ^ ε / (7200 * cTube)
  have hC_final : 0 < C_final := by
    dsimp only [C_final]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) ε) (mul_pos (by norm_num) cTube_pos)
  obtain ⟨δ₅, hδ₅_pos, hδ₅⟩ := exists_rpow_le_const (half_pos hgap) hC_final
  let δ₀ : ℝ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min δ₅ (1 / 2))
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨ζ, hζ_pos, η, hη_pos, δ₀, hδ₀_pos, ?_⟩
  intro δ hδ0 hδ_lt _u V a Y c _hu hV_cap hV_sep _ha hY hvol hc_nest hc_diam hc_card hb
  by_cases hV_emp : V = ∅
  · rw [hV_emp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  have hδ_le1 : δ ≤ 1 := by
    have hlt : δ < 1 / 2 := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hlt]
  have hδ_lt1 : δ < δ₁ :=
    lt_of_lt_of_le hδ_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_lt2 : δ < δ₂ :=
    lt_of_lt_of_le hδ_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ_lt3 : δ < δ₃ :=
    lt_of_lt_of_le hδ_lt (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt4 : δ < δ₄ :=
    lt_of_lt_of_le hδ_lt (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_lt5 : δ < δ₅ :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hδσ_small : δ ^ σ ≤ 1 / 1000 := hδ₁ δ hδ0 hδ_lt1
  have hδσ_pos : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ0 σ
  obtain ⟨j₀, hr₀_lo, hr₀_hi⟩ := exists_dyadic_scale hδσ_pos (by linarith only [hδσ_small])
  set r₀ : ℝ := (1 / 2 : ℝ) ^ j₀
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_small : r₀ ≤ 1 / 1000 := hr₀_hi.trans hδσ_small
  have hδ'_le : (64 * r₀)⁻¹ / 2 * δ ≤ δ ^ (1 - σ) := by
    have h1 : δ ^ (1 - σ) = δ / δ ^ σ := by rw [Real.rpow_sub hδ0, Real.rpow_one]
    have h2 : (64 * r₀)⁻¹ / 2 * δ = δ / (128 * r₀) := by field_simp [ne_of_gt hr₀_pos]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (le_of_lt hδ0) hδσ_pos (by linarith only [hr₀_lo, hδσ_pos])
  have hδ'_lt : (64 * r₀)⁻¹ / 2 * δ < δ₀_ε := by
    have h2 := hδ₂ δ hδ0 hδ_lt2
    linarith only [hδ'_le, h2, hδ₀_ε]
  have hδ'_eta : ((64 * r₀)⁻¹ / 2 * δ) ^ η_ε ≤ δ ^ η / 4 := by
    have h1 : ((64 * r₀)⁻¹ / 2 * δ) ^ η_ε ≤ (δ ^ (1 - σ)) ^ η_ε :=
      Real.rpow_le_rpow (by positivity) hδ'_le (le_of_lt hη_ε)
    rw [← Real.rpow_mul (le_of_lt hδ0)] at h1
    have h2 : δ ^ ((1 - σ) * η_ε) = δ ^ ((1 - σ) * η_ε - η) * δ ^ η := by
      rw [← Real.rpow_add hδ0]; congr 1; ring
    rw [h2] at h1
    have h3 := hδ₃ δ hδ0 hδ_lt3
    have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.rpow_pos_of_pos hδ0 η))
    linarith only [h1, h4]
  have hδ'_zeta : ((64 * r₀)⁻¹ / 2 * δ) ^ ζ_ε ≤ δ ^ ζ / 16384 := by
    have h1 : ((64 * r₀)⁻¹ / 2 * δ) ^ ζ_ε ≤ (δ ^ (1 - σ)) ^ ζ_ε :=
      Real.rpow_le_rpow (by positivity) hδ'_le (le_of_lt hζ_ε)
    rw [← Real.rpow_mul (le_of_lt hδ0)] at h1
    have h2 : δ ^ ((1 - σ) * ζ_ε) = δ ^ ((1 - σ) * ζ_ε - ζ) * δ ^ ζ := by
      rw [← Real.rpow_add hδ0]; congr 1; ring
    rw [h2] at h1
    have h3 := hδ₄ δ hδ0 hδ_lt4
    have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.rpow_pos_of_pos hδ0 ζ))
    linarith only [h1, h4]
  let keys := V.image (c j₀)
  let F := fun k => V.filter (fun v => c j₀ v = k)
  let U := fun k => ⋃ v ∈ F k, Y v
  have hδ_r : δ ≤ 3 * δ ^ σ := by
    have h1 : δ ^ (1 : ℝ) ≤ δ ^ σ := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ_le1 (le_of_lt hσ1)
    rw [Real.rpow_one] at h1
    linarith only [h1, hδσ_pos]
  have hmult : ∑ k ∈ keys, volume (U k) ≤
      ENNReal.ofReal (7200 * δ ^ (-ζ)) * volume (⋃ v ∈ V, Y v) :=
    sum_fiber_volume_le hδ0 (by linarith only [hδσ_small]) hδ_r hr₀_lo hr₀_hi
      (fun v hv => (hV_cap v hv).1) hV_sep (fun v hv => (hY v hv).1)
      (fun v hv w hw h => (hc_diam j₀ v hv w hw h).1) (hc_card j₀) hb
  let H := keys.filter (fun k =>
    ENNReal.ofReal ((δ ^ η / 2) * ((F k).card : ℝ) * δ ^ 2) ≤ ∑ v ∈ F k, volume (Y v))
  have hheavy_card : (δ ^ η / (2 * cTube)) * (V.card : ℝ) ≤ ∑ k ∈ H, ((F k).card : ℝ) :=
    heavy_split_card_lower hδ0 hδ_le1 j₀ (fun v hv => (hV_cap v hv).1)
      (fun v hv => (hY v hv).2) hvol
  have hsum_H : ENNReal.ofReal (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) *
      (∑ k ∈ H, ((F k).card : ℝ)) * δ ^ 2) ≤ ∑ k ∈ H, volume (U k) := by
    have hrew : 2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) * (∑ k ∈ H, ((F k).card : ℝ)) * δ ^ 2 =
        ∑ k ∈ H, (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) * ((F k).card : ℝ) * δ ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hrew, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_keys : k ∈ keys := (Finset.mem_filter.mp hk).1
    have hk_heavy : ENNReal.ofReal ((δ ^ η / 2) * ((F k).card : ℝ) * δ ^ 2) ≤
        ∑ v ∈ F k, volume (Y v) := (Finset.mem_filter.mp hk).2
    obtain ⟨v, hvV, hvk⟩ := Finset.mem_image.mp hk_keys
    have hk_ne : (F k).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hvV, hvk⟩⟩
    exact heavy_fiber_volume_lower hε hδ0 hr₀_hi hr₀_small hδ'_lt
      hδ'_eta hδ'_zeta hQ_est (fun v hv => (hV_cap v hv).1) hV_sep hY hc_nest hc_diam hc_card
      hk_ne hk_heavy
  have hH_le_keys : ∑ k ∈ H, volume (U k) ≤ ∑ k ∈ keys, volume (U k) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcomb := (hsum_H.trans hH_le_keys).trans hmult
  have hdiv : ENNReal.ofReal ((1 / 7200 : ℝ) * δ ^ ζ) *
      ENNReal.ofReal (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) *
        (∑ k ∈ H, ((F k).card : ℝ)) * δ ^ 2) ≤
      ENNReal.ofReal ((1 / 7200 : ℝ) * δ ^ ζ) *
        (ENNReal.ofReal (7200 * δ ^ (-ζ)) * volume (⋃ v ∈ V, Y v)) :=
    mul_le_mul_of_nonneg_left hcomb bot_le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hdiv
  have hcancel : (1 / 7200 : ℝ) * δ ^ ζ * (7200 * δ ^ (-ζ)) = 1 := by
    rw [Real.rpow_neg (le_of_lt hδ0)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hδ0 ζ)]
  rw [hcancel, ENNReal.ofReal_one, one_mul] at hdiv
  refine le_trans ?_ hdiv
  apply ENNReal.ofReal_le_ofReal
  have hpow_add : δ ^ ζ * δ ^ ((1 - σ) * ε) * δ ^ η = δ ^ ((1 - σ) * ε + η + ζ) := by
    rw [← Real.rpow_add hδ0, ← Real.rpow_add hδ0]
    congr 1
    ring
  have hpow_gap : δ ^ ε₁ ≤ C_final * δ ^ ((1 - σ) * ε + η + ζ) := by
    have hexp_le : (1 - σ) * ε + η + ζ + gap / 2 ≤ ε₁ := by
      have hη_le : η ≤ gap / 4 := min_le_right _ _
      have hζ_le : ζ ≤ gap / 4 := min_le_right _ _
      dsimp only [gap]
      linarith only [hη_le, hζ_le]
    have hmono : δ ^ ε₁ ≤ δ ^ ((1 - σ) * ε + η + ζ + gap / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 hδ_le1 hexp_le
    rw [Real.rpow_add hδ0] at hmono
    have h5 := hδ₅ δ hδ0 hδ_lt5
    have hm := mul_le_mul_of_nonneg_left h5 (le_of_lt (Real.rpow_pos_of_pos hδ0 ((1 - σ) * ε + η + ζ)))
    linarith only [hmono, hm]
  have hstep1 : C_final * δ ^ ((1 - σ) * ε + η + ζ) * (V.card : ℝ) * δ ^ 2 ≤
      (1 / 7200 : ℝ) * δ ^ ζ *
        (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) * (∑ k ∈ H, ((F k).card : ℝ)) * δ ^ 2) := by
    have hrew : C_final * δ ^ ((1 - σ) * ε + η + ζ) * (V.card : ℝ) * δ ^ 2 =
        (1 / 7200 : ℝ) * δ ^ ζ *
          (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε) *
            ((δ ^ η / (2 * cTube)) * (V.card : ℝ)) * δ ^ 2) := by
      dsimp only [C_final]
      rw [← hpow_add]
      field_simp [ne_of_gt cTube_pos]
    rw [hrew]
    have hcoeff : 0 ≤ (1 / 7200 : ℝ) * δ ^ ζ * (2 * (1 / 128 : ℝ) ^ ε * δ ^ ((1 - σ) * ε)) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hheavy_card hcoeff
    have hmul2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg δ)
    linarith only [hmul2]
  have hstep0 : δ ^ ε₁ * (V.card : ℝ) * δ ^ 2 ≤
      C_final * δ ^ ((1 - σ) * ε + η + ζ) * (V.card : ℝ) * δ ^ 2 := by
    have hfac : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hpow_gap hfac
    linarith only [hm]
  exact hstep0.trans hstep1
