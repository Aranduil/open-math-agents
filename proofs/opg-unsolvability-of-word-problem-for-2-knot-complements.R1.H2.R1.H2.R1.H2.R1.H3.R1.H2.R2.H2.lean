import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H2

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements
open OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
open scoped Manifold ContDiff

noncomputable section

private def cylAmbient (x y z w R : ℝ → ℝ) (u : E3) : E4 :=
  WithLp.toLp 2 ![x (u 2) + R (u 2) * u 0, y (u 2) + R (u 2) * u 1, z (u 2), w (u 2)]

private def cylEmbed (x y z w R : ℝ → ℝ) (q : S2) : E4 :=
  cylAmbient x y z w R q.val

private def IsValidCylProfile (x y z w R : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ z ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ R ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < R t) ∧
  (∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv z t ≠ 0 ∨ deriv w t ≠ 0) ∧
  (∀ t₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ t₂ ∈ Set.Icc (-1 : ℝ) 1,
    t₁ < t₂ → z t₁ = z t₂ → w t₁ = w t₂ →
      let ρ₁ := R t₁ * Real.sqrt (1 - t₁ ^ 2)
      let ρ₂ := R t₂ * Real.sqrt (1 - t₂ ^ 2)
      (ρ₁ + ρ₂) ^ 2 < (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ∨
      (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 < (ρ₁ - ρ₂) ^ 2)

private def cylRho (R : ℝ → ℝ) (t : ℝ) : ℝ :=
  R t * Real.sqrt (1 - t ^ 2)

private def proj4Lin (i : Fin 4) : E4 →ₗ[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def proj4 (i : Fin 4) : E4 →L[ℝ] ℝ := (proj4Lin i).toContinuousLinearMap

private lemma sphere_coord2_mem (q : S2) : q.val 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnorm : ‖q.val‖ ^ 2 = 1 := by
    have h1 : ‖q.val‖ = 1 := by
      have hp := q.property
      rwa [Metric.mem_sphere, dist_zero_right] at hp
    rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  have hsq : (q.val 2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (q.val 0), sq_nonneg (q.val 1)]
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith))

private lemma sphere_xy_sq (q : S2) : (q.val 0) ^ 2 + (q.val 1) ^ 2 = 1 - (q.val 2) ^ 2 := by
  have hnorm : ‖q.val‖ ^ 2 = 1 := by
    have h1 : ‖q.val‖ = 1 := by
      have hp := q.property
      rwa [Metric.mem_sphere, dist_zero_right] at hp
    rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  linarith

private lemma cylAmbient_contDiff {x y z w R : ℝ → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (cylAmbient x y z w R) := by
  rw [contDiff_euclidean]
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun u : E3 => u j) :=
    contDiff_euclidean.mp contDiff_id
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun u : E3 => x (u 2) + R (u 2) * u 0)
    exact (hx.comp (hc 2)).add ((hR.comp (hc 2)).mul (hc 0))
  · change ContDiff ℝ ∞ (fun u : E3 => y (u 2) + R (u 2) * u 1)
    exact (hy.comp (hc 2)).add ((hR.comp (hc 2)).mul (hc 1))
  · change ContDiff ℝ ∞ (fun u : E3 => z (u 2))
    exact hz.comp (hc 2)
  · change ContDiff ℝ ∞ (fun u : E3 => w (u 2))
    exact hw.comp (hc 2)

private lemma cylAmbient_fderiv_injective {x y z w R : ℝ → ℝ}
    (hvalid : IsValidCylProfile x y z w R) (u : E3) (hu : u 2 ∈ Set.Icc (-1 : ℝ) 1) :
    Function.Injective (fderiv ℝ (cylAmbient x y z w R) u) := by
  rcases hvalid with ⟨hx, hy, hz, hw, hR, hRpos, hzw, _⟩
  have hE : ContDiff ℝ ∞ (cylAmbient x y z w R) := cylAmbient_contDiff hx hy hz hw hR
  have hdE : DifferentiableAt ℝ (cylAmbient x y z w R) u :=
    hE.contDiffAt.differentiableAt (by simp)
  let L := fderiv ℝ (cylAmbient x y z w R) u
  have hdir (i : Fin 4) (v : E3) :
      HasDerivAt (fun t : ℝ => (cylAmbient x y z w R (u + t • v)) i) ((L v) i) 0 := by
    have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u + t • v) ((1 : ℝ) • v) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      rwa [one_smul] at h1
    have hu0 : u + (0 : ℝ) • v = u := by rw [zero_smul, add_zero]
    have hcomp1 : HasFDerivAt (⇑(proj4 i) ∘ cylAmbient x y z w R)
        ((proj4 i).comp L) (u + (0 : ℝ) • v) := by
      rw [hu0]
      exact (proj4 i).hasFDerivAt.comp u hdE.hasFDerivAt
    exact hcomp1.comp_hasDerivAt (0 : ℝ) hline
  have hline2 (v : E3) : HasDerivAt (fun t : ℝ => u 2 + t * v 2) (v 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t * v 2) (1 * v 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (v 2)
    rw [one_mul] at h1
    simpa using h1.const_add (u 2)
  have hL2 (v : E3) : (L v) 2 = deriv z (u 2) * v 2 := by
    have h1 := hdir 2 v
    change HasDerivAt (fun t : ℝ => z (u 2 + t * v 2)) ((L v) 2) 0 at h1
    have hdz : DifferentiableAt ℝ z (u 2) := hz.contDiffAt.differentiableAt (by simp)
    have hdz0 : HasDerivAt z (deriv z (u 2)) (u 2 + (0 : ℝ) * v 2) := by
      simpa using hdz.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => z (u 2 + t * v 2)) (deriv z (u 2) * v 2) 0 :=
      hdz0.comp (0 : ℝ) (hline2 v)
    exact h1.unique h2
  have hL3 (v : E3) : (L v) 3 = deriv w (u 2) * v 2 := by
    have h1 := hdir 3 v
    change HasDerivAt (fun t : ℝ => w (u 2 + t * v 2)) ((L v) 3) 0 at h1
    have hdw : DifferentiableAt ℝ w (u 2) := hw.contDiffAt.differentiableAt (by simp)
    have hdw0 : HasDerivAt w (deriv w (u 2)) (u 2 + (0 : ℝ) * v 2) := by
      simpa using hdw.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => w (u 2 + t * v 2)) (deriv w (u 2) * v 2) 0 :=
      hdw0.comp (0 : ℝ) (hline2 v)
    exact h1.unique h2
  have hL0 (v : E3) (hv2 : v 2 = 0) : (L v) 0 = R (u 2) * v 0 := by
    have h1 := hdir 0 v
    have hfun : (fun t : ℝ => (cylAmbient x y z w R (u + t • v)) 0) =
        (fun t : ℝ => x (u 2) + R (u 2) * (u 0 + t * v 0)) := by
      funext t
      change x (u 2 + t * v 2) + R (u 2 + t * v 2) * (u 0 + t * v 0) = _
      rw [hv2, mul_zero, add_zero]
    rw [hfun] at h1
    have hlin0 : HasDerivAt (fun t : ℝ => u 0 + t * v 0) (v 0) 0 := by
      have hm : HasDerivAt (fun t : ℝ => t * v 0) (1 * v 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (v 0)
      rw [one_mul] at hm
      simpa using hm.const_add (u 0)
    have h2 : HasDerivAt (fun t : ℝ => x (u 2) + R (u 2) * (u 0 + t * v 0))
        (R (u 2) * v 0) 0 := by
      simpa using (hlin0.const_mul (R (u 2))).const_add (x (u 2))
    exact h1.unique h2
  have hL1 (v : E3) (hv2 : v 2 = 0) : (L v) 1 = R (u 2) * v 1 := by
    have h1 := hdir 1 v
    have hfun : (fun t : ℝ => (cylAmbient x y z w R (u + t • v)) 1) =
        (fun t : ℝ => y (u 2) + R (u 2) * (u 1 + t * v 1)) := by
      funext t
      change y (u 2 + t * v 2) + R (u 2 + t * v 2) * (u 1 + t * v 1) = _
      rw [hv2, mul_zero, add_zero]
    rw [hfun] at h1
    have hlin1 : HasDerivAt (fun t : ℝ => u 1 + t * v 1) (v 1) 0 := by
      have hm : HasDerivAt (fun t : ℝ => t * v 1) (1 * v 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (v 1)
      rw [one_mul] at hm
      simpa using hm.const_add (u 1)
    have h2 : HasDerivAt (fun t : ℝ => y (u 2) + R (u 2) * (u 1 + t * v 1))
        (R (u 2) * v 1) 0 := by
      simpa using (hlin1.const_mul (R (u 2))).const_add (y (u 2))
    exact h1.unique h2
  intro v₁ v₂ hv
  have hsub : L (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  let v := v₁ - v₂
  have hv2 : v 2 = 0 := by
    rcases hzw (u 2) hu with hdz | hdw
    · have h0 : deriv z (u 2) * v 2 = 0 := by rw [← hL2 v, hsub]; rfl
      exact (mul_eq_zero.mp h0).resolve_left hdz
    · have h0 : deriv w (u 2) * v 2 = 0 := by rw [← hL3 v, hsub]; rfl
      exact (mul_eq_zero.mp h0).resolve_left hdw
  have hR0 : R (u 2) ≠ 0 := ne_of_gt (hRpos (u 2) hu)
  have hv0 : v 0 = 0 := by
    have h0 : R (u 2) * v 0 = 0 := by rw [← hL0 v hv2, hsub]; rfl
    exact (mul_eq_zero.mp h0).resolve_left hR0
  have hv1 : v 1 = 0 := by
    have h0 : R (u 2) * v 1 = 0 := by rw [← hL1 v hv2, hsub]; rfl
    exact (mul_eq_zero.mp h0).resolve_left hR0
  ext j
  have hj : (v₁ - v₂) j = 0 := by
    fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
  exact sub_eq_zero.mp hj

private theorem cylEmbed_isSmoothEmbedding :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro x y z w R hvalid
  have hvalid' : IsValidCylProfile x y z w R := hvalid
  rcases hvalid with ⟨hx, hy, hz, hw, hR, hRpos, _, hsep⟩
  have hE : ContDiff ℝ ∞ (cylAmbient x y z w R) := cylAmbient_contDiff hx hy hz hw hR
  change IsSmoothEmbedding (cylEmbed x y z w R)
  refine ⟨?_, ?_, ?_⟩
  · have hno_lt : ∀ q₁ q₂ : S2, q₁.val 2 < q₂.val 2 →
        cylEmbed x y z w R q₁ ≠ cylEmbed x y z w R q₂ := by
      intro q₁ q₂ hlt heq
      let t₁ := q₁.val 2
      let t₂ := q₂.val 2
      have ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1 := sphere_coord2_mem q₁
      have ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1 := sphere_coord2_mem q₂
      have he0 : x t₁ + R t₁ * q₁.val 0 = x t₂ + R t₂ * q₂.val 0 :=
        congrArg (fun p : E4 => p 0) heq
      have he1 : y t₁ + R t₁ * q₁.val 1 = y t₂ + R t₂ * q₂.val 1 :=
        congrArg (fun p : E4 => p 1) heq
      have he2 : z t₁ = z t₂ := congrArg (fun p : E4 => p 2) heq
      have he3 : w t₁ = w t₂ := congrArg (fun p : E4 => p 3) heq
      let a₀ := R t₁ * q₁.val 0
      let a₁ := R t₁ * q₁.val 1
      let b₀ := R t₂ * q₂.val 0
      let b₁ := R t₂ * q₂.val 1
      let ρ₁ := cylRho R t₁
      let ρ₂ := cylRho R t₂
      have hρ₁_nn : 0 ≤ ρ₁ := mul_nonneg (le_of_lt (hRpos t₁ ht₁)) (Real.sqrt_nonneg _)
      have hρ₂_nn : 0 ≤ ρ₂ := mul_nonneg (le_of_lt (hRpos t₂ ht₂)) (Real.sqrt_nonneg _)
      have ha_sq : a₀ ^ 2 + a₁ ^ 2 = ρ₁ ^ 2 := by
        dsimp only [a₀, a₁, ρ₁, cylRho]
        have h1 : 0 ≤ 1 - t₁ ^ 2 := by nlinarith [ht₁.1, ht₁.2]
        calc (R t₁ * q₁.val 0) ^ 2 + (R t₁ * q₁.val 1) ^ 2
            = (R t₁) ^ 2 * ((q₁.val 0) ^ 2 + (q₁.val 1) ^ 2) := by ring
          _ = (R t₁) ^ 2 * (1 - t₁ ^ 2) := by rw [sphere_xy_sq q₁]
          _ = (R t₁) ^ 2 * (Real.sqrt (1 - t₁ ^ 2)) ^ 2 := by rw [Real.sq_sqrt h1]
          _ = (R t₁ * Real.sqrt (1 - t₁ ^ 2)) ^ 2 := by ring
      have hb_sq : b₀ ^ 2 + b₁ ^ 2 = ρ₂ ^ 2 := by
        dsimp only [b₀, b₁, ρ₂, cylRho]
        have h2 : 0 ≤ 1 - t₂ ^ 2 := by nlinarith [ht₂.1, ht₂.2]
        calc (R t₂ * q₂.val 0) ^ 2 + (R t₂ * q₂.val 1) ^ 2
            = (R t₂) ^ 2 * ((q₂.val 0) ^ 2 + (q₂.val 1) ^ 2) := by ring
          _ = (R t₂) ^ 2 * (1 - t₂ ^ 2) := by rw [sphere_xy_sq q₂]
          _ = (R t₂) ^ 2 * (Real.sqrt (1 - t₂ ^ 2)) ^ 2 := by rw [Real.sq_sqrt h2]
          _ = (R t₂ * Real.sqrt (1 - t₂ ^ 2)) ^ 2 := by ring
      have hcs : (a₀ * b₀ + a₁ * b₁) ^ 2 ≤ (ρ₁ * ρ₂) ^ 2 := by
        have hlag : (ρ₁ * ρ₂) ^ 2 - (a₀ * b₀ + a₁ * b₁) ^ 2 =
            (a₀ * b₁ - a₁ * b₀) ^ 2 := by
          calc (ρ₁ * ρ₂) ^ 2 - (a₀ * b₀ + a₁ * b₁) ^ 2
              = ρ₁ ^ 2 * ρ₂ ^ 2 - (a₀ * b₀ + a₁ * b₁) ^ 2 := by ring
            _ = (a₀ ^ 2 + a₁ ^ 2) * (b₀ ^ 2 + b₁ ^ 2) - (a₀ * b₀ + a₁ * b₁) ^ 2 := by
                rw [← ha_sq, ← hb_sq]
            _ = (a₀ * b₁ - a₁ * b₀) ^ 2 := by ring
        have hnn : 0 ≤ (a₀ * b₁ - a₁ * b₀) ^ 2 := sq_nonneg _
        linarith only [hlag, hnn]
      have habs : |a₀ * b₀ + a₁ * b₁| ≤ ρ₁ * ρ₂ := by
        have h1 : |a₀ * b₀ + a₁ * b₁| ≤ |ρ₁ * ρ₂| := sq_le_sq.mp hcs
        rwa [abs_of_nonneg (mul_nonneg hρ₁_nn hρ₂_nn)] at h1
      have hd_eq : (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 =
          ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * (a₀ * b₀ + a₁ * b₁) := by
        have hx_sub : x t₁ - x t₂ = b₀ - a₀ := by dsimp only [a₀, b₀]; linarith only [he0]
        have hy_sub : y t₁ - y t₂ = b₁ - a₁ := by dsimp only [a₁, b₁]; linarith only [he1]
        calc (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2
            = (b₀ - a₀) ^ 2 + (b₁ - a₁) ^ 2 := by rw [hx_sub, hy_sub]
          _ = (a₀ ^ 2 + a₁ ^ 2) + (b₀ ^ 2 + b₁ ^ 2) - 2 * (a₀ * b₀ + a₁ * b₁) := by ring
          _ = ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * (a₀ * b₀ + a₁ * b₁) := by rw [ha_sq, hb_sq]
      have hbounds := abs_le.mp habs
      have h_upper : (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ≤ (cylRho R t₁ + cylRho R t₂) ^ 2 := by
        change (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 ≤ (ρ₁ + ρ₂) ^ 2
        have hexp : (ρ₁ + ρ₂) ^ 2 = ρ₁ ^ 2 + ρ₂ ^ 2 + 2 * (ρ₁ * ρ₂) := by ring
        have hb1 := hbounds.1
        linarith only [hd_eq, hexp, hb1]
      have h_lower : (cylRho R t₁ - cylRho R t₂) ^ 2 ≤ (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2 := by
        change (ρ₁ - ρ₂) ^ 2 ≤ (x t₁ - x t₂) ^ 2 + (y t₁ - y t₂) ^ 2
        have hexp : (ρ₁ - ρ₂) ^ 2 = ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * (ρ₁ * ρ₂) := by ring
        have hb2 := hbounds.2
        linarith only [hd_eq, hexp, hb2]
      rcases hsep t₁ ht₁ t₂ ht₂ hlt he2 he3 with hout | hin
      · exact lt_irrefl _ (lt_of_le_of_lt h_upper hout)
      · exact lt_irrefl _ (lt_of_lt_of_le hin h_lower)
    intro q₁ q₂ heq
    rcases lt_trichotomy (q₁.val 2) (q₂.val 2) with hlt | he2 | hgt
    · exact (hno_lt q₁ q₂ hlt heq).elim
    · have ht : q₁.val 2 ∈ Set.Icc (-1 : ℝ) 1 := sphere_coord2_mem q₁
      have hR0 : R (q₁.val 2) ≠ 0 := ne_of_gt (hRpos (q₁.val 2) ht)
      have he0 : x (q₁.val 2) + R (q₁.val 2) * q₁.val 0 =
          x (q₂.val 2) + R (q₂.val 2) * q₂.val 0 := congrArg (fun p : E4 => p 0) heq
      have he1 : y (q₁.val 2) + R (q₁.val 2) * q₁.val 1 =
          y (q₂.val 2) + R (q₂.val 2) * q₂.val 1 := congrArg (fun p : E4 => p 1) heq
      rw [← he2] at he0 he1
      have h0 : q₁.val 0 = q₂.val 0 := mul_left_cancel₀ hR0 (by linarith)
      have h1 : q₁.val 1 = q₂.val 1 := mul_left_cancel₀ hR0 (by linarith)
      apply Subtype.ext
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact he2
    · exact (hno_lt q₂ q₁ hgt heq.symm).elim
  · exact hE.contMDiff.comp contMDiff_coe_sphere
  · intro q
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E4) (cylEmbed x y z w R) q =
        (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E4) (cylAmbient x y z w R) q.val).comp
          (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q) :=
      mfderiv_comp q ((hE.contMDiff).mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
    rw [hcomp, mfderiv_eq_fderiv]
    exact (cylAmbient_fderiv_injective hvalid' q.val (sphere_coord2_mem q)).comp
      (injective_mvfderiv_subtypeVal_sphere q)

end

end OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H2

theorem OMA.solution :
    OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H2 :=
  OMA.P_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2_H2.cylEmbed_isSmoothEmbedding
