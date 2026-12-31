import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R1.H2.R2.H2.R2.H3`

Centered three-radii (multiplicities `3, 1, 1`) case for six bodies with masses `(1, 1, 1, 1, 1, μ)`:
if `q 5 = 0` and the five unit-mass bodies have radii `(R₁, R₁, R₁, R₂, R₃)` with `R₁, R₂, R₃`
pairwise distinct, then `‖r 0 - r 1‖ ^ 2` is locally constant on
`K = {r | IsCentralConfig μ r ∧ non-collinear ∧ ∀ i, ‖r i - r 5‖ ^ 2 = v i}` near `q`.

Method:
1. Steiner's parallel-axis theorem forces `r 5 = 0` and `‖r i‖ = ‖q i‖` for all `r ∈ K` and `i`.
2. Combining the center-of-mass equation `p 0 + p 1 + p 2 + p 3 + p 4 = 0` with the central-
   configuration equation at body `5` (`∑ p_k / R_k^3 = 0`) eliminates `p 0 + p 1 + p 2`,
   yielding `c₂ p 3 + c₃ p 4 = 0` with `c₂ = R₂⁻³ - R₁⁻³ ≠ 0`, `c₃ = R₃⁻³ - R₁⁻³ ≠ 0`.
   Rotating so `p 3` lies on the positive real axis fixes `z 3 = R₂`, `z 4 = -(c₂ / c₃) R₂ ∈ ℝ`,
   and `z 0 + z 1 + z 2 = -(x₃ + x₄) ∈ ℝ`.
3. Taking imaginary parts of the central-configuration equations at bodies `3` and `4` together
   with `y₀ + y₁ + y₂ = 0` yields a `3 × 3` homogeneous linear system for `(y₀, y₁, y₂) ≠ 0`
   with rows `[1, f(x₃, x_k), f(x₄, x_k)]`, where `f(α, x) = (R₁² + α² - 2 α x)^(-3/2)`.
4. If `x₀, x₁, x₂` were pairwise distinct, Rolle's theorem applied twice to the `2 × 2` determinant
   function would produce `ξ₁ < ξ₂` with `(P₃(ξ₁) / P₄(ξ₁))^(5/2) = (P₃(ξ₂) / P₄(ξ₂))^(5/2)`,
   forcing `2 (ξ₂ - ξ₁) (x₃ - x₄) (R₁² - x₃ x₄) = 0`, contradicting `x₃ ≠ x₄` and `R₁² ≠ x₃ x₄`.
5. Hence two of `x₀, x₁, x₂` coincide; since `z₀, z₁, z₂` are distinct points on `|z| = R₁` with
   `y₀ + y₁ + y₂ = 0`, the third lies on `{±R₁}` and the pair is uniquely determined up to
   conjugation. Thus all `z k` lie in a fixed 9-element finite set `Z`, so `‖r 0 - r 1‖ ^ 2`
   takes values in a fixed finite set on `K` and is locally constant at `q` by continuity.
-/

namespace OMA.P_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2_H3

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Finset Topology

private def toC (x : Vec2) : ℂ := ⟨x 0, x 1⟩

private lemma toC_zero : toC 0 = 0 := by
  apply Complex.ext <;> simp [toC]

private lemma toC_add (x y : Vec2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (x y : Vec2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (c : ℝ) (x : Vec2) : toC (c • x) = (c : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sum {ι : Type*} (s : Finset ι) (f : ι → Vec2) :
    toC (∑ i ∈ s, f i) = ∑ i ∈ s, toC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toC_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, toC_add, ih]

private lemma toC_injective : Function.Injective toC := by
  intro x y h
  ext k
  fin_cases k
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma norm_toC_sq (x : Vec2) : ‖toC x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp [toC, Real.norm_eq_abs, sq]

private lemma norm_toC (x : Vec2) : ‖toC x‖ = ‖x‖ := by
  have h1 : 0 ≤ ‖toC x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [norm_toC_sq x]

private lemma mass_ne_five (μ : ℝ) {i : Fin 6} (hi : i ≠ 5) : mass μ i = 1 := by
  have hlt : i.val < 5 := by
    have h1 : i.val ≠ 5 := fun h => hi (Fin.ext h)
    have h2 : i.val < 6 := i.isLt
    omega
  simp [mass, hlt]

private lemma locally_const_of_finite_range {X : Type*} [TopologicalSpace X]
    {K : Set X} {q : X} {f : X → ℝ} (hf : Continuous f)
    (S : Finset ℝ) (hS : ∀ r ∈ K, f r ∈ S) :
    ∀ᶠ r in 𝓝[K] q, f r = f q := by
  classical
  let S' : Finset ℝ := S.erase (f q)
  by_cases hne : S'.Nonempty
  · let D : Finset ℝ := S'.image (fun x => |x - f q|)
    have hD : D.Nonempty := hne.image _
    let ε : ℝ := D.min' hD
    have hε_pos : 0 < ε := by
      have hm : ε ∈ D := Finset.min'_mem D hD
      rcases Finset.mem_image.mp hm with ⟨x, hx, hxeq⟩
      rw [← hxeq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx))
    have hopen : ∀ᶠ r in 𝓝 q, |f r - f q| < ε :=
      (hf.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (f q) hε_pos)).mono
        fun r hr => by simpa [Real.dist_eq] using hr
    filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with r hr_close hrK
    by_contra hne_fq
    have hr_mem : f r ∈ S' := Finset.mem_erase.mpr ⟨hne_fq, hS r hrK⟩
    have hle : ε ≤ |f r - f q| := Finset.min'_le D _ (Finset.mem_image_of_mem _ hr_mem)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    filter_upwards [self_mem_nhdsWithin] with r hrK
    by_contra hne_fq
    have hr_mem : f r ∈ S' := Finset.mem_erase.mpr ⟨hne_fq, hS r hrK⟩
    simp [hne] at hr_mem

/-- Squared distance polynomial `P R₁ α x = R₁² + α² - 2 α x` along the circle `|z| = R₁`. -/
private def P (R₁ α x : ℝ) : ℝ :=
  (R₁ ^ 2 + α ^ 2) - (2 * α) * x

/-- Inverse-cube distance `f R₁ α x = (R₁² + α² - 2 α x)^(-3/2)`. -/
private noncomputable def fdist (R₁ α x : ℝ) : ℝ :=
  (P R₁ α x) ^ (-(3 : ℝ) / 2)

private lemma P_pos {R₁ α x : ℝ} (hα : |α| ≠ R₁) (hx : x ∈ Set.Icc (-R₁) R₁) :
    0 < P R₁ α x := by
  have h1 : α * x ≤ |α| * R₁ := by
    calc
      α * x ≤ |α * x| := le_abs_self _
      _ = |α| * |x| := abs_mul α x
      _ ≤ |α| * R₁ := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg α)
  have hsq : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
  have hpos : 0 < (|α| - R₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hα)
  dsimp only [P]
  nlinarith [h1, hsq, hpos]

private lemma hasDerivAt_fdist {R₁ α x : ℝ} (hα : |α| ≠ R₁) (hx : x ∈ Set.Icc (-R₁) R₁) :
    HasDerivAt (fdist R₁ α) (3 * α * (P R₁ α x) ^ (-(5 : ℝ) / 2)) x := by
  have hpos : 0 < P R₁ α x := P_pos hα hx
  have hlin : HasDerivAt (fun t : ℝ => (2 * α) * t) (2 * α) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * α)
  have hP : HasDerivAt (P R₁ α) (0 - 2 * α) x :=
    (hasDerivAt_const x (R₁ ^ 2 + α ^ 2)).sub hlin
  have hrp : HasDerivAt (fdist R₁ α) ((0 - 2 * α) * (-(3 : ℝ) / 2) * (P R₁ α x) ^ (-(3 : ℝ) / 2 - 1)) x :=
    hP.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (ne_of_gt hpos))
  convert hrp using 1
  rw [show (-(3 : ℝ) / 2) - 1 = -(5 : ℝ) / 2 by norm_num]
  ring

/-- Rolle's theorem rules out three distinct abscissas `a < b < c` in `[-R₁, R₁]` satisfying
the vanishing `2 × 2` determinant of `[fdist R₁ x₃, fdist R₁ x₄]`. -/
private lemma det_ne_zero_of_lt {R₁ x₃ x₄ a b c : ℝ}
    (hx₃_pos : 0 < x₃) (hx₄_ne : x₄ ≠ 0)
    (h31 : |x₃| ≠ R₁) (h41 : |x₄| ≠ R₁)
    (h34 : x₃ ≠ x₄) (hprod : R₁ ^ 2 ≠ x₃ * x₄)
    (ha : a ∈ Set.Icc (-R₁) R₁) (hc : c ∈ Set.Icc (-R₁) R₁)
    (hab : a < b) (hbc : b < c) :
    (fdist R₁ x₃ b - fdist R₁ x₃ a) * (fdist R₁ x₄ c - fdist R₁ x₄ a) ≠
    (fdist R₁ x₃ c - fdist R₁ x₃ a) * (fdist R₁ x₄ b - fdist R₁ x₄ a) := by
  intro hdet
  have hIcc (x : ℝ) (hx1 : a ≤ x) (hx2 : x ≤ c) : x ∈ Set.Icc (-R₁) R₁ :=
    ⟨le_trans ha.1 hx1, le_trans hx2 hc.2⟩
  let A : ℝ := fdist R₁ x₃ b - fdist R₁ x₃ a
  let B : ℝ := fdist R₁ x₄ b - fdist R₁ x₄ a
  let F : ℝ → ℝ := fun x => A * (fdist R₁ x₄ x - fdist R₁ x₄ a) - B * (fdist R₁ x₃ x - fdist R₁ x₃ a)
  let F' : ℝ → ℝ := fun x =>
    A * (3 * x₄ * (P R₁ x₄ x) ^ (-(5 : ℝ) / 2)) - B * (3 * x₃ * (P R₁ x₃ x) ^ (-(5 : ℝ) / 2))
  have hF_deriv {x : ℝ} (hx : x ∈ Set.Icc a c) : HasDerivAt F (F' x) x := by
    have hxm : x ∈ Set.Icc (-R₁) R₁ := hIcc x hx.1 hx.2
    have h4 := ((hasDerivAt_fdist h41 hxm).sub_const (fdist R₁ x₄ a)).const_mul A
    have h3 := ((hasDerivAt_fdist h31 hxm).sub_const (fdist R₁ x₃ a)).const_mul B
    exact h4.sub h3
  have hF_cont_ab : ContinuousOn F (Set.Icc a b) := fun x hx =>
    (hF_deriv ⟨hx.1, le_trans hx.2 (le_of_lt hbc)⟩).continuousAt.continuousWithinAt
  have hF_cont_bc : ContinuousOn F (Set.Icc b c) := fun x hx =>
    (hF_deriv ⟨le_trans (le_of_lt hab) hx.1, hx.2⟩).continuousAt.continuousWithinAt
  have hFa : F a = 0 := by dsimp [F]; ring
  have hFb : F b = 0 := by dsimp [F, A, B]; ring
  have hFc : F c = 0 := by dsimp [F, A, B]; linarith
  obtain ⟨ξ₁, hξ₁, hF'1⟩ := exists_hasDerivAt_eq_zero hab hF_cont_ab (hFa.trans hFb.symm)
    (fun x hx => hF_deriv ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) (le_of_lt hbc)⟩)
  obtain ⟨ξ₂, hξ₂, hF'2⟩ := exists_hasDerivAt_eq_zero hbc hF_cont_bc (hFb.trans hFc.symm)
    (fun x hx => hF_deriv ⟨le_trans (le_of_lt hab) (le_of_lt hx.1), le_of_lt hx.2⟩)
  -- Show A ≠ 0 (since P R₁ x₃ b < P R₁ x₃ a, so fdist R₁ x₃ a < fdist R₁ x₃ b)
  have hA_ne : A ≠ 0 := by
    have hPb_pos : 0 < P R₁ x₃ b := P_pos h31 (hIcc b (le_of_lt hab) (le_of_lt hbc))
    have hPlt : P R₁ x₃ b < P R₁ x₃ a := by dsimp [P]; nlinarith
    have hlt_pow : (P R₁ x₃ b) ^ ((3 : ℝ) / 2) < (P R₁ x₃ a) ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow (le_of_lt hPb_pos) hPlt (by norm_num)
    have h1 : fdist R₁ x₃ a = ((P R₁ x₃ a) ^ ((3 : ℝ) / 2))⁻¹ := by
      dsimp [fdist]
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg (le_of_lt (lt_trans hPb_pos hPlt))]
    have h2 : fdist R₁ x₃ b = ((P R₁ x₃ b) ^ ((3 : ℝ) / 2))⁻¹ := by
      dsimp [fdist]
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg (le_of_lt hPb_pos)]
    have hpos_b : 0 < (P R₁ x₃ b) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hPb_pos _
    have hfl : fdist R₁ x₃ a < fdist R₁ x₃ b := by
      rw [h1, h2]
      exact inv_strictAnti₀ hpos_b hlt_pow
    dsimp [A]; linarith
  -- From F'(ξ₁) = 0 and F'(ξ₂) = 0, derive (P₃(ξ₁)/P₄(ξ₁))^(5/2) = (P₃(ξ₂)/P₄(ξ₂))^(5/2)
  have hP3_1 : 0 < P R₁ x₃ ξ₁ := P_pos h31 (hIcc ξ₁ (le_of_lt hξ₁.1) (le_trans (le_of_lt hξ₁.2) (le_of_lt hbc)))
  have hP4_1 : 0 < P R₁ x₄ ξ₁ := P_pos h41 (hIcc ξ₁ (le_of_lt hξ₁.1) (le_trans (le_of_lt hξ₁.2) (le_of_lt hbc)))
  have hP3_2 : 0 < P R₁ x₃ ξ₂ := P_pos h31 (hIcc ξ₂ (le_trans (le_of_lt hab) (le_of_lt hξ₂.1)) (le_of_lt hξ₂.2))
  have hP4_2 : 0 < P R₁ x₄ ξ₂ := P_pos h41 (hIcc ξ₂ (le_trans (le_of_lt hab) (le_of_lt hξ₂.1)) (le_of_lt hξ₂.2))
  have hratio_pow :
      (P R₁ x₃ ξ₁ / P R₁ x₄ ξ₁) ^ ((5 : ℝ) / 2) = (P R₁ x₃ ξ₂ / P R₁ x₄ ξ₂) ^ ((5 : ℝ) / 2) := by
    have h1 : A * (3 * x₄ * (P R₁ x₄ ξ₁) ^ (-(5 : ℝ) / 2)) =
        B * (3 * x₃ * (P R₁ x₃ ξ₁) ^ (-(5 : ℝ) / 2)) := by
      dsimp [F'] at hF'1; linarith
    have h2 : A * (3 * x₄ * (P R₁ x₄ ξ₂) ^ (-(5 : ℝ) / 2)) =
        B * (3 * x₃ * (P R₁ x₃ ξ₂) ^ (-(5 : ℝ) / 2)) := by
      dsimp [F'] at hF'2; linarith
    have hcross : (A * (3 * x₄ * (P R₁ x₄ ξ₁) ^ (-(5 : ℝ) / 2))) *
        (3 * x₃ * (P R₁ x₃ ξ₂) ^ (-(5 : ℝ) / 2)) =
        (A * (3 * x₄ * (P R₁ x₄ ξ₂) ^ (-(5 : ℝ) / 2))) *
        (3 * x₃ * (P R₁ x₃ ξ₁) ^ (-(5 : ℝ) / 2)) := by
      rw [h1, h2]; ring
    have hfac : (A * (3 * x₄) * (3 * x₃)) *
        ((P R₁ x₄ ξ₁) ^ (-(5 : ℝ) / 2) * (P R₁ x₃ ξ₂) ^ (-(5 : ℝ) / 2) -
         (P R₁ x₄ ξ₂) ^ (-(5 : ℝ) / 2) * (P R₁ x₃ ξ₁) ^ (-(5 : ℝ) / 2)) = 0 := by
      linarith [hcross]
    have hcoeff_ne : A * (3 * x₄) * (3 * x₃) ≠ 0 := by
      have hx3_ne : x₃ ≠ 0 := ne_of_gt hx₃_pos
      exact mul_ne_zero (mul_ne_zero hA_ne (mul_ne_zero (by norm_num) hx₄_ne))
        (mul_ne_zero (by norm_num) hx3_ne)
    have hpow_eq : (P R₁ x₄ ξ₁) ^ (-(5 : ℝ) / 2) * (P R₁ x₃ ξ₂) ^ (-(5 : ℝ) / 2) =
        (P R₁ x₄ ξ₂) ^ (-(5 : ℝ) / 2) * (P R₁ x₃ ξ₁) ^ (-(5 : ℝ) / 2) := by
      have := (mul_eq_zero.mp hfac).resolve_left hcoeff_ne
      linarith
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by norm_num,
      Real.rpow_neg (le_of_lt hP4_1), Real.rpow_neg (le_of_lt hP3_2),
      Real.rpow_neg (le_of_lt hP4_2), Real.rpow_neg (le_of_lt hP3_1)] at hpow_eq
    rw [Real.div_rpow (le_of_lt hP3_1) (le_of_lt hP4_1),
      Real.div_rpow (le_of_lt hP3_2) (le_of_lt hP4_2)]
    have hp1 : (P R₁ x₃ ξ₁) ^ ((5 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hP3_1 _)
    have hp2 : (P R₁ x₄ ξ₁) ^ ((5 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hP4_1 _)
    have hp3 : (P R₁ x₃ ξ₂) ^ ((5 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hP3_2 _)
    have hp4 : (P R₁ x₄ ξ₂) ^ ((5 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hP4_2 _)
    field_simp [hp1, hp2, hp3, hp4] at hpow_eq ⊢
    linarith
  have hratio : P R₁ x₃ ξ₁ / P R₁ x₄ ξ₁ = P R₁ x₃ ξ₂ / P R₁ x₄ ξ₂ := by
    rcases lt_trichotomy (P R₁ x₃ ξ₁ / P R₁ x₄ ξ₁) (P R₁ x₃ ξ₂ / P R₁ x₄ ξ₂) with hlt | heq | hgt
    · exfalso
      have := Real.rpow_lt_rpow (div_nonneg (le_of_lt hP3_1) (le_of_lt hP4_1)) hlt (by norm_num : (0 : ℝ) < 5 / 2)
      linarith
    · exact heq
    · exfalso
      have := Real.rpow_lt_rpow (div_nonneg (le_of_lt hP3_2) (le_of_lt hP4_2)) hgt (by norm_num : (0 : ℝ) < 5 / 2)
      linarith
  have hcrossP : P R₁ x₃ ξ₁ * P R₁ x₄ ξ₂ - P R₁ x₃ ξ₂ * P R₁ x₄ ξ₁ = 0 := by
    have h41_ne : P R₁ x₄ ξ₁ ≠ 0 := ne_of_gt hP4_1
    have h42_ne : P R₁ x₄ ξ₂ ≠ 0 := ne_of_gt hP4_2
    field_simp [h41_ne, h42_ne] at hratio
    linarith
  have hident : P R₁ x₃ ξ₁ * P R₁ x₄ ξ₂ - P R₁ x₃ ξ₂ * P R₁ x₄ ξ₁ =
      2 * (ξ₂ - ξ₁) * (x₃ - x₄) * (R₁ ^ 2 - x₃ * x₄) := by
    dsimp [P]; ring
  rw [hident] at hcrossP
  have hξ_lt : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
  have h1 : (2 : ℝ) * (ξ₂ - ξ₁) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ne_of_gt hξ_lt))
  have h2 : x₃ - x₄ ≠ 0 := sub_ne_zero.mpr h34
  have h3 : R₁ ^ 2 - x₃ * x₄ ≠ 0 := sub_ne_zero.mpr hprod
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 hcrossP

open Classical in
private noncomputable def Cset (R₁ s : ℝ) : Finset ℂ :=
  let xp : ℝ := (s - R₁) / 2
  let yp : ℝ := Real.sqrt (R₁ ^ 2 - xp ^ 2)
  let xm : ℝ := (s + R₁) / 2
  let ym : ℝ := Real.sqrt (R₁ ^ 2 - xm ^ 2)
  {(R₁ : ℂ), (-R₁ : ℂ), ⟨xp, yp⟩, ⟨xp, -yp⟩, ⟨xm, ym⟩, ⟨xm, -ym⟩}

/-- If three distinct points on the circle `|z| = R₁` have `y₀ + y₁ + y₂ = 0`, `x₀ + x₁ + x₂ = s`,
and two share the same real part, all three belong to `Cset R₁ s`. -/
private lemma circle_pair_mem {R₁ s : ℝ} {z0 z1 z2 : ℂ}
    (hne : z0 ≠ z1) (h0 : ‖z0‖ = R₁) (h1 : ‖z1‖ = R₁) (h2 : ‖z2‖ = R₁)
    (hre : z0.re = z1.re) (hsum_re : z0.re + z1.re + z2.re = s)
    (hsum_im : z0.im + z1.im + z2.im = 0) :
    z0 ∈ Cset R₁ s ∧ z1 ∈ Cset R₁ s ∧ z2 ∈ Cset R₁ s := by
  let xp : ℝ := (s - R₁) / 2
  let yp : ℝ := Real.sqrt (R₁ ^ 2 - xp ^ 2)
  let xm : ℝ := (s + R₁) / 2
  let ym : ℝ := Real.sqrt (R₁ ^ 2 - xm ^ 2)
  have hsq (w : ℂ) (hw : ‖w‖ = R₁) : w.re ^ 2 + w.im ^ 2 = R₁ ^ 2 := by
    have := congrArg (fun t : ℝ => t ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linear_combination this
  have hs0 := hsq z0 h0
  have hs1 := hsq z1 h1
  have hs2 := hsq z2 h2
  have him_sq : z0.im ^ 2 = z1.im ^ 2 := by rw [hre] at hs0; linarith
  have him_neg : z0.im = -z1.im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with heq | hneg
    · exfalso; exact hne (Complex.ext hre heq)
    · exact hneg
  have hz2_im : z2.im = 0 := by linarith
  have hz2_re_sq : z2.re ^ 2 = R₁ ^ 2 := by rw [hz2_im] at hs2; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2_re_sq with hpos | hneg
  · have hz2_eq : z2 = (R₁ : ℂ) := Complex.ext hpos hz2_im
    have hx0 : z0.re = xp := by dsimp [xp]; linarith
    have hx1 : z1.re = xp := by linarith
    have hyp_sq : yp ^ 2 = R₁ ^ 2 - xp ^ 2 := Real.sq_sqrt (by rw [← hx0]; nlinarith only [hs0])
    have hy0_sq : z0.im ^ 2 = yp ^ 2 := by rw [hx0] at hs0; linarith
    have hy1_sq : z1.im ^ 2 = yp ^ 2 := by rw [hx1] at hs1; linarith
    have hm0 : z0 ∈ Cset R₁ s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy0_sq with h | h
      · have : z0 = ⟨xp, yp⟩ := Complex.ext hx0 h
        rw [this]; simp [Cset, xp, yp]
      · have : z0 = ⟨xp, -yp⟩ := Complex.ext hx0 h
        rw [this]; simp [Cset, xp, yp]
    have hm1 : z1 ∈ Cset R₁ s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq with h | h
      · have : z1 = ⟨xp, yp⟩ := Complex.ext hx1 h
        rw [this]; simp [Cset, xp, yp]
      · have : z1 = ⟨xp, -yp⟩ := Complex.ext hx1 h
        rw [this]; simp [Cset, xp, yp]
    have hm2 : z2 ∈ Cset R₁ s := by rw [hz2_eq]; simp [Cset]
    exact ⟨hm0, hm1, hm2⟩
  · have hz2_eq : z2 = (-R₁ : ℂ) := Complex.ext (by simpa using hneg) (by simpa using hz2_im)
    have hx0 : z0.re = xm := by dsimp [xm]; linarith
    have hx1 : z1.re = xm := by linarith
    have hym_sq : ym ^ 2 = R₁ ^ 2 - xm ^ 2 := Real.sq_sqrt (by rw [← hx0]; nlinarith only [hs0])
    have hy0_sq : z0.im ^ 2 = ym ^ 2 := by rw [hx0] at hs0; linarith
    have hy1_sq : z1.im ^ 2 = ym ^ 2 := by rw [hx1] at hs1; linarith
    have hm0 : z0 ∈ Cset R₁ s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy0_sq with h | h
      · have : z0 = ⟨xm, ym⟩ := Complex.ext hx0 h
        rw [this]; simp [Cset, xm, ym]
      · have : z0 = ⟨xm, -ym⟩ := Complex.ext hx0 h
        rw [this]; simp [Cset, xm, ym]
    have hm1 : z1 ∈ Cset R₁ s := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq with h | h
      · have : z1 = ⟨xm, ym⟩ := Complex.ext hx1 h
        rw [this]; simp [Cset, xm, ym]
      · have : z1 = ⟨xm, -ym⟩ := Complex.ext hx1 h
        rw [this]; simp [Cset, xm, ym]
    have hm2 : z2 ∈ Cset R₁ s := by rw [hz2_eq]; simp [Cset]
    exact ⟨hm0, hm1, hm2⟩

private noncomputable def x4Of (R₁ R₂ R₃ : ℝ) : ℝ :=
  -((1 / R₂ ^ 3 - 1 / R₁ ^ 3) / (1 / R₃ ^ 3 - 1 / R₁ ^ 3)) * R₂

open Classical in
private noncomputable def Zset (R₁ R₂ R₃ : ℝ) : Finset ℂ :=
  insert 0 (insert (R₂ : ℂ) (insert (x4Of R₁ R₂ R₃ : ℂ) (Cset R₁ (-(R₂ + x4Of R₁ R₂ R₃)))))

private lemma inv_cube_dist_eq_fdist {R₁ α : ℝ} {w : ℂ} (hα : |α| ≠ R₁) (hw : ‖w‖ = R₁) :
    (1 : ℝ) / ‖w - (α : ℂ)‖ ^ 3 = fdist R₁ α w.re := by
  have hw_re : w.re ∈ Set.Icc (-R₁) R₁ :=
    abs_le.mp (by rw [← hw]; exact Complex.abs_re_le_norm w)
  have hP_gt : 0 < P R₁ α w.re := P_pos hα hw_re
  have hnorm_sq : w.re ^ 2 + w.im ^ 2 = R₁ ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    linear_combination h
  have hdist_sq : ‖w - (α : ℂ)‖ ^ 2 = P R₁ α w.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    dsimp [P]
    linear_combination hnorm_sq
  have hsqrt : ‖w - (α : ℂ)‖ = Real.sqrt (P R₁ α w.re) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hdist_sq]
  dsimp [fdist]
  rw [hsqrt, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (le_of_lt hP_gt), one_div, ← Real.rpow_neg (le_of_lt hP_gt)]
  congr 1; norm_num

private lemma im_cc_real_eq {μ R₁ : ℝ} (π : Equiv.Perm (Fin 6)) (hπ5 : π 5 = 5)
    {r : Fin 6 → Vec2} {ω : ℝ}
    (hcc : ∀ i : Fin 6,
      ∑ j ∈ (univ : Finset (Fin 6)).erase i, (mass μ j / ‖r j - r i‖ ^ 3) • (r j - r i) =
        -(ω ^ 2) • r i)
    {eC : ℂ} (heC_norm : ‖eC‖ = 1)
    (hp0 : ‖r (π 0)‖ = R₁) (hp1 : ‖r (π 1)‖ = R₁) (hp2 : ‖r (π 2)‖ = R₁)
    (m : Fin 6) (α β : ℝ) (hm34 : m = 3 ∨ m = 4)
    (hα_ne : |α| ≠ R₁)
    (hz5 : star eC * toC (r (π 5)) = 0)
    (hzm : star eC * toC (r (π m)) = (α : ℂ))
    (hz_other : (m = 3 → star eC * toC (r (π 4)) = (β : ℂ)) ∧
                (m = 4 → star eC * toC (r (π 3)) = (β : ℂ))) :
    let z : Fin 6 → ℂ := fun k => star eC * toC (r (π k))
    fdist R₁ α (z 0).re * (z 0).im + fdist R₁ α (z 1).re * (z 1).im +
    fdist R₁ α (z 2).re * (z 2).im = 0 := by
  intro z
  have hz_norm (k : Fin 6) : ‖z k‖ = ‖r (π k)‖ := by
    dsimp only [z]; rw [norm_mul, norm_star, heC_norm, one_mul, norm_toC]
  have hz_sub_norm (i j : Fin 6) : ‖z i - z j‖ = ‖r (π i) - r (π j)‖ := by
    dsimp only [z]; rw [← mul_sub, ← toC_sub, norm_mul, norm_star, heC_norm, one_mul, norm_toC]
  have hcm_m := hcc (π m)
  have hbij : (∑ j ∈ (univ : Finset (Fin 6)).erase (π m),
        (mass μ j / ‖r j - r (π m)‖ ^ 3) • (r j - r (π m))) =
      ∑ k ∈ (univ : Finset (Fin 6)).erase m,
        (mass μ (π k) / ‖r (π k) - r (π m)‖ ^ 3) • (r (π k) - r (π m)) := by
    refine (Finset.sum_nbij' (fun k => π k) (fun j => π.symm j) ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk
      refine mem_erase.mpr ⟨fun h => (mem_erase.mp hk).1 (π.injective h), mem_univ _⟩
    · intro j hj
      refine mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (by rw [← h, π.apply_symm_apply]), mem_univ _⟩
    · intro k _; exact π.symm_apply_apply k
    · intro j _; exact π.apply_symm_apply j
    · intro k _; rfl
  rw [hbij] at hcm_m
  have hC := congrArg (fun v => (star eC * toC v).im) hcm_m
  rw [toC_sum, mul_sum, Complex.im_sum, toC_smul] at hC
  have hrhs : (star eC * (((-(ω ^ 2) : ℝ) : ℂ) * toC (r (π m)))).im = 0 := by
    have : star eC * (((-(ω ^ 2) : ℝ) : ℂ) * toC (r (π m))) =
        (((-(ω ^ 2) * α : ℝ) : ℂ)) := by
      calc
        star eC * (((-(ω ^ 2) : ℝ) : ℂ) * toC (r (π m)))
            = ((-(ω ^ 2) : ℝ) : ℂ) * (star eC * toC (r (π m))) := by ring
        _ = ((-(ω ^ 2) : ℝ) : ℂ) * (α : ℂ) := by rw [hzm]
        _ = (((-(ω ^ 2) * α : ℝ) : ℂ)) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  rw [hrhs] at hC
  have hterm_all (k : Fin 6) :
      (star eC * toC ((mass μ (π k) / ‖r (π k) - r (π m)‖ ^ 3) • (r (π k) - r (π m)))).im =
      (mass μ (π k) / ‖z k - z m‖ ^ 3) * (z k - z m).im := by
    rw [toC_smul, toC_sub, hz_sub_norm k m]
    have : star eC * (((mass μ (π k) / ‖r (π k) - r (π m)‖ ^ 3 : ℝ) : ℂ) *
          (toC (r (π k)) - toC (r (π m)))) =
        ((mass μ (π k) / ‖r (π k) - r (π m)‖ ^ 3 : ℝ) : ℂ) * (z k - z m) := by
      dsimp only [z]; ring
    rw [this, Complex.im_ofReal_mul]
  simp_rw [hterm_all] at hC
  have hterm_012 (k : Fin 6) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
      (mass μ (π k) / ‖z k - z m‖ ^ 3) * (z k - z m).im = fdist R₁ α (z k).re * (z k).im := by
    have hk5 : π k ≠ 5 := by
      intro h
      have hk5' : k = 5 := π.injective (h.trans hπ5.symm)
      rcases hk with rfl | rfl | rfl <;> exact absurd hk5' (by decide)
    have hzk_norm : ‖z k‖ = R₁ := by
      rw [hz_norm]
      rcases hk with rfl | rfl | rfl
      · exact hp0
      · exact hp1
      · exact hp2
    have hzm' : z m = (α : ℂ) := hzm
    rw [mass_ne_five μ hk5, hzm', inv_cube_dist_eq_fdist hα_ne hzk_norm,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
  rcases hm34 with rfl | rfl
  · have her3 : (univ : Finset (Fin 6)).erase (3 : Fin 6) = {0, 1, 2, 4, 5} := by decide
    rw [her3] at hC
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hC
    have hz4' : z 4 = (β : ℂ) := hz_other.1 rfl
    have hz5' : z 5 = 0 := hz5
    have hz3' : z 3 = (α : ℂ) := hzm
    rw [hterm_012 0 (by simp), hterm_012 1 (by simp), hterm_012 2 (by simp),
      hz4', hz5', hz3'] at hC
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, sub_self,
      mul_zero, add_zero] at hC
    linarith
  · have her4 : (univ : Finset (Fin 6)).erase (4 : Fin 6) = {0, 1, 2, 3, 5} := by decide
    rw [her4] at hC
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hC
    have hz3' : z 3 = (β : ℂ) := hz_other.2 rfl
    have hz5' : z 5 = 0 := hz5
    have hz4' : z 4 = (α : ℂ) := hzm
    rw [hterm_012 0 (by simp), hterm_012 1 (by simp), hterm_012 2 (by simp),
      hz3', hz5', hz4'] at hC
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, sub_self,
      mul_zero, add_zero] at hC
    linarith

private lemma re_coincide_of_im_sys {R₁ x₃ x₄ : ℝ} {z0 z1 z2 : ℂ}
    (hx₃_pos : 0 < x₃) (hx₄_ne : x₄ ≠ 0)
    (h31 : |x₃| ≠ R₁) (h41 : |x₄| ≠ R₁)
    (h34 : x₃ ≠ x₄) (hprod : R₁ ^ 2 ≠ x₃ * x₄)
    (hn0 : ‖z0‖ = R₁) (hn1 : ‖z1‖ = R₁) (hn2 : ‖z2‖ = R₁)
    (hsum_im : z0.im + z1.im + z2.im = 0)
    (hcc3 : fdist R₁ x₃ z0.re * z0.im + fdist R₁ x₃ z1.re * z1.im + fdist R₁ x₃ z2.re * z2.im = 0)
    (hcc4 : fdist R₁ x₄ z0.re * z0.im + fdist R₁ x₄ z1.re * z1.im + fdist R₁ x₄ z2.re * z2.im = 0)
    (hy_nz : ¬ (z0.im = 0 ∧ z1.im = 0 ∧ z2.im = 0)) :
    z0.re = z1.re ∨ z0.re = z2.re ∨ z1.re = z2.re := by
  by_contra hnot
  have h01_ne : z0.re ≠ z1.re := fun h => hnot (Or.inl h)
  have h02_ne : z0.re ≠ z2.re := fun h => hnot (Or.inr (Or.inl h))
  have h12_ne : z1.re ≠ z2.re := fun h => hnot (Or.inr (Or.inr h))
  have hdet : (fdist R₁ x₃ z1.re - fdist R₁ x₃ z0.re) *
        (fdist R₁ x₄ z2.re - fdist R₁ x₄ z0.re) =
      (fdist R₁ x₃ z2.re - fdist R₁ x₃ z0.re) *
        (fdist R₁ x₄ z1.re - fdist R₁ x₄ z0.re) := by
    have hy0_eq : z0.im = -(z1.im + z2.im) := by linarith [hsum_im]
    have h3' : (fdist R₁ x₃ z1.re - fdist R₁ x₃ z0.re) * z1.im +
        (fdist R₁ x₃ z2.re - fdist R₁ x₃ z0.re) * z2.im = 0 := by
      linear_combination hcc3 - fdist R₁ x₃ z0.re * hsum_im
    have h4' : (fdist R₁ x₄ z1.re - fdist R₁ x₄ z0.re) * z1.im +
        (fdist R₁ x₄ z2.re - fdist R₁ x₄ z0.re) * z2.im = 0 := by
      linear_combination hcc4 - fdist R₁ x₄ z0.re * hsum_im
    by_cases hy1 : z1.im = 0
    · have hy2 : z2.im ≠ 0 := fun h2 =>
        hy_nz ⟨by linarith [hy0_eq, hy1, h2], hy1, h2⟩
      rw [hy1, mul_zero, zero_add] at h3' h4'
      have ha := (mul_eq_zero.mp h3').resolve_right hy2
      have hb := (mul_eq_zero.mp h4').resolve_right hy2
      rw [ha, hb]; ring
    · have hmul : ((fdist R₁ x₃ z1.re - fdist R₁ x₃ z0.re) *
          (fdist R₁ x₄ z2.re - fdist R₁ x₄ z0.re) -
        (fdist R₁ x₃ z2.re - fdist R₁ x₃ z0.re) *
          (fdist R₁ x₄ z1.re - fdist R₁ x₄ z0.re)) * z1.im = 0 := by
        linear_combination
          (fdist R₁ x₄ z2.re - fdist R₁ x₄ z0.re) * h3' -
          (fdist R₁ x₃ z2.re - fdist R₁ x₃ z0.re) * h4'
      have := (mul_eq_zero.mp hmul).resolve_right hy1
      linarith
  have hm0 : z0.re ∈ Set.Icc (-R₁) R₁ := abs_le.mp (by rw [← hn0]; exact Complex.abs_re_le_norm z0)
  have hm1 : z1.re ∈ Set.Icc (-R₁) R₁ := abs_le.mp (by rw [← hn1]; exact Complex.abs_re_le_norm z1)
  have hm2 : z2.re ∈ Set.Icc (-R₁) R₁ := abs_le.mp (by rw [← hn2]; exact Complex.abs_re_le_norm z2)
  rcases lt_or_gt_of_ne h01_ne with h01lt | h10lt
  · rcases lt_or_gt_of_ne h12_ne with h12lt | h21lt
    · exact det_ne_zero_of_lt hx₃_pos hx₄_ne h31 h41 h34 hprod hm0 hm2 h01lt h12lt hdet
    · rcases lt_or_gt_of_ne h02_ne with h02lt | h20lt
      · exact det_ne_zero_of_lt hx₃_pos hx₄_ne h31 h41 h34 hprod hm0 hm1 h02lt h21lt (by linear_combination -hdet)
      · exact det_ne_zero_of_lt hx₃_pos hx₄_ne h31 h41 h34 hprod hm2 hm1 h20lt h01lt (by linear_combination hdet)
  · rcases lt_or_gt_of_ne h02_ne with h02lt | h20lt
    · exact det_ne_zero_of_lt hx₃_pos hx₄_ne h31 h41 h34 hprod hm1 hm2 h10lt h02lt (by linear_combination -hdet)
    · rcases lt_or_gt_of_ne h12_ne with h12lt | h21lt
      · exact det_ne_zero_of_lt hx₃_pos hx₄_ne h31 h41 h34 hprod hm1 hm0 h12lt h20lt (by linear_combination hdet)
      · exact det_ne_zero_of_lt hx₃_pos hx₄_ne h31 h41 h34 hprod hm2 hm0 h21lt h10lt (by linear_combination -hdet)

private lemma three_radii_dist_mem {μ R₁ R₂ R₃ : ℝ}
    (hR₁_pos : 0 < R₁) (hR₂_pos : 0 < R₂) (hR₃_pos : 0 < R₃)
    (h12 : R₁ ≠ R₂) (h13 : R₁ ≠ R₃) (h23 : R₂ ≠ R₃)
    (π : Equiv.Perm (Fin 6)) (hπ5 : π 5 = 5)
    {r : Fin 6 → Vec2} (hcc_r : IsCentralConfig μ r)
    (hnc : ¬ ∃ (e : Vec2) (x : Fin 6 → ℝ), ‖e‖ = 1 ∧ ∀ i, r i = x i • e)
    (hr5 : r 5 = 0)
    (hp0 : ‖r (π 0)‖ = R₁) (hp1 : ‖r (π 1)‖ = R₁) (hp2 : ‖r (π 2)‖ = R₁)
    (hp3 : ‖r (π 3)‖ = R₂) (hp4 : ‖r (π 4)‖ = R₃) :
    ‖r 0 - r 1‖ ^ 2 ∈ (Zset R₁ R₂ R₃ ×ˢ Zset R₁ R₂ R₃).image (fun p => ‖p.1 - p.2‖ ^ 2) := by
  classical
  obtain ⟨hinj, hcm, _, ω, _, hcc⟩ := hcc_r
  let c₂ : ℝ := 1 / R₂ ^ 3 - 1 / R₁ ^ 3
  let c₃ : ℝ := 1 / R₃ ^ 3 - 1 / R₁ ^ 3
  have hc₃_ne : c₃ ≠ 0 := by
    dsimp [c₃]
    intro h
    have hpow : R₁ ^ 3 = R₃ ^ 3 := by
      field_simp [ne_of_gt hR₁_pos, ne_of_gt hR₃_pos] at h
      linarith
    have hfac : (R₁ - R₃) * (R₁ ^ 2 + R₁ * R₃ + R₃ ^ 2) = 0 := by linear_combination hpow
    have hpos : 0 < R₁ ^ 2 + R₁ * R₃ + R₃ ^ 2 := by nlinarith only [hR₁_pos, hR₃_pos]
    exact h13 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)))
  let x₃ : ℝ := R₂
  let x₄ : ℝ := x4Of R₁ R₂ R₃
  let s : ℝ := -(x₃ + x₄)
  let p : Fin 6 → Vec2 := fun k => r (π k)
  have hp5 : p 5 = 0 := by dsimp [p]; rw [hπ5]; exact hr5
  have hp_inj : Function.Injective p := hinj.comp π.injective
  let eC : ℂ := toC (p 3) / (R₂ : ℂ)
  have heC_norm : ‖eC‖ = 1 := by
    dsimp [eC]
    rw [norm_div, norm_toC, hp3, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR₂_pos),
      div_self (ne_of_gt hR₂_pos)]
  let z : Fin 6 → ℂ := fun k => star eC * toC (p k)
  have hz_norm (k : Fin 6) : ‖z k‖ = ‖p k‖ := by
    dsimp only [z]
    rw [norm_mul, norm_star, heC_norm, one_mul, norm_toC]
  have hz_sub_norm (i j : Fin 6) : ‖z i - z j‖ = ‖p i - p j‖ := by
    dsimp only [z]
    rw [← mul_sub, ← toC_sub, norm_mul, norm_star, heC_norm, one_mul, norm_toC]
  have hz_inj : Function.Injective z := by
    intro i j hij
    have hne0 : star eC ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_star, heC_norm, norm_zero] at this
      norm_num at this
    exact hp_inj (toC_injective (mul_left_cancel₀ hne0 hij))
  have hz5 : z 5 = 0 := by dsimp only [z]; rw [hp5, toC_zero, mul_zero]
  have hz3 : z 3 = (x₃ : ℂ) := by
    dsimp only [z, eC, x₃]
    have hR2C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR₂_pos)
    have hmul : star (toC (p 3)) * toC (p 3) = ((R₂ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_toC, hp3]
      push_cast; rfl
    have hR2star : star (R₂ : ℂ) = (R₂ : ℂ) := by simp
    rw [star_div₀, hR2star, div_mul_eq_mul_div, hmul]
    push_cast
    field_simp [hR2C]
  have hcm_z : z 0 + z 1 + z 2 + z 3 + z 4 = 0 := by
    have h1 : ∑ k : Fin 6, mass μ (π k) • p k = 0 := by
      have := Equiv.sum_comp π (fun i => mass μ i • r i)
      rw [hcm] at this
      exact this
    rw [Fin.sum_univ_six] at h1
    have hm (k : Fin 6) (hk : k ≠ 5) : mass μ (π k) = 1 :=
      mass_ne_five μ (fun h => hk (π.injective (h.trans hπ5.symm)))
    rw [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide), hm 4 (by decide),
      hp5, smul_zero, add_zero, one_smul, one_smul, one_smul, one_smul, one_smul] at h1
    have h2 := congrArg (fun v => star eC * toC v) h1
    simp only [toC_add, toC_zero, mul_add, mul_zero] at h2
    exact h2
  have hz4 : z 4 = (x₄ : ℂ) := by
    have h5 := hcc 5
    rw [hr5, smul_zero] at h5
    have hbij : (∑ j ∈ (univ : Finset (Fin 6)).erase 5,
          (mass μ j / ‖r j - 0‖ ^ 3) • (r j - 0)) =
        ∑ k ∈ (univ : Finset (Fin 6)).erase 5,
          (1 / ‖p k‖ ^ 3) • p k := by
      refine (Finset.sum_nbij' (fun k => π k) (fun j => π.symm j) ?_ ?_ ?_ ?_ ?_).symm
      · intro k hk
        refine mem_erase.mpr ⟨fun h => (mem_erase.mp hk).1 (π.injective (h.trans hπ5.symm)), mem_univ _⟩
      · intro j hj
        refine mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (by rw [← hπ5, ← h, π.apply_symm_apply]), mem_univ _⟩
      · intro k _; exact π.symm_apply_apply k
      · intro j _; exact π.apply_symm_apply j
      · intro k hk
        have hk5 : π k ≠ 5 := fun h => (mem_erase.mp hk).1 (π.injective (h.trans hπ5.symm))
        rw [mass_ne_five μ hk5, sub_zero]
    rw [hbij] at h5
    have her5 : (univ : Finset (Fin 6)).erase (5 : Fin 6) = {0, 1, 2, 3, 4} := by decide
    rw [her5] at h5
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at h5
    change (1 / ‖p 0‖ ^ 3) • p 0 + ((1 / ‖p 1‖ ^ 3) • p 1 + ((1 / ‖p 2‖ ^ 3) • p 2 +
      ((1 / ‖p 3‖ ^ 3) • p 3 + (1 / ‖p 4‖ ^ 3) • p 4))) = 0 at h5
    rw [hp0, hp1, hp2, hp3, hp4] at h5
    have h5C := congrArg (fun v => star eC * toC v) h5
    simp only [toC_add, toC_smul, toC_zero, mul_add, mul_zero] at h5C
    have h5C' : ((1 / R₁ ^ 3 : ℝ) : ℂ) * (z 0 + z 1 + z 2) +
        ((1 / R₂ ^ 3 : ℝ) : ℂ) * z 3 + ((1 / R₃ ^ 3 : ℝ) : ℂ) * z 4 = 0 := by
      dsimp only [z]; linear_combination h5C
    have h012 : z 0 + z 1 + z 2 = -(z 3 + z 4) := by linear_combination hcm_z
    rw [h012, hz3] at h5C'
    have hlin : ((c₂ : ℝ) : ℂ) * (R₂ : ℂ) + ((c₃ : ℝ) : ℂ) * z 4 = 0 := by
      dsimp [c₂, c₃, x₃] at h5C' ⊢
      push_cast at h5C' ⊢
      linear_combination h5C'
    have hc3C : ((c₃ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₃_ne
    apply mul_left_cancel₀ hc3C
    have hsol : ((c₃ : ℝ) : ℂ) * z 4 = -(((c₂ : ℝ) : ℂ) * (R₂ : ℂ)) := by linear_combination hlin
    rw [hsol]
    dsimp [x₄, x4Of, c₂, c₃]
    push_cast
    have hc3C' : (1 / (R₃ : ℂ) ^ 3 - 1 / (R₁ : ℂ) ^ 3) ≠ 0 := by
      simpa [c₃] using hc3C
    field_simp [hc3C']
  have hx₄_abs : |x₄| = R₃ := by
    have h := hz_norm 4
    rw [hz4, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans hp4
  have hx₄_ne : x₄ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hx₄_abs
    linarith [hR₃_pos]
  have hx3_abs : |x₃| = R₂ := abs_of_pos hR₂_pos
  have h31 : |x₃| ≠ R₁ := by rw [hx3_abs]; exact h12.symm
  have h41 : |x₄| ≠ R₁ := by rw [hx₄_abs]; exact h13.symm
  have h34 : x₃ ≠ x₄ := by
    intro heq
    have := congrArg abs heq
    rw [hx3_abs, hx₄_abs] at this
    exact h23 this
  have hprod : R₁ ^ 2 ≠ x₃ * x₄ := by
    intro heq
    have hx4_pos : 0 < x₄ := by nlinarith only [heq, hR₁_pos, hR₂_pos]
    have hx4_eq : x₄ = R₃ := by rw [← hx₄_abs, abs_of_pos hx4_pos]
    have hc_eq : c₂ * x₃ + c₃ * x₄ = 0 := by
      have hx4_def : x₄ = -(c₂ / c₃) * R₂ := rfl
      rw [hx4_def]
      dsimp only [x₃]
      rw [neg_mul, mul_neg, ← mul_assoc, mul_div_cancel₀ _ hc₃_ne, add_neg_cancel]
    dsimp [c₂, c₃, x₃] at hc_eq
    rw [hx4_eq] at hc_eq
    have hR2R3 : R₂ * R₃ = R₁ ^ 2 := by dsimp [x₃] at heq; rw [hx4_eq] at heq; linarith
    have hR3_val : R₃ = R₁ ^ 2 / R₂ := by
      field_simp [ne_of_gt hR₂_pos]; linarith [hR2R3]
    have hnum : (1 / R₂ ^ 3 - 1 / R₁ ^ 3) * R₂ + (1 / R₃ ^ 3 - 1 / R₁ ^ 3) * R₃ =
        ((R₁ - R₂) ^ 2 * (R₁ ^ 2 + R₁ * R₂ + R₂ ^ 2)) / (R₁ ^ 4 * R₂ ^ 2) := by
      rw [hR3_val]
      field_simp [ne_of_gt hR₁_pos, ne_of_gt hR₂_pos]
      ring
    rw [hnum] at hc_eq
    have hpos_num : 0 < (R₁ - R₂) ^ 2 * (R₁ ^ 2 + R₁ * R₂ + R₂ ^ 2) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h12)) (by nlinarith only [hR₁_pos, hR₂_pos])
    have hpos_rhs : 0 < ((R₁ - R₂) ^ 2 * (R₁ ^ 2 + R₁ * R₂ + R₂ ^ 2)) / (R₁ ^ 4 * R₂ ^ 2) := by
      positivity
    linarith
  have hsum_re : (z 0).re + (z 1).re + (z 2).re = s := by
    have h := congrArg Complex.re hcm_z
    simp only [Complex.add_re, Complex.zero_re, hz3, hz4, Complex.ofReal_re] at h
    dsimp [s]; linarith
  have hsum_im : (z 0).im + (z 1).im + (z 2).im = 0 := by
    have h := congrArg Complex.im hcm_z
    simp only [Complex.add_im, Complex.zero_im, hz3, hz4, Complex.ofReal_im] at h
    linarith
  have hcc3 := im_cc_real_eq π hπ5 hcc heC_norm hp0 hp1 hp2 3 x₃ x₄ (Or.inl rfl) h31 hz5 hz3
    ⟨fun _ => hz4, fun h => absurd h (by decide)⟩
  have hcc4 := im_cc_real_eq π hπ5 hcc heC_norm hp0 hp1 hp2 4 x₄ x₃ (Or.inr rfl) h41 hz5 hz4
    ⟨fun h => absurd h (by decide), fun _ => hz3⟩
  have hy_not_all_zero : ¬ ((z 0).im = 0 ∧ (z 1).im = 0 ∧ (z 2).im = 0) := by
    intro ⟨hy0, hy1, hy2⟩
    apply hnc
    let eVec : Vec2 := (1 / R₂) • p 3
    have heVec_norm : ‖eVec‖ = 1 := by
      dsimp [eVec]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hp3, one_div, inv_mul_cancel₀ (ne_of_gt hR₂_pos)]
    refine ⟨eVec, fun i => (z (π.symm i)).re, heVec_norm, fun i => ?_⟩
    have hzk_im (k : Fin 6) : (z k).im = 0 := by
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hy0
      · exact hy1
      · exact hy2
      · rw [hz3, Complex.ofReal_im]
      · rw [hz4, Complex.ofReal_im]
      · rw [hz5, Complex.zero_im]
    apply toC_injective
    have h1 : toC (p (π.symm i)) = toC (r i) := by dsimp [p]; rw [π.apply_symm_apply]
    rw [← h1, toC_smul]
    have heC_eq : toC eVec = eC := by
      dsimp [eVec, eC]
      rw [toC_smul]
      push_cast
      ring
    rw [heC_eq]
    have hmul_e : eC * star eC = 1 := by
      rw [Complex.star_def, Complex.mul_conj', heC_norm]
      norm_num
    have hz_real : z (π.symm i) = (((z (π.symm i)).re : ℝ) : ℂ) :=
      Complex.ext rfl (hzk_im (π.symm i))
    calc
      toC (p (π.symm i)) = (eC * star eC) * toC (p (π.symm i)) := by rw [hmul_e, one_mul]
      _ = eC * z (π.symm i) := by dsimp only [z]; ring
      _ = (((z (π.symm i)).re : ℝ) : ℂ) * eC := by rw [← hz_real, mul_comm]
  have hre_coincide : (z 0).re = (z 1).re ∨ (z 0).re = (z 2).re ∨ (z 1).re = (z 2).re :=
    re_coincide_of_im_sys hR₂_pos hx₄_ne h31 h41 h34 hprod
      ((hz_norm 0).trans hp0) ((hz_norm 1).trans hp1) ((hz_norm 2).trans hp2)
      hsum_im hcc3 hcc4 hy_not_all_zero
  have hCsub : ∀ w, w ∈ Cset R₁ s → w ∈ Zset R₁ R₂ R₃ := fun w hw =>
    mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hw))
  have hz_mem_012 : z 0 ∈ Zset R₁ R₂ R₃ ∧ z 1 ∈ Zset R₁ R₂ R₃ ∧ z 2 ∈ Zset R₁ R₂ R₃ := by
    rcases hre_coincide with h01 | h02 | h12
    · obtain ⟨a, b, c⟩ := circle_pair_mem
        (fun h => absurd (hz_inj h) (by decide))
        ((hz_norm 0).trans hp0) ((hz_norm 1).trans hp1) ((hz_norm 2).trans hp2)
        h01 hsum_re hsum_im
      exact ⟨hCsub _ a, hCsub _ b, hCsub _ c⟩
    · obtain ⟨a, c, b⟩ := circle_pair_mem (s := s)
        (fun h => absurd (hz_inj h) (by decide))
        ((hz_norm 0).trans hp0) ((hz_norm 2).trans hp2) ((hz_norm 1).trans hp1)
        h02 (by linarith) (by linarith)
      exact ⟨hCsub _ a, hCsub _ b, hCsub _ c⟩
    · obtain ⟨b, c, a⟩ := circle_pair_mem (s := s)
        (fun h => absurd (hz_inj h) (by decide))
        ((hz_norm 1).trans hp1) ((hz_norm 2).trans hp2) ((hz_norm 0).trans hp0)
        h12 (by linarith) (by linarith)
      exact ⟨hCsub _ a, hCsub _ b, hCsub _ c⟩
  have hz_mem_Z (k : Fin 6) : z k ∈ Zset R₁ R₂ R₃ := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz_mem_012.1
    · exact hz_mem_012.2.1
    · exact hz_mem_012.2.2
    · rw [hz3]; dsimp only [Zset, x₃]; exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [hz4]; dsimp only [Zset, x₄]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    · rw [hz5]; dsimp only [Zset]; exact mem_insert_self _ _
  have hdist01 : ‖r 0 - r 1‖ ^ 2 = ‖z (π.symm 0) - z (π.symm 1)‖ ^ 2 := by
    rw [hz_sub_norm]
    dsimp [p]
    rw [π.apply_symm_apply, π.apply_symm_apply]
  rw [hdist01]
  exact Finset.mem_image.mpr ⟨(z (π.symm 0), z (π.symm 1)),
    Finset.mem_product.mpr ⟨hz_mem_Z _, hz_mem_Z _⟩, rfl⟩

theorem solution :
    OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2.H3 := by
  classical
  intro μ hμ _ v K q hq hq5 hu
  obtain ⟨u, hu5, h23, h24, h34, h01, h0in⟩ := hu
  -- Build a permutation π with π 5 = 5, ‖q (π 0)‖ = ‖q (π 1)‖ = ‖q (π 2)‖ = R₁,
  -- and R₁, R₂ = ‖q (π 3)‖, R₃ = ‖q (π 4)‖ pairwise distinct.
  have hπ_exists : ∃ π : Equiv.Perm (Fin 6), π 5 = 5 ∧
      ‖q (π 0)‖ = ‖q (π 1)‖ ∧ ‖q (π 0)‖ = ‖q (π 2)‖ ∧
      ‖q (π 0)‖ ≠ ‖q (π 3)‖ ∧ ‖q (π 0)‖ ≠ ‖q (π 4)‖ ∧ ‖q (π 3)‖ ≠ ‖q (π 4)‖ := by
    rcases h0in with h02 | h03 | h04
    · exact ⟨u, hu5, h01, h02, by rw [h02]; exact h23, by rw [h02]; exact h24, h34⟩
    · refine ⟨u * Equiv.swap 2 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change u ((Equiv.swap (2 : Fin 6) 3) 5) = 5
        rw [show (Equiv.swap (2 : Fin 6) 3) 5 = 5 by decide]; exact hu5
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 3) 0))‖ = ‖q (u ((Equiv.swap (2 : Fin 6) 3) 1))‖
        rw [show (Equiv.swap (2 : Fin 6) 3) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 3) 1 = 1 by decide]; exact h01
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 3) 0))‖ = ‖q (u ((Equiv.swap (2 : Fin 6) 3) 2))‖
        rw [show (Equiv.swap (2 : Fin 6) 3) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 3) 2 = 3 by decide]; exact h03
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 3) 0))‖ ≠ ‖q (u ((Equiv.swap (2 : Fin 6) 3) 3))‖
        rw [show (Equiv.swap (2 : Fin 6) 3) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 3) 3 = 2 by decide, h03]; exact h23.symm
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 3) 0))‖ ≠ ‖q (u ((Equiv.swap (2 : Fin 6) 3) 4))‖
        rw [show (Equiv.swap (2 : Fin 6) 3) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 3) 4 = 4 by decide, h03]; exact h34
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 3) 3))‖ ≠ ‖q (u ((Equiv.swap (2 : Fin 6) 3) 4))‖
        rw [show (Equiv.swap (2 : Fin 6) 3) 3 = 2 by decide,
            show (Equiv.swap (2 : Fin 6) 3) 4 = 4 by decide]; exact h24
    · refine ⟨u * Equiv.swap 2 4, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change u ((Equiv.swap (2 : Fin 6) 4) 5) = 5
        rw [show (Equiv.swap (2 : Fin 6) 4) 5 = 5 by decide]; exact hu5
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 4) 0))‖ = ‖q (u ((Equiv.swap (2 : Fin 6) 4) 1))‖
        rw [show (Equiv.swap (2 : Fin 6) 4) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 4) 1 = 1 by decide]; exact h01
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 4) 0))‖ = ‖q (u ((Equiv.swap (2 : Fin 6) 4) 2))‖
        rw [show (Equiv.swap (2 : Fin 6) 4) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 4) 2 = 4 by decide]; exact h04
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 4) 0))‖ ≠ ‖q (u ((Equiv.swap (2 : Fin 6) 4) 3))‖
        rw [show (Equiv.swap (2 : Fin 6) 4) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 4) 3 = 3 by decide, h04]; exact h34.symm
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 4) 0))‖ ≠ ‖q (u ((Equiv.swap (2 : Fin 6) 4) 4))‖
        rw [show (Equiv.swap (2 : Fin 6) 4) 0 = 0 by decide,
            show (Equiv.swap (2 : Fin 6) 4) 4 = 2 by decide, h04]; exact h24.symm
      · change ‖q (u ((Equiv.swap (2 : Fin 6) 4) 3))‖ ≠ ‖q (u ((Equiv.swap (2 : Fin 6) 4) 4))‖
        rw [show (Equiv.swap (2 : Fin 6) 4) 3 = 3 by decide,
            show (Equiv.swap (2 : Fin 6) 4) 4 = 2 by decide]; exact h23.symm
  obtain ⟨π, hπ5, hq01, hq02, hq03, hq04, hq34⟩ := hπ_exists
  have hR_pos (k : Fin 6) (hk : k ≠ 5) : 0 < ‖q (π k)‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hπk5 : π k ≠ π 5 := fun h => hk (π.injective h)
    rw [hπ5] at hπk5
    exact hπk5 (hq.1.1 (hz.trans hq5.symm))
  have hv_sum : ∑ i : Fin 6, mass μ i * v i = 1 := by
    have hI := hq.1.2.2.1
    have hdist := hq.2.2
    calc
      ∑ i : Fin 6, mass μ i * v i = ∑ i : Fin 6, mass μ i * ‖q i - q 5‖ ^ 2 :=
        sum_congr rfl fun i _ => by rw [hdist i]
      _ = ∑ i : Fin 6, mass μ i * ‖q i‖ ^ 2 := by simp [hq5]
      _ = 1 := hI
  have hr_steiner {r : Fin 6 → Vec2} (hr : r ∈ K) : r 5 = 0 ∧ ∀ i : Fin 6, ‖r i‖ = ‖q i‖ := by
    have hcm := hr.1.2.1
    have hI := hr.1.2.2.1
    have hdist := hr.2.2
    have hlhs : ∑ i : Fin 6, mass μ i * ‖r i - r 5‖ ^ 2 = 1 := by
      calc
        ∑ i : Fin 6, mass μ i * ‖r i - r 5‖ ^ 2 = ∑ i : Fin 6, mass μ i * v i :=
          sum_congr rfl fun i _ => by rw [hdist i]
        _ = 1 := hv_sum
    have hsteiner : ∑ i : Fin 6, mass μ i * ‖r i - r 5‖ ^ 2 = 1 + (5 + μ) * ‖r 5‖ ^ 2 := by
      have hexp (i : Fin 6) : mass μ i * ‖r i - r 5‖ ^ 2 =
          mass μ i * ‖r i‖ ^ 2 - 2 * inner ℝ (mass μ i • r i) (r 5) + mass μ i * ‖r 5‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_left]
        simp only [RCLike.conj_to_real]
        ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, hcm, inner_zero_left,
        mul_zero, sub_zero, hI, ← sum_mul]
      have hmass_sum : ∑ i : Fin 6, mass μ i = 5 + μ := by
        rw [Fin.sum_univ_six]
        simp only [mass, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
          show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
        norm_num
      rw [hmass_sum]
    have hr5_sq : ‖r 5‖ ^ 2 = 0 := by nlinarith [hlhs, hsteiner, hμ]
    have hr5 : r 5 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hr5_sq)
    refine ⟨hr5, fun i => ?_⟩
    have h1 : ‖r i‖ ^ 2 = v i := by simpa [hr5] using hdist i
    have h2 : ‖q i‖ ^ 2 = v i := by simpa [hq5] using hq.2.2 i
    have hn1 : 0 ≤ ‖r i‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖q i‖ := norm_nonneg _
    nlinarith [h1, h2]
  exact locally_const_of_finite_range (f := fun r : Fin 6 → Vec2 => ‖r 0 - r 1‖ ^ 2) (by fun_prop)
    ((Zset ‖q (π 0)‖ ‖q (π 3)‖ ‖q (π 4)‖ ×ˢ Zset ‖q (π 0)‖ ‖q (π 3)‖ ‖q (π 4)‖).image
      (fun p => ‖p.1 - p.2‖ ^ 2))
    (fun r hr => by
      obtain ⟨hr5, hr_norm⟩ := hr_steiner hr
      exact three_radii_dist_mem
        (hR_pos 0 (by decide)) (hR_pos 3 (by decide)) (hR_pos 4 (by decide))
        hq03 hq04 hq34 π hπ5 hr.1 hr.2.1 hr5
        (hr_norm (π 0))
        ((hr_norm (π 1)).trans hq01.symm)
        ((hr_norm (π 2)).trans hq02.symm)
        (hr_norm (π 3))
        (hr_norm (π 4)))

end OMA.P_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2_H3

theorem OMA.solution :
    OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2.H3 :=
  OMA.P_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H2_R2_H2_R2_H3.solution
