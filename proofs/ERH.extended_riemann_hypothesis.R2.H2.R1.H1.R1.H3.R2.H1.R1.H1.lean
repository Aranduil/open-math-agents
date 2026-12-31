import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-
Proof of `ERH.extended_riemann_hypothesis.R2.H2.R1.H1.R1.H3.R2.H1.R1.H1`:
Dyadic prime lower bound `exp t / t ^ 2 < #{p ∈ (⌊exp t⌋, ⌊2 * exp t⌋] : p.Prime ∧ p ≡ 1 [MOD D]}`
for all sufficiently large `t` (any nonzero `D`, in particular `4 ∣ D`), proved via the
Prime Number Theorem in Arithmetic Progressions `ψ(X; D, 1) / X → 1 / φ(D)` using
Newman's analytic Tauberian theorem (Korevaar/Zagier contour proof), Chebyshev's upper bound,
Abel summation, Mathlib's `LFunctionResidueClassAux` and non-vanishing on `Re(s) ≥ 1`, and
`summable_residueClass_non_primes_div` to eliminate prime powers.
Author: Xavier Butler (with AI research assistance)
-/

namespace ERHDyadicPrimesAPSub2

open MeasureTheory Set Filter Topology Complex Real

/- Section 1: Elementary Star-Shaped Cauchy Theorem for Two-Segment Closed Contours -/

private lemma hasDerivAt_comp_real {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ => f (g x)) (f' * g') t := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hf.scomp t hg

private lemma segment_radial_deriv {U D : Set ℂ} {z₀ : ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hD_comp : IsCompact D) (hDU : D ⊆ U)
    (hD_conv : Convex ℝ D) (hz₀ : z₀ ∈ D)
    (hH : DifferentiableOn ℂ H U)
    {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → ℂ}
    (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ D)
    (hγ_deriv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt
        (fun s : ℝ => ∫ t in a..b, H (z₀ + (s : ℂ) * (γ t - z₀)) * ((s : ℂ) * γ' t))
        (H (z₀ + (r : ℂ) * (γ b - z₀)) * (γ b - z₀) -
          H (z₀ + (r : ℂ) * (γ a - z₀)) * (γ a - z₀)) r := by
  intro r hr
  obtain ⟨ρ, hρ_pos, hthick⟩ := hD_comp.exists_thickening_subset_open hU hDU
  have hD_bdd : Bornology.IsBounded D := hD_comp.isBounded
  obtain ⟨R₀, hR₀_pos, hR₀⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z ∈ D, ‖z - z₀‖ ≤ R₀ := by
    obtain ⟨C, hC⟩ := hD_bdd.subset_closedBall z₀
    refine ⟨max C 1, by positivity, fun z hz => ?_⟩
    have h1 : dist z z₀ ≤ C := Metric.mem_closedBall.mp (hC hz)
    rw [dist_eq_norm] at h1
    exact h1.trans (le_max_left _ _)
  let ε : ℝ := ρ / (2 * R₀)
  have hε_pos : 0 < ε := by positivity
  have hmem_thick : ∀ s ∈ Metric.ball r ε, ∀ t ∈ Icc a b,
      z₀ + (s : ℂ) * (γ t - z₀) ∈ Metric.cthickening (ρ / 2) D := by
    intro s hs t ht
    have hsr : |s - r| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    have hrz : z₀ + (r : ℂ) * (γ t - z₀) ∈ D := by
      have hconv := hD_conv hz₀ (hγ_mem t ht) (by linarith [hr.2] : 0 ≤ 1 - r) hr.1 (by ring)
      have heq : (1 - r) • z₀ + r • γ t = z₀ + (r : ℂ) * (γ t - z₀) := by
        simp only [Complex.real_smul]; push_cast; ring
      rwa [heq] at hconv
    have hdist : dist (z₀ + (s : ℂ) * (γ t - z₀)) (z₀ + (r : ℂ) * (γ t - z₀)) ≤ ρ / 2 := by
      rw [dist_eq_norm]
      have hsub : (z₀ + (s : ℂ) * (γ t - z₀)) - (z₀ + (r : ℂ) * (γ t - z₀)) =
          ((s - r : ℝ) : ℂ) * (γ t - z₀) := by push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |s - r| * ‖γ t - z₀‖ ≤ ε * R₀ :=
            mul_le_mul hsr.le (hR₀ _ (hγ_mem t ht)) (norm_nonneg _) hε_pos.le
        _ = ρ / 2 := by dsimp only [ε]; field_simp [hR₀_pos.ne']
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hrz hdist
  have hcthick_sub : Metric.cthickening (ρ / 2) D ⊆ U :=
    (Metric.cthickening_subset_thickening' (by positivity) (by linarith : ρ / 2 < ρ) D).trans hthick
  have hcthick_comp : IsCompact (Metric.cthickening (ρ / 2) D) :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hD_bdd.cthickening
  have hH_cont : ContinuousOn H U := hH.continuousOn
  have hdH_diff : DifferentiableOn ℂ (deriv H) U := hH.deriv hU
  have hdH_cont : ContinuousOn (deriv H) U := hdH_diff.continuousOn
  obtain ⟨M₀, hM₀⟩ := hcthick_comp.exists_bound_of_continuousOn (hH_cont.mono hcthick_sub)
  obtain ⟨M₁, hM₁⟩ := hcthick_comp.exists_bound_of_continuousOn (hdH_cont.mono hcthick_sub)
  obtain ⟨Mγ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont
  let F : ℝ → ℝ → ℂ := fun s t => H (z₀ + (s : ℂ) * (γ t - z₀)) * ((s : ℂ) * γ' t)
  let F' : ℝ → ℝ → ℂ := fun s t =>
    deriv H (z₀ + (s : ℂ) * (γ t - z₀)) * (γ t - z₀) * ((s : ℂ) * γ' t) +
      H (z₀ + (s : ℂ) * (γ t - z₀)) * γ' t
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht => (hγ_deriv t ht).continuousAt.continuousWithinAt
  have hF_cont : ∀ s ∈ Metric.ball r ε, ContinuousOn (F s) (Icc a b) := by
    intro s hs t ht
    have harg : ContinuousWithinAt (fun u : ℝ => z₀ + (s : ℂ) * (γ u - z₀)) (Icc a b) t :=
      continuousWithinAt_const.add (continuousWithinAt_const.mul ((hγ_cont t ht).sub continuousWithinAt_const))
    have hH_c : ContinuousWithinAt (fun u : ℝ => H (z₀ + (s : ℂ) * (γ u - z₀))) (Icc a b) t :=
      ContinuousAt.comp_continuousWithinAt (g := H) (f := fun u : ℝ => z₀ + (s : ℂ) * (γ u - z₀))
        (hH_cont.continuousAt (hU.mem_nhds (hcthick_sub (hmem_thick s hs t ht)))) harg
    exact hH_c.mul (continuousWithinAt_const.mul (hγ'_cont t ht))
  have hF'_cont : ContinuousOn (F' r) (Icc a b) := by
    intro t ht
    have harg : ContinuousWithinAt (fun u : ℝ => z₀ + (r : ℂ) * (γ u - z₀)) (Icc a b) t :=
      continuousWithinAt_const.add (continuousWithinAt_const.mul ((hγ_cont t ht).sub continuousWithinAt_const))
    have hmem := hU.mem_nhds (hcthick_sub (hmem_thick r (Metric.mem_ball_self hε_pos) t ht))
    have hH_c : ContinuousWithinAt (fun u : ℝ => H (z₀ + (r : ℂ) * (γ u - z₀))) (Icc a b) t :=
      ContinuousAt.comp_continuousWithinAt (g := H) (f := fun u : ℝ => z₀ + (r : ℂ) * (γ u - z₀))
        (hH_cont.continuousAt hmem) harg
    have hdH_c : ContinuousWithinAt (fun u : ℝ => deriv H (z₀ + (r : ℂ) * (γ u - z₀))) (Icc a b) t :=
      ContinuousAt.comp_continuousWithinAt (g := deriv H) (f := fun u : ℝ => z₀ + (r : ℂ) * (γ u - z₀))
        (hdH_cont.continuousAt hmem) harg
    exact ((hdH_c.mul ((hγ_cont t ht).sub continuousWithinAt_const)).mul
      (continuousWithinAt_const.mul (hγ'_cont t ht))).add (hH_c.mul (hγ'_cont t ht))
  have hF_meas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (F s) (volume.restrict (uIoc a b)) := by
    filter_upwards [Metric.ball_mem_nhds r hε_pos] with s hs
    exact ((hF_cont s hs).mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F r) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hF_cont r (Metric.mem_ball_self hε_pos)).integrableOn_Icc
  have hF'_meas : AEStronglyMeasurable (F' r) (volume.restrict (uIoc a b)) :=
    (hF'_cont.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  let B : ℝ := max M₁ 0 * R₀ * ((1 + ε) * max Mγ 0) + max M₀ 0 * max Mγ 0
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ s ∈ Metric.ball r ε, ‖F' s t‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht s hs => ?_
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have hmem := hmem_thick s hs t ht'
    have hs_abs : |s| ≤ 1 + ε := by
      have hsr : |s - r| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
      rw [abs_lt] at hsr; rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
    have h1 : ‖deriv H (z₀ + (s : ℂ) * (γ t - z₀))‖ ≤ max M₁ 0 := (hM₁ _ hmem).trans (le_max_left _ _)
    have h2 : ‖H (z₀ + (s : ℂ) * (γ t - z₀))‖ ≤ max M₀ 0 := (hM₀ _ hmem).trans (le_max_left _ _)
    have h3 : ‖γ' t‖ ≤ max Mγ 0 := (hMγ t ht').trans (le_max_left _ _)
    have h4 : ‖γ t - z₀‖ ≤ R₀ := hR₀ _ (hγ_mem t ht')
    have h5 : ‖(s : ℂ) * γ' t‖ ≤ (1 + ε) * max Mγ 0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hs_abs h3 (norm_nonneg _) (by positivity)
    dsimp only [F', B]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul]
      have h12 : ‖deriv H (z₀ + (s : ℂ) * (γ t - z₀))‖ * ‖γ t - z₀‖ ≤ max M₁ 0 * R₀ :=
        mul_le_mul h1 h4 (norm_nonneg _) (le_max_right _ _)
      exact mul_le_mul h12 h5 (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul h2 h3 (norm_nonneg _) (le_max_right _ _)
  have hderiv_s : ∀ᵐ t ∂volume, t ∈ uIoc a b → ∀ s ∈ Metric.ball r ε, HasDerivAt (fun u => F u t) (F' s t) s := by
    refine Filter.Eventually.of_forall fun t ht s hs => ?_
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have harg : HasDerivAt (fun u : ℝ => z₀ + (u : ℂ) * (γ t - z₀)) (γ t - z₀) s := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * (γ t - z₀)) (γ t - z₀) s := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const (γ t - z₀)
      exact h1.const_add z₀
    have hHd : HasDerivAt H (deriv H (z₀ + (s : ℂ) * (γ t - z₀))) (z₀ + (s : ℂ) * (γ t - z₀)) :=
      (hH.differentiableAt (hU.mem_nhds (hcthick_sub (hmem_thick s hs t ht')))).hasDerivAt
    have hcomp : HasDerivAt (fun u : ℝ => H (z₀ + (u : ℂ) * (γ t - z₀)))
        (deriv H (z₀ + (s : ℂ) * (γ t - z₀)) * (γ t - z₀)) s :=
      hasDerivAt_comp_real hHd harg
    have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * γ' t) (γ' t) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (γ' t)
    exact hcomp.mul hlin
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r hε_pos) hF_meas hF_int hF'_meas hbound
    (continuous_const.intervalIntegrable (μ := volume) a b) hderiv_s).2
  have hftc : (∫ t in a..b, F' r t) =
      H (z₀ + (r : ℂ) * (γ b - z₀)) * (γ b - z₀) - H (z₀ + (r : ℂ) * (γ a - z₀)) * (γ a - z₀) := by
    have htd : ∀ t ∈ uIcc a b,
        HasDerivAt (fun u : ℝ => H (z₀ + (r : ℂ) * (γ u - z₀)) * (γ u - z₀)) (F' r t) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have harg : HasDerivAt (fun u : ℝ => z₀ + (r : ℂ) * (γ u - z₀)) ((r : ℂ) * γ' t) t :=
        (((hγ_deriv t ht).sub_const z₀).const_mul (r : ℂ)).const_add z₀
      have hHd : HasDerivAt H (deriv H (z₀ + (r : ℂ) * (γ t - z₀))) (z₀ + (r : ℂ) * (γ t - z₀)) :=
        (hH.differentiableAt (hU.mem_nhds (hcthick_sub (hmem_thick r (Metric.mem_ball_self hε_pos) t ht)))).hasDerivAt
      have hcomp := (hasDerivAt_comp_real (g := fun u : ℝ => z₀ + (r : ℂ) * (γ u - z₀)) hHd harg).mul ((hγ_deriv t ht).sub_const z₀)
      refine hcomp.congr_deriv ?_; dsimp only [F']; ring
    have hF'_int : IntervalIntegrable (F' r) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hF'_cont.integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt htd hF'_int
  rwa [hftc] at hd_int

private lemma closed_two_seg_contour_eq_zero {U D : Set ℂ} {z₀ : ℂ} {H : ℂ → ℂ}
    (hU : IsOpen U) (hD_comp : IsCompact D) (hDU : D ⊆ U)
    (hD_conv : Convex ℝ D) (hz₀ : z₀ ∈ D)
    (hH : DifferentiableOn ℂ H U)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    {γ₁ γ₁' γ₂ γ₂' : ℝ → ℂ}
    (h1_mem : ∀ t ∈ Icc a₁ b₁, γ₁ t ∈ D) (h1_d : ∀ t ∈ Icc a₁ b₁, HasDerivAt γ₁ (γ₁' t) t)
    (h1_c : ContinuousOn γ₁' (Icc a₁ b₁))
    (h2_mem : ∀ t ∈ Icc a₂ b₂, γ₂ t ∈ D) (h2_d : ∀ t ∈ Icc a₂ b₂, HasDerivAt γ₂ (γ₂' t) t)
    (h2_c : ContinuousOn γ₂' (Icc a₂ b₂))
    (hjoin1 : γ₁ b₁ = γ₂ a₂) (hjoin2 : γ₂ b₂ = γ₁ a₁) :
    (∫ t in a₁..b₁, H (γ₁ t) * γ₁' t) + (∫ t in a₂..b₂, H (γ₂ t) * γ₂' t) = 0 := by
  let Φ : ℝ → ℂ := fun s =>
    (∫ t in a₁..b₁, H (z₀ + (s : ℂ) * (γ₁ t - z₀)) * ((s : ℂ) * γ₁' t)) +
    (∫ t in a₂..b₂, H (z₀ + (s : ℂ) * (γ₂ t - z₀)) * ((s : ℂ) * γ₂' t))
  have hΦd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ 0 r := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have hd1 := segment_radial_deriv hU hD_comp hDU hD_conv hz₀ hH hab₁ h1_mem h1_d h1_c r hr
    have hd2 := segment_radial_deriv hU hD_comp hDU hD_conv hz₀ hH hab₂ h2_mem h2_d h2_c r hr
    refine (hd1.add hd2).congr_deriv ?_
    rw [hjoin1, hjoin2]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦd
    (continuous_const.intervalIntegrable (μ := volume) 0 1)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ1 : Φ 1 = (∫ t in a₁..b₁, H (γ₁ t) * γ₁' t) + (∫ t in a₂..b₂, H (γ₂ t) * γ₂' t) := by
    simp [Φ]
  rw [intervalIntegral.integral_zero, hΦ0, sub_zero, hΦ1] at hftc
  exact hftc.symm

/- Section 2: Newman's Analytic Tauberian Theorem -/

private noncomputable def contourD (R δ : ℝ) (h : ℂ → ℂ) : ℂ :=
  let θ₀ := Real.arccos (-δ / R)
  let Y := Real.sqrt (R ^ 2 - δ ^ 2)
  (∫ θ in (-θ₀)..θ₀, h ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
  (∫ y in (-Y)..Y, h ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I))

private lemma hasDerivAt_arc (R θ : ℝ) :
    HasDerivAt (fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I))
      ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (Complex.exp ((θ : ℂ) * I) * I) θ :=
    hasDerivAt_comp_real (Complex.hasDerivAt_exp _) h1
  refine (h2.const_mul (R : ℂ)).congr_deriv ?_; ring

private lemma hasDerivAt_vert_sub (δ y : ℝ) :
    HasDerivAt (fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I) (-I) y := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
  exact h1.const_sub (-(δ : ℝ) : ℂ)

private lemma hasDerivAt_vert_add (δ y : ℝ) :
    HasDerivAt (fun t : ℝ => (-(δ : ℝ) : ℂ) + (t : ℂ) * I) I y := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
  exact h1.const_add (-(δ : ℝ) : ℂ)

private lemma arccos_bounds {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    Real.pi / 2 < Real.arccos (-δ / R) ∧ Real.arccos (-δ / R) < Real.pi ∧
    Real.cos (Real.arccos (-δ / R)) = -δ / R ∧
    Real.sin (Real.arccos (-δ / R)) = Real.sqrt (R ^ 2 - δ ^ 2) / R := by
  have hR : 0 < R := hδ.trans hδR
  have hR2δ2 : 0 < R ^ 2 - δ ^ 2 := by nlinarith
  have hgt : -1 < -δ / R := by rw [lt_div_iff₀ hR]; linarith
  have hlt0 : -δ / R < 0 := div_neg_of_neg_of_pos (by linarith) hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.strictAntiOn_arccos ⟨hgt.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt0
    rwa [Real.arccos_zero] at h
  · have h := Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨hgt.le, by linarith⟩ hgt
    rwa [Real.arccos_neg_one] at h
  · exact Real.cos_arccos hgt.le (by linarith)
  · rw [Real.sin_arccos]
    have heq : 1 - (-δ / R) ^ 2 = (R ^ 2 - δ ^ 2) / R ^ 2 := by field_simp [hR.ne']
    rw [heq, Real.sqrt_div hR2δ2.le, Real.sqrt_sq hR.le]

private lemma arc_mem_D {R δ θ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hθ : θ ∈ Icc (-Real.arccos (-δ / R)) (Real.arccos (-δ / R))) :
    (R : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re} := by
  have hR : 0 < R := hδ.trans hδR
  have ⟨_, hθ_pi, hcos_θ₀, _⟩ := arccos_bounds hδ hδR
  have hθ_nn : 0 ≤ Real.arccos (-δ / R) := Real.arccos_nonneg _
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  · have hre : ((R : ℂ) * Complex.exp ((θ : ℂ) * I)).re = R * Real.cos θ := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
    rw [hre]
    have hcos_ge : Real.cos (Real.arccos (-δ / R)) ≤ Real.cos θ := by
      rcases le_total 0 θ with h0 | h0
      · exact Real.strictAntiOn_cos.antitoneOn ⟨h0, hθ.2.trans hθ_pi.le⟩ ⟨hθ_nn, hθ_pi.le⟩ hθ.2
      · rw [← Real.cos_neg θ]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [hθ.1, hθ_pi]⟩
          ⟨hθ_nn, hθ_pi.le⟩ (by linarith [hθ.1])
    rw [hcos_θ₀] at hcos_ge
    have h1 := mul_le_mul_of_nonneg_left hcos_ge hR.le
    have h2 : R * (-δ / R) = -δ := by field_simp [hR.ne']
    linarith

private lemma vert_mem_D {R δ y : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hy : y ∈ Icc (-Real.sqrt (R ^ 2 - δ ^ 2)) (Real.sqrt (R ^ 2 - δ ^ 2))) :
    (-(δ : ℝ) : ℂ) - (y : ℂ) * I ∈ {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re} := by
  have hR : 0 < R := hδ.trans hδR
  have hY2 : (Real.sqrt (R ^ 2 - δ ^ 2)) ^ 2 = R ^ 2 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨?_, by simp⟩
  have hsq : ‖(-(δ : ℝ) : ℂ) - (y : ℂ) * I‖ ^ 2 ≤ R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
      Complex.sub_im, Complex.neg_im, Complex.mul_im, mul_one, neg_zero]
    have hy2 : y ^ 2 ≤ (Real.sqrt (R ^ 2 - δ ^ 2)) ^ 2 := by nlinarith [hy.1, hy.2]
    nlinarith [hY2]
  exact le_of_sq_le_sq hsq hR.le

private lemma contourD_inv {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    contourD R δ (fun z => z⁻¹) = 2 * (Real.pi : ℂ) * I := by
  have hR : 0 < R := hδ.trans hδR
  let θ₀ := Real.arccos (-δ / R)
  let Y := Real.sqrt (R ^ 2 - δ ^ 2)
  have ⟨hθ_gt_half, hθ_lt_pi, hcos_θ₀, hsin_θ₀⟩ := arccos_bounds hδ hδR
  have harc : (∫ θ in (-θ₀)..θ₀, ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ *
      ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) = ((2 * θ₀ : ℝ) : ℂ) * I := by
    have hcongr : EqOn (fun θ : ℝ => ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ *
        ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) (fun _ => I) (uIcc (-θ₀) θ₀) := by
      intro θ _
      have hne1 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hne2 : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hne1, hne2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  have hvert : (∫ y in (-Y)..Y, ((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ * (-I)) =
      ((2 * Real.arctan (Y / δ) : ℝ) : ℂ) * I := by
    have hsplit : ∀ y : ℝ, ((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ * (-I) =
        (((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) + ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) * I) := by
      intro y
      have hpos : (0 : ℝ) < δ ^ 2 + y ^ 2 := by positivity
      have hneC : ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [inv_mul_eq_iff_eq_mul₀ hneC]
      apply Complex.ext
      · simp only [Complex.neg_re, Complex.I_re, neg_zero, Complex.mul_re, Complex.sub_re,
          Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_im, mul_one, mul_zero,
          sub_zero, add_zero, Complex.add_re, Complex.add_im, Complex.sub_im,
          Complex.neg_im]
        field_simp [hpos.ne']; ring
      · simp only [Complex.neg_im, Complex.I_im, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, sub_zero, add_zero,
          Complex.add_im, Complex.add_re, Complex.sub_im, mul_one, Complex.neg_re]
        field_simp [hpos.ne']; ring
    simp_rw [hsplit]
    have hc1 : Continuous (fun y : ℝ => ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.div (continuous_const.add (continuous_pow 2))
        fun y => (by positivity : δ ^ 2 + y ^ 2 ≠ 0))
    have hc2 : Continuous (fun y : ℝ => ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) * I) :=
      (Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_pow 2))
        fun y => (by positivity : δ ^ 2 + y ^ 2 ≠ 0))).mul continuous_const
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-Y) Y) (hc2.intervalIntegrable (-Y) Y)]
    have hint1 : (∫ y in (-Y)..Y, ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 0 := by
      rw [intervalIntegral.integral_ofReal]
      have hreal : (∫ y in (-Y)..Y, y / (δ ^ 2 + y ^ 2)) = 0 := by
        have hd : ∀ y ∈ uIcc (-Y) Y,
            HasDerivAt (fun t : ℝ => Real.log (δ ^ 2 + t ^ 2) / 2) (y / (δ ^ 2 + y ^ 2)) y := fun y _ => by
          have hpos : 0 < δ ^ 2 + y ^ 2 := by positivity
          have h1 := ((hasDerivAt_pow 2 y).const_add (δ ^ 2)).log hpos.ne'
          refine (h1.div_const 2).congr_deriv ?_; field_simp [hpos.ne']; ring
        have hc : Continuous (fun y : ℝ => y / (δ ^ 2 + y ^ 2)) :=
          continuous_id.div (continuous_const.add (continuous_pow 2)) fun y => by positivity
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (-Y) Y)]
        simp
      simp [hreal]
    have hint2 : (∫ y in (-Y)..Y, ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) * I) =
        ((2 * Real.arctan (Y / δ) : ℝ) : ℂ) * I := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
      congr 1; norm_cast
      have hd : ∀ y ∈ uIcc (-Y) Y,
          HasDerivAt (fun t : ℝ => Real.arctan (t / δ)) (δ / (δ ^ 2 + y ^ 2)) y := fun y _ => by
        have h1 := (Real.hasDerivAt_arctan (y / δ)).comp y ((hasDerivAt_id y).div_const δ)
        refine h1.congr_deriv ?_
        have hpos : 0 < δ ^ 2 + y ^ 2 := by positivity
        field_simp [hδ.ne', hpos.ne']
      have hc : Continuous (fun y : ℝ => δ / (δ ^ 2 + y ^ 2)) :=
        continuous_const.div (continuous_const.add (continuous_pow 2)) fun y => by positivity
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (-Y) Y)]
      rw [neg_div, Real.arctan_neg]; ring
    rw [hint1, zero_add, hint2]
  have hangle : θ₀ + Real.arctan (Y / δ) = Real.pi := by
    have htan : Real.tan (Real.pi - θ₀) = Y / δ := by
      dsimp only [θ₀, Y]
      rw [Real.tan_pi_sub, Real.tan_eq_sin_div_cos, hsin_θ₀, hcos_θ₀]
      field_simp [hR.ne', hδ.ne']
    have hpi_sub : Real.arctan (Y / δ) = Real.pi - θ₀ := by
      rw [← htan]
      exact Real.arctan_tan (by linarith) (by linarith)
    linarith
  dsimp only [contourD]
  rw [harc, hvert]
  have hsum : ((2 * θ₀ : ℝ) : ℂ) * I + ((2 * Real.arctan (Y / δ) : ℝ) : ℂ) * I =
      ((2 * (θ₀ + Real.arctan (Y / δ)) : ℝ) : ℂ) * I := by push_cast; ring
  rw [hsum, hangle]; push_cast; ring

private lemma contourD_eq_zero_of_diff {U : Set ℂ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hU : IsOpen U) (hDU : {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re} ⊆ U)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    contourD R δ H = 0 := by
  have hR : 0 < R := hδ.trans hδR
  let D : Set ℂ := {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re}
  let θ₀ := Real.arccos (-δ / R)
  let Y := Real.sqrt (R ^ 2 - δ ^ 2)
  have ⟨_, _, hcos_θ₀, hsin_θ₀⟩ := arccos_bounds hδ hδR
  have hD_comp : IsCompact D := by
    have heq : D = Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | -δ ≤ z.re} := by
      ext z; simp [D, Metric.mem_closedBall, dist_zero_right]
    rw [heq]; exact (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hD_conv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = R := by nlinarith
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hx.2, hy.2]
  have h0D : (0 : ℂ) ∈ D := ⟨by simp [hR.le], by simp [hδ.le]⟩
  have hjoin1 : (R : ℂ) * Complex.exp ((θ₀ : ℂ) * I) = (-(δ : ℝ) : ℂ) - ((-Y : ℝ) : ℂ) * I := by
    dsimp only [θ₀, Y]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Complex.sub_re, Complex.neg_re,
        Complex.I_re, Complex.I_im, mul_zero, hcos_θ₀]
      field_simp [hR.ne']
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, Complex.sub_im, Complex.neg_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, neg_zero, zero_sub, neg_neg, hsin_θ₀]
      field_simp [hR.ne']
  have hjoin2 : (-(δ : ℝ) : ℂ) - (Y : ℂ) * I = (R : ℂ) * Complex.exp (((-θ₀ : ℝ) : ℂ) * I) := by
    dsimp only [θ₀, Y]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, hcos_θ₀]
      field_simp [hR.ne']
    · simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, neg_zero, zero_sub,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Real.sin_neg, hsin_θ₀, zero_mul, add_zero]
      field_simp [hR.ne']
  exact closed_two_seg_contour_eq_zero hU hD_comp hDU hD_conv h0D hH
    (by linarith [Real.arccos_nonneg (-δ / R)] : -θ₀ ≤ θ₀)
    (by linarith [Real.sqrt_nonneg (R ^ 2 - δ ^ 2)] : -Y ≤ Y)
    (fun θ hθ => arc_mem_D hδ hδR hθ) (fun θ _ => hasDerivAt_arc R θ)
    (by fun_prop : Continuous fun θ : ℝ => (R : ℂ) * I * Complex.exp ((θ : ℂ) * I)).continuousOn
    (fun y hy => vert_mem_D hδ hδR hy) (fun y _ => hasDerivAt_vert_sub δ y)
    continuous_const.continuousOn hjoin1 hjoin2

private lemma left_cap_contour_eq {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {z : ℂ | z ≠ 0}) :
    (∫ y in (-Real.sqrt (R ^ 2 - δ ^ 2))..(Real.sqrt (R ^ 2 - δ ^ 2)),
      H ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I)) =
      ∫ θ in (Real.arccos (-δ / R))..(2 * Real.pi - Real.arccos (-δ / R)),
        H ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)) := by
  have hR : 0 < R := hδ.trans hδR
  let θ₀ := Real.arccos (-δ / R)
  let Y := Real.sqrt (R ^ 2 - δ ^ 2)
  have hY2 : Y ^ 2 = R ^ 2 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have ⟨_, hθ_lt_pi, hcos_θ₀, hsin_θ₀⟩ := arccos_bounds hδ hδR
  let C : Set ℂ := {z : ℂ | ‖z‖ ≤ R ∧ z.re ≤ -δ}
  have hC_comp : IsCompact C := by
    have heq : C = Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | z.re ≤ -δ} := by
      ext z; simp [C, Metric.mem_closedBall, dist_zero_right]
    rw [heq]; exact (isCompact_closedBall 0 R).inter_right (isClosed_le Complex.continuous_re continuous_const)
  have hC_sub : C ⊆ {z : ℂ | z ≠ 0} := by
    intro z hz h0; rw [h0] at hz; dsimp only [C] at hz; simp at hz; linarith
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = R := by nlinarith
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hx.2, hy.2]
  have hz₀C : (-(R : ℝ) : ℂ) ∈ C := by
    refine ⟨?_, ?_⟩
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]
    · simp only [Complex.neg_re, Complex.ofReal_re]; linarith
  have h1_mem : ∀ θ ∈ Icc θ₀ (2 * Real.pi - θ₀), (R : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ C := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    · have hre : ((R : ℂ) * Complex.exp ((θ : ℂ) * I)).re = R * Real.cos θ := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
      rw [hre]
      have hcos_le : Real.cos θ ≤ Real.cos θ₀ := by
        rcases le_total θ Real.pi with hpi | hpi
        · exact Real.strictAntiOn_cos.antitoneOn ⟨Real.arccos_nonneg _, hθ_lt_pi.le⟩
            ⟨(Real.arccos_nonneg _).trans hθ.1, hpi⟩ hθ.1
        · rw [show Real.cos θ = Real.cos (2 * Real.pi - θ) by rw [Real.cos_two_pi_sub]]
          exact Real.strictAntiOn_cos.antitoneOn ⟨Real.arccos_nonneg _, hθ_lt_pi.le⟩
            ⟨by linarith [hθ.2, Real.arccos_nonneg (-δ / R)], by linarith⟩ (by linarith [hθ.2])
      rw [hcos_θ₀] at hcos_le
      have h1 := mul_le_mul_of_nonneg_left hcos_le hR.le
      have h2 : R * (-δ / R) = -δ := by field_simp [hR.ne']
      linarith
  have h2_mem : ∀ y ∈ Icc (-Y) Y, (-(δ : ℝ) : ℂ) + (y : ℂ) * I ∈ C := by
    intro y hy
    refine ⟨?_, by simp⟩
    have hsq : ‖(-(δ : ℝ) : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ R ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
        Complex.add_im, Complex.neg_im, Complex.mul_im, mul_one, neg_zero]
      have hy2 : y ^ 2 ≤ Y ^ 2 := by nlinarith [hy.1, hy.2]
      nlinarith [hY2]
    exact le_of_sq_le_sq hsq hR.le
  have hjoin1 : (R : ℂ) * Complex.exp (((2 * Real.pi - θ₀ : ℝ) : ℂ) * I) =
      (-(δ : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * I := by
    dsimp only [θ₀, Y]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Complex.add_re, Complex.neg_re,
        Complex.I_re, Complex.I_im, mul_zero, Real.cos_two_pi_sub, hcos_θ₀, add_zero]
      field_simp [hR.ne']
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, Complex.add_im, Complex.neg_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, neg_zero, Real.sin_two_pi_sub, hsin_θ₀]
      field_simp [hR.ne']; ring
  have hjoin2 : (-(δ : ℝ) : ℂ) + (Y : ℂ) * I = (R : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
    dsimp only [θ₀, Y]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hcos_θ₀, add_zero]
      field_simp [hR.ne']
    · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, neg_zero,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, hsin_θ₀, zero_mul, add_zero]
      field_simp [hR.ne']; ring
  have hzero := closed_two_seg_contour_eq_zero isOpen_ne hC_comp hC_sub hC_conv hz₀C hH
    (by linarith : θ₀ ≤ 2 * Real.pi - θ₀) (by linarith [Real.sqrt_nonneg (R ^ 2 - δ ^ 2)] : -Y ≤ Y)
    h1_mem (fun θ _ => hasDerivAt_arc R θ)
    (by fun_prop : Continuous fun θ : ℝ => (R : ℂ) * I * Complex.exp ((θ : ℂ) * I)).continuousOn
    h2_mem (fun y _ => hasDerivAt_vert_add δ y) continuous_const.continuousOn hjoin1 hjoin2
  have hflip : (∫ y in (-Y)..Y, H ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I)) =
      -(∫ y in (-Y)..Y, H ((-(δ : ℝ) : ℂ) + (y : ℂ) * I) * I) := by
    have h1 := intervalIntegral.integral_comp_neg (a := -Y) (b := Y)
      (f := fun y : ℝ => H ((-(δ : ℝ) : ℂ) + (y : ℂ) * I) * I)
    simp only [neg_neg, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1
    have hcongr : ∀ y : ℝ, H ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I) =
        -(H ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * I) := fun y => by ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_neg, h1]
  change (∫ y in (-Y)..Y, H ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I)) =
    ∫ θ in θ₀..(2 * Real.pi - θ₀), H ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))
  rw [hflip]
  linear_combination -hzero

private lemma newman_cauchy_formula {U : Set ℂ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hU : IsOpen U) (hDU : {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re} ⊆ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    F 0 = (2 * (Real.pi : ℂ) * I)⁻¹ * contourD R δ (fun z => F z / z) := by
  have hR : 0 < R := hδ.trans hδR
  have h0U : (0 : ℂ) ∈ U := hDU ⟨by simp [hR.le], by simp [hδ.le]⟩
  have hdslope : DifferentiableOn ℂ (dslope F 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0U)).mpr hF
  have hzero := contourD_eq_zero_of_diff hδ hδR hU hDU hdslope
  let θ₀ := Real.arccos (-δ / R)
  let Y := Real.sqrt (R ^ 2 - δ ^ 2)
  have harc_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := fun θ =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have hvert_ne : ∀ y : ℝ, (-(δ : ℝ) : ℂ) - (y : ℂ) * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hdslope_eq : ∀ z : ℂ, z ≠ 0 → dslope F 0 z = F z / z - F 0 * z⁻¹ := fun z hz => by
    rw [dslope_of_ne F hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]
  have hF_c := hF.continuousOn
  have hint_arc1 : IntervalIntegrable (fun θ : ℝ =>
      F ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) volume (-θ₀) θ₀ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.arccos_nonneg (-δ / R)])]
    refine ContinuousOn.integrableOn_Icc fun θ hθ => ?_
    have harg : Continuous (fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I)) := by fun_prop
    have hFc : ContinuousAt (fun t : ℝ => F ((R : ℂ) * Complex.exp ((t : ℂ) * I))) θ :=
      ContinuousAt.comp (g := F) (f := fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I))
        (hF_c.continuousAt (hU.mem_nhds (hDU (arc_mem_D hδ hδR hθ)))) harg.continuousAt
    exact ((hFc.div harg.continuousAt (harc_ne θ)).mul
      (by fun_prop : Continuous fun t : ℝ => (R : ℂ) * I * Complex.exp ((t : ℂ) * I)).continuousAt).continuousWithinAt
  have hint_arc2 : IntervalIntegrable (fun θ : ℝ =>
      F 0 * (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ *
        ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)))) volume (-θ₀) θ₀ := by
    refine Continuous.intervalIntegrable ?_ (-θ₀) θ₀
    have harg : Continuous fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I) := by fun_prop
    exact continuous_const.mul ((harg.inv₀ harc_ne).mul (by fun_prop))
  have hint_vert1 : IntervalIntegrable (fun y : ℝ =>
      F ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I)) volume (-Y) Y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.sqrt_nonneg (R ^ 2 - δ ^ 2)])]
    refine ContinuousOn.integrableOn_Icc fun y hy => ?_
    have harg : Continuous fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I := by fun_prop
    have hFc : ContinuousAt (fun t : ℝ => F ((-(δ : ℝ) : ℂ) - (t : ℂ) * I)) y :=
      ContinuousAt.comp (g := F) (f := fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I)
        (hF_c.continuousAt (hU.mem_nhds (hDU (vert_mem_D hδ hδR hy)))) harg.continuousAt
    exact ((hFc.div harg.continuousAt (hvert_ne y)).mul continuousAt_const).continuousWithinAt
  have hint_vert2 : IntervalIntegrable (fun y : ℝ =>
      F 0 * (((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ * (-I))) volume (-Y) Y := by
    refine Continuous.intervalIntegrable ?_ (-Y) Y
    have harg : Continuous fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I := by fun_prop
    exact continuous_const.mul ((harg.inv₀ hvert_ne).mul continuous_const)
  have hsplit_D : contourD R δ (dslope F 0) =
      contourD R δ (fun z => F z / z) - F 0 * contourD R δ (fun z => z⁻¹) := by
    dsimp only [contourD]
    have ha : (∫ θ in (-θ₀)..θ₀, dslope F 0 ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) =
        (∫ θ in (-θ₀)..θ₀, F ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) -
        F 0 * (∫ θ in (-θ₀)..θ₀, ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_arc1 hint_arc2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hdslope_eq _ (harc_ne θ)]; ring
    have hv : (∫ y in (-Y)..Y, dslope F 0 ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I)) =
        (∫ y in (-Y)..Y, F ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I)) -
        F 0 * (∫ y in (-Y)..Y, ((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ * (-I)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_vert1 hint_vert2]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [hdslope_eq _ (hvert_ne y)]; ring
    rw [ha, hv]; ring
  rw [hsplit_D, contourD_inv hδ hδR] at hzero
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ h2piI]
  linear_combination -hzero

private lemma trunc_laplace_diff {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => f t * (-(t : ℂ) * Complex.exp (-z * (t : ℂ)))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (uIoc 0 T)) :=
    Filter.Eventually.of_forall fun z =>
      (hf_meas.mono_measure Measure.restrict_le_self).mul
        ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).aestronglyMeasurable)
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.mono' ((continuous_const : Continuous fun _ : ℝ => M * Real.exp (|z₀.re| * T)).integrableOn_Ioc)
      ((hf_meas.mono_measure Measure.restrict_le_self).mul
        ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-z₀ * (t : ℂ))).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ |z₀.re| * T := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      have h1 : -z₀.re * t ≤ |z₀.re| * t :=
        mul_le_mul_of_nonneg_right (neg_le_abs z₀.re) ht.1.le
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
    exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hM
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc 0 T)) :=
    (hf_meas.mono_measure Measure.restrict_le_self).mul
      ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ) * Complex.exp (-z₀ * (t : ℂ))).aestronglyMeasurable)
  let B : ℝ := M * (T * Real.exp ((‖z₀‖ + 1) * T))
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have h2 := norm_add_le (z - z₀) z₀
      simpa using h2.trans (by linarith)
    dsimp only [F', B]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      have h1 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      calc -z.re * t ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right h1 ht.1.le
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hz_norm ht.2 ht.1.le (by positivity)
    have h2 : t * Real.exp (-z * (t : ℂ)).re ≤ T * Real.exp ((‖z₀‖ + 1) * T) :=
      mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hT
    exact mul_le_mul (hf_bdd t ht.1.le) h2 (mul_nonneg ht.1.le (Real.exp_nonneg _)) hM
  have hderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t _ z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ))) z :=
      (Complex.hasDerivAt_exp _).comp z h1
    refine (h2.const_mul (f t)).congr_deriv ?_; dsimp only [F']; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas hbound
    (continuous_const.intervalIntegrable (μ := volume) 0 T) hderiv).2.differentiableAt

private lemma norm_exp_tail_le {f : ℝ → ℂ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
      (∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
  have hint_full : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Ioi 0) volume := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul M)
      ((hf_meas.mono_measure Measure.restrict_le_self).mul
        ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hf_bdd t (le_of_lt ht)) (Real.exp_nonneg _)
  have hsplit : (∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
      (∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) =
      ∫ t in Ioi T, f t * Complex.exp (-z * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le hT]
    have hu : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
    have hd : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2
    rw [hu, setIntegral_union hd measurableSet_Ioi
      (hint_full.mono_set (by rw [hu]; exact subset_union_left))
      (hint_full.mono_set (by rw [hu]; exact subset_union_right))]
    ring
  rw [hsplit]
  have hmono : ‖∫ t in Ioi T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      ∫ t in Ioi T, M * Real.exp (-z.re * t) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hint_full.mono_set (Ioi_subset_Ioi hT)).norm
      ((integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) T).const_mul M) measurableSet_Ioi ?_
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans (le_of_lt ht))) (Real.exp_nonneg _)
  have heval : (∫ t in Ioi T, M * Real.exp (-z.re * t)) = M * Real.exp (-z.re * T) / z.re := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -z.re < 0) T]
    ring
  rwa [heval] at hmono

private lemma norm_trunc_neg_le {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp (-z.re * T) / (-z.re) := by
  have hc_g : Continuous (fun t : ℝ => M * Real.exp (-z.re * t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hmono := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t : ℝ => f t * Complex.exp (-z * (t : ℂ)))
    (g := fun t : ℝ => M * Real.exp (-z.re * t)) hT
    (Filter.Eventually.of_forall fun t ht => by
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (Real.exp_nonneg _))
    (hc_g.intervalIntegrable (μ := volume) 0 T)
  have heval : (∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t)) =
      M * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    have hne : -z.re ≠ 0 := by linarith
    have hd : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun u : ℝ => M * Real.exp (-z.re * u) / (-z.re)) (M * Real.exp (-z.re * t)) t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => -z.re * u) (-z.re) t := by simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 := ((Real.hasDerivAt_exp _).comp t h1).const_mul M |>.div_const (-z.re)
      refine h2.congr_deriv ?_; field_simp [hz.ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_g.intervalIntegrable (μ := volume) 0 T)]
    simp only [mul_zero, Real.exp_zero]; ring
  rw [heval] at hmono
  refine hmono.trans ?_
  have hpos : 0 < -z.re := by linarith
  exact div_le_div_of_nonneg_right (by linarith : M * (Real.exp (-z.re * T) - 1) ≤ M * Real.exp (-z.re * T)) hpos.le

private lemma norm_newman_kernel_on_circle {R θ : ℝ} (hR : 0 < R) :
    ‖((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ +
      ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2‖ = 2 * |Real.cos θ| / R := by
  have hne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp : (Complex.exp ((θ : ℂ) * I))⁻¹ = Complex.exp (-(θ : ℂ) * I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hcos : Complex.exp ((θ : ℂ) * I) + Complex.exp (-(θ : ℂ) * I) = (2 * Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos θ, Complex.cos]
    have h2 : (-(θ : ℂ) * I) = -((θ : ℂ) * I) := by ring
    rw [h2]; ring
  have heq : ((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ +
      ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2 =
      ((2 * Real.cos θ / R : ℝ) : ℂ) := by
    rw [mul_inv, hexp]
    have hcast : ((2 * Real.cos θ / R : ℝ) : ℂ) = (2 * (Real.cos θ : ℂ)) / (R : ℂ) := by
      push_cast; ring
    rw [hcast, ← hcos]; field_simp [hne]; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hR]

private lemma newman_right_arc_bound {f : ℝ → ℂ} {M R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ M)
    {g : ℂ → ℂ} (hg_eq : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) :
    ‖∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, f t * Complex.exp (-((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (t : ℂ))) *
      Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
      (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
      ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))‖ ≤ 2 * Real.pi * M / R := by
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let integrand : ℝ → ℂ := fun θ =>
    let z := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
    (g z - ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) *
      Complex.exp (z * (T : ℂ)) * (z⁻¹ + z / (R : ℂ) ^ 2) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))
  have hmono := intervalIntegral.norm_integral_le_of_norm_le
    (f := integrand) (g := fun _ : ℝ => 2 * M / R) hle
    (by
      have hne_end : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 := by simp [ae_iff]
      filter_upwards [hne_end] with θ hne hθ
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
      set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
      have hz_re : z.re = R * Real.cos θ := by
        dsimp only [z]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
      have hz_re_pos : 0 < z.re := by rw [hz_re]; positivity
      dsimp only [integrand]
      rw [norm_mul, norm_mul, norm_mul, hg_eq z hz_re_pos]
      have h1 := norm_exp_tail_le hf_meas hf_bdd hT hz_re_pos
      have h2 : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (z.re * T) := by
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have h3 : ‖z⁻¹ + z / (R : ℂ) ^ 2‖ = 2 * Real.cos θ / R := by
        rw [norm_newman_kernel_on_circle hR, abs_of_pos hcos_pos]
      have h4 : ‖(R : ℂ) * I * Complex.exp ((θ : ℂ) * I)‖ = R := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
          Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h2, h3, h4]
      have hprod1 : ‖(∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
          (∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ * Real.exp (z.re * T) ≤ M / z.re := by
        calc _ ≤ (M * Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = M * (Real.exp (-z.re * T) * Real.exp (z.re * T)) / z.re := by ring
          _ = M / z.re := by rw [← Real.exp_add]; simp
      calc _ ≤ (M / z.re) * (2 * Real.cos θ / R) * R := by
            have ha := mul_le_mul_of_nonneg_right hprod1 (by positivity : 0 ≤ 2 * Real.cos θ / R)
            exact mul_le_mul_of_nonneg_right ha hR.le
        _ = 2 * M / R := by rw [hz_re]; field_simp [hR.ne', hcos_pos.ne'])
    (continuous_const.intervalIntegrable (μ := volume) (-(Real.pi / 2)) (Real.pi / 2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans_eq (by ring)

private lemma newman_left_trunc_bound {f : ℝ → ℂ} {M R T : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hT : 0 ≤ T)
    (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ M) :
    ‖∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
      (∫ t in (0 : ℝ)..T, f t * Complex.exp (-((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (t : ℂ))) *
      Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
      (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
      ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))‖ ≤ 2 * Real.pi * M / R := by
  have hle : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  let integrand : ℝ → ℂ := fun θ =>
    let z := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
    (∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) *
      Complex.exp (z * (T : ℂ)) * (z⁻¹ + z / (R : ℂ) ^ 2) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))
  have hmono := intervalIntegral.norm_integral_le_of_norm_le
    (f := integrand) (g := fun _ : ℝ => 2 * M / R) hle
    (by
      have hne_end : ∀ᵐ θ ∂volume, θ ≠ 3 * Real.pi / 2 := by simp [ae_iff]
      filter_upwards [hne_end] with θ hne hθ
      have hcos_neg : Real.cos θ < 0 := by
        have h1 : Real.cos (θ - Real.pi) = -Real.cos θ := by rw [Real.cos_sub_pi]
        have h2 : 0 < Real.cos (θ - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [lt_of_le_of_ne hθ.2 hne]⟩
        linarith
      set z : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
      have hz_re : z.re = R * Real.cos θ := by
        dsimp only [z]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
      have hz_re_neg : z.re < 0 := by rw [hz_re]; nlinarith
      dsimp only [integrand]
      rw [norm_mul, norm_mul, norm_mul]
      have h1 := norm_trunc_neg_le hM hf_bdd hT hz_re_neg
      have h2 : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (z.re * T) := by
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have h3 : ‖z⁻¹ + z / (R : ℂ) ^ 2‖ = 2 * (-Real.cos θ) / R := by
        rw [norm_newman_kernel_on_circle hR, abs_of_neg hcos_neg]
      have h4 : ‖(R : ℂ) * I * Complex.exp ((θ : ℂ) * I)‖ = R := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
          Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h2, h3, h4]
      have hprod1 : ‖∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖ * Real.exp (z.re * T) ≤
          M / (-z.re) := by
        calc _ ≤ (M * Real.exp (-z.re * T) / (-z.re)) * Real.exp (z.re * T) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = M * (Real.exp (-z.re * T) * Real.exp (z.re * T)) / (-z.re) := by ring
          _ = M / (-z.re) := by rw [← Real.exp_add]; simp
      calc _ ≤ (M / (-z.re)) * (2 * (-Real.cos θ) / R) * R := by
            have ha := mul_le_mul_of_nonneg_right hprod1 (div_nonneg (by linarith : 0 ≤ 2 * (-Real.cos θ)) hR.le)
            exact mul_le_mul_of_nonneg_right ha hR.le
        _ = 2 * M / R := by rw [hz_re]; field_simp [hR.ne', hcos_neg.ne])
    (continuous_const.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans_eq (by ring)

private lemma tendsto_exp_arc_zero_sign {R θ₀ B sgn : ℝ} (hR : 0 < R)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hθ1 : Real.pi / 2 < θ₀) (hθ2 : θ₀ < Real.pi)
    {φ : ℝ → ℂ} (hφ_cont : ContinuousOn φ (Icc (Real.pi / 2) θ₀))
    (hφ_bdd : ∀ θ ∈ Icc (Real.pi / 2) θ₀, ‖φ θ‖ ≤ B) :
    Tendsto (fun T : ℝ => ∫ θ in (Real.pi / 2)..θ₀,
      φ θ * Complex.exp (((R : ℂ) * Complex.exp (((sgn * θ : ℝ) : ℂ) * I)) * (T : ℂ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B' := max B 1
  have hB'_pos : 0 < B' := by positivity
  let η : ℝ := min ((θ₀ - Real.pi / 2) / 2) (ε / (2 * B'))
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hmid_lt : Real.pi / 2 + η < θ₀ := by
    have : η ≤ (θ₀ - Real.pi / 2) / 2 := min_le_left _ _
    linarith
  have hcos_neg : Real.cos (Real.pi / 2 + η) < 0 := by
    rw [add_comm, Real.cos_add_pi_div_two]
    have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith [hmid_lt, hθ2])
    linarith
  let c : ℝ := -(R * Real.cos (Real.pi / 2 + η))
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith
  have hlim : Tendsto (fun T : ℝ => B' * (θ₀ - (Real.pi / 2 + η)) * Real.exp (-c * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-c * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -c < 0))
    simpa using h1.const_mul (B' * (θ₀ - (Real.pi / 2 + η)))
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by positivity)
  refine ⟨max T₀ 0, fun T hT => ?_⟩
  have hT_nn : 0 ≤ T := (le_max_right _ _).trans hT
  have hT_ge : T₀ ≤ T := (le_max_left _ _).trans hT
  rw [dist_zero_right]
  have hre_sgn : ∀ θ : ℝ,
      (((R : ℂ) * Complex.exp (((sgn * θ : ℝ) : ℂ) * I)) * (T : ℂ)).re = R * Real.cos θ * T := by
    intro θ
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_zero, zero_mul, sub_zero]
    rcases hsgn with rfl | rfl
    · simp
    · simp [Real.cos_neg]
  let F_int : ℝ → ℂ := fun θ =>
    φ θ * Complex.exp (((R : ℂ) * Complex.exp (((sgn * θ : ℝ) : ℂ) * I)) * (T : ℂ))
  have hint : ∀ a b : ℝ, Real.pi / 2 ≤ a → a ≤ b → b ≤ θ₀ →
      IntervalIntegrable F_int volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((hφ_cont.mono (Icc_subset_Icc ha hb)).mul
      (by fun_prop : Continuous fun θ : ℝ =>
        Complex.exp (((R : ℂ) * Complex.exp (((sgn * θ : ℝ) : ℂ) * I)) * (T : ℂ))).continuousOn).integrableOn_Icc
  change ‖∫ θ in (Real.pi / 2)..θ₀, F_int θ‖ < ε
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint (Real.pi / 2) (Real.pi / 2 + η) le_rfl (by linarith) hmid_lt.le)
    (hint (Real.pi / 2 + η) θ₀ (by linarith) hmid_lt.le le_rfl)]
  have hpart1 : ‖∫ θ in (Real.pi / 2)..(Real.pi / 2 + η), F_int θ‖ ≤ B' * η := by
    have hmono := intervalIntegral.norm_integral_le_of_norm_le
      (f := F_int) (g := fun _ : ℝ => B') (by linarith : Real.pi / 2 ≤ Real.pi / 2 + η)
      (Filter.Eventually.of_forall fun θ hθ => by
        dsimp only [F_int]
        rw [norm_mul, Complex.norm_exp, hre_sgn]
        have hcos_le : Real.cos θ ≤ 0 := by
          have := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans (hmid_lt.le.trans hθ2.le)⟩ hθ.1.le
          rwa [Real.cos_pi_div_two] at this
        have hexp_le : Real.exp (R * Real.cos θ * T) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hR.le hcos_le) hT_nn)
        have hφ_le : ‖φ θ‖ ≤ B' :=
          (hφ_bdd θ ⟨hθ.1.le, hθ.2.trans hmid_lt.le⟩).trans (le_max_left _ _)
        calc ‖φ θ‖ * Real.exp (R * Real.cos θ * T) ≤ B' * 1 :=
              mul_le_mul hφ_le hexp_le (Real.exp_nonneg _) hB'_pos.le
          _ = B' := mul_one _)
      (continuous_const.intervalIntegrable (μ := volume) _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hpart2 : ‖∫ θ in (Real.pi / 2 + η)..θ₀, F_int θ‖ ≤
      B' * (θ₀ - (Real.pi / 2 + η)) * Real.exp (-c * T) := by
    have hmono := intervalIntegral.norm_integral_le_of_norm_le
      (f := F_int) (g := fun _ : ℝ => B' * Real.exp (-c * T)) hmid_lt.le
      (Filter.Eventually.of_forall fun θ hθ => by
        dsimp only [F_int]
        rw [norm_mul, Complex.norm_exp, hre_sgn]
        have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 2 + η) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hmid_lt.le.trans hθ2.le⟩
            ⟨by linarith [hθ.1, Real.pi_pos, hη_pos], hθ.2.trans hθ2.le⟩ hθ.1.le
        have hexp_le : Real.exp (R * Real.cos θ * T) ≤ Real.exp (-c * T) := by
          apply Real.exp_le_exp.mpr
          dsimp only [c]; rw [neg_neg]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_le hR.le) hT_nn
        have hφ_le : ‖φ θ‖ ≤ B' :=
          (hφ_bdd θ ⟨by linarith [hθ.1], hθ.2⟩).trans (le_max_left _ _)
        exact mul_le_mul hφ_le hexp_le (Real.exp_nonneg _) hB'_pos.le)
      (continuous_const.intervalIntegrable (μ := volume) _ _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans_eq (by ring)
  have h1_lt : B' * η ≤ ε / 2 := by
    have : η ≤ ε / (2 * B') := min_le_right _ _
    calc B' * η ≤ B' * (ε / (2 * B')) := mul_le_mul_of_nonneg_left this hB'_pos.le
      _ = ε / 2 := by field_simp [hB'_pos.ne']
  have h2_lt : B' * (θ₀ - (Real.pi / 2 + η)) * Real.exp (-c * T) < ε / 2 := by
    have h := hT₀ T hT_ge
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    exact h
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma newman_left_g_tendsto_zero {U : Set ℂ} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hU : IsOpen U) (hDU : {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re} ⊆ U)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g U) :
    let θ₀ := Real.arccos (-δ / R)
    let Y := Real.sqrt (R ^ 2 - δ ^ 2)
    let K : ℂ → ℂ := fun z => g z * (z⁻¹ + z / (R : ℂ) ^ 2)
    Tendsto (fun T : ℝ =>
      (∫ θ in (-θ₀)..(-(Real.pi / 2)),
        K ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
      (∫ θ in (Real.pi / 2)..θ₀,
        K ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
      (∫ y in (-Y)..Y,
        K ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
          Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) * (-I))) atTop (𝓝 0) := by
  have hR : 0 < R := hδ.trans hδR
  let θ₀ := Real.arccos (-δ / R)
  let Y := Real.sqrt (R ^ 2 - δ ^ 2)
  have ⟨hθ_gt_half, hθ_lt_pi, _, _⟩ := arccos_bounds hδ hδR
  have hK_cont : ContinuousOn (fun z : ℂ => g z * (z⁻¹ + z / (R : ℂ) ^ 2)) (U ∩ {z | z ≠ 0}) := by
    intro z hz
    exact ((hg_diff.continuousOn.continuousAt (hU.mem_nhds hz.1)).mul
      ((continuousAt_inv₀ hz.2).add (continuousAt_id.div_const _))).continuousWithinAt
  have harc_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := fun θ =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have hvert_ne : ∀ y : ℝ, (-(δ : ℝ) : ℂ) - (y : ℂ) * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  -- Upper left arc [π/2, θ₀]
  let φ₂ : ℝ → ℂ := fun θ =>
    g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
      (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
      ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))
  have hφ₂_cont : ContinuousOn φ₂ (Icc (Real.pi / 2) θ₀) := by
    intro θ hθ
    have harg : Continuous fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I) := by fun_prop
    have hm : (R : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ U ∩ {z | z ≠ 0} :=
      ⟨hDU (arc_mem_D hδ hδR ⟨by linarith [hθ.1, Real.pi_pos, hθ_gt_half], hθ.2⟩), harc_ne θ⟩
    have hc1 : ContinuousAt (fun t : ℝ => g ((R : ℂ) * Complex.exp ((t : ℂ) * I)) *
        (((R : ℂ) * Complex.exp ((t : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((t : ℂ) * I)) / (R : ℂ) ^ 2)) θ :=
      ContinuousAt.comp (g := fun z : ℂ => g z * (z⁻¹ + z / (R : ℂ) ^ 2))
        (f := fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I))
        (hK_cont.continuousAt ((hU.inter isOpen_ne).mem_nhds hm)) harg.continuousAt
    exact (hc1.mul (by fun_prop : Continuous fun t : ℝ => (R : ℂ) * I * Complex.exp ((t : ℂ) * I)).continuousAt).continuousWithinAt
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ₂_cont
  have hlim2 : Tendsto (fun T : ℝ => ∫ θ in (Real.pi / 2)..θ₀,
      g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
        Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
        ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) atTop (𝓝 0) := by
    have h := tendsto_exp_arc_zero_sign (sgn := 1) hR (.inl rfl) hθ_gt_half hθ_lt_pi hφ₂_cont hB₂
    refine h.congr fun T => intervalIntegral.integral_congr fun θ _ => by simp only [one_mul, φ₂]; ring
  -- Lower left arc [-θ₀, -π/2] via θ ↦ -θ
  let φ₁ : ℝ → ℂ := fun θ =>
    g ((R : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I)) *
      (((R : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I)) / (R : ℂ) ^ 2) *
      ((R : ℂ) * I * Complex.exp (((-θ : ℝ) : ℂ) * I))
  have hφ₁_cont : ContinuousOn φ₁ (Icc (Real.pi / 2) θ₀) := by
    intro θ hθ
    have harg : Continuous fun t : ℝ => (R : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I) := by fun_prop
    have hm : (R : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) ∈ U ∩ {z | z ≠ 0} :=
      ⟨hDU (arc_mem_D hδ hδR ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos, hθ_gt_half]⟩), harc_ne (-θ)⟩
    have hc1 : ContinuousAt (fun t : ℝ => g ((R : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I)) *
        (((R : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I))⁻¹ +
          ((R : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I)) / (R : ℂ) ^ 2)) θ :=
      ContinuousAt.comp (g := fun z : ℂ => g z * (z⁻¹ + z / (R : ℂ) ^ 2))
        (f := fun t : ℝ => (R : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I))
        (hK_cont.continuousAt ((hU.inter isOpen_ne).mem_nhds hm)) harg.continuousAt
    exact (hc1.mul (by fun_prop : Continuous fun t : ℝ => (R : ℂ) * I * Complex.exp (((-t : ℝ) : ℂ) * I)).continuousAt).continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ₁_cont
  have hlim1 : Tendsto (fun T : ℝ => ∫ θ in (-θ₀)..(-(Real.pi / 2)),
      g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
        (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
        Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
        ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) atTop (𝓝 0) := by
    have h := tendsto_exp_arc_zero_sign (sgn := -1) hR (.inr rfl) hθ_gt_half hθ_lt_pi hφ₁_cont hB₁
    refine h.congr fun T => ?_
    have hflip := intervalIntegral.integral_comp_neg (a := Real.pi / 2) (b := θ₀)
      (f := fun θ : ℝ =>
        g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)))
    rw [← hflip]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [neg_one_mul, φ₁]; ring
  -- Vertical segment [-Y, Y] at Re(z) = -δ
  let φ₃ : ℝ → ℂ := fun y =>
    g ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
      (((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ + ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / (R : ℂ) ^ 2) * (-I)
  have hφ₃_cont : ContinuousOn φ₃ (Icc (-Y) Y) := by
    intro y hy
    have harg : Continuous fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I := by fun_prop
    have hm : (-(δ : ℝ) : ℂ) - (y : ℂ) * I ∈ U ∩ {z | z ≠ 0} :=
      ⟨hDU (vert_mem_D hδ hδR hy), hvert_ne y⟩
    have hc1 : ContinuousAt (fun t : ℝ => g ((-(δ : ℝ) : ℂ) - (t : ℂ) * I) *
        (((-(δ : ℝ) : ℂ) - (t : ℂ) * I)⁻¹ + ((-(δ : ℝ) : ℂ) - (t : ℂ) * I) / (R : ℂ) ^ 2)) y :=
      ContinuousAt.comp (g := fun z : ℂ => g z * (z⁻¹ + z / (R : ℂ) ^ 2))
        (f := fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I)
        (hK_cont.continuousAt ((hU.inter isOpen_ne).mem_nhds hm)) harg.continuousAt
    exact (hc1.mul continuousAt_const).continuousWithinAt
  obtain ⟨B₃, hB₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ₃_cont
  have hlim3 : Tendsto (fun T : ℝ => ∫ y in (-Y)..Y,
      g ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
        (((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ + ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / (R : ℂ) ^ 2) *
        Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) * (-I)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun T : ℝ => (2 * Y) * (max B₃ 0 * Real.exp (-δ * T))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -δ < 0))
      simpa using (h1.const_mul (max B₃ 0)).const_mul (2 * Y)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
    let F₃ : ℝ → ℂ := fun y =>
      g ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
        (((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ + ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / (R : ℂ) ^ 2) *
        Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) * (-I)
    have hmono := intervalIntegral.norm_integral_le_of_norm_le
      (f := F₃) (g := fun _ : ℝ => max B₃ 0 * Real.exp (-δ * T))
      (by linarith [Real.sqrt_nonneg (R ^ 2 - δ ^ 2)] : -Y ≤ Y)
      (Filter.Eventually.of_forall fun y hy => by
        have hrew : F₃ y = φ₃ y * Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) := by
          dsimp only [F₃, φ₃]; ring
        rw [hrew, norm_mul, Complex.norm_exp]
        have hre : (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)).re = -δ * T := by
          simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
            Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero]
        rw [hre]
        exact mul_le_mul_of_nonneg_right ((hB₃ y ⟨hy.1.le, hy.2⟩).trans (le_max_left _ _)) (Real.exp_nonneg _))
      (continuous_const.intervalIntegrable (μ := volume) (-Y) Y)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans_eq (by ring)
  simpa using (hlim1.add hlim2).add hlim3

private lemma newman_contour_decomp {U : Set ℂ} {R δ T : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    (hU : IsOpen U) (hDU : {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re} ⊆ U)
    {g gT : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g U) (hgT_diff : Differentiable ℂ gT) :
    let θ₀ := Real.arccos (-δ / R)
    let Y := Real.sqrt (R ^ 2 - δ ^ 2)
    let K_g : ℂ → ℂ := fun z => g z * (z⁻¹ + z / (R : ℂ) ^ 2)
    g 0 - gT 0 = (2 * (Real.pi : ℂ) * I)⁻¹ * (
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) - gT ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
      ((∫ θ in (-θ₀)..(-(Real.pi / 2)),
          K_g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ θ in (Real.pi / 2)..θ₀,
          K_g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ y in (-Y)..Y,
          K_g ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
            Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) * (-I))) -
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        gT ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)))) := by
  have hR : 0 < R := hδ.trans hδR
  let θ₀ := Real.arccos (-δ / R)
  let Y := Real.sqrt (R ^ 2 - δ ^ 2)
  have ⟨hθ_gt_half, _, _, _⟩ := arccos_bounds hδ hδR
  let F : ℂ → ℂ := fun z => (g z - gT z) * Complex.exp (z * (T : ℂ)) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hF_diff : DifferentiableOn ℂ F U := by
    refine ((hg_diff.sub hgT_diff.differentiableOn).mul
      (Complex.differentiable_exp.comp (differentiable_id.mul_const (T : ℂ))).differentiableOn).mul ?_
    exact ((differentiable_const (1 : ℂ)).add ((differentiable_id.pow 2).div_const _)).differentiableOn
  have hcauchy := newman_cauchy_formula hδ hδR hU hDU hF_diff
  have hF0 : F 0 = g 0 - gT 0 := by simp [F]
  rw [hF0] at hcauchy
  rw [hcauchy]; congr 1
  have hker : ∀ z : ℂ, z ≠ 0 → F z / z =
      (g z - gT z) * Complex.exp (z * (T : ℂ)) * (z⁻¹ + z / (R : ℂ) ^ 2) := fun z hz => by
    dsimp only [F]; field_simp [hz, Complex.ofReal_ne_zero.mpr hR.ne']
  let Φ_full : ℝ → ℂ := fun θ =>
    let z := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
    (g z - gT z) * Complex.exp (z * (T : ℂ)) * (z⁻¹ + z / (R : ℂ) ^ 2) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))
  let Φ_g : ℝ → ℂ := fun θ =>
    let z := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
    g z * (z⁻¹ + z / (R : ℂ) ^ 2) * Complex.exp (z * (T : ℂ)) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))
  let Φ_gT : ℝ → ℂ := fun θ =>
    let z := (R : ℂ) * Complex.exp ((θ : ℂ) * I)
    gT z * Complex.exp (z * (T : ℂ)) * (z⁻¹ + z / (R : ℂ) ^ 2) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))
  let Ψ_g : ℝ → ℂ := fun y =>
    let z := (-(δ : ℝ) : ℂ) - (y : ℂ) * I
    g z * (z⁻¹ + z / (R : ℂ) ^ 2) * Complex.exp (z * (T : ℂ)) * (-I)
  let Ψ_gT : ℝ → ℂ := fun y =>
    let z := (-(δ : ℝ) : ℂ) - (y : ℂ) * I
    gT z * Complex.exp (z * (T : ℂ)) * (z⁻¹ + z / (R : ℂ) ^ 2) * (-I)
  have harc_ne : ∀ θ : ℝ, (R : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := fun θ =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have hvert_ne : ∀ y : ℝ, (-(δ : ℝ) : ℂ) - (y : ℂ) * I ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hΦ_gT_cont : Continuous Φ_gT := by
    have harg : Continuous fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I) := by fun_prop
    exact (((hgT_diff.continuous.comp harg).mul
      (Complex.continuous_exp.comp (harg.mul continuous_const))).mul
      ((harg.inv₀ harc_ne).add (harg.div_const _))).mul (by fun_prop)
  have hΦ_g_cont : ContinuousOn Φ_g (Icc (-θ₀) θ₀) := fun θ hθ => by
    have harg : Continuous fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I) := by fun_prop
    have hgc : ContinuousAt (fun t : ℝ => g ((R : ℂ) * Complex.exp ((t : ℂ) * I))) θ :=
      ContinuousAt.comp (g := g) (f := fun t : ℝ => (R : ℂ) * Complex.exp ((t : ℂ) * I))
        (hg_diff.continuousOn.continuousAt (hU.mem_nhds (hDU (arc_mem_D hδ hδR hθ)))) harg.continuousAt
    exact (((hgc.mul ((harg.inv₀ harc_ne).continuousAt.add (harg.continuousAt.div_const _))).mul
      (Complex.continuous_exp.comp (harg.mul continuous_const)).continuousAt).mul
      (by fun_prop : Continuous fun t : ℝ => (R : ℂ) * I * Complex.exp ((t : ℂ) * I)).continuousAt).continuousWithinAt
  have hΦ_full_cont : ContinuousOn Φ_full (Icc (-θ₀) θ₀) := by
    refine (hΦ_g_cont.sub hΦ_gT_cont.continuousOn).congr fun θ _ => ?_
    dsimp only [Pi.sub_apply, Φ_full, Φ_g, Φ_gT]; ring
  have hΨ_g_cont : ContinuousOn Ψ_g (Icc (-Y) Y) := fun y hy => by
    have harg : Continuous fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I := by fun_prop
    have hgc : ContinuousAt (fun t : ℝ => g ((-(δ : ℝ) : ℂ) - (t : ℂ) * I)) y :=
      ContinuousAt.comp (g := g) (f := fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I)
        (hg_diff.continuousOn.continuousAt (hU.mem_nhds (hDU (vert_mem_D hδ hδR hy)))) harg.continuousAt
    exact (((hgc.mul ((harg.inv₀ hvert_ne).continuousAt.add (harg.continuousAt.div_const _))).mul
      (Complex.continuous_exp.comp (harg.mul continuous_const)).continuousAt).mul
      continuousAt_const).continuousWithinAt
  have hΨ_gT_cont : Continuous Ψ_gT := by
    have harg : Continuous fun t : ℝ => (-(δ : ℝ) : ℂ) - (t : ℂ) * I := by fun_prop
    exact (((hgT_diff.continuous.comp harg).mul
      (Complex.continuous_exp.comp (harg.mul continuous_const))).mul
      ((harg.inv₀ hvert_ne).add (harg.div_const _))).mul continuous_const
  have hHT_diff : DifferentiableOn ℂ
      (fun z : ℂ => gT z * Complex.exp (z * (T : ℂ)) * (z⁻¹ + z / (R : ℂ) ^ 2)) {z : ℂ | z ≠ 0} := by
    intro z hz
    have h1 := (hgT_diff z).mul ((Complex.differentiable_exp.comp (differentiable_id.mul_const (T : ℂ))) z)
    have h2 := (differentiableAt_inv hz).add (differentiableAt_id.div_const ((R : ℂ) ^ 2))
    exact (h1.mul h2).differentiableWithinAt
  have hcap := left_cap_contour_eq hδ hδR hHT_diff
  have hshift : (∫ θ in (-θ₀)..(-(Real.pi / 2)), Φ_gT θ) =
      ∫ θ in (2 * Real.pi - θ₀)..(3 * Real.pi / 2), Φ_gT θ := by
    have hper : ∀ θ : ℝ, Φ_gT (θ - 2 * Real.pi) = Φ_gT θ := fun θ => by
      have hexp : Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
        have h1 : ((θ - 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I - 2 * Real.pi * I := by push_cast; ring
        rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      dsimp only [Φ_gT]; rw [hexp]
    have h1 := intervalIntegral.integral_comp_sub_right Φ_gT (2 * Real.pi)
      (a := 2 * Real.pi - θ₀) (b := 3 * Real.pi / 2)
    have ha : 2 * Real.pi - θ₀ - 2 * Real.pi = -θ₀ := by ring
    have hb : 3 * Real.pi / 2 - 2 * Real.pi = -(Real.pi / 2) := by ring
    rw [ha, hb] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun θ _ => hper θ
  have hgT_left : (∫ θ in (-θ₀)..(-(Real.pi / 2)), Φ_gT θ) +
      (∫ θ in (Real.pi / 2)..θ₀, Φ_gT θ) + (∫ y in (-Y)..Y, Ψ_gT y) =
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Φ_gT θ := by
    rw [hshift, hcap]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hΦ_gT_cont.intervalIntegrable (μ := volume) (Real.pi / 2) θ₀)
      (hΦ_gT_cont.intervalIntegrable (μ := volume) θ₀ (2 * Real.pi - θ₀))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hΦ_gT_cont.intervalIntegrable (μ := volume) (Real.pi / 2) (2 * Real.pi - θ₀))
      (hΦ_gT_cont.intervalIntegrable (μ := volume) (2 * Real.pi - θ₀) (3 * Real.pi / 2))
    linear_combination h1 + h2
  dsimp only [contourD]
  have harc_eq : (∫ θ in (-θ₀)..θ₀, F ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) /
      ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) =
      ∫ θ in (-θ₀)..θ₀, Φ_full θ :=
    intervalIntegral.integral_congr fun θ _ => by rw [hker _ (harc_ne θ)]
  have hvert_eq : (∫ y in (-Y)..Y, F ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) /
      ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (-I)) =
      (∫ y in (-Y)..Y, Ψ_g y) - (∫ y in (-Y)..Y, Ψ_gT y) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.sqrt_nonneg (R ^ 2 - δ ^ 2)])).mpr
        hΨ_g_cont.integrableOn_Icc)
      (hΨ_gT_cont.intervalIntegrable (-Y) Y)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [hker _ (hvert_ne y)]; dsimp only [Ψ_g, Ψ_gT]; ring
  have hsplit1 : (∫ θ in (-θ₀)..θ₀, Φ_full θ) =
      (∫ θ in (-θ₀)..(-(Real.pi / 2)), Φ_full θ) +
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Φ_full θ) +
      (∫ θ in (Real.pi / 2)..θ₀, Φ_full θ) := by
    have hi1 : IntervalIntegrable Φ_full volume (-θ₀) (-(Real.pi / 2)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hΦ_full_cont.mono (Icc_subset_Icc le_rfl (by linarith [Real.pi_pos, hθ_gt_half]))).integrableOn_Icc
    have hi2 : IntervalIntegrable Φ_full volume (-(Real.pi / 2)) (Real.pi / 2) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mpr
        (hΦ_full_cont.mono (Icc_subset_Icc (by linarith) hθ_gt_half.le)).integrableOn_Icc
    have hi3 : IntervalIntegrable Φ_full volume (Real.pi / 2) θ₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hθ_gt_half.le).mpr
        (hΦ_full_cont.mono (Icc_subset_Icc (by linarith [Real.pi_pos, hθ_gt_half]) le_rfl)).integrableOn_Icc
    have h12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    linear_combination -h12 - h123
  have hsub1 : (∫ θ in (-θ₀)..(-(Real.pi / 2)), Φ_full θ) =
      (∫ θ in (-θ₀)..(-(Real.pi / 2)), Φ_g θ) - (∫ θ in (-θ₀)..(-(Real.pi / 2)), Φ_gT θ) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hΦ_g_cont.mono (Icc_subset_Icc le_rfl (by linarith [Real.pi_pos, hθ_gt_half]))).integrableOn_Icc)
      (hΦ_gT_cont.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ => by dsimp only [Φ_full, Φ_g, Φ_gT]; ring
  have hsub2 : (∫ θ in (Real.pi / 2)..θ₀, Φ_full θ) =
      (∫ θ in (Real.pi / 2)..θ₀, Φ_g θ) - (∫ θ in (Real.pi / 2)..θ₀, Φ_gT θ) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hθ_gt_half.le).mpr
        (hΦ_g_cont.mono (Icc_subset_Icc (by linarith [Real.pi_pos, hθ_gt_half]) le_rfl)).integrableOn_Icc)
      (hΦ_gT_cont.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ => by dsimp only [Φ_full, Φ_g, Φ_gT]; ring
  rw [harc_eq, hvert_eq, hsplit1, hsub1, hsub2, ← hgT_left]; ring

private theorem newman_tauberian {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ t ≥ 0, ‖f t‖ ≤ M)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (4 * M / ε + 1)
  have hR_pos : 0 < R := by positivity
  have h2MR : 2 * M / R < ε / 2 := by
    have h1 : 4 * M / ε + 1 ≤ R := le_max_right _ _
    have h2 : 4 * M / ε < R := by linarith
    have h3 : 4 * M < R * ε := (div_lt_iff₀ hε).mp h2
    rw [div_lt_div_iff₀ hR_pos two_pos]; linarith
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨ρ, hρ_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU (fun _ hz => hU_sub hz.2)
  let δ : ℝ := min (R / 2) (ρ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδR : δ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hDU : {z : ℂ | ‖z‖ ≤ R ∧ -δ ≤ z.re} ⊆ U := by
    intro z hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hre : 0 ≤ z.re
    · exact ⟨z, ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1, hre⟩,
        by simpa using hρ_pos⟩
    · let w : ℂ := ⟨0, z.im⟩
      refine ⟨w, ⟨?_, by simp [w]⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hw : ‖w‖ = |z.im| := by
          have h1 : ‖w‖ ^ 2 = z.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w, sq]
          exact (sq_eq_sq₀ (norm_nonneg w) (abs_nonneg z.im)).mp (h1.trans (sq_abs _).symm)
        rw [hw]; exact (Complex.abs_im_le_norm z).trans hz.1
      · rw [dist_eq_norm]
        have hzw : z - w = (z.re : ℂ) := by apply Complex.ext <;> simp [w]
        rw [hzw, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hre)]
        have hδρ : δ ≤ ρ / 2 := min_le_right _ _
        linarith [hz.2]
  have hlim_g := newman_left_g_tendsto_zero hδ_pos hδR hU hDU hg_diff
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim_g) (2 * Real.pi * (ε / 2)) (by positivity)
  refine ⟨max T₀ 0, fun T hT => ?_⟩
  have hT_nn : 0 ≤ T := (le_max_right _ _).trans hT
  have hT_ge : T₀ ≤ T := (le_max_left _ _).trans hT
  let gT : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))
  have hgT_diff : Differentiable ℂ gT := trunc_laplace_diff hM hf_meas hf_bdd hT_nn
  have hgT_0 : gT 0 = ∫ t in (0 : ℝ)..T, f t := by simp [gT]
  have hdecomp := newman_contour_decomp (T := T) hδ_pos hδR hU hDU hg_diff hgT_diff
  rw [dist_eq_norm, ← hgT_0, norm_sub_rev, hdecomp, norm_mul, norm_inv]
  have h2pi_norm : ‖(2 : ℂ) * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one]
  rw [h2pi_norm]
  have hb1 := newman_right_arc_bound hR_pos hT_nn hf_meas hf_bdd hg_eq
  have hb2 := newman_left_trunc_bound hM hR_pos hT_nn hf_bdd
  have hb3 := hT₀ T hT_ge
  rw [dist_zero_right] at hb3
  have htri : ‖(∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) - gT ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
      ((∫ θ in (-Real.arccos (-δ / R))..(-(Real.pi / 2)),
          g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ θ in (Real.pi / 2)..(Real.arccos (-δ / R)),
          g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ y in (-Real.sqrt (R ^ 2 - δ ^ 2))..(Real.sqrt (R ^ 2 - δ ^ 2)),
          g ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
            (((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ + ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / (R : ℂ) ^ 2) *
            Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) * (-I))) -
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        gT ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)))‖ <
      2 * Real.pi * M / R + 2 * Real.pi * (ε / 2) + 2 * Real.pi * M / R := by
    have h1 := norm_sub_le ((∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) - gT ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
      ((∫ θ in (-Real.arccos (-δ / R))..(-(Real.pi / 2)),
          g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ θ in (Real.pi / 2)..(Real.arccos (-δ / R)),
          g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ y in (-Real.sqrt (R ^ 2 - δ ^ 2))..(Real.sqrt (R ^ 2 - δ ^ 2)),
          g ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
            (((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ + ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / (R : ℂ) ^ 2) *
            Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) * (-I))))
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        gT ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)))
    have h2 := norm_add_le (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) - gT ((R : ℂ) * Complex.exp ((θ : ℂ) * I))) *
          Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
          (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
          ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I)))
      ((∫ θ in (-Real.arccos (-δ / R))..(-(Real.pi / 2)),
          g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ θ in (Real.pi / 2)..(Real.arccos (-δ / R)),
          g ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) *
            (((R : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ + ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) / (R : ℂ) ^ 2) *
            Complex.exp (((R : ℂ) * Complex.exp ((θ : ℂ) * I)) * (T : ℂ)) *
            ((R : ℂ) * I * Complex.exp ((θ : ℂ) * I))) +
       (∫ y in (-Real.sqrt (R ^ 2 - δ ^ 2))..(Real.sqrt (R ^ 2 - δ ^ 2)),
          g ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) *
            (((-(δ : ℝ) : ℂ) - (y : ℂ) * I)⁻¹ + ((-(δ : ℝ) : ℂ) - (y : ℂ) * I) / (R : ℂ) ^ 2) *
            Complex.exp (((-(δ : ℝ) : ℂ) - (y : ℂ) * I) * (T : ℂ)) * (-I)))
    linarith
  calc (2 * Real.pi)⁻¹ * _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * M / R + 2 * Real.pi * (ε / 2) + 2 * Real.pi * M / R) :=
        mul_lt_mul_of_pos_left htri (by positivity)
    _ = 2 * M / R + ε / 2 := by field_simp [Real.pi_ne_zero]; ring
    _ < ε := by linarith

/- Section 3: Application to w(n) = Λ(n) * (1 - χ(n)) for Odd Prime d -/

private lemma hasDerivAt_ofReal_cpow_const {t : ℝ} (ht : 0 < t) (p : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ p) (p * (t : ℂ) ^ (p - 1)) t := by
  have hev : (fun x : ℝ => (x : ℂ) ^ p) =ᶠ[𝓝 t] fun x : ℝ => Complex.exp ((Real.log x : ℂ) * p) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'),
      Complex.ofReal_log (Set.mem_Ioi.mp hx).le]
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) * p) ((t⁻¹ : ℝ) * p) t := by
    have h1 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      HasDerivAt.ofReal_comp (Real.hasDerivAt_log ht.ne')
    exact h1.mul_const p
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * p))
      (Complex.exp ((Real.log t : ℂ) * p) * ((t⁻¹ : ℝ) * p)) t :=
    hasDerivAt_comp_real (Complex.hasDerivAt_exp _) hlog
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.ofReal_log ht.le, ← Complex.cpow_def_of_ne_zero htC,
    Complex.cpow_sub _ _ htC, Complex.cpow_one, Complex.ofReal_inv]
  ring


private lemma psiAP_bounds (D : ℕ) [NeZero D] {x : ℝ} (hx : 0 ≤ x) :
    let w := fun k : ℕ => (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k
    0 ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n) ∧
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n) ≤ (D.totient : ℝ) * (Real.log 4 + 4) * x := by
  dsimp only
  refine ⟨Finset.sum_nonneg fun n _ =>
    mul_nonneg (Nat.cast_nonneg _) (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n), ?_⟩
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (D.totient : ℝ) * ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt.residueClass_le _ n) (Nat.cast_nonneg _)
  have hpsi : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_sum_Icc x]
    have heq : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [heq, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hcheb := Chebyshev.psi_le_const_mul_self hx
  have hφ : (0 : ℝ) ≤ (D.totient : ℝ) := Nat.cast_nonneg _
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (D.totient : ℝ) * ArithmeticFunction.vonMangoldt n := h1
    _ = (D.totient : ℝ) * Chebyshev.psi x := by rw [← Finset.mul_sum, hpsi]
    _ ≤ (D.totient : ℝ) * ((Real.log 4 + 4) * x) := mul_le_mul_of_nonneg_left hcheb hφ
    _ = (D.totient : ℝ) * (Real.log 4 + 4) * x := by ring

private lemma laplace_eq_residueClass (D : ℕ) [NeZero D] {z : ℂ} (hz : 0 < z.re) :
    let w := fun k : ℕ => (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k
    let S := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n
    (∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * S (Real.exp u) - 1 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) =
      ((D.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod D) (z + 1) - 1) / (z + 1) := by
  dsimp only
  let w : ℕ → ℝ := fun k => (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k
  let S : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n
  let s : ℂ := z + 1
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs_ne0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hS_mono : Monotone S := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
      fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n)
  have hS_meas : Measurable S := hS_mono.measurable
  have hw0 : w 0 = 0 := by simp [w]
  have hw1 : w 1 = 0 := by
    simp [w, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
  have hIcc0 : ∀ x : ℝ, (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (w n : ℂ)) = (S x : ℂ) := fun x => by
    have heq : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [heq, Finset.sum_insert (by simp), hw0, Complex.ofReal_zero, zero_add]
    simp [S]
  have hIcc01 : (∑ n ∈ Finset.Icc 0 1, (w n : ℂ)) = 0 := by
    have h1 := hIcc0 1; rw [Nat.floor_one] at h1; rw [h1]; simp [S, hw1]
  have habel : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.Icc 1 N, (w k : ℂ) / (k : ℂ) ^ s) =
        (N : ℂ) ^ (-s) * (S N : ℂ) +
          s * ∫ t in Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ) := by
    intro N hN
    have hdiff : ∀ t ∈ Icc (1 : ℝ) (N : ℝ),
        DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) ^ (-s)) t := fun t ht =>
      (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one ht.1) (-s)).differentiableAt
    have hderiv_eq : ∀ t ∈ Icc (1 : ℝ) (N : ℝ),
        deriv (fun x : ℝ => (x : ℂ) ^ (-s)) t = (-s) * (t : ℂ) ^ (-s - 1) := fun t ht =>
      (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one ht.1) (-s)).deriv
    have hint_d : IntegrableOn (deriv (fun x : ℝ => (x : ℂ) ^ (-s))) (Icc (1 : ℝ) (N : ℝ)) volume := by
      refine ContinuousOn.integrableOn_Icc ?_
      have hc : ContinuousOn (fun x : ℝ => (-s) * (x : ℂ) ^ (-s - 1)) (Icc (1 : ℝ) (N : ℝ)) := by
        intro x hx
        have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (-s - 1)) x :=
          Complex.continuousAt_ofReal_cpow_const x (-s - 1) (Or.inr (lt_of_lt_of_le zero_lt_one hx.1).ne')
        exact (continuousAt_const.mul h1).continuousWithinAt
      exact hc.congr fun x hx => hderiv_eq x hx
    have hsum := sum_mul_eq_sub_sub_integral_mul (c := fun n => (w n : ℂ))
      (f := fun x : ℝ => (x : ℂ) ^ (-s)) zero_le_one (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)) hdiff hint_d
    have hIcc_N : (∑ k ∈ Finset.Icc 0 ⌊(N : ℝ)⌋₊, (w k : ℂ)) = (S N : ℂ) := hIcc0 N
    rw [hIcc_N, Nat.floor_one, hIcc01, mul_zero, sub_zero, Nat.floor_natCast] at hsum
    have hIcc_Ioc : (∑ k ∈ Finset.Icc 1 N, (w k : ℂ) / (k : ℂ) ^ s) =
        ∑ k ∈ Finset.Ioc 1 N, ((k : ℝ) : ℂ) ^ (-s) * (w k : ℂ) := by
      have heq : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [heq, Finset.sum_insert (by simp), hw1, Complex.ofReal_zero, zero_div, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.cpow_neg, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
    rw [hIcc_Ioc, hsum]
    have hint_eq : (∫ t in Ioc (1 : ℝ) (N : ℝ), deriv (fun x : ℝ => (x : ℂ) ^ (-s)) t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (w k : ℂ))) =
        (-s) * ∫ t in Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hderiv_eq t (Ioc_subset_Icc_self ht), hIcc0 t]; ring
    rw [hint_eq, Complex.ofReal_natCast]; ring
  have hint_mellin : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * (S t : ℂ)) (Ioi 1) volume := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul ((D.totient : ℝ) * (Real.log 4 + 4))) ?_ ?_
    · have hc1 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) := by
        refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
        exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr (lt_trans zero_lt_one ht).ne')).continuousWithinAt
      exact hc1.mul (Complex.continuous_ofReal.measurable.comp hS_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_real, Real.norm_eq_abs]
      have hSb := psiAP_bounds D htpos.le
      rw [abs_of_nonneg hSb.1]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre]
      calc t ^ (-s.re - 1) * S t ≤ t ^ (-s.re - 1) * ((D.totient : ℝ) * (Real.log 4 + 4) * t) :=
            mul_le_mul_of_nonneg_left hSb.2 (Real.rpow_nonneg htpos.le _)
        _ = (D.totient : ℝ) * (Real.log 4 + 4) * (t ^ (-s.re - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (D.totient : ℝ) * (Real.log 4 + 4) * t ^ (-s.re) := by rw [← Real.rpow_add htpos, sub_add_cancel]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (N : ℂ) ^ (-s) * (S N : ℂ) + s * ∫ t in Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ))
      atTop (𝓝 (s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ))) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℂ) ^ (-s) * (S N : ℂ)) atTop (𝓝 0) := by
      have hup : Tendsto (fun N : ℕ => (D.totient : ℝ) * (Real.log 4 + 4) * (N : ℝ) ^ (-(s.re - 1))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp tendsto_natCast_atTop_atTop).const_mul
          ((D.totient : ℝ) * (Real.log 4 + 4))
      refine squeeze_zero_norm' ?_ hup
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos,
        Complex.norm_real, Real.norm_eq_abs]
      have hSb := psiAP_bounds D hNpos.le
      rw [abs_of_nonneg hSb.1]
      simp only [Complex.neg_re]
      calc (N : ℝ) ^ (-s.re) * S N ≤ (N : ℝ) ^ (-s.re) * ((D.totient : ℝ) * (Real.log 4 + 4) * N) :=
            mul_le_mul_of_nonneg_left hSb.2 (Real.rpow_nonneg hNpos.le _)
        _ = (D.totient : ℝ) * (Real.log 4 + 4) * ((N : ℝ) ^ (-s.re) * (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (D.totient : ℝ) * (Real.log 4 + 4) * (N : ℝ) ^ (-(s.re - 1)) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
    have h2 : Tendsto (fun N : ℕ => ∫ t in Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ))
        atTop (𝓝 (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ))) := by
      have := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hint_mellin tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact intervalIntegral.integral_of_le (by exact_mod_cast hN)
    simpa using h1.add (h2.const_mul s)
  have hL_res_sum : LSeriesSummable (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <|
      (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1 : ZMod D)).trans_lt (by exact_mod_cast hs_re)
  have hw_fun : (fun k : ℕ => (w k : ℂ)) =
      (D.totient : ℂ) • (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k : ℂ)) := by
    ext k; simp [w]
  have hL_sum : LSeriesSummable (fun k : ℕ => (w k : ℂ)) s := by
    rw [hw_fun]; exact hL_res_sum.smul (D.totient : ℂ)
  have hlim_lhs : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (w k : ℂ) / (k : ℂ) ^ s)
      atTop (𝓝 (LSeries (fun k : ℕ => (w k : ℂ)) s)) := by
    have h1 := hL_sum.hasSum.tendsto_sum_nat
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    dsimp only [Function.comp_def]
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [LSeries.term_of_ne_zero hk0]
  have hmellin_eq : LSeries (fun k : ℕ => (w k : ℂ)) s =
      s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        (∑ k ∈ Finset.Icc 1 N, (w k : ℂ) / (k : ℂ) ^ s) =
        (N : ℂ) ^ (-s) * (S N : ℂ) + s * ∫ t in Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN using habel N hN
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (heq.mono fun _ h => h.symm))
  have hL_val : LSeries (fun k : ℕ => (w k : ℂ)) s =
      (D.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod D) s + 1 / z := by
    have haux := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := D) (a := (1 : ZMod D)) isUnit_one hs_re
    have hφ_ne : (D.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))).ne'
    have hsm1 : s - 1 = z := by dsimp only [s]; ring
    rw [hw_fun, LSeries_smul]
    have hLres : LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k : ℂ)) s =
        ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod D) s + (D.totient : ℂ)⁻¹ / z := by
      dsimp only at haux; rw [haux, hsm1]; ring
    rw [hLres, mul_add]
    congr 1
    field_simp [hφ_ne]
  have hpoint_exp : ∀ u : ℝ,
      Real.exp u • (((Real.exp u : ℝ) : ℂ) ^ (-s - 1) * (S (Real.exp u) : ℂ)) =
      ((Real.exp (-u) * S (Real.exp u) : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) := fun u => by
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp]
    have hexp : Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (-s - 1)) =
        Complex.exp (-(u : ℂ)) * Complex.exp (-z * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [s]; ring
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    linear_combination (S (Real.exp u) : ℂ) * hexp
  have hsub_exp : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ)) =
      ∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * S (Real.exp u) : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) := by
    have h := integral_comp_exp_Ioi (fun t : ℝ => (t : ℂ) ^ (-s - 1) * (S t : ℂ)) 0
    rw [Real.exp_zero] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => hpoint_exp u
  have hint_exp_u : IntegrableOn (fun u : ℝ => Complex.exp (-z * (u : ℂ))) (Ioi 0) volume := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0)
      ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-z * (u : ℂ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero, le_rfl]
  have hexp_int : (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ))) = 1 / z := by
    have hlim := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint_exp_u tendsto_id
    have hlim2 : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ))) atTop (𝓝 (1 / z)) := by
      have hz0 : -z ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hz0' : z ≠ 0 := neg_ne_zero.mp hz0
      have hconv : Tendsto (fun T : ℝ => (Complex.exp (-z * (T : ℂ)) - 1) / (-z)) atTop (𝓝 ((0 - 1) / (-z))) := by
        have hce : Tendsto (fun T : ℝ => Complex.exp (-z * (T : ℂ))) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun T : ℝ => Real.exp (-z.re * T)) ?_
            (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -z.re < 0)))
          filter_upwards with T
          rw [Complex.norm_exp]
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, mul_zero, sub_zero, le_rfl]
        exact (hce.sub_const 1).div_const (-z)
      have heq0 : (0 - 1 : ℂ) / (-z) = 1 / z := by field_simp [hz0, hz0']; ring
      rw [heq0] at hconv
      refine hconv.congr fun T => ?_
      have hd : ∀ u ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)) / (-z)) (Complex.exp (-z * (u : ℂ))) u := fun u _ => by
        have h1 : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) u := by
          simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-z)
        have h2 := (hasDerivAt_comp_real (Complex.hasDerivAt_exp _) h1).div_const (-z)
        refine h2.congr_deriv ?_; field_simp [hz0, hz0']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * (t : ℂ))).intervalIntegrable 0 T)]
      simp [sub_div]
    exact tendsto_nhds_unique hlim hlim2
  have hint_S_u : IntegrableOn (fun u : ℝ =>
      ((Real.exp (-u) * S (Real.exp u) : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) (Ioi 0) volume := by
    have h := (integrableOn_comp_exp_Ioi (fun t : ℝ => (t : ℂ) ^ (-s - 1) * (S t : ℂ)) 0).mpr (by simpa using hint_mellin)
    exact h.congr_fun (fun u _ => hpoint_exp u) measurableSet_Ioi
  have hsub_int : (∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * S (Real.exp u) - 1 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) =
      (∫ u in Ioi (0 : ℝ), ((Real.exp (-u) * S (Real.exp u) : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) -
      (∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ))) := by
    rw [← integral_sub hint_S_u hint_exp_u]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    push_cast; ring
  rw [hsub_int, ← hsub_exp, hexp_int]
  have hdiv : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * (S t : ℂ)) =
      LSeries (fun k : ℕ => (w k : ℂ)) s / s := by
    rw [hmellin_eq, mul_div_cancel_left₀ _ hs_ne0]
  rw [hdiv, hL_val]
  have hz_ne0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hz1 : z + 1 ≠ 0 := hs_ne0
  dsimp only [s]
  have hkey : (1 / z) / (z + 1) - 1 / z = -1 / (z + 1) := by field_simp [hz_ne0, hz1]; ring
  linear_combination hkey

private lemma tendsto_integral_psiAP_sub_id (D : ℕ) [NeZero D] :
    let w := fun k : ℕ => (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k
    let S := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n
    ∃ L : ℝ, Tendsto (fun X : ℝ => ∫ x in (1 : ℝ)..X, (S x - x) / x ^ 2) atTop (𝓝 L) := by
  classical
  dsimp only
  let w : ℕ → ℝ := fun k => (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k
  let S : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n
  let f : ℝ → ℂ := fun u => ((Real.exp (-u) * S (Real.exp u) - 1 : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z =>
    ((D.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod D) (z + 1) - 1) / (z + 1)
  let Tset : Finset (DirichletCharacter ℂ D) := ({1}ᶜ : Finset (DirichletCharacter ℂ D))
  let U : Set ℂ := {z : ℂ | z + 1 ≠ 0 ∧ DirichletCharacter.LFunctionTrivChar₁ D (z + 1) ≠ 0 ∧
    ∀ χ ∈ Tset, DirichletCharacter.LFunction χ (z + 1) ≠ 0}
  have hL1_diff : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ D) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ D
  have hLχ_diff : ∀ χ ∈ Tset, Differentiable ℂ (DirichletCharacter.LFunction χ) := by
    intro χ hχ
    have hne : χ ≠ 1 := by simpa only [Tset, Finset.mem_compl, Finset.mem_singleton] using hχ
    exact DirichletCharacter.differentiable_LFunction hne
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} := isOpen_ne.preimage (continuous_id.add continuous_const)
    have h2 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ D (z + 1) ≠ 0} :=
      isOpen_ne.preimage (hL1_diff.continuous.comp (continuous_id.add continuous_const))
    have h3 : IsOpen {z : ℂ | ∀ χ ∈ Tset, DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
      have heq : {z : ℂ | ∀ χ ∈ Tset, DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
          ⋂ χ ∈ Tset, {z : ℂ | DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
        ext z; simp
      rw [heq]
      exact isOpen_biInter_finset fun χ hχ =>
        isOpen_ne.preimage ((hLχ_diff χ hχ).continuous.comp (continuous_id.add continuous_const))
    exact h1.inter (h2.inter h3)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz_re : 0 ≤ z.re := hz
    have hre1 : 1 ≤ (z + 1).re := by simp; linarith
    refine ⟨fun h => by have := congrArg Complex.re h; simp at this; linarith, ?_, ?_⟩
    · by_cases hz0 : z = 0
      · rw [hz0, zero_add]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero D
      · have hs1 : z + 1 ≠ 1 := by intro h; exact hz0 (by have := congrArg (· - 1) h; simpa using this)
        rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
        exact mul_ne_zero (sub_ne_zero.mpr hs1)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ D) (.inr hs1) hre1)
    · intro χ hχ
      have hne : χ ≠ 1 := by simpa only [Tset, Finset.mem_compl, Finset.mem_singleton] using hχ
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hne) hre1
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hshift : DifferentiableAt ℂ (fun w : ℂ => w + 1) z := differentiableAt_id.add (differentiableAt_const 1)
    have hdL1_all : Differentiable ℂ (deriv (DirichletCharacter.LFunctionTrivChar₁ D)) :=
      differentiableOn_univ.mp (hL1_diff.differentiableOn.deriv isOpen_univ)
    have hdL1 : DifferentiableAt ℂ (fun w : ℂ => deriv (DirichletCharacter.LFunctionTrivChar₁ D) (w + 1)) z :=
      DifferentiableAt.comp (g := deriv (DirichletCharacter.LFunctionTrivChar₁ D))
        (f := fun w : ℂ => w + 1) z (hdL1_all (z + 1)) hshift
    have hL1 : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ D (w + 1)) z :=
      DifferentiableAt.comp (g := DirichletCharacter.LFunctionTrivChar₁ D)
        (f := fun w : ℂ => w + 1) z (hL1_diff (z + 1)) hshift
    have hterm1 : DifferentiableAt ℂ
        (fun w : ℂ => -deriv (DirichletCharacter.LFunctionTrivChar₁ D) (w + 1) /
          DirichletCharacter.LFunctionTrivChar₁ D (w + 1)) z :=
      hdL1.neg.div hL1 hz.2.1
    have hsum : DifferentiableAt ℂ
        (fun w : ℂ => ∑ χ ∈ Tset,
          χ (1 : ZMod D)⁻¹ * deriv (DirichletCharacter.LFunction χ) (w + 1) /
            DirichletCharacter.LFunction χ (w + 1)) z := by
      refine DifferentiableAt.fun_sum fun χ hχ => ?_
      have hdχ_all : Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) :=
        differentiableOn_univ.mp ((hLχ_diff χ hχ).differentiableOn.deriv isOpen_univ)
      have hdχ : DifferentiableAt ℂ (fun w : ℂ => deriv (DirichletCharacter.LFunction χ) (w + 1)) z :=
        DifferentiableAt.comp (g := deriv (DirichletCharacter.LFunction χ))
          (f := fun w : ℂ => w + 1) z (hdχ_all (z + 1)) hshift
      have hχ_at : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunction χ (w + 1)) z :=
        DifferentiableAt.comp (g := DirichletCharacter.LFunction χ)
          (f := fun w : ℂ => w + 1) z ((hLχ_diff χ hχ) (z + 1)) hshift
      exact (hdχ.const_mul (χ (1 : ZMod D)⁻¹)).div hχ_at (hz.2.2 χ hχ)
    have haux_eq :
        (fun w : ℂ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod D) (w + 1)) =
        (fun w : ℂ => (D.totient : ℂ)⁻¹ *
          (-deriv (DirichletCharacter.LFunctionTrivChar₁ D) (w + 1) /
            DirichletCharacter.LFunctionTrivChar₁ D (w + 1) -
          ∑ χ ∈ Tset,
            χ (1 : ZMod D)⁻¹ * deriv (DirichletCharacter.LFunction χ) (w + 1) /
              DirichletCharacter.LFunction χ (w + 1))) := by
      funext w
      unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
      rw [Finset.sum_congr (s₂ := Tset) (by ext χ; simp [Tset]) (fun _ _ => rfl)]
    have haux : DifferentiableAt ℂ
        (fun w : ℂ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod D) (w + 1)) z := by
      rw [haux_eq]
      exact (hterm1.fun_sub hsum).const_mul ((D.totient : ℂ)⁻¹)
    have hnum : DifferentiableAt ℂ
        (fun w : ℂ => (D.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod D) (w + 1) - 1) z :=
      (haux.const_mul (D.totient : ℂ)).sub (differentiableAt_const 1)
    exact (hnum.div hshift hz.1).differentiableWithinAt
  have hS_mono : Monotone S := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
      fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n)
  have hf_meas : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_exp.comp continuous_neg).measurable.mul
        (hS_mono.measurable.comp Real.continuous_exp.measurable)).sub measurable_const)).aestronglyMeasurable
  let M : ℝ := (D.totient : ℝ) * (Real.log 4 + 4) + 1
  have hM_nn : 0 ≤ M := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num); positivity
  have hf_bdd : ∀ u ≥ 0, ‖f u‖ ≤ M := fun u _ => by
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hSb := psiAP_bounds D (Real.exp_pos u).le
    have h1 : 0 ≤ Real.exp (-u) * S (Real.exp u) := mul_nonneg (Real.exp_pos _).le hSb.1
    have h2 : Real.exp (-u) * S (Real.exp u) ≤ (D.totient : ℝ) * (Real.log 4 + 4) := by
      calc Real.exp (-u) * S (Real.exp u)
          ≤ Real.exp (-u) * ((D.totient : ℝ) * (Real.log 4 + 4) * Real.exp u) :=
            mul_le_mul_of_nonneg_left hSb.2 (Real.exp_pos _).le
        _ = (D.totient : ℝ) * (Real.log 4 + 4) * (Real.exp (-u) * Real.exp u) := by ring
        _ = (D.totient : ℝ) * (Real.log 4 + 4) := by rw [← Real.exp_add]; simp
    rw [abs_le]; constructor <;> linarith
  have hnewman := newman_tauberian hM_nn hf_meas hf_bdd hU_open hU_sub hg_diff
    (fun z hz => (laplace_eq_residueClass D hz).symm)
  have hre_lim : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, (Real.exp (-u) * S (Real.exp u) - 1))
      atTop (𝓝 (g 0).re) := by
    have h1 := (Complex.continuous_re.tendsto (g 0)).comp hnewman
    refine h1.congr fun T => ?_
    dsimp only [Function.comp_def, f]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  refine ⟨(g 0).re, ?_⟩
  have hcomp := hre_lim.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  dsimp only [Function.comp_def]
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [intervalIntegral.integral_of_le hlogX, intervalIntegral.integral_of_le hX]
  have hsub := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    (s := Ioc 0 (Real.log X)) measurableSet_Ioc
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u _ v _ h => Real.exp_injective h)
    (fun x => (S x - x) / x ^ 2)
  have himg : Real.exp '' Ioc 0 (Real.log X) = Ioc 1 X := by
    ext x; constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨by simpa using Real.exp_lt_exp.mpr hu1,
        (Real.exp_le_exp.mpr hu2).trans_eq (Real.exp_log (zero_lt_one.trans_le hX))⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨Real.log x, ⟨Real.log_pos hx1, Real.log_le_log (zero_lt_one.trans hx1) hx2⟩,
        Real.exp_log (zero_lt_one.trans hx1)⟩
  rw [himg] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  rw [smul_eq_mul, abs_of_pos (Real.exp_pos u), Real.exp_neg]
  have hne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp [hne]

/- Section 4: PNT in Arithmetic Progressions and Dyadic Prime Count Lower Bound -/

private lemma tendsto_psiAP_scaled_div (D : ℕ) [NeZero D] :
    let w := fun k : ℕ => (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k
    let S := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n
    Tendsto (fun X : ℝ => S X * X⁻¹) atTop (𝓝 1) := by
  dsimp only
  let w : ℕ → ℝ := fun k => (D.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) k
  let S : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n
  have hS_mono : Monotone S := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
      fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n)
  obtain ⟨L, hI_lim0⟩ := tendsto_integral_psiAP_sub_id D
  have hI_lim : Tendsto (fun X : ℝ => ∫ x in (1 : ℝ)..X, (S x - x) / x ^ 2) atTop (𝓝 L) := hI_lim0
  have hS_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun x : ℝ => (S x - x) / x ^ 2) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 : IntegrableOn (fun x : ℝ => S x / x ^ 2) (Icc a b) volume := by
      refine Integrable.mono' ((continuous_const : Continuous fun _ : ℝ => S b).integrableOn_Icc)
        ((hS_mono.measurable.div (continuous_pow 2).measurable).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hxp : 0 < x := lt_of_lt_of_le zero_lt_one (ha.trans hx.1)
      have hSnn : 0 ≤ S x := (psiAP_bounds D hxp.le).1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hSnn (sq_nonneg x))]
      exact (div_le_self hSnn (by nlinarith [ha, hx.1])).trans (hS_mono hx.2)
    have h2 : IntegrableOn (fun x : ℝ => x / x ^ 2) (Icc a b) volume :=
      (ContinuousOn.div continuousOn_id (continuousOn_pow 2)
        fun x hx => pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (ha.trans hx.1)).ne').integrableOn_Icc
    exact (h1.sub h2).congr_fun (fun x _ => (sub_div _ _ _).symm) measurableSet_Icc
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc1_pos : 0 < δ - Real.log (1 + δ) := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + δ) (by linarith : (1 + δ) ≠ 1)
    linarith
  have hneg_c2 : Real.log (1 - δ) + δ < 0 := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - δ) (by linarith : 1 - δ ≠ 1)
    linarith
  have hlim_diff1 : Tendsto (fun X : ℝ => ∫ x in X..((1 + δ) * X), (S x - x) / x ^ 2) atTop (𝓝 0) := by
    have h1 := (hI_lim.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 + δ))).sub hI_lim
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    dsimp only [Function.comp_def, id_eq]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hS_int 1 X le_rfl hX) (hS_int X ((1 + δ) * X) hX (by nlinarith))
    linarith
  have hlim_diff2 : Tendsto (fun X : ℝ => ∫ x in ((1 - δ) * X)..X, (S x - x) / x ^ 2) atTop (𝓝 0) := by
    have h1 := hI_lim.sub (hI_lim.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - δ)))
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 / (1 - δ))] with X hX
    dsimp only [Function.comp_def, id_eq]
    have h1mX : 1 ≤ (1 - δ) * X := by
      have hpos : 0 < 1 - δ := by linarith
      have := (div_le_iff₀ hpos).mp hX
      linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hS_int 1 ((1 - δ) * X) le_rfl h1mX) (hS_int ((1 - δ) * X) X h1mX (by nlinarith))
    linarith
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp hlim_diff1) (δ - Real.log (1 + δ)) hc1_pos
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp hlim_diff2) (-(Real.log (1 - δ) + δ)) (by linarith)
  refine ⟨max (max X₁ X₂) (1 / (1 - δ)), fun X hX => ?_⟩
  have hX_ge1 : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_ge2 : X₂ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_ge_inv : 1 / (1 - δ) ≤ X := (le_max_right _ _).trans hX
  have h1mX : 1 ≤ (1 - δ) * X := by
    have hpos : 0 < 1 - δ := by linarith
    have := (div_le_iff₀ hpos).mp hX_ge_inv
    linarith
  have hX_ge_one : 1 ≤ X := by nlinarith
  have hX_pos : 0 < X := by linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hle; rw [not_lt] at hle
    have hSX_le : S X ≤ (1 - δ) * X := by
      have h1 : S X * X⁻¹ ≤ 1 - δ := by linarith
      have := mul_le_mul_of_nonneg_right h1 hX_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hX_pos.ne', mul_one] at this
    have hint_le : (∫ x in ((1 - δ) * X)..X, (S x - x) / x ^ 2) ≤
        ∫ x in ((1 - δ) * X)..X, ((1 - δ) * X - x) / x ^ 2 := by
      refine intervalIntegral.integral_mono_on (by nlinarith)
        (hS_int ((1 - δ) * X) X h1mX (by nlinarith))
        ((ContinuousOn.div (continuousOn_const.sub continuousOn_id) (continuousOn_pow 2)
          fun x hx => pow_ne_zero 2 (by linarith [hx.1, h1mX])).intervalIntegrable_of_Icc (by nlinarith))
        fun x hx => div_le_div_of_nonneg_right (by linarith [hS_mono hx.2]) (sq_nonneg x)
    have heval : (∫ x in ((1 - δ) * X)..X, ((1 - δ) * X - x) / x ^ 2) = δ + Real.log (1 - δ) := by
      have hd : ∀ x ∈ uIcc ((1 - δ) * X) X,
          HasDerivAt (fun t : ℝ => -((1 - δ) * X) / t - Real.log t) (((1 - δ) * X - x) / x ^ 2) x := by
        intro x hx
        rw [uIcc_of_le (by nlinarith)] at hx
        have hxp : 0 < x := by linarith [hx.1, h1mX]
        have h1 := ((hasDerivAt_inv hxp.ne').const_mul (-((1 - δ) * X))).sub (Real.hasDerivAt_log hxp.ne')
        refine h1.congr_deriv ?_; field_simp [hxp.ne']
      have hc : ContinuousOn (fun x : ℝ => ((1 - δ) * X - x) / x ^ 2) (uIcc ((1 - δ) * X) X) := by
        rw [uIcc_of_le (by nlinarith)]
        exact ContinuousOn.div (continuousOn_const.sub continuousOn_id) (continuousOn_pow 2)
          fun x hx => pow_ne_zero 2 (by linarith [hx.1, h1mX])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
        Real.log_mul (by linarith : (1 - δ) ≠ 0) hX_pos.ne']
      field_simp [hX_pos.ne', (by linarith : 1 - δ ≠ 0)]; ring
    have hsmall := hX₂ X hX_ge2
    rw [Real.dist_eq, sub_zero, abs_lt] at hsmall
    linarith
  · by_contra hge; rw [not_lt] at hge
    have hSX_ge : (1 + δ) * X ≤ S X := by
      have h1 : 1 + δ ≤ S X * X⁻¹ := by linarith
      have := mul_le_mul_of_nonneg_right h1 hX_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hX_pos.ne', mul_one] at this
    have hint_ge : (∫ x in X..((1 + δ) * X), ((1 + δ) * X - x) / x ^ 2) ≤
        ∫ x in X..((1 + δ) * X), (S x - x) / x ^ 2 := by
      refine intervalIntegral.integral_mono_on (by nlinarith)
        ((ContinuousOn.div (continuousOn_const.sub continuousOn_id) (continuousOn_pow 2)
          fun x hx => pow_ne_zero 2 (by linarith [hx.1, hX_ge_one])).intervalIntegrable_of_Icc (by nlinarith))
        (hS_int X ((1 + δ) * X) hX_ge_one (by nlinarith))
        fun x hx => div_le_div_of_nonneg_right (by linarith [hS_mono hx.1]) (sq_nonneg x)
    have heval : (∫ x in X..((1 + δ) * X), ((1 + δ) * X - x) / x ^ 2) = δ - Real.log (1 + δ) := by
      have hd : ∀ x ∈ uIcc X ((1 + δ) * X),
          HasDerivAt (fun t : ℝ => -((1 + δ) * X) / t - Real.log t) (((1 + δ) * X - x) / x ^ 2) x := by
        intro x hx
        rw [uIcc_of_le (by nlinarith)] at hx
        have hxp : 0 < x := by linarith [hx.1, hX_ge_one]
        have h1 := ((hasDerivAt_inv hxp.ne').const_mul (-((1 + δ) * X))).sub (Real.hasDerivAt_log hxp.ne')
        refine h1.congr_deriv ?_; field_simp [hxp.ne']
      have hc : ContinuousOn (fun x : ℝ => ((1 + δ) * X - x) / x ^ 2) (uIcc X ((1 + δ) * X)) := by
        rw [uIcc_of_le (by nlinarith)]
        exact ContinuousOn.div (continuousOn_const.sub continuousOn_id) (continuousOn_pow 2)
          fun x hx => pow_ne_zero 2 (by linarith [hx.1, hX_ge_one])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,
        Real.log_mul (by linarith : (1 + δ) ≠ 0) hX_pos.ne']
      field_simp [hX_pos.ne', (by linarith : 1 + δ ≠ 0)]; ring
    have hsmall := hX₁ X hX_ge1
    rw [Real.dist_eq, sub_zero, abs_lt] at hsmall
    linarith

private lemma dyadic_nonprime_sum_o_X (D : ℕ) [NeZero D] :
    Tendsto (fun X : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) * X⁻¹)
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n =>
    (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) / (n : ℝ)
  have hsum : Summable a := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod D)
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a n) atTop (𝓝 (∑' n, a n)) :=
    hsum.hasSum.tendsto_sum_nat
  have hfloor : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N => ⟨(N : ℝ), fun x hx => Nat.le_floor hx⟩
  have hfl1 : Tendsto (fun X : ℝ => ⌊X⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hfloor
  have hfl2 : Tendsto (fun X : ℝ => ⌊2 * X⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hfloor.comp (tendsto_id.const_mul_atTop two_pos))
  have hdiff : Tendsto (fun X : ℝ =>
      2 * ((∑ n ∈ Finset.range (⌊2 * X⌋₊ + 1), a n) - (∑ n ∈ Finset.range (⌊X⌋₊ + 1), a n)))
      atTop (𝓝 0) := by
    have h := ((htend.comp hfl2).sub (htend.comp hfl1)).const_mul 2
    simpa [sub_self] using h
  refine squeeze_zero' ?_ ?_ hdiff
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    refine mul_nonneg (Finset.sum_nonneg fun n _ => ?_) (inv_nonneg.mpr (by linarith))
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX_pos : 0 < X := by linarith
    have hle : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
    have hrange_diff : (∑ n ∈ Finset.range (⌊2 * X⌋₊ + 1), a n) -
        (∑ n ∈ Finset.range (⌊X⌋₊ + 1), a n) = ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, a n := by
      have hsub : Finset.range (⌊X⌋₊ + 1) ⊆ Finset.range (⌊2 * X⌋₊ + 1) :=
        Finset.range_mono (by omega)
      have hsdiff : Finset.range (⌊2 * X⌋₊ + 1) \ Finset.range (⌊X⌋₊ + 1) =
          Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
        ext n; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]; omega
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
    rw [hrange_diff, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_mem := Finset.mem_Ioc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le : (n : ℝ) ≤ 2 * X :=
      (Nat.cast_le.mpr hn_mem.2).trans (Nat.floor_le (by linarith))
    have hnum_nn : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) := by
      split_ifs
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n
    dsimp only [a]
    have hdiv_le : X⁻¹ ≤ 2 / (n : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hX_pos hn_pos]; linarith
    calc _ = (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) * X⁻¹ := rfl
      _ ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) * (2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le hnum_nn
      _ = 2 * ((if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) / (n : ℝ)) := by ring

private lemma dyadic_primes_ap_lower_bound (D : ℕ) [NeZero D] :
    ∀ᶠ t : ℝ in atTop,
      let P := (Finset.Ioc ⌊Real.exp t⌋₊ ⌊2 * Real.exp t⌋₊).filter Nat.Prime
      Real.exp t / t ^ 2 < ((P.filter fun p => p ≡ 1 [MOD D]).card : ℝ) := by
  let S : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n
  have hφ_pos : (0 : ℝ) < (D.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D)))
  have hS_lim : Tendsto (fun X : ℝ => S X * X⁻¹) atTop (𝓝 ((D.totient : ℝ)⁻¹)) := by
    have h := (tendsto_psiAP_scaled_div D).const_mul ((D.totient : ℝ)⁻¹)
    rw [mul_one] at h
    refine h.congr fun X => ?_
    dsimp only [S]
    rw [← Finset.mul_sum]
    field_simp [hφ_pos.ne']
  have hdyad_S : Tendsto (fun X : ℝ => (S (2 * X) - S X) * X⁻¹) atTop (𝓝 ((D.totient : ℝ)⁻¹)) := by
    have h2 : Tendsto (fun X : ℝ => 2 * (S (2 * X) * (2 * X)⁻¹)) atTop (𝓝 (2 * (D.totient : ℝ)⁻¹)) :=
      (hS_lim.comp (tendsto_id.const_mul_atTop two_pos)).const_mul 2
    have hsub := h2.sub hS_lim
    have hlim_eq : 2 * (D.totient : ℝ)⁻¹ - (D.totient : ℝ)⁻¹ = (D.totient : ℝ)⁻¹ := by ring
    rw [hlim_eq] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : X ≠ 0 := by linarith
    field_simp [hX0]
  have hdyad_primes : Tendsto (fun X : ℝ =>
      ((S (2 * X) - S X) -
        (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n)) * X⁻¹)
      atTop (𝓝 ((D.totient : ℝ)⁻¹)) := by
    have h := hdyad_S.sub (dyadic_nonprime_sum_o_X D)
    rw [sub_zero] at h
    refine h.congr fun X => by ring
  have hev_X : ∀ᶠ X : ℝ in atTop,
      (2 * (D.totient : ℝ))⁻¹ ≤
        ((S (2 * X) - S X) -
          (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
            if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n)) * X⁻¹ := by
    have hlt : (2 * (D.totient : ℝ))⁻¹ < (D.totient : ℝ)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) hφ_pos]; linarith
    exact (hdyad_primes.eventually (eventually_ge_nhds hlt))
  have hev_t := Real.tendsto_exp_atTop.eventually hev_X
  filter_upwards [hev_t, eventually_gt_atTop (max 1 (4 * (D.totient : ℝ)))] with t ht htlarge
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) htlarge
  have ht4φ : 4 * (D.totient : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) htlarge
  set X : ℝ := Real.exp t
  have hX_pos : 0 < X := Real.exp_pos t
  have hX_gt1 : 1 < X := by simpa [X] using Real.one_lt_exp_iff.mpr (by linarith)
  have hfl_ge1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX_pos.le).mpr (by simpa using hX_gt1.le)
  have hfl_le : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  have hS_diff : S (2 * X) - S X =
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n := by
    dsimp only [S]
    have hsub : Finset.Icc 1 ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := Finset.Icc_subset_Icc_right hfl_le
    have hsdiff : Finset.Icc 1 ⌊2 * X⌋₊ \ Finset.Icc 1 ⌊X⌋₊ = Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hsdiff]
  have hprime_sum_eq : (S (2 * X) - S X) -
      (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n) =
      ∑ p ∈ ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).filter (fun p => p ≡ 1 [MOD D]),
        Real.log (p : ℝ) := by
    rw [hS_diff, ← Finset.sum_sub_distrib]
    have h1 : (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n -
          if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n)) =
        ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          if n.Prime then ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) n else 0 := by
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
    have h2 : (∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod D) p) =
        ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime,
          if p ≡ 1 [MOD D] then Real.log (p : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hmod : ((p : ZMod D) = 1) ↔ (p ≡ 1 [MOD D]) := by
        rw [← Nat.cast_one (R := ZMod D), ZMod.natCast_eq_natCast_iff]
      dsimp only [ArithmeticFunction.vonMangoldt.residueClass]
      by_cases h : p ≡ 1 [MOD D]
      · rw [Set.indicator_of_mem (show p ∈ {n : ℕ | (n : ZMod D) = 1} from hmod.mpr h),
          if_pos h, ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      · rw [Set.indicator_of_notMem (show p ∉ {n : ℕ | (n : ZMod D) = 1} from mt hmod.mp h),
          if_neg h]
    rw [h2, ← Finset.sum_filter]
  have hprime_sum_le :
      (∑ p ∈ ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).filter (fun p => p ≡ 1 [MOD D]),
        Real.log (p : ℝ)) ≤
      ((((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).filter (fun p => p ≡ 1 [MOD D])).card : ℝ) *
        Real.log (2 * X) := by
    calc _ ≤ ∑ _p ∈ ((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).filter (fun p => p ≡ 1 [MOD D]),
            Real.log (2 * X) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_filter.mp hp1.1
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp2.2.pos
          have hp_le : (p : ℝ) ≤ 2 * X :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp2.1).2).trans (Nat.floor_le (by linarith))
          exact Real.log_le_log hp_pos hp_le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlow : X / (2 * (D.totient : ℝ)) ≤
      ((((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).filter (fun p => p ≡ 1 [MOD D])).card : ℝ) *
        Real.log (2 * X) := by
    rw [hprime_sum_eq] at ht
    have hmul := mul_le_mul_of_nonneg_right ht hX_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hX_pos.ne', mul_one] at hmul
    calc X / (2 * (D.totient : ℝ)) = (2 * (D.totient : ℝ))⁻¹ * X := by ring
      _ ≤ _ := hmul.trans hprime_sum_le
  have hlog2X : Real.log (2 * X) ≤ 2 * t := by
    rw [Real.log_mul two_ne_zero hX_pos.ne', Real.log_exp]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    linarith
  have hlog2X_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hcard_ge : X / (4 * (D.totient : ℝ) * t) ≤
      ((((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).filter (fun p => p ≡ 1 [MOD D])).card : ℝ) := by
    have h1 : X / (2 * (D.totient : ℝ)) / Real.log (2 * X) ≤
        ((((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime).filter (fun p => p ≡ 1 [MOD D])).card : ℝ) :=
      (div_le_iff₀ hlog2X_pos).mpr hlow
    have h2 : X / (4 * (D.totient : ℝ) * t) ≤ X / (2 * (D.totient : ℝ)) / Real.log (2 * X) := by
      rw [div_div]
      refine div_le_div_of_nonneg_left hX_pos.le (by positivity) ?_
      have := mul_le_mul_of_nonneg_left hlog2X (by positivity : 0 ≤ 2 * (D.totient : ℝ))
      linarith
    exact h2.trans h1
  have hstrict : X / t ^ 2 < X / (4 * (D.totient : ℝ) * t) := by
    refine div_lt_div_of_pos_left hX_pos (by positivity) ?_
    nlinarith
  exact lt_of_lt_of_le hstrict hcard_ge

end ERHDyadicPrimesAPSub2

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H1_R1.H1 := by
  intro D _ _
  exact ERHDyadicPrimesAPSub2.dyadic_primes_ap_lower_bound D
