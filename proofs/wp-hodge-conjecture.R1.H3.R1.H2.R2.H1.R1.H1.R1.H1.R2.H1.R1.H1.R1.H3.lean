import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.UniformSpace.HeineCantor

-- Credit: @drdedge
-- Holomorphic derivative lemmas by @William7743
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a97cdc1beae15b09c737cc670f14120008f638f/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R2.H1.lean#L392-L757
namespace UniformJets
open Filter MeasureTheory Set Topology
open scoped BigOperators
lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]

lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt
end UniformJets

namespace UniformJets
open Metric Set

/-- Apply the mean value inequality to the derivative on a small ball, then
to the Taylor remainder on the unit disk of an affine complex line. -/
lemma remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E → ℂ) (hp : Differentiable ℂ P) (hd : Differentiable ℂ (fderiv ℂ P))
    (x h : E) (a : ℝ) (ha : 0 < a)
    (osc : ∀ u ∈ closedBall x ‖h‖,
      ‖fderiv ℂ (fderiv ℂ P) u - fderiv ℂ (fderiv ℂ P) x‖ ≤ a) :
    let L := fderiv ℂ P x
    let Q := (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ P) x
    ‖P (x+h) - P x - (L h + Q h h)‖ ≤ a * ‖h‖^2 := by
  intro L Q
  let D := fderiv ℂ P
  let H := fderiv ℂ D x
  let w : ℂ → E := fun z => x + z • h
  let F := fun z : ℂ => P (w z) - (z * L h + z^2 * Q h h)
  let G := fun z : ℂ => (D (w z) - D x - H (w z - x)) h
  have der (z : ℂ) : HasDerivAt F (G z) z := by
    have dw : HasDerivAt w h z := by
      simpa [w] using ((hasDerivAt_id z).smul_const h).const_add x
    have dp := (hp (w z)).hasFDerivAt.comp_hasDerivAt z dw
    have dt := ((hasDerivAt_id z).mul_const (L h)).add
      (((hasDerivAt_id z).pow 2).mul_const (Q h h))
    have eq : G z = D (w z) h -
        (1 * L h + ((2:ℕ) : ℂ) * z^(2-1) * 1 * Q h h) := by
      change (D (w z) - D x - H (w z - x)) h =
        D (w z) h - (1 * D x h + ((2:ℕ) : ℂ) * z^(2-1) * 1 * ((2:ℂ)⁻¹ • H) h h)
      simp [w]
      ring
    rw [eq]
    exact dp.sub dt
  have bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ‖G z‖ ≤ a * ‖h‖^2 := by
    have small : ‖w z - x‖ ≤ ‖h‖ := by
      have zz : ‖z‖ ≤ 1 := by simpa using hz
      simp only [w,add_sub_cancel_left,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) zz
    have hh : ‖D (w z) - D x - H (w z - x)‖ ≤ a * ‖w z - x‖ :=
      (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
        (fun u _ => hd u) osc (mem_closedBall_self (norm_nonneg _))
        (mem_closedBall.mpr (by rwa [dist_eq_norm]))
    calc
      ‖G z‖ ≤ ‖D (w z) - D x - H (w z - x)‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (a * ‖h‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left small ha.le))
          (norm_nonneg _)
      _ = _ := by ring
  have err := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (der z).hasDerivWithinAt) bound
    (mem_closedBall_self zero_le_one) (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)
  simp only [F,w,one_smul,one_mul,one_pow,zero_smul,add_zero,zero_mul,sub_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0),norm_one,mul_one] at err
  rwa [sub_right_comm]

end UniformJets

open UniformJets Metric Set in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H3 := by
  intro n E P hp
  let D := fderiv ℂ P
  let H := fderiv ℂ D
  let Q := fun x => (2 : ℂ)⁻¹ • H x
  have hd : Differentiable ℂ D := differentiableOn_univ.mp
    (differentiableOn_complex_fderiv isOpen_univ hp.differentiableOn)
  have hh : Differentiable ℂ H := differentiableOn_univ.mp
    (differentiableOn_complex_fderiv isOpen_univ hd.differentiableOn)
  have cp := isCompact_closedBall (0 : E) 3
  obtain ⟨B,hB⟩ := cp.exists_bound_of_continuousOn hp.continuous.continuousOn
  obtain ⟨C,hC⟩ := cp.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hQ : Continuous Q := hh.continuous.const_smul ((2:ℂ)⁻¹)
  obtain ⟨K,hK⟩ := cp.exists_bound_of_continuousOn (f := Q) hQ.continuousOn
  refine ⟨max 1 (max B (C+K)), le_max_left _ _, ?_⟩
  intro a ha
  obtain ⟨r,hr,osc⟩ := (Metric.uniformContinuousOn_iff (f := H)).mp
    (cp.uniformContinuousOn_of_continuous (f := H) hh.continuous.continuousOn) a ha
  refine ⟨min 1 (r/2), by positivity, ?_⟩
  intro x hx
  have h3 : x ∈ closedBall (0 : E) 3 := by
    simp only [mem_closedBall,dist_zero_right]
    linarith
  refine ⟨(hB x h3).trans (le_max_of_le_right (le_max_left _ _)),D x,Q x,
    (add_le_add (hC x h3) (hK x h3)).trans (le_max_of_le_right (le_max_right _ _)),?_⟩
  intro y hy
  have est : ∀ u ∈ closedBall x ‖y-x‖, ‖H u - H x‖ ≤ a := by
    intro u hu
    have us : ‖u-x‖ ≤ ‖y-x‖ := by simpa only [mem_closedBall, dist_eq_norm] using hu
    have ub : u ∈ closedBall (0 : E) 3 := by
      simp only [mem_closedBall,dist_zero_right]
      linarith [norm_sub_norm_le u x, (le_min_iff.mp hy).1]
    apply (dist_eq_norm (H u) (H x)).symm.le.trans
    exact (osc u ub x h3 (by rw [dist_eq_norm]; linarith [(le_min_iff.mp hy).2])).le
  have h := remainder P hp hd x (y-x) a ha est
  rw [add_sub_cancel] at h
  exact h
