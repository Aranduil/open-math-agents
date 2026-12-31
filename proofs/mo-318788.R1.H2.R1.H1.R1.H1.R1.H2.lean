import OMAReductions.R_mo_318788_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Topology

open scoped ContDiff ENNReal NNReal

namespace MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

/-- Uniform Cauchy-type bound for a re-centered power series. -/
private theorem wprep_changeOrigin_norm_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {W F : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : FormalMultilinearSeries 𝕜 W F) {r₁ r' : ℝ≥0} (hr' : 0 < r')
    (hr : (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) < p.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : W), ‖y‖ ≤ (r₁ : ℝ) →
      ∀ k : ℕ, ‖p.changeOrigin y k‖ ≤ C / (r' : ℝ) ^ k := by
  have hsumm : Summable (fun s : (Σ k l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) :=
    p.changeOriginSeries_summable_aux₁ hr
  refine ⟨((∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1 : ℝ≥0) : ℝ),
    NNReal.coe_nonneg _, fun y hy k => ?_⟩
  have hy1 : ‖y‖₊ ≤ r₁ := NNReal.coe_le_coe.mpr hy
  have hylt : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    have h1 : (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hy1
    have h2 : (r₁ : ℝ≥0∞) + 0 < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := by
      have h2' : r₁ + 0 < r₁ + r' := add_lt_add_right hr' r₁
      exact_mod_cast h2'
    calc (‖y‖₊ : ℝ≥0∞) ≤ (r₁ : ℝ≥0∞) + 0 := by rwa [add_zero]
      _ < (r₁ : ℝ≥0∞) + (r' : ℝ≥0∞) := h2
      _ < p.radius := hr
  have hfib : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) :=
    p.changeOriginSeries_summable_aux₂ hylt k
  have hfib' : Summable (fun s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }) =>
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) :=
    (NNReal.summable_sigma.1 hsumm).1 k
  have hle_fib : (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k) := by
    apply Summable.tsum_le_tsum _ (hfib.mul_right _) hfib'
    intro s
    apply mul_le_mul_left _ _
    apply mul_le_mul_right _ _
    exact pow_le_pow_left₀ zero_le hy1 _
  have hnn := p.nnnorm_changeOrigin_le k hylt
  have hfib_le_total : (∑' s : (Σ l : ℕ,
      { s : Finset (Fin (k + l)) // s.card = l }),
      ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
      ≤ (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    have hinj : Function.Injective (@Sigma.mk ℕ
        (fun k' => Σ l : ℕ, { s : Finset (Fin (k' + l)) // s.card = l }) k) :=
      sigma_mk_injective
    calc (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (k + s.1)‖₊ * r₁ ^ s.1 * r' ^ k)
        = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          (fun t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }) =>
            ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) (Sigma.mk k s)) := rfl
      _ ≤ (∑' t : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
          ‖p (t.1 + t.2.1)‖₊ * r₁ ^ t.2.1 * r' ^ t.1) :=
        NNReal.tsum_comp_le_tsum_of_inj hsumm hinj
  have key : ‖p.changeOrigin y k‖₊ * r' ^ k ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) := by
    calc ‖p.changeOrigin y k‖₊ * r' ^ k
        ≤ (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) * r' ^ k :=
          mul_le_mul_left hnn _
      _ = (∑' s : (Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
            ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 * r' ^ k) :=
          (NNReal.tsum_mul_right _ _).symm
      _ ≤ _ := hle_fib.trans hfib_le_total
  have hle : ‖p.changeOrigin y k‖₊ ≤
      (∑' s : (Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }),
        ‖p (s.1 + s.2.1)‖₊ * r₁ ^ s.2.1 * r' ^ s.1) / r' ^ k :=
    (le_div_iff₀ (pow_pos hr' k)).mpr key
  have hleR := NNReal.coe_le_coe.mpr hle
  rw [NNReal.coe_div, NNReal.coe_pow] at hleR
  exact hleR

/-- Term-by-term integration of a re-centered series along an arc. -/
private theorem wprep_hasSum_arc_integral_changeOrigin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ))
    (h : V) (hh : ‖h‖ < (s : ℝ)) :
    HasSum (fun k : ℕ => ∫ θ in θ₁..θ₂,
        deriv (circleMap c R) θ • ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k)
          fun _ => (h, (0 : ℂ))))
      (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ • H (v₀ + h, circleMap c R θ)) := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hs_lt_radius : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
    have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
      rw [ENNReal.coe_add]
      exact le_add_of_nonneg_right zero_le
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hqs : ‖h‖ / (s:ℝ) < 1 := by
    rw [div_lt_one hsR]
    exact hh
  have hqs0 : 0 ≤ ‖h‖ / (s:ℝ) := div_nonneg (norm_nonneg _) hsR.le
  have hsumable : Summable fun n => |R| * C * (‖h‖ / (s:ℝ)) ^ n :=
    (summable_geometric_of_lt_one hqs0 hqs).mul_left _
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k θ => |R| * C * (‖h‖ / (s:ℝ)) ^ k) ?_ ?_ ?_ ?_ ?_
  · -- measurability of each summand
    intro n
    have hseries : ContinuousOn (fun y : V × ℂ => p.changeOrigin y n)
        (Metric.eball 0 p.radius) :=
      (p.hasFPowerSeriesOnBall_changeOrigin n hrad).continuousOn
    have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) :=
      (continuous_const.prodMk
        ((continuous_circleMap c R).sub continuous_const)).continuousOn
    have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
        (Set.uIoc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyleR
      rw [mem_eball_zero_iff, enorm_eq_nnnorm]
      calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
        _ < p.radius := hs_lt_radius
    have hcoeff : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))
        (Set.uIoc θ₁ θ₂) := by
      have houter : ContinuousOn
          (fun y : V × ℂ => (p.changeOrigin y n) fun _ => (h, (0 : ℂ)))
          (Metric.eball 0 p.radius) :=
        (ContinuousMultilinearMap.apply ℂ _ _ (fun _ => (h, (0 : ℂ)))).continuous.comp_continuousOn
          hseries
      exact houter.comp hinner hmaps
    have hcont : ContinuousOn
        (fun θ => deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))))
        (Set.uIoc θ₁ θ₂) :=
      hderiv_cont.continuousOn.smul hcoeff
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · -- pointwise norm bound
    intro n
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hN1 := hC ((0 : V), circleMap c R θ - ζ₁) hyle n
    have hop : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖
        ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n := by
      have hle := ContinuousMultilinearMap.le_opNorm
        (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) (fun _ => (h, (0 : ℂ)))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      have hnorm : (‖(h, (0 : ℂ))‖ : ℝ) = ‖h‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      rwa [hnorm] at hle
    have hS : (0:ℝ) < (s:ℝ) ^ n := pow_pos hsR n
    have hMC : ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n
        ≤ C / (s:ℝ) ^ n * ‖h‖ ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
      exact hN1
    calc ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ)))‖
        = ‖deriv (circleMap c R) θ‖ *
          ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ :=
          norm_smul _ _
      _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n) fun _ => (h, (0 : ℂ))‖ := by
          rw [hderiv]
      _ ≤ |R| * (‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) n‖ * ‖h‖ ^ n) := by
          gcongr
      _ ≤ |R| * (C / (s:ℝ) ^ n * ‖h‖ ^ n) :=
          mul_le_mul_of_nonneg_left hMC (abs_nonneg _)
      _ = |R| * C * (‖h‖ / (s:ℝ)) ^ n := by
          rw [div_pow]
          ring
  · -- summability of the bound
    apply Filter.Eventually.of_forall
    intro θ _
    exact hsumable
  · -- integrability of the summed bound
    rw [show (fun t => ∑' n, |R| * C * (‖h‖ / (s:ℝ)) ^ n)
        = fun _ => |R| * C * (1 - ‖h‖ / (s:ℝ))⁻¹ from
      funext (fun t => by rw [tsum_mul_left, tsum_geometric_of_lt_one hqs0 hqs])]
    exact intervalIntegrable_const
  · -- pointwise sums
    apply Filter.Eventually.of_forall
    intro θ hθ
    have hyle : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s:ℝ) := by
      simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
    have hylt : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r := by
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g1 : ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          ≤ (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        have g3 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s + s :=
          le_trans g2 (le_add_of_nonneg_right zero_le)
        exact ENNReal.coe_le_coe.mpr g3
      exact lt_of_le_of_lt g1 hss
    have hco := hH.changeOrigin (y := ((0 : V), circleMap c R θ - ζ₁)) hylt
    have h10 : ‖(h, (0 : ℂ))‖ = ‖h‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    have hmem : (h, (0 : ℂ)) ∈
        Metric.eball (0 : V × ℂ) (r - ‖((0 : V), circleMap c R θ - ζ₁)‖₊) := by
      have g1 : ‖(h, (0 : ℂ))‖₊ < s := by
        rw [← NNReal.coe_lt_coe, coe_nnnorm, h10]
        exact hh
      have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
        NNReal.coe_le_coe.mpr hyle
      have g3 : ‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ < s + s :=
        add_lt_add_of_lt_of_le g1 g2
      have g4 : ((‖(h, (0 : ℂ))‖₊ + ‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
          < (((s + s : ℝ≥0)) : ℝ≥0∞) := by
        exact_mod_cast g3
      rw [ENNReal.coe_add] at g4
      have g5 : ((‖(h, (0 : ℂ))‖₊ : ℝ≥0) : ℝ≥0∞) +
          ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞) < r :=
        lt_of_lt_of_le g4 (le_of_lt hss)
      rw [mem_eball_zero_iff, enorm_eq_nnnorm, lt_tsub_iff_right]
      exact g5
    have hsum := hco.hasSum hmem
    have hcenter : (v₀, ζ₁) + ((0 : V), circleMap c R θ - ζ₁) + (h, 0)
        = (v₀ + h, circleMap c R θ) := by
      ext <;> simp
    rw [hcenter] at hsum
    exact hsum.const_smul _

/-- Analyticity of an arc integral in the parameter. -/
private theorem wprep_analyticAt_arc_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ)
    (v₀ : V) (ζ₁ : ℂ) (r : ℝ≥0∞)
    (hH : HasFPowerSeriesOnBall H p (v₀, ζ₁) r)
    (s : ℝ≥0) (hs0 : 0 < s) (hss : ((s + s : ℝ≥0) : ℝ≥0∞) < r)
    (c : ℂ) (R : ℝ) (θ₁ θ₂ : ℝ)
    (hcov : ∀ θ ∈ Set.uIcc θ₁ θ₂, ‖circleMap c R θ - ζ₁‖ ≤ (s : ℝ)) :
    AnalyticAt ℂ (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
  have hrad : (0:ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt zero_le (lt_of_lt_of_le hss hH.r_le)
  have hradius : (s : ℝ≥0∞) + (s : ℝ≥0∞) < p.radius := by
    have h := lt_of_lt_of_le hss hH.r_le
    rwa [ENNReal.coe_add] at h
  obtain ⟨C, hC0, hC⟩ := wprep_changeOrigin_norm_le p hs0 hradius
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs0
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
    intro θ
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  have hderiv_cont : Continuous (fun θ => deriv (circleMap c R) θ) := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hinner : ContinuousOn (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) :=
    (continuous_const.prodMk
      ((continuous_circleMap c R).sub continuous_const)).continuousOn
  have hmaps : Set.MapsTo (fun θ => ((0 : V), circleMap c R θ - ζ₁))
      (Set.uIcc θ₁ θ₂) (Metric.eball (0 : V × ℂ) p.radius) := by
    intro θ hθ
    have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
      simpa [Prod.norm_mk] using hcov θ hθ
    have g2 : ‖((0 : V), circleMap c R θ - ζ₁)‖₊ ≤ s :=
      NNReal.coe_le_coe.mpr hyleR
    have hs_lt : ((s : ℝ≥0) : ℝ≥0∞) < p.radius := by
      have h1 : ((s : ℝ≥0) : ℝ≥0∞) ≤ (((s + s : ℝ≥0))) := by
        rw [ENNReal.coe_add]
        exact le_add_of_nonneg_right zero_le
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hss hH.r_le)
    rw [mem_eball_zero_iff, enorm_eq_nnnorm]
    calc ((‖((0 : V), circleMap c R θ - ζ₁)‖₊ : ℝ≥0) : ℝ≥0∞)
        ≤ ((s : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr g2
      _ < p.radius := hs_lt
  set Q : FormalMultilinearSeries ℂ V ℂ := fun k =>
    ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
      ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) with hQdef
  have hseries : ∀ k : ℕ, ContinuousOn (fun y : V × ℂ => p.changeOrigin y k)
      (Metric.eball 0 p.radius) := fun k =>
    (p.hasFPowerSeriesOnBall_changeOrigin k hrad).continuousOn
  have hcontMl : ∀ k : ℕ, ContinuousOn
      (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)))
      (Set.uIcc θ₁ θ₂) := by
    intro k
    have hM : ContinuousOn
        (fun θ => (p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))
        (Set.uIcc θ₁ θ₂) := by
      have hcomp : Continuous (fun M : ContinuousMultilinearMap ℂ
          (fun _ : Fin k => V × ℂ) ℂ => M.compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)) :=
        ContinuousMultilinearMap.continuous_precomp _
      exact (hcomp.comp_continuousOn (hseries k)).comp hinner hmaps
    exact hderiv_cont.continuousOn.smul hM
  have heval : ∀ (k : ℕ) (hh : V),
      Q k (fun _ => hh) = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
    intro k hh
    have hint : IntervalIntegrable (fun θ => deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) MeasureTheory.volume θ₁ θ₂ :=
      (hcontMl k).intervalIntegrable
    have hcomm := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
      (fun _ => hh)).intervalIntegral_comp_comm hint
    calc Q k (fun _ => hh)
        = (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ (fun _ => hh)) (Q k) :=
          ContinuousMultilinearMap.apply_apply.symm
      _ = ∫ θ in θ₁..θ₂, (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => V) ℂ
          (fun _ => hh)) (deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))) := by
          rw [hQdef]
          exact hcomm.symm
      _ = ∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (hh, (0 : ℂ))) := by
          congr 1
  have hQbound : ∀ k : ℕ,
      ‖Q k‖ ≤ |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by
    intro k
    have hper : ∀ θ ∈ Set.uIoc θ₁ θ₂,
        ‖deriv (circleMap c R) θ •
          ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
        ≤ |R| * (C / (s:ℝ) ^ k) := by
      intro θ hθ
      have hyleR : ‖((0 : V), circleMap c R θ - ζ₁)‖ ≤ (s : ℝ) := by
        simpa [Prod.norm_mk] using hcov θ (Set.uIoc_subset_uIcc hθ)
      have hMk := hC ((0 : V), circleMap c R θ - ζ₁) hyleR k
      have hcomp : ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ ≤ C / (s:ℝ) ^ k := by
        calc ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖
            ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ *
              ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ * 1 := by
              have hprod : ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℂ V ℂ‖ ≤ 1 := by
                refine Finset.prod_le_one ?_ ?_
                · intro i _
                  exact norm_nonneg _
                · intro i _
                  exact ContinuousLinearMap.norm_inl_le_one ℂ V ℂ
              exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k‖ := mul_one _
          _ ≤ C / (s:ℝ) ^ k := hMk
      calc ‖deriv (circleMap c R) θ •
            ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ))‖
          = ‖deriv (circleMap c R) θ‖ *
            ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := norm_smul _ _
        _ = |R| * ‖(p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k).compContinuousLinearMap
            (fun _ => ContinuousLinearMap.inl ℂ V ℂ)‖ := by rw [hderiv]
        _ ≤ |R| * (C / (s:ℝ) ^ k) := by
            gcongr
    calc ‖Q k‖ ≤ (|R| * (C / (s:ℝ) ^ k)) * |θ₂ - θ₁| := by
            rw [hQdef]
            exact intervalIntegral.norm_integral_le_of_norm_le_const (fun θ hθ => hper θ hθ)
      _ = |θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k)) := by ring
  have hrad_Q : ((s : ℝ≥0) : ℝ≥0∞) ≤ Q.radius := by
    refine Q.le_radius_of_bound (|θ₂ - θ₁| * (|R| * C)) fun k => ?_
    have hSk : (s:ℝ) ^ k ≠ 0 := (pow_pos hsR k).ne'
    calc ‖Q k‖ * (s:ℝ) ^ k
        ≤ (|θ₂ - θ₁| * (|R| * (C / (s:ℝ) ^ k))) * (s:ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hQbound k) (pow_nonneg hsR.le k)
      _ = |θ₂ - θ₁| * (|R| * C) := by
          field_simp
  have hHB : HasFPowerSeriesOnBall (fun v => ∫ θ in θ₁..θ₂,
      deriv (circleMap c R) θ • H (v, circleMap c R θ)) Q v₀ ↑s := by
    refine ⟨hrad_Q, by exact_mod_cast hs0, fun {y} hy => ?_⟩
    rw [mem_eball_zero_iff, enorm_eq_nnnorm] at hy
    have hyR : ‖y‖ < (s:ℝ) := by
      have h2 : ‖y‖₊ < s := by exact_mod_cast hy
      exact_mod_cast h2
    have hN2 := wprep_hasSum_arc_integral_changeOrigin H p v₀ ζ₁ r hH s hs0 hss
      c R θ₁ θ₂ hcov y hyR
    have hterm : ∀ k : ℕ, (∫ θ in θ₁..θ₂, deriv (circleMap c R) θ •
        ((p.changeOrigin ((0 : V), circleMap c R θ - ζ₁) k) fun _ => (y, (0 : ℂ))))
        = Q k (fun _ => y) := fun k => (heval k y).symm
    simpa only [hterm] using hN2
  exact hHB.analyticAt

/-- Analyticity of a parametric circle integral. -/
private theorem wprep_analyticAt_circleIntegral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : V × ℂ → ℂ) (v₀ : V) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hH : ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v₀, ζ)) :
    AnalyticAt ℂ (fun v => ∮ ζ in C(c, R), H (v, ζ)) v₀ := by
  have hall : ∀ θ : ℝ, ∃ (p : FormalMultilinearSeries ℂ (V × ℂ) ℂ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall H p (v₀, circleMap c R θ) r ∧ ∃ (s : ℝ≥0),
        0 < s ∧ ((s + s : ℝ≥0) : ℝ≥0∞) < r := by
    intro θ
    have hmem : circleMap c R θ ∈ Metric.sphere c R :=
      circleMap_mem_sphere c hR.le θ
    obtain ⟨p, r, hpr⟩ := hH _ hmem
    obtain ⟨s₀, hs0a, hs0b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpr.r_pos
    have hs0' : (0 : ℝ≥0) < s₀ := by exact_mod_cast hs0a
    refine ⟨p, r, hpr, s₀ / 2, by positivity, ?_⟩
    have hadd : s₀ / 2 + s₀ / 2 = s₀ := add_halves _
    calc (((s₀ / 2 + s₀ / 2 : ℝ≥0)) : ℝ≥0∞) = ((s₀ : ℝ≥0) : ℝ≥0∞) := by
          rw [hadd]
      _ < r := hs0b
  choose p r hpr s hs0 hss using hall
  have hopen : ∀ θ : ℝ, IsOpen
      (circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ)) :=
    fun θ => (continuous_circleMap c R).isOpen_preimage _ Metric.isOpen_ball
  have hcover : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ ⋃ θ : ℝ,
      circleMap c R ⁻¹' Metric.ball (circleMap c R θ) (s θ) := by
    intro t ht
    rw [Set.mem_iUnion]
    refine ⟨t, Metric.mem_ball_self ?_⟩
    show (0 : ℝ) < ((s t : ℝ≥0) : ℝ)
    exact_mod_cast hs0 t
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi / δ)
  have h2pid : (0 : ℝ) < 2 * Real.pi / δ := div_pos (by positivity) hδ0
  have hnR : (0 : ℝ) < (n : ℝ) := lt_trans h2pid hn
  have hnR0 : ((n : ℕ) : ℝ) ≠ 0 := ne_of_gt hnR
  set t : ℕ → ℝ := fun k => 2 * Real.pi * k / n with ht
  have ht0 : t 0 = 0 := by simp [ht]
  have htn : t n = 2 * Real.pi := by
    rw [ht]
    beta_reduce
    exact mul_div_cancel_right₀ _ hnR0
  have hdiff : ∀ k : ℕ, t (k + 1) - t k = 2 * Real.pi / n := by
    intro k
    rw [ht]
    beta_reduce
    rw [← sub_div]
    congr 1
    push_cast
    ring
  have htle : ∀ k : ℕ, t k ≤ t (k + 1) := by
    intro k
    have hnn : (0 : ℝ) ≤ 2 * Real.pi / n := le_of_lt (div_pos (by positivity) hnR)
    linarith [hdiff k]
  have htk0 : ∀ k : ℕ, 0 ≤ t k := by
    intro k
    rw [ht]
    beta_reduce
    exact div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k))
      (Nat.cast_nonneg n)
  have htkn : ∀ k : ℕ, k ≤ n → t k ≤ 2 * Real.pi := by
    intro k hk
    rw [ht]
    beta_reduce
    have hkn : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hnR]
      exact_mod_cast hk
    calc 2 * Real.pi * k / n = (2 * Real.pi) * ((k : ℝ) / n) := by ring
      _ ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left hkn (by positivity)
      _ = 2 * Real.pi := mul_one _
  have h2pi : 2 * Real.pi / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnR]
    have h2 := (div_lt_iff₀ hδ0).mp hn
    linarith
  have hder : Continuous fun θ => deriv (circleMap c R) θ := by
    have hfun : (fun θ => deriv (circleMap c R) θ)
        = (fun θ => circleMap 0 R θ * Complex.I) :=
      funext (fun θ => deriv_circleMap c R θ)
    rw [hfun]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hAk : ∀ k ∈ Finset.range n, AnalyticAt ℂ (fun v =>
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hmem : t k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.mem_Icc.mpr ⟨htk0 k, htkn k (le_of_lt hkn)⟩
    obtain ⟨θk, hθk⟩ := hδ (t k) hmem
    have hcov : ∀ θ ∈ Set.uIcc (t k) (t (k + 1)),
        ‖circleMap c R θ - circleMap c R θk‖ ≤ ((s θk : ℝ≥0) : ℝ) := by
      intro θ hθ
      have hIk : θ ∈ Set.Icc (t k) (t (k + 1)) := by
        rw [← Set.uIcc_of_le (htle k)]
        exact hθ
      have hmem2 : θ ∈ Metric.ball (t k) δ := by
        rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs,
          abs_of_nonneg (show (0 : ℝ) ≤ θ - t k by linarith [hIk.1])]
        have hle : θ - t k ≤ t (k + 1) - t k := by linarith [hIk.2]
        have hlt : t (k + 1) - t k < δ := by
          rw [hdiff k]
          exact h2pi
        linarith
      have hU : circleMap c R θ ∈ Metric.ball (circleMap c R θk) (s θk) :=
        hθk hmem2
      have hball : dist (circleMap c R θ) (circleMap c R θk)
          < ((s θk : ℝ≥0) : ℝ) :=
        Metric.mem_ball.mp hU
      rw [dist_eq_norm] at hball
      exact le_of_lt hball
    exact wprep_analyticAt_arc_integral H (p θk) v₀ (circleMap c R θk) (r θk)
      (hpr θk) (s θk) (hs0 θk) (hss θk) c R (t k) (t (k + 1)) hcov
  have hsumA : AnalyticAt ℂ (fun v => ∑ k ∈ Finset.range n,
      ∫ θ in t k..t (k + 1), deriv (circleMap c R) θ • H (v, circleMap c R θ)) v₀ :=
    Finset.analyticAt_fun_sum _ (fun k hk => hAk k hk)
  have hev : ∀ᶠ v in 𝓝 v₀, ∀ ζ ∈ Metric.sphere c R, AnalyticAt ℂ H (v, ζ) := by
    have hopen2 := isOpen_analyticAt ℂ H
    have hpt : ∀ ζ₀ ∈ Metric.sphere c R,
        ∀ᶠ p in 𝓝 (v₀, ζ₀), AnalyticAt ℂ H (p.1, p.2) := by
      intro ζ₀ hζ₀
      have hmem : (v₀, ζ₀) ∈ {x : V × ℂ | AnalyticAt ℂ H x} := hH ζ₀ hζ₀
      have hev0 : ∀ᶠ p in 𝓝 (v₀, ζ₀), p ∈ {x : V × ℂ | AnalyticAt ℂ H x} :=
        hopen2.mem_nhds hmem
      refine hev0.mono fun p hp => ?_
      rw [Prod.mk.eta]
      exact hp
    exact IsCompact.eventually_forall_of_forall_eventually (isCompact_sphere c R) hpt
  have heq : (fun v => ∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ)) =ᶠ[𝓝 v₀]
      (fun v => ∮ ζ in C(c, R), H (v, ζ)) := by
    filter_upwards [hev] with v hv
    have hcv : ContinuousOn (fun ζ => H (v, ζ)) (Metric.sphere c R) := by
      refine continuousOn_of_forall_continuousAt fun ζ hζ => ?_
      have h1 : ContinuousAt H (v, ζ) := (hv ζ hζ).continuousAt
      have h2 : ContinuousAt (fun ζ' : ℂ => ((v, ζ') : V × ℂ)) ζ :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact h1.comp h2
    have hpiece : ∀ k < n, IntervalIntegrable
        (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
        MeasureTheory.volume (t k) (t (k + 1)) := by
      intro k hk
      have hFc : ContinuousOn
          (fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ))
          (Set.uIcc (t k) (t (k + 1))) :=
        hder.continuousOn.smul (hcv.comp (continuous_circleMap c R).continuousOn
          (fun θ _ => circleMap_mem_sphere c hR.le θ))
      exact hFc.intervalIntegrable
    change (∑ k ∈ Finset.range n, ∫ θ in t k..t (k + 1),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
      = (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap c R) θ • H (v, circleMap c R θ))
    have hbase := intervalIntegral.sum_integral_adjacent_intervals (a := t)
      (f := fun θ => deriv (circleMap c R) θ • H (v, circleMap c R θ)) hpiece
    rw [ht0, htn] at hbase
    exact hbase
  exact hsumA.congr heq


end MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

namespace ExtTools

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Complex.WeierstrassPreparationWanted

abbrev Cn (n : ℕ) := Fin n → ℂ

theorem analyticAt_of_bounded_off_localZeros {n r : ℕ} {W : Set (Cn n)}
    (hWo : IsOpen W) {z₀ : Cn n} (hz₀ : z₀ ∈ W)
    {Ψ : Cn n → Cn r} (hΨ : ContDiffOn ℂ ω Ψ W)
    (hne : ¬ ∀ᶠ w in 𝓝 z₀, Ψ w = 0)
    {F : Cn n → ℂ} (hFa : ∀ w ∈ W, Ψ w ≠ 0 → AnalyticAt ℂ F w)
    {M : ℝ} (hFb : ∀ w ∈ W, Ψ w ≠ 0 → ‖F w‖ ≤ M) :
    ∃ Φ : Cn n → ℂ, AnalyticAt ℂ Φ z₀ ∧ ∀ᶠ w in 𝓝 z₀, Ψ w ≠ 0 → Φ w = F w := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo z₀ hz₀
  have hex : ∃ w₁ ∈ Metric.ball z₀ ε, Ψ w₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hε) hcon)
  obtain ⟨w₁, hw₁B, hΨw₁⟩ := hex
  obtain ⟨α, hα⟩ : ∃ α : Fin r, Ψ w₁ α ≠ 0 := Function.ne_iff.1 hΨw₁
  let ψ : Cn n → ℂ := fun w => Ψ w α
  have hψ_an : AnalyticOnNhd ℂ ψ W := by
    intro w hw
    have h1 : AnalyticAt ℂ Ψ w := ((hΨ w hw).contDiffAt (hWo.mem_nhds hw)).analyticAt
    exact ((ContinuousLinearMap.proj (R := ℂ) α).analyticAt (Ψ w)).comp h1
  let v : Cn n := w₁ - z₀
  let c : ℂ → Cn n := fun t => z₀ + t • v
  have hc_cont : Continuous c := by fun_prop
  have hc_an : AnalyticOnNhd ℂ c univ := fun _ _ =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hc0 : c 0 = z₀ := by simp [c]
  have hc1 : c 1 = w₁ := by simp [c, v]
  have hnot_zero : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), ψ (c t) = 0 := by
    intro hev
    let V : Set ℂ := c ⁻¹' Metric.ball z₀ ε
    have hVc : Convex ℝ V := by
      intro x hx y hy a b ha hb hab
      have h := (convex_ball z₀ ε) hx hy ha hb hab
      have e : c (a • x + b • y) = a • c x + b • c y := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        simp only [c, Complex.real_smul]
        rw [← Complex.coe_smul, ← Complex.coe_smul]
        push_cast
        module
      show c _ ∈ Metric.ball z₀ ε
      rw [e]; exact h
    have V0 : (0 : ℂ) ∈ V := by show c 0 ∈ Metric.ball z₀ ε; rw [hc0]; exact Metric.mem_ball_self hε
    have V1 : (1 : ℂ) ∈ V := by show c 1 ∈ Metric.ball z₀ ε; rw [hc1]; exact hw₁B
    have hφV : AnalyticOnNhd ℂ (ψ ∘ c) V := fun t ht => (hψ_an _ (hεW ht)).comp (hc_an t trivial)
    have hzero := hφV.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc.isPreconnected V0 hev V1
    exact hα (by simpa [ψ, hc1] using hzero)
  have hψc0 : AnalyticAt ℂ (fun t => ψ (c t)) 0 :=
    ((hψ_an z₀ hz₀).comp_of_eq (hc_an 0 trivial) hc0).congr (Filter.Eventually.of_forall fun _ => rfl)
  have h_punct : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ψ (c t) ≠ 0 :=
    hψc0.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_zero
  have h_inW : ∀ᶠ t in 𝓝 (0 : ℂ), c t ∈ W :=
    hc_cont.continuousAt.eventually (by simpa [hc0] using hWo.mem_nhds hz₀)
  have h_punct' : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ({0}ᶜ : Set ℂ) → ψ (c t) ≠ 0 :=
    eventually_nhdsWithin_iff.1 h_punct
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_and.2 ⟨h_inW, h_punct'⟩)
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have h3R : 3 * R / 2 < R₀ := by dsimp [R]; linarith
  let addv : Cn n × ℂ → Cn n := fun p => p.1 + p.2 • v
  have haddv_cont : Continuous addv := by fun_prop
  have haddv_an : ∀ p, AnalyticAt ℂ addv p := fun _ =>
    analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  have h_cb : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (3 * R / 2),
      ∀ᶠ p in 𝓝 (z₀, ζ), p.1 + p.2 • v ∈ W := by
    intro ζ hζ
    have h1 : ‖ζ‖ ≤ 3 * R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hdist : dist ζ 0 < R₀ := by rw [dist_zero_right]; linarith
    have hzW : z₀ + ζ • v ∈ W := (hR₀_sub hdist).1
    exact haddv_cont.continuousAt.eventually (hWo.mem_nhds hzW)
  have h_cb_all : ∀ᶠ u in 𝓝 z₀, ∀ ζ ∈ Metric.closedBall (0 : ℂ) (3 * R / 2), u + ζ • v ∈ W :=
    (isCompact_closedBall (0 : ℂ) (3 * R / 2)).eventually_forall_of_forall_eventually h_cb
  have h_sp : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      ∀ᶠ p in 𝓝 (z₀, ζ), p.1 + p.2 • v ∈ W ∧ ψ (p.1 + p.2 • v) ≠ 0 := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hζ_lt : dist ζ 0 < R₀ := by rw [dist_zero_right, hζ_norm]; exact half_lt_self hR₀
    have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; linarith
    have hzW : z₀ + ζ • v ∈ W := (hR₀_sub hζ_lt).1
    have hz_nz : ψ (z₀ + ζ • v) ≠ 0 := (hR₀_sub hζ_lt).2 hζ_ne
    have hψ_open : ∀ᶠ w in 𝓝 (z₀ + ζ • v), w ∈ W ∧ ψ w ≠ 0 :=
      Filter.eventually_and.2 ⟨hWo.mem_nhds hzW, (hψ_an _ hzW).continuousAt.eventually_ne hz_nz⟩
    exact (haddv_cont.continuousAt (x := (z₀, ζ))).eventually hψ_open
  have h_sp_all : ∀ᶠ u in 𝓝 z₀, ∀ ζ ∈ Metric.sphere (0 : ℂ) R, u + ζ • v ∈ W ∧ ψ (u + ζ • v) ≠ 0 :=
    (isCompact_sphere (0 : ℂ) R).eventually_forall_of_forall_eventually h_sp
  let H : Cn n × ℂ → ℂ := fun p => p.2⁻¹ * F (p.1 + p.2 • v)
  let Φ : Cn n → ℂ := fun u => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C((0 : ℂ), R), H (u, ζ)
  have hΦ_an : AnalyticAt ℂ Φ z₀ := by
    apply AnalyticAt.mul analyticAt_const
    apply wprep_analyticAt_circleIntegral H z₀ 0 R hR
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hζ_lt : dist ζ 0 < R₀ := by rw [dist_zero_right, hζ_norm]; exact half_lt_self hR₀
    have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; linarith
    have hzW : z₀ + ζ • v ∈ W := (hR₀_sub hζ_lt).1
    have hz_nz : Ψ (z₀ + ζ • v) ≠ 0 := fun h0 => (hR₀_sub hζ_lt).2 hζ_ne (by simp [ψ]; rw [h0]; rfl)
    have hFan : AnalyticAt ℂ (fun p : Cn n × ℂ => F (p.1 + p.2 • v)) (z₀, ζ) :=
      (hFa _ hzW hz_nz).comp_of_eq (haddv_an (z₀, ζ)) rfl
    exact (analyticAt_snd.inv hζ_ne).mul hFan
  refine ⟨Φ, hΦ_an, ?_⟩
  filter_upwards [h_cb_all, h_sp_all] with u hu_cb hu_sp hΨu
  let U₁ : Set ℂ := Metric.ball (0 : ℂ) (3 * R / 2)
  have hU₁_sub : U₁ ⊆ Metric.closedBall (0 : ℂ) (3 * R / 2) := Metric.ball_subset_closedBall
  let g : ℂ → ℂ := fun ζ => F (u + ζ • v)
  let q : ℂ → ℂ := fun ζ => ψ (u + ζ • v)
  have hq_an : AnalyticOnNhd ℂ q U₁ := by
    intro ζ hζ
    exact (hψ_an _ (hu_cb ζ (hU₁_sub hζ))).comp_of_eq
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  have hR_sp : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hR_U₁ : (R : ℂ) ∈ U₁ := by
    simp only [U₁, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    linarith
  have hqR_nz : q (R : ℂ) ≠ 0 := (hu_sp (R : ℂ) hR_sp).2
  have hg_an_of_Ψ : ∀ ζ ∈ U₁, Ψ (u + ζ • v) ≠ 0 → AnalyticAt ℂ g ζ := by
    intro ζ hζ hnz
    exact (hFa _ (hu_cb ζ (hU₁_sub hζ)) hnz).comp_of_eq
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  let g_ext : ℂ → ℂ := fun ζ => limUnder (𝓝[≠] ζ) g
  have hg_eq_of_Ψ : ∀ ζ ∈ U₁, Ψ (u + ζ • v) ≠ 0 → g_ext ζ = g ζ := by
    intro ζ hζ hnz
    exact ((hg_an_of_Ψ ζ hζ hnz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hg_diff : ∀ c ∈ U₁, DifferentiableAt ℂ g_ext c := by
    intro c hc
    have hnot : ¬ ∀ᶠ ζ in 𝓝 c, q ζ = 0 := by
      intro hev
      have h0 := hq_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) (3 * R / 2)).isPreconnected hc hev hR_U₁
      exact hqR_nz h0
    have hpunct := ((hq_an c hc).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
    have hpunct' := eventually_nhdsWithin_iff.1 hpunct
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff.1
      (Filter.eventually_and.2 ⟨Metric.isOpen_ball.mem_nhds hc, hpunct'⟩)
    let s : Set ℂ := Metric.ball c r₁
    have hs_nhds : s ∈ 𝓝 c := Metric.ball_mem_nhds c hr₁
    have hs_Ψ : ∀ ζ ∈ s \ {c}, Ψ (u + ζ • v) ≠ 0 := by
      rintro ζ ⟨hζs, hζc⟩ h0
      exact (hr₁_sub hζs).2 hζc (by simp [q, ψ, h0])
    have hd_on : DifferentiableOn ℂ g (s \ {c}) := by
      intro ζ hζ
      exact (hg_an_of_Ψ ζ (hr₁_sub hζ.1).1 (hs_Ψ ζ hζ)).differentiableAt.differentiableWithinAt
    have hb_on : BddAbove (norm ∘ g '' (s \ {c})) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      exact hFb _ (hu_cb ζ (hU₁_sub (hr₁_sub hζ.1).1)) (hs_Ψ ζ hζ)
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove hs_nhds hd_on hb_on
    have heq_s : EqOn (Function.update g c (limUnder (𝓝[≠] c) g)) g_ext s := by
      intro ζ hζs
      by_cases hζc : ζ = c
      · subst hζc; simp [g_ext]
      · simp only [Function.update_of_ne hζc]
        exact (hg_eq_of_Ψ ζ (hr₁_sub hζs).1 (hs_Ψ ζ ⟨hζs, hζc⟩)).symm
    exact ((hupd.congr heq_s.symm) c (Metric.mem_ball_self hr₁)).differentiableAt hs_nhds
  have hcb_U₁ : Metric.closedBall (0 : ℂ) R ⊆ U₁ :=
    Metric.closedBall_subset_ball (by linarith)
  have hg_cont_cb : ContinuousOn g_ext (Metric.closedBall (0 : ℂ) R) :=
    fun ζ hζ => (hg_diff ζ (hcb_U₁ hζ)).continuousAt.continuousWithinAt
  have hcauchy :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := (∅ : Set ℂ)) countable_empty (Metric.mem_ball_self hR) hg_cont_cb
      (fun ζ hζ => hg_diff ζ (hcb_U₁ (Metric.ball_subset_closedBall hζ.1)))
  have h0_U₁ : (0 : ℂ) ∈ U₁ := Metric.mem_ball_self (by positivity)
  have hg0 : g_ext 0 = F u := by
    rw [hg_eq_of_Ψ 0 h0_U₁ (by simpa using hΨu)]
    simp [g]
  have hint_eq : (∮ ζ in C((0 : ℂ), R), (ζ - 0)⁻¹ • g_ext ζ) = ∮ ζ in C((0 : ℂ), R), H (u, ζ) := by
    apply circleIntegral.integral_congr hR.le
    intro ζ hζ
    have hΨζ : Ψ (u + ζ • v) ≠ 0 := fun h0 => (hu_sp ζ hζ).2 (by simp [ψ, h0])
    have hζU₁ : ζ ∈ U₁ := hcb_U₁ (Metric.sphere_subset_closedBall hζ)
    simp [H, g, hg_eq_of_Ψ ζ hζU₁ hΨζ, smul_eq_mul]
  simp only [smul_eq_mul] at hcauchy hint_eq
  rw [← hg0, ← hcauchy]
  dsimp [Φ]
  rw [hint_eq]

theorem nhdsWithin_off_countable_neBot {U S : Set (Cn 2)}
    (hUo : IsOpen U) (hSc : S.Countable) {z : Cn 2} (hz : z ∈ U) :
    (𝓝[U \ S] z).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hUo z hz
  let r : ℝ := min ε δ
  have hr : 0 < r := lt_min hε hδ
  let ι : ℝ → Cn 2 := fun t i => if i = 0 then z 0 + (t : ℂ) else z i
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h0 := congrFun hab 0
    simpa [ι] using congrArg Complex.re h0
  have hnot_sub : ¬ (ι '' Ioo 0 (r / 2) ⊆ S) := by
    intro hsub
    have hcnt : (Ioo (0 : ℝ) (r / 2)).Countable :=
      (mapsTo_image ι (Ioo 0 (r / 2))).countable_of_injOn hι_inj.injOn (hSc.mono hsub)
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 (half_pos hr))) hcnt
  obtain ⟨w, ⟨t, ht, rfl⟩, hwS⟩ := Set.not_subset.1 hnot_sub
  have hdist : dist z (ι t) < r := by
    rw [dist_pi_lt_iff hr]
    intro j
    fin_cases j
    · change dist (z 0) (z 0 + (t : ℂ)) < r
      rw [dist_self_add_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans (half_lt_self hr)
    · change dist (z 1) (z 1) < r
      rw [dist_self]
      exact hr
  have hdist' : dist (ι t) z < δ := by
    rw [dist_comm]; exact lt_of_lt_of_le hdist (min_le_right _ _)
  exact ⟨ι t, ⟨hδU hdist', hwS⟩, lt_of_lt_of_le hdist (min_le_left _ _)⟩

theorem isolated_hartogs_cn2 {V : Set (Cn 2)} (hVo : IsOpen V) {p : Cn 2} (hp : p ∈ V)
    {H : Cn 2 → ℂ} (hHa : AnalyticOnNhd ℂ H (V \ {p})) :
    ∃ (W : Set (Cn 2)) (Φ : Cn 2 → ℂ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ AnalyticOnNhd ℂ Φ W ∧ EqOn Φ H (W \ {p}) := by
  obtain ⟨R₀, hR₀, hR₀V⟩ := Metric.isOpen_iff.1 hVo p hp
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  let W : Set (Cn 2) := Metric.ball p (R / 2)
  let ins : Cn 2 → ℂ → Cn 2 := fun u ζ => Function.update u 1 ζ
  have hins_eq : ∀ u ζ, ins u ζ = (u - u 1 • Pi.single 1 1) + ζ • Pi.single 1 1 := by
    intro u ζ
    ext i
    fin_cases i <;> simp [ins]
  have hins_an : ∀ q : Cn 2 × ℂ, AnalyticAt ℂ (fun q : Cn 2 × ℂ => ins q.1 q.2) q := by
    intro q
    have heq : (fun q : Cn 2 × ℂ => ins q.1 q.2) =
        fun q : Cn 2 × ℂ =>
          (q.1 - (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) q.1)) • Pi.single 1 1) +
            q.2 • Pi.single 1 1 := by
      funext q'; exact hins_eq q'.1 q'.2
    rw [heq]
    exact (analyticAt_fst.sub
      ((((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q.1).comp
        analyticAt_fst).smul analyticAt_const)).add (analyticAt_snd.smul analyticAt_const)
  have hins_mem : ∀ u ∈ W, ∀ ζ ∈ Metric.closedBall (p 1) (3 * R / 2), ins u ζ ∈ V := by
    intro u hu ζ hζ
    apply hR₀V
    rw [Metric.mem_ball, dist_pi_lt_iff hR₀]
    intro i
    fin_cases i
    · simpa [ins] using (dist_pi_lt_iff (half_pos hR)).1 (Metric.mem_ball.1 hu) 0 |>.trans
        (by dsimp [R]; linarith)
    · have h1 : dist ζ (p 1) ≤ 3 * R / 2 := Metric.mem_closedBall.1 hζ
      simpa [ins] using lt_of_le_of_lt h1 (by dsimp [R]; linarith)
  let K : Cn 2 × ℂ → ℂ := fun q => (q.2 - q.1 1)⁻¹ * H (ins q.1 q.2)
  let Φ : Cn 2 → ℂ := fun u => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ ζ in C(p 1, R), K (u, ζ)
  have hΦ_an : AnalyticOnNhd ℂ Φ W := by
    intro u₀ hu₀
    apply AnalyticAt.mul analyticAt_const
    apply wprep_analyticAt_circleIntegral K u₀ (p 1) R hR
    intro ζ hζ
    have hζ_dist : dist ζ (p 1) = R := Metric.mem_sphere.1 hζ
    have hu₁_dist : dist (u₀ 1) (p 1) < R / 2 :=
      (dist_pi_lt_iff (half_pos hR)).1 (Metric.mem_ball.1 hu₀) 1
    have hsub_ne : ζ - u₀ 1 ≠ 0 := by
      intro h0
      have heq := sub_eq_zero.1 h0
      rw [heq] at hζ_dist
      linarith
    have hins_V : ins u₀ ζ ∈ V :=
      hins_mem u₀ hu₀ ζ (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.sphere_subset_closedBall hζ))
    have hins_ne : ins u₀ ζ ≠ p := by
      intro h0
      have h1 : dist (ins u₀ ζ 1) (p 1) = 0 := by rw [h0, dist_self]
      simp only [ins, Function.update_self] at h1
      linarith
    have h1_an : AnalyticAt ℂ (fun q : Cn 2 × ℂ => q.2 - q.1 1) (u₀, ζ) := by
      have hp1_an : AnalyticAt ℂ ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) ∘ Prod.fst)
          (u₀, ζ) :=
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt u₀).comp analyticAt_fst
      exact analyticAt_snd.sub (hp1_an.congr (Filter.Eventually.of_forall fun _ => rfl))
    have h2_an : AnalyticAt ℂ (fun q : Cn 2 × ℂ => H (ins q.1 q.2)) (u₀, ζ) :=
      (hHa _ ⟨hins_V, hins_ne⟩).comp_of_eq (hins_an (u₀, ζ)) rfl
    exact (h1_an.inv hsub_ne).mul h2_an
  have hΦ_eq_off : ∀ u ∈ W, u 0 ≠ p 0 → Φ u = H u := by
    intro u hu hu0
    let U₁ : Set ℂ := Metric.ball (p 1) (3 * R / 2)
    have hcb : Metric.closedBall (p 1) R ⊆ U₁ :=
      Metric.closedBall_subset_ball (by linarith)
    let g : ℂ → ℂ := fun ζ => H (ins u ζ)
    have hg_diff : ∀ ζ ∈ U₁, DifferentiableAt ℂ g ζ := by
      intro ζ hζ
      have hV : ins u ζ ∈ V := hins_mem u hu ζ (Metric.ball_subset_closedBall hζ)
      have hne : ins u ζ ≠ p := by
        intro h0
        exact hu0 (by simpa [ins] using congrFun h0 0)
      have han : AnalyticAt ℂ g ζ :=
        (hHa _ ⟨hV, hne⟩).comp ((hins_an (u, ζ)).comp (analyticAt_const.prod analyticAt_id))
      exact han.differentiableAt
    have hu1_ball : u 1 ∈ Metric.ball (p 1) R := by
      rw [Metric.mem_ball]
      exact ((dist_pi_lt_iff (half_pos hR)).1 (Metric.mem_ball.1 hu) 1).trans (half_lt_self hR)
    have hcauchy :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (s := (∅ : Set ℂ)) countable_empty hu1_ball
        (fun ζ hζ => (hg_diff ζ (hcb hζ)).continuousAt.continuousWithinAt)
        (fun ζ hζ => hg_diff ζ (hcb (Metric.ball_subset_closedBall hζ.1)))
    have hins_self : ins u (u 1) = u := Function.update_eq_self 1 u
    simpa [Φ, K, g, hins_self, smul_eq_mul] using hcauchy
  refine ⟨W, Φ, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hR),
    fun u hu => hR₀V (Metric.ball_subset_ball (by dsimp [R]; linarith) hu), hΦ_an, ?_⟩
  rintro u ⟨huW, hup⟩
  by_cases hu0 : u 0 ≠ p 0
  · exact hΦ_eq_off u huW hu0
  · push Not at hu0
    have hu1 : u 1 ≠ p 1 := by
      intro h1
      apply hup
      ext i; fin_cases i <;> assumption
    let γ : ℝ → Cn 2 := fun t => Function.update u 0 (p 0 + (t : ℂ))
    have hγ_cont : Continuous γ := by
      have heq : γ = fun t : ℝ => (u - u 0 • Pi.single 0 1) + (p 0 + (t : ℂ)) • Pi.single 0 1 := by
        funext t; ext i; fin_cases i <;> simp [γ]
      rw [heq]; fun_prop
    have hγ0 : γ 0 = u := by
      ext i; fin_cases i <;> simp [γ, hu0]
    have hW_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ W :=
      ((hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by simpa [hγ0] using Metric.isOpen_ball.mem_nhds huW))
    have heq_ev : (Φ ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] (H ∘ γ) := by
      filter_upwards [hW_mem, self_mem_nhdsWithin] with t htW (ht_pos : 0 < t)
      apply hΦ_eq_off (γ t) htW
      simp [γ, ht_pos.ne']
    have hlimΦ : Tendsto (Φ ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (Φ u)) := by
      have hc0 : ContinuousAt Φ (γ 0) := by simpa [hγ0] using (hΦ_an u huW).continuousAt
      have hc1 : ContinuousAt (Φ ∘ γ) 0 := hc0.comp hγ_cont.continuousAt
      simpa [hγ0] using hc1.tendsto.mono_left nhdsWithin_le_nhds
    have hlimH : Tendsto (H ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 (H u)) := by
      have huV : u ∈ V \ {p} :=
        ⟨hR₀V (Metric.ball_subset_ball (by dsimp [R]; linarith) huW), hup⟩
      have hc0 : ContinuousAt H (γ 0) := by simpa [hγ0] using (hHa u huV).continuousAt
      have hc2 : ContinuousAt (H ∘ γ) 0 := hc0.comp hγ_cont.continuousAt
      simpa [hγ0] using hc2.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hlimΦ.congr' heq_ev) hlimH

theorem analyticOn_of_off_closed_countable {U S : Set (Cn 2)}
    (hUo : IsOpen U) (hUSo : IsOpen (U \ S)) (hSc : S.Countable)
    {h : Cn 2 → ℂ} (hh : AnalyticOnNhd ℂ h (U \ S)) :
    ∃ H : Cn 2 → ℂ, AnalyticOnNhd ℂ H U ∧ EqOn H h (U \ S) := by
  let H : Cn 2 → ℂ := fun z => limUnder (𝓝[U \ S] z) h
  have hEq : EqOn H h (U \ S) := by
    intro z hz
    have hnhds : 𝓝[U \ S] z = 𝓝 z := nhdsWithin_eq_nhds.2 (hUSo.mem_nhds hz)
    simpa only [H, hnhds] using (hh z hz).continuousAt.tendsto.limUnder_eq
  have hLocal : ∀ {V : Set (Cn 2)} {Φ : Cn 2 → ℂ},
      IsOpen V → V ⊆ U → AnalyticOnNhd ℂ Φ V → EqOn Φ h (V \ S) →
      ∀ p ∈ V, AnalyticAt ℂ H p := by
    intro V Φ hVo hVU hΦ hΦh p hp
    have heqV : ∀ w ∈ V, H w = Φ w := by
      intro w hw
      have hne : (𝓝[U \ S] w).NeBot := nhdsWithin_off_countable_neBot hUo hSc (hVU hw)
      have hev : Φ =ᶠ[𝓝[U \ S] w] h := by
        filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hw), self_mem_nhdsWithin] with x hxV hxUS
        exact hΦh ⟨hxV, hxUS.2⟩
      have ht : Tendsto h (𝓝[U \ S] w) (𝓝 (Φ w)) :=
        (((hΦ w hw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      exact ht.limUnder_eq
    exact (hΦ p hp).congr (Filter.eventually_of_mem (hVo.mem_nhds hp) fun w hw => (heqV w hw).symm)
  refine ⟨H, ?_, hEq⟩
  by_contra hnot_all
  have hexK : ∃ z ∈ U, ¬ AnalyticAt ℂ H z := by
    by_contra hcon; push Not at hcon; exact hnot_all hcon
  let A : Set (Cn 2) := {z | AnalyticAt ℂ H z}
  have hAo : IsOpen A := isOpen_analyticAt ℂ H
  let Ksub : Set U := {x : U | x.1 ∉ A}
  have hKsub_cl : IsClosed Ksub := (hAo.preimage continuous_subtype_val).isClosed_compl
  have hKsub_ne : Nonempty Ksub := by
    obtain ⟨z, hzU, hzA⟩ := hexK
    exact ⟨⟨⟨z, hzU⟩, hzA⟩⟩
  have hKsub_sub_S : ∀ x : Ksub, x.1.1 ∈ S := by
    intro x
    by_contra hxS
    have hxUS : x.1.1 ∈ U \ S := ⟨x.1.2, hxS⟩
    exact x.2 (hLocal hUSo sdiff_subset (hh.mono Subset.rfl)
      (fun w hw => (hEq ⟨hw.1.1, hw.2⟩).symm.trans (hEq hw.1)) x.1.1 hxUS)
  have hCountK : Countable Ksub := by
    have hSc_sub : Countable S := hSc.to_subtype
    let fK : Ksub → S := fun x => ⟨x.1.1, hKsub_sub_S x⟩
    have hfK_inj : Function.Injective fK := by
      intro a b hab
      have hv : a.1.1 = b.1.1 := congrArg (fun s : S => s.1) hab
      exact Subtype.ext (Subtype.ext hv)
    exact hfK_inj.countable
  have hLocU : LocallyCompactSpace U := hUo.locallyCompactSpace
  have hLocK : LocallyCompactSpace Ksub := hKsub_cl.locallyCompactSpace
  have hBaireK : BaireSpace Ksub := BaireSpace.of_t2Space_locallyCompactSpace
  have hiso : ∃ p : Ksub, IsOpen ({p} : Set Ksub) := by
    by_contra hno_iso
    push Not at hno_iso
    have hopen : ∀ p : Ksub, IsOpen ({p}ᶜ : Set Ksub) := fun _ => isClosed_singleton.isOpen_compl
    have hdense : ∀ p : Ksub, Dense ({p}ᶜ : Set Ksub) := by
      intro p
      rw [dense_compl_singleton_iff_not_open]
      exact hno_iso p
    have hd_inter : Dense (⋂ p : Ksub, ({p}ᶜ : Set Ksub)) :=
      dense_iInter_of_isOpen hopen hdense
    have hempty : (⋂ p : Ksub, ({p}ᶜ : Set Ksub)) = ∅ := by
      ext x
      simp only [mem_iInter, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_forall, Decidable.not_not]
      exact ⟨x, rfl⟩
    rw [hempty] at hd_inter
    obtain ⟨p₀⟩ := hKsub_ne
    have hp₀ : p₀ ∈ closure (∅ : Set Ksub) := hd_inter p₀
    simp at hp₀
  obtain ⟨p, hp_open⟩ := hiso
  obtain ⟨V₁, hV₁o, hV₁_eq⟩ := isOpen_induced_iff.1 hp_open
  obtain ⟨V₂, hV₂o, hV₂_eq⟩ := isOpen_induced_iff.1 hV₁o
  let V : Set (Cn 2) := U ∩ V₂
  have hVo : IsOpen V := hUo.inter hV₂o
  have hpV : p.1.1 ∈ V := by
    have hp1 : (p : Ksub) ∈ ({p} : Set Ksub) := mem_singleton p
    rw [← hV₁_eq] at hp1
    change p.1 ∈ V₁ at hp1
    rw [← hV₂_eq] at hp1
    exact ⟨p.1.2, hp1⟩
  have hV_off : AnalyticOnNhd ℂ H (V \ {p.1.1}) := by
    rintro w ⟨⟨hwU, hwV₂⟩, hwp⟩
    by_contra hwA
    let q : Ksub := ⟨⟨w, hwU⟩, hwA⟩
    have hqV₁ : (⟨w, hwU⟩ : U) ∈ V₁ := by rw [← hV₂_eq]; exact hwV₂
    have hq_sing : q ∈ ({p} : Set Ksub) := by rw [← hV₁_eq]; exact hqV₁
    have hqp : q = p := mem_singleton_iff.1 hq_sing
    exact hwp (congrArg (fun x : Ksub => x.1.1) hqp)
  obtain ⟨W, Φ, hWo, hpW, hWV, hΦa, hΦH⟩ := isolated_hartogs_cn2 hVo hpV hV_off
  have hΦh : EqOn Φ h (W \ S) := by
    rintro w ⟨hwW, hwS⟩
    have hwp : w ≠ p.1.1 := fun heq => hwS (heq ▸ hKsub_sub_S p)
    exact (hΦH ⟨hwW, hwp⟩).trans (hEq ⟨(hWV hwW).1, hwS⟩)
  exact p.2 (hLocal hWo (hWV.trans inter_subset_left) hΦa hΦh p.1.1 hpW)

end ExtTools

theorem OMA.solution : OMA.R_mo_318788_R1_H2_R1_H1_R1_H1_R1.H2 := by
  constructor
  · intro n r W hWo z₀ hz₀ Ψ hΨ hne F hFa M hFb
    exact ExtTools.analyticAt_of_bounded_off_localZeros hWo hz₀ hΨ hne hFa hFb
  · intro U S hUo hUSo hSc h hh
    exact ExtTools.analyticOn_of_off_closed_countable hUo hUSo hSc hh
