import OMAReductions.R_arxiv_2609_28509_R2
import Mathlib

namespace OMA.P_arxiv_2609_28509_R2_H1

open Complex Metric Filter Topology Real Set MeasureTheory InnerProductSpace Bornology
open scoped Real Classical

private lemma exists_analytic_quotient {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hord : ∀ z : ℂ, ‖z‖ < 1 → analyticOrderAt f z = analyticOrderAt g z) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (ball 0 1) ∧ Q 0 = 1 ∧
      (∀ z ∈ ball 0 1, Q z ≠ 0) ∧ ∀ z ∈ ball 0 1, f z = Q z * g z := by
  have hgnz : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderAt g z ≠ ⊤ := by
    intro z hz htop
    have hzero : EqOn g 0 (ball 0 1) :=
      hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected hz
        (analyticOrderAt_eq_top.mp htop)
    have : g 0 = 0 := hzero (mem_ball_self zero_lt_one)
    rw [hg0] at this
    exact one_ne_zero this
  have hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ (k : ℕ) (f₁ g₁ : ℂ → ℂ),
      AnalyticAt ℂ f₁ z ∧ AnalyticAt ℂ g₁ z ∧ f₁ z ≠ 0 ∧ g₁ z ≠ 0 ∧
      (∀ᶠ w in 𝓝 z, f w = (w - z) ^ k * f₁ w) ∧
      (∀ᶠ w in 𝓝 z, g w = (w - z) ^ k * g₁ w) := by
    intro z hz
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hgnz z hz)
    have hgk : analyticOrderAt g z = k := hk.symm
    have hfk : analyticOrderAt f z = k := by
      rw [hord z (mem_ball_zero_iff.mp hz), hgk]
    obtain ⟨g₁, hg₁a, hg₁0, hg₁e⟩ := (hg z hz).analyticOrderAt_eq_natCast.mp hgk
    obtain ⟨f₁, hf₁a, hf₁0, hf₁e⟩ := (hf z hz).analyticOrderAt_eq_natCast.mp hfk
    exact ⟨k, f₁, g₁, hf₁a, hg₁a, hf₁0, hg₁0, hf₁e, hg₁e⟩
  let Q : ℂ → ℂ := fun z =>
    if hz : z ∈ ball (0 : ℂ) 1 then
      meromorphicTrailingCoeffAt f z / meromorphicTrailingCoeffAt g z
    else 1
  have hQ_local : ∀ z ∈ ball (0 : ℂ) 1, ∃ (f₁ g₁ : ℂ → ℂ),
      AnalyticAt ℂ f₁ z ∧ AnalyticAt ℂ g₁ z ∧ f₁ z ≠ 0 ∧ g₁ z ≠ 0 ∧
      (Q =ᶠ[𝓝 z] fun w => f₁ w / g₁ w) ∧ f z = (f₁ z / g₁ z) * g z := by
    intro z hz
    obtain ⟨k, f₁, g₁, hf₁a, hg₁a, hf₁0, hg₁0, hf₁e, hg₁e⟩ := hloc z hz
    refine ⟨f₁, g₁, hf₁a, hg₁a, hf₁0, hg₁0, ?_, ?_⟩
    · have hball : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hz
      have hf₁ne : ∀ᶠ w in 𝓝 z, f₁ w ≠ 0 := hf₁a.continuousAt.eventually_ne hf₁0
      have hg₁ne : ∀ᶠ w in 𝓝 z, g₁ w ≠ 0 := hg₁a.continuousAt.eventually_ne hg₁0
      filter_upwards [hball, hf₁e, hg₁e, hf₁ne, hg₁ne] with w hw hfw hgw hf₁w hg₁w
      simp only [Q, dif_pos hw]
      by_cases hwz : w = z
      · subst hwz
        have hft : meromorphicTrailingCoeffAt f w = f₁ w := by
          have h1 : f =ᶠ[𝓝[≠] w] fun u => (u - w) ^ (k : ℤ) • f₁ u := by
            filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf₁e] with u hu
            simpa [zpow_natCast, smul_eq_mul] using hu
          exact hf₁a.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hf₁0 h1
        have hgt : meromorphicTrailingCoeffAt g w = g₁ w := by
          have h1 : g =ᶠ[𝓝[≠] w] fun u => (u - w) ^ (k : ℤ) • g₁ u := by
            filter_upwards [eventually_nhdsWithin_of_eventually_nhds hg₁e] with u hu
            simpa [zpow_natCast, smul_eq_mul] using hu
          exact hg₁a.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg₁0 h1
        rw [hft, hgt]
      · have hpow : (w - z) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hwz)
        have hfne : f w ≠ 0 := by rw [hfw]; exact mul_ne_zero hpow hf₁w
        have hgne : g w ≠ 0 := by rw [hgw]; exact mul_ne_zero hpow hg₁w
        rw [(hf w hw).meromorphicTrailingCoeffAt_of_ne_zero hfne,
          (hg w hw).meromorphicTrailingCoeffAt_of_ne_zero hgne, hfw, hgw,
          mul_div_mul_left _ _ hpow]
    · have hfz := Filter.Eventually.self_of_nhds hf₁e
      have hgz := Filter.Eventually.self_of_nhds hg₁e
      rw [hfz, hgz]
      field_simp [hg₁0]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨f₁, g₁, hf₁a, hg₁a, _, hg₁0, hQeq, _⟩ := hQ_local z hz
    exact (hf₁a.div hg₁a hg₁0).congr hQeq.symm
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    simp only [Q, dif_pos h0,
      (hf 0 h0).meromorphicTrailingCoeffAt_of_ne_zero (by rw [hf0]; exact one_ne_zero),
      (hg 0 h0).meromorphicTrailingCoeffAt_of_ne_zero (by rw [hg0]; exact one_ne_zero),
      hf0, hg0, div_one]
  · intro z hz
    obtain ⟨f₁, g₁, _, _, hf₁0, hg₁0, hQeq, _⟩ := hQ_local z hz
    rw [Filter.Eventually.self_of_nhds hQeq]
    exact div_ne_zero hf₁0 hg₁0
  · intro z hz
    obtain ⟨f₁, g₁, _, _, _, _, hQeq, hfg⟩ := hQ_local z hz
    rw [Filter.Eventually.self_of_nhds hQeq]
    exact hfg

private lemma exists_analytic_log {Q : ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q (ball 0 1)) (hQ0 : Q 0 = 1) (hQne : ∀ z ∈ ball 0 1, Q z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball 0 1) ∧ L 0 = 0 ∧
      ∀ z ∈ ball 0 1, Complex.exp (L z) = Q z := by
  let φ : ℂ → ℂ := fun z => deriv Q z / Q z
  have hφ : AnalyticOnNhd ℂ φ (ball 0 1) := by
    intro z hz
    exact (hQ.deriv z hz).div (hQ z hz) (hQne z hz)
  set R₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hR₀_pos : (0 : ℝ) < R₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hdiff₀ : DifferentiableOn ℂ φ (closedBall 0 R₀) := by
    refine hφ.differentiableOn.mono ?_
    intro z hz
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by change (1 / 2 : ℝ) < 1; norm_num))
  have hps₀ := hdiff₀.hasFPowerSeriesOnBall hR₀_pos
  let c : ℕ → ℂ := fun n => cauchyPowerSeries φ 0 R₀ n (fun _ => 1)
  have hseries : ∀ r : ℝ, 0 < r → r < 1 →
      Summable (fun n => ‖c n‖ * r ^ n) ∧
      ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => c n * z ^ n) (φ z) := by
    intro r hr0 hr1
    set R : NNReal := ⟨(r + 1) / 2, by linarith⟩
    have hR0 : (0 : ℝ) < R := by change 0 < (r + 1) / 2; linarith
    have hrR : r < R := by change r < (r + 1) / 2; linarith
    have hR1 : (R : ℝ) < 1 := by change (r + 1) / 2 < 1; linarith
    have hdiff : DifferentiableOn ℂ φ (closedBall 0 R) := by
      refine hφ.differentiableOn.mono ?_
      intro z hz
      exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hR1)
    have hps := hdiff.hasFPowerSeriesOnBall hR0
    have hcoeff : ∀ n : ℕ, cauchyPowerSeries φ 0 R n (fun _ => 1) = c n := by
      intro n
      have heq : cauchyPowerSeries φ 0 R = cauchyPowerSeries φ 0 R₀ :=
        hps.hasFPowerSeriesAt.eq_formalMultilinearSeries hps₀.hasFPowerSeriesAt
      simp [c, heq]
    have hsum_norm : Summable (fun n => ‖c n‖ * r ^ n) := by
      let rnn : NNReal := ⟨r, hr0.le⟩
      have hrnn : rnn < R := by exact_mod_cast hrR
      have hlt : (rnn : ENNReal) < (cauchyPowerSeries φ 0 R).radius :=
        lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hrnn) hps.r_le
      have h1 := (cauchyPowerSeries φ 0 R).summable_norm_mul_pow hlt
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
      have hle : ‖c n‖ ≤ ‖cauchyPowerSeries φ 0 R n‖ := by
        rw [← hcoeff n]
        have h1 := (cauchyPowerSeries φ 0 R n).le_opNorm (fun _ => (1 : ℂ))
        simpa only [norm_one, Finset.prod_const_one, mul_one] using h1
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg hr0.le n)
    refine ⟨hsum_norm, fun z hz => ?_⟩
    have hzR : z ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      have hz' : ‖z‖ < R := lt_trans (mem_ball_zero_iff.mp hz) hrR
      exact_mod_cast hz'
    have hhs := hps.hasSum (by simpa using hzR)
    rw [zero_add] at hhs
    refine hhs.congr_fun fun n => ?_
    have hsm := (cauchyPowerSeries φ 0 R n).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    simpa [hcoeff n, smul_eq_mul, mul_comm] using hsm.symm
  let L : ℂ → ℂ := fun z => ∑' n : ℕ, (c n / ((n : ℂ) + 1)) * z ^ (n + 1)
  have hL_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt L (φ z) z := by
    intro z hz
    let r : ℝ := (‖z‖ + 1) / 2
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hzr : z ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff]; dsimp [r]; linarith
    obtain ⟨hsum, hval⟩ := hseries r hr0 hr1
    have hd : HasDerivAt L (∑' n : ℕ, c n * z ^ n) z := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun n w => (c n / ((n : ℂ) + 1)) * w ^ (n + 1))
        (g' := fun n w => c n * w ^ n)
        hsum isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected
        (fun n y _ => ?_) (fun n y hy => ?_) (mem_ball_self hr0) ?_ hzr
      · have h1 : HasDerivAt (fun w : ℂ => w ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * y ^ n) y :=
          hasDerivAt_pow (n + 1) y
        have h2 := h1.const_mul (c n / ((n : ℂ) + 1))
        have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        have hsimp : c n / ((n : ℂ) + 1) * (((n + 1 : ℕ) : ℂ) * y ^ n) = c n * y ^ n := by
          push_cast
          field_simp [hne]
        rw [hsimp] at h2
        exact h2
      · rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hy).le n) (norm_nonneg _)
      · simp [summable_zero]
    rw [(hval z hzr).tsum_eq] at hd
    exact hd
  have hL_anal : AnalyticOnNhd ℂ L (ball 0 1) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  have hL0 : L 0 = 0 := by simp [L]
  have hexp : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (L z) = Q z := by
    let F : ℂ → ℂ := fun z => Q z * Complex.exp (-L z)
    have hF_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt F 0 z := by
      intro z hz
      have hQd : HasDerivAt Q (deriv Q z) z := (hQ z hz).differentiableAt.hasDerivAt
      have hLd : HasDerivAt L (deriv Q z / Q z) z := hL_deriv z hz
      have hEd : HasDerivAt (fun w => Complex.exp (-L w))
          (Complex.exp (-L z) * -(deriv Q z / Q z)) z :=
        (hLd.neg).cexp
      have hmul := hQd.mul hEd
      have hzero_d : deriv Q z * Complex.exp (-L z) +
          Q z * (Complex.exp (-L z) * -(deriv Q z / Q z)) = 0 := by
        have hne := hQne z hz
        field_simp [hne]
        ring
      rw [hzero_d] at hmul
      exact hmul
    have hF_const : ∀ z ∈ ball (0 : ℂ) 1, F z = F 0 := by
      intro z hz
      exact (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
        (fun w hw => (hF_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen isOpen_ball hw]
          simp [(hF_deriv w hw).hasFDerivAt.fderiv])
        hz (mem_ball_self zero_lt_one)
    intro z hz
    have h1 : Q z * Complex.exp (-L z) = 1 := by
      simpa [F, hQ0, hL0] using hF_const z hz
    calc Complex.exp (L z)
        = (Q z * Complex.exp (-L z)) * Complex.exp (L z) := by rw [h1, one_mul]
      _ = Q z * (Complex.exp (-L z) * Complex.exp (L z)) := mul_assoc _ _ _
      _ = Q z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  exact ⟨L, hL_anal, hL0, hexp⟩

private lemma circleAverage_abs_re_log_le {f g L : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hL : AnalyticOnNhd ℂ L (ball 0 1))
    (hfg : ∀ z ∈ ball 0 1, f z = Complex.exp (L z) * g z)
    (hW : ∀ r : ℝ, 0 < r → r < 1 → ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (closedBall 0 r) ∧
      (W 0).re ≤ 12 * (1 - Real.log (1 - r)) ^ 2 ∧
      ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ (W z).re ∧ ‖f z‖ + ‖g z‖ ≤ Real.exp (W z).re)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z => |(L z).re|) 0 r ≤ 24 * (1 - Real.log (1 - r)) ^ 2 := by
  obtain ⟨W, hWa, hW0, hWb⟩ := hW r hr0 hr1
  have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
    rw [abs_of_pos hr0]
    exact closedBall_subset_ball hr1
  have hf_cb : AnalyticOnNhd ℂ f (closedBall 0 |r|) := hf.mono hsub
  have hg_cb : AnalyticOnNhd ℂ g (closedBall 0 |r|) := hg.mono hsub
  have hL_cb : AnalyticOnNhd ℂ L (closedBall 0 |r|) := hL.mono hsub
  have hW_cb : AnalyticOnNhd ℂ W (closedBall 0 |r|) := by rwa [abs_of_pos hr0]
  have hjensen_nonneg : ∀ {h : ℂ → ℂ}, AnalyticOnNhd ℂ h (closedBall 0 |r|) → h 0 = 1 →
      0 ≤ Real.circleAverage (fun z => Real.log ‖h z‖) 0 r := by
    intro h hh hh0
    rw [hh.circleAverage_log_norm hr0.ne' (by rw [hh0]; exact one_ne_zero),
      hh0, norm_one, Real.log_one, add_zero]
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · by_cases hu0 : u = 0
      · subst hu0
        have h0 : MeromorphicOn.divisor h (closedBall 0 |r|) 0 = 0 := by
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hh (by simp),
            (hh 0 (by simp)).analyticOrderAt_eq_zero.mpr (by rw [hh0]; exact one_ne_zero)]
          simp
        simp [h0]
      · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hh u) ?_
        apply Real.log_nonneg
        have hu_pos : 0 < ‖(0 : ℂ) - u‖ := by simpa using norm_pos_iff.mpr hu0
        have hu_le : ‖(0 : ℂ) - u‖ ≤ r := by
          simpa [abs_of_pos hr0] using mem_closedBall_zero_iff.mp hu
        rw [le_mul_inv_iff₀ hu_pos, one_mul]
        exact hu_le
    · simp [hu]
  have hf_int : CircleIntegrable (fun z => Real.log ‖f z‖) 0 r :=
    (hf_cb.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hg_int : CircleIntegrable (fun z => Real.log ‖g z‖) 0 r :=
    (hg_cb.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hW_int : CircleIntegrable (fun z => (W z).re) 0 r :=
    (Complex.continuous_re.comp_continuousOn
      (hWa.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hr0.le
  have hL_int : CircleIntegrable (fun z => |(L z).re|) 0 r :=
    ((continuous_abs.comp Complex.continuous_re).comp_continuousOn
      ((hL.mono (closedBall_subset_ball hr1)).continuousOn.mono sphere_subset_closedBall)).circleIntegrable
      hr0.le
  have hW_avg : Real.circleAverage (fun z => (W z).re) 0 r = (W 0).re := by
    have hW_dc : DiffContOnCl ℂ W (ball 0 |r|) :=
      ⟨hW_cb.differentiableOn.mono ball_subset_closedBall,
        hW_cb.continuousOn.mono closure_ball_subset_closedBall⟩
    have hW_ci : CircleIntegrable W 0 r :=
      (hWa.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr0.le
    change Real.circleAverage (Complex.reCLM ∘ W) 0 r = Complex.reCLM (W 0)
    rw [Complex.reCLM.circleAverage_comp_comm hW_ci, hW_dc.circleAverage]
  have hgnz : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderAt g z ≠ ⊤ := by
    intro z hz htop
    have hzero : EqOn g 0 (ball 0 1) :=
      hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected hz
        (analyticOrderAt_eq_top.mp htop)
    have : g 0 = 0 := hzero (mem_ball_self zero_lt_one)
    rw [hg0] at this
    exact one_ne_zero this
  have hfin_zeros : {z ∈ sphere (0 : ℂ) |r| | g z = 0}.Finite := by
    refine ((MeromorphicOn.divisor g (closedBall 0 |r|)).finiteSupport
      (isCompact_closedBall 0 |r|)).subset ?_
    intro z ⟨hzs, hgz⟩
    have hzcb : z ∈ closedBall (0 : ℂ) |r| := sphere_subset_closedBall hzs
    have hzb : z ∈ ball (0 : ℂ) 1 := hsub hzcb
    rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hg_cb hzcb]
    have hne_top : analyticOrderAt g z ≠ ⊤ := hgnz z hzb
    have hne_zero : analyticOrderAt g z ≠ 0 := by
      intro h0
      exact ((hg z hzb).analyticOrderAt_eq_zero.mp h0) hgz
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0] at hk
      exact hne_zero hk.symm
    rw [← hk]
    simpa using hk0
  have hpt : ∀ z ∈ sphere (0 : ℂ) |r|, g z ≠ 0 →
      |(L z).re| ≤ ((W z).re - Real.log ‖g z‖) + ((W z).re - Real.log ‖f z‖) := by
    intro z hzs hgz
    have hzcb : z ∈ closedBall (0 : ℂ) |r| := sphere_subset_closedBall hzs
    have hzr : ‖z‖ ≤ r := by simpa [abs_of_pos hr0] using mem_closedBall_zero_iff.mp hzcb
    have hzb : z ∈ ball (0 : ℂ) 1 := hsub hzcb
    have hfz : f z ≠ 0 := by
      rw [hfg z hzb]
      exact mul_ne_zero (Complex.exp_ne_zero _) hgz
    have hlog_eq : (L z).re = Real.log ‖f z‖ - Real.log ‖g z‖ := by
      have h1 : ‖f z‖ = Real.exp (L z).re * ‖g z‖ := by
        rw [hfg z hzb, norm_mul, Complex.norm_exp]
      have h2 := congrArg Real.log h1
      rw [Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hgz), Real.log_exp] at h2
      linarith
    have hb := (hWb z hzr).2
    have hfl : Real.log ‖f z‖ ≤ (W z).re := by
      rw [← Real.log_exp (W z).re]
      exact Real.log_le_log (norm_pos_iff.mpr hfz) (by linarith [norm_nonneg (g z)])
    have hgl : Real.log ‖g z‖ ≤ (W z).re := by
      rw [← Real.log_exp (W z).re]
      exact Real.log_le_log (norm_pos_iff.mpr hgz) (by linarith [norm_nonneg (f z)])
    rw [hlog_eq]
    rw [abs_le]
    constructor <;> linarith
  have hle_avg :
      Real.circleAverage (fun z => |(L z).re|) 0 r ≤
      Real.circleAverage (fun z => ((W z).re - Real.log ‖g z‖) + ((W z).re - Real.log ‖f z‖)) 0 r := by
    let F := fun z : ℂ => ((W z).re - Real.log ‖g z‖) + ((W z).re - Real.log ‖f z‖)
    let F' := fun z : ℂ => if g z = 0 then |(L z).re| else F z
    have hcod : F =ᶠ[codiscreteWithin (sphere (0 : ℂ) |r|)] F' := by
      have hmem : ({z ∈ sphere (0 : ℂ) |r| | g z = 0} : Set ℂ)ᶜ ∈
          codiscreteWithin (sphere (0 : ℂ) |r|) :=
        compl_finite_mem_codiscreteWithin hfin_zeros
      filter_upwards [hmem, self_mem_codiscreteWithin (sphere (0 : ℂ) |r|)] with z hz1 hz2
      have hgz : g z ≠ 0 := fun h => hz1 ⟨hz2, h⟩
      simp [F', hgz]
    have havg_eq : Real.circleAverage F 0 r = Real.circleAverage F' 0 r :=
      Real.circleAverage_congr_codiscreteWithin hcod hr0.ne'
    rw [havg_eq]
    refine Real.circleAverage_mono hL_int ((hW_int.sub hg_int).add (hW_int.sub hf_int) |>.congr_codiscreteWithin hcod) ?_
    intro z hzs
    by_cases hgz : g z = 0
    · simp [F', hgz]
    · simp only [F', if_neg hgz]
      exact hpt z hzs hgz
  have hsum_avg :
      Real.circleAverage (fun z => ((W z).re - Real.log ‖g z‖) + ((W z).re - Real.log ‖f z‖)) 0 r =
      2 * (W 0).re - Real.circleAverage (fun z => Real.log ‖g z‖) 0 r -
        Real.circleAverage (fun z => Real.log ‖f z‖) 0 r := by
    change Real.circleAverage (((fun z => (W z).re) - (fun z => Real.log ‖g z‖)) +
        ((fun z => (W z).re) - (fun z => Real.log ‖f z‖))) 0 r = _
    rw [Real.circleAverage_add (hW_int.sub hg_int) (hW_int.sub hf_int),
      Real.circleAverage_sub hW_int hg_int, Real.circleAverage_sub hW_int hf_int, hW_avg]
    ring
  have hf_nn := hjensen_nonneg hf_cb hf0
  have hg_nn := hjensen_nonneg hg_cb hg0
  linarith

private noncomputable def hpPoisson (h t : ℝ) : ℝ :=
  h / (Real.pi * (t ^ 2 + h ^ 2))

private lemma hpPoisson_pos {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 < hpPoisson h t := by
  unfold hpPoisson
  positivity

private lemma hpPoisson_nonneg {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 ≤ hpPoisson h t :=
  (hpPoisson_pos hh t).le

private lemma hpPoisson_integrable {h : ℝ} (hh : 0 < h) : Integrable (hpPoisson h) := by
  have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h2 : Integrable (fun t : ℝ => (1 + (t / h) ^ 2)⁻¹) := by
    simpa [div_eq_mul_inv] using h1.comp_mul_right' (inv_ne_zero hh.ne')
  have h3 := h2.const_mul (Real.pi * h)⁻¹
  refine h3.congr (ae_of_all _ fun t => ?_)
  unfold hpPoisson
  field_simp [hh.ne', Real.pi_ne_zero]
  ring

private lemma hpPoisson_integral_eq_one {h : ℝ} (hh : 0 < h) :
    ∫ t : ℝ, hpPoisson h t = 1 := by
  have heq : hpPoisson h = fun t : ℝ => (Real.pi * h)⁻¹ * (1 + (t * h⁻¹) ^ 2)⁻¹ := by
    ext t
    unfold hpPoisson
    field_simp [hh.ne', Real.pi_ne_zero]
    ring
  rw [heq, integral_const_mul, Measure.integral_comp_mul_right (fun u : ℝ => (1 + u ^ 2)⁻¹) h⁻¹,
    integral_univ_inv_one_add_sq]
  simp only [abs_of_pos hh, smul_eq_mul, inv_inv]
  field_simp [hh.ne', Real.pi_ne_zero]

private lemma holomorphic_halfPlane_poisson {F : ℂ → ℂ} {B : ℝ}
    (hF_cont : ContinuousOn F {w : ℂ | 0 ≤ w.im})
    (hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.im})
    (hF_bdd : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B)
    (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    F ((x₀ : ℂ) + (h : ℂ) * Complex.I) =
      ∫ t : ℝ, (hpPoisson h t : ℂ) * F ((x₀ + t : ℝ) : ℂ) := by
  let ψ : ℂ → ℂ := fun z => (x₀ : ℂ) + (h : ℂ) * Complex.I * ((1 - z) / (1 + z))
  have h1z_ne : ∀ z : ℂ, ‖z‖ < 1 → 1 + z ≠ 0 := by
    intro z hz h0
    have : z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  have hψ_im : ∀ z : ℂ, 1 + z ≠ 0 → (ψ z).im = h * (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
    intro z hz
    have hns : (0 : ℝ) < Complex.normSq (1 + z) := Complex.normSq_pos.mpr hz
    simp only [ψ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.div_re, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.one_re, Complex.one_im, Complex.sq_norm]
    simp only [Complex.normSq_apply] at hns ⊢
    field_simp [hns.ne']
    ring
  have hψ_pos : ∀ z : ℂ, ‖z‖ < 1 → 0 < (ψ z).im := by
    intro z hz
    rw [hψ_im z (h1z_ne z hz)]
    have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have h2 : 0 < ‖1 + z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (h1z_ne z hz))
    positivity
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := by
    refine ((differentiableOn_const _).add ((differentiableOn_const _).mul ?_))
    exact ((differentiableOn_const 1).sub differentiableOn_id).div
      ((differentiableOn_const 1).add differentiableOn_id)
      (fun z hz => h1z_ne z (mem_ball_zero_iff.mp hz))
  have hH_diff : DifferentiableOn ℂ (F ∘ ψ) (ball 0 1) :=
    hF_diff.comp hψ_diff (fun z hz => hψ_pos z (mem_ball_zero_iff.mp hz))
  have hψ0 : ψ 0 = (x₀ : ℂ) + (h : ℂ) * Complex.I := by simp [ψ]
  let rn : ℕ → ℝ := fun n => 1 - (1 : ℝ) / ((n : ℝ) + 2)
  have hrn_pos : ∀ n : ℕ, 0 < rn n := by
    intro n
    dsimp [rn]
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hrn_lt : ∀ n : ℕ, rn n < 1 := by
    intro n
    dsimp [rn]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hrn_tend : Tendsto rn atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h'.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      rw [add_assoc]; norm_num
    simpa [rn] using tendsto_const_nhds.sub h0
  have hmean : ∀ n : ℕ, F ((x₀ : ℂ) + (h : ℂ) * Complex.I) =
      (2 * Real.pi)⁻¹ • ∫ θ in Ioo (-Real.pi) Real.pi,
        F (ψ ((rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro n
    have hsub : closedBall (0 : ℂ) |rn n| ⊆ ball 0 1 := by
      rw [abs_of_pos (hrn_pos n)]
      exact closedBall_subset_ball (hrn_lt n)
    have hdc : DiffContOnCl ℂ (F ∘ ψ) (ball 0 |rn n|) :=
      ⟨hH_diff.mono (ball_subset_closedBall.trans hsub),
        (hH_diff.continuousOn).mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hca := hdc.circleAverage
    simp only [Function.comp_apply, hψ0] at hca
    rw [← hca, Real.circleAverage]
    congr 1
    simp only [Function.comp_apply]
    have hper : Function.Periodic (fun θ : ℝ => F (ψ (circleMap 0 (rn n) θ))) (2 * Real.pi) := by
      intro θ
      simp [circleMap, add_mul, Complex.exp_add]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h0 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h1 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [h0, h1] at hshift
    rw [← hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    congr 1
    ext θ
    simp [circleMap]
  have hcircle : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      1 + Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 ∧
      ψ (Complex.exp ((θ : ℂ) * Complex.I)) = ((x₀ + h * Real.tan (θ / 2) : ℝ) : ℂ) := by
    intro θ hθ
    have hhalf1 : -(Real.pi / 2) < θ / 2 := by linarith [hθ.1]
    have hhalf2 : θ / 2 < Real.pi / 2 := by linarith [hθ.2]
    have hcos_pos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨hhalf1, hhalf2⟩
    have hcos_ne : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    let e : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have he_sq : e * e = Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [e, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he_inv : e⁻¹ = Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
      simp [e, Complex.exp_neg]
    have hadd : e⁻¹ * (1 + Complex.exp ((θ : ℂ) * Complex.I)) = 2 * (Real.cos (θ / 2) : ℂ) := by
      rw [← he_sq, mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul, he_inv,
        Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ two_ne_zero]
      simp [e, neg_mul, add_comm]
    have hsub : e⁻¹ * (1 - Complex.exp ((θ : ℂ) * Complex.I)) =
        -2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
      rw [← he_sq, mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul, he_inv,
        Complex.ofReal_sin, Complex.sin]
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp [h2I]
      simp only [e]
      linear_combination (Complex.exp (-(↑(θ / 2) * I)) - Complex.exp (↑(θ / 2) * I)) * hI2
    have h1ne : 1 + Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hadd
      exact mul_ne_zero two_ne_zero hcos_ne hadd.symm
    refine ⟨h1ne, ?_⟩
    have hquot : (1 - Complex.exp ((θ : ℂ) * Complex.I)) /
        (1 + Complex.exp ((θ : ℂ) * Complex.I)) =
        -Complex.I * (Real.tan (θ / 2) : ℂ) := by
      rw [← mul_div_mul_left _ _ (inv_ne_zero he_ne), hadd, hsub, Real.tan_eq_sin_div_cos,
        Complex.ofReal_div]
      field_simp [hcos_ne]
    simp only [ψ, hquot]
    rw [Complex.ofReal_add, Complex.ofReal_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(h : ℂ) * (Real.tan (θ / 2) : ℂ) * hI2
  have hlim : Tendsto
      (fun n : ℕ => ∫ θ in Ioo (-Real.pi) Real.pi,
        F (ψ ((rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
      atTop
      (𝓝 (∫ θ in Ioo (-Real.pi) Real.pi, F ((x₀ + h * Real.tan (θ / 2) : ℝ) : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max B 0) ?_ ?_ ?_ ?_
    · intro n
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine hH_diff.continuousOn.comp ?_ ?_
      · fun_prop
      · intro θ _
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrn_lt n
    · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
      have hz : ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrn_lt n
      exact (hF_bdd _ (hψ_pos _ hz).le).trans (le_max_left B 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have ht_z : Tendsto (fun n : ℕ => (rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          atTop (𝓝 (Complex.exp ((θ : ℂ) * Complex.I))) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hrn_tend).mul_const
          (Complex.exp ((θ : ℂ) * Complex.I))
      have hψ_cont : ContinuousAt ψ (Complex.exp ((θ : ℂ) * Complex.I)) := by
        refine continuousAt_const.add (continuousAt_const.mul ?_)
        exact (continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (hcircle θ hθ).1
      have ht_ψ : Tendsto (fun n : ℕ => ψ ((rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          atTop (𝓝 ((x₀ + h * Real.tan (θ / 2) : ℝ) : ℂ)) := by
        rw [← (hcircle θ hθ).2]
        exact hψ_cont.tendsto.comp ht_z
      have hmem : ∀ n : ℕ, ψ ((rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈
          {w : ℂ | 0 ≤ w.im} := by
        intro n
        have hz : ‖(rn n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrn_pos n).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hrn_lt n
        exact (hψ_pos _ hz).le
      have hcont_at : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im}
          ((x₀ + h * Real.tan (θ / 2) : ℝ) : ℂ) :=
        hF_cont _ (show (0 : ℝ) ≤ (((x₀ + h * Real.tan (θ / 2) : ℝ) : ℂ)).im by
          rw [Complex.ofReal_im])
      exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_ψ
        (Eventually.of_forall hmem))
  have hint_eq : F ((x₀ : ℂ) + (h : ℂ) * Complex.I) =
      (2 * Real.pi)⁻¹ • ∫ θ in Ioo (-Real.pi) Real.pi,
        F ((x₀ + h * Real.tan (θ / 2) : ℝ) : ℂ) :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr (fun n => hmean n))
      (hlim.const_smul (2 * Real.pi)⁻¹)
  rw [hint_eq]
  let φ : ℝ → ℝ := fun t => 2 * Real.arctan (t / h)
  have hφ_img : φ '' univ = Ioo (-Real.pi) Real.pi := by
    ext θ
    simp only [mem_image, mem_univ, true_and, mem_Ioo, φ]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t / h)],
        by linarith [Real.arctan_lt_pi_div_two (t / h)]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h * Real.tan (θ / 2), ?_⟩
      rw [mul_div_cancel_left₀ _ hh.ne',
        Real.arctan_tan (by linarith) (by linarith)]
      ring
  have hφ_inj : InjOn φ univ := by
    intro t₁ _ t₂ _ h12
    have h1 : Real.arctan (t₁ / h) = Real.arctan (t₂ / h) := by
      dsimp [φ] at h12; linarith
    have h2 : t₁ / h = t₂ / h := Real.arctan_injective h1
    exact (div_left_inj' hh.ne').mp h2
  have hφ_deriv : ∀ t ∈ (univ : Set ℝ),
      HasDerivWithinAt φ (2 * h / (t ^ 2 + h ^ 2)) univ t := by
    intro t _
    have hd1 : HasDerivAt (fun u : ℝ => u / h) (1 / h) t := (hasDerivAt_id t).div_const h
    have hd2 : HasDerivAt φ (2 * (1 / (1 + (t / h) ^ 2) * (1 / h))) t :=
      (hd1.arctan).const_mul 2
    refine hd2.hasDerivWithinAt.congr_deriv ?_
    field_simp [hh.ne']
    ring
  rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hφ_deriv hφ_inj,
    Measure.restrict_univ, ← integral_smul]
  congr 1
  ext t
  have hpos : 0 < 2 * h / (t ^ 2 + h ^ 2) := by positivity
  rw [abs_of_pos hpos]
  have htan : h * Real.tan (φ t / 2) = t := by
    simp only [φ]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan, mul_div_cancel₀ _ hh.ne']
  rw [htan, Complex.real_smul, Complex.real_smul, ← mul_assoc]
  congr 1
  unfold hpPoisson
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma norm_exp_two_pi_I_mul (τ : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma exp_two_pi_I_add_one (τ : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * (τ + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * τ) := by
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma uhl_setup {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L (ball 0 1)) (hL0 : L 0 = 0)
    (hL_avg : ∀ r : ℝ, 0 < r → r < 1 →
      Real.circleAverage (fun z => |(L z).re|) 0 r ≤ 24 * (1 - Real.log (1 - r)) ^ 2) :
    let G : ℂ → ℂ := fun τ => L (Complex.exp (2 * Real.pi * Complex.I * τ))
    let V : ℂ → ℝ := fun τ => (G τ).re
    let M : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..1, |V ((x : ℂ) + (y : ℂ) * Complex.I)|
    (∀ τ : ℂ, G (τ + 1) = G τ) ∧
    (DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im}) ∧
    (∀ y₀ : ℝ, 0 < y₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ‖ ≤ B) ∧
    (∀ y₁ h : ℝ, 0 < y₁ → 0 < h → ∀ x : ℝ,
      V ((x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I) =
        ∫ t : ℝ, hpPoisson h t * V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)) ∧
    (∀ y : ℝ, 0 < y → M y = Real.circleAverage (fun z => |(L z).re|) 0 (Real.exp (-2 * Real.pi * y))) ∧
    (∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ y₂ → M y₂ ≤ M y₁) ∧
    (∀ y : ℝ, 0 < y → M y ≤ 24 * (1 - Real.log (1 - Real.exp (-2 * Real.pi * y))) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun y => y ^ ε * M y) (𝓝[>] 0) (𝓝 0)) ∧
    (ContinuousOn M (Ioi 0)) ∧
    (∀ y : ℝ, 0 < y → M y = 0 → ∀ z ∈ ball (0 : ℂ) 1, L z = 0) := by
  intro G V M
  have hG_per : ∀ τ : ℂ, G (τ + 1) = G τ := fun τ => by simp [G, exp_two_pi_I_add_one]
  have hV_per : ∀ τ : ℂ, V (τ + 1) = V τ := fun τ => by simp [V, hG_per]
  have hexp_ball : ∀ τ : ℂ, 0 < τ.im → Complex.exp (2 * Real.pi * Complex.I * τ) ∈ ball (0 : ℂ) 1 := by
    intro τ hτ
    rw [mem_ball_zero_iff, norm_exp_two_pi_I_mul]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hG_diff : DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im} := by
    refine hL.differentiableOn.comp ?_ (fun τ hτ => hexp_ball τ hτ)
    exact ((differentiable_const _).mul differentiable_id).cexp.differentiableOn
  have hG_bdd : ∀ y₀ : ℝ, 0 < y₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ‖ ≤ B := by
    intro y₀ hy₀
    let r₀ := Real.exp (-2 * Real.pi * y₀)
    have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
      (hL.continuousOn.mono (closedBall_subset_ball hr₀_lt))
    refine ⟨max B 0, le_max_right B 0, fun τ hτ => ?_⟩
    have hmem : Complex.exp (2 * Real.pi * Complex.I * τ) ∈ closedBall (0 : ℂ) r₀ := by
      rw [mem_closedBall_zero_iff, norm_exp_two_pi_I_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    exact (hB _ hmem).trans (le_max_left B 0)
  have hV_poisson : ∀ y₁ h : ℝ, 0 < y₁ → 0 < h → ∀ x : ℝ,
      V ((x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I) =
        ∫ t : ℝ, hpPoisson h t * V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I) := by
    intro y₁ h hy₁ hh x
    obtain ⟨B, hB0, hB⟩ := hG_bdd y₁ hy₁
    let F : ℂ → ℂ := fun w => G (w + (y₁ : ℂ) * Complex.I)
    have hF_diff_open : DifferentiableOn ℂ F {w : ℂ | -(y₁ / 2) < w.im} := by
      refine hG_diff.comp (differentiable_id.add (differentiable_const _)).differentiableOn ?_
      intro w hw
      change 0 < (w + (y₁ : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      linarith [show -(y₁ / 2) < w.im from hw]
    have hF_cont : ContinuousOn F {w : ℂ | 0 ≤ w.im} :=
      hF_diff_open.continuousOn.mono (fun w hw => by change -(y₁ / 2) < w.im; linarith [show 0 ≤ w.im from hw])
    have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} :=
      hF_diff_open.mono (fun w hw => by change -(y₁ / 2) < w.im; linarith [show 0 < w.im from hw])
    have hF_bdd : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B := by
      intro w hw
      apply hB
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      linarith
    have hFp := holomorphic_halfPlane_poisson hF_cont hF_diff hF_bdd x hh
    have hF_int : Integrable (fun t : ℝ => (hpPoisson h t : ℂ) * F ((x + t : ℝ) : ℂ)) := by
      refine Integrable.mono' ((hpPoisson_integrable hh).mul_const B) ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        have hc1 : Continuous (fun t : ℝ => (hpPoisson h t : ℂ)) := by
          refine Complex.continuous_ofReal.comp ?_
          unfold hpPoisson
          refine continuous_const.div (continuous_const.mul ((continuous_pow 2).add continuous_const)) ?_
          intro t; positivity
        have hc2 : Continuous (fun t : ℝ => F ((x + t : ℝ) : ℂ)) :=
          hF_cont.comp_continuous (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))
            (fun t => by simp [Complex.ofReal_im])
        exact hc1.mul hc2
      · refine ae_of_all _ fun t => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpPoisson_nonneg hh t)]
        exact mul_le_mul_of_nonneg_left (hF_bdd _ (by simp [Complex.ofReal_im])) (hpPoisson_nonneg hh t)
    have hre := congrArg Complex.re hFp
    have hcomm := Complex.reCLM.integral_comp_comm hF_int
    change (F ((x : ℂ) + (h : ℂ) * Complex.I)).re =
      Complex.reCLM (∫ t : ℝ, (hpPoisson h t : ℂ) * F ((x + t : ℝ) : ℂ)) at hre
    rw [← hcomm] at hre
    have harg : ((x : ℂ) + (h : ℂ) * Complex.I) + (y₁ : ℂ) * Complex.I =
        (x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [F, harg] at hre
    convert hre using 1
    congr 1
    ext t
    simp [V, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hM_eq : ∀ y : ℝ, 0 < y →
      M y = Real.circleAverage (fun z => |(L z).re|) 0 (Real.exp (-2 * Real.pi * y)) := by
    intro y hy
    unfold M Real.circleAverage
    have h2pi : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun θ : ℝ => |(L (circleMap 0 (Real.exp (-2 * Real.pi * y)) θ)).re|)
      (a := 0) (b := 1) h2pi
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub ⊢
    rw [← hsub]
    congr 1
    ext x
    simp only [G, V, circleMap, zero_add]
    congr 3
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * hI2
  have hM_anti : ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ y₂ → M y₂ ≤ M y₁ := by
    intro y₁ y₂ hy₁ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    let h := y₂ - y₁
    have hh : 0 < h := sub_pos.mpr hlt
    have hy₂_eq : y₂ = y₁ + h := by dsimp [h]; ring
    obtain ⟨B, hB0, hB⟩ := hG_bdd y₁ hy₁
    have hV_cont : Continuous (fun p : ℝ × ℝ => |V (((p.1 + p.2 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)|) := by
      have hG_c : Continuous (fun p : ℝ × ℝ => G (((p.1 + p.2 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)) :=
        hG_diff.continuousOn.comp_continuous
          ((Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)).add continuous_const)
          (fun p => by
            change 0 < (((p.1 + p.2 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I).im
            simp [hy₁])
      exact (continuous_abs.comp Complex.continuous_re).comp hG_c
    have hpt_le : ∀ x : ℝ, |V ((x : ℂ) + (y₂ : ℂ) * Complex.I)| ≤
        ∫ t : ℝ, hpPoisson h t * |V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)| := by
      intro x
      rw [hy₂_eq, hV_poisson y₁ h hy₁ hh x]
      calc |∫ t : ℝ, hpPoisson h t * V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)|
          ≤ ∫ t : ℝ, |hpPoisson h t * V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)| :=
            abs_integral_le_integral_abs
        _ = ∫ t : ℝ, hpPoisson h t * |V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)| := by
            congr 1; ext t; rw [abs_mul, abs_of_nonneg (hpPoisson_nonneg hh t)]
    have hint_prod : Integrable
        (Function.uncurry fun x t : ℝ =>
          hpPoisson h t * |V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)|)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have hmaj : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (hpPoisson h p.2 * B))
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
          integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        exact Integrable.mul_prod h1 ((hpPoisson_integrable hh).mul_const B)
      refine hmaj.mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        have hpc : Continuous (fun p : ℝ × ℝ => hpPoisson h p.2) := by
          unfold hpPoisson
          refine continuous_const.div
            (continuous_const.mul ((continuous_snd.pow 2).add continuous_const)) ?_
          intro p; positivity
        exact hpc.mul hV_cont
      · refine ae_of_all _ fun p => ?_
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg
          (mul_nonneg (hpPoisson_nonneg hh p.2) (abs_nonneg _)), one_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hpPoisson_nonneg hh p.2)
        calc |V (((p.1 + p.2 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)|
            ≤ ‖G (((p.1 + p.2 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
          _ ≤ B := hB _ (by simp)
    have hM2_int : IntegrableOn (fun x : ℝ => |V ((x : ℂ) + (y₂ : ℂ) * Complex.I)|) (Ioc 0 1) := by
      refine Continuous.integrableOn_Ioc ?_
      have hG2 : Continuous (fun x : ℝ => G ((x : ℂ) + (y₂ : ℂ) * Complex.I)) :=
        hG_diff.continuousOn.comp_continuous
          (Complex.continuous_ofReal.add continuous_const)
          (fun x => by change 0 < ((x : ℂ) + (y₂ : ℂ) * Complex.I).im; simp; linarith)
      exact (continuous_abs.comp Complex.continuous_re).comp hG2
    calc M y₂
        = ∫ x in Ioc (0 : ℝ) 1, |V ((x : ℂ) + (y₂ : ℂ) * Complex.I)| := by
          dsimp only [M]; rw [intervalIntegral.integral_of_le zero_le_one]
      _ ≤ ∫ x in Ioc (0 : ℝ) 1,
            ∫ t : ℝ, hpPoisson h t * |V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)| := by
          refine integral_mono hM2_int hint_prod.integral_prod_left (fun x => hpt_le x)
      _ = ∫ t : ℝ, ∫ x in Ioc (0 : ℝ) 1,
            hpPoisson h t * |V (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)| :=
          MeasureTheory.integral_integral_swap hint_prod
      _ = ∫ t : ℝ, hpPoisson h t * M y₁ := by
          congr 1
          ext t
          rw [integral_const_mul]
          congr 1
          rw [← intervalIntegral.integral_of_le zero_le_one]
          have hper : Function.Periodic (fun x : ℝ => |V ((x : ℂ) + (y₁ : ℂ) * Complex.I)|) 1 := by
            intro x
            dsimp only
            have : (((x + 1 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I) =
                ((x : ℂ) + (y₁ : ℂ) * Complex.I) + 1 := by push_cast; ring
            rw [this, hV_per]
          have hsh := hper.intervalIntegral_add_eq t 0
          rw [zero_add] at hsh
          have hcomp := intervalIntegral.integral_comp_add_right
            (fun x : ℝ => |V ((x : ℂ) + (y₁ : ℂ) * Complex.I)|) t (a := (0 : ℝ)) (b := 1)
          rw [zero_add, add_comm 1 t] at hcomp
          exact hcomp.trans hsh
      _ = M y₁ := by
          rw [integral_mul_const, hpPoisson_integral_eq_one hh, one_mul]
  have hM_bdd : ∀ y : ℝ, 0 < y →
      M y ≤ 24 * (1 - Real.log (1 - Real.exp (-2 * Real.pi * y))) ^ 2 := by
    intro y hy
    rw [hM_eq y hy]
    exact hL_avg _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hM_tend : ∀ ε : ℝ, 0 < ε → Tendsto (fun y => y ^ ε * M y) (𝓝[>] 0) (𝓝 0) := by
    intro ε hε
    have hlog_lim : Tendsto (fun y : ℝ => y ^ (ε / 2) * (-Real.log y)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := isLittleO_log_rpow_atTop (half_pos hε)
      have h2 : Tendsto (fun u : ℝ => Real.log u / u ^ (ε / 2)) atTop (𝓝 0) := h1.tendsto_div_nhds_zero
      have h3 := h2.comp tendsto_inv_nhdsGT_zero
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : 0 < y := hy
      simp only [Function.comp_apply, Real.log_inv, Real.inv_rpow hy0.le, div_inv_eq_mul]
      ring
    have hconst_lim : Tendsto (fun y : ℝ => y ^ (ε / 2) * (1 - Real.log Real.pi)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ => y ^ (ε / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (half_pos hε).ne'] using
          ((Real.continuous_rpow_const (half_pos hε).le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      simpa using h0.mul_const (1 - Real.log Real.pi)
    have hsq_lim : Tendsto (fun y : ℝ => 24 * (y ^ (ε / 2) * (1 - Real.log Real.pi) +
        y ^ (ε / 2) * (-Real.log y)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hconst_lim.add hlog_lim).pow 2).const_mul 24
    refine squeeze_zero' ?_ ?_ hsq_lim
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : 0 < y := hy
      have hM_nn : 0 ≤ M y := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
      exact mul_nonneg (Real.rpow_nonneg hy0.le ε) hM_nn
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * Real.pi) by positivity)]
        with y hy hy_small
      have hy0 : 0 < y := hy
      have h2piy_le : 2 * Real.pi * y ≤ 1 := by
        have := hy_small.2.le
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have hexp_le : Real.exp (-2 * Real.pi * y) ≤ 1 / (1 + 2 * Real.pi * y) := by
        rw [show (-2 * Real.pi * y : ℝ) = -(2 * Real.pi * y) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * Real.pi * y)])
      have h1sub_ge : Real.pi * y ≤ 1 - Real.exp (-2 * Real.pi * y) := by
        have hden : (0 : ℝ) < 1 + 2 * Real.pi * y := by positivity
        have h1 : 1 - 1 / (1 + 2 * Real.pi * y) = (2 * Real.pi * y) / (1 + 2 * Real.pi * y) := by
          field_simp [hden.ne']; ring
        have h2 : Real.pi * y ≤ (2 * Real.pi * y) / (1 + 2 * Real.pi * y) := by
          rw [le_div_iff₀ hden]
          nlinarith [mul_pos Real.pi_pos hy0]
        linarith
      have hlog_le : 1 - Real.log (1 - Real.exp (-2 * Real.pi * y)) ≤
          (1 - Real.log Real.pi) + (-Real.log y) := by
        have hlg := Real.log_le_log (by positivity) h1sub_ge
        rw [Real.log_mul Real.pi_pos.ne' hy0.ne'] at hlg
        linarith
      have hlog_nn : 0 ≤ 1 - Real.log (1 - Real.exp (-2 * Real.pi * y)) := by
        have hlt1 : 1 - Real.exp (-2 * Real.pi * y) < 1 := by linarith [Real.exp_pos (-2 * Real.pi * y)]
        have hpos : 0 < 1 - Real.exp (-2 * Real.pi * y) := by linarith [mul_pos Real.pi_pos hy0]
        linarith [Real.log_nonpos hpos.le hlt1.le]
      have hM_le := hM_bdd y hy0
      have hrpow_sq : y ^ ε = (y ^ (ε / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
        congr 1; push_cast; ring
      calc y ^ ε * M y
          ≤ y ^ ε * (24 * (1 - Real.log (1 - Real.exp (-2 * Real.pi * y))) ^ 2) :=
            mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hy0.le ε)
        _ ≤ y ^ ε * (24 * ((1 - Real.log Real.pi) + (-Real.log y)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              (Real.rpow_nonneg hy0.le ε)
            exact pow_le_pow_left₀ hlog_nn hlog_le 2
        _ = 24 * (y ^ (ε / 2) * (1 - Real.log Real.pi) + y ^ (ε / 2) * (-Real.log y)) ^ 2 := by
            rw [hrpow_sq]; ring
  have hM_cont : ContinuousOn M (Ioi 0) := by
    intro y₀ hy₀
    have hy₀_pos : 0 < y₀ := hy₀
    let a := y₀ / 2
    have ha_pos : 0 < a := half_pos hy₀_pos
    obtain ⟨B, hB0, hB⟩ := hG_bdd a ha_pos
    have hc_at : ContinuousAt M y₀ := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (F := fun (y : ℝ) (x : ℝ) => |V ((x : ℂ) + (y : ℂ) * Complex.I)|)
        (x₀ := y₀) (bound := fun _ => B) (a := 0) (b := 1) (μ := volume) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioi_mem_nhds (show a < y₀ by dsimp [a]; linarith)] with y hy
        have hGy : Continuous (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) :=
          hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
            (fun x => by change 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im; simp [ha_pos.trans hy])
        exact ((continuous_abs.comp Complex.continuous_re).comp hGy).aestronglyMeasurable
      · filter_upwards [Ioi_mem_nhds (show a < y₀ by dsimp [a]; linarith)] with y hy
        refine ae_of_all _ fun x _ => ?_
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        calc |V ((x : ℂ) + (y : ℂ) * Complex.I)|
            ≤ ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
          _ ≤ B := hB _ (by simp [(mem_Ioi.mp hy).le])
      · refine ae_of_all _ fun x _ => ?_
        have hGx : ContinuousAt (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) y₀ := by
          have hcomp : ContinuousOn (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioi a) :=
            hG_diff.continuousOn.comp
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
              (fun y hy => by
                change 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im
                simp [ha_pos.trans hy])
          exact hcomp.continuousAt (isOpen_Ioi.mem_nhds (show a < y₀ by dsimp [a]; linarith))
        exact (continuous_abs.comp Complex.continuous_re).continuousAt.comp hGx
    exact hc_at.continuousWithinAt
  have hM_zero : ∀ y : ℝ, 0 < y → M y = 0 → ∀ z ∈ ball (0 : ℂ) 1, L z = 0 := by
    intro y hy hMy
    have hV_cont_x : Continuous (fun x : ℝ => |V ((x : ℂ) + (y : ℂ) * Complex.I)|) := by
      have hGx : Continuous (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) :=
        hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
          (fun x => by change 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im; simp [hy])
      exact (continuous_abs.comp Complex.continuous_re).comp hGx
    have hV_zero_Icc : ∀ x ∈ Icc (0 : ℝ) 1, |V ((x : ℂ) + (y : ℂ) * Complex.I)| = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < |V ((x : ℂ) + (y : ℂ) * Complex.I)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have hint_pos : 0 < M y :=
        intervalIntegral.integral_pos zero_lt_one hV_cont_x.continuousOn
          (fun t _ => abs_nonneg _) ⟨x, hx, hpos⟩
      linarith
    let r := Real.exp (-2 * Real.pi * y)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hre_sphere : ∀ z ∈ sphere (0 : ℂ) |r|, (L z).re = 0 := by
      intro z hz
      rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at hz
      let θ : ℝ := Complex.arg z
      have hz_eq : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← hz]
        exact (Complex.norm_mul_exp_arg_mul_I z).symm
      let x : ℝ := θ / (2 * Real.pi)
      have hfrac : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      have hV_eq : V (((Int.fract x : ℝ) : ℂ) + (y : ℂ) * Complex.I) = (L z).re := by
        simp only [V, G]
        congr 2
        rw [hz_eq]
        have hfx : ((Int.fract x : ℝ) : ℂ) = (x : ℂ) - ((⌊x⌋ : ℤ) : ℂ) := by
          rw [Int.fract]; push_cast; ring
        rw [hfx, sub_add_eq_add_sub, mul_sub, Complex.exp_sub]
        have hper_int : Complex.exp (2 * Real.pi * Complex.I * ((⌊x⌋ : ℤ) : ℂ)) = 1 := by
          rw [show (2 * Real.pi * Complex.I * ((⌊x⌋ : ℤ) : ℂ)) =
            ((⌊x⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
          exact Complex.exp_int_mul_two_pi_mul_I ⌊x⌋
        rw [hper_int, div_one, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        dsimp only [r, x]
        push_cast
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        field_simp [h2pi]
        linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * hI2
      exact abs_eq_zero.mp (hV_eq ▸ hV_zero_Icc _ hfrac)
    have hre_ball : ∀ w ∈ ball (0 : ℂ) r, (L w).re = 0 := by
      intro w hw
      have hL_dc : DiffContOnCl ℂ L (ball 0 |r|) := by
        have hsub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 := by
          rw [abs_of_pos hr0]; exact closedBall_subset_ball hr1
        exact ⟨hL.differentiableOn.mono (ball_subset_closedBall.trans hsub),
          hL.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
      have hpk := hL_dc.circleAverage_poissonKernel_smul (by rwa [abs_of_pos hr0])
      rw [abs_of_pos hr0] at hpk
      have hpk_re := congrArg Complex.re hpk
      have hci : CircleIntegrable (poissonKernel 0 w • L) 0 r := by
        have hcont_pk : ContinuousOn (poissonKernel 0 w) (sphere 0 r) := by
          refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
          intro z hz
          have hzw : z ≠ w := by
            intro h
            subst h
            rw [mem_sphere_zero_iff_norm] at hz
            exact (mem_ball_zero_iff.mp hw).ne hz
          simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw))
        have hcont_L : ContinuousOn L (sphere 0 r) :=
          hL.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr1))
        exact (hcont_pk.smul hcont_L).circleIntegrable hr0.le
      rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hci] at hpk_re
      rw [← hpk_re]
      exact Real.circleAverage_const_on_circle (a := 0) fun z hz => by
        simp [Function.comp_apply, Complex.reCLM_apply, hre_sphere z hz]
    have hderiv_zero : ∀ w ∈ ball (0 : ℂ) r, deriv L w = 0 := by
      intro w hw
      have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hw
      have hLd : HasFDerivAt L
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv L w)).restrictScalars ℝ) w :=
        (hL w hw1).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have h1 : HasFDerivAt (fun z => (L z).re)
          (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv L w)).restrictScalars ℝ)) w :=
        Complex.reCLM.hasFDerivAt.comp w hLd
      have h0 : HasFDerivAt (fun z => (L z).re) (0 : ℂ →L[ℝ] ℝ) w :=
        (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hre_ball)
      have heq := h1.unique h0
      have hre0 : (deriv L w).re = 0 := by
        have := congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) heq
        simpa using this
      have him0 : -(deriv L w).im = 0 := by
        have := congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) heq
        simpa [Complex.mul_re] using this
      exact Complex.ext (by simpa using hre0) (by simp; linarith)
    have hL_ball_zero : ∀ w ∈ ball (0 : ℂ) r, L w = 0 := by
      intro w hw
      have hconst := (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero
        (hL.differentiableOn.mono (ball_subset_ball hr1.le))
        (fun u hu => by
          rw [fderivWithin_of_isOpen isOpen_ball hu]
          have hd := (hL u (ball_subset_ball hr1.le hu)).differentiableAt.hasDerivAt
          rw [hderiv_zero u hu] at hd
          simp [hd.hasFDerivAt.fderiv])
        hw (mem_ball_self hr0)
      rw [hconst, hL0]
    have hL_ev : L =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with w hw
      exact hL_ball_zero w hw
    exact hL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hL_ev
  exact ⟨hG_per, hG_diff, hG_bdd, hV_poisson, hM_eq, hM_anti, hM_bdd, hM_tend, hM_cont, hM_zero⟩


private lemma hpPoisson_ratio_le {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (a u : ℝ) :
    hpPoisson h₁ (u - a) ≤
      (h₁ / h₂) * (2 + (2 * a ^ 2 + h₂ ^ 2) / h₁ ^ 2) * hpPoisson h₂ u := by
  unfold hpPoisson
  have hden1 : 0 < (u - a) ^ 2 + h₁ ^ 2 := by positivity
  have hden2 : 0 < u ^ 2 + h₂ ^ 2 := by positivity
  have hsq : u ^ 2 ≤ 2 * (u - a) ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (u - 2 * a)]
  have hnum : u ^ 2 + h₂ ^ 2 ≤ (2 + (2 * a ^ 2 + h₂ ^ 2) / h₁ ^ 2) * ((u - a) ^ 2 + h₁ ^ 2) := by
    have h1 : (2 + (2 * a ^ 2 + h₂ ^ 2) / h₁ ^ 2) * ((u - a) ^ 2 + h₁ ^ 2) =
        2 * (u - a) ^ 2 + 2 * h₁ ^ 2 + (2 * a ^ 2 + h₂ ^ 2) * ((u - a) ^ 2 / h₁ ^ 2) +
        (2 * a ^ 2 + h₂ ^ 2) := by
      field_simp [hh₁.ne']; ring
    rw [h1]
    have hnn1 : 0 ≤ 2 * h₁ ^ 2 := by positivity
    have hnn2 : 0 ≤ (2 * a ^ 2 + h₂ ^ 2) * ((u - a) ^ 2 / h₁ ^ 2) := by positivity
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)]
  have hrhs : (h₁ / h₂) * (2 + (2 * a ^ 2 + h₂ ^ 2) / h₁ ^ 2) * (h₂ / (Real.pi * (u ^ 2 + h₂ ^ 2))) *
      (Real.pi * ((u - a) ^ 2 + h₁ ^ 2)) =
      h₁ * ((2 + (2 * a ^ 2 + h₂ ^ 2) / h₁ ^ 2) * ((u - a) ^ 2 + h₁ ^ 2) / (u ^ 2 + h₂ ^ 2)) := by
    field_simp [hh₂.ne', hpi.ne', hden2.ne']
  rw [hrhs]
  have hge1 : 1 ≤ (2 + (2 * a ^ 2 + h₂ ^ 2) / h₁ ^ 2) * ((u - a) ^ 2 + h₁ ^ 2) / (u ^ 2 + h₂ ^ 2) :=
    (one_le_div hden2).mpr hnum
  nlinarith

private noncomputable def diskToUHP (ζ : ℂ) : ℂ :=
  Complex.I * ((1 + ζ) / (1 - ζ))

private noncomputable def uhpToDisk (z : ℂ) : ℂ :=
  (z - Complex.I) / (z + Complex.I)

private lemma diskToUHP_im {ζ : ℂ} (hζ : 1 - ζ ≠ 0) :
    (diskToUHP ζ).im = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
  have hns : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr hζ
  simp only [diskToUHP, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.div_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.sq_norm]
  simp only [Complex.normSq_apply] at hns ⊢
  field_simp [hns.ne']
  ring

private lemma diskToUHP_mem_uhp {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (diskToUHP ζ).im := by
  have h1ne : 1 - ζ ≠ 0 := by
    intro h0
    have : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hζ
    exact lt_irrefl _ hζ
  rw [diskToUHP_im h1ne]
  have h1 : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have h2 : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1ne)
  positivity

private lemma uhpToDisk_mem_ball {z : ℂ} (hz : 0 < z.im) : ‖uhpToDisk z‖ < 1 := by
  have hden : z + Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  rw [uhpToDisk, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hsq : ‖z - Complex.I‖ ^ 2 < ‖z + Complex.I‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  nlinarith [norm_nonneg (z - Complex.I), norm_nonneg (z + Complex.I)]

private lemma diskToUHP_uhpToDisk {z : ℂ} (hz : 0 < z.im) : diskToUHP (uhpToDisk z) = z := by
  have hden : z + Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h1sub : 1 - uhpToDisk z = 2 * Complex.I / (z + Complex.I) := by
    unfold uhpToDisk; field_simp [hden]; ring
  have h1add : 1 + uhpToDisk z = 2 * z / (z + Complex.I) := by
    unfold uhpToDisk; field_simp [hden]; ring
  unfold diskToUHP
  rw [h1add, h1sub]
  field_simp [hden, h2I]

private lemma diskToUHP_differentiableOn : DifferentiableOn ℂ diskToUHP (ball 0 1) := by
  refine (differentiableOn_const _).mul ?_
  refine ((differentiableOn_const 1).add differentiableOn_id).div
    ((differentiableOn_const 1).sub differentiableOn_id) ?_
  intro ζ hζ h0
  have : ζ = 1 := (sub_eq_zero.mp h0).symm
  rw [mem_ball_zero_iff, this, norm_one] at hζ
  exact lt_irrefl _ hζ

private lemma uhpToDisk_differentiableOn : DifferentiableOn ℂ uhpToDisk {z : ℂ | 0 < z.im} := by
  refine (differentiableOn_id.sub (differentiableOn_const _)).div
    (differentiableOn_id.add (differentiableOn_const _)) ?_
  intro z hz h0
  have := congrArg Complex.im h0
  simp at this
  linarith [show 0 < z.im from hz]

private lemma norm_cauchyPowerSeries_le {F : ℂ → ℂ} {R : NNReal} {B : ℝ}
    (hR : (0 : ℝ) < R)
    (hbdd : ∀ z ∈ sphere (0 : ℂ) R, ‖F z‖ ≤ B) (j : ℕ) :
    ‖cauchyPowerSeries F 0 R j (fun _ => 1)‖ ≤ B / (R : ℝ) ^ j := by
  rw [cauchyPowerSeries_apply]
  have h1 : ‖((2 * Real.pi * Complex.I)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [norm_smul, h1]
  have hci := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := (R : ℝ))
    (C := B / (R : ℝ) ^ (j + 1)) hR.le (f := fun z : ℂ => (1 / (z - 0)) ^ j • (z - 0)⁻¹ • F z) ?_
  · calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, R), (1 / (z - 0)) ^ j • (z - 0)⁻¹ • F z‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (R : ℝ) * (B / (R : ℝ) ^ (j + 1))) :=
          mul_le_mul_of_nonneg_left hci (by positivity)
      _ = B / (R : ℝ) ^ j := by
          have hRne : (R : ℝ) ≠ 0 := hR.ne'
          rw [pow_succ]
          field_simp [Real.pi_ne_zero, hRne]
  · intro z hz
    have hzn : ‖z‖ = (R : ℝ) := mem_sphere_zero_iff_norm.mp hz
    rw [sub_zero, one_div, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_inv, hzn]
    have hle : ‖F z‖ ≤ B := hbdd z hz
    calc ((R : ℝ)⁻¹) ^ j * ((R : ℝ)⁻¹ * ‖F z‖)
        ≤ ((R : ℝ)⁻¹) ^ j * ((R : ℝ)⁻¹ * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
      _ = B / (R : ℝ) ^ (j + 1) := by
          rw [pow_succ, inv_pow]; ring

/-- Helper 1: Scaled half-plane Poisson formula for `Re G`. -/
private lemma re_scale_poisson {G : ℂ → ℂ}
    (hV_poisson : ∀ y₁ h : ℝ, 0 < y₁ → 0 < h → ∀ x : ℝ,
      (G ((x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I)).re =
        ∫ t : ℝ, hpPoisson h t * (G (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)).re)
    (x₀ : ℝ) {y : ℝ} (hy : 0 < y) (a b s : ℝ) (hs : 0 < s) (hsb : s < b) :
    (G ((x₀ : ℂ) + (y : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I))).re =
      ∫ u : ℝ, hpPoisson (b - s) (u - a) *
        (G ((x₀ : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re := by
  have harg1 : (x₀ : ℂ) + (y : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((x₀ + y * a : ℝ) : ℂ) + (((y * s + y * (b - s) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg1, hV_poisson (y * s) (y * (b - s)) (mul_pos hy hs) (mul_pos hy (sub_pos.mpr hsb))
    (x₀ + y * a)]
  have hcomp := Measure.integral_comp_mul_left
    (fun t : ℝ => hpPoisson (y * (b - s)) t *
      (G (((x₀ + y * a + t : ℝ) : ℂ) + ((y * s : ℝ) : ℂ) * Complex.I)).re) y
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ => hpPoisson (b - s) u *
      (G ((x₀ : ℂ) + (y : ℂ) * (((u + a : ℝ) : ℂ) + (s : ℂ) * Complex.I))).re) a
  have hstep1 : ∫ t : ℝ, hpPoisson (y * (b - s)) t *
      (G (((x₀ + y * a + t : ℝ) : ℂ) + ((y * s : ℝ) : ℂ) * Complex.I)).re =
      ∫ u : ℝ, hpPoisson (b - s) u *
        (G ((x₀ : ℂ) + (y : ℂ) * (((u + a : ℝ) : ℂ) + (s : ℂ) * Complex.I))).re := by
    have hmul := congrArg (fun r => y * r) hcomp
    simp only [abs_inv, abs_of_pos hy, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul] at hmul
    rw [← hmul, ← integral_const_mul]
    congr 1; ext u
    have hpk : y * hpPoisson (y * (b - s)) (y * u) = hpPoisson (b - s) u := by
      unfold hpPoisson
      field_simp [hy.ne', Real.pi_ne_zero]
    have harg2 : (((x₀ + y * a + y * u : ℝ) : ℂ) + ((y * s : ℝ) : ℂ) * Complex.I) =
        (x₀ : ℂ) + (y : ℂ) * (((u + a : ℝ) : ℂ) + (s : ℂ) * Complex.I) := by
      push_cast; ring
    rw [← mul_assoc, hpk, harg2]
  rw [hstep1, ← hshift]
  congr 1; ext u
  simp only [sub_add_cancel]

/-- Helper 2: Fubini x-average of Poisson-smoothed `|Re G|` equals `M (s * y)`. -/
private lemma fubini_poisson_mean {G : ℂ → ℂ}
    (hG_per : ∀ τ : ℂ, G (τ + 1) = G τ)
    (hG_diff : DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im})
    (hG_bdd : ∀ y₀ : ℝ, 0 < y₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ‖ ≤ B)
    {y h s : ℝ} (hy : 0 < y) (hh : 0 < h) (hs : 0 < s) :
    (∫ x in Ioc (0 : ℝ) 1,
      ∫ u : ℝ, hpPoisson h u * |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|) =
    ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I)).re| := by
  obtain ⟨B, _, hB⟩ := hG_bdd (s * y) (mul_pos hs hy)
  have hV_cont : Continuous
      (fun p : ℝ × ℝ => |(G ((p.1 : ℂ) + (y : ℂ) * ((p.2 : ℂ) + (s : ℂ) * Complex.I))).re|) := by
    have hGc : Continuous (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (y : ℂ) * ((p.2 : ℂ) + (s : ℂ) * Complex.I))) :=
      hG_diff.continuousOn.comp_continuous
        ((Complex.continuous_ofReal.comp continuous_fst).add
          (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)))
        (fun p => by
          change 0 < ((p.1 : ℂ) + (y : ℂ) * ((p.2 : ℂ) + (s : ℂ) * Complex.I)).im
          simp [mul_pos hy hs])
    exact (continuous_abs.comp Complex.continuous_re).comp hGc
  have hint_prod : Integrable
      (Function.uncurry fun x u : ℝ =>
        hpPoisson h u * |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hmaj := Integrable.mul_prod h1 ((hpPoisson_integrable hh).mul_const B)
    refine hmaj.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hpc : Continuous (fun p : ℝ × ℝ => hpPoisson h p.2) := by
        unfold hpPoisson
        exact continuous_const.div
          (continuous_const.mul ((continuous_snd.pow 2).add continuous_const)) (fun p => by positivity)
      exact hpc.mul hV_cont
    · refine ae_of_all _ fun p => ?_
      rw [Function.uncurry_apply_pair,
        Real.norm_of_nonneg (mul_nonneg (hpPoisson_nonneg hh p.2) (abs_nonneg _)), one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hpPoisson_nonneg hh p.2)
      exact (Complex.abs_re_le_norm _).trans (hB _ (by simp [mul_comm s y]))
  rw [MeasureTheory.integral_integral_swap hint_prod]
  have hinner : ∀ u : ℝ,
      (∫ x in Ioc (0 : ℝ) 1,
        hpPoisson h u * |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|) =
      hpPoisson h u * ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I)).re| := by
    intro u
    rw [integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hper : Function.Periodic
        (fun x : ℝ => |(G ((x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I)).re|) 1 := by
      intro x
      dsimp only
      have : (((x + 1 : ℝ) : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I) =
          ((x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I) + 1 := by push_cast; ring
      rw [this, hG_per]
    have hsh := hper.intervalIntegral_add_eq (y * u) 0
    rw [zero_add] at hsh
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => |(G ((x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I)).re|) (y * u) (a := (0 : ℝ)) (b := 1)
    rw [zero_add, add_comm 1 (y * u)] at hcomp
    have heq_f : (fun x : ℝ => |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|) =
        (fun x : ℝ => |(G (((x + y * u : ℝ) : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I)).re|) := by
      ext x; congr 3; push_cast; ring
    rw [heq_f]
    exact hcomp.trans hsh
  simp_rw [hinner]
  rw [integral_mul_const, hpPoisson_integral_eq_one hh, one_mul]

/-- Helper 3: Power-series compactness on the unit disk (`Fn n 0 = 0`, locally uniformly bounded). -/
private lemma disk_power_series_compactness {Fn : ℕ → ℂ → ℂ}
    (hFn_diff : ∀ n : ℕ, DifferentiableOn ℂ (Fn n) (ball 0 1))
    (hFn_zero : ∀ n : ℕ, Fn n 0 = 0)
    (hFn_bdd : ∀ r : ℝ, 0 < r → r < 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ ζ ∈ closedBall (0 : ℂ) r,
      ‖Fn n ζ‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (F : ℂ → ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ F (ball 0 1) ∧
      F 0 = 0 ∧
      ∀ ζ₀ : ℂ, ‖ζ₀‖ < 1 → ∀ ζ : ℕ → ℂ, Tendsto ζ atTop (𝓝 ζ₀) →
        Tendsto (fun k => Fn (φ k) (ζ k)) atTop (𝓝 (F ζ₀)) := by
  let R₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hR₀_pos : (0 : ℝ) < R₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hR₀_lt1 : (R₀ : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  let c : ℕ → ℕ → ℂ := fun n j => cauchyPowerSeries (Fn n) 0 R₀ j (fun _ => 1)
  have hps_eq : ∀ (n : ℕ) (R : NNReal), (0 : ℝ) < R → (R : ℝ) < 1 →
      cauchyPowerSeries (Fn n) 0 R = cauchyPowerSeries (Fn n) 0 R₀ := by
    intro n R hR0 hR1
    have hdR : DifferentiableOn ℂ (Fn n) (closedBall 0 R) :=
      (hFn_diff n).mono (closedBall_subset_ball hR1)
    have hd0 : DifferentiableOn ℂ (Fn n) (closedBall 0 R₀) :=
      (hFn_diff n).mono (closedBall_subset_ball hR₀_lt1)
    exact (hdR.hasFPowerSeriesOnBall hR0).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hd0.hasFPowerSeriesOnBall hR₀_pos).hasFPowerSeriesAt
  have hc_bound : ∀ r : ℝ, 0 < r → r < 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ n j : ℕ, ‖c n j‖ ≤ B / r ^ j := by
    intro r hr0 hr1
    obtain ⟨B, hB0, hB⟩ := hFn_bdd r hr0 hr1
    refine ⟨B, hB0, fun n j => ?_⟩
    let R : NNReal := ⟨r, hr0.le⟩
    have heq : c n j = cauchyPowerSeries (Fn n) 0 R j (fun _ => 1) := by
      simp [c, hps_eq n R hr0 hr1]
    rw [heq]
    exact norm_cauchyPowerSeries_le (R := R) hr0
      (fun z hz => hB n z (sphere_subset_closedBall hz)) j
  have hFn_hasSum : ∀ (n : ℕ) (ζ : ℂ), ‖ζ‖ < 1 → HasSum (fun j => c n j * ζ ^ j) (Fn n ζ) := by
    intro n ζ hζ
    let R : NNReal := ⟨(‖ζ‖ + 1) / 2, by positivity⟩
    have hR0 : (0 : ℝ) < R := by change 0 < (‖ζ‖ + 1) / 2; linarith [norm_nonneg ζ]
    have hR1 : (R : ℝ) < 1 := by change (‖ζ‖ + 1) / 2 < 1; linarith
    have hζR : ‖ζ‖ < (R : ℝ) := by change ‖ζ‖ < (‖ζ‖ + 1) / 2; linarith
    have hps := ((hFn_diff n).mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0
    have hmem : ζ ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]; exact_mod_cast hζR
    have hhs := hps.hasSum (by simpa using hmem)
    rw [zero_add] at hhs
    refine hhs.congr_fun fun j => ?_
    have heq : cauchyPowerSeries (Fn n) 0 R j (fun _ => 1) = c n j := by
      simp [c, hps_eq n R hR0 hR1]
    have hsm := (cauchyPowerSeries (Fn n) 0 R j).map_smul_univ (fun _ => ζ) (fun _ => (1 : ℂ))
    simpa [heq, smul_eq_mul, mul_comm] using hsm.symm
  obtain ⟨B₀, _, hB₀⟩ := hc_bound (1 / 2) (by norm_num) (by norm_num)
  let K : ℕ → Set ℂ := fun j => closedBall (0 : ℂ) (B₀ / (1 / 2 : ℝ) ^ j)
  have : ∀ j : ℕ, CompactSpace (K j) :=
    fun j => isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let seq : ℕ → (∀ j : ℕ, K j) := fun n j => ⟨c n j, mem_closedBall_zero_iff.mpr (hB₀ n j)⟩
  obtain ⟨clim_sub, φ, hφ_mono, hφ_tend⟩ := CompactSpace.tendsto_subseq seq
  let clim : ℕ → ℂ := fun j => (clim_sub j).1
  have hc_tend : ∀ j : ℕ, Tendsto (fun k => c (φ k) j) atTop (𝓝 (clim j)) := by
    intro j
    exact continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_tend) j)
  have hclim_bd : ∀ r : ℝ, 0 < r → r < 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, ‖clim j‖ ≤ B / r ^ j := by
    intro r hr0 hr1
    obtain ⟨B, hB0, hB⟩ := hc_bound r hr0 hr1
    exact ⟨B, hB0, fun j => le_of_tendsto (tendsto_norm.comp (hc_tend j))
      (Eventually.of_forall fun k => hB (φ k) j)⟩
  let F : ℂ → ℂ := fun ζ => ∑' j : ℕ, clim j * ζ ^ j
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    let r := (‖ζ‖ + 1) / 2
    let R := (r + 1) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg ζ]
    have hR0 : 0 < R := by dsimp [R]; linarith
    have hrR : r < R := by dsimp [R, r]; linarith
    have hR1 : R < 1 := by dsimp [R, r]; linarith
    obtain ⟨B, hB0, hB⟩ := hclim_bd R hR0 hR1
    have hsum : Summable (fun j : ℕ => B * (r / R) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR0).mpr hrR)).mul_left B
    have hdiff_r : DifferentiableOn ℂ F (ball 0 r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun j => ((differentiable_const _).mul (differentiable_pow j)).differentiableOn)
        isOpen_ball ?_
      intro j w hw
      rw [norm_mul, norm_pow]
      calc ‖clim j‖ * ‖w‖ ^ j
          ≤ (B / R ^ j) * r ^ j :=
            mul_le_mul (hB j) (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le j)
              (pow_nonneg (norm_nonneg _) j) (by positivity)
        _ = B * (r / R) ^ j := by rw [div_pow r R j, div_mul_eq_mul_div, mul_div_assoc]
    exact (hdiff_r.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (by dsimp [r]; linarith)))).differentiableWithinAt
  have hF_zero : F 0 = 0 := by
    have hc0 : ∀ n, c n 0 = 0 := by
      intro n
      have hs := hFn_hasSum n 0 (by simp)
      rw [hFn_zero n] at hs
      have hs' : HasSum (fun j : ℕ => c n j * (0 : ℂ) ^ j) (c n 0) := by
        simpa using hasSum_single (0 : ℕ) (f := fun j : ℕ => c n j * (0 : ℂ) ^ j)
          (fun j hj => by simp [zero_pow hj])
      exact hs'.unique hs
    have hclim0 : clim 0 = 0 :=
      tendsto_nhds_unique (hc_tend 0) (tendsto_const_nhds.congr fun k => (hc0 (φ k)).symm)
    dsimp only [F]
    rw [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj])]
    simp [hclim0]
  refine ⟨φ, F, hφ_mono, hF_diff, hF_zero, fun ζ₀ hζ₀ ζ hζ_tend => ?_⟩
  let r := (‖ζ₀‖ + 1) / 2
  let R := (r + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg ζ₀]
  have hζ₀r : ‖ζ₀‖ < r := by dsimp [r]; linarith
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R, r]; linarith
  have hR1 : R < 1 := by dsimp [R, r]; linarith
  obtain ⟨B, hB0, hB⟩ := hc_bound R hR0 hR1
  have hsum_bd : Summable (fun j : ℕ => (2 * B) * (r / R) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hR0).mpr hrR)).mul_left (2 * B)
  have hev_r : ∀ᶠ k in atTop, ‖ζ k‖ < r :=
    (tendsto_norm.comp hζ_tend).eventually (gt_mem_nhds hζ₀r)
  have hev_eq : (fun k => Fn (φ k) (ζ k)) =ᶠ[atTop] (fun k => ∑' j : ℕ, c (φ k) j * (ζ k) ^ j) := by
    filter_upwards [hev_r] with k hk
    exact (hFn_hasSum (φ k) (ζ k) (hk.trans (hrR.trans hR1))).tsum_eq.symm
  refine Tendsto.congr' hev_eq.symm ?_
  refine tendsto_tsum_of_dominated_convergence (bound := fun j => (2 * B) * (r / R) ^ j) hsum_bd ?_ ?_
  · intro j; exact (hc_tend j).mul (hζ_tend.pow j)
  · filter_upwards [hev_r] with k hk j
    rw [norm_mul, norm_pow]
    calc ‖c (φ k) j‖ * ‖ζ k‖ ^ j
        ≤ (B / R ^ j) * r ^ j :=
          mul_le_mul (hB (φ k) j) (pow_le_pow_left₀ (norm_nonneg _) hk.le j)
            (pow_nonneg (norm_nonneg _) j) (by positivity)
      _ = B * (r / R) ^ j := by rw [div_pow r R j, div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ (2 * B) * (r / R) ^ j := by
          have : 0 ≤ B * (r / R) ^ j := by positivity
          linarith

/-- Helper 4: Choose maximizing scales `y_n` and basepoints `x_n`. -/
private lemma part2_choose_scales {G : ℂ → ℂ}
    (hG_per : ∀ τ : ℂ, G (τ + 1) = G τ)
    (hG_diff : DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im})
    (hG_bdd : ∀ y₀ : ℝ, 0 < y₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ‖ ≤ B)
    (hV_poisson : ∀ y₁ h : ℝ, 0 < y₁ → 0 < h → ∀ x : ℝ,
      (G ((x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I)).re =
        ∫ t : ℝ, hpPoisson h t * (G (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)).re)
    (hM_anti : ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ y₂ →
      (∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y₂ : ℂ) * Complex.I)).re|) ≤
      (∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y₁ : ℂ) * Complex.I)).re|))
    (hM_tend : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun y : ℝ => y ^ ε * ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|)
        (𝓝[>] 0) (𝓝 0))
    (hM_cont : ContinuousOn
      (fun y : ℝ => ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|) (Ioi 0))
    (hM_pos : ∀ y : ℝ, 0 < y →
      0 < ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|) :
    ∃ (xn yn : ℕ → ℝ),
      (∀ n : ℕ, 0 < yn n ∧ yn n ≤ 1 / ((n : ℝ) + 2)) ∧
      (∀ n : ℕ, (G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re ≠ 0) ∧
      (∀ n : ℕ,
        ((∫ u : ℝ, hpPoisson (1 - 1 / ((n : ℝ) + 2)) u *
            |(G ((xn n : ℂ) + (yn n : ℂ) * ((u : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I))).re|) -
          |(G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re|) ≤
          (12 / ((n : ℝ) + 2)) * |(G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re|) ∧
      (∀ n j : ℕ,
        ∫ u : ℝ, hpPoisson 1 u *
            |(G ((xn n : ℂ) + (yn n : ℂ) * ((u : ℂ) + (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : ℂ) * Complex.I))).re| ≤
          12 * (4 : ℝ) ^ (j + 1) * |(G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re|) ∧
      (∀ n : ℕ,
        |(G ((xn n : ℂ) + (yn n : ℂ) * (2 * Complex.I))).re| ≤
          (3 / 2) * |(G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re|) := by
  let M : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|
  have hexists_y : ∀ n : ℕ, ∃ y : ℝ, 0 < y ∧ y ≤ 1 / ((n : ℝ) + 2) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 → M (s * y) ≤ s ^ (-(1 / ((n : ℝ) + 2) ^ 2)) * M y := by
    intro n
    let k : ℝ := (n : ℝ) + 2
    have hk_pos : 0 < k := by dsimp [k]; positivity
    let ε : ℝ := 1 / k ^ 2
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    let f : ℝ → ℝ := fun y => if 0 < y then y ^ ε * M y else 0
    have hf_cont : ContinuousOn f (Icc 0 (1 / k)) := by
      intro y hy
      by_cases hy0 : y = 0
      · subst hy0
        have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
          refine (hM_tend ε hε_pos).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp [f, M, show 0 < t from ht]
        have hsub : Icc (0 : ℝ) (1 / k) ⊆ {0} ∪ Ioi 0 := fun t ht => by
          rcases eq_or_lt_of_le ht.1 with rfl | hlt
          · left; rfl
          · right; exact hlt
        refine ContinuousWithinAt.mono ?_ hsub
        rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
        simp only [f, lt_irrefl, ↓reduceIte]
        refine ⟨?_, ht⟩
        rw [nhdsWithin_singleton, tendsto_pure_left]
        intro s hs
        simpa [f] using mem_of_mem_nhds hs
      · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        have hcont_at : ContinuousAt f y := by
          have hc1 : ContinuousAt (fun t : ℝ => t ^ ε * M t) y :=
            ((Real.continuous_rpow_const hε_pos.le).continuousAt).mul
              (hM_cont.continuousAt (isOpen_Ioi.mem_nhds hy_pos))
          refine hc1.congr ?_
          filter_upwards [Ioi_mem_nhds hy_pos] with t ht
          simp [f, show 0 < t from ht]
        exact hcont_at.continuousWithinAt
    have hne : (Icc (0 : ℝ) (1 / k)).Nonempty := ⟨0, le_rfl, by positivity⟩
    obtain ⟨y, hy_mem, hy_max⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont
    have hy_pos : 0 < y := by
      by_contra hle
      have hy0 : y = 0 := le_antisymm (not_lt.mp hle) hy_mem.1
      have hle_max : f (1 / k) ≤ f y := hy_max ⟨by positivity, le_rfl⟩
      have hf0 : f y = 0 := by simp [f, hy0]
      have hf1k : 0 < f (1 / k) := by
        simp only [f, if_pos (show 0 < 1 / k by positivity)]
        exact mul_pos (Real.rpow_pos_of_pos (by positivity) ε) (hM_pos _ (by positivity))
      linarith
    refine ⟨y, hy_pos, hy_mem.2, fun s hs0 hs1 => ?_⟩
    have hsy_mem : s * y ∈ Icc (0 : ℝ) (1 / k) :=
      ⟨by positivity, (mul_le_of_le_one_left hy_pos.le hs1).trans hy_mem.2⟩
    have hle_max : f (s * y) ≤ f y := hy_max hsy_mem
    have hsy_pos : 0 < s * y := mul_pos hs0 hy_pos
    simp only [f, if_pos hsy_pos, if_pos hy_pos] at hle_max
    rw [Real.mul_rpow hs0.le hy_pos.le] at hle_max
    have h1 : s ^ ε * M (s * y) ≤ M y :=
      le_of_mul_le_mul_left (by linarith) (Real.rpow_pos_of_pos hy_pos ε)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs0.le (-ε))
    rw [← mul_assoc, ← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero, one_mul] at h2
    exact h2
  choose yn hyn_pos hyn_le hyn_max using hexists_y
  have hexists_x : ∀ n : ℕ, ∃ x : ℝ,
      (G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re ≠ 0 ∧
      ((∫ u : ℝ, hpPoisson (1 - 1 / ((n : ℝ) + 2)) u *
          |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I))).re|) -
        |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re|) ≤
        (12 / ((n : ℝ) + 2)) * |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| ∧
      (∀ j : ℕ, ∫ u : ℝ, hpPoisson 1 u *
          |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : ℂ) * Complex.I))).re| ≤
        12 * (4 : ℝ) ^ (j + 1) * |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re|) ∧
      |(G ((x : ℂ) + (yn n : ℂ) * (2 * Complex.I))).re| ≤
        (3 / 2) * |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| := by
    intro n
    let k : ℝ := (n : ℝ) + 2
    have hk_ge2 : 2 ≤ k := by dsimp [k]; linarith
    have hk_pos : 0 < k := by linarith
    let sn : ℝ := 1 / k
    have hsn_pos : 0 < sn := by dsimp [sn]; positivity
    have hsn_le_half : sn ≤ 1 / 2 := by
      dsimp [sn]; rw [div_le_div_iff₀ hk_pos two_pos]; linarith
    have h1sub_sn : 0 < 1 - sn := by linarith
    have hM_sn : M (sn * yn n) - M (yn n) ≤ (2 / k) * M (yn n) := by
      have h1 := hyn_max n sn hsn_pos (by linarith)
      have hpow : sn ^ (-(1 / k ^ 2)) ≤ 1 + 2 / k := by
        have hsn_inv : sn ^ (-(1 / k ^ 2)) = Real.exp (Real.log k / k ^ 2) := by
          rw [Real.rpow_def_of_pos hsn_pos]
          congr 1; simp only [sn, one_div, Real.log_inv]; ring
        rw [hsn_inv]
        have hu_nn : 0 ≤ Real.log k / k ^ 2 :=
          div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg k)
        have hu_le : Real.log k / k ^ 2 ≤ 1 / k := by
          have hlk : Real.log k ≤ k := by linarith [Real.log_le_sub_one_of_pos hk_pos]
          rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]; nlinarith
        have hu_half : Real.log k / k ^ 2 ≤ 1 / 2 := hu_le.trans (by
          rw [div_le_div_iff₀ hk_pos two_pos]; linarith)
        have hpos : 0 < 1 - Real.log k / k ^ 2 := by linarith
        have hexp_le : Real.exp (Real.log k / k ^ 2) ≤ 1 / (1 - Real.log k / k ^ 2) := by
          rw [le_div_iff₀ hpos]
          have h2 := Real.add_one_le_exp (-(Real.log k / k ^ 2))
          have h3 : 1 - Real.log k / k ^ 2 ≤ Real.exp (-(Real.log k / k ^ 2)) := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (Real.log k / k ^ 2)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
          exact h4
        have hfrac : 1 / (1 - Real.log k / k ^ 2) ≤ 1 + 2 * (Real.log k / k ^ 2) := by
          rw [div_le_iff₀ hpos]; nlinarith
        have h2k : 2 * (1 / k) = 2 / k := by ring
        linarith
      have hM_nn : 0 ≤ M (yn n) := (hM_pos (yn n) (hyn_pos n)).le
      have h1' : M (sn * yn n) ≤ (1 + 2 / k) * M (yn n) :=
        h1.trans (mul_le_mul_of_nonneg_right hpow hM_nn)
      linarith
    let A : ℝ → ℝ := fun x =>
      (∫ u : ℝ, hpPoisson (1 - sn) u *
        |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re|) -
      |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re|
    have hA_nn : ∀ x : ℝ, 0 ≤ A x := by
      intro x
      dsimp only [A]
      have hp := re_scale_poisson hV_poisson x (hyn_pos n) 0 1 sn hsn_pos (by linarith)
      simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, sub_zero] at hp
      have habs : |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| ≤
          ∫ u : ℝ, hpPoisson (1 - sn) u *
            |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re| := by
        rw [hp]
        calc |∫ u : ℝ, hpPoisson (1 - sn) u *
                (G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re|
            ≤ ∫ u : ℝ, |hpPoisson (1 - sn) u *
                (G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re| :=
              abs_integral_le_integral_abs
          _ = ∫ u : ℝ, hpPoisson (1 - sn) u *
                |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re| := by
              congr 1; ext u; rw [abs_mul, abs_of_nonneg (hpPoisson_nonneg h1sub_sn u)]
      linarith
    let J : ℕ → ℝ → ℝ := fun j x =>
      (1 / 4 : ℝ) ^ (j + 1) *
        ∫ u : ℝ, hpPoisson 1 u *
          |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : ℂ) * Complex.I))).re|
    have hJ_nn : ∀ j x, 0 ≤ J j x := fun j x =>
      mul_nonneg (by positivity)
        (integral_nonneg fun u => mul_nonneg (hpPoisson_nonneg one_pos u) (abs_nonneg _))
    let T3 : ℝ → ℝ := fun x => |(G ((x : ℂ) + (yn n : ℂ) * (2 * Complex.I))).re|
    have hcont_int : ∀ (h s : ℝ) (hh : 0 < h) (hs : 0 < s),
        Continuous (fun x : ℝ =>
          ∫ u : ℝ, hpPoisson h u * |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|) := by
      intro h s hh hs
      obtain ⟨B, _, hB⟩ := hG_bdd (s * yn n) (mul_pos hs (hyn_pos n))
      refine continuous_of_dominated (bound := fun u => hpPoisson h u * B) ?_ ?_
        ((hpPoisson_integrable hh).mul_const B) ?_
      · intro x
        refine Continuous.aestronglyMeasurable ?_
        have hpc : Continuous (hpPoisson h) := by
          unfold hpPoisson
          exact continuous_const.div (continuous_const.mul ((continuous_pow 2).add continuous_const))
            (fun u => by positivity)
        have hGc : Continuous (fun u : ℝ => G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))) :=
          hG_diff.continuousOn.comp_continuous
            (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))
            (fun u => by change 0 < ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I)).im; simp [mul_pos (hyn_pos n) hs])
        exact hpc.mul ((continuous_abs.comp Complex.continuous_re).comp hGc)
      · intro x
        refine ae_of_all _ fun u => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (hpPoisson_nonneg hh u) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans (hB _ (by simp [mul_comm s (yn n)]))) (hpPoisson_nonneg hh u)
      · refine ae_of_all _ fun u => ?_
        have hGx : Continuous (fun x : ℝ => G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))) :=
          hG_diff.continuousOn.comp_continuous
            (Complex.continuous_ofReal.add continuous_const)
            (fun x => by change 0 < ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I)).im; simp [mul_pos (hyn_pos n) hs])
        exact continuous_const.mul ((continuous_abs.comp Complex.continuous_re).comp hGx)
    have hV_cont_line : ∀ (y' : ℝ) (hy' : 0 < y'),
        Continuous (fun x : ℝ => |(G ((x : ℂ) + (y' : ℂ) * Complex.I)).re|) := by
      intro y' hy'
      have hGx : Continuous (fun x : ℝ => G ((x : ℂ) + (y' : ℂ) * Complex.I)) :=
        hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
          (fun x => by change 0 < ((x : ℂ) + (y' : ℂ) * Complex.I).im; simp [hy'])
      exact (continuous_abs.comp Complex.continuous_re).comp hGx
    have hA_cont : Continuous A := (hcont_int (1 - sn) sn h1sub_sn hsn_pos).sub (hV_cont_line (yn n) (hyn_pos n))
    have hJ_cont : ∀ j : ℕ, Continuous (J j) := fun j =>
      continuous_const.mul (hcont_int 1 ((1 / 2 : ℝ) ^ (j + 1)) one_pos (by positivity))
    have hT3_cont : Continuous T3 := by
      have heq : T3 = fun x : ℝ => |(G ((x : ℂ) + ((2 * yn n : ℝ) : ℂ) * Complex.I)).re| := by
        ext x; dsimp [T3]; congr 3; push_cast; ring
      rw [heq]; exact hV_cont_line (2 * yn n) (by linarith [hyn_pos n])
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let L_enn : ℝ → ENNReal := fun x =>
      ENNReal.ofReal ((k / 12) * A x) +
      ENNReal.ofReal (1 / 12) * (∑' j : ℕ, ENNReal.ofReal (J j x)) +
      ENNReal.ofReal ((2 / 3) * T3 x)
    have hlint_A : ∫⁻ x, ENNReal.ofReal ((k / 12) * A x) ∂μ ≤
        ENNReal.ofReal ((1 / 6) * M (yn n)) := by
      have hint : Integrable (fun x => (k / 12) * A x) μ :=
        (continuous_const.mul hA_cont).integrableOn_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x => mul_nonneg (by positivity) (hA_nn x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      have hIA : ∫ x, A x ∂μ = M (sn * yn n) - M (yn n) := by
        have hi1 : Integrable (fun x : ℝ => ∫ u : ℝ, hpPoisson (1 - sn) u *
            |(G ((x : ℂ) + (yn n : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re|) μ :=
          (hcont_int (1 - sn) sn h1sub_sn hsn_pos).integrableOn_Ioc
        have hi2 : Integrable (fun x : ℝ => |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re|) μ :=
          (hV_cont_line (yn n) (hyn_pos n)).integrableOn_Ioc
        dsimp only [A]
        rw [integral_sub hi1 hi2, fubini_poisson_mean hG_per hG_diff hG_bdd (hyn_pos n) h1sub_sn hsn_pos]
        congr 1
        dsimp only [M, μ]
        rw [intervalIntegral.integral_of_le zero_le_one]
      rw [hIA]
      have h1 : (k / 12) * (M (sn * yn n) - M (yn n)) ≤ (k / 12) * ((2 / k) * M (yn n)) :=
        mul_le_mul_of_nonneg_left hM_sn (by positivity)
      have h2 : (k / 12) * ((2 / k) * M (yn n)) = (1 / 6) * M (yn n) := by
        field_simp [hk_pos.ne']; ring
      linarith
    have hlint_J : ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (J j x)) ∂μ ≤ ENNReal.ofReal (M (yn n)) := by
      rw [lintegral_tsum (f := fun j x => ENNReal.ofReal (J j x))
        (fun j => (ENNReal.continuous_ofReal.comp (hJ_cont j)).measurable.aemeasurable)]
      have hterm : ∀ j : ℕ, ∫⁻ x, ENNReal.ofReal (J j x) ∂μ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1) * M (yn n)) := by
        intro j
        have hint : Integrable (J j) μ := (hJ_cont j).integrableOn_Ioc
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => hJ_nn j x)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [J]
        rw [integral_const_mul,
          fubini_poisson_mean hG_per hG_diff hG_bdd (hyn_pos n) one_pos (by positivity)]
        have hs_le : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have hMj := hyn_max n ((1 / 2 : ℝ) ^ (j + 1)) (by positivity) hs_le
        have hpow_le : ((1 / 2 : ℝ) ^ (j + 1)) ^ (-(1 / k ^ 2)) ≤ (2 : ℝ) ^ (j + 1) := by
          have hinv : ((1 / 2 : ℝ) ^ (j + 1)) ^ (-(1 / k ^ 2)) =
              ((2 : ℝ) ^ (j + 1)) ^ (1 / k ^ 2) := by
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← inv_pow,
              one_div, inv_inv]
          rw [hinv]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
          have he_le1 : 1 / k ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos hk_pos)]; nlinarith
          calc ((2 : ℝ) ^ (j + 1)) ^ (1 / k ^ 2)
              ≤ ((2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 he_le1
            _ = (2 : ℝ) ^ (j + 1) := Real.rpow_one _
        have hM_nn : 0 ≤ M (yn n) := (hM_pos (yn n) (hyn_pos n)).le
        calc (1 / 4 : ℝ) ^ (j + 1) * M ((1 / 2 : ℝ) ^ (j + 1) * yn n)
            ≤ (1 / 4 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 1) * M (yn n)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hMj.trans (mul_le_mul_of_nonneg_right hpow_le hM_nn)
          _ = (1 / 2 : ℝ) ^ (j + 1) * M (yn n) := by
              rw [← mul_assoc, ← mul_pow]; congr 2; norm_num
      have hgeom : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * M (yn n)) (M (yn n)) := by
        have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
        have h1 : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
        rw [h1] at h0
        have h2 := h0.mul_right (M (yn n))
        rw [one_mul] at h2
        exact h2.congr_fun fun j => by rw [pow_succ']
      calc ∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (J j x) ∂μ
          ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1) * M (yn n)) :=
            ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * M (yn n)) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun j => mul_nonneg (by positivity) (hM_pos _ (hyn_pos n)).le) hgeom.summable).symm
        _ = ENNReal.ofReal (M (yn n)) := by rw [hgeom.tsum_eq]
    have hlint_T3 : ∫⁻ x, ENNReal.ofReal ((2 / 3) * T3 x) ∂μ ≤
        ENNReal.ofReal ((2 / 3) * M (yn n)) := by
      have hint : Integrable (fun x => (2 / 3) * T3 x) μ :=
        (continuous_const.mul hT3_cont).integrableOn_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x => mul_nonneg (by positivity) (abs_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul]
      have hIT3 : ∫ x, T3 x ∂μ = M (2 * yn n) := by
        dsimp only [T3, M, μ]
        rw [intervalIntegral.integral_of_le zero_le_one]
        congr 1; ext x; congr 3; push_cast; ring
      rw [hIT3]
      exact mul_le_mul_of_nonneg_left (hM_anti (yn n) (2 * yn n) (hyn_pos n) (by linarith [hyn_pos n]))
        (by positivity)
    have hlint_L : ∫⁻ x, L_enn x ∂μ ≤ ENNReal.ofReal ((11 / 12) * M (yn n)) := by
      have hm1 : AEMeasurable (fun x => ENNReal.ofReal ((k / 12) * A x)) μ :=
        (ENNReal.continuous_ofReal.comp (continuous_const.mul hA_cont)).measurable.aemeasurable
      have hm2 : AEMeasurable (fun x => ENNReal.ofReal (1 / 12) * ∑' j : ℕ, ENNReal.ofReal (J j x)) μ :=
        (AEMeasurable.tsum fun j =>
          (ENNReal.continuous_ofReal.comp (hJ_cont j)).measurable.aemeasurable).const_mul _
      have hm12 : AEMeasurable (fun x => ENNReal.ofReal ((k / 12) * A x) +
          ENNReal.ofReal (1 / 12) * ∑' j : ℕ, ENNReal.ofReal (J j x)) μ := hm1.add hm2
      have hadd1 := lintegral_add_left' hm12 (fun x => ENNReal.ofReal ((2 / 3) * T3 x))
      have hadd2 := lintegral_add_left' hm1 (fun x => ENNReal.ofReal (1 / 12) * ∑' j : ℕ, ENNReal.ofReal (J j x))
      have hmul2 := lintegral_const_mul' (μ := μ) (ENNReal.ofReal (1 / 12))
        (fun x => ∑' j : ℕ, ENNReal.ofReal (J j x)) (by simp)
      have hL_eq : ∫⁻ x, L_enn x ∂μ =
          (∫⁻ x, ENNReal.ofReal ((k / 12) * A x) ∂μ) +
          ENNReal.ofReal (1 / 12) * (∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (J j x) ∂μ) +
          (∫⁻ x, ENNReal.ofReal ((2 / 3) * T3 x) ∂μ) := by
        dsimp only [L_enn]
        rw [hadd1, hadd2, hmul2]
      rw [hL_eq]
      calc (∫⁻ x, ENNReal.ofReal ((k / 12) * A x) ∂μ) +
            ENNReal.ofReal (1 / 12) * (∫⁻ x, ∑' j : ℕ, ENNReal.ofReal (J j x) ∂μ) +
            (∫⁻ x, ENNReal.ofReal ((2 / 3) * T3 x) ∂μ)
          ≤ ENNReal.ofReal ((1 / 6) * M (yn n)) +
            ENNReal.ofReal (1 / 12) * ENNReal.ofReal (M (yn n)) +
            ENNReal.ofReal ((2 / 3) * M (yn n)) := by gcongr
        _ = ENNReal.ofReal ((11 / 12) * M (yn n)) := by
            have hM_nn : 0 ≤ M (yn n) := (hM_pos (yn n) (hyn_pos n)).le
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hlint_V : ∫⁻ x, ENNReal.ofReal |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| ∂μ =
        ENNReal.ofReal (M (yn n)) := by
      have hint : Integrable (fun x : ℝ => |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re|) μ :=
        (hV_cont_line (yn n) (hyn_pos n)).integrableOn_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
      congr 1
      dsimp only [M, μ]
      rw [intervalIntegral.integral_of_le zero_le_one]
    have hex : ∃ x ∈ Ioc (0 : ℝ) 1, L_enn x < ENNReal.ofReal |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| := by
      by_contra hno
      push Not at hno
      have hle : ∫⁻ x, ENNReal.ofReal |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| ∂μ ≤ ∫⁻ x, L_enn x ∂μ :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hno)
      rw [hlint_V] at hle
      have hlt : ENNReal.ofReal ((11 / 12) * M (yn n)) < ENNReal.ofReal (M (yn n)) :=
        (ENNReal.ofReal_lt_ofReal_iff (hM_pos (yn n) (hyn_pos n))).mpr
          (by linarith [hM_pos (yn n) (hyn_pos n)])
      exact (hle.trans hlint_L).not_gt hlt
    obtain ⟨x, _, hx_lt⟩ := hex
    have hV_pos : 0 < |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| := by
      by_contra h0
      have heq0 : |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| = 0 :=
        le_antisymm (not_lt.mp h0) (abs_nonneg _)
      rw [heq0, ENNReal.ofReal_zero] at hx_lt
      exact not_lt_zero hx_lt
    refine ⟨x, abs_pos.mp hV_pos, ?_, ?_, ?_⟩
    · have h1 : ENNReal.ofReal ((k / 12) * A x) < ENNReal.ofReal |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| :=
        lt_of_le_of_lt (le_trans le_self_add le_self_add) hx_lt
      have h2 := (ENNReal.ofReal_lt_ofReal_iff hV_pos).mp h1
      have h3 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 12 / k by positivity)
      have hcan : (12 / k) * ((k / 12) * A x) = A x := by field_simp [hk_pos.ne']
      linarith
    · intro j
      have h1 : ENNReal.ofReal ((1 / 12) * J j x) < ENNReal.ofReal |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| := by
        rw [ENNReal.ofReal_mul (by positivity)]
        refine lt_of_le_of_lt ?_ hx_lt
        refine le_trans ?_ le_self_add
        refine le_trans ?_ le_add_self
        exact mul_le_mul_of_nonneg_left (ENNReal.le_tsum j) (by positivity)
      have h2 := (ENNReal.ofReal_lt_ofReal_iff hV_pos).mp h1
      dsimp only [J] at h2
      have hpow : (1 / 12 : ℝ) * ((1 / 4 : ℝ) ^ (j + 1)) = (12 * (4 : ℝ) ^ (j + 1))⁻¹ := by
        rw [one_div, one_div, inv_pow, mul_inv]
      rw [← mul_assoc, hpow] at h2
      have h3 := mul_le_mul_of_nonneg_left h2.le (show (0 : ℝ) ≤ 12 * (4 : ℝ) ^ (j + 1) by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h3
      exact h3
    · have h1 : ENNReal.ofReal ((2 / 3) * T3 x) < ENNReal.ofReal |(G ((x : ℂ) + (yn n : ℂ) * Complex.I)).re| :=
        lt_of_le_of_lt le_add_self hx_lt
      have h2 := (ENNReal.ofReal_lt_ofReal_iff hV_pos).mp h1
      dsimp only [T3] at h2
      linarith
  choose xn hV_ne hA_bd hJ_bd hT3_bd using hexists_x
  exact ⟨xn, yn, fun n => ⟨hyn_pos n, hyn_le n⟩, hV_ne, hA_bd, hJ_bd, hT3_bd⟩

/-- Helper 5a: Uniform polynomial upper bound for rescaled `v_n`. -/
private lemma part2_vn_upper {G : ℂ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hG_diff : DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im})
    (hG_bdd : ∀ y₀ : ℝ, 0 < y₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ‖ ≤ B)
    (hV_poisson : ∀ y₁ h : ℝ, 0 < y₁ → 0 < h → ∀ x : ℝ,
      (G ((x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I)).re =
        ∫ t : ℝ, hpPoisson h t * (G (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)).re)
    (hV_ne : (G ((x : ℂ) + (y : ℂ) * Complex.I)).re ≠ 0)
    (hJ_bd : ∀ j : ℕ,
      ∫ u : ℝ, hpPoisson 1 u *
          |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (((1 / 2 : ℝ) ^ (j + 1) : ℝ) : ℂ) * Complex.I))).re| ≤
        12 * (4 : ℝ) ^ (j + 1) * |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|) :
    ∀ z : ℂ, 0 < z.im →
      |(G ((x : ℂ) + (y : ℂ) * z)).re / (G ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤
        2000 * (1 + ‖z‖ ^ 2) * (1 + 1 / z.im ^ 3) := by
  let v : ℂ → ℝ := fun z =>
    (G ((x : ℂ) + (y : ℂ) * z)).re / (G ((x : ℂ) + (y : ℂ) * Complex.I)).re
  have hV_pos : 0 < |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re| := abs_pos.mpr hV_ne
  intro z hz
  have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have ha_sq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg z.im]
  have hb_sq : z.im ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg z.re]
  have hfrom_j : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) ≤ z.im / 2 →
      |v z| ≤ 12 * (4 : ℝ) ^ (j + 1) * (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) := by
    intro j hj
    let s := (1 / 2 : ℝ) ^ (j + 1)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hsb : s < z.im := by linarith
    have hbms_ge : z.im / 2 ≤ z.im - s := by linarith
    have hbms_pos : 0 < z.im - s := by linarith
    have hp := re_scale_poisson hV_poisson x hy z.re z.im s hs_pos hsb
    rw [Complex.re_add_im z] at hp
    have hratio : ∀ u : ℝ, hpPoisson (z.im - s) (u - z.re) ≤
        (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) * hpPoisson 1 u := by
      intro u
      have hr := hpPoisson_ratio_le hbms_pos one_pos z.re u
      refine hr.trans (mul_le_mul_of_nonneg_right ?_ (hpPoisson_nonneg one_pos u))
      rw [div_one, one_pow]
      have h1 : (z.im - s) * (2 + (2 * z.re ^ 2 + 1) / (z.im - s) ^ 2) =
          2 * (z.im - s) + (2 * z.re ^ 2 + 1) / (z.im - s) := by
        field_simp [hbms_pos.ne']
      rw [h1]
      have h2 : (2 * z.re ^ 2 + 1) / (z.im - s) ≤ (2 * z.re ^ 2 + 1) / (z.im / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hz) hbms_ge
      have h3 : (2 * z.re ^ 2 + 1) / (z.im / 2) = 2 * (2 * z.re ^ 2 + 1) / z.im := by
        field_simp [hz.ne']
      have h4 : 0 ≤ (2 * z.re ^ 2 + 1) / z.im := by positivity
      have h5 : 2 * (2 * z.re ^ 2 + 1) / z.im ≤ 4 * (2 * z.re ^ 2 + 1) / z.im := by
        rw [show 4 * (2 * z.re ^ 2 + 1) / z.im = 2 * (2 * (2 * z.re ^ 2 + 1) / z.im) by ring]
        have : 0 ≤ 2 * (2 * z.re ^ 2 + 1) / z.im := by positivity
        linarith
      linarith
    have hbd_int : |(G ((x : ℂ) + (y : ℂ) * z)).re| ≤
        (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) *
          ∫ u : ℝ, hpPoisson 1 u *
            |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re| := by
      rw [hp]
      obtain ⟨B, _, hB⟩ := hG_bdd (s * y) (mul_pos hs_pos hy)
      have hGc : Continuous (fun u : ℝ => G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))) :=
        hG_diff.continuousOn.comp_continuous
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))
          (fun u => by change 0 < ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I)).im; simp [mul_pos hy hs_pos])
      have hint_1 : Integrable (fun u : ℝ => hpPoisson 1 u *
          |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|) := by
        refine ((hpPoisson_integrable one_pos).mul_const B).mono' ?_ ?_
        · refine Continuous.aestronglyMeasurable ?_
          have hpc : Continuous (hpPoisson 1) := by
            unfold hpPoisson
            exact continuous_const.div (continuous_const.mul ((continuous_pow 2).add continuous_const))
              (fun u => by positivity)
          exact hpc.mul ((continuous_abs.comp Complex.continuous_re).comp hGc)
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_of_nonneg (mul_nonneg (hpPoisson_nonneg one_pos u) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            ((Complex.abs_re_le_norm _).trans (hB _ (by simp [mul_comm s y])))
            (hpPoisson_nonneg one_pos u)
      have hint_bs : Integrable (fun u : ℝ => |hpPoisson (z.im - s) (u - z.re) *
          (G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|) := by
        refine (hint_1.const_mul (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im)).mono' ?_ ?_
        · refine Continuous.aestronglyMeasurable ?_
          have hpc : Continuous (fun u : ℝ => hpPoisson (z.im - s) (u - z.re)) := by
            unfold hpPoisson
            exact continuous_const.div
              (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const))
              (fun u => by positivity)
          exact (hpc.mul (Complex.continuous_re.comp hGc)).abs
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg (hpPoisson_nonneg hbms_pos _),
            ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hratio u) (abs_nonneg _)
      calc |∫ u : ℝ, hpPoisson (z.im - s) (u - z.re) *
              (G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|
          ≤ ∫ u : ℝ, |hpPoisson (z.im - s) (u - z.re) *
              (G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : ℝ, (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) *
              (hpPoisson 1 u * |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (s : ℂ) * Complex.I))).re|) := by
            refine integral_mono hint_bs (hint_1.const_mul _) fun u => ?_
            rw [abs_mul, abs_of_nonneg (hpPoisson_nonneg hbms_pos _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hratio u) (abs_nonneg _)
        _ = _ := integral_const_mul _ _
    dsimp only [v]
    rw [abs_div, div_le_iff₀ hV_pos]
    calc |(G ((x : ℂ) + (y : ℂ) * z)).re|
        ≤ (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) *
            (12 * (4 : ℝ) ^ (j + 1) * |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|) :=
          hbd_int.trans (mul_le_mul_of_nonneg_left (hJ_bd j) (by positivity))
      _ = 12 * (4 : ℝ) ^ (j + 1) * (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) *
            |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re| := by ring
  by_cases hb1 : 1 ≤ z.im
  · have h0 := hfrom_j 0 (by norm_num; linarith)
    have hb_le : 2 * z.im ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith
    have hdiv_le : 4 * (2 * z.re ^ 2 + 1) / z.im ≤ 8 * (1 + ‖z‖ ^ 2) := by
      rw [div_le_iff₀ hz]; nlinarith
    have hfac : 1 ≤ 1 + 1 / z.im ^ 3 := by
      have : 0 ≤ 1 / z.im ^ 3 := by positivity
      linarith
    have h48 : 12 * (4 : ℝ) ^ (0 + 1) * (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) ≤
        480 * (1 + ‖z‖ ^ 2) := by norm_num; linarith
    calc |v z| ≤ 480 * (1 + ‖z‖ ^ 2) := h0.trans h48
      _ ≤ 2000 * (1 + ‖z‖ ^ 2) * (1 + 1 / z.im ^ 3) := by nlinarith [sq_nonneg ‖z‖]
  · push Not at hb1
    have hexj : ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) ≤ z.im / 2 ∧ z.im / 2 < (1 / 2 : ℝ) ^ j := by
      have ht : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have hev : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ z.im / 2 := by
        obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (half_pos hz))).exists
        exact ⟨m, hm.le⟩
      let m := Nat.find hev
      have hm_le : (1 / 2 : ℝ) ^ m ≤ z.im / 2 := Nat.find_spec hev
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [this, pow_zero] at hm_le; linarith
      refine ⟨m - 1, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel hm_pos]
      · exact not_le.mp (Nat.find_min hev (Nat.sub_lt hm_pos one_pos))
    obtain ⟨j, hj_le, hj_gt⟩ := hexj
    have hj_4 : (4 : ℝ) ^ (j + 1) ≤ 16 / z.im ^ 2 := by
      have h2j : (2 : ℝ) ^ j < 2 / z.im := by
        rw [lt_div_iff₀ hz]
        have h1 : (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ := by rw [one_div, inv_pow]
        rw [h1] at hj_gt
        have h2 := mul_lt_mul_of_pos_right hj_gt (show (0 : ℝ) < (2 : ℝ) ^ j by positivity)
        rw [inv_mul_cancel₀ (by positivity)] at h2
        linarith
      have h2j1 : (2 : ℝ) ^ (j + 1) ≤ 4 / z.im := by
        rw [pow_succ, show (4 : ℝ) / z.im = (2 / z.im) * 2 by ring]; linarith
      calc (4 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1)) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (4 / z.im) ^ 2 := pow_le_pow_left₀ (by positivity) h2j1 2
        _ = 16 / z.im ^ 2 := by ring
    have h0 := hfrom_j j hj_le
    have hbr : 2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im ≤ 10 * (1 + ‖z‖ ^ 2) / z.im := by
      have h1 : 2 * z.im ≤ 2 * (1 + ‖z‖ ^ 2) / z.im := by rw [le_div_iff₀ hz]; nlinarith
      have h2 : 4 * (2 * z.re ^ 2 + 1) / z.im ≤ 8 * (1 + ‖z‖ ^ 2) / z.im :=
        div_le_div_of_nonneg_right (by nlinarith) hz.le
      have hsum : 2 * (1 + ‖z‖ ^ 2) / z.im + 8 * (1 + ‖z‖ ^ 2) / z.im =
          10 * (1 + ‖z‖ ^ 2) / z.im := by ring
      linarith
    calc |v z|
        ≤ 12 * (4 : ℝ) ^ (j + 1) * (2 * z.im + 4 * (2 * z.re ^ 2 + 1) / z.im) := h0
      _ ≤ 12 * (16 / z.im ^ 2) * (10 * (1 + ‖z‖ ^ 2) / z.im) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj_4 (by positivity)) hbr (by positivity) (by positivity)
      _ = 1920 * (1 + ‖z‖ ^ 2) * (1 / z.im ^ 3) := by field_simp [hz.ne']; ring
      _ ≤ 2000 * (1 + ‖z‖ ^ 2) * (1 + 1 / z.im ^ 3) := by
          have hpos1 : 0 ≤ 1 + ‖z‖ ^ 2 := by positivity
          have hpos2 : 0 ≤ 1 / z.im ^ 3 := by positivity
          nlinarith

/-- Helper 5b: Negative-part lower bound for rescaled `v_n`. -/
private lemma part2_vn_lower {G : ℂ → ℂ} {x y : ℝ} (hy : 0 < y) {n : ℕ}
    (hG_diff : DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im})
    (hG_bdd : ∀ y₀ : ℝ, 0 < y₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ‖ ≤ B)
    (hV_poisson : ∀ y₁ h : ℝ, 0 < y₁ → 0 < h → ∀ x : ℝ,
      (G ((x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I)).re =
        ∫ t : ℝ, hpPoisson h t * (G (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)).re)
    (hV_ne : (G ((x : ℂ) + (y : ℂ) * Complex.I)).re ≠ 0)
    (hA_bd :
      ((∫ u : ℝ, hpPoisson (1 - 1 / ((n : ℝ) + 2)) u *
          |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I))).re|) -
        |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|) ≤
        (12 / ((n : ℝ) + 2)) * |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|)
    {z : ℂ} (hz : 0 < z.im) (hn : 1 / ((n : ℝ) + 2) ≤ z.im / 2) :
    -(96 * (1 + ‖z‖ ^ 2) / (z.im * ((n : ℝ) + 2))) ≤
      (G ((x : ℂ) + (y : ℂ) * z)).re / (G ((x : ℂ) + (y : ℂ) * Complex.I)).re := by
  let v : ℂ → ℝ := fun z =>
    (G ((x : ℂ) + (y : ℂ) * z)).re / (G ((x : ℂ) + (y : ℂ) * Complex.I)).re
  have hV_pos : 0 < |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re| := abs_pos.mpr hV_ne
  have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  let k : ℝ := (n : ℝ) + 2
  let sn : ℝ := 1 / k
  have hk_ge2 : 2 ≤ k := by dsimp [k]; linarith
  have hk_pos : 0 < k := by linarith
  have hsn_pos : 0 < sn := by dsimp [sn]; positivity
  have hsn_le_half : sn ≤ 1 / 2 := by dsimp [sn]; rw [div_le_div_iff₀ hk_pos two_pos]; linarith
  have h1sub_ge : 1 / 2 ≤ 1 - sn := by linarith
  have h1sub_pos : 0 < 1 - sn := by linarith
  have hsn_le : sn ≤ z.im / 2 := hn
  have hsb : sn < z.im := by linarith
  have hbms_ge : z.im / 2 ≤ z.im - sn := by linarith
  have hbms_pos : 0 < z.im - sn := by linarith
  have hv_poiss : ∀ (a' b' : ℝ), sn < b' →
      v ((a' : ℂ) + (b' : ℂ) * Complex.I) =
        ∫ u : ℝ, hpPoisson (b' - sn) (u - a') * v ((u : ℂ) + (sn : ℂ) * Complex.I) := by
    intro a' b' hb'
    dsimp only [v]
    rw [re_scale_poisson hV_poisson x hy a' b' sn hsn_pos hb', ← integral_div]
    congr 1; ext u; rw [mul_div_assoc]
  obtain ⟨B, _, hB⟩ := hG_bdd (sn * y) (mul_pos hsn_pos hy)
  have hv_sn_cont : Continuous (fun u : ℝ => v ((u : ℂ) + (sn : ℂ) * Complex.I)) := by
    have hGc : Continuous (fun u : ℝ => G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))) :=
      hG_diff.continuousOn.comp_continuous
        (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))
        (fun u => by change 0 < ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I)).im; simp [mul_pos hy hsn_pos])
    exact (Complex.continuous_re.comp hGc).div_const _
  have hv_sn_bdd : ∀ u : ℝ, |v ((u : ℂ) + (sn : ℂ) * Complex.I)| ≤
      B / |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re| := by
    intro u; dsimp only [v]; rw [abs_div]
    exact div_le_div_of_nonneg_right
      ((Complex.abs_re_le_norm _).trans (hB _ (by simp [mul_comm sn y]))) hV_pos.le
  have hint_abs : Integrable (fun u : ℝ => hpPoisson (1 - sn) u *
      |v ((u : ℂ) + (sn : ℂ) * Complex.I)|) := by
    refine ((hpPoisson_integrable h1sub_pos).mul_const
      (B / |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|)).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hpc : Continuous (hpPoisson (1 - sn)) := by
        unfold hpPoisson
        exact continuous_const.div (continuous_const.mul ((continuous_pow 2).add continuous_const))
          (fun u => by positivity)
      exact hpc.mul hv_sn_cont.abs
    · refine ae_of_all _ fun u => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hpPoisson_nonneg h1sub_pos u) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hv_sn_bdd u) (hpPoisson_nonneg h1sub_pos u)
  have hint_v : Integrable (fun u : ℝ => hpPoisson (1 - sn) u *
      v ((u : ℂ) + (sn : ℂ) * Complex.I)) := by
    refine hint_abs.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hpc : Continuous (hpPoisson (1 - sn)) := by
        unfold hpPoisson
        exact continuous_const.div (continuous_const.mul ((continuous_pow 2).add continuous_const))
          (fun u => by positivity)
      exact hpc.mul hv_sn_cont
    · refine ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpPoisson_nonneg h1sub_pos u)]
  have hneg_int : ∫ u : ℝ, hpPoisson (1 - sn) u * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0 ≤
      6 / k := by
    have h2eq : (fun u : ℝ => 2 * (hpPoisson (1 - sn) u * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0)) =
        (fun u : ℝ => hpPoisson (1 - sn) u * |v ((u : ℂ) + (sn : ℂ) * Complex.I)| -
          hpPoisson (1 - sn) u * v ((u : ℂ) + (sn : ℂ) * Complex.I)) := by
      ext u
      have hmax : ∀ t : ℝ, 2 * max (-t) 0 = |t| - t := fun t => by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
      rw [← mul_sub, ← hmax]; ring
    have hI1 : ∫ u : ℝ, hpPoisson (1 - sn) u * v ((u : ℂ) + (sn : ℂ) * Complex.I) = 1 := by
      have h := hv_poiss 0 1 (by linarith)
      simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul, sub_zero] at h
      rw [← h]; dsimp only [v]; exact div_self hV_ne
    have hIabs : ∫ u : ℝ, hpPoisson (1 - sn) u * |v ((u : ℂ) + (sn : ℂ) * Complex.I)| ≤
        1 + 12 / k := by
      have hrew : ∫ u : ℝ, hpPoisson (1 - sn) u * |v ((u : ℂ) + (sn : ℂ) * Complex.I)| =
          (∫ u : ℝ, hpPoisson (1 - sn) u *
            |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re|) /
          |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re| := by
        rw [← integral_div]; congr 1; ext u; dsimp only [v]; rw [abs_div, mul_div_assoc]
      rw [hrew, div_le_iff₀ hV_pos]
      have hA' : (∫ u : ℝ, hpPoisson (1 - sn) u *
          |(G ((x : ℂ) + (y : ℂ) * ((u : ℂ) + (sn : ℂ) * Complex.I))).re|) -
          |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤
          (12 / k) * |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re| := hA_bd
      linarith
    have hmul2 : 2 * ∫ u : ℝ, hpPoisson (1 - sn) u * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0 ≤
        12 / k := by
      rw [← integral_const_mul, h2eq, integral_sub hint_abs hint_v, hI1]; linarith
    rw [show (12 : ℝ) / k = 2 * (6 / k) by ring] at hmul2
    linarith
  have hker : ∀ u : ℝ, hpPoisson (z.im - sn) (u - z.re) ≤
      (16 * (1 + ‖z‖ ^ 2) / z.im) * hpPoisson (1 - sn) u := by
    intro u
    have hr := hpPoisson_ratio_le hbms_pos h1sub_pos z.re u
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ (hpPoisson_nonneg h1sub_pos u))
    have h1 : (z.im - sn) / (1 - sn) ≤ 2 * z.im := by rw [div_le_iff₀ h1sub_pos]; nlinarith
    have h2 : (1 - sn) ^ 2 ≤ 1 := by nlinarith
    have h3 : 2 + (2 * z.re ^ 2 + (1 - sn) ^ 2) / (z.im - sn) ^ 2 ≤
        2 + 4 * (2 * z.re ^ 2 + 1) / z.im ^ 2 := by
      have hd : (2 * z.re ^ 2 + (1 - sn) ^ 2) / (z.im - sn) ^ 2 ≤
          (2 * z.re ^ 2 + 1) / (z.im / 2) ^ 2 :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
      have hd' : (2 * z.re ^ 2 + 1) / (z.im / 2) ^ 2 = 4 * (2 * z.re ^ 2 + 1) / z.im ^ 2 := by
        field_simp [hz.ne']; ring
      linarith
    have h4 : (2 * z.im) * (2 + 4 * (2 * z.re ^ 2 + 1) / z.im ^ 2) =
        4 * z.im + 8 * (2 * z.re ^ 2 + 1) / z.im := by field_simp [hz.ne']; ring
    have h5 : 4 * z.im + 8 * (2 * z.re ^ 2 + 1) / z.im ≤ 16 * (1 + ‖z‖ ^ 2) / z.im := by
      have hsum : 4 * z.im + 8 * (2 * z.re ^ 2 + 1) / z.im =
          (4 * z.im ^ 2 + 8 * (2 * z.re ^ 2 + 1)) / z.im := by field_simp [hz.ne']
      rw [hsum]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg z.re, sq_nonneg z.im]) hz.le
    calc (z.im - sn) / (1 - sn) * (2 + (2 * z.re ^ 2 + (1 - sn) ^ 2) / (z.im - sn) ^ 2)
        ≤ (2 * z.im) * (2 + 4 * (2 * z.re ^ 2 + 1) / z.im ^ 2) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = 4 * z.im + 8 * (2 * z.re ^ 2 + 1) / z.im := h4
      _ ≤ 16 * (1 + ‖z‖ ^ 2) / z.im := h5
  have hint_neg : Integrable (fun u : ℝ => hpPoisson (1 - sn) u *
      max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0) := by
    refine hint_abs.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hpc : Continuous (hpPoisson (1 - sn)) := by
        unfold hpPoisson
        exact continuous_const.div (continuous_const.mul ((continuous_pow 2).add continuous_const))
          (fun u => by positivity)
      exact hpc.mul (hv_sn_cont.neg.max continuous_const)
    · refine ae_of_all _ fun u => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hpPoisson_nonneg h1sub_pos u) (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (hpPoisson_nonneg h1sub_pos u)
  have hint_lhs : Integrable (fun u : ℝ => hpPoisson (z.im - sn) (u - z.re) *
      v ((u : ℂ) + (sn : ℂ) * Complex.I)) := by
    refine (hint_abs.const_mul (16 * (1 + ‖z‖ ^ 2) / z.im)).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have hpc : Continuous (fun u : ℝ => hpPoisson (z.im - sn) (u - z.re)) := by
        unfold hpPoisson
        exact continuous_const.div
          (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const))
          (fun u => by positivity)
      exact hpc.mul hv_sn_cont
    · refine ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpPoisson_nonneg hbms_pos _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hker u) (abs_nonneg _)
  have hvz_eq : v z = ∫ u : ℝ, hpPoisson (z.im - sn) (u - z.re) * v ((u : ℂ) + (sn : ℂ) * Complex.I) := by
    have hp := hv_poiss z.re z.im hsb
    rwa [Complex.re_add_im z] at hp
  have hlow : -((16 * (1 + ‖z‖ ^ 2) / z.im) *
      ∫ u : ℝ, hpPoisson (1 - sn) u * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0) ≤ v z := by
    rw [hvz_eq, ← integral_const_mul, ← integral_neg]
    refine integral_mono (hint_neg.const_mul _).neg hint_lhs fun u => ?_
    have h1 : -(max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0) ≤ v ((u : ℂ) + (sn : ℂ) * Complex.I) := by
      linarith [le_max_left (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0]
    have h2 : hpPoisson (z.im - sn) (u - z.re) * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0 ≤
        (16 * (1 + ‖z‖ ^ 2) / z.im) * (hpPoisson (1 - sn) u * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hker u) (le_max_right _ _)
    have h3 : -(hpPoisson (z.im - sn) (u - z.re) * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0) ≤
        hpPoisson (z.im - sn) (u - z.re) * v ((u : ℂ) + (sn : ℂ) * Complex.I) := by
      have := mul_le_mul_of_nonneg_left h1 (hpPoisson_nonneg hbms_pos (u - z.re))
      linarith
    exact le_trans (neg_le_neg h2) h3
  have hmul_bd : (16 * (1 + ‖z‖ ^ 2) / z.im) *
      ∫ u : ℝ, hpPoisson (1 - sn) u * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0 ≤
      96 * (1 + ‖z‖ ^ 2) / (z.im * k) := by
    calc (16 * (1 + ‖z‖ ^ 2) / z.im) *
            ∫ u : ℝ, hpPoisson (1 - sn) u * max (-v ((u : ℂ) + (sn : ℂ) * Complex.I)) 0
        ≤ (16 * (1 + ‖z‖ ^ 2) / z.im) * (6 / k) :=
          mul_le_mul_of_nonneg_left hneg_int (by positivity)
      _ = 96 * (1 + ‖z‖ ^ 2) / (z.im * k) := by ring
  exact le_trans (neg_le_neg hmul_bd) hlow

/-- Step 1 of Theorem 1: rescaling along maximizing scales to obtain a strictly positive
harmonic limit `v = Re g_lim` on the upper half-plane with uniform polynomial bounds on `v_n`. -/
private lemma part2_rescaling_limit {G : ℂ → ℂ}
    (hG_per : ∀ τ : ℂ, G (τ + 1) = G τ)
    (hG_diff : DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im})
    (hG_bdd : ∀ y₀ : ℝ, 0 < y₀ → ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ‖G τ‖ ≤ B)
    (hV_poisson : ∀ y₁ h : ℝ, 0 < y₁ → 0 < h → ∀ x : ℝ,
      (G ((x : ℂ) + ((y₁ + h : ℝ) : ℂ) * Complex.I)).re =
        ∫ t : ℝ, hpPoisson h t * (G (((x + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I)).re)
    (hM_anti : ∀ y₁ y₂ : ℝ, 0 < y₁ → y₁ ≤ y₂ →
      (∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y₂ : ℂ) * Complex.I)).re|) ≤
      (∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y₁ : ℂ) * Complex.I)).re|))
    (hM_tend : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun y : ℝ => y ^ ε * ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|)
        (𝓝[>] 0) (𝓝 0))
    (hM_cont : ContinuousOn
      (fun y : ℝ => ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|) (Ioi 0))
    (hM_pos : ∀ y : ℝ, 0 < y →
      0 < ∫ x in (0 : ℝ)..1, |(G ((x : ℂ) + (y : ℂ) * Complex.I)).re|) :
    ∃ (x y : ℕ → ℝ) (g_lim : ℂ → ℂ),
      (∀ k : ℕ, 0 < y k ∧ y k ≤ 1 / ((k : ℝ) + 2)) ∧
      (∀ k : ℕ, (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re ≠ 0) ∧
      (∀ k : ℕ, ∀ z : ℂ, 0 < z.im →
        |(G ((x k : ℂ) + (y k : ℂ) * z)).re / (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re| ≤
          2000 * (1 + ‖z‖ ^ 2) * (1 + 1 / z.im ^ 3)) ∧
      DifferentiableOn ℂ g_lim {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → 0 < (g_lim z).re) ∧
      g_lim Complex.I = 1 ∧
      |(g_lim (2 * Complex.I)).re| ≤ 3 / 2 ∧
      (∀ z₀ : ℂ, 0 < z₀.im → ∀ w : ℕ → ℂ, Tendsto w atTop (𝓝 z₀) →
        Tendsto (fun k =>
          ((1 / (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re : ℝ) : ℂ) *
            (G ((x k : ℂ) + (y k : ℂ) * w k) -
              ((G ((x k : ℂ) + (y k : ℂ) * Complex.I)).im : ℂ) * Complex.I))
          atTop (𝓝 (g_lim z₀))) := by
  obtain ⟨xn, yn, hyn, hV_ne, hA_bd, hJ_bd, hT3_bd⟩ :=
    part2_choose_scales hG_per hG_diff hG_bdd hV_poisson hM_anti hM_tend hM_cont hM_pos
  let Gn : ℕ → ℂ → ℂ := fun n z =>
    ((1 / (G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re : ℝ) : ℂ) *
      (G ((xn n : ℂ) + (yn n : ℂ) * z) -
        ((G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).im : ℂ) * Complex.I)
  have hvn_re : ∀ n z, (Gn n z).re =
      (G ((xn n : ℂ) + (yn n : ℂ) * z)).re / (G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re := by
    intro n z
    simp only [Gn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, one_div]
    ring
  have hGn_diff : ∀ n, DifferentiableOn ℂ (Gn n) {z : ℂ | 0 < z.im} := by
    intro n
    refine (differentiableOn_const _).mul ?_
    refine (hG_diff.comp ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)) ?_).sub
      (differentiableOn_const _)
    intro z hz
    change 0 < ((xn n : ℂ) + (yn n : ℂ) * z).im
    simp [mul_pos (hyn n).1 (show 0 < z.im from hz)]
  have hGn_I : ∀ n, Gn n Complex.I = 1 := by
    intro n
    have hne : ((G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hV_ne n)
    have hsub : G ((xn n : ℂ) + (yn n : ℂ) * Complex.I) -
        ((G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).im : ℂ) * Complex.I =
        ((G ((xn n : ℂ) + (yn n : ℂ) * Complex.I)).re : ℂ) := by
      apply Complex.ext <;> simp
    simp only [Gn, hsub, one_div, Complex.ofReal_inv]
    exact inv_mul_cancel₀ hne
  have hvn_bounds : ∀ n,
      (∀ z : ℂ, 0 < z.im → |(Gn n z).re| ≤ 2000 * (1 + ‖z‖ ^ 2) * (1 + 1 / z.im ^ 3)) ∧
      (∀ z : ℂ, 0 < z.im → 1 / ((n : ℝ) + 2) ≤ z.im / 2 →
        -(96 * (1 + ‖z‖ ^ 2) / (z.im * ((n : ℝ) + 2))) ≤ (Gn n z).re) := by
    intro n
    constructor
    · intro z hz
      rw [hvn_re]
      exact part2_vn_upper (hyn n).1 hG_diff hG_bdd hV_poisson (hV_ne n) (hJ_bd n) z hz
    · intro z hz hn
      rw [hvn_re]
      exact part2_vn_lower (hyn n).1 hG_diff hG_bdd hV_poisson (hV_ne n) (hA_bd n) hz hn
  let Fn : ℕ → ℂ → ℂ := fun n ζ => Gn n (diskToUHP ζ) - 1
  have hFn_diff : ∀ n, DifferentiableOn ℂ (Fn n) (ball 0 1) := fun n =>
    ((hGn_diff n).comp diskToUHP_differentiableOn
      (fun ζ hζ => diskToUHP_mem_uhp (mem_ball_zero_iff.mp hζ))).sub (differentiableOn_const 1)
  have hFn_zero : ∀ n, Fn n 0 = 0 := fun n => by simp [Fn, diskToUHP, hGn_I n]
  have hFn_bdd : ∀ r : ℝ, 0 < r → r < 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ ζ ∈ closedBall (0 : ℂ) r,
      ‖Fn n ζ‖ ≤ B := by
    intro r hr0 hr1
    let R : ℝ := (r + 1) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith
    have hrR : r < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have h1mR : 0 < 1 - R := by linarith
    let M_R : ℝ := 2000 * (1 + ((1 + R) / (1 - R)) ^ 2) * (1 + 1 / ((1 - R) / (1 + R)) ^ 3) + 2
    have hM_R_pos : 0 < M_R := by dsimp [M_R]; positivity
    have hre_le : ∀ n : ℕ, MapsTo (Fn n) (ball 0 R) {w : ℂ | w.re ≤ M_R} := by
      intro n ζ hζ
      have hζR : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
      have hζ1 : ‖ζ‖ < 1 := hζR.trans hR1
      have h1ne : 1 - ζ ≠ 0 := by
        intro h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hζ1; exact lt_irrefl _ hζ1
      have h1sub_ge : 1 - R ≤ ‖1 - ζ‖ := by
        have := norm_sub_norm_le (1 : ℂ) ζ; rw [norm_one] at this; linarith
      have h1sub_le : ‖1 - ζ‖ ≤ 1 + R := by
        have := norm_sub_le (1 : ℂ) ζ; rw [norm_one] at this; linarith
      have h1add_le : ‖1 + ζ‖ ≤ 1 + R := by
        have := norm_add_le (1 : ℂ) ζ; rw [norm_one] at this; linarith
      have hnorm_le : ‖diskToUHP ζ‖ ≤ (1 + R) / (1 - R) := by
        rw [diskToUHP, norm_mul, Complex.norm_I, one_mul, norm_div]
        exact div_le_div₀ (by positivity) h1add_le h1mR h1sub_ge
      have him_ge : (1 - R) / (1 + R) ≤ (diskToUHP ζ).im := by
        rw [diskToUHP_im h1ne]
        have hnum : (1 - R) * (1 + R) ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
        have hden_pos : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1ne)
        have hden_le : ‖1 - ζ‖ ^ 2 ≤ (1 + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1sub_le 2
        calc (1 - R) / (1 + R) = ((1 - R) * (1 + R)) / (1 + R) ^ 2 := by
              field_simp [show (1 + R : ℝ) ≠ 0 by positivity]
          _ ≤ (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 :=
              div_le_div₀ (by nlinarith [norm_nonneg ζ]) hnum hden_pos hden_le
      have him_pos : 0 < (diskToUHP ζ).im := diskToUHP_mem_uhp hζ1
      have hvn_le := (hvn_bounds n).1 (diskToUHP ζ) him_pos
      have hpos_lhs : 0 < (1 - R) / (1 + R) := by positivity
      have hle_a : 1 + ‖diskToUHP ζ‖ ^ 2 ≤ 1 + ((1 + R) / (1 - R)) ^ 2 := by gcongr
      have hle_b : 1 + 1 / (diskToUHP ζ).im ^ 3 ≤ 1 + 1 / ((1 - R) / (1 + R)) ^ 3 :=
        add_le_add_right (one_div_le_one_div_of_le (pow_pos hpos_lhs 3)
          (pow_le_pow_left₀ hpos_lhs.le him_ge 3)) 1
      have h2 : 2000 * (1 + ‖diskToUHP ζ‖ ^ 2) * (1 + 1 / (diskToUHP ζ).im ^ 3) ≤
          2000 * (1 + ((1 + R) / (1 - R)) ^ 2) * (1 + 1 / ((1 - R) / (1 + R)) ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hle_a (by positivity)) hle_b
          (add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg him_pos.le 3))) (by positivity)
      change (Fn n ζ).re ≤ M_R
      have hre_eq : (Fn n ζ).re = (Gn n (diskToUHP ζ)).re - 1 := by simp [Fn]
      rw [hre_eq]
      have h1 := le_abs_self (Gn n (diskToUHP ζ)).re
      dsimp only [M_R]
      linarith
    refine ⟨2 * M_R * r / (R - r), by positivity, fun n ζ hζ => ?_⟩
    have hζr : ‖ζ‖ ≤ r := mem_closedBall_zero_iff.mp hζ
    have hζR : ζ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hζr.trans_lt hrR)
    have hbc := Complex.borelCaratheodory_zero hM_R_pos
      ((hFn_diff n).mono (ball_subset_ball hR1.le)) (hre_le n) hR0 hζR (hFn_zero n)
    exact hbc.trans (div_le_div₀ (by positivity) (by gcongr) (by linarith) (by linarith))
  obtain ⟨φ, F, hφ_mono, hF_diff, hF_zero, hFn_tend⟩ :=
    disk_power_series_compactness hFn_diff hFn_zero hFn_bdd
  let g_lim : ℂ → ℂ := fun z => 1 + F (uhpToDisk z)
  have hg_diff : DifferentiableOn ℂ g_lim {z : ℂ | 0 < z.im} :=
    (differentiableOn_const 1).add
      (hF_diff.comp uhpToDisk_differentiableOn (fun z hz => mem_ball_zero_iff.mpr (uhpToDisk_mem_ball hz)))
  have hg_I : g_lim Complex.I = 1 := by simp [g_lim, uhpToDisk, hF_zero]
  have hGn_tend : ∀ z₀ : ℂ, 0 < z₀.im → ∀ w : ℕ → ℂ, Tendsto w atTop (𝓝 z₀) →
      Tendsto (fun k => Gn (φ k) (w k)) atTop (𝓝 (g_lim z₀)) := by
    intro z₀ hz₀ w hw
    have hw_im : ∀ᶠ k in atTop, 0 < (w k).im :=
      (Complex.continuous_im.continuousAt.tendsto.comp hw).eventually (lt_mem_nhds hz₀)
    have hζ_tend : Tendsto (fun k => uhpToDisk (w k)) atTop (𝓝 (uhpToDisk z₀)) :=
      (uhpToDisk_differentiableOn.continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀)).tendsto.comp hw
    have ht1 := (hFn_tend (uhpToDisk z₀) (uhpToDisk_mem_ball hz₀) (fun k => uhpToDisk (w k)) hζ_tend).const_add 1
    refine ht1.congr' ?_
    filter_upwards [hw_im] with k hk
    simp only [Fn, diskToUHP_uhpToDisk hk]; ring
  have hg_re_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ (g_lim z).re := by
    intro z hz
    have hvt : Tendsto (fun k => (Gn (φ k) z).re) atTop (𝓝 (g_lim z).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hGn_tend z hz (fun _ => z) tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h'.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        rw [add_assoc]; norm_num
      exact h0.comp hφ_mono.tendsto_atTop
    have hlb_tend : Tendsto (fun k : ℕ => -(96 * (1 + ‖z‖ ^ 2) / (z.im * ((φ k : ℝ) + 2))))
        atTop (𝓝 0) := by
      have h3 := h1.const_mul (-(96 * (1 + ‖z‖ ^ 2) / z.im))
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h3
    have hev : ∀ᶠ k in atTop, -(96 * (1 + ‖z‖ ^ 2) / (z.im * ((φ k : ℝ) + 2))) ≤ (Gn (φ k) z).re := by
      filter_upwards [h1.eventually (gt_mem_nhds (half_pos hz))] with k hk
      exact (hvn_bounds (φ k)).2 z hz hk.le
    exact le_of_tendsto_of_tendsto hlb_tend hvt hev
  have hg_re_pos : ∀ z : ℂ, 0 < z.im → 0 < (g_lim z).re := by
    intro z hz
    by_contra hle
    have hzero : (g_lim z).re = 0 := le_antisymm (not_lt.mp hle) (hg_re_nonneg z hz)
    let U : Set ℂ := {w : ℂ | 0 < w.im}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hU_conv : Convex ℝ U := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change 0 < (a • w₁ + b • w₂).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith [show 0 < w₂.im from hw₂]
      · nlinarith [show 0 < w₁.im from hw₁, show 0 < w₂.im from hw₂]
    let E : ℂ → ℂ := fun w => Complex.exp (-g_lim w)
    have hE_diff : DifferentiableOn ℂ E U := hg_diff.neg.cexp
    have hE_max : IsMaxOn (norm ∘ E) U z := by
      intro w hw
      simp only [Function.comp_apply, E, Complex.norm_exp, Complex.neg_re, hzero, neg_zero, Real.exp_zero]
      exact Real.exp_le_one_iff.mpr (by linarith [hg_re_nonneg w hw])
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conv.isPreconnected
      hU_open hE_diff hz hE_max
    have heq := hconst (show Complex.I ∈ U by simp [U])
    have hnorm := congrArg norm heq
    simp only [Function.const_apply, E, hg_I, Complex.norm_exp, Complex.neg_re,
      Complex.one_re, hzero, neg_zero, Real.exp_zero] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hg_2I : |(g_lim (2 * Complex.I)).re| ≤ 3 / 2 := by
    have hvt : Tendsto (fun k => |(Gn (φ k) (2 * Complex.I)).re|) atTop (𝓝 |(g_lim (2 * Complex.I)).re|) :=
      continuous_abs.continuousAt.tendsto.comp
        (Complex.continuous_re.continuousAt.tendsto.comp
          (hGn_tend (2 * Complex.I) (by simp) (fun _ => 2 * Complex.I) tendsto_const_nhds))
    refine le_of_tendsto hvt (Eventually.of_forall fun k => ?_)
    rw [hvn_re, abs_div, div_le_iff₀ (abs_pos.mpr (hV_ne (φ k)))]
    exact hT3_bd (φ k)
  refine ⟨fun k => xn (φ k), fun k => yn (φ k), g_lim, ?_, ?_, ?_, hg_diff, hg_re_pos, hg_I, hg_2I, ?_⟩
  · intro k
    refine ⟨(hyn (φ k)).1, (hyn (φ k)).2.trans ?_⟩
    have hle : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · intro k; exact hV_ne (φ k)
  · intro k z hz
    simpa only [← hvn_re (φ k)] using (hvn_bounds (φ k)).1 z hz
  · exact hGn_tend


private noncomputable def mobiusRot (θ : ℝ) (W : ℂ) : ℂ :=
  ((Real.cos θ : ℂ) * W + (Real.sin θ : ℂ)) / (-(Real.sin θ : ℂ) * W + (Real.cos θ : ℂ))

private lemma mobiusRot_den_ne_zero (θ : ℝ) {W : ℂ} (hW : 0 < W.im) :
    -(Real.sin θ : ℂ) * W + (Real.cos θ : ℂ) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, Complex.zero_im] at him
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
  have hsin : Real.sin θ = 0 := by
    rcases mul_eq_zero.mp (by linarith : Real.sin θ * W.im = 0) with h | h
    · exact h
    · linarith
  have hcos : Real.cos θ = 0 := by rw [hsin] at hre; linarith
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos] at h1; norm_num at h1

private lemma mobiusRot_im (θ : ℝ) {W : ℂ} (hW : 0 < W.im) :
    (mobiusRot θ W).im = W.im / ‖-(Real.sin θ : ℂ) * W + (Real.cos θ : ℂ)‖ ^ 2 := by
  have hden := mobiusRot_den_ne_zero θ hW
  have hns : Complex.normSq (-(Real.sin θ : ℂ) * W + (Real.cos θ : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr hden).ne'
  unfold mobiusRot
  rw [Complex.div_im, Complex.sq_norm]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  simp only [neg_mul] at hns ⊢
  field_simp [hns]
  linear_combination W.im * hsc

private lemma mobiusRot_mem_uhp (θ : ℝ) {W : ℂ} (hW : 0 < W.im) :
    0 < (mobiusRot θ W).im := by
  rw [mobiusRot_im θ hW]
  exact div_pos hW (sq_pos_of_pos (norm_pos_iff.mpr (mobiusRot_den_ne_zero θ hW)))

private lemma mobiusRot_differentiableOn (θ : ℝ) :
    DifferentiableOn ℂ (mobiusRot θ) {W : ℂ | 0 < W.im} := by
  refine (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)).div
    (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)) ?_
  intro W hW; exact mobiusRot_den_ne_zero θ hW

/-- Key conformal invariant: `(‖K_θ W‖^2 + 1) / Im(K_θ W) = (‖W‖^2 + 1) / Im W`. -/
private lemma mobiusRot_invariant (θ : ℝ) {W : ℂ} (hW : 0 < W.im) :
    (‖mobiusRot θ W‖ ^ 2 + 1) / (mobiusRot θ W).im = (‖W‖ ^ 2 + 1) / W.im := by
  have hden := mobiusRot_den_ne_zero θ hW
  have hden_sq : 0 < ‖-(Real.sin θ : ℂ) * W + (Real.cos θ : ℂ)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hnum_sum : ‖(Real.cos θ : ℂ) * W + (Real.sin θ : ℂ)‖ ^ 2 +
      ‖-(Real.sin θ : ℂ) * W + (Real.cos θ : ℂ)‖ ^ 2 = ‖W‖ ^ 2 + 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (W.re ^ 2 + W.im ^ 2 + 1) * hsc
  rw [mobiusRot_im θ hW, mobiusRot, norm_div, div_pow, div_add_one hden_sq.ne', hnum_sum,
    div_div_div_cancel_right₀ hden_sq.ne']

private lemma mobiusRot_norm_le (θ : ℝ) {W : ℂ} (hW : 0 < W.im) :
    ‖mobiusRot θ W‖ ≤ (‖W‖ ^ 2 + 1) / W.im := by
  rw [← mobiusRot_invariant θ hW]
  have him : 0 < (mobiusRot θ W).im := mobiusRot_mem_uhp θ hW
  have hle_norm : (mobiusRot θ W).im ≤ ‖mobiusRot θ W‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rw [le_div_iff₀ him]
  nlinarith [norm_nonneg (mobiusRot θ W)]

private lemma mobiusRot_inv_im_le (θ : ℝ) {W : ℂ} (hW : 0 < W.im) :
    1 / (mobiusRot θ W).im ≤ (‖W‖ ^ 2 + 1) / W.im := by
  rw [← mobiusRot_invariant θ hW]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖mobiusRot θ W‖])
    (mobiusRot_mem_uhp θ hW).le

private lemma mobiusRot_im_iR_ge (θ : ℝ) {R : ℝ} (hR : 0 < R) :
    R / (R ^ 2 + 1) ≤ (mobiusRot θ ((R : ℂ) * Complex.I)).im := by
  have him_pos : 0 < ((R : ℂ) * Complex.I).im := by simp [hR]
  have h1 := mobiusRot_inv_im_le θ him_pos
  have hnorm : ‖(R : ℂ) * Complex.I‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_I, mul_one]
  have him_eq : ((R : ℂ) * Complex.I).im = R := by simp
  rw [hnorm, him_eq] at h1
  have hK_pos : 0 < (mobiusRot θ ((R : ℂ) * Complex.I)).im := mobiusRot_mem_uhp θ him_pos
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_div_iff₀ hK_pos hR] at h1
  linarith

/-- Elementary bound `‖Complex.log w‖ ≤ 2 * ‖w - 1‖` for `‖w - 1‖ ≤ 1 / 2`. -/
private lemma norm_clog_le_two_mul_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    ‖Complex.log w‖ ≤ 2 * ‖w - 1‖ := by
  let u : ℂ := 1 - w
  have hu : ‖u‖ ≤ 1 / 2 := by simpa [u, norm_sub_rev] using hw
  have hu1 : ‖u‖ < 1 := by linarith
  have hs := Complex.hasSum_taylorSeries_neg_log' hu1
  have heq : 1 - u = w := by dsimp [u]; ring
  rw [heq] at hs
  have hsum_geom : HasSum (fun n : ℕ => ‖u‖ ^ (n + 1)) (‖u‖ / (1 - ‖u‖)) := by
    have h0 := (hasSum_geometric_of_lt_one (norm_nonneg u) hu1).mul_left ‖u‖
    rw [← div_eq_mul_inv] at h0
    exact h0.congr_fun fun n => by rw [pow_succ']
  have hle_term : ∀ n : ℕ, ‖u ^ (n + 1) / ((n : ℂ) + 1)‖ ≤ ‖u‖ ^ (n + 1) := by
    intro n
    rw [norm_div, norm_pow]
    have hden : 1 ≤ ‖(n : ℂ) + 1‖ := by
      have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    exact div_le_self (pow_nonneg (norm_nonneg u) _) hden
  have hnorm_sum : ‖∑' n : ℕ, u ^ (n + 1) / ((n : ℂ) + 1)‖ ≤ ∑' n : ℕ, ‖u‖ ^ (n + 1) := by
    have hs_n := (Summable.of_norm_bounded hsum_geom.summable hle_term).norm
    exact (norm_tsum_le_tsum_norm hs_n).trans (hs_n.tsum_le_tsum hle_term hsum_geom.summable)
  rw [hs.tsum_eq, norm_neg, hsum_geom.tsum_eq] at hnorm_sum
  have h1mu : 1 / 2 ≤ 1 - ‖u‖ := by linarith
  have hdiv : ‖u‖ / (1 - ‖u‖) ≤ 2 * ‖u‖ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg u]
  have hnu : ‖u‖ = ‖w - 1‖ := by simp [u, norm_sub_rev]
  linarith

/-- Lemma 3.1: Disk radial cusp expansion implies upper half-plane linear-plus-exponential
expansion (1.1) for `G(τ) = L(exp(2πi τ))` at every rational cusp `r : ℚ`. -/
private lemma part3_cusp_expansion {f g L : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hL : AnalyticOnNhd ℂ L (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (L z) * g z)
    (hcusp : ∀ k : ℕ, 0 < k → ∀ ξ : ℂ, IsPrimitiveRoot ξ k →
      ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ b M : ℝ, 0 ≤ M ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0,
          let z := ξ * (Real.exp (-h) : ℂ)
          g z ≠ 0 ∧ ‖f z / g z - a * (Real.exp (b * h) : ℂ)‖ ≤
            M * Real.exp (-(δ / (k : ℝ) ^ 2) * h⁻¹))
    (r : ℚ) :
    ∃ A B C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖L (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) + (t : ℂ) * Complex.I))) -
        ((B * t : ℝ) : ℂ) - (A : ℂ) * Complex.I‖ ≤
        C * Real.exp (-(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t)) := by
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))
  have hξ_prim : IsPrimitiveRoot ξ r.den := Complex.isPrimitiveRoot_exp_rat r
  obtain ⟨a, ha, b, M, hM0, hrad⟩ := hcusp r.den r.pos ξ hξ_prim
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  let α : ℝ := Complex.arg a
  have ha_exp : a = Complex.exp ((α : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I a
    rw [ha, Complex.ofReal_one, one_mul] at h
    exact h.symm
  -- Pull back hrad along h = 2π t
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have htend_h : Tendsto (fun t : ℝ => 2 * Real.pi * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun t : ℝ => 2 * Real.pi * t) (𝓝 0) (𝓝 (2 * Real.pi * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto
      simpa using h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos h2pi_pos ht
  have hev_t := htend_h.eventually hrad
  -- Also exp(b * 2π t) ≥ 1/2 and 2 M exp(...) < 1/2 for small t > 0
  have hev_expb : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) ≤ Real.exp (b * (2 * Real.pi * t)) := by
    have hc : Continuous (fun t : ℝ => Real.exp (b * (2 * Real.pi * t))) := by fun_prop
    exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < Real.exp (b * (2 * Real.pi * 0)))) |>.mono fun _ h => h.le
  have hrate_lim : Tendsto (fun t : ℝ => 2 * M * Real.exp (-(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc_pos : 0 < (δ / (2 * Real.pi)) / (r.den : ℝ) ^ 2 := by
      have : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos; positivity
    have ht1 : Tendsto (fun t : ℝ => -(((δ / (2 * Real.pi)) / (r.den : ℝ) ^ 2) * t⁻¹))
        (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc_pos)
    have ht2 := (Real.tendsto_exp_atBot.comp ht1).const_mul (2 * M)
    rw [mul_zero] at ht2
    refine ht2.congr fun t => ?_
    simp only [Function.comp_apply]
    congr 2; ring
  have hev_small := hrate_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_all := (hev_t.and (hev_expb.and hev_small)).and self_mem_nhdsWithin
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨t₀, ht₀_pos, ht₀_prop⟩ := hev_all
  let t₁ : ℝ := t₀ / 2
  have ht₁_pos : 0 < t₁ := half_pos ht₀_pos
  let H : ℝ → ℂ := fun t =>
    L (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) + (t : ℂ) * Complex.I))) -
      ((2 * Real.pi * b * t : ℝ) : ℂ) - (α : ℂ) * Complex.I
  have hH_exp : ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖Complex.exp (H t) - 1‖ ≤
        2 * M * Real.exp (-(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t)) ∧
      ‖Complex.exp (H t) - 1‖ < 1 / 2 := by
    intro t ht0 htt1
    have hmem : dist t 0 < t₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      dsimp [t₁] at htt1; linarith
    obtain ⟨⟨⟨hg_ne, hquot⟩, hexpb, hsm⟩, _⟩ := ht₀_prop hmem ht0
    let h := 2 * Real.pi * t
    have hz_eq : Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) + (t : ℂ) * Complex.I)) =
        ξ * (Real.exp (-h) : ℂ) := by
      dsimp only [ξ, h]
      rw [mul_add, Complex.exp_add, Complex.ofReal_exp]
      congr 2; push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination 2 * (Real.pi : ℂ) * (t : ℂ) * hI2
    have hz_ball : ξ * (Real.exp (-h) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hξn : ‖ξ‖ = 1 := by
        dsimp only [ξ]
        rw [show (2 * Real.pi * Complex.I * (r : ℂ)) = (((2 * Real.pi * (r : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hξn, one_mul, Real.exp_lt_one_iff]
      have : 0 < h := mul_pos h2pi_pos ht0
      linarith
    have hfg_t : f (ξ * (Real.exp (-h) : ℂ)) / g (ξ * (Real.exp (-h) : ℂ)) =
        Complex.exp (L (ξ * (Real.exp (-h) : ℂ))) := by
      rw [hfg _ hz_ball, mul_div_cancel_right₀ _ hg_ne]
    have hden_eq : a * (Real.exp (b * h) : ℂ) =
        Complex.exp (((2 * Real.pi * b * t : ℝ) : ℂ) + (α : ℂ) * Complex.I) := by
      rw [ha_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; dsimp only [h]; push_cast; ring
    have hden_norm : ‖a * (Real.exp (b * h) : ℂ)‖ = Real.exp (b * h) := by
      rw [norm_mul, ha, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hden_ne : a * (Real.exp (b * h) : ℂ) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hden_norm]; exact (Real.exp_pos _).ne')
    have hexpH : Complex.exp (H t) =
        (f (ξ * (Real.exp (-h) : ℂ)) / g (ξ * (Real.exp (-h) : ℂ))) / (a * (Real.exp (b * h) : ℂ)) := by
      dsimp only [H]
      rw [hz_eq, hfg_t, hden_eq, sub_sub, Complex.exp_sub]
    have hdiff_norm : ‖Complex.exp (H t) - 1‖ =
        ‖f (ξ * (Real.exp (-h) : ℂ)) / g (ξ * (Real.exp (-h) : ℂ)) - a * (Real.exp (b * h) : ℂ)‖ /
          Real.exp (b * h) := by
      rw [hexpH, div_sub_one hden_ne, norm_div, hden_norm]
    have hrate_eq : -(δ / (r.den : ℝ) ^ 2) * h⁻¹ = -(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t) := by
      dsimp only [h]; field_simp [Real.pi_ne_zero, ht0.ne', (Nat.cast_pos.mpr r.pos).ne']
    have hle : ‖Complex.exp (H t) - 1‖ ≤
        2 * M * Real.exp (-(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t)) := by
      rw [hdiff_norm, ← hrate_eq]
      calc ‖f (ξ * (Real.exp (-h) : ℂ)) / g (ξ * (Real.exp (-h) : ℂ)) - a * (Real.exp (b * h) : ℂ)‖ /
              Real.exp (b * h)
          ≤ (M * Real.exp (-(δ / (r.den : ℝ) ^ 2) * h⁻¹)) / (1 / 2) :=
            div_le_div₀ (by positivity) hquot (by norm_num) hexpb
        _ = 2 * M * Real.exp (-(δ / (r.den : ℝ) ^ 2) * h⁻¹) := by ring
    exact ⟨hle, hle.trans_lt hsm⟩
  -- Continuity of (H t - log (exp (H t))) / (2πi) on Ioc 0 t₁ forces constant integer k₀!
  let ψ : ℝ → ℂ := fun t => (H t - Complex.log (Complex.exp (H t))) / (2 * Real.pi * Complex.I)
  have hψ_int : ∀ t ∈ Ioc (0 : ℝ) t₁, ∃ k : ℤ, ψ t = (k : ℂ) := by
    intro t ht
    have hlt := (hH_exp t ht.1 ht.2).2
    have hne : Complex.exp (H t) ≠ 0 := Complex.exp_ne_zero _
    have hexp_eq : Complex.exp (H t) = Complex.exp (Complex.log (Complex.exp (H t))) :=
      (Complex.exp_log hne).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    refine ⟨k, ?_⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hsub : H t - Complex.log (Complex.exp (H t)) = (k : ℂ) * (2 * Real.pi * Complex.I) :=
      sub_eq_of_eq_add' hk
    dsimp only [ψ]
    rw [hsub]
    field_simp [h2piI]
  have hψ_cont : ContinuousOn ψ (Ioc 0 t₁) := by
    have hH_cont : ContinuousOn H (Ioc 0 t₁) := by
      have hexp_cont : ContinuousOn
          (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) + (t : ℂ) * Complex.I)))
          (Ioc 0 t₁) := by fun_prop
      have hL_comp : ContinuousOn
          (fun t : ℝ => L (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) + (t : ℂ) * Complex.I))))
          (Ioc 0 t₁) :=
        hL.continuousOn.comp hexp_cont fun t ht => by
          rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
          simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.ratCast_re, Complex.ratCast_im]
          nlinarith [Real.pi_pos, ht.1]
      exact (hL_comp.sub (by fun_prop)).sub continuousOn_const
    have hlog_cont : ContinuousOn (fun t => Complex.log (Complex.exp (H t))) (Ioc 0 t₁) := by
      intro t ht
      have hslit : Complex.exp (H t) ∈ Complex.slitPlane := by
        left
        have hlt := (hH_exp t ht.1 ht.2).2
        have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hlt.le)).1
        simp only [Complex.sub_re, Complex.one_re] at hre
        linarith
      exact ContinuousAt.comp_continuousWithinAt (f := fun s => Complex.exp (H s))
        (Complex.hasDerivAt_log hslit).continuousAt
        ((Complex.continuous_exp.comp_continuousOn hH_cont) t ht)
    exact (hH_cont.sub hlog_cont).div_const _
  obtain ⟨k₀, hk₀⟩ := hψ_int t₁ ⟨ht₁_pos, le_rfl⟩
  have hψ_const : ∀ t ∈ Ioc (0 : ℝ) t₁, ψ t = (k₀ : ℂ) := by
    intro t ht
    obtain ⟨k, hk⟩ := hψ_int t ht
    by_contra hne
    have hkne : (k : ℝ) ≠ (k₀ : ℝ) := by
      intro heq; apply hne; rw [hk]; exact_mod_cast heq
    have hre_cont : ContinuousOn (fun s => (ψ s).re) (uIcc t t₁) :=
      Complex.continuous_re.comp_continuousOn (hψ_cont.mono (by
        rw [uIcc_of_le ht.2]
        exact fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩))
    have hval_t : (ψ t).re = (k : ℝ) := by rw [hk]; simp
    have hval_t1 : (ψ t₁).re = (k₀ : ℝ) := by rw [hk₀]; simp
    have hex_half : ∃ y : ℝ, y ∈ uIcc ((ψ t).re) ((ψ t₁).re) ∧ ¬ ∃ m : ℤ, (m : ℝ) = y := by
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · refine ⟨(k : ℝ) + 1 / 2, ?_, ?_⟩
        · rw [hval_t, hval_t1, uIcc_of_le hlt.le]
          have hstep : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast hlt)
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨m, hm⟩
          have h1 : (k : ℤ) < m := by exact_mod_cast (by linarith : (k : ℝ) < (m : ℝ))
          have h2 : m < (k : ℤ) + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (k : ℝ) + 1)
          omega
      · refine ⟨(k₀ : ℝ) + 1 / 2, ?_, ?_⟩
        · rw [hval_t, hval_t1, uIcc_comm, uIcc_of_le hgt.le]
          have hstep : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by
            exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast hgt)
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨m, hm⟩
          have h1 : (k₀ : ℤ) < m := by exact_mod_cast (by linarith : (k₀ : ℝ) < (m : ℝ))
          have h2 : m < (k₀ : ℤ) + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (k₀ : ℝ) + 1)
          omega
    obtain ⟨y, hy_mem, hy_not_int⟩ := hex_half
    obtain ⟨s, hs_uicc, hs_eq⟩ := intermediate_value_uIcc hre_cont hy_mem
    have hs_ioc : s ∈ Ioc (0 : ℝ) t₁ := by
      rw [uIcc_of_le ht.2] at hs_uicc
      exact ⟨ht.1.trans_le hs_uicc.1, hs_uicc.2⟩
    obtain ⟨m, hm⟩ := hψ_int s hs_ioc
    exact hy_not_int ⟨m, by dsimp only at hs_eq; rw [← hs_eq, hm]; simp⟩
  -- Conclude with A = α + 2π k₀, B = 2π b, C = 4 M, t₀ = t₁!
  refine ⟨α + 2 * Real.pi * (k₀ : ℝ), 2 * Real.pi * b, 4 * M, t₁, by positivity, ht₁_pos, fun t ht0 htt1 => ?_⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hψt := hψ_const t ⟨ht0, htt1⟩
  have hdiff : H t - Complex.log (Complex.exp (H t)) = (k₀ : ℂ) * (2 * Real.pi * Complex.I) :=
    (div_eq_iff h2piI).mp hψt
  have hgoal_eq : L (Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) + (t : ℂ) * Complex.I))) -
      (((2 * Real.pi * b) * t : ℝ) : ℂ) - ((α + 2 * Real.pi * (k₀ : ℝ) : ℝ) : ℂ) * Complex.I =
      Complex.log (Complex.exp (H t)) := by
    have hAcast : ((α + 2 * Real.pi * (k₀ : ℝ) : ℝ) : ℂ) * Complex.I =
        (α : ℂ) * Complex.I + (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hBcast : (((2 * Real.pi * b) * t : ℝ) : ℂ) = ((2 * Real.pi * b * t : ℝ) : ℂ) := rfl
    rw [hAcast, hBcast]
    dsimp only [H] at hdiff
    linear_combination hdiff
  rw [hgoal_eq]
  obtain ⟨hle, hlt⟩ := hH_exp t ht0 htt1
  calc ‖Complex.log (Complex.exp (H t))‖
      ≤ 2 * ‖Complex.exp (H t) - 1‖ := norm_clog_le_two_mul_sub_one hlt.le
    _ ≤ 2 * (2 * M * Real.exp (-(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t))) :=
        mul_le_mul_of_nonneg_left hle zero_le_two
    _ = 4 * M * Real.exp (-(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t)) := by ring

/-- Lemma 3.2: Dirichlet cusp bringing a reduced rational `r` into view with `Y ≥ 1/5`. -/
private lemma part3_dirichlet_cusp (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hy_half : y ≤ 1 / 2) :
    ∃ (r : ℚ) (θ X Y : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi ∧ 1 / 5 ≤ Y ∧
      ∀ W : ℂ, 0 < W.im →
        (((x : ℂ) + (y : ℂ) * mobiusRot θ W) - (r : ℂ)) *
          ((((r.den : ℝ) ^ 2 : ℝ) : ℂ) * ((X : ℂ) + (Y : ℂ) * W)) = -1 := by
  let Q : ℕ := Nat.ceil (1 / Real.sqrt y)
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hQ_ge : 1 / Real.sqrt y ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q := by
    have : (0 : ℝ) < (Q : ℝ) := (by positivity : (0 : ℝ) < 1 / Real.sqrt y).trans_le hQ_ge
    exact_mod_cast this
  have hQ_lt : (Q : ℝ) < 1 / Real.sqrt y + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1_le_inv_sq : 1 ≤ 1 / Real.sqrt y := by
    rw [le_div_iff₀ hsq_pos, one_mul]
    have : Real.sqrt y ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    simpa using this
  have hQ_le : (Q : ℝ) ≤ 2 / Real.sqrt y := by
    have : 2 / Real.sqrt y = 1 / Real.sqrt y + 1 / Real.sqrt y := by ring
    linarith
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le x hQ_pos
  let c : ℝ := r.den
  have hc_pos : 0 < c := Nat.cast_pos.mpr r.pos
  have hc_le : c ≤ Q := Nat.cast_le.mpr hr_den
  let u : ℝ := (x - (r : ℝ)) / y
  let s : ℝ := Real.sqrt (u ^ 2 + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hu_le_s : |u / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
    have : |u| ^ 2 ≤ s ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
    nlinarith [abs_nonneg u]
  let θ : ℝ := Real.arccos (u / s)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = u / s := Real.cos_arccos (abs_le.mp hu_le_s).1 (abs_le.mp hu_le_s).2
  have hsin : Real.sin θ = 1 / s := by
    rw [Real.sin_arccos]
    have h1 : 1 - (u / s) ^ 2 = (1 / s) ^ 2 := by
      have hs2 : s ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
      field_simp [hs_pos.ne']; linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  let X : ℝ := -u / (c ^ 2 * y * (u ^ 2 + 1))
  let Y : ℝ := 1 / (c ^ 2 * y * (u ^ 2 + 1))
  have hY_ge : 1 / 5 ≤ Y := by
    have h1 : c * |x - (r : ℝ)| ≤ 1 / (Q : ℝ) := by
      have hQ1 : (Q : ℝ) ≤ (Q : ℝ) + 1 := by linarith
      have hden_pos : 0 < ((Q : ℝ) + 1) * c := by positivity
      have hle1 : |x - (r : ℝ)| ≤ 1 / ((Q : ℝ) * c) := by
        refine hr_approx.trans ?_
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      rw [le_div_iff₀ (by positivity)] at hle1 ⊢
      linarith
    have h2 : c ^ 2 * (x - (r : ℝ)) ^ 2 ≤ y := by
      have hsq : (c * |x - (r : ℝ)|) ^ 2 ≤ (1 / (Q : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hq2 : (1 / (Q : ℝ)) ^ 2 ≤ y := by
        have hq : 1 / (Q : ℝ) ≤ Real.sqrt y := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hsq_pos] at hQ_ge
          linarith
        calc (1 / (Q : ℝ)) ^ 2 ≤ (Real.sqrt y) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
          _ = y := Real.sq_sqrt hy0.le
      have heq : (c * |x - (r : ℝ)|) ^ 2 = c ^ 2 * (x - (r : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    have h3 : c ^ 2 * y ^ 2 ≤ 4 * y := by
      have hc2 : c ^ 2 ≤ (2 / Real.sqrt y) ^ 2 := pow_le_pow_left₀ hc_pos.le (hc_le.trans hQ_le) 2
      have h4 : (2 / Real.sqrt y) ^ 2 = 4 / y := by
        rw [div_pow, Real.sq_sqrt hy0.le]; norm_num
      rw [h4] at hc2
      have := mul_le_mul_of_nonneg_right hc2 (sq_nonneg y)
      have hcan : (4 / y) * y ^ 2 = 4 * y := by field_simp [hy0.ne']
      linarith
    have hden_eq : c ^ 2 * y * (u ^ 2 + 1) = (c ^ 2 * (x - (r : ℝ)) ^ 2 + c ^ 2 * y ^ 2) / y := by
      dsimp only [u]; field_simp [hy0.ne']
    have hden_le : c ^ 2 * y * (u ^ 2 + 1) ≤ 5 := by
      rw [hden_eq, div_le_iff₀ hy0]; linarith
    dsimp only [Y]
    exact one_div_le_one_div_of_le (by positivity) hden_le
  refine ⟨r, θ, X, Y, hθ0, hθpi, hY_ge, fun W hW => ?_⟩
  have hden := mobiusRot_den_ne_zero θ hW
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hu2_c : ((u ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hK_eq : mobiusRot θ W = ((u : ℂ) * W + 1) / (-W + (u : ℂ)) := by
    unfold mobiusRot
    simp only [hcos, hsin, Complex.ofReal_div, Complex.ofReal_one]
    have hWu_ne : -W + (u : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    field_simp [hs_c, hWu_ne]
  have hWu_ne : -W + (u : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have h1 : ((x : ℂ) + (y : ℂ) * mobiusRot θ W) - (r : ℂ) =
      (y : ℂ) * ((u : ℂ) ^ 2 + 1) / (-W + (u : ℂ)) := by
    rw [hK_eq]
    have hxr : (x : ℂ) - (r : ℂ) = (y : ℂ) * (u : ℂ) := by
      dsimp only [u]; push_cast; field_simp [hy_c]
    have hl : (x : ℂ) + (y : ℂ) * (((u : ℂ) * W + 1) / (-W + (u : ℂ))) - (r : ℂ) =
        ((x : ℂ) - (r : ℂ)) + (y : ℂ) * (((u : ℂ) * W + 1) / (-W + (u : ℂ))) := by ring
    rw [hl, hxr]
    field_simp [hWu_ne]
    ring
  have h2 : (((r.den : ℝ) ^ 2 : ℝ) : ℂ) * ((X : ℂ) + (Y : ℂ) * W) =
      (W - (u : ℂ)) / ((y : ℂ) * ((u : ℂ) ^ 2 + 1)) := by
    dsimp only [X, Y, c]
    push_cast
    have hu2' : (u : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast hu2_c
    field_simp [hc_c, hy_c, hu2']
    ring
  rw [h1, h2]
  have hu2' : (u : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast hu2_c
  field_simp [hWu_ne, hy_c, hu2']
  ring

/-- Lemma 3.3: From `|Re R W| ≤ M (1 + ‖W‖^2)^5` on `Im W > 1/4`, derive
`‖deriv R W‖ ≤ 2048 * M * (1 + ‖W‖^2)^5` and polynomial growth of `R` on `Im W ≥ 1/2`. -/
private lemma part3_harmonic_deriv_and_poly {R : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (hR_diff : DifferentiableOn ℂ R {W : ℂ | 1 / 4 < W.im})
    (hR_re : ∀ W : ℂ, 1 / 4 < W.im → |(R W).re| ≤ M * (1 + ‖W‖ ^ 2) ^ 5) :
    (∀ W : ℂ, 1 / 2 ≤ W.im → ‖deriv R W‖ ≤ 2048 * M * (1 + ‖W‖ ^ 2) ^ 5) ∧
    (∃ C_poly : ℝ, 0 ≤ C_poly ∧ ∀ W : ℂ, 1 / 2 ≤ W.im → ‖R W‖ ≤ C_poly * (1 + ‖W‖) ^ 11) := by
  have hderiv : ∀ W : ℂ, 1 / 2 ≤ W.im → ‖deriv R W‖ ≤ 2048 * M * (1 + ‖W‖ ^ 2) ^ 5 := by
    intro W hW
    let F : ℂ → ℂ := fun ζ => R (W + ζ) - R W
    have hF_diff : DifferentiableOn ℂ F (ball 0 (1 / 4)) := by
      refine (hR_diff.comp ((differentiableOn_const W).add differentiableOn_id) ?_).sub
        (differentiableOn_const _)
      intro ζ hζ
      change 1 / 4 < (W + ζ).im
      have hζn : ‖ζ‖ < 1 / 4 := mem_ball_zero_iff.mp hζ
      have him : |ζ.im| < 1 / 4 := (Complex.abs_im_le_norm ζ).trans_lt hζn
      simp only [Complex.add_im]
      linarith [(abs_lt.mp him).1]
    have hF0 : F 0 = 0 := by simp [F]
    let M_W : ℝ := 128 * M * (1 + ‖W‖ ^ 2) ^ 5
    have hM_W_pos : 0 < M_W := by dsimp [M_W]; positivity
    have hF_re : MapsTo F (ball 0 (1 / 4)) {z : ℂ | z.re ≤ M_W} := by
      intro ζ hζ
      have hζn : ‖ζ‖ < 1 / 4 := mem_ball_zero_iff.mp hζ
      have him_ζ : 1 / 4 < (W + ζ).im := by
        have him : |ζ.im| < 1 / 4 := (Complex.abs_im_le_norm ζ).trans_lt hζn
        simp only [Complex.add_im]; linarith [(abs_lt.mp him).1]
      have h1 : 1 + ‖W + ζ‖ ^ 2 ≤ 2 * (1 + ‖W‖ ^ 2) := by
        have hn : ‖W + ζ‖ ≤ ‖W‖ + 1 / 4 := (norm_add_le W ζ).trans (by linarith)
        have hsq : ‖W + ζ‖ ^ 2 ≤ (‖W‖ + 1 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg (‖W‖ - 1 / 4)]
      have hpow : (1 + ‖W + ζ‖ ^ 2) ^ 5 ≤ 32 * (1 + ‖W‖ ^ 2) ^ 5 := by
        calc (1 + ‖W + ζ‖ ^ 2) ^ 5 ≤ (2 * (1 + ‖W‖ ^ 2)) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
          _ = 32 * (1 + ‖W‖ ^ 2) ^ 5 := by ring
      have hb1 := (abs_le.mp (hR_re (W + ζ) him_ζ)).2
      have hb2 := (abs_le.mp (hR_re W (by linarith))).1
      change (R (W + ζ) - R W).re ≤ M_W
      rw [Complex.sub_re]
      have h3 : M * (1 + ‖W + ζ‖ ^ 2) ^ 5 ≤ 32 * M * (1 + ‖W‖ ^ 2) ^ 5 := by
        have := mul_le_mul_of_nonneg_left hpow hM.le; linarith
      have h4 : 0 ≤ M * (1 + ‖W‖ ^ 2) ^ 5 := by positivity
      dsimp only [M_W]; linarith
    have hF_bd : ∀ ζ ∈ sphere (0 : ℂ) (1 / 8), ‖F ζ‖ ≤ 2 * M_W := by
      intro ζ hζ
      rw [mem_sphere_zero_iff_norm] at hζ
      have hbc := Complex.borelCaratheodory_zero hM_W_pos hF_diff hF_re
        (by norm_num : (0 : ℝ) < 1 / 4)
        (mem_ball_zero_iff.mpr (by rw [hζ]; norm_num)) hF0
      rw [hζ] at hbc
      have heq : 2 * M_W * (1 / 8) / (1 / 4 - 1 / 8) = 2 * M_W := by ring
      linarith
    have hdc : DiffContOnCl ℂ F (ball 0 (1 / 8)) :=
      ⟨hF_diff.mono (ball_subset_ball (by norm_num)),
        hF_diff.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))⟩
    have hci := hdc.deriv_eq_smul_circleIntegral (by norm_num : (0 : ℝ) < 1 / 8)
    have hd_eq : deriv F 0 = deriv R W := by
      have hRd : HasDerivAt R (deriv R W) W :=
        (hR_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (by change 1 / 4 < W.im; linarith))).hasDerivAt
      have h1 : HasDerivAt (fun ζ : ℂ => W + ζ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add W
      have h2 : HasDerivAt F (deriv R W) 0 := by
        have hRd' : HasDerivAt R (deriv R W) (W + 0) := by simpa using hRd
        simpa [F] using (hRd'.comp 0 h1).sub_const (R W)
      exact h2.deriv
    rw [hd_eq] at hci
    have hnorm_ci := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := (1 / 8 : ℝ))
      (C := (2 * M_W) / (1 / 8) ^ 2) (by norm_num)
      (f := fun z : ℂ => (1 / (z - 0) ^ 2) • F z) fun z hz => by
        have hzn : ‖z‖ = 1 / 8 := mem_sphere_zero_iff_norm.mp hz
        rw [sub_zero, smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hzn]
        have hle := hF_bd z hz
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hle (by positivity)
    have hnorm_rhs : ‖((2 * Real.pi * Complex.I : ℂ) • deriv R W)‖ = 2 * Real.pi * ‖deriv R W‖ := by
      rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [← hci] at hnorm_rhs
    have h1 : 2 * Real.pi * ‖deriv R W‖ ≤ 2 * Real.pi * (1 / 8) * ((2 * M_W) / (1 / 8) ^ 2) := by
      rw [← hnorm_rhs]; exact hnorm_ci
    have h2 : 2 * Real.pi * (1 / 8) * ((2 * M_W) / (1 / 8) ^ 2) = 2 * Real.pi * (16 * M_W) := by ring
    have h3 : ‖deriv R W‖ ≤ 16 * M_W :=
      le_of_mul_le_mul_left (by linarith : (2 * Real.pi) * ‖deriv R W‖ ≤ (2 * Real.pi) * (16 * M_W))
        (by positivity)
    dsimp only [M_W] at h3
    linarith
  refine ⟨hderiv, ‖R Complex.I‖ + 2048 * M * 2 ^ 15, by positivity, fun W hW => ?_⟩
  let S : Set ℂ := {z : ℂ | 1 / 2 ≤ z.im} ∩ closedBall 0 (max 1 ‖W‖)
  have hS_conv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_closedBall 0 _)
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change 1 / 2 ≤ (a • w₁ + b • w₂).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    nlinarith [show 1 / 2 ≤ w₁.im from hw₁, show 1 / 2 ≤ w₂.im from hw₂]
  have hI_S : Complex.I ∈ S := ⟨by simp; norm_num, by rw [mem_closedBall_zero_iff, Complex.norm_I]; exact le_max_left _ _⟩
  have hW_S : W ∈ S := ⟨hW, by rw [mem_closedBall_zero_iff]; exact le_max_right _ _⟩
  have hdiff_S : ∀ z ∈ S, DifferentiableAt ℂ R z := fun z hz =>
    hR_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by change 1 / 4 < z.im; linarith [show 1 / 2 ≤ z.im from hz.1]))
  have hbound_S : ∀ z ∈ S, ‖deriv R z‖ ≤ 2048 * M * (1 + (max 1 ‖W‖) ^ 2) ^ 5 := by
    intro z hz
    refine (hderiv z hz.1).trans ?_
    have hzn : ‖z‖ ≤ max 1 ‖W‖ := mem_closedBall_zero_iff.mp hz.2
    gcongr
  have hmvt := hS_conv.norm_image_sub_le_of_norm_deriv_le hdiff_S hbound_S hI_S hW_S
  have hsub : ‖R W‖ ≤ ‖R Complex.I‖ + ‖W - Complex.I‖ * (2048 * M * (1 + (max 1 ‖W‖) ^ 2) ^ 5) := by
    have := norm_le_norm_sub_add (R W) (R Complex.I)
    linarith [mul_comm (2048 * M * (1 + (max 1 ‖W‖) ^ 2) ^ 5) ‖W - Complex.I‖]
  have hWI : ‖W - Complex.I‖ ≤ 1 + ‖W‖ := by
    calc ‖W - Complex.I‖ ≤ ‖W‖ + ‖Complex.I‖ := norm_sub_le _ _
      _ = 1 + ‖W‖ := by rw [Complex.norm_I]; ring
  have hmax_le : max 1 ‖W‖ ≤ 1 + ‖W‖ := max_le (by linarith [norm_nonneg W]) (by linarith)
  have h1sq : 1 + (max 1 ‖W‖) ^ 2 ≤ 2 * (1 + ‖W‖) ^ 2 := by
    have h1 : (max 1 ‖W‖) ^ 2 ≤ (1 + ‖W‖) ^ 2 := pow_le_pow_left₀ (by positivity) hmax_le 2
    nlinarith [norm_nonneg W]
  have hpow5 : (1 + (max 1 ‖W‖) ^ 2) ^ 5 ≤ 2 ^ 5 * (1 + ‖W‖) ^ 10 := by
    calc (1 + (max 1 ‖W‖) ^ 2) ^ 5 ≤ (2 * (1 + ‖W‖) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) h1sq 5
      _ = 2 ^ 5 * (1 + ‖W‖) ^ 10 := by ring
  have hge1 : 1 ≤ (1 + ‖W‖) ^ 11 := one_le_pow₀ (by linarith [norm_nonneg W])
  have hterm2 : ‖W - Complex.I‖ * (2048 * M * (1 + (max 1 ‖W‖) ^ 2) ^ 5) ≤
      (2048 * M * 2 ^ 15) * (1 + ‖W‖) ^ 11 := by
    calc ‖W - Complex.I‖ * (2048 * M * (1 + (max 1 ‖W‖) ^ 2) ^ 5)
        ≤ (1 + ‖W‖) * (2048 * M * (2 ^ 5 * (1 + ‖W‖) ^ 10)) :=
          mul_le_mul hWI (mul_le_mul_of_nonneg_left hpow5 (by positivity)) (by positivity) (by positivity)
      _ = (2048 * M * 2 ^ 5) * (1 + ‖W‖) ^ 11 := by ring
      _ ≤ (2048 * M * 2 ^ 15) * (1 + ‖W‖) ^ 11 := by
          have : 0 ≤ 2048 * M * (1 + ‖W‖) ^ 11 := by positivity
          nlinarith [show (2 : ℝ) ^ 5 ≤ 2 ^ 15 by norm_num]
  calc ‖R W‖ ≤ ‖R Complex.I‖ + (2048 * M * 2 ^ 15) * (1 + ‖W‖) ^ 11 := by linarith
    _ ≤ ‖R Complex.I‖ * (1 + ‖W‖) ^ 11 + (2048 * M * 2 ^ 15) * (1 + ‖W‖) ^ 11 := by
        nlinarith [norm_nonneg (R Complex.I)]
    _ = (‖R Complex.I‖ + 2048 * M * 2 ^ 15) * (1 + ‖W‖) ^ 11 := by ring

/-- Stage 1+2 of Step 3: Quadrant Phragmén–Lindelöf + Cauchy derivative bound (n-dependent). -/
private lemma part3_pl_quadrant_decay {R : ℂ → ℂ} {σ C_poly C_line u_star : ℝ}
    (hσ : 0 < σ) (hCp : 0 ≤ C_poly) (hCl : 0 ≤ C_line)
    (hR_diff : DifferentiableOn ℂ R {W : ℂ | 1 / 4 < W.im})
    (hR_poly : ∀ W : ℂ, 1 / 2 ≤ W.im → ‖R W‖ ≤ C_poly * (1 + ‖W‖) ^ 11)
    (hR_line : ∀ T : ℝ, 1 / 2 ≤ T → ‖R ((u_star : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C_line * Real.exp (-σ * T)) :
    let w0 : ℂ := (u_star : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
    ∃ K_n : ℝ, 0 ≤ K_n ∧
      (∀ W' : ℂ, 1 / 2 ≤ W'.im →
        ‖R W'‖ ≤ K_n * (1 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * W'.im)) ∧
      (∀ W' : ℂ, 1 ≤ W'.im →
        ‖deriv R W'‖ ≤ 2 * K_n * Real.exp (σ / 2) * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * W'.im)) := by
  -- Stage 1: Quadrant Phragmén–Lindelöf on Φ(z) = exp(-iσ(z + u_star + i/2)) * R(z + u_star + i/2) / (z + i)^12
  let w0 : ℂ := (u_star : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  let Φ : ℂ → ℂ := fun z =>
    Complex.exp (-Complex.I * (σ : ℂ) * (z + w0)) * R (z + w0) / (z + Complex.I) ^ 12
  have hzI_ge1 : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖z + Complex.I‖ := by
    intro z hz
    calc (1 : ℝ) ≤ z.im + 1 := by linarith
      _ = |(z + Complex.I).im| := by simp [abs_of_nonneg (by linarith : 0 ≤ z.im + 1)]
      _ ≤ ‖z + Complex.I‖ := Complex.abs_im_le_norm _
  have hzI_ne : ∀ z : ℂ, 0 ≤ z.im → z + Complex.I ≠ 0 := fun z hz =>
    norm_ne_zero_iff.mp (by linarith [hzI_ge1 z hz])
  have hΦ_diff : DifferentiableOn ℂ Φ {z : ℂ | -(1 / 4) < z.im} := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-Complex.I * (σ : ℂ) * (z + w0)))
        {z : ℂ | -(1 / 4) < z.im} :=
      ((differentiable_const _).mul (differentiable_id.add (differentiable_const _))).cexp.differentiableOn
    have h2 : DifferentiableOn ℂ (fun z : ℂ => R (z + w0)) {z : ℂ | -(1 / 4) < z.im} :=
      hR_diff.comp (differentiable_id.add (differentiable_const _)).differentiableOn fun z hz => by
        change 1 / 4 < (z + w0).im
        simp only [w0, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        linarith [show -(1 / 4) < z.im from hz]
    have h3 : DifferentiableOn ℂ (fun z : ℂ => (z + Complex.I) ^ 12) {z : ℂ | -(1 / 4) < z.im} :=
      ((differentiable_id.add (differentiable_const _)).pow 12).differentiableOn
    refine (h1.mul h2).div h3 fun z hz => pow_ne_zero 12 ?_
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith [show -(1 / 4) < z.im from hz]
  -- Norm bound on Φ(z) for 0 ≤ z.im: ‖Φ z‖ ≤ exp(σ/2) * C_poly * (1 + ‖w0‖ + ‖z‖)^11 * exp(σ * ‖z‖)
  have hΦ_growth : ∀ z : ℂ, 0 ≤ z.im →
      ‖Φ z‖ ≤ Real.exp (σ / 2) * C_poly * (1 + ‖w0‖ + ‖z‖) ^ 11 * Real.exp (σ * ‖z‖) := by
    intro z hz
    have hzw_im : 1 / 2 ≤ (z + w0).im := by
      simp only [w0, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]; linarith
    have hexp_n : ‖Complex.exp (-Complex.I * (σ : ℂ) * (z + w0))‖ = Real.exp (σ * (z.im + 1 / 2)) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [w0, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
      ring
    have hden_ge1 : 1 ≤ ‖z + Complex.I‖ ^ 12 := one_le_pow₀ (hzI_ge1 z hz)
    have hR_le : ‖R (z + w0)‖ ≤ C_poly * (1 + ‖w0‖ + ‖z‖) ^ 11 := by
      refine (hR_poly (z + w0) hzw_im).trans ?_
      have hn : 1 + ‖z + w0‖ ≤ 1 + ‖w0‖ + ‖z‖ := by
        have := norm_add_le z w0; linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 11) hCp
    have hexp_le : Real.exp (σ * (z.im + 1 / 2)) ≤ Real.exp (σ / 2) * Real.exp (σ * ‖z‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have him_le : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
      nlinarith
    dsimp only [Φ]
    rw [norm_div, norm_mul, norm_pow, hexp_n]
    refine (div_le_self (by positivity) hden_ge1).trans ?_
    calc Real.exp (σ * (z.im + 1 / 2)) * ‖R (z + w0)‖
        ≤ (Real.exp (σ / 2) * Real.exp (σ * ‖z‖)) * (C_poly * (1 + ‖w0‖ + ‖z‖) ^ 11) :=
          mul_le_mul hexp_le hR_le (norm_nonneg _) (by positivity)
      _ = Real.exp (σ / 2) * C_poly * (1 + ‖w0‖ + ‖z‖) ^ 11 * Real.exp (σ * ‖z‖) := by ring
  -- Exponential order c = 1 < 2 on upper half-plane (hence both quadrants!)
  have hΦ_exp_uhp : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖Φ z‖ ≤ B * Real.exp ((σ + 1) * ‖z‖ ^ (1 : ℝ)) := by
    let B0 : ℝ := Real.exp (σ / 2) * C_poly * (2 ^ 11 * ((1 + ‖w0‖) ^ 11 + (Nat.factorial 11 : ℝ)))
    refine ⟨B0, fun z hz => ?_⟩
    rw [Real.rpow_one]
    have hpow11 : (1 + ‖w0‖ + ‖z‖) ^ 11 ≤ 2 ^ 11 * ((1 + ‖w0‖) ^ 11 + ‖z‖ ^ 11) := by
      rcases le_total (1 + ‖w0‖) ‖z‖ with h | h
      · have h1 : 1 + ‖w0‖ + ‖z‖ ≤ 2 * ‖z‖ := by linarith
        have h2 : (1 + ‖w0‖ + ‖z‖) ^ 11 ≤ (2 * ‖z‖) ^ 11 := pow_le_pow_left₀ (by positivity) h1 11
        have h3 : (2 * ‖z‖) ^ 11 = 2 ^ 11 * ‖z‖ ^ 11 := by ring
        have h4 : 0 ≤ (1 + ‖w0‖) ^ 11 := by positivity
        nlinarith
      · have h1 : 1 + ‖w0‖ + ‖z‖ ≤ 2 * (1 + ‖w0‖) := by linarith
        have h2 : (1 + ‖w0‖ + ‖z‖) ^ 11 ≤ (2 * (1 + ‖w0‖)) ^ 11 := pow_le_pow_left₀ (by positivity) h1 11
        have h3 : (2 * (1 + ‖w0‖)) ^ 11 = 2 ^ 11 * (1 + ‖w0‖) ^ 11 := by ring
        have h4 : 0 ≤ ‖z‖ ^ 11 := by positivity
        nlinarith
    have hzn11 : ‖z‖ ^ 11 ≤ (Nat.factorial 11 : ℝ) * Real.exp ‖z‖ := by
      have h := Real.pow_div_factorial_le_exp ‖z‖ (norm_nonneg z) 11
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    have hge1 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
    have hsum_le : (1 + ‖w0‖) ^ 11 + ‖z‖ ^ 11 ≤
        ((1 + ‖w0‖) ^ 11 + (Nat.factorial 11 : ℝ)) * Real.exp ‖z‖ := by
      nlinarith [pow_nonneg (show 0 ≤ 1 + ‖w0‖ by positivity) 11]
    calc ‖Φ z‖ ≤ Real.exp (σ / 2) * C_poly * (1 + ‖w0‖ + ‖z‖) ^ 11 * Real.exp (σ * ‖z‖) := hΦ_growth z hz
      _ ≤ Real.exp (σ / 2) * C_poly * (2 ^ 11 * (((1 + ‖w0‖) ^ 11 + (Nat.factorial 11 : ℝ)) * Real.exp ‖z‖)) *
            Real.exp (σ * ‖z‖) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_pos _).le
          exact hpow11.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = B0 * Real.exp ((σ + 1) * ‖z‖) := by
          rw [show (σ + 1) * ‖z‖ = ‖z‖ + σ * ‖z‖ by ring, Real.exp_add]; dsimp only [B0]; ring
  -- Bound on the real axis z = x : ℝ
  let K_re : ℝ := Real.exp (σ / 2) * C_poly * (2 * (1 + ‖w0‖)) ^ 11
  have hΦ_re : ∀ x : ℝ, ‖Φ (x : ℂ)‖ ≤ K_re := by
    intro x
    have h1 : ‖(x : ℂ) + Complex.I‖ ≥ 1 := hzI_ge1 (x : ℂ) (by simp)
    have h2 : |x| ≤ ‖(x : ℂ) + Complex.I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
      simpa using this
    have hden : 1 + |x| ≤ 2 * ‖(x : ℂ) + Complex.I‖ := by linarith
    have hnum : 1 + ‖(x : ℂ) + w0‖ ≤ (1 + ‖w0‖) * (1 + |x|) := by
      have htri : ‖(x : ℂ) + w0‖ ≤ |x| + ‖w0‖ := by
        simpa [Complex.norm_real] using norm_add_le (x : ℂ) w0
      nlinarith [abs_nonneg x, norm_nonneg w0]
    have hpow : (1 + ‖(x : ℂ) + w0‖) ^ 11 ≤ (2 * (1 + ‖w0‖)) ^ 11 * ‖(x : ℂ) + Complex.I‖ ^ 12 := by
      have h11 : (1 + ‖(x : ℂ) + w0‖) ^ 11 ≤ ((1 + ‖w0‖) * (2 * ‖(x : ℂ) + Complex.I‖)) ^ 11 :=
        pow_le_pow_left₀ (by positivity) (hnum.trans (mul_le_mul_of_nonneg_left hden (by positivity))) 11
      have h12 : ‖(x : ℂ) + Complex.I‖ ^ 11 ≤ ‖(x : ℂ) + Complex.I‖ ^ 12 :=
        pow_le_pow_right₀ h1 (by norm_num)
      calc (1 + ‖(x : ℂ) + w0‖) ^ 11
          ≤ (2 * (1 + ‖w0‖)) ^ 11 * ‖(x : ℂ) + Complex.I‖ ^ 11 := by
            convert h11 using 1; ring
        _ ≤ (2 * (1 + ‖w0‖)) ^ 11 * ‖(x : ℂ) + Complex.I‖ ^ 12 :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
    have hexp_n : ‖Complex.exp (-Complex.I * (σ : ℂ) * ((x : ℂ) + w0))‖ = Real.exp (σ / 2) := by
      rw [Complex.norm_exp]; congr 1
      simp only [w0, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
      ring
    have hxw_im : 1 / 2 ≤ ((x : ℂ) + w0).im := by
      simp only [w0, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]; linarith
    dsimp only [Φ]
    rw [norm_div, norm_mul, norm_pow, hexp_n, div_le_iff₀ (pow_pos (by linarith) 12)]
    calc Real.exp (σ / 2) * ‖R ((x : ℂ) + w0)‖
        ≤ Real.exp (σ / 2) * (C_poly * (1 + ‖(x : ℂ) + w0‖) ^ 11) :=
          mul_le_mul_of_nonneg_left (hR_poly _ hxw_im) (Real.exp_pos _).le
      _ ≤ Real.exp (σ / 2) * (C_poly * ((2 * (1 + ‖w0‖)) ^ 11 * ‖(x : ℂ) + Complex.I‖ ^ 12)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hCp) (Real.exp_pos _).le
      _ = K_re * ‖(x : ℂ) + Complex.I‖ ^ 12 := by dsimp only [K_re]; ring
  -- Bound on the positive imaginary axis z = y * I (y ≥ 0)
  have hΦ_im : ∀ y : ℝ, 0 ≤ y → ‖Φ ((y : ℂ) * Complex.I)‖ ≤ C_line := by
    intro y hy
    have harg : (y : ℂ) * Complex.I + w0 = (u_star : ℂ) + ((y + 1 / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [w0]; push_cast; ring
    have hexp_n : ‖Complex.exp (-Complex.I * (σ : ℂ) * ((y : ℂ) * Complex.I + w0))‖ =
        Real.exp (σ * (y + 1 / 2)) := by
      rw [Complex.norm_exp]; congr 1
      simp only [w0, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
      ring
    have hden_ge1 : 1 ≤ ‖(y : ℂ) * Complex.I + Complex.I‖ ^ 12 :=
      one_le_pow₀ (hzI_ge1 _ (by simp [hy]))
    dsimp only [Φ]
    rw [norm_div, norm_mul, norm_pow, hexp_n, harg]
    refine (div_le_self (by positivity) hden_ge1).trans ?_
    calc Real.exp (σ * (y + 1 / 2)) * ‖R ((u_star : ℂ) + ((y + 1 / 2 : ℝ) : ℂ) * Complex.I)‖
        ≤ Real.exp (σ * (y + 1 / 2)) * (C_line * Real.exp (-σ * (y + 1 / 2))) :=
          mul_le_mul_of_nonneg_left (hR_line (y + 1 / 2) (by linarith)) (Real.exp_pos _).le
      _ = C_line := by
          rw [mul_comm C_line, ← mul_assoc, ← Real.exp_add, show σ * (y + 1 / 2) + -σ * (y + 1 / 2) = 0 by ring,
            Real.exp_zero, one_mul]
  -- Apply quadrant_I and quadrant_II!
  let K_n : ℝ := max K_re C_line
  have hK_n_nn : 0 ≤ K_n := le_trans hCl (le_max_right _ _)
  obtain ⟨B_exp, hB_exp⟩ := hΦ_exp_uhp
  have hΦ_bd : ∀ z : ℂ, 0 ≤ z.im → ‖Φ z‖ ≤ K_n := by
    intro z hz
    rcases le_total 0 z.re with hre | hre
    · have hdc : DiffContOnCl ℂ Φ (Ioi 0 ×ℂ Ioi 0) :=
        ⟨hΦ_diff.mono (fun w hw => by change -(1 / 4) < w.im; linarith [show 0 < w.im from hw.2]),
          hΦ_diff.continuousOn.mono fun w hw => by
            have hcl : closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) = Ici 0 ×ℂ Ici 0 := by
              rw [closure_reProdIm, closure_Ioi]
            rw [hcl] at hw
            change -(1 / 4) < w.im; linarith [show 0 ≤ w.im from hw.2]⟩
      have hO : ∃ c < (2 : ℝ), ∃ B,
          Φ =O[cobounded ℂ ⊓ 𝓟 (Ioi 0 ×ℂ Ioi 0)] fun w => Real.exp (B * ‖w‖ ^ c) := by
        refine ⟨1, by norm_num, σ + 1, Asymptotics.IsBigO.of_bound (max B_exp 0) ?_⟩
        refine Filter.eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (hB_exp w (le_of_lt hw.2)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      exact PhragmenLindelof.quadrant_I hdc hO
        (fun x _ => (hΦ_re x).trans (le_max_left _ _))
        (fun y hy => (hΦ_im y hy).trans (le_max_right _ _)) hre hz
    · have hdc : DiffContOnCl ℂ Φ (Iio 0 ×ℂ Ioi 0) :=
        ⟨hΦ_diff.mono (fun w hw => by change -(1 / 4) < w.im; linarith [show 0 < w.im from hw.2]),
          hΦ_diff.continuousOn.mono fun w hw => by
            have hcl : closure (Iio (0 : ℝ) ×ℂ Ioi (0 : ℝ)) = Iic 0 ×ℂ Ici 0 := by
              rw [closure_reProdIm, closure_Iio, closure_Ioi]
            rw [hcl] at hw
            change -(1 / 4) < w.im; linarith [show 0 ≤ w.im from hw.2]⟩
      have hO : ∃ c < (2 : ℝ), ∃ B,
          Φ =O[cobounded ℂ ⊓ 𝓟 (Iio 0 ×ℂ Ioi 0)] fun w => Real.exp (B * ‖w‖ ^ c) := by
        refine ⟨1, by norm_num, σ + 1, Asymptotics.IsBigO.of_bound (max B_exp 0) ?_⟩
        refine Filter.eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (hB_exp w (le_of_lt hw.2)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      exact PhragmenLindelof.quadrant_II hdc hO
        (fun x _ => (hΦ_re x).trans (le_max_left _ _))
        (fun y hy => (hΦ_im y hy).trans (le_max_right _ _)) hre hz
  -- Deduce n-dependent exponential decay of R on Im W ≥ 1/2
  have hR_exp_n : ∀ W' : ℂ, 1 / 2 ≤ W'.im →
      ‖R W'‖ ≤ K_n * (1 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * W'.im) := by
    intro W' hW'
    let z := W' - w0
    have hzim : 0 ≤ z.im := by
      simp only [z, w0, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]; linarith
    have hbd := hΦ_bd z hzim
    have hzw : z + w0 = W' := sub_add_cancel W' w0
    have hexp_n : ‖Complex.exp (-Complex.I * (σ : ℂ) * W')‖ = Real.exp (σ * W'.im) := by
      rw [Complex.norm_exp]; congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    dsimp only [Φ] at hbd
    rw [hzw, norm_div, norm_mul, norm_pow, hexp_n, div_le_iff₀ (pow_pos (by linarith [hzI_ge1 z hzim]) 12)] at hbd
    have hzI_le : ‖z + Complex.I‖ ≤ 1 + ‖w0‖ + ‖W'‖ := by
      calc ‖z + Complex.I‖ ≤ ‖W' - w0‖ + ‖Complex.I‖ := norm_add_le _ _
        _ ≤ (‖W'‖ + ‖w0‖) + 1 := add_le_add (norm_sub_le _ _) (by rw [Complex.norm_I])
        _ = 1 + ‖w0‖ + ‖W'‖ := by ring
    have h1 := mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-σ * W'.im)).le
    rw [mul_comm (Real.exp (σ * W'.im)), mul_assoc, ← Real.exp_add,
      show σ * W'.im + -σ * W'.im = 0 by ring, Real.exp_zero, mul_one] at h1
    calc ‖R W'‖ ≤ K_n * ‖z + Complex.I‖ ^ 12 * Real.exp (-σ * W'.im) := h1
      _ ≤ K_n * (1 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * W'.im) := by
          gcongr
  -- Stage 2: Cauchy derivative bound for deriv R on Im W ≥ 1 (n-dependent)
  have hR'_exp_n : ∀ W' : ℂ, 1 ≤ W'.im →
      ‖deriv R W'‖ ≤ 2 * K_n * Real.exp (σ / 2) * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * W'.im) := by
    intro W' hW'
    have hdc : DiffContOnCl ℂ R (ball W' (1 / 2)) :=
      ⟨hR_diff.mono fun z hz => by
          have := Complex.abs_im_le_norm (z - W')
          have h1 : ‖z - W'‖ < 1 / 2 := mem_ball_iff_norm.mp hz
          simp only [Complex.sub_im] at this
          change 1 / 4 < z.im; linarith [(abs_lt.mp (this.trans_lt h1)).1],
        hR_diff.continuousOn.mono fun z hz => by
          have h1 : ‖z - W'‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hz)
          have := Complex.abs_im_le_norm (z - W')
          simp only [Complex.sub_im] at this
          change 1 / 4 < z.im; linarith [(abs_le.mp (this.trans h1)).1]⟩
    have hci := hdc.deriv_eq_smul_circleIntegral (by norm_num : (0 : ℝ) < 1 / 2)
    have hnorm_ci := circleIntegral.norm_integral_le_of_norm_le_const (c := W') (R := (1 / 2 : ℝ))
      (C := (K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2))) / (1 / 2) ^ 2)
      (by norm_num) (f := fun z : ℂ => (1 / (z - W') ^ 2) • R z) fun z hz => by
        have hzn : ‖z - W'‖ = 1 / 2 := mem_sphere_iff_norm.mp hz
        have hzim : W'.im - 1 / 2 ≤ z.im := by
          have := Complex.abs_im_le_norm (z - W')
          rw [hzn, Complex.sub_im] at this
          linarith [(abs_le.mp this).1]
        have hzn_le : ‖z‖ ≤ ‖W'‖ + 1 / 2 := by
          have := norm_sub_le z W'
          have h2 := norm_le_norm_sub_add z W'
          linarith
        have hRb := hR_exp_n z (by linarith)
        have hR_le : ‖R z‖ ≤ K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2)) := by
          calc ‖R z‖ ≤ K_n * (1 + ‖w0‖ + ‖z‖) ^ 12 * Real.exp (-σ * z.im) := hRb
            _ ≤ K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) (by linarith) 12) hK_n_nn)
                  (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
        rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hzn, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hR_le (by positivity)
    have hnorm_rhs : ‖((2 * Real.pi * Complex.I : ℂ) • deriv R W')‖ = 2 * Real.pi * ‖deriv R W'‖ := by
      rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [← hci] at hnorm_rhs
    have h1 : 2 * Real.pi * ‖deriv R W'‖ ≤
        2 * Real.pi * (1 / 2) * ((K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2))) / (1 / 2) ^ 2) := by
      rw [← hnorm_rhs]; exact hnorm_ci
    have h2 : ‖deriv R W'‖ ≤ 2 * K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2)) := by
      have hsimpl : 2 * Real.pi * (1 / 2) *
          ((K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2))) / (1 / 2) ^ 2) =
          2 * Real.pi * (2 * K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2))) := by ring
      exact le_of_mul_le_mul_left
        (by linarith : (2 * Real.pi) * ‖deriv R W'‖ ≤
          (2 * Real.pi) * (2 * K_n * (2 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * (W'.im - 1 / 2))))
        (by positivity)
    have hexp_split : Real.exp (-σ * (W'.im - 1 / 2)) = Real.exp (σ / 2) * Real.exp (-σ * W'.im) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split] at h2
    linarith
  exact ⟨K_n, hK_n_nn, hR_exp_n, hR'_exp_n⟩

/-- Stage 3 of Step 3: Right half-plane Phragmén–Lindelöf giving uniform decay of `deriv R`. -/
private lemma part3_pl_deriv_unif {R : ℂ → ℂ} {σ M K_n u_star : ℝ}
    (hM : 0 < M) (hK_n_nn : 0 ≤ K_n)
    (hR_diff : DifferentiableOn ℂ R {W : ℂ | 1 / 4 < W.im})
    (hR_deriv : ∀ W : ℂ, 1 / 2 ≤ W.im → ‖deriv R W‖ ≤ M * (1 + ‖W‖ ^ 2) ^ 5)
    (hR'_exp_n : ∀ W' : ℂ, 1 ≤ W'.im →
      ‖deriv R W'‖ ≤ 2 * K_n * Real.exp (σ / 2) *
        (2 + ‖(u_star : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I‖ + ‖W'‖) ^ 12 * Real.exp (-σ * W'.im)) :
    ∀ W' : ℂ, 1 ≤ W'.im →
      ‖deriv R W'‖ ≤ 64 * M * (1 + ‖W'‖ ^ 2) ^ 6 * Real.exp (-σ * (W'.im - 1)) := by
  let w0 : ℂ := (u_star : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  let Ψ : ℂ → ℂ := fun ζ =>
    Complex.exp ((σ : ℂ) * ζ) * deriv R (Complex.I * (ζ + 1)) / (ζ + 2) ^ 12
  have hΨ_diff : DifferentiableOn ℂ Ψ {ζ : ℂ | -(1 / 2) < ζ.re} := by
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ => Complex.exp ((σ : ℂ) * ζ)) {ζ : ℂ | -(1 / 2) < ζ.re} :=
      ((differentiable_const _).mul differentiable_id).cexp.differentiableOn
    have hR'_diff : DifferentiableOn ℂ (deriv R) {W' : ℂ | 1 / 4 < W'.im} :=
      (hR_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)).deriv.differentiableOn
    have h2 : DifferentiableOn ℂ (fun ζ : ℂ => deriv R (Complex.I * (ζ + 1))) {ζ : ℂ | -(1 / 2) < ζ.re} :=
      hR'_diff.comp ((differentiable_const _).mul (differentiable_id.add (differentiable_const _))).differentiableOn
        fun ζ hζ => by
          change 1 / 4 < (Complex.I * (ζ + 1)).im
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
            Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add]
          linarith [show -(1 / 2) < ζ.re from hζ]
    have h3 : DifferentiableOn ℂ (fun ζ : ℂ => (ζ + 2) ^ 12) {ζ : ℂ | -(1 / 2) < ζ.re} :=
      ((differentiable_id.add (differentiable_const _)).pow 12).differentiableOn
    refine (h1.mul h2).div h3 fun ζ hζ => pow_ne_zero 12 ?_
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [show -(1 / 2) < ζ.re from hζ]
  let K_rhp : ℝ := 2 * K_n * Real.exp (-(σ / 2)) * (3 + ‖w0‖) ^ 12
  have hΨ_rhp_bdd : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ψ ζ‖ ≤ K_rhp := by
    intro ζ hζ
    have hW_im : 1 ≤ (Complex.I * (ζ + 1)).im := by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add]; linarith
    have hW_im_eq : (Complex.I * (ζ + 1)).im = ζ.re + 1 := by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_add]
    have hζ2_ge2 : 2 ≤ ‖ζ + 2‖ := by
      have := Complex.abs_re_le_norm (ζ + 2)
      simp only [Complex.add_re, Complex.re_ofNat] at this
      linarith [le_abs_self (ζ.re + 2)]
    have hnum_le : 2 + ‖w0‖ + ‖Complex.I * (ζ + 1)‖ ≤ (3 + ‖w0‖) * ‖ζ + 2‖ := by
      have h1 : ‖Complex.I * (ζ + 1)‖ ≤ ‖ζ + 2‖ + 1 := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have hsub : ζ + 1 = (ζ + 2) - 1 := by ring
        rw [hsub]; exact (norm_sub_le _ _).trans (by rw [norm_one])
      nlinarith [norm_nonneg w0]
    have hexp_n : ‖Complex.exp ((σ : ℂ) * ζ)‖ = Real.exp (σ * ζ.re) := by
      rw [Complex.norm_exp]; simp
    have hbd := hR'_exp_n (Complex.I * (ζ + 1)) hW_im
    rw [hW_im_eq] at hbd
    dsimp only [Ψ]
    rw [norm_div, norm_mul, norm_pow, hexp_n, div_le_iff₀ (pow_pos (by linarith) 12)]
    have hpow12 : (2 + ‖w0‖ + ‖Complex.I * (ζ + 1)‖) ^ 12 ≤ (3 + ‖w0‖) ^ 12 * ‖ζ + 2‖ ^ 12 := by
      calc (2 + ‖w0‖ + ‖Complex.I * (ζ + 1)‖) ^ 12
          ≤ ((3 + ‖w0‖) * ‖ζ + 2‖) ^ 12 := pow_le_pow_left₀ (by positivity) hnum_le 12
        _ = (3 + ‖w0‖) ^ 12 * ‖ζ + 2‖ ^ 12 := by ring
    have hexp_can : Real.exp (σ * ζ.re) * Real.exp (σ / 2) * Real.exp (-σ * (ζ.re + 1)) =
        Real.exp (-(σ / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (σ * ζ.re) * ‖deriv R (Complex.I * (ζ + 1))‖
        ≤ Real.exp (σ * ζ.re) *
            (2 * K_n * Real.exp (σ / 2) * (2 + ‖w0‖ + ‖Complex.I * (ζ + 1)‖) ^ 12 *
              Real.exp (-σ * (ζ.re + 1))) :=
          mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = 2 * K_n * (Real.exp (σ * ζ.re) * Real.exp (σ / 2) * Real.exp (-σ * (ζ.re + 1))) *
            (2 + ‖w0‖ + ‖Complex.I * (ζ + 1)‖) ^ 12 := by ring
      _ = 2 * K_n * Real.exp (-(σ / 2)) * (2 + ‖w0‖ + ‖Complex.I * (ζ + 1)‖) ^ 12 := by
          rw [hexp_can]
      _ ≤ 2 * K_n * Real.exp (-(σ / 2)) * ((3 + ‖w0‖) ^ 12 * ‖ζ + 2‖ ^ 12) :=
          mul_le_mul_of_nonneg_left hpow12 (by positivity)
      _ = K_rhp * ‖ζ + 2‖ ^ 12 := by dsimp only [K_rhp]; ring
  have hΨ_im_axis : ∀ y : ℝ, ‖Ψ ((y : ℂ) * Complex.I)‖ ≤ M := by
    intro y
    have hW_eq : Complex.I * ((y : ℂ) * Complex.I + 1) = (-y : ℂ) + Complex.I := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (y : ℂ) * hI2
    have hW_im : 1 / 2 ≤ ((-y : ℂ) + Complex.I).im := by simp; norm_num
    have hW_norm_sq : 1 + ‖(-y : ℂ) + Complex.I‖ ^ 2 = 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hden_sq : ‖(y : ℂ) * Complex.I + 2‖ ^ 2 = 4 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hpow_le : (1 + ‖(-y : ℂ) + Complex.I‖ ^ 2) ^ 5 ≤ ‖(y : ℂ) * Complex.I + 2‖ ^ 12 := by
      rw [hW_norm_sq, show ‖(y : ℂ) * Complex.I + 2‖ ^ 12 = (‖(y : ℂ) * Complex.I + 2‖ ^ 2) ^ 6 by ring,
        hden_sq]
      calc (2 + y ^ 2) ^ 5 ≤ (4 + y ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ ≤ (4 + y ^ 2) ^ 6 := pow_le_pow_right₀ (by nlinarith [sq_nonneg y]) (by norm_num)
    have hexp_n : ‖Complex.exp ((σ : ℂ) * ((y : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    dsimp only [Ψ]
    rw [norm_div, norm_mul, norm_pow, hexp_n, one_mul, hW_eq]
    have hden_pos : 0 < ‖(y : ℂ) * Complex.I + 2‖ ^ 12 := by
      rw [show ‖(y : ℂ) * Complex.I + 2‖ ^ 12 = (‖(y : ℂ) * Complex.I + 2‖ ^ 2) ^ 6 by ring, hden_sq]
      positivity
    rw [div_le_iff₀ hden_pos]
    exact (hR_deriv _ hW_im).trans (mul_le_mul_of_nonneg_left hpow_le hM.le)
  have hΨ_unif : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖Ψ ζ‖ ≤ M := by
    intro ζ hζ
    have hdc : DiffContOnCl ℂ Ψ {z : ℂ | 0 < z.re} :=
      ⟨hΨ_diff.mono fun z hz => by change -(1 / 2) < z.re; linarith [show 0 < z.re from hz],
        hΨ_diff.continuousOn.mono fun z hz => by
          have hcl : closure {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} :=
            closure_minimal (fun w (hw : 0 < w.re) => le_of_lt hw)
              (isClosed_le continuous_const Complex.continuous_re)
          change -(1 / 2) < z.re; linarith [show 0 ≤ z.re from hcl hz]⟩
    have hexp_O : ∃ c < (2 : ℝ), ∃ B,
        Ψ =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
      refine ⟨1, by norm_num, 1, Asymptotics.IsBigO.of_bound (max K_rhp 0) ?_⟩
      refine Filter.eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.rpow_one]
      calc ‖Ψ z‖ ≤ K_rhp := hΨ_rhp_bdd z (le_of_lt hz)
        _ ≤ max K_rhp 0 := le_max_left _ _
        _ ≤ max K_rhp 0 * Real.exp ‖z‖ :=
            le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (norm_nonneg z))
    have hre_bdd : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖Ψ (x : ℂ)‖) := by
      refine ⟨K_rhp, eventually_map.mpr ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact hΨ_rhp_bdd (x : ℂ) (by simpa using hx)
    exact PhragmenLindelof.right_half_plane_of_bounded_on_real hdc hexp_O hre_bdd hΨ_im_axis hζ
  intro W' hW'
  let ζ : ℂ := -Complex.I * W' - 1
  have hζ_re : ζ.re = W'.im - 1 := by
    simp only [ζ, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.one_re]; ring
  have hIζ1 : Complex.I * (ζ + 1) = W' := by
    dsimp only [ζ]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -W' * hI2
  have hζ2_sq : ‖ζ + 2‖ ^ 2 ≤ 2 * (1 + ‖W'‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [ζ, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [sq_nonneg (W'.im - 1)]
  have hbd := hΨ_unif ζ (by rw [hζ_re]; linarith)
  have hexp_n : ‖Complex.exp ((σ : ℂ) * ζ)‖ = Real.exp (σ * (W'.im - 1)) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hζ_re]
  have hζ2_pos : 0 < ‖ζ + 2‖ := norm_pos_iff.mpr fun h0 => by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this
    linarith
  dsimp only [Ψ] at hbd
  rw [norm_div, norm_mul, norm_pow, hexp_n, hIζ1, div_le_iff₀ (pow_pos hζ2_pos 12)] at hbd
  have h1 := mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-σ * (W'.im - 1))).le
  rw [mul_comm (Real.exp (σ * (W'.im - 1))), mul_assoc, ← Real.exp_add,
    show σ * (W'.im - 1) + -σ * (W'.im - 1) = 0 by ring, Real.exp_zero, mul_one] at h1
  have hpow12 : ‖ζ + 2‖ ^ 12 ≤ 64 * (1 + ‖W'‖ ^ 2) ^ 6 := by
    rw [show ‖ζ + 2‖ ^ 12 = (‖ζ + 2‖ ^ 2) ^ 6 by ring]
    calc (‖ζ + 2‖ ^ 2) ^ 6 ≤ (2 * (1 + ‖W'‖ ^ 2)) ^ 6 := pow_le_pow_left₀ (by positivity) hζ2_sq 6
      _ = 64 * (1 + ‖W'‖ ^ 2) ^ 6 := by ring
  calc ‖deriv R W'‖ ≤ M * ‖ζ + 2‖ ^ 12 * Real.exp (-σ * (W'.im - 1)) := h1
    _ ≤ M * (64 * (1 + ‖W'‖ ^ 2) ^ 6) * Real.exp (-σ * (W'.im - 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow12 hM.le) (Real.exp_pos _).le
    _ = 64 * M * (1 + ‖W'‖ ^ 2) ^ 6 * Real.exp (-σ * (W'.im - 1)) := by ring

/-- Helper for Stage 4: vertical limit `R (W + L * I) → 0` as `L → +∞`. -/
private lemma part3_pl_vertical_tendsto_zero {R : ℂ → ℂ} {σ K_n : ℝ} {w0 W : ℂ}
    (hσ : 0 < σ) (hK_n_nn : 0 ≤ K_n) (hW : 1 ≤ W.im)
    (hR_exp_n : ∀ W' : ℂ, 1 / 2 ≤ W'.im →
      ‖R W'‖ ≤ K_n * (1 + ‖w0‖ + ‖W'‖) ^ 12 * Real.exp (-σ * W'.im)) :
    Tendsto (fun L : ℝ => R (W + (L : ℂ) * Complex.I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let c₀ : ℝ := 1 + ‖w0‖ + ‖W‖
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hmaj : Tendsto (fun L : ℝ => K_n * (c₀ + L) ^ 12 * Real.exp (-σ * (W.im + L)))
      atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun L : ℝ => (c₀ + L) ^ 12 * Real.exp (-(σ * L))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ 12 * Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12
      have h2 : Tendsto (fun L : ℝ => σ * (c₀ + L)) atTop atTop :=
        tendsto_atTop.mpr fun b => (eventually_ge_atTop (b / σ)).mono fun L hL => by
          have hmul := mul_le_mul_of_nonneg_left hL hσ.le
          rw [mul_div_cancel₀ _ hσ.ne'] at hmul
          nlinarith
      have h3 := (h1.comp h2).const_mul (Real.exp (σ * c₀) / σ ^ 12)
      rw [mul_zero] at h3
      refine h3.congr fun L => ?_
      simp only [Function.comp_apply, mul_pow]
      have hex : Real.exp (σ * c₀) * Real.exp (-(σ * (c₀ + L))) = Real.exp (-(σ * L)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hσ12 : σ ^ 12 ≠ 0 := pow_ne_zero 12 hσ.ne'
      rw [← hex]
      have hcan : Real.exp (σ * c₀) / σ ^ 12 * (σ ^ 12 * (c₀ + L) ^ 12 * Real.exp (-(σ * (c₀ + L)))) =
          (c₀ + L) ^ 12 * (Real.exp (σ * c₀) * Real.exp (-(σ * (c₀ + L)))) := by
        set P : ℝ := (c₀ + L) ^ 12
        field_simp [hσ12]
      exact hcan
    have h4 := hpow_lim.const_mul (K_n * Real.exp (-σ * W.im))
    rw [mul_zero] at h4
    refine h4.congr fun L => ?_
    have hex : Real.exp (-σ * W.im) * Real.exp (-(σ * L)) = Real.exp (-σ * (W.im + L)) := by
      rw [← Real.exp_add]; congr 1; ring
    set P : ℝ := (c₀ + L) ^ 12
    rw [← hex]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  have hbd := hR_exp_n (W + (L : ℂ) * Complex.I) (by simp; linarith)
  have hnorm : 1 + ‖w0‖ + ‖W + (L : ℂ) * Complex.I‖ ≤ c₀ + L := by
    dsimp only [c₀]
    calc 1 + ‖w0‖ + ‖W + (L : ℂ) * Complex.I‖
        ≤ 1 + ‖w0‖ + (‖W‖ + ‖(L : ℂ) * Complex.I‖) := by linarith [norm_add_le W ((L : ℂ) * Complex.I)]
      _ = 1 + ‖w0‖ + ‖W‖ + L := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL, Complex.norm_I, mul_one]; ring
  have him : (W + (L : ℂ) * Complex.I).im = W.im + L := by simp
  rw [him] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 12) hK_n_nn) (Real.exp_pos _).le)

/-- Lemma 3.4 (Step 3): Two-stage Phragmén–Lindelöf + vertical integration eliminating all `n`-dependent constants. -/
private lemma part3_phragmen_lindelof {R : ℂ → ℂ} {σ M C_poly C_line u_star : ℝ}
    (hσ : 0 < σ) (hM : 0 < M) (hCp : 0 ≤ C_poly) (hCl : 0 ≤ C_line)
    (hR_diff : DifferentiableOn ℂ R {W : ℂ | 1 / 4 < W.im})
    (hR_deriv : ∀ W : ℂ, 1 / 2 ≤ W.im → ‖deriv R W‖ ≤ M * (1 + ‖W‖ ^ 2) ^ 5)
    (hR_poly : ∀ W : ℂ, 1 / 2 ≤ W.im → ‖R W‖ ≤ C_poly * (1 + ‖W‖) ^ 11)
    (hR_line : ∀ T : ℝ, 1 / 2 ≤ T → ‖R ((u_star : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C_line * Real.exp (-σ * T))
    {W : ℂ} (hW : 1 ≤ W.im) :
    ‖R W‖ ≤ (524288 / σ) * (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) *
      M * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (W.im - 1)) := by
  let w0 : ℂ := (u_star : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  obtain ⟨K_n, hK_n_nn, hR_exp_n, hR'_exp_n⟩ :=
    part3_pl_quadrant_decay hσ hCp hCl hR_diff hR_poly hR_line
  have hR'_unif := part3_pl_deriv_unif hM hK_n_nn hR_diff hR_deriv hR'_exp_n
  -- Stage 4: Integrate vertically from W to W + i * L and let L → +∞!
  have hstep_L : ∀ L : ℝ, 0 ≤ L →
      ‖R (W + (L : ℂ) * Complex.I) - R W‖ ≤
        (524288 / σ) * (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) *
          M * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (W.im - 1)) := by
    intro L hL
    have hftc : ∫ t in (0 : ℝ)..L, Complex.I * deriv R (W + (t : ℂ) * Complex.I) =
        R (W + (L : ℂ) * Complex.I) - R W := by
      have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) L,
          HasDerivAt (fun s : ℝ => R (W + (s : ℂ) * Complex.I))
            (Complex.I * deriv R (W + (t : ℂ) * Complex.I)) t := by
        intro t ht
        rw [uIcc_of_le hL] at ht
        have him : 1 / 4 < (W + (t : ℂ) * Complex.I).im := by simp; linarith [ht.1]
        have hRd : HasDerivAt R (deriv R (W + (t : ℂ) * Complex.I)) (W + (t : ℂ) * Complex.I) :=
          (hR_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => W + (s : ℂ) * Complex.I) Complex.I t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) t :=
            (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
          simpa using h1.const_add W
        simpa [Function.comp_def, smul_eq_mul] using hRd.scomp t hlin
      have hcont_d : ContinuousOn (fun t : ℝ => Complex.I * deriv R (W + (t : ℂ) * Complex.I)) (uIcc 0 L) := by
        have hR'_cont : ContinuousOn (deriv R) {W' : ℂ | 1 / 4 < W'.im} :=
          (hR_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)).deriv.continuousOn
        refine continuousOn_const.mul (hR'_cont.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun t ht => ?_)
        rw [uIcc_of_le hL] at ht
        change 1 / 4 < (W + (t : ℂ) * Complex.I).im; simp; linarith [ht.1]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t (hcont_d.intervalIntegrable)
      simpa using h
    rw [← hftc]
    let A_W : ℝ := 4096 * M * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (W.im - 1)) *
      (64 * (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12))
    have hpt : ∀ t ∈ Ioc (0 : ℝ) L,
        ‖Complex.I * deriv R (W + (t : ℂ) * Complex.I)‖ ≤ A_W * Real.exp (-(σ / 2) * t) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbd := hR'_unif (W + (t : ℂ) * Complex.I) (by simp; linarith)
      have hnorm_wt : 1 + ‖W + (t : ℂ) * Complex.I‖ ^ 2 ≤ 2 * (1 + ‖W‖ ^ 2) * (1 + t ^ 2) := by
        have hn : ‖W + (t : ℂ) * Complex.I‖ ≤ ‖W‖ + t := by
          calc ‖W + (t : ℂ) * Complex.I‖ ≤ ‖W‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = ‖W‖ + t := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, Complex.norm_I, mul_one]
        have hsq : ‖W + (t : ℂ) * Complex.I‖ ^ 2 ≤ 2 * ‖W‖ ^ 2 + 2 * t ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖W‖ - t)]
        nlinarith [sq_nonneg ‖W‖, sq_nonneg t]
      have hpow6 : (1 + ‖W + (t : ℂ) * Complex.I‖ ^ 2) ^ 6 ≤ 64 * (1 + ‖W‖ ^ 2) ^ 6 * (1 + t ^ 2) ^ 6 := by
        calc (1 + ‖W + (t : ℂ) * Complex.I‖ ^ 2) ^ 6
            ≤ (2 * (1 + ‖W‖ ^ 2) * (1 + t ^ 2)) ^ 6 := pow_le_pow_left₀ (by positivity) hnorm_wt 6
          _ = 64 * (1 + ‖W‖ ^ 2) ^ 6 * (1 + t ^ 2) ^ 6 := by ring
      have ht12 : (1 + t ^ 2) ^ 6 ≤ 64 * (1 + t ^ 12) := by
        rcases le_total t 1 with h | h
        · have h1 : (1 + t ^ 2) ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by nlinarith) 6
          nlinarith [pow_nonneg ht0 12]
        · have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith
          have h2 : (1 + t ^ 2) ^ 6 ≤ (2 * t ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
          have h3 : (2 * t ^ 2) ^ 6 = 64 * t ^ 12 := by ring
          linarith
      have hexp12 : 1 + t ^ 12 ≤ (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) * Real.exp ((σ / 2) * t) := by
        have hfac := Real.pow_div_factorial_le_exp ((σ / 2) * t) (by positivity) 12
        rw [div_le_iff₀ (by positivity), mul_pow] at hfac
        have hmul := mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ (2 / σ) ^ 12 by positivity)
        have hcan : (2 / σ) ^ 12 * ((σ / 2) ^ 12 * t ^ 12) = t ^ 12 := by
          rw [← mul_assoc, ← mul_pow]
          have h1 : (2 / σ) * (σ / 2) = 1 := by field_simp [hσ.ne']
          rw [h1, one_pow, one_mul]
        rw [hcan] at hmul
        have hge1 : 1 ≤ Real.exp ((σ / 2) * t) := Real.one_le_exp (by positivity)
        nlinarith
      have him_eq : (W + (t : ℂ) * Complex.I).im - 1 = (W.im - 1) + t := by simp; ring
      have hexp_split : Real.exp (-σ * ((W.im - 1) + t)) =
          Real.exp (-σ * (W.im - 1)) * Real.exp (-σ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_half : Real.exp ((σ / 2) * t) * Real.exp (-σ * t) = Real.exp (-(σ / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [him_eq, hexp_split] at hbd
      calc ‖deriv R (W + (t : ℂ) * Complex.I)‖
          ≤ 64 * M * (64 * (1 + ‖W‖ ^ 2) ^ 6 * (64 * ((1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) *
              Real.exp ((σ / 2) * t)))) * (Real.exp (-σ * (W.im - 1)) * Real.exp (-σ * t)) := by
            refine hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
            exact hpow6.trans (mul_le_mul_of_nonneg_left (ht12.trans (mul_le_mul_of_nonneg_left hexp12 (by positivity))) (by positivity))
        _ = A_W * (Real.exp ((σ / 2) * t) * Real.exp (-σ * t)) := by dsimp only [A_W]; ring
        _ = A_W * Real.exp (-(σ / 2) * t) := by rw [hexp_half]
    have hint_exp : ∫ t in (0 : ℝ)..L, A_W * Real.exp (-(σ / 2) * t) ≤ A_W * (2 / σ) := by
      have hderiv_e : ∀ t ∈ uIcc (0 : ℝ) L,
          HasDerivAt (fun s : ℝ => -(2 / σ) * Real.exp (-(σ / 2) * s)) (Real.exp (-(σ / 2) * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => -(σ / 2) * s) (-(σ / 2)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(σ / 2))
        have h2 := (h1.exp).const_mul (-(2 / σ))
        have hcan : -(2 / σ) * (Real.exp (-(σ / 2) * t) * -(σ / 2)) = Real.exp (-(σ / 2) * t) := by
          field_simp [hσ.ne']
        rwa [hcan] at h2
      have hftc_e := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_e
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul, hftc_e]
      simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
      have hpos : 0 < (2 / σ) * Real.exp (-(σ / 2) * L) := by positivity
      have hAW_nn : 0 ≤ A_W := by dsimp only [A_W]; positivity
      nlinarith
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hL (ae_of_all volume hpt)
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    calc ‖∫ t in (0 : ℝ)..L, Complex.I * deriv R (W + (t : ℂ) * Complex.I)‖
        ≤ ∫ t in (0 : ℝ)..L, A_W * Real.exp (-(σ / 2) * t) := hnorm_le
      _ ≤ A_W * (2 / σ) := hint_exp
      _ = (524288 / σ) * (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) *
            M * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (W.im - 1)) := by dsimp only [A_W]; ring
  have hlim_0 : Tendsto (fun L : ℝ => R (W + (L : ℂ) * Complex.I)) atTop (𝓝 0) :=
    part3_pl_vertical_tendsto_zero hσ hK_n_nn hW hR_exp_n
  have hnorm_lim : Tendsto (fun L : ℝ => ‖R (W + (L : ℂ) * Complex.I) - R W‖) atTop (𝓝 ‖R W‖) := by
    have h1 := tendsto_norm.comp (hlim_0.sub (tendsto_const_nhds (x := R W)))
    simpa [Function.comp_def, zero_sub, norm_neg] using h1
  exact le_of_tendsto hnorm_lim (eventually_ge_atTop (0 : ℝ) |>.mono hstep_L)

/-- Helper for Lemma 3.5: Per-scale uniform Phragmén–Lindelöf bound at scale `(x_0, y_0)`. -/
private lemma part3_per_k_bound {f g L : ℂ → ℂ} {δ x₀ y₀ : ℝ} (hδ : 0 < δ)
    (hL : AnalyticOnNhd ℂ L (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (L z) * g z)
    (hcusp : ∀ k : ℕ, 0 < k → ∀ ξ : ℂ, IsPrimitiveRoot ξ k →
      ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ b M : ℝ, 0 ≤ M ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0,
          let z := ξ * (Real.exp (-h) : ℂ)
          g z ≠ 0 ∧ ‖f z / g z - a * (Real.exp (b * h) : ℂ)‖ ≤
            M * Real.exp (-(δ / (k : ℝ) ^ 2) * h⁻¹))
    (hy0 : 0 < y₀) (hy_half : y₀ ≤ 1 / 2)
    (hV_ne : (L (Complex.exp (2 * Real.pi * Complex.I * ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)))).re ≠ 0)
    (hvn_bdd : ∀ z : ℂ, 0 < z.im →
      |(L (Complex.exp (2 * Real.pi * Complex.I * ((x₀ : ℂ) + (y₀ : ℂ) * z)))).re /
        (L (Complex.exp (2 * Real.pi * Complex.I * ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)))).re| ≤
        2000 * (1 + ‖z‖ ^ 2) * (1 + 1 / z.im ^ 3)) :
    let σ : ℝ := δ / (10 * Real.pi)
    let C_pl : ℝ := (524288 / σ) * (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) * (2048 * 2210000)
    ∃ (θ β : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi ∧
      ∀ W : ℂ, 1 ≤ W.im →
        |(L (Complex.exp (2 * Real.pi * Complex.I * ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)))).re /
          (L (Complex.exp (2 * Real.pi * Complex.I * ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)))).re -
          β * (mobiusRot θ W).im| ≤
        C_pl * (1 + |β|) * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (W.im - 1)) := by
  let G : ℂ → ℂ := fun τ => L (Complex.exp (2 * Real.pi * Complex.I * τ))
  have hG_diff : DifferentiableOn ℂ G {τ : ℂ | 0 < τ.im} := by
    refine hL.differentiableOn.comp ((differentiable_const _).mul differentiable_id).cexp.differentiableOn
      fun τ hτ => ?_
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith [Real.pi_pos, show 0 < τ.im from hτ]
  let σ : ℝ := δ / (10 * Real.pi)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let C_pl : ℝ := (524288 / σ) * (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) * (2048 * 2210000)
  obtain ⟨r, θ, X, Y, hθ0, hθpi, hY_ge, hdir⟩ := part3_dirichlet_cusp x₀ hy0 hy_half
  obtain ⟨A, B, C_c, t₀, hCc0, ht₀_pos, hcexp⟩ := part3_cusp_expansion hδ hL hfg hcusp r
  let d : ℝ := (G ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).re
  have hd_ne : d ≠ 0 := hV_ne
  let β : ℝ := B * y₀ / d
  let R : ℂ → ℂ := fun W =>
    (G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W) - (A : ℂ) * Complex.I +
      Complex.I * (B : ℂ) * (((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W) - (r : ℂ))) / (d : ℂ)
  have hR_re : ∀ W : ℂ, (R W).re =
      (G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)).re / d - β * (mobiusRot θ W).im := by
    intro W
    dsimp only [R, β]
    rw [Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_im]
    field_simp [hd_ne]
    ring
  have hR_diff : DifferentiableOn ℂ R {W : ℂ | 1 / 4 < W.im} := by
    have hK_diff : DifferentiableOn ℂ (mobiusRot θ) {W : ℂ | 1 / 4 < W.im} :=
      (mobiusRot_differentiableOn θ).mono fun W hW => by change 0 < W.im; linarith [show 1 / 4 < W.im from hW]
    have hτ_diff : DifferentiableOn ℂ (fun W => (x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W) {W : ℂ | 1 / 4 < W.im} :=
      (differentiableOn_const _).add ((differentiableOn_const _).mul hK_diff)
    have hG_comp : DifferentiableOn ℂ (fun W => G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)) {W : ℂ | 1 / 4 < W.im} :=
      hG_diff.comp hτ_diff fun W hW => by
        change 0 < ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W).im
        simp [mul_pos hy0 (mobiusRot_mem_uhp θ (by linarith [show 1 / 4 < W.im from hW]))]
    exact ((hG_comp.sub (differentiableOn_const _)).add
      ((differentiableOn_const _).mul (hτ_diff.sub (differentiableOn_const _)))).div_const _
  have hR_re_bd : ∀ W : ℂ, 1 / 4 < W.im →
      |(R W).re| ≤ (2210000 * (1 + |β|)) * (1 + ‖W‖ ^ 2) ^ 5 := by
    intro W hW
    have hW0 : 0 < W.im := by linarith
    have hK0 : 0 < (mobiusRot θ W).im := mobiusRot_mem_uhp θ hW0
    have hK_norm : ‖mobiusRot θ W‖ ≤ 4 * (1 + ‖W‖ ^ 2) := by
      have h1 := mobiusRot_norm_le θ hW0
      have h2 : (‖W‖ ^ 2 + 1) / W.im ≤ (‖W‖ ^ 2 + 1) / (1 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hW.le
      linarith
    have hK_inv : 1 / (mobiusRot θ W).im ≤ 4 * (1 + ‖W‖ ^ 2) := by
      have h1 := mobiusRot_inv_im_le θ hW0
      have h2 : (‖W‖ ^ 2 + 1) / W.im ≤ (‖W‖ ^ 2 + 1) / (1 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hW.le
      linarith
    have h1 : 1 + ‖mobiusRot θ W‖ ^ 2 ≤ 17 * (1 + ‖W‖ ^ 2) ^ 2 := by
      have hsq : ‖mobiusRot θ W‖ ^ 2 ≤ (4 * (1 + ‖W‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hK_norm 2
      have hge1 : 1 ≤ (1 + ‖W‖ ^ 2) ^ 2 := one_le_pow₀ (by linarith [sq_nonneg ‖W‖])
      nlinarith
    have h2 : 1 + 1 / (mobiusRot θ W).im ^ 3 ≤ 65 * (1 + ‖W‖ ^ 2) ^ 3 := by
      have hcub : 1 / (mobiusRot θ W).im ^ 3 ≤ (4 * (1 + ‖W‖ ^ 2)) ^ 3 := by
        rw [show 1 / (mobiusRot θ W).im ^ 3 = (1 / (mobiusRot θ W).im) ^ 3 by ring]
        exact pow_le_pow_left₀ (by positivity) hK_inv 3
      have hge1 : 1 ≤ (1 + ‖W‖ ^ 2) ^ 3 := one_le_pow₀ (by linarith [sq_nonneg ‖W‖])
      nlinarith
    have hvn := hvn_bdd (mobiusRot θ W) hK0
    have hvn_le : |(G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)).re / d| ≤
        2210000 * (1 + ‖W‖ ^ 2) ^ 5 := by
      calc |(G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)).re / d|
          ≤ 2000 * (1 + ‖mobiusRot θ W‖ ^ 2) * (1 + 1 / (mobiusRot θ W).im ^ 3) := hvn
        _ ≤ 2000 * (17 * (1 + ‖W‖ ^ 2) ^ 2) * (65 * (1 + ‖W‖ ^ 2) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
        _ = 2210000 * (1 + ‖W‖ ^ 2) ^ 5 := by ring
    have hKim_le : (mobiusRot θ W).im ≤ 4 * (1 + ‖W‖ ^ 2) ^ 5 := by
      have hge : 1 + ‖W‖ ^ 2 ≤ (1 + ‖W‖ ^ 2) ^ 5 :=
        le_self_pow₀ (by linarith [sq_nonneg ‖W‖]) (by norm_num)
      have := ((le_abs_self _).trans (Complex.abs_im_le_norm (mobiusRot θ W))).trans hK_norm
      linarith
    rw [hR_re]
    calc |(G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)).re / d - β * (mobiusRot θ W).im|
        ≤ |(G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)).re / d| + |β * (mobiusRot θ W).im| :=
          abs_sub _ _
      _ = |(G ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ W)).re / d| + |β| * (mobiusRot θ W).im := by
          rw [abs_mul, abs_of_pos hK0]
      _ ≤ 2210000 * (1 + ‖W‖ ^ 2) ^ 5 + |β| * (4 * (1 + ‖W‖ ^ 2) ^ 5) :=
          add_le_add hvn_le (mul_le_mul_of_nonneg_left hKim_le (abs_nonneg _))
      _ ≤ (2210000 * (1 + |β|)) * (1 + ‖W‖ ^ 2) ^ 5 := by
          nlinarith [abs_nonneg β, pow_nonneg (show 0 ≤ 1 + ‖W‖ ^ 2 by positivity) 5]
  obtain ⟨hR_deriv, C_poly, hCp0, hR_poly⟩ :=
    part3_harmonic_deriv_and_poly (by positivity : 0 < 2210000 * (1 + |β|)) hR_diff hR_re_bd
  let u_star : ℝ := -X / Y
  have hY_pos : 0 < Y := by linarith
  have hc_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hline_tail : ∀ T : ℝ, max (1 / 2) (1 / ((r.den : ℝ) ^ 2 * Y * t₀)) ≤ T →
      ‖R ((u_star : ℂ) + (T : ℂ) * Complex.I)‖ ≤ (C_c / |d|) * Real.exp (-σ * T) := by
    intro T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hT)
    let t : ℝ := 1 / ((r.den : ℝ) ^ 2 * Y * T)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_le : t ≤ t₀ := by
      dsimp only [t]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / ((r.den : ℝ) ^ 2 * Y * t₀) ≤ T := (le_max_right _ _).trans hT
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have hdirT := hdir ((u_star : ℂ) + (T : ℂ) * Complex.I) (by simp [hT_pos])
    have hXYT : (X : ℂ) + (Y : ℂ) * ((u_star : ℂ) + (T : ℂ) * Complex.I) =
        ((Y * T : ℝ) : ℂ) * Complex.I := by
      dsimp only [u_star]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hY_pos.ne']; ring
    rw [hXYT] at hdirT
    have hfac_ne : (((r.den : ℝ) ^ 2 : ℝ) : ℂ) * (((Y * T : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)
    have hτ_sub : ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ ((u_star : ℂ) + (T : ℂ) * Complex.I)) - (r : ℂ) =
        (t : ℂ) * Complex.I := by
      have h1 : ((x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ ((u_star : ℂ) + (T : ℂ) * Complex.I)) - (r : ℂ) =
          -1 / ((((r.den : ℝ) ^ 2 : ℝ) : ℂ) * (((Y * T : ℝ) : ℂ) * Complex.I)) :=
        eq_div_of_mul_eq hfac_ne hdirT
      rw [h1]
      dsimp only [t]; push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne', Complex.ofReal_ne_zero.mpr hY_pos.ne',
        Complex.ofReal_ne_zero.mpr hT_pos.ne', Complex.I_ne_zero]
      linear_combination -hI2
    have hτ_eq : (x₀ : ℂ) + (y₀ : ℂ) * mobiusRot θ ((u_star : ℂ) + (T : ℂ) * Complex.I) =
        (r : ℂ) + (t : ℂ) * Complex.I := by linear_combination hτ_sub
    have hR_val : R ((u_star : ℂ) + (T : ℂ) * Complex.I) =
        (G ((r : ℂ) + (t : ℂ) * Complex.I) - ((B * t : ℝ) : ℂ) - (A : ℂ) * Complex.I) / (d : ℂ) := by
      dsimp only [R]; rw [hτ_sub, hτ_eq]
      congr 1; push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (B : ℂ) * (t : ℂ) * hI2
    rw [hR_val, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hce := hcexp t ht_pos ht_le
    have hrate : -(δ / (2 * Real.pi)) / ((r.den : ℝ) ^ 2 * t) ≤ -σ * T := by
      have heq : (r.den : ℝ) ^ 2 * t = 1 / (Y * T) := by
        dsimp only [t]; field_simp [hc_pos.ne', hY_pos.ne', hT_pos.ne']
      rw [heq, one_div, div_inv_eq_mul]
      dsimp only [σ]
      have : δ / (10 * Real.pi) = (δ / (2 * Real.pi)) * (1 / 5) := by ring
      rw [this]
      nlinarith [mul_pos (show 0 < δ / (2 * Real.pi) by positivity) hT_pos]
    exact (div_le_div_of_nonneg_right
      (hce.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) hCc0))
      (abs_nonneg d)).trans_eq (by ring)
  let T₁ : ℝ := max (1 / 2) (1 / ((r.den : ℝ) ^ 2 * Y * t₀))
  have hcont_line : ContinuousOn (fun T : ℝ => ‖R ((u_star : ℂ) + (T : ℂ) * Complex.I)‖ * Real.exp (σ * T))
      (Icc (1 / 2) T₁) := by
    have hR_c : ContinuousOn (fun T : ℝ => R ((u_star : ℂ) + (T : ℂ) * Complex.I)) (Icc (1 / 2) T₁) :=
      hR_diff.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun T hT => by
          change 1 / 4 < ((u_star : ℂ) + (T : ℂ) * Complex.I).im; simp; linarith [hT.1]
    exact hR_c.norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨M_comp, hM_comp⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_line
  let C_line : ℝ := max (C_c / |d|) (max M_comp 0)
  have hR_line : ∀ T : ℝ, 1 / 2 ≤ T → ‖R ((u_star : ℂ) + (T : ℂ) * Complex.I)‖ ≤ C_line * Real.exp (-σ * T) := by
    intro T hT
    rcases le_total T T₁ with hle | hge
    · have h1 := hM_comp T ⟨hT, hle⟩
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-σ * T)).le
      rw [mul_assoc, ← Real.exp_add, show σ * T + -σ * T = 0 by ring, Real.exp_zero, mul_one] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
    · exact (hline_tail T hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨θ, β, hθ0, hθpi, fun W hW => ?_⟩
  have hpl := part3_phragmen_lindelof hσ (by positivity : 0 < 2048 * (2210000 * (1 + |β|)))
    hCp0 (le_trans (le_max_right _ _) (le_max_right _ _)) hR_diff
    (fun W' hW' => by simpa [mul_assoc] using hR_deriv W' hW') hR_poly hR_line hW
  rw [← hR_re W]
  calc |(R W).re| ≤ ‖R W‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by convert hpl using 1; ring

/-- Lemma 3.5: Combine Dirichlet cusps + Phragmén–Lindelöf + bounded `β_k` to extract limit `(θ, β)`
satisfying the exponential vertical-line decay hypothesis of Step 4. -/
private lemma part3_extract_limit {f g L g_lim : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hL : AnalyticOnNhd ℂ L (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = Complex.exp (L z) * g z)
    (hcusp : ∀ k : ℕ, 0 < k → ∀ ξ : ℂ, IsPrimitiveRoot ξ k →
      ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ b M : ℝ, 0 ≤ M ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0,
          let z := ξ * (Real.exp (-h) : ℂ)
          g z ≠ 0 ∧ ‖f z / g z - a * (Real.exp (b * h) : ℂ)‖ ≤
            M * Real.exp (-(δ / (k : ℝ) ^ 2) * h⁻¹))
    {x y : ℕ → ℝ}
    (hy : ∀ k : ℕ, 0 < y k ∧ y k ≤ 1 / ((k : ℝ) + 2))
    (hV_ne : ∀ k : ℕ, (L (Complex.exp (2 * Real.pi * Complex.I * ((x k : ℂ) + (y k : ℂ) * Complex.I)))).re ≠ 0)
    (hvn_bdd : ∀ k : ℕ, ∀ z : ℂ, 0 < z.im →
      |(L (Complex.exp (2 * Real.pi * Complex.I * ((x k : ℂ) + (y k : ℂ) * z)))).re /
        (L (Complex.exp (2 * Real.pi * Complex.I * ((x k : ℂ) + (y k : ℂ) * Complex.I)))).re| ≤
        2000 * (1 + ‖z‖ ^ 2) * (1 + 1 / z.im ^ 3))
    (hGn_tend : ∀ z₀ : ℂ, 0 < z₀.im → ∀ w : ℕ → ℂ, Tendsto w atTop (𝓝 z₀) →
      Tendsto (fun k =>
        ((1 / (L (Complex.exp (2 * Real.pi * Complex.I * ((x k : ℂ) + (y k : ℂ) * Complex.I)))).re : ℝ) : ℂ) *
          (L (Complex.exp (2 * Real.pi * Complex.I * ((x k : ℂ) + (y k : ℂ) * w k))) -
            ((L (Complex.exp (2 * Real.pi * Complex.I * ((x k : ℂ) + (y k : ℂ) * Complex.I)))).im : ℂ) * Complex.I))
        atTop (𝓝 (g_lim z₀))) :
    ∃ (θ β σ : ℝ), 0 < σ ∧
      ∀ u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
        |(g_lim (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I))).re -
          β * (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I)).im| ≤
          C * Real.exp (-(σ / 2) * Y) := by
  let G : ℂ → ℂ := fun τ => L (Complex.exp (2 * Real.pi * Complex.I * τ))
  let σ : ℝ := δ / (10 * Real.pi)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let C_pl : ℝ := (524288 / σ) * (1 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) * (2048 * 2210000)
  have hC_pl_pos : 0 < C_pl := by dsimp [C_pl]; positivity
  have hper_k : ∀ k : ℕ, ∃ (θ β : ℝ), 0 ≤ θ ∧ θ ≤ Real.pi ∧
      ∀ W : ℂ, 1 ≤ W.im →
        |(G ((x k : ℂ) + (y k : ℂ) * mobiusRot θ W)).re / (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re -
          β * (mobiusRot θ W).im| ≤
        C_pl * (1 + |β|) * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (W.im - 1)) := fun k =>
    part3_per_k_bound hδ hL hfg hcusp (hy k).1
      ((hy k).2.trans (one_div_le_one_div_of_le two_pos (by linarith))) (hV_ne k) (hvn_bdd k)
  choose θn βn hθn0 hθnpi hpl_k using hper_k
  -- Step 3b: Prove |βn k| is uniformly bounded!
  have hβ_bdd : ∃ B_β : ℝ, 0 ≤ B_β ∧ ∀ k : ℕ, |βn k| ≤ B_β := by
    -- Pick R ≥ 1 large enough that 4 * R * C_pl * (1 + R^2)^6 * exp(-σ * (R - 1)) ≤ 1
    have hlim0 : Tendsto (fun R : ℝ => 4 * R * C_pl * (1 + R ^ 2) ^ 6 * Real.exp (-σ * (R - 1)))
        atTop (𝓝 0) := by
      have hdom : ∀ᶠ R : ℝ in atTop,
          ‖4 * R * C_pl * (1 + R ^ 2) ^ 6 * Real.exp (-σ * (R - 1))‖ ≤
            (4 * C_pl * 64 * Real.exp σ) * (R ^ 13 * Real.exp (-σ * R)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : (1 + R ^ 2) ^ 6 ≤ 64 * R ^ 12 := by
          calc (1 + R ^ 2) ^ 6 ≤ (2 * R ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) (by nlinarith) 6
            _ = 64 * R ^ 12 := by ring
        have hex : Real.exp (-σ * (R - 1)) = Real.exp σ * Real.exp (-σ * R) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hex]
        calc 4 * R * C_pl * (1 + R ^ 2) ^ 6 * (Real.exp σ * Real.exp (-σ * R))
            ≤ 4 * R * C_pl * (64 * R ^ 12) * (Real.exp σ * Real.exp (-σ * R)) := by
              gcongr
          _ = 4 * C_pl * 64 * Real.exp σ * (R ^ 13 * Real.exp (-σ * R)) := by ring
      have h13 : Tendsto (fun R : ℝ => R ^ 13 * Real.exp (-σ * R)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 13).comp (tendsto_id.const_mul_atTop hσ)
        have h2 := h.const_mul (1 / σ ^ 13)
        rw [mul_zero] at h2
        refine h2.congr fun R => ?_
        simp only [Function.comp_apply, id_eq, mul_pow]
        rw [show -(σ * R) = -σ * R by ring]
        field_simp [hσ.ne']
      exact squeeze_zero_norm' hdom (by simpa using h13.const_mul (4 * C_pl * 64 * Real.exp σ))
    obtain ⟨R, hR1, hR_small⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hlim0.eventually (gt_mem_nhds zero_lt_one))).exists
    have hR0 : 0 < R := by linarith
    have hcoef : C_pl * (1 + R ^ 2) ^ 6 * Real.exp (-σ * (R - 1)) ≤ 1 / (4 * R) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    -- Uniform bound on |v_k (K_{θ_k} (R * I))|
    let C_R : ℝ := 2210000 * (1 + R ^ 2) ^ 5
    refine ⟨4 * R * C_R + 1, by positivity, fun k => ?_⟩
    have hKim := mobiusRot_im_iR_ge (θn k) hR0
    have hKim_ge : 1 / (2 * R) ≤ (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im := by
      refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_ |>.trans hKim
      nlinarith
    have hK_pos : 0 < (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im := by linarith [show 0 < 1 / (2 * R) by positivity]
    have hvn_R : |(G ((x k : ℂ) + (y k : ℂ) * mobiusRot (θn k) ((R : ℂ) * Complex.I))).re /
        (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re| ≤ C_R := by
      have hW0 : 0 < ((R : ℂ) * Complex.I).im := by simp [hR0]
      have hWn : ‖(R : ℂ) * Complex.I‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, Complex.norm_I, mul_one]
      have hK_n : ‖mobiusRot (θn k) ((R : ℂ) * Complex.I)‖ ≤ 4 * (1 + R ^ 2) := by
        have h1 := mobiusRot_norm_le (θn k) hW0
        rw [hWn, show ((R : ℂ) * Complex.I).im = R by simp] at h1
        have h2 : (R ^ 2 + 1) / R ≤ R ^ 2 + 1 := div_le_self (by positivity) hR1
        nlinarith [sq_nonneg R]
      have hK_i : 1 / (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im ≤ 4 * (1 + R ^ 2) := by
        have h1 := mobiusRot_inv_im_le (θn k) hW0
        rw [hWn, show ((R : ℂ) * Complex.I).im = R by simp] at h1
        have h2 : (R ^ 2 + 1) / R ≤ R ^ 2 + 1 := div_le_self (by positivity) hR1
        nlinarith [sq_nonneg R]
      have h1 : 1 + ‖mobiusRot (θn k) ((R : ℂ) * Complex.I)‖ ^ 2 ≤ 17 * (1 + R ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hK_n 2
        have hge1 : 1 ≤ (1 + R ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
        nlinarith
      have h2 : 1 + 1 / (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im ^ 3 ≤ 65 * (1 + R ^ 2) ^ 3 := by
        have hcub : 1 / (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im ^ 3 ≤ (4 * (1 + R ^ 2)) ^ 3 := by
          rw [show 1 / (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im ^ 3 =
            (1 / (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im) ^ 3 by ring]
          exact pow_le_pow_left₀ (by positivity) hK_i 3
        have hge1 : 1 ≤ (1 + R ^ 2) ^ 3 := one_le_pow₀ (by nlinarith)
        nlinarith
      calc |(G ((x k : ℂ) + (y k : ℂ) * mobiusRot (θn k) ((R : ℂ) * Complex.I))).re /
              (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re|
          ≤ 2000 * (1 + ‖mobiusRot (θn k) ((R : ℂ) * Complex.I)‖ ^ 2) *
              (1 + 1 / (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im ^ 3) := hvn_bdd k _ hK_pos
        _ ≤ 2000 * (17 * (1 + R ^ 2) ^ 2) * (65 * (1 + R ^ 2) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
        _ = C_R := by dsimp only [C_R]; ring
    have hpl := hpl_k k ((R : ℂ) * Complex.I) (by simp [hR1])
    have hWn : ‖(R : ℂ) * Complex.I‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, Complex.norm_I, mul_one]
    rw [hWn, show ((R : ℂ) * Complex.I).im = R by simp] at hpl
    have hpl' : |(G ((x k : ℂ) + (y k : ℂ) * mobiusRot (θn k) ((R : ℂ) * Complex.I))).re /
        (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re -
        βn k * (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im| ≤ (1 + |βn k|) / (4 * R) := by
      calc _ ≤ C_pl * (1 + |βn k|) * (1 + R ^ 2) ^ 6 * Real.exp (-σ * (R - 1)) := hpl
        _ = (1 + |βn k|) * (C_pl * (1 + R ^ 2) ^ 6 * Real.exp (-σ * (R - 1))) := by ring
        _ ≤ (1 + |βn k|) * (1 / (4 * R)) := mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = (1 + |βn k|) / (4 * R) := by ring
    have htri : |βn k| * (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im ≤ C_R + (1 + |βn k|) / (4 * R) := by
      have h1 : |βn k * (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im| ≤
          |(G ((x k : ℂ) + (y k : ℂ) * mobiusRot (θn k) ((R : ℂ) * Complex.I))).re /
            (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re| +
          |(G ((x k : ℂ) + (y k : ℂ) * mobiusRot (θn k) ((R : ℂ) * Complex.I))).re /
            (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re -
            βn k * (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im| := by
        have := abs_sub ((G ((x k : ℂ) + (y k : ℂ) * mobiusRot (θn k) ((R : ℂ) * Complex.I))).re /
            (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re)
          ((G ((x k : ℂ) + (y k : ℂ) * mobiusRot (θn k) ((R : ℂ) * Complex.I))).re /
            (G ((x k : ℂ) + (y k : ℂ) * Complex.I)).re -
            βn k * (mobiusRot (θn k) ((R : ℂ) * Complex.I)).im)
        simpa using this
      rw [abs_mul, abs_of_pos hK_pos] at h1
      linarith
    have hlow : |βn k| / (2 * R) ≤ C_R + (1 + |βn k|) / (4 * R) := by
      have := mul_le_mul_of_nonneg_left hKim_ge (abs_nonneg (βn k))
      rw [mul_one_div] at this
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 4 * R by positivity)
    have h1 : 4 * R * (|βn k| / (2 * R)) = 2 * |βn k| := by field_simp [hR0.ne']; ring
    have h2 : 4 * R * (C_R + (1 + |βn k|) / (4 * R)) = 4 * R * C_R + 1 + |βn k| := by
      field_simp [hR0.ne']; ring
    linarith
  obtain ⟨B_β, hB_β0, hB_β⟩ := hβ_bdd
  -- Extract convergent subsequence (θn (ψ j), βn (ψ j)) → (θ, β) in compact [0, π] × [-B_β, B_β]
  have hcomp : IsCompact (Icc (0 : ℝ) Real.pi ×ˢ Icc (-B_β) B_β) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨θ, β⟩, _, ψ, hψ_mono, hψ_tend⟩ := hcomp.tendsto_subseq (x := fun k => (θn k, βn k))
    (fun k => ⟨⟨hθn0 k, hθnpi k⟩, abs_le.mp (hB_β k)⟩)
  have hθ_tend : Tendsto (fun j => θn (ψ j)) atTop (𝓝 θ) :=
    continuous_fst.continuousAt.tendsto.comp hψ_tend
  have hβ_tend : Tendsto (fun j => βn (ψ j)) atTop (𝓝 β) :=
    continuous_snd.continuousAt.tendsto.comp hψ_tend
  -- Pass to the limit in hpl_k!
  refine ⟨θ, β, σ, hσ, fun u => ?_⟩
  -- For fixed u and all Y ≥ 1, |v(K_θ(u + iY)) - β Im(K_θ(u + iY))| ≤ C_pl*(1+|β|)*(1+u^2+Y^2)^6*exp(-σ(Y-1))
  have hlim_Y : ∀ Y : ℝ, 1 ≤ Y →
      |(g_lim (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I))).re -
        β * (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I)).im| ≤
      C_pl * (1 + |β|) * (1 + ‖(u : ℂ) + (Y : ℂ) * Complex.I‖ ^ 2) ^ 6 * Real.exp (-σ * (Y - 1)) := by
    intro Y hY
    let W : ℂ := (u : ℂ) + (Y : ℂ) * Complex.I
    have hW_im : 0 < W.im := by simp [W]; linarith
    have hK_tend : Tendsto (fun j => mobiusRot (θn (ψ j)) W) atTop (𝓝 (mobiusRot θ W)) := by
      unfold mobiusRot
      have hc : Tendsto (fun j => (Real.cos (θn (ψ j)) : ℂ)) atTop (𝓝 (Real.cos θ : ℂ)) :=
        (Complex.continuous_ofReal.comp Real.continuous_cos).continuousAt.tendsto.comp hθ_tend
      have hs : Tendsto (fun j => (Real.sin (θn (ψ j)) : ℂ)) atTop (𝓝 (Real.sin θ : ℂ)) :=
        (Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt.tendsto.comp hθ_tend
      exact ((hc.mul tendsto_const_nhds).add hs).div ((hs.neg.mul tendsto_const_nhds).add hc)
        (mobiusRot_den_ne_zero θ hW_im)
    have hG_tend_sub : Tendsto (fun j =>
        (G ((x (ψ j) : ℂ) + (y (ψ j) : ℂ) * mobiusRot (θn (ψ j)) W)).re /
          (G ((x (ψ j) : ℂ) + (y (ψ j) : ℂ) * Complex.I)).re)
        atTop (𝓝 (g_lim (mobiusRot θ W)).re) := by
      -- Extend mobiusRot (θn (ψ j)) W to all k : ℕ so we can invoke hGn_tend!
      let w : ℕ → ℂ := fun k =>
        if h : ∃ j, ψ j = k then mobiusRot (θn k) W else mobiusRot θ W
      have hw_tend : Tendsto w atTop (𝓝 (mobiusRot θ W)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hK_tend) ε hε
        refine ⟨ψ J, fun k hk => ?_⟩
        dsimp only [w]
        split_ifs with hex
        · obtain ⟨j, rfl⟩ := hex
          have hjJ : J ≤ j := hψ_mono.le_iff_le.mp hk
          exact hJ j hjJ
        · simp [hε]
      have hG_all := Complex.continuous_re.continuousAt.tendsto.comp
        (hGn_tend (mobiusRot θ W) (mobiusRot_mem_uhp θ hW_im) w hw_tend)
      have hG_sub := hG_all.comp hψ_mono.tendsto_atTop
      refine hG_sub.congr fun j => ?_
      have hwj : w (ψ j) = mobiusRot (θn (ψ j)) W := by simp [w]
      simp only [Function.comp_apply, hwj, G, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_self, one_div]
      ring
    have hlhs_tend : Tendsto (fun j =>
        |(G ((x (ψ j) : ℂ) + (y (ψ j) : ℂ) * mobiusRot (θn (ψ j)) W)).re /
          (G ((x (ψ j) : ℂ) + (y (ψ j) : ℂ) * Complex.I)).re -
          βn (ψ j) * (mobiusRot (θn (ψ j)) W).im|)
        atTop (𝓝 |(g_lim (mobiusRot θ W)).re - β * (mobiusRot θ W).im|) :=
      continuous_abs.continuousAt.tendsto.comp
        (hG_tend_sub.sub (hβ_tend.mul (Complex.continuous_im.continuousAt.tendsto.comp hK_tend)))
    have hrhs_tend : Tendsto (fun j =>
        C_pl * (1 + |βn (ψ j)|) * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (Y - 1)))
        atTop (𝓝 (C_pl * (1 + |β|) * (1 + ‖W‖ ^ 2) ^ 6 * Real.exp (-σ * (Y - 1)))) := by
      exact (((tendsto_const_nhds.add (continuous_abs.continuousAt.tendsto.comp hβ_tend)).const_mul C_pl).mul_const _).mul_const _
    refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall fun j => ?_)
    have h := hpl_k (ψ j) W (by simp [W]; exact hY)
    simpa only [W, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] using h
  -- Absorb polynomial factor (1 + u^2 + Y^2)^6 into exp(-(σ/2) * Y) for Y ≥ 1!
  let C_u : ℝ := C_pl * (1 + |β|) * Real.exp σ *
    (64 * ((1 + u ^ 2) ^ 6 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12))
  refine ⟨C_u, by positivity, 1, le_rfl, fun Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hW_sq : 1 + ‖(u : ℂ) + (Y : ℂ) * Complex.I‖ ^ 2 = (1 + u ^ 2) + Y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hpow6 : ((1 + u ^ 2) + Y ^ 2) ^ 6 ≤ 64 * ((1 + u ^ 2) ^ 6 + Y ^ 12) := by
    rcases le_total (1 + u ^ 2) (Y ^ 2) with h | h
    · have h1 : ((1 + u ^ 2) + Y ^ 2) ^ 6 ≤ (2 * Y ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      have h2 : (2 * Y ^ 2) ^ 6 = 64 * Y ^ 12 := by ring
      nlinarith [pow_nonneg (show 0 ≤ 1 + u ^ 2 by positivity) 6]
    · have h1 : ((1 + u ^ 2) + Y ^ 2) ^ 6 ≤ (2 * (1 + u ^ 2)) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      have h2 : (2 * (1 + u ^ 2)) ^ 6 = 64 * (1 + u ^ 2) ^ 6 := by ring
      nlinarith [pow_nonneg hY0.le 12]
  have hY12 : Y ^ 12 ≤ (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12 * Real.exp ((σ / 2) * Y) := by
    have hfac := Real.pow_div_factorial_le_exp ((σ / 2) * Y) (by positivity) 12
    rw [div_le_iff₀ (by positivity), mul_pow] at hfac
    have hmul := mul_le_mul_of_nonneg_left hfac (show (0 : ℝ) ≤ (2 / σ) ^ 12 by positivity)
    have hcan : (2 / σ) ^ 12 * ((σ / 2) ^ 12 * Y ^ 12) = Y ^ 12 := by
      rw [← mul_assoc, ← mul_pow]
      have h1 : (2 / σ) * (σ / 2) = 1 := by field_simp [hσ.ne']
      rw [h1, one_pow, one_mul]
    rw [hcan] at hmul; linarith
  have hge1 : 1 ≤ Real.exp ((σ / 2) * Y) := Real.one_le_exp (by positivity)
  have hsum_le : (1 + u ^ 2) ^ 6 + Y ^ 12 ≤
      ((1 + u ^ 2) ^ 6 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) * Real.exp ((σ / 2) * Y) := by
    nlinarith [pow_nonneg (show 0 ≤ 1 + u ^ 2 by positivity) 6]
  have hexp_split : Real.exp ((σ / 2) * Y) * Real.exp (-σ * (Y - 1)) =
      Real.exp σ * Real.exp (-(σ / 2) * Y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc |(g_lim (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I))).re -
          β * (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I)).im|
      ≤ C_pl * (1 + |β|) * ((1 + u ^ 2) + Y ^ 2) ^ 6 * Real.exp (-σ * (Y - 1)) := by
        rw [← hW_sq]; exact hlim_Y Y hY
    _ ≤ C_pl * (1 + |β|) *
          (64 * (((1 + u ^ 2) ^ 6 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12) * Real.exp ((σ / 2) * Y))) *
          Real.exp (-σ * (Y - 1)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_pos _).le
        exact hpow6.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = C_pl * (1 + |β|) * (64 * ((1 + u ^ 2) ^ 6 + (Nat.factorial 12 : ℝ) * (2 / σ) ^ 12)) *
          (Real.exp ((σ / 2) * Y) * Real.exp (-σ * (Y - 1))) := by ring
    _ = C_u * Real.exp (-(σ / 2) * Y) := by rw [hexp_split]; dsimp only [C_u]; ring


private lemma mobiusRot_comp_neg (θ : ℝ) {z : ℂ} (hz : 0 < z.im) :
    mobiusRot θ (mobiusRot (-θ) z) = z := by
  set s : ℂ := (Real.sin θ : ℂ)
  set c : ℂ := (Real.cos θ : ℂ)
  have hd1 : s * z + c ≠ 0 := by
    have h := mobiusRot_den_ne_zero (-θ) hz
    simpa [s, c, Real.sin_neg, Real.cos_neg] using h
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    simp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hnum : c * ((c * z - s) / (s * z + c)) + s = z / (s * z + c) := by
    rw [mul_div_assoc', div_add' _ _ _ hd1]
    congr 1
    linear_combination z * hsc
  have hden : -s * ((c * z - s) / (s * z + c)) + c = 1 / (s * z + c) := by
    rw [mul_div_assoc', div_add' _ _ _ hd1]
    congr 1
    linear_combination hsc
  unfold mobiusRot
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg, ← sub_eq_add_neg]
  change (c * ((c * z - s) / (s * z + c)) + s) / (-s * ((c * z - s) / (s * z + c)) + c) = z
  rw [hnum, hden, div_div_div_cancel_right₀ hd1, div_one]

/-- Elementary disk Harnack lower bound for a holomorphic function with nonnegative real part. -/
private lemma disk_harnack_lower {F : ℂ → ℂ} {w : ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hre : ∀ ζ ∈ ball (0 : ℂ) 1, 0 ≤ (F ζ).re) (hw : ‖w‖ < 1) :
    ((1 - ‖w‖) / (1 + ‖w‖)) * (F 0).re ≤ (F w).re := by
  have hstep : ∀ ρ : ℝ, ‖w‖ < ρ → ρ < 1 →
      ((ρ - ‖w‖) / (ρ + ‖w‖)) * (F 0).re ≤ (F w).re := by
    intro ρ hρw hρ1
    have hρ0 : 0 < ρ := (norm_nonneg w).trans_lt hρw
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    have hdc : DiffContOnCl ℂ F (ball 0 |ρ|) := by
      rw [abs_of_pos hρ0]
      exact ⟨hF.mono (ball_subset_closedBall.trans hsub),
        hF.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hpk := hdc.circleAverage_poissonKernel_smul (by rw [abs_of_pos hρ0]; exact mem_ball_zero_iff.mpr hρw)
    rw [abs_of_pos hρ0] at hpk
    have hci_F : CircleIntegrable F 0 ρ :=
      (hF.continuousOn.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable hρ0.le
    have hcont_pk : ContinuousOn (poissonKernel 0 w) (sphere 0 ρ) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro z hz
      have hzw : z ≠ w := by intro h; subst h; rw [mem_sphere_zero_iff_norm] at hz; linarith
      simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzw))
    have hci_pk : CircleIntegrable (poissonKernel 0 w • F) 0 ρ :=
      (hcont_pk.smul (hF.continuousOn.mono (sphere_subset_closedBall.trans hsub))).circleIntegrable hρ0.le
    have hre_pk : Real.circleAverage (fun z => poissonKernel 0 w z * (F z).re) 0 ρ = (F w).re := by
      have h1 := congrArg Complex.re hpk
      rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hci_pk] at h1
      rw [← h1]
      congr 1; ext z; simp [Function.comp_apply, Complex.reCLM_apply]
    have hre_avg : Real.circleAverage (fun z => (F z).re) 0 ρ = (F 0).re := by
      have h1 := congrArg Complex.re hdc.circleAverage
      rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hci_F] at h1
      exact h1
    have hcont_sre : ContinuousOn (fun z => ((ρ - ‖w‖) / (ρ + ‖w‖)) • (F z).re) (sphere 0 ρ) := by
      simp only [smul_eq_mul]
      exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (hF.continuousOn.mono (sphere_subset_closedBall.trans hsub)))
    have hci_sre : CircleIntegrable (fun z => ((ρ - ‖w‖) / (ρ + ‖w‖)) • (F z).re) 0 ρ :=
      hcont_sre.circleIntegrable hρ0.le
    have hci_pkre : CircleIntegrable (fun z => poissonKernel 0 w z * (F z).re) 0 ρ :=
      (hcont_pk.mul (Complex.continuous_re.comp_continuousOn
        (hF.continuousOn.mono (sphere_subset_closedBall.trans hsub)))).circleIntegrable hρ0.le
    rw [← hre_pk, ← hre_avg, ← smul_eq_mul, ← Real.circleAverage_fun_smul]
    refine Real.circleAverage_mono hci_sre hci_pkre fun z hz => ?_
    rw [abs_of_pos hρ0, mem_sphere_zero_iff_norm] at hz
    have hFz_nn : 0 ≤ (F z).re := hre z (mem_ball_zero_iff.mpr (by linarith))
    simp only [smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hFz_nn
    rw [poissonKernel_def, sub_zero, sub_zero, hz]
    have hsub_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by subst h; linarith)
    have hsub_le : ‖z - w‖ ≤ ρ + ‖w‖ := (norm_sub_le z w).trans (by rw [hz])
    have hsq_le : ‖z - w‖ ^ 2 ≤ (ρ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub_le 2
    have hdiff_nn : 0 ≤ ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    calc (ρ - ‖w‖) / (ρ + ‖w‖)
        = (ρ ^ 2 - ‖w‖ ^ 2) / (ρ + ‖w‖) ^ 2 := by
          have hpos : 0 < ρ + ‖w‖ := by positivity
          field_simp [hpos.ne']; ring
      _ ≤ (ρ ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 :=
          div_le_div_of_nonneg_left hdiff_nn (sq_pos_of_pos hsub_pos) hsq_le
  let ρn : ℕ → ℝ := fun n => 1 - (1 - ‖w‖) / ((n : ℝ) + 2)
  have hρn_gt : ∀ n : ℕ, ‖w‖ < ρn n := by
    intro n; dsimp [ρn]
    have h1 : (1 - ‖w‖) / ((n : ℝ) + 2) < 1 - ‖w‖ := div_lt_self (by linarith) (by linarith)
    linarith
  have hρn_lt : ∀ n : ℕ, ρn n < 1 := by
    intro n; dsimp [ρn]
    have h1 : 0 < (1 - ‖w‖) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hρn_tend : Tendsto ρn atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h'.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc]
        norm_num
    simpa [ρn, div_eq_mul_inv] using tendsto_const_nhds.sub (h0.const_mul (1 - ‖w‖))
  have hlim : Tendsto (fun n : ℕ => ((ρn n - ‖w‖) / (ρn n + ‖w‖)) * (F 0).re) atTop
      (𝓝 (((1 - ‖w‖) / (1 + ‖w‖)) * (F 0).re)) := by
    refine ((hρn_tend.sub tendsto_const_nhds).div (hρn_tend.add tendsto_const_nhds) ?_).mul_const _
    linarith [norm_nonneg w]
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hstep (ρn n) (hρn_gt n) (hρn_lt n))

/-- Upper half-plane Harnack inequality comparing `W₀ ∈ ℍ` against `i * Y`. -/
private lemma uhp_harnack_lower {H_hol : ℂ → ℂ}
    (hH_diff : DifferentiableOn ℂ H_hol {W : ℂ | 0 < W.im})
    (hH_nn : ∀ W : ℂ, 0 < W.im → 0 ≤ (H_hol W).re)
    {W₀ : ℂ} (hW₀ : 0 < W₀.im) {Y : ℝ} (hY : 0 < Y) :
    let ζ₀ := (W₀ - (Y : ℂ) * Complex.I) / (W₀ + (Y : ℂ) * Complex.I)
    ((1 - ‖ζ₀‖) / (1 + ‖ζ₀‖)) * (H_hol ((Y : ℂ) * Complex.I)).re ≤ (H_hol W₀).re := by
  intro ζ₀
  let φ : ℂ → ℂ := fun ζ => (Y : ℂ) * Complex.I * ((1 + ζ) / (1 - ζ))
  have h1ne : ∀ ζ : ℂ, ‖ζ‖ < 1 → 1 - ζ ≠ 0 := by
    intro ζ hζ h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hζ; exact lt_irrefl _ hζ
  have hφ_im : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (φ ζ).im := by
    intro ζ hζ
    have hns : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr (h1ne ζ hζ)
    have him : (φ ζ).im = Y * (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
      simp only [φ, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.div_re, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.sq_norm]
      simp only [Complex.normSq_apply] at hns ⊢
      field_simp [hns.ne']; ring
    rw [him]
    exact div_pos (mul_pos hY (by nlinarith [norm_nonneg ζ])) (sq_pos_of_pos (norm_pos_iff.mpr (h1ne ζ hζ)))
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    refine (differentiableOn_const _).mul ?_
    exact ((differentiableOn_const 1).add differentiableOn_id).div
      ((differentiableOn_const 1).sub differentiableOn_id)
      (fun ζ hζ => h1ne ζ (mem_ball_zero_iff.mp hζ))
  have hden : W₀ + (Y : ℂ) * Complex.I ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hζ₀_lt : ‖ζ₀‖ < 1 := by
    dsimp only [ζ₀]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden)]
    have hsq : ‖W₀ - (Y : ℂ) * Complex.I‖ ^ 2 < ‖W₀ + (Y : ℂ) * Complex.I‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith
    nlinarith [norm_nonneg (W₀ - (Y : ℂ) * Complex.I), norm_nonneg (W₀ + (Y : ℂ) * Complex.I)]
  have hφ0 : φ 0 = (Y : ℂ) * Complex.I := by simp [φ]
  have hφζ₀ : φ ζ₀ = W₀ := by
    have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    have h2YI : (2 : ℂ) * (Y : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hYc) Complex.I_ne_zero
    have h1sub : 1 - ζ₀ = 2 * (Y : ℂ) * Complex.I / (W₀ + (Y : ℂ) * Complex.I) := by
      dsimp only [ζ₀]; field_simp [hden]; ring
    have h1add : 1 + ζ₀ = 2 * W₀ / (W₀ + (Y : ℂ) * Complex.I) := by
      dsimp only [ζ₀]; field_simp [hden]; ring
    dsimp only [φ]
    rw [h1add, h1sub]
    field_simp [hden, h2YI, hYc]
  have hdl := disk_harnack_lower
    (hH_diff.comp hφ_diff (fun ζ hζ => hφ_im ζ (mem_ball_zero_iff.mp hζ)))
    (fun ζ hζ => hH_nn _ (hφ_im ζ (mem_ball_zero_iff.mp hζ))) hζ₀_lt
  simpa only [Function.comp_apply, hφ0, hφζ₀] using hdl

/-- First Fourier moment of `Re F` on `sphere 0 ρ`:
`(2π)⁻¹ ∫_0^{2π} (1 + cos φ) * (F (ρ e^{iφ})).re dφ = (F 0).re + (ρ / 2) * (deriv F 0).re`. -/
private lemma circleAverage_one_add_cos_mul_re {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (1 + Real.cos φ) * (F (circleMap 0 ρ φ)).re =
    (F 0).re + (ρ / 2) * (deriv F 0).re := by
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hdc : DiffContOnCl ℂ F (ball 0 |ρ|) := by
    rw [abs_of_pos hρ0]
    exact ⟨hF.mono (ball_subset_closedBall.trans hsub),
      hF.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  have hcontF : ContinuousOn F (sphere 0 ρ) := hF.continuousOn.mono (sphere_subset_closedBall.trans hsub)
  have havg0 : (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 ρ φ) = F 0 := by
    have h := hdc.circleAverage; rwa [Real.circleAverage] at h
  have havg_pos : (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((φ : ℂ) * Complex.I) * F (circleMap 0 ρ φ) = 0 := by
    have hdc_zF : DiffContOnCl ℂ (fun z => z * F z) (ball 0 |ρ|) := by
      rw [abs_of_pos hρ0]
      exact ⟨differentiableOn_id.mul (hF.mono (ball_subset_closedBall.trans hsub)),
        continuousOn_id.mul (hF.continuousOn.mono (closure_ball_subset_closedBall.trans hsub))⟩
    have h := hdc_zF.circleAverage
    rw [zero_mul, Real.circleAverage] at h
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    have heq : (∫ φ in (0 : ℝ)..(2 * Real.pi), circleMap 0 ρ φ * F (circleMap 0 ρ φ)) =
        (ρ : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((φ : ℂ) * Complex.I) * F (circleMap 0 ρ φ) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext φ; simp [circleMap, mul_assoc]
    rw [heq, Complex.real_smul, ← mul_assoc, mul_comm (((2 * Real.pi)⁻¹ : ℝ) : ℂ) (ρ : ℂ), mul_assoc] at h
    have hzero := (mul_eq_zero.mp h).resolve_left hρne
    simpa [Complex.real_smul] using hzero
  have havg_neg : (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-((φ : ℂ) * Complex.I)) * F (circleMap 0 ρ φ) = (ρ : ℂ) * deriv F 0 := by
    have hdc' : DiffContOnCl ℂ F (ball 0 ρ) := by rwa [abs_of_pos hρ0] at hdc
    have hci := hdc'.deriv_eq_smul_circleIntegral hρ0
    simp only [circleIntegral, sub_zero, smul_eq_mul, one_div] at hci
    have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 ρ) θ * (((circleMap 0 ρ θ) ^ 2)⁻¹ * F (circleMap 0 ρ θ))) =
        (Complex.I / (ρ : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap 0 ρ θ) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext θ
      have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
      have hene : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [deriv_circleMap, circleMap, zero_add, Complex.exp_neg]
      field_simp [hρne, hene]
    rw [hrew] at hci
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [Complex.real_smul]
    have hsol : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap 0 ρ θ) =
        (2 * Real.pi : ℂ) * (ρ : ℂ) * deriv F 0 := by
      have h1 := congrArg (fun z : ℂ => ((ρ : ℂ) / Complex.I) * z) hci
      have hl : (ρ : ℂ) / Complex.I * (Complex.I / (ρ : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap 0 ρ θ)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap 0 ρ θ) := by
        field_simp [hρne, hI]
      have hr : (ρ : ℂ) / Complex.I * (2 * Real.pi * Complex.I * deriv F 0) =
          2 * Real.pi * (ρ : ℂ) * deriv F 0 := by
        field_simp [hI]
      rw [hl, hr] at h1
      exact h1
    rw [hsol]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hcont_Fφ : Continuous (fun φ : ℝ => F (circleMap 0 ρ φ)) :=
    hcontF.comp_continuous (continuous_circleMap 0 ρ)
      (fun φ => by simp [abs_of_pos hρ0])
  have hint_p : IntervalIntegrable
      (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I) * F (circleMap 0 ρ φ)) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul hcont_Fφ).intervalIntegrable _ _
  have hint_m : IntervalIntegrable
      (fun φ : ℝ => Complex.exp (-((φ : ℂ) * Complex.I)) * F (circleMap 0 ρ φ)) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg).mul hcont_Fφ).intervalIntegrable _ _
  have hcomb : (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((1 + Real.cos φ : ℝ) : ℂ) * F (circleMap 0 ρ φ) =
      F 0 + ((ρ / 2 : ℝ) : ℂ) * deriv F 0 := by
    have hfun : (fun φ : ℝ => ((1 + Real.cos φ : ℝ) : ℂ) * F (circleMap 0 ρ φ)) =
        (fun φ : ℝ => F (circleMap 0 ρ φ) +
          (1 / 2 : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * F (circleMap 0 ρ φ) +
            Complex.exp (-((φ : ℂ) * Complex.I)) * F (circleMap 0 ρ φ))) := by
      ext φ
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_cos, Complex.cos]
      ring
    rw [hfun, intervalIntegral.integral_add (hcont_Fφ.intervalIntegrable _ _)
      ((hint_p.add hint_m).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_p hint_m, smul_add, havg0]
    rw [show (2 * Real.pi)⁻¹ • ((1 / 2 : ℂ) * ((∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((φ : ℂ) * Complex.I) * F (circleMap 0 ρ φ)) +
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((φ : ℂ) * Complex.I)) * F (circleMap 0 ρ φ))) =
      (1 / 2 : ℂ) * ((2 * Real.pi)⁻¹ • (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((φ : ℂ) * Complex.I) * F (circleMap 0 ρ φ)) +
        (2 * Real.pi)⁻¹ • (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((φ : ℂ) * Complex.I)) * F (circleMap 0 ρ φ))) by
      simp only [Complex.real_smul]; ring]
    rw [havg_pos, havg_neg, zero_add]
    push_cast; ring
  have hre := congrArg Complex.re hcomb
  have hint_c : IntervalIntegrable
      (fun φ : ℝ => ((1 + Real.cos φ : ℝ) : ℂ) * F (circleMap 0 ρ φ)) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add Real.continuous_cos)).mul hcont_Fφ).intervalIntegrable _ _
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint_c
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.reCLM_apply, ← hcomm] at hre
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re] at hre
  exact hre

/-- Case 1 of Step 4: `sin θ = 0`, where `mobiusRot θ = id`. -/
private lemma part4_case1 {g_lim : ℂ → ℂ} {β σ C Y₀ : ℝ} (hσ : 0 < σ) (hY₀ : 1 ≤ Y₀)
    (hg_diff : DifferentiableOn ℂ g_lim {z : ℂ | 0 < z.im})
    (hg_pos : ∀ z : ℂ, 0 < z.im → 0 < (g_lim z).re)
    (hg_I : g_lim Complex.I = 1)
    (hg_2I : |(g_lim (2 * Complex.I)).re| ≤ 3 / 2)
    (hdec_iY : ∀ Y : ℝ, Y₀ ≤ Y →
      |(g_lim ((Y : ℂ) * Complex.I)).re - β * Y| ≤ C * Real.exp (-(σ / 2) * Y)) : False := by
  let U : Set ℂ := {W : ℂ | 0 < W.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change 0 < (a • w₁ + b • w₂).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith [show 0 < w₂.im from hw₂]
    · nlinarith [show 0 < w₁.im from hw₁, show 0 < w₂.im from hw₂]
  have hge_β : ∀ W₀ : ℂ, 0 < W₀.im → β * W₀.im ≤ (g_lim W₀).re := by
    intro W₀ hW₀
    have hH_div : Tendsto (fun Y : ℝ => (g_lim ((Y : ℂ) * Complex.I)).re / Y) atTop (𝓝 β) := by
      have herr : Tendsto (fun Y : ℝ => (C * Real.exp (-(σ / 2) * Y)) / Y) atTop (𝓝 0) := by
        have h1 : Tendsto (fun Y : ℝ => Real.exp (-(σ / 2) * Y)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
        have h2 : Tendsto (fun Y : ℝ => (C * Real.exp (-(σ / 2) * Y)) * Y⁻¹) atTop (𝓝 0) := by
          simpa using (h1.const_mul C).mul tendsto_inv_atTop_zero
        simpa [div_eq_mul_inv] using h2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
      filter_upwards [eventually_ge_atTop Y₀] with Y hY
      have hY_pos : 0 < Y := by linarith
      rw [Real.norm_eq_abs, show (g_lim ((Y : ℂ) * Complex.I)).re / Y - β =
        ((g_lim ((Y : ℂ) * Complex.I)).re - β * Y) / Y by field_simp [hY_pos.ne'],
        abs_div, abs_of_pos hY_pos]
      exact div_le_div_of_nonneg_right (hdec_iY Y hY) hY_pos.le
    let ζ : ℝ → ℂ := fun Y => (W₀ - (Y : ℂ) * Complex.I) / (W₀ + (Y : ℂ) * Complex.I)
    have h0_W : Tendsto (fun Y : ℝ => W₀ / ((Y : ℂ) * Complex.I)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun Y : ℝ => ‖W₀ / ((Y : ℂ) * Complex.I)‖) =ᶠ[atTop] (fun Y : ℝ => ‖W₀‖ * Y⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le, Complex.norm_I, mul_one,
          div_eq_mul_inv]
      have hlim : Tendsto (fun Y : ℝ => ‖W₀‖ * Y⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul ‖W₀‖
      exact hlim.congr' heq.symm
    have hζ_norm : Tendsto (fun Y : ℝ => ‖ζ Y‖) atTop (𝓝 1) := by
      have hnum : Tendsto (fun Y : ℝ => ‖W₀ / ((Y : ℂ) * Complex.I) - 1‖) atTop (𝓝 1) := by
        simpa [Function.comp_def] using tendsto_norm.comp (h0_W.sub (tendsto_const_nhds (x := (1 : ℂ))))
      have hden : Tendsto (fun Y : ℝ => ‖W₀ / ((Y : ℂ) * Complex.I) + 1‖) atTop (𝓝 1) := by
        simpa [Function.comp_def] using tendsto_norm.comp (h0_W.add (tendsto_const_nhds (x := (1 : ℂ))))
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
      have hYI : (Y : ℂ) * Complex.I ≠ 0 := mul_ne_zero hYc Complex.I_ne_zero
      dsimp only [Pi.div_apply, ζ]
      rw [← norm_div]
      congr 1
      field_simp [hYI, hYc]
    have hsq_tend : Tendsto (fun Y : ℝ => ‖W₀ + (Y : ℂ) * Complex.I‖ ^ 2 / Y ^ 2) atTop (𝓝 1) := by
      have heq : (fun Y : ℝ => ‖W₀ + (Y : ℂ) * Complex.I‖ ^ 2 / Y ^ 2) =ᶠ[atTop]
          (fun Y : ℝ => W₀.re ^ 2 * (Y ^ 2)⁻¹ + (W₀.im * Y⁻¹ + 1) ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
          mul_one, sub_zero, add_zero]
        field_simp [hY.ne']
      refine Tendsto.congr' heq.symm ?_
      have hinv2 : Tendsto (fun Y : ℝ => (Y ^ 2)⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
        rw [zero_pow two_ne_zero] at h
        exact h.congr fun Y => inv_pow Y 2
      have ht1 : Tendsto (fun Y : ℝ => W₀.re ^ 2 * (Y ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using hinv2.const_mul (W₀.re ^ 2)
      have ht2 : Tendsto (fun Y : ℝ => (W₀.im * Y⁻¹ + 1) ^ 2) atTop (𝓝 1) := by
        have : Tendsto (fun Y : ℝ => W₀.im * Y⁻¹ + 1) atTop (𝓝 1) := by
          simpa using (tendsto_inv_atTop_zero.const_mul W₀.im).add tendsto_const_nhds
        simpa using this.pow 2
      simpa using ht1.add ht2
    have hfac_tend : Tendsto (fun Y : ℝ => ((1 - ‖ζ Y‖) / (1 + ‖ζ Y‖)) * Y) atTop (𝓝 W₀.im) := by
      have halg : (fun Y : ℝ => ((1 - ‖ζ Y‖) / (1 + ‖ζ Y‖)) * Y) =ᶠ[atTop]
          (fun Y : ℝ => (4 * W₀.im) / ((‖W₀ + (Y : ℂ) * Complex.I‖ ^ 2 / Y ^ 2) * (1 + ‖ζ Y‖) ^ 2)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
        have hden_ne : W₀ + (Y : ℂ) * Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; linarith
        have hden_sq_pos : 0 < ‖W₀ + (Y : ℂ) * Complex.I‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
        have h1m : 1 - ‖ζ Y‖ ^ 2 = 4 * W₀.im * Y / ‖W₀ + (Y : ℂ) * Complex.I‖ ^ 2 := by
          dsimp only [ζ]
          rw [norm_div, div_pow, one_sub_div hden_sq_pos.ne']
          congr 1
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        have h1p : 0 < 1 + ‖ζ Y‖ := by linarith [norm_nonneg (ζ Y)]
        have h1m' : (1 - ‖ζ Y‖) / (1 + ‖ζ Y‖) = (1 - ‖ζ Y‖ ^ 2) / (1 + ‖ζ Y‖) ^ 2 := by
          field_simp [h1p.ne']; ring
        rw [h1m', h1m]
        field_simp [hY.ne', hden_sq_pos.ne', h1p.ne']
      refine Tendsto.congr' halg.symm ?_
      have hden_lim : Tendsto
          (fun Y : ℝ => (‖W₀ + (Y : ℂ) * Complex.I‖ ^ 2 / Y ^ 2) * (1 + ‖ζ Y‖) ^ 2)
          atTop (𝓝 4) := by
        have h1 : Tendsto (fun Y : ℝ => (1 + ‖ζ Y‖) ^ 2) atTop (𝓝 4) := by
          have := ((tendsto_const_nhds (x := (1 : ℝ))).add hζ_norm).pow 2
          norm_num at this; exact this
        simpa using hsq_tend.mul h1
      have := (tendsto_const_nhds (x := 4 * W₀.im)).div hden_lim (by norm_num : (4 : ℝ) ≠ 0)
      simpa [Pi.div_def, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using this
    have hprod_tend : Tendsto (fun Y : ℝ =>
        ((1 - ‖ζ Y‖) / (1 + ‖ζ Y‖)) * (g_lim ((Y : ℂ) * Complex.I)).re) atTop (𝓝 (W₀.im * β)) := by
      have hmul := hfac_tend.mul hH_div
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      field_simp [hY.ne']
    rw [mul_comm β W₀.im]
    refine le_of_tendsto hprod_tend ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact uhp_harnack_lower hg_diff (fun W hW => (hg_pos W hW).le) hW₀ hY
  let h_hol : ℂ → ℂ := fun W => g_lim W + Complex.I * (β : ℂ) * W
  have hh_re : ∀ W : ℂ, (h_hol W).re = (g_lim W).re - β * W.im := by
    intro W
    simp only [h_hol, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hh_diff : DifferentiableOn ℂ h_hol U :=
    hg_diff.add ((differentiableOn_const _).mul differentiableOn_id)
  have hh_nn : ∀ W : ℂ, 0 < W.im → 0 ≤ (h_hol W).re := fun W hW => by
    rw [hh_re]; linarith [hge_β W hW]
  have hh_I_zero : (h_hol Complex.I).re = 0 := by
    have hle_Y : ∀ Y : ℝ, Y₀ ≤ Y → (h_hol Complex.I).re ≤ Y * (C * Real.exp (-(σ / 2) * Y)) := by
      intro Y hY
      have hY_pos : 0 < Y := by linarith
      have hY1 : 1 ≤ Y := hY₀.trans hY
      have hhar := uhp_harnack_lower hh_diff hh_nn (show 0 < ((Y : ℂ) * Complex.I).im by simp [hY_pos]) one_pos
      have hζ_val : ((Y : ℂ) * Complex.I - (1 : ℂ) * Complex.I) /
          ((Y : ℂ) * Complex.I + (1 : ℂ) * Complex.I) = (((Y - 1) / (Y + 1) : ℝ) : ℂ) := by
        have hY1_ne : ((Y + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        push_cast
        field_simp [Complex.I_ne_zero, hY1_ne]
      have hζ_norm : ‖((Y : ℂ) * Complex.I - (1 : ℂ) * Complex.I) /
          ((Y : ℂ) * Complex.I + (1 : ℂ) * Complex.I)‖ = (Y - 1) / (Y + 1) := by
        rw [hζ_val, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
      simp only [Complex.ofReal_one, one_mul] at hhar hζ_norm
      rw [hζ_norm] at hhar
      have hrat : (1 - (Y - 1) / (Y + 1)) / (1 + (Y - 1) / (Y + 1)) = 1 / Y := by
        have hYp1 : Y + 1 ≠ 0 := by linarith
        field_simp [hYp1, hY_pos.ne']; ring
      rw [hrat] at hhar
      have h1 : (h_hol Complex.I).re ≤ Y * (h_hol ((Y : ℂ) * Complex.I)).re := by
        have := mul_le_mul_of_nonneg_left hhar hY_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hY_pos.ne', one_mul] at this
      have h2 : (h_hol ((Y : ℂ) * Complex.I)).re ≤ C * Real.exp (-(σ / 2) * Y) := by
        rw [hh_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, zero_mul, add_zero]
        exact (le_abs_self _).trans (hdec_iY Y hY)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hY_pos.le)
    have hlim : Tendsto (fun Y : ℝ => Y * (C * Real.exp (-(σ / 2) * Y))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => (σ / 2) * Y * Real.exp (-((σ / 2) * Y))) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop (half_pos hσ))
        exact h.congr fun Y => by simp [Function.comp_apply]
      have h2 := h1.const_mul (C / (σ / 2))
      rw [mul_zero] at h2
      refine h2.congr fun Y => ?_
      have hσ2 : σ / 2 ≠ 0 := (half_pos hσ).ne'
      rw [show -(σ / 2) * Y = -((σ / 2) * Y) by ring]
      field_simp [hσ2]
    have hle0 : (h_hol Complex.I).re ≤ 0 :=
      ge_of_tendsto hlim ((eventually_ge_atTop Y₀).mono hle_Y)
    exact le_antisymm hle0 (hh_nn Complex.I (by simp))
  let E : ℂ → ℂ := fun W => Complex.exp (-h_hol W)
  have hE_max : IsMaxOn (norm ∘ E) U Complex.I := by
    intro W hW
    simp only [Function.comp_apply, E, Complex.norm_exp, Complex.neg_re, hh_I_zero, neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (by linarith [hh_nn W hW])
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conv.isPreconnected
    hU_open hh_diff.neg.cexp (by simp [U]) hE_max
  have h2I_eq := congrArg norm (hconst (show 2 * Complex.I ∈ U by simp [U]))
  simp only [Function.const_apply, Pi.neg_apply, Complex.norm_exp, Complex.neg_re, hh_I_zero,
    neg_zero] at h2I_eq
  have h2I_zero : (h_hol (2 * Complex.I)).re = 0 := by
    have := Real.exp_injective h2I_eq; linarith
  have hβ1 : β = 1 := by
    rw [hh_re, hg_I] at hh_I_zero; simp at hh_I_zero; linarith
  rw [hh_re, hβ1] at h2I_zero
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero, one_mul] at h2I_zero
  have hv2 : (g_lim (2 * Complex.I)).re = 2 := by linarith
  rw [hv2] at hg_2I
  norm_num at hg_2I

/-- Uniform continuity in `ρ → 1-` of the scaled disk Poisson kernel `K ρ t c`. -/
private lemma part4_K_unif {r₂ t : ℝ} (hr₂1 : r₂ < 1) (ht0 : 0 ≤ t) (htr₂ : t ≤ r₂) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ρ c : ℝ), (1 + r₂) / 2 ≤ ρ → ρ < 1 → -1 ≤ c → c ≤ 1 →
      |((1 + t) / (1 - t)) * ((ρ ^ 2 - t ^ 2) / (ρ ^ 2 - 2 * ρ * t * c + t ^ 2)) -
        ((1 + t) / (1 - t)) * ((1 - t ^ 2) / (1 - 2 * t * c + t ^ 2))| ≤ L * (1 - ρ) := by
  let δ := (1 - r₂) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have h1mt_pos : 0 < 1 - t := by linarith
  refine ⟨(2 / (1 - t)) * (2 / δ ^ 2 + 4 / δ ^ 4), by positivity, fun ρ c hρ_ge hρ1 hc1 hc2 => ?_⟩
  have hρmt : δ ≤ ρ - t := by dsimp [δ]; linarith
  have h1mt : δ ≤ 1 - t := by dsimp [δ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρt_nn : 0 ≤ ρ * t := mul_nonneg hρ0.le ht0
  have hDρ : δ ^ 2 ≤ ρ ^ 2 - 2 * ρ * t * c + t ^ 2 := by
    have h1 : (ρ - t) ^ 2 ≤ ρ ^ 2 - 2 * ρ * t * c + t ^ 2 := by nlinarith
    nlinarith
  have hD1 : δ ^ 2 ≤ 1 - 2 * t * c + t ^ 2 := by
    have h1 : (1 - t) ^ 2 ≤ 1 - 2 * t * c + t ^ 2 := by nlinarith
    nlinarith
  have hDρ_pos : 0 < ρ ^ 2 - 2 * ρ * t * c + t ^ 2 := by nlinarith
  have hD1_pos : 0 < 1 - 2 * t * c + t ^ 2 := by nlinarith
  have hAB : |(ρ ^ 2 - t ^ 2) - (1 - t ^ 2)| ≤ 2 * (1 - ρ) := by
    have heq : (ρ ^ 2 - t ^ 2) - (1 - t ^ 2) = -(1 - ρ) * (1 + ρ) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  have hDD : |(1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2)| ≤ 4 * (1 - ρ) := by
    have heq : (1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) =
        (1 - ρ) * (1 + ρ - 2 * t * c) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith)]
    have hfac : |1 + ρ - 2 * t * c| ≤ 4 := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have hfrac : |(ρ ^ 2 - t ^ 2) / (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) -
      (1 - t ^ 2) / (1 - 2 * t * c + t ^ 2)| ≤
      (2 / δ ^ 2 + 4 / δ ^ 4) * (1 - ρ) := by
    have hsplit : (ρ ^ 2 - t ^ 2) / (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) -
        (1 - t ^ 2) / (1 - 2 * t * c + t ^ 2) =
        ((ρ ^ 2 - t ^ 2) - (1 - t ^ 2)) / (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) +
        (1 - t ^ 2) * ((1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2)) /
          ((ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - 2 * t * c + t ^ 2)) := by
      rw [div_sub_div _ _ hDρ_pos.ne' hD1_pos.ne']
      calc ((ρ ^ 2 - t ^ 2) * (1 - 2 * t * c + t ^ 2) -
              (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - t ^ 2)) /
              ((ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - 2 * t * c + t ^ 2))
          = (((ρ ^ 2 - t ^ 2) - (1 - t ^ 2)) * (1 - 2 * t * c + t ^ 2) +
              (1 - t ^ 2) * ((1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2))) /
              ((ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - 2 * t * c + t ^ 2)) := by congr 1; ring
        _ = ((ρ ^ 2 - t ^ 2) - (1 - t ^ 2)) / (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) +
            (1 - t ^ 2) * ((1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2)) /
              ((ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - 2 * t * c + t ^ 2)) := by
            rw [add_div, mul_div_mul_right _ _ hD1_pos.ne']
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hDρ_pos, abs_div, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 1 - t ^ 2),
      abs_of_pos (mul_pos hDρ_pos hD1_pos)]
    have ht1 : |(ρ ^ 2 - t ^ 2) - (1 - t ^ 2)| / (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) ≤
        2 * (1 - ρ) / δ ^ 2 :=
      div_le_div₀ (by linarith) hAB (by positivity) hDρ
    have ht2 : (1 - t ^ 2) * |(1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2)| /
        ((ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - 2 * t * c + t ^ 2)) ≤
        4 * (1 - ρ) / δ ^ 4 := by
      have hnum : (1 - t ^ 2) * |(1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2)| ≤
          4 * (1 - ρ) := by
        have hle1 : 1 - t ^ 2 ≤ 1 := by nlinarith
        nlinarith [abs_nonneg ((1 - 2 * t * c + t ^ 2) - (ρ ^ 2 - 2 * ρ * t * c + t ^ 2))]
      have hden : δ ^ 4 ≤ (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - 2 * t * c + t ^ 2) := by
        calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
          _ ≤ (ρ ^ 2 - 2 * ρ * t * c + t ^ 2) * (1 - 2 * t * c + t ^ 2) :=
              mul_le_mul hDρ hD1 (by positivity) (by positivity)
      exact div_le_div₀ (by linarith) hnum (by positivity) hden
    have hsum : 2 * (1 - ρ) / δ ^ 2 + 4 * (1 - ρ) / δ ^ 4 = (2 / δ ^ 2 + 4 / δ ^ 4) * (1 - ρ) := by ring
    linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (by linarith) h1mt_pos.le)]
  have h1pt : (1 + t) / (1 - t) ≤ 2 / (1 - t) := div_le_div_of_nonneg_right (by linarith) h1mt_pos.le
  exact (mul_le_mul h1pt hfrac (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Key quantitative difference lower bound for `g(r) = ((1 + r)/(1 - r)) * (F r).re` on `[0, 1)`. -/
private lemma part4_case2_diff_lb {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_pos : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (F ζ).re)
    {r r₂ : ℝ} (hr0 : 0 ≤ r) (hrr₂ : r < r₂) (hr₂1 : r₂ < 1) :
    ((r₂ - r) * (1 - r * r₂) / 8) * ((F 0).re + (1 / 2) * (deriv F 0).re) ≤
      ((1 + r₂) / (1 - r₂)) * (F (r₂ : ℂ)).re - ((1 + r) / (1 - r)) * (F (r : ℂ)).re := by
  let g : ℝ → ℝ := fun t => ((1 + t) / (1 - t)) * (F (t : ℂ)).re
  let K : ℝ → ℝ → ℝ → ℝ := fun ρ t c =>
    ((1 + t) / (1 - t)) * ((ρ ^ 2 - t ^ 2) / (ρ ^ 2 - 2 * ρ * t * c + t ^ 2))
  have hg_repr : ∀ (t ρ : ℝ), 0 ≤ t → t < ρ → ρ < 1 →
      g t = (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
        K ρ t (Real.cos α) * (F (circleMap 0 ρ α)).re := by
    intro t ρ ht0 htρ hρ1
    have hρ0 : 0 < ρ := ht0.trans_lt htρ
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    have hdc : DiffContOnCl ℂ F (ball 0 |ρ|) := by
      rw [abs_of_pos hρ0]
      exact ⟨hF_diff.mono (ball_subset_closedBall.trans hsub),
        hF_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hpk := hdc.circleAverage_poissonKernel_smul (w := (t : ℂ))
      (by rw [abs_of_pos hρ0, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]; exact htρ)
    rw [abs_of_pos hρ0] at hpk
    have hcont_pk : ContinuousOn (poissonKernel 0 (t : ℂ)) (sphere 0 ρ) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      intro z hz
      have hzt : z ≠ (t : ℂ) := by
        intro h; subst h; rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg ht0] at hz; linarith
      simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzt))
    have hci_pk : CircleIntegrable (poissonKernel 0 (t : ℂ) • F) 0 ρ :=
      (hcont_pk.smul (hF_diff.continuousOn.mono (sphere_subset_closedBall.trans hsub))).circleIntegrable hρ0.le
    have hre := congrArg Complex.re hpk
    rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hci_pk, Real.circleAverage] at hre
    dsimp only [g]
    rw [← hre, smul_eq_mul, ← mul_assoc, mul_comm ((1 + t) / (1 - t)) (2 * Real.pi)⁻¹, mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun α _ => ?_
    have hpt : Complex.reCLM ((poissonKernel 0 (t : ℂ) • F) (circleMap 0 ρ α)) =
        poissonKernel 0 (t : ℂ) (circleMap 0 ρ α) * (F (circleMap 0 ρ α)).re := by
      simp [Complex.reCLM_apply]
    rw [Function.comp_apply, hpt, ← mul_assoc]
    congr 1
    rw [poissonKernel_def, sub_zero, sub_zero]
    have hcn : ‖circleMap 0 ρ α‖ = ρ := by simp [abs_of_pos hρ0]
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    have hdist : ‖circleMap 0 ρ α - (t : ℂ)‖ ^ 2 = ρ ^ 2 - 2 * ρ * t * Real.cos α + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, circleMap, zero_add]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      have hsc := Real.sin_sq_add_cos_sq α
      linear_combination ρ ^ 2 * hsc
    rw [hcn, htn, hdist]
  have hK1_lb : ∀ c : ℝ, -1 ≤ c → c ≤ 1 →
      ((r₂ - r) * (1 - r * r₂) / 8) * (1 + c) ≤
        ((1 + r₂) / (1 - r₂)) * ((1 - r₂ ^ 2) / (1 - 2 * r₂ * c + r₂ ^ 2)) -
        ((1 + r) / (1 - r)) * ((1 - r ^ 2) / (1 - 2 * r * c + r ^ 2)) := by
    intro c hc1 hc2
    have hd1 : 0 < 1 - 2 * r * c + r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
    have hd2 : 0 < 1 - 2 * r₂ * c + r₂ ^ 2 := by nlinarith [sq_nonneg (1 - r₂)]
    have h1mr : 1 - r ≠ 0 := by linarith
    have h1mr2 : 1 - r₂ ≠ 0 := by linarith
    have hsimp : ∀ t : ℝ, 1 - t ≠ 0 →
        ((1 + t) / (1 - t)) * ((1 - t ^ 2) / (1 - 2 * t * c + t ^ 2)) =
        (1 + t) ^ 2 / (1 - 2 * t * c + t ^ 2) := by
      intro t ht
      have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      rw [hfac, ← mul_div_mul_comm, mul_comm (1 + t) ((1 - t) * (1 + t)), mul_assoc,
        mul_div_mul_left _ _ ht]
      congr 1; ring
    have hid : ((1 + r₂) / (1 - r₂)) * ((1 - r₂ ^ 2) / (1 - 2 * r₂ * c + r₂ ^ 2)) -
        ((1 + r) / (1 - r)) * ((1 - r ^ 2) / (1 - 2 * r * c + r ^ 2)) =
        (2 * (r₂ - r) * (1 - r * r₂) * (1 + c)) /
          ((1 - 2 * r₂ * c + r₂ ^ 2) * (1 - 2 * r * c + r ^ 2)) := by
      rw [hsimp r₂ h1mr2, hsimp r h1mr, div_sub_div _ _ hd2.ne' hd1.ne']
      congr 1; ring
    rw [hid]
    have hd1_le : 1 - 2 * r * c + r ^ 2 ≤ 4 := by nlinarith
    have hd2_le : 1 - 2 * r₂ * c + r₂ ^ 2 ≤ 4 := by nlinarith
    have hprod_le : (1 - 2 * r₂ * c + r₂ ^ 2) * (1 - 2 * r * c + r ^ 2) ≤ 16 := by nlinarith
    have hnum_nn : 0 ≤ 2 * (r₂ - r) * (1 - r * r₂) * (1 + c) := by
      have h1 : 0 ≤ 1 - r * r₂ := by nlinarith
      have h2 : 0 ≤ 1 + c := by linarith
      have h3 : 0 ≤ r₂ - r := by linarith
      positivity
    calc ((r₂ - r) * (1 - r * r₂) / 8) * (1 + c)
        = (2 * (r₂ - r) * (1 - r * r₂) * (1 + c)) / 16 := by ring
      _ ≤ (2 * (r₂ - r) * (1 - r * r₂) * (1 + c)) /
            ((1 - 2 * r₂ * c + r₂ ^ 2) * (1 - 2 * r * c + r ^ 2)) :=
          div_le_div_of_nonneg_left hnum_nn (mul_pos hd2 hd1) hprod_le
  obtain ⟨L₁, _, hL₁⟩ := part4_K_unif hr₂1 hr0 hrr₂.le
  obtain ⟨L₂, _, hL₂⟩ := part4_K_unif hr₂1 (hr0.trans hrr₂.le) le_rfl
  have hρ_ineq : ∀ ρ : ℝ, (1 + r₂) / 2 ≤ ρ → ρ < 1 →
      ((r₂ - r) * (1 - r * r₂) / 8) * ((F 0).re + (ρ / 2) * (deriv F 0).re) -
        (L₁ + L₂) * (1 - ρ) * (F 0).re ≤ g r₂ - g r := by
    intro ρ hρ_ge hρ1
    have hρ0 : 0 < ρ := by linarith
    have hr_lt : r < ρ := by linarith
    have hr₂_lt : r₂ < ρ := by linarith
    rw [hg_repr r₂ ρ (hr0.trans hrr₂.le) hr₂_lt hρ1, hg_repr r ρ hr0 hr_lt hρ1, ← mul_sub]
    have hcontF : Continuous (fun α : ℝ => (F (circleMap 0 ρ α)).re) :=
      Complex.continuous_re.comp ((hF_diff.continuousOn.mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball hρ1))).comp_continuous
        (continuous_circleMap 0 ρ) (fun α => by simp [abs_of_pos hρ0]))
    have hcontK : ∀ t : ℝ, 0 ≤ t → t < ρ → Continuous (fun α : ℝ => K ρ t (Real.cos α)) := by
      intro t ht0 htρ
      dsimp only [K]
      refine continuous_const.mul (continuous_const.div ?_ ?_)
      · fun_prop
      · intro α
        have hρt : 0 ≤ ρ * t := mul_nonneg hρ0.le ht0
        have h1 : (ρ - t) ^ 2 ≤ ρ ^ 2 - 2 * ρ * t * Real.cos α + t ^ 2 := by
          nlinarith [Real.cos_le_one α]
        have hpos : 0 < (ρ - t) ^ 2 := sq_pos_of_pos (by linarith)
        linarith
    have hint_r₂ : IntervalIntegrable (fun α => K ρ r₂ (Real.cos α) * (F (circleMap 0 ρ α)).re)
        volume 0 (2 * Real.pi) := ((hcontK r₂ (hr0.trans hrr₂.le) hr₂_lt).mul hcontF).intervalIntegrable _ _
    have hint_r : IntervalIntegrable (fun α => K ρ r (Real.cos α) * (F (circleMap 0 ρ α)).re)
        volume 0 (2 * Real.pi) := ((hcontK r hr0 hr_lt).mul hcontF).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint_r₂ hint_r]
    have havg_F0 : (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), (F (circleMap 0 ρ α)).re = (F 0).re := by
      have hdc : DiffContOnCl ℂ F (ball 0 |ρ|) := by
        rw [abs_of_pos hρ0]
        exact ⟨hF_diff.mono (ball_subset_closedBall.trans (closedBall_subset_ball hρ1)),
          hF_diff.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
      have hci : CircleIntegrable F 0 ρ :=
        (hF_diff.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hρ1))).circleIntegrable hρ0.le
      have h1 := congrArg Complex.re hdc.circleAverage
      rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hci,
        Real.circleAverage, smul_eq_mul] at h1
      exact h1
    have hcos_avg := circleAverage_one_add_cos_mul_re hF_diff hρ0 hρ1
    have hlhs_eq :
        ((r₂ - r) * (1 - r * r₂) / 8) * ((F 0).re + (ρ / 2) * (deriv F 0).re) -
          (L₁ + L₂) * (1 - ρ) * (F 0).re =
        (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi),
          (((r₂ - r) * (1 - r * r₂) / 8) * (1 + Real.cos α) - (L₁ + L₂) * (1 - ρ)) *
            (F (circleMap 0 ρ α)).re := by
      rw [← hcos_avg, ← havg_F0]
      have h1 : IntervalIntegrable
          (fun α : ℝ => ((r₂ - r) * (1 - r * r₂) / 8) * ((1 + Real.cos α) * (F (circleMap 0 ρ α)).re))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_const.add Real.continuous_cos).mul hcontF)).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun α : ℝ => (L₁ + L₂) * (1 - ρ) * (F (circleMap 0 ρ α)).re)
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul hcontF).intervalIntegrable _ _
      have hring : ((r₂ - r) * (1 - r * r₂) / 8) * ((2 * Real.pi)⁻¹ *
            (∫ α in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos α) * (F (circleMap 0 ρ α)).re)) -
          (L₁ + L₂) * (1 - ρ) * ((2 * Real.pi)⁻¹ * (∫ α in (0 : ℝ)..(2 * Real.pi), (F (circleMap 0 ρ α)).re)) =
        (2 * Real.pi)⁻¹ * (
          ((r₂ - r) * (1 - r * r₂) / 8) * (∫ α in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos α) * (F (circleMap 0 ρ α)).re) -
          ((L₁ + L₂) * (1 - ρ)) * (∫ α in (0 : ℝ)..(2 * Real.pi), (F (circleMap 0 ρ α)).re)) := by ring
      rw [hring]
      congr 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub h1 h2]
      congr 1; ext α; ring
    rw [hlhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((continuous_const.mul (continuous_const.add Real.continuous_cos)).sub continuous_const).mul hcontF |>.intervalIntegrable _ _)
      (hint_r₂.sub hint_r) fun α _ => ?_
    have hF_nn : 0 ≤ (F (circleMap 0 ρ α)).re :=
      (hF_pos _ (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1)).le
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hF_nn
    have hc1 := Real.neg_one_le_cos α
    have hc2 := Real.cos_le_one α
    have hb1 := hK1_lb (Real.cos α) hc1 hc2
    have hu1 := (abs_le.mp (hL₁ ρ (Real.cos α) hρ_ge hρ1 hc1 hc2)).2
    have hu2 := (abs_le.mp (hL₂ ρ (Real.cos α) hρ_ge hρ1 hc1 hc2)).1
    dsimp only [K]
    linarith
  let ρn : ℕ → ℝ := fun n => 1 - ((1 - r₂) / 2) / ((n : ℝ) + 2)
  have hρn_ge : ∀ n : ℕ, (1 + r₂) / 2 ≤ ρn n := by
    intro n; dsimp [ρn]
    have : ((1 - r₂) / 2) / ((n : ℝ) + 2) ≤ (1 - r₂) / 2 := div_le_self (by linarith) (by linarith)
    linarith
  have hρn_lt : ∀ n : ℕ, ρn n < 1 := by
    intro n; dsimp [ρn]
    have : 0 < ((1 - r₂) / 2) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hρn_tend : Tendsto ρn atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact h'.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc]
        norm_num
    simpa [ρn, div_eq_mul_inv] using tendsto_const_nhds.sub (h0.const_mul ((1 - r₂) / 2))
  have hlim : Tendsto (fun n : ℕ =>
      ((r₂ - r) * (1 - r * r₂) / 8) * ((F 0).re + (ρn n / 2) * (deriv F 0).re) -
        (L₁ + L₂) * (1 - ρn n) * (F 0).re) atTop
      (𝓝 (((r₂ - r) * (1 - r * r₂) / 8) * ((F 0).re + (1 / 2) * (deriv F 0).re))) := by
    have h1 := (((tendsto_const_nhds (x := (F 0).re)).add
      ((hρn_tend.div_const 2).mul_const (deriv F 0).re)).const_mul
      ((r₂ - r) * (1 - r * r₂) / 8)).sub
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hρn_tend).const_mul (L₁ + L₂)).mul_const (F 0).re)
    simpa using h1
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hρ_ineq (ρn n) (hρn_ge n) (hρn_lt n))

/-- Schwarz lemma rigidity on the unit disk: if `Re F > 0` on `ball 0 1` and
`(F 0).re + (1/2) * (deriv F 0).re ≤ 0`, then `(F ζ).re = (F 0).re * ((1 - ζ) / (1 + ζ)).re`. -/
private lemma part4_case2_schwarz {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_pos : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (F ζ).re)
    (hderiv_re_le : (F 0).re + (1 / 2) * (deriv F 0).re ≤ 0) :
    ∀ ζ ∈ ball (0 : ℂ) 1, (F ζ).re = (F 0).re * ((1 - ζ) / (1 + ζ)).re := by
  have hU0_pos : 0 < (F 0).re := hF_pos 0 (mem_ball_self zero_lt_one)
  let ψ : ℂ → ℂ := fun ζ => (F ζ - F 0) / (F ζ + starRingEnd ℂ (F 0))
  have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 1, F ζ + starRingEnd ℂ (F 0) ≠ 0 := by
    intro ζ hζ h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
    linarith [hF_pos ζ hζ]
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (hF_diff.sub (differentiableOn_const _)).div
      (hF_diff.add (differentiableOn_const _)) hden_ne
  have hψ_zero : ψ 0 = 0 := by simp [ψ]
  have hψ_maps : MapsTo ψ (ball 0 1) (closedBall (ψ 0) 1) := by
    intro ζ hζ
    rw [hψ_zero, mem_closedBall_zero_iff]
    dsimp only [ψ]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne ζ hζ))]
    have hsq : ‖F ζ - F 0‖ ^ 2 ≤ ‖F ζ + starRingEnd ℂ (F 0)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
      nlinarith [hF_pos ζ hζ]
    nlinarith [norm_nonneg (F ζ - F 0), norm_nonneg (F ζ + starRingEnd ℂ (F 0))]
  have hψ_deriv0 : deriv ψ 0 = deriv F 0 / ((2 * (F 0).re : ℝ) : ℂ) := by
    have hFd : HasDerivAt F (deriv F 0) 0 :=
      (hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hden0 : F 0 + starRingEnd ℂ (F 0) = ((2 * (F 0).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    have hd := (hFd.sub_const (F 0)).div (hFd.add_const (starRingEnd ℂ (F 0)))
      (hden_ne 0 (mem_ball_self zero_lt_one))
    change deriv ((fun x => F x - F 0) / fun x => F x + starRingEnd ℂ (F 0)) 0 = _
    rw [hd.deriv, sub_self, zero_mul, sub_zero, hden0]
    have hne : ((2 * (F 0).re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hne]
  have hψ_dslope : dslope ψ 0 0 = deriv ψ 0 := dslope_same ψ 0
  have hnorm_le1 : ‖deriv ψ 0‖ ≤ 1 := by
    have h := Complex.norm_dslope_le_div_of_mapsTo_ball hψ_diff hψ_maps (mem_ball_self zero_lt_one)
    simpa [hψ_dslope] using h
  have hre_le_neg1 : (deriv ψ 0).re ≤ -1 := by
    rw [hψ_deriv0]
    have h2U : 0 < 2 * (F 0).re := by linarith
    rw [Complex.div_ofReal_re, div_le_iff₀ h2U]
    linarith
  have hnorm_eq1 : ‖deriv ψ 0‖ = 1 := by
    have hge1 : 1 ≤ ‖deriv ψ 0‖ := by
      have := Complex.abs_re_le_norm (deriv ψ 0)
      linarith [neg_le_abs (deriv ψ 0).re]
    exact le_antisymm hnorm_le1 hge1
  have hderiv_eq : deriv ψ 0 = -1 := by
    have hsq1 : (deriv ψ 0).re ^ 2 + (deriv ψ 0).im ^ 2 = 1 := by
      have := congrArg (fun x => x ^ 2) hnorm_eq1
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    have him0 : (deriv ψ 0).im = 0 := by nlinarith [sq_nonneg (deriv ψ 0).im]
    have hre_eq : (deriv ψ 0).re = -1 := by nlinarith
    exact Complex.ext (by simpa using hre_eq) (by simpa using him0)
  have hψ_aff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hψ_diff hψ_maps
    (mem_ball_self zero_lt_one) (by rw [hψ_dslope, hnorm_eq1, div_one])
  intro ζ hζ
  have h1p_ne : 1 + ζ ≠ 0 := by
    intro h0; have : ζ = -1 := eq_neg_of_add_eq_zero_right h0
    rw [mem_ball_zero_iff, this, norm_neg, norm_one] at hζ; exact lt_irrefl _ hζ
  have hψζ : ψ ζ = -ζ := by
    have h := hψ_aff hζ
    simp only [hψ_zero, zero_add, sub_zero, hψ_dslope, hderiv_eq, smul_eq_mul, mul_neg_one] at h
    exact h
  have hmul := (div_eq_iff (hden_ne ζ hζ)).mp hψζ
  have hF_eq : F ζ = ((F 0).re : ℂ) * ((1 - ζ) / (1 + ζ)) + ((F 0).im : ℂ) * Complex.I := by
    have hlin : F ζ * (1 + ζ) = F 0 - ζ * starRingEnd ℂ (F 0) := by linear_combination hmul
    have hlin2 : F ζ * (1 + ζ) = ((F 0).re : ℂ) * (1 - ζ) + ((F 0).im : ℂ) * Complex.I * (1 + ζ) := by
      rw [hlin]
      apply Complex.ext <;> simp <;> ring
    field_simp [h1p_ne]
    linear_combination hlin2
  rw [hF_eq]
  simp [Complex.mul_re]

/-- Step 4 of Theorem 1: contradiction excluding any positive harmonic limit with exponential decay. -/
private lemma part4_contradiction {g_lim : ℂ → ℂ} {θ β σ : ℝ} (hσ : 0 < σ)
    (hg_diff : DifferentiableOn ℂ g_lim {z : ℂ | 0 < z.im})
    (hg_pos : ∀ z : ℂ, 0 < z.im → 0 < (g_lim z).re)
    (hg_I : g_lim Complex.I = 1)
    (hg_2I : |(g_lim (2 * Complex.I)).re| ≤ 3 / 2)
    (hdecay : ∀ u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      |(g_lim (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I))).re -
        β * (mobiusRot θ ((u : ℂ) + (Y : ℂ) * Complex.I)).im| ≤
        C * Real.exp (-(σ / 2) * Y)) : False := by
  by_cases hsin : Real.sin θ = 0
  · have hcos_ne : Real.cos θ ≠ 0 := by
      intro h0; have := Real.sin_sq_add_cos_sq θ; rw [hsin, h0] at this; norm_num at this
    have hK_id : ∀ W : ℂ, mobiusRot θ W = W := by
      intro W; unfold mobiusRot; rw [hsin]
      have hcc : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, add_zero, zero_add]
      field_simp [hcc]
    obtain ⟨C, _, Y₀, hY₀, hdec0⟩ := hdecay 0
    refine part4_case1 (β := β) (C := C) hσ hY₀ hg_diff hg_pos hg_I hg_2I fun Y hY => ?_
    have h := hdec0 Y hY
    rw [Complex.ofReal_zero, zero_add, hK_id] at h
    simpa using h
  · let u₀ : ℝ := Real.cos θ / Real.sin θ
    let d : ℝ := 1 / Real.sin θ ^ 2
    have hd_pos : 0 < d := by dsimp [d]; positivity
    have hK_pole : ∀ Y : ℝ, 0 < Y →
        (mobiusRot θ ((u₀ : ℂ) + (Y : ℂ) * Complex.I)).im = d / Y := by
      intro Y hY
      rw [mobiusRot_im θ (by simp [hY])]
      have hsin_c : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
      have hden_eq : -(Real.sin θ : ℂ) * ((u₀ : ℂ) + (Y : ℂ) * Complex.I) + (Real.cos θ : ℂ) =
          -((Real.sin θ * Y : ℝ) : ℂ) * Complex.I := by
        dsimp only [u₀]; rw [Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hsin_c]; ring
      rw [hden_eq, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, sq_abs, mul_pow]
      have him_eq : ((u₀ : ℂ) + (Y : ℂ) * Complex.I).im = Y := by simp
      rw [him_eq]
      dsimp only [d]; field_simp [hsin, hY.ne']
    obtain ⟨C, hC0, Y₀, hY₀, hdec_u₀⟩ := hdecay u₀
    let φ : ℂ → ℂ := fun ζ => (u₀ : ℂ) + Complex.I * ((1 + ζ) / (1 - ζ))
    have h1ne : ∀ ζ : ℂ, ‖ζ‖ < 1 → 1 - ζ ≠ 0 := by
      intro ζ hζ h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hζ; exact lt_irrefl _ hζ
    have hφ_im : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < (φ ζ).im := by
      intro ζ hζ
      have hns : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr (h1ne ζ hζ)
      have him : (φ ζ).im = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
        simp only [φ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
          Complex.I_im, zero_mul, one_mul, Complex.div_re, Complex.add_re, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, Complex.sq_norm]
        simp only [Complex.normSq_apply] at hns ⊢
        field_simp [hns.ne']; ring
      rw [him]
      exact div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr (h1ne ζ hζ)))
    have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
      refine (differentiableOn_const _).add ((differentiableOn_const _).mul ?_)
      exact ((differentiableOn_const 1).add differentiableOn_id).div
        ((differentiableOn_const 1).sub differentiableOn_id)
        (fun ζ hζ => h1ne ζ (mem_ball_zero_iff.mp hζ))
    let F : ℂ → ℂ := fun ζ => g_lim (mobiusRot θ (φ ζ))
    have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
      hg_diff.comp ((mobiusRot_differentiableOn θ).comp hφ_diff
        (fun ζ hζ => hφ_im ζ (mem_ball_zero_iff.mp hζ)))
        (fun ζ hζ => mobiusRot_mem_uhp θ (hφ_im ζ (mem_ball_zero_iff.mp hζ)))
    have hF_pos : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (F ζ).re := fun ζ hζ =>
      hg_pos _ (mobiusRot_mem_uhp θ (hφ_im ζ (mem_ball_zero_iff.mp hζ)))
    let g : ℝ → ℝ := fun r => ((1 + r) / (1 - r)) * (F (r : ℂ)).re
    have hderiv_re_le : (F 0).re + (1 / 2) * (deriv F 0).re ≤ 0 := by
      let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
      let r2n : ℕ → ℝ := fun n => (1 + rn n) / 2
      have hY_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
          φ (r : ℂ) = (u₀ : ℂ) + (((1 + r) / (1 - r) : ℝ) : ℂ) * Complex.I := by
        intro r _ _; dsimp only [φ]; push_cast; ring
      have hg_dec : ∀ r : ℝ, 0 ≤ r → r < 1 → Y₀ ≤ (1 + r) / (1 - r) →
          |g r - β * d| ≤ C * ((1 + r) / (1 - r)) * Real.exp (-(σ / 2) * ((1 + r) / (1 - r))) := by
        intro r hr0 hr1 hYr
        have hY_pos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
        have hd := hdec_u₀ ((1 + r) / (1 - r)) hYr
        rw [hK_pole _ hY_pos] at hd
        have hFg : F (r : ℂ) = g_lim (mobiusRot θ ((u₀ : ℂ) + (((1 + r) / (1 - r) : ℝ) : ℂ) * Complex.I)) := by
          dsimp only [F]; rw [hY_eq r hr0 hr1]
        have hsub : g r - β * d = ((1 + r) / (1 - r)) *
            ((g_lim (mobiusRot θ ((u₀ : ℂ) + (((1 + r) / (1 - r) : ℝ) : ℂ) * Complex.I))).re -
              β * (d / ((1 + r) / (1 - r)))) := by
          have h1mr : 1 - r ≠ 0 := by linarith
          dsimp only [g]; rw [hFg]; field_simp [hY_pos.ne', h1mr]
        rw [hsub, abs_mul, abs_of_pos hY_pos]
        calc ((1 + r) / (1 - r)) * |(g_lim (mobiusRot θ ((u₀ : ℂ) + (((1 + r) / (1 - r) : ℝ) : ℂ) * Complex.I))).re -
              β * (d / ((1 + r) / (1 - r)))|
            ≤ ((1 + r) / (1 - r)) * (C * Real.exp (-(σ / 2) * ((1 + r) / (1 - r)))) :=
              mul_le_mul_of_nonneg_left hd hY_pos.le
          _ = C * ((1 + r) / (1 - r)) * Real.exp (-(σ / 2) * ((1 + r) / (1 - r))) := by ring
      have hbound_n : ∀ᶠ n : ℕ in atTop,
          (F 0).re + (1 / 2) * (deriv F 0).re ≤
            128 * C * ((n : ℝ) + 2) ^ 3 * Real.exp (-(σ / 2) * ((n : ℝ) + 2)) := by
        filter_upwards [eventually_ge_atTop (Nat.ceil Y₀ + 2)] with n hn
        have hn_real : Y₀ + 2 ≤ (n : ℝ) := by
          have := Nat.le_ceil Y₀
          have hn' : (Nat.ceil Y₀ + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        let k : ℝ := (n : ℝ) + 2
        have hk_ge : 2 ≤ k := by dsimp [k]; linarith
        have hk_pos : 0 < k := by linarith
        have hr_0 : 0 ≤ rn n := by
          dsimp only [rn]
          have : 1 / k ≤ 1 := div_le_one_of_le₀ (by linarith) hk_pos.le
          linarith
        have hr_lt1 : rn n < 1 := by
          dsimp only [rn]
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        have hr_lt2 : rn n < r2n n := by dsimp only [r2n]; linarith
        have hr2_lt1 : r2n n < 1 := by dsimp only [r2n]; linarith
        have h1mr : 1 - rn n = 1 / k := by dsimp only [rn, k]; ring
        have h1mr2 : 1 - r2n n = 1 / (2 * k) := by dsimp only [r2n, rn, k]; field_simp [hk_pos.ne']; ring
        have hYr : (1 + rn n) / (1 - rn n) = 2 * k - 1 := by
          rw [h1mr]; dsimp only [rn, k]; field_simp [hk_pos.ne']; ring
        have hYr2 : (1 + r2n n) / (1 - r2n n) = 4 * k - 1 := by
          rw [h1mr2]; dsimp only [r2n, rn, k]; field_simp [hk_pos.ne']; ring
        have hYr_ge : Y₀ ≤ (1 + rn n) / (1 - rn n) := by rw [hYr]; dsimp [k]; linarith
        have hYr2_ge : Y₀ ≤ (1 + r2n n) / (1 - r2n n) := by rw [hYr2]; dsimp [k]; linarith
        have hlb := part4_case2_diff_lb hF_diff hF_pos hr_0 hr_lt2 hr2_lt1
        have hcoeff_ge : 1 / (16 * k ^ 2) ≤ (r2n n - rn n) * (1 - rn n * r2n n) / 8 := by
          have h1 : r2n n - rn n = 1 / (2 * k) := by dsimp only [r2n, rn, k]; field_simp [hk_pos.ne']; ring
          have h2 : 1 / k ≤ 1 - rn n * r2n n := by
            have : rn n * r2n n ≤ rn n := mul_le_of_le_one_right hr_0 hr2_lt1.le
            linarith
          rw [h1]
          calc 1 / (16 * k ^ 2) = (1 / (2 * k)) * (1 / k) / 8 := by field_simp [hk_pos.ne']; ring
            _ ≤ (1 / (2 * k)) * (1 - rn n * r2n n) / 8 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        have hd1 := hg_dec (rn n) hr_0 hr_lt1 hYr_ge
        have hd2 := hg_dec (r2n n) (hr_0.trans hr_lt2.le) hr2_lt1 hYr2_ge
        have hg_sub : g (r2n n) - g (rn n) ≤ 8 * C * k * Real.exp (-(σ / 2) * k) := by
          have htri : g (r2n n) - g (rn n) ≤ |g (r2n n) - β * d| + |g (rn n) - β * d| := by
            have := abs_sub (g (r2n n) - β * d) (g (rn n) - β * d)
            have h1 : g (r2n n) - g (rn n) = (g (r2n n) - β * d) - (g (rn n) - β * d) := by ring
            rw [h1]; exact (le_abs_self _).trans this
          have hexp1 : Real.exp (-(σ / 2) * (2 * k - 1)) ≤ Real.exp (-(σ / 2) * k) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hexp2 : Real.exp (-(σ / 2) * (4 * k - 1)) ≤ Real.exp (-(σ / 2) * k) :=
            Real.exp_le_exp.mpr (by nlinarith)
          rw [hYr] at hd1; rw [hYr2] at hd2
          have h1 : C * (2 * k - 1) * Real.exp (-(σ / 2) * (2 * k - 1)) ≤
              2 * C * k * Real.exp (-(σ / 2) * k) := by
            calc C * (2 * k - 1) * Real.exp (-(σ / 2) * (2 * k - 1))
                ≤ C * (2 * k) * Real.exp (-(σ / 2) * k) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0) hexp1 (Real.exp_pos _).le (by positivity)
              _ = 2 * C * k * Real.exp (-(σ / 2) * k) := by ring
          have h2 : C * (4 * k - 1) * Real.exp (-(σ / 2) * (4 * k - 1)) ≤
              4 * C * k * Real.exp (-(σ / 2) * k) := by
            calc C * (4 * k - 1) * Real.exp (-(σ / 2) * (4 * k - 1))
                ≤ C * (4 * k) * Real.exp (-(σ / 2) * k) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC0) hexp2 (Real.exp_pos _).le (by positivity)
              _ = 4 * C * k * Real.exp (-(σ / 2) * k) := by ring
          have hnn : 0 ≤ 2 * C * k * Real.exp (-(σ / 2) * k) := by positivity
          linarith
        by_cases hsign : (F 0).re + (1 / 2) * (deriv F 0).re ≤ 0
        · exact hsign.trans (by positivity)
        · push Not at hsign
          have h1 : (1 / (16 * k ^ 2)) * ((F 0).re + (1 / 2) * (deriv F 0).re) ≤
              8 * C * k * Real.exp (-(σ / 2) * k) :=
            (mul_le_mul_of_nonneg_right hcoeff_ge hsign.le).trans (hlb.trans hg_sub)
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 16 * k ^ 2 by positivity)
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h2
          have h3 : 16 * k ^ 2 * (8 * C * k * Real.exp (-(σ / 2) * k)) =
              128 * C * ((n : ℝ) + 2) ^ 3 * Real.exp (-(σ / 2) * ((n : ℝ) + 2)) := by
            dsimp only [k]; ring
          linarith
      have hlim_zero : Tendsto (fun n : ℕ =>
          128 * C * ((n : ℝ) + 2) ^ 3 * Real.exp (-(σ / 2) * ((n : ℝ) + 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-x)) atTop (𝓝 0) :=
          Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
        have h2 : Tendsto (fun n : ℕ => (σ / 2) * ((n : ℝ) + 2)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (half_pos hσ)
        have h3 := (h1.comp h2).const_mul (128 * C / (σ / 2) ^ 3)
        rw [mul_zero] at h3
        refine h3.congr fun n => ?_
        simp only [Function.comp_apply]
        have hσ2 : σ / 2 ≠ 0 := (half_pos hσ).ne'
        rw [show -(σ / 2) * ((n : ℝ) + 2) = -((σ / 2) * ((n : ℝ) + 2)) by ring]
        field_simp [hσ2]
      exact ge_of_tendsto hlim_zero hbound_n
    have hF_re_eq := part4_case2_schwarz hF_diff hF_pos hderiv_re_le
    have hH_eq : ∀ W : ℂ, 0 < W.im →
        (g_lim (mobiusRot θ W)).re = ((F 0).re / d) * (mobiusRot θ W).im := by
      intro W hW
      let ζ := ((W - (u₀ : ℂ)) - Complex.I) / ((W - (u₀ : ℂ)) + Complex.I)
      have hW_sub_im : 0 < (W - (u₀ : ℂ)).im := by simp [hW]
      have hden_W : (W - (u₀ : ℂ)) + Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        dsimp only [ζ]
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_W)]
        have hsq : ‖(W - (u₀ : ℂ)) - Complex.I‖ ^ 2 < ‖(W - (u₀ : ℂ)) + Complex.I‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          nlinarith
        nlinarith [norm_nonneg ((W - (u₀ : ℂ)) - Complex.I), norm_nonneg ((W - (u₀ : ℂ)) + Complex.I)]
      have h1sub : 1 - ζ = 2 * Complex.I / ((W - (u₀ : ℂ)) + Complex.I) := by
        dsimp only [ζ]; field_simp [hden_W]; ring
      have h1add : 1 + ζ = 2 * (W - (u₀ : ℂ)) / ((W - (u₀ : ℂ)) + Complex.I) := by
        dsimp only [ζ]; field_simp [hden_W]; ring
      have hφζ : φ ζ = W := by
        have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        dsimp only [φ]
        rw [h1add, h1sub]
        field_simp [hden_W, h2I]; ring
      have hW_u₀_ne : W - (u₀ : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hrat : (1 - ζ) / (1 + ζ) = Complex.I / (W - (u₀ : ℂ)) := by
        rw [h1sub, h1add]; field_simp [hden_W, hW_u₀_ne]
      have hre_rat : ((1 - ζ) / (1 + ζ)).re = W.im / ‖W - (u₀ : ℂ)‖ ^ 2 := by
        rw [hrat, Complex.div_re, Complex.sq_norm]
        simp [Complex.sub_im, Complex.ofReal_im]
      have hK_im_eq : (mobiusRot θ W).im = d * (W.im / ‖W - (u₀ : ℂ)‖ ^ 2) := by
        rw [mobiusRot_im θ hW]
        have hsin_c : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
        have hfac : -(Real.sin θ : ℂ) * W + (Real.cos θ : ℂ) =
            -(Real.sin θ : ℂ) * (W - (u₀ : ℂ)) := by
          dsimp only [u₀]; rw [Complex.ofReal_div]; field_simp [hsin_c]; ring
        rw [hfac, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp only [d]; field_simp [hsin]
      have hFζ := hF_re_eq ζ hζ_ball
      change (g_lim (mobiusRot θ (φ ζ))).re = (F 0).re * ((1 - ζ) / (1 + ζ)).re at hFζ
      rw [hφζ, hre_rat] at hFζ
      rw [hFζ, hK_im_eq]
      field_simp [hd_pos.ne']
    have hg_lin : ∀ z : ℂ, 0 < z.im → (g_lim z).re = ((F 0).re / d) * z.im := by
      intro z hz
      have h := hH_eq (mobiusRot (-θ) z) (mobiusRot_mem_uhp (-θ) hz)
      rwa [mobiusRot_comp_neg θ hz] at h
    have hc1 : (F 0).re / d = 1 := by
      have hI := hg_lin Complex.I (by simp)
      rw [hg_I] at hI; simpa using hI.symm
    have hv2 : (g_lim (2 * Complex.I)).re = 2 := by
      have h2 := hg_lin (2 * Complex.I) (by simp)
      rw [hc1, one_mul] at h2; simpa using h2
    rw [hv2] at hg_2I
    norm_num at hg_2I


end OMA.P_arxiv_2609_28509_R2_H1

theorem OMA.solution : OMA.R_arxiv_2609_28509_R2.H1 := by
  intro f g hf hg hf0 hg0 hord hW ⟨δ, hδ, hcusp⟩
  obtain ⟨Q, hQa, hQ0, hQne, hfgQ⟩ :=
    OMA.P_arxiv_2609_28509_R2_H1.exists_analytic_quotient hf hg hf0 hg0 hord
  obtain ⟨L, hLa, hL0, hexpL⟩ :=
    OMA.P_arxiv_2609_28509_R2_H1.exists_analytic_log hQa hQ0 hQne
  have hfg : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp (L z) * g z := by
    intro z hz
    rw [hfgQ z hz, hexpL z hz]
  have hL_avg : ∀ r : ℝ, 0 < r → r < 1 →
      Real.circleAverage (fun z => |(L z).re|) 0 r ≤ 24 * (1 - Real.log (1 - r)) ^ 2 :=
    fun r hr0 hr1 =>
      OMA.P_arxiv_2609_28509_R2_H1.circleAverage_abs_re_log_le hf hg hf0 hg0 hLa hfg hW hr0 hr1
  obtain ⟨hG_per, hG_diff, hG_bdd, hV_poisson, _, hM_anti, _, hM_tend, hM_cont, hM_zero⟩ :=
    OMA.P_arxiv_2609_28509_R2_H1.uhl_setup hLa hL0 hL_avg
  intro q hq
  by_cases hM0 : ∃ y : ℝ, 0 < y ∧
      (∫ x in (0 : ℝ)..1,
        |(L (Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)))).re|) = 0
  · obtain ⟨y, hy, hMy⟩ := hM0
    have hLq := hM_zero y hy hMy q (mem_ball_zero_iff.mpr hq)
    rw [hfg q (mem_ball_zero_iff.mpr hq), hLq, Complex.exp_zero, one_mul]
  · push Not at hM0
    have hM_pos : ∀ y : ℝ, 0 < y →
        0 < ∫ x in (0 : ℝ)..1,
          |(L (Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)))).re| := by
      intro y hy
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..1,
          |(L (Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)))).re| :=
        intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _
      exact lt_of_le_of_ne hnn (Ne.symm (hM0 y hy))
    obtain ⟨x, y, g_lim, hy, hV_ne, hvn_bdd, hg_diff, hg_pos, hg_I, hg_2I, hGn_tend⟩ :=
      OMA.P_arxiv_2609_28509_R2_H1.part2_rescaling_limit hG_per hG_diff hG_bdd hV_poisson
        hM_anti hM_tend hM_cont hM_pos
    obtain ⟨θ, β, σ, hσ, hdecay⟩ :=
      OMA.P_arxiv_2609_28509_R2_H1.part3_extract_limit hδ hLa hfg hcusp hy hV_ne hvn_bdd hGn_tend
    exact False.elim
      (OMA.P_arxiv_2609_28509_R2_H1.part4_contradiction hσ hg_diff hg_pos hg_I hg_2I hdecay)
