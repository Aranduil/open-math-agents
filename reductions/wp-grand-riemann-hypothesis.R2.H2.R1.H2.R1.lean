import OMAReductions.R_wp_grand_riemann_hypothesis_R2_H2_R1
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- Reduction wp-grand-riemann-hypothesis.R2.H2.R1.H2.R1 of Grand Riemann hypothesis (odd rank).
-- Unconditionally establishes:
-- 1. Analyticity at w = 0 of every finite Euler-denominator product P(w) along the shifted
--    Cayley chart w -> 1/2 + a * ((2 + w) / (1 - w) - 1/2).
-- 2. Convergence of the normalized j-th forward difference
--    (fwdDiff 1)^[j] (fun x => P (x * h)) 0 / (h^j * j!) to iteratedDeriv j P 0 / j!
--    as h = 1 / (N + 1) -> 0 (adapting the forward-difference Taylor lemmas from @MonMothma1ABY,
--    R2.H2.R1), proving the converse bridge that completely eliminates the discrete forward-
--    difference grid (fwdDiff, M, N, h) in favor of pure analytic Taylor coefficients at w = 0.
-- Splits the odd-rank Taylor-coefficient bound by automorphic rank:
-- H1: Rank n = 1 (GL(1) Hecke, Dirichlet, and Dedekind L-functions).
-- H2: Higher odd rank n >= 3 (GL(2k+1) unitary cuspidal automorphic L-functions).
-- Author: Xavier Butler (with AI research assistance).

namespace OMA.R_wp_grand_riemann_hypothesis_R2_H2_R1_H2_R1

open NumberField IsDedekindDomain OMA.S_wp_grand_riemann_hypothesis
open Filter Set Topology

private lemma norm_two {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 :=
    (Ideal.absNorm_eq_zero_iff (I := v.asIdeal)).not.mpr v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 :=
    (Ideal.absNorm_eq_one_iff (I := v.asIdeal)).not.mpr v.isMaximal.ne_top
  omega

private lemma entire_denominator (n q : ℕ) (hq : 0 < q) (cv : ℕ → ℂ) :
    Differentiable ℂ (fun z => (localFactor n q cv z)⁻¹) := by
  simp only [localFactor, inv_inv]
  apply Differentiable.fun_sum
  intro k _
  apply Differentiable.const_mul
  intro z
  exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hq.ne'))

private lemma analyticAt_finite_euler_prod {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ)
    (a : ℝ) (T : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) :
    AnalyticAt ℂ
      (fun w : ℂ => ∏ v ∈ T,
        (localFactor n (Ideal.absNorm v.1.asIdeal) (c v.1)
          (1 / 2 + (a : ℂ) * ((2 + w) / (1 - w) - 1 / 2)))⁻¹) 0 := by
  let u : ℂ → ℂ := fun z => 1 / 2 + (a : ℂ) * (z - 1 / 2)
  have hu : Differentiable ℂ u := by unfold u; fun_prop
  have hfin : Differentiable ℂ (fun z => ∏ v ∈ T,
      (localFactor n (Ideal.absNorm v.1.asIdeal) (c v.1) (u z))⁻¹) :=
    Differentiable.fun_finsetProd fun v _ =>
      (entire_denominator n _ (lt_trans Nat.zero_lt_one (norm_two v.1)) (c v.1)).comp hu
  have hchart : AnalyticAt ℂ (fun w : ℂ => (2 + w) / (1 - w)) 0 :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (by simp)
  exact (hfin.differentiableOn.analyticOnNhd isOpen_univ _ (mem_univ _)).comp hchart

private lemma diff_partial (p : FormalMultilinearSeries ℂ ℂ ℂ) (j : ℕ) (h : ℂ) :
    (fwdDiff (1 : ℂ))^[j] (fun x => p.partialSum (j + 1) (x * h)) 0 =
      (h ^ j * p.coeff j) * (j.factorial : ℂ) := by
  have hp : (fun x => p.partialSum (j + 1) (x * h)) =
      ∑ k ∈ Finset.range (j + 1), (h ^ k * p.coeff k) • (fun x : ℂ => x ^ k) := by
    funext x
    rw [Finset.sum_apply, FormalMultilinearSeries.partialSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_pow]
    ring
  rw [hp, fwdDiff_iter_finsetSum, Finset.sum_range_succ]
  have hz : (∑ k ∈ Finset.range j,
      (fwdDiff (1 : ℂ))^[j] ((h ^ k * p.coeff k) • (fun x : ℂ => x ^ k))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (Finset.mem_range.mp hk), smul_zero]
  rw [hz, zero_add, fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial, Pi.smul_apply, smul_eq_mul]
  simp

private lemma grid_remainder {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hg : HasFPowerSeriesAt G p 0) (j : ℕ) (x : ℂ) (h : ℕ → ℂ)
    (ht : Tendsto h atTop (𝓝 0)) (h0 : ∀ N, h N ≠ 0) :
    Tendsto (fun N => (G (x * h N) - p.partialSum (j + 1) (x * h N)) / (h N) ^ j)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := (hg.isBigO_sub_partialSum_pow (j + 1)).exists_pos
  have hxt : Tendsto (fun N => x * h N) atTop (𝓝 0) := by
    simpa using ht.const_mul x
  apply squeeze_zero_norm' (a := fun N => C * ‖x‖ ^ (j + 1) * ‖h N‖)
  · filter_upwards [hxt.eventually hC.bound] with N hn
    rw [zero_add, Real.norm_of_nonneg (by positivity), norm_mul, mul_pow] at hn
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr (h0 N)) j)]
    exact hn.trans_eq (by rw [pow_succ ‖h N‖]; ring)
  · simpa using ht.norm.const_mul (C * ‖x‖ ^ (j + 1))

private lemma diff_converges {A B : ℕ → ℂ → ℂ} {d : ℕ → ℂ}
    (h : ∀ x, Tendsto (fun N => (A N x - B N x) / d N) atTop (𝓝 0)) (j : ℕ) :
    ∀ x, Tendsto (fun N => ((fwdDiff (1 : ℂ))^[j] (A N) x -
      (fwdDiff (1 : ℂ))^[j] (B N) x) / d N) atTop (𝓝 0) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro x
    have ht := (ih (x + 1)).sub (ih x)
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun N => ?_)
    simp only [Function.iterate_succ_apply', fwdDiff]
    ring

private lemma grid_taylor {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (j : ℕ)
    (h : ℕ → ℂ) (ht : Tendsto h atTop (𝓝 0)) (h0 : ∀ N, h N ≠ 0) :
    Tendsto (fun N => (fwdDiff (1 : ℂ))^[j] (fun x => G (x * h N)) 0 /
        ((h N) ^ j * (j.factorial : ℂ))) atTop (𝓝 (iteratedDeriv j G 0 / (j.factorial : ℂ))) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    (fun i => iteratedDeriv i G 0 / (i.factorial : ℂ))
  have hp : HasFPowerSeriesAt G p 0 := hG.hasFPowerSeriesAt
  have hlim := diff_converges
    (A := fun N x => G (x * h N)) (B := fun N x => p.partialSum (j + 1) (x * h N))
    (d := fun N => (h N) ^ j) (fun x => grid_remainder hp j x h ht h0) j 0
  have hv := (hlim.div_const (j.factorial : ℂ)).add_const (p.coeff j)
  rw [zero_div, zero_add, show p.coeff j = _ from FormalMultilinearSeries.coeff_ofScalars] at hv
  refine hv.congr' (Eventually.of_forall fun N => ?_)
  rw [diff_partial]
  have hn := h0 N
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  dsimp only [p]
  rw [FormalMultilinearSeries.coeff_ofScalars]
  field_simp
  ring_nf
  all_goals simp_rw [mul_comm (h N)]

private lemma exists_grid_bound_of_taylor {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (j m : ℕ) (C : ℝ)
    (htay : ‖iteratedDeriv j G 0 / (j.factorial : ℂ)‖ * ((m : ℝ) / (m + 1)) ^ j ≤ C) :
    ∀ M : ℕ, ∃ N : ℕ, M + j ≤ N ∧
      let h := (1 : ℂ) / (N + 1)
      ‖(fwdDiff (1 : ℂ))^[j] (fun x => G (x * h)) 0 / (h ^ j * (j.factorial : ℂ))‖ *
        ((m : ℝ) / (m + 1)) ^ j ≤ C + 1 := by
  let h : ℕ → ℂ := fun N => (1 : ℂ) / (N + 1)
  have hn : ∀ N, h N ≠ 0 := by
    intro N
    have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (show N + 1 ≠ 0 by omega)
    exact div_ne_zero one_ne_zero hN
  have hlim : Tendsto
      (fun N => ‖(fwdDiff (1 : ℂ))^[j] (fun x => G (x * h N)) 0 /
          ((h N) ^ j * (j.factorial : ℂ))‖ * ((m : ℝ) / (m + 1)) ^ j)
      atTop (𝓝 (‖iteratedDeriv j G 0 / (j.factorial : ℂ)‖ * ((m : ℝ) / (m + 1)) ^ j)) :=
    (grid_taylor hG j h tendsto_one_div_add_atTop_nhds_zero_nat hn).norm.mul_const _
  have hev : ∀ᶠ N in atTop,
      ‖(fwdDiff (1 : ℂ))^[j] (fun x => G (x * h N)) 0 /
          ((h N) ^ j * (j.factorial : ℂ))‖ * ((m : ℝ) / (m + 1)) ^ j < C + 1 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  intro M
  refine ⟨max (M + j) N₀, le_max_left _ _, (hN₀ _ (le_max_right _ _)).le⟩

/-- Pure Cauchy-Taylor coefficient bound on finite Euler denominators for rank n = 1 (GL(1)). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 1 → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ, ∀ B : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    ∃ T : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, B ⊆ T ∧
      let P := fun w : ℂ => ∏ v ∈ T,
        (localFactor 1 (Ideal.absNorm v.1.asIdeal) (c v.1)
          (1 / 2 + (4 : ℂ) * ((2 + w) / (1 - w) - 1 / 2)))⁻¹
      ‖iteratedDeriv j P 0 / (j.factorial : ℂ)‖ * ((m : ℝ) / (m + 1)) ^ j ≤ C

/-- Pure Cauchy-Taylor coefficient bound on finite Euler denominators for odd rank n >= 3. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n % 2 ≠ 0 → 3 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
    let a : ℝ := (n : ℝ) ^ 2 + n + 2
    ∀ m : ℕ, ∃ C : ℝ, ∀ j : ℕ, ∀ B : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    ∃ T : Finset {v : HeightOneSpectrum (𝓞 K) // v ∉ S}, B ⊆ T ∧
      let P := fun w : ℂ => ∏ v ∈ T,
        (localFactor n (Ideal.absNorm v.1.asIdeal) (c v.1)
          (1 / 2 + (a : ℂ) * ((2 + w) / (1 - w) - 1 / 2)))⁻¹
      ‖iteratedDeriv j P 0 / (j.factorial : ℂ)‖ * ((m : ℝ) / (m + 1)) ^ j ≤ C

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ n hodd hge1 φ ω hcusp S c hhecke
  dsimp only
  intro m
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨C, hC⟩ := h1 K φ ω hcusp S c hhecke m
    refine ⟨C + 1, fun j B => ?_⟩
    obtain ⟨T, hBT, hT⟩ := hC j B
    have ha4 : ((((1 : ℕ) : ℝ) ^ 2 + (1 : ℕ) + 2 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
    have h4c : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
    refine ⟨T, hBT, ?_⟩
    simpa only [ha4, h4c] using
      exists_grid_bound_of_taylor (analyticAt_finite_euler_prod 1 S c 4 T) j m C hT
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨C, hC⟩ := h2 K n hodd hn3 φ ω hcusp S c hhecke m
    refine ⟨C + 1, fun j B => ?_⟩
    obtain ⟨T, hBT, hT⟩ := hC j B
    refine ⟨T, hBT, ?_⟩
    exact exists_grid_bound_of_taylor
      (analyticAt_finite_euler_prod n S c ((n : ℝ) ^ 2 + n + 2) T) j m C hT

end OMA.R_wp_grand_riemann_hypothesis_R2_H2_R1_H2_R1
