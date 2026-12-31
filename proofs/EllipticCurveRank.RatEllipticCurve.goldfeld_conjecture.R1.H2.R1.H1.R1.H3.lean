import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
# Nonvanishing somewhere and finite order everywhere

Credit to @mjkang-estrella (Codex, gpt-6.3-astra and Claude Opus 5.5).
Convergence at 2 is enough for the limit on the positive real axis.
This argument needs no general zero-free region.
-/
open Filter Complex Topology

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro f one Λ entire expansion
  let L : ℂ → ℂ := fun s => Λ s * (Gammaℂ s)⁻¹
  have an : ∀ z, AnalyticAt ℂ L z :=
    (entire.mul differentiable_Gammaℂ_inv).analyticAt
  have series (s : ℂ) (h : 3/2 < s.re) : L s = LSeries f s :=
    (expansion s h).LSeries_eq.symm
  refine ⟨L,an,series,fun z => ?_⟩
  have hne : analyticOrderAt L z ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have zero : Set.EqOn L 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun x _ => an x)
        isPreconnected_univ (Set.mem_univ z) htop
    have conv := (expansion 2 (by norm_num)).LSeriesSummable
    have lim : Tendsto (fun t : ℝ => LSeries f t) atTop (𝓝 1) := by
      rw [← one]
      exact LSeries.tendsto_atTop (conv.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    have eventually : (fun t : ℝ => LSeries f t) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop (3/2 : ℝ)] with t ht
      exact (series t (by simpa using ht)).symm.trans (zero (Set.mem_univ _))
    exact one_ne_zero (tendsto_nhds_unique (lim.congr' eventually) tendsto_const_nhds)
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨a,?_⟩
  rw [(an z).meromorphicOrderAt_eq, ← ha]
  rfl
