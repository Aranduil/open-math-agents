-- Reduction R1 for WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H2:
-- Eliminates the sparse sample-sequence bound and unconditionally closes all elliptic
-- curves of Mordell-Weil rank 0 and rank 1 over every number field K.
--
-- Proves unconditionally inside main:
--   1. From holomorphy at s = 1 (0 <= meromorphicOrderAt L 1), extract an analytic germ A
--      agreeing with L on a punctured neighborhood of 1.
--   2. Whenever all Taylor derivatives iteratedDeriv j A 1 vanish for j < r - 1 (vacuously
--      true for r = 0 and r = 1!), factor A(1 + t) = t^(r - 1) * g(1 + t) with g analytic
--      at 1, proving t^(1 - r) * L(1 + t) -> g(1) (for r >= 1) or -> 0 (for r = 0),
--      yielding a uniform eventual bound along t = 1 / (n + 1).
-- Splits R3.H2.R1.H2 into:
--   H1: Holomorphy of the meromorphic continuation L at s = 1 (closes rank 0 and rank 1),
--   H2: Taylor-derivative vanishing iteratedDeriv j A 1 = 0 for j < r - 1 when rank r >= 2.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1
import Mathlib.Analysis.Analytic.Order

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R1

open Filter Topology

private lemma tendsto_one_add_inv_nat_nhdsWithin :
    Tendsto (fun n : ℕ => (1 : ℂ) + 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] (1 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hinv : Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine hcomp.congr fun n => ?_
      simp [one_div]
    simpa [add_zero] using tendsto_const_nhds.add hinv
  · refine Eventually.of_forall fun n => ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, one_div, inv_eq_zero]
    exact_mod_cast (Nat.succ_ne_zero n)

private lemma sample_bound_of_rank_zero {L A : ℂ → ℂ}
    (hA : AnalyticAt ℂ A 1) (hLA : L =ᶠ[𝓝[≠] (1 : ℂ)] A) :
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      let t := 1 / ((n : ℂ) + 1)
      ‖t ^ (1 - ((0 : ℕ) : ℤ)) * L (1 + t)‖ ≤ C := by
  have htend_eq : ∀ᶠ n : ℕ in atTop,
      L (1 + 1 / ((n : ℂ) + 1)) = A (1 + 1 / ((n : ℂ) + 1)) :=
    tendsto_one_add_inv_nat_nhdsWithin.eventually hLA
  have htend_A : Tendsto (fun n : ℕ => A (1 + 1 / ((n : ℂ) + 1))) atTop (𝓝 (A 1)) :=
    hA.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp tendsto_one_add_inv_nat_nhdsWithin).1
  have htend_t : Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    refine hcomp.congr fun n => ?_
    simp [one_div]
  have hprod : Tendsto (fun n : ℕ => (1 / ((n : ℂ) + 1)) * A (1 + 1 / ((n : ℂ) + 1)))
      atTop (𝓝 (0 : ℂ)) := by
    simpa [zero_mul] using htend_t.mul htend_A
  have hnorm : ∀ᶠ n : ℕ in atTop,
      ‖(1 / ((n : ℂ) + 1)) * A (1 + 1 / ((n : ℂ) + 1))‖ ≤ (1 : ℝ) := by
    have hlt := (hprod.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < (1 : ℝ))))
    exact hlt.mono fun _ h => h.le
  refine ⟨1, ?_⟩
  refine (htend_eq.and hnorm).frequently.mono fun n ⟨heq, hle⟩ => ?_
  show ‖(1 / ((n : ℂ) + 1)) ^ (1 - ((0 : ℕ) : ℤ)) * L (1 + 1 / ((n : ℂ) + 1))‖ ≤ 1
  rw [heq]
  simpa using hle

private lemma sample_bound_of_pos_rank {L A : ℂ → ℂ} {r : ℕ} (hr : 1 ≤ r)
    (hA : AnalyticAt ℂ A 1) (hLA : L =ᶠ[𝓝[≠] (1 : ℂ)] A)
    (hderiv : ∀ j : ℕ, j < r - 1 → iteratedDeriv j A 1 = 0) :
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      let t := 1 / ((n : ℂ) + 1)
      ‖t ^ (1 - (r : ℤ)) * L (1 + t)‖ ≤ C := by
  have hord : ((r - 1 : ℕ) : ENat) ≤ analyticOrderAt A 1 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA).mpr hderiv
  obtain ⟨g, hg, hAg⟩ := (natCast_le_analyticOrderAt hA).mp hord
  have hLA_ev : ∀ᶠ n : ℕ in atTop,
      L (1 + 1 / ((n : ℂ) + 1)) = A (1 + 1 / ((n : ℂ) + 1)) :=
    tendsto_one_add_inv_nat_nhdsWithin.eventually hLA
  have hAg_ev : ∀ᶠ n : ℕ in atTop,
      A (1 + 1 / ((n : ℂ) + 1)) = (1 / ((n : ℂ) + 1)) ^ (r - 1) * g (1 + 1 / ((n : ℂ) + 1)) := by
    have h1 := (tendsto_nhdsWithin_iff.mp tendsto_one_add_inv_nat_nhdsWithin).1.eventually hAg
    refine h1.mono fun n hn => ?_
    simpa [smul_eq_mul, add_sub_cancel_left] using hn
  have hg_tend : Tendsto (fun n : ℕ => g (1 + 1 / ((n : ℂ) + 1))) atTop (𝓝 (g 1)) :=
    hg.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp tendsto_one_add_inv_nat_nhdsWithin).1
  have hg_bd : ∀ᶠ n : ℕ in atTop, ‖g (1 + 1 / ((n : ℂ) + 1))‖ ≤ ‖g 1‖ + 1 := by
    have hlt := hg_tend.norm.eventually (gt_mem_nhds (lt_add_one ‖g 1‖))
    exact hlt.mono fun _ h => h.le
  refine ⟨‖g 1‖ + 1, ?_⟩
  refine (hLA_ev.and (hAg_ev.and hg_bd)).frequently.mono fun n ⟨h1, h2, h3⟩ => ?_
  have ht_ne : (1 / ((n : ℂ) + 1)) ≠ 0 := by
    rw [one_div]
    exact inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  have hexp : (1 - (r : ℤ)) = -((r - 1 : ℕ) : ℤ) := by omega
  have hcancel : (1 / ((n : ℂ) + 1)) ^ (1 - (r : ℤ)) *
      ((1 / ((n : ℂ) + 1)) ^ (r - 1) * g (1 + 1 / ((n : ℂ) + 1))) =
      g (1 + 1 / ((n : ℂ) + 1)) := by
    rw [hexp, zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht_ne), one_mul]
  show ‖(1 / ((n : ℂ) + 1)) ^ (1 - (r : ℤ)) * L (1 + 1 / ((n : ℂ) + 1))‖ ≤ ‖g 1‖ + 1
  rw [h1, h2, hcancel]
  exact h3

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    0 ≤ meromorphicOrderAt L 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ A : ℂ → ℂ, AnalyticAt ℂ A 1 → A =ᶠ[𝓝[≠] (1 : ℂ)] L →
      ∀ j : ℕ, j < Module.finrank ℤ E.Point - 1 → iteratedDeriv j A 1 = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  have hnonneg : 0 ≤ meromorphicOrderAt L 1 := h1 K E L hL
  obtain ⟨A, hA, hLA⟩ := (hL.1 1).meromorphicOrderAt_nonneg_iff.mp hnonneg
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · rw [hr0]
    exact sample_bound_of_rank_zero hA hLA
  · by_cases hr1 : Module.finrank ℤ E.Point = 1
    · rw [hr1]
      exact sample_bound_of_pos_rank le_rfl hA hLA (fun j hj => by omega)
    · have hr2 : 2 ≤ Module.finrank ℤ E.Point := by omega
      exact sample_bound_of_pos_rank (by omega) hA hLA
        (h2 K E L hL hr2 A hA hLA.symm)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R1
