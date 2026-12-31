import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1
import Mathlib

-- Step RiemannZetaMoments.moment_isEquiv.R1.H2
-- Credit: @soyo-seoul (assembly and specialization to the low-moment step)
/-
# The classical second and fourth moments on the critical line

We give the two witnesses explicitly. The second moment uses the Hardy–Littlewood
mean square formula. For the fourth moment we combine the mean square approximation
for ζ², cancellation away from the diagonal, and the divisor-square asymptotic
using Ingham's argument. The diagonal contributes twice 1/(4π²).

The analytic proofs below are from the five cited files in open-math-agents.
They are included here because the step imports only its parent reduction and Mathlib.
We scope the components separately, name their conclusions and state the two
asymptotics directly in terms of the parent module's normalized moment.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/proofs/RiemannZetaMoments.moment_isEquiv-77.lean
-- Sky (@ChironTheCentaur), port by @senamakel
section SecondMoment

/-
Ported from an existing public Lean proof; the mathematics and the Lean proof are the original author's.
Original: https://github.com/ChironTheCentaur/rh-lab-zeta-second-moment/blob/02173eb934a76c5ca607a03fbc2eadef816b78fe/ZetaMomentsFC/Main.lean  (theorem RiemannZetaMoments.moment_isEquiv₁)
Original author: Sky (GitHub: ChironTheCentaur)   Licence: Apache-2.0 (LICENSE; Zeta23 parts: LICENSE.zeta23)
Submitted to lefttosolve.com by @senamakel; ported to Lean v4.33.1 / formal-conjectures 9097e2f.
Changes: the import closure of ZetaMomentsFC/Main.lean flattened into one file (each module in its own section) and
pruned to the declarations the result depends on; the copy of formal-conjectures' moment dropped in favour of the
imported one; local notations (ζ, ζ', ζ₀, Λ) expanded, the fun_prop attribute and two set_option lines removed
(one fun_prop call replaced by the explicit lemma), and API drift between Mathlib 56a00585 and the pin fixed
(Real.arctan made explicit in three lemmas, two RectangleIntegral rewrites closed with smul_add and abel).

NOTICE of the original package, retained as Apache-2.0 requires:

  ZetaSecondMoment (standalone package)
  Copyright 2026 Sky (GitHub: ChironTheCentaur)

  The original work in this package (ZetaMomentsFC/, LeanClassics/, ZetaSecondMoment.lean, check.py,
  AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

  The definition moment and the statement of moment_isEquiv₁ in ZetaMomentsFC/Main.lean are copied verbatim
  from google-deepmind/formal-conjectures (FormalConjectures/Paper/RiemannZetaMoments.lean, commit ea8e3e19),
  Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.

  Zeta23/ is a subset of zeta-23-lean, Copyright 2026 Anthropic, PBC, licensed under the Apache License,
  Version 2.0 (LICENSE.zeta23, NOTICE.zeta23), as ported to Lean v4.35.0 / Mathlib 56a005855ea1.

NOTICE.zeta23 of the original package:

  Zeta23 - a Lean 4 formalization of critical-line zero-proportion theorems
  Copyright 2026 Anthropic, PBC

  This product is licensed under the Apache License, Version 2.0 (see LICENSE).

  This product includes software derived from PrimeNumberTheoremAnd
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
  Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
  The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
  (source file, upstream commit, original copyright line) and a description of the local modifications.
  Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
  Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.
-/

-- ===== LeanClassics.ZetaRealBounds =====
section
/-
# For real `σ > 1`, `1/(σ − 1) ≤ ζ(σ) ≤ σ/(σ − 1)`

`one_div_sub_one_le_norm_zeta` and `norm_zeta_le_div_sub_one`: for real `σ > 1`,
`1/(σ − 1) ≤ |ζ(σ)| ≤ σ/(σ − 1)`.

Proof. Mathlib's `ZetaAsymptotics.termTSum_of_lt` gives
`T(σ) = 1/(σ − 1) − Z/σ`, where `Z = ∑ 1/(n + 1)^σ = ζ(σ)` and
`T(σ) = ∑_{n ≥ 1} ∫_n^{n+1} (x − n) x^{−σ−1} dx`. Each integrand is between `0` and `x^{−σ−1}`,
so `0 ≤ T(σ) ≤ ∫_1^∞ x^{−σ−1} dx = 1/σ`.
-/

open Complex Real Set Filter Topology ZetaAsymptotics

end

-- ===== LeanClassics.ZetaMeanSquare =====
section
/-
# For `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|² dt → ζ(2σ)`

`tendsto_mean_sq_zeta`: for `σ > 1`, `(1/T) ∫_0^T |ζ(σ + it)|² dt → |ζ(2σ)|` as `T → ∞`.

`tendsto_mean_sq` is the general statement it comes from: if `∑ |a_n| < ∞`, the real frequencies
`λ_n` are distinct and `F(t) = ∑ a_n e^{i λ_n t}` is continuous, then
`(1/T) ∫_0^T |F(t)|² dt → ∑ |a_n|²`.

Proof. For a finite sum, expanding `|F|²` leaves the diagonal `T ∑ |a_n|²` plus cross terms
`a_m ā_n ∫_0^T e^{i(λ_m − λ_n)t} dt`, each at most `2|a_m||a_n|/|λ_m − λ_n|` (`finite_mean`). The
tail beyond `N` is uniformly at most `∑_{n ≥ N} |a_n|`. For `ζ`, `a_n = (n + 1)^{−σ}` and
`λ_n = −log(n + 1)`.
-/

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ZetaMeanSquare

lemma exp_mul_conj (x y t : ℝ) :
    cexp ((x : ℂ) * t * I) * (starRingEnd ℂ) (cexp ((y : ℂ) * t * I)) =
      cexp (((x - y : ℝ) : ℂ) * t * I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma continuous_term (c : ℂ) (x : ℝ) : Continuous fun t : ℝ => c * cexp ((x : ℂ) * t * I) := by
  fun_prop

lemma norm_cexp_mul (x t : ℝ) : ‖cexp ((x : ℂ) * t * I)‖ = 1 := by
  rw [show (x : ℂ) * t * I = ((x * t : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma term_eq (n : ℕ) (σ t : ℝ) :
    1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) =
      ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) * cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [one_div, ← cpow_neg, hc, cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.ofReal_log hx.le]
  congr 1
  push_cast; ring

end LeanClassics.ZetaMeanSquare
end
end

-- ===== Zeta23.MV.Spacing =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-
# MV step 0 — spacing lemmas for admissible weights

For an injective `freq : ι → ℝ` on a finite index type with ADMISSIBLE weights `δ`
(`0 < δ r` and `δ r ≤ |freq r − freq s|` for all `s ≠ r` — the shape of Zeta23.MVHilbert),
the open intervals `I_t = (freq t − δ t/2, freq t + δ t/2)` are pairwise disjoint, giving
by comparison with `∫ |u − freq s|^{−σ} du`:

* `spacing_sq`   (σ = 2):  Σ_{t≠s} δ t/(freq s − freq t)²  ≤  9/δ s
* `spacing_four` (σ = 4):  Σ_{t≠s} δ t/(freq s − freq t)⁴  ≤  27/(δ s)³
* `two_point`:  Σ_{k≠ℓ,m} δ k/((freq k − freq ℓ)²(freq k − freq m)²)
                  ≤ 36(δ ℓ + δ m)/(δ ℓ · δ m · (freq ℓ − freq m)²)

These replace [Preissmann 1984, Lemmes 1 & 6] (cited without proof in arXiv:2203.14950)
with elementary arguments at worse constants — sufficient for the ∃C form.
-/

noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Admissibility of weights (matches Zeta23.MVHilbert's hypotheses). -/
structure Adm (freq δ : ι → ℝ) : Prop where
  inj : Function.Injective freq
  pos : ∀ r, 0 < δ r
  le : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|

namespace Adm

variable {freq δ : ι → ℝ} (h : Adm freq δ)

/-- The interval `I_t`. -/
def itv (t : ι) : Set ℝ := Set.Ioo (freq t - δ t / 2) (freq t + δ t / 2)

omit [Fintype ι] [DecidableEq ι] in
/-- Centers are far apart: `(δ t + δ t')/2 ≤ |freq t − freq t'|` for `t ≠ t'`. -/
lemma centers_far (h : Adm freq δ) {t t' : ι} (htt : t ≠ t') :
    (δ t + δ t') / 2 ≤ |freq t - freq t'| := by
  have h1 := h.le t t' htt
  have h2 := h.le t' t htt.symm
  rw [abs_sub_comm] at h2
  rcases le_total (δ t) (δ t') with hd | hd <;> linarith

/-- The intervals are pairwise disjoint. -/
lemma itv_disjoint (h : Adm freq δ) :
    Set.univ.PairwiseDisjoint (fun t : ι => Adm.itv (freq := freq) (δ := δ) t) := by
  intro t _ t' _ htt
  have hfar := h.centers_far htt
  rw [Function.onFun, Set.disjoint_left]
  intro u hu hu'
  simp only [Adm.itv, Set.mem_Ioo] at hu hu'
  rcases abs_cases (freq t - freq t') with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] at hfar <;>
    linarith [hu.1, hu.2, hu'.1, hu'.2]

omit [Fintype ι] [DecidableEq ι] in
/-- For `u ∈ I_t`, `t ≠ s`: `|freq s − u| ≤ (3/2)|freq s − freq t|` and `δ s/2 ≤ |u − freq s|`. -/
lemma abs_le_of_mem_itv (h : Adm freq δ) {s t : ι} (hts : t ≠ s) {u : ℝ}
    (hu : u ∈ Adm.itv (freq := freq) (δ := δ) t) :
    |freq s - u| ≤ 3 / 2 * |freq s - freq t| ∧ δ s / 2 ≤ |u - freq s| := by
  simp only [Adm.itv, Set.mem_Ioo] at hu
  have hut : |u - freq t| ≤ δ t / 2 := by rw [abs_le]; constructor <;> linarith
  have hst : δ t ≤ |freq s - freq t| := by rw [abs_sub_comm]; exact h.le t s hts
  have hss : δ s ≤ |freq s - freq t| := h.le s t (Ne.symm hts)
  constructor
  · calc |freq s - u| = |(freq s - freq t) + (freq t - u)| := by ring_nf
      _ ≤ |freq s - freq t| + |freq t - u| := abs_add_le _ _
      _ = |freq s - freq t| + |u - freq t| := by rw [abs_sub_comm (freq t) u]
      _ ≤ |freq s - freq t| + δ t / 2 := by linarith
      _ ≤ 3 / 2 * |freq s - freq t| := by linarith
  · have key : |freq s - freq t| ≤ |freq s - u| + |u - freq t| := by
      calc |freq s - freq t| = |(freq s - u) + (u - freq t)| := by ring_nf
        _ ≤ |freq s - u| + |u - freq t| := abs_add_le _ _
    rw [abs_sub_comm u (freq s)]
    linarith

/-- Closed-form tail integrals: `∫_{Icc a b} (u−c)⁻² du = (a−c)⁻¹ − (b−c)⁻¹` for `c ∉ [a,b]`. -/
lemma integral_inv_sq_Icc {a b c : ℝ} (hab : a ≤ b) (hc : c < a ∨ b < c) :
    ∫ u in Set.Icc a b, ((u - c) ^ 2)⁻¹ = (a - c)⁻¹ - (b - c)⁻¹ := by
  have h0 : (0:ℝ) ∉ Set.uIcc (a - c) (b - c) := by
    rw [Set.mem_uIcc]
    rcases hc with hc | hc
    · push Not; constructor <;> intro <;> nlinarith
    · push Not; constructor <;> intro <;> nlinarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have e1 : ∀ u : ℝ, ((u - c) ^ 2)⁻¹ = (u - c) ^ (-2 : ℤ) := by
    intro u; rw [zpow_neg]; norm_cast
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (-2:ℤ)) c,
    integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num [zpow_neg]
  ring

/-- `∫_{Icc a b} (u−c)⁻⁴ du = ((a−c)⁻³ − (b−c)⁻³)/3` for `c ∉ [a,b]`. -/
lemma integral_inv_four_Icc {a b c : ℝ} (hab : a ≤ b) (hc : c < a ∨ b < c) :
    ∫ u in Set.Icc a b, ((u - c) ^ 4)⁻¹ = ((a - c) ^ (3:ℕ))⁻¹ / 3 - ((b - c) ^ (3:ℕ))⁻¹ / 3 := by
  have h0 : (0:ℝ) ∉ Set.uIcc (a - c) (b - c) := by
    rw [Set.mem_uIcc]
    rcases hc with hc | hc
    · push Not; constructor <;> intro <;> nlinarith
    · push Not; constructor <;> intro <;> nlinarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have e1 : ∀ u : ℝ, ((u - c) ^ 4)⁻¹ = (u - c) ^ (-4 : ℤ) := by
    intro u; rw [zpow_neg]; norm_cast
  simp_rw [e1]
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (-4:ℤ)) c,
    integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num [zpow_neg]
  norm_cast
  push_cast
  set A := ((b - c) ^ (3:ℕ))⁻¹
  set B := ((a - c) ^ (3:ℕ))⁻¹
  linarith

section MainSpacing
variable (h : Adm freq δ) (s : ι)

/-- The two-sided tail window around `freq s`, radius `R`. -/
private def window (freq δ : ι → ℝ) (s : ι) (R : ℝ) : Set ℝ :=
  Set.Icc (freq s - R) (freq s - δ s / 2) ∪ Set.Icc (freq s + δ s / 2) (freq s + R)

private lemma mem_window (h : Adm freq δ) {s t : ι} (hts : t ≠ s) {R : ℝ}
    (hR : 3 / 2 * |freq s - freq t| ≤ R) {u : ℝ}
    (hu : u ∈ Adm.itv (freq := freq) (δ := δ) t) : u ∈ window freq δ s R := by
  have hb := h.abs_le_of_mem_itv hts hu
  have h1 : |u - freq s| ≤ R := by
    rw [abs_sub_comm]; exact hb.1.trans hR
  rcases le_total u (freq s) with hle | hle
  · left
    rw [abs_of_nonpos (by linarith : u - freq s ≤ 0)] at h1
    rw [abs_of_nonpos (by linarith : u - freq s ≤ 0)] at hb
    exact ⟨by linarith, by linarith [hb.2]⟩
  · right
    rw [abs_of_nonneg (by linarith : 0 ≤ u - freq s)] at h1
    rw [abs_of_nonneg (by linarith : 0 ≤ u - freq s)] at hb
    exact ⟨by linarith [hb.2], by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma window_integrable {s : ι} {R : ℝ} (hδs : 0 < δ s) {k : ℕ} (_hk : k ≠ 0) :
    MeasureTheory.IntegrableOn (fun u => ((u - freq s) ^ k)⁻¹) (window freq δ s R) := by
  have hcompact : IsCompact (window freq δ s R) := (isCompact_Icc).union isCompact_Icc
  refine ContinuousOn.integrableOn_compact hcompact ?_
  have hne : ∀ u ∈ window freq δ s R, (u - freq s) ^ k ≠ 0 := by
    intro u hu
    apply pow_ne_zero
    rcases hu with hu | hu
    · simp only [Set.mem_Icc] at hu; intro hh; nlinarith [hu.2]
    · simp only [Set.mem_Icc] at hu; intro hh; nlinarith [hu.1]
  exact ((continuous_sub_right (freq s)).pow k).continuousOn.inv₀ hne

/-- **Spacing lemma, σ = 2**: `Σ_{t≠s} δ t/(freq s − freq t)² ≤ 9/δ s`. -/
theorem spacing_sq (h : Adm freq δ) (s : ι) :
    ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 2 ≤ 9 / δ s := by
  classical
  have hδs := h.pos s
  rcases Finset.eq_empty_or_nonempty (Finset.univ.erase s) with he | hne
  · rw [he, Finset.sum_empty]; positivity
  obtain ⟨t₀, ht₀⟩ := hne
  set g : ℝ → ℝ := fun u => ((u - freq s) ^ 2)⁻¹ with hg
  set M : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (fun t => |freq s - freq t|) with hM
  set R : ℝ := 3 / 2 * M + 1 with hR
  have hMle : ∀ t : ι, |freq s - freq t| ≤ M := fun t =>
    Finset.le_sup' (fun r => |freq s - freq r|) (Finset.mem_univ t)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hMle s)
  have hδM : δ s ≤ M := (h.le s t₀ (Finset.ne_of_mem_erase ht₀).symm).trans (hMle t₀)
  have hRδ : δ s / 2 ≤ R := by linarith
  -- integrability on the window
  have hintW : MeasureTheory.IntegrableOn g (window freq δ s R) :=
    window_integrable (freq := freq) (δ := δ) hδs two_ne_zero
  -- each interval sits in the window
  have hsub : ∀ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t ⊆ window freq δ s R := by
    intro t ht u hu
    exact mem_window h (Finset.ne_of_mem_erase ht) (by linarith [hMle t]) hu
  -- per-term comparison
  have hper : ∀ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 2
      ≤ 9 / 4 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
    intro t ht
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have hfst : (freq s - freq t) ≠ 0 := sub_ne_zero.2 fun hh => hts (h.inj hh.symm)
    have hpos2 : 0 < (freq s - freq t) ^ 2 := pow_two_pos_of_ne_zero hfst
    have hδt := h.pos t
    have hlow : ∀ u ∈ Adm.itv (freq := freq) (δ := δ) t,
        (9 / 4 * (freq s - freq t) ^ 2)⁻¹ ≤ g u := by
      intro u hu
      have hb := h.abs_le_of_mem_itv hts hu
      have hu0 : 0 < |u - freq s| := lt_of_lt_of_le (by linarith) hb.2
      have hsq : (u - freq s) ^ 2 ≤ 9 / 4 * (freq s - freq t) ^ 2 := by
        have h1 : |u - freq s| ≤ 3 / 2 * |freq s - freq t| := by
          rw [abs_sub_comm]; exact hb.1
        calc (u - freq s) ^ 2 = |u - freq s| ^ 2 := (sq_abs _).symm
          _ ≤ (3 / 2 * |freq s - freq t|) ^ 2 := by gcongr
          _ = 9 / 4 * |freq s - freq t| ^ 2 := by ring
          _ = 9 / 4 * (freq s - freq t) ^ 2 := by rw [sq_abs]
      have hupos : 0 < (u - freq s) ^ 2 := pow_two_pos_of_ne_zero (abs_pos.1 hu0)
      show _ ≤ ((u - freq s) ^ 2)⁻¹
      exact (inv_le_inv₀ (by positivity) hupos).2 hsq
    have hintT : MeasureTheory.IntegrableOn g (Adm.itv (freq := freq) (δ := δ) t) :=
      hintW.mono_set (hsub t ht)
    have h1 : ∫ _u in Adm.itv (freq := freq) (δ := δ) t, (9 / 4 * (freq s - freq t) ^ 2)⁻¹
        ≤ ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
      apply MeasureTheory.setIntegral_mono_on
      · exact MeasureTheory.integrableOn_const (by simp [Adm.itv])
      · exact hintT
      · exact measurableSet_Ioo
      · exact hlow
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at h1
    have hvol : (volume (Adm.itv (freq := freq) (δ := δ) t)).toReal = δ t := by
      rw [Adm.itv, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [MeasureTheory.measureReal_def, hvol] at h1
    calc δ t / (freq s - freq t) ^ 2
        = 9 / 4 * (δ t * (9 / 4 * (freq s - freq t) ^ 2)⁻¹) := by
          field_simp
      _ ≤ 9 / 4 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
          gcongr
  -- sum the comparisons, merge the disjoint intervals, pass to the window
  have hdisj : (↑(Finset.univ.erase s) : Set ι).PairwiseDisjoint
      (fun t => Adm.itv (freq := freq) (δ := δ) t) :=
    (h.itv_disjoint).subset (Set.subset_univ _)
  have hsum : ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u
      = ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
    rw [MeasureTheory.integral_biUnion_finset]
    · exact fun t _ => measurableSet_Ioo
    · exact hdisj
    · exact fun t ht => hintW.mono_set (hsub t ht)
  have hUsub : (⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t)
      ⊆ window freq δ s R := by
    simp only [Set.iUnion_subset_iff]
    exact fun t ht => hsub t ht
  have hUmono : ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u
      ≤ ∫ u in window freq δ s R, g u := by
    apply MeasureTheory.setIntegral_mono_set hintW
    · exact Filter.Eventually.of_forall fun u => by positivity
    · exact Filter.Eventually.of_forall hUsub
  -- evaluate the window integral
  have hwindow : ∫ u in window freq δ s R, g u ≤ 4 / δ s := by
    have hd : Disjoint (Set.Icc (freq s - R) (freq s - δ s / 2))
        (Set.Icc (freq s + δ s / 2) (freq s + R)) := by
      rw [Set.disjoint_left]
      intro u hu hu'
      simp only [Set.mem_Icc] at hu hu'
      linarith [hu.2, hu'.1]
    have hil : MeasureTheory.IntegrableOn g (Set.Icc (freq s - R) (freq s - δ s / 2)) :=
      hintW.mono_set Set.subset_union_left
    have hir : MeasureTheory.IntegrableOn g (Set.Icc (freq s + δ s / 2) (freq s + R)) :=
      hintW.mono_set Set.subset_union_right
    rw [window, MeasureTheory.setIntegral_union hd measurableSet_Icc hil hir]
    have hleft : ∫ u in Set.Icc (freq s - R) (freq s - δ s / 2), g u
        = (- R)⁻¹ + (δ s / 2)⁻¹ := by
      rw [hg]
      rw [integral_inv_sq_Icc (by linarith) (Or.inr (by linarith))]
      have e1 : freq s - R - freq s = -R := by ring
      have e2 : freq s - δ s / 2 - freq s = -(δ s / 2) := by ring
      rw [e1, e2]
      rw [inv_neg]
      ring
    have hright : ∫ u in Set.Icc (freq s + δ s / 2) (freq s + R), g u
        = (δ s / 2)⁻¹ - R⁻¹ := by
      rw [hg]
      rw [integral_inv_sq_Icc (by linarith) (Or.inl (by linarith))]
      have e1 : freq s + δ s / 2 - freq s = δ s / 2 := by ring
      have e2 : freq s + R - freq s = R := by ring
      rw [e1, e2]
    rw [hleft, hright]
    have hR0 : 0 < R := by linarith
    have : (δ s / 2)⁻¹ = 2 / δ s := by field_simp
    rw [this, inv_neg]
    have hRi : 0 < R⁻¹ := by positivity
    have h4 : 4 / δ s = 2 / δ s + 2 / δ s := by ring
    linarith
  -- assemble
  calc ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 2
      ≤ ∑ t ∈ Finset.univ.erase s, 9 / 4 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u :=
        Finset.sum_le_sum hper
    _ = 9 / 4 * ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [Finset.mul_sum]
    _ = 9 / 4 * ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [hsum]
    _ ≤ 9 / 4 * (4 / δ s) := by
        have := hUmono.trans hwindow
        gcongr
    _ = 9 / δ s := by field_simp

end MainSpacing


/-- **Spacing lemma, σ = 4**: `Σ_{t≠s} δ t/(freq s − freq t)⁴ ≤ 27/(δ s)³`. -/
theorem spacing_four (h : Adm freq δ) (s : ι) :
    ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 4 ≤ 27 / δ s ^ 3 := by
  classical
  have hδs := h.pos s
  rcases Finset.eq_empty_or_nonempty (Finset.univ.erase s) with he | hne
  · rw [he, Finset.sum_empty]; positivity
  obtain ⟨t₀, ht₀⟩ := hne
  set g : ℝ → ℝ := fun u => ((u - freq s) ^ 4)⁻¹ with hg
  set M : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (fun t => |freq s - freq t|) with hM
  set R : ℝ := 3 / 2 * M + 1 with hR
  have hMle : ∀ t : ι, |freq s - freq t| ≤ M := fun t =>
    Finset.le_sup' (fun r => |freq s - freq r|) (Finset.mem_univ t)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hMle s)
  have hδM : δ s ≤ M := (h.le s t₀ (Finset.ne_of_mem_erase ht₀).symm).trans (hMle t₀)
  have hRδ : δ s / 2 ≤ R := by linarith
  have hintW : MeasureTheory.IntegrableOn g (window freq δ s R) :=
    window_integrable (freq := freq) (δ := δ) hδs four_ne_zero
  have hsub : ∀ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t ⊆ window freq δ s R := by
    intro t ht u hu
    exact mem_window h (Finset.ne_of_mem_erase ht) (by linarith [hMle t]) hu
  have hper : ∀ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 4
      ≤ 81 / 16 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
    intro t ht
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have hfst : (freq s - freq t) ≠ 0 := sub_ne_zero.2 fun hh => hts (h.inj hh.symm)
    have hpos4 : 0 < (freq s - freq t) ^ 4 := by positivity
    have hδt := h.pos t
    have hlow : ∀ u ∈ Adm.itv (freq := freq) (δ := δ) t,
        (81 / 16 * (freq s - freq t) ^ 4)⁻¹ ≤ g u := by
      intro u hu
      have hb := h.abs_le_of_mem_itv hts hu
      have hu0 : 0 < |u - freq s| := lt_of_lt_of_le (by linarith) hb.2
      have hsq : (u - freq s) ^ 4 ≤ 81 / 16 * (freq s - freq t) ^ 4 := by
        have h1 : |u - freq s| ≤ 3 / 2 * |freq s - freq t| := by
          rw [abs_sub_comm]; exact hb.1
        calc (u - freq s) ^ 4 = |u - freq s| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
          _ ≤ (3 / 2 * |freq s - freq t|) ^ 4 := by gcongr
          _ = 81 / 16 * |freq s - freq t| ^ 4 := by ring
          _ = 81 / 16 * (freq s - freq t) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      have hupos : 0 < (u - freq s) ^ 4 := by
        have := abs_pos.1 hu0; positivity
      show _ ≤ ((u - freq s) ^ 4)⁻¹
      exact (inv_le_inv₀ (by positivity) hupos).2 hsq
    have hintT : MeasureTheory.IntegrableOn g (Adm.itv (freq := freq) (δ := δ) t) :=
      hintW.mono_set (hsub t ht)
    have h1 : ∫ _u in Adm.itv (freq := freq) (δ := δ) t, (81 / 16 * (freq s - freq t) ^ 4)⁻¹
        ≤ ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
      apply MeasureTheory.setIntegral_mono_on
      · exact MeasureTheory.integrableOn_const (by simp [Adm.itv])
      · exact hintT
      · exact measurableSet_Ioo
      · exact hlow
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at h1
    have hvol : (volume (Adm.itv (freq := freq) (δ := δ) t)).toReal = δ t := by
      rw [Adm.itv, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [MeasureTheory.measureReal_def, hvol] at h1
    calc δ t / (freq s - freq t) ^ 4
        = 81 / 16 * (δ t * (81 / 16 * (freq s - freq t) ^ 4)⁻¹) := by
          field_simp
      _ ≤ 81 / 16 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
          gcongr
  have hdisj : (↑(Finset.univ.erase s) : Set ι).PairwiseDisjoint
      (fun t => Adm.itv (freq := freq) (δ := δ) t) :=
    (h.itv_disjoint).subset (Set.subset_univ _)
  have hsum : ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u
      = ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
    rw [MeasureTheory.integral_biUnion_finset]
    · exact fun t _ => measurableSet_Ioo
    · exact hdisj
    · exact fun t ht => hintW.mono_set (hsub t ht)
  have hUsub : (⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t)
      ⊆ window freq δ s R := by
    simp only [Set.iUnion_subset_iff]
    exact fun t ht => hsub t ht
  have hUmono : ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u
      ≤ ∫ u in window freq δ s R, g u := by
    apply MeasureTheory.setIntegral_mono_set hintW
    · exact Filter.Eventually.of_forall fun u => by positivity
    · exact Filter.Eventually.of_forall hUsub
  have hwindow : ∫ u in window freq δ s R, g u ≤ 16 / (3 * δ s ^ 3) := by
    have hd : Disjoint (Set.Icc (freq s - R) (freq s - δ s / 2))
        (Set.Icc (freq s + δ s / 2) (freq s + R)) := by
      rw [Set.disjoint_left]
      intro u hu hu'
      simp only [Set.mem_Icc] at hu hu'
      linarith [hu.2, hu'.1]
    have hil : MeasureTheory.IntegrableOn g (Set.Icc (freq s - R) (freq s - δ s / 2)) :=
      hintW.mono_set Set.subset_union_left
    have hir : MeasureTheory.IntegrableOn g (Set.Icc (freq s + δ s / 2) (freq s + R)) :=
      hintW.mono_set Set.subset_union_right
    rw [window, MeasureTheory.setIntegral_union hd measurableSet_Icc hil hir]
    have hleft : ∫ u in Set.Icc (freq s - R) (freq s - δ s / 2), g u
        = -((R ^ (3:ℕ))⁻¹ / 3) + ((δ s / 2) ^ (3:ℕ))⁻¹ / 3 := by
      rw [hg, integral_inv_four_Icc (by linarith) (Or.inr (by linarith))]
      have e1 : freq s - R - freq s = -R := by ring
      have e2 : freq s - δ s / 2 - freq s = -(δ s / 2) := by ring
      rw [e1, e2]
      have e3 : (-R) ^ (3:ℕ) = -(R ^ (3:ℕ)) := by ring
      have e4 : (-(δ s / 2)) ^ (3:ℕ) = -((δ s / 2) ^ (3:ℕ)) := by ring
      rw [e3, e4, inv_neg, inv_neg]
      ring
    have hright : ∫ u in Set.Icc (freq s + δ s / 2) (freq s + R), g u
        = ((δ s / 2) ^ (3:ℕ))⁻¹ / 3 - (R ^ (3:ℕ))⁻¹ / 3 := by
      rw [hg, integral_inv_four_Icc (by linarith) (Or.inl (by linarith))]
      have e1 : freq s + δ s / 2 - freq s = δ s / 2 := by ring
      have e2 : freq s + R - freq s = R := by ring
      rw [e1, e2]
    rw [hleft, hright]
    have hR0 : 0 < R := by linarith
    have hRi : 0 < (R ^ (3:ℕ))⁻¹ := by positivity
    have hhalf : ((δ s / 2) ^ (3:ℕ))⁻¹ = 8 / δ s ^ 3 := by
      rw [div_pow]
      norm_num
    have h16 : 16 / (3 * δ s ^ 3) = 8 / δ s ^ 3 / 3 + 8 / δ s ^ 3 / 3 := by ring
    rw [hhalf]
    linarith
  calc ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 4
      ≤ ∑ t ∈ Finset.univ.erase s, 81 / 16 * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u :=
        Finset.sum_le_sum hper
    _ = 81 / 16 * ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [Finset.mul_sum]
    _ = 81 / 16 * ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [hsum]
    _ ≤ 81 / 16 * (16 / (3 * δ s ^ 3)) := by
        have := hUmono.trans hwindow
        gcongr
    _ = 27 / δ s ^ 3 := by field_simp; ring

/-- **Two-point lemma** (replaces Preissmann Lemme 6 at constant 36). -/
theorem two_point (h : Adm freq δ) {l m : ι} (hlm : l ≠ m) :
    ∑ k ∈ (Finset.univ.erase l).erase m,
        δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
      ≤ 36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2) := by
  classical
  have hδl := h.pos l
  have hδm := h.pos m
  have hflm : (freq l - freq m) ≠ 0 := sub_ne_zero.2 fun hh => hlm (h.inj hh)
  have hC : 0 < (freq l - freq m) ^ 2 := pow_two_pos_of_ne_zero hflm
  have esq : ∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2 := fun x y => by ring
  have hsplit : ∀ k ∈ (Finset.univ.erase l).erase m,
      δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
        ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)
          + δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
    intro k hk
    have hkm : k ≠ m := Finset.ne_of_mem_erase hk
    have hkl : k ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkl' : (freq k - freq l) ≠ 0 := sub_ne_zero.2 fun hh => hkl (h.inj hh)
    have hkm' : (freq k - freq m) ≠ 0 := sub_ne_zero.2 fun hh => hkm (h.inj hh)
    have hA : 0 < (freq k - freq l) ^ 2 := pow_two_pos_of_ne_zero hkl'
    have hB : 0 < (freq k - freq m) ^ 2 := pow_two_pos_of_ne_zero hkm'
    have hδk := h.pos k
    have htri : |freq l - freq m| ≤ |freq k - freq l| + |freq k - freq m| := by
      calc |freq l - freq m| = |(freq l - freq k) + (freq k - freq m)| := by ring_nf
        _ ≤ |freq l - freq k| + |freq k - freq m| := abs_add_le _ _
        _ = |freq k - freq l| + |freq k - freq m| := by rw [abs_sub_comm (freq l) (freq k)]
    have habs : 0 ≤ |freq l - freq m| := abs_nonneg _
    rcases le_total (|freq l - freq m| / 2) (|freq k - freq m|) with hP | hP
    · -- k far from m: keep the l-factor, crush the m-factor
      have hBC : (freq l - freq m) ^ 2 / 4 ≤ (freq k - freq m) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hP 2
        rw [div_pow, sq_abs, sq_abs] at this
        linarith
      have key : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
          ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
        have h1 : (1:ℝ) / (freq k - freq m) ^ 2 ≤ 4 / (freq l - freq m) ^ 2 := by
          rw [div_le_div_iff₀ hB hC]
          linarith
        have e : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
            = (δ k / (freq l - freq k) ^ 2) * (1 / (freq k - freq m) ^ 2) := by
          rw [esq (freq k) (freq l), div_mul_eq_div_div, div_eq_mul_one_div]
        rw [e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hnn2 : 0 ≤ δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by positivity
      linarith
    · -- k far from l
      have hAC : (freq l - freq m) ^ 2 / 4 ≤ (freq k - freq l) ^ 2 := by
        have h2 : |freq l - freq m| / 2 ≤ |freq k - freq l| := by linarith
        have := pow_le_pow_left₀ (by positivity) h2 2
        rw [div_pow, sq_abs, sq_abs] at this
        linarith
      have key : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
          ≤ δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
        have h1 : (1:ℝ) / (freq k - freq l) ^ 2 ≤ 4 / (freq l - freq m) ^ 2 := by
          rw [div_le_div_iff₀ hA hC]
          linarith
        have e : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
            = (δ k / (freq m - freq k) ^ 2) * (1 / (freq k - freq l) ^ 2) := by
          rw [mul_comm ((freq k - freq l) ^ 2) ((freq k - freq m) ^ 2),
            esq (freq k) (freq m), div_mul_eq_div_div, div_eq_mul_one_div]
        rw [e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hnn2 : 0 ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by positivity
      linarith
  calc ∑ k ∈ (Finset.univ.erase l).erase m,
        δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
      ≤ ∑ k ∈ (Finset.univ.erase l).erase m,
          (δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)
            + δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)) :=
        Finset.sum_le_sum hsplit
    _ = (∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq l - freq k) ^ 2)
          * (4 / (freq l - freq m) ^ 2)
        + (∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq m - freq k) ^ 2)
          * (4 / (freq l - freq m) ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    _ ≤ (9 / δ l) * (4 / (freq l - freq m) ^ 2) + (9 / δ m) * (4 / (freq l - freq m) ^ 2) := by
        have hsl : ∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq l - freq k) ^ 2
            ≤ 9 / δ l := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_of_mem_erase hk) ?_) (h.spacing_sq l)
          exact fun k _ _ => div_nonneg (h.pos k).le (sq_nonneg _)
        have hsm : ∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq m - freq k) ^ 2
            ≤ 9 / δ m := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hk, Finset.mem_univ k⟩) ?_)
            (h.spacing_sq m)
          exact fun k _ _ => div_nonneg (h.pos k).le (sq_nonneg _)
        gcongr
    _ = 36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2) := by
        field_simp
        ring


end Adm
end MV
end Zeta23
end
end

-- ===== Zeta23.MV.Quadratic =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-
# MV step 1 — the quadratic-form bound `U ≤ 73 V` (arXiv:2203.14950 Thm 1.2 shape)

`U := Σ_{m≠n} δ_m^{3/2} δ_n^{1/2} t_m t_n/(freq m − freq n)²  ≤  73 Σ t_n² ` for nonneg `t`:
Cauchy–Schwarz `U² ≤ V·W`; `W = S + T` (diagonal/off-diagonal of the expanded square);
`S ≤ 27V` (σ=4 spacing); `T ≤ 72U` (two-point lemma); the quadratic inequality gives `U ≤ 73V`.
-/

noncomputable section
open Real Finset
open scoped BigOperators

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

/-- The quadratic form `U = Σ_{m≠n} δ_m^{3/2} δ_n^{1/2} t_m t_n/(freq m − freq n)²`. -/
def Uform (freq δ : ι → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ m, ∑ n ∈ Finset.univ.erase m,
    δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * t m * t n / (freq m - freq n) ^ 2

/-- Swap the two layers of an `erase`-nested double sum. -/
lemma sum_erase_comm {M : Type*} [AddCommMonoid M] (F : ι → ι → M) :
    ∑ m, ∑ n ∈ Finset.univ.erase m, F m n = ∑ n, ∑ m ∈ Finset.univ.erase n, F m n := by
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun n => Finset.univ.erase n)]
  intro n m
  simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Swap the inner two layers of the distinct-triple sum (outer index `m` fixed). -/
lemma sum_erase_erase_comm {M : Type*} [AddCommMonoid M] (m : ι) (G : ι → ι → M) :
    ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m, G n l
      = ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m, G n l := by
  rw [Finset.sum_comm' (t' := Finset.univ.erase m)
    (s' := fun l => (Finset.univ.erase l).erase m)]
  intro n l
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, Ne.symm h3⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, Ne.symm h2⟩

/-- **Step 1**: `U ≤ 73 Σ t²` for admissible `(freq, δ)` and nonneg `t`. -/
theorem Uform_le (h : Adm freq δ) (t : ι → ℝ) (ht : ∀ r, 0 ≤ t r) :
    Uform freq δ t ≤ 73 * ∑ n, t n ^ 2 := by
  classical
  set V : ℝ := ∑ n, t n ^ 2 with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun n _ => sq_nonneg _
  set f : ι → ι → ℝ := fun m n => δ m * Real.sqrt (δ m) * t m / (freq m - freq n) ^ 2 with hf
  have hf0 : ∀ m n, 0 ≤ f m n := by
    intro m n
    have := (h.pos m).le
    have := ht m
    rw [hf]
    positivity
  set B : ι → ℝ := fun n => ∑ m ∈ Finset.univ.erase n, f m n with hB
  have hU0 : 0 ≤ Uform freq δ t := by
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro n _
    have h1 := (h.pos m).le
    have h2 := (h.pos n).le
    have h3 := ht m
    have h4 := ht n
    positivity
  have hUeq : Uform freq δ t = ∑ n, t n * (Real.sqrt (δ n) * B n) := by
    rw [Uform, sum_erase_comm (fun m n => δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * t m * t n
      / (freq m - freq n) ^ 2)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hB, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hf]
    ring
  set W : ℝ := ∑ n, δ n * B n ^ 2 with hW
  have hCS : Uform freq δ t ^ 2 ≤ V * W := by
    rw [hUeq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t (fun n => Real.sqrt (δ n) * B n)
    calc (∑ n, t n * (Real.sqrt (δ n) * B n)) ^ 2
        ≤ (∑ n, t n ^ 2) * ∑ n, (Real.sqrt (δ n) * B n) ^ 2 := hcs
      _ = V * W := by
          rw [hV, hW]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [mul_pow, Real.sq_sqrt (h.pos n).le]
  -- expand W = S + T
  have hWeq : W = (∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n))
      + ∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
          δ n * (f m n * f l n) := by
    rw [hW, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hB, sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ (fun l => δ n * (f m n * f l n)) hm]
  -- S ≤ 27 V
  have hS : (∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n)) ≤ 27 * V := by
    rw [← sum_erase_comm (fun m n => δ n * (f m n * f m n))]
    have hper : ∀ m ∈ (Finset.univ : Finset ι),
        ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n) ≤ 27 * t m ^ 2 := by
      intro m _
      have hδm := h.pos m
      have hss : Real.sqrt (δ m) * Real.sqrt (δ m) = δ m := Real.mul_self_sqrt hδm.le
      have e2 : ∀ n, δ n * (f m n * f m n)
          = (δ m ^ 3 * t m ^ 2) * (δ n / (freq m - freq n) ^ 4) := by
        intro n
        rw [hf]
        have e3 : ((freq m - freq n) ^ 2) * ((freq m - freq n) ^ 2)
            = (freq m - freq n) ^ 4 := by ring
        field_simp
        rw [Real.sq_sqrt hδm.le]
      calc ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n)
          = (δ m ^ 3 * t m ^ 2) * ∑ n ∈ Finset.univ.erase m, δ n / (freq m - freq n) ^ 4 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => e2 n
        _ ≤ (δ m ^ 3 * t m ^ 2) * (27 / δ m ^ 3) := by
            have hnn : 0 ≤ δ m ^ 3 * t m ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_left (h.spacing_four m) hnn
        _ = 27 * t m ^ 2 := by field_simp
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, δ n * (f m n * f m n)
        ≤ ∑ m, 27 * t m ^ 2 := Finset.sum_le_sum hper
      _ = 27 * V := by rw [hV, Finset.mul_sum]
  -- T ≤ 72 U
  have hT : (∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
        δ n * (f m n * f l n)) ≤ 72 * Uform freq δ t := by
    rw [← sum_erase_comm (fun m n => ∑ l ∈ (Finset.univ.erase n).erase m, δ n * (f m n * f l n))]
    have hswap : ∀ m : ι, ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m,
        δ n * (f m n * f l n)
        = ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m,
            δ n * (f m n * f l n) :=
      fun m => sum_erase_erase_comm m (fun n l => δ n * (f m n * f l n))
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, ∑ l ∈ (Finset.univ.erase n).erase m,
          δ n * (f m n * f l n)
        = ∑ m, ∑ l ∈ Finset.univ.erase m, ∑ n ∈ (Finset.univ.erase l).erase m,
            δ n * (f m n * f l n) := Finset.sum_congr rfl fun m _ => hswap m
      _ ≤ ∑ m, ∑ l ∈ Finset.univ.erase m,
            (δ m * Real.sqrt (δ m) * t m) * (δ l * Real.sqrt (δ l) * t l)
              * (36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2)) := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l hl => ?_
          have hlm : l ≠ m := Finset.ne_of_mem_erase hl
          have hc1 : 0 ≤ δ m * Real.sqrt (δ m) * t m := by
            have := (h.pos m).le; have := ht m; positivity
          have hc2 : 0 ≤ δ l * Real.sqrt (δ l) * t l := by
            have := (h.pos l).le; have := ht l; positivity
          have hexp : ∑ n ∈ (Finset.univ.erase l).erase m, δ n * (f m n * f l n)
              = (δ m * Real.sqrt (δ m) * t m) * (δ l * Real.sqrt (δ l) * t l)
                * ∑ n ∈ (Finset.univ.erase l).erase m,
                    δ n / ((freq n - freq l) ^ 2 * (freq n - freq m) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hnm : n ≠ m := Finset.ne_of_mem_erase hn
            have hnl : n ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hn)
            have h1 : freq n - freq m ≠ 0 := sub_ne_zero.2 fun hh => hnm (h.inj hh)
            have h2 : freq n - freq l ≠ 0 := sub_ne_zero.2 fun hh => hnl (h.inj hh)
            simp only [hf]
            rw [show (freq m - freq n) ^ 2 = (freq n - freq m) ^ 2 by ring,
              show (freq l - freq n) ^ 2 = (freq n - freq l) ^ 2 by ring]
            field_simp
          rw [hexp]
          exact mul_le_mul_of_nonneg_left (h.two_point hlm) (mul_nonneg hc1 hc2)
      _ = ∑ m, ∑ l ∈ Finset.univ.erase m, 36 *
            (δ m * Real.sqrt (δ m) * Real.sqrt (δ l) * t m * t l / (freq m - freq l) ^ 2
              + δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl => ?_
          have hlm : l ≠ m := Finset.ne_of_mem_erase hl
          have hδl := h.pos l
          have hδm := h.pos m
          have hsl : Real.sqrt (δ l) * Real.sqrt (δ l) = δ l := Real.mul_self_sqrt hδl.le
          have hsm : Real.sqrt (δ m) * Real.sqrt (δ m) = δ m := Real.mul_self_sqrt hδm.le
          have hX : freq l - freq m ≠ 0 := sub_ne_zero.2 fun hh => hlm (h.inj hh)
          have hfe : (freq m - freq l) ^ 2 = (freq l - freq m) ^ 2 := by ring
          rw [hfe]
          field_simp
          ring
      _ = 36 * ((∑ m, ∑ l ∈ Finset.univ.erase m,
              δ m * Real.sqrt (δ m) * Real.sqrt (δ l) * t m * t l / (freq m - freq l) ^ 2)
            + ∑ m, ∑ l ∈ Finset.univ.erase m,
              δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 72 * Uform freq δ t := by
          have hsecond : (∑ m, ∑ l ∈ Finset.univ.erase m,
              δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m / (freq m - freq l) ^ 2)
              = Uform freq δ t := by
            rw [sum_erase_comm (fun m l => δ l * Real.sqrt (δ l) * Real.sqrt (δ m) * t l * t m
              / (freq m - freq l) ^ 2)]
            rw [Uform]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
            rw [show (freq m - freq l) ^ 2 = (freq l - freq m) ^ 2 by ring]
          rw [hsecond, Uform]
          ring
  -- assemble the quadratic inequality
  have hq : Uform freq δ t ^ 2 ≤ V * (27 * V + 72 * Uform freq δ t) := by
    calc Uform freq δ t ^ 2 ≤ V * W := hCS
      _ = V * ((∑ n, ∑ m ∈ Finset.univ.erase n, δ n * (f m n * f m n))
          + ∑ n, ∑ m ∈ Finset.univ.erase n, ∑ l ∈ (Finset.univ.erase n).erase m,
              δ n * (f m n * f l n)) := by rw [hWeq]
      _ ≤ V * (27 * V + 72 * Uform freq δ t) := by
          apply mul_le_mul_of_nonneg_left _ hV0
          exact add_le_add hS hT
  nlinarith [hU0, hV0, sq_nonneg (Uform freq δ t - 73 * V), sq_nonneg V,
    mul_nonneg hU0 hV0, mul_nonneg hV0 hV0]

end MV
end Zeta23
end
end

-- ===== Zeta23.MV.EigenIdentity =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-
# The Preissmann–Lévêque eigen-identity (arXiv:2203.14950 Lemma 2.1)

For real `c_r > 0`, injective real `freq`, complex `u` and real `μ` with the eigen-relation
`Σ_{n≠m} c_m c_n u_n/(freq m − freq n) = iμ u_m` for every `m`, we prove, for every `m`,

  `μ² |u_m|² = Σ_{n≠m} c_m² c_n² |u_n|²/(freq m − freq n)²
               + 2 Σ_{n≠m} c_m³ c_n Re(u_m ū_n)/(freq m − freq n)²`.

Proof (pure finite algebra): expand `|iμ u_m|²` as a double sum over `(n,p)`; the diagonal
`p = n` is the first term; off the diagonal use the partial fraction
`1/((λm−λn)(λm−λp)) = 1/((λm−λn)(λn−λp)) − 1/((λm−λp)(λn−λp))` to write the summand as
`G(n,p) + G(p,n)`, so the off-diagonal part is `2 Σ_n Σ_{p≠n,m} G(n,p)`; the inner sum is
`Re(u_n · W_n)` with `W_n = Σ_{p≠n,m} c_p ū_p/(λn−λp)`, and the conjugate eigen-relation at `n`
gives `W_n = −iμ ū_n/c_n − c_m ū_m/(λn−λm)`; the `−iμ|u_n|²/c_n` piece is purely imaginary and
dies under `Re` — the Montgomery–Vaughan cancellation — leaving the second term.
-/

noncomputable section

open Finset Complex
open scoped BigOperators ComplexConjugate

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq : ι → ℝ}

/-- `‖z‖² = Re(z z̄)`. -/
private lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `Re(u_n ū_p)` is symmetric in `(n,p)`. -/
private lemma re_mul_conj_comm (a b : ℂ) : (a * conj b).re = (b * conj a).re := by
  simp [Complex.mul_re]; ring

/-- **Preissmann–Lévêque eigen-identity** (arXiv:2203.14950 Lemma 2.1). -/
theorem eigen_identity' (hinj : Function.Injective freq) (c : ι → ℝ) (hc : ∀ r, 0 < c r)
    (u : ι → ℂ) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((c m * c n / (freq m - freq n) : ℝ) : ℂ) * u n = (μ : ℂ) * Complex.I * u m)
    (m : ι) :
    μ ^ 2 * ‖u m‖ ^ 2 =
      (∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
      + 2 * ∑ n ∈ Finset.univ.erase m,
          c m ^ 3 * c n * (u m * conj (u n)).re / (freq m - freq n) ^ 2 := by
  classical
  set S : Finset ι := Finset.univ.erase m with hSdef
  have hmemS : ∀ {n : ι}, n ∈ S → n ≠ m := fun h => (Finset.mem_erase.mp h).1
  have hfr : ∀ {n p : ι}, n ≠ p → freq n - freq p ≠ 0 :=
    fun h => sub_ne_zero.mpr (fun e => h (hinj e))
  -- real coefficients a_n := c_m c_n/(λ_m − λ_n) and the real numbers R n p := Re(u_n ū_p)
  set a : ι → ℝ := fun n => c m * c n / (freq m - freq n) with hadef
  set R : ι → ι → ℝ := fun n p => (u n * conj (u p)).re with hRdef
  have hRsymm : ∀ n p, R n p = R p n := fun n p => re_mul_conj_comm _ _
  have hRdiag : ∀ n, R n n = ‖u n‖ ^ 2 := fun n => (norm_sq_eq_re_mul_conj _).symm
  /- Step A: μ²|u_m|² = Σ_n Σ_p a_n a_p R(n,p). -/
  have hA : μ ^ 2 * ‖u m‖ ^ 2 = ∑ n ∈ S, ∑ p ∈ S, a n * a p * R n p := by
    have h1 : μ ^ 2 * ‖u m‖ ^ 2 = ‖(μ : ℂ) * Complex.I * u m‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, mul_pow,
        Real.norm_eq_abs, sq_abs]
    rw [h1, ← heig m, norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have : ((a n : ℝ) : ℂ) * u n * (((a p : ℝ) : ℂ) * conj (u p))
        = ((a n * a p : ℝ) : ℂ) * (u n * conj (u p)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  /- Step B: split off the diagonal. -/
  have hB : ∑ n ∈ S, ∑ p ∈ S, a n * a p * R n p
      = (∑ n ∈ S, a n * a n * R n n) + ∑ n ∈ S, ∑ p ∈ S.erase n, a n * a p * R n p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.add_sum_erase S _ hn]
  have hdiag : ∑ n ∈ S, a n * a n * R n n
      = ∑ n ∈ S, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := hfr (hmemS hn).symm
    rw [hRdiag]; simp only [hadef]; field_simp
  /- Step C: the off-diagonal part. G(n,p) := c_m² c_n c_p R(n,p)/((λm−λn)(λn−λp)). -/
  set G : ι → ι → ℝ := fun n p =>
    c m ^ 2 * c n * c p * R n p / ((freq m - freq n) * (freq n - freq p)) with hGdef
  have hF : ∀ n ∈ S, ∀ p ∈ S.erase n, a n * a p * R n p = G n p + G p n := by
    intro n hn p hp
    have hpn : p ≠ n := (Finset.mem_erase.mp hp).1
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    have h1 := hfr (hmemS hn).symm   -- freq m - freq n ≠ 0
    have h2 := hfr (hmemS hpS).symm  -- freq m - freq p ≠ 0
    have h3 := hfr hpn.symm          -- freq n - freq p ≠ 0
    have h4 := hfr hpn               -- freq p - freq n ≠ 0
    simp only [hadef, hGdef]
    rw [hRsymm p n]
    field_simp
    ring
  have hOff : ∑ n ∈ S, ∑ p ∈ S.erase n, a n * a p * R n p
      = 2 * ∑ n ∈ S, ∑ p ∈ S.erase n, G n p := by
    have hswap : ∑ n ∈ S, ∑ p ∈ S.erase n, G p n = ∑ n ∈ S, ∑ p ∈ S.erase n, G n p := by
      refine Finset.sum_comm' ?_
      intro n p
      simp only [Finset.mem_erase]
      tauto
    calc ∑ n ∈ S, ∑ p ∈ S.erase n, a n * a p * R n p
        = ∑ n ∈ S, ∑ p ∈ S.erase n, (G n p + G p n) := by
          refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun p hp => hF n hn p hp
      _ = (∑ n ∈ S, ∑ p ∈ S.erase n, G n p) + ∑ n ∈ S, ∑ p ∈ S.erase n, G p n := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_add_distrib
      _ = 2 * ∑ n ∈ S, ∑ p ∈ S.erase n, G n p := by rw [hswap]; ring
  /- Step C2–C4: the inner sum, via the conjugate eigen-relation at n. -/
  have hInner : ∀ n ∈ S, ∑ p ∈ S.erase n, G n p
      = c m ^ 3 * c n * R m n / (freq m - freq n) ^ 2 := by
    intro n hn
    have hnm : n ≠ m := hmemS hn
    have h1 : freq m - freq n ≠ 0 := hfr hnm.symm
    have h1' : freq n - freq m ≠ 0 := hfr hnm
    have hcn : (c n : ℂ) ≠ 0 := by exact_mod_cast (hc n).ne'
    -- W_n := Σ_{p ∈ S.erase n} (c_p/(λn−λp)) ū_p
    set W : ℂ := ∑ p ∈ S.erase n, ((c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p) with hWdef
    -- (i) Σ_p G n p = (c_m² c_n/(λm−λn)) · Re(u_n W)
    have hi : ∑ p ∈ S.erase n, G n p = c m ^ 2 * c n / (freq m - freq n) * (u n * W).re := by
      rw [hWdef, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpn : p ≠ n := (Finset.mem_erase.mp hp).1
      have h3 : freq n - freq p ≠ 0 := hfr hpn.symm
      have : u n * (((c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p))
          = ((c p / (freq n - freq p) : ℝ) : ℂ) * (u n * conj (u p)) := by ring
      rw [this, Complex.re_ofReal_mul]
      simp only [hGdef, hRdef]
      field_simp
    -- (ii) the conjugate eigen-relation at n, with the p = m term split off:
    --      c_n · (c_m/(λn−λm) ū_m + W) = −iμ ū_n
    have hii : (c n : ℂ) * ((((c m / (freq n - freq m)) : ℝ) : ℂ) * conj (u m) + W)
        = -((μ : ℂ) * Complex.I * conj (u n)) := by
      have hconj := congrArg conj (heig n)
      rw [map_sum] at hconj
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at hconj
      -- split p = m off the sum over univ.erase n
      have hmS : m ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ _⟩
      have hsplit := Finset.add_sum_erase (Finset.univ.erase n)
        (fun p => ((c n * c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p)) hmS
      have hSS : (Finset.univ.erase n).erase m = S.erase n := by
        rw [hSdef, Finset.erase_right_comm]
      rw [hSS] at hsplit
      rw [← hsplit] at hconj
      -- factor c n out
      have hfac : ∀ p, ((c n * c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p)
          = (c n : ℂ) * (((c p / (freq n - freq p) : ℝ) : ℂ) * conj (u p)) := by
        intro p; push_cast; ring
      simp only [hfac, ← Finset.mul_sum] at hconj
      rw [hWdef]
      linear_combination hconj
    -- (iii) solve for W and take Re(u_n W): the −iμ|u_n|²/c_n piece is purely imaginary
    have hiii : (u n * W).re = -(c m / (freq n - freq m)) * R n m := by
      have hW : W = -((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ)
          - (((c m / (freq n - freq m)) : ℝ) : ℂ) * conj (u m) := by
        field_simp
        linear_combination hii
      have hkill : (u n * (-((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ))).re = 0 := by
        have hz : u n * conj (u n) = ((‖u n‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have e : u n * (-((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ))
            = -((μ : ℂ) / (c n : ℂ)) * (u n * conj (u n)) * Complex.I := by
          field_simp
        have : u n * (-((μ : ℂ) * Complex.I * conj (u n)) / (c n : ℂ))
            = ((-(μ / c n) * ‖u n‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
          rw [e, hz]; push_cast; ring
        rw [this, Complex.re_ofReal_mul]; simp
      rw [hW, mul_sub, Complex.sub_re, hkill, zero_sub]
      have : u n * ((((c m / (freq n - freq m)) : ℝ) : ℂ) * conj (u m))
          = (((c m / (freq n - freq m)) : ℝ) : ℂ) * (u n * conj (u m)) := by ring
      rw [this, Complex.re_ofReal_mul]
      simp only [hRdef]; ring
    rw [hi, hiii, hRsymm n m]
    field_simp
    ring
  -- assemble
  rw [hA, hB, hdiag, hOff, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hInner n hn]

end MV
end Zeta23

end
end

-- ===== Zeta23.MV.Eigen =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-
# MV steps 2–3 — the Preissmann–Lévêque eigen-identity and the eigenvalue bound

* `eigen_identity` (arXiv:2203.14950 Lemma 2.1): pure Finset algebra
  over ℂ + partial fractions + the conjugate eigen-relation; the `−iμ` cross piece dies under
  `Re` — the cancellation at the heart of Montgomery–Vaughan.
* `eigen_bound`: with `c = √δ`, summing the identity over `m` for a unit
  eigenvector and inserting `spacing_sq` (≤ 9) and `Uform_le` (≤ 73):
  `μ² ≤ 9 + 2·73 = 155 ≤ 13²`.
-/

noncomputable section
open Real Finset Complex
open scoped BigOperators ComplexConjugate

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

/-- **Step 3, eigenvalue bound**: every eigenvalue of the normalized matrix
(`c = √δ`) with a unit eigenvector has `|μ| ≤ 13`. -/
theorem eigen_bound (h : Adm freq δ) (u : ι → ℂ) (hu : ∑ n, ‖u n‖ ^ 2 = 1) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * u n
          = (μ : ℂ) * Complex.I * u m) :
    |μ| ≤ 13 := by
  classical
  set c : ι → ℝ := fun r => Real.sqrt (δ r) with hc
  have hcpos : ∀ r, 0 < c r := fun r => Real.sqrt_pos.2 (h.pos r)
  have hid := eigen_identity' h.inj c hcpos u μ heig
  have hsumid : μ ^ 2
      = (∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
        + 2 * ∑ m, ∑ n ∈ Finset.univ.erase m,
            c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2 := by
    calc μ ^ 2 = μ ^ 2 * ∑ m, ‖u m‖ ^ 2 := by rw [hu, mul_one]
      _ = ∑ m, μ ^ 2 * ‖u m‖ ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ m, ((∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2)
            + 2 * ∑ n ∈ Finset.univ.erase m,
                c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2) :=
          Finset.sum_congr rfl fun m _ => hid m
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS : (∑ m, ∑ n ∈ Finset.univ.erase m,
      (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2) ≤ 9 := by
    have e1 : ∀ m n, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2
        = (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) := by
      intro m n
      rw [hc]
      simp only [mul_pow, Real.sq_sqrt (h.pos m).le, Real.sq_sqrt (h.pos n).le,
        show (freq m - freq n) ^ 2 = (freq n - freq m) ^ 2 by ring]
      ring
    calc ∑ m, ∑ n ∈ Finset.univ.erase m, (c m * c n) ^ 2 * ‖u n‖ ^ 2 / (freq m - freq n) ^ 2
        = ∑ m, ∑ n ∈ Finset.univ.erase m, (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => e1 m n
      _ = ∑ n, ∑ m ∈ Finset.univ.erase n, (δ n * ‖u n‖ ^ 2) * (δ m / (freq n - freq m) ^ 2) :=
          sum_erase_comm _
      _ = ∑ n, (δ n * ‖u n‖ ^ 2) * ∑ m ∈ Finset.univ.erase n, δ m / (freq n - freq m) ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ n, (δ n * ‖u n‖ ^ 2) * (9 / δ n) := by
          refine Finset.sum_le_sum fun n _ => ?_
          refine mul_le_mul_of_nonneg_left (h.spacing_sq n) ?_
          have := (h.pos n).le
          positivity
      _ = ∑ n, 9 * ‖u n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hδn := (h.pos n).ne'
          field_simp
      _ = 9 := by rw [← Finset.mul_sum, hu, mul_one]
  have hT : |∑ m, ∑ n ∈ Finset.univ.erase m,
      c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| ≤ 73 := by
    have hper : ∀ m n : ι, |c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re
          / (freq m - freq n) ^ 2|
        ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖ / (freq m - freq n) ^ 2 := by
      intro m n
      have hre : |(u m * (starRingEnd ℂ) (u n)).re| ≤ ‖u m‖ * ‖u n‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
      have hcube : c m ^ 3 = δ m * Real.sqrt (δ m) := by
        rw [hc]
        calc Real.sqrt (δ m) ^ 3 = Real.sqrt (δ m) ^ 2 * Real.sqrt (δ m) := by ring
          _ = δ m * Real.sqrt (δ m) := by rw [Real.sq_sqrt (h.pos m).le]
      rw [abs_div, abs_of_nonneg (sq_nonneg (freq m - freq n)), abs_mul, hcube]
      have hnn : (0:ℝ) ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) := by
        have := (h.pos m).le
        have := (h.pos n).le
        positivity
      have h1 : |δ m * Real.sqrt (δ m) * (c n)| = δ m * Real.sqrt (δ m) * Real.sqrt (δ n) := by
        rw [hc, abs_of_nonneg hnn]
      rw [h1]
      calc δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * |(u m * (starRingEnd ℂ) (u n)).re|
            / (freq m - freq n) ^ 2
          ≤ δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * (‖u m‖ * ‖u n‖)
              / (freq m - freq n) ^ 2 := by gcongr
        _ = δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖
              / (freq m - freq n) ^ 2 := by ring
    calc |∑ m, ∑ n ∈ Finset.univ.erase m,
          c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2|
        ≤ ∑ m, |∑ n ∈ Finset.univ.erase m,
            c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, ∑ n ∈ Finset.univ.erase m,
            |c m ^ 3 * c n * (u m * (starRingEnd ℂ) (u n)).re / (freq m - freq n) ^ 2| :=
          Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m, ∑ n ∈ Finset.univ.erase m,
            δ m * Real.sqrt (δ m) * Real.sqrt (δ n) * ‖u m‖ * ‖u n‖ / (freq m - freq n) ^ 2 :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hper m n
      _ = Uform freq δ (fun r => ‖u r‖) := rfl
      _ ≤ 73 * ∑ n, ‖u n‖ ^ 2 := Uform_le h _ fun r => norm_nonneg _
      _ = 73 := by rw [hu, mul_one]
  have hmain : μ ^ 2 ≤ 155 := by
    have h2 := abs_le.1 hT
    linarith [hS, h2.1, h2.2]
  nlinarith [abs_nonneg μ, sq_abs μ]

end MV
end Zeta23
end
end

-- ===== Zeta23.Defs =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line". Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
("every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄",
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: "Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ."  and  "For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function".  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/

/- ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/

/- ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: "Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X."                                                   [eq:nudef]
-/

/- ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/


/- ## 4. The test family  [subsec:family] -/

namespace Params

variable (P : Params) (T : ℝ)

/- ### The prime-side matrix (second expression in [eq:Gdef]) -/

end Params

/- ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/


end Zeta23
end
end

-- ===== Zeta23.Hypotheses =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis ("axiom") boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
axiom declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so #print axioms stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/

/- ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/

/- ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/

/- ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/

/- ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/

/- ## The bundle -/

end Zeta23
end
end

-- ===== Zeta23.MV =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/MV.lean — the Montgomery–Vaughan weighted Hilbert inequality: literature (diagonal, y = x)
form ⇒ the bilinear (x, z) form H-MV of Zeta23/Hypotheses.lean.

Purpose (trust reduction): Zeta23.MVHilbert C — what [prop:PP]/[prop:cross] consume —
is the BILINEAR inequality |Σ_{r≠s} x_r z̄_s/(λ_r−λ_s)| ≤ C (Σ|x_r|²/δ_r)^{1/2} (Σ|z_r|²/δ_r)^{1/2}.
The published theorem is the case z = x.  The paper, [lem:MV] and its proof,
verbatim: "Lemma (Montgomery–Vaughan). Let λ_1,…,λ_R be distinct real numbers and
δ_r := min_{s≠r}|λ_r−λ_s|. Then for all complex x_r, z_r,
  |Σ_{r≠s} x_r z̄_s/(λ_r−λ_s)| ≤ (3π/2)(Σ_r |x_r|²/δ_r)^{1/2}(Σ_r |z_r|²/δ_r)^{1/2}.
Proof. For z = x this is the weighted ("generalised") Hilbert inequality of Montgomery and Vaughan
[MV74, Theorem 2]; see also [Mon94, Chapter 7]. Any absolute constant in place of 3π/2 would
suffice below. In general, let H be the Hermitian matrix with entries i/(λ_r−λ_s) off the
diagonal and 0 on it, and Δ := diag(δ_r^{1/2}). The case z = x says |y*(ΔHΔ)y| ≤ (3π/2)‖y‖₂² for
all y, i.e. ‖ΔHΔ‖ ≤ 3π/2 since ΔHΔ is Hermitian; hence
|x*Hz| = |(Δ⁻¹x)*(ΔHΔ)(Δ⁻¹z)| ≤ (3π/2)‖Δ⁻¹x‖₂‖Δ⁻¹z‖₂."

Literature statement transcribed (H. L. Montgomery and R. C. Vaughan, "Hilbert's inequality",
J. London Math. Soc. (2) 8 (1974), 73–82, Theorem 2 = the "generalised" weighted form, their
(1.8)): if λ_1,…,λ_R are distinct reals, δ_r := min_{s≠r}|λ_r − λ_s|, then for all complex x_r,
  |Σ_{r≠s} x_r x̄_s / (λ_r − λ_s)| ≤ (3π/2) Σ_r |x_r|²/δ_r.
(The constant 3π/2 was later improved — Preissmann 1984 — but the paper says any absolute
constant suffices, and the headline result only needs ∃ C, so C is kept abstract: MVDiag C.)
As in Zeta23.MVHilbert we allow any admissible δ (δ_r > 0, δ_r ≤ |λ_r − λ_s| for s ≠ r); the right
side is antitone in δ, so this is equivalent to the min-gap δ of the literature.

We derive the bilinear form with constant 2C (not C) by POLARIZATION of the sesquilinear form plus
the scaling x ↦ t x, z ↦ z/t — an elementary route that avoids operator norms; the factor 2 is
immaterial (∃ C).  Result: Zeta23.MVHilbert_of_diag : 0 ≤ C → MVDiag C → MVHilbert (2 * C), and
Zeta23.exists_MVHilbert_of_diag for the ∃-forms used by PaperInputs.MV.
-/

noncomputable section

open Finset Complex
open scoped BigOperators ComplexConjugate

namespace Zeta23

/-- **MV74 Theorem 2 (weighted Hilbert inequality), literature = diagonal form**, with an
abstract absolute constant C (MV74: C = 3π/2): for distinct real frequencies λ_r and admissible
gaps δ_r (0 < δ_r ≤ |λ_r − λ_s| for all s ≠ r), and all complex x_r,
  |Σ_{r≠s} x_r x̄_s/(λ_r − λ_s)| ≤ C · Σ_r |x_r|²/δ_r.
Same binder shape as Zeta23.MVHilbert with z := x. -/
def MVDiag (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (x s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * ∑ r, ‖x r‖ ^ 2 / δ r


end Zeta23
end
end

-- ===== Zeta23.LinAlg.PosIndex =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were produced first, as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper —
like all Lean code in this repository, written by Claude, under the direction of the paper's authors — and are
incorporated here unchanged; they have no upstream outside this project (see README § Provenance and attribution).
-/

/-
# Positive index of a Hermitian matrix

For a Hermitian matrix `A` over `𝕜 = ℝ` or `ℂ`, the *positive index*
`n₊(A)` is the number of strictly positive eigenvalues. By Sylvester's law
of inertia this equals the maximal dimension of a subspace on which the
Hermitian form `x ↦ xᴴ A x` is positive definite.

This file defines `posIndex` via the eigenvalue count, together with the
real-valued trace `rtrace` and squared Frobenius norm `frobSq` needed for
the rank–trace inequality (paper §3, `lem:ranktrace`).
-/

end

-- ===== Zeta23.LinAlg.HermitianPosPart =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were produced first, as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper —
like all Lean code in this repository, written by Claude, under the direction of the paper's authors — and are
incorporated here unchanged; they have no upstream outside this project (see README § Provenance and attribution).
-/

/-
# Positive and negative parts of a Hermitian matrix

For a Hermitian matrix `Q` with spectral decomposition `Q = U diag(λ) Uᴴ`,
define `Q₊ := U diag(λ⁺) Uᴴ` and `Q₋ := U diag(λ⁻) Uᴴ` where
`λ⁺ = max(λ,0)`, `λ⁻ = max(−λ,0)`.

Then `Q = Q₊ − Q₋`, both are PSD, `Q₊ Q₋ = 0`, and `rank Q₊ = n₊(Q)`.

This is equivalent to the CFC `Q⁺`/`Q⁻` via `Matrix.IsHermitian.cfc_eq`, but
the direct spectral construction keeps the eigenvalue bookkeeping explicit,
which is what the rank–trace proof needs.
-/

noncomputable section

open Matrix Finset Unitary
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Apply a real function to a Hermitian matrix via its spectral decomposition:
`specMap hA f := U diag(f ∘ λ) Uᴴ`. (This is `Matrix.IsHermitian.cfc`, reproduced
here to keep imports light and bookkeeping explicit.) -/
def specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n 𝕜 :=
  conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
    (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)))

lemma specMap_id {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    specMap hA id = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl


end RHLinalg
end
end

-- ===== Zeta23.MV.Duality =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-
# MV step 4 — spectral reduction: `eigen_bound` ⇒ `MVDiag 13` ⇒ `∃ C, MVHilbert C`

With `k_{rs} := √δ_r √δ_s/(λ_r − λ_s)` (0 on the diagonal; real antisymmetric) the matrix
`M := i·K` is Hermitian.  Every eigen-pair `(ν, v)` of `M` (unit `v`, from Mathlib's
`Matrix.IsHermitian.eigenvectorBasis`) satisfies the eigen-relation of `eigen_bound` with `μ := −ν`,
so `|ν| ≤ 13` for all eigenvalues (step 3).  Expanding in the eigenbasis
(`y* M y = Σ_i ν_i |(U*y)_i|²`, `Σ_i |(U*y)_i|² = Σ_i |y_i|²`) gives `|y* M y| ≤ 13 ‖y‖²`;
substituting `y_r := x_r/√δ_r` lands exactly on `MVDiag 13` (the literature / diagonal form of the
Montgomery–Vaughan weighted Hilbert inequality, Zeta23/MV.lean), and polarization
`exists_MVHilbert_of_diag` yields the bilinear H-MV of `Hypotheses.lean`.
-/

noncomputable section

open Finset Complex Matrix Unitary
open scoped BigOperators ComplexConjugate

namespace Zeta23
namespace MV

/-- The conclusion of step 3 (`Zeta23.MV.eigen_bound`, Eigen.lean) as a `Prop` with a general
constant: every solution of the normalized eigen-relation with a unit vector has `|μ| ≤ C`. -/
def EigenBound (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ), Adm freq δ →
    ∀ (u : ι → ℂ), ∑ n, ‖u n‖ ^ 2 = 1 → ∀ (μ : ℝ),
      (∀ m, ∑ n ∈ Finset.univ.erase m,
        ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * u n
          = (μ : ℂ) * Complex.I * u m) → |μ| ≤ C

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The normalized kernel `k_{rs} = √δ_r √δ_s/(freq r − freq s)`, `0` on the diagonal. -/
def kfun (freq δ : ι → ℝ) (r s : ι) : ℝ :=
  if r = s then 0 else Real.sqrt (δ r) * Real.sqrt (δ s) / (freq r - freq s)

omit [Fintype ι] in
lemma kfun_antisymm (freq δ : ι → ℝ) (r s : ι) : kfun freq δ s r = -kfun freq δ r s := by
  unfold kfun
  by_cases h : r = s
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, ← neg_div_neg_eq, neg_sub]; ring

/-- `M := i·K`, a Hermitian complex matrix. -/
def Mmat (freq δ : ι → ℝ) : Matrix ι ι ℂ := fun r s => (kfun freq δ r s : ℂ) * Complex.I

omit [Fintype ι] in
lemma Mmat_isHermitian (freq δ : ι → ℝ) : (Mmat freq δ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun r s => ?_
  simp only [Mmat, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    kfun_antisymm freq δ r s]
  push_cast
  ring

omit [DecidableEq ι] in
/-- `star v ⬝ᵥ v = Σ ‖v_i‖²` (as a complex number). -/
lemma star_dotProduct_self (v : ι → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

/-- Spectral expansion of the Hermitian form, complex-valued:
`x* A x = Σ_i ν_i ‖(U* x)_i‖²` with `U` the eigenvector unitary. -/
lemma star_dotProduct_mulVec_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    star x ⬝ᵥ (A *ᵥ x)
      = ((∑ i, hA.eigenvalues i *
          ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  set U : Matrix ι ι ℂ := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def
  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  conv_lhs => rw [← RHLinalg.specMap_id hA]
  unfold RHLinalg.specMap
  rw [conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec (star x) U, hsc, ← hc_def]
  simp only [id, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul', mul_left_comm]
  rfl

/-- `Σ ‖(U* x)_i‖² = Σ ‖x_i‖²` for the eigenvector unitary `U`. -/
lemma sum_norm_sq_unitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    ∑ i, ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  set U : Matrix ι ι ℂ := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def
  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  have h : star c ⬝ᵥ c = star x ⬝ᵥ x := by
    have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    rw [← hsc, hc_def, ← dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [star_dotProduct_self, star_dotProduct_self] at h
  exact_mod_cast h

/-- Every eigenvalue of `M = iK` has absolute value `≤ C` (step 3 + Mathlib eigenbasis). -/
lemma abs_eigenvalue_le {C : ℝ} (hb : EigenBound C) {freq δ : ι → ℝ} (h : Adm freq δ) (j : ι) :
    |(Mmat_isHermitian freq δ).eigenvalues j| ≤ C := by
  set hM := Mmat_isHermitian freq δ
  set ν : ℝ := hM.eigenvalues j
  set v : ι → ℂ := ⇑(hM.eigenvectorBasis j) with hvdef
  have hv : Mmat freq δ *ᵥ v = ν • v := hM.mulVec_eigenvectorBasis j
  have hunit : ∑ n, ‖v n‖ ^ 2 = 1 := by
    have h1 : ‖hM.eigenvectorBasis j‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
    rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
  -- the eigen-relation in `eigen_bound`'s shape, with μ := −ν
  have heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
      ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * v n
        = ((-ν : ℝ) : ℂ) * Complex.I * v m := by
    intro m
    have hm := congrFun hv m
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at hm
    -- Σ_s (k m s) I v s = ν v m ; drop the diagonal term (k m m = 0)
    have hsplit : ∑ s, Mmat freq δ m s * v s
        = ∑ s ∈ Finset.univ.erase m, (kfun freq δ m s : ℂ) * Complex.I * v s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp [Mmat, kfun]
    rw [hsplit] at hm
    have hk : ∀ s ∈ Finset.univ.erase m, (kfun freq δ m s : ℂ) * Complex.I * v s
        = Complex.I * (((Real.sqrt (δ m) * Real.sqrt (δ s) / (freq m - freq s) : ℝ) : ℂ) * v s) := by
      intro s hs
      have hsm : m ≠ s := fun e => (Finset.mem_erase.mp hs).1 e.symm
      simp only [kfun, if_neg hsm]; ring
    rw [Finset.sum_congr rfl hk, ← Finset.mul_sum] at hm
    -- I * X = ν v_m  ⇒  X = (−ν) I v_m
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    calc ∑ n ∈ Finset.univ.erase m,
          ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * v n
        = -Complex.I * (Complex.I * ∑ n ∈ Finset.univ.erase m,
            ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * v n) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * ((ν : ℂ) * v m) := by rw [hm]
      _ = ((-ν : ℝ) : ℂ) * Complex.I * v m := by push_cast; ring
  have := hb ι freq δ h v hunit (-ν) heig
  simpa using this

/-- The Hermitian form of `M` is bounded by `C ‖y‖²`. -/
lemma norm_form_le {C : ℝ} (hb : EigenBound C) {freq δ : ι → ℝ} (h : Adm freq δ) (y : ι → ℂ) :
    ‖star y ⬝ᵥ (Mmat freq δ *ᵥ y)‖ ≤ C * ∑ i, ‖y i‖ ^ 2 := by
  set hM := Mmat_isHermitian freq δ
  rw [star_dotProduct_mulVec_eq hM, Complex.norm_real, Real.norm_eq_abs, ← sum_norm_sq_unitary hM y,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (abs_eigenvalue_le hb h i) (sq_nonneg _)

/-- **Spectral reduction**: an eigenvalue bound `EigenBound C` gives `MVDiag C` — the
Montgomery–Vaughan weighted Hilbert inequality (diagonal / literature form, Zeta23/MV.lean). -/
theorem mvDiag_of_eigenBound {C : ℝ} (hb : EigenBound C) : MVDiag C := by
  intro ι _ _ freq δ x hinj hpos hadm
  have h : Adm freq δ := ⟨hinj, hpos, hadm⟩
  -- y_r := x_r / √δ_r
  set y : ι → ℂ := fun r => x r / (Real.sqrt (δ r) : ℂ) with hydef
  have hsq : ∀ r, (Real.sqrt (δ r) : ℂ) ≠ 0 := fun r => by
    exact_mod_cast (Real.sqrt_pos.mpr (hpos r)).ne'
  have hxy : ∀ r, x r = (Real.sqrt (δ r) : ℂ) * y r := fun r => by
    simp only [hydef]; field_simp [hsq r]
  -- Σ ‖y_r‖² = Σ ‖x_r‖²/δ_r
  have hnorm : ∑ r, ‖y r‖ ^ 2 = ∑ r, ‖x r‖ ^ 2 / δ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hydef, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hpos r).le]
  -- the double sum is rewritten termwise:
  -- Σ_{r,s} [r≠s] x_r x̄_s/(λ_r−λ_s) = Σ_r Σ_s y_r conj(y_s) k_{rs}
  have hterm : ∀ r s, (if r = s then (0 : ℂ) else x r * conj (x s) / ((freq r - freq s : ℝ) : ℂ))
      = y r * conj (y s) * (kfun freq δ r s : ℂ) := by
    intro r s
    by_cases hrs : r = s
    · simp [hrs, kfun]
    · rw [if_neg hrs]
      simp only [kfun, if_neg hrs, hxy r, hxy s, map_mul, Complex.conj_ofReal]
      have hf : ((freq r - freq s : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (fun e => hrs (hinj e))
      push_cast
      field_simp
  have hsum : (∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (x s) / ((freq r - freq s : ℝ) : ℂ))
      = conj (star y ⬝ᵥ (Mmat freq δ *ᵥ y)) * Complex.I := by
    simp only [hterm, dotProduct, Matrix.mulVec, Mmat, Pi.star_apply, Complex.star_def, map_sum,
      map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (y r * conj (y s) * (kfun freq δ r s : ℂ)) * this
  rw [hsum, norm_mul, Complex.norm_I, mul_one, Complex.norm_conj, ← hnorm]
  exact norm_form_le hb h y

end MV
end Zeta23

end
end

-- ===== Zeta23.MV.Final =====
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-
# The Montgomery–Vaughan weighted Hilbert inequality

`eigen_bound` (`Zeta23/MV/Eigen.lean`) is exactly `EigenBound 13`; the spectral reduction of
`Duality.lean` turns it into `MVDiag 13` and, via polarization (`Zeta23/MV.lean`), into the
bilinear `∃ C > 0, MVHilbert C` of `Hypotheses.lean` (C = 26) — discharging `PaperInputs.MV`.
-/

noncomputable section

namespace Zeta23
namespace MV

theorem eigenBound_thirteen : EigenBound 13 :=
  fun _ι _ _ _freq _δ h u hu μ heig => eigen_bound h u hu μ heig

/-- **`MVDiag 13`** — the weighted Hilbert inequality, literature (diagonal) form. -/
theorem mvDiag_thirteen : MVDiag 13 := mvDiag_of_eigenBound eigenBound_thirteen

end MV
end Zeta23

end
end

-- ===== LeanClassics.DensityMV =====
section
/-
# Mean value of a Dirichlet polynomial on an interval (Montgomery–Vaughan form)

`integral_norm_sq_sum_le`: for distinct real frequencies `λ_r` with `δ_r ≤ |λ_r − λ_s|` (`s ≠ r`),
`∫_a^b |∑ x_r e^{iλ_r t}|² dt ≤ (b − a) ∑ |x_r|² + 26 ∑ |x_r|²/δ_r`.

`integral_norm_sq_dirichlet_le`: for `σ ≥ 1/2` and `N ≥ 1`,
`∫_a^b |∑_{n<N} (n+1)^{−σ−it}|² dt ≤ (b − a) ∑_{n<N} (n+1)^{−2σ} + 52 N`.

Proof. Expanding `|∑|²` leaves the diagonal `(b − a) ∑ |x_r|²` and the off-diagonal
`∑_{r≠s} x_r x̄_s (e^{ic b} − e^{ic a})/(ic)`, `c = λ_r − λ_s`. With `y_r(u) = x_r e^{iλ_r u}`,
`x_r x̄_s e^{icu} = y_r(u) ȳ_s(u)`, so the off-diagonal is `(B(b) − B(a))/i` with
`B(u) = ∑_{r≠s} y_r(u) ȳ_s(u)/(λ_r − λ_s)`. The Montgomery–Vaughan Hilbert inequality, as proved in
zeta23 (`Zeta23.MV.mvDiag_thirteen`: `|B(u)| ≤ 13 ∑ |y_r(u)|²/δ_r`), bounds each `B`. For the
Dirichlet polynomial, `λ_n = −log(n + 1)` and `δ_n = 1/(n + 2)` (from `log y ≥ 1 − 1/y`), and
`(n + 1)^{−2σ}(n + 2) ≤ 2`.
-/

open Complex Real Set Filter

noncomputable section

namespace LeanClassics.Density

open LeanClassics.ZetaMeanSquare

/-- `|∑ x_r e^{iλ_r t}|²` expanded, over any finite index type. -/
lemma sq_norm_sum' {ι : Type} [Fintype ι] (x : ι → ℂ) (lam : ι → ℝ) (t : ℝ) :
    ((‖∑ r, x r * cexp ((lam r : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m, ∑ n, x m * (starRingEnd ℂ) (x n) * cexp (((lam m - lam n : ℝ) : ℂ) * t * I) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← exp_mul_conj]; ring

lemma log_sep {r s : ℕ} (h : r ≠ s) :
    1 / ((r : ℝ) + 2) ≤ |-Real.log ((r : ℝ) + 1) - -Real.log ((s : ℝ) + 1)| := by
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rcases Nat.lt_or_gt_of_ne h with hrs | hrs
  · -- s ≥ r + 1
    have hs : (r : ℝ) + 2 ≤ (s : ℝ) + 1 := by
      have : (r : ℝ) + 1 ≤ s := by exact_mod_cast hrs
      linarith
    have h1 : Real.log ((r : ℝ) + 2) ≤ Real.log ((s : ℝ) + 1) := Real.log_le_log (by positivity) hs
    have h2 := Real.one_sub_inv_le_log_of_pos (x := ((r : ℝ) + 2) / ((r : ℝ) + 1)) (by positivity)
    rw [Real.log_div (by positivity) hr1.ne', inv_div] at h2
    have h3 : 1 - ((r : ℝ) + 1) / ((r : ℝ) + 2) = 1 / ((r : ℝ) + 2) := by field_simp; ring
    rw [h3] at h2
    have hp : 0 < 1 / ((r : ℝ) + 2) := by positivity
    rw [abs_of_nonneg (by linarith)]
    linarith
  · -- s + 1 ≤ r
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hs : (s : ℝ) + 1 ≤ r := by exact_mod_cast hrs
    have h1 : Real.log ((s : ℝ) + 1) ≤ Real.log (r : ℝ) := Real.log_le_log (by positivity) hs
    have h2 := Real.one_sub_inv_le_log_of_pos (x := ((r : ℝ) + 1) / (r : ℝ)) (by positivity)
    rw [Real.log_div hr1.ne' hr0.ne', inv_div] at h2
    have h3 : 1 - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by field_simp; ring
    rw [h3] at h2
    have h4 : 1 / ((r : ℝ) + 2) ≤ 1 / ((r : ℝ) + 1) :=
      one_div_le_one_div_of_le hr1 (by linarith)
    have hp : 0 < 1 / ((r : ℝ) + 1) := by positivity
    rw [abs_of_nonpos (by linarith)]
    linarith

end LeanClassics.Density
end
end

-- ===== LeanClassics.NymanPlancherel =====
section
/-
Plancherel's identity for integrable square-integrable functions on ℝ, and its Mellin form on the
line Re s = 1/2:

* `integral_norm_sq_fourier`: if `f ∈ L¹ ∩ L²(ℝ)` then `∫ |𝓕 f(ξ)|² dξ = ∫ |f(x)|² dx`, with `𝓕 f`
  Mathlib's pointwise Fourier integral `∫ e^{−2πixξ} f(x) dx`.
* `integral_norm_sq_mellin`: if `g` is measurable and bounded on `(0, 1]`, then
  `∫₀¹ |g(x)|² dx = ∫ |∫₀¹ g(x) x^{s(ξ) − 1} dx|² dξ`, `s(ξ) = 1/2 + 2πiξ`.

Proof. Mathlib defines the L² Fourier transform abstractly (`Lp.fourierTransformₗᵢ`, a linear isometry
extending the Schwartz-space transform). Tested against a smooth compactly supported `g`, it agrees
with the pointwise transform: as tempered distributions `𝓕 F = 𝓕 (F as a distribution)`
(`Lp.fourier_toTemperedDistribution_eq`), and `∫ 𝓕g · f = ∫ g · 𝓕f` for integrable `f` (Fubini,
`VectorFourier.integral_fourierIntegral_smul_eq_flip`). Locally integrable functions with equal
integrals against every such `g` agree almost everywhere (`ae_eq_of_integral_contDiff_smul_eq`), and
the isometry gives the identity. The Mellin form substitutes `x = e^{−u}` (`mellin_eq_fourier`).
-/

open MeasureTheory FourierTransform Complex Set
open scoped ContDiff

noncomputable section

namespace LeanClassics.Nyman.Plancherel

lemma norm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- **Plancherel for `L¹ ∩ L²`.** -/
theorem integral_norm_sq_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f with hF
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hae : (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
    intro g hg hgs
    have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
    have hgcs : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
    set G : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgc with hG
    have hGx : ∀ x, G x = (g x : ℂ) := fun x => rfl
    have h1 : ∫ x, g x • (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x =
        Lp.toTemperedDistribution (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) G := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hGx, Complex.real_smul, smul_eq_mul]
    rw [h1, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := volume)]
    have h2 : ∫ x, (𝓕 G) x • F x = ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hF, hx]; rfl
    rw [h2]
    have h3 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (G.integrable (μ := volume)) hf1
    have h4 : ∫ x, (𝓕 (G : ℝ → ℂ)) x • f x = ∫ x, G x • 𝓕 f x := by
      have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
        ext; simp
      simp only [smul_eq_mul, hflip] at h3 ⊢; exact h3
    rw [h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGx, Complex.real_smul, smul_eq_mul]
  have hnorm : ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ))‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 := norm_sq_Lp_eq (𝓕 F)
  have e2 := norm_sq_Lp_eq F
  have e3 : ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx; rw [hx]
  have e4 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx; rw [hF, hx]
  rw [← e3, ← e1, hnorm, e2, e4]

/-- `s(ξ) = 1/2 + 2πiξ`. -/
abbrev sLine (ξ : ℝ) : ℂ := 1 / 2 + 2 * Real.pi * ξ * I

/-- **Plancherel in Mellin form.** For `g` measurable and bounded on `(0, 1]`,
`∫₀¹ |g|² = ∫ |∫₀¹ g(x) x^{s(ξ) − 1} dx|² dξ` with `s(ξ) = 1/2 + 2πiξ`. -/
theorem integral_norm_sq_mellin {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) :
    ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sLine ξ - 1)‖ ^ 2 := by
  set gt : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator g with hgt
  have hgtm : Measurable gt := hg.indicator measurableSet_Ioc
  have hB0 : 0 ≤ B := by
    have := hB 1 ⟨one_pos, le_rfl⟩; exact (norm_nonneg _).trans this
  have hgtb : ∀ x, ‖gt x‖ ≤ B := fun x => by
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · simp only [hgt, indicator_of_mem hx]; exact hB x hx
    · simp only [hgt, indicator_of_notMem hx, norm_zero]; exact hB0
  set φ : ℝ → ℂ := fun u => Real.exp (-(1 / 2) * u) • gt (Real.exp (-u)) with hφ
  have hφm : Measurable φ :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).smul
      (hgtm.comp (Real.measurable_exp.comp measurable_neg))
  have hφ0 : ∀ u, u < 0 → φ u = 0 := fun u hu => by
    have : Real.exp (-u) ∉ Ioc (0 : ℝ) 1 := fun h => by
      have := h.2; rw [Real.exp_le_one_iff] at this; linarith
    simp [hφ, hgt, indicator_of_notMem this]
  set E : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun u => Real.exp (-(1 / 2) * u) with hE
  have hEint : Integrable E :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2))).integrable_indicator
      measurableSet_Ici
  have hφb : ∀ u, ‖φ u‖ ≤ B * E u := fun u => by
    rcases lt_or_ge u 0 with hu | hu
    · rw [hφ0 u hu, norm_zero]
      exact mul_nonneg hB0 (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    · simp only [hφ, hE, indicator_of_mem (show u ∈ Ici (0:ℝ) from hu), norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (hgtb _) (Real.exp_pos _).le
  have hφ1 : Integrable φ :=
    (hEint.const_mul B).mono' hφm.aestronglyMeasurable (Filter.Eventually.of_forall hφb)
  have hφ2 : MemLp φ 2 := by
    refine (memLp_two_iff_integrable_sq_norm hφm.aestronglyMeasurable).mpr ?_
    refine ((hEint.const_mul (B ^ 2))).mono' (hφm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hEu : E u ≤ 1 := by
      simp only [hE]
      by_cases hu : u ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hu, Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ u := hu
        linarith
      · rw [indicator_of_notMem hu]; norm_num
    have hE0 : 0 ≤ E u := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    calc ‖φ u‖ ^ 2 ≤ (B * E u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφb u) 2
      _ = B ^ 2 * (E u * E u) := by ring
      _ ≤ B ^ 2 * (E u * 1) := by gcongr
      _ = B ^ 2 * E u := by ring
  have hP := integral_norm_sq_fourier hφ1 hφ2
  -- the Fourier side
  have hF : ∀ ξ : ℝ, 𝓕 φ ξ = ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sLine ξ - 1) := by
    intro ξ
    have h := mellin_eq_fourier gt (s := sLine ξ)
    have hre : (sLine ξ).re = 1 / 2 := by simp [sLine]
    have him : (sLine ξ).im / (2 * Real.pi) = ξ := by
      simp [sLine]
    rw [hre, him] at h
    rw [show φ = fun u : ℝ => Real.exp (-(1 / 2) * u) • gt (Real.exp (-u)) from rfl, ← h, mellin,
      ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    by_cases h1 : x ∈ Iic (1 : ℝ)
    · have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
      simp only [indicator_of_mem h1, hgt, indicator_of_mem hx', smul_eq_mul]; ring
    · have hx' : x ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
      simp [indicator_of_notMem h1, hgt, indicator_of_notMem hx']
  -- the L² side
  have hL : ∫ u, ‖φ u‖ ^ 2 = ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 := by
    set h : ℝ → ℂ := fun x => ((‖gt x‖ ^ 2 : ℝ) : ℂ) with hh
    have hm := mellin_eq_fourier h (s := 1)
    simp only [Complex.one_re, Complex.one_im, zero_div] at hm
    have hlhs : mellin h 1 = ∫ x in Ioc (0 : ℝ) 1, (((‖g x‖ ^ 2 : ℝ)) : ℂ) := by
      rw [mellin, show Ioc (0 : ℝ) 1 = Ioi 0 ∩ Iic 1 from (Ioi_inter_Iic).symm,
        ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      by_cases h1 : x ∈ Iic (1 : ℝ)
      · have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
        simp [hh, hgt, indicator_of_mem h1, indicator_of_mem hx']
      · have hx' : x ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
        simp [hh, hgt, indicator_of_notMem h1, indicator_of_notMem hx']
    have hrhs : 𝓕 (fun u : ℝ => Real.exp (-1 * u) • h (Real.exp (-u))) 0 =
        ∫ u, (((‖φ u‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Real.fourier_real_eq]
      congr 1; ext u
      simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, hh, hφ, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Complex.real_smul]
      push_cast
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [hlhs, hrhs, integral_complex_ofReal, integral_complex_ofReal] at hm
    exact_mod_cast hm.symm
  rw [← hL, ← hP]
  congr 1; ext ξ; rw [hF]

end LeanClassics.Nyman.Plancherel
end
end

-- ===== Zeta23.FromPNTPlus.Auxiliary =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/

/-
### Auxiliary lemmas
-/


lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

end

-- ===== Zeta23.FromPNTPlus.Sobolev =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Sobolev.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}






end

-- ===== Zeta23.FromPNTPlus.Fourier =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Fourier.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: redirected the intra-project import to Zeta23.FromPNTPlus.Sobolev.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Adjusted for Lean v4.33.0-rc2 / Mathlib 51e6992efd06: `Circle.norm_coe` supplied explicitly to two `simp` calls.
Modified 2026 by Anthropic PBC.
-/

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩


end

-- ===== Zeta23.FromPNTPlus.Mathlib.Analysis.SpecialFunctions.Log.Basic =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint
tooling (import Architect, blueprint_comment blocks, @[blueprint ...] attributes),
redirected intra-project imports to Zeta23.FromPNTPlus.*.  Mathematical content unchanged.
Modified 2026 by Anthropic PBC.
-/

open Filter Real

end

-- ===== Zeta23.FromPNTPlus.Rectangle =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Rectangle.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
@[blueprint ...] attributes).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}


end

-- ===== Zeta23.FromPNTPlus.ResidueCalcOnRectangles =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

/- An UpperUIntegral is the integral of a function over a |\_| shape. -/
/- A LowerUIntegral is the integral of a function over a |-| shape. -/
/-- A function is `HolomorphicOn` a set if it is complex
  differentiable on that set. -/
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

/- ## Residue calculus: residues, simple poles, and the rectangle residue theorem

The simple-pole `residue`, `sumResiduesIn`, the `HasSimplePolesOn` scaffold, and the rectangle
residue theorem `RectangleIntegral'_eq_sumResiduesIn`. Extracted from `CH2.lean` as general,
reusable contour-integration lemmas (see issue #1537). -/

-- If two functions `f g : ℂ → ℂ` agree on a `codiscreteWithin R` full set, and `φ : ℝ → ℂ` is
-- an analytic non-constant path mapping `[a,b]` into `R`, then `∫ f(φ x) dx = ∫ g(φ x) dx`.
-- (a.e. agreement along the preimage suffices for interval integrals)
-- Under `HasSimplePolesOn f U`, every point with strictly negative meromorphic order has order
-- exactly -1: the simple-pole hypothesis gives `(-1 : ℤ) ≤ order`, negativity gives `order < 0`,
-- so the only integer fitting both is -1.
-- At a simple pole `p` of `f` inside `U`, the residue of the meromorphic normal form
-- `toMeromorphicNFOn f U` equals the residue of `f`. The two functions agree on a punctured
-- neighborhood of `p` (by definition of the normal form), so their `(z - p) * ·` limits coincide.
-- Non-constancy of horizontal paths `x ↦ x + h * I`.
-- Non-constancy of vertical paths `y ↦ r + y * I`.
-- Helper for horizontal integral congruence on codiscrete set
-- Helper for vertical integral congruence on codiscrete set
-- At the boundary, `f` and its normal-form representative differ only at a discrete set
-- of poles, so their boundary integrals coincide.
-- Since no poles lie on the boundary of the rectangle, the principal part is continuous
-- on the boundary and therefore integrable.
-- The integral of a sum of simple pole terms `c p / (s - p)` along the boundary of the rectangle
-- equals the sum of the coefficients `c p` for all points `p` in the interior.
-- Splits the integral of `fNF` into the integral of its holomorphic part and its principal part.
end

-- ===== Zeta23.FromPNTPlus.EulerMaclaurin =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/- We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp)
    (RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

-- ===== Zeta23.FromPNTPlus.ZetaBounds =====
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


open Complex Topology Filter Interval Set Asymptotics

lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]


-- Main theorem: if functions agree on a punctured set, their derivatives agree there too
/- New two theorems to be proven -/

-- Alternative cleaner proof using more direct approach
/- The set should be open so that f'(p) = O(1) for all p ∈ U -/

noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)

/-- We use `ζ` to denote the Rieman zeta function and `ζ₀` to denote the alternative Rieman zeta
function. -/

lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring

-- move near `Real.differentiableAt_rpow_const_of_ne`
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])

lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]

lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring

lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]

lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])

lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf

lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx

lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf

lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩

lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega

lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith

lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]

lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3

lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]

lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop

lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)

open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1

open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp

open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_setOf_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf

noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))

lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]

lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero

lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1

lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt

-- MOVE TO MATHLIB near `differentiableAt_riemannZeta`
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt

lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_setOf_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_setOf_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity

lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, setOf_subset_setOf, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [setOf_subset_setOf, imp_self, forall_const, mem_setOf_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast

-- **Another AlphaProof collaboration (thanks to Thomas Hubert!)**

-- **End collaboration 6/20/25**

/-% ** Bad delimiters on purpose **
Annoying: we have reciprocals of $log |t|$ in the bounds, and we've assumed that $|t|>3$; but we
want to make things uniform in $t$. Let's change to things like $log (|t|+3)$ instead of $log |t|$.
\begin{lemma}[LogLeLog]\label{LogLeLog}\lean{LogLeLog}\leanok
There is a constant $C>0$ so that for all $t>3$,
$$
1/\log t \le C / \log (t + 3).
$$
\end{lemma}
%-/
/-%
\begin{proof}
Write
$$
\log (t + 3) = \log t + \log (1 + 3/t) = \log t + O(1/t).
$$
Then we can bound $1/\log t$ by $C / \log (t + 3)$ for some constant $C>0$.
\end{proof}
%-/

-- **Begin collaboration with the Alpha Proof team! 5/29/25**

-- **End collaboration**

open ArithmeticFunction (vonMangoldt)
--TODO generalize to any LSeries with nonnegative coefficients
end

-- ===== LeanClassics.RealZeros =====
section
/-
ζ has no zeros on the real segment (0, 1): in fact Re ζ(σ) ≤ 1 − 1/(1 − σ) < 0 there.

From the Euler–Maclaurin form (`riemannZeta0` with N = 1, PrimeNumberTheoremAnd as vendored in zeta23):
  ζ(s) = 1 − 1/(1 − s) − 1/2 + s ∫_1^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx   (Re s > 0, s ≠ 1),
and |⌊x⌋ + 1/2 − x| ≤ 1/2 bounds the last term by σ · (1/2) · (1/σ) = 1/2 at s = σ.
-/

open Complex MeasureTheory Set

namespace LeanClassics.RealZeros

lemma frac_bound (x : ℝ) : ‖((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))‖ ≤ 1 / 2 := by
  have e : ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) = (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  constructor <;> linarith

end LeanClassics.RealZeros
end

-- ===== LeanClassics.DensityTail =====
section
/-
# Mean square of the Euler–Maclaurin remainder of `ζ` on a vertical line

`integral_norm_sq_tail_le`: for `σ ≥ 1/2`, real `N > 0` and any `a ≤ b`,
`∫_a^b |∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−(σ+it)−1} dx|² dt ≤ (π/2) N^{−2σ}`; the integrand `tailFn`
is integrable over the whole line (`integrable_norm_sq_tailFn`).

Proof. Substituting `x = N/w`, the inner integral is `N^{−s}` times the Mellin transform on `(0, 1]`
of `g(w) = (⌊N/w⌋ + 1/2 − N/w) w^{σ − 1/2}` (for `w < 1`; `0` at `w = 1`) at `1/2 + it`
(`mellin_comp_inv`, `mellin_comp_mul_left`). `|g| ≤ 1/2` on `(0, 1]`, so Plancherel in Mellin form
(`Nyman.Plancherel.integral_norm_sq_mellin`) bounds the integral over the whole line by
`2π N^{−2σ} ∫_0^1 |g|² ≤ (π/2) N^{−2σ}`.
-/

open Complex Real Set MeasureTheory Filter

noncomputable section

namespace LeanClassics.Density

open LeanClassics.Nyman.Plancherel

/-- `(⌊x⌋ + 1/2 − x)` cut off to `x > N`. -/
def psiN (N : ℝ) : ℝ → ℂ := (Ioi N).indicator fun x => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))

lemma measurable_psiN (N : ℝ) : Measurable (psiN N) := by
  refine Measurable.indicator ?_ measurableSet_Ioi
  have h1 : Measurable fun x : ℝ => ((⌊x⌋ : ℤ) : ℂ) :=
    (measurable_of_countable fun n : ℤ => (n : ℂ)).comp Int.measurable_floor
  exact (h1.add measurable_const).sub Complex.measurable_ofReal

lemma norm_psiN_le (N x : ℝ) : ‖psiN N x‖ ≤ 1 / 2 := by
  unfold psiN
  by_cases hx : x ∈ Ioi N
  · rw [indicator_of_mem hx]; exact LeanClassics.RealZeros.frac_bound x
  · rw [indicator_of_notMem hx, norm_zero]; norm_num

lemma tail_eq_mellin {N : ℝ} (hN : 0 < N) (s : ℂ) :
    ∫ x in Ioi N, ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s + 1) = mellin (psiN N) (-s) := by
  rw [mellin, psiN]
  have e : ∀ x : ℝ, (x : ℂ) ^ (-s - 1) • (Ioi N).indicator
      (fun x => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))) x =
      (Ioi N).indicator (fun x => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s + 1)) x := by
    intro x
    by_cases hx : x ∈ Ioi N
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, cpow_neg]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hN.le]

/-- The function whose Mellin transform on `(0, 1]` gives the tail. -/
def gTail (N σ : ℝ) (w : ℝ) : ℂ := psiN N (N * w⁻¹) * (w : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)

lemma measurable_gTail (N σ : ℝ) : Measurable (gTail N σ) := by
  unfold gTail
  refine ((measurable_psiN N).comp (measurable_const.mul measurable_inv)).mul ?_
  exact Complex.measurable_ofReal.pow_const _

lemma norm_gTail_le {N σ : ℝ} (hσ : 1 / 2 ≤ σ) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) :
    ‖gTail N σ w‖ ≤ 1 / 2 := by
  unfold gTail
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw.1, Complex.ofReal_re]
  have h1 : w ^ (σ - 1 / 2) ≤ 1 := Real.rpow_le_one hw.1.le hw.2 (by linarith)
  have h2 := norm_psiN_le N (N * w⁻¹)
  calc ‖psiN N (N * w⁻¹)‖ * w ^ (σ - 1 / 2) ≤ 1 / 2 * 1 :=
        mul_le_mul h2 h1 (Real.rpow_nonneg hw.1.le _) (by norm_num)
    _ = 1 / 2 := by ring

/-- The tail at `σ + 2πiξ` is `N^{−s}` times the Mellin transform of `gTail` at `sLine ξ`. -/
lemma tail_eq {N : ℝ} (hN : 0 < N) (σ ξ : ℝ) :
    ∫ x in Ioi N, ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (((σ : ℂ) + 2 * π * ξ * I) + 1) =
      (N : ℂ) ^ (-((σ : ℂ) + 2 * π * ξ * I)) *
        ∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1) := by
  set s : ℂ := (σ : ℂ) + 2 * π * ξ * I with hs
  set k : ℝ → ℂ := fun w => psiN N (N * w⁻¹) with hk
  rw [tail_eq_mellin hN, ← mellin_comp_inv]
  have hfun : (fun t : ℝ => psiN N t⁻¹) = fun t => k (N * t) := by
    funext t
    simp only [hk]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  rw [hfun, mellin_comp_mul_left k s hN, smul_eq_mul]
  congr 1
  rw [mellin]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun w hw => hw.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub ?_]
  · refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    simp only [hk, gTail, smul_eq_mul]
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.1.ne'
    rw [mul_assoc, ← cpow_add _ _ hw0]
    rw [mul_comm]
    congr 2
    simp only [hs, sLine]; push_cast; ring
  · intro w hw
    have hw1 : 1 < w := by
      rcases hw with ⟨h0, h1⟩
      simp only [mem_Ioc, not_and, not_le] at h1
      exact h1 h0
    have hw0 : 0 < w := lt_trans one_pos hw1
    have : N * w⁻¹ ∉ Ioi N := by
      simp only [mem_Ioi, not_lt]
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      nlinarith
    simp only [hk, psiN, indicator_of_notMem this, smul_zero]

/-- The Mellin side, `ξ ↦ |∫_0^1 g(w) w^{sLine ξ − 1} dw|²`, is integrable, with integral
`∫_0^1 |g|² ≤ 1/4`. -/
lemma mellin_side {N σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Integrable (fun ξ : ℝ => ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1)‖ ^ 2) ∧
    ∫ ξ : ℝ, ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1)‖ ^ 2 ≤ 1 / 4 := by
  have hB : ∀ w ∈ Ioc (0 : ℝ) 1, ‖gTail N σ w‖ ≤ 1 / 2 := fun w hw => norm_gTail_le hσ hw
  have hP := integral_norm_sq_mellin (measurable_gTail N σ) hB
  have hgi : IntegrableOn (fun w => ‖gTail N σ w‖ ^ 2) (Ioc (0 : ℝ) 1) := by
    refine Measure.integrableOn_of_bounded (M := 1 / 4) (by simp)
      ((measurable_gTail N σ).norm.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := hB w hw
    nlinarith [norm_nonneg (gTail N σ w)]
  have hle : ∫ w in Ioc (0 : ℝ) 1, ‖gTail N σ w‖ ^ 2 ≤ 1 / 4 := by
    calc ∫ w in Ioc (0 : ℝ) 1, ‖gTail N σ w‖ ^ 2 ≤ ∫ _w in Ioc (0 : ℝ) 1, (1 / 4 : ℝ) := by
          refine setIntegral_mono_on hgi (integrableOn_const (by simp)) measurableSet_Ioc
            fun w hw => ?_
          have := hB w hw
          nlinarith [norm_nonneg (gTail N σ w)]
      _ = 1 / 4 := by simp
  refine ⟨?_, hP ▸ hle⟩
  by_contra hni
  rw [integral_undef hni] at hP
  -- then `∫_0^1 |g|² = 0`, so `g = 0` a.e. on `(0, 1]` and the Mellin side vanishes identically
  have hz : (fun w => ‖gTail N σ w‖ ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w => by positivity) hgi).mp hP
  apply hni
  have h0 : ∀ ξ : ℝ, ∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1) = 0 := by
    intro ξ
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with w hw
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      norm_eq_zero] at hw
    simp [hw]
  simp_rw [h0]
  simp

/-- The tail on `Re s = σ`, as a function of `t`. -/
def tailFn (N σ t : ℝ) : ℂ :=
  ∫ x in Ioi N, ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (((σ : ℂ) + t * I) + 1)

lemma norm_sq_tailFn_eq {σ N : ℝ} (hN : 0 < N) (t : ℝ) :
    ‖tailFn N σ t‖ ^ 2 = N ^ (-(2 * σ)) *
      ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine (t / (2 * π)) - 1)‖ ^ 2 := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have ht : (t : ℂ) = 2 * π * ((t / (2 * π) : ℝ) : ℂ) := by
    push_cast; field_simp
  have hre : ∀ u : ℝ, (-((σ : ℂ) + 2 * π * (u : ℂ) * I)).re = -σ := fun u => by simp
  rw [tailFn, ht, tail_eq hN, norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos hN, hre]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  push_cast; ring

lemma integrable_norm_sq_tailFn {σ : ℝ} (hσ : 1 / 2 ≤ σ) {N : ℝ} (hN : 0 < N) :
    Integrable fun t => ‖tailFn N σ t‖ ^ 2 := by
  obtain ⟨hint, -⟩ := mellin_side (N := N) hσ
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  simp_rw [norm_sq_tailFn_eq hN]
  exact (hint.comp_div hpi).const_mul _

/-- **Mean square of the Euler–Maclaurin remainder.** -/
theorem integral_norm_sq_tail_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) {N : ℝ} (hN : 0 < N) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ t in a..b, ‖tailFn N σ t‖ ^ 2 ≤ π / 2 * N ^ (-(2 * σ)) := by
  obtain ⟨hint, hval⟩ := mellin_side (N := N) hσ
  set M : ℝ → ℝ := fun ξ => ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1)‖ ^ 2
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  simp_rw [norm_sq_tailFn_eq hN]
  have hint' : Integrable fun t : ℝ => N ^ (-(2 * σ)) * M (t / (2 * π)) :=
    (hint.comp_div hpi).const_mul _
  have hnn : ∀ t, 0 ≤ N ^ (-(2 * σ)) * M (t / (2 * π)) := fun t => by positivity
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Ioc a b, N ^ (-(2 * σ)) * M (t / (2 * π))
      ≤ ∫ t, N ^ (-(2 * σ)) * M (t / (2 * π)) :=
        setIntegral_le_integral hint' (Eventually.of_forall hnn)
    _ = N ^ (-(2 * σ)) * (|2 * π| * ∫ ξ, M ξ) := by
        rw [integral_const_mul, Measure.integral_comp_div (fun ξ => M ξ) (2 * π), smul_eq_mul]
    _ ≤ N ^ (-(2 * σ)) * (|2 * π| * (1 / 4)) := by gcongr
    _ = π / 2 * N ^ (-(2 * σ)) := by
        rw [abs_of_pos (by positivity)]; ring

end LeanClassics.Density
end
end

-- ===== LeanClassics.DensityMeanSquare =====
section
/-
# Mean square of `ζ` on `Re s = σ > 1/2`: `∫_1^X |ζ(σ + it)|² dt ≪ X`, uniformly in `σ`

`integral_norm_sq_zeta_le`: for `1/2 < σ₁ ≤ σ₂` there is `C` with
`∫_1^X |ζ(σ + it)|² dt ≤ C X` for all `σ ∈ [σ₁, σ₂]` and `X ≥ 1` (Hardy–Littlewood's upper bound;
the asymptotic `∼ ζ(2σ) X` is not proved here).

Proof. With `N = ⌈X⌉`, PNT+'s Euler–Maclaurin form (`Zeta0EqZeta`, vendored in zeta23) writes
`ζ(s) = ∑_{n<N} (n+1)^{−s} − N^{1−s}/(1 − s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx`.
The Dirichlet polynomial has mean square `≤ X ∑ (n+1)^{−2σ₁} + 52 N` (`DensityMV`,
Montgomery–Vaughan),
`|N^{1−s}/(1 − s)|² ≤ N/t²` integrates to `≤ N`, `|N^{−s}/2|² ≤ 1/4`, and the remainder has mean
square `≤ (σ₂² + X²) (π/2) N^{−2σ} ≤ (π/2)(σ₂² + X)` (`DensityTail`, Plancherel). Then
`|a + b + c + d|² ≤ 4(|a|² + |b|² + |c|² + |d|²)`.
-/

open Complex Real Set MeasureTheory Filter

noncomputable section

namespace LeanClassics.Density

lemma line_ne_one {σ t : ℝ} (ht : t ≠ 0) : (σ : ℂ) + t * I ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ht this

lemma continuousOn_norm_sq_zeta_line (σ : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2) (Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
  have h1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
  have h2 : ContinuousAt riemannZeta ((σ : ℂ) + t * I) :=
    (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
  exact ((ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ : ℂ) + t * I) h2 h1).norm.pow
    2).continuousWithinAt

lemma zeta_split {σ t : ℝ} (hσ : 0 < σ) (ht : t ≠ 0) {N : ℕ} (hN : 0 < N) :
    riemannZeta ((σ : ℂ) + t * I) =
      (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I))
      + (-((N : ℂ) ^ (1 - ((σ : ℂ) + t * I)))) / (1 - ((σ : ℂ) + t * I))
      + (-((N : ℂ) ^ (-((σ : ℂ) + t * I)))) / 2
      + ((σ : ℂ) + t * I) * tailFn N σ t := by
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hre : 0 < s.re := by simpa [hs] using hσ
  have hs0 : s ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [← Zeta0EqZeta hN hre (line_ne_one ht), riemannZeta0, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_cpow hs0, div_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rfl

lemma continuous_dirichlet (σ : ℝ) (N : ℕ) :
    Continuous fun t : ℝ => ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2 := by
  have e : (fun t : ℝ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)) =
      fun t : ℝ => ∑ n ∈ Finset.range N, ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) *
        cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
    funext t
    exact Finset.sum_congr rfl fun n _ => ZetaMeanSquare.term_eq n σ t
  have hc : Continuous fun t : ℝ =>
      ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) := by
    rw [e]; exact continuous_finsetSum _ fun n _ => ZetaMeanSquare.continuous_term _ _
  exact hc.norm.pow 2

end LeanClassics.Density
end
end

-- ===== LeanClassics.ZetaSecondMoment =====
section
/-
# Hardy–Littlewood: `∫₀ᵀ |ζ(1/2 + it)|² dt ∼ T log T`

`integral_norm_sq_zeta_half_sub_le`: there is `C` with
`|∫_1^X |ζ(1/2 + it)|² dt − X log X| ≤ C X √(log X)` for every `X ≥ 3`.

`integral_zero_norm_sq_zeta_half_sub_le`: the same bound for `∫_0^X`.

`integral_norm_sq_zeta_half_isEquivalent`: `∫_0^T |ζ(1/2 + it)|² dt ∼ T log T` as `T → ∞`
(Hardy and Littlewood, 1918; Titchmarsh §7.3).

Only the main term is proved. The error `O(X √(log X))` is weaker than the classical
`T log(T/2π) + (2γ − 1)T + O(T^{1/2} log T)` (Ingham, Titchmarsh §7.4), which is not proved here.

Proof. On `Re s = 1/2`, with `N = ⌈X⌉`, the Euler–Maclaurin split used for `σ > 1/2`
(`Density.zeta_split`) writes `ζ(s) = A(t) + E(t)`, `A(t) = ∑_{n<N} (n+1)^{−s}`. The Montgomery–Vaughan
mean value theorem, now with both signs (`abs_integral_norm_sq_sum_sub_le`), gives
`|∫_1^X |A|² − (X − 1) H_N| ≤ 52 N`, `H_N = ∑_{n<N} 1/(n+1) = log X + O(1)`; so
`∫_1^X |A|² = X log X + O(X)`. The three remaining terms have mean square `O(X)` as in
`Density.integral_norm_sq_zeta_le` (`integral_norm_sq_E_le`). Then
`(1 − η)|a|² − (1 + 1/η)|e|² ≤ |a + e|² ≤ (1 + η)|a|² + (1 + 1/η)|e|²` with `η = 1/√(log X)`.
-/

open Complex Real Set MeasureTheory Filter Asymptotics

noncomputable section

namespace LeanClassics.ZetaSecondMoment

open LeanClassics.Density LeanClassics.ZetaMeanSquare

/-- **Mean value theorem with the Montgomery–Vaughan error, both signs**, on an interval `[a, b]`:
`|∫_a^b |∑ x_r e^{iλ_r t}|² dt − (b − a) ∑ |x_r|²| ≤ 26 ∑ |x_r|²/δ_r`. -/
theorem abs_integral_norm_sq_sum_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    {freq δ : ι → ℝ} (hinj : Function.Injective freq) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) {a b : ℝ} :
    |(∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2) - (b - a) * ∑ r, ‖x r‖ ^ 2| ≤
      26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
  set X := ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2
  have hX : (X : ℂ) = ∑ m, ∑ n, x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [sq_norm_sum']
    rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
      · refine Finset.sum_congr rfl fun n _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · exact (continuous_term _ _).intervalIntegrable _ _
    · exact (continuous_finsetSum _ fun n _ => continuous_term _ _).intervalIntegrable _ _
  set y : ℝ → ι → ℂ := fun u r => x r * cexp ((freq r : ℂ) * u * I) with hy
  set B : ℝ → ℂ := fun u => ∑ r, ∑ s, if r = s then (0 : ℂ) else
    y u r * (starRingEnd ℂ) (y u s) / ((freq r - freq s : ℝ) : ℂ) with hB
  have hyn : ∀ u r, ‖y u r‖ = ‖x r‖ := fun u r => by
    simp only [hy, norm_mul, norm_cexp_mul, mul_one]
  have hBle : ∀ u, ‖B u‖ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r := fun u => by
    have := Zeta23.MV.mvDiag_thirteen ι freq δ (y u) hinj hδ hsep
    simpa [hB, hyn] using this
  have hyy : ∀ u m n, y u m * (starRingEnd ℂ) (y u n) =
      x m * (starRingEnd ℂ) (x n) * cexp (((freq m - freq n : ℝ) : ℂ) * u * I) := by
    intro u m n
    simp only [hy, map_mul]
    rw [← exp_mul_conj]; ring
  have hoff : ∀ m n, m ≠ n → x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) =
      (y b m * (starRingEnd ℂ) (y b n) / ((freq m - freq n : ℝ) : ℂ) -
        y a m * (starRingEnd ℂ) (y a n) / ((freq m - freq n : ℝ) : ℂ)) * (-I) := by
    intro m n hmn
    have hc : ((freq m - freq n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun e => hmn (hinj e)
    have hcI : ((freq m - freq n : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero hc I_ne_zero
    have e : (fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * t * I)) =
        fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * I * t) := by
      funext t; ring_nf
    rw [e, integral_exp_mul_complex hcI, hyy, hyy]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hdiag : ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = ∑ m, ∑ n,
      (if m = n then x m * (starRingEnd ℂ) (x n) *
        ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) else 0) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, sub_self, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, mul_one, Complex.real_smul]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hsplit : (X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = (B b - B a) * (-I) := by
    rw [hX, hdiag, ← Finset.sum_sub_distrib, hB]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · simp
    · rw [sub_zero, hoff m n h]
  have hnorm : ‖(X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ)‖ ≤ 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
    rw [hsplit, norm_mul, norm_neg, Complex.norm_I, mul_one]
    calc ‖B b - B a‖ ≤ ‖B b‖ + ‖B a‖ := norm_sub_le _ _
      _ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r + 13 * ∑ r, ‖x r‖ ^ 2 / δ r := add_le_add (hBle b) (hBle a)
      _ = 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by ring
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- **Mean square of `∑_{n<N} (n + 1)^{−s}` on `Re s = σ ≥ 1/2`, both signs**, on any interval. -/
theorem abs_integral_norm_sq_dirichlet_sub_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (N : ℕ) (a b : ℝ) :
    |(∫ t in a..b, ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2) -
      (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ))| ≤ 52 * N := by
  set x : Fin N → ℂ := fun i => (((((i : ℕ) : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set freq : Fin N → ℝ := fun i => -Real.log (((i : ℕ) : ℝ) + 1)
  set δ : Fin N → ℝ := fun i => 1 / (((i : ℕ) : ℝ) + 2)
  have hinj : Function.Injective freq := by
    intro i j hij
    simp only [freq, neg_inj] at hij
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((i : ℕ) : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((j : ℕ) : ℝ) + 1)) hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  have hδ : ∀ r, 0 < δ r := fun r => by positivity
  have hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s| := fun r s h =>
    log_sep (fun e => h (Fin.ext e))
  have hmv := abs_integral_norm_sq_sum_sub_le x hinj hδ hsep (a := a) (b := b)
  have hfun : ∀ t : ℝ, ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) =
      ∑ r, x r * cexp ((freq r : ℂ) * t * I) := fun t => by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [term_eq]
  have hxn : ∀ r : Fin N, ‖x r‖ ^ 2 = (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) := fun r => by
    simp only [x, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hdiag : ∑ r, ‖x r‖ ^ 2 = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) := by
    simp_rw [hxn]
    exact Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1) ^ (-(2 * σ))) N
  have hoff : ∑ r, ‖x r‖ ^ 2 / δ r ≤ 2 * N := by
    calc ∑ r, ‖x r‖ ^ 2 / δ r ≤ ∑ _r : Fin N, (2 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hxn]
          have hr1 : (1 : ℝ) ≤ ((r : ℕ) : ℝ) + 1 := by
            linarith [(Nat.cast_nonneg (r : ℕ) : (0:ℝ) ≤ _)]
          have hp : (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) ≤ (((r : ℕ) : ℝ) + 1) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
          rw [Real.rpow_neg_one] at hp
          simp only [δ, div_div_eq_mul_div, div_one]
          calc (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) * (((r : ℕ) : ℝ) + 2)
              ≤ (((r : ℕ) : ℝ) + 1)⁻¹ * (((r : ℕ) : ℝ) + 2) := by gcongr
            _ ≤ 2 := by
              rw [inv_mul_le_iff₀ (by linarith)]; linarith
      _ = 2 * N := by simp [mul_comm]
  have hint : ∫ t in a..b, ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2
      = ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 := by
    simp_rw [hfun]
  rw [hint, ← hdiag]
  linarith

/-- On `Re s = 1/2` the diagonal is the harmonic number: `∑_{n<N} (n + 1)^{−1} = H_N`. -/
lemma sum_rpow_half_eq_harmonic (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * (1 / 2 : ℝ))) = (harmonic N : ℝ) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- `|∫_1^X |∑_{n<N} (n+1)^{−1/2−it}|² dt − X log X| ≤ 106 X` for `N = ⌈X⌉`, `X ≥ 1`. -/
theorem abs_integral_dirichlet_half_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |(∫ t in (1 : ℝ)..X,
        ‖∑ n ∈ Finset.range ⌈X⌉₊, 1 / ((n : ℂ) + 1) ^ (((1 / 2 : ℝ) : ℂ) + t * I)‖ ^ 2) -
      X * Real.log X| ≤ 106 * X := by
  set N : ℕ := ⌈X⌉₊ with hNdef
  have hXN : X ≤ N := Nat.le_ceil X
  have hNX : (N : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hX0 : 0 < X := by linarith
  have hmv := abs_integral_norm_sq_dirichlet_sub_le (σ := 1 / 2) le_rfl N 1 X
  rw [sum_rpow_half_eq_harmonic] at hmv
  -- `log X ≤ H_N ≤ log X + 2`
  have hH1 : Real.log X ≤ (harmonic N : ℝ) := by
    have h := log_add_one_le_harmonic N
    have : Real.log X ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hX0 (by push_cast; linarith)
    linarith
  have hH2 : (harmonic N : ℝ) ≤ Real.log X + 2 := by
    have h := harmonic_le_one_add_log N
    have hN2 : (N : ℝ) ≤ 2 * X := by linarith
    have : Real.log N ≤ Real.log X + 1 := by
      calc Real.log N ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hN2
        _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
        _ ≤ Real.log X + 1 := by
          have := Real.log_two_lt_d9; linarith
    linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlogX : Real.log X ≤ X := by
    have := Real.log_le_sub_one_of_pos hX0; linarith
  rw [abs_le] at hmv ⊢
  constructor
  · nlinarith
  · nlinarith

/-- The Euler–Maclaurin remainder on `Re s = 1/2`: `ζ(1/2 + it)` minus the Dirichlet polynomial. -/
def E (X t : ℝ) : ℂ :=
  riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) -
    ∑ n ∈ Finset.range ⌈X⌉₊, 1 / ((n : ℂ) + 1) ^ (((1 / 2 : ℝ) : ℂ) + t * I)

/-- `|a + b + c|² ≤ 3(|a|² + |b|² + |c|²)`. -/
lemma norm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖),
    norm_nonneg a, norm_nonneg b, norm_nonneg c]

/-- **The remainder has mean square `O(X)`**: `∫_1^X |E(X, t)|² dt ≤ 3(3 + π) X` for `X ≥ 1`. -/
theorem integral_norm_sq_E_le {X : ℝ} (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 ≤ 3 * (3 + π) * X := by
  set σ : ℝ := 1 / 2 with hσdef
  have hσ0 : 0 < σ := by norm_num [hσdef]
  have hσh : 1 / 2 ≤ σ := le_rfl
  set N : ℕ := ⌈X⌉₊ with hNdef
  have hXN : X ≤ N := Nat.le_ceil X
  have hNX : (N : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hN1 : (1 : ℝ) ≤ N := le_trans hX hXN
  have hN : 0 < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN1)
  have hNr : (0 : ℝ) < N := by linarith
  -- the pointwise bound on `[1, X]`
  have hpt : ∀ t ∈ Icc (1 : ℝ) X, ‖E X t‖ ^ 2 ≤
      3 * ((N : ℝ) * (t ^ (-2 : ℝ))) + 1 + 3 * (σ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    set s : ℂ := (σ : ℂ) + t * I with hs
    have hsre : s.re = σ := by simp [hs]
    have hEeq : E X t = (-((N : ℂ) ^ (1 - s))) / (1 - s) + (-((N : ℂ) ^ (-s))) / 2 +
        s * tailFn N σ t := by
      rw [E, ← hNdef, zeta_split hσ0 ht0.ne' hN]
      ring
    rw [hEeq]
    refine (norm_add3_sq_le _ _ _).trans ?_
    have hB : ‖(-((N : ℂ) ^ (1 - s))) / (1 - s)‖ ^ 2 ≤ (N : ℝ) * t ^ (-2 : ℝ) := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN]
      have h1s : t ≤ ‖1 - s‖ := by
        have := Complex.abs_im_le_norm (1 - s)
        simp [hs] at this
        rwa [abs_of_pos ht0] at this
      have hre1 : (1 - s).re = 1 - σ := by simp [hs]
      rw [hre1, div_pow, Real.rpow_neg ht0.le, Real.rpow_two]
      have hpow : ((N : ℝ) ^ (1 - σ)) ^ 2 ≤ N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
        calc (N : ℝ) ^ ((1 - σ) * ((2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; norm_num [hσdef])
          _ = N := Real.rpow_one _
      rw [div_eq_mul_inv]
      gcongr
    have hC : ‖(-((N : ℂ) ^ (-s))) / 2‖ ^ 2 ≤ 1 / 4 := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN]
      have : (N : ℝ) ^ (-s).re ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hN1
        simp [hs]; linarith
      have h0 : 0 ≤ (N : ℝ) ^ (-s).re := Real.rpow_nonneg hNr.le _
      rw [show ‖(2 : ℂ)‖ = 2 by simp, div_pow]
      nlinarith
    have hD : ‖s * tailFn N σ t‖ ^ 2 ≤ (σ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      gcongr
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsre]
      simp only [hs, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      have h2 : t * t ≤ X ^ 2 := by nlinarith [ht.2]
      nlinarith
    have hsum := add_le_add (add_le_add hB hC) hD
    nlinarith [hsum]
  -- integrability
  have hiB : IntervalIntegrable (fun t : ℝ => 3 * ((N : ℝ) * (t ^ (-2 : ℝ)))) volume 1 X := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hX]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    exact fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl
      (lt_of_lt_of_le one_pos ht.1).ne')).continuousWithinAt
  have hiD : IntervalIntegrable (fun t => 3 * (σ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2) volume 1 X :=
    ((integrable_norm_sq_tailFn hσh hNr).const_mul _).intervalIntegrable
  have hiE : IntervalIntegrable (fun t : ℝ => ‖E X t‖ ^ 2) volume 1 X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht.1).ne'
    have h1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    have h2 : ContinuousAt riemannZeta ((σ : ℂ) + t * I) :=
      (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
    have hz := ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ : ℂ) + t * I) h2 h1
    have hA : Continuous fun t : ℝ =>
        ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) := by
      have e : (fun t : ℝ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)) =
          fun t : ℝ => ∑ n ∈ Finset.range N, ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) *
            cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
        funext t
        exact Finset.sum_congr rfl fun n _ => ZetaMeanSquare.term_eq n σ t
      rw [e]; exact continuous_finsetSum _ fun n _ => ZetaMeanSquare.continuous_term _ _
    exact ((hz.sub hA.continuousAt).norm.pow 2).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on hX hiE
    ((hiB.add intervalIntegrable_const).add hiD) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add (hiB.add intervalIntegrable_const) hiD,
    intervalIntegral.integral_add hiB intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  have IB : ∫ t in (1 : ℝ)..X, t ^ (-2 : ℝ) ≤ 1 := by
    rw [integral_rpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le hX]; exact fun h => by linarith [h.1]⟩)]
    norm_num
    have : 0 < X ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have ID := integral_norm_sq_tail_le hσh hNr hX
  have hNinv : (N : ℝ) ^ (-(2 * σ)) = (N : ℝ)⁻¹ := by
    rw [show -(2 * σ) = -1 by norm_num [hσdef], Real.rpow_neg_one]
  rw [hNinv] at ID
  have hπ : 0 < π := Real.pi_pos
  have hIDp : 0 ≤ ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hX fun t _ => by positivity
  -- `(σ² + X²)/N ≤ 1/4 + X`
  have hND : (σ ^ 2 + X ^ 2) * (π / 2 * (N : ℝ)⁻¹) ≤ π / 2 * (1 / 4 + X) := by
    have h1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have h2 : X ^ 2 * (N : ℝ)⁻¹ ≤ X := by
      rw [← div_eq_mul_inv, div_le_iff₀ hNr]; nlinarith
    have h0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hs2 : σ ^ 2 = 1 / 4 := by norm_num [hσdef]
    rw [hs2]
    nlinarith
  have hD2 : 3 * (σ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2 ≤
      3 * (π / 2 * (1 / 4 + X)) := by
    calc 3 * (σ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2
        = 3 * ((σ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2) := by ring
      _ ≤ 3 * ((σ ^ 2 + X ^ 2) * (π / 2 * (N : ℝ)⁻¹)) := by gcongr
      _ ≤ 3 * (π / 2 * (1 / 4 + X)) := by gcongr
  simp only [smul_eq_mul, mul_one]
  have h3 : (N : ℝ) * ∫ t in (1 : ℝ)..X, t ^ (-2 : ℝ) ≤ N := mul_le_of_le_one_right hNr.le IB
  have h4 : π / 2 * (1 / 4) ≤ π / 2 * X := by nlinarith
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) le_rfl) hD2) ?_
  nlinarith

/-- `(1 − η)|a|² − (1 + 1/η)|e|² ≤ |a + e|² ≤ (1 + η)|a|² + (1 + 1/η)|e|²` for `η > 0`. -/
lemma norm_add_sq_bounds (a e : ℂ) {η : ℝ} (hη : 0 < η) :
    (1 - η) * ‖a‖ ^ 2 - (1 + 1 / η) * ‖e‖ ^ 2 ≤ ‖a + e‖ ^ 2 ∧
      ‖a + e‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖e‖ ^ 2 := by
  -- `2uv ≤ ηu² + v²/η`
  have key : ∀ u v : ℝ, 2 * u * v ≤ η * u ^ 2 + 1 / η * v ^ 2 := fun u v => by
    have h := sq_nonneg (η * u - v)
    have : η * u ^ 2 + 1 / η * v ^ 2 - 2 * u * v = (η * u - v) ^ 2 / η := by
      field_simp; ring
    have : 0 ≤ (η * u - v) ^ 2 / η := div_nonneg h hη.le
    linarith
  set u := ‖a‖; set v := ‖e‖; set w := ‖a + e‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have h1 : w ≤ u + v := norm_add_le a e
  have h2 : u ≤ w + v := by
    have := norm_sub_le (a + e) e
    simp only [add_sub_cancel_right] at this
    exact this
  have hiη : 0 < 1 / η := by positivity
  constructor
  · -- `u² ≤ (1 + η) w² + (1 + 1/η) v²`, and `1/(1 + η) ≥ 1 − η`
    have hk := key w v
    have hu2 : u ^ 2 ≤ (1 + η) * w ^ 2 + (1 + 1 / η) * v ^ 2 := by nlinarith
    have hηu : 0 ≤ η ^ 2 * u ^ 2 := by positivity
    have hηv : 0 ≤ η * (1 + 1 / η) * v ^ 2 := by positivity
    nlinarith
  · have hk := key u v
    have : w ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ hw h1 2
    nlinarith

/-- **Hardy–Littlewood's second moment**, with error `O(X √(log X))`: there is `C` with
`|∫_1^X |ζ(1/2 + it)|² dt − X log X| ≤ C X √(log X)` for every `X ≥ 3`. -/
theorem integral_norm_sq_zeta_half_sub_le :
    ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
      |(∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| ≤
        C * X * Real.sqrt (Real.log X) := by
  set K : ℝ := 3 * (3 + π) with hK
  refine ⟨213 + 2 * K, fun X hX3 => ?_⟩
  have hX : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  set q := Real.sqrt L with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hL1
  have hqq : q * q = L := Real.mul_self_sqrt (by linarith)
  set η := 1 / q with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by linarith)]; exact hq1
  have hiη : 1 / η = q := by rw [hη, one_div_one_div]
  have hηL : η * L = q := by rw [hη, ← hqq]; field_simp
  set A : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.range ⌈X⌉₊, 1 / ((n : ℂ) + 1) ^ (((1 / 2 : ℝ) : ℂ) + t * I) with hA
  have hcast : ∀ t : ℝ, (1 / 2 : ℂ) + t * I = ((1 / 2 : ℝ) : ℂ) + t * I := fun t => by
    push_cast; ring
  have hsplit : ∀ t : ℝ, riemannZeta (1 / 2 + t * I) = A t + E X t := fun t => by
    rw [E, hcast]; ring
  -- integrability
  have hcA : Continuous fun t : ℝ => ‖A t‖ ^ 2 := continuous_dirichlet (1 / 2) _
  have hiA : IntervalIntegrable (fun t : ℝ => ‖A t‖ ^ 2) volume 1 X := hcA.intervalIntegrable _ _
  have hiZ : IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) volume 1 X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    have := continuousOn_norm_sq_zeta_line (1 / 2) (a := 1) (b := X) one_pos
    refine this.congr fun t _ => ?_
    simp only [hcast]
  have hiE : IntervalIntegrable (fun t : ℝ => ‖E X t‖ ^ 2) volume 1 X := by
    have : (fun t : ℝ => ‖E X t‖ ^ 2) =
        fun t : ℝ => ‖riemannZeta (1 / 2 + t * I) - A t‖ ^ 2 := by
      funext t; rw [hsplit]; ring_nf
    rw [this]
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht.1).ne'
    have h1 : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + t * I) t := by fun_prop
    have h2 : ContinuousAt riemannZeta ((1 / 2 : ℂ) + t * I) := by
      rw [hcast]; exact (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
    have hz := ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 : ℂ) + t * I) h2 h1
    have hAc : Continuous A := by
      have e : A = fun t : ℝ => ∑ n ∈ Finset.range ⌈X⌉₊,
          (((((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I)) := by
        funext t
        exact Finset.sum_congr rfl fun n _ => ZetaMeanSquare.term_eq n (1 / 2) t
      rw [e]; exact continuous_finsetSum _ fun n _ => ZetaMeanSquare.continuous_term _ _
    exact ((hz.sub hAc.continuousAt).norm.pow 2).continuousWithinAt
  -- the two pointwise bounds, integrated
  have hup : ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 ≤
      (1 + η) * (∫ t in (1 : ℝ)..X, ‖A t‖ ^ 2) + (1 + 1 / η) * ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hiA.const_mul _) (hiE.const_mul _)]
    refine intervalIntegral.integral_mono_on hX hiZ ((hiA.const_mul _).add (hiE.const_mul _))
      fun t _ => ?_
    rw [hsplit]; exact (norm_add_sq_bounds (A t) (E X t) hη0).2
  have hlo : (1 - η) * (∫ t in (1 : ℝ)..X, ‖A t‖ ^ 2) -
      (1 + 1 / η) * (∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2) ≤
      ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hiA.const_mul _) (hiE.const_mul _)]
    refine intervalIntegral.integral_mono_on hX ((hiA.const_mul _).sub (hiE.const_mul _)) hiZ
      fun t _ => ?_
    rw [hsplit]; exact (norm_add_sq_bounds (A t) (E X t) hη0).1
  have hIA := abs_integral_dirichlet_half_sub_le hX
  have hIE := integral_norm_sq_E_le hX
  have hIE0 : 0 ≤ ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hX fun t _ => by positivity
  rw [← hL, ← hK] at *
  rw [hiη] at hup hlo
  set IA := ∫ t in (1 : ℝ)..X, ‖A t‖ ^ 2
  set IE := ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2
  set I := ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2
  rw [abs_le] at hIA ⊢
  have hK0 : 0 < K := by rw [hK]; have := Real.pi_pos; positivity
  -- `η · IA ≤ η (X L + 106 X) ≤ X q + 106 X`
  have hηIA : η * IA ≤ X * q + 106 * X := by
    have : η * IA ≤ η * (X * L + 106 * X) := by
      apply mul_le_mul_of_nonneg_left _ hη0.le; linarith [hIA.2]
    have h2 : η * (X * L + 106 * X) = X * (η * L) + η * (106 * X) := by ring
    rw [hηL] at h2
    have h3 : η * (106 * X) ≤ 106 * X := by nlinarith
    linarith
  have hηIA' : -(X * q + 106 * X) ≤ η * IA := by
    have : -(106 * X) ≤ η * IA := by
      have hIA0 : -(106 * X) ≤ IA := by
        have : 0 ≤ X * L := by positivity
        linarith [hIA.1]
      rcases le_or_gt 0 IA with h | h
      · have : 0 ≤ η * IA := mul_nonneg hη0.le h
        linarith
      · nlinarith
    have : 0 ≤ X * q := by positivity
    linarith
  have hEq : (1 + q) * IE ≤ (1 + q) * (K * X) := by
    apply mul_le_mul_of_nonneg_left hIE; linarith
  have hXq : X ≤ X * q := by nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- `t ↦ |ζ(1/2 + it)|²` is integrable on every interval (`1/2 + it ≠ 1`). -/
lemma intervalIntegrable_norm_sq_zeta_half (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) volume a b := by
  refine Continuous.intervalIntegrable ?_ _ _
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hne : (1 / 2 : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h1 : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + t * I) t := by fun_prop
  have h2 : ContinuousAt riemannZeta ((1 / 2 : ℂ) + t * I) :=
    (differentiableAt_riemannZeta hne).continuousAt
  exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 : ℂ) + t * I) h2 h1).norm.pow 2

/-- **Hardy–Littlewood's second moment from `0`**: there is `C` with
`|∫_0^X |ζ(1/2 + it)|² dt − X log X| ≤ C X √(log X)` for every `X ≥ 3`. -/
theorem integral_zero_norm_sq_zeta_half_sub_le :
    ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
      |(∫ t in (0 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| ≤
        C * X * Real.sqrt (Real.log X) := by
  obtain ⟨C, hC⟩ := integral_norm_sq_zeta_half_sub_le
  set c₀ := ∫ t in (0 : ℝ)..1, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2
  refine ⟨C + |c₀|, fun X hX3 => ?_⟩
  have hX0 : 0 < X := by linarith
  have hsplit : ∫ t in (0 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 =
      c₀ + ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_norm_sq_zeta_half 0 1)
      (intervalIntegrable_norm_sq_zeta_half 1 X)).symm
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hq1 : 1 ≤ Real.sqrt (Real.log X) := Real.one_le_sqrt.mpr hL1
  have h1 : 1 ≤ X * Real.sqrt (Real.log X) := by nlinarith
  have hc : |c₀| ≤ |c₀| * X * Real.sqrt (Real.log X) := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg c₀)
    linarith [show |c₀| * X * Real.sqrt (Real.log X) = |c₀| * (X * Real.sqrt (Real.log X)) by ring]
  rw [hsplit]
  calc |c₀ + (∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X|
      = |c₀ + ((∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X)| := by
        rw [add_sub_assoc]
    _ ≤ |c₀| + |(∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| :=
        abs_add_le _ _
    _ ≤ |c₀| * X * Real.sqrt (Real.log X) + C * X * Real.sqrt (Real.log X) :=
        add_le_add hc (hC X hX3)
    _ = (C + |c₀|) * X * Real.sqrt (Real.log X) := by ring

/-- **Hardy–Littlewood (1918): `∫_0^T |ζ(1/2 + it)|² dt ∼ T log T`.** -/
theorem integral_norm_sq_zeta_half_isEquivalent :
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) ~[atTop]
      fun T : ℝ => T * Real.log T := by
  obtain ⟨C, hC⟩ := integral_zero_norm_sq_zeta_half_sub_le
  refine IsLittleO.isEquivalent ?_
  refine isLittleO_iff.mpr fun c hc => ?_
  set M : ℝ := (|C| / c + 1) ^ 2
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop M] with X hX3 hXM
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log X
  set q := Real.sqrt L
  have hqq : q * q = L := Real.mul_self_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqM : |C| / c + 1 ≤ q := by
    rw [show q = Real.sqrt L from rfl]
    calc |C| / c + 1 = Real.sqrt ((|C| / c + 1) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hXM
  have hCq : |C| ≤ c * q := by
    have : |C| / c ≤ q := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hb := hC X hX3
  have hgL : 0 ≤ X * L := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgL]
  simp only [Pi.sub_apply]
  calc |(∫ t in (0 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * L|
      ≤ C * X * q := hb
    _ ≤ |C| * X * q := by
        have : C ≤ |C| := le_abs_self C
        have : 0 ≤ X * q := by positivity
        nlinarith
    _ ≤ (c * q) * X * q := by
        have : 0 ≤ X * q := by positivity
        nlinarith
    _ = c * (X * L) := by rw [← hqq]; ring

end LeanClassics.ZetaSecondMoment
end
end

-- ===== ZetaMomentsFC.Main =====
/-
Hardy-Littlewood (1918) in formal-conjectures' wording (from ZetaMomentsFC/Main.lean).
`(1/T) ∫_0^T |ζ(1/2 + it)|² dt ∼ log T` as `T → ∞`: multiply
`LeanClassics.ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent` (`∫_0^T |ζ(1/2 + it)|² dt ∼ T log T`)
by `1/T`. The definition `moment` is the one imported from formal-conjectures.
-/
section
open Complex Filter Real
open scoped Asymptotics Nat
open RiemannZetaMoments

namespace OMAPort_ZetaMoments

/-- `moment 1 T` is `1/T` times lean_classics' integral (same integrand up to `I * t = t * I`). -/
lemma moment_one_eq (T : ℝ) :
    moment 1 T = 1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 := by
  simp only [moment, mul_one]
  congr 2
  funext t
  rw [mul_comm I]

end OMAPort_ZetaMoments

/-- Hardy and Littlewood: `moment 1 T ∼ log T` (original theorem `RiemannZetaMoments.moment_isEquiv₁`). -/
theorem OMA.hardyLittlewood : Asymptotics.IsEquivalent Filter.atTop (RiemannZetaMoments.moment 1) Real.log := by
  have h := (Asymptotics.IsEquivalent.refl (u := fun T : ℝ => 1 / T) (l := atTop)).mul
    LeanClassics.ZetaSecondMoment.integral_norm_sq_zeta_half_isEquivalent
  have hl : (fun T : ℝ => 1 / T) * (fun T : ℝ => T * Real.log T) =ᶠ[atTop] fun T ↦ T.log := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [Pi.mul_apply]
    field_simp
  have hm : (fun T : ℝ => 1 / T) * (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) =
      moment 1 := by
    funext T
    rw [OMAPort_ZetaMoments.moment_one_eq]
    rfl
  rw [← hm]
  exact h.congr_right hl

end

end SecondMoment

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/reductions/RiemannZetaMoments.moment_isEquiv-83.R1.lean
-- @tkaiman
section FourthMomentReduction

/-
# Reduction of `RiemannZetaMoments.moment_isEquiv₂`

Following A. E. Ingham (*Mean-value theorems in the theory of the Riemann zeta-function*,
Proc. London Math. Soc. 27 (1926), 273–300), we reduce the fourth-moment asymptotic
$$\frac{1}{T}\int_0^T \left|\zeta\!\left(\tfrac12 + it\right)\right|^4 dt \sim \frac{1}{2\pi^2}(\log T)^4$$
to three independent classical analytic number theory pillars for the balanced approximate
functional equation of $\zeta(s)^2$:
1. `H1`: **Approximate functional equation $L^2$-error for $\zeta^2$**: the balanced Dirichlet
   polynomial model `M t = D t + χ₂ t * star (D t)` (with divisor coefficients `σ 0 n`, cutoff
   `⌊t / (2 * π)⌋₊`, and functional-equation phase `χ₂ t = (Gammaℝ (1/2 - I*t) / Gammaℝ (1/2 + I*t))²`)
   approximates `ζ(1/2 + I * t)²` with integrated squared error `o(T (log T)⁴)` (and `‖M ·‖²`,
   `‖ζ² - M‖²` interval-integrable on `[0, T]`).
2. `H2`: **Off-diagonal and oscillatory cross-term cancellation**: the integrated squared norm of
   `M t` matches twice the moving-cutoff divisor-squared diagonal sum up to `o(T (log T)⁴)`.
3. `H3`: **Divisor-squared harmonic sum asymptotic (Ramanujan–Wilson–Ingham)**:
   $$\sum_{1 \le n \le X} \frac{d(n)^2}{n} \sim \frac{1}{4\pi^2} (\log X)^4 \qquad (X \to \infty).$$

Inside `main`, we prove from scratch:
- Continuity and `IntervalIntegrable` of `‖ζ(1/2 + I * t)‖⁴` on `[0, T]`.
- Pointwise AM-GM norm-square perturbation `|‖a‖² - ‖b‖²| ≤ ε * ‖b‖² + (1 + ε⁻¹) * ‖a - b‖²` for
  every `ε > 0`, lifting `H1` (`L²` error `o(T log⁴ T)`) to
  `(∫₀ᵀ ‖ζ(1/2 + I*t)‖⁴ - ∫₀ᵀ ‖M t‖²) = o(T (log T)⁴)`.
- Monotonicity and interval-integrability of `S(X) = ∑_{1 ≤ n ≤ ⌊X⌋₊} d(n)² / n`, and the
  upper/lower `[δ T, T]` monotonicity sandwich lifting `H3` to
  `∫₀ᵀ S(t / (2 * π)) dt ~ (1 / (4 * π²)) * T * (log T)⁴`.
- Assembly with `H2` and division by `T` to obtain `moment 2 ~[atTop] fun T ↦ (1 / (2 * π²)) * T.log ^ 4`.

Thanks to @MechaNuggan for the balanced `ζ²` approximate functional equation model and
divisor-squared diagonal reduction analysis.
Credit: @tkaiman
-/

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1

open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction
open scoped BigOperators Topology

private noncomputable def divSqDiag (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ)

private noncomputable def zetaSqDirPoly (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,
    ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))

private noncomputable def zetaSqModel (t : ℝ) : ℂ :=
  zetaSqDirPoly t +
    (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
      Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2 * star (zetaSqDirPoly t)

private lemma divSqDiag_nonneg (X : ℝ) : 0 ≤ divSqDiag X :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma divSqDiag_mono : Monotone divSqDiag := by
  intro x y hxy
  unfold divSqDiag
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  intro n hn
  rw [Finset.mem_Icc] at hn ⊢
  exact ⟨hn.1, hn.2.trans (Nat.floor_mono hxy)⟩

private lemma abs_norm_sq_sub_le (a b : ℂ) {ε : ℝ} (hε : 0 < ε) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ε * ‖b‖ ^ 2 + (1 + ε⁻¹) * ‖a - b‖ ^ 2 := by
  have h1 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h2 : ‖a‖ + ‖b‖ ≤ 2 * ‖b‖ + ‖a - b‖ := by
    have : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := le_trans (le_abs_self _) h1
    linarith
  have hprod : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (2 * ‖b‖ + ‖a - b‖) := by
    have hfac : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    exact mul_le_mul h1 h2 (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg (a - b))
  have hamgm : 2 * ‖a - b‖ * ‖b‖ ≤ ε * ‖b‖ ^ 2 + ε⁻¹ * ‖a - b‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt ε * ‖b‖ - (Real.sqrt ε)⁻¹ * ‖a - b‖) ^ 2 := sq_nonneg _
    have hεsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hexp : (Real.sqrt ε * ‖b‖ - (Real.sqrt ε)⁻¹ * ‖a - b‖) ^ 2 =
        ε * ‖b‖ ^ 2 + ε⁻¹ * ‖a - b‖ ^ 2 - 2 * ‖a - b‖ * ‖b‖ := by
      calc (Real.sqrt ε * ‖b‖ - (Real.sqrt ε)⁻¹ * ‖a - b‖) ^ 2
          = Real.sqrt ε ^ 2 * ‖b‖ ^ 2 + (Real.sqrt ε)⁻¹ ^ 2 * ‖a - b‖ ^ 2 -
              2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * ‖a - b‖ * ‖b‖ := by ring
        _ = ε * ‖b‖ ^ 2 + ε⁻¹ * ‖a - b‖ ^ 2 - 2 * ‖a - b‖ * ‖b‖ := by
              rw [inv_pow, hεsq, mul_inv_cancel₀ hne]; ring
    linarith
  nlinarith

private lemma log_div_const_tendsto_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => (Real.log (c * T) / Real.log T) ^ 4) atTop (𝓝 1) := by
  have h0 : Tendsto (fun T : ℝ => Real.log c / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h1 : Tendsto (fun T : ℝ => 1 + Real.log c / Real.log T) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h0
  rw [add_zero] at h1
  have hev : (fun T : ℝ => Real.log (c * T) / Real.log T) =ᶠ[atTop]
      (fun T : ℝ => 1 + Real.log c / Real.log T) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := by linarith
    have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
    rw [Real.log_mul hc.ne' hTpos.ne', add_div, div_self hlog]
    ring
  have hbase : Tendsto (fun T : ℝ => Real.log (c * T) / Real.log T) atTop (𝓝 1) :=
    h1.congr' hev.symm
  simpa using hbase.pow 4

private lemma integral_divSqDiag_isEquiv
    (hdiag : divSqDiag ~[atTop] fun X : ℝ => (1 / (4 * Real.pi ^ 2)) * Real.log X ^ 4) :
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) ~[atTop]
      fun T : ℝ => (1 / (4 * Real.pi ^ 2)) * (T * Real.log T ^ 4) := by
  set c0 : ℝ := 1 / (4 * Real.pi ^ 2)
  have hc0 : 0 < c0 := by positivity
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  swap
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have : 0 < Real.log T := Real.log_pos hT
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose δ ∈ (0, 1) and η > 0 small enough that upper and lower bounds lie within ε of 1
  let δ : ℝ := min (1 / 2) (ε / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδle : δ ≤ ε / 4 := min_le_right _ _
  have hratio : Tendsto (fun X : ℝ => divSqDiag X / (c0 * Real.log X ^ 4)) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp hdiag
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have : 0 < Real.log X := Real.log_pos hX
    positivity
  have hscale_hi : Tendsto (fun T : ℝ => T / (2 * Real.pi)) atTop atTop :=
    Filter.Tendsto.atTop_div_const h2pi tendsto_id
  have hscale_lo : Tendsto (fun T : ℝ => (δ / (2 * Real.pi)) * T) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hhi_lim : Tendsto (fun T : ℝ => divSqDiag (T / (2 * Real.pi)) / (c0 * Real.log T ^ 4))
      atTop (𝓝 1) := by
    have hcomp := (hratio.comp hscale_hi).mul (log_div_const_tendsto_one (c := (2 * Real.pi)⁻¹) (by positivity))
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (4 * Real.pi))] with T hT
    have hT2 : 2 < T := lt_of_le_of_lt (le_max_left _ _) hT
    have hT4 : 4 * Real.pi < T := lt_of_le_of_lt (le_max_right _ _) hT
    have hlogT : Real.log T ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogT2 : Real.log (T / (2 * Real.pi)) ≠ 0 :=
      (Real.log_pos (by rw [one_lt_div h2pi]; linarith)).ne'
    have hmul : (2 * Real.pi)⁻¹ * T = T / (2 * Real.pi) := by ring
    dsimp [Function.comp_def]
    rw [hmul, div_pow]
    field_simp [hc0.ne', hlogT, hlogT2]
  have hlo_lim : Tendsto (fun T : ℝ => (1 - δ) * (divSqDiag ((δ / (2 * Real.pi)) * T) / (c0 * Real.log T ^ 4)))
      atTop (𝓝 (1 - δ)) := by
    have hcomp := (hratio.comp hscale_lo).mul (log_div_const_tendsto_one (c := δ / (2 * Real.pi)) (by positivity))
    rw [mul_one] at hcomp
    have hcomp' := hcomp.const_mul (1 - δ)
    rw [mul_one] at hcomp'
    refine hcomp'.congr' ?_
    filter_upwards [eventually_gt_atTop (max 2 (4 * Real.pi / δ))] with T hT
    have hT2 : 2 < T := lt_of_le_of_lt (le_max_left _ _) hT
    have hT4 : 4 * Real.pi / δ < T := lt_of_le_of_lt (le_max_right _ _) hT
    have hlogT : Real.log T ≠ 0 := (Real.log_pos (by linarith)).ne'
    have harg1 : 1 < (δ / (2 * Real.pi)) * T := by
      have h1 : 4 * Real.pi < T * δ := (div_lt_iff₀ hδpos).mp hT4
      have : 2 * Real.pi < δ * T := by linarith
      calc (1 : ℝ) = (2 * Real.pi) / (2 * Real.pi) := (div_self h2pi.ne').symm
        _ < (δ * T) / (2 * Real.pi) := div_lt_div_of_pos_right this h2pi
        _ = (δ / (2 * Real.pi)) * T := by ring
    have hlogArg : Real.log ((δ / (2 * Real.pi)) * T) ≠ 0 := (Real.log_pos harg1).ne'
    dsimp [Function.comp_def]
    set L₁ := Real.log ((δ / (2 * Real.pi)) * T)
    set L₂ := Real.log T
    set D₁ := divSqDiag ((δ / (2 * Real.pi)) * T)
    rw [div_pow]
    field_simp [hc0.ne', hlogT, hlogArg]
  have hev_hi : ∀ᶠ T : ℝ in atTop,
      divSqDiag (T / (2 * Real.pi)) / (c0 * Real.log T ^ 4) < 1 + ε :=
    hhi_lim.eventually (Iio_mem_nhds (by linarith))
  have hev_lo : ∀ᶠ T : ℝ in atTop,
      1 - ε < (1 - δ) * (divSqDiag ((δ / (2 * Real.pi)) * T) / (c0 * Real.log T ^ 4)) :=
    hlo_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev := (hev_hi.and hev_lo).and (eventually_gt_atTop (2 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨⟨hhi, hlo⟩, hT2⟩ := hT₀ T hT
  have hTpos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hden_pos : 0 < c0 * (T * Real.log T ^ 4) := by positivity
  have hf_mono : Monotone (fun t : ℝ => divSqDiag (t / (2 * Real.pi))) := fun a b hab =>
    divSqDiag_mono (div_le_div_of_nonneg_right hab h2pi.le)
  have hint_full : IntervalIntegrable (fun t : ℝ => divSqDiag (t / (2 * Real.pi))) volume 0 T :=
    hf_mono.intervalIntegrable
  have hint_left : IntervalIntegrable (fun t : ℝ => divSqDiag (t / (2 * Real.pi))) volume 0 (δ * T) :=
    hf_mono.intervalIntegrable
  have hint_right : IntervalIntegrable (fun t : ℝ => divSqDiag (t / (2 * Real.pi))) volume (δ * T) T :=
    hf_mono.intervalIntegrable
  have hupper_int : ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi)) ≤
      T * divSqDiag (T / (2 * Real.pi)) := by
    calc ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))
        ≤ ∫ _t in (0 : ℝ)..T, divSqDiag (T / (2 * Real.pi)) :=
          intervalIntegral.integral_mono_on hTpos.le hint_full intervalIntegrable_const
            fun t ht => hf_mono ht.2
      _ = T * divSqDiag (T / (2 * Real.pi)) := by simp
  have hlower_int : (1 - δ) * T * divSqDiag ((δ / (2 * Real.pi)) * T) ≤
      ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi)) := by
    have hsplit : (∫ t in (0 : ℝ)..(δ * T), divSqDiag (t / (2 * Real.pi))) +
        (∫ t in (δ * T)..T, divSqDiag (t / (2 * Real.pi))) =
        ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi)) :=
      intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
    have hleft_nn : 0 ≤ ∫ t in (0 : ℝ)..(δ * T), divSqDiag (t / (2 * Real.pi)) :=
      intervalIntegral.integral_nonneg (by positivity) fun t _ => divSqDiag_nonneg _
    have hδT_le : δ * T ≤ T := by nlinarith
    have hright_ge : (1 - δ) * T * divSqDiag ((δ / (2 * Real.pi)) * T) ≤
        ∫ t in (δ * T)..T, divSqDiag (t / (2 * Real.pi)) := by
      have hconst : ∫ _t in (δ * T)..T, divSqDiag ((δ / (2 * Real.pi)) * T) =
          (1 - δ) * T * divSqDiag ((δ / (2 * Real.pi)) * T) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hδT_le intervalIntegrable_const hint_right
        fun t ht => ?_
      have harg : (δ / (2 * Real.pi)) * T = (δ * T) / (2 * Real.pi) := by ring
      rw [harg]
      exact hf_mono ht.1
    linarith
  have hupper_ratio : (∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) / (c0 * (T * Real.log T ^ 4)) < 1 + ε := by
    have h1 : (∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) / (c0 * (T * Real.log T ^ 4)) ≤
        (T * divSqDiag (T / (2 * Real.pi))) / (c0 * (T * Real.log T ^ 4)) :=
      div_le_div_of_nonneg_right hupper_int hden_pos.le
    have h2 : (T * divSqDiag (T / (2 * Real.pi))) / (c0 * (T * Real.log T ^ 4)) =
        divSqDiag (T / (2 * Real.pi)) / (c0 * Real.log T ^ 4) := by
      field_simp [hTpos.ne', hc0.ne', hlog_pos.ne']
    linarith
  have hlower_ratio : 1 - ε <
      (∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) / (c0 * (T * Real.log T ^ 4)) := by
    have h1 : ((1 - δ) * T * divSqDiag ((δ / (2 * Real.pi)) * T)) / (c0 * (T * Real.log T ^ 4)) ≤
        (∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) / (c0 * (T * Real.log T ^ 4)) :=
      div_le_div_of_nonneg_right hlower_int hden_pos.le
    have h2 : ((1 - δ) * T * divSqDiag ((δ / (2 * Real.pi)) * T)) / (c0 * (T * Real.log T ^ 4)) =
        (1 - δ) * (divSqDiag ((δ / (2 * Real.pi)) * T) / (c0 * Real.log T ^ 4)) := by
      field_simp [hTpos.ne', hc0.ne', hlog_pos.ne']
    linarith
  rw [Real.dist_eq, abs_lt]
  dsimp only [Pi.div_apply]
  exact ⟨by linarith, by linarith⟩

-- ### Hypotheses and main reduction theorem

/-- **Approximate functional equation $L^2$-error for $\zeta(1/2 + it)^2$** (Ingham 1926):
with the balanced Dirichlet polynomial `D(t) = ∑_{1 ≤ n ≤ ⌊t/(2π)⌋₊} d(n) n^{-1/2 - it}` and
functional-equation phase `χ₂(t) = (Γℝ(1/2 - it) / Γℝ(1/2 + it))²`, the model
`M(t) = D(t) + χ₂(t) * star (D(t))` satisfies `∫₀ᵀ ‖ζ(1/2 + it)² - M(t)‖² dt = o(T (log T)⁴)`
(with `‖M(·)‖²` and `‖ζ(1/2 + i·)² - M(·)‖²` interval-integrable on `[0, T]`). -/
def H1 : Prop :=
  let D : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
  let M : ℝ → ℂ := fun t =>
    D t + (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
      Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2 * star (D t)
  (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t : ℝ => ‖M t‖ ^ 2) volume 0 T) ∧
  (∀ T : ℝ, 0 ≤ T →
    IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ^ 2)
      volume 0 T) ∧
  (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ^ 2)
    =o[atTop] fun T : ℝ => T * Real.log T ^ 4

/-- **Off-diagonal and oscillatory cross-term cancellation for the balanced $\zeta^2$ model**
(Ingham 1926): the integrated squared norm of the balanced model `M(t) = D(t) + χ₂(t) * star (D(t))`
agrees with twice the integrated moving-cutoff diagonal sum
`2 ∫₀ᵀ ∑_{1 ≤ n ≤ ⌊t/(2π)⌋₊} d(n)² / n dt` up to `o(T (log T)⁴)`. -/
def H2 : Prop :=
  let D : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))
  let M : ℝ → ℂ := fun t =>
    D t + (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
      Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2 * star (D t)
  (fun T : ℝ =>
    (∫ t in (0 : ℝ)..T, ‖M t‖ ^ 2) -
    2 * ∫ t in (0 : ℝ)..T,
      ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ))
    =o[atTop] fun T : ℝ => T * Real.log T ^ 4

/-- **Divisor-squared harmonic sum asymptotic** (Ramanujan–Wilson–Ingham):
`∑_{1 ≤ n ≤ ⌊X⌋₊} d(n)² / n ~ (1 / (4 * π²)) * (log X)⁴` as `X → ∞`. -/
def H3 : Prop :=
  (fun X : ℝ => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ))
    ~[atTop] fun X : ℝ => (1 / (4 * Real.pi ^ 2)) * Real.log X ^ 4

theorem main : H1 → H2 → H3 →
    Asymptotics.IsEquivalent Filter.atTop (RiemannZetaMoments.moment 2)
      (fun T : ℝ => 1 / (2 * Real.pi ^ 2) * Real.log T ^ 4) := by
  intro ⟨hM_int, herr_int, herr_o⟩ h2 h3
  set mainTerm : ℝ → ℝ := fun T => (1 / (2 * Real.pi ^ 2)) * (T * Real.log T ^ 4)
  have hdiag_int : (fun T : ℝ => ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) ~[atTop]
      fun T : ℝ => (1 / (4 * Real.pi ^ 2)) * (T * Real.log T ^ 4) :=
    integral_divSqDiag_isEquiv h3
  have h2diag : (fun T : ℝ => 2 * ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) ~[atTop]
      mainTerm := by
    have h := (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ => (2 : ℝ))).mul hdiag_int
    refine (h.congr_left (Filter.Eventually.of_forall fun _ => rfl)).congr_right
      (Filter.Eventually.of_forall fun T => ?_)
    dsimp [mainTerm]; ring
  have h2_main : (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2) -
      2 * ∫ t in (0 : ℝ)..T, divSqDiag (t / (2 * Real.pi))) =o[atTop] mainTerm := by
    have hconst : (fun T : ℝ => T * Real.log T ^ 4) =O[atTop] mainTerm := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2 * Real.pi ^ 2, Filter.Eventually.of_forall fun T => ?_⟩
      dsimp [mainTerm]
      rw [abs_mul (1 / (2 * Real.pi ^ 2)),
        abs_of_pos (show (0 : ℝ) < 1 / (2 * Real.pi ^ 2) by positivity)]
      field_simp [show (Real.pi : ℝ) ≠ 0 by exact Real.pi_ne_zero]
      exact le_rfl
    exact h2.trans_isBigO hconst
  have hM_equiv : (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2) ~[atTop] mainTerm := by
    rw [Asymptotics.IsEquivalent] at h2diag ⊢
    have hadd := h2_main.add h2diag
    refine hadd.congr_left fun T => ?_
    dsimp only [Pi.sub_apply]
    ring
  have hzeta_cont : Continuous (fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4) := by
    have hdiff : Differentiable ℝ (fun t : ℝ => riemannZeta (1 / 2 + Complex.I * (t : ℂ))) := by
      intro t
      have hne : (1 / 2 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp at hre
      have hz := (differentiableAt_riemannZeta hne).restrictScalars ℝ
      have hlin : DifferentiableAt ℝ (fun u : ℝ => (1 / 2 : ℂ) + Complex.I * (u : ℂ)) t := by
        fun_prop
      exact hz.comp t hlin
    exact (hdiff.continuous.norm).pow 4
  have hzeta_sub_M : (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4) -
      (∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2)) =o[atTop] mainTerm := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hM_O : (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2) =O[atTop] mainTerm :=
      hM_equiv.isBigO
    rw [Asymptotics.isBigO_iff] at hM_O
    obtain ⟨C, hC_ev⟩ := hM_O
    have hC1 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let ε : ℝ := c / (2 * max C 1)
    have hε : 0 < ε := by positivity
    have herr_main : (fun T : ℝ => ∫ t in (0 : ℝ)..T,
        ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2) =o[atTop] mainTerm := by
      have hconst : (fun T : ℝ => T * Real.log T ^ 4) =O[atTop] mainTerm := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨2 * Real.pi ^ 2, Filter.Eventually.of_forall fun T => ?_⟩
        dsimp [mainTerm]
        rw [abs_mul (1 / (2 * Real.pi ^ 2)),
          abs_of_pos (show (0 : ℝ) < 1 / (2 * Real.pi ^ 2) by positivity)]
        field_simp [show (Real.pi : ℝ) ≠ 0 by exact Real.pi_ne_zero]
        exact le_rfl
      exact herr_o.trans_isBigO hconst
    have herr_small := (Asymptotics.isLittleO_iff.mp herr_main) (show 0 < c / (2 * (1 + ε⁻¹)) by positivity)
    filter_upwards [hC_ev, herr_small, eventually_gt_atTop (1 : ℝ)] with T hCT herrT hT1
    have hT0 : 0 ≤ T := by linarith
    have hmain_pos : 0 < mainTerm T := by
      dsimp [mainTerm]
      have : 0 < Real.log T := Real.log_pos hT1
      positivity
    have hint_z : IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4)
        volume 0 T := hzeta_cont.intervalIntegrable 0 T
    have hint_M : IntervalIntegrable (fun t : ℝ => ‖zetaSqModel t‖ ^ 2) volume 0 T :=
      hM_int T hT0
    have hint_e : IntervalIntegrable
        (fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2)
        volume 0 T := herr_int T hT0
    have hnorm_sub : ‖(∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4) -
        (∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2)‖ ≤
        ε * (∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2) +
        (1 + ε⁻¹) * (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2) := by
      rw [← intervalIntegral.integral_sub hint_z hint_M]
      have h1 : ‖∫ t in (0 : ℝ)..T,
          (‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4 - ‖zetaSqModel t‖ ^ 2)‖ ≤
          ∫ t in (0 : ℝ)..T,
            |‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4 - ‖zetaSqModel t‖ ^ 2| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4 - ‖zetaSqModel t‖ ^ 2) hT0
      have h2 : ∫ t in (0 : ℝ)..T,
            |‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4 - ‖zetaSqModel t‖ ^ 2| ≤
          ∫ t in (0 : ℝ)..T,
            (ε * ‖zetaSqModel t‖ ^ 2 +
              (1 + ε⁻¹) * ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hT0 (hint_z.sub hint_M).abs
          ((hint_M.const_mul ε).add (hint_e.const_mul (1 + ε⁻¹))) fun t _ => ?_
        have hsq4 : ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4 =
            ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2‖ ^ 2 := by
          rw [norm_pow]; ring
        rw [hsq4]
        exact abs_norm_sq_sub_le _ _ hε
      have h3 : ∫ t in (0 : ℝ)..T,
            (ε * ‖zetaSqModel t‖ ^ 2 +
              (1 + ε⁻¹) * ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2) =
          ε * (∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2) +
          (1 + ε⁻¹) * (∫ t in (0 : ℝ)..T,
            ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2) := by
        rw [intervalIntegral.integral_add (hint_M.const_mul ε) (hint_e.const_mul (1 + ε⁻¹)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hM_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT0 fun t _ => sq_nonneg _
    have he_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
        ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT0 fun t _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hM_nn, Real.norm_eq_abs, abs_of_pos hmain_pos] at hCT
    rw [Real.norm_eq_abs, abs_of_nonneg he_nn, Real.norm_eq_abs, abs_of_pos hmain_pos] at herrT
    simp only [Real.norm_eq_abs, abs_of_pos hmain_pos] at hnorm_sub ⊢
    have hterm1 : ε * (∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2) ≤ (c / 2) * mainTerm T := by
      have hC_le : C ≤ max C 1 := le_max_left _ _
      have h1 : ∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2 ≤ max C 1 * mainTerm T := by nlinarith
      calc ε * (∫ t in (0 : ℝ)..T, ‖zetaSqModel t‖ ^ 2)
          ≤ ε * (max C 1 * mainTerm T) := mul_le_mul_of_nonneg_left h1 hε.le
        _ = (c / 2) * mainTerm T := by dsimp [ε]; field_simp [hC1.ne']
    have hterm2 : (1 + ε⁻¹) * (∫ t in (0 : ℝ)..T,
        ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2) ≤
        (c / 2) * mainTerm T := by
      have h1p : 0 < 1 + ε⁻¹ := by positivity
      calc (1 + ε⁻¹) * (∫ t in (0 : ℝ)..T,
              ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - zetaSqModel t‖ ^ 2)
          ≤ (1 + ε⁻¹) * (c / (2 * (1 + ε⁻¹)) * mainTerm T) :=
            mul_le_mul_of_nonneg_left herrT h1p.le
        _ = (c / 2) * mainTerm T := by field_simp [h1p.ne']
    linarith
  have hzeta_equiv : (fun T : ℝ => ∫ t in (0 : ℝ)..T,
      ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4) ~[atTop] mainTerm := by
    rw [Asymptotics.IsEquivalent] at hM_equiv ⊢
    exact (hzeta_sub_M.add hM_equiv).congr_left fun T => by dsimp only [Pi.sub_apply]; ring
  have hfinal := hzeta_equiv.div (Asymptotics.IsEquivalent.refl (u := fun T : ℝ => T))
  refine (hfinal.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    dsimp [RiemannZetaMoments.moment]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp [mainTerm]
    field_simp [hT.ne']

end OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1

end FourthMomentReduction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H1.lean
-- @jarrettbranch
section MeanSquareApproximation

-- Step RiemannZetaMoments.moment_isEquiv-83.R1.H1: hypothesis H1 of reduction RiemannZetaMoments.moment_isEquiv-83.R1
-- Credit: @jarrettbranch
-- H1 := let D : ℝ → ℂ := fun t =>     ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊,       ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))   let M : ℝ → ℂ := fun t =>     D t + (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /       Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2 * star (D t)   (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t : ℝ => ‖M t‖ ^ 2) volume 0 T) ∧   (∀ T : ℝ, 0 ≤ T →     IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ^ 2)       volume 0 T) ∧   (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) ^ 2 - M t‖ ^ 2)     =o[atTop] fun T : ℝ => T * Real.log T ^ 4

/- Proof of H1 (mean-square smoothed approximate functional equation for ζ²).

Assembled from the component files of this proof (all compiled standalone, clean axioms):
* C1 (sharp vs smooth cutoff in mean square). Its section "Elementary Harmonic, Square-Root, and
  Divisor Bounds", the `dirTerm` identities and the off-diagonal argument of `offDiag_sum_bound` are
  copied from `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1.H1.lean` (itself copied from the
  merged proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean`; credit to its author).
  The model definitions (`chi2`, `dirTerm`, `dirPoly`, `modelM`) and their integrability lemmas are
  copied from Section 2 of that same file (same credit).
* B4 (dual line), which contains verbatim:
  - B2 (growth of ζ in a strip), vendoring the explicit vertical Stirling formula from
    `proofs/DirichletDivisorProblem.divisor_error_hardy.lean` (HardyOmegaFC.Vendor.Stirling), the
    Euler–Maclaurin representation of ζ (PrimeNumberTheoremAnd port; Copyright the
    PrimeNumberTheoremAnd contributors, Apache License 2.0) and bounds from
    `proofs/DensityHypothesis.guth_maynard_zero_density.R2.H1.lean`, and `zeta_eq_chi_mul` /
    `norm_cos_le_exp_im` adapted from `proofs/DirichletDivisorProblem.divisor_error_hardy.lean` and
    `proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H1.lean`;
  - B5 (the ratio χ(s-w)/χ(s)), with the digamma series and Stirling bound for the digamma
    function copied verbatim from `proofs/DirichletCharacter.distinct_prop_lt.R1.H2.lean`, which
    derives from Zeta23 (Copyright 2026 Anthropic, PBC, Apache License 2.0);
  - A (Gaussian Mellin kernel).
* B1 + B3 (contour shift and right line), beyond its verbatim copy of A.
Detailed credits are kept in the per-section comments below. The final section `H1Asm` glues the
pointwise smoothed AFE (B1, B3, B4) with the mean square bound (C1). -/

/-
# C1: sharp vs smooth moving-cutoff Dirichlet polynomial in mean square

`E t = ∑ₙ W(2πn/t) d(n) n^{-1/2-it}` with `W = 1_{y ≤ 1} - V`, `V(y) = ½ erfc(½ log y)`.
We prove `∫_{2π}^T ‖E‖² = o(T log⁴ T)` (in fact `O(T log³ T)`).

Method: writing `V(y) = ∫ φ(x) 1[log y ≤ x] dx` with the Gaussian density `φ`, one gets
`E_N(t) = ∫ φ(x) Δ(x,t) dx` where `Δ(x,t)` is a Dirichlet polynomial whose `n`-th term is
supported on `t ∈ [2πn·min(1,e^{-x}), 2πn·max(1,e^{-x}))`. Cauchy–Schwarz, Fubini and a
mean value bound for such interval-cut polynomials (diagonal `Σ d(n)²`, off-diagonal
via the shifted divisor sum bound) give the result.

The section "Elementary Harmonic, Square-Root, and Divisor Bounds" below is copied unchanged from
`proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1.H1.lean` (itself copied from the merged
proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean`; credit to its author), as are
the `dirTerm` identities (renamed for `a`) and the off-diagonal summation argument of
`offDiag_sum_bound` (adapted in `offDiag_comb`).
-/

namespace C1

open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate

/- ### Section 1: Elementary Harmonic, Square-Root, and Divisor Bounds -/

private abbrev divFn (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)

private lemma divFn_nonneg (n : ℕ) : 0 ≤ divFn n := Nat.cast_nonneg _

private lemma divFn_eq_card_divisors (n : ℕ) : divFn n = (n.divisors.card : ℝ) := by
  simp [divFn, ArithmeticFunction.sigma_apply]

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma harmonic_Icc_le_max (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (max (M : ℝ) 1) + 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hmax : max (M : ℝ) 1 = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
    rw [hmax]
    exact harmonic_Icc_le M hM

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · suffices h : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm1_pos)
          (mul_pos hm_pos hm1_pos)]
        push_cast
        nlinarith
      linarith

private lemma inv_sqrt_sum_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
    have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      push_cast at h1 ⊢
      nlinarith
    have hle_sqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hm1_pos]
      have h2 : (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 2 := by linarith
      have h3 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := sub_nonneg.mpr hle_sqrt
      nlinarith
    linarith

private lemma sum_divFn_eq_double_sum {N : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, divFn n * f n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      divFn n * f n = ∑ a ∈ n.divisors, f n := by
    intro n _
    rw [divFn_eq_card_divisors, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨ha_dvd, hn0⟩⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ha_dvd) hnN
    have hb1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha1
    have hbN : n / a ≤ N / a := Nat.div_le_div_right hnN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨n₁, a₁⟩ hp₁ ⟨n₂, a₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨ha, hdiv⟩
    subst ha
    have hmul₁ : a₁ * (n₁ / a₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have hmul₂ : a₁ * (n₂ / a₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hmul₁, ← hmul₂, hdiv]
    subst hn
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hbN
        _ ≤ N := Nat.mul_div_le N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab1, habN⟩, ⟨dvd_mul_right a b, by omega⟩⟩
    · simp [Nat.mul_div_cancel_left b (by omega : 0 < a)]
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

private lemma sum_divFn_div_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, divFn n * ((Real.sqrt (n : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), (Real.sqrt ((a * b : ℕ) : ℝ))⁻¹
      = ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / Real.sqrt (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
        ring
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N / a : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (inv_sqrt_sum_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N : ℝ) / (a : ℝ))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact Nat.cast_div_le
    _ = 2 * Real.sqrt (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by exact (Finset.mem_Icc.mp ha).1)
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
        have hne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        field_simp [hne, ha_pos.ne']
        exact hsq.symm
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (harmonic_Icc_le N hN) (by positivity)

private lemma sum_divFn_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n = ∑ n ∈ Finset.Icc 1 M, divFn n * 1 := by simp
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ _b ∈ Finset.Icc 1 (M / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum fun a _ => Nat.cast_div_le
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le M hM) (Nat.cast_nonneg M)

private lemma divFn_le_two_mul_small_divisors {x R : ℕ} (hx : 1 ≤ x) (hR : Nat.sqrt x ≤ R) :
    divFn x ≤ 2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
  rw [divFn_eq_card_divisors]
  set sLo := x.divisors.filter (fun a => a ≤ Nat.sqrt x)
  set sHi := x.divisors.filter (fun a => ¬ (a ≤ Nat.sqrt x))
  have hcard_add : x.divisors.card = sLo.card + sHi.card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun a => a ≤ Nat.sqrt x)]
  have hhi_le : sHi.card ≤ sLo.card := by
    refine Finset.card_le_card_of_injOn (fun a => x / a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, sHi, sLo, Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      rcases ha with ⟨⟨ha_dvd, hx0⟩, hgt⟩
      have hgt' : Nat.sqrt x < a := Nat.lt_of_not_ge hgt
      have hdiv_dvd : x / a ∣ x := Nat.div_dvd_of_dvd ha_dvd
      refine ⟨⟨hdiv_dvd, hx0⟩, ?_⟩
      by_contra hle
      have hgt2 : Nat.sqrt x < x / a := Nat.lt_of_not_ge hle
      have hprod : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ a * (x / a) :=
        Nat.mul_le_mul hgt' hgt2
      rw [Nat.mul_div_cancel' ha_dvd] at hprod
      have hlt := Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at hlt
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, sHi, Finset.mem_filter, Nat.mem_divisors] at ha₁ ha₂
      have h1 : a₁ * (x / a₁) = x := Nat.mul_div_cancel' ha₁.1.1
      have h2 : a₂ * (x / a₂) = x := Nat.mul_div_cancel' ha₂.1.1
      have hpos : 0 < x / a₁ := Nat.div_pos (Nat.le_of_dvd (by omega) ha₁.1.1)
        (Nat.pos_of_dvd_of_pos ha₁.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x / a₂) (h1.trans h2.symm)
  have hlo_sub : sLo ⊆ (Finset.Icc 1 R).filter (fun a => a ∣ x) := by
    intro a ha
    simp only [sLo, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega), ha.2.trans hR⟩, ha.1.1⟩
  have hcard_le : x.divisors.card ≤ 2 * ((Finset.Icc 1 R).filter (fun a => a ∣ x)).card := by
    have hsub := Finset.card_le_card hlo_sub
    omega
  have hrw : (((Finset.Icc 1 R).filter (fun a => a ∣ x)).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [← hrw]
  exact_mod_cast hcard_le

private lemma divFn_le_two_sqrt {x : ℕ} (hx : 1 ≤ x) :
    divFn x ≤ 2 * Real.sqrt (x : ℝ) := by
  have h1 := divFn_le_two_mul_small_divisors hx le_rfl
  have h2 : (∑ a ∈ Finset.Icc 1 (Nat.sqrt x), if a ∣ x then (1 : ℝ) else 0) ≤
      (Nat.sqrt x : ℝ) := by
    calc (∑ a ∈ Finset.Icc 1 (Nat.sqrt x), if a ∣ x then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ Finset.Icc 1 (Nat.sqrt x), (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs <;> norm_num
      _ = (Nat.sqrt x : ℝ) := by simp
  have h3 : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le x
  linarith

private lemma card_shifted_congruence_le {N k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0 := by
  set S := (Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)
  by_cases hg : Nat.gcd a b ∣ k
  · rw [if_pos hg]
    by_cases hS : S.Nonempty
    · set m₀ := S.min' hS
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hS
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm₀
      set L := Nat.lcm a b
      have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hcard : S.card ≤ N / L + 1 := by
        have hcard_range : (Finset.range (N / L + 1)).card = N / L + 1 := Finset.card_range _
        rw [← hcard_range]
        refine Finset.card_le_card_of_injOn (fun m => (m - m₀) / L) ?_ ?_
        · intro m hm
          have hm' := hm
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hm'
          have hle : m₀ ≤ m := Finset.min'_le S m (Finset.mem_coe.mp hm)
          simp only [Finset.mem_coe, Finset.mem_range]
          have hsub_le : m - m₀ ≤ N := by omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := hm₁; have h2 := hm₂
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at h1 h2
          have hle₁ : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.mem_coe.mp hm₁)
          have hle₂ : m₀ ≤ m₂ := Finset.min'_le S m₂ (Finset.mem_coe.mp hm₂)
          have hdvd₁ : L ∣ m₁ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h1.2.1 hm₀.2.1) ?_
            have hsub : m₁ + k - (m₀ + k) = m₁ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h1.2.2 hm₀.2.2
          have hdvd₂ : L ∣ m₂ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h2.2.1 hm₀.2.1) ?_
            have hsub : m₂ + k - (m₀ + k) = m₂ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h2.2.2 hm₀.2.2
          have hmul₁ : L * ((m₁ - m₀) / L) = m₁ - m₀ := Nat.mul_div_cancel' hdvd₁
          have hmul₂ : L * ((m₂ - m₀) / L) = m₂ - m₀ := Nat.mul_div_cancel' hdvd₂
          dsimp only at heq
          have hdiff : m₁ - m₀ = m₂ - m₀ := by rw [← hmul₁, ← hmul₂, heq]
          omega
      have hgl : (Nat.gcd a b : ℝ) * (L : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        calc ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
          _ = (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
              rw [← hgl]
              field_simp [hL_posR.ne', (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b (by omega))).ne']
      have hcast : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
      positivity
  · rw [if_neg hg]
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      have h1 : Nat.gcd a b ∣ m := dvd_trans (Nat.gcd_dvd_left a b) hm.2.1
      have h2 : Nat.gcd a b ∣ m + k := dvd_trans (Nat.gcd_dvd_right a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hempty]
    simp

private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (he_maps : ∀ a ∈ s, f a ≠ 0 → e a ∈ t)
    (he_inj : ∀ a₁ ∈ s, f a₁ ≠ 0 → ∀ a₂ ∈ s, f a₂ ≠ 0 → e a₁ = e a₂ → a₁ = a₂)
    (hg_nn : ∀ b ∈ t, 0 ≤ g b)
    (hfg : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  set s' := s.filter (fun a => f a ≠ 0)
  have h1 : ∑ a ∈ s, f a = ∑ a ∈ s', f a :=
    (Finset.sum_filter_of_ne (fun _ _ h => h)).symm
  rw [h1]
  have h2 : ∑ a ∈ s', f a ≤ ∑ a ∈ s', g (e a) :=
    Finset.sum_le_sum fun a ha => hfg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have h3 : ∑ a ∈ s', g (e a) = ∑ b ∈ s'.image e, g b := by
    rw [Finset.sum_image]
    intro a₁ ha₁ a₂ ha₂ heq
    exact he_inj a₁ (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₁).2
      a₂ (Finset.mem_filter.mp ha₂).1 (Finset.mem_filter.mp ha₂).2 heq
  have hsub : s'.image e ⊆ t := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact he_maps a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hg_nn b hb))

private lemma shifted_divFn_fixed_k_le {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
  set R := Nat.sqrt (2 * N)
  have h1 : ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    refine mul_le_mul ?_ ?_ (divFn_nonneg _) (by positivity)
    · exact divFn_le_two_mul_small_divisors hm1 (Nat.sqrt_le_sqrt (by omega))
    · exact divFn_le_two_mul_small_divisors (by omega) (Nat.sqrt_le_sqrt (by omega))
  have h2 : ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
      4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) := by
    have hre : ∀ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
        4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          if a ∣ m ∧ b ∣ m + k then (1 : ℝ) else 0 := by
      intro m _
      rw [show (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
          (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
          4 * ((∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
            (∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0)) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m + k <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Finset.sum_boole]
  have h3 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
    calc ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact card_shifted_congruence_le (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _ ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            ((1 : ℝ) + (N : ℝ) * (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · ring_nf; exact le_rfl
          · norm_num
      _ = (R : ℝ) ^ 2 + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp [sq]
      _ ≤ 2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          gcongr
          have hRsq : R * R ≤ 2 * N := Nat.sqrt_le (2 * N)
          have hRsq' : (R : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
            rw [sq]; exact_mod_cast hRsq
          exact hRsq'
  have h4 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) ≤
      (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
    set P := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => Nat.gcd p.1 p.2 ∣ k)
    set Q := k.divisors ×ˢ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R))
    have hLHS : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) =
        ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    have hRHS : ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) =
        (∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ)) ^ 2 *
          ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hinj : ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) := by
      refine sum_le_sum_of_injOn (fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨⟨ha1, haR⟩, ⟨hb1, hbR⟩⟩, hgk⟩
        have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
        have ha_div1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)) hg_pos
        have hb_div1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)) hg_pos
        exact ⟨⟨hgk, by omega⟩, ⟨⟨ha_div1, Nat.div_le_self p.1 _ |>.trans haR⟩,
          ⟨hb_div1, Nat.div_le_self p.2 _ |>.trans hbR⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg, ha', hb'⟩
        have h1a : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
        have h2a : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        have h1b : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
        have h2b : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        ext
        · rw [← h1a, ← h2a, ha', hg]
        · rw [← h1b, ← h2b, hb', hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hg_pos : (0 : ℝ) < (Nat.gcd p.1 p.2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left p.2 (by omega))
        have ha_eq : (p.1 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
        have hb_eq : (p.2 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
        have ha'_ne : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.1 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        have hb'_ne : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.2 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        dsimp only
        rw [ha_eq, hb_eq]
        field_simp [hg_pos.ne', ha'_ne, hb'_ne]
        exact le_rfl
    rw [hLHS]
    refine hinj.trans ?_
    rw [hRHS]
    have hH_le : ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      refine (harmonic_Icc_le_max R).trans ?_
      have hR_le : max (R : ℝ) 1 ≤ 2 * (N : ℝ) := by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2 * N)
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
      have hmax_pos : (0 : ℝ) < max (R : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [Real.log_le_log hmax_pos hR_le]
    have hH_nn : 0 ≤ ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hg_nn : 0 ≤ ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH_nn hH_le 2) hg_nn
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma sum_inv_divisors_weighted_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) ≤
      2 * (Real.log (N : ℝ) + 1) := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) =
      ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
        ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hg_dvd, hk0⟩⟩
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
      have hgN : g ≤ N := le_trans (Nat.le_of_dvd (by omega) hg_dvd) hkN
      exact ⟨⟨hg1, hgN⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg1, Nat.div_le_div_right hkN⟩⟩
    · intro ⟨k₁, g₁⟩ hp₁ ⟨k₂, g₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hg, hdiv⟩
      subst hg
      have hk : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hk
      rfl
    · intro ⟨g, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hg1, hgN⟩, ⟨hr1, hrN⟩⟩
      have hgr1 : 1 ≤ g * r := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have hgrN : g * r ≤ N := (Nat.mul_le_mul_left g hrN).trans (Nat.mul_div_le N g)
      refine ⟨⟨g * r, g⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hgr1, hgrN⟩, ⟨dvd_mul_right g r, by omega⟩⟩
      · simp [Nat.mul_div_cancel_left r (by omega : 0 < g)]
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      dsimp only
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [h1]
  calc ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
          ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ))
      = ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) *
          ∑ r ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (r : ℝ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_mul]; ring
    _ ≤ ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        refine Finset.sum_le_sum fun g hg => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (harmonic_Icc_le_max (N / g)).trans ?_
        have hle : max ((N / g : ℕ) : ℝ) 1 ≤ (N : ℝ) := by
          apply max_le
          · exact_mod_cast Nat.div_le_self N g
          · exact_mod_cast hN
        have hpos : (0 : ℝ) < max ((N / g : ℕ) : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [Real.log_le_log hpos hle]
    _ = (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (Real.log (N : ℝ) + 1) := by
        have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (inv_sq_sum_le_two N) hlog_nn

private lemma shifted_divFn_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  calc ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)
      ≤ ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
          (8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
            ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        exact mul_le_mul_of_nonneg_left (shifted_divFn_fixed_k_le hN hk'.1 hk'.2) (by positivity)
    _ = 8 * (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (Real.log (N : ℝ) + 1)) := by
        gcongr
        · exact harmonic_Icc_le N hN
        · exact sum_inv_divisors_weighted_le hN
    _ ≤ 16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        set L := Real.log (2 * (N : ℝ)) + 1
        have hL_ge1 : 1 ≤ L := hlog_ge1
        have hL_sq : 1 ≤ L ^ 2 := by nlinarith
        have hL_le3 : L ≤ L ^ 3 := by nlinarith
        have hA : 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : Real.log (N : ℝ) + 1 ≤ L ^ 3 := hlogN_le.trans hL_le3
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB : 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : 8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 2 * L :=
            mul_le_mul_of_nonneg_left hlogN_le (by positivity)
          linarith [show 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) =
            8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) by ring,
            show 8 * (N : ℝ) * L ^ 2 * L = 8 * (N : ℝ) * L ^ 3 by ring]
        linarith


/- ### Section 2: Definitions and the Gaussian kernel -/

noncomputable def V (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt Real.pi)) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)
noncomputable def W (y : ℝ) : ℝ := (if y ≤ 1 then 1 else 0) - V y
noncomputable def a (n : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - Complex.I * t)
noncomputable def E (t : ℝ) : ℂ := ∑' n : ℕ, (W (2 * Real.pi * n / t) : ℂ) * a n t

/-- Gaussian probability density `e^{-x²/4}/(2√π)`. -/
private noncomputable def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi)

private lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos

private lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  have := sqrt_pi_pos
  unfold phi; positivity

private lemma continuous_phi : Continuous phi := by unfold phi; fun_prop

private lemma integrable_gauss4 : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4)) := by
  have h := integrable_exp_neg_mul_sq (b := (1/4 : ℝ)) (by norm_num)
  exact h.congr (Eventually.of_forall fun x => congrArg Real.exp (by ring))

private lemma integral_gauss4 : ∫ x : ℝ, Real.exp (-x ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  have h := integral_gaussian (1/4 : ℝ)
  have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1/4) * x ^ 2) := by
    funext x; congr 1; ring
  rw [h1, h, show Real.pi / (1/4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma integrable_phi : Integrable phi := by
  unfold phi; exact integrable_gauss4.div_const _

private lemma integral_phi : ∫ x, phi x = 1 := by
  have := sqrt_pi_pos
  unfold phi; rw [integral_div, integral_gauss4]; field_simp

private lemma integral_Ioi_shift (g : ℝ → ℝ) (s : ℝ) :
    ∫ u in Set.Ioi (0:ℝ), g (s + u) = ∫ x in Set.Ioi s, g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x => (Set.Ioi s).indicator g x) s]
  congr 1; funext u
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_mem (show u + s ∈ Set.Ioi s by simp [hu]), add_comm]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_notMem (show u + s ∉ Set.Ioi s by simpa using hu)]

private lemma V_eq (y : ℝ) : V y = ∫ x in Set.Ioi (Real.log y), phi x := by
  unfold V phi
  have h := integral_Ioi_shift (fun x => Real.exp (-x ^ 2 / 4)) (Real.log y)
  rw [integral_div, h]
  ring

private lemma V_nonneg (y : ℝ) : 0 ≤ V y := by
  rw [V_eq]; exact setIntegral_nonneg measurableSet_Ioi (fun x _ => phi_nonneg x)

private lemma V_le_one (y : ℝ) : V y ≤ 1 := by
  rw [V_eq, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (Eventually.of_forall phi_nonneg)

private lemma abs_W_le_one (y : ℝ) : |W y| ≤ 1 := by
  unfold W; have h0 := V_nonneg y; have h1 := V_le_one y
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Gaussian tail bound `V(y) ≤ e^{-(log y)²/4}` for `y ≥ 1`. -/
private lemma V_le_exp {y : ℝ} (hy : 1 ≤ y) : V y ≤ Real.exp (-(Real.log y) ^ 2 / 4) := by
  unfold V
  have hA0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hmono : ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4) ≤
      ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y) ^ 2 / 4) * Real.exp (-u ^ 2 / 4) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => (Real.exp_pos _).le)
      (integrable_gauss4.integrableOn.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    show Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hu' : 0 < u := hu
    nlinarith [mul_nonneg hA0 hu'.le]
  have hI : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u ^ 2 / 4) ≤ 2 * Real.sqrt Real.pi := by
    rw [← integral_gauss4]
    exact setIntegral_le_integral integrable_gauss4
      (Eventually.of_forall fun u => (Real.exp_pos _).le)
  rw [integral_const_mul] at hmono
  have hpos := sqrt_pi_pos
  calc 1 / (2 * Real.sqrt Real.pi) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)
      ≤ 1 / (2 * Real.sqrt Real.pi) *
          (Real.exp (-(Real.log y) ^ 2 / 4) * (2 * Real.sqrt Real.pi)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmono.trans (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le)
    _ = Real.exp (-(Real.log y) ^ 2 / 4) := by field_simp

private lemma V_le_inv_cube {y : ℝ} (hy : Real.exp 12 ≤ y) : V y ≤ 1 / y ^ 3 := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hy1 : 1 ≤ y := (Real.one_le_exp (by norm_num)).trans hy
  refine (V_le_exp hy1).trans ?_
  have hA : 12 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).2 hy
  have h1 : Real.exp (-(Real.log y) ^ 2 / 4) ≤ Real.exp (-(3 * Real.log y)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(3 * Real.log y)) = 1 / y ^ 3 := by
    rw [Real.exp_neg, show (3 * Real.log y) = ((3:ℕ):ℝ) * Real.log y by norm_num,
      Real.exp_nat_mul, Real.exp_log hy0, one_div]
  linarith

private lemma antitone_tail : Antitone (fun s : ℝ => ∫ x in Set.Ioi s, phi x) := by
  intro s s' hss'
  exact setIntegral_mono_set integrable_phi.integrableOn
    (Eventually.of_forall fun x => phi_nonneg x) (Set.Ioi_subset_Ioi hss').eventuallyLE

private lemma measurable_V : Measurable V := by
  have : V = (fun s : ℝ => ∫ x in Set.Ioi s, phi x) ∘ Real.log := by funext y; exact V_eq y
  rw [this]; exact antitone_tail.measurable.comp Real.measurable_log

private lemma measurable_W : Measurable W := by
  unfold W
  exact (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const).sub measurable_V

/-- The `n`-th coefficient of the representation `W(2πn/t) = ∫ φ(x) cc n x t dx`. -/
private noncomputable def cc (n : ℕ) (x t : ℝ) : ℝ :=
  (if 2 * Real.pi * n ≤ t then 1 else 0) - (if 2 * Real.pi * n * Real.exp (-x) ≤ t then 1 else 0)

private lemma abs_cc_le (n : ℕ) (x t : ℝ) : |cc n x t| ≤ 1 := by
  unfold cc; split_ifs <;> norm_num

private lemma measurable_cc_joint (n : ℕ) : Measurable (fun p : ℝ × ℝ => cc n p.2 p.1) := by
  unfold cc
  refine Measurable.sub ?_ ?_
  · exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
      measurable_const
  · exact Measurable.ite (measurableSet_le
      (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * Real.pi * n * Real.exp (-p.2)).measurable
      measurable_fst) measurable_const measurable_const

private lemma measurable_cc (n : ℕ) (t : ℝ) : Measurable (fun x => cc n x t) :=
  (measurable_cc_joint n).comp (measurable_const.prodMk measurable_id)

private lemma integrable_phi_cc (n : ℕ) (t : ℝ) : Integrable (fun x => phi x * cc n x t) := by
  refine integrable_phi.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (continuous_phi.measurable.mul (measurable_cc n t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg x)]
    exact mul_le_of_le_one_right (phi_nonneg x) (abs_cc_le n x t)

private lemma integral_phi_cc {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∫ x, phi x * cc n x t = W (2 * Real.pi * n / t) := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hy : 0 < 2 * Real.pi * n / t := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log (2 * Real.pi * n / t) := ⟨_, rfl⟩
  have hiff : ∀ x, (2 * Real.pi * n * Real.exp (-x) ≤ t ↔ s ≤ x) := by
    intro x
    rw [hs, Real.log_le_iff_le_exp hy, div_le_iff₀ ht, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos x), mul_comm t]
  have hfun : (fun x => phi x * cc n x t) =
      fun x => (if 2 * Real.pi * n ≤ t then 1 else 0) * phi x - (Set.Ici s).indicator phi x := by
    funext x
    unfold cc
    by_cases hx : s ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici s from hx), if_pos ((hiff x).2 hx)]; ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici s from hx),
        if_neg (fun h => hx ((hiff x).1 h))]; ring
  rw [hfun, integral_sub (integrable_phi.const_mul _) (integrable_phi.indicator measurableSet_Ici),
    integral_const_mul, integral_phi, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, hs, ← V_eq]
  unfold W
  by_cases h : 2 * Real.pi * n ≤ t
  · rw [if_pos h, if_pos ((div_le_one ht).2 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h ((div_le_one ht).1 h'))]; ring

/- ### Section 3: the Dirichlet coefficients `a n t` (identities from `dirTerm` in the source) -/

private lemma a_zero (t : ℝ) : a 0 t = 0 := by simp [a]

private lemma a_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    a n t = ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogn]
  have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

private lemma continuous_a (n : ℕ) : Continuous (a n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : a 0 = fun _ => 0 := funext a_zero
    rw [this]; exact continuous_const
  · rw [show a n = _ from funext (a_eq_exp hn)]; fun_prop

private lemma norm_a_le (n : ℕ) (t : ℝ) : ‖a n t‖ ≤ divFn n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a_zero]
  · rw [a_eq_exp hn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1' : ∀ r : ℝ, ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := fun r => by
      rw [Complex.norm_exp]; simp
    have h1 : ‖Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))‖ = 1 := h1' _
    rw [h1, mul_one, abs_of_nonneg (by positivity)]
    have hs : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    exact div_le_self (divFn_nonneg n) hs

private lemma divFn_le_self (n : ℕ) : divFn n ≤ n := by
  rw [divFn_eq_card_divisors]; exact_mod_cast Nat.card_divisors_le_self n

private lemma a_mul_star {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    a m t * star (a n t) =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
  rw [a_eq_exp hm, a_eq_exp hn, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma a_mul_a {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    a m t * a n t =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
  rw [a_eq_exp hm, a_eq_exp hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne']
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma a_diag_re {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (a n t * star (a n t)).re = divFn n ^ 2 / (n : ℝ) := by
  rw [a_mul_star hn hn t]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_re]
  rw [Nat.cast_mul, Real.sqrt_mul_self hn_nn, sq]
private lemma intervalIntegrable_finsetSum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hsum_eq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hsum_eq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))


/- ### Section 4: Off-diagonal and diagonal divisor sums -/

/-- The off-diagonal pair weight `d(m)d(n)/√(mn) · 2/|log(n/m)|`. -/
private noncomputable def Xmn (m n : ℕ) : ℝ :=
  divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) * (2 / |Real.log (n : ℝ) - Real.log (m : ℝ)|)

private lemma Xmn_symm (m n : ℕ) : Xmn m n = Xmn n m := by
  unfold Xmn; rw [abs_sub_comm, Nat.mul_comm, mul_comm (divFn m)]

/-- Pair bound, extracted from `offDiag_sum_bound` in the source file. -/
private lemma Xmn_pair {m n : ℕ} (hm1 : 1 ≤ m) (hlt : m < n) :
    Xmn m n ≤
      (if 2 * m ≤ n then 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) else 0) +
      (if n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) - Real.log (m : ℝ) :=
    sub_pos.mpr (Real.log_lt_log hm_pos (by exact_mod_cast hlt))
  unfold Xmn
  rw [abs_of_pos hlog_pos]
  by_cases h2m : 2 * m ≤ n
  · simp only [if_pos h2m, if_neg (by omega : ¬ n < 2 * m), add_zero]
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hn_pos.ne' hm_pos.ne']
      have h1 : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; exact_mod_cast h2m
      linarith [Real.log_le_log two_pos h1, Real.log_two_gt_d9]
    have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 := by
      rw [div_le_iff₀ hlog_pos]; linarith
    rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]
    calc (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) *
          (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
        ≤ (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) * 4 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by ring
  · have hlt2m : n < 2 * m := by omega
    simp only [if_neg h2m, if_pos hlt2m, zero_add]
    set k : ℕ := n - m
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm : k < m := by omega
    have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by
      have : n = m + k := by omega
      exact_mod_cast this
    have hlog_ge : (k : ℝ) / (2 * (m : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hn_pos.ne' hm_pos.ne', hn_eq, add_div, div_self hm_pos.ne']
      set x : ℝ := (k : ℝ) / (m : ℝ)
      have hx_le1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hm_pos]; exact_mod_cast hkm.le
      have hx_nn : 0 ≤ x := by positivity
      have hexp : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
        have h := Real.add_one_le_exp (-(x / (1 + x)))
        have heq : -(x / (1 + x)) + 1 = 1 / (1 + x) := by
          field_simp [show (1 + x) ≠ 0 by linarith]; ring
        linarith
      have hlog := Real.log_le_log (by positivity : 0 < 1 / (1 + x)) hexp
      rw [Real.log_div one_ne_zero (by linarith : 1 + x ≠ 0), Real.log_one, zero_sub,
        Real.log_exp] at hlog
      have h2 : x / 2 ≤ x / (1 + x) := by
        rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + x)]; nlinarith
      dsimp [x] at h2 ⊢
      linarith [show (k : ℝ) / (m : ℝ) / 2 = (k : ℝ) / (2 * (m : ℝ)) by ring]
    have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 * (m : ℝ) / (k : ℝ) := by
      calc 2 / (Real.log (n : ℝ) - Real.log (m : ℝ))
          ≤ 2 / ((k : ℝ) / (2 * (m : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
        _ = 4 * (m : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']; ring
    have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m * n : ℕ) : ℝ) := by
      rw [Real.le_sqrt hm_pos.le (by positivity)]
      have : m * m ≤ m * n := Nat.mul_le_mul_left m hlt.le
      rw [sq]; exact_mod_cast this
    calc (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
          (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
        ≤ (divFn m * divFn n / (m : ℝ)) * (4 * (m : ℝ) / (k : ℝ)) := by
          refine mul_le_mul ?_ hfrac (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
            hm_pos hsqrt_ge
      _ = 4 * divFn m * divFn n / (k : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']

private lemma offDiag_comb {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, (if m ≠ n then Xmn m n else 0) ≤
      160 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 3 := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsplit : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, (if m ≠ n then Xmn m n else 0) =
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if m < n then Xmn m n else 0) +
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if n < m then Xmn m n else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp
    · simp [hgt, hgt.ne', hgt.not_gt]
  have hswap : (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if n < m then Xmn m n else 0) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, if m < n then Xmn m n else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Xmn_symm]
  have hsum_le : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
        (if m < n then
          Xmn m n
        else 0) ≤
      (4 * (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2) +
      (4 * ∑ k ∈ Finset.Icc 1 M, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 M, divFn m * divFn (m + k)) := by
    have hstep1 : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          (if m < n then
            Xmn m n
          else 0) ≤
        (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ))) +
        (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          if m < n ∧ n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hlt : m < n
      · rw [if_pos hlt]
        refine (Xmn_pair (Finset.mem_Icc.mp hm).1 hlt).trans ?_
        apply add_le_add
        · split_ifs
          · exact le_rfl
          · positivity
        · by_cases h2 : n < 2 * m
          · simp [hlt, h2]
          · simp [hlt, h2]
      · rw [if_neg hlt]
        have hnot : ¬ (m < n ∧ n < 2 * m) := fun h => hlt h.1
        rw [if_neg hnot, add_zero]
        positivity
    refine hstep1.trans (add_le_add ?_ ?_)
    · have heq : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) =
          4 * (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      exact le_of_eq heq
    · -- Reindex (m, n) with m < n < 2m to (k, m) with k = n - m ∈ Icc 1 N
      rw [← Finset.sum_product']
      have hRHS : 4 * ∑ k ∈ Finset.Icc 1 M, ((1 : ℝ) / (k : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M, divFn m * divFn (m + k) =
          ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
            4 * divFn p.2 * divFn (p.2 + p.1) / (p.1 : ℝ) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hcond : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        exact ⟨⟨by omega, by omega⟩, hp.1⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 < p₁.2 ∧ p₁.2 < 2 * p₁.1 := by
          by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 < p₂.2 ∧ p₂.2 < 2 * p₂.1 := by
          by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro p _
        positivity
      · intro p _ hne
        have hc : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le hc.1.le]
  have hlog_ge1 : 1 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (M : ℝ) + 1 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hM_pos (show (M : ℝ) ≤ 2 * (M : ℝ) by linarith)]
  have hb1 : (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2 ≤
      4 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by
    have h1 := sum_divFn_div_sqrt_le hM
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ) ≤
        2 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) := by
      refine h1.trans (mul_le_mul_of_nonneg_left hlogN_le (by positivity))
    calc (∑ n ∈ Finset.Icc 1 M, divFn n / Real.sqrt (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1)) ^ 2 :=
          pow_le_pow_left₀ hnn h2 2
      _ = 4 * (Real.sqrt (M : ℝ) ^ 2) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by ring
      _ = 4 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by rw [Real.sq_sqrt hM_nn]
  have hb2 := shifted_divFn_sum_le hM
  have hL2 : (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 ≤
      (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 3 := by
    apply mul_le_mul_of_nonneg_left _ hM_nn
    nlinarith [mul_nonneg (sq_nonneg (Real.log (2 * (M : ℝ)) + 1)) (sub_nonneg.2 hlog_ge1)]
  rw [hsplit, hswap]
  linarith [hsum_le, hb1, hb2]

private lemma divFn_mul_le (m n : ℕ) : divFn (m * n) ≤ divFn m * divFn n := by
  rw [divFn_eq_card_divisors, divFn_eq_card_divisors, divFn_eq_card_divisors, Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

private lemma sum_divFn_div_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n / (n : ℝ) ≤ (Real.log M + 1) ^ 2 := by
  have hlogM : 0 ≤ Real.log (M : ℝ) + 1 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hM); linarith
  have h := sum_divFn_eq_double_sum (N := M) (fun n => 1 / (n : ℝ))
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 M, divFn n * (1 / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, h]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), 1 / ((a * b : ℕ) : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), 1 / (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        push_cast; rw [one_div_mul_one_div]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * (Real.log M + 1) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 := (Finset.mem_Icc.mp ha)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hMa : 1 ≤ M / a := (Nat.one_le_div_iff (by omega)).2 ha1.2
        refine (harmonic_Icc_le _ hMa).trans ?_
        have : Real.log ((M / a : ℕ) : ℝ) ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < M / a))
            (by exact_mod_cast Nat.div_le_self M a)
        linarith
    _ = (∑ a ∈ Finset.Icc 1 M, 1 / (a : ℝ)) * (Real.log M + 1) := by rw [Finset.sum_mul]
    _ ≤ (Real.log M + 1) * (Real.log M + 1) :=
        mul_le_mul_of_nonneg_right (harmonic_Icc_le M hM) hlogM
    _ = (Real.log M + 1) ^ 2 := by ring

/-- `Σ_{n ≤ M} d(n)² ≤ M (log M + 1)³`. -/
private lemma sum_divFn_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 ≤ (M : ℝ) * (Real.log M + 1) ^ 3 := by
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have h := sum_divFn_eq_double_sum (N := M) (fun n => divFn n)
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 = ∑ n ∈ Finset.Icc 1 M, divFn n * divFn n := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, h]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), divFn (a * b)
      ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), divFn a * divFn b :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => divFn_mul_le a b
    _ = ∑ a ∈ Finset.Icc 1 M, divFn a * ∑ b ∈ Finset.Icc 1 (M / a), divFn b := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 M, divFn a * ((M : ℝ) / a * (Real.log M + 1)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 := Finset.mem_Icc.mp ha
        apply mul_le_mul_of_nonneg_left _ (divFn_nonneg a)
        have hMa : 1 ≤ M / a := (Nat.one_le_div_iff (by omega)).2 ha1.2
        refine (sum_divFn_le hMa).trans ?_
        have h1 : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / a := Nat.cast_div_le
        have h2 : Real.log ((M / a : ℕ) : ℝ) ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < M / a))
            (by exact_mod_cast Nat.div_le_self M a)
        have h3 : 0 ≤ Real.log ((M / a : ℕ) : ℝ) + 1 := by
          have := Real.log_nonneg (show (1:ℝ) ≤ ((M / a : ℕ):ℝ) by exact_mod_cast hMa); linarith
        calc ((M / a : ℕ) : ℝ) * (Real.log ((M / a : ℕ) : ℝ) + 1)
            ≤ (M : ℝ) / a * (Real.log ((M / a : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 h3
          _ ≤ (M : ℝ) / a * (Real.log M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (M : ℝ) * (Real.log M + 1) * ∑ a ∈ Finset.Icc 1 M, divFn a / a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log M + 1) * (Real.log M + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divFn_div_le hM) (by positivity)
    _ = (M : ℝ) * (Real.log M + 1) ^ 3 := by ring

/- ### Section 5: Mean value bound for Dirichlet polynomials with interval cut-offs -/

private lemma integral_indicator_Ico {g : ℝ → ℝ} {L T p q : ℝ} (hLT : L ≤ T) :
    ∫ t in L..T, (Set.Ico p q).indicator g t =
      if max L p ≤ min T q then ∫ t in (max L p)..(min T q), g t else 0 := by
  rw [intervalIntegral.integral_of_le hLT, setIntegral_indicator measurableSet_Ico]
  have hset : (Set.Ioc L T ∩ Set.Ico p q : Set ℝ) =ᵐ[volume]
      (Set.Ioc (max L p) (min T q) : Set ℝ) := by
    have h1 : (Set.Ioc L T ∩ Set.Ico p q : Set ℝ) =ᵐ[volume] (Set.Ico L T ∩ Set.Ico p q : Set ℝ) :=
      (Ico_ae_eq_Ioc (a := L) (b := T)).symm.inter (EventuallyEq.refl _ _)
    rw [Set.Ico_inter_Ico] at h1
    exact h1.trans Ico_ae_eq_Ioc
  rw [setIntegral_congr_set hset]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h]
  · rw [Set.Ioc_eq_empty (fun h' => h h'.le)]; simp

private lemma abs_integral_cos_le {ω : ℝ} (hω : ω ≠ 0) (u v : ℝ) :
    |∫ t in u..v, Real.cos (ω * t)| ≤ 2 / |ω| := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hω, integral_cos, smul_eq_mul, abs_mul,
    abs_inv, div_eq_mul_inv, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (abs_nonneg ω))
  rw [abs_le]; constructor <;> linarith [Real.neg_one_le_sin (ω * v), Real.sin_le_one (ω * v),
    Real.neg_one_le_sin (ω * u), Real.sin_le_one (ω * u)]

private lemma abs_integral_indicator_cos_le {ω c : ℝ} (hω : ω ≠ 0) (hc : 0 ≤ c) {L T p q : ℝ}
    (hLT : L ≤ T) :
    |∫ t in L..T, (Set.Ico p q).indicator (fun t => c * Real.cos (ω * t)) t| ≤ c * (2 / |ω|) := by
  rw [integral_indicator_Ico hLT]
  split_ifs
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_integral_cos_le hω _ _) hc
  · rw [abs_zero]; positivity

private lemma integral_indicator_const_le {c : ℝ} (hc : 0 ≤ c) {L T p q : ℝ} (hLT : L ≤ T) :
    ∫ t in L..T, (Set.Ico p q).indicator (fun _ => c) t ≤ c * max (q - p) 0 := by
  rw [integral_indicator_Ico hLT]
  split_ifs with h
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hc
    have : min T q - max L p ≤ q - p := by
      have := min_le_right T q; have := le_max_right L p; linarith
    exact this.trans (le_max_left _ _)
  · exact mul_nonneg hc (le_max_right _ _)

private lemma indicator_mul_star_re (S S' : Set ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    (S.indicator f t * star (S'.indicator g t)).re =
      (S ∩ S').indicator (fun s => (f s * star (g s)).re) t := by
  by_cases h : t ∈ S <;> by_cases h' : t ∈ S' <;> simp [h, h']

private lemma norm_sq_eq_mul_star_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]
  simp

/-- Dirichlet polynomial whose `n`-th term is cut to `t ∈ [2πnα, 2πnβ)`. -/
private noncomputable def F (α β : ℝ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator (a n) t

private lemma a_mul_star_re {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℝ) :
    (a m s * star (a n s)).re = divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) *
      Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * s) := by
  have key : ∀ r θ : ℝ, ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ :=
    fun r θ => by rw [Complex.re_ofReal_mul, Complex.exp_re]; simp
  rw [a_mul_star hm hn s]; exact key _ _

private lemma MV_indicator {α β : ℝ} (hαβ : α ≤ β) {M : ℕ} (hM : 1 ≤ M) {L T : ℝ}
    (hLT : L ≤ T) :
    ∫ t in L..T, ‖F α β M t‖ ^ 2 ≤
      2 * Real.pi * (β - α) * ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 +
        160 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 3 := by
  have hexp : (fun t => ‖F α β M t‖ ^ 2) = fun t => ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
      (Set.Ico (2 * Real.pi * m * α) (2 * Real.pi * m * β) ∩
        Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator
        (fun s => (a m s * star (a n s)).re) t := by
    funext t
    rw [norm_sq_eq_mul_star_re, F, star_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact indicator_mul_star_re _ _ _ _ t
  have hII : ∀ (S : Set ℝ), MeasurableSet S → ∀ (g : ℝ → ℝ), Continuous g →
      IntervalIntegrable (S.indicator g) volume L T := by
    intro S hS g hg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLT]
    exact (hg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hS
  have hcont : ∀ m n, Continuous (fun s => (a m s * star (a n s)).re) := fun m n =>
    Complex.continuous_re.comp ((continuous_a m).mul (continuous_star.comp (continuous_a n)))
  rw [hexp, intervalIntegral.integral_finsetSum (fun m _ => intervalIntegrable_finsetSum' _ _
    (fun n _ => hII _ (measurableSet_Ico.inter measurableSet_Ico) _ (hcont m n)))]
  have hpair : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 M,
      ∫ t in L..T, (Set.Ico (2 * Real.pi * m * α) (2 * Real.pi * m * β) ∩
        Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator
        (fun s => (a m s * star (a n s)).re) t ≤
      (if m = n then 2 * Real.pi * (β - α) * divFn n ^ 2 else 0) +
        (if m ≠ n then Xmn m n else 0) := by
    intro m hm n hn
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hmn : m = n
    · subst hmn
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, Set.inter_self]
      have hg : (fun s => (a m s * star (a m s)).re) = fun _ => divFn m ^ 2 / (m : ℝ) :=
        funext (a_diag_re hm1)
      rw [hg]
      refine (integral_indicator_const_le (by positivity) hLT).trans (le_of_eq ?_)
      have hnn : 0 ≤ 2 * Real.pi * m * (β - α) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hαβ)
      rw [max_eq_left (by linarith)]
      field_simp
    · simp only [ne_eq, hmn, not_false_eq_true, ↓reduceIte, zero_add]
      have hω : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := by
        intro h
        have : Real.log (n : ℝ) = Real.log (m : ℝ) := by linarith
        have := Real.log_injOn_pos (Set.mem_Ioi.2 hn_pos) (Set.mem_Ioi.2 hm_pos) this
        exact hmn (by exact_mod_cast this.symm)
      have hg : (fun s => (a m s * star (a n s)).re) = fun s =>
          divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * s) := funext (a_mul_star_re hm1 hn1)
      rw [hg, Set.Ico_inter_Ico]
      exact (le_abs_self _).trans (abs_integral_indicator_cos_le hω
        (div_nonneg (mul_nonneg (divFn_nonneg m) (divFn_nonneg n)) (Real.sqrt_nonneg _)) hLT)
  have hrow : ∀ m ∈ Finset.Icc 1 M, ∫ t in L..T, ∑ n ∈ Finset.Icc 1 M,
      (Set.Ico (2 * Real.pi * m * α) (2 * Real.pi * m * β) ∩
        Set.Ico (2 * Real.pi * n * α) (2 * Real.pi * n * β)).indicator
        (fun s => (a m s * star (a n s)).re) t ≤
      ∑ n ∈ Finset.Icc 1 M, ((if m = n then 2 * Real.pi * (β - α) * divFn n ^ 2 else 0) +
        (if m ≠ n then Xmn m n else 0)) := by
    intro m hm
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      hII _ (measurableSet_Ico.inter measurableSet_Ico) _ (hcont m n))]
    exact Finset.sum_le_sum fun n hn => hpair m hm n hn
  refine (Finset.sum_le_sum hrow).trans ?_
  simp only [Finset.sum_add_distrib]
  have hdiag : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
      (if m = n then 2 * Real.pi * (β - α) * divFn n ^ 2 else 0) =
      2 * Real.pi * (β - α) * ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq]
    simp [hm]
  rw [hdiag]
  linarith [offDiag_comb hM]


/- ### Section 6: The representation `E_N(t) = ∫ φ(x) Δ(x,t) dx` and Cauchy–Schwarz -/

private noncomputable def term (n : ℕ) (t : ℝ) : ℂ := (W (2 * Real.pi * n / t) : ℂ) * a n t

private noncomputable def EN (N : ℕ) (t : ℝ) : ℂ := ∑ n ∈ Finset.range (N + 1), term n t

private noncomputable def Del (N : ℕ) (x t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), ((cc n x t : ℝ) : ℂ) * a n t

private noncomputable def Bd (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), divFn n

private lemma norm_Del_le (N : ℕ) (x t : ℝ) : ‖Del N x t‖ ≤ Bd N := by
  unfold Del Bd
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |cc n x t| * ‖a n t‖ ≤ 1 * divFn n :=
        mul_le_mul (abs_cc_le n x t) (norm_a_le n t) (norm_nonneg _) zero_le_one
    _ = divFn n := one_mul _

private lemma norm_EN_le (N : ℕ) (t : ℝ) : ‖EN N t‖ ≤ Bd N := by
  unfold EN Bd term
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |W (2 * Real.pi * n / t)| * ‖a n t‖ ≤ 1 * divFn n :=
        mul_le_mul (abs_W_le_one _) (norm_a_le n t) (norm_nonneg _) zero_le_one
    _ = divFn n := one_mul _

private lemma measurable_Del_joint (N : ℕ) : Measurable (fun p : ℝ × ℝ => Del N p.2 p.1) := by
  unfold Del
  refine Finset.measurable_sum _ fun n _ => ?_
  exact (Complex.measurable_ofReal.comp (measurable_cc_joint n)).mul
    ((continuous_a n).measurable.comp measurable_fst)

private lemma measurable_Del (N : ℕ) (t : ℝ) : Measurable (fun x => Del N x t) := by
  unfold Del
  exact Finset.measurable_sum _ fun n _ =>
    (Complex.measurable_ofReal.comp (measurable_cc n t)).mul measurable_const

private lemma measurable_term (n : ℕ) : Measurable (term n) := by
  unfold term
  exact (Complex.measurable_ofReal.comp (measurable_W.comp
    (measurable_const.div measurable_id))).mul (continuous_a n).measurable

private lemma measurable_EN (N : ℕ) : Measurable (EN N) := by
  unfold EN
  exact Finset.measurable_sum _ fun n _ => measurable_term n

private lemma EN_eq_integral (N : ℕ) {t : ℝ} (ht : 0 < t) :
    EN N t = ∫ x, ((phi x : ℝ) : ℂ) * Del N x t := by
  have hterm : ∀ n ∈ Finset.range (N + 1),
      Integrable (fun x => ((phi x : ℝ) : ℂ) * (((cc n x t : ℝ) : ℂ) * a n t)) := by
    intro n _
    have := (Complex.ofRealCLM.integrable_comp (integrable_phi_cc n t)).mul_const (a n t)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Complex.ofRealCLM_apply]; push_cast; ring
  have hfun : (fun x => ((phi x : ℝ) : ℂ) * Del N x t) = fun x => ∑ n ∈ Finset.range (N + 1),
      ((phi x : ℝ) : ℂ) * (((cc n x t : ℝ) : ℂ) * a n t) := by
    funext x; unfold Del; rw [Finset.mul_sum]
  rw [hfun, integral_finsetSum _ hterm]
  unfold EN
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term, a_zero]
  · have h1 : (fun x => ((phi x : ℝ) : ℂ) * (((cc n x t : ℝ) : ℂ) * a n t)) =
        fun x => ((phi x * cc n x t : ℝ) : ℂ) * a n t := by
      funext x; push_cast; ring
    rw [h1, integral_mul_const, integral_complex_ofReal, integral_phi_cc hn ht]
    rfl

/-- Cauchy–Schwarz against the probability density `φ`. -/
private lemma norm_EN_sq_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖EN N t‖ ^ 2 ≤ ∫ x, phi x * ‖Del N x t‖ ^ 2 := by
  have hDm : Measurable (fun x => ‖Del N x t‖) := (measurable_Del N t).norm
  have hi1 : Integrable (fun x => phi x * ‖Del N x t‖) := by
    refine (integrable_phi.mul_const (Bd N)).mono'
      (continuous_phi.measurable.mul hDm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_Del_le N x t) (phi_nonneg x)
  have hi2 : Integrable (fun x => phi x * ‖Del N x t‖ ^ 2) := by
    refine (integrable_phi.mul_const (Bd N ^ 2)).mono'
      (continuous_phi.measurable.mul (hDm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_Del_le N x t) 2)
      (phi_nonneg x)
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, phi x * ‖Del N x t‖ := ⟨_, rfl⟩
  have hEN : ‖EN N t‖ ≤ c := by
    rw [EN_eq_integral N ht, hc]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg x)]
  have hvar : 0 ≤ ∫ x, phi x * (‖Del N x t‖ - c) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (phi_nonneg x) (sq_nonneg _)
  have hexpand : ∫ x, phi x * (‖Del N x t‖ - c) ^ 2 = (∫ x, phi x * ‖Del N x t‖ ^ 2) - c ^ 2 := by
    have h1 : (fun x => phi x * (‖Del N x t‖ - c) ^ 2) = fun x =>
        (phi x * ‖Del N x t‖ ^ 2 - 2 * c * (phi x * ‖Del N x t‖)) + c ^ 2 * phi x := by
      funext x; ring
    have hi3 : Integrable (fun x => phi x * ‖Del N x t‖ ^ 2 - 2 * c * (phi x * ‖Del N x t‖)) :=
      hi2.sub (hi1.const_mul _)
    rw [h1, integral_add hi3 (integrable_phi.const_mul _),
      integral_sub hi2 (hi1.const_mul _), integral_const_mul, integral_const_mul, integral_phi, ← hc]
    ring
  have : ‖EN N t‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hEN 2
  linarith

/- ### Section 7: `Δ(x,·)` is an interval-cut Dirichlet polynomial -/

private noncomputable def al (x : ℝ) : ℝ := min 1 (Real.exp (-x))
private noncomputable def be (x : ℝ) : ℝ := max 1 (Real.exp (-x))

private lemma al_pos (x : ℝ) : 0 < al x := lt_min one_pos (Real.exp_pos _)
private lemma al_le_be (x : ℝ) : al x ≤ be x := min_le_max

private lemma ite_sub_ite_eq (p q t : ℝ) (hpq : p ≤ q) :
    ((if p ≤ t then (1:ℝ) else 0) - (if q ≤ t then 1 else 0)) =
      (Set.Ico p q).indicator (fun _ => (1:ℝ)) t := by
  rcases le_or_gt p t with h1 | h1 <;> rcases le_or_gt q t with h2 | h2
  · rw [if_pos h1, if_pos h2, Set.indicator_of_notMem (fun h => (not_lt.2 h2) h.2)]; norm_num
  · rw [if_pos h1, if_neg (not_le.2 h2), Set.indicator_of_mem (show t ∈ Set.Ico p q from ⟨h1, h2⟩)]; norm_num
  · exfalso; linarith
  · rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2),
      Set.indicator_of_notMem (fun h => (not_le.2 h1) h.1)]; norm_num

private lemma ind_mul (S : Set ℝ) (f : ℝ → ℂ) (t : ℝ) :
    ((S.indicator (fun _ => (1:ℝ)) t : ℝ) : ℂ) * f t = S.indicator f t := by
  by_cases h : t ∈ S <;> simp [h]

private lemma cc_mul_a (n : ℕ) (x t : ℝ) :
    ((cc n x t : ℝ) : ℂ) * a n t = (if x ≤ 0 then (1:ℂ) else -1) *
      (Set.Ico (2 * Real.pi * n * al x) (2 * Real.pi * n * be x)).indicator (a n) t := by
  have hp : 0 ≤ 2 * Real.pi * n := by positivity
  unfold cc al be
  by_cases hx : x ≤ 0
  · have he : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    rw [if_pos hx, min_eq_left he, max_eq_right he, mul_one, one_mul,
      ite_sub_ite_eq _ _ t (le_mul_of_one_le_right hp he), ind_mul]
  · have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [if_neg hx, min_eq_right he, max_eq_left he, mul_one,
      show ((if 2 * Real.pi * n ≤ t then (1:ℝ) else 0) -
          (if 2 * Real.pi * n * Real.exp (-x) ≤ t then 1 else 0)) =
        -((if 2 * Real.pi * n * Real.exp (-x) ≤ t then (1:ℝ) else 0) -
          (if 2 * Real.pi * n ≤ t then 1 else 0)) by ring,
      ite_sub_ite_eq _ _ t (mul_le_of_le_one_right hp he), Complex.ofReal_neg, neg_mul, ind_mul,
      neg_one_mul]

private lemma norm_Del_eq_F (N : ℕ) (x : ℝ) {T t : ℝ} (htT : t ≤ T) :
    ‖Del N x t‖ = ‖F (al x) (be x) (min N ⌊T / (2 * Real.pi * al x)⌋₊) t‖ := by
  have hsum : Del N x t = (if x ≤ 0 then (1:ℂ) else -1) * ∑ n ∈ Finset.range (N + 1),
      (Set.Ico (2 * Real.pi * n * al x) (2 * Real.pi * n * be x)).indicator (a n) t := by
    unfold Del; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => cc_mul_a n x t
  have hσ : ‖(if x ≤ 0 then (1:ℂ) else -1)‖ = 1 := by split_ifs <;> simp
  rw [hsum, norm_mul, hσ, one_mul]
  congr 1
  unfold F
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_range]
    have := min_le_left N ⌊T / (2 * Real.pi * al x)⌋₊
    omega
  · intro n hn hn'
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn'
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hK : ⌊T / (2 * Real.pi * al x)⌋₊ < n := by omega
      have hK' := (Nat.floor_lt' (by omega)).1 hK
      have hα := al_pos x
      rw [div_lt_iff₀ (by positivity)] at hK'
      exact Set.indicator_of_notMem (fun h => by
        have := h.1
        nlinarith) _

/-- Mean square of `Δ(x,·)` over `[2π, T]`. -/
private lemma Del_sq_bound (N : ℕ) (x : ℝ) {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ≤
      27 * Real.exp (5 * |x|) * (T * (Real.log T + 1) ^ 3) := by
  set M := min N ⌊T / (2 * Real.pi * al x)⌋₊ with hMdef
  have hcongr : ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 =
      ∫ t in (2 * Real.pi)..T, ‖F (al x) (be x) M t‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [norm_Del_eq_F N x ht.2]
  rw [hcongr]
  have hT1 : 1 ≤ T := by linarith [Real.pi_gt_three]
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hu1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hRHS0 : 0 ≤ 27 * Real.exp (5 * |x|) * (T * (Real.log T + 1) ^ 3) := by positivity
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · calc ∫ t in (2 * Real.pi)..T, ‖F (al x) (be x) M t‖ ^ 2 = 0 := by simp [F, hM0]
      _ ≤ _ := hRHS0
  · refine (MV_indicator (al_le_be x) hMpos hT).trans ?_
    have hsq := sum_divFn_sq_le hMpos
    have hαpos := al_pos x
    set u := Real.exp |x| with hu
    set ℓ := Real.log T + 1 with hℓ
    set m : ℝ := (M : ℝ) with hm
    have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast hMpos
    have hαu : 1 ≤ al x * u := by
      unfold al
      rcases min_choice 1 (Real.exp (-x)) with h | h <;> rw [h]
      · linarith
      · rw [hu, ← Real.exp_add]; exact Real.one_le_exp (by linarith [le_abs_self x])
    have hβα : be x - al x ≤ u := by
      have : be x ≤ u := max_le hu1 (Real.exp_le_exp.2 (neg_le_abs x))
      linarith
    have hmK : m ≤ T * u / (2 * Real.pi) := by
      have h1 : m ≤ (⌊T / (2 * Real.pi * al x)⌋₊ : ℝ) := by
        rw [hm]; exact_mod_cast min_le_right _ _
      have h2 : (⌊T / (2 * Real.pi * al x)⌋₊ : ℝ) ≤ T / (2 * Real.pi * al x) :=
        Nat.floor_le (by positivity)
      have h3 : T / (2 * Real.pi * al x) ≤ T * u / (2 * Real.pi) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hαu (by positivity : 0 ≤ T * (2 * Real.pi))
        nlinarith
      linarith
    have hL' : Real.log (2 * m) + 1 ≤ ℓ * u := by
      have h2m : 2 * m ≤ T * u := by
        have : T * u / (2 * Real.pi) ≤ T * u / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
        linarith
      have hlog : Real.log (2 * m) ≤ Real.log T + |x| := by
        have := Real.log_le_log (by positivity) h2m
        rwa [Real.log_mul hT0.ne' (by positivity), hu, Real.log_exp] at this
      have hux : |x| + 1 ≤ u := Real.add_one_le_exp |x|
      have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hux (by linarith : (0:ℝ) ≤ ℓ),
        mul_le_mul_of_nonneg_right hℓ1 (abs_nonneg x)]
    have hL'1 : 1 ≤ Real.log (2 * m) + 1 := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 * m by linarith); linarith
    have hsq' : ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 ≤ m * (Real.log (2 * m) + 1) ^ 3 := by
      refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      refine pow_le_pow_left₀ ?_ ?_ 3
      · have := Real.log_nonneg (show (1:ℝ) ≤ m by linarith); linarith
      · have := Real.log_le_log (by linarith) (show m ≤ 2 * m by linarith); linarith
    have hcube : (Real.log (2 * m) + 1) ^ 3 ≤ (ℓ * u) ^ 3 := pow_le_pow_left₀ (by linarith) hL' 3
    have hsum0 : 0 ≤ ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 :=
      Finset.sum_nonneg fun n _ => sq_nonneg _
    have h80 : u + 80 / Real.pi ≤ 27 * u := by
      have : 80 / Real.pi ≤ 26 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
      linarith
    have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; linarith
    calc 2 * Real.pi * (be x - al x) * ∑ n ∈ Finset.Icc 1 M, divFn n ^ 2 +
          160 * m * (Real.log (2 * m) + 1) ^ 3
        ≤ 2 * Real.pi * u * (m * (Real.log (2 * m) + 1) ^ 3) +
          160 * m * (Real.log (2 * m) + 1) ^ 3 := by
          gcongr
      _ = (2 * Real.pi * u + 160) * m * (Real.log (2 * m) + 1) ^ 3 := by ring
      _ ≤ (2 * Real.pi * u + 160) * (T * u / (2 * Real.pi)) * (ℓ * u) ^ 3 := by
          gcongr
      _ = (u + 80 / Real.pi) * (u ^ 4 * T * ℓ ^ 3) := by
          field_simp; ring
      _ ≤ (27 * u) * (u ^ 4 * T * ℓ ^ 3) := mul_le_mul_of_nonneg_right h80 (by positivity)
      _ = 27 * Real.exp (5 * |x|) * (T * ℓ ^ 3) := by
          rw [show 5 * |x| = ((5:ℕ):ℝ) * |x| by norm_num, Real.exp_nat_mul, ← hu]; ring

/- ### Section 8: Fubini -/

private lemma fubini_step (N : ℕ) {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    IntervalIntegrable (fun t => ∫ x, phi x * ‖Del N x t‖ ^ 2) volume (2 * Real.pi) T ∧
    ∫ t in (2 * Real.pi)..T, ∫ x, phi x * ‖Del N x t‖ ^ 2 =
      ∫ x, phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ∧
    Integrable (fun x => phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2) := by
  have hle : 2 * Real.pi ≤ T := hT
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (2 * Real.pi) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let f : ℝ → ℝ → ℝ := fun t x => phi x * ‖Del N x t‖ ^ 2
  have hmeas : Measurable (Function.uncurry f) := by
    have h1 : Measurable (fun p : ℝ × ℝ => phi p.2) := continuous_phi.measurable.comp measurable_snd
    have h2 : Measurable (fun p : ℝ × ℝ => ‖Del N p.2 p.1‖ ^ 2) :=
      ((measurable_Del_joint N).norm).pow_const 2
    exact h1.mul h2
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (2 * Real.pi) T)).prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => (Bd N ^ 2) * phi p.2)
        ((volume.restrict (Set.Ioc (2 * Real.pi) T)).prod volume) :=
      (integrable_const (Bd N ^ 2)).mul_prod integrable_phi
    refine hb.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖phi p.2 * ‖Del N p.2 p.1‖ ^ 2‖ ≤ Bd N ^ 2 * phi p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg _) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_Del_le N _ _) 2)
      (phi_nonneg _)
  have hswap := integral_integral_swap hint
  have hL := hint.integral_prod_left
  have hR := hint.integral_prod_right
  have hinner : ∀ x, ∫ t in Set.Ioc (2 * Real.pi) T, f t x =
      phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 := by
    intro x
    rw [intervalIntegral.integral_of_le hle]
    exact integral_const_mul _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hL
  · rw [intervalIntegral.integral_of_le hle]
    refine hswap.trans ?_
    exact integral_congr_ae (Eventually.of_forall hinner)
  · exact hR.congr (Eventually.of_forall hinner)

/- ### Section 9: Truncation of the tail `n > N` -/

private lemma sum_inv_sq_tail {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, 1 / ((k : ℝ) + N + 1) ^ 2 ≤ 1 / (N : ℝ) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have key : ∀ K : ℕ, ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + N + 1) ^ 2 ≤
      1 / (N : ℝ) - 1 / ((K : ℝ) + N) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hp : (0:ℝ) < (K:ℝ) + N := by positivity
      have h1 : 1 / ((K : ℝ) + N + 1) ^ 2 ≤ 1 / ((K : ℝ) + N) - 1 / (((K + 1 : ℕ) : ℝ) + N) := by
        have e : 1 / ((K : ℝ) + N) - 1 / (((K + 1 : ℕ) : ℝ) + N) =
            1 / (((K : ℝ) + N) * ((K : ℝ) + N + 1)) := by
          push_cast; field_simp; ring
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
  refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun K => ?_
  have hK : 0 ≤ 1 / ((K : ℝ) + N) := by positivity
  linarith [key K]

private lemma term_bound {T t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {n : ℕ}
    (hn : Real.exp 12 * T ≤ n) : ‖term n t‖ ≤ T ^ 3 / (n : ℝ) ^ 2 := by
  have hT0 : 0 < T := lt_of_lt_of_le ht0 htT
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hy : Real.exp 12 ≤ 2 * Real.pi * n / t := by
    rw [le_div_iff₀ ht0]
    have h1 : Real.exp 12 * t ≤ Real.exp 12 * T := mul_le_mul_of_nonneg_left htT (Real.exp_pos _).le
    have h2 : (n:ℝ) ≤ 2 * Real.pi * n := by nlinarith [Real.pi_gt_three]
    linarith
  have hy1 : 1 < 2 * Real.pi * n / t :=
    lt_of_lt_of_le (by linarith [Real.add_one_le_exp (12:ℝ)] : (1:ℝ) < Real.exp 12) hy
  have hW : W (2 * Real.pi * n / t) = -V (2 * Real.pi * n / t) := by
    unfold W; rw [if_neg (not_le.2 hy1)]; ring
  unfold term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hW, abs_neg, abs_of_nonneg (V_nonneg _)]
  have hV := V_le_inv_cube hy
  have ha : ‖a n t‖ ≤ n := (norm_a_le n t).trans (divFn_le_self n)
  calc V (2 * Real.pi * n / t) * ‖a n t‖ ≤ 1 / (2 * Real.pi * n / t) ^ 3 * n :=
        mul_le_mul hV ha (norm_nonneg _) (by positivity)
    _ = t ^ 3 / ((2 * Real.pi) ^ 3 * (n:ℝ) ^ 2) := by field_simp
    _ ≤ T ^ 3 / (n:ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : t ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ ht0.le htT 3
        have h2 : (1:ℝ) ≤ (2 * Real.pi) ^ 3 := one_le_pow₀ (by linarith [Real.pi_gt_three])
        calc t ^ 3 * (n:ℝ) ^ 2 ≤ T ^ 3 * (n:ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ T ^ 3 * ((2 * Real.pi) ^ 3 * (n:ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h2) (by positivity)

private lemma E_split {T : ℝ} (hT1 : 1 ≤ T) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    Summable (fun n => term n t) ∧ ‖E t - EN ⌈Real.exp 12 * T ^ 3⌉₊ t‖ ≤ 1 := by
  set N := ⌈Real.exp 12 * T ^ 3⌉₊ with hN
  have hT0 : 0 < T := by linarith
  have hNge : Real.exp 12 * T ^ 3 ≤ N := Nat.le_ceil _
  have hT3 : T ≤ T ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hT1 : (1:ℝ) ≤ T ^ 2) hT0.le]
  have hN1 : 1 ≤ N := by
    have : (1:ℝ) ≤ N := le_trans
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hT1)) hNge
    exact_mod_cast this
  have hNT3 : T ^ 3 ≤ N :=
    le_trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))) hNge
  have hbound : ∀ k : ℕ, ‖term (k + (N + 1)) t‖ ≤ T ^ 3 * (1 / ((k : ℝ) + N + 1) ^ 2) := by
    intro k
    have hk : Real.exp 12 * T ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      have : Real.exp 12 * T ≤ Real.exp 12 * T ^ 3 :=
        mul_le_mul_of_nonneg_left hT3 (Real.exp_pos _).le
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    refine (term_bound ht0 htT hk).trans (le_of_eq ?_)
    push_cast; ring
  have hgs : Summable (fun k : ℕ => T ^ 3 * (1 / ((k : ℝ) + N + 1) ^ 2)) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff (N + 1)).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine this.congr fun k => ?_
    push_cast; ring
  have hts : Summable (fun k => term (k + (N + 1)) t) := Summable.of_norm_bounded hgs hbound
  have hs : Summable (fun n => term n t) := (summable_nat_add_iff (N + 1)).1 hts
  refine ⟨hs, ?_⟩
  have hE : E t = ∑' n, term n t := rfl
  have hEN : EN N t = ∑ n ∈ Finset.range (N + 1), term n t := rfl
  have heq : E t - EN N t = ∑' k, term (k + (N + 1)) t := by
    rw [hE, hEN, ← hs.sum_add_tsum_nat_add (N + 1)]; ring
  have hns : Summable (fun k => ‖term (k + (N + 1)) t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgs
  rw [heq]
  calc ‖∑' k, term (k + (N + 1)) t‖ ≤ ∑' k, ‖term (k + (N + 1)) t‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : ℕ, T ^ 3 * (1 / ((k : ℝ) + N + 1) ^ 2) := Summable.tsum_le_tsum hbound hns hgs
    _ = T ^ 3 * ∑' k : ℕ, 1 / ((k : ℝ) + N + 1) ^ 2 := tsum_mul_left
    _ ≤ T ^ 3 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail hN1) (by positivity)
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact hNT3

/- ### Section 10: Assembly -/

private noncomputable def Kc : ℝ := ∫ x, phi x * (27 * Real.exp (5 * |x|))

private lemma integrable_phi_exp : Integrable (fun x => phi x * (27 * Real.exp (5 * |x|))) := by
  have key : ∀ x : ℝ, Real.exp (-x ^ 2 / 4) * Real.exp (5 * |x|) ≤
      Real.exp 25 * (Real.exp (-(x - 10) ^ 2 / 4) + Real.exp (-(x + 10) ^ 2 / 4)) := by
    intro x
    rw [← Real.exp_add, mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have : -x ^ 2 / 4 + 5 * x = 25 + -(x - 10) ^ 2 / 4 := by ring
      rw [this]; linarith [Real.exp_pos (25 + -(x + 10) ^ 2 / 4)]
    · rw [abs_of_nonpos hx]
      have : -x ^ 2 / 4 + 5 * -x = 25 + -(x + 10) ^ 2 / 4 := by ring
      rw [this]; linarith [Real.exp_pos (25 + -(x - 10) ^ 2 / 4)]
  have hg : Integrable (fun x => 27 / (2 * Real.sqrt Real.pi) * (Real.exp 25 *
      (Real.exp (-(x - 10) ^ 2 / 4) + Real.exp (-(x + 10) ^ 2 / 4)))) :=
    (((integrable_gauss4.comp_sub_right 10).add (integrable_gauss4.comp_add_right 10)).const_mul
      _).const_mul _
  have hcont : Continuous (fun x => phi x * (27 * Real.exp (5 * |x|))) :=
    continuous_phi.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)))
  refine hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hpos := sqrt_pi_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_nonneg x) (by positivity))]
  unfold phi
  have h := key x
  calc Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi) * (27 * Real.exp (5 * |x|))
      = 27 / (2 * Real.sqrt Real.pi) * (Real.exp (-x ^ 2 / 4) * Real.exp (5 * |x|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma Kc_nonneg : 0 ≤ Kc :=
  integral_nonneg fun x => mul_nonneg (phi_nonneg x) (by positivity)

private lemma main_bound {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    IntervalIntegrable (fun t => ‖E t‖ ^ 2) volume (2 * Real.pi) T ∧
    ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 ≤ 2 * Kc * (T * (Real.log T + 1) ^ 3) + 2 * T := by
  have hT1 : 1 ≤ T := by linarith [Real.pi_gt_three]
  have h2pi : 0 < 2 * Real.pi := by positivity
  set N := ⌈Real.exp 12 * T ^ 3⌉₊ with hN
  have hmem : ∀ t ∈ Set.Ioc (2 * Real.pi) T, 0 < t ∧ t ≤ T :=
    fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hEm : AEStronglyMeasurable E (volume.restrict (Set.Ioc (2 * Real.pi) T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k t => ∑ n ∈ Finset.range k, term n t)
      (fun k => (Finset.measurable_sum _ fun n _ => measurable_term n).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    obtain ⟨h0, h1⟩ := hmem t ht
    exact (E_split hT1 h0 h1).1.hasSum.tendsto_sum_nat
  have hdecomp : ∀ t, ‖E t‖ ≤ ‖EN N t‖ + ‖E t - EN N t‖ := fun t => by
    calc ‖E t‖ = ‖EN N t + (E t - EN N t)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have hEb : ∀ t ∈ Set.Ioc (2 * Real.pi) T, ‖E t‖ ≤ Bd N + 1 := by
    intro t ht
    obtain ⟨h0, h1⟩ := hmem t ht
    linarith [(E_split hT1 h0 h1).2, norm_EN_le N t, hdecomp t]
  have hInt : IntervalIntegrable (fun t => ‖E t‖ ^ 2) volume (2 * Real.pi) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (hEm.norm.pow 2) ((Bd N + 1) ^ 2) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hEb t ht) 2
  refine ⟨hInt, ?_⟩
  have hENint : IntervalIntegrable (fun t => ‖EN N t‖ ^ 2) volume (2 * Real.pi) T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((measurable_EN N).norm.pow_const 2).aestronglyMeasurable (Bd N ^ 2)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_EN_le N t) 2
  obtain ⟨hFint, hFeq, hFint2⟩ := fubini_step N hT
  have hi : ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 ≤
      ∫ t in (2 * Real.pi)..T, (2 * ‖EN N t‖ ^ 2 + 2) := by
    refine intervalIntegral.integral_mono_on hT hInt
      ((hENint.const_mul 2).add intervalIntegrable_const) fun t ht => ?_
    have h0 : 0 < t := by linarith [ht.1]
    have h2 := (E_split hT1 h0 ht.2).2
    have h4 : ‖E t‖ ^ 2 ≤ (‖EN N t‖ + ‖E t - EN N t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdecomp t) 2
    nlinarith [sq_nonneg (‖EN N t‖ - ‖E t - EN N t‖), norm_nonneg (E t - EN N t)]
  have hii : ∫ t in (2 * Real.pi)..T, (2 * ‖EN N t‖ ^ 2 + 2) =
      2 * (∫ t in (2 * Real.pi)..T, ‖EN N t‖ ^ 2) + 2 * (T - 2 * Real.pi) := by
    rw [intervalIntegral.integral_add (hENint.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hiii : ∫ t in (2 * Real.pi)..T, ‖EN N t‖ ^ 2 ≤
      ∫ t in (2 * Real.pi)..T, ∫ x, phi x * ‖Del N x t‖ ^ 2 :=
    intervalIntegral.integral_mono_on hT hENint hFint fun t ht =>
      norm_EN_sq_le N (by linarith [ht.1])
  have hv : ∫ x, phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ≤
      Kc * (T * (Real.log T + 1) ^ 3) := by
    unfold Kc
    rw [← integral_mul_const]
    refine integral_mono hFint2 (integrable_phi_exp.mul_const _) fun x => ?_
    show phi x * ∫ t in (2 * Real.pi)..T, ‖Del N x t‖ ^ 2 ≤
      phi x * (27 * Real.exp (5 * |x|)) * (T * (Real.log T + 1) ^ 3)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Del_sq_bound N x hT) (phi_nonneg x)
  rw [hFeq] at hiii
  have hpi : 0 ≤ 2 * Real.pi := h2pi.le
  linarith

theorem C1_meanSquare :
    (∀ T : ℝ, 2 * Real.pi ≤ T →
      IntervalIntegrable (fun t => ‖E t‖ ^ 2) MeasureTheory.volume (2 * Real.pi) T) ∧
    (fun T : ℝ => ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2) =o[Filter.atTop]
      (fun T : ℝ => T * Real.log T ^ 4) := by
  refine ⟨fun T hT => (main_bound hT).1, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hK := Kc_nonneg
  filter_upwards [eventually_ge_atTop (max (2 * Real.pi) (Real.exp (max 1 ((16 * Kc + 2) / c))))]
    with T hT
  have hT2 : 2 * Real.pi ≤ T := le_of_max_le_left hT
  have hTR : Real.exp (max 1 ((16 * Kc + 2) / c)) ≤ T := le_of_max_le_right hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTR
  have hlog : max 1 ((16 * Kc + 2) / c) ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hTR
  have hL1 : 1 ≤ Real.log T := le_trans (le_max_left _ _) hlog
  have hLc : (16 * Kc + 2) / c ≤ Real.log T := le_trans (le_max_right _ _) hlog
  obtain ⟨_, hb⟩ := main_bound hT2
  have hnn : 0 ≤ ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT2 (fun t _ => sq_nonneg _)
  show ‖∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2‖ ≤ c * ‖T * Real.log T ^ 4‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
    abs_of_nonneg (mul_nonneg hT0.le (by positivity))]
  have h1 : (Real.log T + 1) ^ 3 ≤ 8 * Real.log T ^ 3 := by
    have := pow_le_pow_left₀ (by linarith) (show Real.log T + 1 ≤ 2 * Real.log T by linarith) 3
    linarith [show (2 * Real.log T) ^ 3 = 8 * Real.log T ^ 3 by ring]
  have h2 : 16 * Kc + 2 ≤ Real.log T * c := (div_le_iff₀ hc).1 hLc
  have h3 : 1 ≤ Real.log T ^ 3 := one_le_pow₀ hL1
  calc ∫ t in (2 * Real.pi)..T, ‖E t‖ ^ 2 ≤ 2 * Kc * (T * (Real.log T + 1) ^ 3) + 2 * T := hb
    _ ≤ 2 * Kc * (T * (8 * Real.log T ^ 3)) + 2 * T * Real.log T ^ 3 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hT0.le) (by positivity)
        · exact le_mul_of_one_le_right (by positivity) h3
    _ = T * Real.log T ^ 3 * (16 * Kc + 2) := by ring
    _ ≤ T * Real.log T ^ 3 * (Real.log T * c) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hT0.le (by positivity))
    _ = c * (T * Real.log T ^ 4) := by ring


/- ### Model definitions and integrability lemmas, copied (with `private` dropped and
  a few unused lemmas omitted) from `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.R1.H1.lean`
  (Section 2 there; itself from the merged proof `proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean`;
  credit to its author). -/

/- ### Section 2: Model Definitions, Unimodularity, and Indicator Integrals -/

noncomputable def chi2 (t : ℝ) : ℂ :=
  (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2

noncomputable def dirTerm (n : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))

noncomputable def dirPoly (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊, dirTerm n t

noncomputable def modelM (t : ℝ) : ℂ :=
  dirPoly t + chi2 t * star (dirPoly t)

lemma cpow_ofReal_pos_conj {r : ℝ} (hr : 0 < r) (z : ℂ) :
    star ((r : ℂ) ^ z) = (r : ℂ) ^ (star z) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0,
    Complex.star_def, ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hr.le,
    Complex.conj_ofReal]

lemma Gammaℝ_conj (s : ℂ) :
    star (Complex.Gammaℝ s) = Complex.Gammaℝ (star s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, star_mul',
    cpow_ofReal_pos_conj Real.pi_pos, Complex.star_def, ← Complex.Gamma_conj]
  simp only [map_div₀, map_neg, map_ofNat]

lemma Gammaℝ_half_add_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ)) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp

lemma Gammaℝ_half_sub_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp

lemma Gammaℝ_half_sub_eq_star (t : ℝ) :
    Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) =
      star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  rw [Gammaℝ_conj]
  congr 1
  simp [sub_eq_add_neg]

lemma norm_chi2 (t : ℝ) : ‖chi2 t‖ = 1 := by
  unfold chi2
  rw [norm_pow, norm_div, Gammaℝ_half_sub_eq_star, norm_star,
    div_self (norm_ne_zero_iff.mpr (Gammaℝ_half_add_I_ne_zero t)), one_pow]

lemma continuous_Gammaℝ_half_add_I :
    Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  have h1 : Continuous (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  unfold Complex.Gammaℝ
  refine Continuous.mul ?_ ?_
  · refine Continuous.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun_prop
  · rw [continuous_iff_continuousAt]
    intro t
    have hre : (0 : ℝ) < (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2).re := by
      simp
    have hne : ∀ m : ℕ, ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 ≠ -m := by
      intro m heq
      have := congrArg Complex.re heq
      simp at this
      linarith
    exact ContinuousAt.comp (g := Complex.Gamma) (Complex.continuousAt_Gamma _ hne)
      (by fun_prop : ContinuousAt (fun u : ℝ => ((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2) t)

lemma continuous_chi2 : Continuous chi2 := by
  have hadd := continuous_Gammaℝ_half_add_I
  have hsub : Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) := by
    have : (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) =
        fun t : ℝ => star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) :=
      funext Gammaℝ_half_sub_eq_star
    rw [this]
    exact continuous_star.comp hadd
  unfold chi2
  exact (hsub.div hadd Gammaℝ_half_add_I_ne_zero).pow 2

lemma norm_sq_modelM (t : ℝ) :
    ‖modelM t‖ ^ 2 = 2 * ‖dirPoly t‖ ^ 2 + 2 * (star (chi2 t) * dirPoly t ^ 2).re := by
  unfold modelM
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    show star (dirPoly t) = (starRingEnd ℂ) (dirPoly t) from rfl, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq (chi2 t), norm_chi2, one_pow, one_mul,
    Complex.normSq_eq_norm_sq (dirPoly t)]
  have hcross : dirPoly t * (starRingEnd ℂ) (chi2 t * (starRingEnd ℂ) (dirPoly t)) =
      star (chi2 t) * dirPoly t ^ 2 := by
    simp only [map_mul, Complex.star_def, starRingEnd_self_apply]
    ring
  rw [hcross]
  ring

lemma dirTerm_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    dirTerm n t = ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold dirTerm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogn]
  have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

lemma continuous_dirTerm {n : ℕ} (hn : 1 ≤ n) : Continuous (dirTerm n) := by
  have heq : dirTerm n = fun t : ℝ => ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) :=
    funext (dirTerm_eq_exp hn)
  rw [heq]
  fun_prop

lemma dirTerm_mul_star {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * star (dirTerm n t) =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

lemma dirTerm_mul_dirTerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * dirTerm n t =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne']
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

lemma intervalIntegrable_indicator_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) (a c T : ℝ) (hcT : c ≤ T) :
    IntervalIntegrable (Set.indicator (Set.Ici a) f) volume c T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcT]
  exact (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    measurableSet_Ici

lemma dirPoly_eq_sum_indicator {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    dirPoly t = ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
      Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsub : Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊ ⊆ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (div_le_div_of_nonneg_right htT h2pi.le))⟩
  unfold dirPoly
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : n ≤ ⌊t / (2 * Real.pi)⌋₊ := (Finset.mem_Icc.mp hn).2
    have hle : (n : ℝ) ≤ t / (2 * Real.pi) := (Nat.le_floor_iff (div_nonneg ht0 h2pi.le)).mp hn2
    have hmem : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici]
      have := (le_div_iff₀ h2pi).mp hle
      linarith
    rw [Set.indicator_of_mem hmem]
  · intro n _ hnot
    have hgt : ⌊t / (2 * Real.pi)⌋₊ < n := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exfalso; have := (Finset.mem_Icc.mp ‹_›).1; omega
      · exact h2
    have hnotmem : t ∉ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici, not_le]
      have hlt : t / (2 * Real.pi) < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
      have := (div_lt_iff₀ h2pi).mp hlt
      linarith
    rw [Set.indicator_of_notMem hnotmem]

lemma indicator_Ici_mul_indicator_Ici {a b : ℝ} (f g : ℝ → ℂ) (t : ℝ) :
    Set.indicator (Set.Ici a) f t * Set.indicator (Set.Ici b) g t =
      Set.indicator (Set.Ici (max a b)) (fun u => f u * g u) t := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t
  · have hmax : max a b ≤ t := max_le ha hb
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => hb ((le_max_right a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => ha ((le_max_left a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => ha ((le_max_left a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]

lemma intervalIntegrable_dirPoly {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable dirPoly volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ n ∈ Finset.Icc 1 N, Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t)
      volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    exact intervalIntegrable_indicator_Ici (continuous_dirTerm (Finset.mem_Icc.mp hn).1) _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  exact (dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2).symm

lemma intervalIntegrable_norm_sq_dirPoly {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable (fun t => ‖dirPoly t‖ ^ 2) volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
          (fun u => (dirTerm m u * star (dirTerm n u)).re) t) volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun m hm =>
      intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    have hcont : Continuous (fun u => (dirTerm m u * star (dirTerm n u)).re) :=
      Complex.continuous_re.comp ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
        (continuous_star.comp (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
    exact intervalIntegrable_indicator_Ici hcont _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  dsimp only
  have hD := dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2
  rw [norm_sq_eq_mul_star_re, hD, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hstar : star (Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t) =
      Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (fun u => star (dirTerm n u)) t := by
    by_cases h : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) <;> simp [Set.indicator, h]
  rw [hstar, indicator_Ici_mul_indicator_Ici]
  by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
    simp [Set.indicator, h]

lemma intervalIntegrable_cross {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable (fun t => (star (chi2 t) * dirPoly t ^ 2).re) volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
          (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) t) volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun m hm =>
      intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    have hcont : Continuous (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) :=
      Complex.continuous_re.comp ((continuous_star.comp continuous_chi2).mul
        ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
          (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
    exact intervalIntegrable_indicator_Ici hcont _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  dsimp only
  have hD := dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2
  rw [hD, sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [indicator_Ici_mul_indicator_Ici]
  by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
    simp [Set.indicator, h]

/- ### Exports for the H1 assembly -/

theorem E_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (W (2 * Real.pi * n / t) : ℂ) * a n t) :=
  (E_split (T := max 1 t) (le_max_left _ _) ht (le_max_right _ _)).1

theorem a_zero' (t : ℝ) : a 0 t = 0 := a_zero t


end C1

/- ===== B4.lean (contains A.lean, B2.lean, B5.lean verbatim) and B1.lean beyond A ===== -/
section AFEComponents

-- ===== copied from B2.lean =====

/- B2: polynomial growth of ζ in the strip -3 ≤ Re z ≤ 4, |Im z| ≥ 1.
Vendored pieces (copied verbatim):
* explicit vertical Stirling formula: proofs/DirichletDivisorProblem.divisor_error_hardy.lean (lines 1020-1368, HardyOmegaFC.Vendor.Stirling);
* Euler–Maclaurin representation of ζ (PrimeNumberTheoremAnd port) and the bounds
  norm_riemannZeta_le_of_re_pos / norm_riemannZeta_sub_one_le: proofs/DensityHypothesis.guth_maynard_zero_density.R2.H1.lean (lines 1069-1969);
* zeta_eq_chi_mul / norm_cos_le_exp_im adapted from proofs/DirichletDivisorProblem.divisor_error_hardy.lean and DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H1.lean. -/

-- ===== from HardyOmegaFC.Vendor.HeatFlowStirling =====
section

/-
# Heat-flow D4d-2: an explicit vertical Stirling bound, uniform in the real part

HB (arXiv:2610.12803, main.tex:300-319, eq. (vertical-stirling)): for `v₀ = |Im z| > 1`,

  `Γ(z) = exp((z − 1/2) Log z − z + ½ log(2π) + θ(z))`,   `|θ(z)| < 1/(12(v₀ − 1))`,

uniformly in `Re z`, including its unbounded negative tail. HB get `θ` from fourth-order Euler-Maclaurin
on `Re z > 0` and continue it analytically. Here no continuation is needed:

* `θ(z) := 1/(12z) + Σ_{k≥0} h(z+k)`, where `g(w) = (w + 1/2)(Log(w+1) − Log w) − 1` (Gudermann's term)
  and `h(w) = g(w) − (1/(12w) − 1/(12(w+1))) = −(1/3) ∫₀¹ B₃(u)/(w+u)³ du` (`hT_eq_integral`, by an explicit
  antiderivative), so `θ = Σ g(z+k)` (third-order Euler-Maclaurin, one interval at a time).
* `|B₃| ≤ 1/16` on `[0,1]` and `∫ ((a+u)² + v²)^{−3/2} du` telescopes through `φ_v(s) = s/(v²√(s²+v²))`, so
  `‖θ(z)‖ ≤ 1/(12|v|) + 1/(24v²)` for every `z` with `v = Im z ≠ 0` (`norm_theta_le`), which is
  `< 1/(12(|v| − 1))` once `|v| > 1` (`norm_theta_lt`, HB's displayed bound).
* `Γ(z) = exp(...)` (`Gamma_eq_exp`) for every `z` off the real axis: summation by parts turns Euler's limit
  `Γ(z) = lim n^z n!/∏_{j≤n}(z+j)` (Mathlib `GammaSeq_tendsto_Gamma`) into the partial sums of `θ`, plus
  `log n! − (n+1/2) log n + n → ½ log(2π)` (Mathlib's Stirling) and `(z+n+1/2)(Log(z+n) − log n) → z`.

HB's intermediate display `|θ| ≤ 1/(12v₀) + (1/360 + π/240)/v₀³` (fourth order) is NOT proved here; only the
conclusion `|θ| < 1/(12(v₀ − 1))` that HB carry forward, and the weaker-by-one-order `1/(12|v|) + 1/(24v²)`.
`θ` here is a function (not just an existential), equal to HB's `θ` on the upper half-plane by uniqueness of
the continued `log Γ` branch, but that identification is not stated. `vertical_stirling` is HB's statement.

No hypotheses. Imports Mathlib only.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real Nat

namespace HardyOmegaFC.Vendor.Stirling

/-- The third Bernoulli polynomial `B₃(u) = u³ − 3u²/2 + u/2`. -/
noncomputable def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]

/-- Gudermann's term `g(w) = (w + 1/2)(Log(w+1) − Log w) − 1`. -/
noncomputable def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1

/-- `g(w)` minus its telescoping main part `1/(12w) − 1/(12(w+1))`. -/
noncomputable def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))

lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw

lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 := slitPlane_ne_zero (slit hw u)

/-- An antiderivative of `B₃(u)/(w+u)³` in `t = u`. -/
noncomputable def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop

lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

/-- `φ_v(s) = s / (v² √(s² + v²))`, an antiderivative of `(s² + v²)^{-3/2}`. -/
noncomputable def phi (v s : ℝ) : ℝ := s / (v ^ 2 * √(s ^ 2 + v ^ 2))

lemma hasDerivAt_phi {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (phi v) (1 / ((s ^ 2 + v ^ 2) * √(s ^ 2 + v ^ 2))) s := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (v ^ 2)
  have H := (hasDerivAt_id s).div ((hs.sqrt hq.ne').const_mul (v ^ 2))
    (by positivity)
  have hsq := Real.sq_sqrt hq.le
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · symm
    simp only [id]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [hsq]; ring
  all_goals simp [phi]

lemma abs_phi_le {v : ℝ} (hv : v ≠ 0) (s : ℝ) : |phi v s| ≤ 1 / v ^ 2 := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hv2 : 0 < v ^ 2 := by positivity
  have habs : |s| ≤ √(s ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi, abs_div, abs_of_pos (by positivity : 0 < v ^ 2 * √(s ^ 2 + v ^ 2)), div_le_div_iff₀
    (by positivity) hv2]
  nlinarith

lemma norm_integrand_le {w : ℂ} (hw : w.im ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
      * √((w.re + u) ^ 2 + w.im ^ 2))) := by
  have hq : 0 < (w.re + u) ^ 2 + w.im ^ 2 := by positivity
  have hn : ‖w + (u : ℂ)‖ = √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hcube : ‖w + (u : ℂ)‖ ^ 3 = ((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [hn, pow_succ, Real.sq_sqrt hq.le]
  rw [norm_div, norm_pow, hcube, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div (|B3 u|)]
  gcongr
  exact abs_B3_le hu.1 hu.2

/-- The per-term bound `‖h(w)‖ ≤ (φ_v(a+1) − φ_v(a))/48`, `a = Re w`, `v = Im w`. -/
lemma norm_hT_le {w : ℂ} (hw : w.im ≠ 0) :
    ‖hT w‖ ≤ 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
  rw [hT_eq_integral hw, norm_mul]
  have hb : ∀ u : ℝ, 0 < (w.re + u) ^ 2 + w.im ^ 2 := fun u => by positivity
  have hcont : Continuous fun u : ℝ => 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) (fun u => ?_)
    have := hb u; positivity
  have hI : ∫ u in (0 : ℝ)..1, 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2))
      = phi w.im (w.re + 1) - phi w.im w.re := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun u => phi w.im (w.re + u))
      (fun u _ => ((hasDerivAt_phi hw (w.re + u)).comp u ((hasDerivAt_id u).const_add w.re)).congr_deriv
        (by simp)) (hcont.intervalIntegrable _ _)]
    simp
  calc ‖-(1 / 3 : ℂ)‖ * ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖
      ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ := by
        gcongr
        · norm_num
        · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
          * √((w.re + u) ^ 2 + w.im ^ 2))) := by
        gcongr
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_integrand hw).norm.intervalIntegrable _ _)
          ((hcont.const_mul _).intervalIntegrable _ _) (fun u hu => norm_integrand_le hw hu)
    _ = 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
        rw [intervalIntegral.integral_const_mul, hI]; ring

lemma norm_hT_add_le {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ‖hT (z + k)‖ ≤ 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) := by
  have hw : (z + k).im ≠ 0 := by simpa using hz
  have := norm_hT_le hw
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at this
  push_cast; convert this using 3; ring_nf

lemma sum_norm_hT_le {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) := by
  calc ∑ k ∈ Finset.range n, ‖hT (z + k)‖
      ≤ ∑ k ∈ Finset.range n, 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) :=
        Finset.sum_le_sum fun k _ => norm_hT_add_le hz k
    _ = 1 / 48 * (phi z.im (z.re + n) - phi z.im (z.re + (0 : ℕ))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => phi z.im (z.re + k))]
    _ ≤ 1 / 48 * (1 / z.im ^ 2 + 1 / z.im ^ 2) := by
        have h1 := abs_phi_le hz (z.re + n)
        have h2 := abs_phi_le hz (z.re + (0 : ℕ))
        rw [abs_le] at h1 h2
        gcongr; linarith
    _ = 1 / (24 * z.im ^ 2) := by
        have : z.im ^ 2 ≠ 0 := by positivity
        field_simp; ring

lemma summable_hT {z : ℂ} (hz : z.im ≠ 0) : Summable fun k : ℕ => hT (z + k) :=
  Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

lemma norm_tsum_hT_le {z : ℂ} (hz : z.im ≠ 0) : ‖∑' k : ℕ, hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) :=
  (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

/-- The Stirling remainder `θ(z) = 1/(12z) + Σ_{k≥0} h(z+k)` (equal to Gudermann's series `Σ g(z+k)`). -/
noncomputable def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)

/-- Explicit bound, every real part: `‖θ(z)‖ ≤ 1/(12|Im z|) + 1/(24 (Im z)²)`. -/
theorem norm_theta_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖theta z‖ ≤ 1 / (12 * |z.im|) + 1 / (24 * z.im ^ 2) := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tsum_hT_le hz))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  gcongr
  exact Complex.abs_im_le_norm z

/-- HB main.tex (eq:vertical-stirling): `‖θ(z)‖ < 1/(12(v₀ − 1))` for `v₀ = |Im z| > 1`. -/
theorem norm_theta_lt {z : ℂ} (hz : 1 < |z.im|) : ‖theta z‖ < 1 / (12 * (|z.im| - 1)) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  refine (norm_theta_le hz0).trans_lt ?_
  set v := |z.im| with hv
  have hsq : z.im ^ 2 = v ^ 2 := (sq_abs _).symm
  rw [hsq]
  have hv1 : 0 < v - 1 := by linarith
  have hv0 : 0 < v := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hv0 hv1, mul_pos (mul_pos hv0 hv0) hv1]

/- ### `Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ(z))` from Euler's limit -/

/-- Summation by parts: `Σ_{j≤n} Log(z+j) = (z+n+1/2) Log(z+n) − (z−1/2) Log z − n − Σ_{k<n} g(z+k)`. -/
lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

lemma GammaSeq_eq_exp {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (n ! : ℕ) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm

/-- `log n! − (n + 1/2) log n + n → log(2π)/2` (Mathlib's Stirling). -/
lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * π) / 2)) := by
  have h := ((Real.continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √π + 1 / 2 * Real.log 2 = Real.log (2 * π) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- `(z + n + 1/2)(Log(z+n) − log n) → z`. -/
lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz n
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

/-- The partial Gudermann sums converge to `θ(z)`. -/
lemma tendsto_sum_gT {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := ((hf.const_sub (1 / (12 * z))).add hS)
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ))) - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ))))
      + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm

/-- **Stirling's formula with the Gudermann remainder**, valid for every `z` off the real axis:
`Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ(z))`. -/
theorem Gamma_eq_exp {z : ℂ} (hz : z.im ≠ 0) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring

/-- HB arXiv:2610.12803 main.tex:300-319, eq. (vertical-stirling), in the form it is used: for
`v₀ = |Im z| > 1` and every real part, `Γ(z) = exp((z − 1/2) Log z − z + log(2π)/2 + θ)` with
`|θ| < 1/(12(v₀ − 1))`. -/
theorem vertical_stirling {z : ℂ} (hz : 1 < |z.im|) :
    ∃ θ : ℂ, ‖θ‖ < 1 / (12 * (|z.im| - 1)) ∧
      Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + θ) := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  exact ⟨theta z, norm_theta_lt hz, Gamma_eq_exp hz0⟩

end HardyOmegaFC.Vendor.Stirling

end
-- ===== end HardyOmegaFC.Vendor.HeatFlowStirling =====


/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Auxiliary.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header (upstream has no blueprint annotations
or intra-project imports in this file).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
namespace Complex

end Complex

-- The shared PNT+ lemmas are proved in SecondMoment above.
lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal

end
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
section
open Complex Topology Filter Interval Set Asymptotics

lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]

lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1

lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1

lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]

lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp

lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s

lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)

lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]

open MeasureTheory

lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor

open MeasureTheory

lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub

lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num

lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos

lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h

lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]


end

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
section
open Complex Set MeasureTheory Real

noncomputable section

namespace Zeta23

namespace RvM

theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hσ : 0 < s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hint := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ
  rw [re_add_im] at hint
  simp only [Nat.cast_one, Real.one_rpow] at hint
  rw [← Zeta0EqZeta (N := 1) one_pos hσ hs]
  simp only [riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
    Complex.zero_cpow hs0, Nat.cast_one, Complex.one_cpow, div_one, div_zero, zero_add]
  set J := ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (s + 1) with hJ
  calc ‖(1 : ℂ) + -1 / (1 - s) + -1 / 2 + s * J‖
      = ‖(1 / 2 : ℂ) + -(1 / (1 - s)) + s * J‖ := by ring_nf
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖-(1 / (1 - s))‖ + ‖s * J‖ := norm_add₃_le
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * ‖J‖ := by
        simp [norm_neg]
    _ ≤ 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ * (1 / s.re) := by gcongr
    _ = 1 / 2 + 1 / ‖1 - s‖ + ‖s‖ / s.re := by ring

theorem zeta_growth_right_at (s : ℂ) (hσ : (0.15 : ℝ) ≤ s.re) (h1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 20 / 3 * (|s.im| + 3) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have hσpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  have h := norm_riemannZeta_le_of_re_pos hσpos hs1
  have h1' : 1 / ‖1 - s‖ ≤ 1 := by
    rw [norm_sub_rev] at h1
    rw [div_le_one (by linarith)]
    exact h1
  have hσ' : (3 : ℝ) / 20 ≤ s.re := by
    have := hσ; norm_num at this ⊢; linarith
  have h2 : ‖s‖ / s.re ≤ 1 + 20 / 3 * |s.im| := by
    have hn : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hσpos] at hn
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := by gcongr
      _ = 1 + |s.im| / s.re := by field_simp
      _ ≤ 1 + |s.im| / (3 / 20) := by gcongr
      _ = 1 + 20 / 3 * |s.im| := by ring
  have ht : 0 ≤ |s.im| := abs_nonneg _
  linarith [h, h1', h2, ht]

theorem zeta_growth_right :
    ∃ A C : ℝ, 0 < C ∧ ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A :=
  ⟨1, 20 / 3, by norm_num, zeta_growth_right_at⟩

theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith

  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h0 := Complex.summable_one_div_nat_cpow.mpr hs1
    have := (summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have hzeta : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hsplit : riemannZeta s - 1 = ∑' n, f (n + 1) := by
    rw [hzeta, hsum.tsum_eq_zero_add, hf0]; ring

  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hf1 : f (n + 1) = 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
      simp only [f]
      congr 2
      push_cast
      ring
    rw [hf1, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hpos]
    have hbase : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  rw [hsplit]
  have hsum' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

theorem norm_riemannZeta_ge_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have h := norm_riemannZeta_sub_one_le hs
  have h' : ‖(1 : ℂ)‖ - ‖1 - riemannZeta s‖ ≤ ‖riemannZeta s‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (1 - riemannZeta s)
  rw [norm_sub_rev] at h'
  simp only [norm_one] at h'
  linarith

lemma one_third_lt_two_sub_pi_sq_div_six : (1 / 3 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

theorem zeta_lower_bound_two : ∀ t : ℝ, (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + t * I)‖ := by
  intro t
  have h := norm_riemannZeta_ge_of_two_le_re (s := 2 + t * I) (by simp)
  linarith [one_third_lt_two_sub_pi_sq_div_six]

end RvM
end Zeta23

end
end

/- ## The strip bound -/
section
open Complex
open scoped Real

namespace B2

/-- The functional-equation factor in Mathlib's normalisation (from
`DirichletDivisorProblem.divisor_error_hardy.lean`, `HardyD2.chi`). -/
noncomputable def chi (s : ℂ) : ℂ :=
  2 * (2 * π) ^ (s - 1) * Gamma (1 - s) * cos (π * (1 - s) / 2)

/-- `ζ(s) = χ(s) ζ(1 − s)` off the real axis (copied from `HardyD2.zeta_eq_chi_mul`). -/
theorem zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs
    have := congrArg Complex.im h
    simpa using this
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs
    have : s = 0 := by linear_combination -h
    simp [this]
  have := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at this
  rw [this, chi, neg_sub]

lemma norm_cos_le_exp_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp [neg_le_abs]
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp [le_abs_self]
  have htri := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  linarith

/-- For `Re s ≥ 0`: `Im s · arg s ≥ |Im s| π/2 − (π/2) Re s` (Jordan's inequality). -/
lemma im_mul_arg_ge {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    |s.im| * (π / 2) - (π / 2) * s.re ≤ s.im * arg s := by
  have habs : |arg s| ≤ π / 2 := abs_arg_le_pi_div_two_iff.mpr hs
  have hsign : s.im * arg s = |s.im| * |arg s| := by
    rw [← abs_mul]; symm; apply abs_of_nonneg
    rcases le_or_gt 0 s.im with h | h
    · exact mul_nonneg h (arg_nonneg_iff.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (arg_neg_iff.mpr h).le
  set φ := π / 2 - |arg s| with hφ
  have hφ0 : 0 ≤ φ := by linarith
  have hφ1 : φ ≤ π / 2 := by linarith [abs_nonneg (arg s)]
  have hsin : Real.sin φ = s.re / ‖s‖ := by
    rw [hφ, Real.sin_pi_div_two_sub, Real.cos_abs, cos_arg hs0]
  have hjordan := Real.mul_le_sin hφ0 hφ1
  have hnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hpi := Real.pi_pos
  have hφle : φ ≤ π / 2 * (s.re / ‖s‖) := by
    rw [← hsin]
    calc φ = π / 2 * (2 / π * φ) := by field_simp
      _ ≤ π / 2 * Real.sin φ := by gcongr
  have him : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h2 : |s.im| * φ ≤ π / 2 * s.re := by
    calc |s.im| * φ ≤ ‖s‖ * (π / 2 * (s.re / ‖s‖)) := mul_le_mul him hφle hφ0 hnorm.le
      _ = π / 2 * s.re := by field_simp
  rw [hsign]
  have : |arg s| = π / 2 - φ := by rw [hφ]; ring
  rw [this, mul_sub]
  linarith

/-- Upper bound for `Γ` on vertical lines, `0 ≤ Re s ≤ 4`, `|Im s| ≥ 2`, from the vertical Stirling
formula. -/
lemma norm_Gamma_le {s : ℂ} (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 4) (ht : 2 ≤ |s.im|) :
    ‖Gamma s‖ ≤ Real.exp (4 * π) * ‖s‖ ^ (s.re - 1 / 2) * Real.exp (-(π * |s.im| / 2)) := by
  obtain ⟨θ, hθ, hG⟩ := HardyOmegaFC.Vendor.Stirling.vertical_stirling (z := s) (by linarith)
  have hs0 : s ≠ 0 := by intro h; rw [h] at ht; simp at ht; linarith
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  rw [hG, Complex.norm_exp]
  have hre : ((s - 1 / 2) * log s - s + ((Real.log (2 * π) / 2 : ℝ) : ℂ) + θ).re
      = (s.re - 1 / 2) * Real.log ‖s‖ - s.im * arg s - s.re + Real.log (2 * π) / 2 + θ.re := by
    simp [Complex.mul_re, Complex.log_re, Complex.log_im]
  rw [hre, Real.rpow_def_of_pos hn, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have harg := im_mul_arg_ge hσ0 hs0
  have hθre : θ.re ≤ 1 := by
    have h1 : θ.re ≤ ‖θ‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm θ)
    have h2 : 1 / (12 * (|s.im| - 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hlog2pi : Real.log (2 * π) ≤ 2 * π := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2 * π); linarith
  have hpi := Real.pi_gt_three
  have hre4 : π / 2 * s.re ≤ π / 2 * 4 := by gcongr
  linarith

lemma norm_chi_le {z : ℂ} (hz0 : -3 ≤ z.re) (hz1 : z.re ≤ 1) (ht : 2 ≤ |z.im|) :
    ‖chi z‖ ≤ 2 * Real.exp (4 * π) * ‖1 - z‖ ^ ((1 - z).re - 1 / 2) := by
  have hs0 : 0 ≤ (1 - z).re := by simp; linarith
  have hs1 : (1 - z).re ≤ 4 := by simp; linarith
  have hsim : |(1 - z).im| = |z.im| := by simp [abs_neg]
  have hG := norm_Gamma_le hs0 hs1 (by rw [hsim]; exact ht)
  rw [hsim] at hG
  have hcos : ‖cos (π * (1 - z) / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
    refine (norm_cos_le_exp_im _).trans (le_of_eq ?_)
    congr 1
    have him : (↑π * (1 - z) / 2 : ℂ).im = π / 2 * (-z.im) := by
      have : (↑π * (1 - z) / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * (1 - z) := by push_cast; ring
      rw [this, Complex.im_ofReal_mul]; simp
    rw [him, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < π / 2)]; ring
  have hpow : ‖(2 * (π : ℂ)) ^ (z - 1)‖ ≤ 1 := by
    have : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.pi_gt_three]
    · simp; linarith
  unfold chi
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (z - 1)‖ * ‖Gamma (1 - z)‖ * ‖cos (π * (1 - z) / 2)‖
      ≤ 2 * 1 * (Real.exp (4 * π) * ‖1 - z‖ ^ ((1 - z).re - 1 / 2) *
          Real.exp (-(π * |z.im| / 2))) * Real.exp (π * |z.im| / 2) := by gcongr
    _ = 2 * Real.exp (4 * π) * ‖1 - z‖ ^ ((1 - z).re - 1 / 2) *
          (Real.exp (-(π * |z.im| / 2)) * Real.exp (π * |z.im| / 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; simp

/-- Right part of the strip (Euler–Maclaurin with `N = 1`). -/
lemma bound_right {z : ℂ} (hz0 : 1 / 4 ≤ z.re) (hz1 : z.re ≤ 4) (ht : 1 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 22 * |z.im| := by
  have hz1' : z ≠ 1 := by intro h; rw [h] at ht; simp at ht; linarith
  have h := Zeta23.RvM.norm_riemannZeta_le_of_re_pos (by linarith) hz1'
  have h1 : |z.im| ≤ ‖1 - z‖ := by
    have := Complex.abs_im_le_norm (1 - z); simpa [abs_neg] using this
  have h2 : 1 / ‖1 - z‖ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h3 : ‖z‖ / z.re ≤ 4 * ‖z‖ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (norm_nonneg z) (by linarith : (0:ℝ) ≤ 4 * z.re - 1)]
  have h4 : ‖z‖ ≤ z.re + |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im z; rwa [abs_of_pos (by linarith)] at this
  linarith

lemma bound_far {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ 3 := by
  have h := Zeta23.RvM.norm_riemannZeta_sub_one_le hs
  have h' : ‖riemannZeta s‖ ≤ ‖riemannZeta s - 1‖ + 1 := by
    have := norm_sub_norm_le (riemannZeta s) 1; simp at this; linarith
  have hpi : Real.pi ^ 2 / 6 - 1 ≤ 2 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  linarith

/-- Left part of the strip via the functional equation. -/
lemma bound_left {z : ℂ} (hz0 : -3 ≤ z.re) (hz1 : z.re ≤ 1 / 4) (ht : 2 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by
  have hz0' : z.im ≠ 0 := by intro h; rw [h] at ht; simp at ht; linarith
  rw [zeta_eq_chi_mul hz0', norm_mul]
  have hchi := norm_chi_le hz0 (by linarith) ht
  set w := 1 - z with hw
  have hwre : w.re = 1 - z.re := by simp [hw]
  have hwim : |w.im| = |z.im| := by simp [hw, abs_neg]
  have hn1 : |z.im| ≤ ‖w‖ := hwim ▸ Complex.abs_im_le_norm w
  have hn2 : ‖w‖ ≤ 3 * |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [hwim, abs_of_pos (by linarith)] at this; linarith
  have hw1 : 1 ≤ ‖w‖ := by linarith
  have hE := Real.exp_pos (4 * π)
  have ht0 : 0 ≤ |z.im| := abs_nonneg _
  rcases le_or_gt 2 w.re with hσ | hσ
  · have hζ := bound_far hσ
    have hp : ‖w‖ ^ (w.re - 1 / 2) ≤ (3 * |z.im|) ^ 4 := by
      calc ‖w‖ ^ (w.re - 1 / 2) ≤ ‖w‖ ^ ((4 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
        _ = ‖w‖ ^ 4 := Real.rpow_natCast _ _
        _ ≤ (3 * |z.im|) ^ 4 := pow_le_pow_left₀ (by positivity) hn2 4
    calc ‖chi z‖ * ‖riemannZeta w‖ ≤ (2 * Real.exp (4 * π) * (3 * |z.im|) ^ 4) * 3 :=
          mul_le_mul (hchi.trans (by gcongr)) hζ (norm_nonneg _) (by positivity)
      _ = 486 * Real.exp (4 * π) * |z.im| ^ 4 := by ring
      _ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by gcongr; norm_num
  · have hζ := bound_right (z := w) (by linarith) (by linarith) (by rw [hwim]; linarith)
    rw [hwim] at hζ
    have hp : ‖w‖ ^ (w.re - 1 / 2) ≤ (3 * |z.im|) ^ 3 := by
      calc ‖w‖ ^ (w.re - 1 / 2) ≤ ‖w‖ ^ ((3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
        _ = ‖w‖ ^ 3 := Real.rpow_natCast _ _
        _ ≤ (3 * |z.im|) ^ 3 := pow_le_pow_left₀ (by positivity) hn2 3
    calc ‖chi z‖ * ‖riemannZeta w‖ ≤ (2 * Real.exp (4 * π) * (3 * |z.im|) ^ 3) * (22 * |z.im|) :=
          mul_le_mul (hchi.trans (by gcongr)) hζ (norm_nonneg _) (by positivity)
      _ = 1188 * Real.exp (4 * π) * |z.im| ^ 4 := by ring
      _ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by gcongr; norm_num

/-- Compact part `1 ≤ |Im z| ≤ 2`. -/
lemma bound_compact : ∃ M : ℝ, ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → |z.im| ≤ 2 →
    ‖riemannZeta z‖ ≤ M := by
  let K : Set ℂ := (Set.Icc (-3:ℝ) 4 ×ℂ Set.Icc 1 2) ∪ (Set.Icc (-3:ℝ) 4 ×ℂ Set.Icc (-2) (-1))
  have hK : IsCompact K :=
    (isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_Icc.reProdIm isCompact_Icc)
  have hcont : ContinuousOn riemannZeta K := by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
    rintro rfl
    rcases hz with hz | hz <;> have := (Complex.mem_reProdIm.mp hz).2 <;> simp at this <;> linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨M, fun z h0 h1 h2 h3 => hM z ?_⟩
  rcases le_or_gt 0 z.im with h | h
  · left; rw [abs_of_nonneg h] at h2 h3; exact Complex.mem_reProdIm.mpr ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  · right; rw [abs_of_neg h] at h2 h3
    exact Complex.mem_reProdIm.mpr ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩

end B2

/-- Polynomial growth of `ζ` in the vertical strip `-3 ≤ Re z ≤ 4`, `|Im z| ≥ 1`. -/
theorem zeta_strip_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
    ‖riemannZeta z‖ ≤ C * |z.im| ^ 4 := by
  obtain ⟨M, hM⟩ := B2.bound_compact
  refine ⟨|M| + 22 + 1200 * Real.exp (4 * π), by positivity, fun z h0 h1 ht => ?_⟩
  have ht4 : 1 ≤ |z.im| ^ 4 := one_le_pow₀ ht
  have hE := Real.exp_pos (4 * π)
  have hM0 := abs_nonneg M
  have h4 : |z.im| ≤ |z.im| ^ 4 := by
    calc |z.im| = |z.im| ^ 1 := (pow_one _).symm
      _ ≤ |z.im| ^ 4 := pow_le_pow_right₀ ht (by norm_num)
  have hpos : 0 ≤ |z.im| ^ 4 := by positivity
  have key : ‖riemannZeta z‖ ≤ |M| * |z.im| ^ 4 ∨ ‖riemannZeta z‖ ≤ 22 * |z.im| ^ 4 ∨
      ‖riemannZeta z‖ ≤ 1200 * Real.exp (4 * π) * |z.im| ^ 4 := by
    rcases le_or_gt |z.im| 2 with h2 | h2
    · left
      calc ‖riemannZeta z‖ ≤ M := hM z h0 h1 ht h2
        _ ≤ |M| := le_abs_self M
        _ ≤ |M| * |z.im| ^ 4 := le_mul_of_one_le_right hM0 ht4
    rcases le_or_gt (1 / 4) z.re with h3 | h3
    · right; left; exact (B2.bound_right h3 h1 ht).trans (by gcongr)
    · right; right; exact B2.bound_left h0 h3.le h2.le
  rcases key with h | h | h <;> nlinarith [mul_nonneg hM0 hpos, mul_nonneg hE.le hpos]

end


-- ===== copied from B5.lean =====

/-
# B5: the ratio χ(s - w) / χ(s) for s = 1/2 + it

The digamma series and the complex Stirling bound for the digamma function (sections
`Zeta23.DigammaSeries` and `Zeta23.StirlingVert`, up to `digamma_stirling`) are copied verbatim from
`proofs/DirichletCharacter.distinct_prop_lt.R1.H2.lean` (open-math-agents), which in turn derives
from Zeta23 (Copyright 2026 Anthropic, PBC, Apache License 2.0).
-/

open Filter Topology

/- Module Zeta23.GammaFacts.Series -/
section
noncomputable section

namespace Zeta23

namespace DigammaSeries

open Complex Filter Topology

def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

set_option maxHeartbeats 1600000 in
lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring

set_option maxHeartbeats 1600000 in
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

set_option maxHeartbeats 1600000 in
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

set_option maxHeartbeats 1600000 in
lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

set_option maxHeartbeats 1600000 in
lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

set_option maxHeartbeats 1600000 in
lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

set_option maxHeartbeats 1600000 in
lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

set_option maxHeartbeats 1600000 in
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN

  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]

  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

set_option maxHeartbeats 1600000 in
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS

set_option maxHeartbeats 1600000 in
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + wTerm n s)
      = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) := by
    funext s
    exact one_add_wTerm n s
  rw [hfun]
  have h1z : (1 + z / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    have h3 := ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
    simpa [one_div] using h3
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    have hlin : HasDerivAt (fun s : ℂ => -(s / ((n : ℂ) + 1))) (-(1 / ((n : ℂ) + 1))) z := by
      exact ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg
    have h5 := hlin.cexp
    simpa [mul_comm] using h5
  have hprod : HasDerivAt
      (fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))))
      (1 / ((n : ℂ) + 1) * Complex.exp (-(z / ((n : ℂ) + 1)))
        + (1 + z / ((n : ℂ) + 1)) * (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1))))) z :=
    hd1.mul hd2
  unfold logDeriv
  rw [Pi.div_apply, hprod.deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := by
    intro h
    apply hzn'
    linear_combination h
  field_simp [h3]
  have h4 : ((1 : ℂ) + (n : ℂ) + z) * ((1 + (n : ℂ) + z)⁻¹) = 1 := mul_inv_cancel₀ h3
  linear_combination (-z) * h4

set_option maxHeartbeats 1600000 in
theorem summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
        have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
          funext n
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at h3
      have h4 := (summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hzn
    have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
        = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp
      ring
    have h2n : 2 * ‖z‖ ≤ (n : ℝ) := by
      calc 2 * ‖z‖ ≤ (⌈2 * ‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
      have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + (n : ℂ) + 1‖ := by
        have h2 := norm_sub_le (z + (n : ℂ) + 1) z
        have h3 : (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) := by ring
        rw [h3] at h2
        linarith
      rw [norm_natCast_add_one] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul,
      norm_natCast_add_one]
    calc ‖z‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ) + 1‖)
        ≤ ‖z‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
          gcongr
      _ = 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
          field_simp

set_option maxHeartbeats 1600000 in
theorem hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    rw [hU, Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add hUopen
      (summable_wBound (‖z‖ + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
      have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by
        rw [hU, Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hn1 : ‖z‖ + 1 ≤ (n : ℝ) + 1 := by
        calc ‖z‖ + 1 ≤ (⌈‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (n : ℝ) + 1 := by linarith
      calc ‖wTerm n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous (wTerm n) := by
        unfold wTerm
        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    simp only [one_add_wTerm]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + wTerm n s := by
      unfold wTerm
      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + wTerm n s)) := by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      have h2 := inv_gamma_eq_prod hs
      rw [← hγc] at h2
      have hsne : s * Complex.exp (γc * s) ≠ 0 :=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hsne
    have hd : DifferentiableAt ℂ
        (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s))) z := by
      refine DifferentiableAt.div ?_ (hgdiff z) hgne
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hev.symm
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    have h1 : logDeriv ((·⁻¹) ∘ Complex.Gamma) z
        = logDeriv (·⁻¹) (Complex.Gamma z) * deriv Complex.Gamma z := by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv hΓne
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl, h1, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    logDeriv_mul z hgne hPne (hgdiff z) hPdiff
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have hder : HasDerivAt (fun s : ℂ => s * Complex.exp (γc * s))
        (1 * Complex.exp (γc * z) + z * (γc * Complex.exp (γc * z))) z := by
      have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
        have hlin : HasDerivAt (fun s : ℂ => γc * s) γc z := by
          simpa using (hasDerivAt_id z).const_mul γc
        have h5 := hlin.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply, hder.deriv]
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hmain : -Complex.digamma z
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h

end DigammaSeries

end Zeta23

end
end

/- Module Zeta23.GammaFacts.StirlingVert -/
section
noncomputable section

namespace Zeta23

namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

set_option maxHeartbeats 1600000 in
theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f

set_option maxHeartbeats 1600000 in
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this

set_option maxHeartbeats 1600000 in
theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith

set_option maxHeartbeats 1600000 in
theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))

set_option maxHeartbeats 1600000 in
theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

set_option maxHeartbeats 1600000 in
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring

def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))

set_option maxHeartbeats 1600000 in
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          apply ContinuousOn.div (by fun_prop) (by fun_prop)
          intro x hx
          rw [uIcc_of_le (by linarith)] at hx
          exact mul_ne_zero (pow_ne_zero _ hmw) (add_ne_zero hw (by linarith [hx.1]))
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := abs_im_le_norm_add x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp

section Seq

variable {w : ℂ}

set_option maxHeartbeats 1600000 in
theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

set_option maxHeartbeats 1600000 in
theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this

set_option maxHeartbeats 1600000 in
theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith

set_option maxHeartbeats 1600000 in
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1

def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))

set_option maxHeartbeats 1600000 in
theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)

set_option maxHeartbeats 1600000 in
theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this

set_option maxHeartbeats 1600000 in
theorem partial_sum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

set_option maxHeartbeats 1600000 in
theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

set_option maxHeartbeats 1600000 in
theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)

set_option maxHeartbeats 1600000 in
theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1600000 in
theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

set_option maxHeartbeats 1600000 in
theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp

set_option maxHeartbeats 1600000 in
theorem tendsto_harmonic_sub_clog (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by

  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, Zeta23.DigammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

set_option maxHeartbeats 1600000 in
theorem tendsto_inv_natp1 (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have h := natp1_le_norm hw N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos h

set_option maxHeartbeats 1600000 in
theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    rw [← this] at ht; simp at ht; linarith
  have hL := (Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat

  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [partial_sum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

set_option maxHeartbeats 1600000 in
theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

set_option maxHeartbeats 1600000 in
theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp

set_option maxHeartbeats 1600000 in
theorem digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := digamma_eq hw ht
  have hlog := log_one_add_sub_log hw

  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end Seq

end StirlingVert

end Zeta23

end
end

/- ## The χ-ratio estimate -/

noncomputable def chi (z : ℂ) : ℂ := Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z

namespace B5

open Complex Set

/-- logarithmic derivative of `chi`. -/
noncomputable def Dchi (z : ℂ) : ℂ :=
  Complex.log (Real.pi : ℂ) - digamma ((1 - z) / 2) / 2 - digamma (z / 2) / 2

lemma not_negNat_of_im {p : ℂ} (h : p.im ≠ 0) : ∀ m : ℕ, p ≠ -(m : ℂ) :=
  fun m hm => h (by rw [hm]; simp)

lemma deriv_Gamma_eq {p : ℂ} (hp : ∀ m : ℕ, p ≠ -(m : ℂ)) :
    deriv Gamma p = digamma p * Gamma p := by
  rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Gamma_ne_zero hp)]

lemma Gammaℝ_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  apply hz
  rw [hn]
  simp

set_option maxHeartbeats 1600000 in
lemma hasDerivAt_Gammaℝ' {z : ℂ} (hz : ∀ m : ℕ, z / 2 ≠ -(m : ℂ)) :
    HasDerivAt Gammaℝ
      (Gammaℝ z * (-(Complex.log (Real.pi : ℂ)) / 2 + digamma (z / 2) / 2)) z := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) z := by
    have hlin : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2) z := (hasDerivAt_neg' z).div_const 2
    exact hlin.const_cpow (c := (Real.pi : ℂ)) (Or.inl hπ)
  have h2 : HasDerivAt (fun s : ℂ => Gamma (s / 2)) (deriv Gamma (z / 2) * (1 / 2)) z :=
    (differentiableAt_Gamma _ hz).hasDerivAt.comp z ((hasDerivAt_id' z).div_const (2 : ℂ))
  have h3 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2))
      (Gammaℝ z * (-(Complex.log (Real.pi : ℂ)) / 2 + digamma (z / 2) / 2)) z := by
    refine (h1.mul h2).congr_deriv ?_
    rw [deriv_Gamma_eq hz, Gammaℝ_def]
    ring
  exact h3

set_option maxHeartbeats 1600000 in
lemma hasDerivAt_chi {z : ℂ} (hz : z.im ≠ 0) : HasDerivAt chi (chi z * Dchi z) z := by
  have hA : ∀ m : ℕ, (1 - z) / 2 ≠ -(m : ℂ) := not_negNat_of_im (by simp [hz])
  have hB : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := not_negNat_of_im (by simp [hz])
  have hG1 := (hasDerivAt_Gammaℝ' hA).comp z ((hasDerivAt_id' z).const_sub 1)
  have hG2 := hasDerivAt_Gammaℝ' hB
  have hne : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_im hz
  have h := hG1.div hG2 hne
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, chi, Dchi]
  field_simp
  ring

set_option maxHeartbeats 1600000 in
lemma norm_chi_half (t : ℝ) : ‖chi (1 / 2 + I * t)‖ = 1 := by
  have hs : 1 - (1 / 2 + I * (t : ℂ)) = (starRingEnd ℂ) (1 / 2 + I * t) := by
    apply Complex.ext <;> norm_num
  have hpos : 0 < (1 / 2 + I * (t : ℂ)).re := by norm_num
  have hne := Gammaℝ_ne_zero_of_re_pos hpos
  have key : ∀ x : ℂ, ‖Gammaℝ ((starRingEnd ℂ) x)‖ = ‖Gammaℝ x‖ := by
    intro x
    rw [Gammaℝ_def, Gammaℝ_def, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have e2 : (starRingEnd ℂ) x / 2 = (starRingEnd ℂ) (x / 2) := by rw [map_div₀, map_ofNat]
    have e3 : (-(starRingEnd ℂ) x / 2).re = (-x / 2).re := by simp
    rw [e3, e2, Gamma_conj, Complex.norm_conj]
  unfold chi
  rw [hs, norm_div, key, div_self (norm_ne_zero_iff.mpr hne)]

set_option maxHeartbeats 1600000 in
lemma norm_log_sub_log_le {a b : ℂ} (him : a.im = b.im) {c : ℝ} (hc : 0 < c)
    (hca : c ≤ |a.im|) : ‖Complex.log a - Complex.log b‖ ≤ |a.re - b.re| / c := by
  have hgim : ∀ r : ℝ, (b + (r : ℂ) * (a - b)).im = a.im := by
    intro r; simp [him]
  have hslit : ∀ r : ℝ, b + (r : ℂ) * (a - b) ∈ slitPlane := by
    intro r
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    rw [hgim]
    intro h
    rw [h] at hca
    simp at hca
    linarith
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Complex.log (b + (r : ℂ) * (a - b)))
      ((b + (r : ℂ) * (a - b))⁻¹ * (a - b)) r := by
    intro r
    have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hg : HasDerivAt (fun r : ℝ => b + (r : ℂ) * (a - b)) (a - b) r := by
      simpa using (h0.mul_const (a - b)).const_add b
    exact (Complex.hasDerivAt_log (hslit r)).comp r hg
  have hab : ‖a - b‖ = |a.re - b.re| := by
    have : a - b = ((a.re - b.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ r : ℝ, ‖(b + (r : ℂ) * (a - b))⁻¹ * (a - b)‖ ≤ |a.re - b.re| / c := by
    intro r
    rw [norm_mul, norm_inv, hab, inv_mul_eq_div]
    have h1 : c ≤ ‖b + (r : ℂ) * (a - b)‖ :=
      le_trans hca (by rw [← hgim r]; exact abs_im_le_norm _)
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc h1
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun r : ℝ => Complex.log (b + (r : ℂ) * (a - b))) (a := 0) (b := 1)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hbound x) 1 (by simp)
  have e1 : b + ((1 : ℝ) : ℂ) * (a - b) = a := by push_cast; ring
  have e0 : b + ((0 : ℝ) : ℂ) * (a - b) = b := by push_cast; ring
  simp only [e1, e0, sub_zero, mul_one] at this
  exact this

set_option maxHeartbeats 1600000 in
lemma psi_est {p : ℂ} (hre : -3 / 4 ≤ p.re) (him : 1 / 2 ≤ |p.im|) :
    ‖digamma p - Complex.log (p + 1)‖ ≤ 8 / |p.im| := by
  have hY : 0 < |p.im| := by linarith
  have hp : ∀ m : ℕ, p ≠ -(m : ℂ) :=
    not_negNat_of_im (by intro h; rw [h] at him; simp at him; linarith)
  have hrec := digamma_apply_add_one p hp
  have hst := Zeta23.StirlingVert.digamma_stirling (w := p + 1) (by simp; linarith)
    (by simpa using him)
  have him1 : (p + 1).im = p.im := by simp
  rw [him1] at hst
  have hpn : |p.im| ≤ ‖p‖ := abs_im_le_norm p
  have hp1n : |p.im| ≤ ‖p + 1‖ := by have := abs_im_le_norm (p + 1); rwa [him1] at this
  have e : digamma p - Complex.log (p + 1)
      = (digamma (p + 1) - Complex.log (p + 1) + (1 / 2 : ℂ) / (p + 1))
        - (1 / 2 : ℂ) / (p + 1) - p⁻¹ := by rw [hrec]; ring
  rw [e]
  have b1 : ‖(1 / 2 : ℂ) / (p + 1)‖ ≤ (1 / 2) / |p.im| := by
    rw [norm_div]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) hY hp1n
  have b2 : ‖p⁻¹‖ ≤ |p.im|⁻¹ := by rw [norm_inv]; exact inv_anti₀ hY hpn
  have hsq : 0 < p.im ^ 2 := by rw [← sq_abs]; exact pow_pos hY 2
  have b3 : 3 / p.im ^ 2 ≤ 6 / |p.im| := by
    rw [div_le_div_iff₀ hsq hY]
    nlinarith [sq_abs p.im]
  calc ‖digamma (p + 1) - Complex.log (p + 1) + (1 / 2 : ℂ) / (p + 1)
        - (1 / 2 : ℂ) / (p + 1) - p⁻¹‖
      ≤ ‖digamma (p + 1) - Complex.log (p + 1) + (1 / 2 : ℂ) / (p + 1)‖
        + ‖(1 / 2 : ℂ) / (p + 1)‖ + ‖p⁻¹‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 6 / |p.im| + (1 / 2) / |p.im| + |p.im|⁻¹ := add_le_add (add_le_add (hst.trans b3) b1) b2
    _ = (15 / 2) * |p.im|⁻¹ := by ring
    _ ≤ 8 * |p.im|⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hY.le)
    _ = 8 / |p.im| := by ring

set_option maxHeartbeats 1600000 in
lemma Dchi_est {t : ℝ} (ht : 2 ≤ t) {z : ℂ} (hx1 : -3 / 2 ≤ z.re) (hx2 : z.re ≤ 5 / 2)
    (hy : t / 2 ≤ z.im) :
    ‖Dchi z + (Real.log (t / (2 * Real.pi)) : ℂ) - (Real.log (t / z.im) : ℂ)‖ ≤ 44 / t := by
  have htpos : 0 < t := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = z.im / 2 := ⟨_, rfl⟩
  have hY4 : t / 4 ≤ Y := by rw [hYdef]; linarith
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 / 2 ≤ Y := by linarith
  have hpre : -3 / 4 ≤ (z / 2).re := by simp; linarith
  have hpim : (z / 2).im = Y := by simp [hYdef]
  have hqre : -3 / 4 ≤ ((1 - z) / 2).re := by simp; linarith
  have hqim : ((1 - z) / 2).im = -Y := by simp [hYdef]; ring
  have hp := psi_est hpre (by rw [hpim, abs_of_pos hYpos]; exact hY1)
  have hq := psi_est hqre (by rw [hqim, abs_neg, abs_of_pos hYpos]; exact hY1)
  rw [hpim, abs_of_pos hYpos] at hp
  rw [hqim, abs_neg, abs_of_pos hYpos] at hq
  have lp := norm_log_sub_log_le (a := z / 2 + 1) (b := (Y : ℂ) * I) (by simp [hYdef]) hYpos
    (by rw [show (z / 2 + 1).im = Y by simp [hYdef], abs_of_pos hYpos])
  have lp' : ‖Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I)‖ ≤ (9 / 4) / Y :=
    lp.trans (div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> simp <;> linarith)
      hYpos.le)
  have lq := norm_log_sub_log_le (a := (1 - z) / 2 + 1) (b := (Y : ℂ) * (-I))
    (by simp [hYdef]; ring) hYpos
    (by rw [show ((1 - z) / 2 + 1).im = -Y by simp [hYdef]; ring, abs_neg, abs_of_pos hYpos])
  have lq' : ‖Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I))‖ ≤ (9 / 4) / Y :=
    lq.trans (div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> simp <;> linarith)
      hYpos.le)
  have logsum : Complex.log ((Y : ℂ) * I) + Complex.log ((Y : ℂ) * (-I))
      = 2 * ((Real.log Y : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.log_re, abs_of_pos hYpos, two_mul]
    · rw [Complex.add_im, Complex.log_im, Complex.log_im, Complex.arg_real_mul _ hYpos,
        Complex.arg_real_mul _ hYpos, Complex.arg_I, Complex.arg_neg_I]
      simp
  have hzim : z.im = 2 * Y := by rw [hYdef]; ring
  have hreal : Real.log Real.pi + Real.log (t / (2 * Real.pi)) - Real.log Y
      - Real.log (t / z.im) = 0 := by
    rw [hzim, Real.log_div (x := t) (y := 2 * Real.pi) htpos.ne' (by positivity),
      Real.log_div (x := t) (y := 2 * Y) htpos.ne' (by positivity),
      Real.log_mul (x := 2) (y := Real.pi) (by norm_num) Real.pi_ne_zero,
      Real.log_mul (x := 2) (y := Y) (by norm_num) hYpos.ne']
    ring
  have hlogpi : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hr : ((Real.log Real.pi + Real.log (t / (2 * Real.pi)) - Real.log Y
      - Real.log (t / z.im) : ℝ) : ℂ) = 0 := by rw [hreal]; simp
  push_cast at hr
  have key : Dchi z + (Real.log (t / (2 * Real.pi)) : ℂ) - (Real.log (t / z.im) : ℂ)
      = (-(1 / 2 : ℂ)) * (digamma ((1 - z) / 2) - Complex.log ((1 - z) / 2 + 1))
        + (-(1 / 2 : ℂ)) * (Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I)))
        + (-(1 / 2 : ℂ)) * (digamma (z / 2) - Complex.log (z / 2 + 1))
        + (-(1 / 2 : ℂ)) * (Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I)) := by
    unfold Dchi
    rw [hlogpi]
    linear_combination hr - (1 / 2 : ℂ) * logsum
  rw [key]
  have hh : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc _ ≤ ‖(-(1 / 2 : ℂ)) * (digamma ((1 - z) / 2) - Complex.log ((1 - z) / 2 + 1))‖
        + ‖(-(1 / 2 : ℂ)) * (Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I)))‖
        + ‖(-(1 / 2 : ℂ)) * (digamma (z / 2) - Complex.log (z / 2 + 1))‖
        + ‖(-(1 / 2 : ℂ)) * (Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I))‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = 1 / 2 * ‖digamma ((1 - z) / 2) - Complex.log ((1 - z) / 2 + 1)‖
        + 1 / 2 * ‖Complex.log ((1 - z) / 2 + 1) - Complex.log ((Y : ℂ) * (-I))‖
        + 1 / 2 * ‖digamma (z / 2) - Complex.log (z / 2 + 1)‖
        + 1 / 2 * ‖Complex.log (z / 2 + 1) - Complex.log ((Y : ℂ) * I)‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, hh]
    _ ≤ 1 / 2 * (8 / Y) + 1 / 2 * ((9 / 4) / Y) + 1 / 2 * (8 / Y) + 1 / 2 * ((9 / 4) / Y) := by
        gcongr
    _ = (41 / 4) / Y := by ring
    _ ≤ 44 / t := by
        rw [div_le_div_iff₀ hYpos htpos]
        nlinarith

set_option maxHeartbeats 1600000 in
lemma abs_log_div_le {t y : ℝ} (ht : 0 < t) (hy : t / 2 ≤ y) :
    |Real.log (t / y)| ≤ 2 * |t - y| / t := by
  have hy0 : 0 < y := by linarith
  rw [abs_le]
  constructor
  · have h1 : Real.log (y / t) ≤ y / t - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 ht)
    have h2 : Real.log (t / y) = -Real.log (y / t) := by rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : y / t - 1 ≤ 2 * |t - y| / t := by
      rw [div_sub_one ht.ne', div_le_div_iff_of_pos_right ht]
      linarith [neg_le_abs (t - y), abs_nonneg (t - y)]
    linarith
  · have h1 : Real.log (t / y) ≤ t / y - 1 := Real.log_le_sub_one_of_pos (div_pos ht hy0)
    have h3 : t / y - 1 ≤ 2 * |t - y| / t := by
      rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self (t - y))) ht.le,
        mul_nonneg (abs_nonneg (t - y)) (by linarith : (0 : ℝ) ≤ 2 * y - t)]
    linarith

noncomputable def phiF (s w : ℂ) (L : ℝ) (u : ℝ) : ℂ :=
  chi (s - (u : ℂ) * w) * Complex.exp (-((u : ℂ) * w * L))

noncomputable def aF (s w : ℂ) (L : ℝ) (u : ℝ) : ℂ :=
  -w * (Dchi (s - (u : ℂ) * w) + L)

set_option maxHeartbeats 1600000 in
lemma hasDerivAt_phiF (s w : ℂ) (L u : ℝ) (hz : (s - (u : ℂ) * w).im ≠ 0) :
    HasDerivAt (phiF s w L) (phiF s w L u * aF s w L u) u := by
  have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  have hz' : HasDerivAt (fun u : ℝ => s - (u : ℂ) * w) (-w) u := by
    simpa using (h0.mul_const w).const_sub s
  have hc := (hasDerivAt_chi hz).comp u hz'
  have he : HasDerivAt (fun u : ℝ => Complex.exp (-((u : ℂ) * w * L)))
      (Complex.exp (-((u : ℂ) * w * L)) * (-(w * L))) u := by
    have h1 := (h0.mul_const (-(w * (L : ℂ)))).cexp
    have hf : (fun u : ℝ => Complex.exp (-((u : ℂ) * w * L)))
        = fun y : ℝ => Complex.exp ((y : ℂ) * -(w * (L : ℂ))) := by
      funext y; congr 1; ring
    rw [hf]
    refine h1.congr_deriv ?_
    rw [show (u : ℂ) * -(w * (L : ℂ)) = -((u : ℂ) * w * L) by ring]
    ring
  have h := hc.mul he
  unfold phiF aF
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

set_option maxHeartbeats 1600000 in
lemma gronwall_re {f a : ℝ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (f u * a u) u)
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, (a u).re ≤ M) :
    ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ ‖f 0‖ * Real.exp M := by
  intro u hu
  let G : ℝ → ℝ := fun x => ((f x).re * (f x).re + (f x).im * (f x).im) * Real.exp (-(2 * M * x))
  have hG : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G ((2 * (a x).re - 2 * M)
      * ((f x).re * (f x).re + (f x).im * (f x).im) * Real.exp (-(2 * M * x))) x := by
    intro x hx
    have hre : HasDerivAt (fun y => (f y).re) ((f x * a x).re) x := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
      exact this
    have him : HasDerivAt (fun y => (f y).im) ((f x * a x).im) x := by
      have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
      exact this
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(2 * M * y)))
        (Real.exp (-(2 * M * x)) * (-(2 * M * 1))) x :=
      ((hasDerivAt_id' x).const_mul (2 * M)).neg.exp
    have h := ((hre.mul hre).add (him.mul him)).mul hexp
    refine h.congr_deriv ?_
    simp only [Complex.mul_re, Complex.mul_im, Pi.add_apply, Pi.mul_apply]
    ring
  have hanti : AntitoneOn G (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have h1 := hM x (interior_subset hx)
    have hN : 0 ≤ (f x).re * (f x).re + (f x).im * (f x).im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hN)
      (Real.exp_pos _).le
  have hGu := hanti ⟨le_refl (0 : ℝ), zero_le_one⟩ hu hu.1
  have h1 : ‖f u‖ ^ 2 * Real.exp (-(2 * M * u)) ≤ ‖f 0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simpa [G] using hGu
  have e1 : Real.exp (-(2 * M * u)) * Real.exp (2 * M * u) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (2 * M * u) ≤ Real.exp M ^ 2 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [hu.1, hu.2]
  have h2 : ‖f u‖ ^ 2 ≤ (‖f 0‖ * Real.exp M) ^ 2 := by
    calc ‖f u‖ ^ 2 = ‖f u‖ ^ 2 * Real.exp (-(2 * M * u)) * Real.exp (2 * M * u) := by
          rw [mul_assoc, e1, mul_one]
      _ ≤ ‖f 0‖ ^ 2 * Real.exp M ^ 2 :=
          mul_le_mul h1 e2 (Real.exp_pos _).le (sq_nonneg _)
      _ = (‖f 0‖ * Real.exp M) ^ 2 := by ring
  have hb : 0 ≤ ‖f 0‖ * Real.exp M := by positivity
  nlinarith [norm_nonneg (f u)]

end B5

open B5 Complex Set in
set_option maxHeartbeats 3200000 in
theorem chi_ratio : ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t → ∀ w : ℂ, |w.re| ≤ 2 → |w.im| ≤ t / 2 →
    ‖chi (1/2 + Complex.I * t - w) - chi (1/2 + Complex.I * t) * ((t / (2 * Real.pi) : ℝ) : ℂ) ^ w‖
      ≤ C * (1 + ‖w‖) ^ 2 / t * (t / (2 * Real.pi)) ^ w.re := by
  refine ⟨44 * Real.exp 72, 2, by positivity, ?_⟩
  intro t ht w hwre hwim
  have htpos : 0 < t := by linarith
  have hT : 0 < t / (2 * Real.pi) := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = 1 / 2 + I * t := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (t / (2 * Real.pi)) := ⟨_, rfl⟩
  rw [← hs]
  have hzre : ∀ u : ℝ, (s - (u : ℂ) * w).re = 1 / 2 - u * w.re := by intro u; simp [hs]
  have hzim : ∀ u : ℝ, (s - (u : ℂ) * w).im = t - u * w.im := by intro u; simp [hs]
  have huwim : ∀ u ∈ Icc (0 : ℝ) 1, |u * w.im| ≤ |w.im| := by
    intro u hu
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [abs_nonneg w.im, hu.2]
  have huwre : ∀ u ∈ Icc (0 : ℝ) 1, |u * w.re| ≤ |w.re| := by
    intro u hu
    rw [abs_mul, abs_of_nonneg hu.1]
    nlinarith [abs_nonneg w.re, hu.2]
  have hy1 : ∀ u ∈ Icc (0 : ℝ) 1, t / 2 ≤ (s - (u : ℂ) * w).im := by
    intro u hu
    rw [hzim]
    have := huwim u hu
    have := le_abs_self (u * w.im)
    linarith
  have hx1 : ∀ u ∈ Icc (0 : ℝ) 1, -3 / 2 ≤ (s - (u : ℂ) * w).re := by
    intro u hu
    rw [hzre]
    have := huwre u hu
    have := le_abs_self (u * w.re)
    linarith
  have hx2 : ∀ u ∈ Icc (0 : ℝ) 1, (s - (u : ℂ) * w).re ≤ 5 / 2 := by
    intro u hu
    rw [hzre]
    have := huwre u hu
    have := neg_abs_le (u * w.re)
    linarith
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (phiF s w L) (phiF s w L u * aF s w L u) u :=
    fun u hu => hasDerivAt_phiF s w L u (by have := hy1 u hu; intro h; rw [h] at this; linarith)
  have hnw : ‖w‖ ≤ 2 + t / 2 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have ha : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖aF s w L u‖ ≤ 44 * (1 + ‖w‖) ^ 2 / t ∧ (aF s w L u).re ≤ 72 := by
    intro u hu
    have hE := Dchi_est ht (hx1 u hu) (hx2 u hu) (hy1 u hu)
    rw [← hL] at hE
    have hy1' := hy1 u hu
    have hty0 : t - (s - (u : ℂ) * w).im = u * w.im := by rw [hzim]; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (s - (u : ℂ) * w).im := ⟨_, rfl⟩
    rw [← hy] at hE hy1' hty0
    obtain ⟨E, hEdef⟩ : ∃ E : ℂ,
        E = Dchi (s - (u : ℂ) * w) + (L : ℂ) - ((Real.log (t / y) : ℝ) : ℂ) := ⟨_, rfl⟩
    rw [← hEdef] at hE
    have haeq : aF s w L u = -w * (((Real.log (t / y) : ℝ) : ℂ) + E) := by
      rw [hEdef]; unfold aF; ring
    have hty : |t - y| ≤ ‖w‖ := by
      rw [hty0]
      exact (huwim u hu).trans (abs_im_le_norm w)
    have hℓ : |Real.log (t / y)| ≤ 2 * ‖w‖ / t := by
      refine (abs_log_div_le htpos hy1').trans ?_
      gcongr
    constructor
    · have h1 : ‖((Real.log (t / y) : ℝ) : ℂ) + E‖ ≤ 2 * ‖w‖ / t + 44 / t := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith
      calc ‖aF s w L u‖ = ‖w‖ * ‖((Real.log (t / y) : ℝ) : ℂ) + E‖ := by
            rw [haeq, norm_mul, norm_neg]
        _ ≤ ‖w‖ * (2 * ‖w‖ / t + 44 / t) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (2 * ‖w‖ ^ 2 + 44 * ‖w‖) * (1 / t) := by ring
        _ ≤ (44 * (1 + ‖w‖) ^ 2) * (1 / t) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [norm_nonneg w]
        _ = 44 * (1 + ‖w‖) ^ 2 / t := by ring
    · have hre : (aF s w L u).re = -(w.re * Real.log (t / y)) - (w * E).re := by
        rw [haeq, show -w * (((Real.log (t / y) : ℝ) : ℂ) + E)
          = -(w * ((Real.log (t / y) : ℝ) : ℂ)) - w * E by ring, Complex.sub_re, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have b1 : -(w.re * Real.log (t / y)) ≤ 2 * (2 * ‖w‖ / t) := by
        have h := neg_abs_le (w.re * Real.log (t / y))
        rw [abs_mul] at h
        have := mul_le_mul hwre hℓ (abs_nonneg _) (by norm_num)
        linarith
      have b2 : -(w * E).re ≤ ‖w‖ * (44 / t) := by
        have h := neg_abs_le (w * E).re
        have h2 := Complex.abs_re_le_norm (w * E)
        rw [norm_mul] at h2
        have := mul_le_mul_of_nonneg_left hE (norm_nonneg w)
        linarith
      have h3 : 2 * (2 * ‖w‖ / t) + ‖w‖ * (44 / t) = 48 * ‖w‖ / t := by ring
      have h4 : 48 * ‖w‖ / t ≤ 72 := by
        rw [div_le_iff₀ htpos]
        nlinarith
      rw [hre]
      linarith
  have hN0 : ‖phiF s w L 0‖ = 1 := by
    have : phiF s w L 0 = chi s := by simp [phiF]
    rw [this, hs]
    exact norm_chi_half t
  have hφb : ∀ u ∈ Icc (0 : ℝ) 1, ‖phiF s w L u‖ ≤ Real.exp 72 := by
    intro u hu
    have := gronwall_re (by norm_num) hderiv (fun u hu => (ha u hu).2) u hu
    rwa [hN0, one_mul] at this
  have hdiff := norm_image_sub_le_of_norm_deriv_le_segment' (f := phiF s w L) (a := 0) (b := 1)
    (C := Real.exp 72 * (44 * (1 + ‖w‖) ^ 2 / t))
    (fun x hx => (hderiv x hx).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_mul]
      exact mul_le_mul (hφb x (Ico_subset_Icc_self hx)) (ha x (Ico_subset_Icc_self hx)).1
        (norm_nonneg _) (Real.exp_pos _).le) 1 (by simp)
  have hcp : (((t / (2 * Real.pi) : ℝ) : ℂ)) ^ w = Complex.exp (w * L) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne'),
      ← Complex.ofReal_log hT.le, ← hL, mul_comm]
  have hrel : chi (s - w) - chi s * (((t / (2 * Real.pi) : ℝ) : ℂ)) ^ w
      = (phiF s w L 1 - phiF s w L 0) * Complex.exp (w * L) := by
    have hexp : Complex.exp (-(w * L)) * Complex.exp (w * L) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hcp]
    unfold phiF
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_zero, neg_zero,
      Complex.exp_zero, mul_one]
    linear_combination (-(chi (s - w))) * hexp
  have hnorm_e : ‖Complex.exp (w * L)‖ = (t / (2 * Real.pi)) ^ w.re := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hT, ← hL, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  calc ‖chi (s - w) - chi s * (((t / (2 * Real.pi) : ℝ) : ℂ)) ^ w‖
      = ‖phiF s w L 1 - phiF s w L 0‖ * (t / (2 * Real.pi)) ^ w.re := by
        rw [hrel, norm_mul, hnorm_e]
    _ ≤ (Real.exp 72 * (44 * (1 + ‖w‖) ^ 2 / t) * (1 - 0)) * (t / (2 * Real.pi)) ^ w.re :=
        mul_le_mul_of_nonneg_right hdiff (Real.rpow_nonneg hT.le _)
    _ = 44 * Real.exp 72 * (1 + ‖w‖) ^ 2 / t * (t / (2 * Real.pi)) ^ w.re := by ring


-- ===== copied from A.lean =====

open Real MeasureTheory Complex

namespace AFE

/-- The Gaussian line integral: for every real `c` and `L`,
`∫ v, exp((c+iv)²) · exp(-(c+iv) L) dv = √π · exp(-L²/4)`. -/
theorem gauss_line (c L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) =
      (Real.sqrt π : ℂ) * Complex.exp (-(L : ℂ) ^ 2 / 4) := by
  have key : ∀ v : ℝ, ((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L =
      (-1 : ℂ) * (v : ℂ) ^ 2 + (I * (2 * c - L)) * v + (c ^ 2 - c * L) := by
    intro v
    ring_nf
    rw [I_sq]
    ring
  simp_rw [key]
  rw [integral_cexp_quadratic (by norm_num : ((-1 : ℂ)).re < 0)]
  have h1 : ((π : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  rw [h1]
  congr 1
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- `1/w` as a Laplace integral when `Re w > 0`. -/
theorem inv_eq_laplace {w : ℂ} (hw : 0 < w.re) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (-w * u) = 1 / w := by
  have h := integral_exp_mul_complex_Ioi (a := -w) (by simp; linarith) 0
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  rw [h]
  simp

theorem norm_integrand (c v L u : ℝ) :
    ‖Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ))‖ =
      Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) * Real.exp (-c * u) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
  ring

theorem integrable_prod_integrand {c : ℝ} (hc : 0 < c) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (((c : ℂ) + p.1 * I) ^ 2 -
      ((c : ℂ) + p.1 * I) * ((L + p.2 : ℝ) : ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hf : Integrable (fun v : ℝ => (Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) : ℝ)) volume := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (c ^ 2 - c * L))
    simpa using this
  have hg : Integrable (fun u : ℝ => Real.exp (-c * u)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hprod := hf.mul_prod hg
  refine hprod.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [norm_integrand]

/-- Mellin transform of the Gaussian kernel, right of the pole. -/
theorem mellin_pos {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I) =
      (Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L + u : ℝ) : ℂ) ^ 2 / 4) := by
  have step1 : ∀ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) /
      ((c : ℂ) + v * I) = ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ)) := by
    intro v
    have hre : 0 < ((c : ℂ) + v * I).re := by simp; exact hc
    rw [div_eq_mul_one_div, ← inv_eq_laplace hre, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_integral_swap (integrable_prod_integrand hc L)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only
  rw [gauss_line c (L + u)]

/-- `1/w` as a Laplace integral when `Re w < 0`. -/
theorem inv_eq_laplace_neg {w : ℂ} (hw : w.re < 0) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (w * u) = -(1 / w) := by
  have h := integral_exp_mul_complex_Ioi (a := w) hw 0
  rw [h]
  simp [neg_div]

theorem norm_integrand_neg (c v L u : ℝ) :
    ‖Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L - u : ℝ) : ℂ))‖ =
      Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) * Real.exp (c * u) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
  ring

theorem integrable_prod_integrand_neg {c : ℝ} (hc : c < 0) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (((c : ℂ) + p.1 * I) ^ 2 -
      ((c : ℂ) + p.1 * I) * ((L - p.2 : ℝ) : ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hf : Integrable (fun v : ℝ => (Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) : ℝ)) volume := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (c ^ 2 - c * L))
    simpa using this
  have hg : Integrable (fun u : ℝ => Real.exp (c * u)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi hc 0
  have hprod := hf.mul_prod hg
  refine hprod.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [norm_integrand_neg]

/-- Mellin transform of the Gaussian kernel, left of the pole. -/
theorem mellin_neg {c : ℝ} (hc : c < 0) (L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I) =
      -((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L - u : ℝ) : ℂ) ^ 2 / 4)) := by
  have step1 : ∀ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) /
      ((c : ℂ) + v * I) = -∫ u : ℝ in Set.Ioi 0,
        Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L - u : ℝ) : ℂ)) := by
    intro v
    have hre : ((c : ℂ) + v * I).re < 0 := by simp; exact hc
    rw [div_eq_mul_one_div, show (1 / ((c : ℂ) + v * I)) =
      -∫ u : ℝ in Set.Ioi 0, Complex.exp (((c : ℂ) + v * I) * u) by
        rw [inv_eq_laplace_neg hre, neg_neg]]
    rw [mul_neg, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_neg, integral_integral_swap (integrable_prod_integrand_neg hc L)]
  rw [← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only
  rw [gauss_line c (L - u)]

theorem integrable_shift_gauss (L : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (-((L + x : ℝ) : ℂ) ^ 2 / 4)) := by
  have hf : Integrable (fun x : ℝ => Complex.exp (-(1 / 4 : ℂ) * (x : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq (by norm_num)
  have := hf.comp_add_left L
  refine this.congr (Filter.Eventually.of_forall (fun x => ?_))
  push_cast
  ring_nf

theorem gauss_split (L : ℝ) :
    (∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L + u : ℝ) : ℂ) ^ 2 / 4)) +
      (∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L - u : ℝ) : ℂ) ^ 2 / 4)) =
      2 * (Real.sqrt π : ℂ) := by
  set h : ℝ → ℂ := fun x => Complex.exp (-((L + x : ℝ) : ℂ) ^ 2 / 4) with hh
  have h2 : (∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L - u : ℝ) : ℂ) ^ 2 / 4)) =
      ∫ u : ℝ in Set.Iic 0, h u := by
    have key := integral_comp_neg_Ioi (E := ℂ) 0 h
    rw [neg_zero] at key
    rw [← key]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp [hh, sub_eq_add_neg]
  have hi := integrable_shift_gauss L
  rw [h2, add_comm, intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  have htrans : ∫ x : ℝ, h x = ∫ x : ℝ, Complex.exp (-(1 / 4 : ℂ) * (x : ℂ) ^ 2) := by
    rw [show (fun x : ℝ => h x) = fun x : ℝ => (fun y : ℝ => Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2)) (L + x) by
      funext x; simp only [hh]; congr 1; push_cast; ring]
    exact integral_add_left_eq_self (fun y : ℝ => Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2)) L
  rw [htrans, integral_gaussian_complex (by norm_num)]
  rw [show (π : ℂ) / (1 / 4) = ((4 * π : ℝ) : ℂ) by push_cast; ring]
  rw [show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  push_cast
  ring

/-- **The jump across the pole.** For `c > 0 > c'`, the two line integrals differ by `2π`. -/
theorem mellin_jump {c c' : ℝ} (hc : 0 < c) (hc' : c' < 0) (L : ℝ) :
    (∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I)) -
      (∫ v : ℝ, Complex.exp (((c' : ℂ) + v * I) ^ 2 - ((c' : ℂ) + v * I) * L) /
        ((c' : ℂ) + v * I)) = 2 * π := by
  rw [mellin_pos hc, mellin_neg hc', sub_neg_eq_add, ← mul_add, gauss_split]
  rw [← mul_assoc, mul_comm (Real.sqrt π : ℂ) 2, mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (le_of_lt Real.pi_pos)]

end AFE


-- ===== B4: left line / dual sum =====
open Complex Real MeasureTheory Set Filter Topology

-- ===== B4 =====
namespace B4

lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ 2 ^ n * (1 + x ^ n) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ 2 ^ n * (1 + x ^ n) := by
        have : 0 ≤ x ^ n := pow_nonneg hx n
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
  · calc (1 + x) ^ n ≤ (2 * x) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * x ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (1 + x ^ n) := by gcongr; linarith

lemma integrable_poly_gauss (n : ℕ) :
    Integrable (fun v : ℝ => (1 + |v|) ^ n * Real.exp (-v ^ 2)) := by
  have h1 : Integrable (fun v : ℝ => v ^ ((n : ℕ) : ℝ) * Real.exp (-1 * v ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq one_pos (by have := n.cast_nonneg (α := ℝ); linarith)
  simp_rw [Real.rpow_natCast, neg_one_mul] at h1
  have h0 : Integrable (fun v : ℝ => Real.exp (-1 * v ^ 2)) := integrable_exp_neg_mul_sq one_pos
  simp_rw [neg_one_mul] at h0
  have h := (h0.add h1.norm).const_mul (2 ^ n)
  refine h.mono' (by fun_prop) (Eventually.of_forall (fun v => ?_))
  have he : 0 < Real.exp (-v ^ 2) := Real.exp_pos _
  show ‖(1 + |v|) ^ n * Real.exp (-v ^ 2)‖ ≤ 2 ^ n * (Real.exp (-v ^ 2) + ‖v ^ n * Real.exp (-v ^ 2)‖)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg he.le]
  have := one_add_pow_le (abs_nonneg v) n
  calc (1 + |v|) ^ n * Real.exp (-v ^ 2) ≤ (2 ^ n * (1 + |v| ^ n)) * Real.exp (-v ^ 2) := by gcongr
    _ = _ := by ring

/- ### Bounds for ζ -/

lemma zeta_bound_left : ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
    ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4 := by
  obtain ⟨C, hC, hCb⟩ := zeta_strip_bound
  let K : Set ℂ := Set.Icc (-2:ℝ) (-1/4) ×ℂ Set.Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn riemannZeta K := by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).continuousAt.continuousWithinAt
    rintro rfl
    have := (Complex.mem_reProdIm.mp hz).1
    simp only [Complex.one_re, Set.mem_Icc] at this
    linarith [this.2]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C + |M| + 1, by positivity, fun z h0 h1 => ?_⟩
  have hp : 1 ≤ (1 + |z.im|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg z.im])
  have hM0 := abs_nonneg M
  rcases le_or_gt 1 |z.im| with h | h
  · have h3 := hCb z (by linarith) (by linarith) h
    have h2 : |z.im| ^ 4 ≤ (1 + |z.im|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4
    have h4 : C * |z.im| ^ 4 ≤ C * (1 + |z.im|) ^ 4 := mul_le_mul_of_nonneg_left h2 hC.le
    have h5 : 0 ≤ (|M| + 1) * (1 + |z.im|) ^ 4 := by positivity
    nlinarith
  · have h3 := hM z (Complex.mem_reProdIm.mpr ⟨⟨h0, h1⟩, abs_le.mp h.le⟩)
    have h4 : 0 ≤ C * (1 + |z.im|) ^ 4 := by positivity
    have h5 : |M| + 1 ≤ (|M| + 1) * (1 + |z.im|) ^ 4 := le_mul_of_one_le_right (by positivity) hp
    nlinarith [le_abs_self M]

/-- `ζ(5/4)`-type constant. -/
noncomputable def Zc : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (5/4 : ℝ)

lemma summable_Zc : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (5/4 : ℝ)) := by
  have := (Real.summable_one_div_nat_add_rpow 1 (5/4)).mpr (by norm_num)
  refine this.congr (fun n => ?_)
  rw [abs_of_pos (by positivity)]

lemma Zc_nonneg : 0 ≤ Zc := tsum_nonneg (fun n => by positivity)

lemma zeta_bound_right {z : ℂ} (hz : z.re = 5/4) : ‖riemannZeta z‖ ≤ Zc := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [hz]; norm_num)]
  have hn : ∀ n : ℕ, ‖1 / ((n:ℂ) + 1) ^ z‖ = 1 / ((n:ℝ) + 1) ^ (5/4:ℝ) := by
    intro n
    rw [norm_div, norm_one, show ((n:ℂ) + 1) = (((n:ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (by positivity), hz]
  have hs : Summable (fun n : ℕ => ‖1 / ((n:ℂ) + 1) ^ z‖) := by
    simp_rw [hn]; exact summable_Zc
  calc _ ≤ ∑' n : ℕ, ‖1 / ((n:ℂ) + 1) ^ z‖ := norm_tsum_le_tsum_norm hs
    _ = Zc := by simp_rw [hn]; rfl

/- ### Functional equation in the `Gammaℝ` form -/

lemma zeta_fe {z : ℂ} (hz0 : z ≠ 0) (hre : z.re < 1) :
    riemannZeta z = chi z * riemannZeta (1 - z) := by
  have h1 : (1 - z) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hG : Gammaℝ (1 - z) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [riemannZeta_def_of_ne_zero hz0, riemannZeta_def_of_ne_zero h1,
    completedRiemannZeta_one_sub, chi, div_mul_div_comm, mul_comm (Gammaℝ (1 - z)),
    mul_div_mul_right _ _ hG]

/- ### Dirichlet series of `ζ²` -/

lemma zeta_sq_hasSum {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n : ℕ => LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) z n)
      (riemannZeta z ^ 2) := by
  have hζ : LSeriesHasSum (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) :
      ArithmeticFunction ℂ) n) z (riemannZeta z) := by
    have := ArithmeticFunction.LSeriesHasSum_zeta hz
    convert this using 2 with n
    simp [ArithmeticFunction.natCoe_apply]
  have h := ArithmeticFunction.LSeriesHasSum_mul hζ hζ
  have hs : (ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) =
      ArithmeticFunction.sigma 0 := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
  rw [← ArithmeticFunction.natCoe_mul, hs] at h
  simp only [ArithmeticFunction.natCoe_apply] at h
  rw [sq]
  exact h

/- ### Shifting a vertical line integral -/

lemma shift_line {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
    (ha : Integrable (fun y : ℝ => f (a + y * I))) (hb : Integrable (fun y : ℝ => f (b + y * I)))
    (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (hbd : ∀ x y : ℝ, a ≤ x → x ≤ b → ‖f (x + y * I)‖ ≤ g |y|) :
    ∫ y : ℝ, f (a + y * I) = ∫ y : ℝ, f (b + y * I) := by
  have key : ∀ T : ℝ, (∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in a..b, f (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, f (b + y * I)) - I • (∫ y : ℝ in (-T)..T, f (a + y * I)) = 0 := by
    intro T
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩ ?_
    · simpa using this
    · intro z hz
      rw [Complex.mem_reProdIm] at hz
      have h1 := hz.1
      rw [Set.uIcc_of_le hab] at h1
      exact (hd z h1.1 h1.2).differentiableWithinAt
  have hH : ∀ y : ℝ → ℝ, (∀ T, |y T| = |T|) →
      Tendsto (fun T => ∫ x : ℝ in a..b, f (x + (y T : ℂ) * I)) atTop (𝓝 0) := by
    intro y hy
    have hlim : Tendsto (fun T : ℝ => g |T| * |b - a|) atTop (𝓝 0) := by
      have := (hg.comp (tendsto_abs_atTop_atTop)).mul_const |b - a|
      simpa using this
    refine squeeze_zero_norm (fun T => ?_) hlim
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    rw [Set.uIoc_of_le hab] at hx
    rw [← hy T]
    exact hbd x (y T) hx.1.le hx.2
  have hA := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hB := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := (((hH (fun T => -T) (fun T => abs_neg T)).sub (hH id (fun T => rfl))).add
    (hB.const_smul I)).sub (hA.const_smul I)
  have h0 : Tendsto (fun _ : ℝ => (0:ℂ)) atTop
      (𝓝 ((0:ℂ) - 0 + I • (∫ y : ℝ, f (b + y * I)) - I • (∫ y : ℝ, f (a + y * I)))) := by
    refine hlim.congr (fun T => ?_)
    exact key T
  have := tendsto_nhds_unique h0 tendsto_const_nhds
  simp only [sub_self, zero_add, smul_eq_mul] at this
  have h2 : I * ((∫ y : ℝ, f (b + y * I)) - ∫ y : ℝ, f (a + y * I)) = 0 := by
    rw [mul_sub]; exact this
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h I_ne_zero
  · exact (sub_eq_zero.mp h).symm

/- ### Set-up -/

noncomputable def sP (t : ℝ) : ℂ := 1 / 2 + I * t
noncomputable def XP (t : ℝ) : ℝ := t / (2 * π)
noncomputable def wl (v : ℝ) : ℂ := ((-3/4 : ℝ) : ℂ) + v * I

/-- `F(w) = ζ(s+w)² X^w e^{w²} / w`, `s = 1/2 + it`, `X = t/2π`. -/
noncomputable def Fz (t : ℝ) (w : ℂ) : ℂ :=
  riemannZeta ((1 / 2 + I * t) + w) ^ 2 * (((t / (2 * π) : ℝ)) : ℂ) ^ w * Complex.exp (w ^ 2) / w

/-- `V(y) = (1/(2√π)) ∫_0^∞ exp(-(log y + u)²/4) du`. -/
noncomputable def Vf (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)

lemma Fz_eq (t : ℝ) (w : ℂ) :
    Fz t w = riemannZeta (sP t + w) ^ 2 * ((XP t : ℝ) : ℂ) ^ w * Complex.exp (w ^ 2) / w := rfl

@[simp] lemma sP_re (t : ℝ) : (sP t).re = 1/2 := by simp [sP]
@[simp] lemma sP_im (t : ℝ) : (sP t).im = t := by simp [sP]
@[simp] lemma wl_re (v : ℝ) : (wl v).re = -3/4 := by simp [wl]
@[simp] lemma wl_im (v : ℝ) : (wl v).im = v := by simp [wl]

lemma XP_pos {t : ℝ} (ht : 0 < t) : 0 < XP t := by unfold XP; positivity
lemma XP_one_le {t : ℝ} (ht : 2 * π ≤ t) : 1 ≤ XP t := by
  unfold XP; rw [le_div_iff₀ (by positivity)]; linarith
lemma XP_le {t : ℝ} (ht : 0 ≤ t) : XP t ≤ t := by
  unfold XP; rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]

lemma wl_ne (v : ℝ) : wl v ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num [wl] at this

lemma norm_wl_ge (v : ℝ) : 3/4 ≤ ‖wl v‖ := by
  have := Complex.abs_re_le_norm (wl v)
  rw [wl_re] at this; norm_num at this; linarith

lemma norm_wl_le (v : ℝ) : ‖wl v‖ ≤ 3/4 + |v| := by
  have := Complex.norm_le_abs_re_add_abs_im (wl v)
  rw [wl_re, wl_im] at this; norm_num at this; linarith

lemma norm_exp_sq (w : ℂ) : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [sq]

lemma norm_exp_wl_sq (v : ℝ) :
    ‖Complex.exp (wl v ^ 2)‖ = Real.exp (9/16) * Real.exp (-v ^ 2) := by
  rw [norm_exp_sq, ← Real.exp_add, wl_re, wl_im]; congr 1; ring

lemma norm_X_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) :
    ‖((XP t : ℝ) : ℂ) ^ w‖ = (XP t) ^ w.re :=
  norm_cpow_eq_rpow_re_of_pos (XP_pos ht) w

lemma cont_line {f : ℂ → ℂ} {c : ℝ} (h : ∀ v : ℝ, DifferentiableAt ℂ f (c + v * I)) :
    Continuous (fun v : ℝ => f (c + v * I)) :=
  continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := f) (h v).continuousAt (by fun_prop)


lemma integrable_gauss : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) := by
  have h0 : Integrable (fun v : ℝ => Real.exp (-1 * v ^ 2)) := integrable_exp_neg_mul_sq one_pos
  simpa only [neg_one_mul] using h0

lemma tendsto_poly_gauss (n : ℕ) :
    Tendsto (fun y : ℝ => (1 + y) ^ n * Real.exp (-y ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2 ^ n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    calc (1 + y) ^ n * Real.exp (-y ^ 2) ≤ (2 * y) ^ n * Real.exp (-y) := by
          gcongr
          · linarith
          · nlinarith
      _ = 2 ^ n * (y ^ n * Real.exp (-y)) := by ring

/- ### `F` on the strip `-2 ≤ Re w ≤ -3/4` -/

lemma Fz_diff {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w.re ≤ -3/4) : DifferentiableAt ℂ (Fz t) w := by
  have hX : (((t / (2 * π) : ℝ)) : ℂ) ≠ 0 := by
    have : t / (2 * π) ≠ 0 := by positivity
    exact_mod_cast this
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : (1 / 2 + I * t) + w ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hz : DifferentiableAt ℂ (fun w => riemannZeta ((1 / 2 + I * t) + w)) w :=
    (differentiableAt_riemannZeta h1).comp w ((differentiableAt_const _).add differentiableAt_id)
  exact (((hz.pow 2).mul (differentiableAt_id.const_cpow (Or.inl hX))).mul
    ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0

lemma Fz_bound {A : ℝ} (hAb : ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
      ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4)
    {t : ℝ} (ht : 2 * π ≤ t) {w : ℂ} (h0 : -2 ≤ w.re) (h1 : w.re ≤ -3/4) :
    ‖Fz t w‖ ≤ A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 *
      ((1 + |w.im|) ^ 8 * Real.exp (-w.im ^ 2)) := by
  have htp : 0 < t := by linarith [Real.pi_pos]
  have hX1 := XP_one_le ht
  rw [Fz_eq]
  have hz := hAb (sP t + w) (by simp; linarith) (by simp; linarith)
  have him : (sP t + w).im = t + w.im := by simp
  rw [him] at hz
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_exp_sq, norm_X_cpow htp]
  have hXp : (XP t) ^ w.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hexp : Real.exp (w.re ^ 2 - w.im ^ 2) ≤ Real.exp 4 * Real.exp (-w.im ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hw : 3/4 ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w; rw [abs_of_neg (by linarith)] at this; linarith
  have hpoly : (1 + |t + w.im|) ^ 4 ≤ (1 + t) ^ 4 * (1 + |w.im|) ^ 4 := by
    rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
    have := abs_add_le t w.im; rw [abs_of_pos htp] at this; nlinarith [abs_nonneg w.im]
  have hzz : ‖riemannZeta (sP t + w)‖ ^ 2 ≤ A ^ 2 * ((1 + t) ^ 8 * (1 + |w.im|) ^ 8) := by
    have hA0 : 0 ≤ A * (1 + |t + w.im|) ^ 4 := (norm_nonneg _).trans hz
    have hA : 0 ≤ A := by
      by_contra hneg; push_neg at hneg
      have : 0 < (1 + |t + w.im|) ^ 4 := by positivity
      nlinarith
    calc ‖riemannZeta (sP t + w)‖ ^ 2 ≤ (A * (1 + |t + w.im|) ^ 4) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hz 2
      _ ≤ (A * ((1 + t) ^ 4 * (1 + |w.im|) ^ 4)) ^ 2 := by gcongr
      _ = A ^ 2 * ((1 + t) ^ 8 * (1 + |w.im|) ^ 8) := by ring
  rw [div_le_iff₀ (by linarith)]
  calc ‖riemannZeta (sP t + w)‖ ^ 2 * XP t ^ w.re * Real.exp (w.re ^ 2 - w.im ^ 2)
      ≤ (A ^ 2 * ((1 + t) ^ 8 * (1 + |w.im|) ^ 8)) * 1 *
          (Real.exp 4 * Real.exp (-w.im ^ 2)) := by gcongr
    _ = (A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 *
          ((1 + |w.im|) ^ 8 * Real.exp (-w.im ^ 2))) * (3/4) := by ring
    _ ≤ _ := by gcongr

lemma Fz_integrable {A : ℝ} (hAb : ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
      ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4)
    {t : ℝ} (ht : 2 * π ≤ t) {c : ℝ} (h0 : -2 ≤ c) (h1 : c ≤ -3/4) :
    Integrable (fun v : ℝ => Fz t (c + v * I)) := by
  have htp : 0 < t := by linarith [Real.pi_pos]
  refine ((integrable_poly_gauss 8).const_mul (A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8)).mono'
    (cont_line (fun v => Fz_diff htp (by simp; linarith))).aestronglyMeasurable
    (Eventually.of_forall (fun v => ?_))
  have := Fz_bound hAb ht (w := c + v * I) (by simp; linarith) (by simp; linarith)
  have e1 : ((c : ℂ) + v * I).im = v := by simp
  rw [e1] at this
  exact this.trans (le_of_eq (by ring))

lemma shift_Fz {A : ℝ} (hAb : ∀ z : ℂ, -2 ≤ z.re → z.re ≤ -1/4 →
      ‖riemannZeta z‖ ≤ A * (1 + |z.im|) ^ 4)
    {t : ℝ} (ht : 2 * π ≤ t) :
    ∫ v : ℝ, Fz t (((-2 : ℝ) : ℂ) + v * I) = ∫ v : ℝ, Fz t (wl v) := by
  have htp : 0 < t := by linarith [Real.pi_pos]
  refine shift_line (by norm_num) (fun z _ h1 => Fz_diff htp h1)
    (Fz_integrable hAb ht le_rfl (by norm_num)) (Fz_integrable hAb ht (by norm_num) le_rfl)
    (fun y => A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 * ((1 + y) ^ 8 * Real.exp (-y ^ 2)))
    ?_ ?_
  · have := (tendsto_poly_gauss 8).const_mul (A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8)
    rw [mul_zero] at this
    exact this
  · intro x y h0 h1
    have := Fz_bound hAb ht (w := x + y * I) (by simpa using h0) (by simpa using h1)
    have e1 : ((x : ℂ) + y * I).im = y := by simp
    rw [e1] at this
    simpa only [sq_abs] using this

/- ### The main term and its Dirichlet series expansion on `Re w = -3/4` -/

/-- main term: `χ(s)² ζ(1-s-w)² X^{-w} e^{w²}/w`. -/
noncomputable def Mw (t : ℝ) (w : ℂ) : ℂ :=
  chi (sP t) ^ 2 * riemannZeta (1 - (sP t + w)) ^ 2 * ((XP t : ℝ) : ℂ) ^ (-w) *
    Complex.exp (w ^ 2) / w

/-- the `n`-th term of the expansion. -/
noncomputable def Tw (t : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (sP t - 1) *
    ((n : ℂ) ^ w * ((XP t : ℝ) : ℂ) ^ (-w) * Complex.exp (w ^ 2) / w)

lemma Mw_eq_tsum (t : ℝ) (v : ℝ) :
    Mw t (wl v) = chi (sP t) ^ 2 * ∑' n : ℕ, Tw t n (wl v) := by
  have hre : 1 < (1 - (sP t + wl v)).re := by simp; norm_num
  have hS := (zeta_sq_hasSum hre).tsum_eq
  have e : Mw t (wl v) = chi (sP t) ^ 2 * (riemannZeta (1 - (sP t + wl v)) ^ 2 *
      (((XP t : ℝ) : ℂ) ^ (-wl v) * Complex.exp (wl v ^ 2) / wl v)) := by
    unfold Mw; ring
  rw [e, ← hS, ← tsum_mul_right]
  congr 1
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw, LSeries.term_zero]
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, show 1 - (sP t + wl v) = -((sP t - 1) + wl v) by ring,
      cpow_neg, cpow_add _ _ hn', div_inv_eq_mul]
    unfold Tw
    ring

lemma Tw_diff (t : ℝ) (ht : 0 < t) (n : ℕ) {w : ℂ} (hw0 : w ≠ 0) :
    DifferentiableAt ℂ (Tw t n) w := by
  have hX : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (XP_pos ht).ne'
  exact (differentiableAt_const _).mul
    ((((differentiableAt_id.const_cpow (Or.inr hw0)).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl hX))).mul
      ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0)

lemma Mw_diff (t : ℝ) (ht : 0 < t) {w : ℂ} (hw : w.re = -3/4) :
    DifferentiableAt ℂ (Mw t) w := by
  have hX : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (XP_pos ht).ne'
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : 1 - (sP t + w) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hw] at this; norm_num at this
  have hz : DifferentiableAt ℂ (fun w => riemannZeta (1 - (sP t + w))) w :=
    (differentiableAt_riemannZeta h1).comp w
      ((differentiableAt_const _).sub ((differentiableAt_const _).add differentiableAt_id))
  exact ((((differentiableAt_const _).mul (hz.pow 2)).mul
    ((differentiableAt_id.neg).const_cpow (Or.inl hX))).mul
    ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id hw0

lemma norm_negwl_re (v : ℝ) : (-wl v).re = 3/4 := by simp; norm_num

lemma norm_Tw_le {t : ℝ} (ht : 0 < t) (n : ℕ) (v : ℝ) :
    ‖Tw t n (wl v)‖ ≤ ‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖ *
      (XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3)) * Real.exp (-v ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hnpos
  rw [LSeries.norm_term_eq, if_neg hn]
  unfold Tw
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_natCast_cpow_of_pos hnpos,
    norm_natCast_cpow_of_pos hnpos, norm_X_cpow ht, norm_exp_wl_sq, norm_negwl_re, wl_re,
    Complex.norm_natCast]
  have hXp := XP_pos ht
  have hre1 : (sP t - 1).re = -1/2 := by simp; norm_num
  have hre2 : ((5/4 : ℂ)).re = 5/4 := by norm_num
  rw [hre1, hre2]
  have hnn : (n : ℝ) ^ (-1/2 : ℝ) * (n : ℝ) ^ (-3/4 : ℝ) = 1 / (n : ℝ) ^ (5/4 : ℝ) := by
    rw [← Real.rpow_add hnr, show (-1/2 : ℝ) + -3/4 = -(5/4) by norm_num, Real.rpow_neg hnr.le,
      one_div]
  have hw := norm_wl_ge v
  set σn : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)
  calc σn * (n : ℝ) ^ (-1/2 : ℝ) * ((n : ℝ) ^ (-3/4 : ℝ) * XP t ^ (3/4 : ℝ) *
        (Real.exp (9/16) * Real.exp (-v ^ 2)) / ‖wl v‖)
      = σn * ((n : ℝ) ^ (-1/2 : ℝ) * (n : ℝ) ^ (-3/4 : ℝ)) * XP t ^ (3/4 : ℝ) *
        Real.exp (9/16) * Real.exp (-v ^ 2) / ‖wl v‖ := by ring
    _ = σn * (1 / (n : ℝ) ^ (5/4 : ℝ)) * XP t ^ (3/4 : ℝ) *
        Real.exp (9/16) * Real.exp (-v ^ 2) / ‖wl v‖ := by rw [hnn]
    _ ≤ σn * (1 / (n : ℝ) ^ (5/4 : ℝ)) * XP t ^ (3/4 : ℝ) *
        Real.exp (9/16) * Real.exp (-v ^ 2) / (3/4) := by gcongr
    _ = _ := by ring

lemma Tw_integrable {t : ℝ} (ht : 0 < t) (n : ℕ) : Integrable (fun v : ℝ => Tw t n (wl v)) := by
  refine (integrable_gauss.const_mul
    (‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖ *
      (XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3)))).mono'
    (cont_line (c := -3/4) (fun v => Tw_diff t ht n (wl_ne v))).aestronglyMeasurable
    (Eventually.of_forall (fun v => ?_))
  exact norm_Tw_le ht n v

lemma summable_term_sigma :
    Summable (fun n : ℕ =>
      ‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖) :=
  summable_norm_iff.mpr (zeta_sq_hasSum (by norm_num)).summable

lemma integral_Mw {t : ℝ} (ht : 0 < t) :
    ∫ v : ℝ, Mw t (wl v) = chi (sP t) ^ 2 * ∑' n : ℕ, ∫ v : ℝ, Tw t n (wl v) := by
  have hsum : Summable (fun n : ℕ => ∫ v : ℝ, ‖Tw t n (wl v)‖) := by
    set K : ℝ := XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun v => norm_nonneg _))
      (fun n => ?_) ((summable_term_sigma.mul_right K).mul_right (∫ v : ℝ, Real.exp (-v ^ 2)))
    calc ∫ v : ℝ, ‖Tw t n (wl v)‖ ≤ ∫ v : ℝ,
          (‖LSeries.term (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) (5/4) n‖ * K) *
            Real.exp (-v ^ 2) :=
          integral_mono (Tw_integrable ht n).norm (integrable_gauss.const_mul _)
            (fun v => norm_Tw_le ht n v)
      _ = _ := integral_const_mul _ _
  simp_rw [Mw_eq_tsum]
  rw [integral_const_mul,
    ← integral_tsum_of_summable_integral_norm (fun n => Tw_integrable ht n) hsum]

lemma integral_Tw {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≠ 0) :
    ∫ v : ℝ, Tw t n (wl v) = ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (sP t - 1) *
      (-((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (-((Real.log (XP t) - Real.log n - u : ℝ) : ℂ) ^ 2 / 4))) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hX : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (XP_pos ht).ne'
  unfold Tw
  rw [integral_const_mul, ← AFE.mellin_neg (c := -3/4) (by norm_num)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun v => ?_))
  simp only [wl]
  congr 1
  rw [cpow_def_of_ne_zero hn', cpow_def_of_ne_zero hX, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n),
    ← Complex.ofReal_log (XP_pos ht).le]
  push_cast
  ring

lemma Tw_value {t : ℝ} (ht : 0 < t) (n : ℕ) :
    -(1 / (2 * (π : ℂ))) * ∫ v : ℝ, Tw t n (wl v) =
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (sP t - 1) *
        (Vf (n / XP t) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Tw]
  rw [integral_Tw ht hn]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hJ : (∫ u : ℝ in Set.Ioi 0,
        Complex.exp (-((Real.log (XP t) - Real.log n - u : ℝ) : ℂ) ^ 2 / 4)) =
      ((∫ u : ℝ in Set.Ioi 0, Real.exp (-(Real.log (n / XP t) + u) ^ 2 / 4) : ℝ) : ℂ) := by
    refine Eq.trans ?_ integral_ofReal
    refine integral_congr_ae (Eventually.of_forall (fun u => ?_))
    rw [Real.log_div hnr (XP_pos ht).ne']
    show _ = ((Real.exp _ : ℝ) : ℂ)
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hJ, Vf]
  have hpi : (π : ℂ) = (Real.sqrt π : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hs0 : (Real.sqrt π : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi]
  push_cast
  field_simp

/- ### The pointwise error bound -/

lemma norm_Mw_le {t : ℝ} (ht : 0 < t) (v : ℝ) :
    ‖Mw t (wl v)‖ ≤ Zc ^ 2 * XP t ^ (3/4 : ℝ) * Real.exp (9/16) * (4/3) * Real.exp (-v ^ 2) := by
  have hchis : ‖chi (sP t)‖ = 1 := B5.norm_chi_half t
  have hζ : ‖riemannZeta (1 - (sP t + wl v))‖ ≤ Zc := zeta_bound_right (by simp; norm_num)
  unfold Mw
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hchis, norm_X_cpow ht,
    norm_exp_wl_sq, norm_negwl_re]
  have hw := norm_wl_ge v
  have hXp := XP_pos ht
  calc 1 ^ 2 * ‖riemannZeta (1 - (sP t + wl v))‖ ^ 2 * XP t ^ (3/4 : ℝ) *
        (Real.exp (9/16) * Real.exp (-v ^ 2)) / ‖wl v‖
      ≤ 1 ^ 2 * Zc ^ 2 * XP t ^ (3/4 : ℝ) * (Real.exp (9/16) * Real.exp (-v ^ 2)) / (3/4) := by
        gcongr
    _ = _ := by ring

lemma Mw_integrable {t : ℝ} (ht : 0 < t) : Integrable (fun v : ℝ => Mw t (wl v)) := by
  refine (integrable_gauss.const_mul _).mono'
    (cont_line (c := -3/4) (fun v => Mw_diff t ht (wl_re v))).aestronglyMeasurable
    (Eventually.of_forall (fun v => norm_Mw_le ht v))


lemma err_bound : ∃ K t₁ : ℝ, 0 ≤ K ∧ 2 * π ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ v : ℝ,
    ‖Fz t (wl v) - Mw t (wl v)‖ ≤ K * ((1 + |v|) ^ 16 * Real.exp (-v ^ 2)) := by
  obtain ⟨A, hA, hAb⟩ := zeta_bound_left
  obtain ⟨Cχ, tχ, hCχ, hχ⟩ := chi_ratio
  have hZ := Zc_nonneg
  set E9 := Real.exp (9/16) with hE9
  have hE9p : 0 < E9 := Real.exp_pos _
  set K1 := 4 * Cχ * (4 * Cχ + 2) * Zc ^ 2 * E9 * (4/3) with hK1
  set K2 := A ^ 2 * Real.exp 4 * (4/3) * 2 ^ 8 + 2 * Zc ^ 2 * E9 * (4/3) with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  refine ⟨K1 + K2, max tχ (2 * π), by positivity, le_max_right _ _, fun t ht v => ?_⟩
  have ht2 : 2 * π ≤ t := le_trans (le_max_right _ _) ht
  have htχ : tχ ≤ t := le_trans (le_max_left _ _) ht
  have htp : 0 < t := by linarith [Real.pi_pos]
  have ht1 : 1 ≤ t := by linarith [Real.pi_gt_three]
  have hX1 := XP_one_le ht2
  have hXp := XP_pos htp
  have hXt := XP_le htp.le
  set P := 1 + |v| with hPdef
  have hP : 1 ≤ P := by simp [hPdef]
  set ev := Real.exp (-v ^ 2) with hev
  have hevp : 0 < ev := Real.exp_pos _
  have hP16 : 0 ≤ P ^ 16 * ev := by positivity
  have hY : XP t ^ (3/4 : ℝ) ≤ XP t := by
    calc XP t ^ (3/4 : ℝ) ≤ XP t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = XP t := Real.rpow_one _
  have hYp : 0 < XP t ^ (3/4 : ℝ) := Real.rpow_pos_of_pos hXp _
  have hW1 := norm_wl_ge v
  have hW2 := norm_wl_le v
  have hE := norm_exp_wl_sq v
  rcases le_or_gt |v| (t / 2) with hv | hv
  · -- near range: use the χ-ratio estimate
    have hz0 : sP t + wl v ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    have hzre : (sP t + wl v).re < 1 := by simp; norm_num
    have hFE := zeta_fe hz0 hzre
    have hζ : ‖riemannZeta (1 - (sP t + wl v))‖ ≤ Zc := zeta_bound_right (by simp; norm_num)
    have hXc : ((XP t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hXp.ne'
    have hXX : ((XP t : ℝ) : ℂ) ^ (-wl v) * ((XP t : ℝ) : ℂ) ^ (wl v) = 1 := by
      rw [← cpow_add _ _ hXc]; simp
    have hchis : ‖chi (sP t)‖ = 1 := B5.norm_chi_half t
    have hcr0 := hχ t htχ (-wl v) (by rw [norm_negwl_re]; norm_num)
      (by rw [neg_im, wl_im, abs_neg]; exact hv)
    rw [sub_neg_eq_add, norm_neg, norm_negwl_re] at hcr0
    have hcr : ‖chi (sP t + wl v) - chi (sP t) * ((XP t : ℝ) : ℂ) ^ (-wl v)‖ ≤
        Cχ * (1 + ‖wl v‖) ^ 2 / t * XP t ^ (3/4 : ℝ) := hcr0
    set a := chi (sP t + wl v) with ha
    set b := chi (sP t) * ((XP t : ℝ) : ℂ) ^ (-wl v) with hb
    set ζ1 := riemannZeta (1 - (sP t + wl v)) with hζ1
    have hbn : ‖b‖ = XP t ^ (3/4 : ℝ) := by
      rw [hb, norm_mul, hchis, norm_X_cpow htp, norm_negwl_re, one_mul]
    have hdiff : Fz t (wl v) - Mw t (wl v) =
        (a - b) * (a + b) * ((XP t : ℝ) : ℂ) ^ (wl v) * ζ1 ^ 2 * Complex.exp (wl v ^ 2) / wl v := by
      rw [Fz_eq, hFE]
      unfold Mw
      rw [← hζ1, hb]
      linear_combination (chi (sP t) ^ 2 * ((XP t : ℝ) : ℂ) ^ (-wl v) * ζ1 ^ 2 *
        Complex.exp (wl v ^ 2) / wl v) * hXX
    have hapb : ‖a + b‖ ≤ ‖a - b‖ + 2 * ‖b‖ := by
      have : a + b = (a - b) + 2 * b := by ring
      rw [this]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_ofNat]
    set D := Cχ * (1 + ‖wl v‖) ^ 2 / t with hD
    have hDp : 0 ≤ D := by positivity
    have hw2 : (1 + ‖wl v‖) ^ 2 ≤ 4 * P ^ 2 := by
      have h0 : 0 ≤ 1 + ‖wl v‖ := by positivity
      have h1 : 1 + ‖wl v‖ ≤ 2 * P := by rw [hPdef]; linarith [abs_nonneg v]
      calc (1 + ‖wl v‖) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = 4 * P ^ 2 := by ring
    have hDle : D ≤ 4 * Cχ * P ^ 2 := by
      rw [hD, div_le_iff₀ htp]
      calc Cχ * (1 + ‖wl v‖) ^ 2 ≤ Cχ * (4 * P ^ 2) := by gcongr
        _ = 4 * Cχ * P ^ 2 * 1 := by ring
        _ ≤ 4 * Cχ * P ^ 2 * t := by gcongr
    have hDY : D * XP t ^ (3/4 : ℝ) ≤ 4 * Cχ * P ^ 2 := by
      have : D * XP t ^ (3/4 : ℝ) = Cχ * (1 + ‖wl v‖) ^ 2 * (XP t ^ (3/4 : ℝ) / t) := by
        rw [hD]; ring
      rw [this]
      have h3 : XP t ^ (3/4 : ℝ) / t ≤ 1 := by
        rw [div_le_one htp]; linarith
      calc Cχ * (1 + ‖wl v‖) ^ 2 * (XP t ^ (3/4 : ℝ) / t) ≤ Cχ * (4 * P ^ 2) * 1 := by
            gcongr
        _ = 4 * Cχ * P ^ 2 := by ring
    have hYY : XP t ^ (3/4 : ℝ) * XP t ^ (wl v).re = 1 := by
      rw [wl_re, ← Real.rpow_add hXp]; norm_num
    have hpoly : (4 * Cχ * P ^ 2) * (4 * Cχ * P ^ 2 + 2) ≤ 4 * Cχ * (4 * Cχ + 2) * P ^ 16 := by
      have h1 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
      have h2 : P ^ 4 ≤ P ^ 16 := pow_le_pow_right₀ hP (by norm_num)
      have h3 : 1 ≤ P ^ 2 := one_le_pow₀ hP
      have e : (4 * Cχ * P ^ 2) * (4 * Cχ * P ^ 2 + 2) = 4 * Cχ * (4 * Cχ * P ^ 4 + 2 * P ^ 2) := by
        ring
      rw [e]
      have h4 : 4 * Cχ * P ^ 4 ≤ 4 * Cχ * P ^ 16 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 2 * P ^ 2 ≤ 2 * P ^ 16 := by linarith
      have : 4 * Cχ * P ^ 4 + 2 * P ^ 2 ≤ (4 * Cχ + 2) * P ^ 16 := by
        rw [add_mul]; linarith
      calc 4 * Cχ * (4 * Cχ * P ^ 4 + 2 * P ^ 2) ≤ 4 * Cχ * ((4 * Cχ + 2) * P ^ 16) := by gcongr
        _ = _ := by ring
    rw [hdiff, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_X_cpow htp, hE]
    have habD : ‖a - b‖ ≤ D * XP t ^ (3/4 : ℝ) := hcr
    have hapb' : ‖a + b‖ ≤ D * XP t ^ (3/4 : ℝ) + 2 * XP t ^ (3/4 : ℝ) := by
      linarith [hapb, habD, hbn]
    calc ‖a - b‖ * ‖a + b‖ * XP t ^ (wl v).re * ‖ζ1‖ ^ 2 * (E9 * ev) / ‖wl v‖
        ≤ (D * XP t ^ (3/4 : ℝ)) * (D * XP t ^ (3/4 : ℝ) + 2 * XP t ^ (3/4 : ℝ)) *
            XP t ^ (wl v).re * Zc ^ 2 * (E9 * ev) / (3/4) := by
          gcongr
      _ = (D * XP t ^ (3/4 : ℝ)) * (D + 2) * (XP t ^ (3/4 : ℝ) * XP t ^ (wl v).re) * Zc ^ 2 *
            E9 * ev * (4/3) := by ring
      _ ≤ (4 * Cχ * P ^ 2) * (4 * Cχ * P ^ 2 + 2) * 1 * Zc ^ 2 * E9 * ev * (4/3) := by
          rw [hYY]; gcongr
      _ ≤ (4 * Cχ * (4 * Cχ + 2) * P ^ 16) * 1 * Zc ^ 2 * E9 * ev * (4/3) := by gcongr
      _ = K1 * (P ^ 16 * ev) := by rw [hK1]; ring
      _ ≤ (K1 + K2) * (P ^ 16 * ev) := by linarith [mul_nonneg hK2p hP16, add_mul K1 K2 (P ^ 16 * ev)]
  · -- far range: crude bounds
    have hF := Fz_bound hAb ht2 (w := wl v) (by simp; norm_num) (by simp)
    rw [wl_im] at hF
    have hM := norm_Mw_le htp v
    have h1t : (1 + t) ^ 8 ≤ 2 ^ 8 * P ^ 8 := by
      have h0 : 0 ≤ 1 + t := by linarith
      have h1 : 1 + t ≤ 2 * P := by rw [hPdef]; linarith
      calc (1 + t) ^ 8 ≤ (2 * P) ^ 8 := pow_le_pow_left₀ h0 h1 8
        _ = 2 ^ 8 * P ^ 8 := by ring
    have hF' : ‖Fz t (wl v)‖ ≤ A ^ 2 * Real.exp 4 * (4/3) * 2 ^ 8 * (P ^ 16 * ev) := by
      calc ‖Fz t (wl v)‖ ≤ A ^ 2 * Real.exp 4 * (4/3) * (1 + t) ^ 8 * (P ^ 8 * ev) := hF
        _ ≤ A ^ 2 * Real.exp 4 * (4/3) * (2 ^ 8 * P ^ 8) * (P ^ 8 * ev) := by gcongr
        _ = _ := by ring
    have hYv : XP t ^ (3/4 : ℝ) ≤ 2 * P ^ 16 := by
      have h1 : P ≤ P ^ 16 := by
        calc P = P ^ 1 := (pow_one P).symm
          _ ≤ P ^ 16 := pow_le_pow_right₀ hP (by norm_num)
      rw [hPdef] at h1 ⊢
      linarith [abs_nonneg v]
    have hM' : ‖Mw t (wl v)‖ ≤ 2 * Zc ^ 2 * E9 * (4/3) * (P ^ 16 * ev) := by
      calc ‖Mw t (wl v)‖ ≤ Zc ^ 2 * XP t ^ (3/4 : ℝ) * E9 * (4/3) * ev := hM
        _ ≤ Zc ^ 2 * (2 * P ^ 16) * E9 * (4/3) * ev := by gcongr
        _ = _ := by ring
    calc ‖Fz t (wl v) - Mw t (wl v)‖ ≤ ‖Fz t (wl v)‖ + ‖Mw t (wl v)‖ := norm_sub_le _ _
      _ ≤ K2 * (P ^ 16 * ev) := by rw [hK2, add_mul]; linarith
      _ ≤ (K1 + K2) * (P ^ 16 * ev) := by linarith [mul_nonneg hK1p hP16, add_mul K1 K2 (P ^ 16 * ev)]

/- ### The theorem -/

theorem dual_line_Fz : ∃ C t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    Integrable (fun v : ℝ => Fz t (-2 + v * I)) ∧
    ‖-(1 / (2 * (π : ℂ))) * (∫ v : ℝ, Fz t (-2 + v * I)) -
      chi (1 / 2 + I * t) ^ 2 * ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
        (n : ℂ) ^ ((1 / 2 + I * t) - 1) * (Vf (n / (t / (2 * π))) : ℂ)‖ ≤ C := by
  obtain ⟨K, t₁, hK, ht₁, hErr⟩ := err_bound
  obtain ⟨A, hA, hAb⟩ := zeta_bound_left
  set G := ∫ v : ℝ, (1 + |v|) ^ 16 * Real.exp (-v ^ 2) with hG
  refine ⟨1 / (2 * π) * (K * G), t₁, fun t ht => ?_⟩
  have ht2 : 2 * π ≤ t := le_trans ht₁ ht
  have htp : 0 < t := by linarith [Real.pi_pos]
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by push_cast; ring
  rw [← e2]
  refine ⟨Fz_integrable hAb ht2 le_rfl (by norm_num), ?_⟩
  rw [shift_Fz hAb ht2]
  have hFi : Integrable (fun v : ℝ => Fz t (wl v)) :=
    Fz_integrable hAb ht2 (c := -3/4) (by norm_num) le_rfl
  have hMi := Mw_integrable htp
  have hsplit : ∫ v : ℝ, Fz t (wl v) =
      (∫ v : ℝ, (Fz t (wl v) - Mw t (wl v))) + ∫ v : ℝ, Mw t (wl v) := by
    rw [integral_sub hFi hMi]; ring
  have hMval : -(1 / (2 * (π : ℂ))) * ∫ v : ℝ, Mw t (wl v) =
      chi (1 / 2 + I * t) ^ 2 * ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
        (n : ℂ) ^ ((1 / 2 + I * t) - 1) * (Vf (n / (t / (2 * π))) : ℂ) := by
    rw [integral_Mw htp, mul_left_comm, ← tsum_mul_left]
    congr 1
    refine tsum_congr (fun n => ?_)
    exact Tw_value htp n
  rw [hsplit, mul_add, hMval, add_sub_cancel_right, norm_mul]
  have hc : ‖-(1 / (2 * (π : ℂ)))‖ = 1 / (2 * π) := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hc]
  have hgi : Integrable (fun v : ℝ => K * ((1 + |v|) ^ 16 * Real.exp (-v ^ 2))) :=
    (integrable_poly_gauss 16).const_mul K
  have hbd : ‖∫ v : ℝ, (Fz t (wl v) - Mw t (wl v))‖ ≤ K * G := by
    rw [hG, ← integral_const_mul]
    exact norm_integral_le_of_norm_le hgi (Eventually.of_forall (fun v => hErr t ht v))
  gcongr

end B4

open B4 in
/-- **B4 (left line / dual sum).** With `s = 1/2 + it`, `X = t/2π`,
`F(w) = ζ(s+w)² X^w e^{w²}/w` and `V(y) = (1/(2√π)) ∫_0^∞ e^{-(log y + u)²/4} du`:
for `t ≥ t₀` the line integral of `F` over `Re w = -2` is integrable and
`‖-(1/2π) ∫ F(-2+iv) dv - χ(s)² Σ d(n) n^{s-1} V(n/X)‖ ≤ C` (a uniform constant). -/
theorem dual_line : ∃ C t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    Integrable (fun v : ℝ => riemannZeta ((1 / 2 + I * t) + (-2 + v * I)) ^ 2 *
      (((t / (2 * π) : ℝ)) : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) ∧
    ‖-(1 / (2 * (π : ℂ))) * (∫ v : ℝ, riemannZeta ((1 / 2 + I * t) + (-2 + v * I)) ^ 2 *
      (((t / (2 * π) : ℝ)) : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) -
      chi (1 / 2 + I * t) ^ 2 * ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
        (n : ℂ) ^ ((1 / 2 + I * t) - 1) *
        (((1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (n / (t / (2 * π))) + u) ^ 2 / 4) : ℝ) : ℂ)‖ ≤ C :=
  dual_line_Fz



/- ===== B1.lean (lines after its verbatim copy of A.lean) ===== -/

/- # B1 (contour shift) and B3 (right line) -/

namespace AFE

open Filter Topology Set

/- ## Elementary inequalities -/

lemma pow6_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 6 ≤ 720 * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp _ hx 6
  rw [show Nat.factorial 6 = 720 from rfl] at h
  have h720 : ((720 : ℕ) : ℝ) = 720 := by norm_num
  rw [h720, div_le_iff₀ (by norm_num)] at h
  linarith

lemma t12_bound {t : ℝ} (ht : 10 ≤ t) :
    t ^ 12 * Real.exp (-(t - 1) ^ 2) ≤ 2949120 * Real.exp (-t ^ 2 / 4) := by
  have h := pow6_le_exp (x := t ^ 2 / 4) (by positivity)
  have h' : (t ^ 2 / 4) ^ 6 = t ^ 12 / 4096 := by ring
  rw [h'] at h
  have h1 : t ^ 12 ≤ 2949120 * Real.exp (t ^ 2 / 4) := by linarith
  have h2 : Real.exp (t ^ 2 / 4) * Real.exp (-(t - 1) ^ 2) ≤ Real.exp (-t ^ 2 / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ t - 4) (by linarith : (0:ℝ) ≤ t)]
  calc t ^ 12 * Real.exp (-(t - 1) ^ 2)
      ≤ 2949120 * Real.exp (t ^ 2 / 4) * Real.exp (-(t - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2949120 * (Real.exp (t ^ 2 / 4) * Real.exp (-(t - 1) ^ 2)) := by ring
    _ ≤ 2949120 * Real.exp (-t ^ 2 / 4) := mul_le_mul_of_nonneg_left h2 (by norm_num)

lemma rpow_le_sum {X u : ℝ} (hX : 0 < X) (hu1 : -2 ≤ u) (hu2 : u ≤ 2) :
    X ^ u ≤ X ^ (-2:ℝ) + X ^ (2:ℝ) := by
  rcases le_total 1 X with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h hu2
    linarith [Real.rpow_pos_of_pos hX (-2:ℝ)]
  · have := Real.rpow_le_rpow_of_exponent_ge hX h hu1
    linarith [Real.rpow_pos_of_pos hX (2:ℝ)]

lemma norm_cexp_sq (w : ℂ) : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

lemma poly_bound (M C t v : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    (M + C * |t + v| ^ 6) ^ 2 * Real.exp (-v ^ 2) ≤
      (M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2 * Real.exp (-(1/2) * v ^ 2) := by
  have h1 : |t + v| ^ 6 ≤ 720 * Real.exp |t| * Real.exp |v| := by
    have := pow6_le_exp (add_nonneg (abs_nonneg t) (abs_nonneg v))
    rw [Real.exp_add] at this
    calc |t + v| ^ 6 ≤ (|t| + |v|) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le t v) 6
      _ ≤ _ := by linarith
  have hev : 1 ≤ Real.exp |v| := Real.one_le_exp (abs_nonneg v)
  have h2 : M + C * |t + v| ^ 6 ≤ (M + 720 * C * Real.exp |t|) * Real.exp |v| := by
    have : C * |t + v| ^ 6 ≤ C * (720 * Real.exp |t| * Real.exp |v|) :=
      mul_le_mul_of_nonneg_left h1 hC
    nlinarith [mul_le_mul_of_nonneg_left hev hM]
  have h3 : (M + C * |t + v| ^ 6) ^ 2 ≤
      (M + 720 * C * Real.exp |t|) ^ 2 * Real.exp (2 * |v|) := by
    have h0 : 0 ≤ M + C * |t + v| ^ 6 := by positivity
    have he : Real.exp (2 * |v|) = Real.exp |v| ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    calc _ ≤ ((M + 720 * C * Real.exp |t|) * Real.exp |v|) ^ 2 := pow_le_pow_left₀ h0 h2 2
      _ = _ := by rw [he]; ring
  have h4 : Real.exp (2 * |v|) * Real.exp (-v ^ 2) ≤ Real.exp 2 * Real.exp (-(1/2) * v ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_abs v, sq_nonneg (|v| - 2)]
  calc _ ≤ (M + 720 * C * Real.exp |t|) ^ 2 * Real.exp (2 * |v|) * Real.exp (-v ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (M + 720 * C * Real.exp |t|) ^ 2 * (Real.exp (2 * |v|) * Real.exp (-v ^ 2)) := by ring
    _ ≤ (M + 720 * C * Real.exp |t|) ^ 2 * (Real.exp 2 * Real.exp (-(1/2) * v ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = _ := by ring

/- ## The functions -/

/-- `g(w) = ζ(s+w)² X^w`. -/
noncomputable def gfun (s : ℂ) (X : ℝ) (w : ℂ) : ℂ := riemannZeta (s + w) ^ 2 * (X : ℂ) ^ w

/-- `F(w) = ζ(s+w)² X^w exp(w²) / w`. -/
noncomputable def Ffun (s : ℂ) (X : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (s + w) ^ 2 * (X : ℂ) ^ w * Complex.exp (w ^ 2) / w

/-- `H(w) = (g(w) - g(0))/w · exp(w²)`, the part of `F` without the pole at `0`. -/
noncomputable def Hfun (s : ℂ) (X : ℝ) (w : ℂ) : ℂ := dslope (gfun s X) 0 w * Complex.exp (w ^ 2)

lemma F_eq (s : ℂ) (X : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Ffun s X w = Hfun s X w + riemannZeta s ^ 2 * (Complex.exp (w ^ 2) / w) := by
  unfold Ffun Hfun
  rw [dslope_of_ne _ hw, slope_def_field]
  simp only [gfun, add_zero, Complex.cpow_zero, mul_one, sub_zero]
  ring

lemma g_diffAt (s : ℂ) {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : s + w ≠ 1) :
    DifferentiableAt ℂ (gfun s X) w := by
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : DifferentiableAt ℂ (fun w => riemannZeta (s + w)) w :=
    (differentiableAt_riemannZeta hw).comp w ((differentiableAt_const s).add differentiableAt_id)
  show DifferentiableAt ℂ (fun w => riemannZeta (s + w) ^ 2 * (X : ℂ) ^ w) w
  exact (h1.pow 2).mul (differentiableAt_id.const_cpow (Or.inl hX'))

lemma H_diffAt (s : ℂ) {X : ℝ} (hX : 0 < X) (hs : s ≠ 1) {w : ℂ} (hw : s + w ≠ 1) :
    DifferentiableAt ℂ (Hfun s X) w := by
  have hU : IsOpen {w : ℂ | s + w ≠ 1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h0 : (0 : ℂ) ∈ {w : ℂ | s + w ≠ 1} := by simpa using hs
  have hg : DifferentiableOn ℂ (gfun s X) {w : ℂ | s + w ≠ 1} :=
    fun w hw => (g_diffAt s hX hw).differentiableWithinAt
  have hd := (differentiableOn_dslope (hU.mem_nhds h0)).2 hg
  have h1 := (hd w hw).differentiableAt (hU.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w ^ 2)) w := by fun_prop
  exact h1.mul h2

lemma H_bound (s : ℂ) {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : 1 ≤ |w.im|) :
    ‖Hfun s X w‖ ≤ (‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re + ‖riemannZeta s‖ ^ 2) *
      Real.exp (w.re ^ 2 - w.im ^ 2) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_im, abs_zero] at hw; linarith
  have hnw : 1 ≤ ‖w‖ := hw.trans (Complex.abs_im_le_norm w)
  unfold Hfun
  rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, norm_mul, norm_div, norm_cexp_sq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hnum : ‖gfun s X w - gfun s X 0‖ ≤
      ‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re + ‖riemannZeta s‖ ^ 2 := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp [gfun, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  calc ‖gfun s X w - gfun s X 0‖ / ‖w‖ ≤ ‖gfun s X w - gfun s X 0‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) one_pos hnw
    _ ≤ _ := by rw [div_one]; exact hnum

lemma seg_bound {s : ℂ} {t X Mb C : ℝ} (ht : 2 ≤ t) (hX : 0 < X) {w : ℂ}
    (hre1 : -2 ≤ w.re) (hre2 : w.re ≤ 2) (him : t - 1 ≤ |w.im|)
    (hz : ‖riemannZeta (s + w)‖ ≤ Mb) (hzs : ‖riemannZeta s‖ ≤ C * t ^ 6) :
    ‖Hfun s X w‖ ≤ (Mb ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + C ^ 2 * t ^ 12) *
      (Real.exp 4 * Real.exp (-(t - 1) ^ 2)) := by
  have him1 : 1 ≤ |w.im| := by linarith
  have h := H_bound s hX him1
  have h1 : ‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re ≤ Mb ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) (rpow_le_sum hX hre1 hre2)
      (Real.rpow_nonneg hX.le _) (sq_nonneg _)
  have h2 : ‖riemannZeta s‖ ^ 2 ≤ C ^ 2 * t ^ 12 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hzs 2
    calc _ ≤ (C * t ^ 6) ^ 2 := this
      _ = _ := by ring
  have h3 : Real.exp (w.re ^ 2 - w.im ^ 2) ≤ Real.exp 4 * Real.exp (-(t - 1) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (t - 1) ^ 2 ≤ w.im ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ t - 1) him 2
      rwa [sq_abs] at this
    nlinarith
  calc ‖Hfun s X w‖ ≤ _ := h
    _ ≤ (Mb ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + C ^ 2 * t ^ 12) *
        (Real.exp 4 * Real.exp (-(t - 1) ^ 2)) :=
      mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by positivity)

/- ## Bounds for ζ on vertical segments / lines -/

lemma zeta_bdd_segment (sig : ℝ) (hsig : sig ≠ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |y| ≤ 1 → ‖riemannZeta (sig + y * I)‖ ≤ M := by
  have hc : ContinuousOn (fun y : ℝ => riemannZeta (sig + y * I)) (Set.Icc (-1) 1) := by
    intro y _
    apply ContinuousAt.continuousWithinAt
    have hne : (sig : ℂ) + y * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hsig this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun y : ℝ => (sig : ℂ) + y * I) (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun y hy => (hM y ?_).trans (le_max_left _ _)⟩
  exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩

lemma zeta_line_bound {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (sig : ℝ) (hsig : sig ≠ 1) (h1 : -3 ≤ sig) (h2 : sig ≤ 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖riemannZeta (sig + y * I)‖ ≤ M + C * |y| ^ 6 := by
  obtain ⟨M, hM0, hM⟩ := zeta_bdd_segment sig hsig
  refine ⟨M, hM0, fun y => ?_⟩
  have hCy : 0 ≤ C * |y| ^ 6 := by positivity
  rcases le_or_gt |y| 1 with hy | hy
  · linarith [hM y hy]
  · have hre : ((sig : ℂ) + y * I).re = sig := by simp
    have him : ((sig : ℂ) + y * I).im = y := by simp
    have := hg (sig + y * I) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
      (by rw [him]; exact hy.le)
    rw [him] at this
    linarith

/- ## Integrability on the vertical lines -/

lemma norm_F (s : ℂ) {X : ℝ} (hX : 0 < X) (w : ℂ) :
    ‖Ffun s X w‖ = ‖riemannZeta (s + w)‖ ^ 2 * X ^ w.re * Real.exp (w.re ^ 2 - w.im ^ 2) / ‖w‖ := by
  unfold Ffun
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hX, norm_cexp_sq]

lemma F_line_continuous {t X c : ℝ} (hX : 0 < X) (hc0 : c ≠ 0) (hc1 : c ≠ 1/2) :
    Continuous (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X (c + v * I)) := by
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  rw [continuous_iff_continuousAt]
  intro v
  have hw : ((c : ℂ) + v * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hc0 this
  have hs1 : (1/2 : ℂ) + t * I + (c + v * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; apply hc1; linarith
  unfold Ffun
  have hl : Continuous (fun v : ℝ => (c : ℂ) + v * I) := by fun_prop
  apply ContinuousAt.div _ hl.continuousAt hw
  apply ContinuousAt.mul
  apply ContinuousAt.mul
  · apply ContinuousAt.pow
    exact (differentiableAt_riemannZeta hs1).continuousAt.comp
      (f := fun v : ℝ => (1/2 : ℂ) + t * I + (c + v * I)) (by fun_prop)
  · exact ContinuousAt.const_cpow hl.continuousAt (Or.inl hX')
  · exact (Complex.continuous_exp.comp (hl.pow 2)).continuousAt

lemma F_line_integrable {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (t : ℝ) {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : c = 2 ∨ c = -2) :
    Integrable (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X (c + v * I)) := by
  have hc0 : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have hc1 : c ≠ 1/2 := by rcases hc with h | h <;> rw [h] <;> norm_num
  have habs : |c| = 2 := by rcases hc with h | h <;> rw [h] <;> norm_num
  obtain ⟨M, hM0, hM⟩ := zeta_line_bound hC hg (1/2 + c) (by intro h; apply hc1; linarith)
    (by rcases hc with h | h <;> rw [h] <;> norm_num) (by rcases hc with h | h <;> rw [h] <;> norm_num)
  have hint : Integrable (fun v : ℝ => (X ^ c * Real.exp (c ^ 2) / 2) *
      ((M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2 * Real.exp (-(1/2) * v ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
      ((M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2)).const_mul _
  refine hint.mono' (F_line_continuous hX hc0 hc1).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have hre : ((c : ℂ) + v * I).re = c := by simp
  have him : ((c : ℂ) + v * I).im = v := by simp
  have hz : ‖riemannZeta ((1/2 : ℂ) + t * I + (c + v * I))‖ ≤ M + C * |t + v| ^ 6 := by
    have := hM (t + v)
    have he : ((1/2 + c : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I = (1/2 : ℂ) + t * I + (c + v * I) := by
      push_cast; ring
    rw [he] at this; exact this
  have hw2 : 2 ≤ ‖(c : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + v * I); rw [hre, habs] at this; exact this
  have hpb := poly_bound M C t v hM0 hC.le
  rw [norm_F _ hX, hre, him]
  have hXc : 0 < X ^ c := Real.rpow_pos_of_pos hX c
  have hz2 : ‖riemannZeta ((1/2 : ℂ) + t * I + (c + v * I))‖ ^ 2 ≤ (M + C * |t + v| ^ 6) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hexp : Real.exp (c ^ 2 - v ^ 2) = Real.exp (c ^ 2) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc ‖riemannZeta ((1/2 : ℂ) + t * I + (c + v * I))‖ ^ 2 * X ^ c *
        (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) / ‖(c : ℂ) + v * I‖
      ≤ (M + C * |t + v| ^ 6) ^ 2 * X ^ c * (Real.exp (c ^ 2) * Real.exp (-v ^ 2)) / 2 := by
        apply div_le_div₀ (by positivity) _ (by norm_num) hw2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz2 hXc.le) (by positivity)
    _ = (X ^ c * Real.exp (c ^ 2) / 2) * ((M + C * |t + v| ^ 6) ^ 2 * Real.exp (-v ^ 2)) := by ring
    _ ≤ (X ^ c * Real.exp (c ^ 2) / 2) *
        ((M + 720 * C * Real.exp |t|) ^ 2 * Real.exp 2 * Real.exp (-(1/2) * v ^ 2)) :=
        mul_le_mul_of_nonneg_left hpb (by positivity)

lemma E_line_integrable {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun v : ℝ => Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I)) := by
  have hw : ∀ v : ℝ, (c:ℂ) + v * I ≠ 0 := by
    intro v h; have := congrArg Complex.re h; simp at this; exact hc this
  have hint : Integrable (fun v : ℝ => (Real.exp (c ^ 2) / |c|) * Real.exp (-1 * v ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  refine hint.mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact (Continuous.div (by fun_prop) (by fun_prop) hw).aestronglyMeasurable
  · have hre : ((c : ℂ) + v * I).re = c := by simp
    have him : ((c : ℂ) + v * I).im = v := by simp
    rw [norm_div, norm_cexp_sq, hre, him]
    have hn : |c| ≤ ‖(c:ℂ) + v * I‖ := by
      have := Complex.abs_re_le_norm ((c:ℂ) + v * I); rwa [hre] at this
    have hcpos : 0 < |c| := abs_pos.mpr hc
    calc Real.exp (c ^ 2 - v ^ 2) / ‖(c:ℂ) + v * I‖ ≤ Real.exp (c ^ 2 - v ^ 2) / |c| :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hcpos hn
      _ = _ := by rw [show c ^ 2 - v ^ 2 = c ^ 2 + (-1 * v ^ 2) by ring, Real.exp_add]; ring

lemma H_line_integrable {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (t : ℝ) {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : c = 2 ∨ c = -2) :
    Integrable (fun v : ℝ => Hfun ((1/2 : ℂ) + t * I) X (c + v * I)) := by
  have hc0 : c ≠ 0 := by rcases hc with h | h <;> rw [h] <;> norm_num
  refine ((F_line_integrable hC hg t hX hc).sub ((E_line_integrable hc0).const_mul
    (riemannZeta ((1/2 : ℂ) + t * I) ^ 2))).congr (Eventually.of_forall fun v => ?_)
  have hw : (c:ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hc0 this
  simp only [Pi.sub_apply]
  rw [F_eq _ X hw]
  ring

/- ## Decay of horizontal integrals -/

lemma H_horiz_decay {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| → ‖riemannZeta z‖ ≤ C * |z.im| ^ 6)
    (t : ℝ) {X : ℝ} (hX : 0 < X) :
    Tendsto (fun T : ℝ => ∫ x in (-2:ℝ)..2, Hfun ((1/2 : ℂ) + t * I) X (x + T * I))
      (cocompact ℝ) (𝓝 0) := by
  have hZ0 : 0 ≤ ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2 := sq_nonneg _
  have hP0 : 0 ≤ X ^ (-2:ℝ) + X ^ (2:ℝ) := by positivity
  obtain ⟨Q, hQ0, hQ⟩ : ∃ Q : ℝ, 0 ≤ Q ∧ Q = 720 * C * Real.exp |t| := ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ K = (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) +
      ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) * Real.exp 4 * Real.exp 2 := ⟨_, by positivity, rfl⟩
  have hpt : ∀ T : ℝ, |t| + 1 ≤ |T| → ∀ x : ℝ, -2 ≤ x → x ≤ 2 →
      ‖Hfun ((1/2 : ℂ) + t * I) X (x + T * I)‖ ≤ K * Real.exp (-(1/2) * T ^ 2) := by
    intro T hT x hx1 hx2
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have him : ((x : ℂ) + T * I).im = T := by simp
    have hT1 : 1 ≤ |((x : ℂ) + T * I).im| := by rw [him]; linarith [abs_nonneg t]
    have hb := H_bound ((1/2 : ℂ) + t * I) hX hT1
    rw [hre, him] at hb
    have htT : 1 ≤ |t + T| := by
      have h := abs_add_le (t + T) (-t)
      rw [abs_neg, show t + T + -t = T by ring] at h
      linarith
    have hzre : ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I)).re = 1/2 + x := by norm_num
    have hzim : ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I)).im = t + T := by norm_num
    have hz := hg _ (by rw [hzre]; linarith) (by rw [hzre]; linarith) (by rw [hzim]; exact htT)
    rw [hzim] at hz
    have h6 : |t + T| ^ 6 ≤ 720 * Real.exp |t| * Real.exp |T| := by
      have := pow6_le_exp (abs_nonneg (t + T))
      have h2 : Real.exp |t + T| ≤ Real.exp |t| * Real.exp |T| := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (abs_add_le t T)
      linarith
    have hzQ : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ≤ Q * Real.exp |T| := by
      have := mul_le_mul_of_nonneg_left h6 hC.le
      rw [hQ]; linarith
    have hz2 : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ^ 2 ≤
        Q ^ 2 * Real.exp (2 * |T|) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hzQ 2
      have he : Real.exp (2 * |T|) = Real.exp |T| ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      rw [he]
      calc _ ≤ (Q * Real.exp |T|) ^ 2 := this
        _ = _ := by ring
    have hXx := rpow_le_sum hX hx1 hx2
    have hE1 : 1 ≤ Real.exp (2 * |T|) := Real.one_le_exp (by positivity)
    have hnum : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ^ 2 * X ^ x +
        ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2 ≤
        (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
          Real.exp (2 * |T|) := by
      have h1 : ‖riemannZeta ((1/2 : ℂ) + t * I + ((x : ℂ) + T * I))‖ ^ 2 * X ^ x ≤
          Q ^ 2 * Real.exp (2 * |T|) * (X ^ (-2:ℝ) + X ^ (2:ℝ)) :=
        mul_le_mul hz2 hXx (Real.rpow_nonneg hX.le _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hE1 hZ0]
    have hex : Real.exp (x ^ 2 - T ^ 2) ≤ Real.exp 4 * Real.exp (-T ^ 2) := by
      have hx4 : x ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) hx2
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have hfin : Real.exp (2 * |T|) * Real.exp (-T ^ 2) ≤ Real.exp 2 * Real.exp (-(1/2) * T ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      linarith [sq_abs T, sq_nonneg (|T| - 2)]
    calc _ ≤ _ := hb
      _ ≤ ((Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
            Real.exp (2 * |T|)) * (Real.exp 4 * Real.exp (-T ^ 2)) :=
          mul_le_mul hnum hex (Real.exp_pos _).le (by positivity)
      _ = (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
            Real.exp 4 * (Real.exp (2 * |T|) * Real.exp (-T ^ 2)) := mul_mul_mul_comm _ _ _ _
      _ ≤ (Q ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + ‖riemannZeta ((1/2 : ℂ) + t * I)‖ ^ 2) *
            Real.exp 4 * (Real.exp 2 * Real.exp (-(1/2) * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = K * Real.exp (-(1/2) * T ^ 2) := by rw [hK, ← mul_assoc]
  have hev : ∀ᶠ T : ℝ in cocompact ℝ, |t| + 1 ≤ ‖T‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  have hlim : Tendsto (fun T : ℝ => 4 * K * Real.exp (-(1/2) * T ^ 2)) (cocompact ℝ) (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(1/2) * T ^ 2) (cocompact ℝ) atBot := by
      have h2 : Tendsto (fun T : ℝ => ‖T‖ ^ 2 * (1/2)) (cocompact ℝ) atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).atTop_mul_const
          (by norm_num)
      refine (tendsto_neg_atTop_atBot.comp h2).congr (fun T => ?_)
      simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
      ring
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (4 * K)
    rw [mul_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hev] with T hT
  rw [Real.norm_eq_abs] at hT
  have h4 : |(2:ℝ) - (-2)| = 4 := by norm_num
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2:ℝ)) (b := 2)
    (f := fun x : ℝ => Hfun ((1/2 : ℂ) + t * I) X (x + T * I))
    (C := K * Real.exp (-(1/2) * T ^ 2)) (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      exact hpt T hT x hx.1.le hx.2)
  rw [h4] at this
  linarith

/- ## The strip identity (rectangle Cauchy + limits) -/

theorem strip_identity (f : ℂ → ℂ) (p a b : ℝ) (hb : b < p) (ha : p < a)
    (hdiff : ∀ w : ℂ, w.im ≠ p → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f ((2:ℝ) + v * I)))
    (hL : Integrable (fun v : ℝ => f ((-2:ℝ) + v * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in (-2:ℝ)..2, f (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in (-2:ℝ)..2, f (x + T * I)) atBot (𝓝 0)) :
    I * ((∫ v : ℝ, f ((2:ℝ) + v * I)) - ∫ v : ℝ, f ((-2:ℝ) + v * I)) =
      (∫ x in (-2:ℝ)..2, f (x + b * I)) - (∫ x in (-2:ℝ)..2, f (x + a * I)) +
        I * ∫ y in b..a, (f ((2:ℝ) + y * I) - f ((-2:ℝ) + y * I)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, D = fun y : ℝ => f ((2:ℝ) + y * I) - f ((-2:ℝ) + y * I) := ⟨_, rfl⟩
  have hDi : Integrable D := by rw [hD]; exact hR.sub hL
  have hrect : ∀ y0 y1 : ℝ, y0 ≤ y1 → (y1 < p ∨ p < y0) →
      I * ∫ y in y0..y1, D y =
        (∫ x in (-2:ℝ)..2, f (x + y1 * I)) - ∫ x in (-2:ℝ)..2, f (x + y0 * I) := by
    intro y0 y1 hy hp
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-2, y0⟩ ⟨2, y1⟩
      (by
        intro w hw
        have h2 : w.im ∈ Set.uIcc y0 y1 := hw.2
        rw [Set.uIcc_of_le hy] at h2
        apply (hdiff w _).differentiableWithinAt
        rcases hp with hp | hp
        · exact ne_of_lt (by linarith [h2.2])
        · exact ne_of_gt (by linarith [h2.1]))
    dsimp only at hC
    have hR' : IntervalIntegrable (fun y : ℝ => f ((2:ℝ) + y * I)) volume y0 y1 :=
      hR.intervalIntegrable
    have hL' : IntervalIntegrable (fun y : ℝ => f ((-2:ℝ) + y * I)) volume y0 y1 :=
      hL.intervalIntegrable
    rw [hD, intervalIntegral.integral_sub hR' hL']
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have hup : I * ∫ y in Set.Ioi a, D y = -(∫ x in (-2:ℝ)..2, f (x + a * I)) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (I * ∫ y in Set.Ioi a, D y)) :=
      (intervalIntegral_tendsto_integral_Ioi a hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (0 - ∫ x in (-2:ℝ)..2, f (x + a * I))) := by
      refine (htop.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop a] with T hT
      exact (hrect a T hT (Or.inr ha)).symm
    rw [tendsto_nhds_unique h1 h2, zero_sub]
  have hdown : I * ∫ y in Set.Iic b, D y = ∫ x in (-2:ℝ)..2, f (x + b * I) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 (I * ∫ y in Set.Iic b, D y)) :=
      (intervalIntegral_tendsto_integral_Iic b hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 ((∫ x in (-2:ℝ)..2, f (x + b * I)) - 0)) := by
      refine (hbot.const_sub _).congr' ?_
      filter_upwards [eventually_le_atBot b] with T hT
      exact (hrect T b hT (Or.inl hb)).symm
    rw [tendsto_nhds_unique h1 h2, sub_zero]
  have hsplit : ∫ v : ℝ, D v =
      (∫ y in Set.Iic b, D y) + (∫ y in b..a, D y) + ∫ y in Set.Ioi a, D y := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hDi.integrableOn hDi.integrableOn (b := a),
      ← intervalIntegral.integral_Iic_sub_Iic hDi.integrableOn hDi.integrableOn (a := b) (b := a)]
    ring
  have hsub : (∫ v : ℝ, f ((2:ℝ) + v * I)) - ∫ v : ℝ, f ((-2:ℝ) + v * I) = ∫ v : ℝ, D v := by
    rw [hD]; exact (integral_sub hR hL).symm
  have hmid : (∫ y in b..a, (f ((2:ℝ) + y * I) - f ((-2:ℝ) + y * I))) = ∫ y in b..a, D y := by
    rw [hD]
  rw [hsub, hsplit, hmid, mul_add, mul_add, hup, hdown]
  ring

end AFE

namespace AFE

open Filter Topology Set

/- ## B1: the contour shift -/

lemma final_aux {Mb C t P : ℝ} (ht : 10 ≤ t) (hP0 : 0 ≤ P) :
    2 * ((Mb ^ 2 * P + C ^ 2 * t ^ 12) * (Real.exp 4 * Real.exp (-(t - 1) ^ 2))) ≤
      2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * 2949120 * (P + 1) * Real.exp (-t ^ 2 / 4) := by
  have h1t : 1 ≤ t ^ 12 := one_le_pow₀ (by linarith)
  have hA : Mb ^ 2 * P + C ^ 2 * t ^ 12 ≤ (Mb ^ 2 + C ^ 2) * (P + 1) * t ^ 12 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Mb) hP0) (sub_nonneg.2 h1t),
      mul_nonneg (sq_nonneg Mb) (by linarith : (0:ℝ) ≤ t ^ 12),
      mul_nonneg (mul_nonneg (sq_nonneg C) hP0) (by linarith : (0:ℝ) ≤ t ^ 12)]
  have ht12 := t12_bound ht
  have hE : 0 ≤ Real.exp 4 * Real.exp (-(t - 1) ^ 2) := by positivity
  have hK : 0 ≤ 2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * (P + 1) := by positivity
  calc 2 * ((Mb ^ 2 * P + C ^ 2 * t ^ 12) * (Real.exp 4 * Real.exp (-(t - 1) ^ 2)))
      ≤ 2 * (((Mb ^ 2 + C ^ 2) * (P + 1) * t ^ 12) * (Real.exp 4 * Real.exp (-(t - 1) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hE) (by norm_num)
    _ = 2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * (P + 1) * (t ^ 12 * Real.exp (-(t - 1) ^ 2)) := by
        ring
    _ ≤ 2 * (Mb ^ 2 + C ^ 2) * Real.exp 4 * (P + 1) * (2949120 * Real.exp (-t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left ht12 hK
    _ = _ := by ring

theorem B1_aux
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * |z.im| ^ 6) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 10 ≤ t → ∀ X : ℝ, 0 < X →
      Integrable (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X ((2:ℝ) + v * I)) ∧
      Integrable (fun v : ℝ => Ffun ((1/2 : ℂ) + t * I) X ((-2:ℝ) + v * I)) ∧
      ‖(1 / (2 * π : ℂ)) * ((∫ v : ℝ, Ffun ((1/2 : ℂ) + t * I) X ((2:ℝ) + v * I)) -
          ∫ v : ℝ, Ffun ((1/2 : ℂ) + t * I) X ((-2:ℝ) + v * I)) -
          riemannZeta ((1/2 : ℂ) + t * I) ^ 2‖ ≤
        K * (X⁻¹ ^ 2 + X ^ 2 + 1) * Real.exp (-t ^ 2 / 4) := by
  obtain ⟨C, hC, hg⟩ := hgrowth
  obtain ⟨MR, hMR0, hMR⟩ := zeta_bdd_segment (1/2 + 2) (by norm_num)
  obtain ⟨ML, hML0, hML⟩ := zeta_bdd_segment (1/2 + -2) (by norm_num)
  have hMb0 : 0 ≤ C + MR + ML := by positivity
  refine ⟨2 * ((C + MR + ML) ^ 2 + C ^ 2) * Real.exp 4 * 2949120, by positivity,
    fun t ht X hX => ?_⟩
  have hFR := F_line_integrable hC hg t hX (c := 2) (Or.inl rfl)
  have hFL := F_line_integrable hC hg t hX (c := -2) (Or.inr rfl)
  refine ⟨hFR, hFL, ?_⟩
  have hHR := H_line_integrable hC hg t hX (c := 2) (Or.inl rfl)
  have hHL := H_line_integrable hC hg t hX (c := -2) (Or.inr rfl)
  have hER := E_line_integrable (c := 2) (by norm_num)
  have hEL := E_line_integrable (c := -2) (by norm_num)
  have hdecay := H_horiz_decay hC hg t hX
  set s : ℂ := (1/2 : ℂ) + t * I with hs
  have hsre : s.re = 1/2 := by rw [hs]; norm_num
  have hsim : s.im = t := by rw [hs]; simp
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [hsim] at this; simp at this; linarith
  -- decomposition `F = H + ζ(s)² exp(w²)/w` on the lines
  have hdec : ∀ c : ℝ, c ≠ 0 → Integrable (fun v : ℝ => Hfun s X (c + v * I)) →
      Integrable (fun v : ℝ => Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I)) →
      ∫ v : ℝ, Ffun s X (c + v * I) = (∫ v : ℝ, Hfun s X (c + v * I)) +
        riemannZeta s ^ 2 * ∫ v : ℝ, Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I) := by
    intro c hc hH hE
    rw [← integral_const_mul, ← integral_add hH (hE.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hw : (c:ℂ) + v * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hc this
    exact F_eq s X hw
  have hFR' := hdec 2 (by norm_num) hHR hER
  have hFL' := hdec (-2) (by norm_num) hHL hEL
  -- the jump of the `exp(w²)/w` integrals
  have hj := mellin_jump (c := 2) (c' := -2) (by norm_num) (by norm_num) 0
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hj
  -- the strip identity for `H`
  have hdiff : ∀ w : ℂ, w.im ≠ -t → DifferentiableAt ℂ (Hfun s X) w := by
    intro w hw
    apply H_diffAt s hX hs1
    intro h; have := congrArg Complex.im h; rw [Complex.add_im, hsim] at this; simp at this
    apply hw; linarith
  have hstrip := strip_identity (Hfun s X) (-t) (-t + 1) (-t - 1) (by linarith) (by linarith)
    hdiff hHR hHL (hdecay.mono_left atTop_le_cocompact) (hdecay.mono_left atBot_le_cocompact)
  -- bounds
  have hzs : ‖riemannZeta s‖ ≤ C * t ^ 6 := by
    have := hg s (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
      (by rw [hsim, abs_of_pos (by linarith)]; linarith)
    rwa [hsim, abs_of_pos (by linarith : (0:ℝ) < t)] at this
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((C + MR + ML) ^ 2 * (X ^ (-2:ℝ) + X ^ (2:ℝ)) + C ^ 2 * t ^ 12) *
      (Real.exp 4 * Real.exp (-(t - 1) ^ 2)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hhor : ∀ y : ℝ, (y = -t + 1 ∨ y = -t - 1) →
      ‖∫ x in (-2:ℝ)..2, Hfun s X (x + y * I)‖ ≤ B * 4 := by
    intro y hy
    have h4 : |(2:ℝ) - (-2)| = 4 := by norm_num
    rw [← h4]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hwre : ((x:ℂ) + y * I).re = x := by simp
    have hwim : ((x:ℂ) + y * I).im = y := by simp
    have hzre : (s + ((x:ℂ) + y * I)).re = 1/2 + x := by rw [Complex.add_re, hsre, hwre]
    have hzim : (s + ((x:ℂ) + y * I)).im = t + y := by rw [Complex.add_im, hsim, hwim]
    have htY : |t + y| = 1 := by
      rcases hy with h | h
      · rw [h, show t + (-t + 1) = (1:ℝ) by ring]; norm_num
      · rw [h, show t + (-t - 1) = (-1:ℝ) by ring]; norm_num
    have hz : ‖riemannZeta (s + ((x:ℂ) + y * I))‖ ≤ C + MR + ML := by
      have := hg _ (by rw [hzre]; linarith [hx.1]) (by rw [hzre]; linarith [hx.2])
        (by rw [hzim, htY])
      rw [hzim, htY, one_pow, mul_one] at this
      linarith
    have hyabs : t - 1 ≤ |y| := by
      rcases hy with h | h
      · rw [h, abs_of_neg (by linarith)]; linarith
      · rw [h, abs_of_neg (by linarith)]; linarith
    rw [hB]
    exact seg_bound (by linarith) hX (by rw [hwre]; linarith [hx.1]) (by rw [hwre]; linarith [hx.2])
      (by rw [hwim]; exact hyabs) hz hzs
  have hvert : ∀ y ∈ Set.uIoc (-t - 1) (-t + 1),
      ‖Hfun s X ((2:ℝ) + y * I) - Hfun s X ((-2:ℝ) + y * I)‖ ≤ 2 * B := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hty : |t + y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyabs : t - 1 ≤ |y| := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
    have hR : ‖Hfun s X ((2:ℝ) + y * I)‖ ≤ B := by
      have he : s + (((2:ℝ):ℂ) + y * I) = ((1/2 + 2 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I := by
        rw [hs]; push_cast; ring
      have hz : ‖riemannZeta (s + (((2:ℝ):ℂ) + y * I))‖ ≤ C + MR + ML := by
        rw [he]; linarith [hMR (t + y) hty]
      have hre : (((2:ℝ):ℂ) + y * I).re = 2 := by simp
      have him : (((2:ℝ):ℂ) + y * I).im = y := by simp
      rw [hB]
      exact seg_bound (by linarith) hX (by rw [hre]; norm_num) (by rw [hre])
        (by rw [him]; exact hyabs) hz hzs
    have hL : ‖Hfun s X ((-2:ℝ) + y * I)‖ ≤ B := by
      have he : s + (((-2:ℝ):ℂ) + y * I) = ((1/2 + -2 : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I := by
        rw [hs]; push_cast; ring
      have hz : ‖riemannZeta (s + (((-2:ℝ):ℂ) + y * I))‖ ≤ C + MR + ML := by
        rw [he]; linarith [hML (t + y) hty]
      have hre : (((-2:ℝ):ℂ) + y * I).re = -2 := by simp
      have him : (((-2:ℝ):ℂ) + y * I).im = y := by simp
      rw [hB]
      exact seg_bound (by linarith) hX (by rw [hre]) (by rw [hre]; norm_num)
        (by rw [him]; exact hyabs) hz hzs
    calc _ ≤ ‖Hfun s X ((2:ℝ) + y * I)‖ + ‖Hfun s X ((-2:ℝ) + y * I)‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hR hL
      _ = 2 * B := by ring
  have hmid : ‖∫ y in (-t - 1)..(-t + 1),
      (Hfun s X ((2:ℝ) + y * I) - Hfun s X ((-2:ℝ) + y * I))‖ ≤ 2 * B * 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hvert
    rwa [show |(-t + 1) - (-t - 1)| = 2 by
      rw [show (-t + 1) - (-t - 1) = (2:ℝ) by ring]; norm_num] at this
  have hdiffH : ‖(∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) - ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)‖ ≤
      12 * B := by
    have h1 : ‖(∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) - ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)‖ =
        ‖I * ((∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) - ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I))‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [h1, hstrip]
    have hb := hhor (-t - 1) (Or.inr rfl)
    have ha := hhor (-t + 1) (Or.inl rfl)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    have hsub := norm_sub_le (∫ x in (-2:ℝ)..2, Hfun s X (x + ((-t - 1 : ℝ) : ℂ) * I))
      (∫ x in (-2:ℝ)..2, Hfun s X (x + ((-t + 1 : ℝ) : ℂ) * I))
    linarith
  -- identify the remainder
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hReq : (1 / (2 * π : ℂ)) * ((∫ v : ℝ, Ffun s X ((2:ℝ) + v * I)) -
        ∫ v : ℝ, Ffun s X ((-2:ℝ) + v * I)) - riemannZeta s ^ 2 =
      (1 / (2 * π : ℂ)) * ((∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) -
        ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)) := by
    rw [hFR', hFL']
    have hE2 := eq_add_of_sub_eq hj
    rw [hE2]
    have h2π : (1 / (2 * π : ℂ)) * (2 * π) = 1 := by field_simp
    linear_combination riemannZeta s ^ 2 * h2π
  rw [hReq]
  have hn : ‖(1 / (2 * π : ℂ))‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π : ℂ)) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, hn]
  have hstep1 : 1 / (2 * π) * ‖(∫ v : ℝ, Hfun s X ((2:ℝ) + v * I)) -
      ∫ v : ℝ, Hfun s X ((-2:ℝ) + v * I)‖ ≤ 2 * B := by
    have h1 := mul_le_mul_of_nonneg_left hdiffH (by positivity : (0:ℝ) ≤ 1 / (2 * π))
    have h2 : 1 / (2 * π) * (12 * B) ≤ 2 * B := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  refine hstep1.trans ?_
  have hP : X ^ (-2:ℝ) + X ^ (2:ℝ) = X⁻¹ ^ 2 + X ^ 2 := by
    rw [Real.rpow_neg hX.le, Real.rpow_two, inv_pow]
  rw [hB, hP]
  exact final_aux ht (by positivity)

/-- **B1 (contour shift).** -/
theorem B1_contour_shift
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * |z.im| ^ 6) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 10 ≤ t → ∀ X : ℝ, 0 < X →
      Integrable (fun v : ℝ => riemannZeta ((1/2 : ℂ) + t * I + (2 + v * I)) ^ 2 *
        (X : ℂ) ^ (2 + v * I) * Complex.exp ((2 + v * I) ^ 2) / (2 + v * I)) ∧
      Integrable (fun v : ℝ => riemannZeta ((1/2 : ℂ) + t * I + (-2 + v * I)) ^ 2 *
        (X : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) ∧
      ‖(1 / (2 * π : ℂ)) *
          ((∫ v : ℝ, riemannZeta ((1/2 : ℂ) + t * I + (2 + v * I)) ^ 2 *
              (X : ℂ) ^ (2 + v * I) * Complex.exp ((2 + v * I) ^ 2) / (2 + v * I)) -
            ∫ v : ℝ, riemannZeta ((1/2 : ℂ) + t * I + (-2 + v * I)) ^ 2 *
              (X : ℂ) ^ (-2 + v * I) * Complex.exp ((-2 + v * I) ^ 2) / (-2 + v * I)) -
          riemannZeta ((1/2 : ℂ) + t * I) ^ 2‖ ≤
        K * (X⁻¹ ^ 2 + X ^ 2 + 1) * Real.exp (-t ^ 2 / 4) := by
  obtain ⟨K, hK, h⟩ := B1_aux hgrowth
  refine ⟨K, hK, fun t ht X hX => ?_⟩
  have := h t ht X hX
  simpa only [Ffun, Complex.ofReal_ofNat, Complex.ofReal_neg] using this

/- ## B3: the right line -/

lemma zeta_sq_tsum {z : ℂ} (hz : 1 < z.re) :
    riemannZeta z ^ 2 = ∑' n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-z) := by
  have hs : LSeriesSummable (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) z :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
  have hconv : LSeries.convolution (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ))
      (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) =
      fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) := by
    have h1 : (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) =
        ⇑((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
      funext n; exact ArithmeticFunction.natCoe_apply.symm
    have h2 : (ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) =
        ArithmeticFunction.zeta * ArithmeticFunction.zeta := by
      rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    rw [h1, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul, ← h2]
    funext n
    exact ArithmeticFunction.natCoe_apply
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz, sq, ← LSeries_convolution' hs hs, hconv]
  unfold LSeries
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def₀ (by simp)]

/-- The smoothing weight `V(y) = (1/(2√π)) ∫_0^∞ exp(-(log y + u)²/4) du`. -/
noncomputable def Vfun (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi 0, Real.exp (-(Real.log y + u) ^ 2 / 4)

theorem B3_aux (t : ℝ) {X : ℝ} (hX : 0 < X) :
    (1 / (2 * π : ℂ)) * ∫ v : ℝ, Ffun ((1/2 : ℂ) + t * I) X ((2:ℝ) + v * I) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-((1/2 : ℂ) + t * I)) *
        (Vfun (n / X) : ℂ) := by
  set s : ℂ := (1/2 : ℂ) + t * I with hs
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hw0 : ∀ v : ℝ, (((2:ℝ):ℂ) + v * I) ≠ 0 := by
    intro v h; have := congrArg Complex.re h; simp at this
  have hre : ∀ v : ℝ, (s + (((2:ℝ):ℂ) + v * I)).re = 5/2 := by intro v; rw [hs]; norm_num
  -- the kernel
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun v : ℝ => (X : ℂ) ^ (((2:ℝ):ℂ) + v * I) *
      Complex.exp ((((2:ℝ):ℂ) + v * I) ^ 2) / (((2:ℝ):ℂ) + v * I) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    have hl : Continuous (fun v : ℝ => ((2:ℝ):ℂ) + v * I) := by fun_prop
    rw [hφ]
    exact ((hl.const_cpow (Or.inl hX0)).mul (Complex.continuous_exp.comp (hl.pow 2))).div hl hw0
  have hφn : ∀ v : ℝ, ‖φ v‖ ≤ (X ^ (2:ℝ) * Real.exp 4 / 2) * Real.exp (-1 * v ^ 2) := by
    intro v
    rw [hφ]
    simp only
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX, norm_cexp_sq]
    have hr : (((2:ℝ):ℂ) + v * I).re = 2 := by simp
    have hi : (((2:ℝ):ℂ) + v * I).im = v := by simp
    rw [hr, hi]
    have hn : 2 ≤ ‖((2:ℝ):ℂ) + v * I‖ := by
      have := Complex.abs_re_le_norm (((2:ℝ):ℂ) + v * I); rw [hr, abs_two] at this; exact this
    have hX2 : 0 < X ^ (2:ℝ) := Real.rpow_pos_of_pos hX _
    calc X ^ (2:ℝ) * Real.exp (2 ^ 2 - v ^ 2) / ‖((2:ℝ):ℂ) + v * I‖
        ≤ X ^ (2:ℝ) * Real.exp (2 ^ 2 - v ^ 2) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hn
      _ = _ := by rw [show (2:ℝ) ^ 2 - v ^ 2 = 4 + (-1 * v ^ 2) by ring, Real.exp_add]; ring
  have hφi : Integrable φ :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul (X ^ (2:ℝ) * Real.exp 4 / 2)).mono'
      hφc.aestronglyMeasurable (Eventually.of_forall hφn)
  -- the terms
  obtain ⟨fn, hfn⟩ : ∃ fn : ℕ → ℝ → ℂ, fn = fun (n : ℕ) (v : ℝ) => (ArithmeticFunction.sigma 0 n : ℂ) *
      (n : ℂ) ^ (-(s + (((2:ℝ):ℂ) + v * I))) * φ v := ⟨_, rfl⟩
  have hpt : ∀ v : ℝ, Ffun s X (((2:ℝ):ℂ) + v * I) = ∑' n, fn n v := by
    intro v
    have h1 : 1 < (s + (((2:ℝ):ℂ) + v * I)).re := by rw [hre]; norm_num
    have : Ffun s X (((2:ℝ):ℂ) + v * I) = riemannZeta (s + (((2:ℝ):ℂ) + v * I)) ^ 2 * φ v := by
      simp only [Ffun, hφ]; ring
    rw [this, zeta_sq_tsum h1, ← tsum_mul_right, hfn]
  have hnorm : ∀ n : ℕ, ∀ v : ℝ, ‖fn n v‖ =
      ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-(5/2) : ℝ)) * ‖φ v‖ := by
    intro n v
    simp only [hfn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hre v,
        Complex.norm_natCast]
  have hfc : ∀ n : ℕ, Continuous (fn n) := by
    intro n
    rw [hfn]
    simp only
    have hl : Continuous (fun v : ℝ => -(s + (((2:ℝ):ℂ) + v * I))) := by fun_prop
    refine (continuous_const.mul (hl.const_cpow (Or.inr fun v => ?_))).mul hφc
    intro h; have := congrArg Complex.re h; rw [Complex.neg_re, hre v] at this; norm_num at this
  have hfi : ∀ n, Integrable (fn n) := fun n =>
    (hφi.norm.const_mul ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-(5/2) : ℝ))).mono'
      (hfc n).aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hnorm n v))
  have hsumm : Summable (fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ) *
      (n : ℝ) ^ (-(5/2) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul]
      positivity
    · have h1 : (ArithmeticFunction.sigma 0 n : ℝ) ≤ n := by
        have := Nat.card_divisors_le_self n
        rw [← ArithmeticFunction.sigma_zero_apply] at this
        exact_mod_cast this
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [show (-(3/2) : ℝ) = 1 + (-(5/2)) by norm_num, Real.rpow_add hn', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum2 : Summable (fun n => ∫ v, ‖fn n v‖) := by
    have : (fun n => ∫ v, ‖fn n v‖) = fun n => ((ArithmeticFunction.sigma 0 n : ℝ) *
        (n : ℝ) ^ (-(5/2) : ℝ)) * ∫ v, ‖φ v‖ := by
      funext n; simp_rw [hnorm n]; exact integral_const_mul _ _
    rw [this]; exact hsumm.mul_right _
  have hswap : ∫ v, ∑' n, fn n v = ∑' n, ∫ v, fn n v :=
    (integral_tsum_of_summable_integral_norm hfi hsum2).symm
  -- the scalar
  have hsc : (1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ) = ((1 / (2 * Real.sqrt π) : ℝ) : ℂ) := by
    have hs0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs0' : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have hsq : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq]; push_cast; field_simp
  -- each term
  have hterm : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ v, fn n v =
      (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s) * (Vfun (n / X) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hfn]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      obtain ⟨Lg, hL⟩ : ∃ Lg : ℝ, Lg = Real.log ((n : ℝ) / X) := ⟨_, rfl⟩
      have hLe : (Lg : ℂ) = (Real.log n : ℂ) - (Real.log X : ℂ) := by
        rw [hL, Real.log_div hnR hX.ne']; push_cast; ring
      have hfn' : ∀ v : ℝ, fn n v = ((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
          (Complex.exp ((((2:ℝ):ℂ) + v * I) ^ 2 - (((2:ℝ):ℂ) + v * I) * Lg) /
            (((2:ℝ):ℂ) + v * I)) := by
        intro v
        simp only [hfn, hφ]
        rw [hLe, neg_add, Complex.cpow_add _ _ hn0,
          Complex.cpow_def_of_ne_zero hn0 (-(((2:ℝ):ℂ) + v * I)),
          Complex.cpow_def_of_ne_zero hX0, ← Complex.natCast_log, ← Complex.ofReal_log hX.le]
        rw [show (((2:ℝ):ℂ) + v * I) ^ 2 - (((2:ℝ):ℂ) + v * I) *
            ((Real.log n : ℂ) - (Real.log X : ℂ)) =
            (Real.log n : ℂ) * (-(((2:ℝ):ℂ) + v * I)) +
              ((Real.log X : ℂ) * (((2:ℝ):ℂ) + v * I) + (((2:ℝ):ℂ) + v * I) ^ 2) by ring]
        rw [Complex.exp_add, Complex.exp_add]
        ring
      have hC : ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4) =
          ((∫ u in Set.Ioi (0:ℝ), Real.exp (-(Lg + u) ^ 2 / 4) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        push_cast
        try ring_nf
      calc (1 / (2 * π : ℂ)) * ∫ v, fn n v
          = (1 / (2 * π : ℂ)) * (((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
              ∫ v : ℝ, Complex.exp ((((2:ℝ):ℂ) + v * I) ^ 2 - (((2:ℝ):ℂ) + v * I) * Lg) /
                (((2:ℝ):ℂ) + v * I)) := by
            simp_rw [hfn']; rw [integral_const_mul]
        _ = (1 / (2 * π : ℂ)) * (((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
              ((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0,
                Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4))) := by
            rw [mellin_pos (by norm_num : (0:ℝ) < 2) Lg]
        _ = ((ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-s)) *
              (((1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ)) *
                ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4)) := by ring
        _ = _ := by
            rw [hsc, hC, Vfun, ← hL]
            push_cast
            ring
  calc (1 / (2 * π : ℂ)) * ∫ v : ℝ, Ffun s X (((2:ℝ):ℂ) + v * I)
      = (1 / (2 * π : ℂ)) * ∫ v : ℝ, ∑' n, fn n v := by simp_rw [hpt]
    _ = (1 / (2 * π : ℂ)) * ∑' n, ∫ v : ℝ, fn n v := by rw [hswap]
    _ = ∑' n, (1 / (2 * π : ℂ)) * ∫ v : ℝ, fn n v := by rw [tsum_mul_left]
    _ = _ := tsum_congr hterm

/-- **B3 (right line).** -/
theorem B3_right_line (t : ℝ) {X : ℝ} (hX : 0 < X) :
    (1 / (2 * π : ℂ)) * ∫ v : ℝ, riemannZeta ((1/2 : ℂ) + t * I + (2 + v * I)) ^ 2 *
        (X : ℂ) ^ (2 + v * I) * Complex.exp ((2 + v * I) ^ 2) / (2 + v * I) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-((1/2 : ℂ) + t * I)) *
        (Vfun (n / X) : ℂ) := by
  have h := B3_aux t hX
  simpa only [Ffun, Complex.ofReal_ofNat] using h

end AFE


end AFEComponents


/- ===== Assembly of H1: pointwise smoothed AFE (B1 + B3 + B4) plus the mean square of
the sharp-minus-smooth difference (C1). ===== -/

namespace H1Asm

open Complex Filter Real Asymptotics MeasureTheory Set Topology

/-- The smoothed Dirichlet polynomial `D_V(t) = ∑ d(n) n^{-1/2-it} V(2πn/t)`. -/
noncomputable def DV (t : ℝ) : ℂ := ∑' n : ℕ, (C1.V (2 * π * n / t) : ℂ) * C1.a n t

lemma star_natCast_cpow (n : ℕ) (z : ℂ) : star ((n : ℂ) ^ z) = (n : ℂ) ^ (star z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hz : z = 0
    · simp [hz]
    · have hz' : star z ≠ 0 := by rwa [ne_eq, star_eq_zero]
      rw [Nat.cast_zero, Complex.zero_cpow hz, star_zero, Complex.zero_cpow hz']
  · have := C1.cpow_ofReal_pos_conj (r := (n : ℝ)) (by exact_mod_cast hn) z
    simpa using this

lemma rem_le {t : ℝ} (ht : 10 ≤ t) :
    ((t / (2 * π))⁻¹ ^ 2 + (t / (2 * π)) ^ 2 + 1) * Real.exp (-t ^ 2 / 4) ≤ 6 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have h2pi : 0 < 2 * π := by positivity
  set X := t / (2 * π) with hX
  have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ h2pi]; linarith
  have hXt : X ≤ t := by rw [hX]; exact div_le_self (by linarith) (by linarith)
  have hinv : X⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hX1)
  set e := Real.exp (-t ^ 2 / 4) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp : Real.exp (t ^ 2 / 4) * e = 1 := by
    rw [he, ← Real.exp_add, show t ^ 2 / 4 + -t ^ 2 / 4 = 0 by ring, Real.exp_zero]
  have hadd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t ^ 2 / 4)) he0.le
  have hte : t ^ 2 * e ≤ 4 := by nlinarith
  have hX2 : X ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) hXt 2
  have h1 := mul_le_mul_of_nonneg_right hinv he0.le
  have h2 := mul_le_mul_of_nonneg_right hX2 he0.le
  have : (X⁻¹ ^ 2 + X ^ 2 + 1) * e = X⁻¹ ^ 2 * e + X ^ 2 * e + e := by ring
  linarith

lemma combine {z A2 Am R S c : ℂ} {r1 r2 : ℝ} (h1 : ‖c * (A2 - Am) - z‖ ≤ r1)
    (h3 : c * A2 = R) (h4 : ‖(-c) * Am - S‖ ≤ r2) : ‖z - R - S‖ ≤ r1 + r2 := by
  have : z - R - S = -(c * (A2 - Am) - z) + ((-c) * Am - S) := by rw [← h3]; ring
  rw [this]
  calc _ ≤ ‖-(c * (A2 - Am) - z)‖ + ‖(-c) * Am - S‖ := norm_add_le _ _
    _ ≤ r1 + r2 := by rw [norm_neg]; linarith

/-- **B6 (pointwise smoothed AFE).** -/
theorem B6 : ∃ C t₀ : ℝ, 10 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    ‖riemannZeta (1 / 2 + I * t) ^ 2 - DV t - chi (1 / 2 + I * t) ^ 2 * star (DV t)‖ ≤ C := by
  have hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -3 ≤ z.re → z.re ≤ 4 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * |z.im| ^ 6 := by
    obtain ⟨C, hC, h⟩ := zeta_strip_bound
    exact ⟨C, hC, fun z h1 h2 h3 => (h z h1 h2 h3).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by norm_num)) hC.le)⟩
  obtain ⟨K, hK, hB1⟩ := AFE.B1_contour_shift hgrowth
  obtain ⟨C4, t4, hB4⟩ := dual_line
  refine ⟨K * 6 + C4, max t4 10, le_max_right _ _, fun t ht => ?_⟩
  have ht10 : 10 ≤ t := le_trans (le_max_right _ _) ht
  have ht4 : t4 ≤ t := le_trans (le_max_left _ _) ht
  have htp : 0 < t := by linarith
  have hX : 0 < t / (2 * π) := by positivity
  obtain ⟨-, -, h1⟩ := hB1 t ht10 (t / (2 * π)) hX
  have h3 := AFE.B3_right_line t hX
  obtain ⟨-, h4⟩ := hB4 t ht4
  have es : (1 / 2 + I * (t : ℂ)) = (1 / 2 : ℂ) + t * I := by ring
  have hv : ∀ n : ℕ, (n : ℝ) / (t / (2 * π)) = 2 * π * n / t := by
    intro n; field_simp
  have hR : ∀ n : ℕ, (ArithmeticFunction.sigma 0 n : ℂ) * (n : ℂ) ^ (-((1 / 2 : ℂ) + t * I)) *
      (AFE.Vfun (n / (t / (2 * π))) : ℂ) = (C1.V (2 * π * n / t) : ℂ) * C1.a n t := by
    intro n
    rw [hv n, show -((1 / 2 : ℂ) + t * I) = -(1 / 2 : ℂ) - I * t by ring]
    show _ = _ * (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1/2 : ℂ) - I * t))
    rw [show AFE.Vfun (2 * π * n / t) = C1.V (2 * π * n / t) from rfl]
    push_cast; ring
  simp only [hR] at h3
  rw [es] at h4
  have hz : star (-(1 / 2 : ℂ) - I * t) = (1 / 2 : ℂ) + t * I - 1 := by
    apply Complex.ext <;> simp <;> norm_num
  have hS : ∀ n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
      (n : ℂ) ^ ((1 / 2 : ℂ) + t * I - 1) *
      (((1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (n / (t / (2 * π))) + u) ^ 2 / 4) : ℝ) : ℂ) =
      star ((C1.V (2 * π * n / t) : ℂ) * C1.a n t) := by
    intro n
    rw [hv n, show ((1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi (0:ℝ),
          Real.exp (-(Real.log (2 * π * n / t) + u) ^ 2 / 4)) = C1.V (2 * π * n / t) from rfl]
    simp only [C1.a, star_mul', star_natCast_cpow, hz, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_natCast]
    ring
  simp only [hS] at h4
  rw [← tsum_star] at h4
  have h3' : (1 / (2 * π : ℂ)) * _ = DV t := h3
  have h4' : ‖-(1 / (2 * (π : ℂ))) * _ - chi ((1 / 2 : ℂ) + t * I) ^ 2 * star (DV t)‖ ≤ C4 := h4
  rw [es]
  refine (combine h1 h3' h4').trans ?_
  have := rem_le ht10
  have : K * ((t / (2 * π))⁻¹ ^ 2 + (t / (2 * π)) ^ 2 + 1) * Real.exp (-t ^ 2 / 4) ≤ K * 6 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hK.le
  linarith

lemma chi_sq_eq (t : ℝ) : chi (1 / 2 + I * t) ^ 2 = C1.chi2 t := by
  rw [chi, C1.chi2, show (1 : ℂ) - (1 / 2 + I * t) = 1 / 2 - I * t by ring]

lemma ind_vanish {t : ℝ} (ht : 0 < t) (n : ℕ) (hn : n ∉ Finset.Icc 1 ⌊t / (2 * π)⌋₊) :
    ((if 2 * π * n / t ≤ 1 then 1 else 0 : ℝ) : ℂ) * C1.a n t = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [C1.a_zero']
  have h2pi : 0 < 2 * π := by positivity
  have hgt : ⌊t / (2 * π)⌋₊ < n := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with h | h
    · omega
    · exact h
  have hlt : t / (2 * π) < (n : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
  have : ¬ (2 * π * n / t ≤ 1) := by
    rw [not_le, lt_div_iff₀ ht, one_mul]
    rw [div_lt_iff₀ h2pi] at hlt; linarith
  rw [if_neg this]; simp

lemma sharp_eq {t : ℝ} (ht : 0 < t) :
    C1.dirPoly t = ∑' n : ℕ, ((if 2 * π * n / t ≤ 1 then 1 else 0 : ℝ) : ℂ) * C1.a n t := by
  have h2pi : 0 < 2 * π := by positivity
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊t / (2 * π)⌋₊) (fun n hn => ind_vanish ht n hn)]
  unfold C1.dirPoly
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : n ≤ ⌊t / (2 * π)⌋₊ := (Finset.mem_Icc.mp hn).2
  have hle : (n : ℝ) ≤ t / (2 * π) := (Nat.le_floor_iff (div_nonneg ht.le h2pi.le)).mp hn2
  have : 2 * π * n / t ≤ 1 := by
    rw [div_le_iff₀ ht, one_mul]; rw [le_div_iff₀ h2pi] at hle; linarith
  rw [if_pos this]
  simp only [Complex.ofReal_one, one_mul]
  rfl

lemma DV_eq {t : ℝ} (ht : 0 < t) : DV t = C1.dirPoly t - C1.E t := by
  have hs1 : Summable (fun n : ℕ => ((if 2 * π * n / t ≤ 1 then 1 else 0 : ℝ) : ℂ) * C1.a n t) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊t / (2 * π)⌋₊) (fun n hn => ind_vanish ht n hn)
  have hE := C1.E_summable ht
  rw [sharp_eq ht, C1.E, ← hs1.tsum_sub hE, DV]
  refine tsum_congr fun n => ?_
  rw [C1.W, Complex.ofReal_sub]; ring

/-- Pointwise: `‖ζ² - M‖² ≤ 2C² + 8‖E‖²` for large `t`. -/
theorem pointwise : ∃ C t₁ : ℝ, 2 * π ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
    ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2 ≤ 2 * C ^ 2 + 8 * ‖C1.E t‖ ^ 2 := by
  obtain ⟨C, t₀, ht₀, hB⟩ := B6
  have hpi4 := Real.pi_le_four
  refine ⟨C, max t₀ (2 * π), le_max_right _ _, fun t ht => ?_⟩
  have htt : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have htp : 0 < t := by linarith
  have hb := hB t htt
  have hC : 0 ≤ C := le_trans (norm_nonneg _) hb
  rw [chi_sq_eq, DV_eq htp] at hb
  have hM : riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t =
      (riemannZeta (1 / 2 + I * t) ^ 2 - (C1.dirPoly t - C1.E t) -
        C1.chi2 t * star (C1.dirPoly t - C1.E t)) - C1.E t - C1.chi2 t * star (C1.E t) := by
    unfold C1.modelM; rw [star_sub]; ring
  have hn : ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ≤ C + 2 * ‖C1.E t‖ := by
    rw [hM]
    calc _ ≤ ‖riemannZeta (1 / 2 + I * t) ^ 2 - (C1.dirPoly t - C1.E t) -
          C1.chi2 t * star (C1.dirPoly t - C1.E t) - C1.E t‖ + ‖C1.chi2 t * star (C1.E t)‖ :=
          norm_sub_le _ _
      _ ≤ (‖riemannZeta (1 / 2 + I * t) ^ 2 - (C1.dirPoly t - C1.E t) -
          C1.chi2 t * star (C1.dirPoly t - C1.E t)‖ + ‖C1.E t‖) + ‖C1.chi2 t * star (C1.E t)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ C + 2 * ‖C1.E t‖ := by
          rw [norm_mul, C1.norm_chi2, norm_star]; linarith
  have h0 := norm_nonneg (riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t)
  have hE0 := norm_nonneg (C1.E t)
  nlinarith [sq_nonneg (C - 2 * ‖C1.E t‖)]

lemma continuous_zeta_sq : Continuous (fun t : ℝ => riemannZeta (1 / 2 + I * t) ^ 2) := by
  refine Continuous.pow ?_ 2
  rw [continuous_iff_continuousAt]
  intro t
  have hne : (1 / 2 + I * t : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    (by fun_prop)

lemma intInt_modelM {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => ‖C1.modelM t‖ ^ 2) volume 0 T := by
  have h1 := (C1.intervalIntegrable_norm_sq_dirPoly le_rfl hT).const_mul 2
  have h2 := (C1.intervalIntegrable_cross le_rfl hT).const_mul 2
  have := h1.add h2
  refine this.congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]
  rw [C1.norm_sq_modelM]

lemma intInt_err {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2)
      volume 0 T := by
  have hZ : IntervalIntegrable (fun t : ℝ => 2 * ‖riemannZeta (1 / 2 + I * t) ^ 2‖ ^ 2 +
      2 * ‖C1.modelM t‖ ^ 2) volume 0 T :=
    (((continuous_zeta_sq.norm.pow 2).const_mul 2).intervalIntegrable 0 T).add
      ((intInt_modelM hT).const_mul 2)
  rw [intervalIntegrable_iff] at hZ ⊢
  have hD := (C1.intervalIntegrable_dirPoly le_rfl hT)
  rw [intervalIntegrable_iff] at hD
  have hDm := hD.aestronglyMeasurable
  have hMm : AEStronglyMeasurable C1.modelM (volume.restrict (Set.uIoc 0 T)) := by
    unfold C1.modelM
    exact hDm.add (C1.continuous_chi2.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable hDm))
  refine hZ.mono' ((continuous_zeta_sq.aestronglyMeasurable.sub hMm).norm.pow 2)
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, abs_pow, abs_norm]
  have := norm_sub_le (riemannZeta (1 / 2 + I * t) ^ 2) (C1.modelM t)
  nlinarith [norm_nonneg (riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t),
    sq_nonneg (‖riemannZeta (1 / 2 + I * t) ^ 2‖ - ‖C1.modelM t‖),
    norm_nonneg (riemannZeta (1 / 2 + I * t) ^ 2), norm_nonneg (C1.modelM t)]

theorem H1_main :
    (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t : ℝ => ‖C1.modelM t‖ ^ 2) volume 0 T) ∧
    (∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2)
        volume 0 T) ∧
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2)
      =o[atTop] fun T : ℝ => T * Real.log T ^ 4 := by
  refine ⟨fun T hT => intInt_modelM hT, fun T hT => intInt_err hT, ?_⟩
  obtain ⟨C, t₁, ht₁, hpt⟩ := pointwise
  obtain ⟨hEint, hEo⟩ := C1.C1_meanSquare
  have h2pi : 0 < 2 * π := by positivity
  have ht₁0 : 0 ≤ t₁ := by linarith
  set g : ℝ → ℝ := fun t => ‖riemannZeta (1 / 2 + I * t) ^ 2 - C1.modelM t‖ ^ 2 with hg
  set G : ℝ → ℝ := fun T => ∫ t in (2 * π)..T, ‖C1.E t‖ ^ 2 with hG
  set A : ℝ := ∫ t in (0:ℝ)..t₁, g t with hA
  -- the main estimate
  have key : ∀ T : ℝ, t₁ ≤ T → ∫ t in (0:ℝ)..T, g t ≤ A + 2 * C ^ 2 * T + 8 * G T := by
    intro T hT
    have hT0 : 0 ≤ T := le_trans ht₁0 hT
    have hgi : IntervalIntegrable g volume 0 T := intInt_err hT0
    have hg1 : IntervalIntegrable g volume 0 t₁ :=
      hgi.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc.2 (Or.inl ⟨ht₁0, hT⟩)))
    have hg2 : IntervalIntegrable g volume t₁ T :=
      hgi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨ht₁0, hT⟩)) Set.right_mem_uIcc)
    have hEi : IntervalIntegrable (fun t => ‖C1.E t‖ ^ 2) volume (2 * π) T :=
      hEint T (le_trans ht₁ hT)
    have hE1 : IntervalIntegrable (fun t => ‖C1.E t‖ ^ 2) volume (2 * π) t₁ :=
      hEi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨ht₁, hT⟩)))
    have hE2 : IntervalIntegrable (fun t => ‖C1.E t‖ ^ 2) volume t₁ T :=
      hEi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨ht₁, hT⟩)) Set.right_mem_uIcc)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
    have hEsplit := intervalIntegral.integral_add_adjacent_intervals hE1 hE2
    have hEnn : 0 ≤ ∫ t in (2 * π)..t₁, ‖C1.E t‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht₁ (fun t _ => sq_nonneg _)
    have hmono : ∫ t in t₁..T, g t ≤ ∫ t in t₁..T, (2 * C ^ 2 + 8 * ‖C1.E t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT hg2 (intervalIntegrable_const.add (hE2.const_mul 8))
        (fun t ht => hpt t ht.1)
    have hval : ∫ t in t₁..T, (2 * C ^ 2 + 8 * ‖C1.E t‖ ^ 2) =
        (T - t₁) * (2 * C ^ 2) + 8 * ∫ t in t₁..T, ‖C1.E t‖ ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hE2.const_mul 8),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    have hGT : G T = (∫ t in (2 * π)..t₁, ‖C1.E t‖ ^ 2) + ∫ t in t₁..T, ‖C1.E t‖ ^ 2 :=
      hEsplit.symm
    rw [← hsplit]
    nlinarith [sq_nonneg C]
  have hlog4 : Tendsto (fun T : ℝ => Real.log T ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  rw [isLittleO_iff]
  intro c hc
  have hGc := (isLittleO_iff.1 hEo) (c := c / 16) (by positivity)
  set B : ℝ := |A| + 2 * C ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hL := hlog4.eventually_ge_atTop (2 * B / c)
  filter_upwards [hGc, hL, eventually_ge_atTop (max t₁ 1)] with T hGT hLT hT
  have hT1 : t₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT1' : 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 ≤ T := by linarith
  have hk := key T hT1
  have hnn : 0 ≤ ∫ t in (0:ℝ)..T, g t := intervalIntegral.integral_nonneg hT0 (fun t _ => sq_nonneg _)
  have hlog0 : 0 ≤ Real.log T ^ 4 := by positivity
  show ‖∫ t in (0:ℝ)..T, g t‖ ≤ c * ‖T * Real.log T ^ 4‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (mul_nonneg hT0 hlog0)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hT0 hlog0)] at hGT
  have hGle : G T ≤ c / 16 * (T * Real.log T ^ 4) := le_trans (le_abs_self _) hGT
  have hAB : A + 2 * C ^ 2 * T ≤ B * T := by
    have : A ≤ |A| * T := le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hT1')
    rw [hB]; nlinarith
  have hBc : 2 * B ≤ c * Real.log T ^ 4 := by
    rw [div_le_iff₀ hc] at hLT; linarith
  have hBT : B * T ≤ c / 2 * (T * Real.log T ^ 4) := by nlinarith
  nlinarith

end H1Asm

theorem OMA.meanSquareApproximation : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H1 := H1Asm.H1_main

end MeanSquareApproximation

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H2.lean
-- @nijv
section OffDiagonal

/-
# Proof of `RiemannZetaMoments.moment_isEquiv-83.R1.H2`

We prove off-diagonal and oscillatory cross-term cancellation for the balanced
approximate functional equation model of `ζ(1/2 + it)²`:
`(∫₀ᵀ ‖M t‖² - 2 ∫₀ᵀ ∑_{1 ≤ n ≤ ⌊t/(2π)⌋₊} d(n)² / n) =o[atTop] (T * (log T)⁴)`.
-/

namespace ZetaMomentsH2Proof

open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate

/- ### Section 1: Elementary Harmonic, Square-Root, and Divisor Bounds -/

private abbrev divFn (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)

private lemma divFn_nonneg (n : ℕ) : 0 ≤ divFn n := Nat.cast_nonneg _

private lemma divFn_eq_card_divisors (n : ℕ) : divFn n = (n.divisors.card : ℝ) := by
  simp [divFn, ArithmeticFunction.sigma_apply]

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma harmonic_Icc_le_max (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (max (M : ℝ) 1) + 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hmax : max (M : ℝ) 1 = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
    rw [hmax]
    exact harmonic_Icc_le M hM

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · suffices h : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm1_pos)
          (mul_pos hm_pos hm1_pos)]
        push_cast
        nlinarith
      linarith

private lemma inv_sqrt_sum_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
    have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      push_cast at h1 ⊢
      nlinarith
    have hle_sqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hm1_pos]
      have h2 : (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 2 := by linarith
      have h3 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := sub_nonneg.mpr hle_sqrt
      nlinarith
    linarith

private lemma sum_divFn_eq_double_sum {N : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, divFn n * f n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      divFn n * f n = ∑ a ∈ n.divisors, f n := by
    intro n _
    rw [divFn_eq_card_divisors, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨ha_dvd, hn0⟩⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ha_dvd) hnN
    have hb1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha1
    have hbN : n / a ≤ N / a := Nat.div_le_div_right hnN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨n₁, a₁⟩ hp₁ ⟨n₂, a₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨ha, hdiv⟩
    subst ha
    have hmul₁ : a₁ * (n₁ / a₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have hmul₂ : a₁ * (n₂ / a₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hmul₁, ← hmul₂, hdiv]
    subst hn
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hbN
        _ ≤ N := Nat.mul_div_le N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab1, habN⟩, ⟨dvd_mul_right a b, by omega⟩⟩
    · simp [Nat.mul_div_cancel_left b (by omega : 0 < a)]
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

private lemma sum_divFn_div_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, divFn n * ((Real.sqrt (n : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), (Real.sqrt ((a * b : ℕ) : ℝ))⁻¹
      = ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / Real.sqrt (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
        ring
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N / a : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (inv_sqrt_sum_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N : ℝ) / (a : ℝ))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact Nat.cast_div_le
    _ = 2 * Real.sqrt (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by exact (Finset.mem_Icc.mp ha).1)
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
        have hne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        field_simp [hne, ha_pos.ne']
        exact hsq.symm
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (harmonic_Icc_le N hN) (by positivity)

private lemma sum_divFn_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, divFn n ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 M, divFn n = ∑ n ∈ Finset.Icc 1 M, divFn n * 1 := by simp
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ _b ∈ Finset.Icc 1 (M / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum fun a _ => Nat.cast_div_le
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_Icc_le M hM) (Nat.cast_nonneg M)

private lemma divFn_le_two_mul_small_divisors {x R : ℕ} (hx : 1 ≤ x) (hR : Nat.sqrt x ≤ R) :
    divFn x ≤ 2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
  rw [divFn_eq_card_divisors]
  set sLo := x.divisors.filter (fun a => a ≤ Nat.sqrt x)
  set sHi := x.divisors.filter (fun a => ¬ (a ≤ Nat.sqrt x))
  have hcard_add : x.divisors.card = sLo.card + sHi.card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun a => a ≤ Nat.sqrt x)]
  have hhi_le : sHi.card ≤ sLo.card := by
    refine Finset.card_le_card_of_injOn (fun a => x / a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, sHi, sLo, Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      rcases ha with ⟨⟨ha_dvd, hx0⟩, hgt⟩
      have hgt' : Nat.sqrt x < a := Nat.lt_of_not_ge hgt
      have hdiv_dvd : x / a ∣ x := Nat.div_dvd_of_dvd ha_dvd
      refine ⟨⟨hdiv_dvd, hx0⟩, ?_⟩
      by_contra hle
      have hgt2 : Nat.sqrt x < x / a := Nat.lt_of_not_ge hle
      have hprod : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ a * (x / a) :=
        Nat.mul_le_mul hgt' hgt2
      rw [Nat.mul_div_cancel' ha_dvd] at hprod
      have hlt := Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at hlt
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, sHi, Finset.mem_filter, Nat.mem_divisors] at ha₁ ha₂
      have h1 : a₁ * (x / a₁) = x := Nat.mul_div_cancel' ha₁.1.1
      have h2 : a₂ * (x / a₂) = x := Nat.mul_div_cancel' ha₂.1.1
      have hpos : 0 < x / a₁ := Nat.div_pos (Nat.le_of_dvd (by omega) ha₁.1.1)
        (Nat.pos_of_dvd_of_pos ha₁.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x / a₂) (h1.trans h2.symm)
  have hlo_sub : sLo ⊆ (Finset.Icc 1 R).filter (fun a => a ∣ x) := by
    intro a ha
    simp only [sLo, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega), ha.2.trans hR⟩, ha.1.1⟩
  have hcard_le : x.divisors.card ≤ 2 * ((Finset.Icc 1 R).filter (fun a => a ∣ x)).card := by
    have hsub := Finset.card_le_card hlo_sub
    omega
  have hrw : (((Finset.Icc 1 R).filter (fun a => a ∣ x)).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [← hrw]
  exact_mod_cast hcard_le

private lemma divFn_le_two_sqrt {x : ℕ} (hx : 1 ≤ x) :
    divFn x ≤ 2 * Real.sqrt (x : ℝ) := by
  have h1 := divFn_le_two_mul_small_divisors hx le_rfl
  have h2 : (∑ a ∈ Finset.Icc 1 (Nat.sqrt x), if a ∣ x then (1 : ℝ) else 0) ≤
      (Nat.sqrt x : ℝ) := by
    calc (∑ a ∈ Finset.Icc 1 (Nat.sqrt x), if a ∣ x then (1 : ℝ) else 0)
        ≤ ∑ _a ∈ Finset.Icc 1 (Nat.sqrt x), (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs <;> norm_num
      _ = (Nat.sqrt x : ℝ) := by simp
  have h3 : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le x
  linarith

private lemma card_shifted_congruence_le {N k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0 := by
  set S := (Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)
  by_cases hg : Nat.gcd a b ∣ k
  · rw [if_pos hg]
    by_cases hS : S.Nonempty
    · set m₀ := S.min' hS
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hS
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm₀
      set L := Nat.lcm a b
      have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hcard : S.card ≤ N / L + 1 := by
        have hcard_range : (Finset.range (N / L + 1)).card = N / L + 1 := Finset.card_range _
        rw [← hcard_range]
        refine Finset.card_le_card_of_injOn (fun m => (m - m₀) / L) ?_ ?_
        · intro m hm
          have hm' := hm
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hm'
          have hle : m₀ ≤ m := Finset.min'_le S m (Finset.mem_coe.mp hm)
          simp only [Finset.mem_coe, Finset.mem_range]
          have hsub_le : m - m₀ ≤ N := by omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := hm₁; have h2 := hm₂
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at h1 h2
          have hle₁ : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.mem_coe.mp hm₁)
          have hle₂ : m₀ ≤ m₂ := Finset.min'_le S m₂ (Finset.mem_coe.mp hm₂)
          have hdvd₁ : L ∣ m₁ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h1.2.1 hm₀.2.1) ?_
            have hsub : m₁ + k - (m₀ + k) = m₁ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h1.2.2 hm₀.2.2
          have hdvd₂ : L ∣ m₂ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h2.2.1 hm₀.2.1) ?_
            have hsub : m₂ + k - (m₀ + k) = m₂ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h2.2.2 hm₀.2.2
          have hmul₁ : L * ((m₁ - m₀) / L) = m₁ - m₀ := Nat.mul_div_cancel' hdvd₁
          have hmul₂ : L * ((m₂ - m₀) / L) = m₂ - m₀ := Nat.mul_div_cancel' hdvd₂
          dsimp only at heq
          have hdiff : m₁ - m₀ = m₂ - m₀ := by rw [← hmul₁, ← hmul₂, heq]
          omega
      have hgl : (Nat.gcd a b : ℝ) * (L : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        calc ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
          _ = (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
              rw [← hgl]
              field_simp [hL_posR.ne', (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b (by omega))).ne']
      have hcast : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
      positivity
  · rw [if_neg hg]
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      have h1 : Nat.gcd a b ∣ m := dvd_trans (Nat.gcd_dvd_left a b) hm.2.1
      have h2 : Nat.gcd a b ∣ m + k := dvd_trans (Nat.gcd_dvd_right a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hempty]
    simp

private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (he_maps : ∀ a ∈ s, f a ≠ 0 → e a ∈ t)
    (he_inj : ∀ a₁ ∈ s, f a₁ ≠ 0 → ∀ a₂ ∈ s, f a₂ ≠ 0 → e a₁ = e a₂ → a₁ = a₂)
    (hg_nn : ∀ b ∈ t, 0 ≤ g b)
    (hfg : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  set s' := s.filter (fun a => f a ≠ 0)
  have h1 : ∑ a ∈ s, f a = ∑ a ∈ s', f a :=
    (Finset.sum_filter_of_ne (fun _ _ h => h)).symm
  rw [h1]
  have h2 : ∑ a ∈ s', f a ≤ ∑ a ∈ s', g (e a) :=
    Finset.sum_le_sum fun a ha => hfg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have h3 : ∑ a ∈ s', g (e a) = ∑ b ∈ s'.image e, g b := by
    rw [Finset.sum_image]
    intro a₁ ha₁ a₂ ha₂ heq
    exact he_inj a₁ (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₁).2
      a₂ (Finset.mem_filter.mp ha₂).1 (Finset.mem_filter.mp ha₂).2 heq
  have hsub : s'.image e ⊆ t := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact he_maps a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hg_nn b hb))

private lemma shifted_divFn_fixed_k_le {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
  set R := Nat.sqrt (2 * N)
  have h1 : ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    refine mul_le_mul ?_ ?_ (divFn_nonneg _) (by positivity)
    · exact divFn_le_two_mul_small_divisors hm1 (Nat.sqrt_le_sqrt (by omega))
    · exact divFn_le_two_mul_small_divisors (by omega) (Nat.sqrt_le_sqrt (by omega))
  have h2 : ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
      4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) := by
    have hre : ∀ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
        4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          if a ∣ m ∧ b ∣ m + k then (1 : ℝ) else 0 := by
      intro m _
      rw [show (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
          (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
          4 * ((∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
            (∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0)) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m + k <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Finset.sum_boole]
  have h3 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
    calc ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact card_shifted_congruence_le (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _ ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            ((1 : ℝ) + (N : ℝ) * (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · ring_nf; exact le_rfl
          · norm_num
      _ = (R : ℝ) ^ 2 + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp [sq]
      _ ≤ 2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          gcongr
          have hRsq : R * R ≤ 2 * N := Nat.sqrt_le (2 * N)
          have hRsq' : (R : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
            rw [sq]; exact_mod_cast hRsq
          exact hRsq'
  have h4 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) ≤
      (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
    set P := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => Nat.gcd p.1 p.2 ∣ k)
    set Q := k.divisors ×ˢ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R))
    have hLHS : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) =
        ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    have hRHS : ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) =
        (∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ)) ^ 2 *
          ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hinj : ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) := by
      refine sum_le_sum_of_injOn (fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨⟨ha1, haR⟩, ⟨hb1, hbR⟩⟩, hgk⟩
        have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
        have ha_div1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)) hg_pos
        have hb_div1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)) hg_pos
        exact ⟨⟨hgk, by omega⟩, ⟨⟨ha_div1, Nat.div_le_self p.1 _ |>.trans haR⟩,
          ⟨hb_div1, Nat.div_le_self p.2 _ |>.trans hbR⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg, ha', hb'⟩
        have h1a : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
        have h2a : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        have h1b : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
        have h2b : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        ext
        · rw [← h1a, ← h2a, ha', hg]
        · rw [← h1b, ← h2b, hb', hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hg_pos : (0 : ℝ) < (Nat.gcd p.1 p.2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left p.2 (by omega))
        have ha_eq : (p.1 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
        have hb_eq : (p.2 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
        have ha'_ne : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.1 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        have hb'_ne : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.2 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        dsimp only
        rw [ha_eq, hb_eq]
        field_simp [hg_pos.ne', ha'_ne, hb'_ne]
        exact le_rfl
    rw [hLHS]
    refine hinj.trans ?_
    rw [hRHS]
    have hH_le : ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      refine (harmonic_Icc_le_max R).trans ?_
      have hR_le : max (R : ℝ) 1 ≤ 2 * (N : ℝ) := by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2 * N)
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
      have hmax_pos : (0 : ℝ) < max (R : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [Real.log_le_log hmax_pos hR_le]
    have hH_nn : 0 ≤ ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hg_nn : 0 ≤ ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH_nn hH_le 2) hg_nn
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma sum_inv_divisors_weighted_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) ≤
      2 * (Real.log (N : ℝ) + 1) := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) =
      ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
        ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hg_dvd, hk0⟩⟩
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
      have hgN : g ≤ N := le_trans (Nat.le_of_dvd (by omega) hg_dvd) hkN
      exact ⟨⟨hg1, hgN⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg1, Nat.div_le_div_right hkN⟩⟩
    · intro ⟨k₁, g₁⟩ hp₁ ⟨k₂, g₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hg, hdiv⟩
      subst hg
      have hk : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hk
      rfl
    · intro ⟨g, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hg1, hgN⟩, ⟨hr1, hrN⟩⟩
      have hgr1 : 1 ≤ g * r := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have hgrN : g * r ≤ N := (Nat.mul_le_mul_left g hrN).trans (Nat.mul_div_le N g)
      refine ⟨⟨g * r, g⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hgr1, hgrN⟩, ⟨dvd_mul_right g r, by omega⟩⟩
      · simp [Nat.mul_div_cancel_left r (by omega : 0 < g)]
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      dsimp only
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [h1]
  calc ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
          ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ))
      = ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) *
          ∑ r ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (r : ℝ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_mul]; ring
    _ ≤ ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        refine Finset.sum_le_sum fun g hg => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (harmonic_Icc_le_max (N / g)).trans ?_
        have hle : max ((N / g : ℕ) : ℝ) 1 ≤ (N : ℝ) := by
          apply max_le
          · exact_mod_cast Nat.div_le_self N g
          · exact_mod_cast hN
        have hpos : (0 : ℝ) < max ((N / g : ℕ) : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [Real.log_le_log hpos hle]
    _ = (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (Real.log (N : ℝ) + 1) := by
        have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (inv_sq_sum_le_two N) hlog_nn

private lemma shifted_divFn_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  calc ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)
      ≤ ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
          (8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
            ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        exact mul_le_mul_of_nonneg_left (shifted_divFn_fixed_k_le hN hk'.1 hk'.2) (by positivity)
    _ = 8 * (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (Real.log (N : ℝ) + 1)) := by
        gcongr
        · exact harmonic_Icc_le N hN
        · exact sum_inv_divisors_weighted_le hN
    _ ≤ 16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        set L := Real.log (2 * (N : ℝ)) + 1
        have hL_ge1 : 1 ≤ L := hlog_ge1
        have hL_sq : 1 ≤ L ^ 2 := by nlinarith
        have hL_le3 : L ≤ L ^ 3 := by nlinarith
        have hA : 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : Real.log (N : ℝ) + 1 ≤ L ^ 3 := hlogN_le.trans hL_le3
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB : 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : 8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 2 * L :=
            mul_le_mul_of_nonneg_left hlogN_le (by positivity)
          linarith [show 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) =
            8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) by ring,
            show 8 * (N : ℝ) * L ^ 2 * L = 8 * (N : ℝ) * L ^ 3 by ring]
        linarith

/- ### Section 2: Model Definitions, Unimodularity, and Indicator Integrals -/

private noncomputable def chi2 (t : ℝ) : ℂ :=
  (Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) /
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) ^ 2

private noncomputable def dirTerm (n : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))

private noncomputable def dirPoly (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊, dirTerm n t

private noncomputable def modelM (t : ℝ) : ℂ :=
  dirPoly t + chi2 t * star (dirPoly t)

private noncomputable def diagSum (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊, divFn n ^ 2 / (n : ℝ)

private lemma cpow_ofReal_pos_conj {r : ℝ} (hr : 0 < r) (z : ℂ) :
    star ((r : ℂ) ^ z) = (r : ℂ) ^ (star z) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0,
    Complex.star_def, ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hr.le,
    Complex.conj_ofReal]

private lemma Gammaℝ_conj (s : ℂ) :
    star (Complex.Gammaℝ s) = Complex.Gammaℝ (star s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, star_mul',
    cpow_ofReal_pos_conj Real.pi_pos, Complex.star_def, ← Complex.Gamma_conj]
  simp only [map_div₀, map_neg, map_ofNat]

private lemma Gammaℝ_half_add_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ)) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp

private lemma Gammaℝ_half_sub_I_ne_zero (t : ℝ) :
    Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) ≠ 0 := by
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  simp

private lemma Gammaℝ_half_sub_eq_star (t : ℝ) :
    Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ)) =
      star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  rw [Gammaℝ_conj]
  congr 1
  simp [sub_eq_add_neg]

private lemma norm_chi2 (t : ℝ) : ‖chi2 t‖ = 1 := by
  unfold chi2
  rw [norm_pow, norm_div, Gammaℝ_half_sub_eq_star, norm_star,
    div_self (norm_ne_zero_iff.mpr (Gammaℝ_half_add_I_ne_zero t)), one_pow]

private lemma star_chi2 (t : ℝ) :
    star (chi2 t) =
      (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ)) /
        Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) ^ 2 := by
  unfold chi2
  rw [star_pow, star_div₀, Gammaℝ_half_sub_eq_star, star_star]

private lemma continuous_Gammaℝ_half_add_I :
    Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) := by
  have h1 : Continuous (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by fun_prop
  unfold Complex.Gammaℝ
  refine Continuous.mul ?_ ?_
  · refine Continuous.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    fun_prop
  · rw [continuous_iff_continuousAt]
    intro t
    have hre : (0 : ℝ) < (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2).re := by
      simp
    have hne : ∀ m : ℕ, ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 ≠ -m := by
      intro m heq
      have := congrArg Complex.re heq
      simp at this
      linarith
    exact ContinuousAt.comp (g := Complex.Gamma) (Complex.continuousAt_Gamma _ hne)
      (by fun_prop : ContinuousAt (fun u : ℝ => ((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2) t)

private lemma continuous_chi2 : Continuous chi2 := by
  have hadd := continuous_Gammaℝ_half_add_I
  have hsub : Continuous (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) := by
    have : (fun t : ℝ => Complex.Gammaℝ (1 / 2 - Complex.I * (t : ℂ))) =
        fun t : ℝ => star (Complex.Gammaℝ (1 / 2 + Complex.I * (t : ℂ))) :=
      funext Gammaℝ_half_sub_eq_star
    rw [this]
    exact continuous_star.comp hadd
  unfold chi2
  exact (hsub.div hadd Gammaℝ_half_add_I_ne_zero).pow 2

private lemma norm_sq_modelM (t : ℝ) :
    ‖modelM t‖ ^ 2 = 2 * ‖dirPoly t‖ ^ 2 + 2 * (star (chi2 t) * dirPoly t ^ 2).re := by
  unfold modelM
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    show star (dirPoly t) = (starRingEnd ℂ) (dirPoly t) from rfl, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq (chi2 t), norm_chi2, one_pow, one_mul,
    Complex.normSq_eq_norm_sq (dirPoly t)]
  have hcross : dirPoly t * (starRingEnd ℂ) (chi2 t * (starRingEnd ℂ) (dirPoly t)) =
      star (chi2 t) * dirPoly t ^ 2 := by
    simp only [map_mul, Complex.star_def, starRingEnd_self_apply]
    ring
  rw [hcross]
  ring

private lemma dirTerm_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    dirTerm n t = ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold dirTerm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogn]
  have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

private lemma continuous_dirTerm {n : ℕ} (hn : 1 ≤ n) : Continuous (dirTerm n) := by
  have heq : dirTerm n = fun t : ℝ => ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) :=
    funext (dirTerm_eq_exp hn)
  rw [heq]
  fun_prop

private lemma dirTerm_mul_star {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * star (dirTerm n t) =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma dirTerm_mul_dirTerm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * dirTerm n t =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne']
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma dirTerm_diag_re {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (dirTerm n t * star (dirTerm n t)).re = divFn n ^ 2 / (n : ℝ) := by
  rw [dirTerm_mul_star hn hn t]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_re]
  rw [Nat.cast_mul, Real.sqrt_mul_self hn_nn, sq]

private lemma intervalIntegrable_indicator_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) (a c T : ℝ) (hcT : c ≤ T) :
    IntervalIntegrable (Set.indicator (Set.Ici a) f) volume c T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcT]
  exact (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    measurableSet_Ici

private lemma intervalIntegrable_finsetSum' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have hsum_eq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hsum_eq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_indicator_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (_hf : Continuous f) {a c T : ℝ} (hcT : c ≤ T) (haT : a ≤ T) :
    ∫ t in c..T, Set.indicator (Set.Ici a) f t = ∫ t in (max c a)..T, f t := by
  have hmax : max c a ≤ T := max_le hcT haT
  rw [intervalIntegral.integral_of_le hcT, intervalIntegral.integral_of_le hmax,
    MeasureTheory.setIntegral_indicator measurableSet_Ici]
  refine MeasureTheory.setIntegral_congr_set ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [hne] with t ht
  rw [eq_iff_iff]
  change t ∈ Set.Ioc c T ∩ Set.Ici a ↔ t ∈ Set.Ioc (max c a) T
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, max_lt_iff]
  constructor
  · rintro ⟨⟨hct, htT⟩, hat⟩
    exact ⟨⟨hct, lt_of_le_of_ne hat ht.symm⟩, htT⟩
  · rintro ⟨⟨hct, hat⟩, htT⟩
    exact ⟨⟨hct, htT⟩, hat.le⟩

private lemma dirPoly_eq_sum_indicator {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    dirPoly t = ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
      Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsub : Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊ ⊆ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (div_le_div_of_nonneg_right htT h2pi.le))⟩
  unfold dirPoly
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : n ≤ ⌊t / (2 * Real.pi)⌋₊ := (Finset.mem_Icc.mp hn).2
    have hle : (n : ℝ) ≤ t / (2 * Real.pi) := (Nat.le_floor_iff (div_nonneg ht0 h2pi.le)).mp hn2
    have hmem : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici]
      have := (le_div_iff₀ h2pi).mp hle
      linarith
    rw [Set.indicator_of_mem hmem]
  · intro n _ hnot
    have hgt : ⌊t / (2 * Real.pi)⌋₊ < n := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exfalso; have := (Finset.mem_Icc.mp ‹_›).1; omega
      · exact h2
    have hnotmem : t ∉ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici, not_le]
      have hlt : t / (2 * Real.pi) < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
      have := (div_lt_iff₀ h2pi).mp hlt
      linarith
    rw [Set.indicator_of_notMem hnotmem]

private lemma diagSum_eq_sum_indicator {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    diagSum t = ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
      Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (fun _ => divFn n ^ 2 / (n : ℝ)) t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsub : Finset.Icc 1 ⌊t / (2 * Real.pi)⌋₊ ⊆ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (div_le_div_of_nonneg_right htT h2pi.le))⟩
  unfold diagSum
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : n ≤ ⌊t / (2 * Real.pi)⌋₊ := (Finset.mem_Icc.mp hn).2
    have hle : (n : ℝ) ≤ t / (2 * Real.pi) := (Nat.le_floor_iff (div_nonneg ht0 h2pi.le)).mp hn2
    have hmem : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici]
      have := (le_div_iff₀ h2pi).mp hle
      linarith
    rw [Set.indicator_of_mem hmem]
  · intro n _ hnot
    have hgt : ⌊t / (2 * Real.pi)⌋₊ < n := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exfalso; have := (Finset.mem_Icc.mp ‹_›).1; omega
      · exact h2
    have hnotmem : t ∉ Set.Ici (2 * Real.pi * (n : ℝ)) := by
      rw [Set.mem_Ici, not_le]
      have hlt : t / (2 * Real.pi) < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
      have := (div_lt_iff₀ h2pi).mp hlt
      linarith
    rw [Set.indicator_of_notMem hnotmem]

private lemma indicator_Ici_mul_indicator_Ici {a b : ℝ} (f g : ℝ → ℂ) (t : ℝ) :
    Set.indicator (Set.Ici a) f t * Set.indicator (Set.Ici b) g t =
      Set.indicator (Set.Ici (max a b)) (fun u => f u * g u) t := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t
  · have hmax : max a b ≤ t := max_le ha hb
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => hb ((le_max_right a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => ha ((le_max_left a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]
  · have hmax : ¬ (max a b ≤ t) := fun h => ha ((le_max_left a b).trans h)
    simp [Set.indicator, Set.mem_Ici, ha, hb, hmax]

private lemma intervalIntegrable_dirPoly {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable dirPoly volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ n ∈ Finset.Icc 1 N, Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t)
      volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    exact intervalIntegrable_indicator_Ici (continuous_dirTerm (Finset.mem_Icc.mp hn).1) _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  exact (dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2).symm

private lemma norm_sq_eq_mul_star_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]
  simp

private lemma intervalIntegrable_norm_sq_dirPoly {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable (fun t => ‖dirPoly t‖ ^ 2) volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
          (fun u => (dirTerm m u * star (dirTerm n u)).re) t) volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun m hm =>
      intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    have hcont : Continuous (fun u => (dirTerm m u * star (dirTerm n u)).re) :=
      Complex.continuous_re.comp ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
        (continuous_star.comp (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
    exact intervalIntegrable_indicator_Ici hcont _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  dsimp only
  have hD := dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2
  rw [norm_sq_eq_mul_star_re, hD, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hstar : star (Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t) =
      Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (fun u => star (dirTerm n u)) t := by
    by_cases h : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) <;> simp [Set.indicator, h]
  rw [hstar, indicator_Ici_mul_indicator_Ici]
  by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
    simp [Set.indicator, h]

private lemma intervalIntegrable_cross {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable (fun t => (star (chi2 t) * dirPoly t ^ 2).re) volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
          (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) t) volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun m hm =>
      intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
    have hcont : Continuous (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) :=
      Complex.continuous_re.comp ((continuous_star.comp continuous_chi2).mul
        ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
          (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
    exact intervalIntegrable_indicator_Ici hcont _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  dsimp only
  have hD := dirPoly_eq_sum_indicator (hc0.trans ht.1.le) ht.2
  rw [hD, sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [indicator_Ici_mul_indicator_Ici]
  by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
    simp [Set.indicator, h]

private lemma intervalIntegrable_diagSum {c T : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    IntervalIntegrable diagSum volume c T := by
  set N := ⌊T / (2 * Real.pi)⌋₊
  have hsum : IntervalIntegrable
      (fun t => ∑ n ∈ Finset.Icc 1 N,
        Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (fun _ => divFn n ^ 2 / (n : ℝ)) t)
      volume c T := by
    refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n _ => ?_
    exact intervalIntegrable_indicator_Ici continuous_const _ c T hcT
  refine hsum.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_)
  rw [Set.uIoc_of_le hcT] at ht
  exact (diagSum_eq_sum_indicator (hc0.trans ht.1.le) ht.2).symm

private lemma main_identity_decomp {T₀ T : ℝ} (hT₀ : 0 ≤ T₀) (hT : T₀ ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖modelM t‖ ^ 2) - 2 * (∫ t in (0 : ℝ)..T, diagSum t) =
      2 * (∑ m ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
        if m ≠ n then
          ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re
        else 0) +
      2 * (∫ t in (0 : ℝ)..T₀, (star (chi2 t) * dirPoly t ^ 2).re) +
      2 * (∑ m ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
        ∫ t in (max T₀ (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re) := by
  have hT_nn : 0 ≤ T := hT₀.trans hT
  set N := ⌊T / (2 * Real.pi)⌋₊
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hM_eq : (fun t => ‖modelM t‖ ^ 2) = fun t =>
      2 * ‖dirPoly t‖ ^ 2 + 2 * (star (chi2 t) * dirPoly t ^ 2).re :=
    funext norm_sq_modelM
  have hint_D := intervalIntegrable_norm_sq_dirPoly le_rfl hT_nn
  have hint_C := intervalIntegrable_cross le_rfl hT_nn
  have hint_diag := intervalIntegrable_diagSum le_rfl hT_nn
  rw [hM_eq, intervalIntegral.integral_add (hint_D.const_mul 2) (hint_C.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Split cross term at T₀
  have hC_split : (∫ t in (0 : ℝ)..T, (star (chi2 t) * dirPoly t ^ 2).re) =
      (∫ t in (0 : ℝ)..T₀, (star (chi2 t) * dirPoly t ^ 2).re) +
      (∫ t in T₀..T, (star (chi2 t) * dirPoly t ^ 2).re) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cross le_rfl hT₀) (intervalIntegrable_cross hT₀ hT)).symm
  -- Rewrite off-diagonal: ∫_0^T ‖dirPoly‖^2 - ∫_0^T diagSum
  have hOff : (∫ t in (0 : ℝ)..T, ‖dirPoly t‖ ^ 2) - (∫ t in (0 : ℝ)..T, diagSum t) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m ≠ n then
          ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re
        else 0 := by
    rw [← intervalIntegral.integral_sub hint_D hint_diag]
    have hcongr : ∫ t in (0 : ℝ)..T, (‖dirPoly t‖ ^ 2 - diagSum t) =
        ∫ t in (0 : ℝ)..T, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≠ n then
            Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
              (fun u => (dirTerm m u * star (dirTerm n u)).re) t
          else 0 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hT_nn] at ht
      have hD := dirPoly_eq_sum_indicator ht.1.le ht.2
      have hdiag := diagSum_eq_sum_indicator ht.1.le ht.2
      rw [norm_sq_eq_mul_star_re, hD, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      rw [hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hsplit_n : (∑ n ∈ Finset.Icc 1 N,
            (Set.indicator (Set.Ici (2 * Real.pi * (m : ℝ))) (dirTerm m) t *
              star (Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t)).re) -
          Set.indicator (Set.Ici (2 * Real.pi * (m : ℝ))) (fun _ => divFn m ^ 2 / (m : ℝ)) t =
          ∑ n ∈ Finset.Icc 1 N, if m ≠ n then
            Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
              (fun u => (dirTerm m u * star (dirTerm n u)).re) t
          else 0 := by
        rw [← Finset.add_sum_erase _ _ hm]
        have hdiag_term :
            (Set.indicator (Set.Ici (2 * Real.pi * (m : ℝ))) (dirTerm m) t *
              star (Set.indicator (Set.Ici (2 * Real.pi * (m : ℝ))) (dirTerm m) t)).re =
            Set.indicator (Set.Ici (2 * Real.pi * (m : ℝ))) (fun _ => divFn m ^ 2 / (m : ℝ)) t := by
          by_cases hmem : t ∈ Set.Ici (2 * Real.pi * (m : ℝ))
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
            exact dirTerm_diag_re (Finset.mem_Icc.mp hm).1 t
          · simp [Set.indicator, hmem]
        rw [hdiag_term, add_sub_cancel_left]
        rw [← Finset.add_sum_erase _ _ hm]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hne : m ≠ n := (Finset.mem_erase.mp hn).1.symm
        rw [if_pos hne]
        have hstar : star (Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (dirTerm n) t) =
            Set.indicator (Set.Ici (2 * Real.pi * (n : ℝ))) (fun u => star (dirTerm n u)) t := by
          by_cases h : t ∈ Set.Ici (2 * Real.pi * (n : ℝ)) <;> simp [Set.indicator, h]
        rw [hstar, indicator_Ici_mul_indicator_Ici]
        by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
          simp [Set.indicator, h]
      exact hsplit_n
    rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n hn => ?_
        by_cases hmn : m ≠ n
        · simp only [if_pos hmn]
          have hcont : Continuous (fun u => (dirTerm m u * star (dirTerm n u)).re) :=
            Complex.continuous_re.comp ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
              (continuous_star.comp (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
          have hmT : 2 * Real.pi * (m : ℝ) ≤ T := by
            have h1 : (m : ℝ) ≤ T / (2 * Real.pi) :=
              (Nat.le_floor_iff (div_nonneg hT_nn h2pi.le)).mp (Finset.mem_Icc.mp hm).2
            linarith [(le_div_iff₀ h2pi).mp h1]
          have hnT : 2 * Real.pi * (n : ℝ) ≤ T := by
            have h1 : (n : ℝ) ≤ T / (2 * Real.pi) :=
              (Nat.le_floor_iff (div_nonneg hT_nn h2pi.le)).mp (Finset.mem_Icc.mp hn).2
            linarith [(le_div_iff₀ h2pi).mp h1]
          rw [intervalIntegral_indicator_Ici hcont hT_nn (max_le hmT hnT)]
          have hmax0 : max (0 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) =
              max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)) :=
            max_eq_right (le_trans (by positivity) (le_max_left _ _))
          rw [hmax0]
        · simp [hmn]
      · intro n hn
        by_cases hmn : m ≠ n
        · simp only [if_pos hmn]
          have hcont : Continuous (fun u => (dirTerm m u * star (dirTerm n u)).re) :=
            Complex.continuous_re.comp ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
              (continuous_star.comp (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
          exact intervalIntegrable_indicator_Ici hcont _ 0 T hT_nn
        · simp [hmn]
    · intro m hm
      refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
      by_cases hmn : m ≠ n
      · simp only [if_pos hmn]
        have hcont : Continuous (fun u => (dirTerm m u * star (dirTerm n u)).re) :=
          Complex.continuous_re.comp ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
            (continuous_star.comp (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
        exact intervalIntegrable_indicator_Ici hcont _ 0 T hT_nn
      · simp [hmn]
  -- Rewrite cross term on [T₀, T]
  have hCross : (∫ t in T₀..T, (star (chi2 t) * dirPoly t ^ 2).re) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ∫ t in (max T₀ (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re := by
    have hcongr : ∫ t in T₀..T, (star (chi2 t) * dirPoly t ^ 2).re =
        ∫ t in T₀..T, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          Set.indicator (Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))
            (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) t := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hT] at ht
      have hD := dirPoly_eq_sum_indicator (hT₀.trans ht.1.le) ht.2
      rw [hD, sq, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [indicator_Ici_mul_indicator_Ici]
      by_cases h : t ∈ Set.Ici (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))) <;>
        simp [Set.indicator, h]
    rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hcont : Continuous (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) :=
          Complex.continuous_re.comp ((continuous_star.comp continuous_chi2).mul
            ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
              (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
        have hmT : 2 * Real.pi * (m : ℝ) ≤ T := by
          have h1 : (m : ℝ) ≤ T / (2 * Real.pi) :=
            (Nat.le_floor_iff (div_nonneg hT_nn h2pi.le)).mp (Finset.mem_Icc.mp hm).2
          linarith [(le_div_iff₀ h2pi).mp h1]
        have hnT : 2 * Real.pi * (n : ℝ) ≤ T := by
          have h1 : (n : ℝ) ≤ T / (2 * Real.pi) :=
            (Nat.le_floor_iff (div_nonneg hT_nn h2pi.le)).mp (Finset.mem_Icc.mp hn).2
          linarith [(le_div_iff₀ h2pi).mp h1]
        exact intervalIntegral_indicator_Ici hcont hT (max_le hmT hnT)
      · intro n hn
        have hcont : Continuous (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) :=
          Complex.continuous_re.comp ((continuous_star.comp continuous_chi2).mul
            ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
              (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
        exact intervalIntegrable_indicator_Ici hcont _ T₀ T hT
    · intro m hm
      refine intervalIntegrable_finsetSum' (Finset.Icc 1 N) _ fun n hn => ?_
      have hcont : Continuous (fun u => (star (chi2 u) * (dirTerm m u * dirTerm n u)).re) :=
        Complex.continuous_re.comp ((continuous_star.comp continuous_chi2).mul
          ((continuous_dirTerm (Finset.mem_Icc.mp hm).1).mul
            (continuous_dirTerm (Finset.mem_Icc.mp hn).1)))
      exact intervalIntegrable_indicator_Ici hcont _ T₀ T hT
  rw [hC_split, hCross]
  linarith [hOff]

/- ### Section 3: Analytic Bounds for `digamma(1/4 + i t/2)` via Euler Limit Formula -/

private def halfPlane : Set ℂ := {s : ℂ | 0 < s.re}

private lemma isOpen_halfPlane : IsOpen halfPlane :=
  Complex.continuous_re.isOpen_preimage _ isOpen_Ioi

private lemma GammaSeq_eq_indicator_integral {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq s n =
      ∫ x in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Ioc 0 (n : ℝ))
          (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) x := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n),
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]

private lemma GammaSeq_integrand_integrableOn {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn
      (Set.indicator (Set.Ioc 0 (n : ℝ))
        (fun x : ℝ => (((1 - x / (n : ℝ)) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)))
      (Set.Ioi (0 : ℝ)) volume := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, ← IntegrableOn,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
  apply IntervalIntegrable.continuousOn_mul
  · refine intervalIntegral.intervalIntegrable_cpow' ?_
    simp [hs]
  · fun_prop

private lemma Gamma_sub_GammaSeq_norm_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.Gamma s - Complex.GammaSeq s n‖ ≤
      (Complex.Gamma (a : ℂ) - Complex.GammaSeq (a : ℂ) n).re +
      (Complex.Gamma (b : ℂ) - Complex.GammaSeq (b : ℂ) n).re := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let gn : ℝ → ℝ := fun x =>
    Real.exp (-x) - Set.indicator (Set.Ioc 0 (n : ℝ)) (fun u => (1 - u / (n : ℝ)) ^ n) x
  have hgn_nn : ∀ x : ℝ, 0 < x → 0 ≤ gn x := by
    intro x hx
    dsimp [gn]
    by_cases hxn : x ≤ (n : ℝ)
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩)]
      linarith [Real.one_sub_div_pow_le_exp_neg hxn]
    · rw [Set.indicator_of_notMem (fun h => hxn h.2), sub_zero]
      exact (Real.exp_pos _).le
  have hsub_eq : ∀ {z : ℂ} (hz : 0 < z.re),
      Complex.Gamma z - Complex.GammaSeq z n =
        ∫ x in Set.Ioi (0 : ℝ), (gn x : ℂ) * (x : ℂ) ^ (z - 1) := by
    intro z hz
    rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, GammaSeq_eq_indicator_integral hz hn,
      ← MeasureTheory.integral_sub (Complex.GammaIntegral_convergent hz)
        (GammaSeq_integrand_integrableOn hz n)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    dsimp [gn]
    by_cases hxn : x ≤ (n : ℝ)
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩)]
      push_cast; ring
    · rw [Set.indicator_of_notMem (fun h => hxn h.2),
        Set.indicator_of_notMem (fun h => hxn h.2)]
      simp
  have hreal_int : ∀ {r : ℝ} (hr : 0 < r),
      IntegrableOn (fun x : ℝ => gn x * x ^ (r - 1)) (Set.Ioi (0 : ℝ)) volume ∧
      (Complex.Gamma (r : ℂ) - Complex.GammaSeq (r : ℂ) n).re =
        ∫ x in Set.Ioi (0 : ℝ), gn x * x ^ (r - 1) := by
    intro r hr
    have hrC : 0 < (r : ℂ).re := by simpa using hr
    have hEq := hsub_eq hrC
    have hintC : IntegrableOn (fun x : ℝ => (gn x : ℂ) * (x : ℂ) ^ ((r : ℂ) - 1))
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((Complex.GammaIntegral_convergent hrC).sub
        (GammaSeq_integrand_integrableOn hrC n)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      dsimp [gn]
      by_cases hxn : x ≤ (n : ℝ)
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩),
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩)]
        push_cast; ring
      · rw [Set.indicator_of_notMem (fun h => hxn h.2),
          Set.indicator_of_notMem (fun h => hxn h.2)]
        simp
    have hfun : Set.EqOn (fun x : ℝ => (gn x : ℂ) * (x : ℂ) ^ ((r : ℂ) - 1))
        (fun x : ℝ => ((gn x * x ^ (r - 1) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := by
      intro x hx
      dsimp only
      rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (Set.mem_Ioi.mp hx).le, Complex.ofReal_mul]
    have hintC' : IntegrableOn (fun x : ℝ => ((gn x * x ^ (r - 1) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) volume :=
      hintC.congr_fun hfun measurableSet_Ioi
    have hintR : IntegrableOn (fun x : ℝ => gn x * x ^ (r - 1)) (Set.Ioi (0 : ℝ)) volume := by
      change Integrable (fun x : ℝ => gn x * x ^ (r - 1)) (volume.restrict (Set.Ioi (0 : ℝ)))
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hintC'.re
    refine ⟨hintR, ?_⟩
    rw [hEq, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun]
    have hre_comm := Complex.reCLM.integral_comp_comm hintC'
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre_comm.symm
  obtain ⟨hIntA, hReA⟩ := hreal_int ha
  obtain ⟨hIntB, hReB⟩ := hreal_int hb
  rw [hsub_eq hs, hReA, hReB, ← MeasureTheory.integral_add hIntA hIntB]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hint_norm : IntegrableOn (fun x : ℝ => ‖(gn x : ℂ) * (x : ℂ) ^ (s - 1)‖)
      (Set.Ioi (0 : ℝ)) volume := by
    have hC : IntegrableOn (fun x : ℝ => (gn x : ℂ) * (x : ℂ) ^ (s - 1))
        (Set.Ioi (0 : ℝ)) volume := by
      refine ((Complex.GammaIntegral_convergent hs).sub
        (GammaSeq_integrand_integrableOn hs n)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      dsimp [gn]
      by_cases hxn : x ≤ (n : ℝ)
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩),
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩)]
        push_cast; ring
      · rw [Set.indicator_of_notMem (fun h => hxn h.2),
          Set.indicator_of_notMem (fun h => hxn h.2)]
        simp
    exact hC.norm
  refine MeasureTheory.setIntegral_mono_on hint_norm (hIntA.add hIntB) measurableSet_Ioi fun x hx => ?_
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgn_nn x hx_pos),
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hgn_nn x hx_pos)
  rcases le_or_gt x 1 with hx1 | hx1
  · have hle : x ^ (s.re - 1) ≤ x ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by linarith)
    linarith [Real.rpow_nonneg hx_pos.le (b - 1)]
  · have hle : x ^ (s.re - 1) ≤ x ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    linarith [Real.rpow_nonneg hx_pos.le (a - 1)]

private lemma tendstoLocallyUniformlyOn_GammaSeq :
    TendstoLocallyUniformlyOn (fun n s => Complex.GammaSeq s n) Complex.Gamma atTop halfPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_halfPlane]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨sMin, hsMinK, hsMin⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨sMax, hsMaxK, hsMax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  set a := sMin.re
  set b := sMax.re
  have ha : 0 < a := hKU hsMinK
  have hab : a ≤ b := hsMin hsMaxK
  have htendA : Tendsto (fun n => (Complex.Gamma (a : ℂ) - Complex.GammaSeq (a : ℂ) n).re)
      atTop (𝓝 0) := by
    have h1 := (Complex.GammaSeq_tendsto_Gamma (a : ℂ)).const_sub (Complex.Gamma (a : ℂ))
    rw [sub_self] at h1
    simpa only [Function.comp_def, Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp h1
  have htendB : Tendsto (fun n => (Complex.Gamma (b : ℂ) - Complex.GammaSeq (b : ℂ) n).re)
      atTop (𝓝 0) := by
    have h1 := (Complex.GammaSeq_tendsto_Gamma (b : ℂ)).const_sub (Complex.Gamma (b : ℂ))
    rw [sub_self] at h1
    simpa only [Function.comp_def, Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp h1
  have htendSum : Tendsto
      (fun n => (Complex.Gamma (a : ℂ) - Complex.GammaSeq (a : ℂ) n).re +
        (Complex.Gamma (b : ℂ) - Complex.GammaSeq (b : ℂ) n).re) atTop (𝓝 0) := by
    simpa using htendA.add htendB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev := htendSum.eventually (Iio_mem_nhds hε)
  filter_upwards [hev, eventually_ne_atTop 0] with n hn_lt hn0 s hsK
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (Gamma_sub_GammaSeq_norm_le ha hab (hsMin hsK) (hsMax hsK) hn0) hn_lt

private noncomputable def psiSeq (n : ℕ) (s : ℂ) : ℂ :=
  ((Real.log (n : ℝ) : ℝ) : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹

private lemma differentiableOn_GammaSeq {n : ℕ} (hn : n ≠ 0) :
    DifferentiableOn ℂ (fun s => Complex.GammaSeq s n) halfPlane := by
  intro s hs
  unfold Complex.GammaSeq
  have hprod_ne : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    have : (0 : ℝ) < s.re := hs
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hnum : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) s := by
    refine (DifferentiableAt.const_cpow differentiableAt_id
      (Or.inl (Nat.cast_ne_zero.mpr hn))).mul (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s := by
    induction (n + 1) with
    | zero => simp [differentiableAt_const]
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (differentiableAt_id.add (differentiableAt_const _))
  exact (hnum.div hden hprod_ne).differentiableWithinAt

private lemma logDeriv_GammaSeq {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : s ∈ halfPlane) :
    logDeriv (fun z => Complex.GammaSeq z n) s = psiSeq n s := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfacC : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : (n : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hnC]
    exact Complex.exp_ne_zero _
  have hfac_ne : ∀ j ∈ Finset.range (n + 1), s + (j : ℂ) ≠ 0 := by
    intro j _ h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    have : (0 : ℝ) < s.re := hs
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hprod_ne : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hfac_ne
  have hpow_diff : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl hnC)
  have hprod_diff : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s := by
    induction (n + 1) with
    | zero => simp [differentiableAt_const]
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (differentiableAt_id.add (differentiableAt_const _))
  have hnum_diff : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) s :=
    hpow_diff.mul (differentiableAt_const _)
  have hdiv := logDeriv_div
    (f := fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ))
    (g := fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ)))
    s (mul_ne_zero hpow_ne hfacC) hprod_ne hnum_diff hprod_diff
  change logDeriv (fun z => (n : ℂ) ^ z * (Nat.factorial n : ℂ) /
    ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s = psiSeq n s
  rw [hdiv, logDeriv_mul_const (f := fun z : ℂ => (n : ℂ) ^ z) s (Nat.factorial n : ℂ) hfacC,
    logDeriv_prod hfac_ne (fun j _ => differentiableAt_id.add (differentiableAt_const _))]
  have hpow_ld : logDeriv (fun z : ℂ => (n : ℂ) ^ z) s = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z) ((n : ℂ) ^ s * Complex.log (n : ℂ)) s := by
      simpa using (hasDerivAt_id s).const_cpow (Or.inl hnC)
    rw [hd.deriv, mul_div_cancel_left₀ _ hpow_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg n)]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      logDeriv (fun z : ℂ => z + (j : ℂ)) s = (s + (j : ℂ))⁻¹ := by
    intro j _
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun z : ℂ => z + (j : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).add_const (j : ℂ)
    rw [hd.deriv, one_div]
  rw [hpow_ld, Finset.sum_congr rfl hterm]
  rfl

private lemma tendstoLocallyUniformlyOn_psiSeq :
    TendstoLocallyUniformlyOn psiSeq Complex.digamma atTop halfPlane := by
  have hF := tendstoLocallyUniformlyOn_GammaSeq
  have hF_diff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun s => Complex.GammaSeq s n) halfPlane := by
    filter_upwards [eventually_ne_atTop 0] with n hn using differentiableOn_GammaSeq hn
  have hF' : TendstoLocallyUniformlyOn (fun n s => deriv (fun z => Complex.GammaSeq z n) s)
      (deriv Complex.Gamma) atTop halfPlane :=
    hF.deriv hF_diff isOpen_halfPlane
  have hG_diff : DifferentiableOn ℂ Complex.Gamma halfPlane :=
    hF.differentiableOn hF_diff isOpen_halfPlane
  have hG'_cont : ContinuousOn (deriv Complex.Gamma) halfPlane :=
    hF'.continuousOn (Filter.Eventually.frequently (by
      filter_upwards [hF_diff] with n hn
      exact (hn.deriv isOpen_halfPlane).continuousOn))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_halfPlane] at hF hF' ⊢
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  have hG_contK : ContinuousOn Complex.Gamma K := hG_diff.continuousOn.mono hKU
  have hG'_contK : ContinuousOn (deriv Complex.Gamma) K := hG'_cont.mono hKU
  obtain ⟨s0, hs0K, hs0Min⟩ := hK.exists_isMinOn hKne (continuous_norm.comp_continuousOn hG_contK)
  obtain ⟨s1, hs1K, hs1Max⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hG'_contK)
  set δ := ‖Complex.Gamma s0‖
  have hδ : 0 < δ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (hKU hs0K))
  set M := max ‖deriv Complex.Gamma s1‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hFK := hF K hKU hK
  have hF'K := hF' K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hFK hF'K ⊢
  intro ε hε
  have h1 := hFK (min (δ / 2) (ε * δ ^ 2 / (4 * M))) (lt_min (by positivity) (by positivity))
  have h2 := hF'K (ε * δ / 4) (by positivity)
  filter_upwards [h1, h2, eventually_ne_atTop 0] with n hn1 hn2 hn0 s hsK
  rw [dist_eq_norm, ← logDeriv_GammaSeq hn0 (hKU hsK), Complex.digamma_def,
    logDeriv_apply, logDeriv_apply]
  have hGs_ge : δ ≤ ‖Complex.Gamma s‖ := hs0Min hsK
  have hGs'_le : ‖deriv Complex.Gamma s‖ ≤ M := le_trans (hs1Max hsK) (le_max_left _ _)
  have hdiff_F : ‖Complex.Gamma s - Complex.GammaSeq s n‖ < min (δ / 2) (ε * δ ^ 2 / (4 * M)) := by
    simpa [dist_eq_norm] using hn1 s hsK
  have hdiff_F' : ‖deriv Complex.Gamma s - deriv (fun z => Complex.GammaSeq z n) s‖ < ε * δ / 4 := by
    simpa [dist_eq_norm] using hn2 s hsK
  have hF_ge : δ / 2 ≤ ‖Complex.GammaSeq s n‖ := by
    have htri := norm_sub_norm_le (Complex.Gamma s) (Complex.GammaSeq s n)
    have hlt1 : ‖Complex.Gamma s - Complex.GammaSeq s n‖ < δ / 2 :=
      lt_of_lt_of_le hdiff_F (min_le_left _ _)
    linarith
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (hKU hsK)
  have hFn_ne : Complex.GammaSeq s n ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsub_frac : deriv Complex.Gamma s / Complex.Gamma s -
      deriv (fun z => Complex.GammaSeq z n) s / Complex.GammaSeq s n =
      ((deriv Complex.Gamma s - deriv (fun z => Complex.GammaSeq z n) s) * Complex.Gamma s +
        deriv Complex.Gamma s * (Complex.GammaSeq s n - Complex.Gamma s)) /
      (Complex.Gamma s * Complex.GammaSeq s n) := by
    field_simp [hGs_ne, hFn_ne]
    ring
  rw [hsub_frac, norm_div, norm_mul]
  have hnum_le : ‖(deriv Complex.Gamma s - deriv (fun z => Complex.GammaSeq z n) s) * Complex.Gamma s +
      deriv Complex.Gamma s * (Complex.GammaSeq s n - Complex.Gamma s)‖ ≤
      ‖deriv Complex.Gamma s - deriv (fun z => Complex.GammaSeq z n) s‖ * ‖Complex.Gamma s‖ +
      ‖deriv Complex.Gamma s‖ * ‖Complex.Gamma s - Complex.GammaSeq s n‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_sub_rev (Complex.GammaSeq s n) (Complex.Gamma s)]
  have hden_pos : 0 < ‖Complex.Gamma s‖ * ‖Complex.GammaSeq s n‖ := by
    exact mul_pos (lt_of_lt_of_le hδ hGs_ge) (by linarith)
  have hbound1 : ‖deriv Complex.Gamma s - deriv (fun z => Complex.GammaSeq z n) s‖ * ‖Complex.Gamma s‖ /
      (‖Complex.Gamma s‖ * ‖Complex.GammaSeq s n‖) < ε / 2 := by
    have hGs_pos : 0 < ‖Complex.Gamma s‖ := lt_of_lt_of_le hδ hGs_ge
    rw [mul_comm _ ‖Complex.Gamma s‖, mul_div_mul_left _ _ hGs_pos.ne',
      div_lt_iff₀ (by linarith : 0 < ‖Complex.GammaSeq s n‖)]
    nlinarith
  have hbound2 : ‖deriv Complex.Gamma s‖ * ‖Complex.Gamma s - Complex.GammaSeq s n‖ /
      (‖Complex.Gamma s‖ * ‖Complex.GammaSeq s n‖) < ε / 2 := by
    rw [div_lt_iff₀ hden_pos]
    have hlt2 : ‖Complex.Gamma s - Complex.GammaSeq s n‖ < ε * δ ^ 2 / (4 * M) :=
      lt_of_lt_of_le hdiff_F (min_le_right _ _)
    have hprod_ge : δ * (δ / 2) ≤ ‖Complex.Gamma s‖ * ‖Complex.GammaSeq s n‖ :=
      mul_le_mul hGs_ge hF_ge (by positivity) (by linarith)
    have h1' : M * ‖Complex.Gamma s - Complex.GammaSeq s n‖ < M * (ε * δ ^ 2 / (4 * M)) :=
      mul_lt_mul_of_pos_left hlt2 hM
    have h2' : M * (ε * δ ^ 2 / (4 * M)) = (ε / 2) * (δ * (δ / 2)) := by
      field_simp [hM.ne']; ring
    have h3' : ‖deriv Complex.Gamma s‖ * ‖Complex.Gamma s - Complex.GammaSeq s n‖ ≤
        M * ‖Complex.Gamma s - Complex.GammaSeq s n‖ :=
      mul_le_mul_of_nonneg_right hGs'_le (norm_nonneg _)
    nlinarith
  have hsplit_div : (‖deriv Complex.Gamma s - deriv (fun z => Complex.GammaSeq z n) s‖ * ‖Complex.Gamma s‖ +
      ‖deriv Complex.Gamma s‖ * ‖Complex.Gamma s - Complex.GammaSeq s n‖) /
      (‖Complex.Gamma s‖ * ‖Complex.GammaSeq s n‖) < ε := by
    rw [add_div]
    linarith
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hnum_le hden_pos.le) hsplit_div

private lemma differentiableOn_psiSeq (n : ℕ) : DifferentiableOn ℂ (psiSeq n) halfPlane := by
  intro s hs
  unfold psiSeq
  refine (differentiableAt_const _).sub ?_ |>.differentiableWithinAt
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hne : s + (j : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
    have : (0 : ℝ) < s.re := hs
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  exact (differentiableAt_id.add (differentiableAt_const _)).inv hne

private lemma deriv_psiSeq (n : ℕ) {s : ℂ} (hs : s ∈ halfPlane) :
    deriv (psiSeq n) s = ∑ j ∈ Finset.range (n + 1), ((s + (j : ℂ)) ^ 2)⁻¹ := by
  have hd : HasDerivAt (psiSeq n) (∑ j ∈ Finset.range (n + 1), ((s + (j : ℂ)) ^ 2)⁻¹) s := by
    have hsum : HasDerivAt (fun z : ℂ => ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹)
        (∑ j ∈ Finset.range (n + 1), -((s + (j : ℂ)) ^ 2)⁻¹) s := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hne : s + (j : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
        have : (0 : ℝ) < s.re := hs
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have h1 : HasDerivAt (fun z : ℂ => (z + (j : ℂ))⁻¹) (-1 / (s + (j : ℂ)) ^ 2) s :=
        ((hasDerivAt_id s).add_const (j : ℂ)).inv hne
      exact h1.congr_deriv (by rw [neg_div, one_div])
    have h2 : HasDerivAt (psiSeq n) (0 - ∑ j ∈ Finset.range (n + 1), -((s + (j : ℂ)) ^ 2)⁻¹) s :=
      (hasDerivAt_const s (((Real.log (n : ℝ) : ℝ) : ℂ))).sub hsum
    exact h2.congr_deriv (by simp [Finset.sum_neg_distrib])
  exact hd.deriv

private lemma differentiableOn_digamma : DifferentiableOn ℂ Complex.digamma halfPlane :=
  tendstoLocallyUniformlyOn_psiSeq.differentiableOn
    (Eventually.of_forall differentiableOn_psiSeq) isOpen_halfPlane

private lemma continuousOn_deriv_digamma : ContinuousOn (deriv Complex.digamma) halfPlane :=
  (differentiableOn_digamma.deriv isOpen_halfPlane).continuousOn

private lemma tendsto_deriv_digamma {s : ℂ} (hs : s ∈ halfPlane) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), ((s + (j : ℂ)) ^ 2)⁻¹)
      atTop (𝓝 (deriv Complex.digamma s)) := by
  have h := (tendstoLocallyUniformlyOn_psiSeq.deriv
    (Eventually.of_forall differentiableOn_psiSeq) isOpen_halfPlane).tendsto_at hs
  refine h.congr fun n => ?_
  exact deriv_psiSeq n hs

private lemma digamma_conj {s : ℂ} (hs : s ∈ halfPlane) :
    Complex.digamma (star s) = star (Complex.digamma s) := by
  have hs' : star s ∈ halfPlane := by simpa [halfPlane, Complex.star_def] using hs
  have h1 := tendstoLocallyUniformlyOn_psiSeq.tendsto_at hs'
  have h2 := (continuous_star.tendsto (Complex.digamma s)).comp
    (tendstoLocallyUniformlyOn_psiSeq.tendsto_at hs)
  have heq : (fun n => psiSeq n (star s)) = (fun n => star (psiSeq n s)) := by
    ext n
    simp only [psiSeq, Complex.star_def, map_sub, map_sum, map_inv₀, map_add,
      Complex.conj_ofReal, map_natCast]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private noncomputable def psiRe (t : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ))).re

private noncomputable def psiReDeriv (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (deriv Complex.digamma (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ))).im

private lemma halfPlane_quarter (t : ℝ) :
    ((1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ∈ halfPlane := by
  simp [halfPlane]

private lemma hasDerivAt_psiRe (t : ℝ) : HasDerivAt psiRe (psiReDeriv t) t := by
  have hmem := halfPlane_quarter t
  have hdg : HasDerivAt Complex.digamma (deriv Complex.digamma (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)))
      (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) :=
    (differentiableOn_digamma.differentiableAt (isOpen_halfPlane.mem_nhds hmem)).hasDerivAt
  have hlin : HasDerivAt (fun u : ℝ => (1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ))
      (Complex.I / 2) t := by
    have h1 : HasDerivAt (fun u : ℝ => ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).ofReal_comp
    exact ((h1.const_mul Complex.I).const_add (1 / 4 : ℂ)).congr_deriv (by push_cast; ring)
  have hcomp : HasDerivAt (fun u : ℝ => Complex.digamma (1 / 4 + Complex.I * ((u / 2 : ℝ) : ℂ)))
      (deriv Complex.digamma (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I / 2)) t := by
    have h := (hdg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    exact h.congr_deriv (by
      change (Complex.I / 2) • deriv Complex.digamma (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) = _
      rw [smul_eq_mul, mul_comm])
  have hre : HasDerivAt psiRe
      ((deriv Complex.digamma (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ)) * (Complex.I / 2)).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  exact hre.congr_deriv (by
    unfold psiReDeriv
    simp [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring)

private lemma continuous_psiReDeriv : Continuous psiReDeriv := by
  have hlin : Continuous (fun t : ℝ => (1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) := by fun_prop
  have hcomp : Continuous (fun t : ℝ => deriv Complex.digamma (1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ))) :=
    continuousOn_deriv_digamma.comp_continuous hlin halfPlane_quarter
  unfold psiReDeriv
  exact continuous_const.mul (Complex.continuous_im.comp hcomp)

private lemma tendsto_psiReDeriv_partial {t : ℝ} :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1),
      ((j : ℝ) + 1 / 4) * (t / 2) / (((j : ℝ) + 1 / 4) ^ 2 + (t / 2) ^ 2) ^ 2)
      atTop (𝓝 (psiReDeriv t)) := by
  have htend := tendsto_deriv_digamma (halfPlane_quarter t)
  have him : Tendsto
      (fun n : ℕ => -(1 / 2 : ℝ) *
        (∑ j ∈ Finset.range (n + 1), ((1 / 4 + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ)) ^ 2)⁻¹).im)
      atTop (𝓝 (psiReDeriv t)) :=
    ((Complex.continuous_im.tendsto _).comp htend).const_mul (-(1 / 2 : ℝ))
  refine him.congr fun n => ?_
  rw [Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set a : ℝ := (j : ℝ) + 1 / 4
  set b : ℝ := t / 2
  have hz : (1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ) = (a : ℂ) + Complex.I * (b : ℂ) := by
    dsimp [a, b]; push_cast; ring
  rw [hz]
  have hsq : ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2 =
      ((a ^ 2 - b ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a * b : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hsq, Complex.inv_im]
  have hnsq : Complex.normSq (((a ^ 2 - b ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a * b : ℝ) : ℂ)) =
      (a ^ 2 + b ^ 2) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    ring
  rw [hnsq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
  ring

private lemma psiReDeriv_ge_inv_five_t {t : ℝ} (ht : 4 ≤ t) :
    1 / (5 * t) ≤ psiReDeriv t := by
  set b : ℝ := t / 2
  have hb : 2 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  let f : ℝ → ℝ := fun x => x * b / (x ^ 2 + b ^ 2) ^ 2
  have hf_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := fun x hx => by dsimp [f]; positivity
  have hf_anti : ∀ {x y : ℝ}, b ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hbx hxy
    dsimp [f]
    have hden1 : 0 < (x ^ 2 + b ^ 2) ^ 2 := by positivity
    have hden2 : 0 < (y ^ 2 + b ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden2 hden1]
    have hnum : 0 ≤ (y - x) * (x * y * (x ^ 2 + x * y + y ^ 2) + 2 * x * y * b ^ 2 - b ^ 4) := by
      refine mul_nonneg (by linarith) ?_
      have hxy_b : b ^ 2 ≤ x * y := by nlinarith
      have hsum_b : 3 * b ^ 2 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hf_int : ∀ {u v : ℝ}, u ≤ v →
      ∫ x in u..v, f x = b / (2 * (u ^ 2 + b ^ 2)) - b / (2 * (v ^ 2 + b ^ 2)) := by
    intro u v _
    let F : ℝ → ℝ := fun x => -b / (2 * (x ^ 2 + b ^ 2))
    have hF : ∀ x ∈ Set.uIcc u v, HasDerivAt F (f x) x := by
      intro x _
      have hden_ne : (2 * (x ^ 2 + b ^ 2)) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun z : ℝ => 2 * (z ^ 2 + b ^ 2)) (2 * (2 * x)) x := by
        simpa using (((hasDerivAt_pow 2 x).add_const (b ^ 2)).const_mul 2)
      have h2 := (hasDerivAt_const x (-b)).div h1 hden_ne
      refine h2.congr_deriv ?_
      dsimp [f]; field_simp [hden_ne]; ring
    have hcont : ContinuousOn f (Set.uIcc u v) := by
      refine Continuous.continuousOn ?_
      refine (continuous_id.mul continuous_const).div ?_ (fun x => by positivity)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
    dsimp [F]; ring
  set m : ℕ := ⌈b⌉₊
  have hm_ge : b ≤ (m : ℝ) := Nat.le_ceil b
  have hm_le : (m : ℝ) < b + 1 := Nat.ceil_lt_add_one hb_pos.le
  have hpartial : ∀ n : ℕ, m ≤ n →
      b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
        b / (2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2) ≤
      ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) + 1 / 4) := by
    intro n hmn
    have hsub : Finset.Ico m (n + 1) ⊆ Finset.range (n + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have h1 : ∑ j ∈ Finset.Ico m (n + 1), f ((j : ℝ) + 1 / 4) ≤
        ∑ j ∈ Finset.range (n + 1), f ((j : ℝ) + 1 / 4) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hf_nn _ (by positivity)
    have h2 : ∑ j ∈ Finset.Ico m (n + 1), ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x ≤
        ∑ j ∈ Finset.Ico m (n + 1), f ((j : ℝ) + 1 / 4) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : b ≤ (j : ℝ) + 1 / 4 := by
        have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        linarith
      have hcont : Continuous f :=
        (continuous_id.mul continuous_const).div (by fun_prop) (fun x => by positivity)
      calc ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x
          ≤ ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f ((j : ℝ) + 1 / 4) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hcont.intervalIntegrable _ _) intervalIntegrable_const fun x hx => ?_
            exact hf_anti hjm hx.1
        _ = f ((j : ℝ) + 1 / 4) := by simp; ring
    have htele : ∑ j ∈ Finset.Ico m (n + 1), ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x =
        b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
        b / (2 * ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) := by
      have hterm : ∀ j ∈ Finset.Ico m (n + 1),
          ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), f x =
          b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
          b / (2 * ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) := by
        intro j _
        rw [hf_int (by linarith)]
        congr 3; push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      have htel := Finset.sum_Ico_sub (f := fun j : ℕ => b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2)))
        (by omega : m ≤ n + 1)
      have hneg : ∀ j : ℕ, b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
            b / (2 * ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) =
          -(b / (2 * ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
            b / (2 * (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2))) := fun _ => by ring
      simp_rw [hneg, Finset.sum_neg_distrib, htel]
      ring
    have heq2 : 2 * ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) =
        2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2 := by ring
    rw [heq2] at htele
    linarith
  have htend_rhs : Tendsto (fun n : ℕ =>
      b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) -
        b / (2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2))
      atTop (𝓝 (b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)))) := by
    have hden_top : Tendsto (fun n : ℕ => 2 * (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + 2 * b ^ 2)
        atTop atTop := by
      refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast; nlinarith
    have h0 := tendsto_const_nhds.div_atTop hden_top (a := b)
    simpa using tendsto_const_nhds.sub h0
  have hlim : b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) ≤ psiReDeriv t := by
    refine le_of_tendsto_of_tendsto htend_rhs tendsto_psiReDeriv_partial ?_
    filter_upwards [eventually_ge_atTop m] with n hn using hpartial n hn
  have hm_bound : (m : ℝ) + 1 / 4 ≤ 2 * b := by linarith
  have hden_le : 2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2) ≤ 10 * b ^ 2 := by
    have : ((m : ℝ) + 1 / 4) ^ 2 ≤ (2 * b) ^ 2 := by nlinarith
    nlinarith
  have hfrac : 1 / (5 * t) ≤ b / (2 * (((m : ℝ) + 1 / 4) ^ 2 + b ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [b] at hden_le ⊢
    nlinarith
  linarith

private lemma psiRe_approx {t : ℝ} (ht : 4 ≤ t) :
    |psiRe t - Real.log (t / 2)| ≤ 4 / t := by
  set b : ℝ := t / 2
  have hb : 2 ≤ b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  let g : ℝ → ℝ := fun x => x / (x ^ 2 + b ^ 2)
  have hg_cont : Continuous g :=
    continuous_id.div (by fun_prop) (fun x => by positivity)
  have hg_bounds : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x ∧ g x ≤ 1 / (2 * b) := by
    intro x hx
    dsimp [g]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x - b)]
  have hg_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ b → g x ≤ g y := by
    intro x y hx hxy hyb
    dsimp [g]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy_b : x * y ≤ b ^ 2 := by nlinarith
    nlinarith
  have hg_anti : ∀ {x y : ℝ}, b ≤ x → x ≤ y → g y ≤ g x := by
    intro x y hbx hxy
    dsimp [g]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy_b : b ^ 2 ≤ x * y := by nlinarith
    nlinarith
  have hg_int : ∀ {u v : ℝ},
      ∫ x in u..v, g x = (1 / 2) * Real.log (v ^ 2 + b ^ 2) - (1 / 2) * Real.log (u ^ 2 + b ^ 2) := by
    intro u v
    let G : ℝ → ℝ := fun x => (1 / 2) * Real.log (x ^ 2 + b ^ 2)
    have hG : ∀ x ∈ Set.uIcc u v, HasDerivAt G (g x) x := by
      intro x _
      have hpos : x ^ 2 + b ^ 2 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + b ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
      have h2 := (h1.log hpos).const_mul (1 / 2 : ℝ)
      refine h2.congr_deriv ?_
      dsimp [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hg_cont.intervalIntegrable u v)]
  -- Compare finite sum of g(j + 1/4) with ∫_{1/4}^{n + 5/4} g
  set m : ℕ := ⌊b - 1 / 4⌋₊
  have hm_le : (m : ℝ) + 1 / 4 ≤ b := by
    have := Nat.floor_le (show 0 ≤ b - 1 / 4 by linarith)
    linarith
  have hm_lt : b < (m : ℝ) + 5 / 4 := by
    have := Nat.lt_floor_add_one (b - 1 / 4)
    linarith
  let E : ℕ → ℝ := fun j => g ((j : ℝ) + 1 / 4) - ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x
  have hE_sum : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), E j =
        (∑ j ∈ Finset.range (n + 1), g ((j : ℝ) + 1 / 4)) -
        ((1 / 2) * Real.log ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
          (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2)) := by
    intro n
    dsimp [E]
    rw [Finset.sum_sub_distrib]
    congr 1
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x =
        (1 / 2) * Real.log ((((j + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
        (1 / 2) * Real.log (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2) := by
      intro j _
      rw [hg_int]
      congr 3; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j : ℕ =>
      (1 / 2) * Real.log (((j : ℝ) + 1 / 4) ^ 2 + b ^ 2))]
    simp
  have hE_bound : ∀ n : ℕ, m + 1 ≤ n → |∑ j ∈ Finset.range (n + 1), E j| ≤ 3 / (2 * b) := by
    intro n hmn
    have hsplit1 : ∑ j ∈ Finset.range (n + 1), E j =
        (∑ j ∈ Finset.range m, E j) + E m + ∑ j ∈ Finset.Ico (m + 1) (n + 1), E j := by
      have h1 := Finset.sum_range_add_sum_Ico E (show m + 1 ≤ n + 1 by omega)
      rw [Finset.sum_range_succ] at h1
      linarith
    -- Part 1: j < m
    have hpart1_lo : g (1 / 4) - g ((m : ℝ) + 1 / 4) ≤ ∑ j ∈ Finset.range m, E j := by
      calc g (1 / 4) - g ((m : ℝ) + 1 / 4)
          = ∑ j ∈ Finset.range m, (g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4))) := by
            have htel := Finset.sum_range_sub (fun j : ℕ => g ((j : ℝ) + 1 / 4)) m
            have hneg : ∀ j : ℕ, g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) =
                -(g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) - g ((j : ℝ) + 1 / 4)) := fun _ => by ring
            simp_rw [hneg, Finset.sum_neg_distrib, htel]
            simp only [Nat.cast_zero, zero_add]
            ring
        _ ≤ ∑ j ∈ Finset.range m, E j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
            have hj_le_b : (j : ℝ) + 5 / 4 ≤ b := by
              have : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
              push_cast at this; linarith
            have hint_le : ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x ≤
                g (((j + 1 : ℕ) : ℝ) + 1 / 4) := by
              have heq : ((j + 1 : ℕ) : ℝ) + 1 / 4 = (j : ℝ) + 5 / 4 := by push_cast; ring
              rw [heq]
              calc ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x
                  ≤ ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 5 / 4) :=
                    intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
                      intervalIntegrable_const fun x hx =>
                        hg_mono (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]) hx.2 hj_le_b
                _ = g ((j : ℝ) + 5 / 4) := by simp; ring
            dsimp [E]; linarith
    have hpart1_hi : ∑ j ∈ Finset.range m, E j ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
      have hj_le_b : (j : ℝ) + 5 / 4 ≤ b := by
        have : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
        push_cast at this; linarith
      have hint_ge : g ((j : ℝ) + 1 / 4) ≤ ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x := by
        calc g ((j : ℝ) + 1 / 4)
            = ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 1 / 4) := by simp; ring
          _ ≤ ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hg_cont.intervalIntegrable _ _) fun x hx =>
                hg_mono (by positivity) hx.1 (hx.2.trans hj_le_b)
      dsimp [E]; linarith
    have habs1 : |∑ j ∈ Finset.range m, E j| ≤ 1 / (2 * b) := by
      rw [abs_le]
      have h1 := hg_bounds (1 / 4) (by norm_num)
      have h2 := hg_bounds ((m : ℝ) + 1 / 4) (by positivity)
      exact ⟨by linarith, by linarith⟩
    -- Part 2: j = m
    have habs2 : |E m| ≤ 1 / (2 * b) := by
      have hgm := hg_bounds ((m : ℝ) + 1 / 4) (by positivity)
      have hint_lo : 0 ≤ ∫ x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), g x :=
        intervalIntegral.integral_nonneg (by linarith) fun x hx =>
          (hg_bounds x (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m])).1
      have hint_hi : ∫ x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), g x ≤ 1 / (2 * b) := by
        calc ∫ x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), g x
            ≤ ∫ _x in ((m : ℝ) + 1 / 4)..((m : ℝ) + 5 / 4), (1 / (2 * b)) :=
              intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx =>
                  (hg_bounds x (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m])).2
          _ = 1 / (2 * b) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      dsimp [E]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    -- Part 3: m + 1 ≤ j ≤ n
    have hpart3_lo : 0 ≤ ∑ j ∈ Finset.Ico (m + 1) (n + 1), E j := by
      refine Finset.sum_nonneg fun j hj => ?_
      have hjb : b ≤ (j : ℝ) + 1 / 4 := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        push_cast at this; linarith
      have hint_le : ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x ≤ g ((j : ℝ) + 1 / 4) := by
        calc ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x
            ≤ ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 1 / 4) :=
              intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx => hg_anti hjb hx.1
          _ = g ((j : ℝ) + 1 / 4) := by simp; ring
      dsimp [E]; linarith
    have hpart3_hi : ∑ j ∈ Finset.Ico (m + 1) (n + 1), E j ≤
        g (((m + 1 : ℕ) : ℝ) + 1 / 4) - g (((n + 1 : ℕ) : ℝ) + 1 / 4) := by
      calc ∑ j ∈ Finset.Ico (m + 1) (n + 1), E j
          ≤ ∑ j ∈ Finset.Ico (m + 1) (n + 1), (g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4))) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjb : b ≤ (j : ℝ) + 1 / 4 := by
              have : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
              push_cast at this; linarith
            have hint_ge : g (((j + 1 : ℕ) : ℝ) + 1 / 4) ≤
                ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x := by
              have heq : ((j + 1 : ℕ) : ℝ) + 1 / 4 = (j : ℝ) + 5 / 4 := by push_cast; ring
              rw [heq]
              calc g ((j : ℝ) + 5 / 4)
                  = ∫ _x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g ((j : ℝ) + 5 / 4) := by simp; ring
                _ ≤ ∫ x in ((j : ℝ) + 1 / 4)..((j : ℝ) + 5 / 4), g x :=
                  intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                    (hg_cont.intervalIntegrable _ _) fun x hx => hg_anti (hjb.trans hx.1) hx.2
            dsimp [E]; linarith
        _ = g (((m + 1 : ℕ) : ℝ) + 1 / 4) - g (((n + 1 : ℕ) : ℝ) + 1 / 4) := by
            have htel := Finset.sum_Ico_sub (f := fun j : ℕ => g ((j : ℝ) + 1 / 4))
              (show m + 1 ≤ n + 1 by omega)
            have hneg : ∀ j : ℕ, g ((j : ℝ) + 1 / 4) - g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) =
                -(g ((((j + 1 : ℕ) : ℝ) + 1 / 4)) - g ((j : ℝ) + 1 / 4)) := fun _ => by ring
            simp_rw [hneg, Finset.sum_neg_distrib, htel]; ring
    have habs3 : |∑ j ∈ Finset.Ico (m + 1) (n + 1), E j| ≤ 1 / (2 * b) := by
      rw [abs_le]
      have h1 := hg_bounds (((m + 1 : ℕ) : ℝ) + 1 / 4) (by positivity)
      have h2 := hg_bounds (((n + 1 : ℕ) : ℝ) + 1 / 4) (by positivity)
      exact ⟨by linarith, by linarith⟩
    rw [hsplit1]
    have htri : |(∑ j ∈ Finset.range m, E j) + E m + ∑ j ∈ Finset.Ico (m + 1) (n + 1), E j| ≤
        |∑ j ∈ Finset.range m, E j| + |E m| + |∑ j ∈ Finset.Ico (m + 1) (n + 1), E j| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith [show 1 / (2 * b) + 1 / (2 * b) + 1 / (2 * b) = 3 / (2 * b) by ring]
  -- Now take n → ∞ using psiSeq n (1/4 + I*b) → digamma (1/4 + I*b)
  have htend_psi : Tendsto (fun n : ℕ => Real.log (n : ℝ) - ∑ j ∈ Finset.range (n + 1), g ((j : ℝ) + 1 / 4))
      atTop (𝓝 (psiRe t)) := by
    have h := (Complex.continuous_re.tendsto _).comp
      (tendstoLocallyUniformlyOn_psiSeq.tendsto_at (halfPlane_quarter t))
    refine h.congr fun n => ?_
    dsimp [Function.comp_def, psiSeq, g]
    rw [Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.inv_re]
    have hre : ((1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ)).re = (j : ℝ) + 1 / 4 := by
      simp; ring
    have him : ((1 / 4 : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) + (j : ℂ)).im = b := by
      simp [b]
    rw [Complex.normSq_apply, hre, him, sq, sq]
  have htend_int : Tendsto (fun n : ℕ =>
      Real.log (n : ℝ) - ((1 / 2) * Real.log ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
        (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2)))
      atTop (𝓝 ((1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2))) := by
    have hratio : Tendsto (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 / (n : ℝ) ^ 2 + b ^ 2 / (n : ℝ) ^ 2)
        atTop (𝓝 (1 + 0)) := by
      have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1 / 4) / (n : ℝ)) atTop (𝓝 1) := by
        have hlin : Tendsto (fun n : ℕ => (1 : ℝ) + (5 / 4 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at hlin
        refine hlin.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hnR]; ring
      have h1sq : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) + 1 / 4) / (n : ℝ)) ^ 2) atTop (𝓝 (1 ^ 2)) :=
        h1.pow 2
      simp only [one_pow, div_pow] at h1sq
      have h2 : Tendsto (fun n : ℕ => b ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      exact h1sq.add h2
    rw [add_zero] at hratio
    have hlog0 : Tendsto (fun n : ℕ =>
        -(1 / 2 : ℝ) * Real.log (((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) / (n : ℝ) ^ 2) +
          (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2))
        atTop (𝓝 ((1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2))) := by
      have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (-(1 / 2 : ℝ))
      have h' := h.add (tendsto_const_nhds (x := (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2)))
      rw [Real.log_one, mul_zero, zero_add] at h'
      refine h'.congr fun n => ?_
      dsimp [Function.comp_def]
      rw [← add_div]
    refine hlog0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    ring
  have hlim_diff : |psiRe t - (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2)| ≤ 3 / (2 * b) := by
    have hdiff := (htend_psi.sub htend_int).abs
    refine le_of_tendsto hdiff ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    have heq : (Real.log (n : ℝ) - ∑ j ∈ Finset.range (n + 1), g ((j : ℝ) + 1 / 4)) -
        (Real.log (n : ℝ) - ((1 / 2) * Real.log ((((n + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + b ^ 2) -
          (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2))) =
        -(∑ j ∈ Finset.range (n + 1), E j) := by
      rw [hE_sum n]; ring
    rw [heq, abs_neg]
    exact hE_bound n hn
  have hlog_shift : |(1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2) - Real.log b| ≤ 1 / (2 * b) := by
    have heq : (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2) - Real.log b =
        (1 / 2) * Real.log (1 + 1 / (16 * b ^ 2)) := by
      have hfac : (1 / 4 : ℝ) ^ 2 + b ^ 2 = b ^ 2 * (1 + 1 / (16 * b ^ 2)) := by
        field_simp [hb_pos.ne']; ring
      rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      ring
    rw [heq, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (16 * b ^ 2) by positivity])))]
    have hlog_le : Real.log (1 + 1 / (16 * b ^ 2)) ≤ 1 / (16 * b ^ 2) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (16 * b ^ 2) by positivity)
      linarith
    have h1 : (1 / 2) * (1 / (16 * b ^ 2)) ≤ 1 / (2 * b) := by
      rw [show (1 / 2 : ℝ) * (1 / (16 * b ^ 2)) = 1 / (32 * b ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have htri : |psiRe t - Real.log b| ≤
      |psiRe t - (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2)| +
      |(1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2) - Real.log b| := by
    have heq : (psiRe t - (1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
        ((1 / 2) * Real.log ((1 / 4 : ℝ) ^ 2 + b ^ 2) - Real.log b) = psiRe t - Real.log b := by ring
    rw [← heq]
    exact abs_add_le _ _
  have h2b : 3 / (2 * b) + 1 / (2 * b) = 4 / t := by
    dsimp [b]; field_simp [hb_pos.ne']; ring
  linarith

/- ### Section 4: First-Derivative Van der Corput and Oscillatory Bounds -/

private lemma norm_integral_cexp_linear_le {a b ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))‖ ≤ 2 / |ω| := by
  let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))
  have hIω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * ((ω * u : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
      have hmul : HasDerivAt (fun u : ℝ => ((ω * u : ℝ) : ℂ)) (ω : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).ofReal_comp
      exact hmul.const_mul Complex.I
    have h2 := h1.cexp.div_const (Complex.I * (ω : ℂ))
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hIω]
  have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable a b)]
  dsimp [F]
  rw [← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  have hnorm1 : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
    intro r
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp
  calc ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ)) - Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖
      ≤ ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ))‖ +
        ‖Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm1, hnorm1]; norm_num

private lemma van_der_corput_first_deriv {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    {u : ℝ → ℂ} {φ φ' : ℝ → ℝ}
    (hu_norm : ∀ t ∈ Set.uIcc a b, ‖u t‖ = 1)
    (hu_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt u (Complex.I * (φ t : ℂ) * u t) t)
    (hφ_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (Set.uIcc a b))
    (hφ'_nn : ∀ t ∈ Set.uIcc a b, 0 ≤ φ' t)
    (hφ_lo : lam ≤ φ a) :
    ‖∫ t in a..b, u t‖ ≤ 2 / lam := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hφ_mono : MonotoneOn φ (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => (hφ_deriv t (huIcc ▸ ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (hφ_deriv t (huIcc ▸ interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hφ_deriv t (huIcc ▸ interior_subset ht)).deriv]
      exact hφ'_nn t (huIcc ▸ interior_subset ht)
  have hφ_ge : ∀ t ∈ Set.uIcc a b, lam ≤ φ t := fun t ht =>
    hφ_lo.trans (hφ_mono (Set.left_mem_Icc.mpr hab) (huIcc ▸ ht) (huIcc ▸ ht).1)
  have hφ_pos : ∀ t ∈ Set.uIcc a b, 0 < φ t := fun t ht => lt_of_lt_of_le hlam (hφ_ge t ht)
  have hu_cont : ContinuousOn u (Set.uIcc a b) :=
    fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.uIcc a b) :=
    fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
  let F : ℝ → ℂ := fun t => u t / (Complex.I * (φ t : ℂ))
  let R : ℝ → ℂ := fun t => Complex.I * ((φ' t / φ t ^ 2 : ℝ) : ℂ) * u t
  have hF_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (u t + R t) t := by
    intro t ht
    have hφne : (φ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ_pos t ht).ne'
    have hIφne : Complex.I * (φ t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hφne
    have hden : HasDerivAt (fun x : ℝ => Complex.I * (φ x : ℂ)) (Complex.I * (φ' t : ℂ)) t :=
      (hφ_deriv t ht).ofReal_comp.const_mul Complex.I
    have hq := (hu_deriv t ht).div hden hIφne
    refine hq.congr_deriv ?_
    dsimp [R]
    push_cast
    field_simp [hIφne, hφne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hR_cont : ContinuousOn R (Set.uIcc a b) := by
    refine ContinuousOn.mul ?_ hu_cont
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact hφ'_cont.div (hφ_cont.pow 2) fun t ht => (sq_pos_of_pos (hφ_pos t ht)).ne'
  have hF'_int : IntervalIntegrable (fun t => u t + R t) volume a b :=
    (hu_cont.add hR_cont).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  rw [intervalIntegral.integral_add hu_cont.intervalIntegrable hR_cont.intervalIntegrable] at hFTC
  have hu_eq : (∫ t in a..b, u t) = (F b - F a) - ∫ t in a..b, R t := by
    exact eq_sub_of_add_eq hFTC
  rw [hu_eq]
  have hFb : ‖F b‖ = 1 / φ b := by
    dsimp [F]
    rw [norm_div, hu_norm b (Set.right_mem_uIcc), norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hφ_pos b Set.right_mem_uIcc)]
  have hFa : ‖F a‖ = 1 / φ a := by
    dsimp [F]
    rw [norm_div, hu_norm a (Set.left_mem_uIcc), norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hφ_pos a Set.left_mem_uIcc)]
  have hR_bound : ‖∫ t in a..b, R t‖ ≤ 1 / φ a - 1 / φ b := by
    have hnorm_R : ∀ t ∈ Set.uIcc a b, ‖R t‖ = φ' t / φ t ^ 2 := by
      intro t ht
      dsimp [R]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        hu_norm t ht, mul_one, abs_of_nonneg (div_nonneg (hφ'_nn t ht) (sq_nonneg _))]
    have h1 : ‖∫ t in a..b, R t‖ ≤ ∫ t in a..b, ‖R t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : ∫ t in a..b, ‖R t‖ = ∫ t in a..b, φ' t / φ t ^ 2 :=
      intervalIntegral.integral_congr hnorm_R
    have h3 : ∫ t in a..b, φ' t / φ t ^ 2 = (-(φ b)⁻¹) - (-(φ a)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(φ t)⁻¹) ?_ ?_
      · intro t ht
        have hinv := (hφ_deriv t ht).inv (hφ_pos t ht).ne'
        exact hinv.neg.congr_deriv (by ring)
      · exact (hφ'_cont.div (hφ_cont.pow 2) fun t ht => (sq_pos_of_pos (hφ_pos t ht)).ne').intervalIntegrable
    rw [h2, h3] at h1
    linarith [show (-(φ b)⁻¹) - (-(φ a)⁻¹) = 1 / φ a - 1 / φ b by simp [one_div]; ring]
  calc ‖(F b - F a) - ∫ t in a..b, R t‖
      ≤ ‖F b - F a‖ + ‖∫ t in a..b, R t‖ := norm_sub_le _ _
    _ ≤ (‖F b‖ + ‖F a‖) + (1 / φ a - 1 / φ b) := add_le_add (norm_sub_le _ _) hR_bound
    _ = 2 / φ a := by rw [hFb, hFa]; ring
    _ ≤ 2 / lam := div_le_div_of_nonneg_left (by norm_num) hlam hφ_lo

private noncomputable def oscPhase (k : ℕ) (t : ℝ) : ℝ :=
  2 * psiRe t - 2 * Real.log Real.pi - Real.log (k : ℝ)

private noncomputable def oscUnit (k : ℕ) (t : ℝ) : ℂ :=
  star (chi2 t) * Complex.exp (-Complex.I * ((Real.log (k : ℝ) * t : ℝ) : ℂ))

private lemma norm_oscUnit (k : ℕ) (t : ℝ) : ‖oscUnit k t‖ = 1 := by
  unfold oscUnit
  rw [norm_mul, norm_star, norm_chi2, one_mul, Complex.norm_exp]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, neg_zero, Real.exp_zero]

private lemma hasDerivAt_oscUnit {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (oscUnit k) (Complex.I * (oscPhase k t : ℂ) * oscUnit k t) t := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Express oscUnit k t explicitly in terms of exp and Gamma
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let sPlus : ℝ → ℂ := fun u => (1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ)
  let sMinus : ℝ → ℂ := fun u => (1 / 4 : ℂ) - Complex.I * ((u / 2 : ℝ) : ℂ)
  have hosc_eq : oscUnit k = fun u : ℝ =>
      Complex.exp (-Complex.I * (((2 * Real.log Real.pi + Real.log (k : ℝ)) * u : ℝ) : ℂ)) *
        (Complex.Gamma (sPlus u) / Complex.Gamma (sMinus u)) ^ 2 := by
    ext u
    unfold oscUnit
    rw [star_chi2, Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    have harg1 : -((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2 = -(1 / 4 : ℂ) - Complex.I * ((u / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have harg2 : -((1 / 2 : ℂ) - Complex.I * (u : ℂ)) / 2 = -(1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have harg3 : ((1 / 2 : ℂ) + Complex.I * (u : ℂ)) / 2 = sPlus u := by
      dsimp [sPlus]; push_cast; ring
    have harg4 : ((1 / 2 : ℂ) - Complex.I * (u : ℂ)) / 2 = sMinus u := by
      dsimp [sMinus]; push_cast; ring
    rw [harg1, harg2, harg3, harg4, mul_div_mul_comm, mul_pow, ← Complex.cpow_sub _ _ hpi_ne]
    have hexp_pi : ((Real.pi : ℂ) ^ (-(1 / 4 : ℂ) - Complex.I * ((u / 2 : ℝ) : ℂ) -
        (-(1 / 4 : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ)))) ^ 2 =
        Complex.exp (-Complex.I * ((2 * Real.log Real.pi * u : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hpi_ne, ← Complex.ofReal_log Real.pi_pos.le,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hexp_pi, mul_right_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hosc_eq]
  have hsP_mem : sPlus t ∈ halfPlane := halfPlane_quarter t
  have hsM_mem : sMinus t ∈ halfPlane := by simp [sMinus, halfPlane]
  have hGP_ne : Complex.Gamma (sPlus t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsP_mem
  have hGM_ne : Complex.Gamma (sMinus t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hsM_mem
  have hGP_diff : HasDerivAt Complex.Gamma (deriv Complex.Gamma (sPlus t)) (sPlus t) :=
    (Complex.differentiableAt_Gamma _ fun m h => by
      have := congrArg Complex.re h
      simp only [sPlus, Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
        Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  have hGM_diff : HasDerivAt Complex.Gamma (deriv Complex.Gamma (sMinus t)) (sMinus t) :=
    (Complex.differentiableAt_Gamma _ fun m h => by
      have := congrArg Complex.re h
      simp only [sMinus, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
        Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt
  have hsP_deriv : HasDerivAt sPlus (Complex.I / 2) t := by
    have h1 : HasDerivAt (fun u : ℝ => ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).ofReal_comp
    exact ((h1.const_mul Complex.I).const_add (1 / 4 : ℂ)).congr_deriv (by push_cast; ring)
  have hsM_deriv : HasDerivAt sMinus (-(Complex.I / 2)) t := by
    have h1 : HasDerivAt (fun u : ℝ => ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).ofReal_comp
    exact ((hasDerivAt_const t (1 / 4 : ℂ)).sub (h1.const_mul Complex.I)).congr_deriv (by push_cast; ring)
  have hGP_comp : HasDerivAt (fun u => Complex.Gamma (sPlus u))
      (Complex.digamma (sPlus t) * Complex.Gamma (sPlus t) * (Complex.I / 2)) t := by
    have h := (hGP_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hsP_deriv
    refine h.congr_deriv ?_
    change (Complex.I / 2) • deriv Complex.Gamma (sPlus t) = _
    rw [smul_eq_mul, Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ hGP_ne, mul_comm]
  have hGM_comp : HasDerivAt (fun u => Complex.Gamma (sMinus u))
      (Complex.digamma (sMinus t) * Complex.Gamma (sMinus t) * (-(Complex.I / 2))) t := by
    have h := (hGM_diff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hsM_deriv
    refine h.congr_deriv ?_
    change (-(Complex.I / 2)) • deriv Complex.Gamma (sMinus t) = _
    rw [smul_eq_mul, Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ hGM_ne, mul_comm]
  have hQ_deriv : HasDerivAt (fun u => (Complex.Gamma (sPlus u) / Complex.Gamma (sMinus u)) ^ 2)
      (2 * (Complex.Gamma (sPlus t) / Complex.Gamma (sMinus t)) ^ 1 *
        ((Complex.digamma (sPlus t) * Complex.Gamma (sPlus t) * (Complex.I / 2) * Complex.Gamma (sMinus t) -
          Complex.Gamma (sPlus t) * (Complex.digamma (sMinus t) * Complex.Gamma (sMinus t) * (-(Complex.I / 2)))) /
          Complex.Gamma (sMinus t) ^ 2)) t :=
    (hGP_comp.div hGM_comp hGM_ne).pow 2
  have hE_deriv' : HasDerivAt
      (fun u : ℝ => Complex.exp (-Complex.I * (((2 * Real.log Real.pi + Real.log (k : ℝ)) * u : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * (((2 * Real.log Real.pi + Real.log (k : ℝ)) * t : ℝ) : ℂ)) *
        (-Complex.I * ((2 * Real.log Real.pi + Real.log (k : ℝ) : ℝ) : ℂ))) t := by
    have h1 : HasDerivAt (fun u : ℝ => (((2 * Real.log Real.pi + Real.log (k : ℝ)) * u : ℝ) : ℂ))
        ((2 * Real.log Real.pi + Real.log (k : ℝ) : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.log Real.pi + Real.log (k : ℝ))).ofReal_comp
    exact (h1.const_mul (-Complex.I)).cexp
  have hmul := hE_deriv'.mul hQ_deriv
  refine hmul.congr_deriv ?_
  have hconj_s : sMinus t = star (sPlus t) := by
    simp [sMinus, sPlus, sub_eq_add_neg]
  have hdig_sum : Complex.digamma (sPlus t) + Complex.digamma (sMinus t) =
      ((2 * psiRe t : ℝ) : ℂ) := by
    rw [hconj_s, digamma_conj hsP_mem, Complex.star_def, Complex.add_conj]
    simp [psiRe, sPlus]
  unfold oscPhase
  have hkey : ((2 * psiRe t : ℝ) : ℂ) = Complex.digamma (sPlus t) + Complex.digamma (sMinus t) :=
    hdig_sum.symm
  have hphase_cast : ((2 * psiRe t - 2 * Real.log Real.pi - Real.log (k : ℝ) : ℝ) : ℂ) =
      (Complex.digamma (sPlus t) + Complex.digamma (sMinus t)) -
        ((2 * Real.log Real.pi + Real.log (k : ℝ) : ℝ) : ℂ) := by
    rw [← hkey]
    push_cast
    ring
  rw [hphase_cast]
  field_simp [hGM_ne]
  ring

private lemma oscPhase_approx {k : ℕ} (_hk : 1 ≤ k) {t : ℝ} (ht : 4 ≤ t) :
    |oscPhase k t - (2 * Real.log (t / (2 * Real.pi)) - Real.log (k : ℝ))| ≤ 8 / t := by
  have ht_pos : 0 < t := by linarith
  have hlog : 2 * Real.log (t / 2) - 2 * Real.log Real.pi = 2 * Real.log (t / (2 * Real.pi)) := by
    rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_ne_zero]
    ring
  have hdiff : oscPhase k t - (2 * Real.log (t / (2 * Real.pi)) - Real.log (k : ℝ)) =
      2 * (psiRe t - Real.log (t / 2)) := by
    unfold oscPhase
    linarith [hlog]
  rw [hdiff, abs_mul, abs_of_pos two_pos]
  have hpsi := psiRe_approx ht
  linarith [show 2 * (4 / t) = 8 / t by ring]

private lemma oscUnit_integral_bound {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {T : ℝ} (hT : 10000 ≤ T) (hnT : 2 * Real.pi * (n : ℝ) ≤ T) :
    let a := max (10000 : ℝ) (2 * Real.pi * (n : ℝ))
    (2 * m ≤ n → ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 8) ∧
    (m + 4 ≤ n → n < 2 * m → ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 12 * (m : ℝ) / ((n - m : ℕ) : ℝ)) ∧
    (n < m + 4 → ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 4200 * Real.sqrt (m : ℝ)) := by
  intro a
  have ha_ge : 10000 ≤ a := le_max_left _ _
  have ha_ge2 : 2 * Real.pi * (n : ℝ) ≤ a := le_max_right _ _
  have haT : a ≤ T := max_le hT hnT
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt (oscPhase (m * n)) (2 * psiReDeriv t) t := by
    intro t
    unfold oscPhase
    exact (((hasDerivAt_psiRe t).const_mul 2).sub_const (2 * Real.log Real.pi)).sub_const
      (Real.log ((m * n : ℕ) : ℝ))
  have hφ'_cont : Continuous (fun t => 2 * psiReDeriv t) := continuous_const.mul continuous_psiReDeriv
  have hφ'_ge : ∀ t : ℝ, 4 ≤ t → 2 / (5 * t) ≤ 2 * psiReDeriv t := fun t ht => by
    have h := psiReDeriv_ge_inv_five_t ht
    linarith [show 2 * (1 / (5 * t)) = 2 / (5 * t) by ring]
  have hφ_a_lb : Real.log ((n : ℝ) / (m : ℝ)) - 8 / a ≤ oscPhase (m * n) a := by
    have h1 := oscPhase_approx hmn1 (show 4 ≤ a by linarith)
    rw [abs_le] at h1
    have hlog_ge : Real.log ((n : ℝ) / (m : ℝ)) ≤ 2 * Real.log (a / (2 * Real.pi)) - Real.log ((m * n : ℕ) : ℝ) := by
      have hna : (n : ℝ) ≤ a / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        linarith
      have hln := Real.log_le_log hn_pos hna
      rw [Nat.cast_mul, Real.log_mul hm_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne']
      linarith
    linarith
  have hvdc : ∀ {c d lam : ℝ}, 4 ≤ c → c ≤ d → 0 < lam → lam ≤ oscPhase (m * n) c →
      ‖∫ t in c..d, oscUnit (m * n) t‖ ≤ 2 / lam := by
    intro c d lam hc4 hcd hlam hlo
    refine van_der_corput_first_deriv hcd hlam
      (fun t _ => norm_oscUnit (m * n) t)
      (fun t _ => hasDerivAt_oscUnit hmn1 t)
      (fun t _ => hφ_deriv t)
      hφ'_cont.continuousOn
      (fun t ht => ?_)
      hlo
    rw [Set.uIcc_of_le hcd] at ht
    have ht4 : 4 ≤ t := hc4.trans ht.1
    have := hφ'_ge t ht4
    have ht_pos : 0 < t := by linarith
    have : 0 ≤ 2 / (5 * t) := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Case A: 2 * m ≤ n
    intro h2m
    have hratio : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast h2m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
      have h1 := Real.log_le_log two_pos hratio
      have h2 := Real.log_two_gt_d9
      linarith
    have h8a : 8 / a ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith : 0 < a)]; linarith
    have hlo : (1 / 4 : ℝ) ≤ oscPhase (m * n) a := by linarith
    have hb := hvdc (by linarith) haT (by norm_num) hlo
    linarith [show (2 : ℝ) / (1 / 4 : ℝ) = 8 by norm_num]
  · -- Case B: m + 4 ≤ n < 2 * m
    intro hge4 hlt2m
    set k : ℕ := n - m
    have hk4 : 4 ≤ k := by omega
    have hkm : k < m := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by
      have : n = m + k := by omega
      exact_mod_cast this
    have hlog_lb : (k : ℝ) / (2 * (m : ℝ)) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
      have h1 : (n : ℝ) / (m : ℝ) = 1 + (k : ℝ) / (m : ℝ) := by
        rw [hn_eq, add_div, div_self hm_pos.ne']
      rw [h1]
      set x : ℝ := (k : ℝ) / (m : ℝ)
      have hx_nn : 0 ≤ x := by positivity
      have hx_le1 : x ≤ 1 := by
        dsimp [x]; rw [div_le_one hm_pos]; exact_mod_cast hkm.le
      have hexp : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
        have h := Real.add_one_le_exp (-(x / (1 + x)))
        have heq : -(x / (1 + x)) + 1 = 1 / (1 + x) := by
          field_simp [show (1 + x) ≠ 0 by linarith]; ring
        linarith
      have hlog := Real.log_le_log (by positivity : 0 < 1 / (1 + x)) hexp
      rw [Real.log_div one_ne_zero (by linarith : 1 + x ≠ 0), Real.log_one, zero_sub,
        Real.log_exp] at hlog
      have h2 : x / 2 ≤ x / (1 + x) := by
        rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + x)]
        nlinarith
      dsimp [x] at h2 ⊢
      linarith [show (k : ℝ) / (m : ℝ) / 2 = (k : ℝ) / (2 * (m : ℝ)) by ring]
    have ha_6m : 6 * (m : ℝ) ≤ a := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
    have h8a : 8 / a ≤ 4 / (3 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith : 0 < a) (by positivity)]
      nlinarith
    have hlo : (k : ℝ) / (6 * (m : ℝ)) ≤ oscPhase (m * n) a := by
      have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hdiff : (k : ℝ) / (6 * (m : ℝ)) ≤ (k : ℝ) / (2 * (m : ℝ)) - 4 / (3 * (m : ℝ)) := by
        rw [show (k : ℝ) / (2 * (m : ℝ)) - 4 / (3 * (m : ℝ)) = (3 * (k : ℝ) - 8) / (6 * (m : ℝ)) by
          field_simp [hm_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hb := hvdc (by linarith) haT (by positivity) hlo
    calc ‖∫ t in a..T, oscUnit (m * n) t‖
        ≤ 2 / ((k : ℝ) / (6 * (m : ℝ))) := hb
      _ = 12 * (m : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']; ring
  · -- Case C: m ≤ n < m + 4
    intro hlt4
    set δ : ℝ := 40 * Real.sqrt a
    have hsqrt_a_ge : 100 ≤ Real.sqrt a := by
      rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]
      exact Real.sqrt_le_sqrt ha_ge
    have hsqrt_a_pos : 0 < Real.sqrt a := by linarith
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_a : δ ≤ a := by
      have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (by linarith)
      dsimp [δ]; nlinarith
    have hu_cont : Continuous (oscUnit (m * n)) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_oscUnit hmn1 u).continuousAt
    have htriv : ∀ {c d : ℝ}, c ≤ d → ‖∫ t in c..d, oscUnit (m * n) t‖ ≤ d - c := by
      intro c d hcd
      calc ‖∫ t in c..d, oscUnit (m * n) t‖
          ≤ ∫ t in c..d, ‖oscUnit (m * n) t‖ := intervalIntegral.norm_integral_le_integral_norm hcd
        _ = ∫ _t in c..d, (1 : ℝ) := intervalIntegral.integral_congr fun t _ => norm_oscUnit (m * n) t
        _ = d - c := by simp
    have hbound_a : ‖∫ t in a..T, oscUnit (m * n) t‖ ≤ 42 * Real.sqrt a := by
      rcases le_or_gt T (a + δ) with hshort | hlong
      · have := htriv haT
        dsimp [δ] at hshort
        linarith
      · have hsplit : (∫ t in a..T, oscUnit (m * n) t) =
            (∫ t in a..(a + δ), oscUnit (m * n) t) + (∫ t in (a + δ)..T, oscUnit (m * n) t) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hu_cont.intervalIntegrable _ _) (hu_cont.intervalIntegrable _ _)).symm
        have hpart1 : ‖∫ t in a..(a + δ), oscUnit (m * n) t‖ ≤ 40 * Real.sqrt a := by
          have := htriv (show a ≤ a + δ by linarith)
          dsimp [δ] at this ⊢; linarith
        -- Lower bound oscPhase at a + δ
        have hinc : 8 / Real.sqrt a ≤ oscPhase (m * n) (a + δ) - oscPhase (m * n) a := by
          have hftc : oscPhase (m * n) (a + δ) - oscPhase (m * n) a =
              ∫ t in a..(a + δ), 2 * psiReDeriv t :=
            (intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ => hφ_deriv t) (hφ'_cont.intervalIntegrable a (a + δ))).symm
          rw [hftc]
          have hlb : ∀ t ∈ Set.Icc a (a + δ), 1 / (5 * a) ≤ 2 * psiReDeriv t := by
            intro t ht
            have ht4 : 4 ≤ t := by linarith [ht.1]
            have ht_le : t ≤ 2 * a := by linarith [ht.2]
            have h1 := hφ'_ge t ht4
            have h2 : 1 / (5 * a) ≤ 2 / (5 * t) := by
              rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
            linarith
          calc 8 / Real.sqrt a
              = (a + δ - a) * (1 / (5 * a)) := by
                have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
                dsimp [δ]
                rw [add_sub_cancel_left]
                field_simp [hsqrt_a_pos.ne', (show a ≠ 0 by linarith)]
                nlinarith
            _ = ∫ _t in a..(a + δ), (1 / (5 * a)) := by simp; ring
            _ ≤ ∫ t in a..(a + δ), 2 * psiReDeriv t :=
                intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                  (hφ'_cont.intervalIntegrable a (a + δ)) hlb
        have hφ_a_neg : -(1 / Real.sqrt a) ≤ oscPhase (m * n) a := by
          have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) :=
            Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hmn))
          have h8a : 8 / a ≤ 1 / Real.sqrt a := by
            rw [div_le_div_iff₀ (by linarith) hsqrt_a_pos]
            have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (by linarith)
            nlinarith
          linarith
        have hlo : 1 / Real.sqrt a ≤ oscPhase (m * n) (a + δ) := by
          have hpos : (0 : ℝ) < 1 / Real.sqrt a := by positivity
          have heq : 8 / Real.sqrt a - 1 / Real.sqrt a = 7 * (1 / Real.sqrt a) := by ring
          linarith
        have hpart2 : ‖∫ t in (a + δ)..T, oscUnit (m * n) t‖ ≤ 2 * Real.sqrt a := by
          have hb := hvdc (by linarith) hlong.le (by positivity) hlo
          simpa [div_div_eq_mul_div] using hb
        rw [hsplit]
        exact (norm_add_le _ _).trans (by linarith)
    have hsqrt_le : Real.sqrt a ≤ 100 * Real.sqrt (m : ℝ) := by
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have ha_le_m : a ≤ 10000 * (m : ℝ) := by
        dsimp [a]
        apply max_le
        · nlinarith
        · have hn_le : (n : ℝ) ≤ 5 * (m : ℝ) := by
            have : n ≤ 5 * m := by omega
            exact_mod_cast this
          have hpi_lt : Real.pi < 4 := Real.pi_lt_four
          nlinarith
      calc Real.sqrt a ≤ Real.sqrt (10000 * (m : ℝ)) := Real.sqrt_le_sqrt ha_le_m
        _ = Real.sqrt 10000 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) (m : ℝ)
        _ = 100 * Real.sqrt (m : ℝ) := by norm_num
    linarith

/- ### Section 5: Total Off-Diagonal and Cross-Term Bounds and Final Assembly -/

private lemma offDiag_sum_bound {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    let N := ⌊T / (2 * Real.pi)⌋₊
    |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if m ≠ n then
        ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
          (dirTerm m t * star (dirTerm n t)).re
      else 0| ≤
      200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  intro N
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.floor_eq_zero.mp h0
    have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr hT
    linarith)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- Symmetry: bound by 2 * ∑_{1 ≤ m < n ≤ N} |∫|
  have hsym : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| =
      |∫ t in (max (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (m : ℝ)))..T,
        (dirTerm n t * star (dirTerm m t)).re| := by
    intro m n _ _
    rw [max_comm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hconj : (dirTerm m t * star (dirTerm n t)).re =
        (star (dirTerm m t * star (dirTerm n t))).re := by
      simp
    rw [hconj, star_mul', star_star, mul_comm]
  have htri : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if m ≠ n then
        ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
          (dirTerm m t * star (dirTerm n t)).re
      else 0| ≤
      2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m < n then
          |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re|
        else 0 := by
    have h1 : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _)
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| =
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if n < m then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · simp [hlt, hlt.ne, hlt.not_gt]
      · simp
      · simp [hgt, hgt.ne', hgt.not_gt]
    have hswap : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if n < m then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      by_cases h : m < n
      · simp only [if_pos h]
        exact hsym n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1
      · simp [h]
    linarith
  -- Bound each term m < n
  have hpair : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, m < n →
      |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| ≤
      (if 2 * m ≤ n then 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) else 0) +
      (if n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
    intro m hm n hn hlt
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) - Real.log (m : ℝ) :=
      sub_pos.mpr (Real.log_lt_log hm_pos (by exact_mod_cast hlt))
    have hre_le : |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| ≤
        (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
          (2 / (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
      set a := max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))
      have hC : ∫ t in a..T, (dirTerm m t * star (dirTerm n t)).re =
          (∫ t in a..T, dirTerm m t * star (dirTerm n t)).re := by
        have hcont : Continuous (fun t => dirTerm m t * star (dirTerm n t)) :=
          (continuous_dirTerm hm1).mul (continuous_star.comp (continuous_dirTerm hn1))
        exact Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable a T)
      rw [hC]
      refine (Complex.abs_re_le_norm _).trans ?_
      have heq : (fun t => dirTerm m t * star (dirTerm n t)) =
          fun t => ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) :=
        funext (dirTerm_mul_star hm1 hn1)
      rw [heq, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb := norm_integral_cexp_linear_le (a := a) (b := T) hlog_pos.ne'
      rwa [abs_of_pos hlog_pos] at hb
    refine hre_le.trans ?_
    by_cases h2m : 2 * m ≤ n
    · simp only [if_pos h2m, if_neg (by omega : ¬ n < 2 * m), add_zero]
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hn_pos.ne' hm_pos.ne']
        have h1 : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; exact_mod_cast h2m
        linarith [Real.log_le_log two_pos h1, Real.log_two_gt_d9]
      have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 := by
        rw [div_le_iff₀ hlog_pos]; linarith
      rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]
      calc (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) *
            (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
          ≤ (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) * 4 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by ring
    · have hlt2m : n < 2 * m := by omega
      simp only [if_neg h2m, if_pos hlt2m, zero_add]
      set k : ℕ := n - m
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm : k < m := by omega
      have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by
        have : n = m + k := by omega
        exact_mod_cast this
      have hlog_ge : (k : ℝ) / (2 * (m : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hn_pos.ne' hm_pos.ne', hn_eq, add_div, div_self hm_pos.ne']
        set x : ℝ := (k : ℝ) / (m : ℝ)
        have hx_le1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hm_pos]; exact_mod_cast hkm.le
        have hx_nn : 0 ≤ x := by positivity
        have hexp : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
          have h := Real.add_one_le_exp (-(x / (1 + x)))
          have heq : -(x / (1 + x)) + 1 = 1 / (1 + x) := by
            field_simp [show (1 + x) ≠ 0 by linarith]; ring
          linarith
        have hlog := Real.log_le_log (by positivity : 0 < 1 / (1 + x)) hexp
        rw [Real.log_div one_ne_zero (by linarith : 1 + x ≠ 0), Real.log_one, zero_sub,
          Real.log_exp] at hlog
        have h2 : x / 2 ≤ x / (1 + x) := by
          rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + x)]; nlinarith
        dsimp [x] at h2 ⊢
        linarith [show (k : ℝ) / (m : ℝ) / 2 = (k : ℝ) / (2 * (m : ℝ)) by ring]
      have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 * (m : ℝ) / (k : ℝ) := by
        calc 2 / (Real.log (n : ℝ) - Real.log (m : ℝ))
            ≤ 2 / ((k : ℝ) / (2 * (m : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
          _ = 4 * (m : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']; ring
      have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m * n : ℕ) : ℝ) := by
        rw [Real.le_sqrt hm_pos.le (by positivity)]
        have : m * m ≤ m * n := Nat.mul_le_mul_left m hlt.le
        rw [sq]; exact_mod_cast this
      calc (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
            (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
          ≤ (divFn m * divFn n / (m : ℝ)) * (4 * (m : ℝ) / (k : ℝ)) := by
            refine mul_le_mul ?_ hfrac (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
              hm_pos hsqrt_ge
        _ = 4 * divFn m * divFn n / (k : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']
  -- Sum the two regimes
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m < n then
          |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re|
        else 0) ≤
      (4 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2) +
      (4 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)) := by
    have hstep1 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) ≤
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ))) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m < n ∧ n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hlt : m < n
      · rw [if_pos hlt]
        refine (hpair m hm n hn hlt).trans ?_
        apply add_le_add
        · split_ifs
          · exact le_rfl
          · positivity
        · by_cases h2 : n < 2 * m
          · simp [hlt, h2]
          · simp [hlt, h2]
      · rw [if_neg hlt]
        have hnot : ¬ (m < n ∧ n < 2 * m) := fun h => hlt h.1
        rw [if_neg hnot, add_zero]
        positivity
    refine hstep1.trans (add_le_add ?_ ?_)
    · have heq : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) =
          4 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      exact le_of_eq heq
    · -- Reindex (m, n) with m < n < 2m to (k, m) with k = n - m ∈ Icc 1 N
      rw [← Finset.sum_product']
      have hRHS : 4 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
            ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) =
          ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
            4 * divFn p.2 * divFn (p.2 + p.1) / (p.1 : ℝ) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hcond : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        exact ⟨⟨by omega, by omega⟩, hp.1⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 < p₁.2 ∧ p₁.2 < 2 * p₁.1 := by
          by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 < p₂.2 ∧ p₂.2 < 2 * p₂.1 := by
          by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro p _
        positivity
      · intro p _ hne
        have hc : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le hc.1.le]
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  have hb1 : (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 ≤
      4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have h1 := sum_divFn_div_sqrt_le hN1
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
        2 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      refine h1.trans (mul_le_mul_of_nonneg_left hlogN_le (by positivity))
    calc (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 :=
          pow_le_pow_left₀ hnn h2 2
      _ = 4 * (Real.sqrt (N : ℝ) ^ 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ = 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by rw [Real.sq_sqrt hN_nn]
  have hb2 := shifted_divFn_sum_le hN1
  nlinarith

private lemma cross_sum_bound {T : ℝ} (hT : 10000 ≤ T) :
    let N := ⌊T / (2 * Real.pi)⌋₊
    |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
      200000 * ((N : ℝ) + 4) * (Real.log (2 * ((N : ℝ) + 4)) + 1) ^ 3 := by
  intro N
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.floor_eq_zero.mp h0
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr (by linarith)
    linarith)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- Symmetry: bound by 2 * ∑_{1 ≤ m ≤ n ≤ N} |∫|
  have hsym : ∀ m n : ℕ,
      |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| =
      |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (m : ℝ))))..T,
        (star (chi2 t) * (dirTerm n t * dirTerm m t)).re| := by
    intro m n
    rw [max_comm (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_comm (dirTerm m t) (dirTerm n t)]
  have htri : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
      2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m ≤ n then
          |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
        else 0 := by
    have h1 : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _)
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≤ n then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if n ≤ m then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      rcases le_total m n with hle | hge
      · rw [if_pos hle]
        split_ifs <;> linarith [abs_nonneg (∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re)]
      · rw [if_pos hge]
        split_ifs <;> linarith [abs_nonneg (∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re)]
    have hswap : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if n ≤ m then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      by_cases h : m ≤ n
      · simp only [if_pos h]; exact hsym n m
      · simp [h]
    have hsimp_max : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      by_cases h : m ≤ n
      · simp only [if_pos h]
        have hmax : max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)) = 2 * Real.pi * (n : ℝ) :=
          max_eq_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h2pi.le)
        rw [hmax]
      · simp [h]
    linarith
  -- Pairwise bound for 1 ≤ m ≤ n ≤ N
  have hpair : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, m ≤ n →
      |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
        (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
      8 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) +
      (if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) +
      (if n < m + 4 then 8400 * divFn n else 0) := by
    intro m hm n hn hmn
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnT : 2 * Real.pi * (n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T / (2 * Real.pi) :=
        (Nat.le_floor_iff (div_nonneg (by linarith) h2pi.le)).mp (Finset.mem_Icc.mp hn).2
      linarith [(le_div_iff₀ h2pi).mp h1]
    set a := max (10000 : ℝ) (2 * Real.pi * (n : ℝ))
    have hre_le : |∫ t in a..T, (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤
        (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) * ‖∫ t in a..T, oscUnit (m * n) t‖ := by
      have hcont : Continuous (fun t => star (chi2 t) * (dirTerm m t * dirTerm n t)) :=
        (continuous_star.comp continuous_chi2).mul
          ((continuous_dirTerm hm1).mul (continuous_dirTerm hn1))
      have hC : ∫ t in a..T, (star (chi2 t) * (dirTerm m t * dirTerm n t)).re =
          (∫ t in a..T, star (chi2 t) * (dirTerm m t * dirTerm n t)).re :=
        Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable a T)
      rw [hC]
      refine (Complex.abs_re_le_norm _).trans ?_
      have heq : (fun t => star (chi2 t) * (dirTerm m t * dirTerm n t)) =
          fun t => ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) * oscUnit (m * n) t := by
        ext t
        rw [dirTerm_mul_dirTerm hm1 hn1 t]
        unfold oscUnit
        ring
      rw [heq, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    obtain ⟨hA, hB, hC⟩ := oscUnit_integral_bound hm1 hmn hT hnT
    have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m * n : ℕ) : ℝ) := by
      rw [Real.le_sqrt hm_pos.le (by positivity)]
      have : m * m ≤ m * n := Nat.mul_le_mul_left m hmn
      rw [sq]; exact_mod_cast this
    by_cases h2m : 2 * m ≤ n
    · have h1 := hre_le.trans (mul_le_mul_of_nonneg_left (hA h2m) (by positivity))
      have h2 : (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) * 8 =
          8 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by
        rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]; ring
      have hnn1 : 0 ≤ (if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
        split_ifs <;> positivity
      have hnn2 : 0 ≤ (if n < m + 4 then 8400 * divFn n else 0) := by
        split_ifs <;> positivity
      linarith
    · by_cases hge4 : m + 4 ≤ n
      · have hlt2m : n < 2 * m := by omega
        have h1 := hre_le.trans (mul_le_mul_of_nonneg_left (hB hge4 hlt2m) (by positivity))
        have h2 : (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) * (12 * (m : ℝ) / ((n - m : ℕ) : ℝ)) ≤
            12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) := by
          have hk_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          calc (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) * (12 * (m : ℝ) / ((n - m : ℕ) : ℝ))
              ≤ (divFn m * divFn n / (m : ℝ)) * (12 * (m : ℝ) / ((n - m : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
                  hm_pos hsqrt_ge
            _ = 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']
        rw [if_pos ⟨hge4, hlt2m⟩]
        have hnn0 : 0 ≤ 8 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by positivity
        have hnn2 : 0 ≤ (if n < m + 4 then 8400 * divFn n else 0) := by split_ifs <;> positivity
        linarith
      · have hlt4 : n < m + 4 := by omega
        have h1 := hre_le.trans (mul_le_mul_of_nonneg_left (hC hlt4) (by positivity))
        have hdm : divFn m ≤ 2 * Real.sqrt (m : ℝ) := divFn_le_two_sqrt hm1
        have h2 : (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) * (4200 * Real.sqrt (m : ℝ)) ≤
            8400 * divFn n := by
          have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          calc (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) * (4200 * Real.sqrt (m : ℝ))
              ≤ (divFn m * divFn n / (m : ℝ)) * (4200 * Real.sqrt (m : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
                  hm_pos hsqrt_ge
            _ ≤ ((2 * Real.sqrt (m : ℝ)) * divFn n / (m : ℝ)) * (4200 * Real.sqrt (m : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdm (divFn_nonneg n)) hm_pos.le
            _ = 8400 * divFn n := by
                field_simp [hm_pos.ne']
                rw [hsq]
                ring
        rw [if_pos hlt4]
        have hnn0 : 0 ≤ 8 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by positivity
        have hnn1 : 0 ≤ (if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
          split_ifs <;> positivity
        linarith
  -- Sum the three pieces over 1 ≤ m ≤ n ≤ N
  have hsum_split : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m ≤ n then
          |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
        else 0) ≤
      (8 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2) +
      (12 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)) +
      (33600 * ∑ x ∈ Finset.Icc 1 (N + 4), divFn x) := by
    have hstep1 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m ≤ n then
            |∫ t in (max (10000 : ℝ) (2 * Real.pi * (n : ℝ)))..T,
              (star (chi2 t) * (dirTerm m t * dirTerm n t)).re|
          else 0) ≤
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          8 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ))) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m + 4 ≤ n ∧ n < 2 * m then 12 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≤ n ∧ n < m + 4 then 8400 * divFn n else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
      by_cases hmn : m ≤ n
      · rw [if_pos hmn]
        refine (hpair m hm n hn hmn).trans ?_
        have hiff : (m ≤ n ∧ n < m + 4) ↔ n < m + 4 := and_iff_right hmn
        simp only [hiff, le_rfl]
      · rw [if_neg hmn]
        have hnot1 : ¬ (m + 4 ≤ n ∧ n < 2 * m) := fun h => hmn (by omega)
        have hnot2 : ¬ (m ≤ n ∧ n < m + 4) := fun h => hmn h.1
        rw [if_neg hnot1, if_neg hnot2, add_zero, add_zero]
        positivity
    refine hstep1.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · have heq : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          8 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) =
          8 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      exact le_of_eq heq
    · rw [← Finset.sum_product']
      have hRHS : 12 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
            ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) =
          ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
            12 * divFn p.2 * divFn (p.2 + p.1) / (p.1 : ℝ) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hc : p.1 + 4 ≤ p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        exact ⟨⟨by omega, by omega⟩, hp.1⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 + 4 ≤ p₁.2 ∧ p₁.2 < 2 * p₁.1 := by by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 + 4 ≤ p₂.2 ∧ p₂.2 < 2 * p₂.1 := by by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro p _
        positivity
      · intro p _ hne
        have hc : p.1 + 4 ≤ p.2 ∧ p.2 < 2 * p.1 := by by_contra hc; simp [hc] at hne
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le (by omega : p.1 ≤ p.2)]
    · -- Near-diagonal sum: m ≤ n < m + 4 → map (m, n) to (n - m, n) ∈ range 4 × Icc 1 (N + 4)
      rw [← Finset.sum_product']
      have hRHS : 33600 * ∑ x ∈ Finset.Icc 1 (N + 4), divFn x =
          ∑ q ∈ (Finset.range 4) ×ˢ (Finset.Icc 1 (N + 4)), 8400 * divFn q.2 := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        have hc : p.1 ≤ p.2 ∧ p.2 < p.1 + 4 := by by_contra hc; simp [hc] at hne
        exact ⟨by omega, ⟨by omega, by omega⟩⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 ≤ p₁.2 ∧ p₁.2 < p₁.1 + 4 := by by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 ≤ p₂.2 ∧ p₂.2 < p₂.1 + 4 := by by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro q _
        have := divFn_nonneg q.2; positivity
      · intro p _ hne
        have hc : p.1 ≤ p.2 ∧ p.2 < p.1 + 4 := by by_contra hc; simp [hc] at hne
        rw [if_pos hc]
  -- Combine all three elementary bounds
  set L := Real.log (2 * ((N : ℝ) + 4)) + 1
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ L := by
    dsimp [L]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hlog2N_le : Real.log (2 * (N : ℝ)) + 1 ≤ L := by
    dsimp [L]
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    linarith [Real.log_le_log h2N_pos (show 2 * (N : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hlogN4_le : Real.log ((N : ℝ) + 4) + 1 ≤ L := by
    dsimp [L]
    have hpos : (0 : ℝ) < (N : ℝ) + 4 := by positivity
    linarith [Real.log_le_log hpos (show (N : ℝ) + 4 ≤ 2 * ((N : ℝ) + 4) by linarith)]
  have hb1 : (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 ≤ 4 * (N : ℝ) * L ^ 2 := by
    have h1 := (sum_divFn_div_sqrt_le hN1).trans (mul_le_mul_of_nonneg_left hlogN_le (by positivity))
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (N : ℝ) * L) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = 4 * Real.sqrt (N : ℝ) ^ 2 * L ^ 2 := by ring
      _ = 4 * (N : ℝ) * L ^ 2 := by rw [Real.sq_sqrt hN_nn]
  have hb2 : ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * L ^ 3 := by
    have hnn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      linarith [Real.log_nonneg this]
    refine (shifted_divFn_sum_le hN1).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog2N_le 3) (by positivity)
  have hb3 : ∑ x ∈ Finset.Icc 1 (N + 4), divFn x ≤ ((N : ℝ) + 4) * L := by
    have h := sum_divFn_le (show 1 ≤ N + 4 by omega)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left hlogN4_le (by positivity))
  have hL_sq : L ≤ L ^ 3 := by nlinarith
  have hL2_le : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hN_le : (N : ℝ) ≤ (N : ℝ) + 4 := by linarith
  nlinarith

private lemma H2_proof : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H2 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H2
  change (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ‖modelM t‖ ^ 2) - 2 * ∫ t in (0 : ℝ)..T, diagSum t)
    =o[atTop] fun T : ℝ => T * Real.log T ^ 4
  set C₀ : ℝ := 2 * |∫ t in (0 : ℝ)..(10000 : ℝ), (star (chi2 t) * dirPoly t ^ 2).re|
  have hC₀_nn : 0 ≤ C₀ := by positivity
  -- Show the difference is O(C₀ + T * (log T)^3), hence o(T * (log T)^4)
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖(∫ t in (0 : ℝ)..T, ‖modelM t‖ ^ 2) - 2 * ∫ t in (0 : ℝ)..T, diagSum t‖ ≤
        C₀ + 40000000 * T * Real.log T ^ 3 := by
    filter_upwards [eventually_ge_atTop (10000 : ℝ)] with T hT
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi_ge : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hdecomp := main_identity_decomp (T₀ := 10000) (by norm_num) hT
    rw [Real.norm_eq_abs, hdecomp]
    set N := ⌊T / (2 * Real.pi)⌋₊
    have hN_le_T : (N : ℝ) ≤ T / 6 := by
      have h1 : (N : ℝ) ≤ T / (2 * Real.pi) := Nat.floor_le (by positivity)
      have h2 : T / (2 * Real.pi) ≤ T / 6 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) h2pi_ge
      linarith
    have hN4_le : (N : ℝ) + 4 ≤ T := by linarith
    have hlogT_ge : 2 ≤ Real.log T := by
      have hexp2 : Real.exp 2 ≤ 10000 := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have hle : Real.exp 2 ≤ T := hexp2.trans hT
      have h := Real.log_le_log (Real.exp_pos 2) hle
      rwa [Real.log_exp] at h
    have hlog_bound : Real.log (2 * ((N : ℝ) + 4)) + 1 ≤ 2 * Real.log T := by
      have h1 : 2 * ((N : ℝ) + 4) ≤ T := by linarith
      have h2 : Real.log (2 * ((N : ℝ) + 4)) ≤ Real.log T :=
        Real.log_le_log (by positivity) h1
      linarith
    have hlog2N_bound : Real.log (2 * (N : ℝ)) + 1 ≤ 2 * Real.log T := by
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.floor_eq_zero.mp h0
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr (by linarith)
        linarith)
      have h1 : 2 * (N : ℝ) ≤ 2 * ((N : ℝ) + 4) := by linarith
      have h2 : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * ((N : ℝ) + 4)) :=
        Real.log_le_log (by positivity) h1
      linarith
    have hoff := offDiag_sum_bound (show 2 * Real.pi ≤ T by linarith [Real.pi_lt_four])
    have hcross := cross_sum_bound hT
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.floor_eq_zero.mp h0
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr (by linarith)
        linarith)
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      linarith [Real.log_nonneg this]
    have hlogN4_nn : 0 ≤ Real.log (2 * ((N : ℝ) + 4)) + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * ((N : ℝ) + 4) by linarith)]
    have hcube1 : (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ 8 * Real.log T ^ 3 := by
      have := pow_le_pow_left₀ hlog2N_nn hlog2N_bound 3
      linarith [show (2 * Real.log T) ^ 3 = 8 * Real.log T ^ 3 by ring]
    have hcube2 : (Real.log (2 * ((N : ℝ) + 4)) + 1) ^ 3 ≤ 8 * Real.log T ^ 3 := by
      have := pow_le_pow_left₀ hlogN4_nn hlog_bound 3
      linarith [show (2 * Real.log T) ^ 3 = 8 * Real.log T ^ 3 by ring]
    have htri : |2 * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0) +
        2 * (∫ t in (0 : ℝ)..(10000 : ℝ), (star (chi2 t) * dirPoly t ^ 2).re) +
        2 * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re)| ≤
        2 * |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| + C₀ +
        2 * |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
            (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| := by
      set A : ℝ := ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m ≠ n then
          ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re
        else 0
      set B : ℝ := ∫ t in (0 : ℝ)..(10000 : ℝ), (star (chi2 t) * dirPoly t ^ 2).re
      set C : ℝ := ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re
      have h1 : |(2 * A + 2 * B) + 2 * C| ≤ |2 * A + 2 * B| + |2 * C| := abs_add_le _ _
      have h2 : |2 * A + 2 * B| ≤ |2 * A| + |2 * B| := abs_add_le _ _
      simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1 h2
      have hC₀_eq : C₀ = 2 * |B| := rfl
      linarith
    have hN_le_T' : (N : ℝ) ≤ T := by linarith
    have hlog3_nn : 0 ≤ Real.log T ^ 3 := by positivity
    have hb_off : 200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ 1600 * T * Real.log T ^ 3 := by
      have h1 : 200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ 200 * T * (8 * Real.log T ^ 3) :=
        mul_le_mul (by linarith) hcube1 (by positivity) (by positivity)
      linarith
    have hb_cross : 200000 * ((N : ℝ) + 4) * (Real.log (2 * ((N : ℝ) + 4)) + 1) ^ 3 ≤
        1600000 * T * Real.log T ^ 3 := by
      have h1 : 200000 * ((N : ℝ) + 4) * (Real.log (2 * ((N : ℝ) + 4)) + 1) ^ 3 ≤
          200000 * T * (8 * Real.log T ^ 3) :=
        mul_le_mul (by linarith) hcube2 (by positivity) (by positivity)
      linarith
    have hoff' : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m ≠ n then
          ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re
        else 0| ≤ 1600 * T * Real.log T ^ 3 := hoff.trans hb_off
    have hcross' : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ∫ t in (max (10000 : ℝ) (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))))..T,
          (star (chi2 t) * (dirTerm m t * dirTerm n t)).re| ≤ 1600000 * T * Real.log T ^ 3 :=
      hcross.trans hb_cross
    have hTlog_nn : 0 ≤ T * Real.log T ^ 3 := by positivity
    linarith
  -- Conclude =o[atTop] (T * (log T)^4)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : Tendsto (fun T : ℝ => C₀ / (T * Real.log T ^ 4)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hlog4 : Tendsto (fun T : ℝ => Real.log T ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_log_atTop
    exact Filter.Tendsto.atTop_mul_atTop₀ tendsto_id hlog4
  have h2 : Tendsto (fun T : ℝ => (40000000 : ℝ) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hev1 : ∀ᶠ T : ℝ in atTop, C₀ / (T * Real.log T ^ 4) < c / 2 :=
    h1.eventually (Iio_mem_nhds (by positivity))
  have hev2 : ∀ᶠ T : ℝ in atTop, (40000000 : ℝ) / Real.log T < c / 2 :=
    h2.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hbound, hev1, hev2, eventually_gt_atTop (2 : ℝ)] with T hT hT1 hT2 hTgt2
  have hTpos : 0 < T := by linarith
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hden_pos : 0 < T * Real.log T ^ 4 := by positivity
  rw [Real.norm_eq_abs (T * Real.log T ^ 4), abs_of_pos hden_pos]
  have hC1 : C₀ < (c / 2) * (T * Real.log T ^ 4) := (div_lt_iff₀ hden_pos).mp hT1
  have hC2 : 40000000 * T * Real.log T ^ 3 < (c / 2) * (T * Real.log T ^ 4) := by
    have hlt := (div_lt_iff₀ hlog_pos).mp hT2
    have hmul := mul_lt_mul_of_pos_right hlt (show 0 < T * Real.log T ^ 3 by positivity)
    linarith [show (c / 2) * Real.log T * (T * Real.log T ^ 3) = (c / 2) * (T * Real.log T ^ 4) by ring,
      show (40000000 : ℝ) * (T * Real.log T ^ 3) = 40000000 * T * Real.log T ^ 3 by ring]
  linarith

end ZetaMomentsH2Proof

theorem OMA.offDiagonal : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H2 := by
  exact ZetaMomentsH2Proof.H2_proof

end OffDiagonal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2b6ad3f0f496ae105a618a475c4b06bf425811/proofs/RiemannZetaMoments.moment_isEquiv-83.R1.H3.lean
-- @nijv
section DivisorSquare

/-
# Proof of `RiemannZetaMoments.moment_isEquiv-83.R1.H3`

We prove the Ramanujan-Wilson-Ingham divisor-squared harmonic asymptotic:
`∑_{1 ≤ n ≤ ⌊X⌋₊} d(n)² / n ~ (1 / (4 * π²)) * (log X)⁴` as `X → ∞`.

Proof outline:
1. Multiplicative convolution identity `d(n)² = ∑_{k² * m = n} μ(k) * d₄(m)`, verified on
   prime powers via `Nat.recOnPosPrimePosCoprime` where `d₄ = (σ₀) * (σ₀) = ζ * ζ * ζ * ζ`.
2. Exact Dirichlet-hyperbola recursion for harmonic partial sums `H_f(Y) = ∑_{1 ≤ n ≤ ⌊Y⌋₊} f(n)/n`:
   `H_{ζ * f}(Y) = ∑_{1 ≤ a ≤ ⌊Y⌋₊} (1 / a) * H_f(Y / a)`, together with integral comparison on
   the decreasing function `t ↦ (log Y - log t)^r / t` over `[1, Y]`, yielding by induction for
   all `Y ≥ 1` and `r = 1, 2, 3, 4`:
   `|H_4(Y) - (log Y)⁴ / 24| ≤ 4 * (log Y + 1)³`.
3. Möbius reciprocal-square limit `∑_{1 ≤ k ≤ K} μ(k) / k² → 6 / π²` derived from Mathlib's
   `hasSum_zeta_two` and `moebius_mul_coe_zeta`.
4. Combining (1)-(3) with the convergent majorant `∑ (log k) / k² ≤ ∑ 2 / k^(3/2) < ∞` yields
   the exact asymptotic `(1 / (4 * π²)) * (log X)⁴`.
-/

namespace ZetaMomentsH3Proof

open Filter Finset Real ArithmeticFunction MeasureTheory
open scoped BigOperators Topology Moebius zeta

/- ### Section 1: Ramanujan's Convolution Identity `d(n)^2 = (muSq * d4)(n)` -/

private def d2 : ArithmeticFunction ℕ := sigma 0
private def d3 : ArithmeticFunction ℕ := zeta * d2
private def d4 : ArithmeticFunction ℕ := zeta * d3

private lemma d2_eq_zeta_mul_zeta : d2 = zeta * zeta := by
  ext n
  by_cases hn : n = 0
  · simp [d2, hn]
  · rw [d2, sigma_apply, zeta_mul_apply]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [zeta_apply, hd0]

private lemma d4_eq_d2_mul_d2 : d4 = d2 * d2 := by
  rw [d4, d3, ← mul_assoc, ← d2_eq_zeta_mul_zeta]

private lemma d2_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : d2 (p ^ a) = a + 1 := by
  simp [d2, sigma_apply, Nat.divisors_prime_pow hp]

private lemma d4_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    6 * d4 (p ^ a) = (a + 1) * (a + 2) * (a + 3) := by
  rw [d4_eq_d2_mul_d2, mul_apply,
    Nat.sum_divisorsAntidiagonal (n := p ^ a) (f := fun x y => d2 x * d2 y)]
  rw [Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ j ∈ range (a + 1),
      d2 (p ^ j) * d2 (p ^ a / p ^ j) = (j + 1) * (a - j + 1) := by
    intro j hj
    have hja : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.pow_div hja hp.pos, d2_prime_pow hp j, d2_prime_pow hp (a - j)]
  rw [sum_congr rfl hterm]
  clear hp hterm p
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have hsplit : ∑ x ∈ range (a + 1), (x + 1) * (a + 1 - x + 1) =
        (∑ x ∈ range (a + 1), (x + 1) * (a - x + 1)) +
          ∑ x ∈ range (a + 1), (x + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have hxa : x ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hsub : a + 1 - x = a - x + 1 := by omega
      rw [hsub]; ring
    have hlin_all : ∀ m : ℕ, 2 * ∑ x ∈ range (m + 1), (x + 1) = (m + 1) * (m + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [sum_range_succ, mul_add, ihk]; ring
    have hlin := hlin_all a
    rw [hsplit]
    have hlast : a + 1 - (a + 1) + 1 = 1 := by omega
    rw [hlast]
    nlinarith

private def d2SqInt : ArithmeticFunction ℤ where
  toFun n := ((d2 n : ℕ) : ℤ) ^ 2
  map_zero' := by simp [d2]

private def d4Int : ArithmeticFunction ℤ where
  toFun n := (d4 n : ℤ)
  map_zero' := by simp [d4]

private def muSq : ArithmeticFunction ℤ where
  toFun n := if (Nat.sqrt n) ^ 2 = n then (μ (Nat.sqrt n) : ℤ) else 0
  map_zero' := by simp

private lemma d2SqInt_isMultiplicative : d2SqInt.IsMultiplicative := by
  constructor
  · simp [d2SqInt, d2]
  · intro m n hmn
    simp only [d2SqInt, coe_mk]
    have hm := isMultiplicative_sigma (k := 0) |>.map_mul_of_coprime hmn
    change (((d2 (m * n) : ℕ) : ℤ)) ^ 2 = _
    rw [show d2 (m * n) = d2 m * d2 n from hm]
    push_cast; ring

private lemma d4Int_isMultiplicative : d4Int.IsMultiplicative := by
  have hd4m : d4.IsMultiplicative := by
    rw [d4_eq_d2_mul_d2]
    exact (isMultiplicative_sigma (k := 0)).mul
      (isMultiplicative_sigma (k := 0))
  constructor
  · simp [d4Int, hd4m.map_one]
  · intro m n hmn
    simp only [d4Int, coe_mk]
    rw [hd4m.map_mul_of_coprime hmn, Nat.cast_mul]

private lemma coprime_sq_mul_iff {a b : ℕ} (hab : Nat.Coprime a b) :
    (Nat.sqrt (a * b)) ^ 2 = a * b ↔ (Nat.sqrt a) ^ 2 = a ∧ (Nat.sqrt b) ^ 2 = b := by
  constructor
  · intro hsq
    set k := Nat.sqrt (a * b)
    set g₁ := Nat.gcd a k
    set g₂ := Nat.gcd b k
    have hg1_dvd : g₁ ∣ a := Nat.gcd_dvd_left a k
    have hg2_dvd : g₂ ∣ b := Nat.gcd_dvd_left b k
    have hcop_g : Nat.Coprime g₁ g₂ := hab.coprime_dvd_left hg1_dvd |>.coprime_dvd_right hg2_dvd
    have hmul_g : g₁ * g₂ = k := by
      have h1 : k.gcd (a * b) = k.gcd a * k.gcd b := hab.gcd_mul k
      rw [Nat.gcd_comm k (a * b), Nat.gcd_comm k a, Nat.gcd_comm k b] at h1
      have h2 : Nat.gcd (k * k) k = k := by simp
      rw [← hsq, sq] at h1
      rw [h2] at h1
      exact h1.symm
    have hg1_sq : g₁ ^ 2 ∣ a := by
      have hdvd : g₁ ^ 2 ∣ a * b := by
        rw [← hsq, ← hmul_g, mul_pow]; exact dvd_mul_right _ _
      exact (hab.coprime_dvd_left hg1_dvd |>.pow_left 2).dvd_of_dvd_mul_right hdvd
    have hg2_sq : g₂ ^ 2 ∣ b := by
      have hdvd : g₂ ^ 2 ∣ a * b := by
        rw [← hsq, ← hmul_g, mul_pow]; exact dvd_mul_left _ _
      exact (hab.symm.coprime_dvd_left hg2_dvd |>.pow_left 2).dvd_of_dvd_mul_left hdvd
    obtain ⟨u, hu⟩ := hg1_sq
    obtain ⟨v, hv⟩ := hg2_sq
    have huv : g₁ ^ 2 * g₂ ^ 2 * (u * v) = g₁ ^ 2 * g₂ ^ 2 * 1 := by
      calc g₁ ^ 2 * g₂ ^ 2 * (u * v) = (g₁ ^ 2 * u) * (g₂ ^ 2 * v) := by ring
        _ = a * b := by rw [← hu, ← hv]
        _ = k ^ 2 := hsq.symm
        _ = (g₁ * g₂) ^ 2 := by rw [hmul_g]
        _ = g₁ ^ 2 * g₂ ^ 2 * 1 := by ring
    by_cases h0 : a * b = 0
    · rcases mul_eq_zero.mp h0 with rfl | rfl
      · have hb1 : b = 1 := by simpa [Nat.Coprime] using hab
        subst hb1; simp
      · have ha1 : a = 1 := by simpa [Nat.Coprime] using hab
        subst ha1; simp
    · have hk0 : g₁ ^ 2 * g₂ ^ 2 ≠ 0 := by
        intro hz
        apply h0
        rw [← hsq, ← hmul_g, mul_pow, hz]
      have huv1 : u * v = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) huv
      have hu1 : u = 1 := (mul_eq_one.mp huv1).1
      have hv1 : v = 1 := (mul_eq_one.mp huv1).2
      rw [hu1, mul_one] at hu
      rw [hv1, mul_one] at hv
      rw [hu, hv, Nat.sqrt_eq', Nat.sqrt_eq']
      exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    have hmul : (Nat.sqrt a * Nat.sqrt b) ^ 2 = a * b := by
      rw [mul_pow, ha, hb]
    rw [← hmul, Nat.sqrt_eq']

private lemma muSq_isMultiplicative : muSq.IsMultiplicative := by
  constructor
  · simp [muSq]
  · intro m n hmn
    simp only [muSq, coe_mk]
    by_cases hm : (Nat.sqrt m) ^ 2 = m
    · by_cases hn : (Nat.sqrt n) ^ 2 = n
      · have hprod : (Nat.sqrt (m * n)) ^ 2 = m * n := (coprime_sq_mul_iff hmn).mpr ⟨hm, hn⟩
        have hsqrt : Nat.sqrt (m * n) = Nat.sqrt m * Nat.sqrt n := by
          have : (Nat.sqrt m * Nat.sqrt n) ^ 2 = m * n := by rw [mul_pow, hm, hn]
          rw [← this, Nat.sqrt_eq']
        have hcop_s : Nat.Coprime (Nat.sqrt m) (Nat.sqrt n) := by
          have hd1 : Nat.sqrt m ∣ m := ⟨Nat.sqrt m, by rw [← sq]; exact hm.symm⟩
          have hd2 : Nat.sqrt n ∣ n := ⟨Nat.sqrt n, by rw [← sq]; exact hn.symm⟩
          exact (hmn.coprime_dvd_left hd1).coprime_dvd_right hd2
        rw [if_pos hprod, if_pos hm, if_pos hn, hsqrt,
          isMultiplicative_moebius.map_mul_of_coprime hcop_s]
      · have hprod : ¬ (Nat.sqrt (m * n)) ^ 2 = m * n := fun h =>
          hn ((coprime_sq_mul_iff hmn).mp h).2
        simp [hprod, hm, hn]
    · have hprod : ¬ (Nat.sqrt (m * n)) ^ 2 = m * n := fun h =>
        hm ((coprime_sq_mul_iff hmn).mp h).1
      simp [hprod, hm]

private lemma muSq_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    muSq (p ^ j) = if j = 0 then 1 else if j = 2 then -1 else 0 := by
  simp only [muSq, coe_mk]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj2 : j = 2
    · subst hj2
      rw [Nat.sqrt_eq']
      simp [moebius_apply_prime hp]
    · simp only [hj0, hj2, ↓reduceIte]
      split_ifs with hsq
      · have hprime_dvd : p ∣ Nat.sqrt (p ^ j) := by
          have h1 : p ∣ (Nat.sqrt (p ^ j)) ^ 2 := by
            rw [hsq]; exact dvd_pow_self p hj0
          exact hp.dvd_of_dvd_pow h1
        by_cases hj1 : j = 1
        · subst hj1
          have hsq1 : (Nat.sqrt p) ^ 2 = p := by simpa using hsq
          have hdvd1 : p ∣ Nat.sqrt p := by simpa using hprime_dvd
          have hle1 : p ≤ Nat.sqrt p := Nat.le_of_dvd (Nat.pos_of_ne_zero (by
            intro h0; rw [h0] at hsq1; simp at hsq1; exact hp.ne_zero hsq1.symm)) hdvd1
          have hle : p ^ 2 ≤ p := by
            calc p ^ 2 ≤ (Nat.sqrt p) ^ 2 := Nat.pow_le_pow_left hle1 2
              _ = p := hsq1
          have := hp.two_le
          nlinarith
        · have hj3 : 3 ≤ j := by omega
          have heven : Even j := by
            have hfac : (Nat.sqrt (p ^ j)) ^ 2 = p ^ j := hsq
            have hv := congrArg (padicValNat p) hfac
            have : Fact p.Prime := ⟨hp⟩
            have hne : Nat.sqrt (p ^ j) ≠ 0 := by
              intro h0; rw [h0, zero_pow (by norm_num)] at hsq
              exact pow_ne_zero j hp.ne_zero hsq.symm
            rw [sq, padicValNat.mul hne hne, padicValNat.prime_pow] at hv
            exact ⟨padicValNat p (Nat.sqrt (p ^ j)), by omega⟩
          obtain ⟨m, rfl⟩ := heven
          have hm2 : 2 ≤ m := by omega
          have hsq_eq : Nat.sqrt (p ^ (m + m)) = p ^ m := by
            have : (p ^ m) ^ 2 = p ^ (m + m) := by rw [← pow_mul, mul_two]
            rw [← this, Nat.sqrt_eq']
          rw [hsq_eq, moebius_apply_prime_pow hp (by omega)]
          simp [show m ≠ 1 by omega]
      · rfl

private lemma d2SqInt_eq_muSq_mul_d4Int : d2SqInt = muSq * d4Int := by
  ext n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    rw [mul_apply]
    simp [d2SqInt, muSq, d4Int, d2, d4, d3]
  | prime_pow p a hp ha =>
    rw [mul_apply,
      Nat.sum_divisorsAntidiagonal (n := p ^ a) (f := fun x y => muSq x * d4Int y),
      Nat.sum_divisors_prime_pow hp]
    have hterm : ∀ j ∈ range (a + 1),
        muSq (p ^ j) * d4Int (p ^ a / p ^ j) =
          (if j = 0 then (1 : ℤ) else if j = 2 then -1 else 0) * (d4 (p ^ (a - j)) : ℤ) := by
      intro j hj
      have hja : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [muSq_prime_pow hp j, Nat.pow_div hja hp.pos]
      rfl
    rw [sum_congr rfl hterm]
    have hlhs : d2SqInt (p ^ a) = ((a + 1 : ℕ) : ℤ) ^ 2 := by
      simp [d2SqInt, d2_prime_pow hp a]
    rw [hlhs]
    by_cases ha1 : a = 1
    · subst ha1
      rw [sum_range_succ, sum_range_succ, sum_range_zero]
      have hd1 : d4 p = 4 := by
        have := d4_prime_pow hp 1
        simp only [pow_one] at this
        omega
      simp only [zero_add, Nat.sub_zero, pow_one, ↓reduceIte, one_mul, Nat.one_ne_zero,
        OfNat.one_ne_ofNat, zero_mul, add_zero]
      rw [hd1]
      norm_num
    · have ha2 : 2 ≤ a := by omega
      have hsum : ∑ j ∈ range (a + 1),
          (if j = 0 then (1 : ℤ) else if j = 2 then -1 else 0) * (d4 (p ^ (a - j)) : ℤ) =
          (d4 (p ^ a) : ℤ) - (d4 (p ^ (a - 2)) : ℤ) := by
        have hsub : ({0, 2} : Finset ℕ) ⊆ range (a + 1) := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rw [mem_range]
          omega
        rw [← sum_subset hsub]
        · rw [sum_pair (by decide : (0 : ℕ) ≠ 2)]
          simp [sub_eq_add_neg]
        · intro x _ hxnot
          simp only [mem_insert, mem_singleton, not_or] at hxnot
          simp [hxnot.1, hxnot.2]
      rw [hsum]
      have hda := d4_prime_pow hp a
      have hda2 := d4_prime_pow hp (a - 2)
      have hda_z : (6 : ℤ) * (d4 (p ^ a) : ℤ) = ((a : ℤ) + 1) * ((a : ℤ) + 2) * ((a : ℤ) + 3) := by
        exact_mod_cast hda
      have hda2_z : (6 : ℤ) * (d4 (p ^ (a - 2)) : ℤ) = ((a : ℤ) - 1) * (a : ℤ) * ((a : ℤ) + 1) := by
        have hcast : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := Nat.cast_sub ha2
        have hz : (6 : ℤ) * (d4 (p ^ (a - 2)) : ℤ) =
            (((a - 2 : ℕ) : ℤ) + 1) * (((a - 2 : ℕ) : ℤ) + 2) * (((a - 2 : ℕ) : ℤ) + 3) := by
          exact_mod_cast hda2
        rw [hcast] at hz
        linarith
      have h6 : (6 : ℤ) * ((d4 (p ^ a) : ℤ) - (d4 (p ^ (a - 2)) : ℤ)) =
          (6 : ℤ) * ((a + 1 : ℕ) : ℤ) ^ 2 := by
        rw [mul_sub, hda_z, hda2_z]
        push_cast
        ring
      linarith
  | coprime a b _ha _hb hab iha ihb =>
    rw [d2SqInt_isMultiplicative.map_mul_of_coprime hab,
      (muSq_isMultiplicative.mul d4Int_isMultiplicative).map_mul_of_coprime hab, iha, ihb]

private lemma d2_sq_eq_sum_moebius_d4 (n : ℕ) :
    ((sigma 0 n : ℕ) : ℝ) ^ 2 =
      ∑ d ∈ n.divisors, (if (Nat.sqrt d) ^ 2 = d then (μ (Nat.sqrt d) : ℝ) else 0) *
        (d4 (n / d) : ℝ) := by
  have hz := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ)) d2SqInt_eq_muSq_mul_d4Int
  rw [mul_apply,
    Nat.sum_divisorsAntidiagonal (n := n) (f := fun x y => muSq x * d4Int y)] at hz
  simp only [d2SqInt, muSq, d4Int, coe_mk, d2, Int.cast_pow, Int.cast_natCast,
    Int.cast_sum, Int.cast_mul] at hz
  rw [hz]
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/- ### Section 2: Inductive Harmonic Sums of `1, d2, d3, d4` via Integral Comparison -/

private noncomputable def harmSum (f : ℕ → ℝ) (Y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, f n / (n : ℝ)

private lemma harmSum_one_eq_harmonic (Y : ℝ) :
    harmSum (fun _ => (1 : ℝ)) Y = (harmonic ⌊Y⌋₊ : ℝ) := by
  unfold harmSum
  generalize ⌊Y⌋₊ = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, harmonic_succ]
    push_cast
    rw [one_div]

private lemma harmSum_one_bound {Y : ℝ} (hY : 1 ≤ Y) :
    |harmSum (fun _ => (1 : ℝ)) Y - log Y| ≤ 1 := by
  rw [harmSum_one_eq_harmonic]
  have hlow : log Y ≤ (harmonic ⌊Y⌋₊ : ℝ) := log_le_harmonic_floor Y (by linarith)
  have hfl_pos : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by
    have : 1 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hY)
    exact_mod_cast (by omega : 0 < ⌊Y⌋₊)
  have hup : (harmonic ⌊Y⌋₊ : ℝ) ≤ 1 + log Y := by
    calc (harmonic ⌊Y⌋₊ : ℝ) ≤ 1 + log (⌊Y⌋₊ : ℝ) := harmonic_le_one_add_log ⌊Y⌋₊
      _ ≤ 1 + log Y := by
          gcongr
          exact Nat.floor_le (by linarith)
  rw [abs_le]
  constructor <;> linarith

private lemma harmSum_zeta_mul (f : ArithmeticFunction ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    harmSum (fun n => ((zeta * f) n : ℝ)) Y =
      ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) * harmSum (fun b => (f b : ℝ)) (Y / a) := by
  unfold harmSum
  have hinner : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊,
      ((zeta * f) n : ℝ) / (n : ℝ) =
        ∑ d ∈ n.divisors, (f d : ℝ) / (n : ℝ) := by
    intro n _
    rw [zeta_mul_apply, Nat.cast_sum, sum_div]
  rw [sum_congr rfl hinner]
  simp_rw [mul_sum]
  let S := (Finset.Icc 1 ⌊Y⌋₊).sigma (fun n => n.divisors)
  let T := (Finset.Icc 1 ⌊Y⌋₊).sigma (fun a => Finset.Icc 1 ⌊Y / a⌋₊)
  have hL : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ d ∈ n.divisors, (f d : ℝ) / (n : ℝ)) =
      ∑ p ∈ S, (f p.2 : ℝ) / (p.1 : ℝ) :=
    (sum_sigma (Finset.Icc 1 ⌊Y⌋₊) (fun n => n.divisors) (fun p => (f p.2 : ℝ) / (p.1 : ℝ))).symm
  have hR : (∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ b ∈ Finset.Icc 1 ⌊Y / a⌋₊, (1 / (a : ℝ)) * ((f b : ℝ) / (b : ℝ))) =
      ∑ p ∈ T, (1 / (p.1 : ℝ)) * ((f p.2 : ℝ) / (p.2 : ℝ)) :=
    (sum_sigma (Finset.Icc 1 ⌊Y⌋₊) (fun a => Finset.Icc 1 ⌊Y / a⌋₊)
      (fun p => (1 / (p.1 : ℝ)) * ((f p.2 : ℝ) / (p.2 : ℝ)))).symm
  rw [hL, hR]
  refine sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, b⟩ hp
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    obtain ⟨⟨hn1, hnY⟩, hbn, hn0⟩ := hp
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbn (by omega)
    have ha_pos : 0 < n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbn) hb_pos
    have hab_eq : (n / b) * b = n := Nat.div_mul_cancel hbn
    have haY : n / b ≤ ⌊Y⌋₊ := le_trans (Nat.div_le_self n b) hnY
    have haR_pos : (0 : ℝ) < ((n / b : ℕ) : ℝ) := by exact_mod_cast ha_pos
    have hbYa : b ≤ ⌊Y / ((n / b : ℕ) : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg hY haR_pos.le), le_div_iff₀ haR_pos]
      have hmul : (b : ℝ) * ((n / b : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (mul_comm b (n / b)).trans hab_eq
      rw [hmul]
      exact (Nat.le_floor_iff hY).mp hnY
    simp only [T, mem_sigma, mem_Icc]
    exact ⟨⟨ha_pos, haY⟩, ⟨hb_pos, hbYa⟩⟩
  · rintro ⟨n₁, b₁⟩ hp₁ ⟨n₂, b₂⟩ hp₂ h
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    have hq : n₁ / b₁ = n₂ / b₂ := congrArg Sigma.fst h
    have hb : b₁ = b₂ := by
      have := congrArg Sigma.snd h
      simpa using this
    subst hb
    have hn : n₁ = n₂ := by
      rw [← Nat.div_mul_cancel hp₁.2.1, ← Nat.div_mul_cancel hp₂.2.1, hq]
    subst hn; rfl
  · rintro ⟨a, b⟩ hp
    simp only [T, mem_sigma, mem_Icc] at hp
    obtain ⟨⟨ha1, haY⟩, ⟨hb1, hbYa⟩⟩ := hp
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have habY : a * b ≤ ⌊Y⌋₊ := by
      rw [Nat.le_floor_iff hY]
      have h1 : (b : ℝ) ≤ Y / (a : ℝ) := (Nat.le_floor_iff (div_nonneg hY haR_pos.le)).mp hbYa
      have h2 := (le_div_iff₀ haR_pos).mp h1
      push_cast; linarith
    refine ⟨⟨a * b, b⟩, ?_, ?_⟩
    · simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors]
      refine ⟨⟨by nlinarith, habY⟩, dvd_mul_left b a, by nlinarith⟩
    · have hdiv : a * b / b = a := Nat.mul_div_cancel a (by omega)
      simp [hdiv]
  · rintro ⟨n, b⟩ hp
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    have hab : ((n / b : ℕ) : ℝ) * (b : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hp.2.1
    rw [← hab]
    ring

private lemma integral_log_sub_pow_div (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ t in (1 : ℝ)..Y, (log Y - log t) ^ r / t =
      (log Y) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) Y,
      HasDerivAt (fun x : ℝ => -(log Y - log x) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))
        ((log Y - log t) ^ r / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hY] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => log Y - log x) (-t⁻¹) t :=
      (hasDerivAt_log ht0).const_sub (log Y)
    have h2 : HasDerivAt (fun x : ℝ => (log Y - log x) ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * (log Y - log t) ^ r * (-t⁻¹)) t := by
      have hp := h1.fun_pow (r + 1)
      simpa [Nat.add_sub_cancel] using hp
    have h3 := (h2.neg).div_const ((r + 1 : ℕ) : ℝ)
    have hval : -(((r + 1 : ℕ) : ℝ) * (log Y - log t) ^ r * (-t⁻¹)) / ((r + 1 : ℕ) : ℝ) =
        (log Y - log t) ^ r / t := by
      have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hr, ht0]
    exact hval ▸ h3
  have hcont : ContinuousOn (fun t : ℝ => (log Y - log t) ^ r / t) (Set.uIcc 1 Y) := by
    rw [Set.uIcc_of_le hY]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
    exact (continuousOn_const.sub (continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]))).pow r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp; ring

private lemma sum_log_sub_pow_div_approx (r : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    |(∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (log (Y / a)) ^ r / (a : ℝ)) -
      (log Y) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)| ≤ (log Y) ^ r := by
  let f : ℝ → ℝ := fun t => (log Y - log t) ^ r / t
  have hrew : ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (log (Y / a)) ^ r / (a : ℝ) =
      ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, f (a : ℝ) := by
    refine sum_congr rfl fun a ha => ?_
    have ha0 : (a : ℝ) ≠ 0 := by
      have := (mem_Icc.mp ha).1
      exact_mod_cast (by omega : a ≠ 0)
    simp only [f, log_div (by linarith : Y ≠ 0) ha0]
  rw [hrew, ← integral_log_sub_pow_div r hY]
  have hf_nonneg : ∀ t ∈ Set.Icc (1 : ℝ) Y, 0 ≤ f t := by
    intro t ht
    have hlog : log t ≤ log Y := log_le_log (by linarith [ht.1]) ht.2
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hlog) r) (by linarith [ht.1])
  have hf_anti : AntitoneOn f (Set.Icc 1 Y) := by
    intro x hx y hy hxy
    have hxpos : 0 < x := by linarith [hx.1]
    have hypos : 0 < y := by linarith [hy.1]
    have h1 : 0 ≤ log Y - log y := sub_nonneg.mpr (log_le_log hypos hy.2)
    have h2 : log Y - log y ≤ log Y - log x := by
      linarith [log_le_log hxpos hxy]
    have hpow : (log Y - log y) ^ r ≤ (log Y - log x) ^ r :=
      pow_le_pow_left₀ h1 h2 r
    exact div_le_div₀ (pow_nonneg (le_trans h1 h2) r) hpow hxpos hxy
  have hf_cont : ContinuousOn f (Set.Icc 1 Y) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
    exact (continuousOn_const.sub (continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]))).pow r
  have hf_int : ∀ u v : ℝ, 1 ≤ u → u ≤ v → v ≤ Y → IntervalIntegrable f volume u v := by
    intro u v hu huv hv
    refine (hf_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact fun t ht => ⟨le_trans hu ht.1, le_trans ht.2 hv⟩
  set N := ⌊Y⌋₊ with hN_def
  have hN1 : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hY)
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hYlt : Y < (N : ℝ) + 1 := Nat.lt_floor_add_one Y
  -- Split integral from 1 to N into unit steps
  have hint_steps : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∫ t in (1 : ℝ)..(k : ℝ), f t = ∑ a ∈ Finset.Icc 1 (k - 1), ∫ t in (a : ℝ)..((a : ℝ) + 1), f t := by
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by omega
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hf_int 1 m (by exact_mod_cast hm1 |> fun _ => le_rfl) (by exact_mod_cast hm1)
            (le_trans (by exact_mod_cast hmN) hNY))
          (hf_int m (m + 1) (by exact_mod_cast hm1) (by linarith)
            (le_trans (by exact_mod_cast hkN) hNY))
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast, ← hsplit, ih hm1 hmN]
        have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hsub, sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1)]
        have hmeq : m - 1 + 1 = m := by omega
        rw [hmeq]
  have hsplit_all : ∫ t in (1 : ℝ)..Y, f t =
      (∫ t in (1 : ℝ)..(N : ℝ), f t) + ∫ t in (N : ℝ)..Y, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int 1 N le_rfl (by exact_mod_cast hN1) hNY)
      (hf_int N Y (by exact_mod_cast hN1) hNY le_rfl)).symm
  -- Unit interval bounds
  have hunit_le : ∀ a ∈ Finset.Icc 1 (N - 1),
      f ((a : ℝ) + 1) ≤ ∫ t in (a : ℝ)..((a : ℝ) + 1), f t ∧
      ∫ t in (a : ℝ)..((a : ℝ) + 1), f t ≤ f (a : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have haN : a + 1 ≤ N := by have := (mem_Icc.mp ha).2; omega
    have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have ha1Y : (a : ℝ) + 1 ≤ Y := le_trans (by exact_mod_cast haN) hNY
    have hint_a := hf_int a (a + 1) haR1 (by linarith) ha1Y
    constructor
    · have hconst : ∫ _ in (a : ℝ)..((a : ℝ) + 1), f ((a : ℝ) + 1) = f ((a : ℝ) + 1) := by
        simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_a ?_
      intro t ht
      exact hf_anti ⟨le_trans haR1 ht.1, le_trans ht.2 ha1Y⟩ ⟨by linarith, ha1Y⟩ ht.2
    · have hconst : ∫ _ in (a : ℝ)..((a : ℝ) + 1), f (a : ℝ) = f (a : ℝ) := by
        simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) hint_a intervalIntegrable_const ?_
      intro t ht
      exact hf_anti ⟨haR1, by linarith⟩ ⟨le_trans haR1 ht.1, le_trans ht.2 ha1Y⟩ ht.1
  have htail_nn : 0 ≤ ∫ t in (N : ℝ)..Y, f t := by
    refine intervalIntegral.integral_nonneg hNY fun t ht => ?_
    exact hf_nonneg t ⟨le_trans (by exact_mod_cast hN1) ht.1, ht.2⟩
  have htail_le : ∫ t in (N : ℝ)..Y, f t ≤ f (N : ℝ) := by
    have hconst : ∫ _ in (N : ℝ)..Y, f (N : ℝ) = (Y - (N : ℝ)) * f (N : ℝ) := by
      simp [smul_eq_mul]
    have h1 : ∫ t in (N : ℝ)..Y, f t ≤ ∫ _ in (N : ℝ)..Y, f (N : ℝ) := by
      refine intervalIntegral.integral_mono_on hNY (hf_int N Y (by exact_mod_cast hN1) hNY le_rfl)
        intervalIntegrable_const fun t ht => ?_
      exact hf_anti ⟨by exact_mod_cast hN1, hNY⟩ ⟨le_trans (by exact_mod_cast hN1) ht.1, ht.2⟩ ht.1
    rw [hconst] at h1
    have hfn_nn : 0 ≤ f (N : ℝ) := hf_nonneg N ⟨by exact_mod_cast hN1, hNY⟩
    nlinarith
  have hlow : ∫ t in (1 : ℝ)..Y, f t ≤ ∑ a ∈ Finset.Icc 1 N, f (a : ℝ) := by
    rw [hsplit_all, hint_steps N hN1 le_rfl]
    have hsum_N : ∑ a ∈ Finset.Icc 1 N, f (a : ℝ) =
        (∑ a ∈ Finset.Icc 1 (N - 1), f (a : ℝ)) + f (N : ℝ) := by
      have hNeq : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hNeq, sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1)]
      rw [← hNeq]
    rw [hsum_N]
    exact add_le_add (sum_le_sum fun a ha => (hunit_le a ha).2) htail_le
  have hup : ∑ a ∈ Finset.Icc 1 N, f (a : ℝ) ≤ f 1 + ∫ t in (1 : ℝ)..Y, f t := by
    have hsum_shift : ∀ M : ℕ, 1 ≤ M → ∑ a ∈ Finset.Icc 1 M, f (a : ℝ) =
        f 1 + ∑ a ∈ Finset.Icc 1 (M - 1), f ((a : ℝ) + 1) := by
      intro M
      induction M with
      | zero => intro h; omega
      | succ m ih =>
        intro _
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := by omega
          rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih hm1]
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1)]
          have hmeq : m - 1 + 1 = m := by omega
          rw [hmeq]
          push_cast; ring
    rw [hsum_shift N hN1, hsplit_all, hint_steps N hN1 le_rfl]
    have hsum_le : ∑ a ∈ Finset.Icc 1 (N - 1), f ((a : ℝ) + 1) ≤
        ∑ a ∈ Finset.Icc 1 (N - 1), ∫ t in (a : ℝ)..((a : ℝ) + 1), f t :=
      sum_le_sum fun a ha => (hunit_le a ha).1
    linarith
  have hf1 : f 1 = (log Y) ^ r := by simp [f]
  rw [hf1] at hup
  rw [abs_le]
  constructor <;> linarith

private lemma harmSum_step {f : ArithmeticFunction ℕ} {r : ℕ} {C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hf : ∀ Y : ℝ, 1 ≤ Y →
      |harmSum (fun n => (f n : ℝ)) Y - (log Y) ^ r / (Nat.factorial r : ℝ)| ≤
        C * (log Y + 1) ^ (r - 1)) :
    ∀ Y : ℝ, 1 ≤ Y →
      |harmSum (fun n => ((zeta * f) n : ℝ)) Y -
        (log Y) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ)| ≤
        (C + 1) * (log Y + 1) ^ r := by
  intro Y hY
  rw [harmSum_zeta_mul f (by linarith)]
  have hlog_nn : 0 ≤ log Y := log_nonneg hY
  have hfac : ((Nat.factorial (r + 1) : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (Nat.factorial r : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hmain_split :
      (∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) * harmSum (fun b => (f b : ℝ)) (Y / a)) -
        (log Y) ^ (r + 1) / (Nat.factorial (r + 1) : ℝ) =
      (∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) *
          (harmSum (fun b => (f b : ℝ)) (Y / a) - (log (Y / a)) ^ r / (Nat.factorial r : ℝ))) +
      (1 / (Nat.factorial r : ℝ)) *
        ((∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (log (Y / a)) ^ r / (a : ℝ)) -
          (log Y) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) := by
    rw [hfac, mul_sub, mul_sum]
    simp_rw [mul_sub, sum_sub_distrib]
    have hsum_eq : ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) * ((log (Y / a)) ^ r / (Nat.factorial r : ℝ)) =
        ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (Nat.factorial r : ℝ)) * ((log (Y / a)) ^ r / (a : ℝ)) := by
      refine sum_congr rfl fun a _ => by ring
    rw [hsum_eq]
    have hconst : (1 / (Nat.factorial r : ℝ)) * ((log Y) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) =
        (log Y) ^ (r + 1) / (((r + 1 : ℕ) : ℝ) * (Nat.factorial r : ℝ)) := by ring
    rw [hconst]
    ring
  rw [hmain_split]
  have herr1 : |∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) *
      (harmSum (fun b => (f b : ℝ)) (Y / a) - (log (Y / a)) ^ r / (Nat.factorial r : ℝ))| ≤
      C * (log Y + 1) ^ r := by
    calc |∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) *
            (harmSum (fun b => (f b : ℝ)) (Y / a) - (log (Y / a)) ^ r / (Nat.factorial r : ℝ))|
        ≤ ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, |(1 / (a : ℝ)) *
            (harmSum (fun b => (f b : ℝ)) (Y / a) - (log (Y / a)) ^ r / (Nat.factorial r : ℝ))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) * (C * (log Y + 1) ^ (r - 1)) := by
          refine sum_le_sum fun a ha => ?_
          have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
          have haY : a ≤ ⌊Y⌋₊ := (mem_Icc.mp ha).2
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
          have hYa : 1 ≤ Y / (a : ℝ) := by
            rw [one_le_div ha_pos]
            exact le_trans (by exact_mod_cast haY) (Nat.floor_le (by linarith))
          have hlog_le : log (Y / a) ≤ log Y := by
            apply log_le_log (by linarith)
            exact div_le_self (by linarith) (by exact_mod_cast ha1)
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (a : ℝ))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |harmSum (fun b => (f b : ℝ)) (Y / a) - (log (Y / a)) ^ r / (Nat.factorial r : ℝ)|
              ≤ C * (log (Y / a) + 1) ^ (r - 1) := hf (Y / a) hYa
            _ ≤ C * (log Y + 1) ^ (r - 1) := by
                refine mul_le_mul_of_nonneg_left ?_ hC
                exact pow_le_pow_left₀ (by linarith [log_nonneg hYa]) (by linarith) _
      _ = (C * (log Y + 1) ^ (r - 1)) * harmSum (fun _ => (1 : ℝ)) Y := by
          rw [← sum_mul, mul_comm]; rfl
      _ ≤ (C * (log Y + 1) ^ (r - 1)) * (log Y + 1) := by
          have h1 := (abs_le.mp (harmSum_one_bound hY)).2
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C * (log Y + 1) ^ r := by
          cases r with
          | zero => omega
          | succ k => simp [pow_succ]; ring
  have herr2 : |(1 / (Nat.factorial r : ℝ)) *
      ((∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (log (Y / a)) ^ r / (a : ℝ)) -
        (log Y) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))| ≤ (log Y + 1) ^ r := by
    have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by
      exact_mod_cast Nat.factorial_pos r
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.factorial r : ℝ))]
    calc (1 / (Nat.factorial r : ℝ)) *
            |(∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (log (Y / a)) ^ r / (a : ℝ)) -
              (log Y) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)|
        ≤ 1 * (log Y) ^ r := by
          refine mul_le_mul ?_ (sum_log_sub_pow_div_approx r hY) (abs_nonneg _) zero_le_one
          exact div_le_one_of_le₀ hfac_ge1 (by positivity)
      _ = (log Y) ^ r := one_mul _
      _ ≤ (log Y + 1) ^ r := pow_le_pow_left₀ hlog_nn (by linarith) r
  calc _ ≤ |∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (a : ℝ)) *
              (harmSum (fun b => (f b : ℝ)) (Y / a) - (log (Y / a)) ^ r / (Nat.factorial r : ℝ))| +
            |(1 / (Nat.factorial r : ℝ)) *
              ((∑ a ∈ Finset.Icc 1 ⌊Y⌋₊, (log (Y / a)) ^ r / (a : ℝ)) -
                (log Y) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))| := abs_add_le _ _
    _ ≤ C * (log Y + 1) ^ r + (log Y + 1) ^ r := add_le_add herr1 herr2
    _ = (C + 1) * (log Y + 1) ^ r := by ring

private lemma harmSum_d4_bound {Y : ℝ} (hY : 1 ≤ Y) :
    |harmSum (fun n => (d4 n : ℝ)) Y - (log Y) ^ 4 / 24| ≤ 4 * (log Y + 1) ^ 3 := by
  have h1 : ∀ y : ℝ, 1 ≤ y →
      |harmSum (fun n => ((zeta : ArithmeticFunction ℕ) n : ℝ)) y -
        (log y) ^ 1 / (Nat.factorial 1 : ℝ)| ≤ 1 * (log y + 1) ^ (1 - 1) := by
    intro y hy
    have heq : harmSum (fun n => ((zeta : ArithmeticFunction ℕ) n : ℝ)) y =
        harmSum (fun _ => (1 : ℝ)) y := by
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      simp [zeta_apply, hn0]
    rw [heq]
    simpa using harmSum_one_bound hy
  have h2 : ∀ y : ℝ, 1 ≤ y →
      |harmSum (fun n => (d2 n : ℝ)) y - (log y) ^ 2 / (Nat.factorial 2 : ℝ)| ≤
        (1 + 1) * (log y + 1) ^ (2 - 1) := by
    rw [d2_eq_zeta_mul_zeta]
    exact harmSum_step (r := 1) (by omega) (by norm_num) h1
  have h3 : ∀ y : ℝ, 1 ≤ y →
      |harmSum (fun n => (d3 n : ℝ)) y - (log y) ^ 3 / (Nat.factorial 3 : ℝ)| ≤
        ((1 + 1) + 1) * (log y + 1) ^ (3 - 1) :=
    harmSum_step (r := 2) (by omega) (by norm_num) h2
  have h4 := harmSum_step (r := 3) (by omega) (by norm_num) h3 Y hY
  have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac4] at h4
  have hC : ((1 + 1 : ℝ) + 1) + 1 = 4 := by norm_num
  rw [hC] at h4
  exact h4

/- ### Section 3: Möbius Reciprocal-Square Limit `∑ μ(k)/k² → 6/π²` -/

private lemma summable_one_div_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

private lemma tendsto_sum_one_div_sq :
    Tendsto (fun K : ℕ => ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := hasSum_zeta_two.tendsto_sum_nat
  have heq : ∀ K : ℕ, ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 =
      ∑ m ∈ range (K + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
    intro K
    rw [sum_range_eq_add_Ico _ (by omega : 0 < K + 1)]
    have hset : Finset.Icc 1 K = Ico 1 (K + 1) := by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [hset]
    simp
  simp_rw [heq]
  exact h.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_sum_moebius_div_sq :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let M : ℕ → ℝ := fun K => ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / (k : ℝ) ^ 2
  let Z : ℕ → ℝ := fun K => ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2
  have hZ_lim : Tendsto Z atTop (𝓝 (Real.pi ^ 2 / 6)) := tendsto_sum_one_div_sq
  have hpi2 : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  -- Show M K * Z K -> 1
  have hprod_lim : Tendsto (fun K : ℕ => M K * Z K) atTop (𝓝 1) := by
    have hdiff_bound : ∀ K : ℕ, 1 ≤ K →
        |M K * Z K - 1| ≤
          2 * (Real.pi ^ 2 / 6) *
            ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro K hK
      have hprod_eq : M K * Z K =
          ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
        dsimp only [M, Z]
        rw [sum_mul]
        simp_rw [mul_sum]
        rw [← sum_product']
        refine sum_congr rfl fun p _ => by ring
      rw [hprod_eq]
      let P := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
      let Ple := P.filter (fun p => p.1 * p.2 ≤ K)
      let Pgt := P.filter (fun p => ¬ p.1 * p.2 ≤ K)
      rw [← sum_filter_add_sum_filter_not P (fun p => p.1 * p.2 ≤ K)]
      have hPle_eq : ∑ p ∈ Ple, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) = 1 := by
        have hbij : ∑ p ∈ Ple, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
            ∑ n ∈ Finset.Icc 1 K, (1 / (n : ℝ) ^ 2) * ∑ d ∈ n.divisors, (μ d : ℝ) := by
          simp_rw [mul_sum]
          have hsig : (∑ n ∈ Finset.Icc 1 K, ∑ d ∈ n.divisors, (1 / (n : ℝ) ^ 2) * (μ d : ℝ)) =
              ∑ p ∈ (Finset.Icc 1 K).sigma (fun n => n.divisors), (1 / (p.1 : ℝ) ^ 2) * (μ p.2 : ℝ) :=
            (sum_sigma (Finset.Icc 1 K) (fun n => n.divisors)
              (fun p => (1 / (p.1 : ℝ) ^ 2) * (μ p.2 : ℝ))).symm
          rw [hsig]
          refine sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
          · rintro ⟨a, b⟩ hp
            simp only [Ple, P, mem_filter, mem_product, mem_Icc] at hp
            simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
            refine ⟨⟨by nlinarith, hp.2⟩, dvd_mul_right a b, by nlinarith⟩
          · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
            simp only [Ple, P, mem_filter, mem_product, mem_Icc] at hp₁ hp₂
            have hmul : a₁ * b₁ = a₂ * b₂ := congrArg Sigma.fst h
            have ha : a₁ = a₂ := by simpa using congrArg Sigma.snd h
            subst ha
            have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a₁) hmul
            subst hb; rfl
          · rintro ⟨n, d⟩ hp
            simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp
            obtain ⟨⟨hn1, hnK⟩, hdn, hn0⟩ := hp
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
            have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
            refine ⟨(d, n / d), ?_, ?_⟩
            · simp only [Ple, P, mem_filter, mem_product, mem_Icc]
              exact ⟨⟨⟨hd_pos, le_trans (Nat.le_of_dvd (by omega) hdn) hnK⟩,
                ⟨hq_pos, le_trans (Nat.div_le_self n d) hnK⟩⟩, by rw [Nat.mul_div_cancel' hdn]; exact hnK⟩
            · simp [Nat.mul_div_cancel' hdn]
          · rintro ⟨a, b⟩ _
            push_cast; ring
        rw [hbij, sum_eq_single 1]
        · simp
        · intro n hn hn1
          have hmu0 : (∑ d ∈ n.divisors, (μ d : ℝ)) = 0 := by
            have hz := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ))
              moebius_mul_coe_zeta
            rw [coe_mul_zeta_apply, one_apply, if_neg hn1] at hz
            simpa using hz
          rw [hmu0, mul_zero]
        · intro h; exact absurd (mem_Icc.mpr ⟨le_rfl, hK⟩) h
      rw [hPle_eq, add_sub_cancel_left]
      have hmu_le : ∀ k : ℕ, |(μ k : ℝ)| ≤ 1 := by
        intro k
        have h1 : |μ k| ≤ 1 := by
          by_cases hsf : Squarefree k
          · rw [moebius_apply_of_squarefree hsf]; simp
          · rw [moebius_eq_zero_of_not_squarefree hsf]; simp
        exact_mod_cast h1
      have hPgt_sub : Pgt ⊆ (Finset.Icc (Nat.sqrt K + 1) K ×ˢ Finset.Icc 1 K) ∪
          (Finset.Icc 1 K ×ˢ Finset.Icc (Nat.sqrt K + 1) K) := by
        intro p hp
        simp only [Pgt, P, mem_filter, mem_product, mem_Icc, not_le] at hp
        simp only [mem_union, mem_product, mem_Icc]
        by_cases h1 : Nat.sqrt K + 1 ≤ p.1
        · exact Or.inl ⟨⟨h1, hp.1.1.2⟩, hp.1.2⟩
        · refine Or.inr ⟨hp.1.1, ⟨?_, hp.1.2.2⟩⟩
          by_contra h2
          have hle1 : p.1 ≤ Nat.sqrt K := by omega
          have hle2 : p.2 ≤ Nat.sqrt K := by omega
          have hmul : p.1 * p.2 ≤ Nat.sqrt K * Nat.sqrt K := Nat.mul_le_mul hle1 hle2
          have hsq : Nat.sqrt K * Nat.sqrt K ≤ K := Nat.sqrt_le K
          omega
      have hZ_le : Z K ≤ Real.pi ^ 2 / 6 := by
        rw [← hasSum_zeta_two.tsum_eq]
        exact Summable.sum_le_tsum (Finset.Icc 1 K) (fun _ _ => by positivity) summable_one_div_sq
      calc |∑ p ∈ Pgt, (μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)|
          ≤ ∑ p ∈ Pgt, |(μ p.1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Pgt, (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by
            refine sum_le_sum fun p _ => ?_
            rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)]
            exact div_le_div_of_nonneg_right (hmu_le p.1) (by positivity)
        _ ≤ ∑ p ∈ (Finset.Icc (Nat.sqrt K + 1) K ×ˢ Finset.Icc 1 K) ∪
              (Finset.Icc 1 K ×ˢ Finset.Icc (Nat.sqrt K + 1) K),
              (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
            sum_le_sum_of_subset_of_nonneg hPgt_sub (fun _ _ _ => by positivity)
        _ ≤ (∑ p ∈ Finset.Icc (Nat.sqrt K + 1) K ×ˢ Finset.Icc 1 K,
              (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) +
            (∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc (Nat.sqrt K + 1) K,
              (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) := by
            have hu := sum_union_inter
              (s₁ := Finset.Icc (Nat.sqrt K + 1) K ×ˢ Finset.Icc 1 K)
              (s₂ := Finset.Icc 1 K ×ˢ Finset.Icc (Nat.sqrt K + 1) K)
              (f := fun p : ℕ × ℕ => (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2))
            have hinter_nn : 0 ≤ ∑ p ∈ (Finset.Icc (Nat.sqrt K + 1) K ×ˢ Finset.Icc 1 K) ∩
                (Finset.Icc 1 K ×ˢ Finset.Icc (Nat.sqrt K + 1) K),
                (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
              sum_nonneg fun _ _ => by positivity
            linarith
        _ = 2 * Z K * ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2 := by
            have h1 : ∑ p ∈ Finset.Icc (Nat.sqrt K + 1) K ×ˢ Finset.Icc 1 K,
                (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
                (∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2) * Z K := by
              rw [sum_product, sum_mul]
              refine sum_congr rfl fun k _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun m _ => by ring
            have h2 : ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc (Nat.sqrt K + 1) K,
                (1 : ℝ) / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) =
                Z K * (∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2) := by
              rw [sum_product, sum_mul]
              refine sum_congr rfl fun m _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun k _ => by ring
            rw [h1, h2]; ring
        _ ≤ 2 * (Real.pi ^ 2 / 6) * ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2 := by
            have hnn : 0 ≤ ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2 :=
              sum_nonneg fun _ _ => by positivity
            nlinarith
    have htail_lim : Tendsto (fun K : ℕ =>
        ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
      have hdiff : ∀ K : ℕ,
          ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2 = Z K - Z (Nat.sqrt K) := by
        intro K
        have hle : Nat.sqrt K ≤ K := Nat.sqrt_le_self K
        have hsplit : Z K = Z (Nat.sqrt K) + ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2 := by
          dsimp only [Z]
          rw [← sum_union]
          · congr 1
            ext k
            simp only [mem_Icc, mem_union]
            omega
          · rw [disjoint_left]
            intro k hk1 hk2
            simp only [mem_Icc] at hk1 hk2
            omega
        linarith
      simp_rw [hdiff]
      have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b ^ 2, fun n hn => ?_⟩
        rw [Nat.le_sqrt, ← sq]
        exact hn
      have hsub := hZ_lim.sub (hZ_lim.comp hsqrt_top)
      simpa using hsub
    have hbound_lim : Tendsto (fun K : ℕ =>
        2 * (Real.pi ^ 2 / 6) * ∑ k ∈ Finset.Icc (Nat.sqrt K + 1) K, (1 : ℝ) / (k : ℝ) ^ 2)
        atTop (𝓝 0) := by
      simpa using htail_lim.const_mul (2 * (Real.pi ^ 2 / 6))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hbound_lim ε hε
    refine ⟨max N₁ 1, fun K hK => ?_⟩
    rw [dist_eq]
    have h1 := hdiff_bound K (le_trans (le_max_right _ _) hK)
    have h2 := hN₁ K (le_trans (le_max_left _ _) hK)
    rw [dist_eq, sub_zero, abs_of_nonneg (by
      refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))] at h2
    exact lt_of_le_of_lt h1 h2
  have hdiv := hprod_lim.div hZ_lim hpi2
  have hlim_val : (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 := by field_simp [pi_ne_zero]
  rw [hlim_val] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hZpos : 0 < Z K := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 K := mem_Icc.mpr ⟨le_rfl, hK⟩
    have hle : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 ≤ Z K :=
      single_le_sum (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2)
        (fun _ _ => by positivity) h1mem
    norm_num at hle
    linarith
  exact mul_div_cancel_right₀ (M K) hZpos.ne'

/- ### Section 4: Assembly of `RiemannZetaMoments.moment_isEquiv-83.R1.H3` -/

private lemma sum_d2sq_eq_sum_moebius_harmSum_d4 {X : ℝ} (hX : 0 ≤ X) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (Nat.sqrt ⌊X⌋₊),
        ((μ k : ℝ) / (k : ℝ) ^ 2) * harmSum (fun m => (d4 m : ℝ)) (X / (k : ℝ) ^ 2) := by
  have hstep : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ((sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ) =
        ∑ d ∈ n.divisors,
          (if (Nat.sqrt d) ^ 2 = d then (μ (Nat.sqrt d) : ℝ) else 0) * (d4 (n / d) : ℝ) / (n : ℝ) := by
    intro n _
    rw [d2_sq_eq_sum_moebius_d4 n, sum_div]
  rw [sum_congr rfl hstep]
  unfold harmSum
  simp_rw [mul_sum]
  let S := ((Finset.Icc 1 ⌊X⌋₊).sigma (fun n => n.divisors)).filter (fun p => (Nat.sqrt p.2) ^ 2 = p.2)
  let T := (Finset.Icc 1 (Nat.sqrt ⌊X⌋₊)).sigma (fun k => Finset.Icc 1 ⌊X / (k : ℝ) ^ 2⌋₊)
  have hL : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ n.divisors,
        (if (Nat.sqrt d) ^ 2 = d then (μ (Nat.sqrt d) : ℝ) else 0) * (d4 (n / d) : ℝ) / (n : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).sigma (fun n => n.divisors),
        (if (Nat.sqrt p.2) ^ 2 = p.2 then (μ (Nat.sqrt p.2) : ℝ) else 0) * (d4 (p.1 / p.2) : ℝ) / (p.1 : ℝ) :=
    (sum_sigma (Finset.Icc 1 ⌊X⌋₊) (fun n => n.divisors)
      (fun p => (if (Nat.sqrt p.2) ^ 2 = p.2 then (μ (Nat.sqrt p.2) : ℝ) else 0) * (d4 (p.1 / p.2) : ℝ) / (p.1 : ℝ))).symm
  have hR : (∑ k ∈ Finset.Icc 1 (Nat.sqrt ⌊X⌋₊), ∑ m ∈ Finset.Icc 1 ⌊X / (k : ℝ) ^ 2⌋₊,
        ((μ k : ℝ) / (k : ℝ) ^ 2) * ((d4 m : ℝ) / (m : ℝ))) =
      ∑ p ∈ T, ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((d4 p.2 : ℝ) / (p.2 : ℝ)) :=
    (sum_sigma (Finset.Icc 1 (Nat.sqrt ⌊X⌋₊)) (fun k => Finset.Icc 1 ⌊X / (k : ℝ) ^ 2⌋₊)
      (fun p => ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((d4 p.2 : ℝ) / (p.2 : ℝ)))).symm
  rw [hL, hR]
  have hfilter : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).sigma (fun n => n.divisors),
      (if (Nat.sqrt p.2) ^ 2 = p.2 then (μ (Nat.sqrt p.2) : ℝ) else 0) * (d4 (p.1 / p.2) : ℝ) / (p.1 : ℝ) =
      ∑ p ∈ S, (μ (Nat.sqrt p.2) : ℝ) * (d4 (p.1 / p.2) : ℝ) / (p.1 : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hfilter]
  refine sum_bij (fun p _ => ⟨Nat.sqrt p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [S, mem_filter, mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    obtain ⟨⟨⟨hn1, hnX⟩, hdn, hn0⟩, hsq⟩ := hp
    set k := Nat.sqrt d
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      rw [hk0, zero_pow (by norm_num)] at hsq; omega
    have hk_le : k ≤ Nat.sqrt ⌊X⌋₊ := by
      rw [Nat.le_sqrt, ← sq, hsq]
      exact le_trans (Nat.le_of_dvd (by omega) hdn) hnX
    have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
    have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast (by positivity : 0 < k ^ 2)
    have hm_le : n / d ≤ ⌊X / (k : ℝ) ^ 2⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg hX hk2_pos.le), le_div_iff₀ hk2_pos]
      have hmul : ((n / d : ℕ) : ℝ) * (k : ℝ) ^ 2 = (n : ℝ) := by
        have hnat : (n / d) * k ^ 2 = n := by rw [hsq]; exact Nat.div_mul_cancel hdn
        exact_mod_cast hnat
      rw [hmul]
      exact (Nat.le_floor_iff hX).mp hnX
    simp only [T, mem_sigma, mem_Icc]
    exact ⟨⟨hk_pos, hk_le⟩, ⟨hm_pos, hm_le⟩⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ h
    simp only [S, mem_filter, mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    have hk : Nat.sqrt d₁ = Nat.sqrt d₂ := congrArg Sigma.fst h
    have hd : d₁ = d₂ := by rw [← hp₁.2, ← hp₂.2, hk]
    subst hd
    have hm : n₁ / d₁ = n₂ / d₁ := by simpa using congrArg Sigma.snd h
    have hn : n₁ = n₂ := by
      rw [← Nat.div_mul_cancel hp₁.1.2.1, ← Nat.div_mul_cancel hp₂.1.2.1, hm]
    subst hn; rfl
  · rintro ⟨k, m⟩ hp
    simp only [T, mem_sigma, mem_Icc] at hp
    obtain ⟨⟨hk1, hkX⟩, ⟨hm1, hmX⟩⟩ := hp
    have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast (by positivity : 0 < k ^ 2)
    have hprodX : k ^ 2 * m ≤ ⌊X⌋₊ := by
      rw [Nat.le_floor_iff hX]
      have h1 : (m : ℝ) ≤ X / (k : ℝ) ^ 2 := (Nat.le_floor_iff (div_nonneg hX hk2_pos.le)).mp hmX
      have h2 := (le_div_iff₀ hk2_pos).mp h1
      push_cast; linarith
    refine ⟨⟨k ^ 2 * m, k ^ 2⟩, ?_, ?_⟩
    · simp only [S, mem_filter, mem_sigma, mem_Icc, Nat.mem_divisors]
      refine ⟨⟨⟨by nlinarith, hprodX⟩, dvd_mul_right (k ^ 2) m, by nlinarith⟩, by rw [Nat.sqrt_eq']⟩
    · have hdiv : k ^ 2 * m / k ^ 2 = m := Nat.mul_div_cancel_left m (by positivity)
      simp [Nat.sqrt_eq', hdiv]
  · rintro ⟨n, d⟩ hp
    simp only [S, mem_filter, mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    have hnat : (Nat.sqrt d) ^ 2 * (n / d) = n := by
      rw [hp.2]; exact Nat.mul_div_cancel' hp.1.2.1
    have hreal : ((Nat.sqrt d : ℕ) : ℝ) ^ 2 * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hnat
    rw [← hreal]
    ring

private lemma summable_log_div_sq : Summable (fun k : ℕ => log (k : ℝ) / (k : ℝ) ^ 2) := by
  have hsum32 : Summable (fun k : ℕ => (2 : ℝ) * (1 / (k : ℝ) ^ ((3 : ℝ) / 2))) :=
    (summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum32
  · cases k with
    | zero => simp
    | succ m => exact div_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))) (by positivity)
  · cases k with
    | zero => simp
    | succ m =>
      have hkpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog : log ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsqrt_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := rpow_pos_of_pos hkpos _
        have h1 := log_le_sub_one_of_pos hsqrt_pos
        rw [log_rpow hkpos] at h1
        linarith
      have hrpow : ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
          ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← rpow_add hkpos]
        norm_num
      calc log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2
          ≤ (2 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) / ((m + 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog (by positivity)
        _ = 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
            rw [← hrpow]
            have h1 : ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hkpos _).ne'
            have h2 : ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hkpos _).ne'
            field_simp [h1, h2]

private theorem main_H3 : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H3 := by
  rw [OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H3, Asymptotics.isEquivalent_iff_tendsto_one]
  · let C_log : ℝ := ∑' k : ℕ, log (k : ℝ) / (k : ℝ) ^ 2
    let C_sq : ℝ := Real.pi ^ 2 / 6
    let M : ℕ → ℝ := fun K => ∑ k ∈ Finset.Icc 1 K, (μ k : ℝ) / (k : ℝ) ^ 2
    have hM_lim : Tendsto (fun X : ℝ => M (Nat.sqrt ⌊X⌋₊)) atTop (𝓝 (6 / Real.pi ^ 2)) := by
      have hfloor : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨(b : ℝ), fun X hX => (Nat.le_floor_iff (le_trans (Nat.cast_nonneg b) hX)).mpr hX⟩
      have hsqrt : Tendsto Nat.sqrt atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨b ^ 2, fun n hn => by rw [Nat.le_sqrt, ← sq]; exact hn⟩
      exact tendsto_sum_moebius_div_sq.comp (hsqrt.comp hfloor)
    have herr_lim : Tendsto (fun X : ℝ =>
        (4 * C_sq + C_log) * (log X + 1) ^ 3 / (log X) ^ 4) atTop (𝓝 0) := by
      have hinv : Tendsto (fun X : ℝ => 1 / log X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_atTop
      have h1 : Tendsto (fun X : ℝ => (1 + 1 / log X) ^ 3) atTop (𝓝 1) := by
        have := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 3
        simpa using this
      have h2 : Tendsto (fun X : ℝ => (4 * C_sq + C_log) * (1 + 1 / log X) ^ 3 * (1 / log X))
          atTop (𝓝 0) := by
        have := ((h1.const_mul (4 * C_sq + C_log)).mul hinv)
        simpa using this
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (exp 1)] with X hX
      have hlog_pos : 0 < log X := by
        have := log_lt_log (exp_pos 1) hX
        rw [log_exp] at this; linarith
      field_simp [hlog_pos.ne']
    have hmain_lim : Tendsto (fun X : ℝ => (M (Nat.sqrt ⌊X⌋₊) / 24) / (1 / (4 * Real.pi ^ 2)))
        atTop (𝓝 1) := by
      have h1 := (hM_lim.div_const 24).div_const (1 / (4 * Real.pi ^ 2))
      have hval : (6 / Real.pi ^ 2 / 24) / (1 / (4 * Real.pi ^ 2)) = 1 := by
        field_simp [pi_ne_zero]; norm_num
      rwa [hval] at h1
    have herr_scaled : Tendsto (fun X : ℝ =>
        ((4 * C_sq + C_log) * (log X + 1) ^ 3 / (log X) ^ 4) / (1 / (4 * Real.pi ^ 2)))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) / (1 / (4 * Real.pi ^ 2)) = 0 := zero_div _
      rw [← h0]
      exact herr_lim.div_const (1 / (4 * Real.pi ^ 2))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hmain_lim (ε / 2) (by linarith)
    obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp herr_scaled (ε / 2) (by linarith)
    refine ⟨max (max X₁ X₂) (exp 1), fun X hX => ?_⟩
    have hXe : exp 1 ≤ X := le_trans (le_max_right _ _) hX
    have hX1 : 1 ≤ X := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) hXe
    have hlog1 : 1 ≤ log X := by
      have := log_le_log (exp_pos 1) hXe
      rwa [log_exp] at this
    have hlog_pos : 0 < log X := by linarith
    have hden_pos : 0 < (1 / (4 * Real.pi ^ 2)) * log X ^ 4 := by positivity
    -- Bound |∑ d(n)^2/n - (M K / 24) * (log X)^4|
    set K := Nat.sqrt ⌊X⌋₊
    have hdiff : |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ)) -
        (M K / 24) * log X ^ 4| ≤ (4 * C_sq + C_log) * (log X + 1) ^ 3 := by
      rw [sum_d2sq_eq_sum_moebius_harmSum_d4 (by linarith)]
      have hrew : (M K / 24) * log X ^ 4 =
          ∑ k ∈ Finset.Icc 1 K, ((μ k : ℝ) / (k : ℝ) ^ 2) * (log X ^ 4 / 24) := by
        dsimp only [M]
        rw [sum_div, sum_mul]
        refine sum_congr rfl fun k _ => by ring
      rw [hrew, ← sum_sub_distrib]
      have hmu_le : ∀ k : ℕ, |(μ k : ℝ)| ≤ 1 := by
        intro k
        have h1 : |μ k| ≤ 1 := by
          by_cases hsf : Squarefree k
          · rw [moebius_apply_of_squarefree hsf]; simp
          · rw [moebius_eq_zero_of_not_squarefree hsf]; simp
        exact_mod_cast h1
      calc |∑ k ∈ Finset.Icc 1 K,
              (((μ k : ℝ) / (k : ℝ) ^ 2) * harmSum (fun m => (d4 m : ℝ)) (X / (k : ℝ) ^ 2) -
                ((μ k : ℝ) / (k : ℝ) ^ 2) * (log X ^ 4 / 24))|
          ≤ ∑ k ∈ Finset.Icc 1 K,
              |((μ k : ℝ) / (k : ℝ) ^ 2) *
                (harmSum (fun m => (d4 m : ℝ)) (X / (k : ℝ) ^ 2) - log X ^ 4 / 24)| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
            rw [← mul_sub]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ) ^ 2) *
              (4 * (log X + 1) ^ 3 + log (k : ℝ) * (log X + 1) ^ 3) := by
            refine sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
            have hkK : k ≤ K := (mem_Icc.mp hk).2
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have hk2_le_X : (k : ℝ) ^ 2 ≤ X := by
              have hnat : k ^ 2 ≤ ⌊X⌋₊ := by
                have := Nat.mul_le_mul hkK hkK
                rw [← sq] at this
                exact le_trans this (Nat.sqrt_le ⌊X⌋₊)
              exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by linarith))
            have hXk : 1 ≤ X / (k : ℝ) ^ 2 := (one_le_div (by positivity)).mpr hk2_le_X
            rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
            refine mul_le_mul (div_le_div_of_nonneg_right (hmu_le k) (by positivity)) ?_
              (abs_nonneg _) (by positivity)
            have h4b := harmSum_d4_bound hXk
            have hlog_sub : log (X / (k : ℝ) ^ 2) = log X - 2 * log (k : ℝ) := by
              rw [log_div (by linarith) (by positivity), log_pow]; ring
            have hlog_k_nn : 0 ≤ log (k : ℝ) := log_nonneg (by exact_mod_cast hk1)
            have hlog_sub_nn : 0 ≤ log X - 2 * log (k : ℝ) := by
              rw [← hlog_sub]; exact log_nonneg hXk
            have hpow_diff : |(log (X / (k : ℝ) ^ 2)) ^ 4 / 24 - log X ^ 4 / 24| ≤
                log (k : ℝ) * (log X + 1) ^ 3 := by
              rw [hlog_sub]
              set a := log X
              set b := 2 * log (k : ℝ)
              have hab_le : a - b ≤ a := by linarith
              have hdiff_eq : a ^ 4 - (a - b) ^ 4 =
                  b * (a ^ 3 + a ^ 2 * (a - b) + a * (a - b) ^ 2 + (a - b) ^ 3) := by ring
              have hnn : 0 ≤ a ^ 4 - (a - b) ^ 4 := by
                have := pow_le_pow_left₀ hlog_sub_nn hab_le 4; linarith
              have hub : a ^ 4 - (a - b) ^ 4 ≤ 4 * b * a ^ 3 := by
                rw [hdiff_eq]
                have h1 : a ^ 2 * (a - b) ≤ a ^ 3 := by nlinarith
                have h2 : a * (a - b) ^ 2 ≤ a ^ 3 := by
                  have : (a - b) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hlog_sub_nn hab_le 2
                  nlinarith
                have h3 : (a - b) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hlog_sub_nn hab_le 3
                nlinarith
              rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24),
                abs_sub_comm, abs_of_nonneg hnn]
              have ha3 : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ hlog_pos.le (by linarith) 3
              nlinarith
            have hlog_mono : log (X / (k : ℝ) ^ 2) + 1 ≤ log X + 1 := by
              rw [hlog_sub]; linarith
            have h4b' : |harmSum (fun m => (d4 m : ℝ)) (X / (k : ℝ) ^ 2) -
                (log (X / (k : ℝ) ^ 2)) ^ 4 / 24| ≤ 4 * (log X + 1) ^ 3 := by
              refine h4b.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              exact pow_le_pow_left₀ (by linarith [log_nonneg hXk]) hlog_mono 3
            calc |harmSum (fun m => (d4 m : ℝ)) (X / (k : ℝ) ^ 2) - log X ^ 4 / 24|
                = |(harmSum (fun m => (d4 m : ℝ)) (X / (k : ℝ) ^ 2) -
                      (log (X / (k : ℝ) ^ 2)) ^ 4 / 24) +
                    ((log (X / (k : ℝ) ^ 2)) ^ 4 / 24 - log X ^ 4 / 24)| := by ring_nf
              _ ≤ |harmSum (fun m => (d4 m : ℝ)) (X / (k : ℝ) ^ 2) -
                      (log (X / (k : ℝ) ^ 2)) ^ 4 / 24| +
                    |(log (X / (k : ℝ) ^ 2)) ^ 4 / 24 - log X ^ 4 / 24| := abs_add_le _ _
              _ ≤ 4 * (log X + 1) ^ 3 + log (k : ℝ) * (log X + 1) ^ 3 :=
                  add_le_add h4b' hpow_diff
        _ = (4 * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) +
              ∑ k ∈ Finset.Icc 1 K, log (k : ℝ) / (k : ℝ) ^ 2) * (log X + 1) ^ 3 := by
            simp_rw [mul_add, sum_add_distrib]
            rw [add_mul]
            congr 1
            · rw [← sum_mul]; ring
            · rw [sum_mul]
              refine sum_congr rfl fun k _ => by ring
        _ ≤ (4 * C_sq + C_log) * (log X + 1) ^ 3 := by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
            · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              dsimp only [C_sq]
              rw [← hasSum_zeta_two.tsum_eq]
              exact Summable.sum_le_tsum (Finset.Icc 1 K) (fun _ _ => by positivity) summable_one_div_sq
            · dsimp only [C_log]
              refine Summable.sum_le_tsum (Finset.Icc 1 K) (fun k _ => ?_) summable_log_div_sq
              cases k with
              | zero => simp
              | succ m => exact div_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))) (by positivity)
    rw [dist_eq]
    dsimp only [Pi.div_apply]
    have hsplit_q :
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ)) /
            ((1 / (4 * Real.pi ^ 2)) * log X ^ 4) - 1 =
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ)) -
            (M K / 24) * log X ^ 4) / ((1 / (4 * Real.pi ^ 2)) * log X ^ 4) +
        ((M K / 24) / (1 / (4 * Real.pi ^ 2)) - 1) := by
      field_simp [hden_pos.ne', hlog_pos.ne', pi_ne_zero]
      ring
    rw [hsplit_q]
    have hterm1 : |((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ)) -
        (M K / 24) * log X ^ 4) / ((1 / (4 * Real.pi ^ 2)) * log X ^ 4)| < ε / 2 := by
      rw [abs_div, abs_of_pos hden_pos]
      have hle : |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((sigma 0 n : ℕ) : ℝ) ^ 2 / (n : ℝ)) -
          (M K / 24) * log X ^ 4| / ((1 / (4 * Real.pi ^ 2)) * log X ^ 4) ≤
          ((4 * C_sq + C_log) * (log X + 1) ^ 3 / (log X) ^ 4) / (1 / (4 * Real.pi ^ 2)) := by
        have hrew : ((4 * C_sq + C_log) * (log X + 1) ^ 3 / (log X) ^ 4) / (1 / (4 * Real.pi ^ 2)) =
            ((4 * C_sq + C_log) * (log X + 1) ^ 3) / ((1 / (4 * Real.pi ^ 2)) * log X ^ 4) := by
          field_simp [hlog_pos.ne', pi_ne_zero]
        rw [hrew]
        exact div_le_div_of_nonneg_right hdiff hden_pos.le
      have h2 := hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX)
      rw [dist_eq, sub_zero, abs_of_nonneg (by
        have hC_log_nn : 0 ≤ C_log := tsum_nonneg fun k => by
          cases k with
          | zero => simp
          | succ m => exact div_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 1))) (by positivity)
        positivity)] at h2
      exact lt_of_le_of_lt hle h2
    have hterm2 : |(M K / 24) / (1 / (4 * Real.pi ^ 2)) - 1| < ε / 2 := by
      have h1 := hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
      rwa [dist_eq] at h1
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hlog : 0 < log X := log_pos hX
    exact fun h => absurd h (by positivity)

end ZetaMomentsH3Proof

theorem OMA.divisorSquare : OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.H3 :=
  ZetaMomentsH3Proof.main_H3

end DivisorSquare

theorem OMA.ingham :
    Asymptotics.IsEquivalent Filter.atTop (RiemannZetaMoments.moment 2)
      (fun T : ℝ => 1 / (2 * Real.pi ^ 2) * Real.log T ^ 4) :=
  OMA.R_RiemannZetaMoments_moment_isEquiv_83_R1.main
    OMA.meanSquareApproximation OMA.offDiagonal OMA.divisorSquare

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H2 := by
  constructor
  · refine ⟨1, zero_lt_one, ?_⟩
    simpa only [one_pow, pow_one, one_mul] using OMA.hardyLittlewood
  · exact ⟨1 / (2 * Real.pi ^ 2), by positivity, OMA.ingham⟩
