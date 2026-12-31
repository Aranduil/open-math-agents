import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H2_R1
-- Credit: @bigdegenenergy
import Mathlib
/-!
由 Zeta23 的窗口估计和素数侧积分界推出相应的渐近估计。
Zeta23 — a Lean 4 formalization of critical-line zero-proportion theorems
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

This product includes software derived from PrimeNumberTheoremAnd
(https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
Copyright the PrimeNumberTheoremAnd contributors, licensed under the Apache License, Version 2.0.
The derived files are the ones under Zeta23/FromPNTPlus/; each carries its upstream notice
(source file, upstream commit, original copyright line) and a description of the local modifications.
Some of those files in turn derive from mathlib (https://github.com/leanprover-community/mathlib4),
Copyright the mathlib contributors, Apache License, Version 2.0; their original headers are preserved.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set — fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 Marc Huisinga). None of these dependencies is included in this repository.
-/

-- Zeta23.FromPNTPlus.Mertens
-- 仅保留此处所需的引理，已调整导入、命名与部分证明。下列为移植源文件的原注。
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mertens.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Original authors per that project's blueprint (Euler–Maclaurin and Mertens
sections drawn from Leo Goldmakher, 'A quick proof of Mertens' theorem',
https://web.williams.edu/Mathematics/lg5/mertens.pdf).

Declarations ported (source lines 1–371):
  Mertens.sum_Ioc_one_eq_sum_Ioc_zero, Mertens.sum_log_eq, Mertens.sum_log_le,
  Mertens.integral_log_le, Mertens.sum_log_ge, Mertens.sum_log_eq_log_factorial,
  Mertens.sum_log_eq_sum_mangoldt, Mertens.E₁Λ, Mertens.sum_mangoldt_div_eq,
  Mertens.E₁Λ.ge, Mertens.E₁Λ.le, Mertens.sum_mangoldt_div_eq_log,
  Mertens.E₁Λ.bounded'.

Local modifications:
  * the source's `section EulerMaclaurin` (B1 ... sum_eq_integral_add_integral_deriv)
    now lives in Zeta23/FromPNTPlus/EulerMaclaurin.lean (re-ported from upstream
    v4.32.2, where that section was split out of Mertens.lean into its own file),
    imported here;
  * dropped `import Architect` and all `@[blueprint ...]` attributes and
    `blueprint_comment` blocks (blueprint tooling we do not vendor); statement
    text retained as plain docstrings on the main theorems;
  * dropped three root-level helpers unused by the ported region (each is
    referenced only past our truncation point): Filter.EventuallyEq.iff_eventually,
    Real.inv_log_eq_o_one, Real.one_eq_o_log_log — nothing is injected into the
    Real or Filter namespaces by this file;
  * dropped a stray stray check command;
  * truncated after E₁Λ.bounded' (everything later — the unproved E₁Λ.bounded,
    the prime-form/second/third theorems — is not ported; the proof is self-contained);
  * added the closing `end Mertens`.
Modified 2026 by Anthropic PBC.
-/


section
namespace Mertens
open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    (fun (x : ℝ) => ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x) x  ≥ -2 := by

  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    (fun (x : ℝ) => ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x) x ≤ log 4 + 4 := by

  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
end Mertens
end

-- Zeta23.Chebyshev
section
namespace Zeta23
namespace Cheb
open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime
theorem sum_vonMangoldt_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ≤ (Real.log 4 + 4) * x :=
  Chebyshev.psi_le_const_mul_self hx
section Cheb1b
open MeasureTheory intervalIntegral
private lemma sum_Icc_eq_sum_Ioc {c : ℕ → ℝ} (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Ioc 0 n, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hc, zero_add]
private lemma psi_eq_sum_Icc' (t : ℝ) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k = Chebyshev.psi t := by
  rw [sum_Icc_eq_sum_Ioc (by simp) ⌊t⌋₊]; rfl
private lemma abel_sqrt {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n
      = x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x
        + 2⁻¹ * ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t := by
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x,
      DifferentiableAt ℝ (fun t : ℝ => t ^ (-(2⁻¹ : ℝ))) t := fun t ht =>
    Real.differentiableAt_rpow_const_of_ne _ (by nlinarith [ht.1] : t ≠ 0)
  have hderiv : deriv (fun t : ℝ => t ^ (-(2⁻¹ : ℝ)))
      = fun t : ℝ => -(2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ) - 1) := Real.deriv_rpow_const' _
  have hf_int : IntegrableOn (deriv fun t : ℝ => t ^ (-(2⁻¹ : ℝ))) (Set.Icc 1 x) := by
    rw [hderiv]
    refine (ContinuousOn.mul continuousOn_const ?_).integrableOn_Icc
    intro t ht
    exact (Real.continuousAt_rpow_const t _
      (Or.inl (by nlinarith [ht.1] : t ≠ 0))).continuousWithinAt
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n) (by simp) x hf_diff hf_int
  have hL : ∑ k ∈ Icc 0 ⌊x⌋₊, (k : ℝ) ^ (-(2⁻¹ : ℝ)) * Λ k
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hrw : (k : ℝ) ^ (-(2⁻¹ : ℝ)) = (Real.sqrt k)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg k)]
      norm_num
    rw [hrw, div_eq_mul_inv, mul_comm]
  rw [hL, psi_eq_sum_Icc'] at habel
  have hI : (∫ t in Set.Ioc 1 x, deriv (fun t : ℝ => t ^ (-(2⁻¹ : ℝ))) t
        * ∑ k ∈ Icc 0 ⌊t⌋₊, (fun n => Λ n) k)
      = -(2⁻¹ : ℝ) * ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [hderiv]
    rw [← psi_eq_sum_Icc' t]
    ring
  rw [habel, hI]
  ring
private lemma integral_tail_bound {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t
      ≤ Real.log 4 * (2 * Real.sqrt x - 2) + Real.log x ^ 2 := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  set g : ℝ → ℝ := fun t => Real.log 4 * t ^ (-(2⁻¹ : ℝ)) + 2 * (Real.log t * t⁻¹) with hg
  have hcont_g : ContinuousOn g (Set.Icc 1 x) := by
    apply ContinuousOn.add
    · exact continuousOn_const.mul fun t ht =>
        (Real.continuousAt_rpow_const t _
          (Or.inl (by nlinarith [ht.1] : t ≠ 0))).continuousWithinAt
    · refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
      · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
      · exact continuousOn_inv₀.mono fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          nlinarith [ht.1]
  have hpoint : ∀ t ∈ Set.Ioc (1 : ℝ) x,
      t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t ≤ g t := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := ht.1.le
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
    have hψ : Chebyshev.psi t ≤ Real.log 4 * t + 2 * Real.sqrt t * Real.log t :=
      Chebyshev.psi_le ht1
    have hrnn : (0 : ℝ) ≤ t ^ (-(2⁻¹ : ℝ) - 1) := Real.rpow_nonneg ht0.le _
    calc t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t
        ≤ t ^ (-(2⁻¹ : ℝ) - 1) * (Real.log 4 * t + 2 * Real.sqrt t * Real.log t) :=
          mul_le_mul_of_nonneg_left hψ hrnn
      _ = g t := by
          rw [hg]
          have e1 : t ^ (-(2⁻¹ : ℝ) - 1) * t = t ^ (-(2⁻¹ : ℝ)) := by
            rw [← Real.rpow_add_one ht0.ne']
            ring_nf
          have e2 : t ^ (-(2⁻¹ : ℝ) - 1) * Real.sqrt t = t⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_neg_one t]
            norm_num
          calc t ^ (-(2⁻¹ : ℝ) - 1) * (Real.log 4 * t + 2 * Real.sqrt t * Real.log t)
              = Real.log 4 * (t ^ (-(2⁻¹ : ℝ) - 1) * t)
                + 2 * ((t ^ (-(2⁻¹ : ℝ) - 1) * Real.sqrt t) * Real.log t) := by ring
            _ = Real.log 4 * t ^ (-(2⁻¹ : ℝ)) + 2 * (Real.log t * t⁻¹) := by
                rw [e1, e2]; ring
  have hint_g : IntegrableOn g (Set.Ioc 1 x) :=
    (hcont_g.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmeas_f : AEStronglyMeasurable (fun t : ℝ => t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t)
      (volume.restrict (Set.Ioc 1 x)) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (Real.continuousAt_rpow_const t _
          (Or.inl (by nlinarith [(Set.mem_Ioc.mp ht).1] : t ≠ 0))).continuousWithinAt)
        measurableSet_Ioc)
    · exact (Chebyshev.psi_mono.measurable.aestronglyMeasurable).restrict
  have hint_f : IntegrableOn (fun t : ℝ => t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t)
      (Set.Ioc 1 x) := by
    refine Integrable.mono' (g := fun _ => (Real.log 4 + 4) * x)
      (integrableOn_const (by simp)) hmeas_f ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : (1 : ℝ) ≤ t := ht.1.le
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
    have h1 : t ^ (-(2⁻¹ : ℝ) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    have h2 : (0 : ℝ) ≤ Chebyshev.psi t := Chebyshev.psi_nonneg t
    have h3 : Chebyshev.psi t ≤ (Real.log 4 + 4) * x :=
      le_trans (Chebyshev.psi_mono ht.2) (Chebyshev.psi_le_const_mul_self hx0.le)
    have hrnn : (0 : ℝ) ≤ t ^ (-(2⁻¹ : ℝ) - 1) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn h2)]
    calc t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t ≤ 1 * Chebyshev.psi t :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = Chebyshev.psi t := one_mul _
      _ ≤ (Real.log 4 + 4) * x := h3
  refine le_trans (setIntegral_mono_on hint_f hint_g measurableSet_Ioc hpoint) ?_
  rw [← intervalIntegral.integral_of_le hx]
  have hi1 : IntervalIntegrable (fun t : ℝ => Real.log 4 * t ^ (-(2⁻¹ : ℝ))) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const t _
        (Or.inl (by nlinarith [ht.1] : t ≠ 0))).continuousWithinAt
  have hi2 : IntervalIntegrable (fun t : ℝ => 2 * (Real.log t * t⁻¹)) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
  rw [hg]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hv1 : ∫ t in (1:ℝ)..x, t ^ (-(2⁻¹ : ℝ)) = 2 * Real.sqrt x - 2 := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2⁻¹)))]
    rw [Real.one_rpow]
    rw [Real.sqrt_eq_rpow]
    norm_num
    ring
  have hv2 : ∫ t in (1:ℝ)..x, Real.log t * t⁻¹ = Real.log x ^ 2 / 2 := by
    have hftc : ∀ t ∈ Set.uIcc (1:ℝ) x,
        HasDerivAt (fun t : ℝ => Real.log t ^ 2 / 2) (Real.log t * t⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by nlinarith [ht.1]
      have h := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
      have heq : Real.log t * t⁻¹ = ((2 : ℕ) : ℝ) * Real.log t ^ (2 - 1) * t⁻¹ / 2 := by
        push_cast
        ring
      rw [heq]
      exact h
    have hint : IntervalIntegrable (fun t : ℝ => Real.log t * t⁻¹) volume 1 x := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hx]
      refine ContinuousOn.mul ?_ ?_
      · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
      · exact continuousOn_inv₀.mono fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          nlinarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
    simp [Real.log_one]
  rw [hv1, hv2]
  ring_nf
  nlinarith [Real.sqrt_nonneg x, Real.log_nonneg hx]
end Cheb1b
theorem sum_vonMangoldt_div_sqrt_le_precise {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n
      ≤ 2 * Real.log 4 * Real.sqrt x + 2 * Real.log x + Real.log x ^ 2 / 2 := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  rw [abel_sqrt hx]
  have h1 : x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x
      ≤ Real.log 4 * Real.sqrt x + 2 * Real.log x := by
    have hψ := Chebyshev.psi_le hx
    have hnn : (0 : ℝ) ≤ x ^ (-(2⁻¹ : ℝ)) := Real.rpow_nonneg hx0.le _
    have e1 : x ^ (-(2⁻¹ : ℝ)) * x = Real.sqrt x := by
      rw [← Real.rpow_add_one hx0.ne', Real.sqrt_eq_rpow]; norm_num
    have e2 : x ^ (-(2⁻¹ : ℝ)) * Real.sqrt x = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
    calc x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x
        ≤ x ^ (-(2⁻¹ : ℝ)) * (Real.log 4 * x + 2 * Real.sqrt x * Real.log x) :=
          mul_le_mul_of_nonneg_left hψ hnn
      _ = Real.log 4 * (x ^ (-(2⁻¹ : ℝ)) * x)
          + 2 * (x ^ (-(2⁻¹ : ℝ)) * Real.sqrt x) * Real.log x := by ring
      _ = Real.log 4 * Real.sqrt x + 2 * Real.log x := by rw [e1, e2]; ring
  have h2 := integral_tail_bound hx
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith [h1, h2]
theorem sum_vonMangoldt_div_sqrt_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ (2 * Real.log 4 + 16) * Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have h := sum_vonMangoldt_div_sqrt_le_precise hx
  have hq : x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hlog : Real.log x ≤ 4 * x ^ ((4 : ℝ)⁻¹) := by
    have h4 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 4⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h4
    linarith
  have h14 : x ^ ((4 : ℝ)⁻¹) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hlognn : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have h14nn : (0 : ℝ) ≤ x ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have hsq : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by nlinarith [hlog, hlognn, hq, h14nn]
  have h2log : 2 * Real.log x ≤ 8 * Real.sqrt x := by nlinarith [hlog, h14, h14nn]
  nlinarith [h, hsq, h2log]
theorem sum_vonMangoldt_div_sqrt_le_three_explicit {x : ℝ}
    (hx : max 1 ((48 / (3 - 2 * Real.log 4)) ^ 4) ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x := by
  have hlog4lt : Real.log 4 < 3 / 2 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h2]; nlinarith [Real.log_two_lt_d9]
  set c : ℝ := 3 - 2 * Real.log 4 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hx' : max 1 ((48 / c) ^ 4) ≤ x := by rw [hc]; exact hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx'
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have h := sum_vonMangoldt_div_sqrt_le_precise hx1
  have hlog8 : Real.log x ≤ 8 * x ^ ((8 : ℝ)⁻¹) := by
    have h8 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 8⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h8
    linarith
  have h18nn : (0 : ℝ) ≤ x ^ ((8 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have h14nn : (0 : ℝ) ≤ x ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have hq8 : x ^ ((8 : ℝ)⁻¹) * x ^ ((8 : ℝ)⁻¹) = x ^ ((4 : ℝ)⁻¹) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hsq : Real.log x ^ 2 ≤ 64 * x ^ ((4 : ℝ)⁻¹) := by
    nlinarith [hlog8, Real.log_nonneg hx1, hq8, h18nn]
  have h84 : x ^ ((8 : ℝ)⁻¹) ≤ x ^ ((4 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hbound : 2 * Real.log x + Real.log x ^ 2 / 2 ≤ 48 * x ^ ((4 : ℝ)⁻¹) := by
    nlinarith [hlog8, hsq, h84]
  have hxc : (48 / c) ^ 4 ≤ x := le_trans (le_max_right _ _) hx'
  have h48nn : (0 : ℝ) ≤ 48 / c := by positivity
  have hx14 : 48 / c ≤ x ^ ((4 : ℝ)⁻¹) := by
    have hmono := Real.rpow_le_rpow (by positivity) hxc (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    rwa [← Real.rpow_natCast (48 / c) 4, ← Real.rpow_mul h48nn,
      (by norm_num : ((4 : ℕ) : ℝ) * (4 : ℝ)⁻¹ = 1), Real.rpow_one] at hmono
  have hsqrt : Real.sqrt x = x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹) := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hkey : 48 * x ^ ((4 : ℝ)⁻¹) ≤ c * Real.sqrt x := by
    rw [hsqrt]
    have hc48 : c * (48 / c) = 48 := by field_simp
    have h1 : (48 : ℝ) ≤ c * x ^ ((4 : ℝ)⁻¹) := by
      have h2 := mul_le_mul_of_nonneg_left hx14 hcpos.le
      rwa [hc48] at h2
    calc 48 * x ^ ((4 : ℝ)⁻¹) ≤ (c * x ^ ((4 : ℝ)⁻¹)) * x ^ ((4 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 h14nn
      _ = c * (x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹)) := by ring
  nlinarith [h, hbound, hkey, hc]
theorem sum_vonMangoldt_div_sqrt_le_three :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x :=
  ⟨max 1 ((48 / (3 - 2 * Real.log 4)) ^ 4), fun _ hx => sum_vonMangoldt_div_sqrt_le_three_explicit hx⟩
theorem sum_one_div_sqrt_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hs : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1
    have h1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    have h2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt hm1.le
    have key : 1 / Real.sqrt ((m : ℝ) + 1) ≤
        2 * Real.sqrt ((m : ℝ) + 1) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hs]
      nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)),
        Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg ((m : ℝ) + 1)]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [ih, key]
theorem sum_vonMangoldt_div_sqrt_mul_log_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤
      (4 * Real.log 4 + 40) * Real.sqrt x / Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  set R : ℕ := ⌊Real.sqrt x⌋₊ with hR
  have hsqx : Real.sqrt x ≤ x := (Real.sqrt_le_left hx0.le).mpr (by nlinarith)
  have hRle : R ≤ ⌊x⌋₊ := Nat.floor_le_floor hsqx
  have hsplit : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n))
      + ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) :=
    Finset.sum_Ioc_consecutive _ (Nat.zero_le R) hRle
  rw [← hsplit]
  have hpart1 : ∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)
      ≤ 2 * Real.sqrt R := by
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_one_div_sqrt_le R)
    obtain ⟨hn0, _⟩ := Finset.mem_Ioc.mp hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [vonMangoldt_apply_one]
    · have hncast : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h2.trans_lt' one_lt_two
      have hlogn : (0 : ℝ) < Real.log n := Real.log_pos hncast
      have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      calc Λ n / (Real.sqrt n * Real.log n)
          ≤ Real.log n / (Real.sqrt n * Real.log n) := by
            gcongr
            exact vonMangoldt_le_log
        _ = 1 / Real.sqrt n := by field_simp
  have hq : x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h14nn : (0 : ℝ) ≤ x ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have hsqR : Real.sqrt R ≤ x ^ ((4 : ℝ)⁻¹) := by
    have h1 : Real.sqrt (R : ℝ) ≤ Real.sqrt (Real.sqrt x) :=
      Real.sqrt_le_sqrt (Nat.floor_le (Real.sqrt_nonneg x))
    have h2 : Real.sqrt (Real.sqrt x) = x ^ ((4 : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx0.le]
      norm_num
    rwa [h2] at h1
  have hlog : Real.log x ≤ 4 * x ^ ((4 : ℝ)⁻¹) := by
    have h4 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 4⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h4
    linarith
  have hS := sum_vonMangoldt_div_sqrt_le hx1
  have hsub : ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / Real.sqrt n
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
    · exact Finset.Ioc_subset_Ioc (Nat.zero_le R) le_rfl
    · exact div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hpart2 : ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
      ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
    have step : ∀ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
        ≤ 2 / Real.log x * (Λ n / Real.sqrt n) := by
      intro n hn
      obtain ⟨hnR, _⟩ := Finset.mem_Ioc.mp hn
      have hsx : Real.sqrt x < (n : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt x)
        have hn1 : (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnR
        rw [hR] at hn1
        linarith
      have hsx0 : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans hsx0 hsx
      have hlogn : Real.log x / 2 ≤ Real.log n := by
        have := Real.log_le_log hsx0 hsx.le
        rwa [Real.log_sqrt hx0.le] at this
      have hlogn0 : (0 : ℝ) < Real.log n := lt_of_lt_of_le (by positivity) hlogn
      have hsn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn0
      have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
      have ha : (0 : ℝ) ≤ Λ n / Real.sqrt n := div_nonneg hΛ hsn.le
      have hL2 : (0 : ℝ) < Real.log x / 2 := by positivity
      calc Λ n / (Real.sqrt n * Real.log n)
          = (Λ n / Real.sqrt n) / Real.log n := by rw [div_div]
        _ ≤ (Λ n / Real.sqrt n) / (Real.log x / 2) := by
            rw [div_le_div_iff₀ hlogn0 hL2]
            exact mul_le_mul_of_nonneg_left hlogn ha
        _ = 2 / Real.log x * (Λ n / Real.sqrt n) := by
            rw [div_div_eq_mul_div]
            ring
    calc ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
        ≤ ∑ n ∈ Ioc R ⌊x⌋₊, 2 / Real.log x * (Λ n / Real.sqrt n) :=
          Finset.sum_le_sum step
      _ = 2 / Real.log x * ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / Real.sqrt n := by
          rw [Finset.mul_sum]
      _ ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
          have h2l : (0 : ℝ) ≤ 2 / Real.log x := by positivity
          exact mul_le_mul_of_nonneg_left (le_trans hsub hS) h2l
  rw [le_div_iff₀ hlx]
  have e2 : 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) * Real.log x
      = 2 * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
    field_simp
  have hp1log : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
      ≤ 8 * Real.sqrt x := by
    have step1 : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
        ≤ (2 * Real.sqrt R) * Real.log x :=
      mul_le_mul_of_nonneg_right hpart1 hlx.le
    have step2 : (2 * Real.sqrt R) * Real.log x ≤ (2 * x ^ ((4 : ℝ)⁻¹)) * (4 * x ^ ((4 : ℝ)⁻¹)) := by
      have hsR0 : (0 : ℝ) ≤ Real.sqrt R := Real.sqrt_nonneg _
      nlinarith [hsqR, hlog, hlx, h14nn]
    have step3 : (2 * x ^ ((4 : ℝ)⁻¹)) * (4 * x ^ ((4 : ℝ)⁻¹)) = 8 * Real.sqrt x := by
      rw [← hq]; ring
    linarith
  have hp2log : (∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
      ≤ 2 * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
    calc (∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
        ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) * Real.log x :=
          mul_le_mul_of_nonneg_right hpart2 hlx.le
      _ = 2 * ((2 * Real.log 4 + 16) * Real.sqrt x) := e2
  have hfin : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)
      + ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
      = (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
        + (∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x := by ring
  rw [hfin]
  nlinarith [hp1log, hp2log]
theorem sum_vonMangoldt_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ (Real.log 4 + 4) * x * Real.log x := by
  have h0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
  have key : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n) * Real.log x := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
    have hnx : (n : ℝ) ≤ x := le_trans (Nat.cast_le.mpr hnN) (Nat.floor_le h0)
    have h1 : Λ n ≤ Real.log x :=
      le_trans vonMangoldt_le_log (Real.log_le_log (by exact_mod_cast hn0) hnx)
    calc Λ n ^ 2 = Λ n * Λ n := pow_two _
      _ ≤ Λ n * Real.log x := mul_le_mul_of_nonneg_left h1 vonMangoldt_nonneg
  refine key.trans ?_
  have h2 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ≤ (Real.log 4 + 4) * x :=
    Chebyshev.psi_le_const_mul_self h0
  have h3 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have h4 : (0 : ℝ) ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n :=
    Finset.sum_nonneg fun n _ => vonMangoldt_nonneg
  calc (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n) * Real.log x
      ≤ ((Real.log 4 + 4) * x) * Real.log x := mul_le_mul_of_nonneg_right h2 h3
    _ = (Real.log 4 + 4) * x * Real.log x := by ring
section Cheb2
open MeasureTheory
theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx
private lemma Msum_eq_Ioc (t : ℝ) : (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t = ∑ k ∈ Ioc 0 ⌊t⌋₊, Λ k / k :=
  sum_Icc_eq_sum_Ioc (by simp) ⌊t⌋₊
private lemma M2sum_eq_Ioc (t : ℝ) : (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t = ∑ k ∈ Ioc 0 ⌊t⌋₊, Λ k ^ 2 / k :=
  sum_Icc_eq_sum_Ioc (by simp) ⌊t⌋₊
private lemma Msum_mono : Monotone (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
    fun n _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
private lemma M2sum_mono : Monotone (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
    fun n _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
private lemma Msum_nonneg (t : ℝ) : 0 ≤ (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t :=
  Finset.sum_nonneg fun n _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
private lemma M2sum_nonneg (t : ℝ) : 0 ≤ (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t :=
  Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
private lemma abel_log_Msum {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n)
      = Real.log x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n
        - ∫ t in Set.Ioc 1 x, t⁻¹ * (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t := by
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ Real.log t := fun t ht =>
    Real.differentiableAt_log (by nlinarith [ht.1])
  have hf_int : IntegrableOn (deriv Real.log) (Set.Icc 1 x) := by
    rw [Real.deriv_log']
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n / n) (by simp) x hf_diff hf_int
  have hL : ∑ k ∈ Icc 0 ⌊x⌋₊, Real.log k * ((fun n : ℕ => Λ n / n) k)
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n) := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  have hR : ∑ k ∈ Icc 0 ⌊x⌋₊, (fun n : ℕ => Λ n / n) k
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  rw [hL, hR] at habel
  rw [habel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [Real.deriv_log]
private lemma abel_log_M2sum {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n ^ 2 / n)
      = Real.log x * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n
        - ∫ t in Set.Ioc 1 x, t⁻¹ * (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t := by
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ Real.log t := fun t ht =>
    Real.differentiableAt_log (by nlinarith [ht.1])
  have hf_int : IntegrableOn (deriv Real.log) (Set.Icc 1 x) := by
    rw [Real.deriv_log']
    refine ContinuousOn.integrableOn_Icc ?_
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n ^ 2 / n) (by simp) x hf_diff hf_int
  have hL : ∑ k ∈ Icc 0 ⌊x⌋₊, Real.log k * ((fun n : ℕ => Λ n ^ 2 / n) k)
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n ^ 2 / n) := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  have hR : ∑ k ∈ Icc 0 ⌊x⌋₊, (fun n : ℕ => Λ n ^ 2 / n) k
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
  rw [hL, hR] at habel
  rw [habel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [Real.deriv_log]
private lemma integral_inv_Ioc {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t⁻¹ = Real.log x := by
  rw [← intervalIntegral.integral_of_le hx, integral_inv ?h]
  · rw [div_one]
  case h =>
    rw [Set.uIcc_of_le hx]
    intro h
    rw [Set.mem_Icc] at h
    linarith [h.1]
private lemma integral_inv_mul_log {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t = Real.log x ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le hx]
  have hftc : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ => Real.log t ^ 2 / 2) (t⁻¹ * Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by nlinarith [ht.1]
    have h := ((Real.hasDerivAt_log ht0).pow 2).div_const 2
    have heq : t⁻¹ * Real.log t = ((2 : ℕ) : ℝ) * Real.log t ^ (2 - 1) * t⁻¹ / 2 := by
      push_cast
      ring
    rw [heq]
    exact h
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ * Real.log t) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  simp [Real.log_one]
private lemma integral_inv_mul_log_sq {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t ^ 2 = Real.log x ^ 3 / 3 := by
  rw [← intervalIntegral.integral_of_le hx]
  have hlogcont : ContinuousOn Real.log (Set.Icc 1 x) := fun t ht =>
    (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  have hftc : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ => Real.log t ^ 3 / 3) (t⁻¹ * Real.log t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by nlinarith [ht.1]
    have h := ((Real.hasDerivAt_log ht0).pow 3).div_const 3
    have heq : t⁻¹ * Real.log t ^ 2 = ((3 : ℕ) : ℝ) * Real.log t ^ (3 - 1) * t⁻¹ / 3 := by
      push_cast
      ring
    rw [heq]
    exact h
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ * Real.log t ^ 2) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.mul ?_ (hlogcont.pow 2)
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  simp [Real.log_one]
private lemma integrableOn_inv_mul_mono {M : ℝ → ℝ} (hmono : Monotone M)
    (hnn : ∀ t, 0 ≤ M t) {x : ℝ} (_hx : 1 ≤ x) :
    IntegrableOn (fun t : ℝ => t⁻¹ * M t) (Set.Ioc 1 x) := by
  refine Integrable.mono' (g := fun _ => M x)
    (integrableOn_const (by simp)) ?_ ?_
  · exact (measurable_inv.mul hmono.measurable).aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : (1 : ℝ) < t := ht.1
    have hti : t⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right; linarith
    have h0 : (0 : ℝ) ≤ t⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hnn t))]
    calc t⁻¹ * M t ≤ 1 * M t := mul_le_mul_of_nonneg_right hti (hnn t)
      _ = M t := one_mul _
      _ ≤ M x := hmono ht.2
private lemma sum_log_mul_vonMangoldt_div_bound {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n)) - Real.log x ^ 2 / 2|
      ≤ 2 * (Real.log 4 + 4) * Real.log x := by
  set K : ℝ := Real.log 4 + 4 with hK
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hlx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have hMert : ∀ t : ℝ, 1 ≤ t → |(fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t| ≤ K := fun t ht => by
    rw [Msum_eq_Ioc]
    exact mertensFirst ht
  have habel := abel_log_Msum hx
  have hint_log : IntegrableOn (fun t : ℝ => t⁻¹ * Real.log t) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  have hint_M : IntegrableOn (fun t : ℝ => t⁻¹ * (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t) (Set.Ioc 1 x) :=
    integrableOn_inv_mul_mono Msum_mono Msum_nonneg hx
  have hint_inv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have hint_diff : IntegrableOn (fun t : ℝ => t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t)) (Set.Ioc 1 x) :=
    ((hint_M.sub hint_log).congr_fun
      (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc)
  have hsplit : ∫ t in Set.Ioc 1 x, t⁻¹ * (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t
      = (∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t)
        + ∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t) := by
    rw [← MeasureTheory.integral_add hint_log hint_diff]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  have hE : |∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t)| ≤ K * Real.log x := by
    have hb : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 x)),
        ‖t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t)‖ ≤ K * t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : (1 : ℝ) ≤ t := ht.1.le
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t⁻¹),
        mul_comm K t⁻¹]
      exact mul_le_mul_of_nonneg_left (hMert t ht1) (by positivity)
    calc |∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t)|
        ≤ ∫ t in Set.Ioc 1 x, K * t⁻¹ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (hint_inv.const_mul K) hb
      _ = K * ∫ t in Set.Ioc 1 x, t⁻¹ := MeasureTheory.integral_const_mul K _
      _ = K * Real.log x := by rw [integral_inv_Ioc hx]
  have hMx : |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ K := mertensFirst hx
  rw [habel, hsplit, integral_inv_mul_log hx]
  have harr : Real.log x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n)
        - (Real.log x ^ 2 / 2 + ∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t))
        - Real.log x ^ 2 / 2
      = Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)
        - ∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t) := by ring
  rw [harr]
  have h1 : |Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)| ≤ Real.log x * K := by
    rw [abs_mul, abs_of_nonneg hlx]
    exact mul_le_mul_of_nonneg_left hMx hlx
  calc |Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)
        - ∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t)|
      ≤ |Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)|
        + |∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k / k) t - Real.log t)| := abs_sub _ _
    _ ≤ Real.log x * K + K * Real.log x := add_le_add h1 hE
    _ = 2 * K * Real.log x := by ring
private lemma sum_k_mul_half_pow_aux (K : ℕ) :
    (∑ k ∈ Icc 1 K, (k : ℝ) * (2⁻¹) ^ k) + ((K : ℝ) + 2) * (2⁻¹) ^ K ≤ 2 := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hp : ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ m * (2 : ℝ)⁻¹ := pow_succ _ _
    push_cast
    nlinarith [ih, hp, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m]
private lemma sum_k_mul_half_pow_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k : ℝ) * (2⁻¹) ^ k ≤ 2 := by
  have h := sum_k_mul_half_pow_aux K
  nlinarith [h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) K,
    (by positivity : (0 : ℝ) ≤ (K : ℝ) + 2)]
private lemma log_sq_div_sq_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log m ^ 2 / (m : ℝ) ^ 2 ≤ 64 * ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog : Real.log m ≤ 8 * (m : ℝ) ^ ((8 : ℝ)⁻¹) := by
    have h8 := Real.log_le_rpow_div hm0.le (by norm_num : (0 : ℝ) < 8⁻¹)
    rw [div_eq_mul_inv, inv_inv] at h8
    linarith
  have h18nn : (0 : ℝ) ≤ (m : ℝ) ^ ((8 : ℝ)⁻¹) := Real.rpow_nonneg hm0.le _
  have hq8 : (m : ℝ) ^ ((8 : ℝ)⁻¹) * (m : ℝ) ^ ((8 : ℝ)⁻¹) = (m : ℝ) ^ ((4 : ℝ)⁻¹) := by
    rw [← Real.rpow_add hm0]; norm_num
  have hsq : Real.log m ^ 2 ≤ 64 * (m : ℝ) ^ ((4 : ℝ)⁻¹) := by
    nlinarith [hlog, Real.log_nonneg hm1, hq8, h18nn]
  have e : (m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2 = ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_sub hm0, ← Real.rpow_neg hm0.le]
    norm_num
  calc Real.log m ^ 2 / (m : ℝ) ^ 2
      ≤ 64 * (m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2 := by gcongr
    _ = 64 * ((m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2) := by ring
    _ = 64 * ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by rw [e]
private lemma defect_term_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
      ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · rw [← hk1]
    norm_num
    positivity
  · have hk2' : 2 ≤ k := hk2
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsplitpow : (p : ℝ) ^ k = (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hgepow : (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ (k - 2) :=
      pow_le_pow_left₀ (by norm_num) hp2 _
    have hden : (p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ k := by
      rw [hsplitpow]
      gcongr
    have hnum_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) * Real.log p ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h1 : ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
        ≤ ((k : ℝ) - 1) * Real.log p ^ 2 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) := by
      gcongr
    have e1 : ((k : ℝ) - 1) * Real.log p ^ 2 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2))
        = (((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹) * (Real.log p ^ 2 / (p : ℝ) ^ 2) := by
      field_simp
    have e2 : ((2 : ℝ) ^ (k - 2))⁻¹ = 4 * ((2 : ℝ) ^ k)⁻¹ := by
      have h4 : (2 : ℝ) ^ (k - 2) * 4 = 2 ^ k := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
      rw [← h4, mul_inv]
      field_simp
    have hfac_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹ :=
      mul_nonneg (by linarith) (by positivity)
    have hAP : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ :=
      mul_nonneg (by positivity) (by positivity)
    calc ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
        ≤ ((k : ℝ) - 1) * Real.log p ^ 2 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) := h1
      _ = (((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹) * (Real.log p ^ 2 / (p : ℝ) ^ 2) := e1
      _ ≤ (((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹) * (64 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
          mul_le_mul_of_nonneg_left (log_sq_div_sq_le hp.two_le) hfac_nn
      _ = (((k : ℝ) - 1) * (4 * ((2 : ℝ) ^ k)⁻¹)) * (64 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹) := by
          rw [e2]
      _ ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
          rw [inv_pow]
          nlinarith [hAP]
lemma rpow_inv_le_telescope {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 2 * (1 / Real.sqrt (m - 1) - 1 / Real.sqrt m) := by
  have hm1 : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_of_lt hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm2 : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm10 : (0:ℝ) < (m : ℝ) - 1 := by linarith
  have hs : 0 < Real.sqrt ((m:ℝ) - 1) := Real.sqrt_pos.mpr hm10
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hmono : Real.sqrt ((m:ℝ) - 1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
  have h1 : Real.sqrt m * Real.sqrt m = (m:ℝ) := Real.mul_self_sqrt hm0.le
  have h2 : Real.sqrt ((m:ℝ) - 1) * Real.sqrt ((m:ℝ) - 1) = (m:ℝ) - 1 := Real.mul_self_sqrt hm10.le
  have hprod : (Real.sqrt m - Real.sqrt ((m:ℝ) - 1)) * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1)) = 1 := by
    nlinarith [h1, h2]
  have hdiff : 1 / Real.sqrt ((m:ℝ) - 1) - 1 / Real.sqrt m
      = 1 / (Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1))) := by
    rw [div_sub_div _ _ hs.ne' hsm.ne', one_mul, mul_one]
    rw [show Real.sqrt m - Real.sqrt ((m:ℝ) - 1)
        = 1 / (Real.sqrt m + Real.sqrt ((m:ℝ) - 1)) from by
      rw [eq_div_iff (by positivity)]
      exact hprod]
    rw [div_div]
    ring_nf
  have hsq : Real.sqrt m = (m:ℝ) ^ ((1:ℝ)/2) := Real.sqrt_eq_rpow m
  have h32 : (m:ℝ) ^ ((3:ℝ)/2) = (m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2) := by
    rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]
    norm_num
  have hden : Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1))
      ≤ 2 * (m:ℝ) ^ ((3:ℝ)/2) := by
    calc Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1))
        ≤ Real.sqrt m * Real.sqrt m * (2 * Real.sqrt m) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmono hsm.le) (by linarith)
            (by positivity) (by positivity)
      _ = 2 * ((m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2) * (m:ℝ) ^ ((1:ℝ)/2)) := by
          rw [hsq]
          ring
      _ = 2 * (m:ℝ) ^ ((3:ℝ)/2) := by rw [h32]
  have h74 : (m:ℝ) ^ ((3:ℝ)/2) ≤ (m:ℝ) ^ ((7:ℝ)/4) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rw [hdiff]
  calc ((m:ℝ) ^ ((7:ℝ)/4))⁻¹ = 1 / ((m:ℝ) ^ ((7:ℝ)/4)) := (one_div _).symm
    _ ≤ 1 / ((m:ℝ) ^ ((3:ℝ)/2)) := one_div_le_one_div_of_le (by positivity) h74
    _ = 2 * (1 / (2 * (m:ℝ) ^ ((3:ℝ)/2))) := by
        field_simp
    _ ≤ 2 * (1 / (Real.sqrt ((m:ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m:ℝ) - 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact one_div_le_one_div_of_le (by positivity) hden
lemma sum_range_rpow_inv_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (N + 1), ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 3 - 2 / Real.sqrt N := by
  induction N with
  | zero => omega
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hN with h1 | h1
      ·
        have hn0 : n = 0 := by omega
        subst hn0
        norm_num [Finset.sum_range_succ, Real.sqrt_one]
      ·
        have hn1 : 1 ≤ n := by omega
        have htel := rpow_inv_le_telescope (m := n + 1) (by omega)
        have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
        rw [hcast] at htel
        rw [Finset.sum_range_succ]
        have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
        have hs1 : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        calc ∑ m ∈ Finset.range (n + 1), ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹
              + (((n + 1 : ℕ) : ℝ) ^ ((7 : ℝ) / 4))⁻¹
            ≤ (3 - 2 / Real.sqrt n) + 2 * (1 / Real.sqrt n - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
              exact add_le_add (ih hn1) htel
          _ = 3 - 2 / Real.sqrt ((n:ℝ) + 1) := by
              rw [hc2]
              field_simp
              ring
          _ = 3 - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by rw [hc2]
lemma tsum_rpow_neg_seven_quarters_le :
    ∑' m : ℕ, ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 3 := by
  refine tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rcases Nat.eq_zero_or_pos M with h0 | hM
    · subst h0
      norm_num [Finset.sum_range_succ]
    · refine le_trans (sum_range_rpow_inv_le hM) ?_
      have : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by exact_mod_cast hM)
      have h2 : 0 < 2 / Real.sqrt M := by positivity
      linarith
lemma defect_bounded_explicit : ∀ x : ℝ,
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n ≤ 1537 := by
  intro x
  have hsum74 : Summable (fun m : ℕ => ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set B : ℝ := ∑' m : ℕ, ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ with hB
  have hBnn : (0 : ℝ) ≤ B := tsum_nonneg fun m => by positivity
  have hB3 : B ≤ 3 := by
    rw [hB]
    exact tsum_rpow_neg_seven_quarters_le
  rcases lt_or_ge x 0 with hxneg | hx0
  · rw [Nat.floor_of_nonpos hxneg.le]
    simp only [Finset.Ioc_self, Finset.sum_empty]
    positivity
  have hvanish : ∀ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n ≠ 0 → IsPrimePow n := by
    intro n _ hne
    by_contra hnot
    rw [vonMangoldt_eq_zero_iff.mpr hnot] at hne
    simp at hne
  rw [← Finset.sum_filter_of_ne hvanish,
    Chebyshev.sum_PrimePow_eq_sum_sum (fun n => Λ n * (Real.log n - Λ n) / n) hx0]
  have hinner : ∀ k ∈ Icc 1 ⌊Real.log x / Real.log 2⌋₊,
      (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ))
        ≤ 256 * B * ((k : ℝ) * (2⁻¹) ^ k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    have hstep : ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ)
        ≤ ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hΛ : Λ (p ^ k) = Real.log p := by
        rw [vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hpp]
      have hlg : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log p := by
        rw [Nat.cast_pow, Real.log_pow]
      have heq : Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ)
          = ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k := by
        rw [hΛ, hlg, Nat.cast_pow]
        ring
      rw [heq]
      exact defect_term_le hk1 hpp
    refine hstep.trans ?_
    rw [← Finset.mul_sum]
    have hs : (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹) ≤ B :=
      hsum74.sum_le_tsum _ fun i _ => by positivity
    calc 256 * ((k : ℝ) * (2⁻¹) ^ k)
          * (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹)
        ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * B :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 256 * B * ((k : ℝ) * (2⁻¹) ^ k) := by ring
  refine le_trans (Finset.sum_le_sum hinner) ?_
  rw [← Finset.mul_sum]
  have h2 := sum_k_mul_half_pow_le ⌊Real.log x / Real.log 2⌋₊
  nlinarith [h2, hBnn, hB3]
theorem sum_vonMangoldt_sq_div_eq_explicit : ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n) - Real.log x ^ 2 / 2|
      ≤ (2 * (Real.log 4 + 4) + 1537 / Real.log 2) * Real.log x := by
  set CD : ℝ := 1537 with hCDdef
  have hCD : ∀ y : ℝ, ∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n * (Real.log n - Λ n) / n ≤ CD := by
    intro y
    rw [hCDdef]
    exact defect_bounded_explicit y
  have hCD0 : (0:ℝ) < CD := by rw [hCDdef]; norm_num
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  intro x hx
  show _ ≤ (2 * (Real.log 4 + 4) + CD / Real.log 2) * Real.log x
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have h1 := abs_le.mp (sum_log_mul_vonMangoldt_div_bound hx1)
  have hdiff : (∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n))
        - ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hD0 : 0 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n :=
    Finset.sum_nonneg fun n _ =>
      div_nonneg (mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr vonMangoldt_le_log))
        (Nat.cast_nonneg n)
  have hDle := hCD x
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hCDlog : CD ≤ CD / Real.log 2 * Real.log x := by
    have hkey : CD / Real.log 2 * Real.log 2 = CD := div_mul_cancel₀ CD hlog2pos.ne'
    calc CD = CD / Real.log 2 * Real.log 2 := hkey.symm
      _ ≤ CD / Real.log 2 * Real.log x :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hnn : (0 : ℝ) ≤ CD / Real.log 2 * Real.log x :=
    mul_nonneg (by positivity) (Real.log_nonneg hx1)
  rw [abs_le]
  constructor
  · nlinarith [h1.1, h1.2, hdiff, hD0, hDle, hCDlog, hnn]
  · nlinarith [h1.1, h1.2, hdiff, hD0, hDle, hCDlog, hnn]
theorem sum_vonMangoldt_sq_div_eq :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n) - Real.log x ^ 2 / 2| ≤ C * Real.log x := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  exact ⟨_, by positivity, sum_vonMangoldt_sq_div_eq_explicit⟩
theorem sum_vonMangoldt_sq_div_mul_log_sub_eq_explicit : ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)) -
        Real.log x ^ 3 / 6|
      ≤ ((2 * (Real.log 4 + 4) + 1537 / Real.log 2) / 2 + 1 / Real.log 2) * Real.log x ^ 2 := by
  set C2 : ℝ := 2 * (Real.log 4 + 4) + 1537 / Real.log 2 with hC2def
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hC2 : ∀ y : ℝ, 2 ≤ y → |(∑ n ∈ Ioc 0 ⌊y⌋₊, Λ n ^ 2 / n) - Real.log y ^ 2 / 2|
      ≤ C2 * Real.log y := by
    intro y hy
    rw [hC2def]
    exact sum_vonMangoldt_sq_div_eq_explicit y hy
  have hC20 : (0:ℝ) < C2 := by
    rw [hC2def]
    have h4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  intro x hx
  show _ ≤ (C2 / 2 + 1 / Real.log 2) * Real.log x ^ 2
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have habel := abel_log_M2sum hx1
  have hident : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)
      = ∫ t in Set.Ioc 1 x, t⁻¹ * (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t := by
    have e1 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)
        = Real.log x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n)
          - ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n ^ 2 / n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e1, habel]
    ring
  rw [hident]
  have hM2b : ∀ t ∈ Set.Ioc (1 : ℝ) x,
      |(fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2| ≤ C2 * Real.log t + 1 := by
    intro t ht
    have hlt0 : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht.1.le
    rcases le_or_gt 2 t with h2 | h2
    · have h := hC2 t h2
      rw [M2sum_eq_Ioc]
      have hC2log : (0 : ℝ) ≤ C2 * Real.log t := mul_nonneg hC20.le hlt0
      calc |(∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n ^ 2 / n) - Real.log t ^ 2 / 2| ≤ C2 * Real.log t := h
        _ ≤ C2 * Real.log t + 1 := by linarith
    · have ht1 : (1 : ℝ) < t := ht.1
      have hfl : ⌊t⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ t)]
        constructor
        · exact_mod_cast ht1.le
        · exact_mod_cast (by linarith : t < 1 + 1)
      have hM20 : (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t = 0 := by
        rw [M2sum_eq_Ioc, hfl]
        rw [show Finset.Ioc 0 1 = {1} from rfl]
        simp [vonMangoldt_apply_one]
      rw [hM20, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hlt2 : Real.log t ≤ Real.log 2 := Real.log_le_log (by linarith) h2.le
      have hl21 : Real.log 2 < 1 := by nlinarith [Real.log_two_lt_d9]
      nlinarith [mul_nonneg hC20.le hlt0]
  have hcont_logsq : IntegrableOn (fun t : ℝ => t⁻¹ * (Real.log t ^ 2 / 2)) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    have hlogcont : ContinuousOn Real.log (Set.Icc 1 x) := fun t ht =>
      (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
    refine ContinuousOn.mul ?_ ((hlogcont.pow 2).div_const 2)
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have hint_M2 : IntegrableOn (fun t : ℝ => t⁻¹ * (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t) (Set.Ioc 1 x) :=
    integrableOn_inv_mul_mono M2sum_mono M2sum_nonneg hx1
  have hint_diff : IntegrableOn
      (fun t : ℝ => t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2)) (Set.Ioc 1 x) :=
    ((hint_M2.sub hcont_logsq).congr_fun
      (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc)
  have hsplit : ∫ t in Set.Ioc 1 x, t⁻¹ * (fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t
      = (∫ t in Set.Ioc 1 x, t⁻¹ * (Real.log t ^ 2 / 2))
        + ∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2) := by
    rw [← MeasureTheory.integral_add hcont_logsq hint_diff]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  have hval : ∫ t in Set.Ioc 1 x, t⁻¹ * (Real.log t ^ 2 / 2) = Real.log x ^ 3 / 6 := by
    have e : ∫ t in Set.Ioc 1 x, t⁻¹ * (Real.log t ^ 2 / 2)
        = ∫ t in Set.Ioc 1 x, (t⁻¹ * Real.log t ^ 2) * (1 / 2) :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
    rw [e, MeasureTheory.integral_mul_const, integral_inv_mul_log_sq hx1]
    ring
  have hint_invlog : IntegrableOn (fun t : ℝ => t⁻¹ * Real.log t) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_inv₀.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        nlinarith [ht.1]
    · exact fun t ht => (Real.continuousAt_log (by nlinarith [ht.1])).continuousWithinAt
  have hint_inv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 x) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_inv₀.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      nlinarith [ht.1]
  have hE : |∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2)|
      ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x := by
    have hg_int : IntegrableOn (fun t : ℝ => C2 * (t⁻¹ * Real.log t) + t⁻¹) (Set.Ioc 1 x) :=
      (hint_invlog.const_mul C2).add hint_inv
    have hb : ∀ᵐ t ∂(volume.restrict (Set.Ioc 1 x)),
        ‖t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2)‖ ≤ C2 * (t⁻¹ * Real.log t) + t⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : (1 : ℝ) ≤ t := ht.1.le
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
      have hti : (0 : ℝ) ≤ t⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hti]
      calc t⁻¹ * |(fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2| ≤ t⁻¹ * (C2 * Real.log t + 1) :=
            mul_le_mul_of_nonneg_left (hM2b t ht) hti
        _ = C2 * (t⁻¹ * Real.log t) + t⁻¹ := by ring
    calc |∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2)|
        ≤ ∫ t in Set.Ioc 1 x, (C2 * (t⁻¹ * Real.log t) + t⁻¹) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le hg_int hb
      _ = C2 * (∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t) + ∫ t in Set.Ioc 1 x, t⁻¹ := by
          rw [MeasureTheory.integral_add (hint_invlog.const_mul C2) hint_inv,
            MeasureTheory.integral_const_mul]
      _ = C2 * (Real.log x ^ 2 / 2) + Real.log x := by
          rw [integral_inv_mul_log hx1, integral_inv_Ioc hx1]
  rw [hsplit, hval]
  have harr : Real.log x ^ 3 / 6
        + (∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2))
        - Real.log x ^ 3 / 6
      = ∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2) := by ring
  rw [harr]
  have hlogx2 : Real.log x ≤ Real.log x ^ 2 / Real.log 2 := by
    rw [le_div_iff₀ hlog2pos]
    have : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
    nlinarith [hlx]
  calc |∫ t in Set.Ioc 1 x, t⁻¹ * ((fun (t : ℝ) => ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k ^ 2 / k) t - Real.log t ^ 2 / 2)|
      ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x := hE
    _ ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x ^ 2 / Real.log 2 := by linarith
    _ = (C2 / 2 + 1 / Real.log 2) * Real.log x ^ 2 := by
        field_simp
theorem sum_vonMangoldt_sq_div_mul_log_sub_eq :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)) -
          Real.log x ^ 3 / 6| ≤ C * Real.log x ^ 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hlog4pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  exact ⟨_, by positivity, sum_vonMangoldt_sq_div_mul_log_sub_eq_explicit⟩
end Cheb2
end Cheb
end Zeta23
end

-- Zeta23.GammaFacts.Series
section
noncomputable section
namespace Zeta23
namespace DigammaSeries
open Complex Filter Topology
lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by

  ring
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖(fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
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
  have hident : (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by

    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖(fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z‖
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
lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖(fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith
lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)
lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hprod : ∏ n ∈ Finset.range N, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z)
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
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z) := by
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
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s)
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
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) U := by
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
      calc ‖(fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous ((fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n) := by

        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) z ≠ 0 := by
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
  have hPne : (∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s := by

      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s)) := by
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
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s)) z :=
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
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + (fun (n : ℕ) (z : ℂ) => (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1) n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h
theorem digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  rw [(hasSum_digamma_series hz).tsum_eq]
  ring
end DigammaSeries
end Zeta23
end
end

-- Zeta23.Analytic.Stirling
section
noncomputable section
namespace Zeta23
namespace Stirling
open Complex Filter Topology
theorem differentiableAt_digamma {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    DifferentiableAt ℂ Complex.digamma z := by
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  have hΓan : AnalyticAt ℂ Complex.Gamma z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hopenZ.mem_nhds hz] with w hw
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    exact hw ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hψan : AnalyticAt ℂ Complex.digamma z := by
    have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := hΓan.deriv
    have h2 := h1.div hΓan hΓne
    exact h2.congr (by
      filter_upwards with w
      rw [Complex.digamma_def, logDeriv_apply]
      rfl)
  exact hψan.differentiableAt
theorem hasSum_trigamma {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / (z + n) ^ 2) (deriv Complex.digamma z) := by
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hopenZ z hz
  have hr0 : 0 < ε / 2 := by positivity
  set U : Set ℂ := Metric.ball z (ε / 2) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self hr0
  have hUsub : U ⊆ Complex.integerComplement :=
    subset_trans (Metric.ball_subset_ball (by linarith)) hball
  have hδ : ∀ n : ℕ, ε / 2 < ‖z + ((n : ℂ) + 1)‖ := by
    intro n
    by_contra hle
    push Not at hle
    have hmem : (-(((n : ℂ)) + 1)) ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖-((n : ℂ) + 1) - z‖ = ‖z + ((n : ℂ) + 1)‖ := by
            rw [show -((n : ℂ) + 1) - z = -(z + ((n : ℂ) + 1)) by ring, norm_neg]
        _ ≤ ε / 2 := hle
        _ < ε := by linarith
    exact (hball hmem) ⟨-((n : ℤ) + 1), by push_cast; ring⟩
  set F : ℕ → ℂ → ℂ := fun n w => 1 / ((n : ℂ) + 1) - 1 / (w + n + 1) with hF
  set u : ℕ → ℝ := fun n =>
    (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (‖z + ((n : ℂ) + 1)‖ - ε / 2)) with hu
  have hnormn1 : ∀ n : ℕ, ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    intro n
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hterm_ne : ∀ (n : ℕ) (w : ℂ), w ∈ U → w + ((n : ℂ) + 1) ≠ 0 := by
    intro n w hw h0
    have hwz : ‖w - z‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hw
    have h1 : ‖z + ((n : ℂ) + 1)‖ = ‖z - w‖ := by
      rw [show z + ((n : ℂ) + 1) = (z - w) + (w + ((n : ℂ) + 1)) by ring, h0, add_zero]
    rw [norm_sub_rev] at h1
    have := hδ n
    linarith
  have hlow : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖z + ((n : ℂ) + 1)‖ - ε / 2 ≤ ‖w + ((n : ℂ) + 1)‖ := by
    intro n w hw
    have hwz : ‖z - w‖ < ε / 2 := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.mem_ball.mp hw
    have h1 : ‖z + ((n : ℂ) + 1)‖ ≤ ‖w + ((n : ℂ) + 1)‖ + ‖z - w‖ := by
      calc ‖z + ((n : ℂ) + 1)‖ = ‖(w + ((n : ℂ) + 1)) + (z - w)‖ := by ring_nf
        _ ≤ ‖w + ((n : ℂ) + 1)‖ + ‖z - w‖ := norm_add_le _ _
    linarith
  have hFle : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ u n := by
    intro n w hw
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hw0 := hterm_ne n w hw
    have hw0' : w + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hw0
    have hident : F n w = w / (((n : ℂ) + 1) * (w + ((n : ℂ) + 1))) := by
      rw [hF]
      simp only
      rw [show w + ((n : ℂ) + 1) = w + (n : ℂ) + 1 by ring]
      field_simp
      ring
    have hwb : ‖w‖ ≤ ‖z‖ + ε / 2 := by
      have hwz : ‖w - z‖ < ε / 2 := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hw
      calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ε / 2 := by linarith
    have hdl := hlow n w hw
    have hdpos : (0 : ℝ) < ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by
      have := hδ n
      linarith
    rw [hident, norm_div, norm_mul, hnormn1 n, hu]
    simp only
    gcongr
  have husum : Summable u := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => 2 * (‖z‖ + ε / 2) * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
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
      filter_upwards [Filter.eventually_ge_atTop ⌈2 * (‖z‖ + ε / 2 + 1)⌉₊] with n hn
      have hn2 : 2 * (‖z‖ + ε / 2 + 1) ≤ (n : ℝ) := by
        calc 2 * (‖z‖ + ε / 2 + 1) ≤ (⌈2 * (‖z‖ + ε / 2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
      have hzn : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by
        have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + ((n : ℂ) + 1)‖ := by
          have h2 := norm_sub_le (z + ((n : ℂ) + 1)) z
          have h3 : (z + ((n : ℂ) + 1)) - z = ((n : ℂ) + 1) := by ring
          rw [h3] at h2
          linarith
        rw [hnormn1 n] at h1
        have hz0 := norm_nonneg z
        linarith
      have hdpos : (0 : ℝ) < ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by
        have h0 : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
        linarith
      rw [hu, Real.norm_eq_abs]
      simp only
      rw [abs_of_nonneg (by positivity)]
      calc (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (‖z + ((n : ℂ) + 1)‖ - ε / 2))
          ≤ (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
            gcongr
        _ = 2 * (‖z‖ + ε / 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
            field_simp
  have hFdiff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := by
    intro n
    rw [hF]
    simp only
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.sub (differentiableAt_const _) ?_
    have hne : w + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hterm_ne n w hw
    have h1 : DifferentiableAt ℂ (fun v : ℂ => v + (n : ℂ) + 1) w := by
      fun_prop
    exact (differentiableAt_const (1 : ℂ)).div h1 hne
  have hkey := hasSum_deriv_of_summable_norm husum hFdiff hUopen hFle hzU
  have hFalt : ∀ n : ℕ, F n = fun w => 1 / ((n : ℂ) + 1) - 1 / (w + ((n : ℂ) + 1)) := by
    intro n
    funext w
    rw [hF]
    simp only
    rw [add_assoc]
  have hderiv_term : ∀ n : ℕ, deriv (F n) z = 1 / (z + ((n : ℂ) + 1)) ^ 2 := by
    intro n
    rw [hFalt n]
    have hne : z + ((n : ℂ) + 1) ≠ 0 := hterm_ne n z hzU
    have h1 : HasDerivAt (fun w : ℂ => w + ((n : ℂ) + 1)) 1 z := (hasDerivAt_id z).add_const _
    have h2 := h1.inv hne
    have h3 : HasDerivAt (fun w : ℂ => (w + ((n : ℂ) + 1))⁻¹)
        (-1 / (z + ((n : ℂ) + 1)) ^ 2) z := h2
    have h5 := h3.const_sub (1 / ((n : ℂ) + 1))
    have h6 : (fun w : ℂ => 1 / ((n : ℂ) + 1) - (w + ((n : ℂ) + 1))⁻¹)
        = fun w : ℂ => 1 / ((n : ℂ) + 1) - 1 / (w + ((n : ℂ) + 1)) := by
      funext w
      simp [one_div]
    rw [← h6]
    have h7 : HasDerivAt (fun w : ℂ => 1 / ((n : ℂ) + 1) - (w + ((n : ℂ) + 1))⁻¹)
        (1 / (z + ((n : ℂ) + 1)) ^ 2) z := by
      have heq : 1 / (z + ((n : ℂ) + 1)) ^ 2 = -(-1 / (z + ((n : ℂ) + 1)) ^ 2) := by
        ring
      rw [heq]
      exact h5
    exact h7.deriv
  have hγc : ∀ w : ℂ, w ∈ U → (∑' n : ℕ, F n w)
      = Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w := by
    intro w hw
    exact (Zeta23.DigammaSeries.hasSum_digamma_series (hUsub hw)).tsum_eq
  have hsum_eq : (fun w : ℂ => ∑' n : ℕ, F n w)
      =ᶠ[nhds z] fun w => Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w := by
    filter_upwards [hUopen.mem_nhds hzU] with w hw
    exact hγc w hw
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓan : AnalyticAt ℂ Complex.Gamma z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hUopen.mem_nhds hzU] with w hw
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    exact (hUsub hw) ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hψan : AnalyticAt ℂ Complex.digamma z := by
    have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := hΓan.deriv
    have h2 := h1.div hΓan hΓne
    exact h2.congr (by
      filter_upwards with w
      rw [Complex.digamma_def, logDeriv_apply]
      rfl)
  have hψd : DifferentiableAt ℂ Complex.digamma z := hψan.differentiableAt
  have hinvd : HasDerivAt (fun w : ℂ => 1 / w) (-1 / z ^ 2) z := by
    have h1 := (hasDerivAt_id z).inv hz0
    have h2 : HasDerivAt (fun w : ℂ => w⁻¹) (-1 / z ^ 2) z := h1
    have h3 : (fun w : ℂ => 1 / w) = fun w : ℂ => w⁻¹ := by
      funext w
      rw [one_div]
    rw [h3]
    exact h2
  have hRHSd : HasDerivAt
      (fun w => Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w)
      (deriv Complex.digamma z + (-1 / z ^ 2)) z := by
    exact (hψd.hasDerivAt.add_const ((Real.eulerMascheroniConstant : ℝ) : ℂ)).add hinvd
  have hderiv_sum : deriv (fun w : ℂ => ∑' n : ℕ, F n w) z
      = deriv Complex.digamma z + (-1 / z ^ 2) := by
    rw [hsum_eq.deriv_eq]
    exact hRHSd.deriv
  rw [hderiv_sum] at hkey
  have hfun : (fun n : ℕ => deriv (F n) z)
      = fun n : ℕ => 1 / (z + ((n : ℂ) + 1)) ^ 2 := funext hderiv_term
  rw [hfun] at hkey
  have hshift : (fun n : ℕ => 1 / (z + ((n : ℂ) + 1)) ^ 2)
      = fun n : ℕ => (fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) (n + 1) := by
    funext n
    simp only
    push_cast
    ring_nf
  rw [hshift] at hkey
  have h0 : (fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) 0 = 1 / z ^ 2 := by
    simp
  have hfin := (hasSum_nat_add_iff (f := fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) 1).mp hkey
  have hval : deriv Complex.digamma z + -1 / z ^ 2
      + ∑ i ∈ Finset.range 1, (fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) i
      = deriv Complex.digamma z := by
    rw [Finset.sum_range_one]
    have h00 : (1 : ℂ) / (z + ((0 : ℕ) : ℂ)) ^ 2 = 1 / z ^ 2 := by
      norm_num
    rw [h00]
    ring
  rwa [hval] at hfin
end Stirling
end Zeta23
end
end

-- Zeta23.GammaFacts.StirlingVert
section
noncomputable section
namespace Zeta23
namespace StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this
theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith
theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))
theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this
theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal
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
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w m := by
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

  push_cast
  ring
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith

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
theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity
theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this
theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1
theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢

  field_simp
  ring
theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖(fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith

  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)
theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this
theorem partial_sum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n)
        + ∑ n ∈ Finset.range N, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n)
        - (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1) := by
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
theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith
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
theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)
theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable ((fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp
theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp
theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖(fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp
theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp
theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)
theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖ ≤ ∑' n, ‖(fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp
theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp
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
theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n) + ∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    rw [← this] at ht; simp at ht; linarith
  have hL := (Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat
  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n) + ∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n)
          + ∑ n ∈ Finset.range N, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1) := by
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
theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1
theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := by simpa only [Complex.ofReal_zero, zero_add] using h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp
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
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0
        - (1 / 2 : ℂ) * (∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n) + ∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0) by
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
  have b2 : ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0 - (1 / 2 : ℂ) * ∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n
        + ∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖(fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n‖
        + ‖∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0 - (1 / 2 : ℂ) * ∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n)
          (∑' n : ℕ, (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + (fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0) ((1 / 2 : ℂ) * ∑' n, (fun (w : ℂ) (n : ℕ) => 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))) w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) ((fun (w : ℂ) (m : ℝ) => ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) w 0)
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
section RePart
theorem re_digamma_stirling {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)|
      ≤ 4 / t ^ 2 := by
  set w : ℂ := (a : ℂ) + Complex.I * t with hwdef
  have hre : w.re = a := by simp [hwdef]
  have him : w.im = t := by simp [hwdef]
  have hw : 0 < w.re := by rw [hre]; exact ha0
  have ht' : 1 / 2 ≤ |w.im| := by rw [him]; exact ht
  have hmain := digamma_stirling hw ht'
  rw [him] at hmain
  have ht0 : 0 < |t| := by linarith
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hlogre : (Complex.log w).re = (1 / 2) * Real.log (a ^ 2 + t ^ 2) := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt (by positivity)]
    ring
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring, Complex.re_ofReal_mul,
      Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp
  have hdiff : (Complex.digamma w).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)
      = (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re - a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [Complex.add_re, Complex.sub_re, hlogre, hinvre]; ring
  rw [hdiff]
  have h1 : |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re| ≤ 3 / t ^ 2 :=
    le_trans (Complex.abs_re_le_norm _) hmain
  have h2 : |a / (2 * (a ^ 2 + t ^ 2))| ≤ 1 / t ^ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ht2]
    nlinarith
  calc |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re - a / (2 * (a ^ 2 + t ^ 2))|
      ≤ |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re| + |a / (2 * (a ^ 2 + t ^ 2))| :=
        abs_sub _ _
    _ ≤ 3 / t ^ 2 + 1 / t ^ 2 := add_le_add h1 h2
    _ = 4 / t ^ 2 := by ring
theorem re_digamma_stirling' {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - Real.log (abs t)| ≤ 5 / t ^ 2 := by
  have h := re_digamma_stirling ha0 ha1 ht
  have ht0 : 0 < |t| := by linarith
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have hl : (1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)
      = (1 / 2) * Real.log (1 + a ^ 2 / t ^ 2) := by
    have htne : t ≠ 0 := fun h0 => by rw [h0] at ht0; simp at ht0
    have : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by field_simp; ring
    rw [this, Real.log_mul ht2.ne' (by positivity), ← sq_abs, Real.log_pow]
    push_cast; ring
  have hb : |(1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)| ≤ 1 / t ^ 2 := by
    have hx0 : 0 ≤ a ^ 2 / t ^ 2 := by positivity
    have hlog0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) := Real.log_nonneg (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 / t ^ 2 ≤ 1 / t ^ 2 := by
      apply div_le_div_of_nonneg_right _ ht2.le; nlinarith
    rw [hl, abs_of_nonneg (by positivity)]
    linarith
  calc |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - Real.log (abs t)|
      ≤ |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)|
        + |(1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)| := abs_sub_le _ _ _
    _ ≤ 4 / t ^ 2 + 1 / t ^ 2 := add_le_add h hb
    _ = 5 / t ^ 2 := by ring
end RePart
end StirlingVert
end Zeta23
end
end

-- Zeta23.Defs
section
open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ,f u*Complex.exp (Complex.I*z*(u : ℂ))
def l (T : ℝ) : ℝ := Real.log (T / (2*Real.pi))
def ell1 (T : ℝ) : ℝ := l T+2*Real.log 2 - 1
def D0 (T : ℝ) : ℝ := Real.sqrt T
def Iwin (T : ℝ) : Set ℝ := Icc T (2*T)
def mu (τ : ℝ) : ℝ :=
  (1 / (2*Real.pi))*(Complex.digamma (1 / 4+Complex.I*τ / 2)).re
    - Real.log Real.pi / (2*Real.pi)
def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2+Complex.I*τ
  1 / (2*Real.pi*(1 / 4+τ ^ 2))+(1 / Real.pi)*(((X : ℂ) ^ s - 1) / s).re
def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I
def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ
structure ZeroConfig where
  carrier : Set ℂ
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier,1≤ mult ρ
  strip : ∀ ρ ∈ carrier,0≤ρ.re∧ρ.re≤1
  reflect_mem : ∀ ρ ∈ carrier,reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier,mult (reflect ρ) = mult ρ
  finite_window : ∀ T₁ T₂ : ℝ,(carrier ∩ {ρ | T₁ < ρ.im∧ρ.im≤ T₂}).Finite
namespace ZeroConfig
variable (Z : ZeroConfig)
def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im∧ρ.im≤ T₂}
def onLine : Set ℂ := {ρ | ρ.re = 1 / 2}
def simple : Set ℂ := {ρ | Z.mult ρ = 1}
def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂,Z.mult ρ
def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ)*paperFT f (gammaOf ρ)*(starRingEnd ℂ) (paperFT g ((starRingEnd ℂ) (gammaOf ρ)))
def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier,Z.Wsummand f g ρ
end ZeroConfig
structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x≤0,ϱ x = 0
  eq_one : ∀ x≥1,ϱ x = 1
structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ
structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam≤1
  one_le_w : 1≤ P.w
namespace Params
variable (P : Params) (T : ℝ)
def L : ℝ := P.lam*l T
def X : ℝ := Real.exp (P.L T)
def hgrid : ℝ := 2*Real.pi / P.L T
def d : ℕ := ⌊P.L T*T / (2*Real.pi)⌋₊
def tau (k : ℤ) : ℝ := T+k*P.hgrid T
def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)
def a : ℝ := (P.L T)⁻¹*∫ u : ℝ,(P.phi T u) ^ 2
def b : ℝ := (P.L T)⁻¹*∫ u : ℝ,(P.phi T u) ^ 4
def phiHat (z : ℂ) : ℂ := paperFT (fun u => (P.phi T u : ℂ)) z
def phiHatR (r : ℝ) : ℝ := (P.phiHat T (r : ℂ)).re
def Phi (z : ℂ) : ℂ := paperFT (fun u => (((P.phi T u) ^ 2 : ℝ) : ℂ)) z
def PhiR (r : ℝ) : ℝ := (P.Phi T (r : ℂ)).re
def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ,v u*v (u+y)
def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y
def Aphi (y : ℝ) : ℝ := autocorr (P.phi T) y
def crho : ℝ :=
  4*(⨆ x : ℝ,|deriv P.ϱ x|)+4*∫ x : ℝ,|deriv (deriv P.ϱ) x|
def psi (r : ℝ) : ℝ := if r = 0 then P.L T else min (P.L T) (min (2 / |r|) (P.crho / (P.w*r ^ 2)))
def tilde {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.L T)⁻¹ : ℂ) • M
def hat {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.a T*P.L T ^ 2)⁻¹ : ℂ) • M
end Params
namespace ZeroConfig
def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2*T+D0 T)
def S1 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ Z.simple
def S2 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ {ρ | 2≤ Z.mult ρ}
def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}
def s1 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S1 T).ncard
def s2 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S2 T).ncard
def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2
end ZeroConfig
end Zeta23
end
end


-- Extra Zeta23.Defs for PX, nuX, Gp, Gz, Az, Ez
section
open scoped BigOperators ArithmeticFunction
noncomputable section
namespace Zeta23
def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n : ℝ) / Real.sqrt n * Real.cos (τ * Real.log n)
def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ
namespace Params
variable (P : Params) (T : ℝ)
def Gentry (k l : ℤ) : ℝ :=
  ∫ τ : ℝ, P.phiHatR T (τ - P.tau T k) * P.phiHatR T (τ - P.tau T l) * nuX (P.X T) τ
def Gp : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => (P.Gentry T (k : ℤ) (l : ℤ) : ℂ)
def trGtilde : ℝ := (P.L T)⁻¹ * ∑ k : Fin (P.d T), P.Gentry T k k
def fk (k : ℤ) (u : ℝ) : ℂ := (P.phi T u : ℂ) * Complex.exp (-(Complex.I * P.tau T k * u))
end Params
namespace ZeroConfig
def Gsummand (Z : ZeroConfig) (P : Params) (T : ℝ) (k l : ℤ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * P.phiHat T (gammaOf ρ - P.tau T k) * P.phiHat T (gammaOf ρ - P.tau T l)
def Gz (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑' ρ : Z.carrier, Z.Gsummand P T k l ρ
def Az (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ
def Ez (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  Z.Gz P T - Z.Az P T
def NIprime (Z : ZeroConfig) (T : ℝ) : ℕ := Z.N (T - D0 T) (2 * T + D0 T)
end ZeroConfig
end Zeta23
end
end

-- Zeta23.PrimeSideTemp
section
noncomputable section
open Real
namespace Zeta23
def EvBound (f g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ,0 < C ∧ ∃ T₀ : ℝ,∀ T : ℝ,T₀≤ T → |f T| ≤ C*g T
namespace Params
variable (P : Params) (T : ℝ)
end Params
end Zeta23
end
end

-- Zeta23.PrimeSideB
section
noncomputable section
open Real Filter Asymptotics Topology
namespace Zeta23
namespace EvBound
lemma of_eventually_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in atTop,|f T| ≤ c*g T) : EvBound f g := by
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp h
  exact ⟨c,hc,T₀,hT₀⟩
lemma eventually_le {f g : ℝ → ℝ} (h : EvBound f g) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ T in atTop,|f T| ≤ C*g T := by
  obtain ⟨C,hC,T₀,hT⟩ := h
  exact ⟨C,hC,eventually_atTop.mpr ⟨T₀,hT⟩⟩
lemma add {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T+f₂ T) g := by
  obtain ⟨C₁,hC₁,h₁⟩ := h₁.eventually_le
  obtain ⟨C₂,hC₂,h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁,h₂] with T a b
  calc |f₁ T+f₂ T| ≤ |f₁ T| + |f₂ T| := abs_add_le _ _
    _≤ C₁*g T+C₂*g T := add_le_add a b
    _ = (C₁+C₂)*g T := by ring
lemma sub {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T - f₂ T) g := by
  obtain ⟨C₁,hC₁,h₁⟩ := h₁.eventually_le
  obtain ⟨C₂,hC₂,h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁,h₂] with T a b
  calc |f₁ T - f₂ T| ≤ |f₁ T| + |f₂ T| := abs_sub _ _
    _≤ C₁*g T+C₂*g T := add_le_add a b
    _ = (C₁+C₂)*g T := by ring
lemma const_mul {f g : ℝ → ℝ} (h : EvBound f g) (c : ℝ) :
    EvBound (fun T => c*f T) g := by
  obtain ⟨C,hC,h⟩ := h.eventually_le
  refine of_eventually_le (mul_pos (by positivity : (0:ℝ) < |c| + 1) hC) ?_
  filter_upwards [h,h.mono (fun T hT => (abs_nonneg _).trans hT)] with T a b
  rw [abs_mul,mul_assoc]
  calc |c| * |f T| ≤ |c| * (C*g T) := mul_le_mul_of_nonneg_left a (abs_nonneg c)
    _≤(|c| + 1)*(C*g T) := by nlinarith
end EvBound
namespace PaperParams
lemma l_tendsto_atTop : Tendsto l atTop atTop := by
  unfold l
  exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
variable (P : Params)
lemma X_pos (T : ℝ) : 0 < P.X T := Real.exp_pos _
lemma L_tendsto_atTop (hP : 0 < P.lam) : Tendsto P.L atTop atTop := by
  unfold Params.L
  exact l_tendsto_atTop.const_mul_atTop hP
lemma log_l_tendsto_atTop : Tendsto (fun T => Real.log (l T)) atTop atTop :=
  Real.tendsto_log_atTop.comp l_tendsto_atTop
lemma eventually_l_ge (c : ℝ) : ∀ᶠ T in atTop,c≤ l T := l_tendsto_atTop.eventually_ge_atTop c
lemma eventually_log_l_ge (c : ℝ) : ∀ᶠ T in atTop,c≤ Real.log (l T) :=
  log_l_tendsto_atTop.eventually_ge_atTop c
lemma eventually_L_ge (hlam : 0 < P.lam) (c : ℝ) : ∀ᶠ T in atTop,c≤ P.L T :=
  (L_tendsto_atTop P hlam).eventually_ge_atTop c
lemma eventually_one_le_X (hlam : 0 < P.lam) : ∀ᶠ T in atTop,1≤ P.X T := by
  filter_upwards [eventually_L_ge P hlam 0] with T hL
  simpa [Params.X] using Real.one_le_exp hL
variable {P}
end PaperParams
end Zeta23
end
end

-- Zeta23.LinAlg.PosIndex
section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
def rtrace (A : Matrix n n 𝕜) : ℝ := RCLike.re A.trace
def frobSq (A : Matrix n n 𝕜) : ℝ := RCLike.re (Aᴴ*A).trace
section Reindex
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
end Reindex
end RHLinalg
end
end


section
open Set
open scoped ContDiff
noncomputable section
namespace Zeta23
structure GammaFacts : Prop where
  even : ∀ τ : ℝ, mu (-τ) = mu τ
  smooth : ContDiff ℝ ∞ mu
  monotoneOn : MonotoneOn mu (Ici 0)
  mu_zero_le : ∀ τ : ℝ, mu 0 ≤ mu τ
  neg_one_lt_mu_zero : -1 < mu 0
  stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv mu τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2
end Zeta23
end
end

-- Zeta23.Hypotheses
section
open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ,∀ x : ℝ,2≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,Λ n≤ C*x
  cheb1b : ∃ x₀ : ℝ,∀ x : ℝ,x₀≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,Λ n / Real.sqrt n≤3*Real.sqrt x
  cheb1c : ∃ C : ℝ,∀ x : ℝ,2≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,Λ n / (Real.sqrt n*Real.log n)≤ C*Real.sqrt x / Real.log x
  cheb1d : ∃ C : ℝ,∀ x : ℝ,2≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,Λ n ^ 2≤ C*x*Real.log x
  cheb2a : ∃ C : ℝ,∀ x : ℝ,2≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,Λ n ^ 2 / n - Real.log x ^ 2 / 2| ≤ C*Real.log x
  cheb2b : ∃ C : ℝ,∀ x : ℝ,2≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,Λ n ^ 2 / n*(Real.log x - Real.log n) - Real.log x ^ 3 / 6|
      ≤ C*Real.log x ^ 2
end Zeta23
end
end

-- Zeta23.Assembly
section
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder
namespace Zeta23
namespace Assembly
section MatrixLevel
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
end MatrixLevel
section Frob
open scoped Matrix.Norms.Frobenius
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n]
lemma frobSq_eq_sum_norm_sq (A : Matrix n n 𝕜) : frobSq A = ∑ i,∑ j,‖A i j‖ ^ 2 := by
  unfold frobSq
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,map_sum,RCLike.star_def]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]
end Frob
section MatrixLevel2
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
end MatrixLevel2
section HF
open Real
def c₀ : ℝ := 2*Real.log 2 - 1
end HF
section FixedT
end FixedT
section Units
open Complex
variable {m : Type*} [Fintype m]
lemma rtrace_smul_ofReal (c : ℝ) (M : Matrix m m ℂ) : rtrace ((c : ℂ) • M) = c*rtrace M := by
  unfold rtrace
  rw [Matrix.trace_smul,smul_eq_mul]
  simp
lemma frobSq_smul_ofReal (c : ℝ) (M : Matrix m m ℂ) :
    frobSq ((c : ℂ) • M) = c ^ 2*frobSq M := by
  rw [frobSq_eq_sum_norm_sq,frobSq_eq_sum_norm_sq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply,mul_pow,sq_abs]
variable (P : Params) (T : ℝ)
omit [Fintype m] in
lemma tilde_eq (M : Matrix m m ℂ) : P.tilde T M = (((P.L T)⁻¹ : ℝ) : ℂ) • M := by
  simp [Params.tilde]
omit [Fintype m] in
lemma hat_eq (M : Matrix m m ℂ) : P.hat T M = (((P.a T*P.L T ^ 2)⁻¹ : ℝ) : ℂ) • M := by
  simp [Params.hat]
omit [Fintype m] in
lemma hat_eq_smul_tilde (M : Matrix m m ℂ) :
    P.hat T M = (((P.a T*P.L T)⁻¹ : ℝ) : ℂ) • P.tilde T M := by
  rw [hat_eq,tilde_eq,smul_smul,← ofReal_mul]
  congr 1
  push_cast
  ring
lemma rtrace_hat (M : Matrix m m ℂ) :
    rtrace (P.hat T M) = (P.a T*P.L T)⁻¹*rtrace (P.tilde T M) := by
  rw [hat_eq_smul_tilde,rtrace_smul_ofReal]
lemma frobSq_hat (M : Matrix m m ℂ) :
    frobSq (P.hat T M) = ((P.a T*P.L T)⁻¹) ^ 2*frobSq (P.tilde T M) := by
  rw [hat_eq_smul_tilde,frobSq_smul_ofReal]
end Units
section TraceInputs
end TraceInputs
section Asymptotic
open Filter Asymptotics Topology
end Asymptotic
section Growth
end Growth
open Filter Asymptotics Topology Real
section Windows
open Set
variable (Z : ZeroConfig)
variable (T : ℝ)
variable {T}
end Windows
section FixedTConcrete
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
variable {Z P T}
end FixedTConcrete
section Main
open Filter Asymptotics Topology
end Main
section MainBC
open Filter Asymptotics Topology
variable {m : Type*} [Fintype m]
lemma d_le (P : Params) {T : ℝ} (h : 0≤ P.L T*T / (2*Real.pi)) :
    (P.d T : ℝ)≤ P.L T*T / (2*Real.pi) := Nat.floor_le h
end MainBC
section CalE
open Filter Topology Real
end CalE
end Assembly
end Zeta23
end
end

-- Zeta23.ThmD.Functional
section
noncomputable section
open Real intervalIntegral
namespace Zeta23
namespace ThmD
def theta (lam : ℝ) : ℝ := lam / Real.sqrt 2
def vStar (lam : ℝ) (s : ℝ) : ℝ := Real.cos (Real.sqrt 2*lam*s)
def bStar (lam : ℝ) : ℝ := ∫ s in (-(1:ℝ)/2)..(1/2),vStar lam s ^ 2
theorem theta_pos {lam : ℝ} (h : 0 < lam) : 0 < theta lam := by
  unfold theta; positivity
theorem theta_le {lam : ℝ} (h : lam≤1) (_h0 : 0≤ lam) : theta lam≤(Real.sqrt 2)⁻¹ := by
  unfold theta
  rw [div_le_iff₀ (by positivity),inv_mul_cancel₀ (by positivity)]
  exact h
theorem sqrt2_mul_half {lam : ℝ} : Real.sqrt 2*lam*(1 / 2) = theta lam := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold theta
  rw [eq_div_iff hs2.ne']
  ring_nf
  rw [hsq]
  ring
theorem sqrt2_mul_neg_half {lam : ℝ} : Real.sqrt 2*lam*(-(1:ℝ) / 2) = -theta lam := by
  have h := sqrt2_mul_half (lam := lam)
  ring_nf at h ⊢
  linarith
theorem bStar_eq {lam : ℝ} (h0 : 0 < lam) :
    bStar lam = 1 / 2+Real.sin (2*theta lam) / (4*theta lam) := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
  have hc : Real.sqrt 2*lam ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hθ : 0 < theta lam := theta_pos h0
  unfold bStar vStar
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc,integral_cos_sq,
    smul_eq_mul,sqrt2_mul_half,sqrt2_mul_neg_half,Real.sin_neg,Real.cos_neg,
    Real.sin_two_mul]
  have h2θ : Real.sqrt 2*lam = 2*theta lam := by
    have := sqrt2_mul_half (lam := lam)
    linarith
  rw [h2θ]
  have hne : (2:ℝ)*theta lam ≠ 0 := by positivity
  field_simp
  ring
end ThmD
end Zeta23
end
end

-- Zeta23.PrimeSideA.Defs
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace PrimeSide
structure Setting where
  T : ℝ
  lam : ℝ
  w : ℝ
namespace Setting
variable (p : Setting)
abbrev l : ℝ := Zeta23.l p.T
abbrev ell1 : ℝ := Zeta23.ell1 p.T
def L : ℝ := p.lam*Zeta23.l p.T
def X : ℝ := Real.exp p.L
def h : ℝ := 2*Real.pi / p.L
def d : ℕ := ⌊p.L*p.T / (2*Real.pi)⌋₊
def tau (k : ℤ) : ℝ := p.T+k*p.h
abbrev I : Set ℝ := Zeta23.Iwin p.T
end Setting
structure LocalFun where
  phiHat : ℝ → ℝ
  Phi : ℝ → ℝ
  Aphi : ℝ → ℝ
  g : ℝ → ℝ
  a : ℝ
  b : ℝ
variable (p : Setting) (F : LocalFun)
def Mform (Φ : ℝ → ℝ) (T : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ :=
  ∫ q in (Set.Icc T (2*T)) ×ˢ (Set.Icc T (2*T)),(Φ (q.1 - q.2)) ^ 2*u₁ q.1*u₂ q.2
end PrimeSide
end Zeta23
end
end


section
noncomputable section
namespace Zeta23
namespace PrimeSide
open scoped ArithmeticFunction
def acoef (n : ℕ) : ℝ := (Λ n : ℝ) / Real.sqrt n
def ycoef (n : ℕ) : ℝ := Real.log n
def primeRange (X : ℝ) : Finset ℕ := Finset.Ioc 0 ⌊X⌋₊
lemma PX_eq (X τ : ℝ) :
    Zeta23.PX X τ = -(1 / Real.pi) * ∑ n ∈ primeRange X, acoef n * Real.cos (τ * ycoef n) := rfl
lemma PX_continuous (X : ℝ) : Continuous (Zeta23.PX X) := by
  unfold Zeta23.PX
  fun_prop
variable (p : Setting) (F : LocalFun)
def GentryA (k l : ℤ) : ℝ :=
  ∫ τ : ℝ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau l) * Zeta23.nuX p.X τ
def trGtA : ℝ := (p.L)⁻¹ * ∑ k : Fin p.d, GentryA p F k k
end PrimeSide
end Zeta23
end
end

-- Zeta23.PrimeSideA.Basic
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace PrimeSide
def psiA (cϱ : ℝ) (p : Setting) (r : ℝ) : ℝ :=
  if r = 0 then p.L else min p.L (min (2 / |r|) (cϱ / (p.w*r ^ 2)))
structure LocalHyps (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where
  four_le_cϱ : 4≤ cϱ
  lam_pos : 0 < p.lam
  lam_le_one : p.lam≤1
  one_le_w : 1≤ p.w
  w_le : p.w≤ p.L / 8
  one_le_l : 1≤ p.l
  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r,F.phiHat (-r) = F.phiHat r
  phiHat_le_L : ∀ r,|F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r,|F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r,|F.phiHat r| * r ^ 2≤ cϱ / p.w
  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2*|r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r,F.phiHat r ^ 2*|r| ≤ 8+8*Real.log (cϱ*p.L / (4*p.w))
  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2*r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r,F.phiHat r ^ 2*r ^ 2≤8+2*(cϱ / p.w) ^ 2
  phiHat_sq_integral : ∫ r,F.phiHat r ^ 2 = 2*π*F.a*p.L
  phiHat_sq_fourier : ∀ y,∫ r,F.phiHat r ^ 2*Real.cos (r*y) = 2*π*F.Aphi y
  g_lower : ∀ y,max (p.L - 2*p.w - |y|) 0≤ F.g y
  g_le_Aphi : ∀ y,F.g y≤ F.Aphi y
  Aphi_le : ∀ y,F.Aphi y≤ max (p.L - |y|) 0
  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r,F.Phi (-r) = F.Phi r
  Phi_le_L : ∀ r,|F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r,|F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r,|F.Phi r| * r ^ 2≤ cϱ / p.w
  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2*|x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x,F.Phi x ^ 2*|x| ≤ 8+8*Real.log (cϱ*p.L / (4*p.w))
  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2*x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x,F.Phi x ^ 2*x ^ 2≤8+2*(cϱ / p.w) ^ 2
  Phi_zero : F.Phi 0 = F.a*p.L
  Phi_sq_integral : ∫ x,F.Phi x ^ 2 = 2*π*F.b*p.L
  Phi_sq_fourier : ∀ y,∫ x,F.Phi x ^ 2*Real.cos (x*y) = 2*π*F.g y
  poisson : ∀ τ τ',HasSum (fun k : ℤ => F.phiHat (τ - p.tau k)*F.phiHat (τ' - p.tau k))
    (p.L*F.Phi (τ - τ'))
  b_lower : 1 - 2*p.w / p.L≤ F.b
  b_le_a : F.b≤ F.a
  a_le_one : F.a≤1
  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0,psiA cϱ p r≤4+2*Real.log (cϱ*p.L / (4*p.w))
  integral_psi_sq_le : ∫ r,psiA cϱ p r ^ 2≤8*p.L
  phiHat_le_psi : ∀ r,|F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r,|F.Phi r| ≤ psiA cϱ p r
  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ,|Zeta23.PiX p.X τ| ≤ 3*Real.sqrt p.X / (1+|τ|)
section MformLemmas
variable {Φ : ℝ → ℝ} {T : ℝ}
end MformLemmas
section SupBound
variable {Φ : ℝ → ℝ} {T : ℝ}
end SupBound
section Regime
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma Setting.X_pos (p : Setting) : 0 < p.X := Real.exp_pos _
lemma Setting.le_l_of_T {p : Setting} {l₀ : ℝ} (hT : 2*π*Real.exp l₀≤ p.T) : l₀≤ p.l := by
  have h2π : (0:ℝ) < 2*π := by positivity
  have h : Real.exp l₀≤ p.T / (2*π) := by rw [le_div_iff₀ h2π]; linarith
  calc l₀ = Real.log (Real.exp l₀) := (Real.log_exp _).symm
    _≤ Real.log (p.T / (2*π)) := Real.log_le_log (Real.exp_pos _) h
    _ = p.l := rfl
lemma Setting.twopi_le_T {p : Setting} {l₀ : ℝ} (hl₀ : 0≤ l₀) (hT : 2*π*Real.exp l₀≤ p.T) :
    2*π≤ p.T := by
  have : (1:ℝ)≤ Real.exp l₀ := Real.one_le_exp hl₀
  nlinarith [Real.pi_pos]
lemma Setting.one_le_T {p : Setting} {l₀ : ℝ} (hl₀ : 0≤ l₀) (hT : 2*π*Real.exp l₀≤ p.T) :
    1≤ p.T := by
  have := Setting.twopi_le_T hl₀ hT; linarith [Real.pi_gt_three]
lemma Setting.le_X_of_T {p : Setting} (hlam : 0 < p.lam) {x₀ : ℝ}
    (hT : 2*π*Real.exp (|x₀| / p.lam)≤ p.T) : x₀≤ p.X := by
  have hl : |x₀| / p.lam≤ p.l := Setting.le_l_of_T hT
  have h1 : |x₀| ≤ p.lam*p.l := by rwa [div_le_iff₀' hlam] at hl
  calc x₀≤|x₀| := le_abs_self _
    _≤ p.lam*p.l := h1
    _≤ Real.exp (p.lam*p.l) := by linarith [Real.add_one_le_exp (p.lam*p.l)]
    _ = p.X := rfl
lemma LocalHyps.eight_le_L (hF : LocalHyps cϱ p F) : 8≤ p.L := by
  linarith [hF.one_le_w,hF.w_le]
lemma LocalHyps.L_pos (hF : LocalHyps cϱ p F) : 0 < p.L := by linarith [hF.eight_le_L]
lemma LocalHyps.b_pos (hF : LocalHyps cϱ p F) : 0 < F.b := by
  have h1 : 2*p.w / p.L≤1 / 4 := by
    rw [div_le_iff₀ hF.L_pos]; linarith [hF.w_le]
  linarith [hF.b_lower]
lemma LocalHyps.a_pos (hF : LocalHyps cϱ p F) : 0 < F.a := hF.b_pos.trans_le hF.b_le_a
structure LocalHypsCore (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where
  four_le_cϱ : 4≤ cϱ
  lam_pos : 0 < p.lam
  lam_le_one : p.lam≤1
  one_le_w : 1≤ p.w
  w_le : p.w≤ p.L / 8
  one_le_l : 1≤ p.l
  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r,F.phiHat (-r) = F.phiHat r
  phiHat_le_L : ∀ r,|F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r,|F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r,|F.phiHat r| * r ^ 2≤ cϱ / p.w
  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2*|r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r,F.phiHat r ^ 2*|r| ≤ 8+8*Real.log (cϱ*p.L / (4*p.w))
  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2*r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r,F.phiHat r ^ 2*r ^ 2≤8+2*(cϱ / p.w) ^ 2
  phiHat_sq_integral : ∫ r,F.phiHat r ^ 2 = 2*π*F.a*p.L
  phiHat_sq_fourier : ∀ y,∫ r,F.phiHat r ^ 2*Real.cos (r*y) = 2*π*F.Aphi y
  g_nonneg : ∀ y,0≤ F.g y
  g_le_Aphi : ∀ y,F.g y≤ F.Aphi y
  Aphi_le : ∀ y,F.Aphi y≤ max (p.L - |y|) 0
  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r,F.Phi (-r) = F.Phi r
  Phi_le_L : ∀ r,|F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r,|F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r,|F.Phi r| * r ^ 2≤ cϱ / p.w
  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2*|x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x,F.Phi x ^ 2*|x| ≤ 8+8*Real.log (cϱ*p.L / (4*p.w))
  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2*x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x,F.Phi x ^ 2*x ^ 2≤8+2*(cϱ / p.w) ^ 2
  Phi_zero : F.Phi 0 = F.a*p.L
  Phi_sq_integral : ∫ x,F.Phi x ^ 2 = 2*π*F.b*p.L
  Phi_sq_fourier : ∀ y,∫ x,F.Phi x ^ 2*Real.cos (x*y) = 2*π*F.g y
  poisson : ∀ τ τ',HasSum (fun k : ℤ => F.phiHat (τ - p.tau k)*F.phiHat (τ' - p.tau k))
    (p.L*F.Phi (τ - τ'))
  b_ge_half : 1 / 2≤ F.b
  b_le_a : F.b≤ F.a
  a_le_one : F.a≤1
  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0,psiA cϱ p r≤4+2*Real.log (cϱ*p.L / (4*p.w))
  integral_psi_sq_le : ∫ r,psiA cϱ p r ^ 2≤8*p.L
  phiHat_le_psi : ∀ r,|F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r,|F.Phi r| ≤ psiA cϱ p r
  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ,|Zeta23.PiX p.X τ| ≤ 3*Real.sqrt p.X / (1+|τ|)
def EventuallyAtCore (cϱ lam : ℝ) (P : Setting → LocalFun → Prop) : Prop :=
  ∃ T₀ : ℝ,∀ (p : Setting) (F : LocalFun),p.lam = lam → T₀≤ p.T → LocalHypsCore cϱ p F → P p F
lemma LocalHypsCore.eight_le_L (hF : LocalHypsCore cϱ p F) : 8≤ p.L := by
  linarith [hF.one_le_w,hF.w_le]
lemma LocalHypsCore.L_pos (hF : LocalHypsCore cϱ p F) : 0 < p.L := by
  linarith [hF.eight_le_L]
lemma LocalHypsCore.b_pos (hF : LocalHypsCore cϱ p F) : 0 < F.b := by
  linarith [hF.b_ge_half]
lemma LocalHypsCore.a_pos (hF : LocalHypsCore cϱ p F) : 0 < F.a := hF.b_pos.trans_le hF.b_le_a
lemma LocalHypsCore.Aphi_nonneg (hF : LocalHypsCore cϱ p F) (y : ℝ) : 0≤ F.Aphi y :=
  (hF.g_nonneg y).trans (hF.g_le_Aphi y)
lemma LocalHypsCore.phiHat_sq_mul_integrable_of_bdd (hF : LocalHypsCore cϱ p F) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x,|g x| ≤ c) :
    Integrable (fun r => F.phiHat r ^ 2*g r) := by
  have := hF.phiHat_sq_integrable.bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hc x))
  simpa only [mul_comm] using this
structure LocalHypsCoreW (cϱ : ℝ) (p : Setting) (F : LocalFun) : Prop where
  four_le_cϱ : 4≤ cϱ
  lam_pos : 0 < p.lam
  one_le_w : 1≤ p.w
  w_le : p.w≤ p.L / 8
  one_le_l : 1≤ p.l
  phiHat_cont : Continuous F.phiHat
  phiHat_even : ∀ r,F.phiHat (-r) = F.phiHat r
  phiHat_le_L : ∀ r,|F.phiHat r| ≤ p.L
  phiHat_le_inv : ∀ r,|F.phiHat r| * |r| ≤ 2
  phiHat_le_sq : ∀ r,|F.phiHat r| * r ^ 2≤ cϱ / p.w
  phiHat_sq_integrable : Integrable (fun r => F.phiHat r ^ 2)
  phiHat_sq_mul_abs_integrable : Integrable (fun r => F.phiHat r ^ 2*|r|)
  integral_phiHat_sq_mul_abs_le :
    ∫ r,F.phiHat r ^ 2*|r| ≤ 8+8*Real.log (cϱ*p.L / (4*p.w))
  phiHat_sq_mul_sq_integrable : Integrable (fun r => F.phiHat r ^ 2*r ^ 2)
  integral_phiHat_sq_mul_sq_le : ∫ r,F.phiHat r ^ 2*r ^ 2≤8+2*(cϱ / p.w) ^ 2
  phiHat_sq_integral : ∫ r,F.phiHat r ^ 2 = 2*π*F.a*p.L
  phiHat_sq_fourier : ∀ y,∫ r,F.phiHat r ^ 2*Real.cos (r*y) = 2*π*F.Aphi y
  g_nonneg : ∀ y,0≤ F.g y
  g_le_Aphi : ∀ y,F.g y≤ F.Aphi y
  Aphi_le : ∀ y,F.Aphi y≤ max (p.L - |y|) 0
  Phi_contDiff : ContDiff ℝ 1 F.Phi
  Phi_even : ∀ r,F.Phi (-r) = F.Phi r
  Phi_le_L : ∀ r,|F.Phi r| ≤ p.L
  Phi_le_inv : ∀ r,|F.Phi r| * |r| ≤ 2
  Phi_le_sq : ∀ r,|F.Phi r| * r ^ 2≤ cϱ / p.w
  Phi_sq_integrable : Integrable (fun x => F.Phi x ^ 2)
  Phi_sq_mul_abs_integrable : Integrable (fun x => F.Phi x ^ 2*|x|)
  integral_Phi_sq_mul_abs_le :
    ∫ x,F.Phi x ^ 2*|x| ≤ 8+8*Real.log (cϱ*p.L / (4*p.w))
  Phi_sq_mul_sq_integrable : Integrable (fun x => F.Phi x ^ 2*x ^ 2)
  integral_Phi_sq_mul_sq_le : ∫ x,F.Phi x ^ 2*x ^ 2≤8+2*(cϱ / p.w) ^ 2
  Phi_zero : F.Phi 0 = F.a*p.L
  Phi_sq_integral : ∫ x,F.Phi x ^ 2 = 2*π*F.b*p.L
  Phi_sq_fourier : ∀ y,∫ x,F.Phi x ^ 2*Real.cos (x*y) = 2*π*F.g y
  poisson : ∀ τ τ',HasSum (fun k : ℤ => F.phiHat (τ - p.tau k)*F.phiHat (τ' - p.tau k))
    (p.L*F.Phi (τ - τ'))
  b_ge_half : 1 / 2≤ F.b
  b_le_a : F.b≤ F.a
  a_le_one : F.a≤1
  psi_integrable : Integrable (psiA cϱ p)
  psi_sq_integrable : Integrable (fun r => psiA cϱ p r ^ 2)
  integral_psi_Ioi_le : ∫ r in Set.Ioi 0,psiA cϱ p r≤4+2*Real.log (cϱ*p.L / (4*p.w))
  integral_psi_sq_le : ∫ r,psiA cϱ p r ^ 2≤8*p.L
  phiHat_le_psi : ∀ r,|F.phiHat r| ≤ psiA cϱ p r
  Phi_le_psi : ∀ r,|F.Phi r| ≤ psiA cϱ p r
  PiX_cont : Continuous (Zeta23.PiX p.X)
  PiX_bound : ∀ τ,|Zeta23.PiX p.X τ| ≤ 3*Real.sqrt p.X / (1+|τ|)
lemma LocalHypsCore.toCoreW {cϱ : ℝ} {p : Setting} {F : LocalFun} (hF : LocalHypsCore cϱ p F) :
    LocalHypsCoreW cϱ p F :=
  ⟨hF.four_le_cϱ,hF.lam_pos,hF.one_le_w,hF.w_le,hF.one_le_l,hF.phiHat_cont,hF.phiHat_even,hF.phiHat_le_L,hF.phiHat_le_inv,hF.phiHat_le_sq,hF.phiHat_sq_integrable,hF.phiHat_sq_mul_abs_integrable,hF.integral_phiHat_sq_mul_abs_le,hF.phiHat_sq_mul_sq_integrable,hF.integral_phiHat_sq_mul_sq_le,hF.phiHat_sq_integral,hF.phiHat_sq_fourier,hF.g_nonneg,hF.g_le_Aphi,hF.Aphi_le,hF.Phi_contDiff,hF.Phi_even,hF.Phi_le_L,hF.Phi_le_inv,hF.Phi_le_sq,hF.Phi_sq_integrable,hF.Phi_sq_mul_abs_integrable,hF.integral_Phi_sq_mul_abs_le,hF.Phi_sq_mul_sq_integrable,hF.integral_Phi_sq_mul_sq_le,hF.Phi_zero,hF.Phi_sq_integral,hF.Phi_sq_fourier,hF.poisson,hF.b_ge_half,hF.b_le_a,hF.a_le_one,hF.psi_integrable,hF.psi_sq_integrable,hF.integral_psi_Ioi_le,hF.integral_psi_sq_le,hF.phiHat_le_psi,hF.Phi_le_psi,hF.PiX_cont,hF.PiX_bound⟩
lemma LocalHypsCoreW.eight_le_L {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 8≤ p.L := by
  linarith [hF.one_le_w,hF.w_le]
lemma LocalHypsCoreW.L_pos {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 0 < p.L := by
  linarith [hF.eight_le_L]
lemma LocalHypsCoreW.b_pos {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 0 < F.b := by
  linarith [hF.b_ge_half]
lemma LocalHypsCoreW.a_pos {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) : 0 < F.a := hF.b_pos.trans_le hF.b_le_a
lemma LocalHypsCoreW.Aphi_nonneg {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) (y : ℝ) : 0≤ F.Aphi y :=
  (hF.g_nonneg y).trans (hF.g_le_Aphi y)
lemma LocalHypsCoreW.phiHat_sq_mul_integrable_of_bdd {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCoreW cϱ p F) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x,|g x| ≤ c) :
    Integrable (fun r => F.phiHat r ^ 2*g r) := by
  have := hF.phiHat_sq_integrable.bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hc x))
  simpa only [mul_comm] using this
end Regime
section TraceLemmas
lemma two_min_div_le_sin {y L : ℝ} (hL : 0 < L) (hy0 : 0≤ y) (hyL : y≤ L) :
    2*min y (L - y) / L≤ Real.sin (π*y / L) := by
  rcases le_total y (L - y) with h | h
  · rw [min_eq_left h]
    have hx : π*y / L≤π / 2 := by
      rw [div_le_div_iff₀ hL two_pos]; nlinarith [Real.pi_pos]
    calc 2*y / L = 2 / π*(π*y / L) := by field_simp
      _≤ Real.sin (π*y / L) := Real.mul_le_sin (by positivity) hx
  · rw [min_eq_right h]
    have hs : Real.sin (π*y / L) = Real.sin (π*(L - y) / L) := by
      rw [← Real.sin_pi_sub]; congr 1; field_simp
    rw [hs]
    have hLy : 0≤ L - y := by linarith
    have hx : π*(L - y) / L≤π / 2 := by
      rw [div_le_div_iff₀ hL two_pos]; nlinarith [Real.pi_pos]
    calc 2*(L - y) / L = 2 / π*(π*(L - y) / L) := by field_simp
      _≤ Real.sin (π*(L - y) / L) := Real.mul_le_sin (by positivity) hx
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma LocalHyps.Aphi_nonneg (hF : LocalHyps cϱ p F) (y : ℝ) : 0≤ F.Aphi y :=
  ((le_max_right _ _).trans (hF.g_lower y)).trans (hF.g_le_Aphi y)
lemma riemann_sum_monotone {μ : ℝ → ℝ} {T h : ℝ} (hh : 0 < h) (hhT : h≤ T)
    (hmono : MonotoneOn μ (Set.Ici (T - h))) (hnonneg : ∀ x,T - h≤ x → 0≤μ x) :
    |h*∑ k ∈ Finset.range ⌊T / h⌋₊,μ (T+k*h) - ∫ x in T..(2*T),μ x|
      ≤ 2*h*μ (2*T) := by
  have hT : 0 < T := hh.trans_le hhT
  obtain ⟨d,hd⟩ : ∃ d : ℕ,d = ⌊T / h⌋₊ := ⟨_,rfl⟩
  rw [← hd]
  have hdh : (d : ℝ)*h≤ T := by
    have := Nat.floor_le (div_nonneg hT.le hh.le); rw [← hd] at this
    rwa [le_div_iff₀ hh] at this
  have hdh' : T < (d+1 : ℝ)*h := by
    have := Nat.lt_floor_add_one (T / h); rw [← hd] at this
    rwa [div_lt_iff₀ hh] at this
  have hd1 : 1≤ d := by
    have : (1:ℝ)≤ T / h := by rw [le_div_iff₀ hh]; linarith
    exact_mod_cast (Nat.one_le_floor_iff _).2 this |>.trans_eq hd.symm
  set f : ℝ → ℝ := fun s => μ (T+h*s) with hf
  have hfmono : ∀ a : ℝ,-1≤ a → MonotoneOn f (Set.Ici a) := by
    intro a ha x hx y hy hxy
    apply hmono
    · simp only [Set.mem_Ici] at hx ⊢; nlinarith
    · simp only [Set.mem_Ici] at hy ⊢; nlinarith
    · nlinarith
  have hμint : ∀ a b : ℝ,T - h≤ a → T - h≤ b → IntervalIntegrable μ volume a b := by
    intro a b ha hb
    apply MonotoneOn.intervalIntegrable
    exact hmono.mono (by
      intro x hx; simp only [Set.mem_Ici]
      rcases Set.mem_uIcc.1 hx with ⟨h1,_⟩ | ⟨h1,_⟩ <;> linarith)
  have hcov : ∀ a : ℝ,∫ s in (0:ℝ)..a,f s = h⁻¹*∫ x in T..(T+h*a),μ x := by
    intro a
    have e := intervalIntegral.integral_comp_mul_add (a := 0) (b := a) μ hh.ne' T
    rw [mul_zero,zero_add,smul_eq_mul,show h*a+T = T+h*a by ring] at e
    rw [← e]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hf]; ring_nf
  have hup : h*∑ k ∈ Finset.range d,μ (T+k*h)≤∫ x in T..(2*T),μ x := by
    have h1 := (hfmono 0 (by norm_num)).mono
      (show Set.Icc (0:ℝ) (0+d) ⊆ Set.Ici 0 from fun x hx => hx.1) |>.sum_le_integral
    simp only [zero_add] at h1
    rw [hcov] at h1
    have h2 : ∑ k ∈ Finset.range d,μ (T+k*h) = ∑ i ∈ Finset.range d,f (i : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_; simp [hf,mul_comm]
    rw [h2]
    have h3 : h*∑ i ∈ Finset.range d,f (i : ℝ)≤∫ x in T..(T+h*d),μ x := by
      have := mul_le_mul_of_nonneg_left h1 hh.le
      rwa [← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul] at this
    refine h3.trans ?_
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hμint T (T+h*d) (by linarith) (by nlinarith))
      (hμint (T+h*d) (2*T) (by nlinarith) (by linarith))
    rw [← hsplit]
    have : 0≤∫ x in (T+h*d)..(2*T),μ x :=
      intervalIntegral.integral_nonneg (by nlinarith) fun x hx => hnonneg x (by nlinarith [hx.1])
    linarith
  have hlo : (∫ x in T..(2*T),μ x) - 2*h*μ (2*T)
      ≤ h*∑ k ∈ Finset.range d,μ (T+k*h) := by
    obtain ⟨d',rfl⟩ : ∃ d',d = d'+1 := ⟨d - 1,(Nat.sub_add_cancel hd1).symm⟩
    have h1 := (hfmono 0 (by norm_num)).mono
      (show Set.Icc (0:ℝ) (0+d') ⊆ Set.Ici 0 from fun x hx => hx.1) |>.integral_le_sum
    simp only [zero_add] at h1
    rw [hcov] at h1
    have h2 : ∑ i ∈ Finset.range d',f ((i+1 : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range (d'+1),μ (T+k*h) := by
      rw [Finset.sum_range_succ']
      have : ∑ i ∈ Finset.range d',f ((i+1 : ℕ) : ℝ)
          = ∑ k ∈ Finset.range d',μ (T+((k+1 : ℕ) : ℝ)*h) := by
        refine Finset.sum_congr rfl fun k _ => ?_; simp [hf,mul_comm]
      rw [this]
      have : 0≤μ (T+((0:ℕ):ℝ)*h) := hnonneg _ (by simp; linarith)
      linarith
    have h3 : (∫ x in T..(T+h*d'),μ x)≤ h*∑ k ∈ Finset.range (d'+1),μ (T+k*h) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) hh.le
      rwa [← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul] at this
    refine le_trans ?_ h3
    push_cast at hdh hdh'
    have hlen : 2*T - (T+h*d')≤2*h := by nlinarith
    have hlen0 : T+h*d'≤2*T := by nlinarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hμint T (T+h*d') (by linarith) (by nlinarith))
      (hμint (T+h*d') (2*T) (by nlinarith) (by linarith))
    rw [← hsplit]
    have hμ2T : 0≤μ (2*T) := hnonneg _ (by linarith)
    have : ∫ x in (T+h*d')..(2*T),μ x≤2*h*μ (2*T) := by
      calc ∫ x in (T+h*d')..(2*T),μ x
          ≤ ∫ x in (T+h*d')..(2*T),μ (2*T) := by
            apply intervalIntegral.integral_mono_on hlen0
              (hμint _ _ (by nlinarith) (by linarith)) intervalIntegrable_const
            intro x hx
            exact hmono (by simp only [Set.mem_Ici]; nlinarith [hx.1])
              (by simp only [Set.mem_Ici]; linarith) hx.2
        _ = (2*T - (T+h*d'))*μ (2*T) := by
            rw [intervalIntegral.integral_const,smul_eq_mul]
        _≤2*h*μ (2*T) := by gcongr
    linarith
  exact abs_le.2 ⟨by linarith,by linarith⟩
end TraceLemmas
section TraceAnalytic
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma LocalHyps.phiHat_sq_mul_integrable_of_bdd (hF : LocalHyps cϱ p F) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x,|g x| ≤ c) :
    Integrable (fun r => F.phiHat r ^ 2*g r) := by
  have := hF.phiHat_sq_integrable.bdd_mul hg.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hc x))
  simpa only [mul_comm] using this
lemma Setting.d_le (p : Setting) (h : 0≤ p.L*p.T) : (p.d : ℝ)≤ p.L*p.T / (2*π) :=
  Nat.floor_le (by positivity)
lemma Setting.d_eq_floor (p : Setting) (hL : 0 < p.L) : p.d = ⌊p.T / p.h⌋₊ := by
  simp only [Setting.d,Setting.h]
  congr 1
  field_simp
lemma Setting.tau_natCast (p : Setting) (k : ℕ) : p.tau k = p.T+k*p.h := by
  simp [Setting.tau]
lemma Setting.tau_mem (p : Setting) (hL : 0 < p.L) (hT : 0≤ p.T) {k : ℕ} (hk : k ∈ Finset.range p.d) :
    p.T≤ p.tau k∧ p.tau k≤2*p.T := by
  rw [Setting.tau_natCast]
  have hh : 0 < p.h := by simp only [Setting.h]; positivity
  have hk' : (k : ℝ)+1≤ p.d := by exact_mod_cast Finset.mem_range.1 hk
  have hd : (p.d : ℝ)*p.h≤ p.T := by
    have := p.d_le (by positivity)
    simp only [Setting.h]
    rw [le_div_iff₀ (by positivity)] at this
    calc (p.d : ℝ)*(2*π / p.L) = (p.d*(2*π)) / p.L := by ring
      _≤(p.L*p.T) / p.L := by gcongr
      _ = p.T := by field_simp
  constructor
  · nlinarith
  · nlinarith
end TraceAnalytic
end PrimeSide
end Zeta23
end
end

-- Zeta23.PrimeSideB.PPKernel
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction ComplexConjugate
namespace Zeta23
namespace PrimeSide
section Basics
end Basics
section Shear
variable {Φ : ℝ → ℝ} {T : ℝ}
end Shear
section CosIntegral
variable {T : ℝ}
end CosIntegral
section PairDecomp
variable {Φ : ℝ → ℝ} {T : ℝ}
def Sp (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (0:ℝ)..T,Φ x ^ 2*Real.sin (x*y)
def Sm (Φ : ℝ → ℝ) (T y : ℝ) : ℝ := ∫ x in (-T)..0,Φ x ^ 2*Real.sin (x*y)
end PairDecomp
section MVapply
variable {C : ℝ}
end MVapply
end PrimeSide
end Zeta23
end
end

-- Zeta23.Poisson.PaperFT
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
theorem paperFT_def (f : ℝ → ℂ) (z : ℂ) : paperFT f z = ∫ u : ℝ,f u*cexp (I*z*u) := rfl
theorem integral_const_mul_C (r : ℂ) (f : ℝ → ℂ) : (∫ a,r*f a) = r*∫ a,f a :=
  integral_const_mul r f
theorem integral_mul_const_C (r : ℂ) (f : ℝ → ℂ) : (∫ a,f a*r) = (∫ a,f a)*r :=
  integral_mul_const r f
theorem paperFT_ofReal_eq_fourier (f : ℝ → ℂ) (s : ℝ) :
    paperFT f s = 𝓕 f (-s / (2*π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold paperFT
  congr 1 with u
  rw [smul_eq_mul,mul_comm (f u)]
  congr 1
  congr 1
  push_cast
  field_simp
theorem fourier_eq_paperFT (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = paperFT f (-(2*π*w)) := by
  have := paperFT_ofReal_eq_fourier f (-(2*π*w))
  push_cast at this ⊢
  rw [this]
  field_simp
theorem norm_cexp_I_mul (z : ℂ) (u : ℝ) : ‖cexp (I*z*u)‖ = Real.exp (-(z.im*u)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]
theorem norm_cexp_I_mul_le {z : ℂ} {u Λ : ℝ} (hu : |u| ≤ Λ) :
    ‖cexp (I*z*u)‖ ≤ Real.exp (|z.im| * Λ) := by
  rw [norm_cexp_I_mul,Real.exp_le_exp]
  calc -(z.im*u)≤|z.im*u| := neg_le_abs _
    _ = |z.im| * |u| := abs_mul _ _
    _≤|z.im| * Λ := by gcongr
theorem norm_paperFT_le {f : ℝ → ℂ} {Λ : ℝ} (hfi : Integrable f)
    (hsupp : ∀ u,f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ ≤ Real.exp (|z.im| * Λ)*∫ u,‖f u‖ := by
  rw [paperFT_def,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  by_cases hu : f u = 0
  · simp [hu]
  · rw [mul_comm]
    gcongr
    exact norm_cexp_I_mul_le (hsupp u hu)
theorem paperFT_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (z : ℂ) :
    paperFT (deriv f) z = -(I*z)*paperFT f z := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfd : ∀ x,HasDerivAt f (deriv f x) x := fun x => (hf.differentiable (by norm_num) x).hasDerivAt
  have hv : ∀ x : ℝ,HasDerivAt (fun u : ℝ => cexp (I*z*u)) (I*z*cexp (I*z*x)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => I*z*u) (I*z*1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul (I*z)
    simpa [mul_comm] using h1.cexp
  have hcv : Continuous (fun u : ℝ => cexp (I*z*u)) := by fun_prop
  have hcv' : Continuous (fun u : ℝ => I*z*cexp (I*z*u)) := by fun_prop
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f)
    (v := fun u : ℝ => cexp (I*z*u)) (u' := deriv f)
    (v' := fun x : ℝ => I*z*cexp (I*z*x))
    (fun x _ => hfd x) (fun x _ => hv x)
    ((hf.continuous.mul hcv').integrable_of_hasCompactSupport hsupp.mul_right)
    ((hf'.mul hcv).integrable_of_hasCompactSupport hsupp.deriv.mul_right)
    ((hf.continuous.mul hcv).integrable_of_hasCompactSupport hsupp.mul_right)
  have : (fun u : ℝ => f u*(I*z*cexp (I*z*u))) = fun u => (I*z)*(f u*cexp (I*z*u)) := by
    funext u; ring
  rw [this,integral_const_mul] at key
  have key' : I*z*paperFT f z = -paperFT (deriv f) z := by
    rw [paperFT_def,paperFT_def]; exact key
  linear_combination key'
theorem paperFT_deriv_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : HasCompactSupport f)
    (z : ℂ) : paperFT (deriv (deriv f)) z = -z ^ 2*paperFT f z := by
  have h1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  rw [paperFT_deriv h1 hsupp.deriv,paperFT_deriv (hf.of_le (by norm_num)) hsupp]
  ring_nf
  rw [I_sq]
  ring
theorem hasCompactSupport_of_support_subset_abs {E : Type*} [Zero E] {f : ℝ → E} {Λ : ℝ}
    (hsupp : ∀ u,f u ≠ 0 → |u| ≤ Λ) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -Λ) (b := Λ)) ?_
  intro u hu
  exact abs_le.mp (hsupp u hu)
theorem tsupport_subset_of_support_subset_abs {E : Type*} [Zero E] {f : ℝ → E} {Λ : ℝ}
    (hsupp : ∀ u,f u ≠ 0 → |u| ≤ Λ) : tsupport f ⊆ Icc (-Λ) Λ :=
  closure_minimal (fun u hu => abs_le.mp (hsupp u hu)) isClosed_Icc
theorem norm_paperFT_mul_sq_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : ∀ u,f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ^ 2≤ Real.exp (|z.im| * Λ)*∫ u,‖deriv (deriv f) u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp2 : ∀ u,deriv (deriv f) u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f :=
      tsupport_deriv_subset (support_deriv_subset (Function.mem_support.mpr hu))
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv (deriv f)) :=
    (hf.deriv'.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv.deriv
  have := norm_paperFT_le hint hsupp2 z
  rw [paperFT_deriv_deriv hf hcs,norm_mul,norm_neg,norm_pow,mul_comm] at this
  exact this
end Zeta23
end

-- Zeta23.Taper.Basic
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
theorem TaperProfile.nonneg {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) (x : ℝ) : 0≤ϱ x := by
  rw [← hϱ.eq_zero 0 le_rfl]
  rcases le_total 0 x with h | h
  · exact hϱ.monotone h
  · rw [hϱ.eq_zero x h,hϱ.eq_zero 0 le_rfl]
theorem TaperProfile.le_one {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) (x : ℝ) : ϱ x≤1 := by
  rw [← hϱ.eq_one 1 le_rfl]
  rcases le_total x 1 with h | h
  · exact hϱ.monotone h
  · rw [hϱ.eq_one x h,hϱ.eq_one 1 le_rfl]
theorem TaperProfile.continuous {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) : Continuous ϱ :=
  hϱ.contDiff.continuous
namespace Taper
noncomputable def supDeriv (ϱ : ℝ → ℝ) : ℝ := ⨆ x : ℝ,|deriv ϱ x|
noncomputable def l1Deriv2 (ϱ : ℝ → ℝ) : ℝ := ∫ x : ℝ,|deriv (deriv ϱ) x|
noncomputable def cRho (ϱ : ℝ → ℝ) : ℝ :=
  4*(⨆ x : ℝ,|deriv ϱ x|)+4*∫ x : ℝ,|deriv (deriv ϱ) x|
theorem cRho_eq (ϱ : ℝ → ℝ) : cRho ϱ = 4*supDeriv ϱ+4*l1Deriv2 ϱ := rfl
variable (ϱ : ℝ → ℝ) (L w : ℝ)
noncomputable def phi (u : ℝ) : ℝ := ϱ ((L / 2 - |u|) / w)
noncomputable def aConst : ℝ := L⁻¹*∫ u : ℝ,(phi ϱ L w u) ^ 2
noncomputable def bConst : ℝ := L⁻¹*∫ u : ℝ,(phi ϱ L w u) ^ 4
noncomputable def phiHat (z : ℂ) : ℂ := paperFT (fun u => (phi ϱ L w u : ℂ)) z
noncomputable def phiHatR (r : ℝ) : ℝ := (phiHat ϱ L w (r : ℂ)).re
noncomputable def Phi (z : ℂ) : ℂ := paperFT (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)) z
noncomputable def PhiR (r : ℝ) : ℝ := (Phi ϱ L w (r : ℂ)).re
noncomputable def g (y : ℝ) : ℝ := Params.autocorr (fun u => (phi ϱ L w u) ^ 2) y
noncomputable def Aphi (y : ℝ) : ℝ := Params.autocorr (phi ϱ L w) y
noncomputable def psi (r : ℝ) : ℝ :=
  if r = 0 then L else min L (min (2 / |r|) (cRho ϱ / (w*r ^ 2)))
section Basic
variable {ϱ L w}
theorem phi_even (u : ℝ) : phi ϱ L w (-u) = phi ϱ L w u := by
  simp [phi,abs_neg]
theorem phi_nonneg (hϱ : TaperProfile ϱ) (u : ℝ) : 0≤ phi ϱ L w u := hϱ.nonneg _
theorem phi_le_one (hϱ : TaperProfile ϱ) (u : ℝ) : phi ϱ L w u≤1 := hϱ.le_one _
theorem phi_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2≤|u|) :
    phi ϱ L w u = 0 := by
  unfold phi
  apply hϱ.eq_zero
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith
theorem phi_eq_one (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : |u| ≤ L / 2 - w) :
    phi ϱ L w u = 1 := by
  unfold phi
  apply hϱ.eq_one
  rw [ge_iff_le,le_div_iff₀ hw]
  linarith
theorem phi_support_subset (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    Function.support (phi ϱ L w) ⊆ Icc (-(L / 2)) (L / 2) := by
  intro u hu
  rw [Function.mem_support] at hu
  by_contra h
  apply hu (phi_eq_zero hϱ hw _)
  rw [mem_Icc,not_and_or,not_le,not_le] at h
  rcases h with h | h
  · exact le_trans (by linarith) (neg_le_abs u)
  · exact le_trans (by linarith) (le_abs_self u)
theorem phi_hasCompactSupport (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    HasCompactSupport (phi ϱ L w) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (phi_support_subset hϱ hw)
theorem phi_eq_mul (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (u : ℝ) :
    phi ϱ L w u = ϱ ((L / 2 - u) / w)*ϱ ((L / 2+u) / w) := by
  unfold phi
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h,hϱ.eq_one ((L / 2+u) / w),mul_one]
    rw [ge_iff_le,le_div_iff₀ hw]; linarith
  · rw [abs_of_nonpos h,hϱ.eq_one ((L / 2 - u) / w),one_mul]
    · ring_nf
    rw [ge_iff_le,le_div_iff₀ hw]; linarith
theorem phi_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    ContDiff ℝ 3 (phi ϱ L w) := by
  have : phi ϱ L w = fun u => ϱ ((L / 2 - u) / w)*ϱ ((L / 2+u) / w) :=
    funext (phi_eq_mul hϱ hw hwL)
  rw [this]
  apply ContDiff.mul
  · exact hϱ.contDiff.comp (by fun_prop)
  · exact hϱ.contDiff.comp (by fun_prop)
theorem phi_continuous (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    Continuous (phi ϱ L w) :=
  (phi_contDiff hϱ hw hwL).continuous
end Basic
end Taper
end Zeta23
end

-- Zeta23.Taper.Norms
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Taper
section Norms
variable {ϱ : ℝ → ℝ} {L w : ℝ}
private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {y : ℝ}
    (hd : DifferentiableAt ℝ f y) : 0≤ deriv f y := by
  have h := hd.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases lt_or_gt_of_ne (hx : x ≠ y) with hlt | hgt
  · rw [slope_def_field]
    have h := div_nonneg (show (0 : ℝ)≤ f y - f x by linarith [hf hlt.le])
      (show (0 : ℝ)≤ y - x by linarith)
    rwa [show (f y - f x) / (y - x) = (f x - f y) / (x - y) by
      rw [← neg_sub (f x) (f y),← neg_sub x y,neg_div_neg_eq]] at h
  · rw [slope_def_field]
    exact div_nonneg (by linarith [hf hgt.le]) (by linarith)
private lemma rho_differentiable (hϱ : TaperProfile ϱ) : Differentiable ℝ ϱ :=
  hϱ.contDiff.differentiable (by norm_num)
private lemma deriv_phi_pos (hϱ : TaperProfile ϱ) (_hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (phi ϱ L w) u = -(deriv ϱ ((L / 2 - u) / w) / w) := by
  have hev : phi ϱ L w =ᶠ[nhds u] (fun v => ϱ ((L / 2 - v) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    unfold phi
    rw [abs_of_pos hv]
  rw [hev.deriv_eq]
  have hg : HasDerivAt (fun v : ℝ => (L / 2 - v) / w) (-1 / w) u := by
    have h1 : HasDerivAt (fun v : ℝ => L / 2 - v) (-1) u := (hasDerivAt_id u).const_sub (L / 2)
    exact h1.div_const w
  have hϱd : HasDerivAt ϱ (deriv ϱ ((L / 2 - u) / w)) ((L / 2 - u) / w) :=
    (rho_differentiable hϱ _).hasDerivAt
  have hcomp : HasDerivAt (fun v : ℝ => ϱ ((L / 2 - v) / w))
      (deriv ϱ ((L / 2 - u) / w)*(-1 / w)) u := hϱd.comp u hg
  rw [hcomp.deriv]
  ring
private lemma integral_abs_deriv_eq_two {F : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hF : ContDiff ℝ 1 F) (heven : ∀ u,F (-u) = F u)
    (hnonpos : ∀ u : ℝ,0 < u → deriv F u≤0)
    (hsupp : ∀ u : ℝ,L / 2≤|u| → F u = 0) (hF0 : F 0 = 1) :
    ∫ u,|deriv F u| = 2 := by
  have hdcont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hodd : ∀ u : ℝ,deriv F (-u) = -(deriv F u) := by
    intro u
    have h1 : deriv (fun x : ℝ => F (-x)) u = -deriv F (-u) := deriv_comp_neg F u
    have h2 : (fun x : ℝ => F (-x)) = F := funext heven
    rw [h2] at h1
    linarith
  have hzero_out : ∀ u : ℝ,L / 2 < |u| → deriv F u = 0 := by
    intro u hu
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := isOpen_lt continuous_const continuous_abs
    have hev : F =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact hsupp v (le_of_lt hv)
    rw [hev.deriv_eq]
    simp
  have heqIcc : ∫ u,|deriv F u| = ∫ u in Icc (-(L / 2)) (L / 2),|deriv F u| := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc,not_and_or,not_le,not_le] at hu
    have : L / 2 < |u| := by
      rcases hu with h | h
      · calc L / 2 < -u := by linarith
          _≤|u| := neg_le_abs u
      · calc L / 2 < u := h
          _≤|u| := le_abs_self u
    rw [hzero_out u this,abs_zero]
  have hIccIoc : ∫ u in Icc (-(L / 2)) (L / 2),|deriv F u|
      = ∫ u in (-(L / 2))..(L / 2),|deriv F u| := by
    rw [intervalIntegral.integral_of_le (by linarith),MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hii : ∀ a b : ℝ,IntervalIntegrable (fun u => |deriv F u|) MeasureTheory.volume a b :=
    fun a b => (hdcont.abs).intervalIntegrable a b
  have hsplit : ∫ u in (-(L / 2))..(L / 2),|deriv F u|
      = (∫ u in (-(L / 2))..(0 : ℝ),|deriv F u|)+∫ u in (0 : ℝ)..(L / 2),|deriv F u| :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have hright : ∫ u in (0 : ℝ)..(L / 2),|deriv F u| = 1 := by
    have habs : ∫ u in (0 : ℝ)..(L / 2),|deriv F u|
        = ∫ u in (0 : ℝ)..(L / 2),-(deriv F u) := by
      rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le
        (by linarith)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      exact abs_of_nonpos (hnonpos u hu.1)
    rw [habs,intervalIntegral.integral_neg,intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hF.differentiable (by norm_num)).differentiableAt) (hdcont.intervalIntegrable _ _)]
    rw [hsupp (L / 2) (by rw [abs_of_pos (by linarith)]),hF0]
    ring
  have hleft : ∫ u in (-(L / 2))..(0 : ℝ),|deriv F u|
      = ∫ u in (0 : ℝ)..(L / 2),|deriv F u| := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
      (fun u => |deriv F u|)
    have h2 : (∫ x in (0 : ℝ)..(L / 2),|deriv F (-x)|)
        = ∫ x in (0 : ℝ)..(L / 2),|deriv F x| := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hodd,abs_neg]
    rw [← h2,h1]
    norm_num
  rw [heqIcc,hIccIoc,hsplit,hleft,hright]
  ring
theorem integral_abs_deriv_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    ∫ u,|deriv (phi ϱ L w) u| = 2 := by
  refine integral_abs_deriv_eq_two (by linarith) ((phi_contDiff hϱ hw hwL).of_le (by norm_num))
    phi_even (fun u hu => ?_) (fun u hu => phi_eq_zero hϱ hw hu) (phi_eq_one hϱ hw (by
      rw [abs_zero]; linarith))
  rw [deriv_phi_pos hϱ hw hu]
  have h1 : 0≤ deriv ϱ ((L / 2 - u) / w) :=
    deriv_nonneg_of_monotone hϱ.monotone (rho_differentiable hϱ _)
  have h2 : 0≤ deriv ϱ ((L / 2 - u) / w) / w := div_nonneg h1 hw.le
  linarith
theorem integral_abs_deriv_phi_sq (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    ∫ u,|deriv (fun u => phi ϱ L w u ^ 2) u| = 2 := by
  have hφ1 : ContDiff ℝ 1 (phi ϱ L w) := (phi_contDiff hϱ hw hwL).of_le (by norm_num)
  have hderiv_sq : ∀ u : ℝ,deriv (fun u => phi ϱ L w u ^ 2) u
      = 2*phi ϱ L w u*deriv (phi ϱ L w) u := by
    intro u
    have hd : HasDerivAt (phi ϱ L w) (deriv (phi ϱ L w) u) u :=
      ((hφ1.differentiable (by norm_num)) u).hasDerivAt
    have hpow : HasDerivAt (fun v => phi ϱ L w v ^ 2)
        ((2 : ℕ)*phi ϱ L w u ^ (2 - 1)*deriv (phi ϱ L w) u) u := hd.pow 2
    rw [hpow.deriv]
    norm_num
  refine integral_abs_deriv_eq_two (L := L) (by linarith) (hφ1.pow 2)
    (fun u => by rw [phi_even]) (fun u hu => ?_) (fun u hu => by
      rw [phi_eq_zero hϱ hw hu]; ring) (by
      rw [phi_eq_one hϱ hw (by rw [abs_zero]; linarith)]; ring)
  rw [hderiv_sq u]
  have h1 : 0≤ phi ϱ L w u := phi_nonneg hϱ u
  have h2 : deriv (phi ϱ L w) u≤0 := by
    rw [deriv_phi_pos hϱ hw hu]
    have := deriv_nonneg_of_monotone hϱ.monotone
      (rho_differentiable hϱ ((L / 2 - u) / w))
    have h3 : 0≤ deriv ϱ ((L / 2 - u) / w) / w := div_nonneg this hw.le
    linarith
  nlinarith
private lemma derivRho_zero_left (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact hϱ.eq_zero v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp
private lemma derivRho_zero_right (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) : deriv ϱ x = 0 := by
  have hev : ϱ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact hϱ.eq_one v (le_of_lt hv)
  rw [hev.deriv_eq]
  simp
private lemma derivRho2_zero_left (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with v hv
    exact derivRho_zero_left hϱ hv
  rw [hev.deriv_eq]
  simp
private lemma derivRho2_zero_right (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) :
    deriv (deriv ϱ) x = 0 := by
  have hev : deriv ϱ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with v hv
    exact derivRho_zero_right hϱ hv
  rw [hev.deriv_eq]
  simp
private lemma derivRho_continuous (hϱ : TaperProfile ϱ) : Continuous (deriv ϱ) :=
  hϱ.contDiff.continuous_deriv (by norm_num)
private lemma bddAbove_abs_derivRho (hϱ : TaperProfile ϱ) :
    BddAbove (Set.range fun x => |deriv ϱ x|) := by
  have hcs : HasCompactSupport (deriv ϱ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx => ?_
    rw [Function.mem_support] at hx
    by_contra h
    rw [mem_Icc,not_and_or,not_le,not_le] at h
    rcases h with h | h
    · exact hx (derivRho_zero_left hϱ h)
    · exact hx (derivRho_zero_right hϱ h)
  exact (derivRho_continuous hϱ).abs.bddAbove_range_of_hasCompactSupport
    (hcs.comp_left (g := fun t => |t|) abs_zero)
private lemma abs_derivRho_le (hϱ : TaperProfile ϱ) (y : ℝ) : |deriv ϱ y| ≤ supDeriv ϱ :=
  le_ciSup (bddAbove_abs_derivRho hϱ) y
private lemma supDeriv_nonneg (hϱ : TaperProfile ϱ) : 0≤ supDeriv ϱ :=
  le_trans (abs_nonneg _) (abs_derivRho_le hϱ 0)
private lemma l1Deriv2_nonneg (ϱ : ℝ → ℝ) : 0≤ l1Deriv2 ϱ :=
  MeasureTheory.integral_nonneg fun _ => abs_nonneg _
private lemma deriv_phi_odd (_hϱ : TaperProfile ϱ) (v : ℝ) :
    deriv (phi ϱ L w) (-v) = -(deriv (phi ϱ L w) v) := by
  have h1 : deriv (fun x : ℝ => phi ϱ L w (-x)) v = -deriv (phi ϱ L w) (-v) :=
    deriv_comp_neg _ _
  have h2 : (fun x : ℝ => phi ϱ L w (-x)) = phi ϱ L w := funext fun x => phi_even x
  rw [h2] at h1
  linarith
theorem abs_deriv_phi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2*w≤ L) (u : ℝ) :
    |deriv (phi ϱ L w) u| ≤ supDeriv ϱ / w := by
  have key : ∀ v : ℝ,0 < v → |deriv (phi ϱ L w) v| ≤ supDeriv ϱ / w := by
    intro v hv
    rw [deriv_phi_pos hϱ hw hv,abs_neg,abs_div,abs_of_pos hw]
    gcongr
    exact abs_derivRho_le hϱ _
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have heq : deriv (phi ϱ L w) u = -(deriv (phi ϱ L w) (-u)) := by
      have := deriv_phi_odd hϱ (L := L) (w := w) (-u)
      rwa [neg_neg] at this
    rw [heq,abs_neg]
    exact key (-u) (by linarith)
  · subst hu
    have h0 : deriv (phi ϱ L w) 0 = 0 := by
      have := deriv_phi_odd hϱ (L := L) (w := w) 0
      rw [neg_zero] at this
      linarith
    rw [h0,abs_zero]
    have := supDeriv_nonneg hϱ
    positivity
  · exact key u hu
private lemma deriv2_phi_pos (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (phi ϱ L w)) u = deriv (deriv ϱ) ((L / 2 - u) / w) / w ^ 2 := by
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun v => -(deriv ϱ ((L / 2 - v) / w) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact deriv_phi_pos hϱ hw hv
  rw [hev.deriv_eq]
  have hg : HasDerivAt (fun v : ℝ => (L / 2 - v) / w) (-1 / w) u := by
    have h1 : HasDerivAt (fun v : ℝ => L / 2 - v) (-1) u := (hasDerivAt_id u).const_sub (L / 2)
    exact h1.div_const w
  have hd2 : HasDerivAt (deriv ϱ) (deriv (deriv ϱ) ((L / 2 - u) / w)) ((L / 2 - u) / w) :=
    ((hϱ.contDiff.deriv' (n := 2)).differentiable (by norm_num) _).hasDerivAt
  have hcomp0 : HasDerivAt ((deriv ϱ) ∘ fun v : ℝ => (L / 2 - v) / w)
      (deriv (deriv ϱ) ((L / 2 - u) / w)*(-1 / w)) u := hd2.comp u hg
  have hcomp : HasDerivAt (fun v : ℝ => deriv ϱ ((L / 2 - v) / w))
      (deriv (deriv ϱ) ((L / 2 - u) / w)*(-1 / w)) u := hcomp0
  have hneg : HasDerivAt (fun v : ℝ => -(deriv ϱ ((L / 2 - v) / w) / w))
      (-(deriv (deriv ϱ) ((L / 2 - u) / w)*(-1 / w) / w)) u := (hcomp.div_const w).neg
  rw [hneg.deriv]
  field_simp
private lemma integral_abs_eq_two_mul {G : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hcont : Continuous G)
    (habs_even : ∀ u,|G (-u)| = |G u|) (hzero : ∀ u : ℝ,L / 2 < |u| → G u = 0) :
    ∫ u,|G u| = 2*∫ u in (0 : ℝ)..(L / 2),|G u| := by
  have heqIcc : ∫ u,|G u| = ∫ u in Icc (-(L / 2)) (L / 2),|G u| := by
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc,not_and_or,not_le,not_le] at hu
    have habs : L / 2 < |u| := by
      rcases hu with h | h
      · calc L / 2 < -u := by linarith
          _≤|u| := neg_le_abs u
      · calc L / 2 < u := h
          _≤|u| := le_abs_self u
    rw [hzero u habs,abs_zero]
  have hIccIoc : ∫ u in Icc (-(L / 2)) (L / 2),|G u|
      = ∫ u in (-(L / 2))..(L / 2),|G u| := by
    rw [intervalIntegral.integral_of_le (by linarith),MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hii : ∀ a b : ℝ,IntervalIntegrable (fun u => |G u|) MeasureTheory.volume a b :=
    fun a b => (hcont.abs).intervalIntegrable a b
  have hsplit : ∫ u in (-(L / 2))..(L / 2),|G u|
      = (∫ u in (-(L / 2))..(0 : ℝ),|G u|)+∫ u in (0 : ℝ)..(L / 2),|G u| :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have hleft : ∫ u in (-(L / 2))..(0 : ℝ),|G u| = ∫ u in (0 : ℝ)..(L / 2),|G u| := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
      (fun u => |G u|)
    have h2 : (∫ x in (0 : ℝ)..(L / 2),|G (-x)|) = ∫ x in (0 : ℝ)..(L / 2),|G x| :=
      intervalIntegral.integral_congr fun x _ => habs_even x
    rw [← h2,h1]
    norm_num
  rw [heqIcc,hIccIoc,hsplit,hleft]
  ring
private lemma deriv_phi_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    ContDiff ℝ 2 (deriv (phi ϱ L w)) :=
  (phi_contDiff hϱ hw hwL).deriv' (n := 2)
private lemma deriv2_phi_even (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (v : ℝ) :
    deriv (deriv (phi ϱ L w)) (-v) = deriv (deriv (phi ϱ L w)) v := by
  have h1 : deriv (fun x : ℝ => deriv (phi ϱ L w) (-x)) v
      = -deriv (deriv (phi ϱ L w)) (-v) := deriv_comp_neg _ _
  have h2 : (fun x : ℝ => deriv (phi ϱ L w) (-x)) = fun x => -(deriv (phi ϱ L w) x) :=
    funext (deriv_phi_odd hϱ)
  rw [h2] at h1
  have h3 : deriv (fun x : ℝ => -(deriv (phi ϱ L w) x)) v
      = -(deriv (deriv (phi ϱ L w)) v) :=
    ((((deriv_phi_contDiff hϱ hw hwL).differentiable (by norm_num)) v).hasDerivAt.neg).deriv
  rw [h3] at h1
  linarith
private lemma deriv2_phi_zero_out (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ}
    (hu : L / 2 < |u|) : deriv (deriv (phi ϱ L w)) u = 0 := by
  have hopen : IsOpen {v : ℝ | L / 2 < |v|} := isOpen_lt continuous_const continuous_abs
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    have hφ0 : phi ϱ L w =ᶠ[nhds v] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hv] with x hx
      exact phi_eq_zero hϱ hw (le_of_lt hx)
    rw [hφ0.deriv_eq]
    simp
  rw [hev.deriv_eq]
  simp
theorem integral_abs_deriv2_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    ∫ u,|deriv (deriv (phi ϱ L w)) u| = 2*l1Deriv2 ϱ / w := by
  have hL : (0 : ℝ) < L := by linarith
  have hcont2 : Continuous (deriv (deriv (phi ϱ L w))) :=
    (deriv_phi_contDiff hϱ hw hwL).continuous_deriv (by norm_num)
  rw [integral_abs_eq_two_mul hL hcont2
    (fun u => by rw [deriv2_phi_even hϱ hw hwL]) (fun u hu => deriv2_phi_zero_out hϱ hw hu)]
  have hcongr : ∫ u in (0 : ℝ)..(L / 2),|deriv (deriv (phi ϱ L w)) u|
      = ∫ u in (0 : ℝ)..(L / 2),|deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le
      (by linarith)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [deriv2_phi_pos hϱ hw hu.1,abs_div,abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]
  rw [hcongr]
  have hsub1 : ∫ u in (0 : ℝ)..(L / 2),|deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2
      = ∫ y in (0 : ℝ)..(L / 2),|deriv (deriv ϱ) (y / w)| / w ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := L / 2)
      (fun y => |deriv (deriv ϱ) (y / w)| / w ^ 2) (L / 2)
    simpa using h
  rw [hsub1]
  have hdiv : ∫ y in (0 : ℝ)..(L / 2),|deriv (deriv ϱ) (y / w)| / w ^ 2
      = (∫ y in (0 : ℝ)..(L / 2),|deriv (deriv ϱ) (y / w)|) / w ^ 2 :=
    intervalIntegral.integral_div _ _
  rw [hdiv]
  have hsub2 : ∫ y in (0 : ℝ)..(L / 2),|deriv (deriv ϱ) (y / w)|
      = w*∫ y in (0 : ℝ)..(L / (2*w)),|deriv (deriv ϱ) y| := by
    have h := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := L / 2)
      (f := fun y => |deriv (deriv ϱ) y|) (ne_of_gt hw)
    rw [h,smul_eq_mul]
    norm_num [div_div]
  rw [hsub2]
  have hfull : ∫ y in (0 : ℝ)..(L / (2*w)),|deriv (deriv ϱ) y| = l1Deriv2 ϱ := by
    have hone : (1 : ℝ)≤ L / (2*w) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    unfold l1Deriv2
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm.symm
    rw [mem_Icc,not_and_or,not_le,not_le] at hx
    rcases hx with h | h
    · rw [derivRho2_zero_left hϱ h,abs_zero]
    · rw [derivRho2_zero_right hϱ (by linarith),abs_zero]
  rw [hfull]
  field_simp
theorem integral_abs_deriv2_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 2*w≤ L) :
    ∫ u,|deriv (deriv (fun u => phi ϱ L w u ^ 2)) u| ≤ cRho ϱ / w := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hφ := phi_contDiff hϱ hw0 hwL
  have hφd : Differentiable ℝ (phi ϱ L w) := hφ.differentiable (by norm_num)
  have hφ'c : ContDiff ℝ 2 (deriv (phi ϱ L w)) := deriv_phi_contDiff hϱ hw0 hwL
  have hφ'd : Differentiable ℝ (deriv (phi ϱ L w)) := hφ'c.differentiable (by norm_num)
  have hφ'cont : Continuous (deriv (phi ϱ L w)) := hφ'c.continuous
  have hφ''cont : Continuous (deriv (deriv (phi ϱ L w))) := hφ'c.continuous_deriv (by norm_num)
  have hφcs := phi_hasCompactSupport hϱ (L := L) hw0
  have hφ'cs : HasCompactSupport (deriv (phi ϱ L w)) := hφcs.deriv
  have hφ''cs : HasCompactSupport (deriv (deriv (phi ϱ L w))) := hφ'cs.deriv
  have hsq1 : deriv (fun v => phi ϱ L w v ^ 2)
      = fun v => 2*phi ϱ L w v*deriv (phi ϱ L w) v := by
    funext v
    have hd : HasDerivAt (phi ϱ L w) (deriv (phi ϱ L w) v) v := (hφd v).hasDerivAt
    have hpow : HasDerivAt (fun x => phi ϱ L w x ^ 2)
        ((2 : ℕ)*phi ϱ L w v ^ (2 - 1)*deriv (phi ϱ L w) v) v := hd.pow 2
    rw [hpow.deriv]
    norm_num
  have hid : ∀ u : ℝ,deriv (deriv (fun v => phi ϱ L w v ^ 2)) u
      = 2*deriv (phi ϱ L w) u*deriv (phi ϱ L w) u
        + 2*phi ϱ L w u*deriv (deriv (phi ϱ L w)) u := by
    intro u
    rw [hsq1]
    have h1 : HasDerivAt (fun v => 2*phi ϱ L w v) (2*deriv (phi ϱ L w) u) u :=
      (hφd u).hasDerivAt.const_mul 2
    have h2 : HasDerivAt (deriv (phi ϱ L w)) (deriv (deriv (phi ϱ L w)) u) u :=
      (hφ'd u).hasDerivAt
    have h3 : HasDerivAt (fun v => 2*phi ϱ L w v*deriv (phi ϱ L w) v)
        (2*deriv (phi ϱ L w) u*deriv (phi ϱ L w) u
          + 2*phi ϱ L w u*deriv (deriv (phi ϱ L w)) u) u := by
      exact h1.mul h2
    rw [h3.deriv]
  have hint_absphi' : MeasureTheory.Integrable (fun u => |deriv (phi ϱ L w) u|) :=
    (hφ'cont.abs).integrable_of_hasCompactSupport
      (hφ'cs.comp_left (g := fun t => |t|) abs_zero)
  have hint_absphi'' : MeasureTheory.Integrable (fun u => |deriv (deriv (phi ϱ L w)) u|) :=
    (hφ''cont.abs).integrable_of_hasCompactSupport
      (hφ''cs.comp_left (g := fun t => |t|) abs_zero)
  have hφsqc : ContDiff ℝ 3 (fun v => phi ϱ L w v ^ 2) := hφ.pow 2
  have hφsq''cont : Continuous (deriv (deriv (fun v => phi ϱ L w v ^ 2))) :=
    (hφsqc.deriv' (n := 2)).continuous_deriv (by norm_num)
  have hφsqcs : HasCompactSupport (fun v => phi ϱ L w v ^ 2) :=
    hφcs.comp_left (g := fun t => t ^ 2) (by norm_num)
  have hφsq''cs : HasCompactSupport (deriv (deriv (fun v => phi ϱ L w v ^ 2))) :=
    hφsqcs.deriv.deriv
  have hint_lhs : MeasureTheory.Integrable
      (fun u => |deriv (deriv (fun v => phi ϱ L w v ^ 2)) u|) :=
    (hφsq''cont.abs).integrable_of_hasCompactSupport
      (hφsq''cs.comp_left (g := fun t => |t|) abs_zero)
  have hmaj : MeasureTheory.Integrable
      (fun u => 2*(supDeriv ϱ / w)*|deriv (phi ϱ L w) u|
        + 2*|deriv (deriv (phi ϱ L w)) u|) :=
    (hint_absphi'.const_mul _).add (hint_absphi''.const_mul 2)
  calc ∫ u,|deriv (deriv (fun u => phi ϱ L w u ^ 2)) u|
      ≤ ∫ u,(2*(supDeriv ϱ / w)*|deriv (phi ϱ L w) u|
          + 2*|deriv (deriv (phi ϱ L w)) u|) := by
        refine MeasureTheory.integral_mono hint_lhs hmaj fun u => ?_
        rw [hid u]
        have hsup := abs_deriv_phi_le hϱ hw0 hwL u
        have h1 : |2*deriv (phi ϱ L w) u*deriv (phi ϱ L w) u|
            ≤ 2*(supDeriv ϱ / w)*|deriv (phi ϱ L w) u| := by
          rw [abs_mul,abs_mul]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          have habs0 : (0 : ℝ)≤|deriv (phi ϱ L w) u| := abs_nonneg _
          have := mul_le_mul_of_nonneg_right hsup habs0
          nlinarith
        have h2 : |2*phi ϱ L w u*deriv (deriv (phi ϱ L w)) u|
            ≤ 2*|deriv (deriv (phi ϱ L w)) u| := by
          rw [abs_mul,abs_mul]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          have hφ01 : |phi ϱ L w u| ≤ 1 := by
            rw [abs_of_nonneg (phi_nonneg hϱ u)]
            exact phi_le_one hϱ u
          have habs0 : (0 : ℝ)≤|deriv (deriv (phi ϱ L w)) u| := abs_nonneg _
          nlinarith
        exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    _ = 2*(supDeriv ϱ / w)*(∫ u,|deriv (phi ϱ L w) u|)
        + 2*∫ u,|deriv (deriv (phi ϱ L w)) u| := by
        rw [MeasureTheory.integral_add (hint_absphi'.const_mul _) (hint_absphi''.const_mul 2),
          MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]
    _ = 2*(supDeriv ϱ / w)*2+2*(2*l1Deriv2 ϱ / w) := by
        rw [integral_abs_deriv_phi hϱ hw0 hwL,integral_abs_deriv2_phi hϱ hw0 hwL]
    _ = cRho ϱ / w := by
        rw [cRho_eq]
        field_simp
        ring
theorem four_le_cRho (hϱ : TaperProfile ϱ) : 4≤ cRho ϱ := by
  have hl1 := l1Deriv2_nonneg ϱ
  have hftc : ∫ y in (0 : ℝ)..1,deriv ϱ y = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => rho_differentiable hϱ x)
      ((derivRho_continuous hϱ).intervalIntegrable _ _)]
    rw [hϱ.eq_one 1 le_rfl,hϱ.eq_zero 0 le_rfl]
    ring
  have hone : (1 : ℝ)≤ supDeriv ϱ := by
    have hle : ∫ y in (0 : ℝ)..1,deriv ϱ y≤∫ y in (0 : ℝ)..1,supDeriv ϱ := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((derivRho_continuous hϱ).intervalIntegrable _ _) intervalIntegrable_const
        fun x _ => ?_
      exact le_trans (le_abs_self _) (abs_derivRho_le hϱ x)
    rw [hftc] at hle
    simpa using hle
  rw [cRho_eq]
  linarith
end Norms
section AB
variable {ϱ : ℝ → ℝ} {L w : ℝ}
private lemma L_pos (hw : 0 < w) (hwL : 2*w≤ L) : (0 : ℝ) < L := by linarith
private lemma integrable_phi_pow (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun u => phi ϱ L w u ^ n) :=
  ((phi_continuous hϱ hw hwL).pow n).integrable_of_hasCompactSupport
    ((phi_hasCompactSupport hϱ hw).comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))
theorem bConst_le_aConst (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    bConst ϱ L w≤ aConst ϱ L w := by
  have hL := L_pos hw hwL
  unfold bConst aConst
  have hmono : ∫ u : ℝ,phi ϱ L w u ^ 4≤∫ u : ℝ,phi ϱ L w u ^ 2 := by
    refine MeasureTheory.integral_mono (integrable_phi_pow hϱ hw hwL (by norm_num))
      (integrable_phi_pow hϱ hw hwL (by norm_num)) fun u => ?_
    have h0 := phi_nonneg hϱ (L := L) (w := w) u
    have h1 := phi_le_one hϱ (L := L) (w := w) u
    have hp2 : phi ϱ L w u ^ 2≤1 := pow_le_one₀ h0 h1
    have hp2n : (0 : ℝ)≤ phi ϱ L w u ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hp2 hp2n]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)
theorem aConst_le_one (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) :
    aConst ϱ L w≤1 := by
  have hL := L_pos hw hwL
  unfold aConst
  have hsupp : ∀ u ∉ Icc (-(L / 2)) (L / 2),phi ϱ L w u ^ 2 = 0 := by
    intro u hu
    have : phi ϱ L w u = 0 := by
      apply phi_eq_zero hϱ hw
      rw [mem_Icc,not_and_or,not_le,not_le] at hu
      rcases hu with h | h
      · calc L / 2 ≤ -u := by linarith
          _≤|u| := neg_le_abs u
      · calc L / 2≤ u := by linarith
          _≤|u| := le_abs_self u
    rw [this]
    ring
  have heq : ∫ u : ℝ,phi ϱ L w u ^ 2 = ∫ u in Icc (-(L / 2)) (L / 2),phi ϱ L w u ^ 2 :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hle : ∫ u in Icc (-(L / 2)) (L / 2),phi ϱ L w u ^ 2
      ≤ ∫ u in Icc (-(L / 2)) (L / 2),(1 : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on
      ((integrable_phi_pow hϱ hw hwL (by norm_num)).integrableOn)
      (MeasureTheory.integrableOn_const (by simp)) measurableSet_Icc fun u _ => ?_
    have h0 := phi_nonneg hϱ (L := L) (w := w) u
    have h1 := phi_le_one hϱ (L := L) (w := w) u
    nlinarith
  have hvol : ∫ u in Icc (-(L / 2)) (L / 2),(1 : ℝ) = L := by
    rw [MeasureTheory.setIntegral_const]
    rw [MeasureTheory.measureReal_def,Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    rw [smul_eq_mul,mul_one]
    ring
  calc L⁻¹*∫ u : ℝ,phi ϱ L w u ^ 2≤ L⁻¹*L := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (le_trans hle (le_of_eq hvol)) (by positivity)
    _ = 1 := inv_mul_cancel₀ hL.ne'
end AB
end Taper
end Zeta23
end

-- Zeta23.Taper.Strip
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Taper
section HfPhi
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun u => (f u : ℂ)) = fun u => ((deriv f u : ℝ) : ℂ) := by
  funext u
  exact ((hf u).hasDerivAt.ofReal_comp).deriv
end HfPhi
end Taper
end Zeta23
end

-- Zeta23.Taper.Decay
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Taper
section GBounds
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem volume_Icc_inter_shift (M y : ℝ) :
    (volume (Icc (-M) M ∩ Icc (-M - y) (M - y))).toReal = max (2*M - |y|) 0 := by
  rw [Icc_inter_Icc,Real.volume_Icc,ENNReal.toReal_ofReal']
  congr 1
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h,max_eq_left (by linarith),min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h,max_eq_right (by linarith),min_eq_left (by linarith)]; ring
theorem integrable_indicator_Icc_inter (M y : ℝ) :
    Integrable ((Icc (-M) M ∩ Icc (-M - y) (M - y)).indicator (1 : ℝ → ℝ)) := by
  rw [Icc_inter_Icc]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((integrableOn_const_iff).mpr (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))
theorem autocorr_le_of_support (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u,0≤ v u) (h1 : ∀ u,v u≤1)
    (hz : ∀ u,M≤|u| → v u = 0) (y : ℝ) :
    Params.autocorr v y≤ max (2*M - |y|) 0 := by
  unfold Params.autocorr
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hle : ∀ u,v u*v (u+y)≤ S.indicator 1 u := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu,Pi.one_apply]
      exact mul_le_one₀ (h1 u) (h0 _) (h1 _)
    · rw [indicator_of_notMem hu]
      simp only [hS,mem_inter_iff,mem_Icc,not_and_or,not_le] at hu
      rcases hu with (hu | hu) | (hu | hu)
      · rw [hz u (by linarith [neg_le_abs u]),zero_mul]
      · rw [hz u (by linarith [le_abs_self u]),zero_mul]
      · rw [hz (u+y) (by linarith [neg_le_abs (u+y)]),mul_zero]
      · rw [hz (u+y) (by linarith [le_abs_self (u+y)]),mul_zero]
  calc ∫ u,v u*v (u+y)≤∫ u,S.indicator 1 u :=
        integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (h0 _) (h0 _))
          (integrable_indicator_Icc_inter M y) (ae_of_all _ hle)
    _ = (volume S).toReal := integral_indicator_one hSm
    _ = max (2*M - |y|) 0 := volume_Icc_inter_shift M y
theorem le_autocorr_of_plateau (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u,0≤ v u)
    (hp : ∀ u,|u| ≤ M → v u = 1) {y : ℝ} (hint : Integrable fun u => v u*v (u+y)) :
    max (2*M - |y|) 0≤ Params.autocorr v y := by
  unfold Params.autocorr
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hle : ∀ u,S.indicator 1 u≤ v u*v (u+y) := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu,Pi.one_apply]
      simp only [hS,mem_inter_iff,mem_Icc] at hu
      rw [hp u (abs_le.mpr ⟨hu.1.1,hu.1.2⟩),hp (u+y) (abs_le.mpr ⟨by linarith,by linarith⟩),
        mul_one]
    · rw [indicator_of_notMem hu]
      exact mul_nonneg (h0 _) (h0 _)
  calc max (2*M - |y|) 0 = (volume S).toReal := (volume_Icc_inter_shift M y).symm
    _ = ∫ u,S.indicator 1 u := (integral_indicator_one hSm).symm
    _≤∫ u,v u*v (u+y) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u)
          hint (ae_of_all _ hle)
theorem phi_sq_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ) (hu : L / 2≤|u|) :
    phi ϱ L w u ^ 2 = 0 := by
  rw [phi_eq_zero hϱ hw hu,zero_pow two_ne_zero]
theorem integrable_phi_mul_shift (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (y : ℝ) :
    Integrable fun u => phi ϱ L w u*phi ϱ L w (u+y) := by
  have hc := phi_continuous hϱ hw hwL
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => ?_
  rw [phi_eq_zero hϱ hw ?_,zero_mul]
  simp only [mem_Icc,not_and_or,not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]
theorem integrable_phi_sq_mul_shift (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (y : ℝ) :
    Integrable fun u => phi ϱ L w u ^ 2*phi ϱ L w (u+y) ^ 2 := by
  have hc := phi_continuous hϱ hw hwL
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => ?_
  rw [phi_sq_eq_zero hϱ hw u ?_,zero_mul]
  simp only [mem_Icc,not_and_or,not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]
theorem g_ge (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (y : ℝ) :
    max (L - 2*w - |y|) 0≤ g ϱ L w y := by
  have h := le_autocorr_of_plateau (fun u => phi ϱ L w u ^ 2) (M := L / 2 - w)
    (fun u => sq_nonneg _) (fun u hu => by rw [phi_eq_one hϱ hw hu,one_pow])
    (integrable_phi_sq_mul_shift hϱ hw hwL y)
  rw [show 2*(L / 2 - w) = L - 2*w by ring] at h
  exact h
theorem g_le_Aphi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (y : ℝ) :
    g ϱ L w y≤ Aphi ϱ L w y := by
  unfold g Aphi Params.autocorr
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (integrable_phi_mul_shift hϱ hw hwL y) (ae_of_all _ fun u => ?_)
  have h0 := phi_nonneg (L := L) (w := w) hϱ
  have h1 := phi_le_one (L := L) (w := w) hϱ
  exact mul_le_mul (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero)
    (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero) (sq_nonneg _) (h0 _)
theorem Aphi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2*w≤ L) (y : ℝ) :
    Aphi ϱ L w y≤ max (L - |y|) 0 := by
  have h := autocorr_le_of_support (phi ϱ L w) (M := L / 2) (phi_nonneg hϱ) (phi_le_one hϱ)
    (fun u hu => phi_eq_zero hϱ hw hu) y
  rw [show 2*(L / 2) = L by ring] at h
  exact h
theorem g_nonneg (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (y : ℝ) :
    0≤ g ϱ L w y :=
  le_trans (le_max_right _ _) (g_ge hϱ hw hwL y)
theorem Aphi_nonneg (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2*w≤ L) (y : ℝ) :
    0≤ Aphi ϱ L w y :=
  le_trans (g_nonneg hϱ hw hwL y) (g_le_Aphi hϱ hw hwL y)
end GBounds
section Psi
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem norm_paperFT_mul_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ u,f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ≤ Real.exp (|z.im| * Λ)*∫ u,‖deriv f u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp1 : ∀ u,deriv f u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f := support_deriv_subset (Function.mem_support.mpr hu)
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv
  have := norm_paperFT_le hint hsupp1 z
  rw [paperFT_deriv hf hcs,norm_mul,norm_neg,norm_mul,Complex.norm_I,one_mul,
    mul_comm] at this
  exact this
theorem psi_nonneg (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 2*w≤ L) (r : ℝ) :
    0≤ psi ϱ L w r := by
  have hL : 0≤ L := by linarith
  have hc : 0≤ cRho ϱ := le_trans (by norm_num) (four_le_cRho hϱ)
  unfold psi
  split_ifs with hr
  · exact hL
  · exact le_min hL (le_min (by positivity) (by positivity))
theorem psi_le_L (_hϱ : TaperProfile ϱ) (_hw : 1≤ w) (_hwL : 2*w≤ L) (r : ℝ) :
    psi ϱ L w r≤ L := by
  unfold psi
  split_ifs with hr
  · exact le_rfl
  · exact min_le_left _ _
theorem psi_mul_abs_le (_hϱ : TaperProfile ϱ) (_hw : 1≤ w) (_hwL : 2*w≤ L) (r : ℝ) :
    psi ϱ L w r*|r| ≤ 2 := by
  unfold psi
  split_ifs with hr
  · simp [hr]
  · have hra : 0 < |r| := abs_pos.mpr hr
    rw [← le_div_iff₀ hra]
    exact (min_le_right _ _).trans (min_le_left _ _)
theorem psi_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1≤ w) (_hwL : 2*w≤ L) (r : ℝ) :
    psi ϱ L w r*r ^ 2≤ cRho ϱ / w := by
  have hw0 : 0 < w := by linarith
  have hc : 0≤ cRho ϱ := le_trans (by norm_num) (four_le_cRho hϱ)
  unfold psi
  split_ifs with hr
  · simp [hr]; positivity
  · have hr2 : 0 < r ^ 2 := by positivity
    rw [← le_div_iff₀ hr2,div_div,mul_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)
theorem psi_abs (r : ℝ) : psi ϱ L w |r| = psi ϱ L w r := by
  unfold psi
  simp only [abs_eq_zero,abs_abs,sq_abs]
theorem psi_measurable : Measurable (psi ϱ L w) := by
  have h1 : Measurable (fun r : ℝ => min L (min (2 / |r|) (cRho ϱ / (w*r ^ 2)))) :=
    measurable_const.min ((measurable_const.div continuous_abs.measurable).min
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
  have : psi ϱ L w = Set.piecewise {(0:ℝ)} (fun _ => L) (fun r => min L (min (2 / |r|) (cRho ϱ / (w*r ^ 2)))) := by
    funext r
    unfold psi
    by_cases hr : r = 0
    · rw [if_pos hr,Set.piecewise_eq_of_mem _ _ _ (by simp [hr])]
    · rw [if_neg hr,Set.piecewise_eq_of_notMem _ _ _ (by simp [hr])]
  rw [this]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const h1
theorem psi_le_rpow_neg_two (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 2*w≤ L) {r : ℝ}
    (hr : 0 < r) : psi ϱ L w r≤ cRho ϱ / w*r ^ (-2:ℝ) := by
  have h := psi_mul_sq_le hϱ hw hwL r
  rw [Real.rpow_neg hr.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact h
private noncomputable def plateauMaj (a b : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => a) r
    + b*((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r+(Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))
private theorem tail_indicator_integrable :
    Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
private theorem plateauMaj_integrable (a b : ℝ) : Integrable (plateauMaj a b) :=
  ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))).add
    ((tail_indicator_integrable.add tail_indicator_integrable.comp_neg).const_mul _)
private theorem integral_plateauMaj (a b : ℝ) : ∫ r,plateauMaj a b r = 2*a+2*b := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => a)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 := tail_indicator_integrable
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := h2.comp_neg
  have e1 : ∫ r,(Icc (-1:ℝ) 1).indicator (fun _ => a) r = 2*a := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const,measureReal_def,
      Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
    norm_num
  have e2 : ∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r = 1 := by
    rw [integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  have e3 : ∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r) = 1 := by
    rw [MeasureTheory.integral_neg_eq_self ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) volume]
    exact e2
  have h23 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := h2.add h3
  unfold plateauMaj
  calc ∫ r,((Icc (-1:ℝ) 1).indicator (fun _ => a) r
        + b*((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)))
      = (∫ r,(Icc (-1:ℝ) 1).indicator (fun _ => a) r)
        + ∫ r,b*((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
        integral_add h1 (h23.const_mul _)
    _ = 2*a+b*((∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r)
          + ∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := by
        rw [e1,integral_const_mul]
        congr 2
        exact integral_add h2 h3
    _ = 2*a+2*b := by rw [e2,e3]; ring
private noncomputable abbrev psiMaj (ϱ : ℝ → ℝ) (L w : ℝ) : ℝ → ℝ := plateauMaj L (cRho ϱ / w)
private theorem psiMaj_integrable : Integrable (psiMaj ϱ L w) := plateauMaj_integrable _ _
private theorem psi_le_psiMaj (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 2*w≤ L) (r : ℝ) :
    psi ϱ L w r≤ psiMaj ϱ L w r := by
  have hw0 : 0 < w := by linarith
  have hc : 0≤ cRho ϱ := le_trans (by norm_num) (four_le_cRho hϱ)
  have hind : ∀ s : ℝ,0≤(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  unfold psiMaj plateauMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have := psi_le_L hϱ hw hwL r
    nlinarith [hind r,hind (-r),div_nonneg hc hw0.le]
  · rw [Set.indicator_of_notMem h,zero_add]
    rw [mem_Icc,not_and_or,not_le,not_le] at h
    rcases h with h | h
    ·
      have hr : 0 < -r := by linarith
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith),zero_add]
      have := psi_le_rpow_neg_two hϱ hw hwL hr
      rw [← psi_abs,abs_of_neg (by linarith)]
      exact this
    ·
      have hr : 0 < r := by linarith
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith),add_zero]
      exact psi_le_rpow_neg_two hϱ hw hwL hr
private theorem psiints_consts (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) :
    0 < 2 / L∧0 < cRho ϱ / (2*w)∧2 / L≤ cRho ϱ / (2*w) ∧
    (cRho ϱ / (2*w)) / (2 / L) = cRho ϱ*L / (4*w) := by
  have hc := four_le_cRho hϱ
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ hL (by positivity)]; nlinarith
  · field_simp; ring
private theorem indicator_psi_le (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) (r : ℝ) :
    (Ioi (0:ℝ)).indicator (psi ϱ L w) r
      ≤ (Ioc 0 (2 / L)).indicator (fun _ => L) r
        + (Ioc (2 / L) (cRho ϱ / (2*w))).indicator (fun x => 2*x⁻¹) r
        + (Ioi (cRho ϱ / (2*w))).indicator (fun x => cRho ϱ / w*x ^ (-2:ℝ)) r := by
  obtain ⟨hA,hB,hAB,-⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2*w≤ L := by linarith
  by_cases hr : r ∈ Ioi (0:ℝ)
  · have hr0 : 0 < r := hr
    rw [indicator_of_mem hr]
    by_cases h1 : r≤2 / L
    · rw [indicator_of_mem (show r ∈ Ioc 0 (2 / L) from ⟨hr0,h1⟩),
        indicator_of_notMem (show r ∉ Ioc (2 / L) (cRho ϱ / (2*w)) from
          fun h => not_lt.mpr h1 h.1),
        indicator_of_notMem (show r ∉ Ioi (cRho ϱ / (2*w)) from
          fun h => not_lt.mpr (h1.trans hAB) h),add_zero,add_zero]
      exact psi_le_L hϱ hw hwL' r
    · rw [not_le] at h1
      by_cases h2 : r≤ cRho ϱ / (2*w)
      · rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_mem (show r ∈ Ioc (2 / L) (cRho ϱ / (2*w)) from ⟨h1,h2⟩),
          indicator_of_notMem (show r ∉ Ioi (cRho ϱ / (2*w)) from fun h => not_lt.mpr h2 h),
          zero_add,add_zero]
        have := psi_mul_abs_le hϱ hw hwL' r
        rw [abs_of_pos hr0] at this
        rw [← div_eq_mul_inv,le_div_iff₀ hr0]
        exact this
      · rw [not_le] at h2
        rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_notMem (show r ∉ Ioc (2 / L) (cRho ϱ / (2*w)) from
            fun h => not_le.mpr h2 h.2),
          indicator_of_mem (show r ∈ Ioi (cRho ϱ / (2*w)) from h2),zero_add,zero_add]
        exact psi_le_rpow_neg_two hϱ hw hwL' hr0
  · rw [indicator_of_notMem hr]
    have hr0 : r≤0 := not_lt.mp hr
    rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => hr h.1),
      indicator_of_notMem (show r ∉ Ioc (2 / L) (cRho ϱ / (2*w)) from
        fun h => hr (lt_trans hA h.1)),
      indicator_of_notMem (show r ∉ Ioi (cRho ϱ / (2*w)) from fun h => hr (lt_trans hB h)),
      add_zero,add_zero]
theorem integral_psi_Ioi_le (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ r in Ioi 0,psi ϱ L w r≤4+2*Real.log (cRho ϱ*L / (4*w)) := by
  obtain ⟨hA,hB,hAB,hBA⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < cRho ϱ := lt_of_lt_of_le (by norm_num) (four_le_cRho hϱ)
  set A := 2 / L with hAdef
  set B := cRho ϱ / (2*w) with hBdef
  have i1 : IntegrableOn (fun _ : ℝ => L) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 2*x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => cRho ϱ / w*x ^ (-2:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have e1 : ∫ r,(Ioc 0 A).indicator (fun _ => L) r = 2 := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,measureReal_def,
      Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul,sub_zero,hAdef]
    field_simp
  have e2 : ∫ r,(Ioc A B).indicator (fun x => 2*x⁻¹) r = 2*Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul,integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1,h.2]
  have e3 : ∫ r,(Ioi B).indicator (fun x => cRho ϱ / w*x ^ (-2:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [Real.rpow_neg_one,hBdef]
    field_simp
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ => L) r
      + (Ioc A B).indicator (fun x => 2*x⁻¹) r) := I1.add I2
  calc ∫ r in Ioi 0,psi ϱ L w r
      = ∫ r,(Ioi (0:ℝ)).indicator (psi ϱ L w) r := (integral_indicator measurableSet_Ioi).symm
    _≤∫ r,((Ioc 0 A).indicator (fun _ => L) r
          + (Ioc A B).indicator (fun x => 2*x⁻¹) r
          + (Ioi B).indicator (fun x => cRho ϱ / w*x ^ (-2:ℝ)) r) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r => ?_) ((I1.add I2).add I3)
          (Eventually.of_forall fun r => indicator_psi_le hϱ hw hwL r)
        exact Set.indicator_nonneg (fun x _ => psi_nonneg hϱ hw hwL' x) _
    _ = (∫ r,((Ioc 0 A).indicator (fun _ => L) r+(Ioc A B).indicator (fun x => 2*x⁻¹) r))
          + ∫ r,(Ioi B).indicator (fun x => cRho ϱ / w*x ^ (-2:ℝ)) r := integral_add I12 I3
    _ = ((∫ r,(Ioc 0 A).indicator (fun _ => L) r)+∫ r,(Ioc A B).indicator (fun x => 2*x⁻¹) r)
          + ∫ r,(Ioi B).indicator (fun x => cRho ϱ / w*x ^ (-2:ℝ)) r := by
        rw [integral_add I1 I2]
    _ = 2+2*Real.log (B / A)+2 := by rw [e1,e2,e3]
    _ = 4+2*Real.log (cRho ϱ*L / (4*w)) := by rw [hBA]; ring
theorem integral_psi_sq_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ r,psi ϱ L w r ^ 2*|r| ≤ 8+8*Real.log (cRho ϱ*L / (4*w)) := by
  obtain ⟨hA,hB,hAB,hBA⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < cRho ϱ := lt_of_lt_of_le (by norm_num) (four_le_cRho hϱ)
  set A := 2 / L with hAdef
  set B := cRho ϱ / (2*w) with hBdef
  have hred : ∫ r,psi ϱ L w r ^ 2*|r| = 2*∫ r in Ioi 0,psi ϱ L w r ^ 2*r := by
    have h := integral_comp_abs (f := fun x => psi ϱ L w x ^ 2*x)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun x : ℝ => L ^ 2*x) (Ioc 0 A) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.mul continuousOn_id)
  have i2 : IntegrableOn (fun x : ℝ => 4*x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => (cRho ϱ / w) ^ 2*x ^ (-3:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
      + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r) := I1.add I2
  have I123 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
      + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r
      + (Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2*x ^ (-3:ℝ)) r) := I12.add I3
  have hpt : ∀ r,(Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2*x) r
      ≤ (Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
        + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r
        + (Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2*x ^ (-3:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hϱ hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr,h1⟩),
          indicator_of_notMem (show r ∉ Ioc A B from fun h => not_lt.mpr h1 h.1),
          indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr (h1.trans hAB) h),
          add_zero,add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (psi_le_L hϱ hw hwL' r) 2) hr.le
      · have h1' : A < r := not_le.mp h1
        by_cases h2 : r≤ B
        · rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_mem (show r ∈ Ioc A B from ⟨h1',h2⟩),
            indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr h2 h),zero_add,add_zero]
          have h := psi_mul_abs_le hϱ hw hwL' r
          rw [abs_of_pos hr] at h
          have h3 : psi ϱ L w r≤2*r⁻¹ := by
            rw [← div_eq_mul_inv,le_div_iff₀ hr]; exact h
          calc psi ϱ L w r ^ 2*r = (psi ϱ L w r*r)*psi ϱ L w r := by ring
            _≤2*(2*r⁻¹) := mul_le_mul h h3 h0 (by norm_num)
            _ = 4*r⁻¹ := by ring
        · have h2' : B < r := not_le.mp h2
          rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_notMem (show r ∉ Ioc A B from fun h => h2 h.2),
            indicator_of_mem (show r ∈ Ioi B from h2'),zero_add,zero_add]
          have h := psi_le_rpow_neg_two hϱ hw hwL' hr
          have hcw : 0≤ cRho ϱ / w*r ^ (-2:ℝ) := by positivity
          calc psi ϱ L w r ^ 2*r≤(cRho ϱ / w*r ^ (-2:ℝ)) ^ 2*r := by
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) hr.le
            _ = (cRho ϱ / w) ^ 2*r ^ (-3:ℝ) := by
                have hr' : r ≠ 0 := hr.ne'
                rw [mul_pow,← Real.rpow_natCast (r ^ (-2:ℝ)) 2,← Real.rpow_mul hr.le]
                norm_num
                field_simp
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioc A B from fun h => hr (lt_trans hA h.1)),
        indicator_of_notMem (show r ∉ Ioi B from fun h => hr (lt_trans hB h)),add_zero,add_zero]
  have e1 : ∫ r,(Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r = 2 := by
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hA.le,
      intervalIntegral.integral_const_mul,integral_id,hAdef]
    field_simp
    ring
  have e2 : ∫ r,(Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r = 4*Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul,integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1,h.2]
  have e3 : ∫ r,(Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2*x ^ (-3:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [hBdef]
    field_simp
  calc 2*∫ r in Ioi 0,psi ϱ L w r ^ 2*r
      = 2*∫ r,(Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2*x) r := by
        rw [integral_indicator measurableSet_Ioi]
    _≤2*∫ r,((Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
          + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r
          + (Ioi B).indicator (fun x : ℝ => (cRho ϱ / w) ^ 2*x ^ (-3:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun r =>
            Set.indicator_nonneg (fun x hx => mul_nonneg (sq_nonneg _) (le_of_lt hx)) _) I123
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2*(2+4*Real.log (B / A)+2) := by rw [integral_add I12 I3,integral_add I1 I2,e1,e2,e3]
    _ = 8+8*Real.log (cRho ϱ*L / (4*w)) := by rw [hBA]; ring
theorem integral_psi_sq_le (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ r,psi ϱ L w r ^ 2≤8*L := by
  obtain ⟨hA,-,-,-⟩ := psiints_consts hϱ hw hwL
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  set A := 2 / L with hAdef
  have hred : ∫ r,psi ϱ L w r ^ 2 = 2*∫ r in Ioi 0,psi ϱ L w r ^ 2 := by
    have h := integral_comp_abs (f := fun x => psi ϱ L w x ^ 2)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun _ : ℝ => L ^ 2) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 4*x ^ (-2:ℝ)) (Ioi A) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hA).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
      + (Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r) := I1.add I2
  have hpt : ∀ r,(Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2) r
      ≤ (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r+(Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hϱ hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr,h1⟩),
          indicator_of_notMem (show r ∉ Ioi A from fun h => not_lt.mpr h1 h),add_zero]
        exact pow_le_pow_left₀ h0 (psi_le_L hϱ hw hwL' r) 2
      · have h1' : A < r := not_le.mp h1
        rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
          indicator_of_mem (show r ∈ Ioi A from h1'),zero_add]
        have h := psi_mul_abs_le hϱ hw hwL' r
        rw [abs_of_pos hr] at h
        have h2 : psi ϱ L w r≤2*r⁻¹ := by
          rw [← div_eq_mul_inv,le_div_iff₀ hr]; exact h
        calc psi ϱ L w r ^ 2≤(2*r⁻¹) ^ 2 := pow_le_pow_left₀ h0 h2 2
          _ = 4*r ^ (-2:ℝ) := by
              rw [Real.rpow_neg hr.le,Real.rpow_two]; ring
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioi A from fun h => hr (lt_trans hA h)),add_zero]
  have e1 : ∫ r,(Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r = 2*L := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,measureReal_def,Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith),smul_eq_mul,sub_zero,hAdef]
    field_simp
  have e2 : ∫ r,(Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r = 2*L := by
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hA]
    norm_num
    rw [Real.rpow_neg_one,hAdef]
    field_simp
    ring
  calc 2*∫ r in Ioi 0,psi ϱ L w r ^ 2
      = 2*∫ r,(Ioi (0:ℝ)).indicator (fun x => psi ϱ L w x ^ 2) r := by
        rw [integral_indicator measurableSet_Ioi]
    _≤2*∫ r,((Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
          + (Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun r => Set.indicator_nonneg (fun x _ => sq_nonneg _) _) I12
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2*(2*L+2*L) := by rw [integral_add I1 I2,e1,e2]
    _ = 8*L := by ring
theorem psi_integrable (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) :
    Integrable (psi ϱ L w) := by
  have hwL' : 2*w≤ L := by linarith
  refine (psiMaj_integrable (ϱ := ϱ) (L := L) (w := w)).mono'
    psi_measurable.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg hϱ hw hwL' r)]
  exact psi_le_psiMaj hϱ hw hwL' r
theorem psi_sq_integrable (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) :
    Integrable (fun r => psi ϱ L w r ^ 2) := by
  have hwL' : 2*w≤ L := by linarith
  refine ((psi_integrable hϱ hw hwL).const_mul L).mono'
    (psi_measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hϱ hw hwL' r
  have h1 := psi_le_L hϱ hw hwL' r
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith
theorem psi_sq_mul_abs_integrable (hϱ : TaperProfile ϱ) (hw : 1≤ w) (hwL : 8*w≤ L) :
    Integrable (fun r => psi ϱ L w r ^ 2*|r|) := by
  have hwL' : 2*w≤ L := by linarith
  refine ((psi_integrable hϱ hw hwL).const_mul 2).mono'
    ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hϱ hw hwL' r
  have h1 := psi_mul_abs_le hϱ hw hwL' r
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith
private theorem integral_sq_mul_abs_le_of_le_psi (hϱ : TaperProfile ϱ) (hw : 1≤ w)
    (hwL : 8*w≤ L) {F : ℝ → ℝ} (hF : ∀ r,|F r| ≤ psi ϱ L w r) :
    ∫ r,F r ^ 2*|r| ≤ 8+8*Real.log (cRho ϱ*L / (4*w)) := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (psi_sq_mul_abs_integrable hϱ hw hwL) (Eventually.of_forall fun r => ?_))
    (integral_psi_sq_mul_abs_le hϱ hw hwL)
  have h : F r ^ 2≤ psi ϱ L w r ^ 2 := by
    rw [← sq_abs (F r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF r) 2
  exact mul_le_mul_of_nonneg_right h (abs_nonneg r)
private noncomputable abbrev momMaj (C : ℝ) : ℝ → ℝ := plateauMaj 4 (C ^ 2)
private theorem momMaj_integrable (C : ℝ) : Integrable (momMaj C) := plateauMaj_integrable _ _
private theorem integral_momMaj (C : ℝ) : ∫ r,momMaj C r = 8+2*C ^ 2 := by
  rw [integral_plateauMaj]; ring
private theorem sq_mul_sq_le_momMaj {F : ℝ → ℝ} {C : ℝ} (_hC : 0≤ C)
    (h1 : ∀ r,|F r| * |r| ≤ 2) (h2 : ∀ r,|F r| * r ^ 2≤ C) (r : ℝ) :
    F r ^ 2*r ^ 2≤ momMaj C r := by
  have hind : ∀ s : ℝ,0≤(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  have hsq : ∀ s : ℝ,1 < s → F r ^ 2*s ^ 2*s ^ 2≤ C ^ 2 → F r ^ 2*s ^ 2≤ C ^ 2*s ^ (-2:ℝ) := by
    intro s hs h
    have hs0 : 0 < s := by linarith
    rw [Real.rpow_neg hs0.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact h
  unfold momMaj plateauMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have hb : F r ^ 2*r ^ 2≤4 := by
      have := h1 r
      have h0 : 0≤|F r| * |r| := by positivity
      calc F r ^ 2*r ^ 2 = (|F r| * |r|) ^ 2 := by rw [mul_pow,sq_abs,sq_abs]
        _≤2 ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = 4 := by norm_num
    nlinarith [hind r,hind (-r),sq_nonneg C]
  · rw [Set.indicator_of_notMem h,zero_add]
    rw [mem_Icc,not_and_or,not_le,not_le] at h
    have hFsq : F r ^ 2*r ^ 2*r ^ 2≤ C ^ 2 := by
      have := h2 r
      have h0 : 0≤|F r| * r ^ 2 := by positivity
      calc F r ^ 2*r ^ 2*r ^ 2 = (|F r| * r ^ 2) ^ 2 := by rw [mul_pow,sq_abs]; ring
        _≤ C ^ 2 := pow_le_pow_left₀ h0 this 2
    rcases h with h | h
    ·
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith),zero_add]
      have := hsq (-r) (by linarith) (by simpa using hFsq)
      simpa using this
    ·
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith),add_zero]
      exact hsq r h hFsq
private theorem integrable_sq_mul_sq_of_bounds {F : ℝ → ℝ} {C : ℝ} (hFc : Continuous F)
    (hC : 0≤ C) (h1 : ∀ r,|F r| * |r| ≤ 2) (h2 : ∀ r,|F r| * r ^ 2≤ C) :
    Integrable (fun r => F r ^ 2*r ^ 2) := by
  refine (momMaj_integrable C).mono' (by fun_prop) (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_sq_le_momMaj hC h1 h2 r
private theorem integral_sq_mul_sq_le_of_bounds {F : ℝ → ℝ} {C : ℝ}
    (hC : 0≤ C) (h1 : ∀ r,|F r| * |r| ≤ 2) (h2 : ∀ r,|F r| * r ^ 2≤ C) :
    ∫ r,F r ^ 2*r ^ 2≤8+2*C ^ 2 := by
  rw [← integral_momMaj C]
  exact integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (momMaj_integrable C) (Eventually.of_forall fun r => sq_mul_sq_le_momMaj hC h1 h2 r)
end Psi
end Taper
end Zeta23
end

-- Zeta23.ThmD.Window
section
noncomputable section
open Real Set MeasureTheory
namespace Zeta23
namespace ThmD
def phiD (ϱ : ℝ → ℝ) (lam L w : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt (vStar lam (u / L))*Taper.phi ϱ L w u
variable {ϱ : ℝ → ℝ} {lam L w : ℝ}
theorem phiD_even (u : ℝ) : phiD ϱ lam L w (-u) = phiD ϱ lam L w u := by
  unfold phiD vStar
  rw [Taper.phi_even]
  norm_num [neg_div,mul_neg,Real.cos_neg]
theorem phiD_nonneg (hϱ : TaperProfile ϱ) (u : ℝ) : 0≤ phiD ϱ lam L w u :=
  mul_nonneg (Real.sqrt_nonneg _) (Taper.phi_nonneg hϱ u)
theorem phiD_le_one (hϱ : TaperProfile ϱ) (u : ℝ) : phiD ϱ lam L w u≤1 := by
  unfold phiD
  calc Real.sqrt (vStar lam (u / L))*Taper.phi ϱ L w u
      ≤ 1*1 := by
        refine mul_le_mul ?_ (Taper.phi_le_one hϱ u) (Taper.phi_nonneg hϱ u) zero_le_one
        rw [show (1:ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
        exact Real.sqrt_le_sqrt (by unfold vStar; exact Real.cos_le_one _)
    _ = 1 := mul_one 1
theorem phiD_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2≤|u|) :
    phiD ϱ lam L w u = 0 := by
  unfold phiD
  rw [Taper.phi_eq_zero hϱ hw hu,mul_zero]
theorem cos_factor_ge (h0 : 0 < lam) (h1 : lam≤1) (hL : 0 < L) {u : ℝ}
    (hu : |u| ≤ L / 2) : 3 / 4≤ vStar lam (u / L) := by
  unfold vStar
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt 2*lam*(u / L))
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu2 : u ^ 2≤(L / 2) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hlam2 : lam ^ 2≤1 := pow_le_one₀ h0.le h1
  have hq0 : 0≤ u ^ 2 / L ^ 2 := by positivity
  have hq : u ^ 2 / L ^ 2≤1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have harg : (Real.sqrt 2*lam*(u / L)) ^ 2≤1 / 2 := by
    rw [mul_pow,mul_pow,div_pow,hsq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlam2) hq0]
  linarith
theorem phiD_contDiff (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1) (hw : 0 < w)
    (hwL : 2*w≤ L) : ContDiff ℝ 2 (phiD ϱ lam L w) := by
  have hL : 0 < L := by linarith
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge |u| (2*L / 3) with hu | hu
  ·
    unfold phiD
    apply ContDiffAt.mul ?_
      (((Taper.phi_contDiff hϱ hw hwL).of_le (by norm_num)).contDiffAt)
    apply ContDiffAt.sqrt ?_ ?_
    · exact ((Real.contDiff_cos.comp (by fun_prop : ContDiff ℝ 2
        (fun u : ℝ => Real.sqrt 2*lam*(u / L)))).contDiffAt)
    ·
      have hs32 : Real.sqrt 2≤3 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
      have harg : |Real.sqrt 2*lam*(u / L)| < π / 2 := by
        rw [abs_mul,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤ Real.sqrt 2*lam),
          abs_of_pos hL]
        have h1' : Real.sqrt 2*lam≤3 / 2 := by
          calc Real.sqrt 2*lam≤(3/2)*1 := by
                apply mul_le_mul hs32 h1 h0.le (by norm_num)
            _ = 3 / 2 := mul_one _
        have h2' : |u| / L < 2 / 3 := by
          rw [div_lt_iff₀ hL]
          linarith
        calc Real.sqrt 2*lam*(|u| / L)≤(3/2)*(|u| / L) := by
              apply mul_le_mul_of_nonneg_right h1' (by positivity)
          _ < (3/2)*(2/3) := by
              apply mul_lt_mul_of_pos_left h2' (by norm_num)
          _ = 1 := by norm_num
          _ < π / 2 := by nlinarith [Real.pi_gt_three]
      apply ne_of_gt
      unfold vStar
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [neg_abs_le (Real.sqrt 2*lam*(u / L)),harg]
      · linarith [le_abs_self (Real.sqrt 2*lam*(u / L))]
  ·
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := by
      have : {v : ℝ | L / 2 < |v|} = (fun v : ℝ => |v|) ⁻¹' Set.Ioi (L / 2) := rfl
      rw [this]
      exact (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hmem : u ∈ {v : ℝ | L / 2 < |v|} := by
      simp only [Set.mem_setOf_eq]
      calc L / 2 < 2*L / 3 := by linarith
        _≤|u| := hu
    apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := 0))
    filter_upwards [hopen.mem_nhds hmem] with v hv
    exact phiD_eq_zero hϱ hw (le_of_lt hv)
theorem phiD_antitoneOn (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1) (hw : 0 < w)
    (hwL : 2*w≤ L) : AntitoneOn (phiD ϱ lam L w) (Set.Ici 0) := by
  have hL : 0 < L := by linarith
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  rcases le_or_gt (L / 2) y with hYL | hYL
  · rw [phiD_eq_zero hϱ hw (by rwa [abs_of_nonneg hy])]
    exact phiD_nonneg hϱ x
  · unfold phiD
    have hcosx : 0≤ vStar lam (x / L) := by
      have := cos_factor_ge (u := x) h0 h1 hL (by rw [abs_of_nonneg hx]; linarith)
      linarith
    have hdiv : x / L≤ y / L := by gcongr
    have hargle : Real.sqrt 2*lam*(x / L)≤ Real.sqrt 2*lam*(y / L) := by
      apply mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hypi : Real.sqrt 2*lam*(y / L)≤π := by
      have hs32 : Real.sqrt 2≤3 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
      have hyd : y / L≤1 / 2 := by
        rw [div_le_iff₀ hL]
        linarith
      calc Real.sqrt 2*lam*(y / L)≤(3 / 2)*1*(1 / 2) := by
            apply mul_le_mul (mul_le_mul hs32 h1 h0.le (by norm_num)) hyd (by positivity)
              (by norm_num)
        _≤π := by nlinarith [Real.pi_gt_three]
    refine mul_le_mul ?_ ?_ (Taper.phi_nonneg hϱ y) (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      unfold vStar
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hypi hargle
    · unfold Taper.phi
      apply hϱ.monotone
      rw [abs_of_nonneg hx,abs_of_nonneg hy]
      gcongr
private theorem integral_abs_deriv_le_two {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf : ContDiff ℝ 1 f) (heven : ∀ x,f (-x) = f x) (hanti : AntitoneOn f (Set.Ici 0))
    (h1 : ∀ x,f x≤1) (hsupp : ∀ x,M≤|x| → f x = 0) :
    ∫ u,|deriv f u| ≤ 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hderiv0 : ∀ x : ℝ,M < |x| → deriv f x = 0 := by
    intro x hx
    have hopen : IsOpen {v : ℝ | M < |v|} :=
      (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hEq : f =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with v hv
      exact hsupp v (le_of_lt hv)
    rw [hEq.deriv_eq,deriv_const]
  have hodd : ∀ x : ℝ,|deriv f (-x)| = |deriv f x| := by
    intro x
    have hfe : (fun y : ℝ => f (-y)) = f := funext heven
    have h := deriv_comp_neg (f := f) (x := x)
    rw [hfe] at h
    have h' : deriv f (-x) = -deriv f x := by linarith
    rw [h',abs_neg]
  have habs : (fun u : ℝ => |deriv f u|) = fun u => (fun t => |deriv f t|) |u| := by
    funext u
    show |deriv f u| = |deriv f (|u|)|
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,hodd]
  have hhalf : ∫ u,|deriv f u| = 2*∫ u in Set.Ioi 0,|deriv f u| := by
    conv_lhs => rw [habs]
    exact integral_comp_abs (f := fun t => |deriv f t|)
  have hcs : HasCompactSupport (deriv f) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    apply hderiv0
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hmem
    rcases hmem with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hint : Integrable (fun u => |deriv f u|) :=
    (hd'.integrable_of_hasCompactSupport hcs).abs
  have hsplit : ∫ u in Set.Ioi 0,|deriv f u|
      = (∫ u in Set.Ioc 0 M,|deriv f u|)+∫ u in Set.Ioi M,|deriv f u| := by
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,Set.Ioc_union_Ioi_eq_Ioi hM.le]
  have hfar : ∫ u in Set.Ioi M,|deriv f u| = 0 := by
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hderiv0 x (by rw [abs_of_pos (lt_trans hM hx)]; exact hx),abs_zero]
  have hneg : ∀ x ∈ Set.Ioc 0 M,|deriv f x| = -deriv f x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hle : deriv f x≤0 := by
      have hmem : Set.Ici (0:ℝ) ∈ nhds x := Ici_mem_nhds hx0
      rw [← derivWithin_of_mem_nhds hmem]
      exact hanti.derivWithin_nonpos
    rw [abs_of_nonpos hle]
  have hFTC : ∫ u in (0:ℝ)..M,deriv f u = f M - f 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x)
      ((hd'.intervalIntegrable) 0 M)
  have hnear : ∫ u in Set.Ioc 0 M,|deriv f u| = f 0 - f M := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hneg]
    rw [← intervalIntegral.integral_of_le hM.le] at *
    rw [intervalIntegral.integral_neg,hFTC]
    ring
  have hfM : f M = 0 := hsupp M (by rw [abs_of_pos hM])
  have hf0 : f 0≤1 := h1 0
  rw [hhalf,hsplit,hfar,hnear,hfM]
  linarith
theorem integral_abs_deriv_phiD_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1)
    (hw : 0 < w) (hwL : 2*w≤ L) : ∫ u,|deriv (phiD ϱ lam L w) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  exact integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    ((phiD_contDiff hϱ h0 h1 hw hwL).of_le (by norm_num)) phiD_even
    (phiD_antitoneOn hϱ h0 h1 hw hwL) (phiD_le_one hϱ)
    (fun x hx => phiD_eq_zero hϱ hw hx)
theorem integral_abs_deriv_phiD_sq_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1)
    (hw : 0 < w) (hwL : 2*w≤ L) :
    ∫ u,|deriv (fun u => phiD ϱ lam L w u ^ 2) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  refine integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    (((phiD_contDiff hϱ h0 h1 hw hwL).pow 2).of_le (by norm_num)) ?_ ?_ ?_ ?_
  · intro x
    rw [phiD_even]
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ (phiD_nonneg hϱ y)
      (phiD_antitoneOn hϱ h0 h1 hw hwL hx hy hxy) 2
  · intro x
    calc phiD ϱ lam L w x ^ 2≤1 ^ 2 :=
          pow_le_pow_left₀ (phiD_nonneg hϱ x) (phiD_le_one hϱ x) 2
      _ = 1 := one_pow 2
  · intro x hx
    rw [phiD_eq_zero hϱ hw hx,zero_pow two_ne_zero]
def cDT (ϱ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  64*(Taper.cRho ϱ+1)*(1+lam ^ 2)
theorem phiD_sq_eq (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1) (hw : 0 < w)
    (hwL : 2*w≤ L) :
    (fun u => phiD ϱ lam L w u ^ 2)
      = fun u => vStar lam (u / L)*Taper.phi ϱ L w u ^ 2 := by
  have hL : 0 < L := by linarith
  funext u
  unfold phiD
  rcases le_or_gt (L / 2) |u| with hu | hu
  · rw [Taper.phi_eq_zero hϱ hw hu]
    ring
  · have hv : 0≤ vStar lam (u / L) := by
      have := cos_factor_ge h0 h1 hL hu.le
      linarith
    rw [mul_pow,Real.sq_sqrt hv]
private theorem hasDerivAt_cosFactor (u : ℝ) :
    HasDerivAt (fun u : ℝ => vStar lam (u / L))
      (-(Real.sqrt 2*lam*(1 / L))*Real.sin (Real.sqrt 2*lam*(u / L))) u := by
  have hlin : HasDerivAt (fun u : ℝ => Real.sqrt 2*lam*(u / L))
      (Real.sqrt 2*lam*(1 / L)) u := by
    simpa using ((hasDerivAt_id u).div_const L).const_mul (Real.sqrt 2*lam)
  have h := (Real.hasDerivAt_cos (Real.sqrt 2*lam*(u / L))).comp u hlin
  unfold vStar
  exact h.congr_deriv (by ring)
private theorem hasDerivAt_cosFactor' (u : ℝ) :
    HasDerivAt (fun u : ℝ => -(Real.sqrt 2*lam*(1 / L))
        * Real.sin (Real.sqrt 2*lam*(u / L)))
      (-(Real.sqrt 2*lam*(1 / L)) ^ 2*Real.cos (Real.sqrt 2*lam*(u / L))) u := by
  have hlin : HasDerivAt (fun u : ℝ => Real.sqrt 2*lam*(u / L))
      (Real.sqrt 2*lam*(1 / L)) u := by
    simpa using ((hasDerivAt_id u).div_const L).const_mul (Real.sqrt 2*lam)
  have h := ((Real.hasDerivAt_sin (Real.sqrt 2*lam*(u / L))).comp u hlin).const_mul
    (-(Real.sqrt 2*lam*(1 / L)))
  exact h.congr_deriv (by ring)
private theorem integral_abs_eq_setIntegral {g : ℝ → ℝ} {M : ℝ} (hM : 0≤ M)
    (h0 : ∀ x : ℝ,M < |x| → g x = 0) :
    ∫ u,|g u| = ∫ u in Set.Icc (-M) M,|g u| := by
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [Set.mem_Icc,not_and_or,not_le,not_le] at hx
  have hMx : M < |x| := by
    rcases hx with h | h
    · rw [abs_of_neg (by linarith : x < 0)]
      linarith
    · rw [abs_of_pos (by linarith : 0 < x)]
      linarith
  rw [h0 x hMx,abs_zero]
private theorem deriv2_eq_zero_outside {f : ℝ → ℝ} {M : ℝ}
    (hsupp : ∀ x : ℝ,M≤|x| → f x = 0) {x : ℝ} (hx : M < |x|) :
    deriv (deriv f) x = 0 := by
  have hopen : IsOpen {v : ℝ | M < |v|} := (continuous_abs).isOpen_preimage _ isOpen_Ioi
  have h1 : deriv f =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
    have hmem := hopen.mem_nhds hx
    filter_upwards [eventually_eventually_nhds.mpr hmem] with v hv
    have hEq : f =ᶠ[nhds v] (fun _ => (0:ℝ)) := by
      filter_upwards [hv] with t ht
      exact hsupp t (le_of_lt ht)
    rw [hEq.deriv_eq,deriv_const]
  rw [h1.deriv_eq,deriv_const]
theorem integral_abs_deriv2_phiD_sq_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1)
    (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ u,|deriv (deriv (fun u => phiD ϱ lam L w u ^ 2)) u| ≤ cDT ϱ lam / w := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  have hs32 : Real.sqrt 2≤3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  set ω : ℝ := Real.sqrt 2*lam*(1 / L) with hωdef
  have hω0 : 0≤ω := by positivity
  have hωle : ω≤2 / L := by
    rw [hωdef]
    rw [div_eq_mul_one_div 2 L]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  set c : ℝ → ℝ := fun u => vStar lam (u / L) with hcdef
  set g : ℝ → ℝ := fun u => Taper.phi ϱ L w u ^ 2 with hgdef
  have hgC : ContDiff ℝ 3 g := (Taper.phi_contDiff hϱ hw0 hwL').pow 2
  have hgd : Differentiable ℝ g := hgC.differentiable (by norm_num)
  have hg1C : ContDiff ℝ 2 (deriv g) := hgC.deriv'
  have hg1d : Differentiable ℝ (deriv g) := hg1C.differentiable (by norm_num)
  have hg1 : ∀ u,HasDerivAt g (deriv g u) u := fun u => (hgd u).hasDerivAt
  have hg2 : ∀ u,HasDerivAt (deriv g) (deriv (deriv g) u) u := fun u => (hg1d u).hasDerivAt
  have hF1 : deriv (fun u => c u*g u) = fun u => (-ω*Real.sin (Real.sqrt 2*lam*(u / L)))
      * g u+c u*deriv g u := by
    funext u
    exact ((hasDerivAt_cosFactor u).mul (hg1 u)).deriv
  have hF2 : ∀ u,deriv (deriv (fun u => c u*g u)) u
      = (-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*g u
        + 2*((-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u)
        + c u*deriv (deriv g) u := by
    intro u
    rw [hF1]
    have hstep : HasDerivAt (fun u => (-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*g u
        + c u*deriv g u)
        ((-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*g u
          + (-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u
          + ((-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u
            + c u*deriv (deriv g) u)) u :=
      (((hasDerivAt_cosFactor' u).mul (hg1 u)).add ((hasDerivAt_cosFactor u).mul (hg2 u)))
    rw [hstep.deriv]
    ring
  rw [show (fun u => phiD ϱ lam L w u ^ 2) = fun u => c u*g u from
    phiD_sq_eq hϱ h0 h1 hw0 hwL']
  have hsupp : ∀ x : ℝ,L / 2≤|x| → c x*g x = 0 := by
    intro x hx
    rw [hgdef]
    simp only
    rw [Taper.phi_eq_zero hϱ hw0 hx]
    ring
  have hrestr : ∫ u,|deriv (deriv (fun u => c u*g u)) u|
      = ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv (fun u => c u*g u)) u| :=
    integral_abs_eq_setIntegral (by positivity) (fun x hx => deriv2_eq_zero_outside hsupp hx)
  rw [hrestr]
  have hgle : ∀ u,g u≤1 := by
    intro u
    rw [hgdef]
    simp only
    calc Taper.phi ϱ L w u ^ 2≤1 ^ 2 :=
          pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 2
      _ = 1 := one_pow 2
  have hg0 : ∀ u,0≤ g u := fun u => sq_nonneg _
  have hcle : ∀ u,|c u| ≤ 1 := fun u => Real.abs_cos_le_one _
  have hpt : ∀ u,|deriv (deriv (fun u => c u*g u)) u|
      ≤ ω ^ 2+2*ω*|deriv g u| + |deriv (deriv g) u| := by
    intro u
    rw [hF2 u]
    have e1 : |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*g u| ≤ ω ^ 2 := by
      rw [abs_mul,abs_mul,abs_neg,abs_pow,abs_of_nonneg hω0]
      calc ω ^ 2*|Real.cos (Real.sqrt 2*lam*(u / L))| * |g u|
          ≤ ω ^ 2*1*1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
              (by rw [abs_of_nonneg (hg0 u)]; exact hgle u) (abs_nonneg _) (by positivity)
        _ = ω ^ 2 := by ring
    have e2 : |2*((-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u)|
        ≤ 2*ω*|deriv g u| := by
      rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg hω0]
      rw [show |(2:ℝ)| = 2 from abs_of_pos two_pos]
      calc 2*(ω*|Real.sin (Real.sqrt 2*lam*(u / L))| * |deriv g u|)
          ≤ 2*(ω*1*|deriv g u|) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω0
        _ = 2*ω*|deriv g u| := by ring
    have e3 : |c u*deriv (deriv g) u| ≤ |deriv (deriv g) u| := by
      rw [abs_mul]
      calc |c u| * |deriv (deriv g) u| ≤ 1*|deriv (deriv g) u| :=
            mul_le_mul_of_nonneg_right (hcle u) (abs_nonneg _)
        _ = _ := one_mul _
    calc |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*g u
          + 2*((-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u)
          + c u*deriv (deriv g) u|
        ≤ |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*g u
            + 2*((-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u)|
          + |c u*deriv (deriv g) u| := abs_add_le _ _
      _≤|(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*g u|
          + |2*((-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u)|
          + |c u*deriv (deriv g) u| := by
            linarith [abs_add_le ((-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*g u)
              (2*((-ω*Real.sin (Real.sqrt 2*lam*(u / L)))*deriv g u))]
      _≤_ := by linarith [e1,e2,e3]
  have hg1cont : Continuous (deriv g) := hg1C.continuous
  have hg2cont : Continuous (deriv (deriv g)) := hg1C.continuous_deriv (by norm_num)
  have iconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (ω ^ 2 : ℝ))
      (Set.Icc (-(L/2)) (L/2)) :=
    MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have iabs1 : MeasureTheory.IntegrableOn (fun u => 2*ω*|deriv g u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((hg1cont.abs.continuousOn).integrableOn_compact isCompact_Icc).const_mul _
  have iabs2 : MeasureTheory.IntegrableOn (fun u => |deriv (deriv g) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    (hg2cont.abs.continuousOn).integrableOn_compact isCompact_Icc
  have isum : MeasureTheory.IntegrableOn (fun u => ω ^ 2+2*ω*|deriv g u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ => ω ^ 2+2*ω*|deriv g u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmajint : MeasureTheory.IntegrableOn
      (fun u => ω ^ 2+2*ω*|deriv g u| + |deriv (deriv g) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ =>
      ω ^ 2+2*ω*|deriv g u| + |deriv (deriv g) u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmono : ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv (fun u => c u*g u)) u|
      ≤ ∫ u in Set.Icc (-(L/2)) (L/2),
          (ω ^ 2+2*ω*|deriv g u| + |deriv (deriv g) u|) := by
    apply MeasureTheory.integral_mono_of_nonneg
      (MeasureTheory.ae_of_all _ fun u => abs_nonneg _) hmajint
      (MeasureTheory.ae_of_all _ fun u => hpt u)
  refine le_trans hmono ?_
  have hIg1 : Integrable (fun u => |deriv g u|) := by
    apply hg1cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hmem
    have : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hEq : g =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hopen.mem_nhds this] with v hv
      rw [hgdef]
      simp only
      rw [Taper.phi_eq_zero hϱ hw0 (le_of_lt hv),zero_pow two_ne_zero]
    rw [hEq.deriv_eq,deriv_const]
  have hIg2 : Integrable (fun u => |deriv (deriv g) u|) := by
    apply hg2cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hmem
    have hgt : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact deriv2_eq_zero_outside (fun t ht => by
      rw [hgdef]; simp only; rw [Taper.phi_eq_zero hϱ hw0 ht,zero_pow two_ne_zero]) hgt
  have hsplit2 : ∫ u in Set.Icc (-(L/2)) (L/2),
      (ω ^ 2+2*ω*|deriv g u| + |deriv (deriv g) u|)
      ≤ ω ^ 2*L+2*ω*2+Taper.cRho ϱ / w := by
    have ea : ∫ u in Set.Icc (-(L/2)) (L/2),(ω ^ 2+2*ω*|deriv g u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2),(ω ^ 2 : ℝ))
          + ∫ u in Set.Icc (-(L/2)) (L/2),(2*ω*|deriv g u|) :=
      MeasureTheory.integral_add iconst iabs1
    have eb : ∫ u in Set.Icc (-(L/2)) (L/2),(2*ω*|deriv g u|)
        = 2*ω*∫ u in Set.Icc (-(L/2)) (L/2),|deriv g u| :=
      MeasureTheory.integral_const_mul _ _
    have e1 : ∫ u in Set.Icc (-(L/2)) (L/2),(ω ^ 2+2*ω*|deriv g u|
        + |deriv (deriv g) u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2),(ω ^ 2 : ℝ))
          + 2*ω*(∫ u in Set.Icc (-(L/2)) (L/2),|deriv g u|)
          + ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv g) u| := by
      calc ∫ u in Set.Icc (-(L/2)) (L/2),(ω ^ 2+2*ω*|deriv g u| + |deriv (deriv g) u|)
          = (∫ u in Set.Icc (-(L/2)) (L/2),(ω ^ 2+2*ω*|deriv g u|))
            + ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv g) u| :=
            MeasureTheory.integral_add isum iabs2
        _ = _ := by rw [ea,eb]
    rw [e1]
    have c1 : ∫ u in Set.Icc (-(L/2)) (L/2),(ω ^ 2 : ℝ)≤ω ^ 2*L := by
      rw [MeasureTheory.setIntegral_const,MeasureTheory.measureReal_def,Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
      nlinarith [sq_nonneg ω]
    have c2 : ∫ u in Set.Icc (-(L/2)) (L/2),|deriv g u| ≤ 2 := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg1
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hgdef]
      exact le_of_eq (Taper.integral_abs_deriv_phi_sq hϱ hw0 hwL')
    have c3 : ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv g) u| ≤ Taper.cRho ϱ / w := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg2
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hgdef]
      exact Taper.integral_abs_deriv2_phi_sq_le hϱ hw hwL'
    have hω0' : (0:ℝ)≤2*ω := by positivity
    nlinarith [mul_le_mul_of_nonneg_left c2 hω0']
  refine le_trans hsplit2 ?_
  have hcr := Taper.cRho_eq ϱ
  have hc4 : (0:ℝ)≤ Taper.cRho ϱ := by
    have := Taper.four_le_cRho hϱ
    linarith
  have hωL : ω ^ 2*L≤4 / L := by
    calc ω ^ 2*L≤(2/L) ^ 2*L := by
          apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hω0 hωle 2) hL.le
      _ = 4 / L := by field_simp; ring
  have hLw : 1 / L≤1 / (8*w) := by
    apply one_div_le_one_div_of_le (by positivity) hwL
  have hfin : 4 / L+2*ω*2+Taper.cRho ϱ / w≤ cDT ϱ lam / w := by
    have h4L : 4 / L≤1 / w := by
      rw [div_le_div_iff₀ hL hw0]
      linarith
    have h2ω : 2*ω*2≤1 / w := by
      have h8 : 8 / L≤1 / w := by
        rw [div_le_div_iff₀ hL hw0]
        linarith
      have h4ω : 2*ω*2≤8 / L := by
        have := hωle
        have e : (8:ℝ) / L = 4*(2 / L) := by ring
        rw [e]
        linarith
      linarith
    have hcdt : (2+Taper.cRho ϱ) / w≤ cDT ϱ lam / w := by
      apply div_le_div_of_nonneg_right ?_ hw0.le
      unfold cDT
      nlinarith [hc4,sq_nonneg lam]
    have : 4 / L+2*ω*2+Taper.cRho ϱ / w≤(2+Taper.cRho ϱ) / w := by
      have expand : (2+Taper.cRho ϱ) / w = 1 / w+1 / w+Taper.cRho ϱ / w := by
        field_simp
        ring
      rw [expand]
      linarith [h4L,h2ω]
    linarith [hcdt]
  linarith [hωL,hfin]
set_option maxHeartbeats 1000000 in
theorem integral_abs_deriv2_phiD_le (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1)
    (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ u,|deriv (deriv (phiD ϱ lam L w)) u| ≤ cDT ϱ lam / w := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  have hs32 : Real.sqrt 2≤3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  set ω : ℝ := Real.sqrt 2*lam*(1 / L) with hωdef
  have hω0 : 0≤ω := by positivity
  have hωle : ω≤2 / L := by
    rw [hωdef,div_eq_mul_one_div 2 L]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  set c : ℝ → ℝ := fun u => vStar lam (u / L) with hcdef
  set U : Set ℝ := {v : ℝ | |v| < 2*L / 3} with hUdef
  have hUopen : IsOpen U := (continuous_abs).isOpen_preimage _ isOpen_Iio
  have hIccU : Set.Icc (-(L/2)) (L/2) ⊆ U := by
    intro x hx
    show |x| < 2*L / 3
    have : |x| ≤ L / 2 := abs_le.mpr ⟨hx.1,hx.2⟩
    linarith
  have hUc : ∀ u ∈ U,1 / 2 < c u := by
    intro u hu
    have hu' : |u| < 2*L / 3 := hu
    have h1' : Real.sqrt 2*lam≤3 / 2 := by
      calc Real.sqrt 2*lam≤(3/2)*1 := mul_le_mul hs32 h1 h0.le (by norm_num)
        _ = 3 / 2 := mul_one _
    have h2' : |u| / L < 2 / 3 := by
      rw [div_lt_iff₀ hL]
      linarith
    have habs : |Real.sqrt 2*lam*(u / L)| < 1 := by
      rw [abs_mul,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤ Real.sqrt 2*lam),
        abs_of_pos hL]
      calc Real.sqrt 2*lam*(|u| / L)≤(3/2)*(|u| / L) :=
            mul_le_mul_of_nonneg_right h1' (by positivity)
        _ < (3/2)*(2/3) := mul_lt_mul_of_pos_left h2' (by norm_num)
        _ = 1 := by norm_num
    have harg2 : (Real.sqrt 2*lam*(u / L)) ^ 2 < 1 := by
      calc (Real.sqrt 2*lam*(u / L)) ^ 2 = |Real.sqrt 2*lam*(u / L)| ^ 2 :=
            (sq_abs _).symm
        _ < 1 ^ 2 := by
            apply pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
        _ = 1 := one_pow 2
    have := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt 2*lam*(u / L))
    rw [hcdef]
    simp only
    unfold vStar
    linarith
  have hUc0 : ∀ u ∈ U,c u ≠ 0 := fun u hu => by linarith [hUc u hu]
  have hsqrtc : ∀ u ∈ U,1 / 2≤ Real.sqrt (c u) := by
    intro u hu
    rw [show (1:ℝ)/2 = Real.sqrt ((1/2)^2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith [hUc u hu]
  have hsqrtc1 : ∀ u : ℝ,Real.sqrt (c u)≤1 := by
    intro u
    rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    rw [hcdef]
    simp only
    unfold vStar
    exact Real.cos_le_one _
  have hc1 : ∀ u : ℝ,HasDerivAt c (-ω*Real.sin (Real.sqrt 2*lam*(u / L))) u := by
    intro u
    have h := hasDerivAt_cosFactor (lam := lam) (L := L) u
    rw [hcdef]
    convert h using 1
  set c1 : ℝ → ℝ := fun u => -ω*Real.sin (Real.sqrt 2*lam*(u / L)) with hc1def
  have hc2 : ∀ u : ℝ,HasDerivAt c1 (-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L))) u := by
    intro u
    have h := hasDerivAt_cosFactor' (lam := lam) (L := L) u
    have e : c1 = fun u : ℝ => -(Real.sqrt 2*lam*(1 / L))
        * Real.sin (Real.sqrt 2*lam*(u / L)) := by
      rw [hc1def,hωdef]
    rw [e]
    convert h using 1
  have hc1abs : ∀ u : ℝ,|c1 u| ≤ ω := by
    intro u
    rw [hc1def]
    simp only
    rw [abs_mul,abs_neg,abs_of_nonneg hω0]
    calc ω*|Real.sin (Real.sqrt 2*lam*(u / L))| ≤ ω*1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω0
      _ = ω := mul_one _
  have hc2abs : ∀ u : ℝ,|(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))| ≤ ω ^ 2 := by
    intro u
    rw [abs_mul,abs_neg,abs_pow,abs_of_nonneg hω0]
    calc ω ^ 2*|Real.cos (Real.sqrt 2*lam*(u / L))| ≤ ω ^ 2*1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = ω ^ 2 := mul_one _
  set q : ℝ → ℝ := fun u => Real.sqrt (c u) with hqdef
  set q1 : ℝ → ℝ := fun u => c1 u / (2*Real.sqrt (c u)) with hq1def
  have hq1 : ∀ u ∈ U,HasDerivAt q (q1 u) u := fun u hu => (hc1 u).sqrt (hUc0 u hu)
  have hq1abs : ∀ u ∈ U,|q1 u| ≤ ω := by
    intro u hu
    rw [hq1def]
    simp only
    rw [abs_div]
    have hden : (1:ℝ)≤|2*Real.sqrt (c u)| := by
      rw [abs_of_pos (by nlinarith [hsqrtc u hu] : (0:ℝ) < 2*Real.sqrt (c u))]
      nlinarith [hsqrtc u hu]
    calc |c1 u| / |2*Real.sqrt (c u)| ≤ |c1 u| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) one_pos hden
      _ = |c1 u| := div_one _
      _≤ω := hc1abs u
  set q2 : ℝ → ℝ := fun u => ((-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))
      * (2*Real.sqrt (c u)) - c1 u*(2*q1 u)) / (2*Real.sqrt (c u)) ^ 2 with hq2def
  have hq2 : ∀ u ∈ U,HasDerivAt q1 (q2 u) u := by
    intro u hu
    have hden : (2 : ℝ)*Real.sqrt (c u) ≠ 0 := by nlinarith [hsqrtc u hu]
    have h2q : HasDerivAt (fun y => 2*Real.sqrt (c y)) (2*q1 u) u := (hq1 u hu).const_mul 2
    exact (hc2 u).div h2q hden
  have hq2abs : ∀ u ∈ U,|q2 u| ≤ 4*ω ^ 2 := by
    intro u hu
    rw [hq2def]
    simp only
    rw [abs_div]
    have hs05 := hsqrtc u hu
    have hs1 := hsqrtc1 u
    have hdenge : (1:ℝ)≤|(2*Real.sqrt (c u)) ^ 2| := by
      rw [abs_of_pos (by nlinarith : (0:ℝ) < (2*Real.sqrt (c u)) ^ 2)]
      nlinarith
    have hnum : |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*(2*Real.sqrt (c u))
        - c1 u*(2*q1 u)| ≤ 4*ω ^ 2 := by
      have e1 : |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*(2*Real.sqrt (c u))|
          ≤ 2*ω ^ 2 := by
        rw [abs_mul]
        calc |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))| * |2*Real.sqrt (c u)|
            ≤ ω ^ 2*2 := by
              apply mul_le_mul (hc2abs u) ?_ (abs_nonneg _) (by positivity)
              rw [abs_of_pos (by nlinarith : (0:ℝ) < 2*Real.sqrt (c u))]
              nlinarith
          _ = 2*ω ^ 2 := by ring
      have e2 : |c1 u*(2*q1 u)| ≤ 2*ω ^ 2 := by
        rw [abs_mul]
        have h2q : |2*q1 u| ≤ 2*ω := by
          rw [abs_mul,show |(2:ℝ)| = 2 from abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left (hq1abs u hu) (by norm_num)
        calc |c1 u| * |2*q1 u| ≤ ω*(2*ω) :=
              mul_le_mul (hc1abs u) h2q (abs_nonneg _) hω0
          _ = 2*ω ^ 2 := by ring
      calc |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*(2*Real.sqrt (c u))
          - c1 u*(2*q1 u)|
          ≤ |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*(2*Real.sqrt (c u))|
            + |c1 u*(2*q1 u)| := abs_sub _ _
        _≤4*ω ^ 2 := by linarith
    calc |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*(2*Real.sqrt (c u))
        - c1 u*(2*q1 u)| / |(2*Real.sqrt (c u)) ^ 2|
        ≤ |(-ω ^ 2*Real.cos (Real.sqrt 2*lam*(u / L)))*(2*Real.sqrt (c u))
            - c1 u*(2*q1 u)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) one_pos hdenge
      _≤4*ω ^ 2 := by rw [div_one]; exact hnum
  set φf : ℝ → ℝ := Taper.phi ϱ L w with hφdef
  have hφC : ContDiff ℝ 3 φf := Taper.phi_contDiff hϱ hw0 hwL'
  have hφd : Differentiable ℝ φf := hφC.differentiable (by norm_num)
  have hφ1C : ContDiff ℝ 2 (deriv φf) := hφC.deriv'
  have hφ1d : Differentiable ℝ (deriv φf) := hφ1C.differentiable (by norm_num)
  have hφ1 : ∀ u,HasDerivAt φf (deriv φf u) u := fun u => (hφd u).hasDerivAt
  have hφ2 : ∀ u,HasDerivAt (deriv φf) (deriv (deriv φf) u) u := fun u => (hφ1d u).hasDerivAt
  have hφ1cont : Continuous (deriv φf) := hφ1C.continuous
  have hφ2cont : Continuous (deriv (deriv φf)) := hφ1C.continuous_deriv (by norm_num)
  have hD1 : ∀ u ∈ U,HasDerivAt (phiD ϱ lam L w) (q1 u*φf u+q u*deriv φf u) u := by
    intro u hu
    have h := (hq1 u hu).mul (hφ1 u)
    exact h
  have hder1 : ∀ u ∈ U,deriv (phiD ϱ lam L w) u = q1 u*φf u+q u*deriv φf u :=
    fun u hu => (hD1 u hu).deriv
  have hdd : ∀ x ∈ U,deriv (deriv (phiD ϱ lam L w)) x
      = q2 x*φf x+2*(q1 x*deriv φf x)+q x*deriv (deriv φf) x := by
    intro x hx
    have hEq : deriv (phiD ϱ lam L w) =ᶠ[nhds x]
        (fun u => q1 u*φf u+q u*deriv φf u) := by
      filter_upwards [hUopen.mem_nhds hx] with v hv
      exact hder1 v hv
    rw [hEq.deriv_eq]
    have hstep : HasDerivAt (fun u => q1 u*φf u+q u*deriv φf u)
        (q2 x*φf x+q1 x*deriv φf x+(q1 x*deriv φf x+q x*deriv (deriv φf) x)) x :=
      ((hq2 x hx).mul (hφ1 x)).add ((hq1 x hx).mul (hφ2 x))
    rw [hstep.deriv]
    ring
  have hsuppD : ∀ x : ℝ,L / 2≤|x| → phiD ϱ lam L w x = 0 := fun x hx =>
    phiD_eq_zero hϱ hw0 hx
  have hrestr : ∫ u,|deriv (deriv (phiD ϱ lam L w)) u|
      = ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv (phiD ϱ lam L w)) u| :=
    integral_abs_eq_setIntegral (by positivity)
      (fun x hx => deriv2_eq_zero_outside hsuppD hx)
  rw [hrestr]
  have hpt : ∀ u ∈ Set.Icc (-(L/2)) (L/2),|deriv (deriv (phiD ϱ lam L w)) u|
      ≤ 4*ω ^ 2+2*ω*|deriv φf u| + |deriv (deriv φf) u| := by
    intro u hu
    have huU := hIccU hu
    rw [hdd u huU]
    have e1 : |q2 u*φf u| ≤ 4*ω ^ 2 := by
      rw [abs_mul]
      calc |q2 u| * |φf u| ≤ (4*ω ^ 2)*1 := by
            apply mul_le_mul (hq2abs u huU) ?_ (abs_nonneg _) (by positivity)
            rw [hφdef,abs_of_nonneg (Taper.phi_nonneg hϱ u)]
            exact Taper.phi_le_one hϱ u
        _ = 4*ω ^ 2 := mul_one _
    have e2 : |2*(q1 u*deriv φf u)| ≤ 2*ω*|deriv φf u| := by
      rw [abs_mul,abs_mul,show |(2:ℝ)| = 2 from abs_of_pos two_pos]
      calc 2*(|q1 u| * |deriv φf u|)≤2*(ω*|deriv φf u|) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (hq1abs u huU) (abs_nonneg _)
        _ = 2*ω*|deriv φf u| := by ring
    have e3 : |q u*deriv (deriv φf) u| ≤ |deriv (deriv φf) u| := by
      rw [abs_mul]
      have : |q u| ≤ 1 := by
        rw [hqdef,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hsqrtc1 u
      calc |q u| * |deriv (deriv φf) u| ≤ 1*|deriv (deriv φf) u| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = _ := one_mul _
    calc |q2 u*φf u+2*(q1 u*deriv φf u)+q u*deriv (deriv φf) u|
        ≤ |q2 u*φf u+2*(q1 u*deriv φf u)| + |q u*deriv (deriv φf) u| := abs_add_le _ _
      _≤|q2 u*φf u| + |2*(q1 u*deriv φf u)| + |q u*deriv (deriv φf) u| := by
          linarith [abs_add_le (q2 u*φf u) (2*(q1 u*deriv φf u))]
      _≤_ := by linarith
  have iconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (4*ω ^ 2 : ℝ))
      (Set.Icc (-(L/2)) (L/2)) :=
    MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have iabs1 : MeasureTheory.IntegrableOn (fun u => 2*ω*|deriv φf u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((hφ1cont.abs.continuousOn).integrableOn_compact isCompact_Icc).const_mul _
  have iabs2 : MeasureTheory.IntegrableOn (fun u => |deriv (deriv φf) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    (hφ2cont.abs.continuousOn).integrableOn_compact isCompact_Icc
  have isum : MeasureTheory.IntegrableOn (fun u => 4*ω ^ 2+2*ω*|deriv φf u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ => 4*ω ^ 2+2*ω*|deriv φf u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hmajint : MeasureTheory.IntegrableOn
      (fun u => 4*ω ^ 2+2*ω*|deriv φf u| + |deriv (deriv φf) u|)
      (Set.Icc (-(L/2)) (L/2)) :=
    ((by fun_prop : Continuous fun u : ℝ =>
      4*ω ^ 2+2*ω*|deriv φf u| + |deriv (deriv φf) u|)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hIφD : MeasureTheory.IntegrableOn (fun u => |deriv (deriv (phiD ϱ lam L w)) u|)
      (Set.Icc (-(L/2)) (L/2)) := by
    have hd1C : ContDiff ℝ 1 (deriv (phiD ϱ lam L w)) :=
      (phiD_contDiff hϱ h0 h1 hw0 hwL').deriv'
    have hcont2 : Continuous (deriv (deriv (phiD ϱ lam L w))) :=
      hd1C.continuous_deriv (by norm_num)
    exact (hcont2.abs.continuousOn).integrableOn_compact isCompact_Icc
  have hmono : ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv (phiD ϱ lam L w)) u|
      ≤ ∫ u in Set.Icc (-(L/2)) (L/2),
          (4*ω ^ 2+2*ω*|deriv φf u| + |deriv (deriv φf) u|) :=
    MeasureTheory.setIntegral_mono_on hIφD hmajint measurableSet_Icc hpt
  refine le_trans hmono ?_
  have hIg1 : Integrable (fun u => |deriv φf u|) := by
    apply hφ1cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hmem
    have hgt : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    have hopen : IsOpen {v : ℝ | L / 2 < |v|} := (continuous_abs).isOpen_preimage _ isOpen_Ioi
    have hEq : φf =ᶠ[nhds x] (fun _ => (0:ℝ)) := by
      filter_upwards [hopen.mem_nhds hgt] with v hv
      rw [hφdef]
      exact Taper.phi_eq_zero hϱ hw0 (le_of_lt hv)
    rw [hEq.deriv_eq,deriv_const]
  have hIg2 : Integrable (fun u => |deriv (deriv φf) u|) := by
    apply hφ2cont.abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.abs
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(L/2)) (b := L/2))
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hmem
    have hgt : L / 2 < |x| := by
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    exact deriv2_eq_zero_outside (fun t ht => by
      rw [hφdef]; exact Taper.phi_eq_zero hϱ hw0 ht) hgt
  have hsplit2 : ∫ u in Set.Icc (-(L/2)) (L/2),
      (4*ω ^ 2+2*ω*|deriv φf u| + |deriv (deriv φf) u|)
      ≤ 4*ω ^ 2*L+2*ω*2+Taper.cRho ϱ / (2*w) := by
    have ea : ∫ u in Set.Icc (-(L/2)) (L/2),(4*ω ^ 2+2*ω*|deriv φf u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2),(4*ω ^ 2 : ℝ))
          + ∫ u in Set.Icc (-(L/2)) (L/2),(2*ω*|deriv φf u|) :=
      MeasureTheory.integral_add iconst iabs1
    have eb : ∫ u in Set.Icc (-(L/2)) (L/2),(2*ω*|deriv φf u|)
        = 2*ω*∫ u in Set.Icc (-(L/2)) (L/2),|deriv φf u| :=
      MeasureTheory.integral_const_mul _ _
    have e1 : ∫ u in Set.Icc (-(L/2)) (L/2),(4*ω ^ 2+2*ω*|deriv φf u|
        + |deriv (deriv φf) u|)
        = (∫ u in Set.Icc (-(L/2)) (L/2),(4*ω ^ 2 : ℝ))
          + 2*ω*(∫ u in Set.Icc (-(L/2)) (L/2),|deriv φf u|)
          + ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv φf) u| := by
      calc ∫ u in Set.Icc (-(L/2)) (L/2),
            (4*ω ^ 2+2*ω*|deriv φf u| + |deriv (deriv φf) u|)
          = (∫ u in Set.Icc (-(L/2)) (L/2),(4*ω ^ 2+2*ω*|deriv φf u|))
            + ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv φf) u| :=
            MeasureTheory.integral_add isum iabs2
        _ = _ := by rw [ea,eb]
    rw [e1]
    have c1b : ∫ u in Set.Icc (-(L/2)) (L/2),(4*ω ^ 2 : ℝ)≤4*ω ^ 2*L := by
      rw [MeasureTheory.setIntegral_const,MeasureTheory.measureReal_def,Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
      nlinarith [sq_nonneg ω]
    have c2b : ∫ u in Set.Icc (-(L/2)) (L/2),|deriv φf u| ≤ 2 := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg1
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hφdef]
      exact le_of_eq (Taper.integral_abs_deriv_phi hϱ hw0 hwL')
    have c3b : ∫ u in Set.Icc (-(L/2)) (L/2),|deriv (deriv φf) u|
        ≤ Taper.cRho ϱ / (2*w) := by
      refine le_trans (MeasureTheory.setIntegral_le_integral hIg2
        (MeasureTheory.ae_of_all _ fun u => abs_nonneg _)) ?_
      rw [hφdef]
      rw [Taper.integral_abs_deriv2_phi hϱ hw0 hwL']
      rw [div_le_div_iff₀ hw0 (by positivity)]
      have hcr := Taper.cRho_eq ϱ
      have hsup0 : 0≤ Taper.supDeriv ϱ := Real.iSup_nonneg fun x => abs_nonneg _
      nlinarith [mul_nonneg hsup0 hw0.le]
    have hω0' : (0:ℝ)≤2*ω := by positivity
    nlinarith [mul_le_mul_of_nonneg_left c2b hω0']
  refine le_trans hsplit2 ?_
  have hc4 : (0:ℝ)≤ Taper.cRho ϱ := by linarith [Taper.four_le_cRho hϱ]
  have hωL : 4*ω ^ 2*L≤16 / L := by
    calc 4*ω ^ 2*L≤4*(2/L) ^ 2*L := by
          apply mul_le_mul_of_nonneg_right _ hL.le
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω0 hωle 2) (by norm_num)
      _ = 16 / L := by field_simp; ring
  have h4L : 16 / L≤2 / w := by
    rw [div_le_div_iff₀ hL hw0]
    linarith
  have h2ω : 2*ω*2≤1 / w := by
    have h8 : 8 / L≤1 / w := by
      rw [div_le_div_iff₀ hL hw0]
      linarith
    have h4ω : 2*ω*2≤8 / L := by
      have e : (8:ℝ) / L = 4*(2 / L) := by ring
      rw [e]
      linarith
    linarith
  have hcrw : Taper.cRho ϱ / (2*w)≤ Taper.cRho ϱ / w := by
    apply div_le_div_of_nonneg_left hc4 hw0
    linarith
  have hcdt : (3+Taper.cRho ϱ) / w≤ cDT ϱ lam / w := by
    apply div_le_div_of_nonneg_right ?_ hw0.le
    unfold cDT
    nlinarith [hc4,sq_nonneg lam]
  calc 4*ω ^ 2*L+2*ω*2+Taper.cRho ϱ / (2*w)
      ≤ 2 / w+1 / w+Taper.cRho ϱ / w := by linarith [hωL,h4L,h2ω,hcrw]
    _ = (3+Taper.cRho ϱ) / w := by
        field_simp
        ring
    _≤ cDT ϱ lam / w := hcdt
private theorem edge_estimate {h p : ℝ → ℝ} {L w : ℝ} (_hL : 0 < L) (hw0 : 0 < w)
    (hwL : 2*w≤ L) (hh : ∀ u,|h u| ≤ 1) (hp0 : ∀ u,0≤ p u) (hp1 : ∀ u,p u≤1)
    (hpl : ∀ u : ℝ,|u| ≤ L/2 - w → p u = 1) (hsupp : ∀ u : ℝ,L/2≤|u| → p u = 0)
    (hpc : Continuous p) (hhc : Continuous h) :
    |(∫ u,h u*p u) - ∫ u in Set.Icc (-(L/2)) (L/2),h u| ≤ 2*w := by
  have hrestr : ∫ u,h u*p u = ∫ u in Set.Icc (-(L/2)) (L/2),h u*p u := by
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [Set.mem_Icc,not_and_or,not_le,not_le] at hx
    have : L / 2≤|x| := by
      rcases hx with hc | hc
      · rw [abs_of_neg (by linarith : x < 0)]; linarith
      · rw [abs_of_pos (by linarith : 0 < x)]; linarith
    rw [hsupp x this,mul_zero]
  have hIhp : MeasureTheory.IntegrableOn (fun u => h u*p u) (Set.Icc (-(L/2)) (L/2)) :=
    ((hhc.mul hpc).continuousOn).integrableOn_compact isCompact_Icc
  have hIh : MeasureTheory.IntegrableOn h (Set.Icc (-(L/2)) (L/2)) :=
    (hhc.continuousOn).integrableOn_compact isCompact_Icc
  have hsub : (∫ u,h u*p u) - ∫ u in Set.Icc (-(L/2)) (L/2),h u
      = ∫ u in Set.Icc (-(L/2)) (L/2),(h u*p u - h u) := by
    rw [hrestr,← MeasureTheory.integral_sub hIhp hIh]
  rw [hsub]
  set maj : ℝ → ℝ := fun u => (Set.Icc (-(L/2)) (-(L/2)+w)).indicator (1 : ℝ → ℝ) u
      + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u with hmaj
  have hImaj : Integrable maj := by
    apply Integrable.add
    · exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    · exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hind0 : ∀ (s : Set ℝ) (u : ℝ),0≤ s.indicator (1 : ℝ → ℝ) u := fun s u =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) u
  have hptw : ∀ u ∈ Set.Icc (-(L/2)) (L/2),|h u*p u - h u| ≤ maj u := by
    intro u hu
    have hmaj0 : 0≤ maj u := by
      rw [hmaj]
      exact add_nonneg (hind0 _ u) (hind0 _ u)
    rcases le_or_gt |u| (L/2 - w) with hpl' | hedge
    · rw [hpl u hpl',mul_one,sub_self,abs_zero]
      exact hmaj0
    · have hbound : |h u*p u - h u| ≤ 1 := by
        have e : h u*p u - h u = h u*(p u - 1) := by ring
        rw [e,abs_mul]
        calc |h u| * |p u - 1| ≤ 1*1 := by
              apply mul_le_mul (hh u) ?_ (abs_nonneg _) zero_le_one
              rw [abs_le]
              exact ⟨by linarith [hp0 u],by linarith [hp1 u]⟩
          _ = 1 := mul_one 1
      have hone : (1:ℝ)≤ maj u := by
        rw [hmaj]
        show (1:ℝ)≤(Set.Icc (-(L/2)) (-(L/2)+w)).indicator (1 : ℝ → ℝ) u
          + (Set.Icc (L/2 - w) (L/2)).indicator (1 : ℝ → ℝ) u
        rcases le_or_gt u 0 with hneg | hpos
        · have hu1 : u ∈ Set.Icc (-(L/2)) (-(L/2)+w) := by
            refine ⟨hu.1,?_⟩
            have habs : |u| = -u := abs_of_nonpos hneg
            rw [habs] at hedge
            linarith
          have := hind0 (Set.Icc (L/2 - w) (L/2)) u
          rw [Set.indicator_of_mem hu1,Pi.one_apply]
          linarith
        · have hu1 : u ∈ Set.Icc (L/2 - w) (L/2) := by
            refine ⟨?_,hu.2⟩
            have habs : |u| = u := abs_of_pos hpos
            rw [habs] at hedge
            linarith
          have := hind0 (Set.Icc (-(L/2)) (-(L/2)+w)) u
          rw [Set.indicator_of_mem hu1,Pi.one_apply]
          linarith
      linarith
  calc |∫ u in Set.Icc (-(L/2)) (L/2),(h u*p u - h u)|
      ≤ ∫ u in Set.Icc (-(L/2)) (L/2),|h u*p u - h u| :=
        MeasureTheory.abs_integral_le_integral_abs
    _≤∫ u in Set.Icc (-(L/2)) (L/2),maj u := by
        apply MeasureTheory.setIntegral_mono_on
          (((hhc.mul hpc).sub hhc).abs.continuousOn.integrableOn_compact isCompact_Icc)
          hImaj.integrableOn measurableSet_Icc hptw
    _≤∫ u,maj u :=
        MeasureTheory.setIntegral_le_integral hImaj
          (MeasureTheory.ae_of_all _ fun u => by
            rw [hmaj]
            apply add_nonneg <;> exact Set.indicator_nonneg (fun _ _ => zero_le_one) u)
    _ = 2*w := by
        rw [hmaj]
        rw [MeasureTheory.integral_add
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))]
        rw [MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.integral_indicator_one measurableSet_Icc,
          MeasureTheory.measureReal_def,MeasureTheory.measureReal_def,
          Real.volume_Icc,Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal (by linarith)]
        ring
private theorem integral_scale {v : ℝ → ℝ} {L : ℝ} (hL : 0 < L) :
    ∫ u in (-(L/2))..(L/2),v (u / L) = L*∫ s in (-(1:ℝ)/2)..(1/2),v s := by
  rw [intervalIntegral.integral_comp_div (f := v) hL.ne',smul_eq_mul,
    show -(L/2) / L = -(1:ℝ)/2 by field_simp; try ring,
    show L/2 / L = (1:ℝ)/2 by rw [div_div]; rw [div_eq_div_iff (by positivity) (by norm_num)]; ring]
theorem bD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1) (hw : 1≤ w)
    (hwL : 8*w≤ L) :
    |L⁻¹*(∫ u,phiD ϱ lam L w u ^ 4) - bStar lam| ≤ 4*w / L := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  have hsub : bStar lam = L⁻¹*∫ u in Set.Icc (-(L/2)) (L/2),vStar lam (u / L) ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(L/2)≤ L/2),
      integral_scale (v := fun s => vStar lam s ^ 2) hL]
    unfold bStar
    field_simp
  have hwin : ∫ u,phiD ϱ lam L w u ^ 4
      = ∫ u,vStar lam (u / L) ^ 2*Taper.phi ϱ L w u ^ 4 := by
    have e : (fun u => phiD ϱ lam L w u ^ 4)
        = fun u => vStar lam (u / L) ^ 2*Taper.phi ϱ L w u ^ 4 := by
      have h2 := phiD_sq_eq hϱ h0 h1 hw0 hwL'
      funext u
      have := congrFun h2 u
      calc phiD ϱ lam L w u ^ 4 = (phiD ϱ lam L w u ^ 2) ^ 2 := by ring
        _ = (vStar lam (u / L)*Taper.phi ϱ L w u ^ 2) ^ 2 := by rw [this]
        _ = vStar lam (u / L) ^ 2*Taper.phi ϱ L w u ^ 4 := by ring
    rw [e]
  rw [hwin,hsub]
  have hcore := edge_estimate (h := fun u => vStar lam (u / L) ^ 2)
    (p := fun u => Taper.phi ϱ L w u ^ 4) hL hw0 hwL'
    (fun u => by
      rw [abs_pow]
      calc |vStar lam (u / L)| ^ 2≤1 ^ 2 := by
            apply pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            unfold vStar
            exact Real.abs_cos_le_one _
        _ = 1 := one_pow 2)
    (fun u => by positivity)
    (fun u => by
      calc Taper.phi ϱ L w u ^ 4≤1 ^ 4 :=
            pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) 4
        _ = 1 := one_pow 4)
    (fun u hu => by
      show Taper.phi ϱ L w u ^ 4 = 1
      rw [Taper.phi_eq_one hϱ hw0 hu,one_pow])
    (fun u hu => by
      show Taper.phi ϱ L w u ^ 4 = 0
      rw [Taper.phi_eq_zero hϱ hw0 hu,zero_pow (by norm_num : (4:ℕ) ≠ 0)])
    ((Taper.phi_continuous hϱ hw0 hwL').pow 4)
    (by
      unfold vStar
      fun_prop)
  have e : L⁻¹*(∫ u,vStar lam (u / L) ^ 2*Taper.phi ϱ L w u ^ 4)
      - L⁻¹*∫ u in Set.Icc (-(L/2)) (L/2),vStar lam (u / L) ^ 2
      = L⁻¹*((∫ u,vStar lam (u / L) ^ 2*Taper.phi ϱ L w u ^ 4)
        - ∫ u in Set.Icc (-(L/2)) (L/2),vStar lam (u / L) ^ 2) := by ring
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < L⁻¹)]
  calc L⁻¹*|(∫ u,vStar lam (u / L) ^ 2*Taper.phi ϱ L w u ^ 4)
      - ∫ u in Set.Icc (-(L/2)) (L/2),vStar lam (u / L) ^ 2|
      ≤ L⁻¹*(2*w) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _≤4*w / L := by
        rw [div_eq_mul_inv]
        nlinarith [hw0.le,inv_pos.mpr hL]
section JMoment
end JMoment
section AutocorrC1
open scoped Convolution
variable {h : ℝ → ℝ}
end AutocorrC1
end ThmD
end Zeta23
end
end

-- Zeta23.ThmE.Hypotheses
section
open scoped BigOperators ArithmeticFunction ComplexConjugate
open Complex MeasureTheory Set
noncomputable section
namespace Zeta23
namespace ThmE
def ell1q (q : ℕ) (T : ℝ) : ℝ := Real.log (q*T / (2*Real.pi))+2*Real.log 2 - 1
def muq (κ : ℕ) (q : ℕ) (τ : ℝ) : ℝ :=
  (1 / (2*Real.pi)) *
    (Real.log (q / Real.pi)+(Complex.digamma (1 / 4+(κ : ℂ) / 2+Complex.I*τ / 2)).re)
def PXc (c : ℕ → ℂ) (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi)*(∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
    ((Λ n : ℝ) : ℂ)*c n*(n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I*τ)).re
def nuXc (κ q : ℕ) (c : ℕ → ℂ) (X : ℝ) (τ : ℝ) : ℝ := muq κ q τ+PXc c X τ
structure CoeffOK (q : ℕ) (c : ℕ → ℂ) : Prop where
  norm_le : ∀ n,‖c n‖ ≤ 1
  vanish : ∀ n,¬ Nat.Coprime n q → c n = 0
structure CoeffUnimodular (q : ℕ) (c : ℕ → ℂ) : Prop extends CoeffOK q c where
  norm_eq : ∀ n,0 < n → Nat.Coprime n q → ‖c n‖ = 1
structure GammaFactsChi (κ q : ℕ) : Prop where
  even : ∀ τ : ℝ,muq κ q (-τ) = muq κ q τ
  smooth : ContDiff ℝ ⊤ (muq κ q)
  monotoneOn : MonotoneOn (muq κ q) (Ici 0)
  mu_zero_le : ∀ τ : ℝ,muq κ q 0≤ muq κ q τ
  neg_one_lt_mu_zero : -1 < muq κ q 0
  stirling : ∃ C : ℝ,∀ τ : ℝ,1≤|τ| →
    |muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ,∀ τ : ℝ,1≤|τ| → |deriv (muq κ q) τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ,∀ T : ℝ,T₀≤ T →
    |(∫ τ in T..(2*T),muq κ q τ) - T*ell1q q T / (2*Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ,∀ T : ℝ,T₀≤ T →
    |(∫ τ in T..(2*T),muq κ q τ ^ 2) - T*ell1q q T ^ 2 / (4*Real.pi ^ 2)|
      ≤ C*(T*ell1q q T ^ 2 / (4*Real.pi ^ 2)) / l T ^ 2
section PXcUnfold
lemma natCast_cpow_neg_half_sub_I_mul {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    (n : ℂ) ^ (-(1/2 : ℂ) - Complex.I*τ)
      = (((n : ℝ) ^ (-(1/2 : ℝ)) : ℝ) : ℂ)*Complex.exp (-(Complex.I*(τ*Real.log n))) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [show ((n : ℂ)) = (((n : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [hlog,show ((Real.log n : ℝ) : ℂ)*(-(1/2 : ℂ) - Complex.I*τ)
      = ((-(Real.log n) / 2 : ℝ) : ℂ) + -(Complex.I*(τ*Real.log n)) by push_cast; ring,
    Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_exp]
  norm_cast
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
  ring_nf
lemma exp_neg_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-(Complex.I*(θ : ℂ)))
      = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ)*Complex.I := by
  rw [show -(Complex.I*(θ : ℂ)) = ((-θ : ℝ) : ℂ)*Complex.I by push_cast; ring,
    Complex.exp_mul_I,show ((-θ : ℝ) : ℂ) = -((θ : ℝ) : ℂ) by push_cast; ring,
    Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin]
  ring
lemma PXc_eq_sum_cos_sin (c : ℕ → ℂ) (X τ : ℝ) :
    PXc c X τ = -(1 / Real.pi)*∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ)) *
        ((c n).re*Real.cos (τ*Real.log n)+(c n).im*Real.sin (τ*Real.log n)) := by
  unfold PXc
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
  rw [natCast_cpow_neg_half_sub_I_mul hn0,
    show -(Complex.I*((τ : ℂ)*((Real.log n : ℝ) : ℂ)))
      = -(Complex.I*((τ*Real.log n : ℝ) : ℂ)) by push_cast; ring,
    exp_neg_I_mul_ofReal]
  have e1 : ((Λ n : ℝ) : ℂ)*c n*((((n : ℝ) ^ (-(1/2 : ℝ)) : ℝ) : ℂ)
      * (((Real.cos (τ*Real.log n) : ℝ) : ℂ) - ((Real.sin (τ*Real.log n) : ℝ) : ℂ)*Complex.I))
      = ((((Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ)) : ℝ)) : ℂ)
        * (c n*(((Real.cos (τ*Real.log n) : ℝ) : ℂ)
            - ((Real.sin (τ*Real.log n) : ℝ) : ℂ)*Complex.I)) := by
    push_cast
    ring
  rw [e1,Complex.re_ofReal_mul]
  have hw : (c n*(((Real.cos (τ*Real.log n) : ℝ) : ℂ)
      - ((Real.sin (τ*Real.log n) : ℝ) : ℂ)*Complex.I)).re
      = (c n).re*Real.cos (τ*Real.log n)+(c n).im*Real.sin (τ*Real.log n) := by
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  rw [hw]
end PXcUnfold
end ThmE
end Zeta23
end
end

-- Zeta23.ThmE.TracesHypChi
section
open Real Filter
noncomputable section
namespace Zeta23
namespace ThmE
variable (P : Params) (κ q : ℕ) (c : ℕ → ℂ)
def GentryChi (T : ℝ) (k l : ℤ) : ℝ :=
  ∫ τ : ℝ,P.phiHatR T (τ - P.tau T k)*P.phiHatR T (τ - P.tau T l)*nuXc κ q c (P.X T) τ
def trGtildeChi (T : ℝ) : ℝ := (P.L T)⁻¹*∑ k : Fin (P.d T),GentryChi P κ q c T k k
def trGtildeSqChi (T : ℝ) : ℝ :=
  (P.L T)⁻¹ ^ 2*∑ k : Fin (P.d T),∑ l : Fin (P.d T),GentryChi P κ q c T k l ^ 2
end ThmE
end Zeta23
end
end

-- Zeta23.Chebyshev
section
namespace Zeta23
namespace Cheb
open Real Finset Chebyshev
open ArithmeticFunction hiding log
section Cheb2
theorem chebyshevMertens : ChebyshevMertens where
  cheb1a := ⟨Real.log 4+4,fun x hx => sum_vonMangoldt_le (by linarith)⟩
  cheb1b := sum_vonMangoldt_div_sqrt_le_three
  cheb1c := ⟨4*Real.log 4+40,fun x hx => sum_vonMangoldt_div_sqrt_mul_log_le hx⟩
  cheb1d := ⟨Real.log 4+4,fun x hx => sum_vonMangoldt_sq_le (by linarith)⟩
  cheb2a := by
    obtain ⟨C,_,h⟩ := sum_vonMangoldt_sq_div_eq
    exact ⟨C,fun x hx => h x hx⟩
  cheb2b := by
    obtain ⟨C,_,h⟩ := sum_vonMangoldt_sq_div_mul_log_sub_eq
    exact ⟨C,fun x hx => h x hx⟩
end Cheb2
end Cheb
end Zeta23
end

-- Zeta23.PiFacts
section
namespace Zeta23
open Real
theorem PiX_abs_le {X : ℝ} (hX : 1≤ X) (τ : ℝ) :
    |PiX X τ| ≤ 3*Real.sqrt X / (1+|τ|) := by
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hπ0 : (0 : ℝ) < Real.pi := by linarith
  have hu : (0 : ℝ) < 1+|τ| := by positivity
  have hu1 : (1 : ℝ)≤1+|τ| := by
    have := abs_nonneg τ
    linarith
  have hv : (0 : ℝ) < 1 / 4+τ ^ 2 := by positivity
  have hq : (1+|τ|) ^ 2≤5*(1 / 4+τ ^ 2) := by
    nlinarith [sq_nonneg (2*|τ| - 1 / 2),sq_abs τ,abs_nonneg τ]
  have hsX : (1 : ℝ)≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hX
  have hsX0 : (0 : ℝ) < Real.sqrt X := by linarith
  have hsqrt5 : Real.sqrt 5≤9 / 4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ)≤9 / 4)]
    norm_num
  have hsqrt5nn : (0 : ℝ)≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  set s : ℂ := 1 / 2+Complex.I*(τ : ℂ) with hs
  have hsre : s.re = 1 / 2 := by simp [hs]
  have hsim : s.im = τ := by simp [hs]
  have hnormsq : ‖s‖ ^ 2 = 1 / 4+τ ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hsre,hsim]
    ring
  have hspos : (0 : ℝ) < ‖s‖ := by
    nlinarith [norm_nonneg s,hnormsq,hv]
  have hW : ‖(X : ℂ) ^ s - 1‖ ≤ 2*Real.sqrt X := by
    have hcpow : ‖(X : ℂ) ^ s‖ = Real.sqrt X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0,hsre,Real.sqrt_eq_rpow]
    calc ‖(X : ℂ) ^ s - 1‖ ≤ ‖(X : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.sqrt X+1 := by rw [hcpow,norm_one]
      _≤2*Real.sqrt X := by linarith
  have husqrt : 1+|τ| ≤ Real.sqrt 5*‖s‖ := by
    have hsq : (1+|τ|) ^ 2≤(Real.sqrt 5*‖s‖) ^ 2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤5),hnormsq]
      exact hq
    nlinarith [hsq,hu.le,mul_nonneg hsqrt5nn hspos.le]
  have hPiX : PiX X τ = 1 / (2*Real.pi*(1 / 4+τ ^ 2))
      + (1 / Real.pi)*(((X : ℂ) ^ s - 1) / s).re := by
    simp only [PiX,hs]
  have hAu : |1 / (2*Real.pi*(1 / 4+τ ^ 2))| * (1+|τ|)≤5 / (2*Real.pi) := by
    rw [abs_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hu5v : 1+|τ| ≤ 5*(1 / 4+τ ^ 2) := by nlinarith [hq,hu1]
    nlinarith [mul_nonneg hπ0.le (sub_nonneg.mpr hu5v)]
  have hBu : |(1 / Real.pi)*(((X : ℂ) ^ s - 1) / s).re| * (1+|τ|)
      ≤ 2*Real.sqrt 5*Real.sqrt X / Real.pi := by
    have hrew : |(((X : ℂ) ^ s - 1) / s).re| ≤ ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := by
      calc |(((X : ℂ) ^ s - 1) / s).re| ≤ ‖((X : ℂ) ^ s - 1) / s‖ :=
            Complex.abs_re_le_norm _
        _ = ‖(X : ℂ) ^ s - 1‖ / ‖s‖ := norm_div _ _
    have hcore : |(((X : ℂ) ^ s - 1) / s).re| * (1+|τ|)
        ≤ 2*Real.sqrt X*Real.sqrt 5 := by
      calc |(((X : ℂ) ^ s - 1) / s).re| * (1+|τ|)
          ≤ (‖(X : ℂ) ^ s - 1‖ / ‖s‖)*(1+|τ|) :=
            mul_le_mul_of_nonneg_right hrew hu.le
        _≤(‖(X : ℂ) ^ s - 1‖ / ‖s‖)*(Real.sqrt 5*‖s‖) := by
            have hfrac : (0 : ℝ)≤‖(X : ℂ) ^ s - 1‖ / ‖s‖ := by positivity
            exact mul_le_mul_of_nonneg_left husqrt hfrac
        _ = ‖(X : ℂ) ^ s - 1‖ * Real.sqrt 5 := by
            field_simp
        _≤(2*Real.sqrt X)*Real.sqrt 5 :=
            mul_le_mul_of_nonneg_right hW hsqrt5nn
        _ = 2*Real.sqrt X*Real.sqrt 5 := by ring
    rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ)≤1 / Real.pi),mul_assoc]
    calc 1 / Real.pi*(|(((X : ℂ) ^ s - 1) / s).re| * (1+|τ|))
        ≤ 1 / Real.pi*(2*Real.sqrt X*Real.sqrt 5) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = 2*Real.sqrt 5*Real.sqrt X / Real.pi := by ring
  have hconst : 5 / (2*Real.pi)+2*Real.sqrt 5*Real.sqrt X / Real.pi
      ≤ 3*Real.sqrt X := by
    have hinv : Real.pi*Real.pi⁻¹ = 1 := mul_inv_cancel₀ hπ0.ne'
    have hinvpos : (0 : ℝ) < Real.pi⁻¹ := by positivity
    have hinv3 : Real.pi⁻¹≤1 / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      nlinarith [hinv,hπ]
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have e2 : (2*Real.pi)⁻¹ = 2⁻¹*Real.pi⁻¹ := by
      rw [mul_inv]
    rw [e2]
    nlinarith [hsqrt5,hsX,hinv3,hinvpos,hsX0,
      mul_nonneg hinvpos.le hsX0.le,mul_le_mul_of_nonneg_right hinv3 hsX0.le]
  rw [le_div_iff₀ hu,hPiX]
  calc |1 / (2*Real.pi*(1 / 4+τ ^ 2))
        + 1 / Real.pi*(((X : ℂ) ^ s - 1) / s).re| * (1+|τ|)
      ≤ (|1 / (2*Real.pi*(1 / 4+τ ^ 2))|
        + |1 / Real.pi*(((X : ℂ) ^ s - 1) / s).re|)*(1+|τ|) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hu.le
    _ = |1 / (2*Real.pi*(1 / 4+τ ^ 2))| * (1+|τ|)
        + |1 / Real.pi*(((X : ℂ) ^ s - 1) / s).re| * (1+|τ|) := by ring
    _≤5 / (2*Real.pi)+2*Real.sqrt 5*Real.sqrt X / Real.pi := add_le_add hAu hBu
    _≤3*Real.sqrt X := hconst
theorem PiX_bound :
    ∃ X₀ : ℝ,1≤ X₀ ∧ ∀ X : ℝ,X₀≤ X → ∀ τ : ℝ,|PiX X τ| ≤ 3*Real.sqrt X / (1+|τ|) :=
  ⟨1,le_rfl,fun _ hX τ => PiX_abs_le hX τ⟩
theorem PiX_continuous {X : ℝ} (hX : 0 < X) : Continuous (PiX X) := by
  have hXc0 : (X : ℂ) ≠ 0 := by
    exact_mod_cast hX.ne'
  have hscont : Continuous fun τ : ℝ => (1 / 2+Complex.I*(τ : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hsne : ∀ τ : ℝ,(1 / 2+Complex.I*(τ : ℂ)) ≠ 0 := by
    intro τ h
    have hre := congrArg Complex.re h
    simp at hre
  unfold PiX
  simp only []
  refine Continuous.add ?_ ?_
  · refine Continuous.div continuous_const ?_ fun τ => ?_
    · exact continuous_const.mul (continuous_const.add (continuous_pow 2))
    · positivity
  · refine continuous_const.mul (Complex.continuous_re.comp ?_)
    refine Continuous.div ?_ hscont hsne
    exact (hscont.const_cpow (Or.inl hXc0)).sub continuous_const
section NuBound
end NuBound
end Zeta23
end


section
open Real MeasureTheory Filter Topology Set
open scoped BigOperators ArithmeticFunction
noncomputable section
namespace Zeta23
namespace PrimeSide
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma two_sin_mul_sum_cos (α θ : ℝ) (d : ℕ) :
    2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range d, Real.cos (α + k * θ)
      = Real.sin (α + d * θ - θ / 2) - Real.sin (α - θ / 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Real.two_mul_sin_mul_cos]
    have h1 : Real.sin (θ / 2 - (α + d * θ)) = -Real.sin (α + d * θ - θ / 2) := by
      rw [← Real.sin_neg]; congr 1; ring
    have h2 : Real.sin (θ / 2 + (α + d * θ)) = Real.sin (α + ((d:ℕ):ℝ) * θ + θ - θ / 2) := by
      congr 1; ring
    rw [h1, h2]; push_cast; ring_nf
lemma abs_sin_mul_abs_sum_cos_le (α θ : ℝ) (d : ℕ) :
    |Real.sin (θ / 2)| * |∑ k ∈ Finset.range d, Real.cos (α + k * θ)| ≤ 1 := by
  have h := two_sin_mul_sum_cos α θ d
  have h2 : |2 * Real.sin (θ / 2) * ∑ k ∈ Finset.range d, Real.cos (α + k * θ)| ≤ 2 := by
    rw [h]
    refine (abs_sub _ _).trans ?_
    linarith [Real.abs_sin_le_one (α + d * θ - θ / 2), Real.abs_sin_le_one (α - θ / 2)]
  rw [mul_assoc, abs_mul, abs_mul, abs_two] at h2
  linarith
lemma Aphi_mul_sum_cos_le (hF : LocalHypsCore cϱ p F) {y : ℝ} (hy : Real.log 2 ≤ y) :
    |F.Aphi y * ∑ k ∈ Finset.range p.d, Real.cos (p.tau k * y)| ≤ p.L ^ 2 / (2 * Real.log 2) := by
  have hL := hF.L_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ); linarith
  have hA0 := hF.Aphi_nonneg y
  have hRHS : 0 ≤ p.L ^ 2 / (2 * Real.log 2) := by positivity
  have hyabs : |y| = y := abs_of_nonneg (hlog2.le.trans hy)
  rcases le_or_gt p.L y with hyL | hyL
  ·
    have : F.Aphi y = 0 := le_antisymm ((hF.Aphi_le y).trans (by simp [hyabs, hyL])) hA0
    simp [this, hRHS]
  ·
    set m := min y (p.L - y) with hm
    have hy0 : 0 < y := hlog2.trans_le hy
    have hm0 : 0 < m := lt_min hy0 (by linarith)
    have hsum : ∑ k ∈ Finset.range p.d, Real.cos (p.tau k * y)
        = ∑ k ∈ Finset.range p.d, Real.cos (p.T * y + k * (p.h * y)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Setting.tau]; push_cast; ring_nf
    have hθ : p.h * y / 2 = π * y / p.L := by simp only [Setting.h]; field_simp
    have hdir := abs_sin_mul_abs_sum_cos_le (p.T * y) (p.h * y) p.d
    rw [← hsum, hθ] at hdir
    have hsin : 2 * m / p.L ≤ Real.sin (π * y / p.L) := two_min_div_le_sin hL hy0.le hyL.le
    have hsin0 : 0 < 2 * m / p.L := by positivity
    rw [abs_of_pos (hsin0.trans_le hsin)] at hdir
    set S := |∑ k ∈ Finset.range p.d, Real.cos (p.tau k * y)| with hS
    have hS0 : 0 ≤ S := abs_nonneg _
    have hS1 : 2 * m / p.L * S ≤ 1 := (mul_le_mul_of_nonneg_right hsin hS0).trans hdir
    have hS2 : 2 * m * S ≤ p.L := by
      have := mul_le_mul_of_nonneg_left hS1 hL.le
      rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hL.ne'] at this; linarith
    have hA1 : F.Aphi y ≤ p.L - y := (hF.Aphi_le y).trans (by simp [hyabs, hyL.le])
    have key : (p.L - y) * Real.log 2 ≤ p.L * m := by
      rcases le_total y (p.L - y) with h | h
      · rw [hm, min_eq_left h]; nlinarith
      · rw [hm, min_eq_right h]; nlinarith
    rw [abs_mul, abs_of_nonneg hA0]
    rw [le_div_iff₀ (by positivity)]
    calc F.Aphi y * S * (2 * Real.log 2) ≤ (p.L - y) * S * (2 * Real.log 2) := by gcongr
      _ = ((p.L - y) * Real.log 2) * (2 * S) := by ring
      _ ≤ (p.L * m) * (2 * S) := by gcongr
      _ = p.L * (2 * m * S) := by ring
      _ ≤ p.L * p.L := by gcongr
      _ = p.L ^ 2 := (sq _).symm
lemma mu_linear_bound (hΓ : Zeta23.GammaFacts) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ, |Zeta23.mu τ| ≤ M + |τ| := by
  obtain ⟨C, hC⟩ := hΓ.stirling
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΓ.smooth.continuous.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  refine ⟨max M₁ (1 + |C|), le_max_of_le_right (by positivity), fun τ => ?_⟩
  rcases le_or_gt 1 |τ| with h1 | h1
  ·
    have hst := hC τ h1
    have hx : 0 < |τ| / (2 * π) := by positivity
    have hlog : |Real.log (|τ| / (2 * π))| ≤ |τ| / (2 * π) + 2 * π := by
      rw [abs_le]; constructor
      · have := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
        rw [Real.log_inv] at this
        have : (|τ| / (2 * π))⁻¹ ≤ 2 * π := by
          rw [inv_div, div_le_iff₀ (by linarith : (0:ℝ) < |τ|)]; nlinarith [Real.pi_pos]
        linarith
      · linarith [Real.log_le_sub_one_of_pos hx, Real.pi_pos]
    have hCτ : C / τ ^ 2 ≤ |C| := by
      calc C / τ ^ 2 ≤ |C| / τ ^ 2 := by gcongr; exact le_abs_self _
        _ ≤ |C| / 1 := by
            apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos; nlinarith [sq_abs τ]
        _ = |C| := div_one _
    have h2 : |1 / (2 * π) * Real.log (|τ| / (2 * π))| ≤ 1 + |τ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]
      calc 1 / (2 * π) * |Real.log (|τ| / (2 * π))| ≤ 1 / (2 * π) * (|τ| / (2 * π) + 2 * π) := by
            gcongr
        _ = |τ| / (2 * π) ^ 2 + 1 := by field_simp
        _ ≤ |τ| / 1 + 1 := by
            gcongr; nlinarith [Real.pi_gt_three]
        _ = 1 + |τ| := by ring
    calc |Zeta23.mu τ| = |(Zeta23.mu τ - 1 / (2 * π) * Real.log (|τ| / (2 * π)))
          + 1 / (2 * π) * Real.log (|τ| / (2 * π))| := by ring_nf
      _ ≤ |Zeta23.mu τ - 1 / (2 * π) * Real.log (|τ| / (2 * π))|
          + |1 / (2 * π) * Real.log (|τ| / (2 * π))| := abs_add_le _ _
      _ ≤ |C| + (1 + |τ|) := add_le_add (hst.trans hCτ) h2
      _ ≤ max M₁ (1 + |C|) + |τ| := by linarith [le_max_right M₁ (1 + |C|)]
  · have := hM₁ τ ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩
    simp only [Real.norm_eq_abs] at this
    linarith [le_max_left M₁ (1 + |C|), abs_nonneg τ]
lemma mu_increment_bound (hΓ : Zeta23.GammaFacts) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ,
      |Zeta23.mu (t + r) - Zeta23.mu t| ≤ (K * |r| + 10 * r ^ 2) / t := by
  obtain ⟨C₁, hC₁⟩ := hΓ.deriv_bound
  obtain ⟨M, hM0, hM⟩ := mu_linear_bound hΓ
  refine ⟨max (2 * |C₁|) (4 * M), le_max_of_le_right (by positivity), fun t ht r => ?_⟩
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ ht0]
  rcases le_or_gt |r| (t / 2) with hr | hr
  ·
    have hmvt : ‖Zeta23.mu (t + r) - Zeta23.mu t‖ ≤ (2 * |C₁| / t) * ‖(t + r) - t‖ := by
      apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (t / 2) (3 * t / 2))
      · intro x _; exact hΓ.smooth.contDiffAt.differentiableAt (by simp)
      · intro x hx
        have hx1 : 1 ≤ |x| := by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
        calc ‖deriv Zeta23.mu x‖ = |deriv Zeta23.mu x| := Real.norm_eq_abs _
          _ ≤ C₁ / |x| := hC₁ x hx1
          _ ≤ |C₁| / |x| := by gcongr; exact le_abs_self _
          _ ≤ |C₁| / (t / 2) := by
              apply div_le_div_of_nonneg_left (abs_nonneg _) (by linarith)
              rw [abs_of_pos (by linarith [hx.1])]; exact hx.1
          _ = 2 * |C₁| / t := by field_simp
      · exact convex_Icc _ _
      · constructor <;> linarith
      · constructor <;> linarith [le_abs_self r, neg_abs_le r]
    simp only [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
    calc |Zeta23.mu (t + r) - Zeta23.mu t| * t ≤ (2 * |C₁| / t * |r|) * t := by gcongr
      _ = 2 * |C₁| * |r| := by field_simp
      _ ≤ max (2 * |C₁|) (4 * M) * |r| + 10 * r ^ 2 := by
          nlinarith [le_max_left (2 * |C₁|) (4 * M), abs_nonneg r, sq_nonneg r]
  ·
    have h1 : |Zeta23.mu (t + r) - Zeta23.mu t| ≤ 2 * M + 5 * |r| := by
      calc |Zeta23.mu (t + r) - Zeta23.mu t| ≤ |Zeta23.mu (t + r)| + |Zeta23.mu t| := abs_sub _ _
        _ ≤ (M + |t + r|) + (M + |t|) := add_le_add (hM _) (hM _)
        _ ≤ (M + (|t| + |r|)) + (M + |t|) := by linarith [abs_add_le t r]
        _ = 2 * M + 2 * |t| + |r| := by ring
        _ ≤ 2 * M + 5 * |r| := by rw [abs_of_pos ht0]; linarith
    calc |Zeta23.mu (t + r) - Zeta23.mu t| * t ≤ (2 * M + 5 * |r|) * t := by gcongr
      _ ≤ (2 * M + 5 * |r|) * (2 * |r|) := by gcongr; linarith
      _ = 4 * M * |r| + 10 * |r| ^ 2 := by ring
      _ = 4 * M * |r| + 10 * r ^ 2 := by rw [sq_abs]
      _ ≤ max (2 * |C₁|) (4 * M) * |r| + 10 * r ^ 2 := by
          nlinarith [le_max_right (2 * |C₁|) (4 * M), abs_nonneg r]
lemma PiX_shift_bound (hF : LocalHypsCore cϱ p F) {t : ℝ} (ht : 2 ≤ t) (r : ℝ) :
    |Zeta23.PiX p.X (t + r)| ≤ 6 * Real.sqrt p.X / t + 12 * Real.sqrt p.X * r ^ 2 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hsX : 0 ≤ Real.sqrt p.X := Real.sqrt_nonneg _
  have hb := hF.PiX_bound (t + r)
  have hA : 0 ≤ 6 * Real.sqrt p.X / t := by positivity
  have hB : 0 ≤ 12 * Real.sqrt p.X * r ^ 2 / t ^ 2 := by positivity
  rcases le_or_gt |r| (t / 2) with hr | hr
  · refine hb.trans ((le_of_le_of_eq ?_ rfl).trans (le_add_of_nonneg_right hB))
    have : t / 2 ≤ 1 + |t + r| := by
      have : t - |r| ≤ |t + r| := by
        have := abs_sub_abs_le_abs_sub t (-r)
        rw [abs_neg, sub_neg_eq_add, abs_of_pos ht0] at this; linarith
      linarith
    calc 3 * Real.sqrt p.X / (1 + |t + r|) ≤ 3 * Real.sqrt p.X / (t / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) this
      _ = 6 * Real.sqrt p.X / t := by field_simp; ring
  · refine hb.trans (le_trans ?_ (le_add_of_nonneg_left hA))
    have h1 : 3 * Real.sqrt p.X / (1 + |t + r|) ≤ 3 * Real.sqrt p.X :=
      div_le_self (by positivity) (by linarith [abs_nonneg (t + r)])
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have : t ^ 2 ≤ 4 * r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
    nlinarith
lemma integral_phiHat_sq_mul_sin (hF : LocalHypsCore cϱ p F) (y : ℝ) :
    ∫ r, F.phiHat r ^ 2 * Real.sin (r * y) = 0 := by
  have h := integral_neg_eq_self (fun r => F.phiHat r ^ 2 * Real.sin (r * y)) volume
  simp only [hF.phiHat_even, neg_mul, Real.sin_neg, mul_neg, integral_neg] at h
  linarith
lemma integral_phiHat_sq_mul_cos_shift (hF : LocalHypsCore cϱ p F) (t y : ℝ) :
    ∫ r, F.phiHat r ^ 2 * Real.cos ((t + r) * y) = 2 * π * F.Aphi y * Real.cos (t * y) := by
  have h1 : ∀ r, F.phiHat r ^ 2 * Real.cos ((t + r) * y)
      = Real.cos (t * y) * (F.phiHat r ^ 2 * Real.cos (r * y))
        - Real.sin (t * y) * (F.phiHat r ^ 2 * Real.sin (r * y)) := by
    intro r; rw [add_mul, Real.cos_add]; ring
  simp_rw [h1]
  rw [integral_sub, integral_const_mul, integral_const_mul, hF.phiHat_sq_fourier,
    integral_phiHat_sq_mul_sin hF]
  · ring
  · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop) (fun x => Real.abs_cos_le_one _)).const_mul _
  · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop) (fun x => Real.abs_sin_le_one _)).const_mul _
lemma P_part_eq (hF : LocalHypsCore cϱ p F) (t : ℝ) :
    ∫ r, F.phiHat r ^ 2 * Zeta23.PX p.X (t + r)
      = -2 * ∑ n ∈ primeRange p.X, acoef n * F.Aphi (ycoef n) * Real.cos (t * ycoef n) := by
  have h1 : (fun r => F.phiHat r ^ 2 * Zeta23.PX p.X (t + r))
      = fun r => ∑ n ∈ primeRange p.X,
          (-(1 / Real.pi) * acoef n) * (F.phiHat r ^ 2 * Real.cos ((t + r) * ycoef n)) := by
    funext r
    rw [PX_eq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h1, integral_finsetSum _ (fun n _ =>
    ((hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop) (fun x => Real.abs_cos_le_one _)).const_mul _))]
  simp_rw [integral_const_mul, integral_phiHat_sq_mul_cos_shift hF]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  field_simp
lemma mu_part_bound (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p F) {K : ℝ}
    (hK : ∀ t : ℝ, 2 ≤ t → ∀ r : ℝ, |Zeta23.mu (t + r) - Zeta23.mu t| ≤ (K * |r| + 10 * r ^ 2) / t)
    {t : ℝ} (ht : 2 ≤ t) :
    |(∫ r, F.phiHat r ^ 2 * Zeta23.mu (t + r)) - 2 * π * F.a * p.L * Zeta23.mu t|
      ≤ (K * (∫ r, F.phiHat r ^ 2 * |r|) + 10 * (∫ r, F.phiHat r ^ 2 * r ^ 2)) / t := by
  have ht0 : 0 < t := by linarith
  obtain ⟨M, hM0, hM⟩ := mu_linear_bound hΓ
  have hmeas : AEStronglyMeasurable (fun r => F.phiHat r ^ 2 * Zeta23.mu (t + r)) volume := by
    have hc : Continuous fun r => F.phiHat r ^ 2 * Zeta23.mu (t + r) := by
      have := hΓ.smooth.continuous; have := hF.phiHat_cont; fun_prop
    exact hc.aestronglyMeasurable
  have hint : Integrable (fun r => F.phiHat r ^ 2 * Zeta23.mu (t + r)) := by
    refine Integrable.mono'
      ((hF.phiHat_sq_integrable.const_mul (M + t)).add hF.phiHat_sq_mul_abs_integrable) hmeas ?_
    refine Filter.Eventually.of_forall fun r => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have htr : |t + r| ≤ t + |r| := by
      calc |t + r| ≤ |t| + |r| := abs_add_le _ _
        _ = t + |r| := by rw [abs_of_pos ht0]
    calc F.phiHat r ^ 2 * |Zeta23.mu (t + r)| ≤ F.phiHat r ^ 2 * (M + |t + r|) := by
          gcongr; exact hM _
      _ ≤ F.phiHat r ^ 2 * (M + (t + |r|)) := by gcongr
      _ = (M + t) * F.phiHat r ^ 2 + F.phiHat r ^ 2 * |r| := by ring
  have hconst : 2 * π * F.a * p.L * Zeta23.mu t = ∫ r, F.phiHat r ^ 2 * Zeta23.mu t := by
    rw [integral_mul_const, hF.phiHat_sq_integral]
  rw [hconst, ← integral_sub hint (hF.phiHat_sq_integrable.mul_const _)]
  have hgi : Integrable (fun r => (K * (F.phiHat r ^ 2 * |r|) + 10 * (F.phiHat r ^ 2 * r ^ 2)) / t) :=
    ((hF.phiHat_sq_mul_abs_integrable.const_mul K).add
      (hF.phiHat_sq_mul_sq_integrable.const_mul 10)).div_const t
  rw [← Real.norm_eq_abs]
  calc ‖∫ r, F.phiHat r ^ 2 * Zeta23.mu (t + r) - F.phiHat r ^ 2 * Zeta23.mu t‖
      ≤ ∫ r, (K * (F.phiHat r ^ 2 * |r|) + 10 * (F.phiHat r ^ 2 * r ^ 2)) / t := by
        refine norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall fun r => ?_)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc F.phiHat r ^ 2 * |Zeta23.mu (t + r) - Zeta23.mu t|
            ≤ F.phiHat r ^ 2 * ((K * |r| + 10 * r ^ 2) / t) := by gcongr; exact hK t ht r
          _ = _ := by ring
    _ = (K * (∫ r, F.phiHat r ^ 2 * |r|) + 10 * (∫ r, F.phiHat r ^ 2 * r ^ 2)) / t := by
        rw [integral_div, integral_add (hF.phiHat_sq_mul_abs_integrable.const_mul K)
          (hF.phiHat_sq_mul_sq_integrable.const_mul 10), integral_const_mul, integral_const_mul]
lemma Pi_part_bound (hF : LocalHypsCore cϱ p F) {t : ℝ} (ht : 2 ≤ t) :
    |∫ r, F.phiHat r ^ 2 * Zeta23.PiX p.X (t + r)|
      ≤ (6 * Real.sqrt p.X / t) * (2 * π * F.a * p.L)
        + (12 * Real.sqrt p.X / t ^ 2) * ∫ r, F.phiHat r ^ 2 * r ^ 2 := by
  have hgi : Integrable (fun r => (6 * Real.sqrt p.X / t) * F.phiHat r ^ 2
      + (12 * Real.sqrt p.X / t ^ 2) * (F.phiHat r ^ 2 * r ^ 2)) :=
    (hF.phiHat_sq_integrable.const_mul _).add (hF.phiHat_sq_mul_sq_integrable.const_mul _)
  rw [← Real.norm_eq_abs]
  calc ‖∫ r, F.phiHat r ^ 2 * Zeta23.PiX p.X (t + r)‖
      ≤ ∫ r, (6 * Real.sqrt p.X / t) * F.phiHat r ^ 2
          + (12 * Real.sqrt p.X / t ^ 2) * (F.phiHat r ^ 2 * r ^ 2) := by
        refine norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall fun r => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc F.phiHat r ^ 2 * |Zeta23.PiX p.X (t + r)|
            ≤ F.phiHat r ^ 2 * (6 * Real.sqrt p.X / t + 12 * Real.sqrt p.X * r ^ 2 / t ^ 2) := by
              gcongr; exact PiX_shift_bound hF ht r
          _ = _ := by ring
    _ = _ := by
        rw [integral_add (hF.phiHat_sq_integrable.const_mul _)
          (hF.phiHat_sq_mul_sq_integrable.const_mul _), integral_const_mul, integral_const_mul,
          hF.phiHat_sq_integral]
lemma Pi_part_integrable (hF : LocalHypsCore cϱ p F) (t : ℝ) :
    Integrable (fun r => F.phiHat r ^ 2 * Zeta23.PiX p.X (t + r)) := by
  refine hF.phiHat_sq_mul_integrable_of_bdd (hF.PiX_cont.comp (continuous_const_add t))
    (c := 3 * Real.sqrt p.X) (fun x => (hF.PiX_bound _).trans ?_)
  exact div_le_self (by positivity) (by linarith [abs_nonneg (t + x)])
lemma P_part_integrable (hF : LocalHypsCore cϱ p F) (t : ℝ) :
    Integrable (fun r => F.phiHat r ^ 2 * Zeta23.PX p.X (t + r)) := by
  refine hF.phiHat_sq_mul_integrable_of_bdd ((PX_continuous p.X).comp (continuous_const_add t))
    (c := 1 / Real.pi * ∑ n ∈ primeRange p.X, acoef n) (fun x => ?_)
  simp only [PX_eq]
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have ha : 0 ≤ acoef n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg ha]
  calc acoef n * |Real.cos ((t + x) * ycoef n)| ≤ acoef n * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = acoef n := mul_one _
lemma mu_part_integrable (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p F) {t : ℝ} (ht0 : 0 < t) :
    Integrable (fun r => F.phiHat r ^ 2 * Zeta23.mu (t + r)) := by
  obtain ⟨M, hM0, hM⟩ := mu_linear_bound hΓ
  have hmeas : AEStronglyMeasurable (fun r => F.phiHat r ^ 2 * Zeta23.mu (t + r)) volume := by
    have hc : Continuous fun r => F.phiHat r ^ 2 * Zeta23.mu (t + r) := by
      have := hΓ.smooth.continuous; have := hF.phiHat_cont; fun_prop
    exact hc.aestronglyMeasurable
  refine Integrable.mono'
    ((hF.phiHat_sq_integrable.const_mul (M + t)).add hF.phiHat_sq_mul_abs_integrable) hmeas ?_
  refine Filter.Eventually.of_forall fun r => ?_
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have htr : |t + r| ≤ t + |r| := by
    calc |t + r| ≤ |t| + |r| := abs_add_le _ _
      _ = t + |r| := by rw [abs_of_pos ht0]
  calc F.phiHat r ^ 2 * |Zeta23.mu (t + r)| ≤ F.phiHat r ^ 2 * (M + |t + r|) := by
        gcongr; exact hM _
    _ ≤ F.phiHat r ^ 2 * (M + (t + |r|)) := by gcongr
    _ = (M + t) * F.phiHat r ^ 2 + F.phiHat r ^ 2 * |r| := by ring
lemma GentryA_diag_eq (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p F) (k : ℤ)
    (hk : 0 < p.tau k) :
    GentryA p F k k = (∫ r, F.phiHat r ^ 2 * Zeta23.mu (p.tau k + r))
      + (∫ r, F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r))
      + (∫ r, F.phiHat r ^ 2 * Zeta23.PX p.X (p.tau k + r)) := by
  unfold GentryA
  have htrans : (∫ τ, F.phiHat (τ - p.tau k) * F.phiHat (τ - p.tau k) * Zeta23.nuX p.X τ)
      = ∫ r, F.phiHat r ^ 2 * Zeta23.nuX p.X (p.tau k + r) := by
    rw [← integral_add_right_eq_self _ (p.tau k)]
    congr 1; funext r; simp only [add_sub_cancel_right]; ring_nf
  rw [htrans]
  have hν : ∀ r, F.phiHat r ^ 2 * Zeta23.nuX p.X (p.tau k + r)
      = (F.phiHat r ^ 2 * Zeta23.mu (p.tau k + r) + F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r))
        + F.phiHat r ^ 2 * Zeta23.PX p.X (p.tau k + r) := by
    intro r; simp only [Zeta23.nuX]; ring
  simp_rw [hν]
  have h12 : Integrable (fun r => F.phiHat r ^ 2 * Zeta23.mu (p.tau k + r)
      + F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r)) :=
    (mu_part_integrable hΓ hF hk).add (Pi_part_integrable hF _)
  rw [integral_add h12 (P_part_integrable hF _),
    integral_add (mu_part_integrable hΓ hF hk) (Pi_part_integrable hF _)]
lemma mu_nonneg_eventually (hΓ : Zeta23.GammaFacts) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ x, τ₀ ≤ x → 0 ≤ Zeta23.mu x := by
  obtain ⟨C, hC⟩ := hΓ.stirling
  refine ⟨2 * π * Real.exp (2 * π * |C|), by positivity, fun x hx => ?_⟩
  have h1 : (1:ℝ) ≤ Real.exp (2 * π * |C|) := Real.one_le_exp (by positivity)
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hx0 : 0 < x := by linarith
  have hst := hC x (by rwa [abs_of_pos hx0])
  rw [abs_of_pos hx0] at hst
  have hlog : 2 * π * |C| ≤ Real.log (x / (2 * π)) := by
    rw [← Real.log_exp (2 * π * |C|)]
    apply Real.log_le_log (Real.exp_pos _)
    rw [le_div_iff₀ (by positivity)]; linarith
  have hCx : C / x ^ 2 ≤ |C| := by
    calc C / x ^ 2 ≤ |C| / x ^ 2 := by gcongr; exact le_abs_self _
      _ ≤ |C| / 1 := by apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos; nlinarith
      _ = |C| := div_one _
  have h2 : |C| ≤ 1 / (2 * π) * Real.log (x / (2 * π)) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  linarith [(abs_le.1 hst).1]
lemma sum_P_part_bound (hF : LocalHypsCore cϱ p F) :
    |∑ k ∈ Finset.range p.d, ∫ r, F.phiHat r ^ 2 * Zeta23.PX p.X (p.tau k + r)|
      ≤ p.L ^ 2 / Real.log 2 * ∑ n ∈ primeRange p.X, acoef n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp_rw [P_part_eq hF]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rw [abs_mul, abs_neg, abs_two]
  have hterm : ∀ n ∈ primeRange p.X,
      |∑ k ∈ Finset.range p.d, acoef n * F.Aphi (ycoef n) * Real.cos (p.tau k * ycoef n)|
        ≤ acoef n * (p.L ^ 2 / (2 * Real.log 2)) := by
    intro n hn
    have ha : 0 ≤ acoef n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    have hfac : ∑ k ∈ Finset.range p.d, acoef n * F.Aphi (ycoef n) * Real.cos (p.tau k * ycoef n)
        = acoef n * (F.Aphi (ycoef n) * ∑ k ∈ Finset.range p.d, Real.cos (p.tau k * ycoef n)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfac, abs_mul, abs_of_nonneg ha]
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    ·
      have hn1 : n = 1 := by
        have := (Finset.mem_Ioc.1 hn).1; omega
      subst hn1
      simp [acoef, ArithmeticFunction.vonMangoldt_apply_one]
    · gcongr
      apply Aphi_mul_sum_cos_le hF
      exact Real.log_le_log two_pos (by exact_mod_cast hn2)
  calc 2 * |∑ n ∈ primeRange p.X, ∑ k ∈ Finset.range p.d,
          acoef n * F.Aphi (ycoef n) * Real.cos (p.tau k * ycoef n)|
      ≤ 2 * ∑ n ∈ primeRange p.X,
          |∑ k ∈ Finset.range p.d, acoef n * F.Aphi (ycoef n) * Real.cos (p.tau k * ycoef n)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * ∑ n ∈ primeRange p.X, acoef n * (p.L ^ 2 / (2 * Real.log 2)) := by
        gcongr with n hn
        exact hterm n hn
    _ = p.L ^ 2 / Real.log 2 * ∑ n ∈ primeRange p.X, acoef n := by
        rw [← Finset.sum_mul]; field_simp
end PrimeSide
end Zeta23
end
end


section
open Real MeasureTheory Filter Topology Set
noncomputable section
namespace Zeta23
namespace PrimeSide
lemma mu_abs_le_l (hΓ : Zeta23.GammaFacts) : ∃ T₀ : ℝ, ∀ p : Setting, T₀ ≤ p.T →
    ∀ τ ∈ Set.Icc p.T (2 * p.T), |Zeta23.mu τ| ≤ p.l := by
  obtain ⟨C, hC⟩ := hΓ.stirling
  refine ⟨2 * π * Real.exp (2 * |C| + 1), fun p hT τ hτ => ?_⟩
  have hl : 2 * |C| + 1 ≤ p.l := Setting.le_l_of_T hT
  have h2π : 2 * π ≤ p.T := Setting.twopi_le_T (by positivity) hT
  have hT1 : 1 ≤ p.T := by linarith [Real.pi_gt_three]
  have hτpos : 0 < τ := by linarith [hτ.1]
  have hτ1 : 1 ≤ |τ| := by rw [abs_of_pos hτpos]; linarith [hτ.1]
  have hst := hC τ hτ1
  rw [abs_of_pos hτpos] at hst
  have hCτ : C / τ ^ 2 ≤ |C| := by
    calc C / τ ^ 2 ≤ |C| / τ ^ 2 := by gcongr; exact le_abs_self _
      _ ≤ |C| / 1 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
          have : 1 ≤ τ := by linarith [hτ.1]
          nlinarith
      _ = |C| := div_one _
  have hlog : Real.log (τ / (2 * π)) ≤ p.l + Real.log 2 := by
    have : Real.log (τ / (2 * π)) ≤ Real.log (2 * p.T / (2 * π)) :=
      Real.log_le_log (by positivity) (by gcongr; exact hτ.2)
    refine this.trans (le_of_eq ?_)
    rw [show 2 * p.T / (2 * π) = 2 * (p.T / (2 * π)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    simp [Setting.l, Zeta23.l, add_comm]
  have hup : Zeta23.mu τ ≤ p.l := by
    have h1 : Zeta23.mu τ ≤ 1 / (2 * π) * Real.log (τ / (2 * π)) + |C| := by
      linarith [(abs_le.1 hst).2]
    have h2 : 1 / (2 * π) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num); linarith [Real.pi_gt_three]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ); linarith
    have h0 : 0 ≤ p.l + Real.log 2 := by
      linarith [abs_nonneg C, Real.log_nonneg (one_le_two : (1:ℝ) ≤ 2)]
    calc Zeta23.mu τ ≤ 1 / (2 * π) * (p.l + Real.log 2) + |C| := by
          have : 1 / (2 * π) * Real.log (τ / (2 * π)) ≤ 1 / (2 * π) * (p.l + Real.log 2) := by
            gcongr
          linarith
      _ ≤ 1 / 2 * (p.l + Real.log 2) + |C| := by gcongr
      _ ≤ p.l := by linarith
  have hlo : -p.l ≤ Zeta23.mu τ := by
    have := hΓ.mu_zero_le τ; have := hΓ.neg_one_lt_mu_zero
    linarith [abs_nonneg C]
  exact abs_le.2 ⟨hlo, hup⟩
end PrimeSide
end Zeta23
end
end

-- Zeta23.PrimeSideA
section
noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace PrimeSide
section Results
variable (cϱ lam : ℝ)
set_option maxHeartbeats 1000000 in
theorem prop_trace_mu (hΓ : Zeta23.GammaFacts) (hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |trGtA p F - F.a * p.L * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ| ≤ C * (p.L * Real.sqrt p.X)) := by
  obtain ⟨K, hK0, hK⟩ := mu_increment_bound hΓ
  obtain ⟨x₀, hx₀⟩ := hcheb.cheb1b
  obtain ⟨T₁, hT₁⟩ := mu_abs_le_l hΓ
  obtain ⟨τ₀, hτ₀0, hτ₀⟩ := mu_nonneg_eventually hΓ
  refine ⟨8 * K + 2 * |cϱ| * K + 44 * cϱ ^ 2 + 4 * π / lam + 245,
    max (max T₁ 4) (max (2 * π * Real.exp (|x₀| / lam)) (τ₀ + 1)), fun p F hplam hT hF => ?_⟩
  have hTa : max T₁ 4 ≤ p.T := (le_max_left _ _).trans hT
  have hTb : max (2 * π * Real.exp (|x₀| / lam)) (τ₀ + 1) ≤ p.T := (le_max_right _ _).trans hT
  have hT₁' : T₁ ≤ p.T := (le_max_left _ _).trans hTa
  have hT4 : 4 ≤ p.T := (le_max_right _ _).trans hTa
  have hTx : 2 * π * Real.exp (|x₀| / lam) ≤ p.T := (le_max_left _ _).trans hTb
  have hTτ : τ₀ + 1 ≤ p.T := (le_max_right _ _).trans hTb
  have hT0 : 0 < p.T := by linarith
  have hL := hF.L_pos
  have hL8 := hF.eight_le_L
  have hc4 := hF.four_le_cϱ
  have hc0 : 0 ≤ cϱ := by linarith
  have hlam0 : 0 < p.lam := hplam ▸ hlam.1
  have hX : x₀ ≤ p.X := Setting.le_X_of_T hlam0 (by rw [hplam]; exact hTx)
  have hX1 : 1 ≤ Real.sqrt p.X := by
    rw [Real.le_sqrt' one_pos, one_pow]; exact Real.one_le_exp hL.le |>.trans_eq rfl
  have hsX : 0 ≤ Real.sqrt p.X := Real.sqrt_nonneg _
  have hh0 : 0 < p.h := by simp only [Setting.h]; positivity
  have hh1 : p.h ≤ 1 := by
    simp only [Setting.h]; rw [div_le_one hL]; linarith [Real.pi_lt_four]
  have hl1 := hF.one_le_l
  have ha1 := hF.a_le_one
  have ha0 := hF.a_pos.le
  set I₁ := ∫ r, F.phiHat r ^ 2 * |r| with hI₁def
  set I₂ := ∫ r, F.phiHat r ^ 2 * r ^ 2 with hI₂def
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun r => by positivity
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun r => by positivity
  have hI₁ : I₁ ≤ 8 + 2 * cϱ * p.L := by
    refine hF.integral_phiHat_sq_mul_abs_le.trans ?_
    have h1 : Real.log (cϱ * p.L / (4 * p.w)) ≤ cϱ * p.L / (4 * p.w) :=
      Real.log_le_self (by have := hF.one_le_w; positivity)
    have h2 : cϱ * p.L / (4 * p.w) ≤ cϱ * p.L / 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num); linarith [hF.one_le_w]
    linarith
  have hI₂ : I₂ ≤ 8 + 2 * cϱ ^ 2 := by
    refine hF.integral_phiHat_sq_mul_sq_le.trans ?_
    have : (cϱ / p.w) ^ 2 ≤ cϱ ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith [hF.one_le_w])
    linarith
  have hsumFin : ∑ k : Fin p.d, GentryA p F k k = ∑ k ∈ Finset.range p.d, GentryA p F k k :=
    Fin.sum_univ_eq_sum_range (fun k => GentryA p F k k) p.d
  have hτ : ∀ k ∈ Finset.range p.d, p.T ≤ p.tau k ∧ p.tau k ≤ 2 * p.T := fun k hk =>
    p.tau_mem hL hT0.le hk
  set Gμ : ℕ → ℝ := fun k => ∫ r, F.phiHat r ^ 2 * Zeta23.mu (p.tau k + r) with hGμ
  set GPi : ℕ → ℝ := fun k => ∫ r, F.phiHat r ^ 2 * Zeta23.PiX p.X (p.tau k + r) with hGPi
  set GP : ℕ → ℝ := fun k => ∫ r, F.phiHat r ^ 2 * Zeta23.PX p.X (p.tau k + r) with hGP
  have hdecomp : ∑ k ∈ Finset.range p.d, GentryA p F k k
      = ∑ k ∈ Finset.range p.d, Gμ k + ∑ k ∈ Finset.range p.d, GPi k
        + ∑ k ∈ Finset.range p.d, GP k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact GentryA_diag_eq hΓ hF k (by linarith [(hτ k hk).1])
  have h1 : |∑ k ∈ Finset.range p.d, Gμ k - 2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d,
      Zeta23.mu (p.tau k)| ≤ p.d * ((K * I₁ + 10 * I₂) / p.T) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range p.d, |Gμ k - 2 * π * F.a * p.L * Zeta23.mu (p.tau k)|
        ≤ (K * I₁ + 10 * I₂) / p.T := by
      intro k hk
      have ht2 : 2 ≤ p.tau k := by linarith [(hτ k hk).1]
      refine (mu_part_bound hΓ hF hK ht2).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hT0 (hτ k hk).1
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : |2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, Zeta23.mu (p.tau k)
      - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ| ≤ 4 * π * p.L * p.l := by
    have hR := riemann_sum_monotone (μ := Zeta23.mu) (T := p.T) hh0 (by linarith)
      (hΓ.monotoneOn.mono (fun x hx => by
        simp only [Set.mem_Ici] at hx ⊢; linarith))
      (fun x hx => hτ₀ x (by linarith))
    rw [← p.d_eq_floor hL] at hR
    have hsum : ∑ k ∈ Finset.range p.d, Zeta23.mu (p.tau k)
        = ∑ k ∈ Finset.range p.d, Zeta23.mu (p.T + k * p.h) := by
      refine Finset.sum_congr rfl fun k _ => by rw [Setting.tau_natCast]
    rw [hsum]
    have hid : 2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, Zeta23.mu (p.T + k * p.h)
        - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ
        = F.a * p.L ^ 2 * (p.h * ∑ k ∈ Finset.range p.d, Zeta23.mu (p.T + k * p.h)
            - ∫ τ in p.T..(2 * p.T), Zeta23.mu τ) := by
      simp only [Setting.h]; field_simp
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    have hμ2T : Zeta23.mu (2 * p.T) ≤ p.l := by
      have := hT₁ p hT₁' (2 * p.T) ⟨by linarith, le_rfl⟩
      exact (le_abs_self _).trans this
    have hμ2T0 : 0 ≤ Zeta23.mu (2 * p.T) := hτ₀ _ (by linarith)
    calc F.a * p.L ^ 2 * |p.h * ∑ k ∈ Finset.range p.d, Zeta23.mu (p.T + k * p.h)
          - ∫ τ in p.T..(2 * p.T), Zeta23.mu τ|
        ≤ F.a * p.L ^ 2 * (2 * p.h * Zeta23.mu (2 * p.T)) := by gcongr
      _ ≤ 1 * p.L ^ 2 * (2 * p.h * p.l) := by gcongr
      _ = 4 * π * p.L * p.l := by simp only [Setting.h]; field_simp; ring
  have h3 : |∑ k ∈ Finset.range p.d, GPi k|
      ≤ p.d * ((6 * Real.sqrt p.X / p.T) * (2 * π * p.L) + (12 * Real.sqrt p.X / p.T) * I₂) := by
    have hbound : ∀ k ∈ Finset.range p.d, |GPi k|
        ≤ (6 * Real.sqrt p.X / p.T) * (2 * π * p.L) + (12 * Real.sqrt p.X / p.T) * I₂ := by
      intro k hk
      have ht := (hτ k hk).1
      have ht2 : 2 ≤ p.tau k := by linarith
      have ht0 : 0 < p.tau k := by linarith
      refine (Pi_part_bound hF ht2).trans ?_
      have e1 : 6 * Real.sqrt p.X / p.tau k ≤ 6 * Real.sqrt p.X / p.T :=
        div_le_div_of_nonneg_left (by positivity) hT0 ht
      have e2 : 12 * Real.sqrt p.X / p.tau k ^ 2 ≤ 12 * Real.sqrt p.X / p.T :=
        div_le_div_of_nonneg_left (by positivity) hT0 (by nlinarith)
      have e3 : 2 * π * F.a * p.L ≤ 2 * π * p.L := by
        have h1 : 2 * π * F.a ≤ 2 * π := mul_le_of_le_one_right (by positivity) ha1
        have h2 : (2 * π * F.a) * p.L ≤ (2 * π) * p.L := mul_le_mul_of_nonneg_right h1 hL.le
        linarith
      have b1 : 6 * Real.sqrt p.X / p.tau k * (2 * π * F.a * p.L)
          ≤ 6 * Real.sqrt p.X / p.T * (2 * π * p.L) :=
        mul_le_mul e1 e3 (by positivity) (by positivity)
      have b2 : 12 * Real.sqrt p.X / p.tau k ^ 2 * I₂
          ≤ 12 * Real.sqrt p.X / p.T * I₂ := mul_le_mul_of_nonneg_right e2 hI₂0
      linarith
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbound)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : |∑ k ∈ Finset.range p.d, GP k| ≤ p.L ^ 2 / Real.log 2 * (3 * Real.sqrt p.X) := by
    refine (sum_P_part_bound hF).trans ?_
    exact mul_le_mul_of_nonneg_left (hx₀ _ hX)
      (div_nonneg (sq_nonneg _) (Real.log_nonneg one_le_two))
  have hd : (p.d : ℝ) ≤ p.L * p.T := by
    refine (p.d_le (by positivity)).trans (div_le_self (by positivity) ?_)
    linarith [Real.pi_gt_three]
  have hdT : (p.d : ℝ) / p.T ≤ p.L := by rwa [div_le_iff₀ hT0]
  have hmain : |∑ k ∈ Finset.range p.d, GentryA p F k k
      - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ|
      ≤ p.L * (K * I₁ + 10 * I₂) + 4 * π * p.L * p.l
        + p.L * ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂)
        + p.L ^ 2 / Real.log 2 * (3 * Real.sqrt p.X) := by
    rw [hdecomp]
    have e1 : p.d * ((K * I₁ + 10 * I₂) / p.T) ≤ p.L * (K * I₁ + 10 * I₂) := by
      rw [mul_div_assoc', div_le_iff₀ hT0]
      calc (p.d : ℝ) * (K * I₁ + 10 * I₂) ≤ (p.L * p.T) * (K * I₁ + 10 * I₂) := by
            gcongr
        _ = p.L * (K * I₁ + 10 * I₂) * p.T := by ring
    have e3 : p.d * ((6 * Real.sqrt p.X / p.T) * (2 * π * p.L) + (12 * Real.sqrt p.X / p.T) * I₂)
        ≤ p.L * ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂) := by
      have : p.d * ((6 * Real.sqrt p.X / p.T) * (2 * π * p.L) + (12 * Real.sqrt p.X / p.T) * I₂)
          = (p.d / p.T) * ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂) := by
        field_simp
      rw [this]; gcongr
    calc |∑ k ∈ Finset.range p.d, Gμ k + ∑ k ∈ Finset.range p.d, GPi k
          + ∑ k ∈ Finset.range p.d, GP k - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ|
        = |(∑ k ∈ Finset.range p.d, Gμ k - 2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d,
              Zeta23.mu (p.tau k))
            + (2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, Zeta23.mu (p.tau k)
              - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ)
            + ∑ k ∈ Finset.range p.d, GPi k + ∑ k ∈ Finset.range p.d, GP k| := by ring_nf
      _ ≤ |∑ k ∈ Finset.range p.d, Gμ k - 2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d,
              Zeta23.mu (p.tau k)|
            + |2 * π * F.a * p.L * ∑ k ∈ Finset.range p.d, Zeta23.mu (p.tau k)
              - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ|
            + |∑ k ∈ Finset.range p.d, GPi k| + |∑ k ∈ Finset.range p.d, GP k| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by linarith [h1.trans e1, h2, h3.trans e3, h4]
  have htr : trGtA p F - F.a * p.L * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ
      = p.L⁻¹ * (∑ k ∈ Finset.range p.d, GentryA p F k k
          - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ) := by
    simp only [trGtA, hsumFin]; field_simp
  set S := p.L * Real.sqrt p.X with hS
  have hS8 : 8 ≤ S := by nlinarith
  have hS1 : 1 ≤ S := by linarith
  have hLS : p.L ≤ S := by nlinarith
  have hlS : p.l ≤ S / lam := by
    rw [le_div_iff₀ hlam.1]
    have : p.l * lam = p.L := by rw [← hplam]; simp only [Setting.L]; ring
    rw [this]; exact hLS
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : 0 < Real.log 2 := by linarith
  have t1 : K * I₁ + 10 * I₂ ≤ (8 * K + 2 * |cϱ| * K + 80 + 20 * cϱ ^ 2) * S := by
    rw [abs_of_nonneg hc0]
    have v1 : K * I₁ ≤ K * (8 + 2 * cϱ * p.L) := by gcongr
    have v2 : 10 * I₂ ≤ 10 * (8 + 2 * cϱ ^ 2) := by linarith
    have u1 : 8 * K ≤ 8 * K * S := le_mul_of_one_le_right (by positivity) hS1
    have u2 : 2 * cϱ * K * p.L ≤ 2 * cϱ * K * S :=
      mul_le_mul_of_nonneg_left hLS (by positivity)
    have u3 : (80:ℝ) ≤ 80 * S := by linarith
    have u4 : 20 * cϱ ^ 2 ≤ 20 * cϱ ^ 2 * S := le_mul_of_one_le_right (by positivity) hS1
    nlinarith [mul_nonneg hc0 hK0]
  have t2 : 4 * π * p.l ≤ (4 * π / lam) * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam.1]
    have hls : p.l * lam ≤ S := by rw [← le_div_iff₀ hlam.1]; exact hlS
    calc 4 * π * p.l * lam = 4 * π * (p.l * lam) := by ring
      _ ≤ 4 * π * S := by gcongr
      _ = 4 * π * S := rfl
  have t3 : (6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂
      ≤ (160 + 24 * cϱ ^ 2) * S := by
    have e : (6 * Real.sqrt p.X) * (2 * π * p.L) = 12 * π * S := by rw [hS]; ring
    have f : (12 * Real.sqrt p.X) * I₂ ≤ 12 * (8 + 2 * cϱ ^ 2) * S := by
      calc (12 * Real.sqrt p.X) * I₂ ≤ (12 * Real.sqrt p.X) * (8 + 2 * cϱ ^ 2) := by gcongr
        _ = 12 * (8 + 2 * cϱ ^ 2) * (1 * Real.sqrt p.X) := by ring
        _ ≤ 12 * (8 + 2 * cϱ ^ 2) * (p.L * Real.sqrt p.X) := by gcongr; linarith
        _ = 12 * (8 + 2 * cϱ ^ 2) * S := by rw [hS]
    have hS0 : 0 ≤ S := by linarith
    have g : 12 * π * S ≤ 48 * S :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hS0
    rw [e]; linarith
  have t4 : p.L / Real.log 2 * (3 * Real.sqrt p.X) ≤ 5 * S := by
    rw [hS, div_mul_eq_mul_div, div_le_iff₀ hlog2']
    have h5 : 3 * (p.L * Real.sqrt p.X) ≤ 5 * Real.log 2 * (p.L * Real.sqrt p.X) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL.le hsX)
    linarith
  calc |trGtA p F - F.a * p.L * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ|
      = p.L⁻¹ * |∑ k ∈ Finset.range p.d, GentryA p F k k
          - F.a * p.L ^ 2 * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ| := by
        rw [htr, abs_mul, abs_of_pos (inv_pos.2 hL)]
    _ ≤ p.L⁻¹ * (p.L * (K * I₁ + 10 * I₂) + 4 * π * p.L * p.l
        + p.L * ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂)
        + p.L ^ 2 / Real.log 2 * (3 * Real.sqrt p.X)) := by gcongr
    _ = (K * I₁ + 10 * I₂) + 4 * π * p.l
        + ((6 * Real.sqrt p.X) * (2 * π * p.L) + (12 * Real.sqrt p.X) * I₂)
        + p.L / Real.log 2 * (3 * Real.sqrt p.X) := by field_simp
    _ ≤ (8 * K + 2 * |cϱ| * K + 80 + 20 * cϱ ^ 2) * S + (4 * π / lam) * S
        + (160 + 24 * cϱ ^ 2) * S + 5 * S := by linarith
    _ = (8 * K + 2 * |cϱ| * K + 44 * cϱ ^ 2 + 4 * π / lam + 245) * S := by ring
theorem prop_trace (hΓ : Zeta23.GammaFacts) (hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1) (A : ℝ) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F => ∀ N : ℝ,
      |N - p.T * p.ell1 / (2 * π)| ≤ A * p.l →
      |trGtA p F - F.a * p.L * N| ≤ C * (p.L * Real.sqrt p.X)) := by
  obtain ⟨C₀, T₀, hC₀⟩ := prop_trace_mu cϱ lam hΓ hcheb hlam
  obtain ⟨Cμ, T₂, hCμ⟩ := hΓ.int_mu
  refine ⟨C₀ + |Cμ| + 2 * |A| / lam, max T₀ (max T₂ 1), fun p F hplam hT hF => ?_⟩
  intro N hN
  subst hplam
  have h0 := hC₀ p F rfl ((le_max_left _ _).trans hT) hF
  have hT2 : T₂ ≤ p.T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT1 : (1:ℝ) ≤ p.T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hμint := hCμ p.T hT2
  have hL := hF.L_pos
  have hlam0 : 0 < p.lam := hlam.1
  have ha0 := hF.a_pos.le
  have ha1 := hF.a_le_one
  have hsX : 0 ≤ Real.sqrt p.X := Real.sqrt_nonneg _
  have hX1 : 1 ≤ Real.sqrt p.X := by
    rw [Real.le_sqrt' one_pos, one_pow]; exact Real.one_le_exp hL.le
  have hl0 : 0 ≤ p.l := zero_le_one.trans hF.one_le_l
  have hlX : p.l ≤ 2 / p.lam * Real.sqrt p.X := by
    have he : Real.sqrt p.X = Real.exp (p.lam * p.l / 2) := by
      rw [show p.X = Real.exp (p.lam * p.l) from rfl, ← Real.exp_half]
    rw [he, div_mul_eq_mul_div, le_div_iff₀ hlam0]
    have h1 := Real.add_one_le_exp (p.lam * p.l / 2)
    nlinarith
  have e1 : |trGtA p F - F.a * p.L * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ|
      ≤ C₀ * (p.L * Real.sqrt p.X) := h0
  have e2 : |F.a * p.L * ((∫ τ in p.T..(2 * p.T), Zeta23.mu τ) - p.T * p.ell1 / (2 * π))|
      ≤ |Cμ| * (p.L * Real.sqrt p.X) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ F.a * p.L)]
    have h1 : |(∫ τ in p.T..(2 * p.T), Zeta23.mu τ) - p.T * p.ell1 / (2 * π)| ≤ |Cμ| := by
      refine hμint.trans ?_
      calc Cμ / p.T ≤ |Cμ| / p.T := by gcongr; exact le_abs_self _
        _ ≤ |Cμ| / 1 := by apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos; exact hT1
        _ = |Cμ| := div_one _
    calc F.a * p.L * |(∫ τ in p.T..(2 * p.T), Zeta23.mu τ) - p.T * p.ell1 / (2 * π)|
        ≤ 1 * p.L * |Cμ| := by gcongr
      _ = p.L * |Cμ| := by ring
      _ ≤ (p.L * Real.sqrt p.X) * |Cμ| := by
          have := mul_le_mul_of_nonneg_left hX1 hL.le
          have h0' : 0 ≤ |Cμ| := abs_nonneg _
          nlinarith
      _ = |Cμ| * (p.L * Real.sqrt p.X) := by ring
  have e3 : |F.a * p.L * (p.T * p.ell1 / (2 * π) - N)|
      ≤ (2 * |A| / p.lam) * (p.L * Real.sqrt p.X) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ F.a * p.L), abs_sub_comm]
    have hAl : A * p.l ≤ |A| * (2 / p.lam * Real.sqrt p.X) := by
      calc A * p.l ≤ |A| * p.l := mul_le_mul_of_nonneg_right (le_abs_self A) hl0
        _ ≤ |A| * (2 / p.lam * Real.sqrt p.X) :=
            mul_le_mul_of_nonneg_left hlX (abs_nonneg A)
    calc F.a * p.L * |N - p.T * p.ell1 / (2 * π)| ≤ 1 * p.L * (A * p.l) := by gcongr
      _ = p.L * (A * p.l) := by ring
      _ ≤ p.L * (|A| * (2 / p.lam * Real.sqrt p.X)) := mul_le_mul_of_nonneg_left hAl hL.le
      _ = (2 * |A| / p.lam) * (p.L * Real.sqrt p.X) := by field_simp
  calc |trGtA p F - F.a * p.L * N|
      = |(trGtA p F - F.a * p.L * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ)
          + F.a * p.L * ((∫ τ in p.T..(2 * p.T), Zeta23.mu τ) - p.T * p.ell1 / (2 * π))
          + F.a * p.L * (p.T * p.ell1 / (2 * π) - N)| := by ring_nf
    _ ≤ |trGtA p F - F.a * p.L * ∫ τ in p.T..(2 * p.T), Zeta23.mu τ|
          + |F.a * p.L * ((∫ τ in p.T..(2 * p.T), Zeta23.mu τ) - p.T * p.ell1 / (2 * π))|
          + |F.a * p.L * (p.T * p.ell1 / (2 * π) - N)| := abs_add_three _ _ _
    _ ≤ (C₀ + |Cμ| + 2 * |A| / p.lam) * (p.L * Real.sqrt p.X) := by linarith
end Results
end PrimeSide
end Zeta23
end
end

-- Zeta23.ThmE.PrimeSideChi
section
open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction
noncomputable section
namespace Zeta23
namespace ThmE
open Zeta23.PrimeSide
variable (κ q : ℕ) (c : ℕ → ℂ)
def GentryChiA (p : Setting) (F : LocalFun) (k l : ℤ) : ℝ :=
  ∫ τ : ℝ,F.phiHat (τ - p.tau k)*F.phiHat (τ - p.tau l)*nuXc κ q c p.X τ
def trGtChiA (p : Setting) (F : LocalFun) : ℝ :=
  (p.L)⁻¹*∑ k : Fin p.d,GentryChiA κ q c p F k k
def trGt2ChiA (p : Setting) (F : LocalFun) : ℝ :=
  (p.L)⁻¹ ^ 2*∑ k : Fin p.d,∑ l : Fin p.d,GentryChiA κ q c p F k l ^ 2
def MtotalChiA (p : Setting) (F : LocalFun) : ℝ :=
  Mform F.Phi p.T (nuXc κ q c p.X) (nuXc κ q c p.X)
variable {cϱ lam : ℝ}
section RegimeChi
lemma muq_abs_le (hΓq : GammaFactsChi κ q) (hq : 1≤ q) :
    ∃ C T₀ : ℝ,0 < C ∧ ∀ p : Setting,T₀≤ p.T →
      ∀ τ ∈ Set.Icc p.T (2*p.T),|muq κ q τ| ≤ C*Zeta23.l p.T := by
  obtain ⟨Cs,hCs⟩ := hΓq.stirling
  refine ⟨Real.log q+Real.log 2+1+|Cs|,2*π*Real.exp 1,?_,?_⟩
  · have h1 : (0:ℝ)≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have h2 : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
    positivity
  intro p hT τ hτ
  have hπ : (0:ℝ) < π := Real.pi_pos
  have he1 : (1:ℝ)≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hT0 : 2*π≤ p.T := by nlinarith
  have hl1 : 1≤ Zeta23.l p.T := by
    rw [Zeta23.l,← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hτpos : (0:ℝ) < τ := by nlinarith [hτ.1,Real.pi_gt_three]
  have hτ1 : 1≤|τ| := by
    rw [abs_of_pos hτpos]
    nlinarith [hτ.1,Real.pi_gt_three]
  have hst := hCs τ hτ1
  have hq0 : (0:ℝ) < q := by exact_mod_cast lt_of_lt_of_le zero_lt_one hq
  have hx1 : (1:ℝ)≤(q:ℝ)*|τ| / (2*π) := by
    rw [le_div_iff₀ (by positivity),abs_of_pos hτpos]
    have h2 : 2*π≤τ := le_trans hT0 hτ.1
    have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast hq
    nlinarith
  have hlog0 : 0≤ Real.log ((q:ℝ)*|τ| / (2*π)) := Real.log_nonneg hx1
  have hlogup : Real.log ((q:ℝ)*|τ| / (2*π))≤ Real.log q+Real.log 2+Zeta23.l p.T := by
    have hτT : |τ| ≤ 2*p.T := by
      rw [abs_of_pos hτpos]
      exact hτ.2
    calc Real.log ((q:ℝ)*|τ| / (2*π))≤ Real.log ((q:ℝ)*(2*p.T) / (2*π)) := by
          apply Real.log_le_log (by positivity)
          gcongr
      _ = Real.log q+Real.log 2+Zeta23.l p.T := by
          have hTpos : (0:ℝ) < p.T := by nlinarith
          rw [show (q:ℝ)*(2*p.T) / (2*π) = (q:ℝ)*(2*(p.T / (2*π))) by ring,
            Real.log_mul (ne_of_gt hq0) (by positivity),
            Real.log_mul (by norm_num) (ne_of_gt (by positivity : (0:ℝ) < p.T / (2*π))),Zeta23.l]
          ring
  have hCsb : Cs / τ ^ 2≤|Cs| := by
    calc Cs / τ ^ 2≤|Cs| / τ ^ 2 := by gcongr; exact le_abs_self _
      _≤|Cs| / 1 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
          nlinarith [sq_abs τ]
      _ = |Cs| := div_one _
  have h2π : (1:ℝ)≤2*π := by nlinarith [Real.pi_gt_three]
  calc |muq κ q τ|
      = |(muq κ q τ - (1 / (2*π))*Real.log ((q:ℝ)*|τ| / (2*π)))
          + (1 / (2*π))*Real.log ((q:ℝ)*|τ| / (2*π))| := by ring_nf
    _≤|muq κ q τ - (1 / (2*π))*Real.log ((q:ℝ)*|τ| / (2*π))|
          + |(1 / (2*π))*Real.log ((q:ℝ)*|τ| / (2*π))| := abs_add_le _ _
    _≤|Cs| + (Real.log q+Real.log 2+Zeta23.l p.T) := by
        have e1 : |(1 / (2*π))*Real.log ((q:ℝ)*|τ| / (2*π))|
            ≤ Real.log q+Real.log 2+Zeta23.l p.T := by
          rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1 / (2*π)),abs_of_nonneg hlog0]
          calc 1 / (2*π)*Real.log ((q:ℝ)*|τ| / (2*π))
              ≤ 1*Real.log ((q:ℝ)*|τ| / (2*π)) := by
                apply mul_le_mul_of_nonneg_right _ hlog0
                rw [div_le_one (by positivity)]
                exact h2π
            _ = Real.log ((q:ℝ)*|τ| / (2*π)) := one_mul _
            _≤ Real.log q+Real.log 2+Zeta23.l p.T := hlogup
        linarith [hst.trans hCsb]
    _≤(Real.log q+Real.log 2+1+|Cs|)*Zeta23.l p.T := by
        have hlq : (0:ℝ)≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
        have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
        nlinarith [abs_nonneg Cs]
lemma PXc_abs_le (hcheb : ChebyshevMertens) (hc : CoeffOK q c) :
    ∃ x₀ : ℝ,1≤ x₀ ∧ ∀ X : ℝ,x₀≤ X → ∀ τ : ℝ,|PXc c X τ| ≤ Real.sqrt X := by
  obtain ⟨x₀,hx₀⟩ := hcheb.cheb1b
  refine ⟨max x₀ 1,le_max_right _ _,fun X hX τ => ?_⟩
  have hXx : x₀≤ X := (le_max_left _ _).trans hX
  have hX1 : (1:ℝ)≤ X := (le_max_right _ _).trans hX
  have hπ3 : (3:ℝ) < π := Real.pi_gt_three
  unfold PXc
  rw [abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ) < 1 / π)]
  have hsum : |(∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      ((Λ n : ℝ) : ℂ)*c n*(n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I*τ)).re|
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,Λ n / Real.sqrt n := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn0 : 0 < n := (Finset.mem_Ioc.1 hn).1
    rw [norm_mul,norm_mul]
    have h1 : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h2 : ‖(n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I*τ)‖ = 1 / Real.sqrt n := by
      rw [Complex.norm_natCast_cpow_of_pos hn0]
      have hre : (-(1 / 2 : ℂ) - Complex.I*τ).re = -(1/2 : ℝ) := by simp
      rw [hre,Real.rpow_neg (Nat.cast_nonneg n),← Real.sqrt_eq_rpow,one_div]
    rw [h1,h2]
    calc Λ n*‖c n‖ * (1 / Real.sqrt n)≤Λ n*1*(1 / Real.sqrt n) := by
          gcongr
          exact hc.norm_le n
      _ = Λ n / Real.sqrt n := by ring
  calc 1 / π*|(∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        ((Λ n : ℝ) : ℂ)*c n*(n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I*τ)).re|
      ≤ 1 / π*∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,Λ n / Real.sqrt n := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _≤1 / π*(3*Real.sqrt X) := by
        apply mul_le_mul_of_nonneg_left (hx₀ X hXx) (by positivity)
    _≤ Real.sqrt X := by
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg X]
end RegimeChi
section PPartChi
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma integral_phiHat_sq_mul_sin_core (hF : LocalHypsCoreW cϱ p F) (y : ℝ) :
    ∫ r,F.phiHat r ^ 2*Real.sin (r*y) = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (fun r => F.phiHat r ^ 2*Real.sin (r*y))
    MeasureTheory.volume
  simp only [hF.phiHat_even,neg_mul,Real.sin_neg,mul_neg,MeasureTheory.integral_neg] at h
  linarith
lemma integral_phiHat_sq_mul_cos_shift_core (hF : LocalHypsCoreW cϱ p F) (t y : ℝ) :
    ∫ r,F.phiHat r ^ 2*Real.cos ((t+r)*y) = 2*π*F.Aphi y*Real.cos (t*y) := by
  have h1 : ∀ r,F.phiHat r ^ 2*Real.cos ((t+r)*y)
      = Real.cos (t*y)*(F.phiHat r ^ 2*Real.cos (r*y))
        - Real.sin (t*y)*(F.phiHat r ^ 2*Real.sin (r*y)) := by
    intro r
    rw [add_mul,Real.cos_add]
    ring
  simp_rw [h1]
  rw [MeasureTheory.integral_sub,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,hF.phiHat_sq_fourier,integral_phiHat_sq_mul_sin_core hF]
  · ring
  · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
      (fun x => Real.abs_cos_le_one _)).const_mul _
  · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
      (fun x => Real.abs_sin_le_one _)).const_mul _
end PPartChi
section MuqAnalytic
variable {κ q : ℕ}
lemma muq_linear_bound (hΓq : GammaFactsChi κ q) (hq : 1≤ q) :
    ∃ M : ℝ,0≤ M ∧ ∀ τ,|muq κ q τ| ≤ M+|τ| := by
  obtain ⟨C,hC⟩ := hΓq.stirling
  obtain ⟨M₁,hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΓq.smooth.continuous.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast hq
  have hlq : (0:ℝ)≤ Real.log q := Real.log_nonneg hq1
  refine ⟨max M₁ (1+Real.log q+|C|),le_max_of_le_right (by positivity),fun τ => ?_⟩
  rcases le_or_gt 1 |τ| with h1 | h1
  · have hst := hC τ h1
    have hq0 : (0:ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
    have hx : 0 < (q:ℝ)*|τ| / (2*π) := by positivity
    have hπ3 := Real.pi_gt_three
    have hlog : |Real.log ((q:ℝ)*|τ| / (2*π))| ≤ Real.log q+|τ| + 2*π := by
      rw [abs_le]
      constructor
      · have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
        rw [Real.log_inv] at h2
        have h3 : ((q:ℝ)*|τ| / (2*π))⁻¹≤2*π := by
          rw [inv_div,div_le_iff₀ (by positivity : (0:ℝ) < (q:ℝ)*|τ|)]
          nlinarith [mul_le_mul hq1 h1 zero_le_one (le_trans zero_le_one hq1),Real.pi_pos]
        nlinarith
      · have h2 : Real.log ((q:ℝ)*|τ| / (2*π))≤ Real.log ((q:ℝ)*|τ|) := by
          apply Real.log_le_log hx
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg (le_trans zero_le_one hq1) (abs_nonneg τ),Real.pi_gt_three]
        have h3 : Real.log ((q:ℝ)*|τ|) = Real.log q+Real.log |τ| :=
          Real.log_mul (by positivity) (by positivity)
        have h4 : Real.log |τ| ≤ |τ| - 1 := by
          have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one h1)
          linarith
        nlinarith
    have hCτ : C / τ ^ 2≤|C| := by
      calc C / τ ^ 2≤|C| / τ ^ 2 := by gcongr; exact le_abs_self _
        _≤|C| / 1 := by
            apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
            nlinarith [sq_abs τ]
        _ = |C| := div_one _
    have h2 : |1 / (2*π)*Real.log ((q:ℝ)*|τ| / (2*π))| ≤ Real.log q+1+|τ| := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1 / (2*π))]
      have h2π1 : (1:ℝ)≤2*π := by nlinarith
      have e1 : 1 / (2*π)*|Real.log ((q:ℝ)*|τ| / (2*π))|
          ≤ 1 / (2*π)*(Real.log q+|τ| + 2*π) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have e2 : 1 / (2*π)*(Real.log q+|τ| + 2*π)
          = (Real.log q+|τ|) / (2*π)+1 := by field_simp
      have e3 : (Real.log q+|τ|) / (2*π)≤ Real.log q+|τ| := by
        apply div_le_self (by positivity)
        exact h2π1
      linarith
    calc |muq κ q τ|
        = |(muq κ q τ - 1 / (2*π)*Real.log ((q:ℝ)*|τ| / (2*π)))
            + 1 / (2*π)*Real.log ((q:ℝ)*|τ| / (2*π))| := by ring_nf
      _≤|muq κ q τ - 1 / (2*π)*Real.log ((q:ℝ)*|τ| / (2*π))|
            + |1 / (2*π)*Real.log ((q:ℝ)*|τ| / (2*π))| := abs_add_le _ _
      _≤|C| + (Real.log q+1+|τ|) := add_le_add (hst.trans hCτ) h2
      _≤ max M₁ (1+Real.log q+|C|)+|τ| := by
          linarith [le_max_right M₁ (1+Real.log q+|C|)]
  · have := hM₁ τ ⟨by linarith [neg_abs_le τ],by linarith [le_abs_self τ]⟩
    simp only [Real.norm_eq_abs] at this
    linarith [le_max_left M₁ (1+Real.log q+|C|),abs_nonneg τ]
lemma muq_increment_bound (hΓq : GammaFactsChi κ q) (hq : 1≤ q) :
    ∃ K : ℝ,0≤ K ∧ ∀ t : ℝ,2≤ t → ∀ r : ℝ,
      |muq κ q (t+r) - muq κ q t| ≤ K*(|r| + r ^ 2) / t := by
  obtain ⟨C₁,hC₁⟩ := hΓq.deriv_bound
  obtain ⟨M,hM0,hM⟩ := muq_linear_bound hΓq hq
  refine ⟨max (2*|C₁|) (18*M+18),le_max_of_le_right (by positivity),fun t ht r => ?_⟩
  have ht0 : 0 < t := by linarith
  rw [le_div_iff₀ ht0]
  rcases le_or_gt |r| (t / 2) with hr | hr
  · have hmvt : ‖muq κ q (t+r) - muq κ q t‖ ≤ (2*|C₁| / t)*‖(t+r) - t‖ := by
      apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (t / 2) (3*t / 2))
      · intro x _
        exact hΓq.smooth.contDiffAt.differentiableAt (by simp)
      · intro x hx
        have hx1 : 1≤|x| := by
          rw [abs_of_pos (by linarith [hx.1])]
          linarith [hx.1]
        calc ‖deriv (muq κ q) x‖ = |deriv (muq κ q) x| := Real.norm_eq_abs _
          _≤ C₁ / |x| := hC₁ x hx1
          _≤|C₁| / |x| := by gcongr; exact le_abs_self _
          _≤|C₁| / (t / 2) := by
              apply div_le_div_of_nonneg_left (abs_nonneg _) (by linarith)
              rw [abs_of_pos (by linarith [hx.1])]
              exact hx.1
          _ = 2*|C₁| / t := by field_simp
      · exact convex_Icc _ _
      · constructor <;> linarith
      · constructor <;> linarith [le_abs_self r,neg_abs_le r]
    simp only [add_sub_cancel_left,Real.norm_eq_abs] at hmvt
    calc |muq κ q (t+r) - muq κ q t| * t≤(2*|C₁| / t*|r|)*t := by gcongr
      _ = 2*|C₁| * |r| := by field_simp
      _≤ max (2*|C₁|) (18*M+18)*(|r| + r ^ 2) := by
          nlinarith [le_max_left (2*|C₁|) (18*M+18),abs_nonneg r,sq_nonneg r,
            le_max_right (2*|C₁|) (18*M+18)]
  · have h1 : |muq κ q (t+r) - muq κ q t| ≤ 2*M+2+7*|r| := by
      calc |muq κ q (t+r) - muq κ q t| ≤ |muq κ q (t+r)| + |muq κ q t| := abs_sub _ _
        _≤(M+|t+r|)+(M+|t|) := add_le_add (hM _) (hM _)
        _≤(M+(|t| + |r|))+(M+|t|) := by linarith [abs_add_le t r]
        _ = 2*M+2*|t| + |r| := by ring
        _≤2*M+2+7*|r| := by
            rw [abs_of_pos ht0]
            nlinarith
    calc |muq κ q (t+r) - muq κ q t| * t≤(2*M+2+7*|r|)*t := by gcongr
      _≤(2*M+2+7*|r|)*(2*|r|) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4*M+4)*|r| + 14*|r| ^ 2 := by ring
      _ = (4*M+4)*|r| + 14*r ^ 2 := by rw [sq_abs]
      _≤ max (2*|C₁|) (18*M+18)*(|r| + r ^ 2) := by
          nlinarith [le_max_right (2*|C₁|) (18*M+18),abs_nonneg r,sq_nonneg r,hM0]
lemma muq_nonneg_eventually (hΓq : GammaFactsChi κ q) (hq : 1≤ q) :
    ∃ τ₀ : ℝ,0≤τ₀ ∧ ∀ x,τ₀≤ x → 0≤ muq κ q x := by
  obtain ⟨C,hC⟩ := hΓq.stirling
  refine ⟨2*π*Real.exp (2*π*|C|),by positivity,fun x hx => ?_⟩
  have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast hq
  have h1 : (1:ℝ)≤ Real.exp (2*π*|C|) := Real.one_le_exp (by positivity)
  have hπ3 := Real.pi_gt_three
  have hx1 : 1≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hst := hC x (by rwa [abs_of_pos hx0])
  rw [abs_of_pos hx0] at hst
  have hlog : 2*π*|C| ≤ Real.log ((q:ℝ)*x / (2*π)) := by
    have e1 : Real.exp (2*π*|C|)≤(q:ℝ)*x / (2*π) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc 2*π*|C| = Real.log (Real.exp (2*π*|C|)) := (Real.log_exp _).symm
      _≤ Real.log ((q:ℝ)*x / (2*π)) := Real.log_le_log (Real.exp_pos _) e1
  have hCx : C / x ^ 2≤|C| := by
    calc C / x ^ 2≤|C| / x ^ 2 := by gcongr; exact le_abs_self _
      _≤|C| / 1 := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
          nlinarith
      _ = |C| := div_one _
  have h2 : |C| ≤ 1 / (2*π)*Real.log ((q:ℝ)*x / (2*π)) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    linarith
  linarith [(abs_le.1 hst).1]
end MuqAnalytic
section KernelChi
variable {cϱ : ℝ} {p : Setting} {F : LocalFun}
lemma abs_sin_mul_norm_geom_le (θ : ℝ) (d : ℕ) :
    |Real.sin (θ / 2)| * ‖∑ k ∈ Finset.range d,Complex.exp (((k : ℝ)*θ : ℝ)*Complex.I)‖
      ≤ 1 := by
  rcases eq_or_ne (Real.sin (θ / 2)) 0 with hs | hs
  · rw [hs,abs_zero,zero_mul]
    norm_num
  set w : ℂ := Complex.exp ((θ : ℝ)*Complex.I) with hw
  have hsum : ∑ k ∈ Finset.range d,Complex.exp (((k : ℝ)*θ : ℝ)*Complex.I)
      = ∑ k ∈ Finset.range d,w ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hw,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw1 : w ≠ 1 := by
    intro hww
    rw [hw,Complex.exp_eq_one_iff] at hww
    obtain ⟨n,hn⟩ := hww
    have hθ : θ = n*(2*π) := by
      have h2 := congrArg Complex.im hn
      simpa [Complex.mul_im,Complex.I_re,Complex.I_im] using h2
    apply hs
    rw [hθ,show (n : ℝ)*(2*π) / 2 = n*π by ring]
    exact Real.sin_int_mul_pi n
  have hnormw : ‖w - 1‖ = 2*|Real.sin (θ / 2)| := by
    rw [hw,Complex.exp_mul_I]
    have hre : (Complex.cos ↑θ+Complex.sin ↑θ*Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.one_re,Complex.cos_ofReal_re,Complex.sin_ofReal_im,Complex.sin_ofReal_re]
    have him : (Complex.cos ↑θ+Complex.sin ↑θ*Complex.I - 1).im = Real.sin θ := by
      simp [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
        Complex.one_im,Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im]
    rw [show ‖Complex.cos ↑θ+Complex.sin ↑θ*Complex.I - 1‖
        = Real.sqrt ((Real.cos θ - 1) ^ 2+Real.sin θ ^ 2) by
      rw [← hre,← him]
      rw [Complex.norm_eq_sqrt_sq_add_sq]]
    have e : (Real.cos θ - 1) ^ 2+Real.sin θ ^ 2 = (2*Real.sin (θ / 2)) ^ 2 := by
      have h1 : Real.cos (2*(θ / 2)) = 2*Real.cos (θ / 2) ^ 2 - 1 := Real.cos_two_mul (θ / 2)
      have h2 : Real.sin (θ / 2) ^ 2+Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
      have h3 : 2*(θ / 2) = θ := by ring
      rw [h3] at h1
      have hpyth := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [e,Real.sqrt_sq_eq_abs,abs_mul,abs_two]
  have hnormw0 : (0:ℝ) < ‖w - 1‖ := by
    rw [hnormw]
    have := abs_pos.2 hs
    positivity
  rw [hsum,geom_sum_eq hw1,norm_div]
  have hwd : ‖w ^ d - 1‖ ≤ 2 := by
    calc ‖w ^ d - 1‖ ≤ ‖w ^ d‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ ^ d+1 := by rw [norm_pow,norm_one]
      _ = 1+1 := by
          rw [hw,Complex.norm_exp_ofReal_mul_I,one_pow]
      _ = 2 := by norm_num
  rw [hnormw]
  rw [mul_div_assoc']
  rw [div_le_one (by rw [← hnormw]; exact hnormw0)]
  calc |Real.sin (θ / 2)| * ‖w ^ d - 1‖ ≤ |Real.sin (θ / 2)| * 2 :=
        mul_le_mul_of_nonneg_left hwd (abs_nonneg _)
    _ = 2*|Real.sin (θ / 2)| := by ring
lemma Aphi_mul_norm_tauKernel_le (hF : LocalHypsCoreW cϱ p F) {y : ℝ} (hy : Real.log 2≤ y) :
    F.Aphi y*‖∑ k ∈ Finset.range p.d,Complex.exp ((-(p.tau k*y) : ℝ)*Complex.I)‖
      ≤ p.L ^ 2 / (2*Real.log 2) := by
  have hL := hF.L_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2' : Real.log 2≤1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)
    linarith
  have hA0 := hF.Aphi_nonneg y
  have hRHS : 0≤ p.L ^ 2 / (2*Real.log 2) := by positivity
  have hyabs : |y| = y := abs_of_nonneg (hlog2.le.trans hy)
  rcases le_or_gt p.L y with hyL | hyL
  · have hz : F.Aphi y = 0 := le_antisymm ((hF.Aphi_le y).trans (by simp [hyabs,hyL])) hA0
    simp [hz,hRHS]
  · set m := min y (p.L - y) with hm
    have hy0 : 0 < y := hlog2.trans_le hy
    have hm0 : 0 < m := lt_min hy0 (by linarith)
    have hfac : ∑ k ∈ Finset.range p.d,Complex.exp ((-(p.tau k*y) : ℝ)*Complex.I)
        = Complex.exp ((-(p.T*y) : ℝ)*Complex.I)
          * ∑ k ∈ Finset.range p.d,Complex.exp (((k : ℝ)*(-(p.h*y)) : ℝ)*Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.exp_add]
      congr 1
      simp only [Setting.tau]
      push_cast
      ring
    have hnorm : ‖∑ k ∈ Finset.range p.d,Complex.exp ((-(p.tau k*y) : ℝ)*Complex.I)‖
        = ‖∑ k ∈ Finset.range p.d,Complex.exp (((k : ℝ)*(-(p.h*y)) : ℝ)*Complex.I)‖ := by
      rw [hfac,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    have hdir := abs_sin_mul_norm_geom_le (-(p.h*y)) p.d
    have hsin_eq : |Real.sin (-(p.h*y) / 2)| = Real.sin (π*y / p.L) := by
      have hθ : p.h*y / 2 = π*y / p.L := by
        simp only [Setting.h]
        field_simp
      rw [show -(p.h*y) / 2 = -(p.h*y / 2) by ring,Real.sin_neg,abs_neg,hθ]
      rw [abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · rw [div_le_iff₀ hL]
        nlinarith [Real.pi_pos]
    have hsin : 2*m / p.L≤ Real.sin (π*y / p.L) := two_min_div_le_sin hL hy0.le hyL.le
    rw [hnorm]
    set S := ‖∑ k ∈ Finset.range p.d,Complex.exp (((k : ℝ)*(-(p.h*y)) : ℝ)*Complex.I)‖
      with hS
    have hS0 : 0≤ S := norm_nonneg _
    rw [hsin_eq] at hdir
    have hS1 : 2*m / p.L*S≤1 :=
      (mul_le_mul_of_nonneg_right hsin hS0).trans hdir
    have hS2 : 2*m*S≤ p.L := by
      have h4 := mul_le_mul_of_nonneg_left hS1 hL.le
      rw [mul_one,← mul_assoc,mul_div_cancel₀ _ hL.ne'] at h4
      linarith
    have hA1 : F.Aphi y≤ p.L - y := (hF.Aphi_le y).trans (by simp [hyabs,hyL.le])
    have key : (p.L - y)*Real.log 2≤ p.L*m := by
      rcases le_total y (p.L - y) with h | h
      · rw [hm,min_eq_left h]
        nlinarith
      · rw [hm,min_eq_right h]
        nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc F.Aphi y*S*(2*Real.log 2)≤(p.L - y)*S*(2*Real.log 2) := by gcongr
      _ = ((p.L - y)*Real.log 2)*(2*S) := by ring
      _≤(p.L*m)*(2*S) := by gcongr
      _ = p.L*(2*m*S) := by ring
      _≤ p.L*p.L := by gcongr
      _ = p.L ^ 2 := (sq _).symm
lemma integral_phiHat_sq_mul_sin_shift_core (hF : LocalHypsCoreW cϱ p F) (t y : ℝ) :
    ∫ r,F.phiHat r ^ 2*Real.sin ((t+r)*y) = 2*π*F.Aphi y*Real.sin (t*y) := by
  have h1 : ∀ r,F.phiHat r ^ 2*Real.sin ((t+r)*y)
      = Real.sin (t*y)*(F.phiHat r ^ 2*Real.cos (r*y))
        + Real.cos (t*y)*(F.phiHat r ^ 2*Real.sin (r*y)) := by
    intro r
    rw [add_mul,Real.sin_add]
    ring
  simp_rw [h1]
  rw [MeasureTheory.integral_add,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,hF.phiHat_sq_fourier,integral_phiHat_sq_mul_sin_core hF]
  · ring
  · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
      (fun x => Real.abs_cos_le_one _)).const_mul _
  · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
      (fun x => Real.abs_sin_le_one _)).const_mul _
lemma P_part_chi_eq (hF : LocalHypsCoreW cϱ p F) (c : ℕ → ℂ) (t : ℝ) :
    ∫ r,F.phiHat r ^ 2*PXc c p.X (t+r)
      = -2*∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,(Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*F.Aphi (Real.log n)
          * ((c n).re*Real.cos (t*Real.log n)+(c n).im*Real.sin (t*Real.log n)) := by
  have h1 : (fun r => F.phiHat r ^ 2*PXc c p.X (t+r))
      = fun r => ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
          (-(1 / Real.pi)*((Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))))
            * ((c n).re*(F.phiHat r ^ 2*Real.cos ((t+r)*Real.log n))
              + (c n).im*(F.phiHat r ^ 2*Real.sin ((t+r)*Real.log n))) := by
    funext r
    rw [PXc_eq_sum_cos_sin,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (t+r)*Real.log n = (t+r)*Real.log n from rfl]
    ring
  rw [h1,MeasureTheory.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_add,
      MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
      integral_phiHat_sq_mul_cos_shift_core hF,integral_phiHat_sq_mul_sin_shift_core hF]
    · have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
        (fun x => Real.abs_cos_le_one _)).const_mul _
    · exact (hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
        (fun x => Real.abs_sin_le_one _)).const_mul _
  · intro n _
    exact (((hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
        (fun x => Real.abs_cos_le_one _)).const_mul _).add
      ((hF.phiHat_sq_mul_integrable_of_bdd (by fun_prop)
        (fun x => Real.abs_sin_le_one _)).const_mul _)).const_mul _
end KernelChi
lemma PXc_continuous (_hX : 0 < X) : Continuous (PXc c X) := by
  unfold PXc
  apply Continuous.mul continuous_const
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Ioc.1 hn).1
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0.ne'
  apply Continuous.mul continuous_const
  apply Continuous.const_cpow ?_ (Or.inl hnC)
  fun_prop
section TraceChi
variable {cϱ : ℝ} {p : Setting} {F : LocalFun} {κ q : ℕ} {c : ℕ → ℂ}
lemma muq_part_bound (hΓq : GammaFactsChi κ q) (hq : 1≤ q) (hF : LocalHypsCoreW cϱ p F) {K : ℝ}
    (_hK0 : 0≤ K)
    (hK : ∀ t : ℝ,2≤ t → ∀ r : ℝ,|muq κ q (t+r) - muq κ q t| ≤ K*(|r| + r ^ 2) / t)
    {t : ℝ} (ht : 2≤ t) :
    |(∫ r,F.phiHat r ^ 2*muq κ q (t+r)) - 2*π*F.a*p.L*muq κ q t|
      ≤ K*((∫ r,F.phiHat r ^ 2*|r|)+(∫ r,F.phiHat r ^ 2*r ^ 2)) / t := by
  have ht0 : (0:ℝ) < t := by linarith
  obtain ⟨M,hM0,hM⟩ := muq_linear_bound hΓq hq
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun r => F.phiHat r ^ 2*muq κ q (t+r))
      MeasureTheory.volume := by
    have hc' : Continuous fun r => F.phiHat r ^ 2*muq κ q (t+r) := by
      have h1 := hΓq.smooth.continuous
      have h2 := hF.phiHat_cont
      fun_prop
    exact hc'.aestronglyMeasurable
  have hint : MeasureTheory.Integrable (fun r => F.phiHat r ^ 2*muq κ q (t+r)) := by
    refine MeasureTheory.Integrable.mono'
      ((hF.phiHat_sq_integrable.const_mul (M+t)).add hF.phiHat_sq_mul_abs_integrable) hmeas ?_
    refine Filter.Eventually.of_forall fun r => ?_
    simp only [Real.norm_eq_abs,Pi.add_apply]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have htr : |t+r| ≤ t+|r| := by
      calc |t+r| ≤ |t| + |r| := abs_add_le _ _
        _ = t+|r| := by rw [abs_of_pos ht0]
    calc F.phiHat r ^ 2*|muq κ q (t+r)| ≤ F.phiHat r ^ 2*(M+|t+r|) := by
          gcongr
          exact hM _
      _≤ F.phiHat r ^ 2*(M+(t+|r|)) := by gcongr
      _ = (M+t)*F.phiHat r ^ 2+F.phiHat r ^ 2*|r| := by ring
  have hconst : 2*π*F.a*p.L*muq κ q t = ∫ r,F.phiHat r ^ 2*muq κ q t := by
    rw [MeasureTheory.integral_mul_const,hF.phiHat_sq_integral]
  rw [hconst,← MeasureTheory.integral_sub hint (hF.phiHat_sq_integrable.mul_const _)]
  have hgi : MeasureTheory.Integrable
      (fun r => K*(F.phiHat r ^ 2*|r|) / t+K*(F.phiHat r ^ 2*r ^ 2) / t) :=
    ((hF.phiHat_sq_mul_abs_integrable.const_mul K).div_const t).add
      ((hF.phiHat_sq_mul_sq_integrable.const_mul K).div_const t)
  rw [← Real.norm_eq_abs]
  calc ‖∫ r,F.phiHat r ^ 2*muq κ q (t+r) - F.phiHat r ^ 2*muq κ q t‖
      ≤ ∫ r,K*(F.phiHat r ^ 2*|r|) / t+K*(F.phiHat r ^ 2*r ^ 2) / t := by
        refine MeasureTheory.norm_integral_le_of_norm_le hgi
          (Filter.Eventually.of_forall fun r => ?_)
        rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
        calc F.phiHat r ^ 2*|muq κ q (t+r) - muq κ q t|
            ≤ F.phiHat r ^ 2*(K*(|r| + r ^ 2) / t) := by
              gcongr
              exact hK t ht r
          _ = K*(F.phiHat r ^ 2*|r|) / t+K*(F.phiHat r ^ 2*r ^ 2) / t := by ring
    _ = K*((∫ r,F.phiHat r ^ 2*|r|)+(∫ r,F.phiHat r ^ 2*r ^ 2)) / t := by
        rw [MeasureTheory.integral_add ((hF.phiHat_sq_mul_abs_integrable.const_mul K).div_const t)
          ((hF.phiHat_sq_mul_sq_integrable.const_mul K).div_const t),
          MeasureTheory.integral_div,MeasureTheory.integral_div,
          MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]
        ring
lemma muq_part_integrable (hΓq : GammaFactsChi κ q) (hq : 1≤ q) (hF : LocalHypsCoreW cϱ p F)
    {t : ℝ} (ht0 : 0 < t) :
    MeasureTheory.Integrable (fun r => F.phiHat r ^ 2*muq κ q (t+r)) := by
  obtain ⟨M,hM0,hM⟩ := muq_linear_bound hΓq hq
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun r => F.phiHat r ^ 2*muq κ q (t+r))
      MeasureTheory.volume := by
    have hc' : Continuous fun r => F.phiHat r ^ 2*muq κ q (t+r) := by
      have h1 := hΓq.smooth.continuous
      have h2 := hF.phiHat_cont
      fun_prop
    exact hc'.aestronglyMeasurable
  refine MeasureTheory.Integrable.mono'
    ((hF.phiHat_sq_integrable.const_mul (M+t)).add hF.phiHat_sq_mul_abs_integrable) hmeas ?_
  refine Filter.Eventually.of_forall fun r => ?_
  simp only [Real.norm_eq_abs,Pi.add_apply]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have htr : |t+r| ≤ t+|r| := by
    calc |t+r| ≤ |t| + |r| := abs_add_le _ _
      _ = t+|r| := by rw [abs_of_pos ht0]
  calc F.phiHat r ^ 2*|muq κ q (t+r)| ≤ F.phiHat r ^ 2*(M+|t+r|) := by
        gcongr
        exact hM _
    _≤ F.phiHat r ^ 2*(M+(t+|r|)) := by gcongr
    _ = (M+t)*F.phiHat r ^ 2+F.phiHat r ^ 2*|r| := by ring
lemma PXc_part_integrable (hF : LocalHypsCoreW cϱ p F) (hc : CoeffOK q c) (t : ℝ) :
    MeasureTheory.Integrable (fun r => F.phiHat r ^ 2*PXc c p.X (t+r)) := by
  refine hF.phiHat_sq_mul_integrable_of_bdd
    ((PXc_continuous c p.X_pos).comp (continuous_const_add t))
    (c := 1 / Real.pi*∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
      (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*2) (fun x => ?_)
  rw [PXc_eq_sum_cos_sin,abs_mul,abs_neg,
    abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn0 : 0 < n := (Finset.mem_Ioc.1 hn).1
  have ha : (0:ℝ)≤(Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ)) := by
    have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    positivity
  rw [abs_mul,abs_of_nonneg ha]
  gcongr
  have h1 := hc.norm_le n
  have h2 : |(c n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h1
  have h3 : |(c n).im| ≤ 1 := (Complex.abs_im_le_norm _).trans h1
  calc |(c n).re*Real.cos ((t+x)*Real.log n)+(c n).im*Real.sin ((t+x)*Real.log n)|
      ≤ |(c n).re*Real.cos ((t+x)*Real.log n)|
          + |(c n).im*Real.sin ((t+x)*Real.log n)| := abs_add_le _ _
    _≤1*1+1*1 := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul h2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
          (mul_le_mul h3 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
    _ = 2 := by norm_num
lemma GentryChiA_diag_eq (hΓq : GammaFactsChi κ q) (hq : 1≤ q) (hF : LocalHypsCoreW cϱ p F)
    (hc : CoeffOK q c) (k : ℤ) (hk : 0 < p.tau k) :
    GentryChiA κ q c p F k k = (∫ r,F.phiHat r ^ 2*muq κ q (p.tau k+r))
      + ∫ r,F.phiHat r ^ 2*PXc c p.X (p.tau k+r) := by
  unfold GentryChiA
  have htrans : (∫ τ,F.phiHat (τ - p.tau k)*F.phiHat (τ - p.tau k)*nuXc κ q c p.X τ)
      = ∫ r,F.phiHat r ^ 2*nuXc κ q c p.X (p.tau k+r) := by
    rw [← MeasureTheory.integral_add_right_eq_self _ (p.tau k)]
    congr 1
    funext r
    simp only [add_sub_cancel_right]
    ring_nf
  rw [htrans]
  have hν : ∀ r,F.phiHat r ^ 2*nuXc κ q c p.X (p.tau k+r)
      = F.phiHat r ^ 2*muq κ q (p.tau k+r)+F.phiHat r ^ 2*PXc c p.X (p.tau k+r) := by
    intro r
    simp only [nuXc]
    ring
  simp_rw [hν]
  rw [MeasureTheory.integral_add (muq_part_integrable hΓq hq hF hk) (PXc_part_integrable hF hc _)]
lemma sum_P_part_chi_bound (hF : LocalHypsCoreW cϱ p F) (hc : CoeffOK q c) :
    |∑ k ∈ Finset.range p.d,∫ r,F.phiHat r ^ 2*PXc c p.X (p.tau k+r)|
      ≤ p.L ^ 2 / Real.log 2*∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
          (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp_rw [P_part_chi_eq hF c]
  rw [← Finset.mul_sum,Finset.sum_comm,abs_mul,abs_neg,abs_two]
  have hterm : ∀ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
      |∑ k ∈ Finset.range p.d,(Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*F.Aphi (Real.log n)
          * ((c n).re*Real.cos (p.tau k*Real.log n)
            + (c n).im*Real.sin (p.tau k*Real.log n))|
        ≤ (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*(p.L ^ 2 / (2*Real.log 2)) := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Ioc.1 hn).1
    have ha : (0:ℝ)≤(Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ)) := by
      have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      positivity
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    · have hre : ∀ θ : ℝ,(c n).re*Real.cos θ+(c n).im*Real.sin θ
          = (c n*Complex.exp ((-θ : ℝ)*Complex.I)).re := by
        intro θ
        rw [show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; ring]
        rw [show (-(θ:ℂ))*Complex.I = ((-θ : ℝ) : ℂ)*Complex.I by push_cast; ring]
        rw [Complex.exp_mul_I]
        simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,
          Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.cos_ofReal_im,
          Complex.sin_ofReal_im,Real.cos_neg,Real.sin_neg,Complex.I_re,Complex.I_im]
        ring
      have hsum_eq : ∑ k ∈ Finset.range p.d,(Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))
            * F.Aphi (Real.log n)*((c n).re*Real.cos (p.tau k*Real.log n)
              + (c n).im*Real.sin (p.tau k*Real.log n))
          = (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*(F.Aphi (Real.log n)
              * (c n*∑ k ∈ Finset.range p.d,
                  Complex.exp ((-(p.tau k*Real.log n) : ℝ)*Complex.I)).re) := by
        rw [Finset.mul_sum,Complex.re_sum]
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hre (p.tau k*Real.log n)]
        ring
      rw [hsum_eq,abs_mul,abs_of_nonneg ha]
      gcongr
      have hy : Real.log 2≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn2)
      have hA0 := hF.Aphi_nonneg (Real.log n)
      calc |F.Aphi (Real.log n)*(c n*∑ k ∈ Finset.range p.d,
              Complex.exp ((-(p.tau k*Real.log n) : ℝ)*Complex.I)).re|
          = F.Aphi (Real.log n)*|(c n*∑ k ∈ Finset.range p.d,
              Complex.exp ((-(p.tau k*Real.log n) : ℝ)*Complex.I)).re| := by
            rw [abs_mul,abs_of_nonneg hA0]
        _≤ F.Aphi (Real.log n)*‖∑ k ∈ Finset.range p.d,
              Complex.exp ((-(p.tau k*Real.log n) : ℝ)*Complex.I)‖ := by
            gcongr
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul]
            calc ‖c n‖ * ‖∑ k ∈ Finset.range p.d,
                  Complex.exp ((-(p.tau k*Real.log n) : ℝ)*Complex.I)‖
                ≤ 1*‖∑ k ∈ Finset.range p.d,
                    Complex.exp ((-(p.tau k*Real.log n) : ℝ)*Complex.I)‖ := by
                  gcongr
                  exact hc.norm_le n
              _ = _ := one_mul _
        _≤ p.L ^ 2 / (2*Real.log 2) := Aphi_mul_norm_tauKernel_le hF hy
  calc 2*|∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,∑ k ∈ Finset.range p.d,
          (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*F.Aphi (Real.log n)
          * ((c n).re*Real.cos (p.tau k*Real.log n)
            + (c n).im*Real.sin (p.tau k*Real.log n))|
      ≤ 2*∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,|∑ k ∈ Finset.range p.d,
          (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*F.Aphi (Real.log n)
          * ((c n).re*Real.cos (p.tau k*Real.log n)
            + (c n).im*Real.sin (p.tau k*Real.log n))| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _≤2*∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
          (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))*(p.L ^ 2 / (2*Real.log 2)) := by
        gcongr with n hn
        exact hterm n hn
    _ = p.L ^ 2 / Real.log 2*∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,
          (Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ)) := by
        rw [← Finset.sum_mul]
        field_simp
end TraceChi
set_option maxHeartbeats 4000000 in
theorem prop_trace_chi (hΓq : GammaFactsChi κ q) (hcheb : ChebyshevMertens)
    (hc : CoeffOK q c) (hlam : 0 < lam∧ lam≤1) (A : ℝ) (hq : 1≤ q) :
    ∃ C : ℝ,EventuallyAtCore cϱ lam (fun p F => ∀ N : ℝ,
      |N - p.T / (2*Real.pi)*ell1q q p.T| ≤ A*Real.log p.T →
      |trGtChiA κ q c p F - F.a*p.L*N| ≤ C*(p.L*Real.sqrt p.X)) := by
  obtain ⟨K,hK0,hK⟩ := muq_increment_bound hΓq hq
  obtain ⟨x₀,hx₀⟩ := hcheb.cheb1b
  obtain ⟨Cml,T₁,hCml0,hCml⟩ := muq_abs_le κ q hΓq hq
  obtain ⟨τ₀,hτ₀0,hτ₀⟩ := muq_nonneg_eventually hΓq hq
  obtain ⟨Cμ,T₂,hCμ⟩ := hΓq.int_mu
  refine ⟨K*(16+2*cϱ+2*cϱ ^ 2)+4*π*Cml / lam+5+|Cμ| + 8*|A| / lam,
    max (max T₁ 4) (max (2*π*Real.exp (|x₀| / lam)) (max (τ₀+1) (max T₂ 1))),
    fun p F hplam hT hF => ?_⟩
  intro N hN
  have hTa : max T₁ 4≤ p.T := (le_max_left _ _).trans hT
  have hTb : max (2*π*Real.exp (|x₀| / lam)) (max (τ₀+1) (max T₂ 1))≤ p.T :=
    (le_max_right _ _).trans hT
  have hT₁' : T₁≤ p.T := (le_max_left _ _).trans hTa
  have hT4 : 4≤ p.T := (le_max_right _ _).trans hTa
  have hTx : 2*π*Real.exp (|x₀| / lam)≤ p.T := (le_max_left _ _).trans hTb
  have hTτ : τ₀+1≤ p.T := ((le_max_left _ _).trans (le_max_right _ _)).trans hTb
  have hT2 : T₂≤ p.T := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hTb
  have hT0 : (0:ℝ) < p.T := by linarith
  have hL := hF.L_pos
  have hL8 := hF.eight_le_L
  have hc4 := hF.four_le_cϱ
  have hc0 : (0:ℝ)≤ cϱ := by linarith
  have hlam0 : 0 < p.lam := hplam ▸ hlam.1
  have hX : x₀≤ p.X := Setting.le_X_of_T hlam0 (by rw [hplam]; exact hTx)
  have hX1 : 1≤ Real.sqrt p.X := by
    rw [Real.le_sqrt' one_pos,one_pow]
    exact Real.one_le_exp hL.le |>.trans_eq rfl
  have hsX : 0≤ Real.sqrt p.X := Real.sqrt_nonneg _
  have hh0 : 0 < p.h := by
    simp only [Setting.h]
    positivity
  have hl1 : (1:ℝ)≤ Zeta23.l p.T := hF.one_le_l
  have ha1 := hF.a_le_one
  have ha0 := hF.a_pos.le
  set I₁ := ∫ r,F.phiHat r ^ 2*|r| with hI₁def
  set I₂ := ∫ r,F.phiHat r ^ 2*r ^ 2 with hI₂def
  have hI₁0 : 0≤ I₁ := MeasureTheory.integral_nonneg fun r => by positivity
  have hI₂0 : 0≤ I₂ := MeasureTheory.integral_nonneg fun r => by positivity
  have hI₁ : I₁≤8+2*cϱ*p.L := by
    refine hF.integral_phiHat_sq_mul_abs_le.trans ?_
    have h1 : Real.log (cϱ*p.L / (4*p.w))≤ cϱ*p.L / (4*p.w) :=
      Real.log_le_self (by have := hF.one_le_w; positivity)
    have h2 : cϱ*p.L / (4*p.w)≤ cϱ*p.L / 4 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      linarith [hF.one_le_w]
    linarith
  have hI₂ : I₂≤8+2*cϱ ^ 2 := by
    refine hF.integral_phiHat_sq_mul_sq_le.trans ?_
    have h3 : (cϱ / p.w) ^ 2≤ cϱ ^ 2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (by nlinarith [hF.one_le_w])
    linarith
  have hsumFin : ∑ k : Fin p.d,GentryChiA κ q c p F k k
      = ∑ k ∈ Finset.range p.d,GentryChiA κ q c p F k k :=
    Fin.sum_univ_eq_sum_range (fun k => GentryChiA κ q c p F k k) p.d
  have hτg : ∀ k ∈ Finset.range p.d,p.T≤ p.tau k∧ p.tau k≤2*p.T := fun k hk =>
    p.tau_mem hL hT0.le hk
  set Gμ : ℕ → ℝ := fun k => ∫ r,F.phiHat r ^ 2*muq κ q (p.tau k+r) with hGμ
  set GP : ℕ → ℝ := fun k => ∫ r,F.phiHat r ^ 2*PXc c p.X (p.tau k+r) with hGP
  have hdecomp : ∑ k ∈ Finset.range p.d,GentryChiA κ q c p F k k
      = ∑ k ∈ Finset.range p.d,Gμ k+∑ k ∈ Finset.range p.d,GP k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact GentryChiA_diag_eq hΓq hq hF.toCoreW hc k (by linarith [(hτg k hk).1])
  have h1 : |∑ k ∈ Finset.range p.d,Gμ k - 2*π*F.a*p.L*∑ k ∈ Finset.range p.d,
      muq κ q (p.tau k)| ≤ p.d*(K*(I₁+I₂) / p.T) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hbd : ∀ k ∈ Finset.range p.d,|Gμ k - 2*π*F.a*p.L*muq κ q (p.tau k)|
        ≤ K*(I₁+I₂) / p.T := by
      intro k hk
      have ht2 : 2≤ p.tau k := by linarith [(hτg k hk).1]
      refine (muq_part_bound hΓq hq hF.toCoreW hK0 hK ht2).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hT0 (hτg k hk).1
    refine (Finset.sum_le_sum hbd).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hhT : p.h≤ p.T := by
    simp only [Setting.h]
    rw [div_le_iff₀ hL]
    nlinarith [Real.pi_lt_four]
  have hh1 : p.h≤1 := by
    simp only [Setting.h]
    rw [div_le_one hL]
    nlinarith [Real.pi_lt_four]
  have h2 : |2*π*F.a*p.L*∑ k ∈ Finset.range p.d,muq κ q (p.tau k)
      - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ|
      ≤ 4*π*Cml*p.L*Zeta23.l p.T := by
    have hR := riemann_sum_monotone (μ := muq κ q) (T := p.T) hh0 hhT
      (hΓq.monotoneOn.mono (fun x hx => by
        simp only [Set.mem_Ici] at hx ⊢
        linarith))
      (fun x hx => hτ₀ x (by linarith))
    rw [← p.d_eq_floor hL] at hR
    have hsum2 : ∑ k ∈ Finset.range p.d,muq κ q (p.tau k)
        = ∑ k ∈ Finset.range p.d,muq κ q (p.T+k*p.h) := by
      refine Finset.sum_congr rfl fun k _ => by rw [Setting.tau_natCast]
    rw [hsum2]
    have hid : 2*π*F.a*p.L*∑ k ∈ Finset.range p.d,muq κ q (p.T+k*p.h)
        - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ
        = F.a*p.L ^ 2*(p.h*∑ k ∈ Finset.range p.d,muq κ q (p.T+k*p.h)
            - ∫ τ in p.T..(2*p.T),muq κ q τ) := by
      simp only [Setting.h]
      field_simp
    rw [hid,abs_mul,abs_of_nonneg (by positivity)]
    have hμ2T : muq κ q (2*p.T)≤ Cml*Zeta23.l p.T := by
      have hv := hCml p hT₁' (2*p.T) ⟨by linarith,le_rfl⟩
      exact (le_abs_self _).trans hv
    have hμ2T0 : 0≤ muq κ q (2*p.T) := hτ₀ _ (by linarith)
    calc F.a*p.L ^ 2*|p.h*∑ k ∈ Finset.range p.d,muq κ q (p.T+k*p.h)
          - ∫ τ in p.T..(2*p.T),muq κ q τ|
        ≤ F.a*p.L ^ 2*(2*p.h*muq κ q (2*p.T)) := by gcongr
      _≤1*p.L ^ 2*(2*p.h*(Cml*Zeta23.l p.T)) := by gcongr
      _ = 4*π*Cml*p.L*Zeta23.l p.T := by
          simp only [Setting.h]
          field_simp
          ring
  have h4 : |∑ k ∈ Finset.range p.d,GP k| ≤ p.L ^ 2 / Real.log 2*(3*Real.sqrt p.X) := by
    refine (sum_P_part_chi_bound hF.toCoreW hc).trans ?_
    have hconv : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,(Λ n : ℝ)*(n : ℝ) ^ (-(1/2 : ℝ))
        = ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊,Λ n / Real.sqrt n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : 0 < n := (Finset.mem_Ioc.1 hn).1
      rw [Real.rpow_neg (Nat.cast_nonneg n),← Real.sqrt_eq_rpow,div_eq_mul_inv]
    rw [hconv]
    have hnn : (0:ℝ)≤ p.L ^ 2 / Real.log 2 := by
      have hlog2'' : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
      positivity
    exact mul_le_mul_of_nonneg_left (hx₀ p.X hX) hnn
  have hcomb : |∑ k ∈ Finset.range p.d,GentryChiA κ q c p F k k
      - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ|
      ≤ p.d*(K*(I₁+I₂) / p.T)+4*π*Cml*p.L*Zeta23.l p.T
        + p.L ^ 2 / Real.log 2*(3*Real.sqrt p.X) := by
    rw [hdecomp]
    calc |∑ k ∈ Finset.range p.d,Gμ k+∑ k ∈ Finset.range p.d,GP k
          - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ|
        = |(∑ k ∈ Finset.range p.d,Gμ k
            - 2*π*F.a*p.L*∑ k ∈ Finset.range p.d,muq κ q (p.tau k))
          + (2*π*F.a*p.L*∑ k ∈ Finset.range p.d,muq κ q (p.tau k)
            - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ)
          + ∑ k ∈ Finset.range p.d,GP k| := by ring_nf
      _≤|∑ k ∈ Finset.range p.d,Gμ k
            - 2*π*F.a*p.L*∑ k ∈ Finset.range p.d,muq κ q (p.tau k)|
          + |2*π*F.a*p.L*∑ k ∈ Finset.range p.d,muq κ q (p.tau k)
            - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ|
          + |∑ k ∈ Finset.range p.d,GP k| := abs_add_three _ _ _
      _≤_ := by linarith
  set S := p.L*Real.sqrt p.X with hS
  have hS8 : 8≤ S := by nlinarith
  have hS1 : 1≤ S := by linarith
  have hS0 : 0≤ S := by linarith
  have hLS : p.L≤ S := by nlinarith
  have hlX : Zeta23.l p.T≤2 / lam*Real.sqrt p.X := by
    have he : Real.sqrt p.X = Real.exp (p.lam*Zeta23.l p.T / 2) := by
      rw [show p.X = Real.exp (p.L) from rfl,← Real.exp_half]
      rfl
    rw [he,div_mul_eq_mul_div,le_div_iff₀ hlam.1]
    have h1 := Real.add_one_le_exp (p.lam*Zeta23.l p.T / 2)
    rw [hplam] at *
    nlinarith [hlam.1]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2' : (0:ℝ) < Real.log 2 := by linarith
  have hd : (p.d : ℝ)≤ p.L*p.T / (2*π) := p.d_le (by positivity)
  have hπ1 : (1:ℝ)≤2*π := by nlinarith [Real.pi_gt_three]
  have t1 : (p.d : ℝ)*(K*(I₁+I₂) / p.T)
      ≤ p.L*(K*(16+2*cϱ+2*cϱ ^ 2)*S) := by
    have e1 : (p.d : ℝ)*(K*(I₁+I₂) / p.T)
        ≤ p.L*p.T / (2*π)*(K*(I₁+I₂) / p.T) := by
      gcongr
    have e2 : p.L*p.T / (2*π)*(K*(I₁+I₂) / p.T)
        = p.L*(K*(I₁+I₂)) / (2*π) := by
      field_simp
    have e3 : I₁+I₂≤(16+2*cϱ+2*cϱ ^ 2)*p.L := by
      have u1 : (16:ℝ)≤16*p.L := by nlinarith
      have u3 : 2*cϱ ^ 2≤2*cϱ ^ 2*p.L := by nlinarith [sq_nonneg cϱ]
      nlinarith
    calc (p.d : ℝ)*(K*(I₁+I₂) / p.T)≤ p.L*(K*(I₁+I₂)) / (2*π) := by
          rw [← e2]
          exact e1
      _≤ p.L*(K*(I₁+I₂)) := by
          apply div_le_self (by positivity)
          exact hπ1
      _≤ p.L*(K*((16+2*cϱ+2*cϱ ^ 2)*p.L)) := by gcongr
      _ = p.L*(K*(16+2*cϱ+2*cϱ ^ 2))*p.L := by ring
      _≤ p.L*(K*(16+2*cϱ+2*cϱ ^ 2))*S := by
          have hnn : (0:ℝ)≤ p.L*(K*(16+2*cϱ+2*cϱ ^ 2)) := by positivity
          exact mul_le_mul_of_nonneg_left hLS hnn
      _ = p.L*(K*(16+2*cϱ+2*cϱ ^ 2)*S) := by ring
  have t2 : 4*π*Cml*p.L*Zeta23.l p.T≤ p.L*(4*π*Cml / lam*S) := by
    have e1 : Zeta23.l p.T≤ S / lam := by
      rw [le_div_iff₀ hlam.1]
      calc Zeta23.l p.T*lam≤(2 / lam*Real.sqrt p.X)*lam := by
            gcongr
            exact hlam.1.le
        _ = 2*Real.sqrt p.X := by
            have hne := hlam.1.ne'
            field_simp
        _≤ p.L*Real.sqrt p.X := by
            exact mul_le_mul_of_nonneg_right (by linarith) hsX
        _ = S := hS.symm
    calc 4*π*Cml*p.L*Zeta23.l p.T≤4*π*Cml*p.L*(S / lam) := by
          gcongr
      _ = p.L*(4*π*Cml / lam*S) := by
          have hne := hlam.1.ne'
          field_simp
  have t4 : p.L ^ 2 / Real.log 2*(3*Real.sqrt p.X)≤ p.L*(5*S) := by
    have e1 : p.L ^ 2 / Real.log 2*(3*Real.sqrt p.X) = p.L*((3 / Real.log 2)*S) := by
      rw [hS]
      field_simp
    rw [e1]
    gcongr
    rw [div_le_iff₀ hlog2']
    nlinarith
  have hmu_form : |trGtChiA κ q c p F - F.a*p.L*∫ τ in p.T..(2*p.T),muq κ q τ|
      ≤ (K*(16+2*cϱ+2*cϱ ^ 2)+4*π*Cml / lam+5)*S := by
    have htr : trGtChiA κ q c p F - F.a*p.L*∫ τ in p.T..(2*p.T),muq κ q τ
        = p.L⁻¹*(∑ k ∈ Finset.range p.d,GentryChiA κ q c p F k k
            - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ) := by
      simp only [trGtChiA,hsumFin]
      field_simp
    rw [htr,abs_mul,abs_of_pos (inv_pos.2 hL)]
    calc p.L⁻¹*|∑ k ∈ Finset.range p.d,GentryChiA κ q c p F k k
          - F.a*p.L ^ 2*∫ τ in p.T..(2*p.T),muq κ q τ|
        ≤ p.L⁻¹*(p.L*(K*(16+2*cϱ+2*cϱ ^ 2)*S)
            + p.L*(4*π*Cml / lam*S)+p.L*(5*S)) := by
          gcongr
          refine hcomb.trans ?_
          linarith
      _ = (K*(16+2*cϱ+2*cϱ ^ 2)+4*π*Cml / lam+5)*S := by
          field_simp
  have hT1' : (1:ℝ)≤ p.T := by linarith
  have hμint := hCμ p.T hT2
  have e2' : |F.a*p.L*((∫ τ in p.T..(2*p.T),muq κ q τ) - p.T*ell1q q p.T / (2*π))|
      ≤ |Cμ| * S := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha0 hL.le)]
    have hi : |(∫ τ in p.T..(2*p.T),muq κ q τ) - p.T*ell1q q p.T / (2*π)| ≤ |Cμ| := by
      refine hμint.trans ?_
      calc Cμ / p.T≤|Cμ| / p.T := by gcongr; exact le_abs_self _
        _≤|Cμ| / 1 := by
            apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos
            exact hT1'
        _ = |Cμ| := div_one _
    calc F.a*p.L*|(∫ τ in p.T..(2*p.T),muq κ q τ) - p.T*ell1q q p.T / (2*π)|
        ≤ 1*p.L*|Cμ| := by gcongr
      _ = p.L*|Cμ| := by ring
      _≤ S*|Cμ| := mul_le_mul_of_nonneg_right hLS (abs_nonneg _)
      _ = |Cμ| * S := by ring
  have e3' : |F.a*p.L*(p.T*ell1q q p.T / (2*π) - N)| ≤ 8*|A| / lam*S := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg ha0 hL.le),abs_sub_comm]
    have hlogT : Real.log p.T≤ Zeta23.l p.T+3 := by
      have e1 : Zeta23.l p.T = Real.log p.T - Real.log (2*π) := by
        rw [Zeta23.l,Real.log_div (ne_of_gt hT0) (by positivity)]
      have hlog2π : Real.log (2*π)≤3 := by
        rw [show (3:ℝ) = Real.log (Real.exp 3) by rw [Real.log_exp]]
        apply Real.log_le_log (by nlinarith [Real.pi_gt_three])
        have he1 := Real.exp_one_gt_d9
        have he3 : Real.exp 3 = Real.exp 1*Real.exp 1*Real.exp 1 := by
          rw [← Real.exp_add,← Real.exp_add]
          norm_num
        have hp2 : (7.3:ℝ)≤ Real.exp 1*Real.exp 1 := by nlinarith
        have hp3 : (19:ℝ)≤ Real.exp 1*Real.exp 1*Real.exp 1 := by nlinarith
        rw [he3]
        nlinarith [Real.pi_lt_four]
      linarith
    have hwin : |N - p.T*ell1q q p.T / (2*π)| ≤ |A| * (Zeta23.l p.T+3) := by
      rw [show p.T*ell1q q p.T / (2*π) = p.T / (2*π)*ell1q q p.T by ring]
      refine hN.trans ?_
      have hlogT0 : (0:ℝ)≤ Real.log p.T := Real.log_nonneg hT1'
      calc A*Real.log p.T≤|A| * Real.log p.T :=
            mul_le_mul_of_nonneg_right (le_abs_self A) hlogT0
        _≤|A| * (Zeta23.l p.T+3) := mul_le_mul_of_nonneg_left hlogT (abs_nonneg A)
    calc F.a*p.L*|N - p.T*ell1q q p.T / (2*π)|
        ≤ 1*p.L*(|A| * (Zeta23.l p.T+3)) := by gcongr
      _ = p.L*(|A| * (Zeta23.l p.T+3)) := by ring
      _≤ p.L*(|A| * (4*Zeta23.l p.T)) := by
          gcongr
          linarith
      _≤ p.L*(|A| * (4*(2 / lam*Real.sqrt p.X))) := by gcongr
      _ = 8*|A| / lam*(p.L*Real.sqrt p.X) := by
          have hne := hlam.1.ne'
          field_simp
          ring
      _ = 8*|A| / lam*S := by rw [hS]
  calc |trGtChiA κ q c p F - F.a*p.L*N|
      = |(trGtChiA κ q c p F - F.a*p.L*∫ τ in p.T..(2*p.T),muq κ q τ)
          + F.a*p.L*((∫ τ in p.T..(2*p.T),muq κ q τ) - p.T*ell1q q p.T / (2*π))
          + F.a*p.L*(p.T*ell1q q p.T / (2*π) - N)| := by ring_nf
    _≤|trGtChiA κ q c p F - F.a*p.L*∫ τ in p.T..(2*p.T),muq κ q τ|
          + |F.a*p.L*((∫ τ in p.T..(2*p.T),muq κ q τ) - p.T*ell1q q p.T / (2*π))|
          + |F.a*p.L*(p.T*ell1q q p.T / (2*π) - N)| := abs_add_three _ _ _
    _≤(K*(16+2*cϱ+2*cϱ ^ 2)+4*π*Cml / lam+5+|Cμ| + 8*|A| / lam)*S := by
        linarith [hmu_form,e2',e3']
end ThmE
end Zeta23
end
end

-- Zeta23.PrimeSideB.Concrete
section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace Params
variable (P : Params) (T : ℝ)
def toSetting : PrimeSide.Setting := ⟨T,P.lam,P.w⟩
def localFun : PrimeSide.LocalFun := ⟨P.phiHatR T,P.PhiR T,P.Aphi T,P.g T,P.a T,P.b T⟩
end Params
namespace PrimeSide
variable (P : Params) (T : ℝ)
variable {P}
end PrimeSide
end Zeta23
end
end

-- Zeta23.Taper.Params
section
open Complex MeasureTheory Real Set Filter Topology
namespace Zeta23
namespace Params
variable (P : Params) (T : ℝ)
variable {P T}
theorem w_pos (hP : P.Valid) : 0 < P.w := lt_of_lt_of_le one_pos hP.one_le_w
theorem two_w_le (hwL : 8*P.w≤ P.L T) (hP : P.Valid) : 2*P.w≤ P.L T := by
  linarith [hP.one_le_w]
section
variable (hP : P.Valid)
include hP
theorem phi_nonneg (u : ℝ) : 0≤ P.phi T u := Taper.phi_nonneg hP.taper u
theorem phi_le_one (u : ℝ) : P.phi T u≤1 := Taper.phi_le_one hP.taper u
theorem phi_eq_zero {u : ℝ} (hu : P.L T / 2≤|u|) : P.phi T u = 0 :=
  Taper.phi_eq_zero hP.taper (w_pos hP) hu
theorem phi_eq_one {u : ℝ} (hu : |u| ≤ P.L T / 2 - P.w) : P.phi T u = 1 :=
  Taper.phi_eq_one hP.taper (w_pos hP) hu
theorem phi_hasCompactSupport : HasCompactSupport (P.phi T) :=
  Taper.phi_hasCompactSupport hP.taper (w_pos hP)
theorem phi_support_subset : Function.support (P.phi T) ⊆ Icc (-(P.L T / 2)) (P.L T / 2) :=
  Taper.phi_support_subset hP.taper (w_pos hP)
end
section
variable (hP : P.Valid) (hwL : 8*P.w≤ P.L T)
include hP hwL
theorem phi_contDiff : ContDiff ℝ 3 (P.phi T) :=
  Taper.phi_contDiff hP.taper (w_pos hP) (two_w_le hwL hP)
theorem phi_continuous : Continuous (P.phi T) :=
  Taper.phi_continuous hP.taper (w_pos hP) (two_w_le hwL hP)
theorem b_le_a : P.b T≤ P.a T := Taper.bConst_le_aConst hP.taper (w_pos hP) (two_w_le hwL hP)
theorem a_le_one : P.a T≤1 := Taper.aConst_le_one hP.taper (w_pos hP) (two_w_le hwL hP)
end
end Params
end Zeta23
end

-- Zeta23.Taper.Fourier
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform ComplexConjugate
namespace Zeta23
theorem integral_ofReal_C (f : ℝ → ℝ) : ∫ x,(f x : ℂ) = ((∫ x,f x : ℝ) : ℂ) := integral_ofReal
theorem integral_conj_C (f : ℝ → ℂ) : ∫ x,conj (f x) = conj (∫ x,f x) := integral_conj
theorem integral_re_C {f : ℝ → ℂ} (hf : Integrable f) : ∫ x,(f x).re = (∫ x,f x).re :=
  integral_re hf
namespace Taper
section Generic
variable {v : ℝ → ℝ}
theorem conj_paperFT_ofReal (v : ℝ → ℝ) (z : ℂ) :
    conj (paperFT (fun u => (v u : ℂ)) z) = paperFT (fun u => (v u : ℂ)) (-conj z) := by
  rw [paperFT_def,paperFT_def,← integral_conj_C]
  congr 1 with u
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj]
  congr 2
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring
theorem paperFT_neg_of_even (hv : ∀ u,v (-u) = v u) (z : ℂ) :
    paperFT (fun u => (v u : ℂ)) (-z) = paperFT (fun u => (v u : ℂ)) z := by
  rw [paperFT_def,paperFT_def]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1 with u
  rw [hv]
  congr 1
  push_cast
  ring_nf
theorem paperFT_ofReal_eq_re (hv : ∀ u,v (-u) = v u) (r : ℝ) :
    paperFT (fun u => (v u : ℂ)) r = ((paperFT (fun u => (v u : ℂ)) r).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [conj_paperFT_ofReal,Complex.conj_ofReal,paperFT_neg_of_even hv]
theorem contDiff_paperFT_ofReal {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ∞) : ContDiff ℝ n (fun r : ℝ => paperFT f r) := by
  have h1 : ContDiff ℝ n (𝓕 f) := by
    apply Real.contDiff_fourier
    intro k _
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact hs.norm.mul_left
  have h2 : (fun r : ℝ => paperFT f r) = fun r => 𝓕 f (-r / (2*π)) :=
    funext (paperFT_ofReal_eq_fourier f)
  rw [h2]
  exact h1.comp (by fun_prop)
theorem contDiff_re_paperFT_ofReal {f : ℝ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ℕ∞) : ContDiff ℝ n (fun r : ℝ => (paperFT f r).re) :=
  Complex.reCLM.contDiff.comp (contDiff_paperFT_ofReal hf hs n)
theorem integrable_of_abs_mul_one_add_sq_le {h : ℝ → ℝ} (hc : Continuous h) {K : ℝ}
    (hK : ∀ r,|h r| * (1+r ^ 2)≤ K) : Integrable h := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul K) hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun r => ?_
  have hpos : 0 < 1+r ^ 2 := by positivity
  rw [Real.norm_eq_abs,← div_eq_mul_inv,le_div_iff₀ hpos]
  exact hK r
theorem integrable_re_paperFT_sq_and {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : ∀ u,f u ≠ 0 → |u| ≤ Λ) :
    Integrable (fun r : ℝ => (paperFT f r).re ^ 2) ∧
      Integrable (fun r : ℝ => (paperFT f r).re ^ 2*|r|) := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hcs
  set C₀ : ℝ := ∫ u,‖f u‖
  set C₂ : ℝ := ∫ u,‖deriv (deriv f) u‖
  set K : ℝ := C₀+C₂
  have hG : ∀ r : ℝ,‖paperFT f r‖ ≤ C₀ := by
    intro r
    simpa using norm_paperFT_le hfi hsupp (r : ℂ)
  have hG2 : ∀ r : ℝ,‖paperFT f r‖ * r ^ 2≤ C₂ := by
    intro r
    have := norm_paperFT_mul_sq_le hf hsupp (r : ℂ)
    simpa [sq_abs] using this
  have hGK : ∀ r : ℝ,‖paperFT f r‖ * (1+r ^ 2)≤ K := by
    intro r
    have := hG r; have := hG2 r
    simp only [K]; nlinarith
  have hGr : ∀ r : ℝ,‖paperFT f r‖ * |r| ≤ K := by
    intro r
    refine le_trans ?_ (hGK r)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [abs_nonneg r,sq_abs r]
  have hre : ∀ r : ℝ,(paperFT f r).re ^ 2≤‖paperFT f r‖ ^ 2 := fun r =>
    sq_le_sq' (by linarith [abs_le.mp (Complex.abs_re_le_norm (paperFT f r))])
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hC₀ : 0≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hcont : Continuous fun r : ℝ => (paperFT f r).re :=
    (contDiff_re_paperFT_ofReal hf.continuous hcs 0).continuous
  constructor
  · apply integrable_of_abs_mul_one_add_sq_le (by fun_prop) (K := C₀*K)
    intro r
    rw [abs_of_nonneg (sq_nonneg _)]
    calc (paperFT f r).re ^ 2*(1+r ^ 2)
        ≤ ‖paperFT f r‖ ^ 2*(1+r ^ 2) := mul_le_mul_of_nonneg_right (hre r) (by positivity)
      _ = ‖paperFT f r‖ * (‖paperFT f r‖ * (1+r ^ 2)) := by ring
      _≤ C₀*K := mul_le_mul (hG r) (hGK r) (by positivity) hC₀
  · apply integrable_of_abs_mul_one_add_sq_le (by fun_prop) (K := K*K)
    intro r
    rw [abs_of_nonneg (by positivity)]
    calc (paperFT f r).re ^ 2*|r| * (1+r ^ 2)
        ≤ ‖paperFT f r‖ ^ 2*|r| * (1+r ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hre r) (abs_nonneg r))
            (by positivity)
      _ = (‖paperFT f r‖ * |r|)*(‖paperFT f r‖ * (1+r ^ 2)) := by ring
      _≤ K*K := mul_le_mul (hGr r) (hGK r) (by positivity) (le_trans (by positivity) (hGr r))
theorem ofReal_autocorr_eq_convolution (hv : ∀ u,v (-u) = v u) :
    (fun y => (Params.autocorr v y : ℂ)) =
      convolution (fun u => (v u : ℂ)) (fun u => (v u : ℂ)) (ContinuousLinearMap.mul ℂ ℂ)
        volume := by
  funext y
  rw [convolution_def,Params.autocorr,← integral_ofReal_C,← integral_neg_eq_self]
  congr 1 with t
  rw [hv,ContinuousLinearMap.mul_apply',neg_add_eq_sub]
  push_cast
  ring
theorem autocorr_continuous_of_even (hv : ∀ u,v (-u) = v u) (hc : Continuous v)
    (hs : HasCompactSupport v) : Continuous (Params.autocorr v) := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have : Continuous (fun y => (Params.autocorr v y : ℂ)) := by
    rw [ofReal_autocorr_eq_convolution hv]
    exact hsC.continuous_convolution_right (ContinuousLinearMap.mul ℂ ℂ)
      (hcC.locallyIntegrable) hcC
  simpa [Function.comp_def] using Complex.continuous_re.comp this
theorem autocorr_integrable_of_even (hv : ∀ u,v (-u) = v u) (hc : Continuous v)
    (hs : HasCompactSupport v) : Integrable (Params.autocorr v) := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable (fun u => (v u : ℂ)) := hcC.integrable_of_hasCompactSupport hsC
  have : Integrable (fun y => (Params.autocorr v y : ℂ)) := by
    rw [ofReal_autocorr_eq_convolution hv]
    exact hiC.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hiC
  simpa using this.re
theorem paperFT_autocorr (hv : ∀ u,v (-u) = v u) (hc : Continuous v) (hs : HasCompactSupport v)
    (r : ℝ) :
    paperFT (fun y => (Params.autocorr v y : ℂ)) r = (paperFT (fun u => (v u : ℂ)) r) ^ 2 := by
  have hsC : HasCompactSupport (fun u => (v u : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcC : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable (fun u => (v u : ℂ)) := hcC.integrable_of_hasCompactSupport hsC
  rw [ofReal_autocorr_eq_convolution hv,paperFT_ofReal_eq_fourier,paperFT_ofReal_eq_fourier,
    Real.fourier_mul_convolution_eq hiC hiC,sq]
theorem integral_mul_cos_of_paperFT_eq {A G : ℝ → ℝ} (hA : Continuous A) (hAi : Integrable A)
    (hG : Integrable G) (hFT : ∀ r : ℝ,paperFT (fun u => (A u : ℂ)) r = (G r : ℂ)) (y : ℝ) :
    ∫ r,G r*Real.cos (r*y) = 2*π*A y := by
  have hπ : (0 : ℝ) < 2*π := by positivity
  set Ac : ℝ → ℂ := fun u => (A u : ℂ) with hAc
  have hF' : ∀ ξ : ℝ,𝓕 Ac ξ = (G (-(2*π)*ξ) : ℂ) := by
    intro ξ
    rw [fourier_eq_paperFT,← hFT]
    congr 1
    push_cast
    ring
  have hF : 𝓕 Ac = fun ξ : ℝ => (G (-(2*π)*ξ) : ℂ) := funext hF'
  have hFi : Integrable (𝓕 Ac) := by
    rw [hF]
    exact (hG.comp_mul_left' (by linarith : -(2*π) ≠ 0)).ofReal
  have e1 : 𝓕⁻ (𝓕 Ac) y = Ac y :=
    hAi.ofReal.fourierInv_fourier_eq hFi (Complex.continuous_ofReal.comp hA).continuousAt
  set g : ℝ → ℂ := fun r => (G r : ℂ)*cexp ((-(y*r) : ℝ)*I) with hg
  have hgc : Continuous fun r : ℝ => cexp ((-(y*r) : ℝ)*I) := by fun_prop
  have hgi : Integrable g := by
    refine (hG.ofReal (𝕜 := ℂ)).norm.mono'
      ((hG.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul hgc.aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    simp only [hg,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact le_rfl
  have e2 : 𝓕⁻ (𝓕 Ac) y = ∫ ξ,g (-(2*π)*ξ) := by
    rw [fourierInv_eq_fourier_neg,fourier_eq_paperFT,paperFT_def]
    congr 1 with ξ
    rw [hF']
    simp only [hg]
    congr 2
    push_cast
    ring
  have e3 : (∫ r,g r).re = ∫ r,G r*Real.cos (r*y) := by
    rw [← integral_re_C hgi]
    congr 1 with r
    simp only [hg,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,Real.cos_neg,mul_comm y r]
  have habs : |(-(2*π))⁻¹| = (2*π)⁻¹ := by
    rw [abs_inv,abs_neg,abs_of_pos hπ]
  have e2b : (∫ ξ,g (-(2*π)*ξ)) = ((2*π)⁻¹ : ℝ) • ∫ r,g r := by
    have := Measure.integral_comp_mul_left g (-(2*π))
    rw [habs] at this
    exact this
  have e4 : A y = (2*π)⁻¹*∫ r,G r*Real.cos (r*y) := by
    have := congrArg Complex.re (e1.symm.trans (e2.trans e2b))
    rw [Complex.smul_re,smul_eq_mul,e3] at this
    simpa [hAc] using this
  rw [e4,← mul_assoc,mul_inv_cancel₀ hπ.ne',one_mul]
end Generic
section PhigA
variable {ϱ : ℝ → ℝ} {L w : ℝ}
theorem paperFT_ofReal_zero (f : ℝ → ℝ) :
    paperFT (fun u => (f u : ℂ)) 0 = ((∫ u,f u : ℝ) : ℂ) := by
  simp only [paperFT,mul_zero,zero_mul,Complex.exp_zero,mul_one]
  exact integral_complex_ofReal
end PhigA
end Taper
end Zeta23
end

-- Zeta23.Taper
section
open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform
namespace Zeta23
namespace Params
variable {P : Params} {T : ℝ}
section
variable (hP : P.Valid) (hwL : 8*P.w≤ P.L T)
include hP hwL
theorem g_ge (y : ℝ) : max (P.L T - 2*P.w - |y|) 0≤ P.g T y :=
  Taper.g_ge hP.taper (w_pos hP) (two_w_le hwL hP) y
theorem g_le_Aphi (y : ℝ) : P.g T y≤ P.Aphi T y :=
  Taper.g_le_Aphi hP.taper (w_pos hP) (two_w_le hwL hP) y
theorem Aphi_le (y : ℝ) : P.Aphi T y≤ max (P.L T - |y|) 0 :=
  Taper.Aphi_le hP.taper (w_pos hP) (two_w_le hwL hP) y
theorem g_nonneg (y : ℝ) : 0≤ P.g T y := Taper.g_nonneg hP.taper (w_pos hP) (two_w_le hwL hP) y
theorem Aphi_nonneg (y : ℝ) : 0≤ P.Aphi T y :=
  Taper.Aphi_nonneg hP.taper (w_pos hP) (two_w_le hwL hP) y
end
end Params
end Zeta23
end

-- Zeta23.Poisson
section
open Complex MeasureTheory Real Set Filter Topology Asymptotics
open scoped FourierTransform
namespace Zeta23
namespace Poisson
theorem isBigO_of_decay {g : ℝ → ℂ} {c h C : ℝ} (hh : h ≠ 0)
    (hg : ∀ w,‖g w‖ * (1+(c - w*h) ^ 2)≤ C) :
    g =O[cocompact ℝ] fun w : ℝ => |w| ^ (-2 : ℝ) := by
  have hC : 0≤ C := le_trans (by positivity) (hg 0)
  refine IsBigO.of_bound (4*C / h ^ 2) ?_
  have hev : ∀ᶠ w : ℝ in cocompact ℝ,max 1 (2*|c| / |h|)≤‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with w hw
  rw [Real.norm_eq_abs] at hw
  have hw1 : 1≤|w| := le_trans (le_max_left _ _) hw
  have hw2 : 2*|c| / |h| ≤ |w| := le_trans (le_max_right _ _) hw
  have hhpos : 0 < |h| := abs_pos.mpr hh
  have h1 : |w| * |h| / 2≤|c - w*h| := by
    have h3 : |w*h| - |c| ≤ |c - w*h| := by
      have := abs_sub_abs_le_abs_sub (w*h) c
      rw [abs_sub_comm] at this
      exact this
    rw [abs_mul] at h3
    rw [div_le_iff₀ hhpos] at hw2
    linarith
  have h2 : (|w| * |h| / 2) ^ 2≤1+(c - w*h) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs] at this
    linarith
  have hnorm : ‖(|w| ^ (-2 : ℝ) : ℝ)‖ = (w ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (abs_nonneg _),
      Real.rpow_two,sq_abs]
  rw [hnorm]
  have hden : 0 < 1+(c - w*h) ^ 2 := by positivity
  have hq : 0 < (|w| * |h| / 2) ^ 2 := by positivity
  have hw0 : w ≠ 0 := by intro h0; rw [h0,abs_zero] at hw1; linarith
  calc ‖g w‖ ≤ C / (1+(c - w*h) ^ 2) := by rw [le_div_iff₀ hden]; exact hg w
    _≤ C / ((|w| * |h| / 2) ^ 2) := by gcongr
    _ = 4*C / h ^ 2*(w ^ 2)⁻¹ := by
      rw [div_pow,mul_pow,sq_abs,sq_abs]
      field_simp
      ring
variable (φ : ℝ → ℝ) (L T τ τ' : ℝ)
noncomputable def gInt (ξ u : ℝ) : ℂ :=
  (L : ℂ)*((φ u : ℂ)*(φ (L*ξ - u) : ℂ) *
    cexp (I*(τ*u+τ'*(L*ξ - u) - T*L*ξ)))
noncomputable def Gaux (ξ : ℝ) : ℂ := ∫ u,gInt φ L T τ τ' ξ u
variable {φ L T τ τ'}
theorem gInt_eq_zero_of_not_mem (hL : 0 < L) (hsupp : ∀ u,L / 2≤|u| → φ u = 0)
    {ξ u : ℝ} (h : ¬ (|ξ| < 1∧|u| < L / 2)) : gInt φ L T τ τ' ξ u = 0 := by
  unfold gInt
  by_cases hu : |u| < L / 2
  · have hξ : 1≤|ξ| := by
      by_contra h'
      exact h ⟨not_le.mp h',hu⟩
    have : L / 2≤|L*ξ - u| := by
      have h4 : |L*ξ| - |u| ≤ |L*ξ - u| := abs_sub_abs_le_abs_sub _ _
      rw [abs_mul,abs_of_pos hL] at h4
      nlinarith
    rw [hsupp _ this]
    simp
  · rw [hsupp u (not_lt.mp hu)]
    simp
theorem gInt_continuous (hφc : Continuous φ) :
    Continuous (Function.uncurry (gInt φ L T τ τ')) := by
  unfold gInt Function.uncurry
  fun_prop
theorem gInt_hasCompactSupport (hL : 0 < L) (hsupp : ∀ u,L / 2≤|u| → φ u = 0) :
    HasCompactSupport (Function.uncurry (gInt φ L T τ τ')) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := -(L / 2)) (b := L / 2))) ?_
  rintro ⟨ξ,u⟩ hne
  rw [Function.mem_support,Function.uncurry_apply_pair] at hne
  by_contra hmem
  apply hne (gInt_eq_zero_of_not_mem hL hsupp _)
  rintro ⟨h1,h2⟩
  apply hmem
  rw [mem_prod,mem_Icc,mem_Icc]
  exact ⟨⟨by linarith [neg_abs_le ξ],by linarith [le_abs_self ξ]⟩,
    ⟨by linarith [neg_abs_le u],by linarith [le_abs_self u]⟩⟩
theorem Gaux_continuous (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u,L / 2≤|u| → φ u = 0) : Continuous (Gaux φ L T τ τ') := by
  have : Gaux φ L T τ τ' = fun ξ => ∫ u in Icc (-(L / 2)) (L / 2),gInt φ L T τ τ' ξ u := by
    funext ξ
    unfold Gaux
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    apply gInt_eq_zero_of_not_mem hL hsupp
    rintro ⟨-,h2⟩
    apply hu
    rw [mem_Icc]
    exact ⟨by linarith [neg_abs_le u],by linarith [le_abs_self u]⟩
  rw [this]
  exact continuous_parametric_integral_of_continuous (gInt_continuous hφc) isCompact_Icc
theorem Gaux_eq_zero (hL : 0 < L) (hsupp : ∀ u,L / 2≤|u| → φ u = 0) {ξ : ℝ}
    (hξ : 1≤|ξ|) : Gaux φ L T τ τ' ξ = 0 := by
  unfold Gaux
  rw [← integral_zero]
  congr 1 with u
  apply gInt_eq_zero_of_not_mem hL hsupp
  rintro ⟨h1,-⟩
  linarith
theorem Gaux_zero (heven : ∀ u,φ (-u) = φ u) :
    Gaux φ L T τ τ' 0 = L*paperFT (fun u => ((φ u ^ 2 : ℝ) : ℂ)) ((τ - τ' : ℝ) : ℂ) := by
  unfold Gaux gInt
  rw [paperFT_def,integral_const_mul_C]
  congr 1
  congr 1 with u
  simp only [mul_zero,zero_sub,heven]
  push_cast
  ring_nf
theorem cexp_bookkeeping (hL : L ≠ 0) (ξ u w : ℝ) :
    cexp (I*(τ*u+τ'*(L*ξ - u) - T*L*ξ))*cexp (↑(-2*π*ξ*w)*I)
      = cexp (I*↑(τ - (T+w*(2*π / L)))*u)
        * cexp (I*↑(τ' - (T+w*(2*π / L)))*↑(L*ξ - u)) := by
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring
theorem fourier_Gaux (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u,L / 2≤|u| → φ u = 0) (w : ℝ) :
    𝓕 (Gaux φ L T τ τ') w
      = paperFT (fun u => (φ u : ℂ)) ((τ - (T+w*(2*π / L)) : ℝ) : ℂ)
        * paperFT (fun u => (φ u : ℂ)) ((τ' - (T+w*(2*π / L)) : ℝ) : ℂ) := by
  set α : ℝ := τ - (T+w*(2*π / L)) with hα
  set β : ℝ := τ' - (T+w*(2*π / L)) with hβ
  set J : ℝ → ℝ → ℂ := fun ξ u => cexp (↑(-2*π*ξ*w)*I)*gInt φ L T τ τ' ξ u with hJ
  have hJint : Integrable (Function.uncurry J) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry J) := by
      have := gInt_continuous (L := L) (T := T) (τ := τ) (τ' := τ') hφc
      simp only [hJ]
      apply Continuous.mul _ this
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply (gInt_hasCompactSupport (T := T) (τ := τ) (τ' := τ') hL hsupp).mono
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    simp only [hJ,Function.uncurry] at h0 ⊢
    rw [show p = (p.1,p.2) from rfl] at h0
    simp only at h0
    rw [h0,mul_zero]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have step1 : (fun ξ : ℝ => cexp (↑(-2*π*ξ*w)*I) • Gaux φ L T τ τ' ξ)
      = fun ξ => ∫ u,J ξ u := by
    funext ξ
    rw [smul_eq_mul,Gaux,hJ]
    beta_reduce
    rw [integral_const_mul_C]
  rw [step1]
  rw [integral_integral_swap hJint]
  have step3 : ∀ u : ℝ,∫ ξ,J ξ u
      = (φ u : ℂ)*cexp (I*α*u)*paperFT (fun v => (φ v : ℂ)) β := by
    intro u
    set F0 : ℝ → ℂ := fun v => (φ v : ℂ)*cexp (I*β*(v : ℂ)) with hF0
    have hpt : ∀ ξ : ℝ,J ξ u = (φ u : ℂ)*cexp (I*α*u)
        * ((L : ℂ)*((fun y : ℝ => F0 (y - u)) (L*ξ))) := by
      intro ξ
      simp only [hJ,gInt,hF0]
      have := cexp_bookkeeping (T := T) (τ := τ) (τ' := τ') hL.ne' ξ u w
      rw [← hα,← hβ] at this
      calc cexp (↑(-2*π*ξ*w)*I)*(↑L*(↑(φ u)*↑(φ (L*ξ - u))
              * cexp (I*(↑τ*↑u+↑τ'*(↑L*↑ξ - ↑u) - ↑T*↑L*↑ξ))))
          = ↑L*↑(φ u)*↑(φ (L*ξ - u))*(cexp (I*(↑τ*↑u+↑τ'*(↑L*↑ξ - ↑u)
              - ↑T*↑L*↑ξ))*cexp (↑(-2*π*ξ*w)*I)) := by ring
        _ = ↑L*↑(φ u)*↑(φ (L*ξ - u))*(cexp (I*↑α*↑u)*cexp (I*↑β*↑(L*ξ - u))) := by
              rw [this]
        _ = _ := by push_cast; ring
    have hint : ∫ ξ,J ξ u = ∫ ξ,(φ u : ℂ)*cexp (I*α*u)
        * ((L : ℂ)*((fun y : ℝ => F0 (y - u)) (L*ξ))) := by
      congr 1 with ξ; exact hpt ξ
    rw [hint,integral_const_mul_C,integral_const_mul_C,
      Measure.integral_comp_mul_left (fun y : ℝ => F0 (y - u)) L,
      integral_sub_right_eq_self F0 u,paperFT_def,abs_of_pos (inv_pos.mpr hL)]
    congr 1
    rw [← Complex.coe_smul,smul_eq_mul,← mul_assoc,ofReal_inv,
      mul_inv_cancel₀ (ofReal_ne_zero.mpr hL.ne'),one_mul]
  simp_rw [step3]
  rw [integral_mul_const_C,paperFT_def,paperFT_def]
theorem hasSum_paperFT_mul_paperFT {φ : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hφc : Continuous φ)
    (hsupp : ∀ u,L / 2≤|u| → φ u = 0) (heven : ∀ u,φ (-u) = φ u)
    (hdecay : ∃ C,∀ s : ℝ,‖paperFT (fun u => (φ u : ℂ)) s‖ * (1+s ^ 2)≤ C)
    (T τ τ' : ℝ) :
    HasSum (fun k : ℤ => paperFT (fun u => (φ u : ℂ)) ((τ - (T+k*(2*π / L)) : ℝ) : ℂ)
                        * paperFT (fun u => (φ u : ℂ)) ((τ' - (T+k*(2*π / L)) : ℝ) : ℂ))
      (L*paperFT (fun u => ((φ u ^ 2 : ℝ) : ℂ)) ((τ - τ' : ℝ) : ℂ)) := by
  obtain ⟨C,hC⟩ := hdecay
  set G := Gaux φ L T τ τ' with hG
  have hGc : Continuous G := Gaux_continuous hL hφc hsupp
  have hGO : G =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    refine IsBigO.of_bound 0 ?_
    have hev : ∀ᶠ x : ℝ in cocompact ℝ,(1 : ℝ)≤‖x‖ :=
      tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hev] with x hx
    rw [hG,Gaux_eq_zero hL hsupp (by simpa using hx)]
    simp
  have hφhat_bdd : ∀ s : ℝ,‖paperFT (fun u => (φ u : ℂ)) s‖ ≤ C := by
    intro s
    have := hC s
    have h1 : ‖paperFT (fun u => (φ u : ℂ)) s‖ * 1≤‖paperFT (fun u => (φ u : ℂ)) s‖ * (1+s ^ 2) := by
      gcongr; nlinarith
    linarith
  have hC0 : 0≤ C := le_trans (norm_nonneg _) (hφhat_bdd 0)
  have hFO : 𝓕 G =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    apply isBigO_of_decay (c := τ - T) (h := 2*π / L) (C := C*C) (by positivity)
    intro w
    rw [hG,fourier_Gaux hL hφc hsupp w,norm_mul]
    have e1 : τ - T - w*(2*π / L) = τ - (T+w*(2*π / L)) := by ring
    rw [e1]
    calc ‖paperFT (fun u => (φ u : ℂ)) ↑(τ - (T+w*(2*π / L)))‖
          * ‖paperFT (fun u => (φ u : ℂ)) ↑(τ' - (T+w*(2*π / L)))‖
          * (1+(τ - (T+w*(2*π / L))) ^ 2)
        = (‖paperFT (fun u => (φ u : ℂ)) ↑(τ - (T+w*(2*π / L)))‖
            * (1+(τ - (T+w*(2*π / L))) ^ 2))
          * ‖paperFT (fun u => (φ u : ℂ)) ↑(τ' - (T+w*(2*π / L)))‖ := by ring
      _≤ C*C := by
        apply mul_le_mul (hC _) (hφhat_bdd _) (norm_nonneg _) hC0
  have hsum : Summable fun n : ℤ => 𝓕 G n :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hFO.comp_tendsto Int.tendsto_coe_cofinite)
  have key := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hGc one_lt_two hGO hsum 0
  have lhs : ∑' n : ℤ,G (0+n) = G 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      rw [zero_add,hG,Gaux_eq_zero hL hsupp]
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
  have rhs : ∑' n : ℤ,𝓕 G n*fourier n ((0 : ℝ) : UnitAddCircle) = ∑' n : ℤ,𝓕 G n := by
    congr 1 with n
    rw [fourier_coe_apply]
    simp
  rw [lhs,rhs] at key
  have hs : HasSum (fun n : ℤ => 𝓕 G n) (G 0) := by
    rw [key]; exact hsum.hasSum
  rw [hG,Gaux_zero heven] at hs
  convert hs using 1
  funext k
  rw [fourier_Gaux hL hφc hsupp]
end Poisson
namespace Taper
variable {ϱ : ℝ → ℝ} {L w : ℝ}
end Taper
namespace Params
variable {P : Params} {T : ℝ}
variable (hP : P.Valid) (hwL : 8*P.w≤ P.L T)
include hP hwL
end Params
end Zeta23
end

-- Zeta23.ThmD.WindowCore
section
noncomputable section
open Complex MeasureTheory Real Set Filter Topology
namespace Zeta23
structure AdmWindow (v : ℝ → ℝ) (L w c : ℝ) : Prop where
  one_le_w : 1≤ w
  w8 : 8*w≤ L
  four_le_c : 4≤ c
  even : ∀ u,v (-u) = v u
  nonneg : ∀ u,0≤ v u
  le_one : ∀ u,v u≤1
  contDiff : ContDiff ℝ 2 v
  support : ∀ u,L / 2≤|u| → v u = 0
  l1_deriv : ∫ u,|deriv v u| ≤ 2
  l1_deriv_sq : ∫ u,|deriv (fun u => v u ^ 2) u| ≤ 2
  l1_deriv2 : ∫ u,|deriv (deriv v) u| ≤ c / w
  l1_deriv2_sq : ∫ u,|deriv (deriv (fun u => v u ^ 2)) u| ≤ c / w
namespace AdmWindow
section Defs
variable (v : ℝ → ℝ) (L : ℝ)
def vHat (z : ℂ) : ℂ := paperFT (fun u => (v u : ℂ)) z
def vHatR (r : ℝ) : ℝ := (vHat v r).re
def VPhi (z : ℂ) : ℂ := paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) z
def VPhiR (r : ℝ) : ℝ := (VPhi v r).re
def Av (y : ℝ) : ℝ := Params.autocorr v y
def gv (y : ℝ) : ℝ := Params.autocorr (fun u => v u ^ 2) y
def av : ℝ := L⁻¹*∫ u,v u ^ 2
def bv : ℝ := L⁻¹*∫ u,v u ^ 4
def localFun : PrimeSide.LocalFun := ⟨vHatR v,VPhiR v,Av v,gv v,av v L,bv v L⟩
end Defs
variable {v : ℝ → ℝ} {L w c : ℝ}
section Basic
variable (hW : AdmWindow v L w c)
include hW
lemma w_pos : 0 < w := lt_of_lt_of_le one_pos hW.one_le_w
lemma L_pos : 0 < L := by linarith [hW.one_le_w,hW.w8]
lemma two_w_le : 2*w≤ L := by linarith [hW.one_le_w,hW.w8]
lemma c_nonneg : 0≤ c := le_trans (by norm_num) hW.four_le_c
lemma continuous : Continuous v := hW.contDiff.continuous
lemma eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc (-(L / 2)) (L / 2)) : v u = 0 := by
  apply hW.support
  simp only [mem_Icc,not_and_or,not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]
lemma hasCompactSupport : HasCompactSupport v :=
  HasCompactSupport.intro isCompact_Icc fun _ hu => hW.eq_zero_of_not_mem hu
lemma integrable : Integrable v := hW.continuous.integrable_of_hasCompactSupport hW.hasCompactSupport
lemma sq_even (u : ℝ) : v (-u) ^ 2 = v u ^ 2 := by rw [hW.even]
lemma sq_hasCompactSupport : HasCompactSupport (fun u => v u ^ 2) :=
  hW.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
lemma sq_continuous : Continuous (fun u => v u ^ 2) := hW.continuous.pow 2
lemma integrable_pow {n : ℕ} (hn : 0 < n) : Integrable (fun u => v u ^ n) :=
  (hW.continuous.pow n).integrable_of_hasCompactSupport
    (hW.hasCompactSupport.comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))
lemma vC_continuous : Continuous (fun u => (v u : ℂ)) := Complex.continuous_ofReal.comp hW.continuous
lemma vC_hasCompactSupport : HasCompactSupport (fun u => (v u : ℂ)) :=
  hW.hasCompactSupport.comp_left Complex.ofReal_zero
lemma vC_contDiff : ContDiff ℝ 2 (fun u => (v u : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp hW.contDiff
  simpa [Function.comp_def] using this
lemma vC_supp : ∀ u,(v u : ℂ) ≠ 0 → |u| ≤ L / 2 := by
  intro u hu
  by_contra h
  exact hu (by rw [hW.support u (le_of_lt (not_le.mp h)),ofReal_zero])
lemma vSqC_continuous : Continuous (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp hW.sq_continuous
lemma vSqC_hasCompactSupport : HasCompactSupport (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
  hW.hasCompactSupport.comp_left (g := fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) (by simp)
lemma vSqC_contDiff : ContDiff ℝ 2 (fun u => (((v u) ^ 2 : ℝ) : ℂ)) := by
  have := Complex.ofRealCLM.contDiff.comp (hW.contDiff.pow 2)
  simpa [Function.comp_def] using this
lemma vSqC_supp : ∀ u,(((v u) ^ 2 : ℝ) : ℂ) ≠ 0 → |u| ≤ L / 2 := by
  intro u hu
  apply hW.vC_supp u
  intro h
  apply hu
  rw [Complex.ofReal_eq_zero] at h
  simp [h]
lemma integral_le : ∫ u,v u≤ L := by
  have hL : 0≤ L := hW.L_pos.le
  have hle : ∀ u,v u≤(Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ Icc (-(L / 2)) (L / 2)
    · rw [indicator_of_mem hu]; exact hW.le_one u
    · rw [indicator_of_notMem hu,hW.eq_zero_of_not_mem hu]
  calc ∫ u,v u≤∫ u,(Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u := by
        apply integral_mono hW.integrable _ hle
        exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    _ = L := by
        rw [integral_indicator_const _ measurableSet_Icc,measureReal_def,Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith),smul_eq_mul,mul_one]
        ring
lemma sq_le_self (u : ℝ) : v u ^ 2≤ v u := by
  have h0 := hW.nonneg u; have h1 := hW.le_one u; nlinarith
lemma integral_sq_le : ∫ u,v u ^ 2≤ L :=
  le_trans (integral_mono (hW.integrable_pow two_pos) hW.integrable hW.sq_le_self) hW.integral_le
end Basic
section Bounds
variable (hW : AdmWindow v L w c)
include hW
lemma norm_vHat_le (z : ℂ) : ‖vHat v z‖ ≤ Real.exp (|z.im| * (L / 2))*L := by
  have hint : Integrable (fun u => (v u : ℂ)) :=
    hW.vC_continuous.integrable_of_hasCompactSupport hW.vC_hasCompactSupport
  have h := norm_paperFT_le hint hW.vC_supp z
  simp only [Complex.norm_real,Real.norm_eq_abs] at h
  refine le_trans h ?_
  gcongr
  calc ∫ u,|v u| = ∫ u,v u := by congr 1 with u; exact abs_of_nonneg (hW.nonneg u)
    _≤ L := hW.integral_le
lemma norm_vHat_mul_sq_le (z : ℂ) :
    ‖vHat v z‖ * ‖z‖ ^ 2≤ Real.exp (|z.im| * (L / 2))*∫ u,|deriv (deriv v) u| := by
  have h := norm_paperFT_mul_sq_le hW.vC_contDiff hW.vC_supp z
  have hd1 : Differentiable ℝ v := hW.contDiff.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv v) := (hW.contDiff.deriv' (n := 1)).differentiable (by norm_num)
  rw [Taper.deriv_ofReal_comp hd1,Taper.deriv_ofReal_comp hd2] at h
  simp only [Complex.norm_real,Real.norm_eq_abs] at h
  exact h
lemma abs_vHatR_le_norm (r : ℝ) : |vHatR v r| ≤ ‖vHat v r‖ := Complex.abs_re_le_norm _
lemma abs_VPhiR_le_norm (r : ℝ) : |VPhiR v r| ≤ ‖VPhi v r‖ := Complex.abs_re_le_norm _
lemma abs_vHatR_le_L (r : ℝ) : |vHatR v r| ≤ L := by
  refine (hW.abs_vHatR_le_norm r).trans ?_
  simpa using hW.norm_vHat_le (r : ℂ)
lemma abs_vHatR_mul_abs_le (r : ℝ) : |vHatR v r| * |r| ≤ 2 := by
  have h := Taper.norm_paperFT_mul_le (hW.vC_contDiff.of_le (by norm_num)) hW.vC_supp (r : ℂ)
  rw [Taper.deriv_ofReal_comp (hW.contDiff.differentiable (by norm_num))] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,abs_zero,zero_mul,
    Real.exp_zero,one_mul] at h
  calc |vHatR v r| * |r| ≤ ‖vHat v r‖ * |r| :=
        mul_le_mul_of_nonneg_right (hW.abs_vHatR_le_norm r) (abs_nonneg r)
    _≤∫ u,|deriv v u| := h
    _≤2 := hW.l1_deriv
lemma abs_vHatR_mul_sq_le (r : ℝ) : |vHatR v r| * r ^ 2≤ c / w := by
  have h := hW.norm_vHat_mul_sq_le (r : ℂ)
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,abs_zero,zero_mul,
    Real.exp_zero,one_mul,sq_abs] at h
  calc |vHatR v r| * r ^ 2≤‖vHat v r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (hW.abs_vHatR_le_norm r) (sq_nonneg r)
    _≤∫ u,|deriv (deriv v) u| := h
    _≤ c / w := hW.l1_deriv2
lemma abs_VPhiR_le_L (r : ℝ) : |VPhiR v r| ≤ L := by
  refine (hW.abs_VPhiR_le_norm r).trans ?_
  have hint : Integrable (fun u => (((v u) ^ 2 : ℝ) : ℂ)) :=
    hW.vSqC_continuous.integrable_of_hasCompactSupport hW.vSqC_hasCompactSupport
  have h := norm_paperFT_le hint hW.vSqC_supp (r : ℂ)
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,abs_zero,zero_mul,
    Real.exp_zero,one_mul] at h
  refine h.trans ?_
  calc ∫ u,|v u ^ 2| = ∫ u,v u ^ 2 := by congr 1 with u; exact abs_of_nonneg (sq_nonneg _)
    _≤ L := hW.integral_sq_le
lemma abs_VPhiR_mul_abs_le (r : ℝ) : |VPhiR v r| * |r| ≤ 2 := by
  have h := Taper.norm_paperFT_mul_le (hW.vSqC_contDiff.of_le (by norm_num)) hW.vSqC_supp (r : ℂ)
  have hd1 : Differentiable ℝ (fun u => v u ^ 2) := (hW.contDiff.differentiable (by norm_num)).pow 2
  rw [Taper.deriv_ofReal_comp hd1] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,abs_zero,zero_mul,
    Real.exp_zero,one_mul] at h
  calc |VPhiR v r| * |r| ≤ ‖VPhi v r‖ * |r| :=
        mul_le_mul_of_nonneg_right (hW.abs_VPhiR_le_norm r) (abs_nonneg r)
    _≤∫ u,|deriv (fun u => v u ^ 2) u| := h
    _≤2 := hW.l1_deriv_sq
lemma abs_VPhiR_mul_sq_le (r : ℝ) : |VPhiR v r| * r ^ 2≤ c / w := by
  have h := norm_paperFT_mul_sq_le hW.vSqC_contDiff hW.vSqC_supp (r : ℂ)
  have hd1 : Differentiable ℝ (fun u => v u ^ 2) := (hW.contDiff.differentiable (by norm_num)).pow 2
  have hd2 : Differentiable ℝ (deriv (fun u => v u ^ 2)) :=
    (((hW.contDiff.pow 2).deriv' (n := 1)).differentiable (by norm_num))
  rw [Taper.deriv_ofReal_comp hd1,Taper.deriv_ofReal_comp hd2] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_im,abs_zero,zero_mul,
    Real.exp_zero,one_mul,sq_abs] at h
  calc |VPhiR v r| * r ^ 2≤‖VPhi v r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (hW.abs_VPhiR_le_norm r) (sq_nonneg r)
    _≤∫ u,|deriv (deriv fun u => v u ^ 2) u| := h
    _≤ c / w := hW.l1_deriv2_sq
lemma abs_vHatR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |vHatR v r| ≤ PrimeSide.psiA c p r := by
  unfold PrimeSide.psiA
  rw [hL,hw]
  split_ifs with hr
  · exact hW.abs_vHatR_le_L r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (hW.abs_vHatR_le_L r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact hW.abs_vHatR_mul_abs_le r
    · rw [le_div_iff₀ (by have := hW.w_pos; positivity),show w*r ^ 2 = r ^ 2*w by ring,
        ← mul_assoc,← le_div_iff₀ hW.w_pos]
      exact hW.abs_vHatR_mul_sq_le r
lemma abs_VPhiR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |VPhiR v r| ≤ PrimeSide.psiA c p r := by
  unfold PrimeSide.psiA
  rw [hL,hw]
  split_ifs with hr
  · exact hW.abs_VPhiR_le_L r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (hW.abs_VPhiR_le_L r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact hW.abs_VPhiR_mul_abs_le r
    · rw [le_div_iff₀ (by have := hW.w_pos; positivity),show w*r ^ 2 = r ^ 2*w by ring,
        ← mul_assoc,← le_div_iff₀ hW.w_pos]
      exact hW.abs_VPhiR_mul_sq_le r
end Bounds
section Fourier
variable (hW : AdmWindow v L w c)
include hW
omit hW in
lemma vHat_ofReal (heven : ∀ u,v (-u) = v u) (r : ℝ) : vHat v r = (vHatR v r : ℂ) :=
  Taper.paperFT_ofReal_eq_re (v := v) heven r
lemma vHat_ofReal' (r : ℝ) : vHat v r = (vHatR v r : ℂ) := vHat_ofReal hW.even r
lemma VPhi_ofReal (r : ℝ) : VPhi v r = (VPhiR v r : ℂ) :=
  Taper.paperFT_ofReal_eq_re (v := fun u => v u ^ 2) hW.sq_even r
lemma vHatR_even (r : ℝ) : vHatR v (-r) = vHatR v r := by
  simp only [vHatR,vHat,Complex.ofReal_neg,Taper.paperFT_neg_of_even hW.even]
lemma VPhiR_even (r : ℝ) : VPhiR v (-r) = VPhiR v r := by
  simp only [VPhiR,VPhi,Complex.ofReal_neg]
  rw [Taper.paperFT_neg_of_even (v := fun u => v u ^ 2) hW.sq_even]
lemma vHatR_continuous : Continuous (vHatR v) :=
  (Taper.contDiff_re_paperFT_ofReal hW.vC_continuous hW.vC_hasCompactSupport 0).continuous
lemma VPhiR_continuous : Continuous (VPhiR v) :=
  (Taper.contDiff_re_paperFT_ofReal hW.vSqC_continuous hW.vSqC_hasCompactSupport 0).continuous
lemma VPhiR_contDiff_one : ContDiff ℝ 1 (VPhiR v) :=
  Taper.contDiff_re_paperFT_ofReal hW.vSqC_continuous hW.vSqC_hasCompactSupport 1
lemma VPhiR_zero : VPhiR v 0 = av v L*L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [VPhiR,VPhi,Complex.ofReal_zero,Taper.paperFT_ofReal_zero,Complex.ofReal_re,av,
    mul_comm,← mul_assoc,mul_inv_cancel₀ hL,one_mul]
lemma gv_zero : gv v 0 = bv v L*L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [gv,Params.autocorr,bv,mul_comm,← mul_assoc,mul_inv_cancel₀ hL,one_mul]
  congr 1; funext u; rw [add_zero]; ring
lemma Av_zero : Av v 0 = av v L*L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [Av,Params.autocorr,av,mul_comm,← mul_assoc,mul_inv_cancel₀ hL,one_mul]
  congr 1; funext u; rw [add_zero,sq]
lemma vHatR_sq_eq (r : ℝ) : ((vHatR v r) ^ 2 : ℂ) = paperFT (fun u => (Av v u : ℂ)) r := by
  have h := Taper.paperFT_autocorr (v := v) hW.even hW.continuous hW.hasCompactSupport r
  have h2 : paperFT (fun u => (v u : ℂ)) r = (vHatR v r : ℂ) := hW.vHat_ofReal' r
  rw [h2] at h
  exact h.symm
lemma VPhiR_sq_eq (r : ℝ) : ((VPhiR v r) ^ 2 : ℂ) = paperFT (fun u => (gv v u : ℂ)) r := by
  have h := Taper.paperFT_autocorr (v := fun u => v u ^ 2) hW.sq_even hW.sq_continuous
    hW.sq_hasCompactSupport r
  have h2 : paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) r = (VPhiR v r : ℂ) := hW.VPhi_ofReal r
  beta_reduce at h
  rw [h2] at h
  exact h.symm
lemma integrable_vHatR_sq : Integrable (fun r => vHatR v r ^ 2) :=
  (Taper.integrable_re_paperFT_sq_and hW.vC_contDiff hW.vC_supp).1
lemma integrable_vHatR_sq_mul_abs : Integrable (fun r => vHatR v r ^ 2*|r|) :=
  (Taper.integrable_re_paperFT_sq_and hW.vC_contDiff hW.vC_supp).2
lemma integrable_VPhiR_sq : Integrable (fun x => VPhiR v x ^ 2) :=
  (Taper.integrable_re_paperFT_sq_and hW.vSqC_contDiff hW.vSqC_supp).1
lemma integrable_VPhiR_sq_mul_abs : Integrable (fun x => VPhiR v x ^ 2*|x|) :=
  (Taper.integrable_re_paperFT_sq_and hW.vSqC_contDiff hW.vSqC_supp).2
lemma integrable_mul_shift (y : ℝ) : Integrable fun u => v u*v (u+y) := by
  have hc := hW.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => by
    rw [hW.eq_zero_of_not_mem hu,zero_mul]
lemma gv_nonneg (y : ℝ) : 0≤ gv v y :=
  integral_nonneg fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _)
lemma gv_le_Av (y : ℝ) : gv v y≤ Av v y := by
  unfold gv Av Params.autocorr
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hW.integrable_mul_shift y) (ae_of_all _ fun u => ?_)
  exact mul_le_mul (hW.sq_le_self _) (hW.sq_le_self _) (sq_nonneg _) (hW.nonneg _)
lemma Av_le (y : ℝ) : Av v y≤ max (L - |y|) 0 := by
  have h := Taper.autocorr_le_of_support v (M := L / 2) hW.nonneg hW.le_one hW.support y
  rw [show 2*(L / 2) = L by ring] at h
  exact h
lemma integral_vHatR_sq_mul_cos (y : ℝ) :
    ∫ r,vHatR v r ^ 2*Real.cos (r*y) = 2*π*Av v y :=
  Taper.integral_mul_cos_of_paperFT_eq (A := Av v) (G := fun r => vHatR v r ^ 2)
    (Taper.autocorr_continuous_of_even hW.even hW.continuous hW.hasCompactSupport)
    (Taper.autocorr_integrable_of_even hW.even hW.continuous hW.hasCompactSupport)
    hW.integrable_vHatR_sq
    (fun r => by rw [← hW.vHatR_sq_eq r]; push_cast; ring) y
lemma integral_VPhiR_sq_mul_cos (y : ℝ) :
    ∫ x,VPhiR v x ^ 2*Real.cos (x*y) = 2*π*gv v y :=
  Taper.integral_mul_cos_of_paperFT_eq (A := gv v) (G := fun r => VPhiR v r ^ 2)
    (Taper.autocorr_continuous_of_even hW.sq_even hW.sq_continuous hW.sq_hasCompactSupport)
    (Taper.autocorr_integrable_of_even hW.sq_even hW.sq_continuous hW.sq_hasCompactSupport)
    hW.integrable_VPhiR_sq
    (fun r => by rw [← hW.VPhiR_sq_eq r]; push_cast; ring) y
lemma integral_vHatR_sq : ∫ r,vHatR v r ^ 2 = 2*π*av v L*L := by
  have h := hW.integral_vHatR_sq_mul_cos 0
  simp only [mul_zero,Real.cos_zero,mul_one] at h
  rw [h,hW.Av_zero]
  ring
lemma integral_VPhiR_sq : ∫ r,VPhiR v r ^ 2 = 2*π*bv v L*L := by
  have h := hW.integral_VPhiR_sq_mul_cos 0
  simp only [mul_zero,Real.cos_zero,mul_one] at h
  rw [h,hW.gv_zero]
  ring
end Fourier
section Poisson
variable (hW : AdmWindow v L w c)
include hW
lemma vHat_decay : ∃ C,∀ s : ℝ,‖paperFT (fun u => (v u : ℂ)) s‖ * (1+s ^ 2)≤ C := by
  refine ⟨L+∫ u,|deriv (deriv v) u|,fun s => ?_⟩
  have h0 := hW.norm_vHat_le s
  have h2 := hW.norm_vHat_mul_sq_le s
  simp only [ofReal_im,abs_zero,zero_mul,Real.exp_zero,one_mul,norm_real,
    Real.norm_eq_abs,sq_abs] at h0 h2
  unfold vHat at h0 h2
  linarith
theorem hasSum_vHatR_mul (T τ τ' : ℝ) :
    HasSum (fun k : ℤ => vHatR v (τ - (T+k*(2*π / L)))*vHatR v (τ' - (T+k*(2*π / L))))
      (L*VPhiR v (τ - τ')) := by
  have h := Poisson.hasSum_paperFT_mul_paperFT hW.L_pos hW.continuous hW.support hW.even
    hW.vHat_decay T τ τ'
  have h2 := (Complex.reCLM.hasSum h)
  convert h2 using 1
  · funext k
    simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (v u : ℂ)) = vHat v from rfl,hW.vHat_ofReal',hW.vHat_ofReal']
    norm_cast
  · simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) = VPhi v from rfl,hW.VPhi_ofReal]
    norm_cast
end Poisson
section AB
variable (hW : AdmWindow v L w c)
include hW
lemma bv_le_av : bv v L≤ av v L := by
  unfold bv av
  have hmono : ∫ u : ℝ,v u ^ 4≤∫ u : ℝ,v u ^ 2 := by
    refine integral_mono (hW.integrable_pow (by norm_num)) (hW.integrable_pow (by norm_num)) fun u => ?_
    have hp2 : v u ^ 2≤1 := pow_le_one₀ (hW.nonneg u) (hW.le_one u)
    have hp2n : (0 : ℝ)≤ v u ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hp2 hp2n]
  exact mul_le_mul_of_nonneg_left hmono (by have := hW.L_pos; positivity)
lemma av_le_one : av v L≤1 := by
  unfold av
  calc L⁻¹*∫ u : ℝ,v u ^ 2≤ L⁻¹*L :=
        mul_le_mul_of_nonneg_left hW.integral_sq_le (by have := hW.L_pos; positivity)
    _ = 1 := inv_mul_cancel₀ hW.L_pos.ne'
end AB
end AdmWindow
end Zeta23
end
end

-- Zeta23.ThmD.PsiC
section
noncomputable section
open Complex MeasureTheory Real Set Filter Topology
namespace Zeta23
namespace PsiC
variable {c L w : ℝ}
def psiC (c L w : ℝ) (r : ℝ) : ℝ :=
  if r = 0 then L else min L (min (2 / |r|) (c / (w*r ^ 2)))
lemma psiC_eq_psiA (c : ℝ) (p : PrimeSide.Setting) : psiC c p.L p.w = PrimeSide.psiA c p := by
  funext r; rfl
theorem psi_nonneg (hc : 4≤ c) (hw : 1≤ w) (hwL : 2*w≤ L) (r : ℝ) :
    0≤ psiC c L w r := by
  have hL : 0≤ L := by linarith
  have hc0 : 0≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · exact hL
  · exact le_min hL (le_min (by positivity) (by positivity))
theorem psi_le_L (_hc : 4≤ c) (_hw : 1≤ w) (_hwL : 2*w≤ L) (r : ℝ) :
    psiC c L w r≤ L := by
  unfold psiC
  split_ifs with hr
  · exact le_rfl
  · exact min_le_left _ _
theorem psi_mul_abs_le (_hc : 4≤ c) (_hw : 1≤ w) (_hwL : 2*w≤ L) (r : ℝ) :
    psiC c L w r*|r| ≤ 2 := by
  unfold psiC
  split_ifs with hr
  · simp [hr]
  · have hra : 0 < |r| := abs_pos.mpr hr
    rw [← le_div_iff₀ hra]
    exact (min_le_right _ _).trans (min_le_left _ _)
theorem psi_mul_sq_le (hc : 4≤ c) (hw : 1≤ w) (_hwL : 2*w≤ L) (r : ℝ) :
    psiC c L w r*r ^ 2≤ c / w := by
  have hw0 : 0 < w := by linarith
  have hc0 : 0≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · simp [hr]; positivity
  · have hr2 : 0 < r ^ 2 := by positivity
    rw [← le_div_iff₀ hr2,div_div,mul_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)
theorem psi_abs (r : ℝ) : psiC c L w |r| = psiC c L w r := by
  unfold psiC
  simp only [abs_eq_zero,abs_abs,sq_abs]
theorem psi_measurable : Measurable (psiC c L w) := by
  have h1 : Measurable (fun r : ℝ => min L (min (2 / |r|) (c / (w*r ^ 2)))) :=
    measurable_const.min ((measurable_const.div continuous_abs.measurable).min
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
  have : psiC c L w = Set.piecewise {(0:ℝ)} (fun _ => L) (fun r => min L (min (2 / |r|) (c / (w*r ^ 2)))) := by
    funext r
    unfold psiC
    by_cases hr : r = 0
    · rw [if_pos hr,Set.piecewise_eq_of_mem _ _ _ (by simp [hr])]
    · rw [if_neg hr,Set.piecewise_eq_of_notMem _ _ _ (by simp [hr])]
  rw [this]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const h1
theorem psi_le_rpow_neg_two (hc : 4≤ c) (hw : 1≤ w) (hwL : 2*w≤ L) {r : ℝ}
    (hr : 0 < r) : psiC c L w r≤ c / w*r ^ (-2:ℝ) := by
  have h := psi_mul_sq_le hc hw hwL r
  rw [Real.rpow_neg hr.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact h
noncomputable def psiMaj (c L w : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => L) r
    + c / w*((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))
theorem psiMaj_integrable : Integrable (psiMaj c L w) := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => L)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  exact h1.add ((h2.add h3).const_mul _)
theorem psi_le_psiMaj (hc : 4≤ c) (hw : 1≤ w) (hwL : 2*w≤ L) (r : ℝ) :
    psiC c L w r≤ psiMaj c L w r := by
  have hw0 : 0 < w := by linarith
  have hc0 : 0≤ c := le_trans (by norm_num) hc
  have hind : ∀ s : ℝ,0≤(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  unfold psiMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have := psi_le_L hc hw hwL r
    nlinarith [hind r,hind (-r),div_nonneg hc0 hw0.le]
  · rw [Set.indicator_of_notMem h,zero_add]
    rw [mem_Icc,not_and_or,not_le,not_le] at h
    rcases h with h | h
    ·
      have hr : 0 < -r := by linarith
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith),zero_add]
      have := psi_le_rpow_neg_two hc hw hwL hr
      rw [← psi_abs,abs_of_neg (by linarith)]
      exact this
    ·
      have hr : 0 < r := by linarith
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith),add_zero]
      exact psi_le_rpow_neg_two hc hw hwL hr
theorem psiints_consts (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) :
    0 < 2 / L∧0 < c / (2*w)∧2 / L≤ c / (2*w) ∧
    (c / (2*w)) / (2 / L) = c*L / (4*w) := by
  have hc := hc
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  refine ⟨by positivity,by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ hL (by positivity)]; nlinarith
  · field_simp; ring
theorem indicator_psi_le (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) (r : ℝ) :
    (Ioi (0:ℝ)).indicator (psiC c L w) r
      ≤ (Ioc 0 (2 / L)).indicator (fun _ => L) r
        + (Ioc (2 / L) (c / (2*w))).indicator (fun x => 2*x⁻¹) r
        + (Ioi (c / (2*w))).indicator (fun x => c / w*x ^ (-2:ℝ)) r := by
  obtain ⟨hA,hB,hAB,-⟩ := psiints_consts hc hw hwL
  have hwL' : 2*w≤ L := by linarith
  by_cases hr : r ∈ Ioi (0:ℝ)
  · have hr0 : 0 < r := hr
    rw [indicator_of_mem hr]
    by_cases h1 : r≤2 / L
    · rw [indicator_of_mem (show r ∈ Ioc 0 (2 / L) from ⟨hr0,h1⟩),
        indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2*w)) from
          fun h => not_lt.mpr h1 h.1),
        indicator_of_notMem (show r ∉ Ioi (c / (2*w)) from
          fun h => not_lt.mpr (h1.trans hAB) h),add_zero,add_zero]
      exact psi_le_L hc hw hwL' r
    · rw [not_le] at h1
      by_cases h2 : r≤ c / (2*w)
      · rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_mem (show r ∈ Ioc (2 / L) (c / (2*w)) from ⟨h1,h2⟩),
          indicator_of_notMem (show r ∉ Ioi (c / (2*w)) from fun h => not_lt.mpr h2 h),
          zero_add,add_zero]
        have := psi_mul_abs_le hc hw hwL' r
        rw [abs_of_pos hr0] at this
        rw [← div_eq_mul_inv,le_div_iff₀ hr0]
        exact this
      · rw [not_le] at h2
        rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => not_le.mpr h1 h.2),
          indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2*w)) from
            fun h => not_le.mpr h2 h.2),
          indicator_of_mem (show r ∈ Ioi (c / (2*w)) from h2),zero_add,zero_add]
        exact psi_le_rpow_neg_two hc hw hwL' hr0
  · rw [indicator_of_notMem hr]
    have hr0 : r≤0 := not_lt.mp hr
    rw [indicator_of_notMem (show r ∉ Ioc 0 (2 / L) from fun h => hr h.1),
      indicator_of_notMem (show r ∉ Ioc (2 / L) (c / (2*w)) from
        fun h => hr (lt_trans hA h.1)),
      indicator_of_notMem (show r ∉ Ioi (c / (2*w)) from fun h => hr (lt_trans hB h)),
      add_zero,add_zero]
theorem integral_psi_Ioi_le (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ r in Ioi 0,psiC c L w r≤4+2*Real.log (c*L / (4*w)) := by
  obtain ⟨hA,hB,hAB,hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (hc)
  set A := 2 / L with hAdef
  set B := c / (2*w) with hBdef
  have i1 : IntegrableOn (fun _ : ℝ => L) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 2*x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => c / w*x ^ (-2:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have e1 : ∫ r,(Ioc 0 A).indicator (fun _ => L) r = 2 := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,measureReal_def,
      Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul,sub_zero,hAdef]
    field_simp
  have e2 : ∫ r,(Ioc A B).indicator (fun x => 2*x⁻¹) r = 2*Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul,integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1,h.2]
  have e3 : ∫ r,(Ioi B).indicator (fun x => c / w*x ^ (-2:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [Real.rpow_neg_one,hBdef]
    field_simp
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ => L) r
      + (Ioc A B).indicator (fun x => 2*x⁻¹) r) := I1.add I2
  calc ∫ r in Ioi 0,psiC c L w r
      = ∫ r,(Ioi (0:ℝ)).indicator (psiC c L w) r := (integral_indicator measurableSet_Ioi).symm
    _≤∫ r,((Ioc 0 A).indicator (fun _ => L) r
          + (Ioc A B).indicator (fun x => 2*x⁻¹) r
          + (Ioi B).indicator (fun x => c / w*x ^ (-2:ℝ)) r) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r => ?_) ((I1.add I2).add I3)
          (Eventually.of_forall fun r => indicator_psi_le hc hw hwL r)
        exact Set.indicator_nonneg (fun x _ => psi_nonneg hc hw hwL' x) _
    _ = (∫ r,((Ioc 0 A).indicator (fun _ => L) r+(Ioc A B).indicator (fun x => 2*x⁻¹) r))
          + ∫ r,(Ioi B).indicator (fun x => c / w*x ^ (-2:ℝ)) r := integral_add I12 I3
    _ = ((∫ r,(Ioc 0 A).indicator (fun _ => L) r)+∫ r,(Ioc A B).indicator (fun x => 2*x⁻¹) r)
          + ∫ r,(Ioi B).indicator (fun x => c / w*x ^ (-2:ℝ)) r := by
        rw [integral_add I1 I2]
    _ = 2+2*Real.log (B / A)+2 := by rw [e1,e2,e3]
    _ = 4+2*Real.log (c*L / (4*w)) := by rw [hBA]; ring
theorem integral_psi_sq_mul_abs_le (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ r,psiC c L w r ^ 2*|r| ≤ 8+8*Real.log (c*L / (4*w)) := by
  obtain ⟨hA,hB,hAB,hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (hc)
  set A := 2 / L with hAdef
  set B := c / (2*w) with hBdef
  have hred : ∫ r,psiC c L w r ^ 2*|r| = 2*∫ r in Ioi 0,psiC c L w r ^ 2*r := by
    have h := integral_comp_abs (f := fun x => psiC c L w x ^ 2*x)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun x : ℝ => L ^ 2*x) (Ioc 0 A) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (continuousOn_const.mul continuousOn_id)
  have i2 : IntegrableOn (fun x : ℝ => 4*x⁻¹) (Ioc A B) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact continuousOn_const.mul
      ((continuousOn_inv₀).mono fun x hx => ne_of_gt (lt_of_lt_of_le hA hx.1))
  have i3 : IntegrableOn (fun x : ℝ => (c / w) ^ 2*x ^ (-3:ℝ)) (Ioi B) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioc
  have I3 := i3.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
      + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r) := I1.add I2
  have I123 : Integrable (fun r => (Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
      + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r
      + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2*x ^ (-3:ℝ)) r) := I12.add I3
  have hpt : ∀ r,(Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2*x) r
      ≤ (Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
        + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r
        + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2*x ^ (-3:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hc hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr,h1⟩),
          indicator_of_notMem (show r ∉ Ioc A B from fun h => not_lt.mpr h1 h.1),
          indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr (h1.trans hAB) h),
          add_zero,add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (psi_le_L hc hw hwL' r) 2) hr.le
      · have h1' : A < r := not_le.mp h1
        by_cases h2 : r≤ B
        · rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_mem (show r ∈ Ioc A B from ⟨h1',h2⟩),
            indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr h2 h),zero_add,add_zero]
          have h := psi_mul_abs_le hc hw hwL' r
          rw [abs_of_pos hr] at h
          have h3 : psiC c L w r≤2*r⁻¹ := by
            rw [← div_eq_mul_inv,le_div_iff₀ hr]; exact h
          calc psiC c L w r ^ 2*r = (psiC c L w r*r)*psiC c L w r := by ring
            _≤2*(2*r⁻¹) := mul_le_mul h h3 h0 (by norm_num)
            _ = 4*r⁻¹ := by ring
        · have h2' : B < r := not_le.mp h2
          rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
            indicator_of_notMem (show r ∉ Ioc A B from fun h => h2 h.2),
            indicator_of_mem (show r ∈ Ioi B from h2'),zero_add,zero_add]
          have h := psi_le_rpow_neg_two hc hw hwL' hr
          have hcw : 0≤ c / w*r ^ (-2:ℝ) := by positivity
          calc psiC c L w r ^ 2*r≤(c / w*r ^ (-2:ℝ)) ^ 2*r := by
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) hr.le
            _ = (c / w) ^ 2*r ^ (-3:ℝ) := by
                have hr' : r ≠ 0 := hr.ne'
                rw [mul_pow,← Real.rpow_natCast (r ^ (-2:ℝ)) 2,← Real.rpow_mul hr.le]
                norm_num
                field_simp
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioc A B from fun h => hr (lt_trans hA h.1)),
        indicator_of_notMem (show r ∉ Ioi B from fun h => hr (lt_trans hB h)),add_zero,add_zero]
  have e1 : ∫ r,(Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r = 2 := by
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hA.le,
      intervalIntegral.integral_const_mul,integral_id,hAdef]
    field_simp
    ring
  have e2 : ∫ r,(Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r = 4*Real.log (B / A) := by
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hAB,
      intervalIntegral.integral_const_mul,integral_inv]
    exact fun h => by
      have := (Set.mem_uIcc.mp h); rcases this with h | h <;> linarith [h.1,h.2]
  have e3 : ∫ r,(Ioi B).indicator (fun x : ℝ => (c / w) ^ 2*x ^ (-3:ℝ)) r = 2 := by
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num
    rw [hBdef]
    field_simp
  calc 2*∫ r in Ioi 0,psiC c L w r ^ 2*r
      = 2*∫ r,(Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2*x) r := by
        rw [integral_indicator measurableSet_Ioi]
    _≤2*∫ r,((Ioc 0 A).indicator (fun x : ℝ => L ^ 2*x) r
          + (Ioc A B).indicator (fun x : ℝ => 4*x⁻¹) r
          + (Ioi B).indicator (fun x : ℝ => (c / w) ^ 2*x ^ (-3:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun r =>
            Set.indicator_nonneg (fun x hx => mul_nonneg (sq_nonneg _) (le_of_lt hx)) _) I123
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2*(2+4*Real.log (B / A)+2) := by rw [integral_add I12 I3,integral_add I1 I2,e1,e2,e3]
    _ = 8+8*Real.log (c*L / (4*w)) := by rw [hBA]; ring
theorem integral_psi_sq_le (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) :
    ∫ r,psiC c L w r ^ 2≤8*L := by
  obtain ⟨hA,-,-,-⟩ := psiints_consts hc hw hwL
  have hwL' : 2*w≤ L := by linarith
  have hL : 0 < L := by linarith
  set A := 2 / L with hAdef
  have hred : ∫ r,psiC c L w r ^ 2 = 2*∫ r in Ioi 0,psiC c L w r ^ 2 := by
    have h := integral_comp_abs (f := fun x => psiC c L w x ^ 2)
    simp only [psi_abs] at h
    exact h
  rw [hred]
  have i1 : IntegrableOn (fun _ : ℝ => L ^ 2) (Ioc 0 A) := integrableOn_const (by simp)
  have i2 : IntegrableOn (fun x : ℝ => 4*x ^ (-2:ℝ)) (Ioi A) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hA).const_mul _
  have I1 := i1.integrable_indicator measurableSet_Ioc
  have I2 := i2.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
      + (Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r) := I1.add I2
  have hpt : ∀ r,(Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2) r
      ≤ (Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r+(Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r := by
    intro r
    have h0 := psi_nonneg hc hw hwL' r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr)]
      by_cases h1 : r≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr,h1⟩),
          indicator_of_notMem (show r ∉ Ioi A from fun h => not_lt.mpr h1 h),add_zero]
        exact pow_le_pow_left₀ h0 (psi_le_L hc hw hwL' r) 2
      · have h1' : A < r := not_le.mp h1
        rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1 h.2),
          indicator_of_mem (show r ∈ Ioi A from h1'),zero_add]
        have h := psi_mul_abs_le hc hw hwL' r
        rw [abs_of_pos hr] at h
        have h2 : psiC c L w r≤2*r⁻¹ := by
          rw [← div_eq_mul_inv,le_div_iff₀ hr]; exact h
        calc psiC c L w r ^ 2≤(2*r⁻¹) ^ 2 := pow_le_pow_left₀ h0 h2 2
          _ = 4*r ^ (-2:ℝ) := by
              rw [Real.rpow_neg hr.le,Real.rpow_two]; ring
    · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioi A from fun h => hr (lt_trans hA h)),add_zero]
  have e1 : ∫ r,(Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r = 2*L := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,measureReal_def,Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith),smul_eq_mul,sub_zero,hAdef]
    field_simp
  have e2 : ∫ r,(Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r = 2*L := by
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hA]
    norm_num
    rw [Real.rpow_neg_one,hAdef]
    field_simp
    ring
  calc 2*∫ r in Ioi 0,psiC c L w r ^ 2
      = 2*∫ r,(Ioi (0:ℝ)).indicator (fun x => psiC c L w x ^ 2) r := by
        rw [integral_indicator measurableSet_Ioi]
    _≤2*∫ r,((Ioc 0 A).indicator (fun _ : ℝ => L ^ 2) r
          + (Ioi A).indicator (fun x : ℝ => 4*x ^ (-2:ℝ)) r) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun r => Set.indicator_nonneg (fun x _ => sq_nonneg _) _) I12
          (Eventually.of_forall hpt)) (by norm_num)
    _ = 2*(2*L+2*L) := by rw [integral_add I1 I2,e1,e2]
    _ = 8*L := by ring
theorem psi_integrable (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) :
    Integrable (psiC c L w) := by
  have hwL' : 2*w≤ L := by linarith
  refine (psiMaj_integrable (c := c) (L := L) (w := w)).mono'
    psi_measurable.aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg hc hw hwL' r)]
  exact psi_le_psiMaj hc hw hwL' r
theorem psi_sq_integrable (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) :
    Integrable (fun r => psiC c L w r ^ 2) := by
  have hwL' : 2*w≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul L).mono'
    (psi_measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hc hw hwL' r
  have h1 := psi_le_L hc hw hwL' r
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith
theorem psi_sq_mul_abs_integrable (hc : 4≤ c) (hw : 1≤ w) (hwL : 8*w≤ L) :
    Integrable (fun r => psiC c L w r ^ 2*|r|) := by
  have hwL' : 2*w≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul 2).mono'
    ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  have h0 := psi_nonneg hc hw hwL' r
  have h1 := psi_mul_abs_le hc hw hwL' r
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith
theorem integral_sq_mul_abs_le_of_le_psi (hc : 4≤ c) (hw : 1≤ w)
    (hwL : 8*w≤ L) {F : ℝ → ℝ} (hF : ∀ r,|F r| ≤ psiC c L w r) :
    ∫ r,F r ^ 2*|r| ≤ 8+8*Real.log (c*L / (4*w)) := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (psi_sq_mul_abs_integrable hc hw hwL) (Eventually.of_forall fun r => ?_))
    (integral_psi_sq_mul_abs_le hc hw hwL)
  have h : F r ^ 2≤ psiC c L w r ^ 2 := by
    rw [← sq_abs (F r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF r) 2
  exact mul_le_mul_of_nonneg_right h (abs_nonneg r)
noncomputable def momMaj (C : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r
    + C ^ 2*((Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x => x ^ (-2:ℝ)) (-r))
theorem momMaj_integrable (C : ℝ) : Integrable (momMaj C) := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  exact h1.add ((h2.add h3).const_mul _)
theorem integral_momMaj (C : ℝ) : ∫ r,momMaj C r = 8+2*C ^ 2 := by
  have h1 : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have h3 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
    h2.comp_neg
  have e1 : ∫ r,(Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r = 8 := by
    rw [integral_indicator measurableSet_Icc,setIntegral_const,measureReal_def,
      Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
    norm_num
  have e2 : ∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r = 1 := by
    rw [integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  have e3 : ∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r) = 1 := by
    have hneg := MeasureTheory.integral_neg_eq_self
      ((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ))) volume
    rw [hneg]
    exact e2
  have h23 : Integrable (fun r => (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
      + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := h2.add h3
  unfold momMaj
  calc ∫ r,((Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r
        + C ^ 2*((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)))
      = (∫ r,(Icc (-1:ℝ) 1).indicator (fun _ => (4:ℝ)) r)
        + ∫ r,C ^ 2*((Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r
          + (Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) :=
        integral_add h1 (h23.const_mul _)
    _ = 8+C ^ 2*((∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) r)
          + ∫ r,(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) (-r)) := by
        rw [e1,integral_const_mul]
        congr 2
        exact integral_add h2 h3
    _ = 8+2*C ^ 2 := by rw [e2,e3]; ring
theorem sq_mul_sq_le_momMaj {F : ℝ → ℝ} {C : ℝ} (_hC : 0≤ C)
    (h1 : ∀ r,|F r| * |r| ≤ 2) (h2 : ∀ r,|F r| * r ^ 2≤ C) (r : ℝ) :
    F r ^ 2*r ^ 2≤ momMaj C r := by
  have hind : ∀ s : ℝ,0≤(Ioi (1:ℝ)).indicator (fun x : ℝ => x ^ (-2:ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hx)) _) _
  have hsq : ∀ s : ℝ,1 < s → F r ^ 2*s ^ 2*s ^ 2≤ C ^ 2 → F r ^ 2*s ^ 2≤ C ^ 2*s ^ (-2:ℝ) := by
    intro s hs h
    have hs0 : 0 < s := by linarith
    rw [Real.rpow_neg hs0.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact h
  unfold momMaj
  by_cases h : r ∈ Icc (-1:ℝ) 1
  · rw [Set.indicator_of_mem h]
    have hb : F r ^ 2*r ^ 2≤4 := by
      have := h1 r
      have h0 : 0≤|F r| * |r| := by positivity
      calc F r ^ 2*r ^ 2 = (|F r| * |r|) ^ 2 := by rw [mul_pow,sq_abs,sq_abs]
        _≤2 ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = 4 := by norm_num
    nlinarith [hind r,hind (-r),sq_nonneg C]
  · rw [Set.indicator_of_notMem h,zero_add]
    rw [mem_Icc,not_and_or,not_le,not_le] at h
    have hFsq : F r ^ 2*r ^ 2*r ^ 2≤ C ^ 2 := by
      have := h2 r
      have h0 : 0≤|F r| * r ^ 2 := by positivity
      calc F r ^ 2*r ^ 2*r ^ 2 = (|F r| * r ^ 2) ^ 2 := by rw [mul_pow,sq_abs]; ring
        _≤ C ^ 2 := pow_le_pow_left₀ h0 this 2
    rcases h with h | h
    ·
      rw [Set.indicator_of_notMem (show r ∉ Ioi (1:ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1:ℝ) by simp; linarith),zero_add]
      have := hsq (-r) (by linarith) (by simpa using hFsq)
      simpa using this
    ·
      rw [Set.indicator_of_mem (show r ∈ Ioi (1:ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1:ℝ) by simp; linarith),add_zero]
      exact hsq r h hFsq
theorem integrable_sq_mul_sq_of_bounds {F : ℝ → ℝ} {C : ℝ} (hFc : Continuous F)
    (hC : 0≤ C) (h1 : ∀ r,|F r| * |r| ≤ 2) (h2 : ∀ r,|F r| * r ^ 2≤ C) :
    Integrable (fun r => F r ^ 2*r ^ 2) := by
  refine (momMaj_integrable C).mono' (by fun_prop) (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact sq_mul_sq_le_momMaj hC h1 h2 r
theorem integral_sq_mul_sq_le_of_bounds {F : ℝ → ℝ} {C : ℝ}
    (hC : 0≤ C) (h1 : ∀ r,|F r| * |r| ≤ 2) (h2 : ∀ r,|F r| * r ^ 2≤ C) :
    ∫ r,F r ^ 2*r ^ 2≤8+2*C ^ 2 := by
  rw [← integral_momMaj C]
  exact integral_mono_of_nonneg (Eventually.of_forall fun r => by positivity)
    (momMaj_integrable C) (Eventually.of_forall fun r => sq_mul_sq_le_momMaj hC h1 h2 r)
end PsiC
end Zeta23
end
end

-- Zeta23.ThmD.WindowLocalHyps
section
noncomputable section
open Real Set MeasureTheory
namespace Zeta23
namespace AdmWindow
theorem localHypsCore {v : ℝ → ℝ} {c : ℝ} (p : PrimeSide.Setting) (hW : AdmWindow v p.L p.w c)
    (hlam : 0 < p.lam) (hlam1 : p.lam≤1) (hl : 1≤ p.l) (hX : 1≤ p.X)
    (hb : 1 / 2≤ bv v p.L) :
    PrimeSide.LocalHypsCore c p (localFun v p.L) := by
  have hc := hW.four_le_c
  have hw := hW.one_le_w
  have hwL := hW.w8
  have hcw : 0≤ c / p.w := div_nonneg hW.c_nonneg hW.w_pos.le
  have hψ1 : ∀ r,|vHatR v r| ≤ PsiC.psiC c p.L p.w r := fun r => by
    rw [PsiC.psiC_eq_psiA]; exact hW.abs_vHatR_le_psiA p rfl rfl r
  have hψ2 : ∀ r,|VPhiR v r| ≤ PsiC.psiC c p.L p.w r := fun r => by
    rw [PsiC.psiC_eq_psiA]; exact hW.abs_VPhiR_le_psiA p rfl rfl r
  exact {
    four_le_cϱ := hc
    lam_pos := hlam
    lam_le_one := hlam1
    one_le_w := hw
    w_le := by linarith
    one_le_l := hl
    phiHat_cont := hW.vHatR_continuous
    phiHat_even := hW.vHatR_even
    phiHat_le_L := hW.abs_vHatR_le_L
    phiHat_le_inv := hW.abs_vHatR_mul_abs_le
    phiHat_le_sq := hW.abs_vHatR_mul_sq_le
    phiHat_sq_integrable := hW.integrable_vHatR_sq
    phiHat_sq_mul_abs_integrable := hW.integrable_vHatR_sq_mul_abs
    integral_phiHat_sq_mul_abs_le := PsiC.integral_sq_mul_abs_le_of_le_psi hc hw hwL hψ1
    phiHat_sq_mul_sq_integrable :=
      PsiC.integrable_sq_mul_sq_of_bounds hW.vHatR_continuous hcw hW.abs_vHatR_mul_abs_le
        hW.abs_vHatR_mul_sq_le
    integral_phiHat_sq_mul_sq_le :=
      PsiC.integral_sq_mul_sq_le_of_bounds hcw hW.abs_vHatR_mul_abs_le hW.abs_vHatR_mul_sq_le
    phiHat_sq_integral := hW.integral_vHatR_sq
    phiHat_sq_fourier := hW.integral_vHatR_sq_mul_cos
    g_nonneg := hW.gv_nonneg
    g_le_Aphi := hW.gv_le_Av
    Aphi_le := hW.Av_le
    Phi_contDiff := hW.VPhiR_contDiff_one
    Phi_even := hW.VPhiR_even
    Phi_le_L := hW.abs_VPhiR_le_L
    Phi_le_inv := hW.abs_VPhiR_mul_abs_le
    Phi_le_sq := hW.abs_VPhiR_mul_sq_le
    Phi_sq_integrable := hW.integrable_VPhiR_sq
    Phi_sq_mul_abs_integrable := hW.integrable_VPhiR_sq_mul_abs
    integral_Phi_sq_mul_abs_le := PsiC.integral_sq_mul_abs_le_of_le_psi hc hw hwL hψ2
    Phi_sq_mul_sq_integrable :=
      PsiC.integrable_sq_mul_sq_of_bounds hW.VPhiR_continuous hcw hW.abs_VPhiR_mul_abs_le
        hW.abs_VPhiR_mul_sq_le
    integral_Phi_sq_mul_sq_le :=
      PsiC.integral_sq_mul_sq_le_of_bounds hcw hW.abs_VPhiR_mul_abs_le hW.abs_VPhiR_mul_sq_le
    Phi_zero := hW.VPhiR_zero
    Phi_sq_integral := hW.integral_VPhiR_sq
    Phi_sq_fourier := hW.integral_VPhiR_sq_mul_cos
    poisson := fun τ τ' => hW.hasSum_vHatR_mul p.T τ τ'
    b_ge_half := hb
    b_le_a := hW.bv_le_av
    a_le_one := hW.av_le_one
    psi_integrable := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.psi_integrable hc hw hwL
    psi_sq_integrable := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.psi_sq_integrable hc hw hwL
    integral_psi_Ioi_le := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.integral_psi_Ioi_le hc hw hwL
    integral_psi_sq_le := by
      rw [← PsiC.psiC_eq_psiA]; exact PsiC.integral_psi_sq_le hc hw hwL
    phiHat_le_psi := hW.abs_vHatR_le_psiA p rfl rfl
    Phi_le_psi := hW.abs_VPhiR_le_psiA p rfl rfl
    PiX_cont := PiX_continuous p.X_pos
    PiX_bound := PiX_abs_le hX }
end AdmWindow
end Zeta23
end
end

-- Zeta23.ThmD.BridgeD
section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace Zeta23
namespace ThmD
variable {ϱ : ℝ → ℝ} {lam L w : ℝ}
lemma four_le_cDT (hϱ : TaperProfile ϱ) (lam : ℝ) : 4≤ cDT ϱ lam := by
  unfold cDT
  have h := Taper.four_le_cRho hϱ
  nlinarith [sq_nonneg lam]
theorem admWindow_phiD (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1) (hw : 1≤ w)
    (hwL : 8*w≤ L) : AdmWindow (phiD ϱ lam L w) L w (cDT ϱ lam) where
  one_le_w := hw
  w8 := hwL
  four_le_c := four_le_cDT hϱ lam
  even := phiD_even
  nonneg := phiD_nonneg hϱ
  le_one := phiD_le_one hϱ
  contDiff := phiD_contDiff hϱ h0 h1 (by linarith) (by linarith)
  support := fun _ hu => phiD_eq_zero hϱ (by linarith) hu
  l1_deriv := integral_abs_deriv_phiD_le hϱ h0 h1 (by linarith) (by linarith)
  l1_deriv_sq := integral_abs_deriv_phiD_sq_le hϱ h0 h1 (by linarith) (by linarith)
  l1_deriv2 := integral_abs_deriv2_phiD_le hϱ h0 h1 hw hwL
  l1_deriv2_sq := integral_abs_deriv2_phiD_sq_le hϱ h0 h1 hw hwL
def _root_.Zeta23.Params.phiD (P : Params) (T : ℝ) : ℝ → ℝ := Zeta23.ThmD.phiD P.ϱ P.lam (P.L T) P.w
def _root_.Zeta23.Params.localFunD (P : Params) (T : ℝ) : PrimeSide.LocalFun :=
  AdmWindow.localFun (P.phiD T) (P.L T)
theorem admWindow_params {P : Params} (hP : P.Valid) {T : ℝ} (hwL : 8*P.w≤ P.L T) :
    AdmWindow (P.phiD T) (P.L T) P.w (cDT P.ϱ P.lam) :=
  admWindow_phiD hP.taper hP.lam_pos hP.lam_le_one hP.one_le_w hwL
lemma bStar_ge (h0 : 0 < lam) (h1 : lam≤1) : 1 / 2+1 / π≤ bStar lam := by
  rw [bStar_eq h0]
  have hθ := theta_pos h0
  have hθle : theta lam≤(Real.sqrt 2)⁻¹ := theta_le h1 h0.le
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have h2θ : 2*theta lam≤π / 2 := by
    have e : 2*(Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      rw [← div_eq_mul_inv,div_eq_iff hs2pos.ne']
      have := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num); nlinarith
    have := Real.pi_gt_three
    nlinarith
  have hsin : 2 / π*(2*theta lam)≤ Real.sin (2*theta lam) :=
    Real.mul_le_sin (by positivity) h2θ
  have hπ := Real.pi_pos
  have e : (1 : ℝ) / π = 2 / π*(2*theta lam) / (4*theta lam) := by
    field_simp; ring
  rw [e]
  gcongr
lemma bv_phiD_ge_half (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam≤1) (hw : 1≤ w)
    (hwL : 8*w≤ L) (hLw : 4*π*w≤ L) :
    1 / 2≤ AdmWindow.bv (phiD ϱ lam L w) L := by
  have hL : 0 < L := by linarith
  have h := bD_close hϱ h0 h1 hw hwL
  have hb := bStar_ge h0 h1
  have hπ := Real.pi_pos
  have h4 : 4*w / L≤1 / π := by
    rw [div_le_div_iff₀ hL hπ]; linarith
  unfold AdmWindow.bv
  linarith [(abs_le.mp h).1]
theorem localHypsCoreD_eventually {P : Params} (hP : P.Valid) :
    ∃ T₀ : ℝ,∀ T : ℝ,T₀≤ T →
      PrimeSide.LocalHypsCore (cDT P.ϱ P.lam) (P.toSetting T) (P.localFunD T) := by
  have hl : Tendsto l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hL : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
  have hX : ∀ᶠ T in atTop,1≤ P.X T := by
    filter_upwards [hL.eventually_ge_atTop 0] with T h
    simpa [Params.X] using Real.one_le_exp h
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp ((hl.eventually_ge_atTop 1).and
    ((hL.eventually_ge_atTop (8*P.w)).and ((hL.eventually_ge_atTop (4*π*P.w)).and hX)))
  refine ⟨T₀,fun T hT => ?_⟩
  obtain ⟨h1,h8,h4π,hX1⟩ := hT₀ T hT
  exact AdmWindow.localHypsCore (P.toSetting T) (admWindow_params hP h8) hP.lam_pos hP.lam_le_one
    h1 hX1 (bv_phiD_ge_half hP.taper hP.lam_pos hP.lam_le_one hP.one_le_w h8 h4π)
end ThmD
end Zeta23
end
end

-- Zeta23.ThmD.Concrete
section
noncomputable section
open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction
namespace Zeta23
namespace ThmD
open PrimeSide PaperParams
variable {P : Params}
def LocalHypsCoreDEventually (P : Params) : Prop :=
  ∃ T₀ : ℝ,∀ T : ℝ,T₀≤ T →
    PrimeSide.LocalHypsCore (cDT P.ϱ P.lam) (P.toSetting T) (P.localFunD T)
lemma evBound_of_eventuallyAtCoreD (hLoc : LocalHypsCoreDEventually P)
    {f g : Setting → LocalFun → ℝ}
    (h : ∃ C : ℝ,EventuallyAtCore (cDT P.ϱ P.lam) P.lam (fun p F => |f p F| ≤ C*g p F))
    (hg : ∀ᶠ T in atTop,0≤ g (P.toSetting T) (P.localFunD T)) :
    EvBound (fun T => f (P.toSetting T) (P.localFunD T))
      (fun T => g (P.toSetting T) (P.localFunD T)) := by
  obtain ⟨T₀,hT₀⟩ := hLoc
  obtain ⟨C,T₁,hT₁⟩ := h
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp hg
  refine ⟨max C 1,by positivity,max T₀ (max T₁ T₂),fun T hT => ?_⟩
  have h0 : T₀≤ T := (le_max_left _ _).trans hT
  have h1 : T₁≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have h2 : T₂≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have := hT₁ (P.toSetting T) (P.localFunD T) rfl h1 (hT₀ T h0)
  calc |f (P.toSetting T) (P.localFunD T)| ≤ C*g (P.toSetting T) (P.localFunD T) := this
    _≤ max C 1*g (P.toSetting T) (P.localFunD T) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hT₂ T h2)
end ThmD
end Zeta23
end
end

-- Zeta23.ThmD.ParamsD
section
noncomputable section
open Real
namespace Zeta23
namespace Params
variable (P : Params) (T : ℝ)
def atD : Params := ⟨fun x => P.phiD T (P.L T / 2 - P.w*x),P.lam,P.w⟩
@[simp] theorem atD_lam : (P.atD T).lam = P.lam := rfl
@[simp] theorem atD_w : (P.atD T).w = P.w := rfl
@[simp] theorem atD_L : (P.atD T).L = P.L := rfl
@[simp] theorem atD_X : (P.atD T).X = P.X := rfl
@[simp] theorem atD_hgrid : (P.atD T).hgrid = P.hgrid := rfl
@[simp] theorem atD_d : (P.atD T).d = P.d := rfl
@[simp] theorem atD_tau : (P.atD T).tau = P.tau := rfl
variable {P}
theorem atD_phi (hw : P.w ≠ 0) : (P.atD T).phi T = P.phiD T := by
  funext u
  show P.phiD T (P.L T / 2 - P.w*((P.lam*l T / 2 - |u|) / P.w)) = P.phiD T u
  have e : P.L T / 2 - P.w*((P.lam*l T / 2 - |u|) / P.w) = |u| := by
    simp only [Params.L]; field_simp; ring
  rw [e]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu]
    exact ThmD.phiD_even u
theorem atD_phi_valid (hP : P.Valid) : (P.atD T).phi T = P.phiD T :=
  atD_phi T (by linarith [hP.one_le_w])
theorem localFun_eq_admWindow (Q : Params) (T : ℝ) :
    Q.localFun T = AdmWindow.localFun (Q.phi T) (Q.L T) := rfl
theorem atD_localFun (hP : P.Valid) : (P.atD T).localFun T = P.localFunD T := by
  rw [localFun_eq_admWindow,atD_phi_valid T hP]
  rfl
theorem atD_a (hP : P.Valid) : (P.atD T).a T = (P.localFunD T).a := by
  rw [← atD_localFun T hP]; rfl
end Params
end Zeta23
end
end


section
noncomputable section
namespace Zeta23
namespace Params
lemma trGtA_concrete (P : Params) (T : ℝ) :
    PrimeSide.trGtA (P.toSetting T) (P.localFun T) = P.trGtilde T := rfl
theorem atD_trGtilde (P : Params) (T : ℝ) (hP : P.Valid) :
    (P.atD T).trGtilde T = PrimeSide.trGtA (P.toSetting T) (P.localFunD T) := by
  rw [← trGtA_concrete (P.atD T) T, atD_localFun T hP]; rfl
lemma trGtChiA_concrete (P : Params) (κ q : ℕ) (c : ℕ → ℂ) (T : ℝ) :
    ThmE.trGtChiA κ q c (P.toSetting T) (P.localFun T) = ThmE.trGtildeChi P κ q c T := rfl
theorem atD_trGtildeChi {P : Params} {κ q : ℕ} {c : ℕ → ℂ} {T : ℝ} (hP : P.Valid) :
    ThmE.trGtildeChi (P.atD T) κ q c T = ThmE.trGtChiA κ q c (P.toSetting T) (P.localFunD T) := by
  rw [← trGtChiA_concrete (P.atD T) κ q c T, atD_localFun T hP]; rfl
end Params
end Zeta23
end
end

-- Zeta23.Defs.Profile
section
noncomputable section
namespace Zeta23
theorem taperProfile_smoothTransition : TaperProfile Real.smoothTransition where
  contDiff := Real.smoothTransition.contDiff
  monotone := Real.smoothTransition.monotone
  eq_zero := fun _ hx => Real.smoothTransition.zero_of_nonpos hx
  eq_one := fun _ hx => Real.smoothTransition.one_of_one_le hx
def stdProfile : ℝ → ℝ := Real.smoothTransition
theorem taperProfile_stdProfile : TaperProfile stdProfile := taperProfile_smoothTransition
end Zeta23
end
end

-- Zeta23.ExplicitFormula
section
open MeasureTheory Complex Filter Set
open scoped Real FourierTransform Convolution ComplexConjugate ArithmeticFunction
noncomputable section
namespace Zeta23
namespace EF
def tilde (g : ℝ → ℂ) : ℝ → ℂ := fun u => conj (g (-u))
end EF
namespace EF
theorem paperFT_ofReal_eq_fourier (k : ℝ → ℂ) (τ : ℝ) :
    paperFT k τ = 𝓕 k (-τ / (2*π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold paperFT
  congr 1; ext u
  rw [smul_eq_mul,mul_comm (k u)]
  congr 1
  have : (-2*π*u*(-τ / (2*π))) = τ*u := by
    field_simp
  rw [this]
  push_cast
  ring_nf
end EF
end Zeta23
end
end

-- Zeta23.Main
section
noncomputable section
namespace Zeta23
def paramsOf (ϱ : ℝ → ℝ) (lam : ℝ) : Params := ⟨ϱ,lam,1⟩
lemma paramsOf_valid {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam≤1) :
    (paramsOf ϱ lam).Valid := ⟨hϱ,h0,h1,le_rfl⟩
end Zeta23
end
end

-- Zeta23.ThmE.Statement
section
open scoped BigOperators ComplexConjugate
open Complex Set
noncomputable section
namespace Zeta23
namespace ThmE
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def IsNontrivialZeroL (ρ : ℂ) : Prop := χ.LFunction ρ = 0∧0 < ρ.re∧ρ.re < 1
def zeroMultL (ρ : ℂ) : ℕ := (analyticOrderAt χ.LFunction ρ).toNat
structure LSeam : Prop where
  one_le_mult : ∀ ρ,IsNontrivialZeroL χ ρ → 1≤ zeroMultL χ ρ
  reflect_zero : ∀ ρ,IsNontrivialZeroL χ ρ → IsNontrivialZeroL χ (reflect ρ)
  mult_reflect : ∀ ρ,IsNontrivialZeroL χ ρ → zeroMultL χ (reflect ρ) = zeroMultL χ ρ
  finite_window : ∀ T₁ T₂ : ℝ,
    ({ρ | IsNontrivialZeroL χ ρ} ∩ {ρ | T₁ < ρ.im∧ρ.im≤ T₂}).Finite
variable {χ}
section seam_rfl
variable (hs : LSeam χ) (T₁ T₂ : ℝ)
end seam_rfl
variable (χ)
open scoped Classical in
def parity : ℕ := if χ.Even then 0 else 1
def coeff : ℕ → ℂ := fun n => χ (n : ZMod q)
end ThmE
end Zeta23
end
end

-- Zeta23.GammaFacts
section
namespace Zeta23
open Complex
open scoped ContDiff
theorem digamma_conj (z : ℂ) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  have hG : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext w
    simp only [Function.comp_apply]
    rw [Complex.Gamma_conj]
    exact Complex.conj_conj _
  have hd : deriv Complex.Gamma ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (deriv Complex.Gamma z) := by
    conv_lhs => rw [← hG, deriv_conj_conj]
    simp only [Function.comp_apply, Complex.conj_conj]
  simp only [Complex.digamma_def, logDeriv_apply]
  rw [hd, Complex.Gamma_conj, ← map_div₀]
theorem mu_even (τ : ℝ) : mu (-τ) = mu τ := by
  unfold mu
  have harg : (1 / 4 + Complex.I * ((-τ : ℝ) : ℂ) / 2 : ℂ)
      = (starRingEnd ℂ) (1 / 4 + Complex.I * (τ : ℂ) / 2) := by
    apply Complex.ext <;> simp [map_ofNat]
  rw [show ((-τ : ℝ) : ℂ) = -(τ : ℂ) by push_cast; ring] at harg ⊢
  rw [harg, digamma_conj]
  simp
private lemma gamma_ne_neg_nat {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -m := by
  intro m h
  rw [h] at hz
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
private lemma analyticAt_digamma {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.digamma z := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamD : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw =>
    (Complex.differentiableAt_Gamma w (gamma_ne_neg_nat hw)).differentiableWithinAt
  have hGamA := hGamD.analyticOnNhd hU
  have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := (hGamA z hz).deriv
  have h2 : AnalyticAt ℂ Complex.Gamma z := hGamA z hz
  have h3 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (gamma_ne_neg_nat hz)
  have h4 := h1.div h2 h3
  exact h4.congr (by
    filter_upwards with w
    rw [Complex.digamma_def, logDeriv_apply]
    rfl)
theorem mu_smooth : ContDiff ℝ ∞ mu := by
  have hc : ContDiff ℝ ∞ (fun τ : ℝ => (1 / 4 + Complex.I * (τ : ℂ) / 2 : ℂ)) := by
    have h1 : ContDiff ℝ ∞ (fun τ : ℝ => (τ : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ∞ (fun τ : ℝ => Complex.I * (τ : ℂ)) := contDiff_const.mul h1
    have h3 : ContDiff ℝ ∞ (fun τ : ℝ => Complex.I * (τ : ℂ) / 2) := by
      simpa [div_eq_mul_inv] using h2.mul contDiff_const
    exact contDiff_const.add h3
  refine contDiff_iff_contDiffAt.mpr fun τ => ?_
  have hz : (0 : ℝ) < (1 / 4 + Complex.I * (τ : ℂ) / 2 : ℂ).re := by
    simp
  have h4' : AnalyticAt ℝ Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2) :=
    AnalyticAt.restrictScalars (analyticAt_digamma hz)
  have h4 : ContDiffAt ℝ ∞ Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2) :=
    h4'.contDiffAt
  have h5 : ContDiffAt ℝ ∞
      (fun τ : ℝ => Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2)) τ :=
    h4.comp τ hc.contDiffAt
  have h6 : ContDiffAt ℝ ∞
      (fun τ : ℝ => (Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2)).re) τ :=
    (Complex.reCLM.contDiff.contDiffAt).comp τ h5
  have h7 : ContDiffAt ℝ ∞ mu τ := by
    have := (contDiffAt_const (c := (1 / (2 * Real.pi) : ℝ))).mul h6
    exact (this.sub contDiffAt_const)
  exact h7
end Zeta23
end

-- Zeta23.GammaFacts.Mu
section
noncomputable section
namespace Zeta23
namespace MuFields
open Complex Filter Topology
variable {a : ℝ}
lemma abscissa_mem (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ((a : ℂ) + Complex.I * (t : ℂ)) ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  simp at hre
  have h0 : (0 : ℤ) < k := by
    have h : (0 : ℝ) < (k : ℝ) := by rw [hre]; exact ha0
    exact_mod_cast h
  have h1 : k < 1 := by
    have h : (k : ℝ) < 1 := by rw [hre]; exact ha1
    exact_mod_cast h
  omega
lemma re_term_eq (t : ℝ) (n : ℕ) :
    ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((a : ℂ) + Complex.I * t) + n + 1)).re
      = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2) := by
  rw [Complex.sub_re]
  congr 1
  · rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / ((((n : ℝ) + 1 : ℝ)) : ℂ) = ((((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) by
        push_cast
        ring]
    exact Complex.ofReal_re _
  · rw [one_div, Complex.inv_re]
    have hre : (((a : ℂ) + Complex.I * t) + n + 1).re = (n : ℝ) + 1 + a := by
      simp
      ring
    have him : (((a : ℂ) + Complex.I * t) + n + 1).im = t := by simp
    rw [hre, Complex.normSq_apply, hre, him]
    ring
lemma re_inv_eq (t : ℝ) :
    ((1 : ℂ) / ((a : ℂ) + Complex.I * t)).re = a / (a ^ 2 + t ^ 2) := by
  rw [one_div, Complex.inv_re]
  have hre : ((a : ℂ) + Complex.I * t).re = a := by simp
  have him : ((a : ℂ) + Complex.I * t).im = t := by simp
  rw [hre, Complex.normSq_apply, hre, him]
  ring
lemma summable_re_terms (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    Summable (fun n : ℕ =>
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hs := Zeta23.DigammaSeries.summable_digamma_series (abscissa_mem ha0 ha1 t)
  have hmap := hs.map Complex.reCLM Complex.continuous_re
  refine hmap.congr fun n => ?_
  exact re_term_eq t n
theorem re_digamma_vertical (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    (Complex.digamma ((a : ℂ) + Complex.I * t)).re
      = -Real.eulerMascheroniConstant - a / (a ^ 2 + t ^ 2)
        + ∑' n : ℕ,
          (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hmem := abscissa_mem ha0 ha1 t
  have h := Zeta23.DigammaSeries.digamma_series hmem
  have hre := congrArg Complex.re h
  rw [hre]
  rw [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  congr 1
  · congr 1
    exact re_inv_eq t
  ·
    have hs := Zeta23.DigammaSeries.summable_digamma_series hmem
    have hmap := Complex.reCLM.map_tsum hs
    rw [show (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))).re
      = Complex.reCLM (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))) from rfl, hmap]
    congr 1
    funext n
    exact re_term_eq t n
theorem re_digamma_mono (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn (fun t : ℝ => (Complex.digamma ((a : ℂ) + Complex.I * t)).re)
      (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  simp only
  rw [re_digamma_vertical ha0 ha1, re_digamma_vertical ha0 ha1]
  have ht1 : (0 : ℝ) ≤ t₁ := h₁
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  have hmono1 : a / (a ^ 2 + t₂ ^ 2) ≤ a / (a ^ 2 + t₁ ^ 2) :=
    div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
  have hterm : ∀ n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2))
        ≤ 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2) := by
    intro n
    have hna : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    have h2 : ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2)
        ≤ ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2) :=
      div_le_div_of_nonneg_left hna.le (by positivity) (by linarith)
    linarith
  have hsum := (summable_re_terms ha0 ha1 t₁).tsum_le_tsum hterm
    (summable_re_terms ha0 ha1 t₂)
  linarith
lemma mu_eq (τ : ℝ) :
    Zeta23.mu τ = (1 / (2 * Real.pi))
        * (Complex.digamma ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
      - Real.log Real.pi / (2 * Real.pi) := by
  unfold Zeta23.mu
  congr 3
  push_cast
  ring
theorem mu_monotoneOn : MonotoneOn Zeta23.mu (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  rw [mu_eq, mu_eq]
  have hmono := re_digamma_mono (a := 1 / 4) (by norm_num) (by norm_num)
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₁] : (0 : ℝ) ≤ t₁ / 2))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₂] : (0 : ℝ) ≤ t₂ / 2))
    (by linarith)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2π : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have := mul_le_mul_of_nonneg_left hmono h2π
  linarith
theorem mu_zero_le (τ : ℝ) : Zeta23.mu 0 ≤ Zeta23.mu τ := by
  have heven := Zeta23.mu_even
  rcases le_total 0 τ with h | h
  · exact mu_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · have h1 : Zeta23.mu τ = Zeta23.mu (-τ) := (heven τ).symm
    rw [h1]
    exact mu_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
theorem neg_one_lt_mu_zero : (-1 : ℝ) < Zeta23.mu 0 := by
  rw [mu_eq]
  rw [show ((0 : ℝ) / 2 : ℝ) = (0 : ℝ) by norm_num]
  have hre := re_digamma_vertical (a := 1 / 4) (by norm_num) (by norm_num) 0
  rw [hre]
  have hS : (0 : ℝ) ≤ ∑' n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2)) := by
    refine tsum_nonneg fun n => ?_
    have hna : (0 : ℝ) < (n : ℝ) + 1 + 1 / 4 := by positivity
    have h1 : ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2)
        = 1 / ((n : ℝ) + 1 + 1 / 4) := by
      rw [show (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2) = ((n : ℝ) + 1 + 1 / 4) ^ 2 by ring]
      rw [sq]
      rw [div_mul_eq_div_div]
      rw [div_self hna.ne']
    rw [h1]
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1 + 1 / 4) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le h2 (by linarith)
    linarith
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hπ4 : Real.pi < 4 := Real.pi_lt_four
  have hlogπ : Real.log Real.pi < 1.4 := by
    have h1 : Real.log Real.pi < Real.log 4 := Real.log_lt_log Real.pi_pos hπ4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h3 := Real.log_two_lt_d9
    nlinarith
  have hquarter : (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 4 := by norm_num
  rw [hquarter]
  set S : ℝ := ∑' n : ℕ,
    (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2))
    with hSdef
  have hform : 1 / (2 * Real.pi) * (-Real.eulerMascheroniConstant - 4 + S)
        - Real.log Real.pi / (2 * Real.pi)
      = (-Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi) * (1 / (2 * Real.pi)) := by
    ring
  rw [hform]
  have hX : -(2 * Real.pi)
      < -Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi := by
    have hnorm : (1.4 : ℝ) = 14 / 10 := by norm_num
    linarith
  calc (-1 : ℝ) = -(2 * Real.pi) * (1 / (2 * Real.pi)) := by
        field_simp
    _ < (-Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi) * (1 / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_right hX (by positivity)
lemma trigamma_tail_le {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹ ≤ 12 / |t| := by
  have ht0 : (0 : ℝ) < |t| := by linarith
  have htsq : (0 : ℝ) < t ^ 2 := by
    have := sq_abs t
    nlinarith
  set N : ℕ := ⌈|t|⌉₊ + 2 with hN
  have hNt : |t| ≤ (N : ℝ) := by
    calc |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by
          rw [hN]
          push_cast
          linarith
  have hNle : (N : ℝ) ≤ |t| + 3 := by
    rw [hN]
    push_cast
    have := Nat.ceil_lt_add_one (abs_nonneg t)
    linarith
  have hsummable : Summable (fun n : ℕ => (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) ?_ ?_
    · have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at h3
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      nlinarith
  rw [← hsummable.sum_add_tsum_nat_add N]
  have hhead : ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹
      ≤ (N : ℝ) * (t ^ 2)⁻¹ := by
    have h1 : ∀ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := by
      intro i _
      gcongr
      nlinarith [sq_nonneg ((1 / 4 : ℝ) + i)]
    calc ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ _i ∈ Finset.range N, (t ^ 2)⁻¹ := Finset.sum_le_sum h1
      _ = (N : ℝ) * (t ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]
  have htail : ∑' i : ℕ, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹
      ≤ ((N : ℝ) - 1)⁻¹ := by
    have hN2 : (2 : ℕ) ≤ N := by
      rw [hN]
      omega
    push_cast
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun K => ?_
    have hterm : ∀ i : ℕ, (((1 / 4 : ℝ) + (i + N)) ^ 2 + t ^ 2)⁻¹
        ≤ ((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹ := by
      intro i
      have hiN1 : (1 : ℝ) ≤ (i : ℝ) + N - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have := Nat.cast_nonneg (α := ℝ) i
        linarith
      have hpos1 : (0 : ℝ) < (i : ℝ) + N - 1 := by linarith
      have hpos2 : (0 : ℝ) < (i : ℝ) + N := by linarith
      have hsub : ((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹
          = (((i : ℝ) + N - 1) * ((i : ℝ) + N))⁻¹ := by
        rw [inv_sub_inv hpos1.ne' hpos2.ne']
        ring_nf
      rw [hsub]
      have hd1 : (0 : ℝ) < ((i : ℝ) + N - 1) * ((i : ℝ) + N) := mul_pos hpos1 hpos2
      have hd2 : ((i : ℝ) + N - 1) * ((i : ℝ) + N)
          ≤ ((1 / 4 : ℝ) + ((i : ℝ) + (N : ℝ))) ^ 2 + t ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) i, sq_nonneg t]
      have h3 := one_div_le_one_div_of_le hd1 hd2
      simpa [one_div] using h3
    calc ∑ i ∈ Finset.range K, (((1 / 4 : ℝ) + (i + N)) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range K, (((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((N : ℝ) - 1)⁻¹ - ((K : ℝ) + N - 1)⁻¹ := by
          have htel := Finset.sum_range_sub' (f := fun i : ℕ => ((i : ℝ) + N - 1)⁻¹) K
          simp only [Nat.cast_zero, zero_add] at htel
          rw [← htel]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hx : (((i + 1 : ℕ) : ℝ) + N - 1)⁻¹ = ((i : ℝ) + N)⁻¹ := by
            push_cast
            ring_nf
          rw [hx]
      _ ≤ ((N : ℝ) - 1)⁻¹ := by
          have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          have : (0 : ℝ) < (K : ℝ) + N - 1 := by
            have := Nat.cast_nonneg (α := ℝ) K
            linarith
          have : (0 : ℝ) ≤ ((K : ℝ) + N - 1)⁻¹ := by positivity
          linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℕ) ≤ N := by
      rw [hN]
      omega
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  have hNm1 : |t| ≤ (N : ℝ) - 1 := by
    rw [hN]
    push_cast
    have := Nat.le_ceil |t|
    linarith
  have htail2 : ((N : ℝ) - 1)⁻¹ ≤ |t|⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le ht0 hNm1
  have hhead2 : (N : ℝ) * (t ^ 2)⁻¹ ≤ 10 / |t| := by
    have hts : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [hts]
    rw [div_eq_mul_inv]
    have h1 : (N : ℝ) ≤ 7 * |t| := by linarith
    calc (N : ℝ) * ((|t| ^ 2)⁻¹) ≤ 7 * |t| * ((|t| ^ 2)⁻¹) := by
          gcongr
      _ = 7 * |t|⁻¹ := by
          field_simp
      _ ≤ 10 * |t|⁻¹ := by
          have : (0 : ℝ) ≤ |t|⁻¹ := by positivity
          linarith
  calc (∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹)
        + ∑' i : ℕ, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹
      ≤ (N : ℝ) * (t ^ 2)⁻¹ + ((N : ℝ) - 1)⁻¹ := add_le_add hhead htail
    _ ≤ 10 / |t| + |t|⁻¹ := add_le_add hhead2 htail2
    _ ≤ 12 / |t| := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have : (0 : ℝ) ≤ |t|⁻¹ := by positivity
        linarith
lemma summable_quarter_line (t : ℝ) :
    Summable (fun n : ℕ => (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) ?_ ?_
  · have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
      funext n
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [heq] at h3
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    nlinarith
theorem mu_deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv Zeta23.mu τ| ≤ C / |τ| := by
  refine ⟨24 / Real.pi, fun τ hτ => ?_⟩
  have hτ0 : (0 : ℝ) < |τ| := by linarith
  set zA : ℂ := (1 / 4 : ℂ) + (Complex.I / 2) * (τ : ℂ) with hzA
  have hzA_eq : zA = ((1 / 4 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) := by
    rw [hzA]
    push_cast
    ring
  have hmem : zA ∈ Complex.integerComplement := by
    rw [hzA_eq]
    exact abscissa_mem (by norm_num) (by norm_num) (τ / 2)
  have hψd : DifferentiableAt ℂ Complex.digamma zA :=
    Zeta23.Stirling.differentiableAt_digamma hmem
  have hginner : HasDerivAt (fun x : ℝ => (1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ))
      (Complex.I / 2) τ := by
    have h1 : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.const_mul (Complex.I / 2)).const_add ((1 / 4 : ℂ))
    simpa using h2
  have hcompd : HasDerivAt
      (fun x : ℝ => Complex.digamma ((1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ)))
      ((Complex.I / 2) • deriv Complex.digamma zA) τ := by
    have h3 := HasDerivAt.scomp τ hψd.hasDerivAt hginner
    exact h3
  have hre : HasDerivAt
      (fun x : ℝ => (Complex.digamma ((1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ))).re)
      (((Complex.I / 2) • deriv Complex.digamma zA).re) τ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcompd)
  have hmuD : HasDerivAt Zeta23.mu
      (1 / (2 * Real.pi) * (((Complex.I / 2) • deriv Complex.digamma zA).re)) τ := by
    have h4 := (hre.const_mul (1 / (2 * Real.pi))).sub_const (Real.log Real.pi / (2 * Real.pi))
    have h5 : Zeta23.mu = fun x : ℝ =>
        1 / (2 * Real.pi) * (Complex.digamma ((1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ))).re
          - Real.log Real.pi / (2 * Real.pi) := by
      funext x
      unfold Zeta23.mu
      rw [show ((1 / 4 : ℂ) + Complex.I * (x : ℂ) / 2)
          = (1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ) from by ring]
    rw [h5]
    exact h4
  rw [hmuD.deriv]
  have htri := Zeta23.Stirling.hasSum_trigamma hmem
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖
      = (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := by
    intro n
    have hre2 : (zA + n).re = (1 / 4 : ℝ) + n := by
      rw [hzA_eq]
      simp
    have him2 : (zA + n).im = τ / 2 := by
      rw [hzA_eq]
      simp
    rw [norm_div, norm_one, norm_pow, one_div]
    congr 1
    rw [show ‖zA + (n : ℂ)‖ ^ 2 = Complex.normSq (zA + n) from Complex.sq_norm _,
      Complex.normSq_apply, hre2, him2]
    ring
  have hsummable_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (zA + n) ^ 2‖) := by
    refine (summable_quarter_line (τ / 2)).congr fun n => ?_
    exact (hnorm_term n).symm
  have hψ'bound : ‖deriv Complex.digamma zA‖ ≤ 24 / |τ| := by
    have h6 : deriv Complex.digamma zA = ∑' n : ℕ, (1 : ℂ) / (zA + n) ^ 2 := htri.tsum_eq.symm
    rw [h6]
    calc ‖∑' n : ℕ, (1 : ℂ) / (zA + n) ^ 2‖ ≤ ∑' n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖ :=
          norm_tsum_le_tsum_norm hsummable_norm
      _ = ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := by
          congr 1
          funext n
          exact hnorm_term n
      _ ≤ 12 / |τ / 2| := trigamma_tail_le (by
          rw [abs_div]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          linarith)
      _ = 24 / |τ| := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          field_simp
          norm_num
  have hval : |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ ‖deriv Complex.digamma zA‖ / 2 := by
    calc |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
        ≤ ‖(Complex.I / 2) • deriv Complex.digamma zA‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.I / 2‖ * ‖deriv Complex.digamma zA‖ := norm_smul _ _
      _ = ‖deriv Complex.digamma zA‖ / 2 := by
          rw [norm_div, Complex.norm_I]
          rw [show ‖(2 : ℂ)‖ = 2 from by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by norm_num)]]
          ring
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ 1 / (2 * Real.pi) * (‖deriv Complex.digamma zA‖ / 2) := by
        gcongr
    _ ≤ 1 / (2 * Real.pi) * ((24 / |τ|) / 2) := by
        gcongr
    _ ≤ (24 / Real.pi) / |τ| := by
        rw [div_div, div_mul_eq_mul_div, one_mul]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        ring_nf
        have e1 : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hπ.ne'
        have e2 : |τ| * |τ|⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
        nlinarith [e1, e2]
end MuFields
end Zeta23
end
end

-- Zeta23.GammaFacts.IntMu
section
noncomputable section
namespace Zeta23
namespace MuInts
open MeasureTheory intervalIntegral
def StirlingHyp : Prop := ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
  |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2
lemma integral_main_eq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
      = T * ell1 T / (2 * Real.pi) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hftc : ∀ τ ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ => (1 / (2 * Real.pi)) * (x * Real.log (x / (2 * Real.pi)) - x))
        ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) τ :=
      (hasDerivAt_id τ).div_const _
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)))
        (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) τ := by
      have h3 := (Real.hasDerivAt_log (by positivity : τ / (2 * Real.pi) ≠ 0)).comp τ h1
      have heq : 1 / (2 * Real.pi) / (τ / (2 * Real.pi))
          = (τ / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi)) := by ring
      rw [heq]
      exact h3
    have h4 : HasDerivAt (fun x : ℝ => x * Real.log (x / (2 * Real.pi)))
        (Real.log (τ / (2 * Real.pi)) + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi)))) τ := by
      have h4a := (hasDerivAt_id τ).mul h2
      have heq : Real.log (τ / (2 * Real.pi)) + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi)))
          = 1 * Real.log (τ / (2 * Real.pi))
            + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) := by ring
      rw [heq]
      exact h4a
    have h5 := (h4.sub (hasDerivAt_id τ)).const_mul (1 / (2 * Real.pi))
    have hτne : τ ≠ 0 := hτ0.ne'
    have heq : (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
        = 1 / (2 * Real.pi) * (Real.log (τ / (2 * Real.pi))
            + τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) - 1) := by
      have hmul : τ * (1 / (2 * Real.pi) / (τ / (2 * Real.pi))) = 1 := by
        field_simp
      rw [hmul]
      ring
    rw [heq]
    exact h5
  have hcont : IntervalIntegrable
      (fun τ : ℝ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    exact ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _)).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hftc hcont]
  have h2T : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log (T / (2 * Real.pi)) := by
    rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  rw [h2T]
  unfold ell1 l
  field_simp
  ring
theorem int_mu_of_stirling (hst : StirlingHyp) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), Zeta23.mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T := by
  obtain ⟨C, hC⟩ := hst
  have hC0 : 0 ≤ C := by
    have h := hC 1 (by norm_num)
    have := abs_nonneg (Zeta23.mu 1 - 1 / (2 * Real.pi) * Real.log (|1| / (2 * Real.pi)))
    nlinarith
  have hμcont : Continuous Zeta23.mu := Zeta23.mu_smooth.continuous
  refine ⟨C, 1, fun T hT => ?_⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hint_mu : IntervalIntegrable Zeta23.mu volume T (2 * T) :=
    hμcont.intervalIntegrable _ _
  have hint_main : IntervalIntegrable
      (fun τ : ℝ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _)).continuousWithinAt
  have hsplit : (∫ τ in T..(2 * T), Zeta23.mu τ)
      = (∫ τ in T..(2 * T), (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
        + ∫ τ in T..(2 * T),
            (Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) := by
    rw [← intervalIntegral.integral_add hint_main (hint_mu.sub hint_main)]
    congr 1
    funext τ
    ring
  rw [hsplit, integral_main_eq hT0]
  rw [add_sub_cancel_left]
  have herr_int : IntervalIntegrable
      (fun τ : ℝ => Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
      volume T (2 * T) := hint_mu.sub hint_main
  have hbound : ∀ τ ∈ Set.Icc T (2 * T),
      |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ1 : (1 : ℝ) ≤ τ := le_trans hT hτ.1
    have habs : |τ| = τ := abs_of_pos (by linarith)
    have h := hC τ (by rwa [habs])
    rwa [habs] at h
  have hCtau : IntervalIntegrable (fun τ : ℝ => C / τ ^ 2) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact (continuousAt_const.div (continuousAt_pow _ _) (by positivity)).continuousWithinAt
  have hCint : ∫ τ in T..(2 * T), C / τ ^ 2 = C / (2 * T) := by
    have hftc2 : ∀ τ ∈ Set.uIcc T (2 * T),
        HasDerivAt (fun x : ℝ => -C / x) (C / τ ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by linarith)] at hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / τ ^ 2) τ := (hasDerivAt_id τ).inv hτ0.ne'
      have h1 := hinv.const_mul (-C)
      have h3 : (fun x : ℝ => -C * x⁻¹) = fun x : ℝ => -C / x := by
        funext x
        ring
      rw [h3] at h1
      have heq : C / τ ^ 2 = -C * (-1 / τ ^ 2) := by ring
      rw [heq]
      exact h1
    rw [integral_eq_sub_of_hasDerivAt hftc2 hCtau]
    field_simp
    ring
  calc |∫ τ in T..(2 * T),
        (Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))|
      ≤ ∫ τ in T..(2 * T),
          |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ τ in T..(2 * T), C / τ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) herr_int.abs hCtau ?_
        intro τ hτ
        exact hbound τ hτ
    _ = C / (2 * T) := hCint
    _ ≤ C / T := by
        have h2 : (0 : ℝ) < 2 * T := by linarith
        rw [div_le_div_iff₀ h2 hT0]
        nlinarith
lemma integral_main_sq_eq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), Real.log (τ / (2 * Real.pi)) ^ 2
      = T * (ell1 T ^ 2 + 1 - 2 * Real.log 2 ^ 2) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hftc : ∀ τ ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ =>
          x * (Real.log (x / (2 * Real.pi)) ^ 2 - 2 * Real.log (x / (2 * Real.pi)) + 2))
        (Real.log (τ / (2 * Real.pi)) ^ 2) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) τ :=
      (hasDerivAt_id τ).div_const _
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) (1 / τ) τ := by
      have h3 := (Real.hasDerivAt_log (by positivity : τ / (2 * Real.pi) ≠ 0)).comp τ h1
      have heq : 1 / τ = (τ / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi)) := by
        rw [inv_div]
        field_simp
      rw [heq]
      exact h3
    have h4 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)) ^ 2)
        (2 * Real.log (τ / (2 * Real.pi)) * (1 / τ)) τ := by
      have h5 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi)) ^ 2)
          ((2 : ℕ) * Real.log (τ / (2 * Real.pi)) ^ (2 - 1) * (1 / τ)) τ := h2.pow 2
      convert h5 using 1
      norm_num
    have h6 : HasDerivAt (fun x : ℝ =>
        Real.log (x / (2 * Real.pi)) ^ 2 - 2 * Real.log (x / (2 * Real.pi)) + 2)
        (2 * Real.log (τ / (2 * Real.pi)) * (1 / τ) - 2 * (1 / τ)) τ := by
      have h7 := (h4.sub (h2.const_mul 2)).add_const 2
      exact h7
    have h8 := (hasDerivAt_id τ).mul h6
    have hτne : τ ≠ 0 := hτ0.ne'
    have heq : Real.log (τ / (2 * Real.pi)) ^ 2
        = 1 * (Real.log (τ / (2 * Real.pi)) ^ 2 - 2 * Real.log (τ / (2 * Real.pi)) + 2)
          + τ * (2 * Real.log (τ / (2 * Real.pi)) * (1 / τ) - 2 * (1 / τ)) := by
      field_simp
      ring
    rw [heq]
    exact h8
  have hcont : IntervalIntegrable
      (fun τ : ℝ => Real.log (τ / (2 * Real.pi)) ^ 2) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    exact (((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _)).pow 2).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hftc hcont]
  have h2T : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log (T / (2 * Real.pi)) := by
    rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  rw [h2T]
  unfold ell1 l
  ring
set_option maxHeartbeats 1600000 in
theorem int_mu_sq_of_stirling (hst : StirlingHyp) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), Zeta23.mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  obtain ⟨C, hC⟩ := hst
  have hC0 : 0 ≤ C := by
    have h := hC 1 (by norm_num)
    have := abs_nonneg (Zeta23.mu 1 - 1 / (2 * Real.pi) * Real.log (|1| / (2 * Real.pi)))
    nlinarith
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hμcont : Continuous Zeta23.mu := Zeta23.mu_smooth.continuous
  set C₂ : ℝ := C * (1 + C) + 1 with hC₂
  have hC₂0 : (0 : ℝ) < C₂ := by nlinarith
  refine ⟨8 * (1 + 2 * Real.log 2 ^ 2) + 1,
    max (2 * Real.pi * Real.exp 4) (32 * Real.pi ^ 2 * C₂), fun T hT => ?_⟩
  set m : ℝ := Real.log 2 with hm
  have hm0 : (0 : ℝ) < m := Real.log_pos (by norm_num)
  have hm1 : m < 1 := by
    rw [hm]
    have := Real.log_two_lt_d9
    linarith
  have hT1 : 2 * Real.pi * Real.exp 4 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 32 * Real.pi ^ 2 * C₂ ≤ T := le_trans (le_max_right _ _) hT
  have hexp1 : (1 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ)]
  have hL4 : (4 : ℝ) ≤ l T := by
    unfold l
    rw [show (4 : ℝ) = Real.log (Real.exp 4) from (Real.log_exp 4).symm]
    apply Real.log_le_log (Real.exp_pos 4)
    rw [le_div_iff₀ (by positivity)]
    linarith
  set L : ℝ := l T with hLdef
  have hL0 : (0 : ℝ) < L := by linarith
  have hL_le_T : L ≤ T := by
    rw [hLdef]
    unfold l
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2 * Real.pi))
    have h2 : T / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    linarith
  have hell : ell1 T = L + 2 * m - 1 := by
    unfold ell1
    rw [← hLdef, ← hm]
  have hell_pos : (0 : ℝ) < ell1 T := by
    rw [hell]
    nlinarith
  have hell_ge : L / 2 ≤ ell1 T := by
    rw [hell]
    nlinarith
  have hell2 : L ^ 2 / 4 ≤ ell1 T ^ 2 := by
    nlinarith [hell_ge, hL0, hell_pos]
  have hmain_bound : ∀ τ ∈ Set.Icc T (2 * T),
      |(1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| ≤ (L + m) / (2 * Real.pi) := by
    intro τ hτ
    have hτT : T ≤ τ := hτ.1
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτT
    have hlog_nonneg : (0 : ℝ) ≤ Real.log (τ / (2 * Real.pi)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hlog_le : Real.log (τ / (2 * Real.pi)) ≤ L + m := by
      have h1 : Real.log (τ / (2 * Real.pi)) ≤ Real.log (2 * T / (2 * Real.pi)) := by
        apply Real.log_le_log (by positivity)
        gcongr
        exact hτ.2
      have h2 : Real.log (2 * T / (2 * Real.pi)) = m + L := by
        rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
          Real.log_mul (by norm_num) (by positivity), hm, hLdef]
        rfl
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)),
      abs_of_nonneg hlog_nonneg]
    rw [one_div, div_eq_mul_inv (L + m), mul_comm (L + m)]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have herr_bound : ∀ τ ∈ Set.Icc T (2 * T),
      |Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2|
        ≤ C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C) := by
    intro τ hτ
    have hτT : T ≤ τ := hτ.1
    have hτ1 : (1 : ℝ) ≤ τ := by nlinarith
    have habs : |τ| = τ := abs_of_pos (by linarith)
    have herr := hC τ (by rwa [habs])
    rw [habs] at herr
    have hmb := hmain_bound τ hτ
    have hsq : Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2
        = (Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
          * (Zeta23.mu τ + (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) := by
      ring
    rw [hsq, abs_mul]
    have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
    have hCτ : C / τ ^ 2 ≤ C := by
      rw [div_le_iff₀ hτ2]
      have hτsq1 : (1 : ℝ) ≤ τ ^ 2 := by nlinarith
      nlinarith
    have hsum_bound : |Zeta23.mu τ + (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))|
        ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by
      have h4 := abs_sub_abs_le_abs_sub (Zeta23.mu τ)
        ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi)))
      have h5 : |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| ≤ C :=
        le_trans herr hCτ
      have h3 : |Zeta23.mu τ| ≤ (L + m) / (2 * Real.pi) + C := by linarith
      calc |Zeta23.mu τ + (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))|
          ≤ |Zeta23.mu τ| + |(1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))| :=
            abs_add_le _ _
        _ ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by linarith
    exact mul_le_mul herr hsum_bound (abs_nonneg _) (by positivity)
  have hint_mu2 : IntervalIntegrable (fun τ : ℝ => Zeta23.mu τ ^ 2) volume T (2 * T) :=
    (hμcont.pow 2).intervalIntegrable _ _
  have hint_main2 : IntervalIntegrable
      (fun τ : ℝ => ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)
      volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((continuousAt_const.mul ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _))).pow 2).continuousWithinAt
  have hCtau2 : IntervalIntegrable
      (fun τ : ℝ => C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C)) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((continuousAt_const.div (continuousAt_pow _ _) (by positivity)).mul
      continuousAt_const).continuousWithinAt
  have hmain2 : ∫ τ in T..(2 * T), ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2
      = (1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2)) := by
    rw [show (fun τ : ℝ => ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)
        = fun τ : ℝ => (1 / (4 * Real.pi ^ 2)) * Real.log (τ / (2 * Real.pi)) ^ 2
      from funext fun τ => by field_simp; ring]
    rw [intervalIntegral.integral_const_mul, integral_main_sq_eq hT0, hm]
  have hsplit : (∫ τ in T..(2 * T), Zeta23.mu τ ^ 2)
      = (∫ τ in T..(2 * T), ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)
        + ∫ τ in T..(2 * T),
            (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2) := by
    rw [← intervalIntegral.integral_add hint_main2 (hint_mu2.sub hint_main2)]
    congr 1
    funext τ
    ring
  have hCint : ∫ τ in T..(2 * T), C / τ ^ 2 = C / (2 * T) := by
    have hftc2 : ∀ τ ∈ Set.uIcc T (2 * T),
        HasDerivAt (fun x : ℝ => -C / x) (C / τ ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by linarith)] at hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / τ ^ 2) τ :=
        (hasDerivAt_id τ).inv hτ0.ne'
      have h1 := hinv.const_mul (-C)
      have h3 : (fun x : ℝ => -C * x⁻¹) = fun x : ℝ => -C / x := by
        funext x
        ring
      rw [h3] at h1
      have heq : C / τ ^ 2 = -C * (-1 / τ ^ 2) := by ring
      rw [heq]
      exact h1
    have hCtau : IntervalIntegrable (fun τ : ℝ => C / τ ^ 2) volume T (2 * T) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      intro τ hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      exact (continuousAt_const.div (continuousAt_pow _ _)
        (by positivity)).continuousWithinAt
    rw [integral_eq_sub_of_hasDerivAt hftc2 hCtau]
    field_simp
    ring
  have herrI : |∫ τ in T..(2 * T),
      (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)|
      ≤ (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) := by
    have hCint2 : ∫ τ in T..(2 * T), C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C)
        = (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) := by
      rw [show (fun τ : ℝ => C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C))
          = fun τ : ℝ => (2 * ((L + m) / (2 * Real.pi)) + C) * (C / τ ^ 2)
        from funext fun τ => by ring]
      rw [intervalIntegral.integral_const_mul, hCint]
      ring
    calc |∫ τ in T..(2 * T),
          (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)|
        ≤ ∫ τ in T..(2 * T),
            |Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ τ in T..(2 * T), C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_mu2.sub hint_main2).abs hCtau2 ?_
          intro τ hτ
          exact herr_bound τ hτ
      _ = (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) := hCint2
  rw [hsplit, hmain2]
  set X : ℝ := T * ell1 T ^ 2 / (4 * Real.pi ^ 2) / L ^ 2 with hX
  have hX1 : T / (16 * Real.pi ^ 2) ≤ X := by
    rw [hX, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hell2, hT0.le, sq_nonneg L, mul_pos hT0 (mul_pos hπ hπ)]
  have hX0 : (0 : ℝ) < X := by
    rw [hX]
    positivity
  have htri : |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
      + (∫ τ in T..(2 * T),
          (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
      - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
          - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        + |∫ τ in T..(2 * T),
            (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)| := by
    have h1 := abs_add_le
      ((1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
        - T * ell1 T ^ 2 / (4 * Real.pi ^ 2))
      (∫ τ in T..(2 * T),
        (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
    calc |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
        + (∫ τ in T..(2 * T),
            (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
        - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        = |((1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
            - T * ell1 T ^ 2 / (4 * Real.pi ^ 2))
          + ∫ τ in T..(2 * T),
              (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)| := by
          congr 1
          ring
      _ ≤ _ := h1
  have hmain_dev : |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
      - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ 8 * (1 + 2 * m ^ 2) * X := by
    have h1 : (1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
        - T * ell1 T ^ 2 / (4 * Real.pi ^ 2) = T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2) := by
      ring
    rw [h1, abs_div, abs_mul, abs_of_pos hT0,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
    have habs1 : |1 - 2 * m ^ 2| ≤ 1 + 2 * m ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg m]
    calc T * |1 - 2 * m ^ 2| / (4 * Real.pi ^ 2)
        ≤ T * (1 + 2 * m ^ 2) / (4 * Real.pi ^ 2) := by gcongr
      _ = 4 * (1 + 2 * m ^ 2) * (T / (16 * Real.pi ^ 2)) := by ring
      _ ≤ 4 * (1 + 2 * m ^ 2) * X := by
          gcongr
      _ ≤ 8 * (1 + 2 * m ^ 2) * X := by nlinarith [hX0, sq_nonneg m]
  have herr_final : (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) ≤ 1 * X := by
    have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hb1 : 2 * ((L + m) / (2 * Real.pi)) ≤ L := by
      have h2a : (L + m) / (2 * Real.pi) ≤ (L + 1) / (2 * Real.pi) := by
        gcongr
      have h2b : (L + 1) / (2 * Real.pi) ≤ (L + 1) / 6 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
      have h3 : (L + 1) / 6 ≤ L / 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith
      linarith
    have hb2 : 2 * ((L + m) / (2 * Real.pi)) + C ≤ (1 + C) * L := by
      have h4 : C ≤ C * L := by nlinarith
      nlinarith
    have hb3 : (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C) ≤ C₂ * L / T := by
      have h5 : (0 : ℝ) ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by positivity
      have h6 : (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C)
          ≤ (C / (2 * T)) * ((1 + C) * L) := by
        apply mul_le_mul_of_nonneg_left hb2 (by positivity)
      calc (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C)
          ≤ (C / (2 * T)) * ((1 + C) * L) := h6
        _ = (C * (1 + C)) * L / (2 * T) := by ring
        _ ≤ C₂ * L / T := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            have h7 : (0 : ℝ) ≤ C * (1 + C) := by nlinarith
            nlinarith [mul_nonneg (mul_nonneg h7 hL0.le) hT0.le, hL0.le, hT0.le]
    have hb4 : C₂ * L / T ≤ C₂ := by
      rw [div_le_iff₀ hT0]
      nlinarith
    have hb5 : C₂ ≤ T / (32 * Real.pi ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb6 : T / (32 * Real.pi ^ 2) ≤ T / (16 * Real.pi ^ 2) := by
      apply div_le_div_of_nonneg_left hT0.le (by positivity)
      nlinarith
    rw [one_mul]
    calc (C / (2 * T)) * (2 * ((L + m) / (2 * Real.pi)) + C)
        ≤ C₂ * L / T := hb3
      _ ≤ C₂ := hb4
      _ ≤ T / (32 * Real.pi ^ 2) := hb5
      _ ≤ T / (16 * Real.pi ^ 2) := hb6
      _ ≤ X := hX1
  calc |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
      + (∫ τ in T..(2 * T),
          (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2))
      - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ |(1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
          - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        + |∫ τ in T..(2 * T),
            (Zeta23.mu τ ^ 2 - ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ 2)| := htri
    _ ≤ 8 * (1 + 2 * m ^ 2) * X + 1 * X := by
        have := le_trans herrI herr_final
        linarith [hmain_dev]
    _ = (8 * (1 + 2 * m ^ 2) + 1) * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / L ^ 2 := by
        rw [hX]
        ring
end MuInts
end Zeta23
end
end

-- Zeta23.GammaFacts.StirlingVert
section
noncomputable section
namespace Zeta23
namespace StirlingVert
open Complex Filter Topology MeasureTheory intervalIntegral Set
section RePart
theorem mu_stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2 := by
  refine ⟨20 / (2 * Real.pi), fun τ hτ => ?_⟩
  have hπ := Real.pi_pos
  have ht : 1 / 2 ≤ |τ / 2| := by rw [abs_div, abs_two]; linarith
  have h := re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num) ht
  have hτ0 : 0 < |τ| := by linarith
  set D : ℝ := (Complex.digamma ((((1:ℝ) / 4 : ℝ)) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
    - Real.log |τ / 2| with hD
  have hD5 : |D| ≤ 5 / (τ / 2) ^ 2 := h
  have hlogs : Real.log (|τ| / (2 * Real.pi)) = Real.log |τ / 2| - Real.log Real.pi := by
    rw [abs_div, abs_two, Real.log_div hτ0.ne' (by positivity), Real.log_div hτ0.ne' two_ne_zero,
      Real.log_mul two_ne_zero hπ.ne']
    ring
  have key : Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * D := by
    rw [Zeta23.MuFields.mu_eq τ, hlogs, hD]
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |D| ≤ 1 / (2 * Real.pi) * (5 / (τ / 2) ^ 2) := by gcongr
    _ = 20 / (2 * Real.pi) / τ ^ 2 := by field_simp; ring
end RePart
end StirlingVert
end Zeta23
end
end

-- Zeta23.GammaFacts.Complete
section
noncomputable section
namespace Zeta23
theorem gammaFacts_of_stirling (hst : MuInts.StirlingHyp) : GammaFacts :=
  ⟨mu_even, mu_smooth, MuFields.mu_monotoneOn, MuFields.mu_zero_le, MuFields.neg_one_lt_mu_zero,
    hst, MuFields.mu_deriv_bound, MuInts.int_mu_of_stirling hst, MuInts.int_mu_sq_of_stirling hst⟩
theorem gammaFacts : GammaFacts := gammaFacts_of_stirling StirlingVert.mu_stirling
end Zeta23
end
end

-- Zeta23.WeilEF.GammaRBracket
section
noncomputable section
namespace Zeta23
namespace WeilEF
open Complex
theorem digamma_conj {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma (starRingEnd ℂ z) = starRingEnd ℂ (Complex.digamma z) := by
  have hz' : starRingEnd ℂ z ∈ Complex.integerComplement := by
    rintro ⟨k,hk⟩
    apply hz
    refine ⟨k,?_⟩
    have := congrArg (starRingEnd ℂ) hk
    simpa using this
  have h1 := Zeta23.DigammaSeries.hasSum_digamma_series hz
  have h2 := Zeta23.DigammaSeries.hasSum_digamma_series hz'
  have h1c : HasSum (fun n : ℕ => 1 / ((n : ℂ)+1) - 1 / (starRingEnd ℂ z+n+1))
      (starRingEnd ℂ (Complex.digamma z+(Real.eulerMascheroniConstant : ℂ)+1 / z)) := by
    have := (Complex.hasSum_conj' ).mpr h1
    refine this.congr_fun fun n => ?_
    simp only [map_sub,map_div₀,map_one,map_add,map_natCast]
  have huniq := h2.unique h1c
  have e : starRingEnd ℂ (Complex.digamma z+(Real.eulerMascheroniConstant : ℂ)+1 / z)
      = starRingEnd ℂ (Complex.digamma z)+(Real.eulerMascheroniConstant : ℂ)
        + 1 / starRingEnd ℂ z := by
    simp only [map_add,map_div₀,map_one,Complex.conj_ofReal]
  rw [e] at huniq
  linear_combination huniq
end WeilEF
end Zeta23
end
end

-- Zeta23.ThmE.IntMuChi
section
noncomputable section
namespace Zeta23
namespace ThmE
namespace IntMuChi
open MeasureTheory intervalIntegral
section Generic
variable {g : ℝ → ℝ}
theorem int_g_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ,1≤|τ| →
      |g τ - (1 / (2*Real.pi))*Real.log (|τ| / (2*Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : 1≤ T) :
    |(∫ τ in T..(2*T),g τ) - T*ell1 T / (2*Real.pi)| ≤ C / T := by
  have hC0 : 0≤ C := by
    have h := hC 1 (by norm_num)
    have := abs_nonneg (g 1 - 1 / (2*Real.pi)*Real.log (|1| / (2*Real.pi)))
    nlinarith
  have hμcont : Continuous g := hcont
  have hT0 : (0 : ℝ) < T := by linarith
  have hint_mu : IntervalIntegrable g volume T (2*T) :=
    hμcont.intervalIntegrable _ _
  have hint_main : IntervalIntegrable
      (fun τ : ℝ => (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) volume T (2*T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    refine ContinuousOn.mul continuousOn_const ?_
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _)).continuousWithinAt
  have hsplit : (∫ τ in T..(2*T),g τ)
      = (∫ τ in T..(2*T),(1 / (2*Real.pi))*Real.log (τ / (2*Real.pi)))
        + ∫ τ in T..(2*T),
            (g τ - (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) := by
    rw [← intervalIntegral.integral_add hint_main (hint_mu.sub hint_main)]
    congr 1
    funext τ
    ring
  rw [hsplit,MuInts.integral_main_eq hT0]
  rw [add_sub_cancel_left]
  have herr_int : IntervalIntegrable
      (fun τ : ℝ => g τ - (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi)))
      volume T (2*T) := hint_mu.sub hint_main
  have hbound : ∀ τ ∈ Set.Icc T (2*T),
      |g τ - (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ1 : (1 : ℝ)≤τ := le_trans hT hτ.1
    have habs : |τ| = τ := abs_of_pos (by linarith)
    have h := hC τ (by rwa [habs])
    rwa [habs] at h
  have hCtau : IntervalIntegrable (fun τ : ℝ => C / τ ^ 2) volume T (2*T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact (continuousAt_const.div (continuousAt_pow _ _) (by positivity)).continuousWithinAt
  have hCint : ∫ τ in T..(2*T),C / τ ^ 2 = C / (2*T) := by
    have hftc2 : ∀ τ ∈ Set.uIcc T (2*T),
        HasDerivAt (fun x : ℝ => -C / x) (C / τ ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by linarith)] at hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / τ ^ 2) τ := (hasDerivAt_id τ).inv hτ0.ne'
      have h1 := hinv.const_mul (-C)
      have h3 : (fun x : ℝ => -C*x⁻¹) = fun x : ℝ => -C / x := by
        funext x
        ring
      rw [h3] at h1
      have heq : -C*(-1 / τ ^ 2) = C / τ ^ 2 := by ring
      rw [heq] at h1
      exact h1
    rw [integral_eq_sub_of_hasDerivAt hftc2 hCtau]
    field_simp
    ring
  calc |∫ τ in T..(2*T),
        (g τ - (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi)))|
      ≤ ∫ τ in T..(2*T),
          |g τ - (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _≤∫ τ in T..(2*T),C / τ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) herr_int.abs hCtau ?_
        intro τ hτ
        exact hbound τ hτ
    _ = C / (2*T) := hCint
    _≤ C / T := by
        have h2 : (0 : ℝ) < 2*T := by linarith
        rw [div_le_div_iff₀ h2 hT0]
        nlinarith
set_option maxHeartbeats 1600000 in
theorem int_g_sq_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ,1≤|τ| →
      |g τ - (1 / (2*Real.pi))*Real.log (|τ| / (2*Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : max (2*Real.pi*Real.exp 4) (32*Real.pi ^ 2*(C*(1+C)+1))≤ T) :
    |(∫ τ in T..(2*T),g τ ^ 2) - T*ell1 T ^ 2 / (4*Real.pi ^ 2)|
      ≤ (8*(1+2*Real.log 2 ^ 2)+1)*(T*ell1 T ^ 2 / (4*Real.pi ^ 2)) / l T ^ 2 := by
  have hC0 : 0≤ C := by
    have h := hC 1 (by norm_num)
    have := abs_nonneg (g 1 - 1 / (2*Real.pi)*Real.log (|1| / (2*Real.pi)))
    nlinarith
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hμcont : Continuous g := hcont
  set C₂ : ℝ := C*(1+C)+1 with hC₂
  have hC₂0 : (0 : ℝ) < C₂ := by nlinarith
  set m : ℝ := Real.log 2 with hm
  have hm0 : (0 : ℝ) < m := Real.log_pos (by norm_num)
  have hm1 : m < 1 := by
    rw [hm]
    have := Real.log_two_lt_d9
    linarith
  have hT1 : 2*Real.pi*Real.exp 4≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 32*Real.pi ^ 2*C₂≤ T := le_trans (le_max_right _ _) hT
  have hexp1 : (1 : ℝ)≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ)]
  have hL4 : (4 : ℝ)≤ l T := by
    unfold l
    rw [show (4 : ℝ) = Real.log (Real.exp 4) from (Real.log_exp 4).symm]
    apply Real.log_le_log (Real.exp_pos 4)
    rw [le_div_iff₀ (by positivity)]
    linarith
  set L : ℝ := l T with hLdef
  have hL0 : (0 : ℝ) < L := by linarith
  have hL_le_T : L≤ T := by
    rw [hLdef]
    unfold l
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2*Real.pi))
    have h2 : T / (2*Real.pi)≤ T := by
      rw [div_le_iff₀ (by positivity)]
      have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    linarith
  have hell : ell1 T = L+2*m - 1 := by
    unfold ell1
    rw [← hLdef,← hm]
  have hell_pos : (0 : ℝ) < ell1 T := by
    rw [hell]
    nlinarith
  have hell_ge : L / 2≤ ell1 T := by
    rw [hell]
    nlinarith
  have hell2 : L ^ 2 / 4≤ ell1 T ^ 2 := by
    nlinarith [hell_ge,hL0,hell_pos]
  have hmain_bound : ∀ τ ∈ Set.Icc T (2*T),
      |(1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))| ≤ (L+m) / (2*Real.pi) := by
    intro τ hτ
    have hτT : T≤τ := hτ.1
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτT
    have hlog_nonneg : (0 : ℝ)≤ Real.log (τ / (2*Real.pi)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hlog_le : Real.log (τ / (2*Real.pi))≤ L+m := by
      have h1 : Real.log (τ / (2*Real.pi))≤ Real.log (2*T / (2*Real.pi)) := by
        apply Real.log_le_log (by positivity)
        gcongr
        exact hτ.2
      have h2 : Real.log (2*T / (2*Real.pi)) = m+L := by
        rw [show 2*T / (2*Real.pi) = 2*(T / (2*Real.pi)) by ring,
          Real.log_mul (by norm_num) (by positivity),hm,hLdef]
        rfl
      linarith
    rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ)≤1 / (2*Real.pi)),
      abs_of_nonneg hlog_nonneg]
    rw [one_div,div_eq_mul_inv (L+m),mul_comm (L+m)]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have herr_bound : ∀ τ ∈ Set.Icc T (2*T),
      |g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2|
        ≤ C / τ ^ 2*(2*((L+m) / (2*Real.pi))+C) := by
    intro τ hτ
    have hτT : T≤τ := hτ.1
    have hτ1 : (1 : ℝ)≤τ := by nlinarith
    have habs : |τ| = τ := abs_of_pos (by linarith)
    have herr := hC τ (by rwa [habs])
    rw [habs] at herr
    have hmb := hmain_bound τ hτ
    have hsq : g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2
        = (g τ - (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi)))
          * (g τ+(1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) := by
      ring
    rw [hsq,abs_mul]
    have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
    have hCτ : C / τ ^ 2≤ C := by
      rw [div_le_iff₀ hτ2]
      have hτsq1 : (1 : ℝ)≤τ ^ 2 := by nlinarith
      nlinarith
    have hsum_bound : |g τ+(1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))|
        ≤ 2*((L+m) / (2*Real.pi))+C := by
      have h4 := abs_sub_abs_le_abs_sub (g τ)
        ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi)))
      have h5 : |g τ - (1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))| ≤ C :=
        le_trans herr hCτ
      have h3 : |g τ| ≤ (L+m) / (2*Real.pi)+C := by linarith
      calc |g τ+(1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))|
          ≤ |g τ| + |(1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))| :=
            abs_add_le _ _
        _≤2*((L+m) / (2*Real.pi))+C := by linarith
    exact mul_le_mul herr hsum_bound (abs_nonneg _) (by positivity)
  have hint_mu2 : IntervalIntegrable (fun τ : ℝ => g τ ^ 2) volume T (2*T) :=
    (hμcont.pow 2).intervalIntegrable _ _
  have hint_main2 : IntervalIntegrable
      (fun τ : ℝ => ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)
      volume T (2*T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((continuousAt_const.mul ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _))).pow 2).continuousWithinAt
  have hCtau2 : IntervalIntegrable
      (fun τ : ℝ => C / τ ^ 2*(2*((L+m) / (2*Real.pi))+C)) volume T (2*T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    exact ((continuousAt_const.div (continuousAt_pow _ _) (by positivity)).mul
      continuousAt_const).continuousWithinAt
  have hmain2 : ∫ τ in T..(2*T),((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2
      = (1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2)) := by
    rw [show (fun τ : ℝ => ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)
        = fun τ : ℝ => (1 / (4*Real.pi ^ 2))*Real.log (τ / (2*Real.pi)) ^ 2
      from funext fun τ => by field_simp; ring]
    rw [intervalIntegral.integral_const_mul,MuInts.integral_main_sq_eq hT0,hm]
  have hsplit : (∫ τ in T..(2*T),g τ ^ 2)
      = (∫ τ in T..(2*T),((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)
        + ∫ τ in T..(2*T),
            (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2) := by
    rw [← intervalIntegral.integral_add hint_main2 (hint_mu2.sub hint_main2)]
    congr 1
    funext τ
    ring
  have hCint : ∫ τ in T..(2*T),C / τ ^ 2 = C / (2*T) := by
    have hftc2 : ∀ τ ∈ Set.uIcc T (2*T),
        HasDerivAt (fun x : ℝ => -C / x) (C / τ ^ 2) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by linarith)] at hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / τ ^ 2) τ :=
        (hasDerivAt_id τ).inv hτ0.ne'
      have h1 := hinv.const_mul (-C)
      have h3 : (fun x : ℝ => -C*x⁻¹) = fun x : ℝ => -C / x := by
        funext x
        ring
      rw [h3] at h1
      have heq : -C*(-1 / τ ^ 2) = C / τ ^ 2 := by ring
      rw [heq] at h1
      exact h1
    have hCtau : IntervalIntegrable (fun τ : ℝ => C / τ ^ 2) volume T (2*T) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      intro τ hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
      exact (continuousAt_const.div (continuousAt_pow _ _)
        (by positivity)).continuousWithinAt
    rw [integral_eq_sub_of_hasDerivAt hftc2 hCtau]
    field_simp
    ring
  have herrI : |∫ τ in T..(2*T),
      (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)|
      ≤ (C / (2*T))*(2*((L+m) / (2*Real.pi))+C) := by
    have hCint2 : ∫ τ in T..(2*T),C / τ ^ 2*(2*((L+m) / (2*Real.pi))+C)
        = (C / (2*T))*(2*((L+m) / (2*Real.pi))+C) := by
      rw [show (fun τ : ℝ => C / τ ^ 2*(2*((L+m) / (2*Real.pi))+C))
          = fun τ : ℝ => (2*((L+m) / (2*Real.pi))+C)*(C / τ ^ 2)
        from funext fun τ => by ring]
      rw [intervalIntegral.integral_const_mul,hCint]
      ring
    calc |∫ τ in T..(2*T),
          (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)|
        ≤ ∫ τ in T..(2*T),
            |g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _≤∫ τ in T..(2*T),C / τ ^ 2*(2*((L+m) / (2*Real.pi))+C) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hint_mu2.sub hint_main2).abs hCtau2 ?_
          intro τ hτ
          exact herr_bound τ hτ
      _ = (C / (2*T))*(2*((L+m) / (2*Real.pi))+C) := hCint2
  rw [hsplit,hmain2]
  set X : ℝ := T*ell1 T ^ 2 / (4*Real.pi ^ 2) / L ^ 2 with hX
  have hX1 : T / (16*Real.pi ^ 2)≤ X := by
    rw [hX,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hell2,hT0.le,sq_nonneg L,mul_pos hT0 (mul_pos hπ hπ)]
  have hX0 : (0 : ℝ) < X := by
    rw [hX]
    positivity
  have htri : |(1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
      + (∫ τ in T..(2*T),
          (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2))
      - T*ell1 T ^ 2 / (4*Real.pi ^ 2)|
      ≤ |(1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
          - T*ell1 T ^ 2 / (4*Real.pi ^ 2)|
        + |∫ τ in T..(2*T),
            (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)| := by
    have h1 := abs_add_le
      ((1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
        - T*ell1 T ^ 2 / (4*Real.pi ^ 2))
      (∫ τ in T..(2*T),
        (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2))
    calc |(1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
        + (∫ τ in T..(2*T),
            (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2))
        - T*ell1 T ^ 2 / (4*Real.pi ^ 2)|
        = |((1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
            - T*ell1 T ^ 2 / (4*Real.pi ^ 2))
          + ∫ τ in T..(2*T),
              (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)| := by
          congr 1
          ring
      _≤_ := h1
  have hmain_dev : |(1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
      - T*ell1 T ^ 2 / (4*Real.pi ^ 2)|
      ≤ 8*(1+2*m ^ 2)*X := by
    have h1 : (1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
        - T*ell1 T ^ 2 / (4*Real.pi ^ 2) = T*(1 - 2*m ^ 2) / (4*Real.pi ^ 2) := by
      ring
    rw [h1,abs_div,abs_mul,abs_of_pos hT0,
      abs_of_pos (by positivity : (0 : ℝ) < 4*Real.pi ^ 2)]
    have habs1 : |1 - 2*m ^ 2| ≤ 1+2*m ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg m]
    calc T*|1 - 2*m ^ 2| / (4*Real.pi ^ 2)
        ≤ T*(1+2*m ^ 2) / (4*Real.pi ^ 2) := by gcongr
      _ = 4*(1+2*m ^ 2)*(T / (16*Real.pi ^ 2)) := by ring
      _≤4*(1+2*m ^ 2)*X := by
          gcongr
      _≤8*(1+2*m ^ 2)*X := by nlinarith [hX0,sq_nonneg m]
  have herr_final : (C / (2*T))*(2*((L+m) / (2*Real.pi))+C)≤1*X := by
    have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hb1 : 2*((L+m) / (2*Real.pi))≤ L := by
      have h2a : (L+m) / (2*Real.pi)≤(L+1) / (2*Real.pi) := by
        gcongr
      have h2b : (L+1) / (2*Real.pi)≤(L+1) / 6 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
      have h3 : (L+1) / 6≤ L / 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith
      linarith
    have hb2 : 2*((L+m) / (2*Real.pi))+C≤(1+C)*L := by
      have h4 : C≤ C*L := by nlinarith
      nlinarith
    have hb3 : (C / (2*T))*(2*((L+m) / (2*Real.pi))+C)≤ C₂*L / T := by
      have h5 : (0 : ℝ)≤2*((L+m) / (2*Real.pi))+C := by positivity
      have h6 : (C / (2*T))*(2*((L+m) / (2*Real.pi))+C)
          ≤ (C / (2*T))*((1+C)*L) := by
        apply mul_le_mul_of_nonneg_left hb2 (by positivity)
      calc (C / (2*T))*(2*((L+m) / (2*Real.pi))+C)
          ≤ (C / (2*T))*((1+C)*L) := h6
        _ = (C*(1+C))*L / (2*T) := by ring
        _≤ C₂*L / T := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            have h7 : (0 : ℝ)≤ C*(1+C) := by nlinarith
            nlinarith [mul_nonneg (mul_nonneg h7 hL0.le) hT0.le,hL0.le,hT0.le]
    have hb4 : C₂*L / T≤ C₂ := by
      rw [div_le_iff₀ hT0]
      nlinarith
    have hb5 : C₂≤ T / (32*Real.pi ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb6 : T / (32*Real.pi ^ 2)≤ T / (16*Real.pi ^ 2) := by
      apply div_le_div_of_nonneg_left hT0.le (by positivity)
      nlinarith
    rw [one_mul]
    calc (C / (2*T))*(2*((L+m) / (2*Real.pi))+C)
        ≤ C₂*L / T := hb3
      _≤ C₂ := hb4
      _≤ T / (32*Real.pi ^ 2) := hb5
      _≤ T / (16*Real.pi ^ 2) := hb6
      _≤ X := hX1
  calc |(1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
      + (∫ τ in T..(2*T),
          (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2))
      - T*ell1 T ^ 2 / (4*Real.pi ^ 2)|
      ≤ |(1 / (4*Real.pi ^ 2))*(T*(ell1 T ^ 2+1 - 2*m ^ 2))
          - T*ell1 T ^ 2 / (4*Real.pi ^ 2)|
        + |∫ τ in T..(2*T),
            (g τ ^ 2 - ((1 / (2*Real.pi))*Real.log (τ / (2*Real.pi))) ^ 2)| := htri
    _≤8*(1+2*m ^ 2)*X+1*X := by
        have := le_trans herrI herr_final
        linarith [hmain_dev]
    _ = (8*(1+2*m ^ 2)+1)*(T*ell1 T ^ 2 / (4*Real.pi ^ 2)) / L ^ 2 := by
        rw [hX]
        ring
end Generic
variable {κ q : ℕ}
lemma ell1q_eq (hq : 1≤ q) {T : ℝ} (hT : 0 < T) : ell1q q T = ell1 T+Real.log q := by
  unfold ell1q ell1 l
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show (q : ℝ)*T / (2*Real.pi) = q*(T / (2*Real.pi)) by ring,
    Real.log_mul hq0.ne' (by positivity)]
  ring
theorem int_muq_uniform (C : ℝ) : ∀ (κ q : ℕ),1≤ q → Continuous (muq κ q) →
    (∀ τ : ℝ,1≤|τ| →
      |muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))| ≤ C / τ ^ 2) →
    ∀ T : ℝ,1≤ T →
      |(∫ τ in T..(2*T),muq κ q τ) - T*ell1q q T / (2*Real.pi)| ≤ C / T := by
  intro κ q hq hcont hst T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hT0 : 0 < T := by linarith
  set c₀ : ℝ := Real.log q / (2*Real.pi) with hc₀
  set g : ℝ → ℝ := fun τ => muq κ q τ - c₀ with hg
  have hgcont : Continuous g := hcont.sub continuous_const
  have hgst : ∀ τ : ℝ,1≤|τ| →
      |g τ - (1 / (2*Real.pi))*Real.log (|τ| / (2*Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ0 : 0 < |τ| := by linarith
    have e : g τ - (1 / (2*Real.pi))*Real.log (|τ| / (2*Real.pi))
        = muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi)) := by
      rw [hg,hc₀]
      simp only
      rw [show (q : ℝ)*|τ| / (2*Real.pi) = q*(|τ| / (2*Real.pi)) by ring,
        Real.log_mul hq0.ne' (by positivity)]
      ring
    rw [e]
    exact hst τ hτ
  have hmain := int_g_explicit hgcont hgst hT
  have hgi : IntervalIntegrable g volume T (2*T) := hgcont.intervalIntegrable _ _
  have hci : IntervalIntegrable (fun _ : ℝ => c₀) volume T (2*T) := _root_.intervalIntegrable_const
  have hsplit : (∫ τ in T..(2*T),muq κ q τ) = (∫ τ in T..(2*T),g τ)+c₀*T := by
    have e1 : (∫ τ in T..(2*T),muq κ q τ) = ∫ τ in T..(2*T),(g τ+c₀) := by
      apply intervalIntegral.integral_congr
      intro τ _
      rw [hg]
      ring
    rw [e1,intervalIntegral.integral_add hgi hci,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [hsplit,ell1q_eq hq hT0]
  have e2 : (∫ τ in T..(2*T),g τ)+c₀*T - T*(ell1 T+Real.log q) / (2*Real.pi)
      = (∫ τ in T..(2*T),g τ) - T*ell1 T / (2*Real.pi) := by
    rw [hc₀]; ring
  rw [e2]
  exact hmain
set_option maxHeartbeats 800000 in
theorem int_muq_sq_uniform (C : ℝ) : ∀ (κ q : ℕ),1≤ q → Continuous (muq κ q) →
    (∀ τ : ℝ,1≤|τ| →
      |muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))| ≤ C / τ ^ 2) →
    ∀ T : ℝ,max (2*Real.pi*Real.exp 4) (32*Real.pi ^ 2*(C*(1+C)+1))≤ T →
      |(∫ τ in T..(2*T),muq κ q τ ^ 2) - T*ell1q q T ^ 2 / (4*Real.pi ^ 2)|
        ≤ (8*(1+2*Real.log 2 ^ 2)+1+4*Real.pi*|C|)
          * (T*ell1q q T ^ 2 / (4*Real.pi ^ 2)) / l T ^ 2 := by
  intro κ q hq hcont hst T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set c₀ : ℝ := Real.log q / (2*Real.pi) with hc₀
  have hc₀0 : 0≤ c₀ := by rw [hc₀]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (by positivity)
  set g : ℝ → ℝ := fun τ => muq κ q τ - c₀ with hg
  have hgcont : Continuous g := hcont.sub continuous_const
  have hgst : ∀ τ : ℝ,1≤|τ| →
      |g τ - (1 / (2*Real.pi))*Real.log (|τ| / (2*Real.pi))| ≤ C / τ ^ 2 := by
    intro τ hτ
    have hτ0 : 0 < |τ| := by linarith
    have e : g τ - (1 / (2*Real.pi))*Real.log (|τ| / (2*Real.pi))
        = muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi)) := by
      rw [hg,hc₀]
      simp only
      rw [show (q : ℝ)*|τ| / (2*Real.pi) = q*(|τ| / (2*Real.pi)) by ring,
        Real.log_mul hq0.ne' (by positivity)]
      ring
    rw [e]
    exact hst τ hτ
  have hC0 : 0≤ C := by
    have h := hst 1 (by norm_num)
    have := abs_nonneg (muq κ q 1 - 1 / (2*Real.pi)*Real.log (q*|1| / (2*Real.pi)))
    nlinarith
  have hTe4 : 2*Real.pi*Real.exp 4≤ T := le_trans (le_max_left _ _) hT
  have hexp1 : (1 : ℝ)≤ Real.exp 4 := by have := Real.add_one_le_exp (4 : ℝ); linarith
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ),Real.pi_gt_three]
  have hT1 : (1 : ℝ)≤ T := by nlinarith [Real.pi_gt_three]
  have hl2 : (2 : ℝ)≤ l T := by
    have h1 : Real.exp 4≤ T / (2*Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := Real.log_le_log (Real.exp_pos 4) h1
    rw [Real.log_exp] at h2
    unfold l
    linarith
  have hm : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hell1 : (1 : ℝ)≤ ell1 T := by unfold ell1; nlinarith
  have hellq : ell1q q T = ell1 T+Real.log q := ell1q_eq hq hT0
  have hlogq : 0≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hell_le : ell1 T≤ ell1q q T := by rw [hellq]; linarith
  have hellq1 : (1 : ℝ)≤ ell1q q T := le_trans hell1 hell_le
  have hellq_c₀ : 2*Real.pi*c₀≤ ell1q q T := by
    rw [hellq,hc₀]; field_simp; linarith
  set X : ℝ := T*ell1 T ^ 2 / (4*Real.pi ^ 2) with hX
  set Xq : ℝ := T*ell1q q T ^ 2 / (4*Real.pi ^ 2) with hXq
  have hX0 : 0≤ X := by positivity
  have hXle : X≤ Xq := by
    rw [hX,hXq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hT0.le
    nlinarith
  have hlpos : 0 < l T := by linarith
  have hl2' : 0 < l T ^ 2 := by positivity
  have hlT : l T≤ T := by
    unfold l
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2*Real.pi))
    have h2 : T / (2*Real.pi)≤ T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  have hkey : 2*c₀*(C / T)≤(4*Real.pi*C)*Xq / l T ^ 2 := by
    rw [hXq]
    rw [show 2*c₀*(C / T) = (2*c₀*C) / T by ring,div_le_div_iff₀ hT0 hl2']
    have e : (4*Real.pi*C)*(T*ell1q q T ^ 2 / (4*Real.pi ^ 2))*T
        = (C / Real.pi)*(T ^ 2*ell1q q T ^ 2) := by field_simp
    rw [e]
    have h1 : 2*Real.pi*c₀≤ ell1q q T ^ 2 := by nlinarith [hellq_c₀,hellq1]
    have h2 : l T ^ 2≤ T ^ 2 := by nlinarith
    have h3 : 2*c₀*C*l T ^ 2≤2*c₀*C*T ^ 2 := by
      apply mul_le_mul_of_nonneg_left h2; positivity
    have h4 : 2*c₀*C*T ^ 2 = (C / Real.pi)*(T ^ 2*(2*Real.pi*c₀)) := by field_simp
    have h5 : (C / Real.pi)*(T ^ 2*(2*Real.pi*c₀))≤(C / Real.pi)*(T ^ 2*ell1q q T ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have E₁ := int_g_sq_explicit hgcont hgst hT
  have E₂ := int_g_explicit hgcont hgst hT1
  have hgi : IntervalIntegrable g volume T (2*T) := hgcont.intervalIntegrable _ _
  have hg2i : IntervalIntegrable (fun τ => g τ ^ 2) volume T (2*T) :=
    (hgcont.pow 2).intervalIntegrable _ _
  have hli : IntervalIntegrable (fun τ => (2*c₀)*g τ) volume T (2*T) := hgi.const_mul _
  have hci : IntervalIntegrable (fun _ : ℝ => c₀ ^ 2) volume T (2*T) :=
    _root_.intervalIntegrable_const
  have hsplit : (∫ τ in T..(2*T),muq κ q τ ^ 2)
      = (∫ τ in T..(2*T),g τ ^ 2)+2*c₀*(∫ τ in T..(2*T),g τ)+c₀ ^ 2*T := by
    have e1 : (∫ τ in T..(2*T),muq κ q τ ^ 2)
        = ∫ τ in T..(2*T),(g τ ^ 2+((2*c₀)*g τ+c₀ ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro τ _
      rw [hg]
      ring
    rw [e1,intervalIntegral.integral_add hg2i (hli.add hci),intervalIntegral.integral_add hli hci,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have htarget : Xq = X+2*c₀*(T*ell1 T / (2*Real.pi))+c₀ ^ 2*T := by
    rw [hXq,hX,hellq,hc₀]; field_simp; ring
  rw [hsplit]
  have ediff : (∫ τ in T..(2*T),g τ ^ 2)+2*c₀*(∫ τ in T..(2*T),g τ)+c₀ ^ 2*T - Xq
      = ((∫ τ in T..(2*T),g τ ^ 2) - X)
        + 2*c₀*((∫ τ in T..(2*T),g τ) - T*ell1 T / (2*Real.pi)) := by
    rw [htarget]; ring
  rw [ediff]
  set K₁ : ℝ := 8*(1+2*Real.log 2 ^ 2)+1 with hK₁
  have hK₁0 : 0≤ K₁ := by positivity
  have b1 : |(∫ τ in T..(2*T),g τ ^ 2) - X| ≤ K₁*Xq / l T ^ 2 := by
    calc |(∫ τ in T..(2*T),g τ ^ 2) - X| ≤ K₁*X / l T ^ 2 := E₁
      _≤ K₁*Xq / l T ^ 2 := by
          apply div_le_div_of_nonneg_right _ hl2'.le
          exact mul_le_mul_of_nonneg_left hXle hK₁0
  have b2 : |2*c₀*((∫ τ in T..(2*T),g τ) - T*ell1 T / (2*Real.pi))|
      ≤ (4*Real.pi*C)*Xq / l T ^ 2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2*c₀)]
    calc 2*c₀*|(∫ τ in T..(2*T),g τ) - T*ell1 T / (2*Real.pi)|
        ≤ 2*c₀*(C / T) := mul_le_mul_of_nonneg_left E₂ (by positivity)
      _≤(4*Real.pi*C)*Xq / l T ^ 2 := hkey
  have hCabs : 4*Real.pi*C≤4*Real.pi*|C| := by
    apply mul_le_mul_of_nonneg_left (le_abs_self C); positivity
  have hXq0 : 0≤ Xq / l T ^ 2 := by positivity
  calc |((∫ τ in T..(2*T),g τ ^ 2) - X)
        + 2*c₀*((∫ τ in T..(2*T),g τ) - T*ell1 T / (2*Real.pi))|
      ≤ |(∫ τ in T..(2*T),g τ ^ 2) - X|
        + |2*c₀*((∫ τ in T..(2*T),g τ) - T*ell1 T / (2*Real.pi))| := abs_add_le _ _
    _≤ K₁*Xq / l T ^ 2+(4*Real.pi*C)*Xq / l T ^ 2 := add_le_add b1 b2
    _ = (K₁+4*Real.pi*C)*(Xq / l T ^ 2) := by ring
    _≤(K₁+4*Real.pi*|C|)*(Xq / l T ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hXq0; linarith
    _ = (K₁+4*Real.pi*|C|)*Xq / l T ^ 2 := by ring
theorem int_muq_of_stirling (hq : 1≤ q) (hcont : Continuous (muq κ q))
    (hst : ∃ C : ℝ,∀ τ : ℝ,1≤|τ| →
      |muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ,∀ T : ℝ,T₀≤ T →
      |(∫ τ in T..(2*T),muq κ q τ) - T*ell1q q T / (2*Real.pi)| ≤ C / T := by
  obtain ⟨C,hC⟩ := hst
  exact ⟨C,1,fun T hT => int_muq_uniform C κ q hq hcont hC T hT⟩
theorem int_muq_sq_of_stirling (hq : 1≤ q) (hcont : Continuous (muq κ q))
    (hst : ∃ C : ℝ,∀ τ : ℝ,1≤|τ| →
      |muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ,∀ T : ℝ,T₀≤ T →
      |(∫ τ in T..(2*T),muq κ q τ ^ 2) - T*ell1q q T ^ 2 / (4*Real.pi ^ 2)|
        ≤ C*(T*ell1q q T ^ 2 / (4*Real.pi ^ 2)) / l T ^ 2 := by
  obtain ⟨C,hC⟩ := hst
  exact ⟨_,_,fun T hT => int_muq_sq_uniform C κ q hq hcont hC T hT⟩
end IntMuChi
end ThmE
end Zeta23
end
end

-- Zeta23.ThmE.GammaFactsChiProof
section
noncomputable section
namespace Zeta23
namespace ThmE
namespace GammaChi
open Complex MeasureTheory intervalIntegral
variable {κ q : ℕ}
def absc (κ : ℕ) : ℝ := 1 / 4+(κ : ℝ) / 2
theorem absc_pos (κ : ℕ) : 0 < absc κ := by unfold absc; positivity
theorem absc_lt_one (hκ : κ≤1) : absc κ < 1 := by
  unfold absc
  have : (κ : ℝ)≤1 := by exact_mod_cast hκ
  linarith
theorem quarter_le_absc (κ : ℕ) : 1 / 4≤ absc κ := by
  unfold absc; have : (0:ℝ)≤(κ : ℝ) / 2 := by positivity
  linarith
theorem muq_eq (κ q : ℕ) (τ : ℝ) :
    muq κ q τ = (1 / (2*Real.pi))
        * (Complex.digamma (((absc κ : ℝ) : ℂ)+Complex.I*((τ / 2 : ℝ) : ℂ))).re
      + (1 / (2*Real.pi))*Real.log (q / Real.pi) := by
  unfold muq absc
  have e : (1 : ℂ) / 4+(κ : ℂ) / 2+Complex.I*τ / 2
      = (((1 / 4+(κ : ℝ) / 2 : ℝ)) : ℂ)+Complex.I*((τ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]; ring
theorem arg_mem (hκ : κ≤1) (t : ℝ) :
    ((absc κ : ℝ) : ℂ)+Complex.I*(t : ℂ) ∈ Complex.integerComplement :=
  MuFields.abscissa_mem (absc_pos κ) (absc_lt_one hκ) t
theorem muq_even (hκ : κ≤1) (τ : ℝ) : muq κ q (-τ) = muq κ q τ := by
  rw [muq_eq,muq_eq]
  congr 2
  have hconj : ((absc κ : ℝ) : ℂ)+Complex.I*(((-τ) / 2 : ℝ) : ℂ)
      = starRingEnd ℂ (((absc κ : ℝ) : ℂ)+Complex.I*((τ / 2 : ℝ) : ℂ)) := by
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast; ring
  rw [hconj,Zeta23.WeilEF.digamma_conj (arg_mem hκ _),Complex.conj_re]
theorem muq_monotoneOn (hκ : κ≤1) : MonotoneOn (muq κ q) (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  rw [muq_eq,muq_eq]
  have hmono := MuFields.re_digamma_mono (a := absc κ) (absc_pos κ) (absc_lt_one hκ)
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₁] : (0 : ℝ)≤ t₁ / 2))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₂] : (0 : ℝ)≤ t₂ / 2))
    (by linarith)
  have h2π : (0 : ℝ)≤1 / (2*Real.pi) := by positivity
  have := mul_le_mul_of_nonneg_left hmono h2π
  linarith
theorem muq_zero_le (hκ : κ≤1) (τ : ℝ) : muq κ q 0≤ muq κ q τ := by
  rcases le_total 0 τ with h | h
  · exact muq_monotoneOn hκ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · rw [← muq_even hκ τ]
    exact muq_monotoneOn hκ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
theorem muq_stirling_const (hκ : κ≤1) (hq : 1≤ q) (τ : ℝ) (hτ : 1≤|τ|) :
    |muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))|
      ≤ (20 / (2*Real.pi)) / τ ^ 2 := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have ht : 1 / 2≤|τ / 2| := by rw [abs_div,abs_two]; linarith
  have ha1 : absc κ≤1 := (absc_lt_one hκ).le
  have h := Zeta23.StirlingVert.re_digamma_stirling' (a := absc κ) (absc_pos κ) ha1 ht
  have hτ0 : 0 < |τ| := by linarith
  set D : ℝ := (Complex.digamma (((absc κ : ℝ) : ℂ)+Complex.I*((τ / 2 : ℝ) : ℂ))).re
    - Real.log |τ / 2| with hD
  have hD5 : |D| ≤ 5 / (τ / 2) ^ 2 := h
  have hlogs : Real.log (q*|τ| / (2*Real.pi))
      = Real.log |τ / 2| + Real.log (q / Real.pi) := by
    rw [abs_div,abs_two,show (q : ℝ)*|τ| / (2*Real.pi) = (|τ| / 2)*(q / Real.pi) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
  have key : muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))
      = (1 / (2*Real.pi))*D := by
    rw [muq_eq,hlogs,hD]; ring
  rw [key,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 1 / (2*Real.pi))]
  calc 1 / (2*Real.pi)*|D| ≤ 1 / (2*Real.pi)*(5 / (τ / 2) ^ 2) := by gcongr
    _ = 20 / (2*Real.pi) / τ ^ 2 := by field_simp; ring
theorem muq_stirling (hκ : κ≤1) (hq : 1≤ q) : ∃ C : ℝ,∀ τ : ℝ,1≤|τ| →
    |muq κ q τ - (1 / (2*Real.pi))*Real.log (q*|τ| / (2*Real.pi))| ≤ C / τ ^ 2 :=
  ⟨20 / (2*Real.pi),muq_stirling_const hκ hq⟩
theorem neg_one_lt_muq_zero (hκ : κ≤1) (hq : 1≤ q) : (-1 : ℝ) < muq κ q 0 := by
  rw [muq_eq,show ((0 : ℝ) / 2 : ℝ) = (0 : ℝ) by norm_num]
  have ha0 := absc_pos κ
  have ha1 := absc_lt_one hκ
  have ha4 := quarter_le_absc κ
  rw [MuFields.re_digamma_vertical ha0 ha1 0]
  have hS : (0 : ℝ)≤∑' n : ℕ,
      (1 / ((n : ℝ)+1) - ((n : ℝ)+1+absc κ) / (((n : ℝ)+1+absc κ) ^ 2+(0 : ℝ) ^ 2)) := by
    refine tsum_nonneg fun n => ?_
    have hna : (0 : ℝ) < (n : ℝ)+1+absc κ := by positivity
    have h1 : ((n : ℝ)+1+absc κ) / (((n : ℝ)+1+absc κ) ^ 2+(0 : ℝ) ^ 2)
        = 1 / ((n : ℝ)+1+absc κ) := by
      rw [show ((n : ℝ)+1+absc κ) ^ 2+(0 : ℝ) ^ 2 = ((n : ℝ)+1+absc κ)*((n : ℝ)+1+absc κ) by ring,
        div_mul_eq_div_div,div_self hna.ne']
    rw [h1]
    have h2 : (0 : ℝ) < (n : ℝ)+1 := by positivity
    have h3 : 1 / ((n : ℝ)+1+absc κ)≤1 / ((n : ℝ)+1) :=
      one_div_le_one_div_of_le h2 (by linarith)
    linarith
  have hinv : absc κ / (absc κ ^ 2+(0:ℝ) ^ 2)≤4 := by
    rw [show absc κ ^ 2+(0:ℝ) ^ 2 = absc κ*absc κ by ring,div_mul_eq_div_div,div_self ha0.ne']
    rw [div_le_iff₀ ha0]; linarith
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hπ4 : Real.pi < 4 := Real.pi_lt_four
  have hlogπ : Real.log Real.pi < 1.4 := by
    have h1 : Real.log Real.pi < Real.log 4 := Real.log_lt_log Real.pi_pos hπ4
    have h2 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,Real.log_pow]; push_cast; ring
    have h3 := Real.log_two_lt_d9
    nlinarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have hlogq : -Real.log Real.pi≤ Real.log (q / Real.pi) := by
    rw [Real.log_div hq0.ne' Real.pi_pos.ne']
    have : 0≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    linarith
  set S := ∑' n : ℕ,
      (1 / ((n : ℝ)+1) - ((n : ℝ)+1+absc κ) / (((n : ℝ)+1+absc κ) ^ 2+(0 : ℝ) ^ 2))
  have h2π : 0 < 2*Real.pi := by positivity
  have hsum : -6.07 ≤ -Real.eulerMascheroniConstant - absc κ / (absc κ ^ 2+(0:ℝ) ^ 2)+S
      + Real.log (q / Real.pi) := by linarith
  have : -1 < (1 / (2*Real.pi))*(-6.07) := by
    have h607 : (1 / (2*Real.pi))*6.07 < 1 := by
      rw [div_mul_eq_mul_div,one_mul,div_lt_one h2π]; nlinarith
    linarith
  calc (-1 : ℝ) < (1 / (2*Real.pi))*(-6.07) := this
    _≤(1 / (2*Real.pi))*(-Real.eulerMascheroniConstant - absc κ / (absc κ ^ 2+(0:ℝ) ^ 2)+S)
        + (1 / (2*Real.pi))*Real.log (q / Real.pi) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
private lemma gamma_ne_neg_nat {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ,z ≠ -m := by
  intro m h
  rw [h] at hz
  simp only [Complex.neg_re,Complex.natCast_re] at hz
  exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
theorem analyticAt_digamma' {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.digamma z := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamD : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw =>
    (Complex.differentiableAt_Gamma w (gamma_ne_neg_nat hw)).differentiableWithinAt
  have hGamA := hGamD.analyticOnNhd hU
  have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := (hGamA z hz).deriv
  have h2 : AnalyticAt ℂ Complex.Gamma z := hGamA z hz
  have h3 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (gamma_ne_neg_nat hz)
  have h4 := h1.div h2 h3
  exact h4.congr (by
    filter_upwards with w
    rw [Complex.digamma_def,logDeriv_apply]
    rfl)
theorem muq_smooth (κ q : ℕ) : ContDiff ℝ ⊤ (muq κ q) := by
  have hfun : muq κ q = fun τ : ℝ => (1 / (2*Real.pi))
        * (Complex.digamma (((absc κ : ℝ) : ℂ)+Complex.I*(τ : ℂ) / 2)).re
      + (1 / (2*Real.pi))*Real.log (q / Real.pi) := by
    funext τ; rw [muq_eq]; congr 3; push_cast; ring
  rw [hfun]
  have hc : ContDiff ℝ ⊤ (fun τ : ℝ => (((absc κ : ℝ) : ℂ)+Complex.I*(τ : ℂ) / 2 : ℂ)) := by
    have h1 : ContDiff ℝ ⊤ (fun τ : ℝ => (τ : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ⊤ (fun τ : ℝ => Complex.I*(τ : ℂ)) := contDiff_const.mul h1
    have h3 : ContDiff ℝ ⊤ (fun τ : ℝ => Complex.I*(τ : ℂ) / 2) := by
      simpa [div_eq_mul_inv] using h2.mul contDiff_const
    exact contDiff_const.add h3
  refine contDiff_iff_contDiffAt.mpr fun τ => ?_
  have hz : (0 : ℝ) < ((((absc κ : ℝ) : ℂ)+Complex.I*(τ : ℂ) / 2 : ℂ)).re := by
    simp; exact absc_pos κ
  have h4' : AnalyticAt ℝ Complex.digamma (((absc κ : ℝ) : ℂ)+Complex.I*(τ : ℂ) / 2) :=
    AnalyticAt.restrictScalars (analyticAt_digamma' hz)
  have h4 : ContDiffAt ℝ ⊤ Complex.digamma (((absc κ : ℝ) : ℂ)+Complex.I*(τ : ℂ) / 2) :=
    h4'.contDiffAt
  have h5 : ContDiffAt ℝ ⊤
      (fun τ : ℝ => Complex.digamma (((absc κ : ℝ) : ℂ)+Complex.I*(τ : ℂ) / 2)) τ :=
    h4.comp τ hc.contDiffAt
  have h6 : ContDiffAt ℝ ⊤
      (fun τ : ℝ => (Complex.digamma (((absc κ : ℝ) : ℂ)+Complex.I*(τ : ℂ) / 2)).re) τ :=
    (Complex.reCLM.contDiff.contDiffAt).comp τ h5
  have h7 := (contDiffAt_const (c := (1 / (2*Real.pi) : ℝ))).mul h6
  exact h7.add contDiffAt_const
theorem muq_deriv_bound_const (hκ : κ≤1) (τ : ℝ) (hτ : 1≤|τ|) :
    |deriv (muq κ q) τ| ≤ (24 / Real.pi) / |τ| := by
  have hτ0 : (0 : ℝ) < |τ| := by linarith
  set zA : ℂ := ((absc κ : ℝ) : ℂ)+(Complex.I / 2)*(τ : ℂ) with hzA
  have hzA_eq : zA = ((absc κ : ℝ) : ℂ)+Complex.I*((τ / 2 : ℝ) : ℂ) := by
    rw [hzA]
    push_cast
    ring
  have hmem : zA ∈ Complex.integerComplement := by
    rw [hzA_eq]
    exact arg_mem hκ (τ / 2)
  have hψd : DifferentiableAt ℂ Complex.digamma zA :=
    Zeta23.Stirling.differentiableAt_digamma hmem
  have hginner : HasDerivAt (fun x : ℝ => ((absc κ : ℝ) : ℂ)+(Complex.I / 2)*(x : ℂ))
      (Complex.I / 2) τ := by
    have h1 : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.const_mul (Complex.I / 2)).const_add (((absc κ : ℝ) : ℂ))
    simpa using h2
  have hcompd : HasDerivAt
      (fun x : ℝ => Complex.digamma (((absc κ : ℝ) : ℂ)+(Complex.I / 2)*(x : ℂ)))
      ((Complex.I / 2) • deriv Complex.digamma zA) τ := by
    have h3 := HasDerivAt.scomp τ hψd.hasDerivAt hginner
    exact h3
  have hre : HasDerivAt
      (fun x : ℝ => (Complex.digamma (((absc κ : ℝ) : ℂ)+(Complex.I / 2)*(x : ℂ))).re)
      (((Complex.I / 2) • deriv Complex.digamma zA).re) τ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcompd)
  have hmuD : HasDerivAt (muq κ q)
      (1 / (2*Real.pi)*(((Complex.I / 2) • deriv Complex.digamma zA).re)) τ := by
    have h4 := (hre.const_mul (1 / (2*Real.pi))).add_const ((1 / (2*Real.pi))*Real.log (q / Real.pi))
    have h5 : muq κ q = fun x : ℝ =>
        1 / (2*Real.pi)*(Complex.digamma (((absc κ : ℝ) : ℂ)+(Complex.I / 2)*(x : ℂ))).re
          + (1 / (2*Real.pi))*Real.log (q / Real.pi) := by
      funext x
      rw [muq_eq]
      congr 3
      push_cast; ring
    rw [h5]
    exact h4
  rw [hmuD.deriv]
  have htri := Zeta23.Stirling.hasSum_trigamma hmem
  have hnorm_term : ∀ n : ℕ,‖(1 : ℂ) / (zA+n) ^ 2‖
      = (((absc κ : ℝ)+n) ^ 2+(τ / 2) ^ 2)⁻¹ := by
    intro n
    have hre2 : (zA+n).re = (absc κ : ℝ)+n := by
      rw [hzA_eq]
      simp
    have him2 : (zA+n).im = τ / 2 := by
      rw [hzA_eq]
      simp
    rw [norm_div,norm_one,norm_pow,one_div]
    congr 1
    rw [show ‖zA+(n : ℂ)‖ ^ 2 = Complex.normSq (zA+n) from Complex.sq_norm _,
      Complex.normSq_apply,hre2,him2]
    ring
  have hcmp : ∀ n : ℕ,(((absc κ : ℝ)+n) ^ 2+(τ / 2) ^ 2)⁻¹
      ≤ (((1 / 4 : ℝ)+n) ^ 2+(τ / 2) ^ 2)⁻¹ := by
    intro n
    have ha := quarter_le_absc κ
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsummable_a : Summable (fun n : ℕ => (((absc κ : ℝ)+n) ^ 2+(τ / 2) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hcmp (MuFields.summable_quarter_line (τ / 2))
  have hsummable_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (zA+n) ^ 2‖) := by
    refine hsummable_a.congr fun n => ?_
    exact (hnorm_term n).symm
  have hψ'bound : ‖deriv Complex.digamma zA‖ ≤ 24 / |τ| := by
    have h6 : deriv Complex.digamma zA = ∑' n : ℕ,(1 : ℂ) / (zA+n) ^ 2 := htri.tsum_eq.symm
    rw [h6]
    calc ‖∑' n : ℕ,(1 : ℂ) / (zA+n) ^ 2‖ ≤ ∑' n : ℕ,‖(1 : ℂ) / (zA+n) ^ 2‖ :=
          norm_tsum_le_tsum_norm hsummable_norm
      _ = ∑' n : ℕ,(((absc κ : ℝ)+n) ^ 2+(τ / 2) ^ 2)⁻¹ := by
          congr 1
          funext n
          exact hnorm_term n
      _≤∑' n : ℕ,(((1 / 4 : ℝ)+n) ^ 2+(τ / 2) ^ 2)⁻¹ :=
          Summable.tsum_le_tsum hcmp hsummable_a (MuFields.summable_quarter_line (τ / 2))
      _≤12 / |τ / 2| := MuFields.trigamma_tail_le (by
          rw [abs_div]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          linarith)
      _ = 24 / |τ| := by
          rw [abs_div,show |(2 : ℝ)| = 2 by norm_num]
          field_simp
          norm_num
  have hval : |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ ‖deriv Complex.digamma zA‖ / 2 := by
    calc |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
        ≤ ‖(Complex.I / 2) • deriv Complex.digamma zA‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.I / 2‖ * ‖deriv Complex.digamma zA‖ := norm_smul _ _
      _ = ‖deriv Complex.digamma zA‖ / 2 := by
          rw [norm_div,Complex.norm_I]
          rw [show ‖(2 : ℂ)‖ = 2 from by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,Complex.norm_real,
              Real.norm_eq_abs,abs_of_pos (by norm_num)]]
          ring
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ)≤1 / (2*Real.pi))]
  calc 1 / (2*Real.pi)*|(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ 1 / (2*Real.pi)*(‖deriv Complex.digamma zA‖ / 2) := by
        gcongr
    _≤1 / (2*Real.pi)*((24 / |τ|) / 2) := by
        gcongr
    _≤(24 / Real.pi) / |τ| := by
        rw [div_div,div_mul_eq_mul_div,one_mul]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        ring_nf
        have e1 : Real.pi*Real.pi⁻¹ = 1 := mul_inv_cancel₀ hπ.ne'
        have e2 : |τ| * |τ|⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
        nlinarith [e1,e2]
theorem muq_deriv_bound (hκ : κ≤1) : ∃ C : ℝ,∀ τ : ℝ,1≤|τ| → |deriv (muq κ q) τ| ≤ C / |τ| :=
  ⟨24 / Real.pi,muq_deriv_bound_const hκ⟩
theorem gammaFactsChi_of_int (hκ : κ≤1) (hq : 1≤ q)
    (hint : ∃ C T₀ : ℝ,∀ T : ℝ,T₀≤ T →
      |(∫ τ in T..(2*T),muq κ q τ) - T*ell1q q T / (2*Real.pi)| ≤ C / T)
    (hint2 : ∃ C T₀ : ℝ,∀ T : ℝ,T₀≤ T →
      |(∫ τ in T..(2*T),muq κ q τ ^ 2) - T*ell1q q T ^ 2 / (4*Real.pi ^ 2)|
        ≤ C*(T*ell1q q T ^ 2 / (4*Real.pi ^ 2)) / l T ^ 2) :
    GammaFactsChi κ q :=
  ⟨muq_even hκ,muq_smooth κ q,muq_monotoneOn hκ,muq_zero_le hκ,neg_one_lt_muq_zero hκ hq,
    muq_stirling hκ hq,muq_deriv_bound hκ,hint,hint2⟩
theorem gammaFactsChi (hκ : κ≤1) (hq : 1≤ q) : GammaFactsChi κ q :=
  gammaFactsChi_of_int hκ hq
    (IntMuChi.int_muq_of_stirling hq (muq_smooth κ q).continuous (muq_stirling hκ hq))
    (IntMuChi.int_muq_sq_of_stirling hq (muq_smooth κ q).continuous (muq_stirling hκ hq))
end GammaChi
end ThmE
end Zeta23
end
end

-- Zeta23.ThmE.AssemblyQ
section
open Filter Asymptotics Topology Real
noncomputable section
namespace Zeta23
namespace ThmE
open Assembly
def cq (q : ℕ) : ℝ := Real.log q+Assembly.c₀
lemma ell1q_eq {q : ℕ} (hq : 1≤ q) {T : ℝ} (hT : 0 < T) : ell1q q T = l T+cq q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  unfold ell1q cq Assembly.c₀ l
  rw [show (q : ℝ)*T / (2*Real.pi) = (q : ℝ)*(T / (2*Real.pi)) by ring,
    Real.log_mul hq0.ne' (by positivity)]
  ring
section Lam1q
variable (P : Params) {q : ℕ} {T : ℝ}
end Lam1q
section GrowthQ
variable (q : ℕ) (Z : ZeroConfig)
end GrowthQ
section UnitsChi
open Assembly
variable (P : Params) (κ q : ℕ) (c : ℕ → ℂ)
def GpChi (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => (GentryChi P κ q c T (k : ℤ) (l : ℤ) : ℂ)
lemma rtrace_tilde_GpChi (T : ℝ) :
    RHLinalg.rtrace (P.tilde T (GpChi P κ q c T)) = trGtildeChi P κ q c T := by
  rw [Assembly.tilde_eq,Assembly.rtrace_smul_ofReal]
  simp [trGtildeChi,RHLinalg.rtrace,Matrix.trace,GpChi]
lemma frobSq_tilde_GpChi (T : ℝ) :
    RHLinalg.frobSq (P.tilde T (GpChi P κ q c T)) = trGtildeSqChi P κ q c T := by
  rw [Assembly.tilde_eq,Assembly.frobSq_smul_ofReal,Assembly.frobSq_eq_sum_norm_sq]
  simp [trGtildeSqChi,GpChi,sq_abs]
end UnitsChi
section MainChi
open Assembly Filter Asymptotics Topology
end MainChi
section MainBCChi
open Assembly Filter Asymptotics Topology
end MainBCChi
end ThmE
end Zeta23
end
end

-- Zeta23.Coeff
section
namespace Zeta23.ThmE
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
omit [NeZero q] in
lemma coeffUnimodular_of_primitive (_hq : 1 < q) (_hprim : χ.IsPrimitive) :
    CoeffUnimodular q (coeff χ) where
  norm_le := fun n => χ.norm_le_one _
  vanish := fun n hn => by
    have : ¬ IsUnit ((n : ZMod q)) := by
      rwa [ZMod.isUnit_iff_coprime]
    exact χ.map_nonunit this
  norm_eq := fun n _ hn => by
    have hu : IsUnit ((n : ZMod q)) := by
      rwa [ZMod.isUnit_iff_coprime]
    simpa [coeff] using χ.unit_norm_eq_one hu.unit
omit [NeZero q] in
lemma parity_le_one : parity χ≤1 := by
  unfold parity
  split <;> omega
end Zeta23.ThmE
end


section
open scoped Matrix ComplexOrder
open Matrix Finset
noncomputable section
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
lemma rtrace_eq_sum_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    rtrace A = ∑ i, hA.eigenvalues i := by
  unfold rtrace
  rw [hA.trace_eq_sum_eigenvalues]
  simp
section Reindex
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
end Reindex
open Unitary in
lemma frobSq_hermitian_eq_sum_sq_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    frobSq A = ∑ i, (hA.eigenvalues i) ^ 2 := by
  unfold frobSq
  rw [hA.eq]
  conv_lhs => rw [hA.spectral_theorem, ← map_mul, conjStarAlgAut_apply,
    trace_mul_cycle, coe_star_mul_self, one_mul,
    diagonal_mul_diagonal, trace_diagonal]
  simp [sq]
end RHLinalg
end
end

-- Zeta23.LinAlg.HermitianPosPart
section
noncomputable section
open Matrix Finset Unitary
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
def specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n 𝕜 :=
  conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
    (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)))
lemma hermForm_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (specMap hA f *ᵥ x))
      = ∑ i, f (hA.eigenvalues i) *
          ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2 := by
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def
  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  unfold specMap
  rw [conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec (star x) U, hsc, ← hc_def,
    show star c ⬝ᵥ (diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)) *ᵥ c)
      = ∑ i, (f (hA.eigenvalues i) : 𝕜) * (starRingEnd 𝕜 (c i) * c i) by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      exact sum_congr rfl fun i _ => by ring]
  simp only [RCLike.conj_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((f (hA.eigenvalues i) : 𝕜) * (‖c i‖ : 𝕜) ^ 2 : 𝕜)
      = ((f (hA.eigenvalues i) * ‖c i‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring,
    RCLike.ofReal_re]
section PosNegPart
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
end PosNegPart
end RHLinalg
end
end

-- Zeta23.LinAlg.Sylvester
section
noncomputable section
open Matrix Finset Submodule
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
def hermForm (A : Matrix n n 𝕜) (x : n → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ (A *ᵥ x))
lemma hermForm_one (x : n → 𝕜) :
    hermForm (1 : Matrix n n 𝕜) x = ∑ i, ‖x i‖ ^ 2 := by
  unfold hermForm
  simp only [one_mulVec, dotProduct, Pi.star_apply, RCLike.star_def, map_sum,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
lemma sum_normSq_unitary_mulVec {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : n → 𝕜) :
    ∑ i, ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2
      = ∑ i, ‖x i‖ ^ 2 := by
  have h := hermForm_specMap hA 1 x
  simp only [Pi.one_apply, one_mul] at h
  rw [← h, ← hermForm_one x]
  unfold hermForm
  rw [show specMap hA 1 = (1 : Matrix n n 𝕜) by unfold specMap; simp]
end RHLinalg
end
end

-- Zeta23.LinAlg.RankTrace
section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
section Elementary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Elementary
omit [DecidableEq n] in
lemma rtrace_sub (A B : Matrix n n 𝕜) : rtrace (A - B) = rtrace A - rtrace B := by
  simp [rtrace, trace_sub, map_sub]
end RHLinalg
end
end

-- Zeta23.Assembly.Inputs
section
noncomputable section
open Matrix RHLinalg
open scoped ComplexOrder
namespace Zeta23
namespace Assembly
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
def NII : ℕ := Z.N (T - D0 T) T + Z.N (2 * T) (2 * T + D0 T)
structure TailInputs (θ₀ : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ₀
  tilde : ∃ hEt : (P.tilde T (Z.Ez P T)).IsHermitian, ∀ i, |hEt.eigenvalues i| ≤ θ₀
  hat : ∃ B : ℝ, 0 ≤ B ∧ |rtrace (P.hat T (Z.Ez P T))| ≤ B ∧
      frobSq (P.hat T (Z.Ez P T)) ≤ B ^ 2 ∧ B ≤ θ₀ / (P.a T * P.L T)
end Assembly
end Zeta23
end
end

-- Zeta23.ZeroSide
section
noncomputable section
open Matrix Finset RHLinalg
open scoped ComplexOrder BigOperators
namespace Zeta23.ZeroSide
section Generic
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
end Generic
section Block
variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
structure ZeroBlockData (ι d : Type*) where
  m : ι → ℕ
  one_le_m : ∀ z, 1 ≤ m z
  v : ι → d → ℂ
  σ : ι → ι
  σ_invol : Function.Involutive σ
  m_σ : ∀ z, m (σ z) = m z
  v_σ : ∀ z, v (σ z) = star (v z)
namespace ZeroBlockData
variable (D : ZeroBlockData ι d)
def onLine : Finset ι := {z | D.σ z = z}
structure PairReps where
  R : Finset ι
  off : ∀ z ∈ R, D.σ z ≠ z
  σ_not_mem : ∀ z ∈ R, D.σ z ∉ R
  cover : ∀ z, D.σ z ≠ z → z ∈ R ∨ D.σ z ∈ R
variable {D}
def PairReps.p (P : D.PairReps) : ℕ := P.R.card
variable (D) (P : D.PairReps)
omit [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] in
lemma isHermitian_real_smul {A : Matrix d d ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian :=
  hA.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])
end ZeroBlockData
end Block
section Inst
open Zeta23 Classical
variable (Z : ZeroConfig) (T : ℝ)
lemma ZIprime_finite : (Z.ZIprime T).Finite := Z.finite_window _ _
def ZI : Finset ℂ := (ZIprime_finite Z T).toFinset
lemma mem_ZI {ρ : ℂ} : ρ ∈ ZI Z T ↔ ρ ∈ Z.ZIprime T := Set.Finite.mem_toFinset _
lemma mem_ZIprime_iff {ρ : ℂ} :
    ρ ∈ Z.ZIprime T ↔ ρ ∈ Z.carrier ∧ T - D0 T < ρ.im ∧ ρ.im ≤ 2 * T + D0 T := by
  simp [ZeroConfig.ZIprime, ZeroConfig.window]
omit Z T in
lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by simp [reflect]
omit Z T in
lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]
omit Z T in
lemma gammaOf_reflect (ρ : ℂ) : gammaOf (reflect ρ) = starRingEnd ℂ (gammaOf ρ) := by
  simp only [gammaOf, reflect, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_I]
  field_simp
  ring
lemma reflect_mem_ZI {ρ : ℂ} (h : ρ ∈ ZI Z T) : reflect ρ ∈ ZI Z T := by
  rw [mem_ZI, mem_ZIprime_iff] at h ⊢
  exact ⟨Z.reflect_mem ρ h.1, by rw [reflect_im]; exact h.2⟩
section mk
variable {d : Type*} [Fintype d] [DecidableEq d] (v : ZI Z T → d → ℂ)
    (hv : ∀ z : ZI Z T, v ⟨reflect z, reflect_mem_ZI Z T z.2⟩ = star (v z))
end mk
variable (P : Params)
variable {Z T P}
variable (Z T P)
end Inst
section Package
open Zeta23
end Package
end Zeta23.ZeroSide
end
end

-- Zeta23.Tail.Basic
section
noncomputable section
namespace Zeta23
namespace Tail
def distI (T γ : ℝ) : ℝ := max 0 (max (T - γ) (γ - 2 * T))
lemma distI_of_le {T γ : ℝ} (hT : 0 ≤ T) (h : γ ≤ T) : distI T γ = T - γ := by
  unfold distI
  have h1 : max (T - γ) (γ - 2 * T) = T - γ := max_eq_left (by linarith)
  rw [h1, max_eq_right (by linarith)]
lemma distI_of_ge {T γ : ℝ} (hT : 0 ≤ T) (h : 2 * T ≤ γ) : distI T γ = γ - 2 * T := by
  unfold distI
  have h1 : max (T - γ) (γ - 2 * T) = γ - 2 * T := max_eq_right (by linarith)
  rw [h1, max_eq_right (by linarith)]
def InTail (T γ : ℝ) : Prop := γ ≤ T - Real.sqrt T ∨ 2 * T + Real.sqrt T < γ
lemma sqrt_le_distI_of_InTail {T γ : ℝ} (hT : 0 ≤ T) (h : InTail T γ) :
    Real.sqrt T ≤ distI T γ := by
  have hs := Real.sqrt_nonneg T
  rcases h with h | h
  · rw [distI_of_le hT (by linarith)]; linarith
  · rw [distI_of_ge hT (by linarith)]; linarith
def T₀ : ℝ := 300
structure LocalCount {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) (A₀ : ℝ) : Prop where
  one_le : 1 ≤ A₀
  window : ∀ t : ℝ, ∀ s : Finset ι, (∀ ρ ∈ s, t < γ ρ ∧ γ ρ ≤ t + 1) →
    (∑ ρ ∈ s, (m ρ : ℝ)) ≤ A₀ * Real.log (|t| + 3)
lemma LocalCount.A₀_pos {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ : ℝ}
    (h : LocalCount γ m A₀) : 0 < A₀ := lt_of_lt_of_le one_pos h.one_le
end Tail
end Zeta23
end
end

-- Zeta23.Tail.Grid
section
noncomputable section
open Finset Real
namespace Zeta23
namespace Tail
lemma inv_pow_four_step {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    h * ((a + h) ^ 4)⁻¹ ≤ ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 := by
  have hah : 0 < a + h := by linarith
  rw [← sub_nonneg]
  have key : ((a ^ 3)⁻¹ - ((a + h) ^ 3)⁻¹) / 3 - h * ((a + h) ^ 4)⁻¹
      = (6 * a ^ 2 * h ^ 2 + 4 * a * h ^ 3 + h ^ 4) / (3 * a ^ 3 * (a + h) ^ 4) := by
    field_simp
    ring
  rw [key]
  positivity
lemma sum_inv_pow_four_le_telescope {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range (d + 1), ((D + k * h) ^ 4)⁻¹
      ≤ (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_four_step (a := D + d * h) (h := h) (by positivity) hh
    have hstep' : ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 4)⁻¹
        ≤ (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) := by
      have e : D + ((d + 1 : ℕ) : ℝ) * h = D + d * h + h := by push_cast; ring
      rw [e, le_div_iff₀ (by positivity)]
      calc ((D + d * h + h) ^ 4)⁻¹ * (3 * h) = 3 * (h * ((D + d * h + h) ^ 4)⁻¹) := by ring
        _ ≤ 3 * ((((D + d * h) ^ 3)⁻¹ - ((D + d * h + h) ^ 3)⁻¹) / 3) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = _ := by ring
    calc _ ≤ (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h)
            + (((D + d * h) ^ 3)⁻¹ - ((D + ((d + 1 : ℕ) : ℝ) * h) ^ 3)⁻¹) / (3 * h) :=
          add_le_add ih hstep'
      _ = _ := by ring
lemma sum_inv_pow_four_le {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range d, ((D + k * h) ^ 4)⁻¹ ≤ (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) := by
  cases d with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ d =>
    refine (sum_inv_pow_four_le_telescope hD hh d).trans ?_
    have : 0 ≤ ((D + d * h) ^ 3)⁻¹ / (3 * h) := by positivity
    calc (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h)
        = (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * h) - ((D + d * h) ^ 3)⁻¹ / (3 * h) := by ring
      _ ≤ _ := by linarith
lemma grid_const_bound {D L : ℝ} (hD : 1 ≤ D) (hL : 2 ≤ L) :
    (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L)) ≤ L * (D ^ 3)⁻¹ := by
  have hD0 : 0 < D := by linarith
  have hπ : 2 ≤ π := Real.two_le_pi
  have h1 : (D ^ 4)⁻¹ ≤ (D ^ 3)⁻¹ := by
    apply inv_anti₀ (by positivity)
    calc D ^ 3 = D ^ 3 * 1 := by ring
      _ ≤ D ^ 3 * D := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = D ^ 4 := by ring
  have h2 : (D ^ 3)⁻¹ / (3 * (2 * π / L)) = (L / (6 * π)) * (D ^ 3)⁻¹ := by
    field_simp
    ring
  rw [h2]
  have h3 : L / (6 * π) ≤ L / 2 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hD3 : 0 ≤ (D ^ 3)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 hD3]
theorem grid_sum_le {T L γ : ℝ} {d : ℕ} (hL : 2 ≤ L) (hT : 0 < T)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (hD : 1 ≤ distI T γ) :
    ∑ k ∈ range d, (|γ - (T + k * (2 * π / L))| ^ 4)⁻¹ ≤ L * ((distI T γ) ^ 3)⁻¹ := by
  set h := 2 * π / L with hh_def
  have hLpos : 0 < L := by linarith
  have hh : 0 < h := by positivity
  have hside : 1 ≤ T - γ ∨ 1 ≤ γ - 2 * T := by
    unfold distI at hD
    rcases le_max_iff.mp hD with h0 | h1
    · exact absurd h0 (by norm_num)
    · exact le_max_iff.mp h1
  rcases hside with hlt | hgt
  ·
    have hDeq : distI T γ = T - γ := distI_of_le hT.le (by linarith)
    rw [hDeq] at hD ⊢
    have hterm : ∀ k ∈ range d,
        (|γ - (T + k * h)| ^ 4)⁻¹ = ((T - γ + k * h) ^ 4)⁻¹ := by
      intro k _
      have hk : 0 ≤ (k : ℝ) * h := by positivity
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [sum_congr rfl hterm]
    exact (sum_inv_pow_four_le (by linarith) hh d).trans (grid_const_bound hD hL)
  ·
    have hDeq : distI T γ = γ - 2 * T := distI_of_ge hT.le (by linarith)
    rw [hDeq] at hD ⊢
    have hD0 : 0 < γ - 2 * T := by linarith
    rw [← sum_range_reflect]
    have hterm : ∀ k ∈ range d,
        (|γ - (T + ((d - 1 - k : ℕ) : ℝ) * h)| ^ 4)⁻¹ ≤ ((γ - 2 * T + k * h) ^ 4)⁻¹ := by
      intro k hk
      have hkd : k < d := mem_range.mp hk
      have hcast : ((d - 1 - k : ℕ) : ℝ) = d - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hk0 : 0 ≤ (k : ℝ) * h := by positivity
      have hle : T + ((d : ℝ) - 1 - k) * h ≤ 2 * T - h - k * h := by nlinarith
      have hpos : γ - 2 * T + k * h ≤ γ - (T + ((d : ℝ) - 1 - k) * h) := by linarith
      have hpos' : 0 < γ - 2 * T + k * h := by linarith
      rw [abs_of_pos (by linarith)]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hpos'.le hpos 4
    exact (sum_le_sum hterm).trans
      ((sum_inv_pow_four_le hD0 hh d).trans (grid_const_bound hD hL))
end Tail
end Zeta23
end
end

-- Zeta23.Tail.Count
section
noncomputable section
open Finset Real
namespace Zeta23
namespace Tail
lemma inv_pow_three_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 3)⁻¹ ≤ ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 := by
  rw [← sub_nonneg]
  have key : ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) / 2 - ((a + 1) ^ 3)⁻¹
      = (3 * a + 1) / (2 * a ^ 2 * (a + 1) ^ 3) := by
    field_simp; ring
  rw [key]; positivity
lemma inv_pow_two_step {a : ℝ} (ha : 0 < a) :
    ((a + 1) ^ 2)⁻¹ ≤ a⁻¹ - (a + 1)⁻¹ := by
  rw [← sub_nonneg]
  have key : a⁻¹ - (a + 1)⁻¹ - ((a + 1) ^ 2)⁻¹ = 1 / (a * (a + 1) ^ 2) := by
    field_simp; ring
  rw [key]; positivity
lemma sum_inv_pow_three_le_telescope {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + ((D ^ 2)⁻¹ - ((D + n) ^ 2)⁻¹) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_three_step (a := D + n) (by positivity)
    have e : (D + ((n + 1 : ℕ) : ℝ)) = D + n + 1 := by push_cast; ring
    rw [e]
    calc _ ≤ (D ^ 3)⁻¹ + ((D ^ 2)⁻¹ - ((D + n) ^ 2)⁻¹) / 2
          + (((D + n) ^ 2)⁻¹ - ((D + n + 1) ^ 2)⁻¹) / 2 := add_le_add ih hstep
      _ = _ := by ring
lemma sum_inv_pow_two_le_telescope {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + (D⁻¹ - (D + n)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hstep := inv_pow_two_step (a := D + n) (by positivity)
    have e : (D + ((n + 1 : ℕ) : ℝ)) = D + n + 1 := by push_cast; ring
    rw [e]
    calc _ ≤ (D ^ 2)⁻¹ + (D⁻¹ - (D + n)⁻¹) + ((D + n)⁻¹ - (D + n + 1)⁻¹) :=
          add_le_add ih hstep
      _ = _ := by ring
lemma sum_inv_pow_three_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 3)⁻¹ ≤ (D ^ 3)⁻¹ + (D ^ 2)⁻¹ / 2 := by
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    refine (sum_inv_pow_three_le_telescope hD n).trans ?_
    have : 0 ≤ ((D + n) ^ 2)⁻¹ := by positivity
    linarith
lemma sum_inv_pow_two_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ i ∈ range n, ((D + i) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ + D⁻¹ := by
  cases n with
  | zero => simp only [range_zero, sum_empty]; positivity
  | succ n =>
    refine (sum_inv_pow_two_le_telescope hD n).trans ?_
    have : 0 ≤ (D + n)⁻¹ := by positivity
    linarith
lemma log_add_le_log_add_div {B j : ℝ} (hB : 0 < B) (hj : 0 ≤ j) :
    Real.log (B + j) ≤ Real.log B + j / B := by
  have e : B + j = B * (1 + j / B) := by field_simp
  rw [e, Real.log_mul hB.ne' (by positivity)]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + j / B by positivity)
  linarith
lemma sum_window_weights_le (F : Finset ℕ) {B D₀ : ℝ} (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hF : ∀ j ∈ F, D₀ ≤ (j : ℝ) + 1) :
    ∑ j ∈ F, ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)
      ≤ (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B := by
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D₀ := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  set g : ℕ → ℝ := fun j => ((max D₀ j) ^ 3)⁻¹ * Real.log (B + j) with hg
  have hg_nn : ∀ j, 0 ≤ g j := fun j => by
    have : 1 ≤ B + j := by have := (Nat.cast_nonneg j : (0:ℝ) ≤ j); linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  set J₀ : ℕ := ⌈D₀⌉₊ - 1 with hJ₀
  have hceil : 1 ≤ ⌈D₀⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hJ₀succ : J₀ + 1 = ⌈D₀⌉₊ := Nat.sub_add_cancel hceil
  have hJ₀le : (J₀ : ℝ) ≤ D₀ := by
    have h1 : ((J₀ + 1 : ℕ) : ℝ) = ⌈D₀⌉₊ := by rw [hJ₀succ]
    have h2 : (⌈D₀⌉₊ : ℝ) < D₀ + 1 := Nat.ceil_lt_add_one hD0.le
    push_cast at h1; linarith
  have hJ₀ge : ∀ i : ℕ, D₀ + i ≤ ((J₀ + 1 + i : ℕ) : ℝ) := fun i => by
    rw [hJ₀succ]; push_cast; linarith [Nat.le_ceil D₀]
  set N : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.Ico J₀ N := by
    intro j hj
    rw [Finset.mem_Ico]
    refine ⟨?_, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
    have : ⌈D₀⌉₊ ≤ j + 1 := Nat.ceil_le.mpr (by exact_mod_cast hF j hj)
    omega
  calc ∑ j ∈ F, g j
      ≤ ∑ j ∈ Finset.Ico J₀ N, g j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hg_nn j
    _ = ∑ i ∈ range (N - J₀), g (J₀ + i) := Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ _ := ?_
  rcases Nat.eq_zero_or_eq_succ_pred (N - J₀) with h0 | hsucc
  · rw [h0, sum_range_zero]; positivity
  set n := (N - J₀).pred
  rw [hsucc, sum_range_succ']
  have hfirst : g (J₀ + 0) ≤ (D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B := by
    simp only [hg, add_zero]
    have hmax : max D₀ (J₀ : ℝ) = D₀ := max_eq_left hJ₀le
    rw [hmax]
    have hl : Real.log (B + J₀) ≤ Real.log B + D₀ / B :=
      (log_add_le_log_add_div hB0 (Nat.cast_nonneg _)).trans
        (by gcongr)
    calc (D₀ ^ 3)⁻¹ * Real.log (B + J₀) ≤ (D₀ ^ 3)⁻¹ * (Real.log B + D₀ / B) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp
  have hrest : ∀ i ∈ range n, g (J₀ + (i + 1))
      ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := by
    intro i _
    simp only [hg]
    have hji : D₀ + i ≤ ((J₀ + (i + 1) : ℕ) : ℝ) := by
      have := hJ₀ge i; rw [show J₀ + 1 + i = J₀ + (i + 1) by ring] at this; exact this
    set j : ℝ := ((J₀ + (i + 1) : ℕ) : ℝ) with hj
    have hDi : 0 < D₀ + i := by positivity
    have hjpos : 0 < j := lt_of_lt_of_le hDi hji
    have hmax : max D₀ j = j := max_eq_right (by
      have := (Nat.cast_nonneg i : (0:ℝ) ≤ i); linarith)
    rw [hmax]
    have hl : Real.log (B + j) ≤ Real.log B + j / B :=
      log_add_le_log_add_div hB0 hjpos.le
    calc (j ^ 3)⁻¹ * Real.log (B + j) ≤ (j ^ 3)⁻¹ * (Real.log B + j / B) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (j ^ 3)⁻¹ * Real.log B + (j ^ 2)⁻¹ / B := by field_simp
      _ ≤ ((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B := by
          gcongr
  calc ∑ i ∈ range n, g (J₀ + (i + 1)) + g (J₀ + 0)
      ≤ ∑ i ∈ range n, (((D₀ + i) ^ 3)⁻¹ * Real.log B + ((D₀ + i) ^ 2)⁻¹ / B)
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := add_le_add (sum_le_sum hrest) hfirst
    _ = (∑ i ∈ range n, ((D₀ + i) ^ 3)⁻¹) * Real.log B
        + (∑ i ∈ range n, ((D₀ + i) ^ 2)⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by
          rw [sum_add_distrib, sum_mul, sum_div]
    _ ≤ ((D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + ((D₀ ^ 2)⁻¹ + D₀⁻¹) / B
        + ((D₀ ^ 3)⁻¹ * Real.log B + (D₀ ^ 2)⁻¹ / B) := by
          gcongr
          · exact sum_inv_pow_three_le hD0 n
          · exact sum_inv_pow_two_le hD0 n
    _ = _ := by ring
lemma one_side_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ι → ℕ) (key : ι → ℕ)
    {A₀ B D₀ : ℝ} (hA₀ : 0 ≤ A₀) (hB : 1 ≤ B) (hD₀ : 2 ≤ D₀)
    (hx : ∀ ρ ∈ s, D₀ ≤ x ρ) (hkey_le : ∀ ρ ∈ s, (key ρ : ℝ) ≤ x ρ)
    (hkey_ge : ∀ ρ ∈ s, x ρ ≤ key ρ + 1)
    (hcount : ∀ j : ℕ, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ A₀ * Real.log (B + j)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
      ≤ A₀ * ((2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B
          + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B) := by
  have hD0 : 0 < D₀ := by linarith
  rw [← sum_fiberwise_of_maps_to (g := key) (t := s.image key)
    (fun ρ hρ => mem_image_of_mem key hρ)]
  have hfiber : ∀ j ∈ s.image key,
      ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ A₀ * (((max D₀ j) ^ 3)⁻¹ * Real.log (B + j)) := by
    intro j _
    have hM : 0 < max D₀ (j : ℝ) := lt_max_of_lt_left hD0
    calc ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((x ρ) ^ 3)⁻¹
        ≤ ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) * ((max D₀ j) ^ 3)⁻¹ := by
          apply sum_le_sum
          intro ρ hρ
          simp only [mem_filter] at hρ
          obtain ⟨hρs, hρj⟩ := hρ
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply inv_anti₀ (pow_pos hM 3)
          apply pow_le_pow_left₀ hM.le
          refine max_le (hx ρ hρs) ?_
          have := hkey_le ρ hρs
          rw [hρj] at this
          exact this
      _ = ((max D₀ j) ^ 3)⁻¹ * ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ((max D₀ j) ^ 3)⁻¹ * (A₀ * Real.log (B + j)) :=
          mul_le_mul_of_nonneg_left (hcount j) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum hfiber).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hA₀
  apply sum_window_weights_le _ hB hD₀
  intro j hj
  obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hj
  exact (hx ρ hρ).trans (hkey_ge ρ hρ)
lemma one_le_log_four_mul {T : ℝ} (hT : T₀ ≤ T) : 1 ≤ Real.log (4 * T) := by
  have hT' : (300 : ℝ) ≤ T := hT
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
lemma two_sides_numeric {T : ℝ} (hT : T₀ ≤ T) :
    2 * ((2 * (Real.sqrt T ^ 3)⁻¹ + (Real.sqrt T ^ 2)⁻¹ / 2) * Real.log (2 * T + 4)
          + (2 * (Real.sqrt T ^ 2)⁻¹ + (Real.sqrt T)⁻¹) / (2 * T + 4))
      ≤ 4 * Real.log (4 * T) / T := by
  have hT' : (300 : ℝ) ≤ T := hT
  set u := Real.sqrt T with hu
  have hu2 : u ^ 2 = T := Real.sq_sqrt (by linarith)
  have hu17 : 17 ≤ u := by
    rw [hu, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log (4 * T) with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_log_four_mul hT
  have hℓ' : Real.log (2 * T + 4) ≤ ℓ :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * T + 4) := Real.log_nonneg (by linarith)
  rw [← hu2] at hℓ' ⊢
  have step1 : (2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * Real.log (2 * u ^ 2 + 4)
      ≤ (2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ :=
    mul_le_mul_of_nonneg_left hℓ' (by positivity)
  have step2 : (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2 + 4) ≤ (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have step3 : 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2))
      ≤ 4 * ℓ / u ^ 2 := by
    rw [← sub_nonneg]
    have key : 4 * ℓ / u ^ 2
        - 2 * ((2 * (u ^ 3)⁻¹ + (u ^ 2)⁻¹ / 2) * ℓ + (2 * (u ^ 2)⁻¹ + u⁻¹) / (2 * u ^ 2))
        = (ℓ * (3 * u ^ 2 - 4 * u) - 2 - u) / u ^ 4 := by
      field_simp
      ring
    rw [key]
    apply div_nonneg _ (by positivity)
    have h34 : 0 ≤ 3 * u ^ 2 - 4 * u := by nlinarith
    have := mul_le_mul_of_nonneg_right hℓ1 h34
    nlinarith
  linarith
theorem tail_count_sum_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι) (hs : ∀ ρ ∈ s, InTail T (γ ρ)) :
    ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ 4 * A₀ * Real.log (4 * T) / T := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T with hD₀def
  have hD₀ : 17 ≤ D₀ := by
    rw [hD₀def, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hD₀2 : (2 : ℝ) ≤ D₀ := by linarith
  have hD₀T : D₀ ≤ T := by
    have : D₀ ^ 2 = T := Real.sq_sqrt hT0
    nlinarith
  set B : ℝ := 2 * T + 4 with hBdef
  have hB : (1 : ℝ) ≤ B := by linarith
  set W : ℝ := (2 * (D₀ ^ 3)⁻¹ + (D₀ ^ 2)⁻¹ / 2) * Real.log B + (2 * (D₀ ^ 2)⁻¹ + D₀⁻¹) / B
  set slo := s.filter (fun ρ => γ ρ ≤ T - D₀) with hslo
  set shi := s.filter (fun ρ => ¬ γ ρ ≤ T - D₀) with hshi
  have hshi_mem : ∀ ρ ∈ shi, 2 * T + D₀ < γ ρ := by
    intro ρ hρ
    rw [hshi, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact absurd h hρ.2
    · exact h
  have hsplit : ∑ ρ ∈ s, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
      = ∑ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        + ∑ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ :=
    (sum_filter_add_sum_filter_not s _ _).symm
  have hlogmono : ∀ (t : ℝ) (j : ℕ), |t| + 3 ≤ B + j →
      A₀ * Real.log (|t| + 3) ≤ A₀ * Real.log (B + j) := fun t j h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀
  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    have hmem : ∀ ρ ∈ slo, γ ρ ≤ T - D₀ := fun ρ hρ => (mem_filter.mp hρ).2
    have e : ∀ ρ ∈ slo, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        = (m ρ : ℝ) * ((T - γ ρ) ^ 3)⁻¹ := fun ρ hρ => by
      rw [distI_of_le hT0 (by linarith [hmem ρ hρ])]
    rw [sum_congr rfl e]
    apply one_side_sum_le slo (fun ρ => T - γ ρ) m (fun ρ => ⌊T - γ ρ⌋₊) hA₀ hB hD₀2
    · intro ρ hρ; linarith [hmem ρ hρ]
    · intro ρ hρ; exact Nat.floor_le (by linarith [hmem ρ hρ])
    · intro ρ hρ; exact (Nat.lt_floor_add_one _).le
    · intro j
      refine (hN.window (T - j - 1) _ ?_).trans (hlogmono _ _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hnn : 0 ≤ T - γ ρ := by linarith [hmem ρ hρs]
        have := (Nat.floor_eq_iff hnn).mp hρj
        constructor <;> linarith [this.1, this.2]
      · have : |T - j - 1| ≤ T + j + 1 := by
          rw [abs_le]; constructor <;> nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        rw [hBdef]; linarith
  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹ ≤ A₀ * W := by
    have hmem := hshi_mem
    have e : ∀ ρ ∈ shi, (m ρ : ℝ) * ((distI T (γ ρ)) ^ 3)⁻¹
        = (m ρ : ℝ) * ((γ ρ - 2 * T) ^ 3)⁻¹ := fun ρ hρ => by
      rw [distI_of_ge hT0 (by linarith [hmem ρ hρ])]
    rw [sum_congr rfl e]
    have hceil1 : ∀ ρ ∈ shi, 1 ≤ ⌈γ ρ - 2 * T⌉₊ := fun ρ hρ =>
      Nat.one_le_ceil_iff.mpr (by linarith [hmem ρ hρ])
    have hcast : ∀ ρ ∈ shi, (((⌈γ ρ - 2 * T⌉₊ - 1 : ℕ) : ℝ)) = ⌈γ ρ - 2 * T⌉₊ - 1 :=
      fun ρ hρ => by rw [Nat.cast_sub (hceil1 ρ hρ)]; simp
    apply one_side_sum_le shi (fun ρ => γ ρ - 2 * T) m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1)
      hA₀ hB hD₀2
    · intro ρ hρ; linarith [hmem ρ hρ]
    · intro ρ hρ
      rw [hcast ρ hρ]
      have := Nat.ceil_lt_add_one (show 0 ≤ γ ρ - 2 * T by linarith [hmem ρ hρ])
      linarith
    · intro ρ hρ
      rw [hcast ρ hρ]
      have := Nat.le_ceil (γ ρ - 2 * T)
      linarith
    · intro j
      refine (hN.window (2 * T + j) _ ?_).trans (hlogmono _ _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hc : ⌈γ ρ - 2 * T⌉₊ = j + 1 := by have := hceil1 ρ hρs; omega
        have := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).mp hc
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      · rw [abs_of_nonneg (by positivity), hBdef]; linarith
  rw [hsplit]
  have hnum := two_sides_numeric hT
  calc _ ≤ A₀ * W + A₀ * W := add_le_add hlo hhi
    _ = A₀ * (2 * W) := by ring
    _ ≤ A₀ * (4 * Real.log (4 * T) / T) := mul_le_mul_of_nonneg_left hnum hA₀
    _ = _ := by ring
lemma sum_mult_le_of_windows {ι : Type*} (s : Finset ι) (m : ι → ℕ) (key : ι → ℕ) (K : ℕ)
    {C : ℝ} (hkey : ∀ ρ ∈ s, key ρ < K)
    (hcount : ∀ j < K, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ) ≤ C) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ K * C := by
  rw [← sum_fiberwise_of_maps_to (g := key) (t := range K)
    (fun ρ hρ => mem_range.mpr (hkey ρ hρ))]
  calc ∑ j ∈ range K, ∑ ρ ∈ s with key ρ = j, (m ρ : ℝ)
      ≤ ∑ j ∈ range K, C := sum_le_sum fun j hj => hcount j (mem_range.mp hj)
    _ = K * C := by rw [sum_const, card_range, nsmul_eq_mul]
theorem boundary_count_le {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {A₀ T : ℝ}
    (hN : LocalCount γ m A₀) (hT : T₀ ≤ T) (s : Finset ι)
    (hs : ∀ ρ ∈ s, (T - Real.sqrt T < γ ρ ∧ γ ρ ≤ T)
      ∨ (2 * T < γ ρ ∧ γ ρ ≤ 2 * T + Real.sqrt T)) :
    ∑ ρ ∈ s, (m ρ : ℝ) ≤ 3 * A₀ * Real.sqrt T * Real.log (4 * T) := by
  classical
  have hT' : (300 : ℝ) ≤ T := hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hA₀ : 0 ≤ A₀ := hN.A₀_pos.le
  set D₀ := Real.sqrt T with hD₀def
  have hD₀ : 17 ≤ D₀ := by
    rw [hD₀def, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hD₀T : D₀ ^ 2 = T := Real.sq_sqrt hT0
  have hD₀leT : D₀ + 4 ≤ T := by nlinarith
  set K : ℕ := ⌈D₀⌉₊ with hK
  have hKlt : (K : ℝ) < D₀ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hKge : D₀ ≤ K := Nat.le_ceil D₀
  set C : ℝ := A₀ * Real.log (4 * T) with hCdef
  have hlog1 : 1 ≤ Real.log (4 * T) := one_le_log_four_mul hT
  have hC : 0 ≤ C := by positivity
  have hlogmono : ∀ (t : ℝ), |t| + 3 ≤ 4 * T →
      A₀ * Real.log (|t| + 3) ≤ C := fun t h =>
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) hA₀
  set slo := s.filter (fun ρ => γ ρ ≤ T) with hslo
  set shi := s.filter (fun ρ => ¬ γ ρ ≤ T) with hshi
  have hlo_mem : ∀ ρ ∈ slo, T - D₀ < γ ρ ∧ γ ρ ≤ T := by
    intro ρ hρ
    rw [hslo, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact h
    · exact absurd hρ.2 (by linarith [h.1])
  have hhi_mem : ∀ ρ ∈ shi, 2 * T < γ ρ ∧ γ ρ ≤ 2 * T + D₀ := by
    intro ρ hρ
    rw [hshi, mem_filter] at hρ
    rcases hs ρ hρ.1 with h | h
    · exact absurd h.2 hρ.2
    · exact h
  have hlo : ∑ ρ ∈ slo, (m ρ : ℝ) ≤ K * C := by
    apply sum_mult_le_of_windows slo m (fun ρ => ⌊T - γ ρ⌋₊) K
    · intro ρ hρ
      have h := hlo_mem ρ hρ
      have : (⌊T - γ ρ⌋₊ : ℝ) < K :=
        lt_of_le_of_lt (Nat.floor_le (by linarith [h.2])) (by linarith [h.1])
      exact_mod_cast this
    · intro j hj
      refine (hN.window (T - j - 1) _ ?_).trans (hlogmono _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hnn : 0 ≤ T - γ ρ := by linarith [(hlo_mem ρ hρs).2]
        have := (Nat.floor_eq_iff hnn).mp hρj
        constructor <;> linarith [this.1, this.2]
      · have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
        rw [abs_of_nonneg (by linarith)]
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hhi : ∑ ρ ∈ shi, (m ρ : ℝ) ≤ K * C := by
    have hceil1 : ∀ ρ ∈ shi, 1 ≤ ⌈γ ρ - 2 * T⌉₊ := fun ρ hρ =>
      Nat.one_le_ceil_iff.mpr (by linarith [(hhi_mem ρ hρ).1])
    apply sum_mult_le_of_windows shi m (fun ρ => ⌈γ ρ - 2 * T⌉₊ - 1) K
    · intro ρ hρ
      have h := hhi_mem ρ hρ
      have : ⌈γ ρ - 2 * T⌉₊ ≤ K := by rw [hK]; exact Nat.ceil_mono (by linarith [h.2])
      have := hceil1 ρ hρ
      omega
    · intro j hj
      refine (hN.window (2 * T + j) _ ?_).trans (hlogmono _ ?_)
      · intro ρ hρ
        rw [mem_filter] at hρ
        obtain ⟨hρs, hρj⟩ := hρ
        have hc : ⌈γ ρ - 2 * T⌉₊ = j + 1 := by have := hceil1 ρ hρs; omega
        have := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).mp hc
        push_cast at this
        constructor <;> linarith [this.1, this.2]
      · have hj' : (j : ℝ) < D₀ + 1 := lt_of_lt_of_le (by exact_mod_cast hj) hKlt.le
        rw [abs_of_nonneg (by positivity)]
        linarith
  rw [← sum_filter_add_sum_filter_not s (fun ρ => γ ρ ≤ T)]
  have hK' : (K : ℝ) * C ≤ (D₀ + 1) * C := mul_le_mul_of_nonneg_right hKlt.le hC
  have : (2 : ℝ) * ((D₀ + 1) * C) ≤ 3 * A₀ * D₀ * Real.log (4 * T) := by
    rw [hCdef]
    have : 2 * (D₀ + 1) ≤ 3 * D₀ := by linarith
    have hAl : 0 ≤ A₀ * Real.log (4 * T) := hC
    nlinarith
  linarith
end Tail
end Zeta23
end
end

-- Zeta23.Tail.RankOne
section
noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace Zeta23
namespace Tail
open RHLinalg
variable {n : Type*} [Fintype n] [DecidableEq n]
def traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) : ℝ := ∑ i, |hE.eigenvalues i|
lemma traceNorm_nonneg {E : Matrix n n ℂ} (hE : E.IsHermitian) : 0 ≤ traceNorm hE :=
  sum_nonneg fun _ _ => abs_nonneg _
lemma abs_rtrace_le_traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) :
    |rtrace E| ≤ traceNorm hE := by
  rw [rtrace_eq_sum_eigenvalues hE]
  exact abs_sum_le_sum_abs _ _
lemma frobSq_le_traceNorm_sq {E : Matrix n n ℂ} (hE : E.IsHermitian) :
    frobSq E ≤ (traceNorm hE) ^ 2 := by
  rw [frobSq_hermitian_eq_sum_sq_eigenvalues hE, traceNorm]
  calc ∑ i, hE.eigenvalues i ^ 2 = ∑ i, |hE.eigenvalues i| ^ 2 := by simp [sq_abs]
    _ ≤ (∑ i, |hE.eigenvalues i|) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
lemma abs_eigenvalues_le_traceNorm {E : Matrix n n ℂ} (hE : E.IsHermitian) (i : n) :
    |hE.eigenvalues i| ≤ traceNorm hE :=
  single_le_sum (f := fun i => |hE.eigenvalues i|) (fun _ _ => abs_nonneg _) (mem_univ i)
private lemma mul_le_half_sq_add_sq (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]
theorem traceNorm_le_of_hasSum_vecMulVec {ι : Type*} {E : Matrix n n ℂ}
    (hE : E.IsHermitian) (c : ι → ℝ) (hc : ∀ ρ, 0 ≤ c ρ) (u : ι → n → ℂ) {S : ℝ}
    (hS : HasSum (fun ρ => c ρ * ∑ k, ‖u ρ k‖ ^ 2) S)
    (hEsum : HasSum (fun ρ => ((c ρ : ℝ) : ℂ) • vecMulVec (u ρ) (u ρ)) E) :
    traceNorm hE ≤ S := by
  set U : Matrix n n ℂ := (hE.eigenvectorUnitary : Matrix n n ℂ) with hU
  set α : n → ι → ℂ := fun i ρ => (star U *ᵥ u ρ) i with hα
  set β : n → ι → ℂ := fun i ρ => (star U *ᵥ star (u ρ)) i with hβ
  have hEkl : ∀ k l, HasSum (fun ρ => ((c ρ : ℝ) : ℂ) * (u ρ k * u ρ l)) (E k l) := by
    intro k l
    have := (Pi.hasSum.mp (Pi.hasSum.mp hEsum k)) l
    simpa only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] using this
  have hlam : ∀ i, HasSum (fun ρ => ((c ρ : ℝ) : ℂ) * (α i ρ * star (β i ρ)))
      ((hE.eigenvalues i : ℝ) : ℂ) := by
    intro i
    have hv : (fun k => U k i) = (hE.eigenvectorBasis i).ofLp := by
      funext k; exact hE.eigenvectorUnitary_apply k i
    have hEv : E *ᵥ (fun k => U k i) = ((hE.eigenvalues i : ℝ) : ℂ) • (fun k => U k i) := by
      have h := hE.mulVec_eigenvectorBasis i
      rw [← hv] at h
      rw [h]
      funext k
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    have hvv : star (fun k => U k i) ⬝ᵥ (fun k => U k i) = 1 := by
      have h1 := Matrix.UnitaryGroup.star_mul_self hE.eigenvectorUnitary
      have := congrFun (congrFun h1 i) i
      simpa [hU, Matrix.mul_apply, Matrix.star_apply, dotProduct] using this
    have hquad : star (fun k => U k i) ⬝ᵥ (E *ᵥ fun k => U k i)
        = ((hE.eigenvalues i : ℝ) : ℂ) := by
      rw [hEv, dotProduct_smul, hvv, smul_eq_mul, mul_one]
    have hexp : star (fun k => U k i) ⬝ᵥ (E *ᵥ fun k => U k i)
        = ∑ k, star (U k i) * ∑ l, E k l * U l i := by
      simp only [dotProduct, mulVec, Pi.star_apply]
    have h2 : HasSum (fun ρ => ∑ k, star (U k i) *
        ∑ l, (((c ρ : ℝ) : ℂ) * (u ρ k * u ρ l)) * U l i)
        (∑ k, star (U k i) * ∑ l, E k l * U l i) := by
      apply hasSum_sum; intro k _
      apply HasSum.mul_left
      apply hasSum_sum; intro l _
      exact (hEkl k l).mul_right _
    rw [← hexp, hquad] at h2
    convert h2 using 1
    funext ρ
    simp only [hα, hβ, mulVec, dotProduct, Matrix.star_apply, Pi.star_apply, star_sum, star_mul',
      star_star]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  set F : n → ι → ℝ := fun i ρ => c ρ * ((‖α i ρ‖ ^ 2 + ‖β i ρ‖ ^ 2) / 2) with hF
  have hF_sum : ∀ ρ, ∑ i, F i ρ = c ρ * ∑ k, ‖u ρ k‖ ^ 2 := by
    intro ρ
    simp only [hF, hα, hβ]
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_normSq_unitary_mulVec hE (u ρ),
      sum_normSq_unitary_mulVec hE (star (u ρ))]
    congr 1
    simp only [Pi.star_apply, norm_star]
    ring
  have hF_nonneg : ∀ i ρ, 0 ≤ F i ρ := fun i ρ => by
    have := hc ρ; simp only [hF]; positivity
  have hF_summable : ∀ i, Summable (F i) := by
    intro i
    refine Summable.of_nonneg_of_le (hF_nonneg i) (fun ρ => ?_) hS.summable
    rw [← hF_sum ρ]
    exact single_le_sum (f := fun j => F j ρ) (fun j _ => hF_nonneg j ρ) (mem_univ i)
  have hbound : ∀ i, |hE.eigenvalues i| ≤ ∑' ρ, F i ρ := by
    intro i
    have h := HasSum.norm_le_of_bounded (hlam i) (hF_summable i).hasSum (fun ρ => ?_)
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using h
    · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc ρ)]
      simp only [hF]
      exact mul_le_mul_of_nonneg_left (mul_le_half_sq_add_sq _ _) (hc ρ)
  calc traceNorm hE = ∑ i, |hE.eigenvalues i| := rfl
    _ ≤ ∑ i, ∑' ρ, F i ρ := sum_le_sum fun i _ => hbound i
    _ = ∑' ρ, ∑ i, F i ρ := (Summable.tsum_finsetSum (fun i _ => hF_summable i)).symm
    _ = ∑' ρ, c ρ * ∑ k, ‖u ρ k‖ ^ 2 := tsum_congr hF_sum
    _ = S := hS.tsum_eq
end Tail
end Zeta23
end
end

-- Zeta23.Tail
section
noncomputable section
open Matrix Finset Complex
open scoped ComplexOrder
namespace Zeta23
namespace Tail
open RHLinalg
def theta0 (A₀ K T : ℝ) : ℝ := 4 * A₀ * K ^ 2 * Real.log (4 * T) / T
lemma theta0_nonneg {A₀ K T : ℝ} (hA₀ : 0 ≤ A₀) (hT : T₀ ≤ T) : 0 ≤ theta0 A₀ K T := by
  have hT' : (300:ℝ) ≤ T := hT
  have := one_le_log_four_mul hT
  unfold theta0; positivity
lemma log_four_mul_le_two_mul_l {T : ℝ} (hT : T₀ ≤ T) : Real.log (4 * T) ≤ 2 * l T := by
  have hT' : (300:ℝ) ≤ T := hT
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hπ0 : 0 < Real.pi := Real.pi_pos
  unfold l
  have h2π : 0 < T / (2 * Real.pi) := by positivity
  have hsq : (2 * Real.pi) * (2 * Real.pi) ≤ 64 := by nlinarith
  have h : Real.log (4 * T) ≤ Real.log ((T / (2 * Real.pi)) * (T / (2 * Real.pi))) := by
    apply Real.log_le_log (by positivity)
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  rw [Real.log_mul h2π.ne' h2π.ne'] at h
  linarith
theorem theta0_le (P : Params) (hP : P.Valid) {T A₀ C₁ R : ℝ} (hT : T₀ ≤ T) (hA₀ : 0 ≤ A₀)
    (hC₁ : 0 ≤ C₁) (hC₁R : C₁ ≤ 2 * R) :
    theta0 A₀ (Real.exp (P.L T / 4) * C₁) T ≤ 32 * A₀ * R ^ 2 * l T * T ^ (P.lam / 2 - 1) := by
  have hT' : (300:ℝ) ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hlam := hP.lam_pos
  have hexp : Real.exp (P.L T / 4) ^ 2 ≤ T ^ (P.lam / 2) := by
    rw [← Real.exp_nat_mul]; push_cast
    have : (2:ℝ) * (P.L T / 4) = (P.lam / 2) * Real.log (T / (2 * Real.pi)) := by
      unfold Params.L l; ring
    rw [this, ← Real.log_rpow (by positivity), Real.exp_log (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
  have hlog := log_four_mul_le_two_mul_l hT
  have hl0 : 0 ≤ l T := by
    have := one_le_log_four_mul hT; linarith
  have hK2 : (Real.exp (P.L T / 4) * C₁) ^ 2 ≤ T ^ (P.lam / 2) * (4 * R ^ 2) := by
    rw [mul_pow]
    apply mul_le_mul hexp _ (by positivity) (by positivity)
    nlinarith
  unfold theta0
  rw [div_le_iff₀ hT0]
  have hTpow : T ^ (P.lam / 2 - 1) * T = T ^ (P.lam / 2) := by
    rw [Real.rpow_sub hT0, Real.rpow_one, div_mul_cancel₀ _ hT0.ne']
  calc 4 * A₀ * (Real.exp (P.L T / 4) * C₁) ^ 2 * Real.log (4 * T)
      ≤ 4 * A₀ * (T ^ (P.lam / 2) * (4 * R ^ 2)) * (2 * l T) := by
        apply mul_le_mul _ hlog (by linarith [one_le_log_four_mul hT]) (by positivity)
        exact mul_le_mul_of_nonneg_left hK2 (by positivity)
    _ = 32 * A₀ * R ^ 2 * l T * T ^ (P.lam / 2 - 1) * T := by rw [mul_assoc _ _ T, hTpow]; ring
theorem LocalCount.ofWindowCount (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    LocalCount (fun ρ : Z.carrier => (ρ : ℂ).im) (fun ρ : Z.carrier => Z.mult ρ) A₀ where
  one_le := hA₀
  window t s hs := by
    classical
    refine le_trans ?_ (hloc t)
    have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      rw [Set.Finite.mem_toFinset]
      exact ⟨ρ.2, hs ρ hρ⟩
    have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
    rw [Finset.sum_map] at h
    exact_mod_cast h
section Concrete
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
def uvec (ρ : ℂ) : Fin (P.d T) → ℂ := fun k => P.phiHat T (gammaOf ρ - P.tau T k)
lemma Gsummand_eq (k l : Fin (P.d T)) (ρ : ℂ) :
    Z.Gsummand P T k l ρ = (Z.mult ρ : ℂ) * (uvec P T ρ k * uvec P T ρ l) := by
  unfold ZeroConfig.Gsummand uvec; ring
lemma gammaOf_sub_ofReal (ρ : ℂ) (x : ℝ) :
    gammaOf ρ - x = ((ρ.im - x : ℝ) : ℂ) - I * ((ρ.re - 1 / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [gammaOf]
variable {P T}
lemma tau_fin (k : Fin (P.d T)) : P.tau T k = T + (k : ℕ) * (2 * Real.pi / P.L T) := by
  unfold Params.tau Params.hgrid; push_cast; ring
lemma d_mul_hgrid_le (hL : 0 < P.L T) (hT : 0 ≤ T) :
    (P.d T : ℝ) * (2 * Real.pi / P.L T) ≤ T := by
  have hπ := Real.pi_pos
  have hfl : (P.d T : ℝ) ≤ P.L T * T / (2 * Real.pi) := Nat.floor_le (by positivity)
  calc (P.d T : ℝ) * (2 * Real.pi / P.L T)
      ≤ (P.L T * T / (2 * Real.pi)) * (2 * Real.pi / P.L T) :=
        mul_le_mul_of_nonneg_right hfl (by positivity)
    _ = T := by field_simp
lemma tau_mem (hL : 0 < P.L T) (hT : 0 ≤ T) (k : Fin (P.d T)) :
    T ≤ P.tau T k ∧ P.tau T k < 2 * T := by
  rw [tau_fin]
  have hπ := Real.pi_pos
  have hh : 0 < 2 * Real.pi / P.L T := by positivity
  have hk : ((k : ℕ) : ℝ) + 1 ≤ P.d T := by exact_mod_cast k.2
  have hd := d_mul_hgrid_le hL hT
  constructor
  · have : 0 ≤ ((k : ℕ) : ℝ) * (2 * Real.pi / P.L T) := by positivity
    linarith
  · nlinarith
variable {Z}
lemma norm_uvec_le (hL : 0 < P.L T) (hT : 0 < T) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
        ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2)
    {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (htail : InTail T ρ.im) (k : Fin (P.d T)) :
    ‖uvec P T ρ k‖
      ≤ (Real.exp (P.L T / 4) * C₁) * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 2)⁻¹ := by
  set r : ℝ := ρ.im - P.tau T k with hr
  set y : ℝ := ρ.re - 1 / 2 with hy
  have hstrip := Z.strip ρ hρ
  have hyab : |y| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hstrip.1, hstrip.2]
  have hτ := tau_mem hL hT.le k
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hr0 : r ≠ 0 := by
    rcases htail with h | h
    · have : r < 0 := by rw [hr]; linarith
      exact this.ne
    · have : 0 < r := by rw [hr]; linarith
      exact this.ne'
  have hz : (r : ℂ) - I * y ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hr0 this
  have hnormz : r ^ 2 ≤ ‖(r : ℂ) - I * y‖ ^ 2 := by
    have h1 : |((r : ℂ) - I * y).re| ≤ ‖(r : ℂ) - I * y‖ := Complex.abs_re_le_norm _
    have h2 : ((r : ℂ) - I * y).re = r := by simp
    rw [h2] at h1
    calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg r) h1 2
  have hrsq : 0 < r ^ 2 := by positivity
  have heq : uvec P T ρ k = P.phiHat T (r - I * y) := by
    unfold uvec; rw [gammaOf_sub_ofReal]
  rw [heq, ← tau_fin, ← hr, sq_abs]
  calc ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2 :=
        hdecay r y hyab hz
    _ ≤ Real.exp (P.L T / 4) * C₁ / r ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hrsq hnormz
    _ = _ := by rw [div_eq_mul_inv]
lemma norm_sq_uvec_le (hT : T₀ ≤ T) (hL : 2 ≤ P.L T) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
        ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2)
    {ρ : ℂ} (hρ : ρ ∈ Z.carrier) (htail : InTail T ρ.im) :
    ∑ k, ‖uvec P T ρ k‖ ^ 2
      ≤ (Real.exp (P.L T / 4) * C₁) ^ 2 * P.L T * ((distI T ρ.im) ^ 3)⁻¹ := by
  have hT' : (300 : ℝ) ≤ T := hT
  have hL0 : 0 < P.L T := by linarith
  set K := Real.exp (P.L T / 4) * C₁ with hK
  have hK0 : 0 ≤ K := by positivity
  have hD : 1 ≤ distI T ρ.im := by
    have h1 := sqrt_le_distI_of_InTail (by linarith) htail
    have h2 : (17 : ℝ) ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    linarith
  calc ∑ k, ‖uvec P T ρ k‖ ^ 2
      ≤ ∑ k : Fin (P.d T),
          K ^ 2 * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹ := by
        refine sum_le_sum fun k _ => ?_
        have h := norm_uvec_le hL0 (by linarith) hC₁ hdecay hρ htail k
        calc ‖uvec P T ρ k‖ ^ 2
            ≤ (K * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 2)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = _ := by rw [mul_pow, inv_pow, ← pow_mul]
    _ = K ^ 2 * ∑ k ∈ range (P.d T),
          (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹ := by
        rw [mul_sum, Fin.sum_univ_eq_sum_range
          (fun k : ℕ => K ^ 2 * (|ρ.im - (T + (k : ℕ) * (2 * Real.pi / P.L T))| ^ 4)⁻¹)]
    _ ≤ K ^ 2 * (P.L T * ((distI T ρ.im) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (grid_sum_le hL (by linarith) (d_mul_hgrid_le hL0 (by linarith)) hD) (sq_nonneg _)
    _ = _ := by ring
end Concrete
section Series
variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}
structure TailHyp (Z : ZeroConfig) (P : Params) (T A₀ C₁ : ℝ) : Prop where
  hT : T₀ ≤ T
  hL : 2 ≤ P.L T
  hA₀ : 1 ≤ A₀
  hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
  hC₁ : 0 ≤ C₁
  hdecay : ∀ (r y : ℝ), |y| ≤ 1 / 2 → (r : ℂ) - I * y ≠ 0 →
    ‖P.phiHat T (r - I * y)‖ ≤ Real.exp (P.L T / 4) * C₁ / ‖(r : ℂ) - I * y‖ ^ 2
lemma finite_notTail (Z : ZeroConfig) (T : ℝ) :
    {ρ : Z.carrier | ¬ InTail T (ρ : ℂ).im}.Finite := by
  have hfin : (Z.ZIprime T).Finite := Z.finite_window _ _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  simp only [Set.mem_setOf_eq, InTail, not_or, not_le, not_lt] at hρ
  exact ⟨ρ.2, hρ.1, hρ.2⟩
namespace TailHyp
variable (H : TailHyp Z P T A₀ C₁)
include H
lemma L_pos : 0 < P.L T := by linarith [H.hL]
lemma A₀_nonneg : 0 ≤ A₀ := by linarith [H.hA₀]
def sA (_ : TailHyp Z P T A₀ C₁) : Finset Z.carrier := (finite_notTail Z T).toFinset
lemma not_mem_sA_iff (ρ : Z.carrier) : ρ ∉ H.sA ↔ InTail T (ρ : ℂ).im := by
  rw [sA, Set.Finite.mem_toFinset]; simp
def K (_ : TailHyp Z P T A₀ C₁) : ℝ := Real.exp (P.L T / 4) * C₁
lemma partial_sum_le (u : Finset {ρ : Z.carrier // ρ ∉ H.sA}) :
    ∑ x ∈ u, (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
      ≤ P.L T * theta0 A₀ H.K T := by
  classical
  have hLC := LocalCount.ofWindowCount Z H.hA₀ H.hloc
  set s : Finset Z.carrier := u.map (Function.Embedding.subtype _) with hs
  have hs_tail : ∀ ρ ∈ s, InTail T ((fun ρ : Z.carrier => (ρ : ℂ).im) ρ) := by
    intro ρ hρ
    rw [hs, Finset.mem_map] at hρ
    obtain ⟨x, _, rfl⟩ := hρ
    exact (H.not_mem_sA_iff _).mp x.2
  have hcount := tail_count_sum_le hLC H.hT s hs_tail
  have hterm : ∀ x ∈ u,
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
        ≤ H.K ^ 2 * P.L T *
          ((Z.mult (x : Z.carrier) : ℝ) * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) := by
    intro x _
    have hx : InTail T ((x : Z.carrier) : ℂ).im := (H.not_mem_sA_iff _).mp x.2
    have h := norm_sq_uvec_le H.hT H.hL H.hC₁ H.hdecay (x : Z.carrier).2 hx
    have hm : (0:ℝ) ≤ Z.mult (x : Z.carrier) := Nat.cast_nonneg _
    calc _ ≤ (Z.mult (x : Z.carrier) : ℝ) * (H.K ^ 2 * P.L T * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left h hm
      _ = _ := by ring
  calc _ ≤ ∑ x ∈ u, H.K ^ 2 * P.L T *
          ((Z.mult (x : Z.carrier) : ℝ) * ((distI T ((x : Z.carrier) : ℂ).im) ^ 3)⁻¹) :=
        sum_le_sum hterm
    _ = H.K ^ 2 * P.L T *
          ∑ ρ ∈ s, (Z.mult ρ : ℝ) * ((distI T (ρ : ℂ).im) ^ 3)⁻¹ := by
        rw [← mul_sum, hs, Finset.sum_map]; rfl
    _ ≤ H.K ^ 2 * P.L T * (4 * A₀ * Real.log (4 * T) / T) :=
        mul_le_mul_of_nonneg_left hcount (by have := H.L_pos; positivity)
    _ = P.L T * theta0 A₀ H.K T := by unfold theta0; ring
lemma summable_tail :
    Summable (fun x : {ρ : Z.carrier // ρ ∉ H.sA} =>
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2) :=
  summable_of_sum_le (fun x => by positivity) H.partial_sum_le
lemma tsum_tail_le :
    ∑' x : {ρ : Z.carrier // ρ ∉ H.sA},
      (Z.mult (x : Z.carrier) : ℝ) * ∑ k, ‖uvec P T (x : Z.carrier) k‖ ^ 2
      ≤ P.L T * theta0 A₀ H.K T :=
  Real.tsum_le_of_sum_le (fun x => by positivity) H.partial_sum_le
lemma summable_Gsummand (k l : Fin (P.d T)) :
    Summable (fun ρ : Z.carrier => Z.Gsummand P T k l ρ) := by
  apply (Finset.summable_compl_iff H.sA).mp
  refine Summable.of_norm_bounded H.summable_tail (fun x => ?_)
  rw [Gsummand_eq, norm_mul, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 : ‖uvec P T (x : Z.carrier) k‖ ^ 2 ≤ ∑ j, ‖uvec P T (x : Z.carrier) j‖ ^ 2 :=
    single_le_sum (f := fun j => ‖uvec P T (x : Z.carrier) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  have h2 : ‖uvec P T (x : Z.carrier) l‖ ^ 2 ≤ ∑ j, ‖uvec P T (x : Z.carrier) j‖ ^ 2 :=
    single_le_sum (f := fun j => ‖uvec P T (x : Z.carrier) j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ l)
  nlinarith [sq_nonneg (‖uvec P T (x : Z.carrier) k‖ - ‖uvec P T (x : Z.carrier) l‖),
    norm_nonneg (uvec P T (x : Z.carrier) k), norm_nonneg (uvec P T (x : Z.carrier) l)]
lemma Az_eq_sum (k l : Fin (P.d T)) :
    Z.Az P T k l = ∑ x ∈ H.sA, Z.Gsummand P T k l (x : ℂ) := by
  classical
  have hfin : (Z.ZIprime T).Finite := Z.finite_window _ _
  show (∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hmap : H.sA.map (Function.Embedding.subtype _) = hfin.toFinset := by
    ext y
    rw [Finset.mem_map, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ¬ InTail T ((x : Z.carrier) : ℂ).im := by
        rw [sA, Set.Finite.mem_toFinset] at hx; exact hx
      simp only [InTail, not_or, not_le, not_lt] at hx'
      exact ⟨x.2, hx'.1, hx'.2⟩
    · rintro ⟨hy, h1, h2⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [sA, Set.Finite.mem_toFinset]
      simp only [Set.mem_setOf_eq, InTail, not_or, not_le, not_lt]
      exact ⟨h1, h2⟩
  rw [← hmap, Finset.sum_map]
  rfl
theorem hasSum_Ez :
    HasSum (fun x : {ρ : Z.carrier // ρ ∉ H.sA} =>
      ((Z.mult (x : Z.carrier) : ℝ) : ℂ) • vecMulVec (uvec P T (x : Z.carrier)) (uvec P T (x : Z.carrier)))
      (Z.Ez P T) := by
  refine Pi.hasSum.mpr fun k => Pi.hasSum.mpr fun l => ?_
  have hG : HasSum (fun ρ : Z.carrier => Z.Gsummand P T k l ρ) (Z.Gz P T k l) :=
    (H.summable_Gsummand k l).hasSum
  have hE : HasSum (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => Z.Gsummand P T k l (x : Z.carrier))
      (Z.Ez P T k l) := by
    apply (Finset.hasSum_compl_iff (f := fun ρ : Z.carrier => Z.Gsummand P T k l ρ) H.sA).mpr
    have : Z.Ez P T k l + ∑ x ∈ H.sA, Z.Gsummand P T k l (x : ℂ) = Z.Gz P T k l := by
      rw [← H.Az_eq_sum]; show (Z.Gz P T - Z.Az P T) k l + _ = _; simp
    rw [this]; exact hG
  simpa only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Complex.ofReal_natCast,
    Gsummand_eq] using hE
theorem traceNorm_smul_Ez_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hM : (((κ : ℝ) : ℂ) • Z.Ez P T).IsHermitian) :
    traceNorm hM ≤ κ * (P.L T * theta0 A₀ H.K T) := by
  have hsum := H.hasSum_Ez
  have hS := H.summable_tail.hasSum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H.tsum_tail_le hκ)
  apply traceNorm_le_of_hasSum_vecMulVec hM
    (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => κ * (Z.mult (x : Z.carrier) : ℝ))
    (fun x => by positivity)
    (fun x : {ρ : Z.carrier // ρ ∉ H.sA} => uvec P T (x : Z.carrier))
  · have := hS.mul_left κ
    simpa only [mul_assoc] using this
  · have := hsum.const_smul ((κ : ℝ) : ℂ)
    simpa only [smul_smul, Complex.ofReal_mul] using this
end TailHyp
theorem prop_tail {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ} (H : TailHyp Z P T A₀ C₁)
    (ha : 0 < P.a T)
    (hEt : (P.tilde T (Z.Ez P T)).IsHermitian) (hEh : (P.hat T (Z.Ez P T)).IsHermitian) :
    (∀ i, |hEt.eigenvalues i| ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T) ∧
    traceNorm hEt ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T ∧
    traceNorm hEh ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T / (P.a T * P.L T) := by
  have hL := H.L_pos
  have htilde : P.tilde T (Z.Ez P T) = (((P.L T)⁻¹ : ℝ) : ℂ) • Z.Ez P T := by
    unfold Params.tilde; rw [Complex.ofReal_inv]
  have hEt' : ((((P.L T)⁻¹ : ℝ) : ℂ) • Z.Ez P T).IsHermitian := htilde ▸ hEt
  have h1 : traceNorm hEt ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T := by
    have h := H.traceNorm_smul_Ez_le (κ := (P.L T)⁻¹) (by positivity) hEt'
    have e : (P.L T)⁻¹ * (P.L T * theta0 A₀ H.K T) = theta0 A₀ H.K T := by
      field_simp
    rw [e] at h
    convert h using 2
    rfl
  have hhat : P.hat T (Z.Ez P T) = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • Z.Ez P T := by
    unfold Params.hat; push_cast; rfl
  have hEh' : ((((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) • Z.Ez P T).IsHermitian := hhat ▸ hEh
  have h2 : traceNorm hEh ≤ theta0 A₀ (Real.exp (P.L T / 4) * C₁) T / (P.a T * P.L T) := by
    have h := H.traceNorm_smul_Ez_le (κ := (P.a T * P.L T ^ 2)⁻¹) (by positivity) hEh'
    have e : (P.a T * P.L T ^ 2)⁻¹ * (P.L T * theta0 A₀ H.K T)
        = theta0 A₀ H.K T / (P.a T * P.L T) := by
      field_simp
    rw [e] at h
    convert h using 2
    rfl
  exact ⟨fun i => (abs_eigenvalues_le_traceNorm hEt i).trans h1, h1, h2⟩
end Series
section Hermitian
lemma reflect_im (ρ : ℂ) : (reflect ρ).im = ρ.im := by simp [reflect]
lemma reflect_reflect (ρ : ℂ) : reflect (reflect ρ) = ρ := by simp [reflect]
lemma gammaOf_reflect (ρ : ℂ) : gammaOf (reflect ρ) = (starRingEnd ℂ) (gammaOf ρ) := by
  apply Complex.ext <;> simp [gammaOf, reflect]; ring
variable {P : Params} {T : ℝ}
lemma uvec_reflect
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z))
    (ρ : ℂ) (k : Fin (P.d T)) :
    uvec P T (reflect ρ) k = (starRingEnd ℂ) (uvec P T ρ k) := by
  unfold uvec
  rw [gammaOf_reflect, ← hconj, map_sub, Complex.conj_ofReal]
variable {Z : ZeroConfig} {A₀ C₁ : ℝ}
theorem TailHyp.Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (Z.Ez P T).IsHermitian := by
  classical
  have hrefl : ∀ x : {ρ : Z.carrier // ρ ∉ H.sA},
      (⟨reflect ((x : Z.carrier) : ℂ), Z.reflect_mem _ (x : Z.carrier).2⟩ : Z.carrier) ∉ H.sA := by
    intro x
    rw [H.not_mem_sA_iff]
    simp only [reflect_im]
    exact (H.not_mem_sA_iff _).mp x.2
  set σ : {ρ : Z.carrier // ρ ∉ H.sA} → {ρ : Z.carrier // ρ ∉ H.sA} :=
    fun x => ⟨⟨reflect ((x : Z.carrier) : ℂ), Z.reflect_mem _ (x : Z.carrier).2⟩, hrefl x⟩ with hσdef
  have hσ : Function.Involutive σ := fun x => by
    apply Subtype.ext; apply Subtype.ext
    simp only [hσdef, reflect_reflect]
  set f : {ρ : Z.carrier // ρ ∉ H.sA} → Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
    fun x => ((Z.mult (x : Z.carrier) : ℝ) : ℂ) •
      vecMulVec (uvec P T (x : Z.carrier)) (uvec P T (x : Z.carrier)) with hfdef
  have hf : HasSum f (Z.Ez P T) := H.hasSum_Ez
  have hfH : HasSum (fun x => (f x)ᴴ) (Z.Ez P T)ᴴ := hf.matrix_conjTranspose
  have hfσ : ∀ x, (f x)ᴴ = f (σ x) := by
    intro x
    ext k l
    have hm : Z.mult (reflect ((x : Z.carrier) : ℂ)) = Z.mult ((x : Z.carrier) : ℂ) :=
      Z.mult_reflect _ (x : Z.carrier).2
    simp only [hfdef, hσdef, conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, uvec_reflect hconj, hm]
    ring
  have h2 : HasSum (f ∘ (hσ.toPerm σ)) (Z.Ez P T)ᴴ := by
    have : (f ∘ (hσ.toPerm σ)) = fun x => (f x)ᴴ := by
      funext x; simp [Function.comp, hfσ]
    rw [this]; exact hfH
  rw [Equiv.hasSum_iff] at h2
  exact h2.unique hf
lemma isHermitian_real_smul {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, hM.eq]
  simp [Complex.conj_ofReal]
lemma TailHyp.tilde_Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (P.tilde T (Z.Ez P T)).IsHermitian := by
  have h := isHermitian_real_smul (H.Ez_isHermitian hconj) (P.L T)⁻¹
  unfold Params.tilde; rw [← Complex.ofReal_inv]; exact h
lemma TailHyp.hat_Ez_isHermitian (H : TailHyp Z P T A₀ C₁)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    (P.hat T (Z.Ez P T)).IsHermitian := by
  have h := isHermitian_real_smul (H.Ez_isHermitian hconj) (P.a T * P.L T ^ 2)⁻¹
  unfold Params.hat
  have e : ((P.a T * P.L T ^ 2)⁻¹ : ℂ) = (((P.a T * P.L T ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]; exact h
end Hermitian
section Export
open Filter
variable {Z : ZeroConfig} {P : Params} {T A₀ C₁ : ℝ}
theorem TailHyp.tailInputs (H : TailHyp Z P T A₀ C₁) (ha : 0 < P.a T)
    (hconj : ∀ z : ℂ, P.phiHat T ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P.phiHat T z)) :
    Assembly.TailInputs Z P T (theta0 A₀ (Real.exp (P.L T / 4) * C₁) T) := by
  have hEt := H.tilde_Ez_isHermitian hconj
  have hEh := H.hat_Ez_isHermitian hconj
  have hp := prop_tail H ha hEt hEh
  exact
    { theta_nonneg := theta0_nonneg H.A₀_nonneg H.hT
      tilde := ⟨hEt, hp.1⟩
      hat := ⟨traceNorm hEh, traceNorm_nonneg _, abs_rtrace_le_traceNorm _,
        frobSq_le_traceNorm_sq _, hp.2.2⟩ }
theorem NII_le (Z : ZeroConfig) {A₀ T : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) (hT : T₀ ≤ T) :
    (Assembly.NII Z T : ℝ) ≤ 3 * A₀ * Real.sqrt T * Real.log (4 * T) := by
  classical
  have hT' : (300:ℝ) ≤ T := hT
  have hLC := LocalCount.ofWindowCount Z hA₀ hloc
  have hfin1 : (Z.window (T - D0 T) T).Finite := Z.finite_window _ _
  have hfin2 : (Z.window (2 * T) (2 * T + D0 T)).Finite := Z.finite_window _ _
  set s1 : Finset Z.carrier := hfin1.toFinset.subtype (· ∈ Z.carrier) with hs1
  set s2 : Finset Z.carrier := hfin2.toFinset.subtype (· ∈ Z.carrier) with hs2
  have hN1 : (Z.N (T - D0 T) T : ℝ) = ∑ ρ ∈ s1, (Z.mult (ρ : ℂ) : ℝ) := by
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin1, hs1,
      Finset.sum_subtype_of_mem (f := fun ρ : ℂ => (Z.mult ρ : ℝ))]
    · push_cast; rfl
    · intro x hx; exact ((Set.Finite.mem_toFinset _).mp hx).1
  have hN2 : (Z.N (2 * T) (2 * T + D0 T) : ℝ) = ∑ ρ ∈ s2, (Z.mult (ρ : ℂ) : ℝ) := by
    unfold ZeroConfig.N
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin2, hs2,
      Finset.sum_subtype_of_mem (f := fun ρ : ℂ => (Z.mult ρ : ℝ))]
    · push_cast; rfl
    · intro x hx; exact ((Set.Finite.mem_toFinset _).mp hx).1
  have hmem1 : ∀ ρ ∈ s1, T - Real.sqrt T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T := by
    intro ρ hρ
    rw [hs1, Finset.mem_subtype, Set.Finite.mem_toFinset] at hρ
    exact hρ.2
  have hmem2 : ∀ ρ ∈ s2, 2 * T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 2 * T + Real.sqrt T := by
    intro ρ hρ
    rw [hs2, Finset.mem_subtype, Set.Finite.mem_toFinset] at hρ
    exact hρ.2
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have := (hmem1 ρ h1).2; have := (hmem2 ρ h2).1; linarith
  have hunion : ∀ ρ ∈ s1 ∪ s2, (T - Real.sqrt T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T)
      ∨ (2 * T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 2 * T + Real.sqrt T) := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · exact Or.inl (hmem1 ρ h)
    · exact Or.inr (hmem2 ρ h)
  have h := boundary_count_le hLC hT (s1 ∪ s2) hunion
  rw [Finset.sum_union hdisj] at h
  unfold Assembly.NII
  push_cast
  rw [hN1, hN2]
  exact h
theorem eventually_theta0_le (P : Params) (hP : P.Valid) {A₀ R : ℝ} (hA₀ : 1 ≤ A₀)
    (C₁ : ℝ → ℝ) (hC₁ : ∀ T, 0 ≤ C₁ T) (hC₁R : ∀ᶠ T in atTop, C₁ T ≤ 2 * R) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      theta0 A₀ (Real.exp (P.L T / 4) * C₁ T) T ≤ C * l T * T ^ (P.lam / 2 - 1) := by
  refine ⟨32 * A₀ * R ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, hC₁R] with T hT hR
  exact theta0_le P hP hT (by linarith) (hC₁ T) hR
theorem eventually_NII_le (Z : ZeroConfig) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ C : ℝ, ∀ᶠ T in atTop, (Assembly.NII Z T : ℝ) ≤ C * Real.sqrt T * l T := by
  refine ⟨6 * A₀, ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have h1 := NII_le Z hA₀ hloc hT
  have h2 := log_four_mul_le_two_mul_l hT
  have : 0 ≤ 3 * A₀ * Real.sqrt T := by
    have := Real.sqrt_nonneg T; nlinarith
  nlinarith
end Export
end Tail
end Zeta23
end
end

-- Zeta23.ThmD.ZeroSideD
section
noncomputable section
open Filter Complex Real Set MeasureTheory
namespace Zeta23
namespace ThmD
variable {P : Params}
theorem atD_phiHat (hP : P.Valid) (T : ℝ) :
    (P.atD T).phiHat T = AdmWindow.vHat (P.phiD T) := by
  show AdmWindow.vHat ((P.atD T).phi T) = _
  rw [Params.atD_phi_valid T hP]
theorem atD_a_eq_av (hP : P.Valid) (T : ℝ) :
    (P.atD T).a T = AdmWindow.av (P.phiD T) (P.L T) := by
  rw [Params.atD_a T hP]; rfl
lemma tendsto_L (hP : P.Valid) : Tendsto P.L atTop atTop := by
  have h : Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  exact (h.const_mul_atTop hP.lam_pos).congr fun T => by simp [Params.L, l]
lemma eventually_w8 (hP : P.Valid) : ∀ᶠ T in atTop, 8 * P.w ≤ P.L T :=
  (tendsto_L hP).eventually_ge_atTop _
lemma eventually_w4pi (hP : P.Valid) : ∀ᶠ T in atTop, 4 * π * P.w ≤ P.L T :=
  (tendsto_L hP).eventually_ge_atTop _
theorem aD_range_of (hP : P.Valid) {T : ℝ} (h8 : 8 * P.w ≤ P.L T) (h4π : 4 * π * P.w ≤ P.L T) :
    1 / 2 ≤ (P.atD T).a T ∧ (P.atD T).a T ≤ 1 := by
  have hW := admWindow_params hP h8
  rw [atD_a_eq_av hP]
  refine ⟨?_, hW.av_le_one⟩
  calc (1 : ℝ) / 2 ≤ AdmWindow.bv (P.phiD T) (P.L T) :=
        bv_phiD_ge_half hP.taper hP.lam_pos hP.lam_le_one hP.one_le_w h8 h4π
    _ ≤ AdmWindow.av (P.phiD T) (P.L T) := hW.bv_le_av
theorem eventually_aD_range {P : Params} (hP : P.Valid) :
    ∀ᶠ T in atTop, 1 / 2 ≤ (P.atD T).a T ∧ (P.atD T).a T ≤ 1 := by
  filter_upwards [eventually_w8 hP, eventually_w4pi hP] with T h8 h4π
  exact aD_range_of hP h8 h4π
def C1D (P : Params) (T : ℝ) : ℝ := ∫ u, |deriv (deriv (P.phiD T)) u|
lemma C1D_nonneg (P : Params) (T : ℝ) : 0 ≤ C1D P T :=
  integral_nonneg fun _ => abs_nonneg _
lemma C1D_le (hP : P.Valid) {T : ℝ} (h8 : 8 * P.w ≤ P.L T) : C1D P T ≤ cDT P.ϱ P.lam := by
  have hW := admWindow_params hP h8
  have h1 : C1D P T ≤ cDT P.ϱ P.lam / P.w := hW.l1_deriv2
  have hc : 0 ≤ cDT P.ϱ P.lam := hW.c_nonneg
  have hw := hP.one_le_w
  exact h1.trans (div_le_self hc hw)
theorem hdecayD (hP : P.Valid) {T : ℝ} (h8 : 8 * P.w ≤ P.L T) (r y : ℝ) (hy : |y| ≤ 1 / 2)
    (hz : (r : ℂ) - I * y ≠ 0) :
    ‖(P.atD T).phiHat T (r - I * y)‖
      ≤ Real.exp ((P.atD T).L T / 4) * C1D P T / ‖(r : ℂ) - I * y‖ ^ 2 := by
  have hW := admWindow_params hP h8
  have hL : 0 ≤ P.L T := hW.L_pos.le
  rw [atD_phiHat hP, Params.atD_L, le_div_iff₀ (by positivity)]
  refine le_trans (hW.norm_vHat_mul_sq_le _) ?_
  unfold C1D
  gcongr
  have him : ((r : ℂ) - I * y).im = -y := by simp
  rw [him, abs_neg]
  nlinarith
end ThmD
end Zeta23
end
end

-- Zeta23.Defs.Counting
section
open Set
noncomputable section
namespace Zeta23.ZeroConfig
variable (Z : ZeroConfig) (T₁ T₂ : ℝ)
lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂
end Zeta23.ZeroConfig
end
end


-- Extra Assembly + ThmE.AssemblyQ lemmas
section
noncomputable section
namespace Zeta23
namespace Assembly
open RHLinalg Complex Filter Asymptotics Topology Real Set
lemma tendsto_l_atTop : Tendsto l atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
lemma eventually_l_pos : ∀ᶠ T in atTop, 0 < l T := tendsto_l_atTop.eventually_gt_atTop 0
lemma log_eq_l_add {T : ℝ} (hT : 0 < T) : Real.log T = l T + Real.log (2 * π) := by
  rw [l, Real.log_div hT.ne' (by positivity)]; ring
lemma eventually_log_le_two_l : ∀ᶠ T in atTop, Real.log T ≤ 2 * l T := by
  filter_upwards [tendsto_l_atTop.eventually_ge_atTop (Real.log (2 * π)), eventually_gt_atTop 0]
    with T h1 h2
  rw [log_eq_l_add h2]; linarith
lemma eventually_log_nonneg : ∀ᶠ T in atTop, 0 ≤ Real.log T :=
  Real.tendsto_log_atTop.eventually_ge_atTop 0
lemma tendsto_Tl_atTop : Tendsto (fun T => T * l T) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_l_atTop
lemma isLittleO_sqrt_mul_l_Tl : (fun T => Real.sqrt T * l T) =o[atTop] fun T => T * l T := by
  refine (isLittleO_iff).2 fun c hc => ?_
  filter_upwards [eventually_ge_atTop ((c⁻¹) ^ 2), eventually_l_pos, eventually_gt_atTop 0]
    with T hT hl hT0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
  have hs : c⁻¹ ≤ Real.sqrt T := by
    rw [show c⁻¹ = Real.sqrt ((c⁻¹) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hT
  have h1 : 1 ≤ c * Real.sqrt T := by
    have := mul_le_mul_of_nonneg_left hs hc.le; rwa [mul_inv_cancel₀ hc.ne'] at this
  have h2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  have h3 : Real.sqrt T ≤ c * T := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.sqrt_nonneg T)]
  calc Real.sqrt T * l T ≤ c * T * l T := mul_le_mul_of_nonneg_right h3 hl.le
    _ = c * (T * l T) := by ring
lemma tendsto_rpow_halflam_sub_one (P : Params) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
  have : Tendsto (fun T : ℝ => T ^ (-(1 - P.lam / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  simpa [neg_sub] using this
lemma tendsto_theta_over_L (P : Params) (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T => l T * T ^ (P.lam / 2 - 1) / P.L T) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_halflam_sub_one P hlam1
  have h2 : (fun T => l T * T ^ (P.lam / 2 - 1) / P.L T) =ᶠ[atTop]
      fun T => P.lam⁻¹ * T ^ (P.lam / 2 - 1) := by
    filter_upwards [eventually_l_pos] with T hl
    simp only [Params.L]; field_simp
  rw [tendsto_congr' h2]
  simpa using h1.const_mul P.lam⁻¹
section Windows
open Set
variable (Z : ZeroConfig)
lemma window_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.window a c = Z.window a b ∪ Z.window b c := by
  ext ρ
  simp only [ZeroConfig.window, mem_inter_iff, mem_setOf_eq, mem_union]
  constructor
  · rintro ⟨h, h1, h2⟩
    by_cases hb : ρ.im ≤ b
    · exact Or.inl ⟨h, h1, hb⟩
    · exact Or.inr ⟨h, lt_of_not_ge hb, h2⟩
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · exact ⟨h, h1, h2.trans hbc⟩
    · exact ⟨h, lt_of_le_of_lt hab h1, h2⟩
lemma window_disjoint (a b c : ℝ) : Disjoint (Z.window a b) (Z.window b c) := by
  rw [Set.disjoint_left]
  rintro ρ ⟨_, _, h2⟩ ⟨_, h1, _⟩
  exact absurd h1 (not_lt.2 h2)
theorem N_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Z.N a c = Z.N a b + Z.N b c := by
  unfold ZeroConfig.N
  rw [window_union Z hab hbc, finsum_mem_union (window_disjoint Z a b c)
    (Z.window_finite a b) (Z.window_finite b c)]
variable (T : ℝ)
lemma D0_nonneg : 0 ≤ D0 T := Real.sqrt_nonneg _
variable {T}
theorem NIprime_eq (hT : 0 ≤ T) : Z.NIprime T = Z.N T (2 * T) + NII Z T := by
  unfold ZeroConfig.NIprime NII
  have h0 := D0_nonneg T
  rw [N_add Z (b := T) (by linarith) (by linarith), N_add Z (a := T) (b := 2 * T) (by linarith) (by linarith)]
  ring
end Windows
section FixedTConcrete
variable (Z : ZeroConfig) (P : Params) (T : ℝ)
variable {Z P T}
lemma hat_add {m : Type*} (M N : Matrix m m ℂ) : P.hat T (M + N) = P.hat T M + P.hat T N := by
  simp [Params.hat, smul_add]
end FixedTConcrete
lemma rtrace_tilde_Gp (P : Params) (T : ℝ) : rtrace (P.tilde T (P.Gp T)) = P.trGtilde T := by
  rw [tilde_eq, rtrace_smul_ofReal]
  simp [Params.trGtilde, rtrace, Matrix.trace, Params.Gp]
end Assembly
namespace ThmE
open Filter Asymptotics Topology Real Assembly
structure RiemannVonMangoldtChi (q : ℕ) (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1q q T| ≤ C * Real.log T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)
lemma cq_pos {q : ℕ} (hq : 1 ≤ q) : 0 < cq q := by
  have hc0 : 0 < Assembly.c₀ := by unfold Assembly.c₀; linarith [Real.log_two_gt_d9]
  exact add_pos_of_nonneg_of_pos (Real.log_nonneg (by exact_mod_cast hq)) hc0
section Lam1q
variable (P : Params) {q : ℕ} {T : ℝ}
end Lam1q
section GrowthQ
variable (q : ℕ) (Z : ZeroConfig)
lemma eventually_N_ge_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ (Z.N T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, h⟩ := hR.main
  filter_upwards [eventually_ge_atTop T₀, eventually_log_le_two_l, eventually_log_nonneg,
    eventually_l_pos, eventually_ge_atTop (16 * π * |C|), eventually_gt_atTop 0]
    with T hT hlog hlog0 hl hTC hT0
  have h1 := (abs_le.mp (h T hT)).1
  have hc := cq_pos hq
  have hℓ : l T ≤ ell1q q T := by rw [ell1q_eq hq hT0]; linarith
  have h2 : -(C * Real.log T) ≥ -(|C| * (2 * l T)) := by
    have : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    nlinarith [abs_nonneg C]
  have h3 : T / (2 * π) * l T ≤ T / (2 * π) * ell1q q T :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h4 : 2 * |C| * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg C, Real.pi_pos]
  have h5 : T / (2 * π) * l T = 2 * (T * l T / (4 * π)) := by ring
  linarith
lemma tendsto_N_atTop_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) :
    Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_N_ge_chi q Z hq hR)
    (tendsto_Tl_atTop.atTop_div_const (by positivity))
lemma isLittleO_N_of_isLittleO_Tl_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun T => T * l T) : f =o[atTop] fun T => (Z.N T (2 * T) : ℝ) := by
  refine hf.trans_isBigO (IsBigO.of_bound (4 * π) ?_)
  filter_upwards [eventually_N_ge_chi q Z hq hR, eventually_ge_atTop 0, eventually_l_pos]
    with T h hT hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4 * π)
  calc T * l T = 4 * π * (T * l T / (4 * π)) := by field_simp
    _ ≤ 4 * π * (Z.N T (2 * T) : ℝ) := this
end GrowthQ
end ThmE
end Zeta23
end
end


section
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace Zeta23
namespace GzGp
variable (P : Params) (T : ℝ)
lemma integral_comp_neg_real (g : ℝ → ℂ) : (∫ x : ℝ, g (-x)) = ∫ x : ℝ, g x := by
  have h := Measure.integral_comp_mul_left g (-1)
  simp only [neg_mul, one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  exact h
lemma phi_neg (u : ℝ) : P.phi T (-u) = P.phi T u := by simp [Params.phi, abs_neg]
lemma phiHat_conj (z : ℂ) : P.phiHat T (conj z) = conj (P.phiHat T z) := by
  show (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = conj (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * z * (u : ℂ)))
  calc (∫ u : ℝ, (P.phi T u : ℂ) * cexp (I * conj z * (u : ℂ)))
      = ∫ u : ℝ, (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ)))) (-u) := by
        congr 1
        ext u
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
          phi_neg, Complex.ofReal_neg, map_neg]
        congr 2
        ring
    _ = ∫ v : ℝ, conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) :=
        integral_comp_neg_real (fun v : ℝ => conj ((P.phi T v : ℂ) * cexp (I * z * (v : ℂ))))
    _ = conj (∫ v : ℝ, (P.phi T v : ℂ) * cexp (I * z * (v : ℂ))) := integral_conj
end GzGp
end Zeta23
end
end

-- Zeta23.ThmDE.ZeroSide
section
noncomputable section
open Filter Complex Real Set MeasureTheory
namespace Zeta23
namespace ThmDE
open ThmD ThmE
variable {P : Params}
theorem eventually_tailPackageD_of_localCount (Z : ZeroConfig) {P : Params} (hP : P.Valid)
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ θ₀ : ℝ → ℝ, (∀ᶠ T in atTop, Assembly.TailInputs Z (P.atD T) T (θ₀ T)) ∧
      ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1) := by
  refine ⟨fun T => Tail.theta0 A₀ (Real.exp (P.L T / 4) * C1D P T) T, ?_, ?_⟩
  · have hL2 : ∀ᶠ T in atTop, 2 ≤ P.L T := (tendsto_L hP).eventually_ge_atTop 2
    filter_upwards [eventually_ge_atTop Tail.T₀, hL2, eventually_w8 hP, eventually_w4pi hP]
      with T hT hL h8 h4π
    have HT : Tail.TailHyp Z (P.atD T) T A₀ (C1D P T) :=
      { hT := hT, hL := hL, hA₀ := hA₀, hloc := hloc, hC₁ := C1D_nonneg P T,
        hdecay := fun r y hy hz => hdecayD hP h8 r y hy hz }
    have ha : 0 < (P.atD T).a T := by linarith [(aD_range_of hP h8 h4π).1]
    exact HT.tailInputs ha (fun z => GzGp.phiHat_conj _ T z)
  · exact Tail.eventually_theta0_le P hP hA₀ (C1D P) (C1D_nonneg P) (R := cDT P.ϱ P.lam / 2)
      ((eventually_w8 hP).mono fun T h8 => by linarith [C1D_le hP h8])
end ThmDE
end Zeta23
end
end

-- Zeta23.Statement
section
open scoped BigOperators ComplexConjugate
open Complex Set
noncomputable section
namespace Zeta23
def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat
structure ZetaSeam : Prop where
  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ
  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ)
  mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ
  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite
def zetaZeros (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := zeroMult
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window
section seam_rfl
variable (hs : ZetaSeam) (T₁ T₂ : ℝ)
end seam_rfl
lemma IsNontrivialZero.not_trivial {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have := h.2.1
    simp at this
    linarith
  · rintro rfl
    simpa using h.2.2
end Zeta23
end
end

-- Zeta23.Statement.Seam
section
open Complex Set Filter Topology
noncomputable section
namespace Zeta23
lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt
lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1
lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top
theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := analyticOrderAt_riemannZeta_ne_top hρ1
  unfold zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega
lemma riemannZeta_zeros_locallyFinite (z : ℂ) :
    ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  by_cases hz : z = 1
  ·
    subst hz
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
      have : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
        hres.eventually_ne one_ne_zero
      exact this.mono fun s hs h => hs (by simp [h])
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨{s | s ∈ ({1}ᶜ : Set ℂ) → riemannZeta s ≠ 0}, hev, ?_⟩
    refine (Set.finite_empty).subset ?_
    rintro s ⟨hs, hs1, hz⟩
    exact hs hs1 hz
  · have hcod := (riemannZeta_analyticOnNhd_compl_one).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isConnected_compl_one.isPreconnected
    rcases hcod with hzero | hcod
    · exfalso
      have : riemannZeta 2 = 0 := hzero (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) this
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z hz
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs1, hs0⟩
      exact ⟨hst, hs1, by simpa using hs0⟩
theorem ZetaSeam.finite_window_holds (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := by
    refine ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.not_trivial.2, hρ.1⟩
theorem ZetaSeam.of_reflect
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩
end Zeta23
end
end

-- Zeta23.ZetaReflect
section
open Complex
open scoped ComplexConjugate
namespace Zeta23
private lemma zeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  have hstar : star (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star ((1 : ℂ) / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), (1 : ℂ) / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star ((1 : ℂ) / (n : ℂ) ^ (conj s)) = 1 / (n : ℂ) ^ s
        rw [star_div₀, star_one, hpow]
        simp
theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 1).isConnected.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
  have hζt : AnalyticOnNhd ℂ (fun z => conj (riemannZeta (conj z))) ({(1 : ℂ)}ᶜ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz1 : conj z ≠ 1 := by
      intro h
      have h2 := congrArg (starRingEnd ℂ) h
      simp only [Complex.conj_conj, map_one] at h2
      exact (by simpa using hz : z ≠ 1) h2
    have hd : DifferentiableAt ℂ riemannZeta (conj z) := differentiableAt_riemannZeta hz1
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hagree : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    exact zeta_conj_of_one_lt_re hz
  have heq := hζt.eqOn_of_preconnected_of_eventuallyEq hζ hU_conn h2mem hagree
  have h3 : conj (riemannZeta (conj s)) = riemannZeta s := heq (by simpa using hs)
  calc riemannZeta (conj s) = conj (conj (riemannZeta (conj s))) := (Complex.conj_conj _).symm
    _ = conj (riemannZeta s) := by rw [h3]
private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h
private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2
theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']
theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _
private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)
private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩
private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      have h3 := mul_left_cancel₀ hπ h2
      rw [h3]
      push_cast
      ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsne
  unfold Efac
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hΓ) hcos
private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl two_pi_ne_zero')
  have h2 : AnalyticAt ℂ Complex.Gamma s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    refine Complex.differentiableAt_Gamma z fun m => ?_
    intro h
    rw [h] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) s := by
      apply AnalyticAt.div_const
      exact analyticAt_const.mul analyticAt_id
    exact Complex.analyticAt_cos.comp hlin
  have h4 : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_const.mul h1
  exact (h4.mul h2).mul h3
theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w]
      (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := by
      intro n h
      rw [h] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp only [Complex.one_re] at hz
      exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
    unfold Efac
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]
      simp
    rw [this]
    simp
  have hEfac := analyticAt_Efac h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := by
        by_cases hζw : AnalyticAt ℂ riemannZeta w
        · exact analyticOrderAt_mul hEfac hζw
        · exfalso
          exact hζw (by
            rw [analyticAt_iff_eventually_differentiableAt]
            have hne1 : w ≠ 1 := by
              intro h
              rw [h] at h1
              simp at h1
            filter_upwards [isOpen_compl_singleton.mem_nhds
              (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
            exact differentiableAt_riemannZeta (by simpa using hz))
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]
theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hρne : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [this] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  constructor
  ·
    rw [hrefl_eq, riemannZeta_conj h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  ·
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  unfold zeroMult
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub h0 h1]
end Zeta23
end

-- Zeta23.Statement.SeamClosed
section
noncomputable section
namespace Zeta23
theorem zetaSeam : ZetaSeam := ZetaSeam.of_reflect zeta_reflect_zero zeta_mult_reflect
def zetaZeroConfig : ZeroConfig := zetaZeros zetaSeam
end Zeta23
end
end

-- Zeta23.ThmE.SeamL
section
open Complex Set Filter Topology DirichletCharacter
open scoped ComplexConjugate
noncomputable section
namespace Zeta23
namespace ThmE
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
lemma ne_one_of_primitive (hq : 1 < q) (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  rw [DirichletCharacter.IsPrimitive, h, conductor_one] at hprim
  omega
omit [NeZero q] in
lemma inv_ne_one (hχ1 : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  simpa [inv_eq_one] using hχ1
lemma LFunction_two_ne_zero (hχ1 : χ ≠ 1) : χ.LFunction 2 ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by norm_num)
lemma LFunction_analyticOnNhd (hχ1 : χ ≠ 1) : AnalyticOnNhd ℂ χ.LFunction univ :=
  (differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
private lemma LFunction_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    conj ((χ⁻¹).LFunction s) = χ.LFunction (conj s) := by
  have hs' : (1 : ℝ) < (conj s).re := by rwa [Complex.conj_re]
  rw [LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ hs']
  unfold LSeries
  calc (starRingEnd ℂ) (∑' n, LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n)
      = ∑' n, star (LSeries.term (fun x : ℕ => (χ⁻¹) (x : ZMod q)) s n) := tsum_star
    _ = ∑' n, LSeries.term (fun x : ℕ => χ (x : ZMod q)) ((starRingEnd ℂ) s) n := by
        congr 1
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [LSeries.term]
        · have harg : ((n : ℂ)).arg ≠ Real.pi := by
            rw [Complex.natCast_arg]
            exact Ne.symm Real.pi_ne_zero
          have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
            have h := Complex.cpow_conj (n : ℂ) s harg
            rwa [Complex.conj_natCast] at h
          have hcoef : star ((χ⁻¹) ((n : ℕ) : ZMod q)) = χ ((n : ℕ) : ZMod q) := by
            have h := MulChar.star_apply' χ ((n : ℕ) : ZMod q)
            have h2 := congrArg star h
            rw [star_star] at h2
            exact h2.symm
          simp only [LSeries.term, hn.ne', if_false, star_div₀]
          rw [hcoef]
          simp only [← starRingEnd_apply]
          rw [hpow]
theorem LFunction_conj (hχ1 : χ ≠ 1) (s : ℂ) :
    χ.LFunction (conj s) = conj ((χ⁻¹).LFunction s) := by
  have hL : AnalyticOnNhd ℂ χ.LFunction univ := LFunction_analyticOnNhd hχ1
  have hLt : AnalyticOnNhd ℂ (fun z => conj ((χ⁻¹).LFunction (conj z))) univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    have hd : DifferentiableAt ℂ (χ⁻¹).LFunction (conj z) :=
      (differentiable_LFunction (inv_ne_one hχ1)) _
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have hagree : χ.LFunction =ᶠ[nhds (2 : ℂ)] (fun z => conj ((χ⁻¹).LFunction (conj z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds h2] with z hz
    rw [LFunction_conj_of_one_lt_re (show (1:ℝ) < ((starRingEnd ℂ) z).re by simpa using hz),
      Complex.conj_conj]
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hLt isPreconnected_univ
    (mem_univ (2 : ℂ)) hagree
  have := heq (mem_univ (conj s))
  simpa using this
theorem analyticOrderAt_LFunction_conj (hχ1 : χ ≠ 1) (w : ℂ) :
    analyticOrderAt χ.LFunction (conj w) = analyticOrderAt (χ⁻¹).LFunction w := by
  have hcong : (fun z => conj ((χ⁻¹).LFunction (conj z))) =ᶠ[nhds (conj w)] χ.LFunction := by
    filter_upwards with z
    rw [show z = conj (conj z) from (Complex.conj_conj z).symm, LFunction_conj hχ1 (conj z)]
    simp
  calc analyticOrderAt χ.LFunction (conj w)
      = analyticOrderAt (fun z => conj ((χ⁻¹).LFunction (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt (χ⁻¹).LFunction w := Zeta23.analyticOrderAt_conj_conj _ _
omit [NeZero q] in
lemma gammaFactor_analyticAt {w : ℂ} (h0 : 0 < w.re) :
    AnalyticAt ℂ (gammaFactor χ) w ∧ gammaFactor χ w ≠ 0 := by
  have key : ∀ a : ℂ, 0 < (w + a).re → AnalyticAt ℂ (fun z => Gammaℝ (z + a)) w ∧
      Gammaℝ (w + a) ≠ 0 := by
    intro a ha
    constructor
    · have hπ : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + a) / 2)) w := by
        rw [analyticAt_iff_eventually_differentiableAt]
        filter_upwards with z
        exact (((differentiableAt_id.add_const a).neg).div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hΓ : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma ((z + a) / 2)) w := by
        rw [analyticAt_iff_eventually_differentiableAt]
        have hopen : IsOpen {z : ℂ | 0 < (z + a).re} := by
          have : Continuous fun z : ℂ => (z + a).re :=
            Complex.continuous_re.comp (continuous_add_const a)
          exact isOpen_lt continuous_const this
        filter_upwards [hopen.mem_nhds ha] with z hz
        have hd : DifferentiableAt ℂ Complex.Gamma ((z + a) / 2) := by
          refine Complex.differentiableAt_Gamma _ fun m => ?_
          intro h
          have h2 : z + a = -2 * (m : ℂ) := by
            rw [div_eq_iff (two_ne_zero (α := ℂ))] at h
            rw [h]; ring
          have h3 : (z + a).re = -2 * (m : ℝ) := by
            rw [h2]
            simp [Complex.mul_re]
          rw [h3] at hz
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        exact hd.comp z ((differentiableAt_id.add_const a).div_const 2)
      have := hπ.mul hΓ
      refine this.congr ?_
      filter_upwards with z
      simp [Complex.Gammaℝ_def]
    · exact Complex.Gammaℝ_ne_zero_of_re_pos ha
  rcases χ.even_or_odd with he | ho
  · have h := key 0 (by simpa using h0)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [he.gammaFactor_def]
    · simpa [he.gammaFactor_def] using h.2
  · have h := key 1 (by simp only [Complex.add_re, Complex.one_re]; linarith)
    refine ⟨?_, ?_⟩
    · refine h.1.congr ?_
      filter_upwards with z
      simp [ho.gammaFactor_def]
    · simpa [ho.gammaFactor_def] using h.2
lemma completed_eq_gamma_mul_L (hq : 1 < q) {w : ℂ} (h0 : 0 < w.re) :
    completedLFunction χ =ᶠ[nhds w] gammaFactor χ * χ.LFunction := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds h0] with z hz
  have hγ : gammaFactor χ z ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · simpa [he.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos hz
    · have h1 : 0 < (z + 1).re := by
        simp only [Complex.add_re, Complex.one_re]
        linarith [hz]
      simpa [ho.gammaFactor_def] using Complex.Gammaℝ_ne_zero_of_re_pos h1
  have hL := LFunction_eq_completed_div_gammaFactor χ z (Or.inr (by omega : q ≠ 1))
  show completedLFunction χ z = gammaFactor χ z * χ.LFunction z
  rw [hL]
  field_simp
theorem rootNumber_ne_zero (hq : 1 < q) (hprim : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  intro hW
  have hχ1 := ne_one_of_primitive hq hprim
  have hFE := hprim.completedLFunction_one_sub (-1 : ℂ)
  rw [hW] at hFE
  simp only [mul_zero, zero_mul] at hFE
  have h2 : completedLFunction χ 2 = 0 := by
    have : (1 : ℂ) - (-1) = 2 := by ring
    rwa [this] at hFE
  have hγL := (completed_eq_gamma_mul_L (χ := χ) hq
    (show (0:ℝ) < (2:ℂ).re by norm_num)).self_of_nhds
  rw [h2, Pi.mul_apply] at hγL
  have hγ := (gammaFactor_analyticAt (χ := χ) (show (0:ℝ) < (2:ℂ).re by norm_num)).2
  have hL2 := LFunction_two_ne_zero hχ1
  rcases mul_eq_zero.mp hγL.symm with h | h
  · exact hγ h
  · exact hL2 h
theorem analyticOrderAt_LFunction_one_sub (hq : 1 < q) (hprim : χ.IsPrimitive)
    {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt χ.LFunction (1 - w) = analyticOrderAt (χ⁻¹).LFunction w := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hχ1' := inv_ne_one hχ1
  have h0' : 0 < (1 - w).re := by simp [Complex.sub_re]; linarith
  set e : ℂ → ℂ := fun z => (q : ℂ) ^ (z - 1/2) * rootNumber χ with he
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hean : ∀ z : ℂ, AnalyticAt ℂ e z := by
    intro z
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with x
    exact ((differentiableAt_id.sub_const _).const_cpow (Or.inl hqC)).mul_const _
  have hene : ∀ z : ℂ, e z ≠ 0 := fun z => mul_ne_zero
    (by rw [Complex.cpow_def_of_ne_zero hqC]; exact Complex.exp_ne_zero _)
    (rootNumber_ne_zero hq hprim)
  have hLΛ : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ {z : ℂ}, 0 < z.re →
      analyticOrderAt (completedLFunction ψ) z = analyticOrderAt ψ.LFunction z := by
    intro ψ hψ z hz
    rw [analyticOrderAt_congr (completed_eq_gamma_mul_L (χ := ψ) hq hz)]
    obtain ⟨hγan, hγne⟩ := gammaFactor_analyticAt (χ := ψ) hz
    have hLan : AnalyticAt ℂ ψ.LFunction z := (differentiable_LFunction hψ).analyticAt z
    simp only [analyticOrderAt_mul hγan hLan, hγan.analyticOrderAt_eq_zero.mpr hγne, zero_add]
  have hev : (completedLFunction χ ∘ fun z : ℂ => 1 - z) =ᶠ[nhds w]
      e * completedLFunction χ⁻¹ := by
    filter_upwards with z
    show completedLFunction χ (1 - z) = e z * completedLFunction χ⁻¹ z
    rw [hprim.completedLFunction_one_sub z, he]
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]; simp
    rw [this]; simp
  have hΛan : AnalyticAt ℂ (completedLFunction χ⁻¹) w :=
    (differentiable_completedLFunction hχ1').analyticAt w
  calc analyticOrderAt χ.LFunction (1 - w)
      = analyticOrderAt (completedLFunction χ) (1 - w) := (hLΛ χ hχ1 h0').symm
    _ = analyticOrderAt (completedLFunction χ ∘ fun z : ℂ => 1 - z) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (e * completedLFunction χ⁻¹) w := analyticOrderAt_congr hev
    _ = analyticOrderAt (completedLFunction χ⁻¹) w := by
        simp only [analyticOrderAt_mul (hean w) hΛan,
          (hean w).analyticOrderAt_eq_zero.mpr (hene w), zero_add]
    _ = analyticOrderAt (χ⁻¹).LFunction w := hLΛ χ⁻¹ hχ1' h0
theorem L_mult_reflect (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → zeroMultL χ (reflect ρ) = zeroMultL χ ρ := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hχ1 := ne_one_of_primitive hq hprim
  have hrefl_eq : reflect ρ = 1 - conj ρ := rfl
  have hc0 : 0 < (conj ρ).re := by rwa [Complex.conj_re]
  have hc1 : (conj ρ).re < 1 := by rwa [Complex.conj_re]
  unfold zeroMultL
  rw [hrefl_eq, analyticOrderAt_LFunction_one_sub hq hprim hc0 hc1,
    analyticOrderAt_LFunction_conj (χ := χ⁻¹) (inv_ne_one hχ1) ρ, inv_inv]
theorem L_reflect_zero (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → IsNontrivialZeroL χ (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hχ1 := ne_one_of_primitive hq hprim
  refine ⟨?_, ?_, ?_⟩
  ·
    have hLconj : (χ⁻¹).LFunction (conj ρ) = 0 := by
      have := LFunction_conj (inv_ne_one hχ1) ρ
      rw [inv_inv] at this
      rw [this, hzero, map_zero]
    have hΛ : completedLFunction χ⁻¹ (conj ρ) = 0 := by
      have hγL := (completed_eq_gamma_mul_L (χ := χ⁻¹) hq
        (show 0 < (conj ρ).re by rwa [Complex.conj_re])).self_of_nhds
      rw [hγL, Pi.mul_apply, hLconj, mul_zero]
    have hFE := hprim.completedLFunction_one_sub (conj ρ)
    rw [hΛ, mul_zero] at hFE
    have hre : 0 < (1 - conj ρ).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    have hγL := (completed_eq_gamma_mul_L (χ := χ) hq hre).self_of_nhds
    rw [hFE, Pi.mul_apply] at hγL
    have hγ := (gammaFactor_analyticAt (χ := χ) hre).2
    have hrefl : reflect ρ = 1 - conj ρ := rfl
    rw [hrefl]
    rcases mul_eq_zero.mp hγL.symm with h | h
    · exact absurd h hγ
    · exact h
  · show 0 < (reflect ρ).re
    simp only [Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · show (reflect ρ).re < 1
    simp only [Zeta23.reflect, Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
theorem LSeam_one_le_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∀ ρ, IsNontrivialZeroL χ ρ → 1 ≤ zeroMultL χ ρ := by
  intro ρ h
  have hχ1 := ne_one_of_primitive hq hprim
  have han : AnalyticAt ℂ χ.LFunction ρ := LFunction_analyticOnNhd hχ1 ρ (mem_univ ρ)
  have hne0 : analyticOrderAt χ.LFunction ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop : analyticOrderAt χ.LFunction ρ ≠ ⊤ := by
    refine (LFunction_analyticOnNhd hχ1).analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ (2 : ℂ)) (mem_univ ρ) ?_
    rw [(LFunction_analyticOnNhd hχ1 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr
      (LFunction_two_ne_zero hχ1)]
    exact ENat.zero_ne_top
  unfold zeroMultL
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega
theorem LSeam_finite_window (hq : 1 < q) (hprim : χ.IsPrimitive) (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZeroL χ ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hloc : ∀ z : ℂ, ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | χ.LFunction ρ = 0}).Finite := by
    intro z
    rcases (LFunction_analyticOnNhd hχ1).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ with hzero | hcod
    · exact absurd (hzero (mem_univ (2 : ℂ))) (LFunction_two_ne_zero hχ1)
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z (mem_univ z)
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs0⟩
      exact ⟨hst, mem_univ s, by simpa using hs0⟩
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using hloc
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | χ.LFunction ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.1⟩
theorem LSeam_of (hq : 1 < q) (hprim : χ.IsPrimitive) : LSeam χ :=
  ⟨LSeam_one_le_mult hq hprim, L_reflect_zero hq hprim, L_mult_reflect hq hprim,
    LSeam_finite_window hq hprim⟩

def LZeros (hs : LSeam χ) : ZeroConfig where
  carrier := {ρ | IsNontrivialZeroL χ ρ}
  mult := zeroMultL χ
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

end ThmE
end Zeta23
end
end

-- Own.H4
section
noncomputable section
open Filter Real ZetaZeros Zeta23 Zeta23.ThmD Zeta23.ThmE Zeta23.Assembly
open Zeta23.PrimeSide Zeta23.PaperParams RHLinalg Topology Asymptotics MeasureTheory
open scoped Classical Matrix ComplexConjugate ArithmeticFunction BigOperators

namespace OMA.P_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H2_R1_H4

private lemma gapConfig {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) :
    ∃ Z : ZeroConfig, Z.carrier = {z | χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1} ∧
      Z.mult = analyticOrderNatAt χ.LFunction := by
  rcases Nat.eq_or_lt_of_le (NeZero.pos q) with h | h
  · subst q
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact ⟨zetaZeroConfig, rfl, rfl⟩
  · exact ⟨ThmE.LZeros (ThmE.LSeam_of h hp), rfl, rfl⟩

private lemma phiD_eq_g {band T : ℝ} (hb0 : 0 < band) (hb1 : band < 1) (u : ℝ) :
    let P := paramsOf stdProfile band
    (P.atD T).phi T u = √(cos (√2 * u / log (T / (2 * π)))) *
      smoothTransition (band * log (T / (2 * π)) / 2 - |u|) := by
  intro P
  have hP : P.Valid := paramsOf_valid taperProfile_stdProfile hb0 hb1.le
  rw [Params.atD_phi_valid T hP]
  unfold Params.phiD ThmD.phiD Params.L Zeta23.l
  change √(cos (√2 * band * (u / (band * log (T / (2 * π)))))) *
      smoothTransition ((band * log (T / (2 * π)) / 2 - |u|) / 1) = _
  rw [div_one]
  congr 2
  field_simp [hb0.ne']

set_option maxHeartbeats 4000000 in
theorem leafH4 : OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro q _ χ hχ f hr δ hδ band hb0 hb1
  obtain ⟨Z, hZ, hM⟩ := gapConfig χ hχ
  have hw (x y : ℝ) : Z.window x y = nontrivialZeros f x y := by
    unfold ZeroConfig.window
    rw [hZ]
    ext z
    simp [nontrivialZeros, f, and_assoc]
  have hn (x y : ℝ) : Z.N x y = N f x y := by
    unfold ZeroConfig.N N Complex.zeroCountOn
    rw [hw, hM]
  have hv : RiemannVonMangoldtChi q Z := by
    constructor
    · simp only [hn]; exact hr.1
    · simp only [hn]; exact hr.2
  have hq : 1 ≤ q := NeZero.pos q
  let P := paramsOf stdProfile band
  have hP : P.Valid := paramsOf_valid taperProfile_stdProfile hb0 hb1.le
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  have hLoc : LocalHypsCoreDEventually P := localHypsCoreD_eventually hP
  obtain ⟨T₀, hT₀⟩ := id hLoc
  have hcheb := Cheb.chebyshevMertens
  have ha := eventually_aD_range hP
  obtain ⟨A₀, hA₀, hloc⟩ := hv.local_count
  obtain ⟨θ₀, hTail, Cθ, hθ⟩ := ThmDE.eventually_tailPackageD_of_localCount Z hP hA₀ hloc
  set N_fn : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ) with hNdef
  let aT (T : ℝ) := (P.atD T).a T
  set B_fn : ℝ → ℝ := fun T => θ₀ T / (aT T * P.L T) with hBdef
  have hB_tendsto : Tendsto B_fn atTop (𝓝 0) := by
    have hup : Tendsto (fun T => 2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) atTop (𝓝 0) := by
      simpa using (tendsto_theta_over_L P hlam.1 hlam.2).const_mul (2 * |Cθ|)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hTail, ha, eventually_l_pos] with T hTl ha2 hl
      have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
      exact div_nonneg hTl.theta_nonneg (by nlinarith [ha2.1])
    · filter_upwards [hTail, ha, eventually_l_pos, hθ, eventually_gt_atTop (0 : ℝ)]
        with T hTl ha2 hl hθT hT0
      have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
      have hapos' : 0 < aT T := by linarith [ha2.1]
      simp only [hBdef]
      rw [div_le_iff₀ (mul_pos hapos' hLpos)]
      calc θ₀ T ≤ Cθ * l T * T ^ (P.lam / 2 - 1) := hθT
        _ ≤ |Cθ| * l T * T ^ (P.lam / 2 - 1) := by gcongr; exact le_abs_self _
        _ = |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) * P.L T := by field_simp
        _ ≤ (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (aT T * P.L T) := by
          have : |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) * P.L T =
              (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (1 / 2 * P.L T) := by ring
          rw [this]; gcongr; exact ha2.1
  have hsqrtX_o : (fun T => Real.sqrt (P.X T)) =o[atTop] N_fn := by
    have hO : (fun T => Real.sqrt (P.X T)) =O[atTop] (fun T => Real.sqrt T * l T) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (2 * π * Real.exp 1)] with T hT
      have h2pi : 0 < 2 * π := by positivity
      have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
      have hdiv : Real.exp 1 ≤ T / (2 * π) := (le_div_iff₀ h2pi).mpr (by linarith)
      have hl1 : 1 ≤ l T := by
        unfold l
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (T / (2 * π)) := Real.log_le_log (Real.exp_pos 1) hdiv
      have hX_le : Real.sqrt (P.X T) ≤ Real.sqrt T := by
        rw [Real.sqrt_le_sqrt_iff hTpos.le]
        unfold Params.X Params.L
        have h1 : P.lam * l T ≤ l T := mul_le_of_le_one_left (by linarith) hlam.2
        have h2 : Real.exp (P.lam * l T) ≤ Real.exp (l T) := Real.exp_le_exp.mpr h1
        have h3 : Real.exp (l T) = T / (2 * π) := Real.exp_log (div_pos hTpos h2pi)
        have h4 : T / (2 * π) ≤ T := div_le_self hTpos.le (by linarith [Real.pi_gt_three])
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
      calc Real.sqrt (P.X T) ≤ Real.sqrt T := hX_le
        _ = Real.sqrt T * 1 := (mul_one _).symm
        _ ≤ Real.sqrt T * l T := mul_le_mul_of_nonneg_left hl1 (Real.sqrt_nonneg _)
    exact hO.trans_isLittleO (isLittleO_N_of_isLittleO_Tl_chi q Z hq hv isLittleO_sqrt_mul_l_Tl)
  have hrvm_l : EvBound (fun T => (N f T (2 * T) : ℝ) - T * ell1q q T / (2 * π)) Zeta23.l := by
    obtain ⟨C, T_b, hC⟩ := hr.1
    refine ⟨2 * max C 1, by positivity, max T_b (4 * π ^ 2), fun T hT => ?_⟩
    have hT₀' : T_b ≤ T := (le_max_left _ _).trans hT
    have hT4 : 4 * π ^ 2 ≤ T := (le_max_right _ _).trans hT
    have hT0' : 0 < T := lt_of_lt_of_le (by positivity) hT4
    have h1 := hC T hT₀'
    change |(N f T (2 * T) : ℝ) - T / (2 * π) * ell1q q T| ≤ C * Real.log T at h1
    rw [show T / (2 * π) * ell1q q T = T * ell1q q T / (2 * π) by ring] at h1
    have hl : Real.log T ≤ 2 * Zeta23.l T := by
      unfold Zeta23.l
      rw [Real.log_div hT0'.ne' (by positivity)]
      have h3 : Real.log ((2 * π) ^ 2) ≤ Real.log T :=
        Real.log_le_log (by positivity) (by nlinarith only [hT4])
      rw [Real.log_pow] at h3; push_cast at h3; linarith only [h3]
    have hlog0 : 0 ≤ Real.log T := Real.log_nonneg (by nlinarith only [hT4, Real.pi_gt_three])
    calc |(N f T (2 * T) : ℝ) - T * ell1q q T / (2 * π)| ≤ C * Real.log T := h1
      _ ≤ max C 1 * Real.log T := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
      _ ≤ max C 1 * (2 * Zeta23.l T) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 2 * max C 1 * Zeta23.l T := by ring
  -- Prime side lower bound
  have hPrime_ev : ∀ᶠ T : ℝ in atTop,
      let s := log (T / (2 * π)); let w := band * s; let d := ⌊T * w / (2 * π)⌋₊
      let g u := √(cos (√2 * u / s)) * smoothTransition (w / 2 - |u|)
      let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ) * Complex.exp (Complex.I * z * u)
      let t (i : Fin d) : ℝ := T + 2 * π * i.val / w
      let κ : ℕ := if χ.Even then 0 else 1
      let ν (x : ℝ) := if q = 1 then
        1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * x / 2)).re - log π / (2 * π) +
        (1 / (2 * π * (1 / 4 + x ^ 2)) + 1 / π * (((exp w : ℂ) ^ (1 / 2 + Complex.I * x) - 1) / (1 / 2 + Complex.I * x)).re) +
        -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊exp w⌋₊, Λ n / √n * cos (x * log n)
      else
        1 / (2 * π) * (log (q / π) + (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * x / 2)).re) +
        -(1 / π) * (∑ n ∈ Finset.Ioc 0 ⌊exp w⌋₊, (Λ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * x)).re
      let n2 := w * ∫ u : ℝ, g u ^ 2
      (1 - δ) * N f T (2 * T) ≤ n2⁻¹ * ∑ i : Fin d, ∫ x, (F (x - t i : ℝ)).re * (F (x - t i : ℝ)).re * ν x := by
    obtain ⟨A_r, hA_r, T₁, hN⟩ := hrvm_l
    set cϱD := cDT P.ϱ P.lam
    rcases Nat.eq_or_lt_of_le hq with hq1 | hqgt
    · have hq1' : q = 1 := hq1.symm
      obtain ⟨C, T₂, hC⟩ := PrimeSide.prop_trace cϱD P.lam gammaFacts hcheb hlam A_r
      set C_tr : ℝ := 2 * max C 1
      have hC_tr_pos : 0 < C_tr := by positivity
      filter_upwards [ha, eventually_ge_atTop (max T₀ (max T₁ (max T₂ (2 * π + 1)))),
        eventually_l_pos, hsqrtX_o.def (show 0 < δ / C_tr by positivity)] with T ha2 hT hl hXsm
      dsimp only
      simp only [hq1', ↓reduceIte]
      have h0 : T₀ ≤ T := (le_max_left _ _).trans hT
      have h1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
      have h2 : T₂ ≤ T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT
      have hF := hT₀ T h0
      have hNT : |(N f T (2 * T) : ℝ) - T * ell1 T / (2 * π)| ≤ A_r * l T := by
        have h := hN T h1
        have heq : ell1q q T = ell1 T := by simp [hq1', ell1q, ell1, l]
        simpa [heq] using h
      have htr_bd := hC (P.toSetting T) (P.localFunD T) rfl h2 hF (N f T (2 * T) : ℝ) hNT
      have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
      have hapos : 0 < (P.localFunD T).a := by rw [← Params.atD_a T hP]; linarith [ha2.1]
      have hd_eq : (P.atD T).d T = ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊ := by
        simp only [Params.d, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]; ring_nf
      have hphi : (P.atD T).phi T = fun u => √(cos (√2 * u / log (T / (2 * π)))) *
          smoothTransition (band * log (T / (2 * π)) / 2 - |u|) := by
        ext u; exact phiD_eq_g hb0 hb1 u
      have hn2_eq : (band * log (T / (2 * π))) *
          ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2 =
          (P.localFunD T).a * P.L T ^ 2 := by
        rw [← Params.atD_a T hP]
        have hphi' : ∀ u : ℝ, √(cos (√2 * u / log (T / (2 * π)))) *
            smoothTransition (band * log (T / (2 * π)) / 2 - |u|) = (P.atD T).phi T u :=
          fun u => (congrFun hphi u).symm
        simp_rw [hphi']
        unfold Params.a
        change P.L T * ∫ u : ℝ, (P.atD T).phi T u ^ 2 = (P.L T)⁻¹ * (∫ u : ℝ, (P.atD T).phi T u ^ 2) * P.L T ^ 2
        field_simp [hLpos.ne']
      have hsum_eq : ((P.localFunD T).a * P.L T)⁻¹ * PrimeSide.trGtA (P.toSetting T) (P.localFunD T) =
          ((band * log (T / (2 * π))) *
            ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2)⁻¹ *
          ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
            ∫ x : ℝ,
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (1 / (2 * π) * (Complex.digamma (1 / 4 + Complex.I * (x : ℂ) / 2)).re - log π / (2 * π) +
                (1 / (2 * π * (1 / 4 + x ^ 2)) + 1 / π * (((exp (band * log (T / (2 * π))) : ℂ) ^ (1 / 2 + Complex.I * (x : ℂ)) - 1) / (1 / 2 + Complex.I * (x : ℂ))).re) +
                -(1 / π) * ∑ n ∈ Finset.Ioc 0 ⌊exp (band * log (T / (2 * π)))⌋₊, Λ n / √n * cos (x * log n)) := by
        rw [hn2_eq, ← Params.atD_trGtilde P T hP]
        unfold Params.trGtilde
        rw [Params.atD_L]
        rw [show ((P.localFunD T).a * P.L T)⁻¹ * ((P.L T)⁻¹ * ∑ k : Fin ((P.atD T).d T), (P.atD T).Gentry T k k) =
            ((P.localFunD T).a * P.L T ^ 2)⁻¹ * ∑ k : Fin ((P.atD T).d T), (P.atD T).Gentry T k k by
          field_simp [hapos.ne', hLpos.ne']]
        congr 1
        refine Finset.sum_equiv (Fin.castOrderIso hd_eq).toEquiv (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun k _ => ?_
        unfold Params.Gentry Params.phiHatR Params.phiHat paperFT nuX mu PiX PX
        have htau : (P.atD T).tau T (k.val : ℤ) =
            T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv k).val : ℝ) / (band * log (T / (2 * π))) := by
          have hk : ((Fin.castOrderIso hd_eq).toEquiv k).val = k.val := rfl
          rw [hk]
          simp only [Params.tau, Params.hgrid, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]
          push_cast; ring
        have hX : (P.atD T).X T = exp (band * log (T / (2 * π))) := rfl
        simp only [hphi, htau, hX]
      rw [← hsum_eq]
      have hinv_le : ((P.localFunD T).a * P.L T)⁻¹ ≤ 2 / P.L T := by
        rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hapos hLpos) hLpos]
        have : 1 / 2 ≤ (P.localFunD T).a := by rw [← Params.atD_a T hP]; exact ha2.1
        nlinarith [hLpos]
      have hdiv : ((P.localFunD T).a * P.L T)⁻¹ * PrimeSide.trGtA (P.toSetting T) (P.localFunD T) -
          (N f T (2 * T) : ℝ) =
          ((P.localFunD T).a * P.L T)⁻¹ *
            (PrimeSide.trGtA (P.toSetting T) (P.localFunD T) - (P.localFunD T).a * P.L T * (N f T (2 * T) : ℝ)) := by
        field_simp [hapos.ne', hLpos.ne']
      have herr : |((P.localFunD T).a * P.L T)⁻¹ * PrimeSide.trGtA (P.toSetting T) (P.localFunD T) -
          (N f T (2 * T) : ℝ)| ≤ C_tr * Real.sqrt (P.X T) := by
        rw [hdiv, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hapos hLpos))]
        calc ((P.localFunD T).a * P.L T)⁻¹ *
                |PrimeSide.trGtA (P.toSetting T) (P.localFunD T) - (P.localFunD T).a * P.L T * (N f T (2 * T) : ℝ)|
            ≤ (2 / P.L T) * (max C 1 * (P.L T * Real.sqrt (P.X T))) := by
              apply mul_le_mul hinv_le
                (htr_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
                (abs_nonneg _) (by positivity)
          _ = C_tr * Real.sqrt (P.X T) := by dsimp [C_tr]; field_simp [hLpos.ne']
      dsimp only [N_fn] at hXsm
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _), hn] at hXsm
      have hCsm : C_tr * Real.sqrt (P.X T) ≤ δ * (N f T (2 * T) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hXsm hC_tr_pos.le
        calc C_tr * Real.sqrt (P.X T) ≤ C_tr * (δ / C_tr * (N f T (2 * T) : ℝ)) := hmul
          _ = δ * (N f T (2 * T) : ℝ) := by field_simp [hC_tr_pos.ne']
      linarith [(abs_le.mp herr).1]
    · have hqne : q ≠ 1 := by omega
      let κ := parity χ
      let c := coeff χ
      have hcu : CoeffUnimodular q c := coeffUnimodular_of_primitive hqgt hχ
      have hc := hcu.toCoeffOK
      have hΓq : GammaFactsChi κ q := GammaChi.gammaFactsChi parity_le_one hq
      obtain ⟨C, T₂, hC⟩ := prop_trace_chi (κ := κ) (q := q) (c := c) (cϱ := cϱD)
        (lam := P.lam) hΓq hcheb hc hlam A_r hq
      set C_tr : ℝ := 2 * max C 1
      have hC_tr_pos : 0 < C_tr := by positivity
      filter_upwards [ha, eventually_ge_atTop (max T₀ (max T₁ (max T₂ (2 * π + 1)))),
        eventually_l_pos, hsqrtX_o.def (show 0 < δ / C_tr by positivity)] with T ha2 hT hl hXsm
      dsimp only
      simp only [hqne, ↓reduceIte]
      have hTpos : 0 < T := by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hT)), Real.pi_pos]
      have h0 : T₀ ≤ T := (le_max_left _ _).trans hT
      have h1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
      have h2 : T₂ ≤ T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT
      have hF := hT₀ T h0
      have hNT : |(N f T (2 * T) : ℝ) - T / (2 * π) * ell1q q T| ≤ A_r * Real.log T := by
        have hl_le : Zeta23.l T ≤ Real.log T := by
          unfold Zeta23.l
          rw [Real.log_div hTpos.ne' (by positivity)]
          have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
          linarith
        have hN' := hN T h1
        simp only at hN'
        rw [show T * ell1q q T / (2 * π) = T / (2 * π) * ell1q q T by ring] at hN'
        exact hN'.trans (mul_le_mul_of_nonneg_left hl_le hA_r.le)
      have htr_bd := hC (P.toSetting T) (P.localFunD T) rfl h2 hF (N f T (2 * T) : ℝ) hNT
      have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
      have hapos : 0 < (P.localFunD T).a := by rw [← Params.atD_a T hP]; linarith [ha2.1]
      have hd_eq : (P.atD T).d T = ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊ := by
        simp only [Params.d, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]; ring_nf
      have hphi : (P.atD T).phi T = fun u => √(cos (√2 * u / log (T / (2 * π)))) *
          smoothTransition (band * log (T / (2 * π)) / 2 - |u|) := by
        ext u; exact phiD_eq_g hb0 hb1 u
      have hn2_eq : (band * log (T / (2 * π))) *
          ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2 =
          (P.localFunD T).a * P.L T ^ 2 := by
        rw [← Params.atD_a T hP]
        have hphi' : ∀ u : ℝ, √(cos (√2 * u / log (T / (2 * π)))) *
            smoothTransition (band * log (T / (2 * π)) / 2 - |u|) = (P.atD T).phi T u :=
          fun u => (congrFun hphi u).symm
        simp_rw [hphi']
        unfold Params.a
        change P.L T * ∫ u : ℝ, (P.atD T).phi T u ^ 2 = (P.L T)⁻¹ * (∫ u : ℝ, (P.atD T).phi T u ^ 2) * P.L T ^ 2
        field_simp [hLpos.ne']
      have hsum_eq : ((P.localFunD T).a * P.L T)⁻¹ * trGtChiA κ q c (P.toSetting T) (P.localFunD T) =
          ((band * log (T / (2 * π))) *
            ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2)⁻¹ *
          ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
            ∫ x : ℝ,
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((x - (T + 2 * π * i.val / (band * log (T / (2 * π)))) : ℝ) : ℂ) * (u : ℂ))).re *
              (1 / (2 * π) * (log (q / π) + (Complex.digamma (1 / 4 + ((if χ.Even then (0 : ℕ) else 1 : ℕ) : ℂ) / 2 + Complex.I * (x : ℂ) / 2)).re) +
                -(1 / π) * (∑ n ∈ Finset.Ioc 0 ⌊exp (band * log (T / (2 * π)))⌋₊,
                  (Λ n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (x : ℂ))).re) := by
        rw [hn2_eq, ← Params.atD_trGtildeChi hP]
        unfold trGtildeChi
        rw [Params.atD_L]
        rw [show ((P.localFunD T).a * P.L T)⁻¹ * ((P.L T)⁻¹ * ∑ k : Fin ((P.atD T).d T), GentryChi (P.atD T) κ q c T k k) =
            ((P.localFunD T).a * P.L T ^ 2)⁻¹ * ∑ k : Fin ((P.atD T).d T), GentryChi (P.atD T) κ q c T k k by
          field_simp [hapos.ne', hLpos.ne']]
        congr 1
        refine Finset.sum_equiv (Fin.castOrderIso hd_eq).toEquiv (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun k _ => ?_
        unfold GentryChi Params.phiHatR Params.phiHat paperFT nuXc muq PXc κ c parity coeff
        have htau : (P.atD T).tau T (k.val : ℤ) =
            T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv k).val : ℝ) / (band * log (T / (2 * π))) := by
          have hk : ((Fin.castOrderIso hd_eq).toEquiv k).val = k.val := rfl
          rw [hk]
          simp only [Params.tau, Params.hgrid, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]
          push_cast; ring
        have hX : (P.atD T).X T = exp (band * log (T / (2 * π))) := rfl
        simp only [hphi, htau, hX]
      rw [← hsum_eq]
      have hinv_le : ((P.localFunD T).a * P.L T)⁻¹ ≤ 2 / P.L T := by
        rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hapos hLpos) hLpos]
        have : 1 / 2 ≤ (P.localFunD T).a := by rw [← Params.atD_a T hP]; exact ha2.1
        nlinarith [hLpos]
      have hdiv : ((P.localFunD T).a * P.L T)⁻¹ * trGtChiA κ q c (P.toSetting T) (P.localFunD T) -
          (N f T (2 * T) : ℝ) =
          ((P.localFunD T).a * P.L T)⁻¹ *
            (trGtChiA κ q c (P.toSetting T) (P.localFunD T) - (P.localFunD T).a * P.L T * (N f T (2 * T) : ℝ)) := by
        field_simp [hapos.ne', hLpos.ne']
      have herr : |((P.localFunD T).a * P.L T)⁻¹ * trGtChiA κ q c (P.toSetting T) (P.localFunD T) -
          (N f T (2 * T) : ℝ)| ≤ C_tr * Real.sqrt (P.X T) := by
        rw [hdiv, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hapos hLpos))]
        calc ((P.localFunD T).a * P.L T)⁻¹ *
                |trGtChiA κ q c (P.toSetting T) (P.localFunD T) - (P.localFunD T).a * P.L T * (N f T (2 * T) : ℝ)|
            ≤ (2 / P.L T) * (max C 1 * (P.L T * Real.sqrt (P.X T))) := by
              apply mul_le_mul hinv_le
                (htr_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
                (abs_nonneg _) (by positivity)
          _ = C_tr * Real.sqrt (P.X T) := by dsimp [C_tr]; field_simp [hLpos.ne']
      dsimp only [N_fn] at hXsm
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _), hn] at hXsm
      have hCsm : C_tr * Real.sqrt (P.X T) ≤ δ * (N f T (2 * T) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hXsm hC_tr_pos.le
        calc C_tr * Real.sqrt (P.X T) ≤ C_tr * (δ / C_tr * (N f T (2 * T) : ℝ)) := hmul
          _ = δ * (N f T (2 * T) : ℝ) := by field_simp [hC_tr_pos.ne']
      linarith [(abs_le.mp herr).1]
  -- Combine with norm positivity and tail bound
  filter_upwards [hPrime_ev, hTail, ha, hB_tendsto.eventually (gt_mem_nhds hδ),
    (tendsto_N_atTop_chi q Z hq hv).eventually_ge_atTop 1, eventually_l_pos]
    with T hPrimeT hTl ha2 hBsm hN1 hl
  have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
  have hapos : 0 < (P.atD T).a T := by linarith [ha2.1]
  have hphi : (P.atD T).phi T = fun u => √(cos (√2 * u / log (T / (2 * π)))) *
      smoothTransition (band * log (T / (2 * π)) / 2 - |u|) := by
    ext u; exact phiD_eq_g hb0 hb1 u
  have hn2_eq : (band * log (T / (2 * π))) *
      ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2 =
      (P.atD T).a T * (P.atD T).L T ^ 2 := by
    have hphi' : ∀ u : ℝ, √(cos (√2 * u / log (T / (2 * π)))) *
        smoothTransition (band * log (T / (2 * π)) / 2 - |u|) = (P.atD T).phi T u :=
      fun u => (congrFun hphi u).symm
    simp_rw [hphi']
    unfold Params.a
    change P.L T * ∫ u : ℝ, (P.atD T).phi T u ^ 2 = (P.L T)⁻¹ * (∫ u : ℝ, (P.atD T).phi T u ^ 2) * P.L T ^ 2
    field_simp [hLpos.ne']
  refine ⟨by rw [hn2_eq]; positivity, hPrimeT, ?_⟩
  obtain ⟨_, _, htrE, _, hbE⟩ := hTl.hat
  have hE_le : RHLinalg.rtrace ((P.atD T).hat T (Z.Ez (P.atD T) T)) ≤ B_fn T :=
    (le_abs_self _).trans (htrE.trans hbE)
  have hB_le_N : B_fn T ≤ δ * (N f T (2 * T) : ℝ) := by
    rw [← hn T (2 * T)]; nlinarith [hBsm, hN1, hδ]
  have hd_eq : (P.atD T).d T = ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊ := by
    simp only [Params.d, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]; ring_nf
  have hE_eq : RHLinalg.rtrace ((P.atD T).hat T (Z.Ez (P.atD T) T)) =
      ((band * log (T / (2 * π))) *
        ∫ u : ℝ, (√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|)) ^ 2)⁻¹ *
      ∑ i : Fin ⌊T * (band * log (T / (2 * π))) / (2 * π)⌋₊,
        ((∑' z : {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1},
          (analyticOrderNatAt f z : ℂ) *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
            (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))) -
          ∑ᶠ z ∈ nontrivialZeros f (T - √T) (2 * T + √T),
            (analyticOrderNatAt f z : ℂ) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
              (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I - (T + 2 * π * i.val / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ)))).re := by
    rw [hn2_eq, Assembly.hat_eq, Assembly.rtrace_smul_ofReal]
    congr 1
    unfold RHLinalg.rtrace
    simp only [RCLike.re_to_complex, Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_equiv (Fin.castOrderIso hd_eq).toEquiv (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun k _ => ?_
    rw [ZeroConfig.Ez, Matrix.sub_apply]
    unfold ZeroConfig.Gz ZeroConfig.Az ZeroConfig.Gsummand Params.phiHat paperFT gammaOf
    have htau : (P.atD T).tau T (k.val : ℤ) =
        T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv k).val : ℝ) / (band * log (T / (2 * π))) := by
      have hk : ((Fin.castOrderIso hd_eq).toEquiv k).val = k.val := rfl
      rw [hk]
      simp only [Params.tau, Params.hgrid, Params.L, Params.atD_lam, Zeta23.l, P, paramsOf]
      push_cast; ring
    have hZI : Z.ZIprime T = nontrivialZeros f (T - √T) (2 * T + √T) := hw (T - √T) (2 * T + √T)
    simp only [hphi, htau, hM, hZI]
    congr 2
    exact Equiv.tsum_eq (Equiv.setCongr hZ) (fun z : {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      (analyticOrderNatAt f (z : ℂ) : ℂ) *
        (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
            (T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv k).val : ℝ) / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))) *
        (∫ u : ℝ, ((√(cos (√2 * u / log (T / (2 * π)))) * smoothTransition (band * log (T / (2 * π)) / 2 - |u|) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((z : ℂ) - 1 / 2) / Complex.I -
            (T + 2 * π * (((Fin.castOrderIso hd_eq).toEquiv k).val : ℝ) / (band * log (T / (2 * π))) : ℝ)) * (u : ℂ))))
  rw [← hE_eq]
  exact hE_le.trans hB_le_N

end OMA.P_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H2_R1_H4
end
end

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H2_R1.H4 :=
  OMA.P_DirichletCharacter_distinct_prop_lt_R1_H1_R1_H1_R1_H2_R1_H4.leafH4
