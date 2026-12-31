-- Credit: @GusEllerm
-- Adapted under Apache License 2.0 from OpenAI, openai/math
-- (commit 0364b3e06d1c3b91010358658966a9ae79491f15, Apache-2.0):
--   https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis

import OMAReductions.R_mo_311650_R2_H1_R1_H2_R1
import Mathlib

section
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField NumberField.mixedEmbedding
  IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

-- Every element of `K` is within a bounded distance of the ring of integers.
private lemma approx_int (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : K, ∃ y : 𝓞 K, ∀ w : InfinitePlace K, w (x - y) ≤ c := by
  classical
  refine ⟨∑ i, ‖latticeBasis K i‖, by positivity, fun x => ?_⟩
  obtain ⟨y, hy⟩ := (mem_span_latticeBasis K).mp
    (ZSpan.floor (latticeBasis K) (mixedEmbedding K x)).2
  refine ⟨y, fun w => le_trans ?_ (ZSpan.norm_fract_le (latticeBasis K) (mixedEmbedding K x))⟩
  rw [← normAtPlace_apply, map_sub, ZSpan.fract_apply, ← hy, norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w _) (Finset.mem_univ w)

-- Some unit multiple of `x` has all its absolute values of about the same size.
private lemma balanced (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 K) (h : ℝ),
      mixedEmbedding.norm (mixedEmbedding K x) = Real.exp (Module.finrank ℚ K * h) →
        ∃ u : (𝓞 K)ˣ, ∀ w : InfinitePlace K,
          Real.exp (h - C) ≤ w (u * x : 𝓞 K) ∧ w (u * x : 𝓞 K) ≤ Real.exp (h + C) := by
  classical
  let f (x : mixedSpace K) (w) := Real.log (normAtPlace w x)
  let s := closure (fundamentalCone.normLeOne K) ∩ {x | mixedEmbedding.norm x = 1}
  have hs : IsCompact s := (fundamentalCone.isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  have hf : ContinuousOn f s := continuousOn_pi.mpr fun w =>
    (continuous_normAtPlace w).continuousOn.log fun x hx =>
      mixedEmbedding.norm_ne_zero_iff.mp (by rw [hx.2]; exact one_ne_zero) w
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  refine ⟨|C|, abs_nonneg _, fun x h hx => ?_⟩
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
    (show mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 by rw [hx]; positivity)
  have e : u • mixedEmbedding K x = mixedEmbedding K (u * x : 𝓞 K) :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  rw [e] at hu
  let z := Real.exp (-h) • mixedEmbedding K (u * x : 𝓞 K)
  have hz : mixedEmbedding.norm z = 1 := by
    rw [mixedEmbedding.norm_smul, ← e, norm_unit_smul, hx,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, ← Real.exp_add, mul_neg, neg_add_cancel,
      Real.exp_zero]
  refine ⟨u, fun w => ?_⟩
  have hy := fundamentalCone.normAtPlace_pos_of_mem hu w
  have hlog := (norm_le_pi_norm (f z) w).trans ((hC z ⟨subset_closure
    (fundamentalCone.mem_normLeOne.mpr
      ⟨fundamentalCone.smul_mem_of_mem hu (Real.exp_pos _).ne', hz.le⟩), hz⟩).trans (le_abs_self C))
  simp only [f, z, normAtPlace_smul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, Real.norm_eq_abs, abs_le] at hlog
  rw [normAtPlace_apply] at hy hlog
  rw [← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
  constructor <;> linarith

variable {K : Type} [Field K] [NumberField K]

private lemma exists_red (v : HeightOneSpectrum (𝓞 K))
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hp : v.asIdeal.absNorm.Prime)
    (j : ℕ) :
    ∃ f : 𝓞 K →+* ZMod (v.asIdeal.absNorm ^ j), RingHom.ker f = v.asIdeal ^ j := by
  let w := v.under ℤ
  have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have : CharP (𝓞 K ⧸ v.asIdeal ^ j) (v.asIdeal.absNorm ^ j) := by
    constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ (𝓞 K)), ← v.intValuation_le_pow_iff_mem,
      ← intValuation_liesOver w v, Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot,
      he, pow_one, w.intValuation_le_pow_iff_mem,
      show w.asIdeal = _ from (Ideal.span_singleton_absNorm hp).symm, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_cast
  have hc : Nat.card (𝓞 K ⧸ v.asIdeal ^ j) = v.asIdeal.absNorm ^ j := map_pow Ideal.absNorm _ j
  have : Finite (𝓞 K ⧸ v.asIdeal ^ j) := (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp.pos j)).2
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal ^ j)
  rw [Nat.card_eq_fintype_card] at hc
  let e := (ZMod.ringEquiv _ hc).symm
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk _),
    (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker⟩

theorem OMA.solution : OMA.R_mo_311650_R2_H1_R1_H2_R1.H2 :=
  fun hPP K _ _ n => by
  obtain ⟨B, hB0, hB⟩ := balanced K
  obtain ⟨D, hD0, hD⟩ := approx_int K
  obtain ⟨v, ⟨x, hx⟩, he, hp, hn⟩ := hPP K n
  change v.asIdeal = Ideal.span {x} at hx
  obtain ⟨q, hq⟩ : ∃ q, v.asIdeal.absNorm = q := ⟨_, rfl⟩
  have H := exists_red v he hp
  rw [hq] at hp hn H
  choose red hred using H
  have gen (j : ℕ) : ∃ y : 𝓞 K, (j = 0 → y = 1) ∧ Ideal.span {y} = v.asIdeal ^ j ∧
      ∀ w : InfinitePlace K,
        Real.exp (j * digitCost K q - B) ≤ w y ∧ w y ≤ Real.exp (j * digitCost K q + B) := by
    by_cases hj : j = 0
    · subst j
      exact ⟨1, by simp [hB0]⟩
    obtain ⟨u, hu⟩ := hB (x ^ j) (j * digitCost K q) (by
      rw [digitCost, mul_left_comm, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
        Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos), ← Nat.cast_pow, ← hq, ← map_pow,
        hx, Ideal.span_singleton_pow, Ideal.absNorm_span_singleton, norm_eq_norm,
        ← Algebra.coe_norm_int, Nat.cast_natAbs]
      norm_cast)
    exact ⟨u * x ^ j, fun h => absurd h hj,
      by rw [Ideal.span_singleton_mul_left_unit u.isUnit, hx, Ideal.span_singleton_pow], hu⟩
  choose β h0 hspan hbal using gen
  have hb (j) : (β j : K) ≠ 0 := by
    rw [Ne, RingOfIntegers.coe_eq_zero_iff, ← Ideal.span_singleton_eq_bot, hspan]
    exact pow_ne_zero _ v.ne_bot
  choose rep hrep hwrep using fun (j : ℕ) (z : ZMod (q ^ j)) =>
    show ∃ y, red j y = z ∧ ∀ w : InfinitePlace K, w y ≤ Real.exp (j * digitCost K q + B + D) by
      obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (red j) z
      obtain ⟨t, ht⟩ := hD (a / β j)
      have hfb : red j (β j) = 0 := by
        rw [← RingHom.mem_ker, hred, ← hspan]
        exact Ideal.mem_span_singleton_self _
      refine ⟨a - β j * t, by rw [map_sub, map_mul, hfb, zero_mul, sub_zero], fun w => ?_⟩
      have e : ((a - β j * t : 𝓞 K) : K) = β j * (a / β j - t) := by
        rw [mul_sub, mul_div_cancel₀ _ (hb j)]
        rfl
      rw [e, map_mul, Real.exp_add _ D]
      exact mul_le_mul (hbal j w).2 ((ht w).trans (by linarith [Real.add_one_le_exp D]))
        (apply_nonneg _ _) (Real.exp_pos _).le
  have key (σ : 𝓞 K →+* ℂ) : ∃ w : InfinitePlace K, ∀ y : 𝓞 K, ‖σ y‖ = w y := by
    have inj : Function.Injective σ := by
      let := σ.toAlgebra
      exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
        (FaithfulSMul.algebraMap_injective ℤ ℂ)
    exact ⟨.mk (IsFractionRing.lift inj),
      fun y => congrArg norm (IsFractionRing.lift_algebraMap inj y).symm⟩
  choose w hw using key
  refine ⟨⟨q, hp, v, β, h0 0 rfl, hspan, red, hred, rep, hrep, B + D + 1, by positivity,
    fun j z σ => ?_, fun j σ => ?_, fun j σ => ?_⟩, hn⟩
  all_goals rw [hw]
  · exact (hwrep j z _).trans (Real.exp_le_exp.mpr (by linarith))
  · exact (hbal j _).2.trans (Real.exp_le_exp.mpr (by linarith))
  · exact (Real.exp_le_exp.mpr (by linarith)).trans (hbal j _).1

end
