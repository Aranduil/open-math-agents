import OMAReductions.R_Erdos462_erdos_462_R1_H1_R2_H2_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField NumberField.mixedEmbedding IsDedekindDomain HeightOneSpectrum
variable (K : Type*) [Field K] [NumberField K]

-- a principal ideal of norm exp (d h) has a generator with all conjugates within exp C of exp h
private lemma balanced :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (h : ℝ),
      (Ideal.span {x}).absNorm = Real.exp (Module.finrank ℚ K * h) →
      ∃ u : (𝓞 K)ˣ, ∀ σ : K →+* ℂ, Real.exp (h - C) ≤ ‖σ (u * x : 𝓞 K)‖ ∧
        ‖σ (u * x : 𝓞 K)‖ ≤ Real.exp (h + C) := by
  classical
  have hs := (fundamentalCone.isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) (continuous_const (y := (1 : ℝ))))
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (f := fun x v => Real.log (normAtPlace v x))
    (continuousOn_pi.mpr fun v => (continuous_normAtPlace v).continuousOn.log fun x hx =>
      mixedEmbedding.norm_ne_zero_iff.mp (hx.2.trans_ne one_ne_zero) v)
  refine ⟨max C 1, by positivity, fun x h hx => ?_⟩
  replace hx : mixedEmbedding.norm (mixedEmbedding K x) = Real.exp (Module.finrank ℚ K * h) := by
    rw [mixedEmbedding.norm_eq_norm, ← hx, Ideal.absNorm_span_singleton, Nat.cast_natAbs,
      ← Algebra.coe_norm_int]
    norm_cast
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
    (show mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 by rw [hx]; positivity)
  have e : u • mixedEmbedding K x = mixedEmbedding K (u * x : 𝓞 K) :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  rw [e] at hu
  have hz : mixedEmbedding.norm (Real.exp (-h) • mixedEmbedding K (u * x : 𝓞 K)) = 1 := by
    rw [mixedEmbedding.norm_smul, ← e, norm_unit_smul, hx, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
  refine ⟨u, fun σ => ?_⟩
  have hlog := (norm_le_pi_norm _ (InfinitePlace.mk σ)).trans ((hC _ ⟨subset_closure
    ⟨fundamentalCone.smul_mem_of_mem hu (Real.exp_pos (-h)).ne', hz.le⟩, hz⟩).trans
    (le_max_left C 1))
  have hy := fundamentalCone.normAtPlace_pos_of_mem hu (.mk σ)
  rw [normAtPlace_smul, abs_of_pos (Real.exp_pos _), Real.log_mul (Real.exp_pos _).ne' hy.ne',
    Real.log_exp, Real.norm_eq_abs, abs_le] at hlog
  rw [normAtPlace_apply, InfinitePlace.apply] at hy hlog
  rw [← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
  constructor <;> linarith

-- every element of K is within a bounded distance of an algebraic integer
private lemma approx_int :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : K, ∃ t : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ (z - t)‖ ≤ D := by
  classical
  refine ⟨∑ i, ‖latticeBasis K i‖, by positivity, fun z => ?_⟩
  obtain ⟨t, (ht : mixedEmbedding K t = _)⟩ := (mem_span_latticeBasis K).mp
    (ZSpan.floor (latticeBasis K) (mixedEmbedding K z)).2
  refine ⟨t, fun σ => ?_⟩
  refine le_trans ?_ (ZSpan.norm_fract_le (K := ℝ) (latticeBasis K) (mixedEmbedding K z))
  rw [ZSpan.fract_apply, ← ht, ← map_sub, norm_eq_sup'_normAtPlace]
  exact Finset.le_sup'_of_le _ (Finset.mem_univ (InfinitePlace.mk σ))
    (by rw [normAtPlace_apply, InfinitePlace.apply])

private lemma exists_red (v : HeightOneSpectrum (𝓞 K))
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hp : v.asIdeal.absNorm.Prime) (j : ℕ) :
    ∃ f : 𝓞 K →+* ZMod (v.asIdeal.absNorm ^ j), RingHom.ker f = v.asIdeal ^ j := by
  let w := v.under ℤ
  have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  let q := v.asIdeal.absNorm
  have hw : w.asIdeal = Ideal.span {(q : ℤ)} := (Ideal.span_singleton_absNorm hp).symm
  let I := v.asIdeal ^ j
  have : CharP (𝓞 K ⧸ I) (q ^ j) := by
    refine ⟨fun n => ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ (𝓞 K)), ← v.intValuation_le_pow_iff_mem,
      ← intValuation_liesOver w v, Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot,
      he, pow_one, w.intValuation_le_pow_iff_mem, hw, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_cast
  have hc : Nat.card (𝓞 K ⧸ I) = q ^ j := map_pow Ideal.absNorm _ j
  have : Finite (𝓞 K ⧸ I) := (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp.pos j)).2
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  rw [Nat.card_eq_fintype_card] at hc
  let e := (ZMod.ringEquiv _ hc).symm
  exact ⟨e.toRingHom.comp (Ideal.Quotient.mk I),
    (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker⟩

theorem hasDigitPrimes_of (hPP : HasPrincipalPrimes) : HasDigitPrimes := by
  intro K _ _ n
  obtain ⟨B, hB0, hB⟩ := balanced K
  obtain ⟨D, hD0, hD⟩ := approx_int K
  obtain ⟨v, ⟨x, hx⟩, he, hp, hn⟩ := hPP K n
  change v.asIdeal = Ideal.span {x} at hx
  let q := v.asIdeal.absNorm
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact v.ne_bot (by simp [hx])
  have ext (σ : 𝓞 K →+* ℂ) : ∃ τ : K →+* ℂ, ∀ a : 𝓞 K, τ a = σ a := by
    have inj : Function.Injective σ := by
      let := σ.toAlgebra
      exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
        (FaithfulSMul.algebraMap_injective ℤ ℂ)
    exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩
  have gen (j : ℕ) : ∃ u : (𝓞 K)ˣ, (j = 0 → u = 1) ∧ ∀ σ : K →+* ℂ,
      Real.exp (j * digitCost K q - B) ≤ ‖σ (u * x ^ j : 𝓞 K)‖ ∧
      ‖σ (u * x ^ j : 𝓞 K)‖ ≤ Real.exp (j * digitCost K q + B) := by
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨1, by simp [hB0.le]⟩
    obtain ⟨u, hu⟩ := hB (x ^ j) (j * digitCost K q) (by
      rw [← Ideal.span_singleton_pow, ← hx, map_pow, Nat.cast_pow, mul_left_comm, digitCost,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
        Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)])
    exact ⟨u, fun h => (hj h).elim, hu⟩
  choose u hu hbal using gen
  choose red hred using exists_red K v he hp
  have hspan (j) : Ideal.span {(u j : 𝓞 K) * x ^ j} = v.asIdeal ^ j := by
    rw [Ideal.span_singleton_mul_left_unit (u j).isUnit, ← Ideal.span_singleton_pow, hx]
  have hb (j : ℕ) (σ : 𝓞 K →+* ℂ) :
      Real.exp (j * digitCost K q - B) ≤ ‖σ (u j * x ^ j)‖ ∧
      ‖σ (u j * x ^ j)‖ ≤ Real.exp (j * digitCost K q + B) := by
    obtain ⟨τ, hτ⟩ := ext σ
    rw [← hτ]
    exact hbal j τ
  have rep (j) (z : ZMod (q ^ j)) :
      ∃ y, red j y = z ∧ WidthLE y (j * digitCost K q + (B + D)) := by
    obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (red j) z
    let b : 𝓞 K := u j * x ^ j
    have hb0 : (b : K) ≠ 0 := by simpa [b] using fun h => (hx0 h).elim
    obtain ⟨t, ht⟩ := hD (a / b : K)
    refine ⟨a - b * t, ?_, fun σ => ?_⟩
    · have : red j b = 0 := by
        rw [← RingHom.mem_ker, hred, ← hspan]
        exact Ideal.mem_span_singleton_self b
      rw [map_sub, map_mul, this, zero_mul, sub_zero]
    obtain ⟨τ, hτ⟩ := ext σ
    have e : ((a - b * t : 𝓞 K) : K) = (b : K) * (a / b - t) := by
      rw [mul_sub, mul_div_cancel₀ _ hb0]
      rfl
    rw [← hτ, e, map_mul, norm_mul, hτ, ← add_assoc, Real.exp_add]
    exact mul_le_mul (hb j σ).2 ((ht τ).trans (by linarith [Real.add_one_le_exp D]))
      (norm_nonneg _) (Real.exp_pos _).le
  choose rep hrep hwrep using rep
  exact ⟨⟨q, hp, v, fun j => u j * x ^ j, by simp [hu 0 rfl], hspan, red, hred, rep, hrep, B + D,
    by positivity, hwrep, fun j σ => (hb j σ).2.trans (by gcongr; linarith),
    fun j σ => (hb j σ).1.trans' (by gcongr; linarith)⟩, hn⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R1_H1_R2_H2_R1.H2 :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes_of
