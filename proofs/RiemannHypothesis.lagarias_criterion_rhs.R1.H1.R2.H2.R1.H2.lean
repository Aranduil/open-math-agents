import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R2_H2_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K]

private lemma embed (σ : 𝓞 K →+* ℂ) : ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  let := σ.toAlgebra
  have inj : Function.Injective σ := Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
    (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩

private lemma balanced : ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (h : ℝ),
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = Real.exp (Module.finrank ℚ K * h) →
      ∃ y, Ideal.span {y} = Ideal.span {x} ∧ ∀ σ : 𝓞 K →+* ℂ,
        Real.exp (h - C) ≤ ‖σ y‖ ∧ ‖σ y‖ ≤ Real.exp (h + C) := by
  classical
  obtain ⟨r, hr⟩ := (fundamentalCone.isBounded_normLeOne K).subset_closedBall 0
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : mixedSpace K) r).inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K)
      (continuous_const (y := 1)))).exists_bound_of_continuousOn
    (f := fun x v => Real.log (normAtPlace v x))
    (continuousOn_pi.mpr fun v => (continuous_normAtPlace v).continuousOn.log fun x hx =>
      mixedEmbedding.norm_ne_zero_iff.mp (hx.2.trans_ne one_ne_zero) v)
  refine ⟨max C 1, by positivity, fun x h hnorm => ?_⟩
  have hnx : mixedEmbedding.norm (mixedEmbedding K x) = Real.exp (Module.finrank ℚ K * h) := by
    simp [← hnorm, Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Algebra.coe_norm_int]
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
    (show mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 by rw [hnx]; positivity)
  have e : u • mixedEmbedding K x = mixedEmbedding K (u * x : 𝓞 K) :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  refine ⟨u * x, Ideal.span_singleton_mul_left_unit u.isUnit x, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := embed σ
  have hz := fundamentalCone.smul_mem_of_mem hu (Real.exp_pos (-h)).ne'
  have hnz : mixedEmbedding.norm (Real.exp (-h) • u • mixedEmbedding K x) = 1 := by
    simp [mixedEmbedding.norm_smul, hnx, ← Real.exp_nat_mul, ← Real.exp_add]
  have hlog := (norm_le_pi_norm _ (.mk σ')).trans ((hC _ ⟨hr (fundamentalCone.mem_normLeOne.mpr
    ⟨hz, hnz.le⟩), hnz⟩).trans (le_max_left C 1))
  have hy := fundamentalCone.normAtPlace_pos_of_mem hu (.mk σ')
  rw [e, normAtPlace_apply] at hy
  rw [e, Real.norm_eq_abs, normAtPlace_smul, abs_of_pos (Real.exp_pos _), normAtPlace_apply,
    Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, abs_le] at hlog
  rw [← hσ']
  change _ ≤ InfinitePlace.mk σ' _ ∧ InfinitePlace.mk σ' _ ≤ _
  rw [← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
  constructor <;> linarith

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R2_H2_R1.H2 :=
  fun hPP K _ _ n => by
  obtain ⟨B, hBpos, hB⟩ := balanced (K := K)
  obtain ⟨v, hprin, he, hp, hn⟩ := hPP K n
  let q := v.asIdeal.absNorm
  obtain ⟨g, hg⟩ : ∃ g, v.asIdeal = Ideal.span {g} := hprin.principal
  let w := v.under ℤ
  have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have hw : w.asIdeal = Ideal.span {(q : ℤ)} := (Ideal.span_singleton_absNorm hp).symm
  have red (j : ℕ) : ∃ f : 𝓞 K →+* ZMod (q ^ j), RingHom.ker f = v.asIdeal ^ j := by
    have : CharP (𝓞 K ⧸ v.asIdeal ^ j) (q ^ j) := ⟨fun n => by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
        ← map_natCast (algebraMap ℤ (𝓞 K)), ← v.intValuation_le_pow_iff_mem,
        ← intValuation_liesOver w v, Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot,
        he, pow_one, w.intValuation_le_pow_iff_mem, hw, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      norm_cast⟩
    have hc : Nat.card (𝓞 K ⧸ v.asIdeal ^ j) = q ^ j := map_pow Ideal.absNorm _ j
    have : Finite (𝓞 K ⧸ v.asIdeal ^ j) := (Nat.card_pos_iff.mp (hc.symm ▸ pow_pos hp.pos j)).2
    let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal ^ j)
    rw [Nat.card_eq_fintype_card] at hc
    let e := (ZMod.ringEquiv _ hc).symm
    exact ⟨e.toRingHom.comp (Ideal.Quotient.mk _),
      (RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker⟩
  choose red hred using red
  have generators (j : ℕ) : ∃ y, (j = 0 → y = 1) ∧ Ideal.span {y} = v.asIdeal ^ j ∧
      ∀ σ : 𝓞 K →+* ℂ, Real.exp (j * digitCost K q - B) ≤ ‖σ y‖ ∧
        ‖σ y‖ ≤ Real.exp (j * digitCost K q + B) := by
    by_cases hz : j = 0
    · exact ⟨1, by simp [hz, hBpos.le]⟩
    rw [hg, Ideal.span_singleton_pow]
    obtain ⟨y, hy⟩ := hB (g ^ j) (j * digitCost K q) (by
      rw [← Ideal.span_singleton_pow, ← hg, map_pow, Nat.cast_pow, mul_left_comm, digitCost,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
        Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)])
    exact ⟨y, fun h => absurd h hz, hy⟩
  choose β h0 hspan hbal using generators
  have hb (j) : (β j : K) ≠ 0 := by
    rw [Ne, RingOfIntegers.coe_eq_zero_iff, ← Ideal.span_singleton_eq_bot, hspan]
    exact pow_ne_zero _ v.ne_bot
  have hfb (j) : red j (β j) = 0 := by
    rw [← RingHom.mem_ker, hred, ← hspan, Ideal.mem_span_singleton]
  let b := integralBasis K
  let M := ∑ i, ‖canonicalEmbedding K (b i)‖
  have hM : 0 ≤ M := by positivity
  have reps (j : ℕ) (x : ZMod (q ^ j)) : ∃ y, red j y = x ∧
      WidthLE y (j * digitCost K q + (B + M)) := by
    obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (red j) x
    let a : K := x / β j
    let t : 𝓞 K := ∑ i, round (b.repr a i) • RingOfIntegers.basis K i
    refine ⟨x - β j * t, by rw [map_sub, map_mul, hfb, zero_mul, sub_zero], fun σ => ?_⟩
    obtain ⟨σ', hσ'⟩ := embed σ
    rw [← hσ', show ((x - β j * t : 𝓞 K) : K) =
        β j * ∑ i, (b.repr a i - round (b.repr a i) : ℚ) • b i by
      simp [sub_smul, b, t, ← integralBasis_apply, Int.cast_smul_eq_zsmul, mul_sub, a,
        mul_div_cancel₀ _ (hb j)], map_mul, norm_mul, ← add_assoc, Real.exp_add, map_sum]
    refine mul_le_mul (by rw [hσ']; exact (hbal j σ).2) ((norm_sum_le_of_le _ fun i _ => ?_).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp M))) (norm_nonneg _)
      (Real.exp_pos _).le
    rw [Rat.smul_def, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      (norm_le_pi_norm (canonicalEmbedding K (b i)) σ')
    exact_mod_cast (abs_sub_round (b.repr a i)).trans (by norm_num)
  choose rep hrep hwrep using reps
  have hle : B ≤ B + M := le_add_of_nonneg_right hM
  exact ⟨{
    q := q
    prime_q := hp
    p := v
    β := β
    β_zero := h0 0 rfl
    span_β := hspan
    red := red
    ker_red := hred
    rep := rep
    red_rep := hrep
    C := B + M
    C_pos := hBpos.trans_le hle
    width_rep' := hwrep
    width_β' := fun j σ => (hbal j σ).2.trans (by gcongr)
    β_lower' := fun j σ => le_trans (by gcongr) (hbal j σ).1
  }, hn⟩

end
