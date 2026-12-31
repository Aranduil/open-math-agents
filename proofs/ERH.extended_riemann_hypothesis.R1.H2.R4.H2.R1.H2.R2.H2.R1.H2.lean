import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R4_H2_R1_H2_R2_H2_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

section
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

/-- Every complex embedding of the ring of integers extends to the number field. -/
private lemma exists_embedding {K : Type} [Field K] [NumberField K] (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩

/-- A principal ideal has a generator whose embeddings all have nearly the same size. -/
private lemma balanced (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (h : ℝ),
      (Ideal.absNorm (Ideal.span {x}) : ℝ) = Real.exp (Module.finrank ℚ K * h) →
        ∃ y, Ideal.span {y} = Ideal.span {x} ∧ ∀ σ : 𝓞 K →+* ℂ,
          Real.exp (h - C) ≤ ‖σ y‖ ∧ ‖σ y‖ ≤ Real.exp (h + C) := by
  classical
  obtain ⟨C, hC⟩ := ((fundamentalCone.isBounded_normLeOne K).isCompact_closure.inter_right
      (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)).exists_bound_of_continuousOn
    (f := fun z v => Real.log (normAtPlace v z)) <| continuousOn_pi.mpr fun w =>
      (continuous_normAtPlace w).continuousOn.log fun z hz =>
        mixedEmbedding.norm_ne_zero_iff.mp (by rw [hz.2]; exact one_ne_zero) w
  refine ⟨max C 1, by positivity, fun x h hnorm => ?_⟩
  have hnx : mixedEmbedding.norm (mixedEmbedding K x) = Real.exp (Module.finrank ℚ K * h) := by
    rw [← hnorm, mixedEmbedding.norm_eq_norm, ← Algebra.coe_norm_int,
      Ideal.absNorm_span_singleton, Nat.cast_natAbs]
    norm_cast
  obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem
    (show mixedEmbedding.norm (mixedEmbedding K x) ≠ 0 by rw [hnx]; positivity)
  let y : 𝓞 K := u * x
  refine ⟨y, Ideal.span_singleton_mul_left_unit u.isUnit x, fun σ => ?_⟩
  have e : u • mixedEmbedding K x = mixedEmbedding K y :=
    unit_smul_eq_iff_mul_eq.mpr rfl
  rw [e] at hu
  let z := Real.exp (-h) • mixedEmbedding K y
  have hz : z ∈ fundamentalCone K :=
    fundamentalCone.smul_mem_of_mem hu (Real.exp_pos _).ne'
  have hnz : mixedEmbedding.norm z = 1 := by
    rw [mixedEmbedding.norm_smul, ← e, norm_unit_smul, hnx, abs_of_pos (Real.exp_pos _),
      ← Real.exp_nat_mul, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero]
  obtain ⟨σ', hσ'⟩ := exists_embedding σ
  rw [← hσ' y]
  let v := InfinitePlace.mk σ'
  change _ ≤ v y ∧ v y ≤ _
  have hy := fundamentalCone.normAtPlace_pos_of_mem hu v
  rw [normAtPlace_apply] at hy
  have hlog := (norm_le_pi_norm (fun w => Real.log (normAtPlace w z)) v).trans
    ((hC z ⟨subset_closure ⟨hz, hnz.le⟩, hnz⟩).trans (le_max_left C 1))
  rw [normAtPlace_smul, abs_of_pos (Real.exp_pos _), normAtPlace_apply,
    Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp, Real.norm_eq_abs, abs_le] at hlog
  rw [← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
  constructor <;> linarith

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R4_H2_R1_H2_R2_H2_R1.H2 :=
  fun hPP K _ _ n => by
  classical
  obtain ⟨B, hB0, hB⟩ := balanced K
  obtain ⟨v, ⟨x, hx⟩, he, hp, hn⟩ := hPP K n
  change v.asIdeal = Ideal.span {x} at hx
  let q := v.asIdeal.absNorm
  let w := v.under ℤ
  have : v.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have hw : w.asIdeal = Ideal.span {(q : ℤ)} := (Ideal.span_singleton_absNorm hp).symm
  have (j : ℕ) : CharP (𝓞 K ⧸ v.asIdeal ^ j) (q ^ j) := ⟨fun m => by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ (𝓞 K)), ← v.intValuation_le_pow_iff_mem,
      ← intValuation_liesOver w v, Ideal.ramificationIdx'_eq_ramificationIdx _ _ w.ne_bot,
      he, pow_one, w.intValuation_le_pow_iff_mem, hw, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_cast⟩
  have (j : ℕ) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero j v.ne_bot)
  have (j : ℕ) := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal ^ j)
  have e (j : ℕ) : ZMod (q ^ j) ≃+* 𝓞 K ⧸ v.asIdeal ^ j := ZMod.ringEquiv _ <| by
    rw [← Nat.card_eq_fintype_card]; exact map_pow Ideal.absNorm _ j
  let red j : 𝓞 K →+* ZMod (q ^ j) := (e j).symm.toRingHom.comp (Ideal.Quotient.mk _)
  have hred j : RingHom.ker (red j) = v.asIdeal ^ j :=
    (RingHom.ker_comp_of_injective _ (e j).symm.injective).trans Ideal.mk_ker
  have gen (j : ℕ) : ∃ y, (j = 0 → y = 1) ∧ Ideal.span {y} = v.asIdeal ^ j ∧ ∀ σ : 𝓞 K →+* ℂ,
      Real.exp (j * digitCost K q - B) ≤ ‖σ y‖ ∧ ‖σ y‖ ≤ Real.exp (j * digitCost K q + B) := by
    rcases eq_or_ne j 0 with rfl | hz
    · exact ⟨1, by simp [hB0.le]⟩
    simp only [hz, false_implies, true_and, hx, Ideal.span_singleton_pow]
    apply hB
    rw [← Ideal.span_singleton_pow, ← hx, map_pow, Nat.cast_pow, mul_left_comm, digitCost,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
      Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)]
  choose β h0 hspan hbal using gen
  have rep j (a : ZMod (q ^ j)) : ∃ y, red j y = a ∧
      WidthLE y (j * digitCost K q + B + ∑ i, ‖latticeBasis K i‖) := by
    obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective (red j) a
    have hfb : red j (β j) = 0 := by rw [← RingHom.mem_ker, hred, ← hspan, Ideal.mem_span_singleton]
    have hb : β j ≠ 0 := by
      rw [Ne, ← Ideal.span_singleton_eq_bot, hspan]; exact pow_ne_zero _ v.ne_bot
    obtain ⟨t, ht⟩ := (mem_span_latticeBasis K).mp
      (ZSpan.floor (latticeBasis K) (mixedEmbedding K (b / β j))).2
    refine ⟨b - β j * t, by simp [hfb], fun σ => ?_⟩
    obtain ⟨σ', hσ'⟩ := exists_embedding σ
    have e : ((b - β j * t : 𝓞 K) : K) = β j * (b / β j - t) := by
      rw [mul_sub, mul_div_cancel₀ _ (by simpa using hb)]; rfl
    have h := ZSpan.norm_fract_le (latticeBasis K) (mixedEmbedding K (b / β j))
    rw [ZSpan.fract_apply, ← show mixedEmbedding K t = _ from ht, ← map_sub] at h
    rw [← hσ', e, map_mul, norm_mul, Real.exp_add]
    refine mul_le_mul (by rw [hσ']; exact (hbal j σ).2) (le_trans ?_ (h.trans
      (by linarith [Real.add_one_le_exp (∑ i, ‖latticeBasis K i‖)]))) (norm_nonneg _) (Real.exp_pos _).le
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (InfinitePlace.mk σ'))
      (normAtPlace_apply (InfinitePlace.mk σ') _).ge
  choose rep hrep hwrep using rep
  have hM : 0 ≤ ∑ i, ‖latticeBasis K i‖ := by positivity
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
    C := B + ∑ i, ‖latticeBasis K i‖
    C_pos := by positivity
    width_rep' j a := by rw [← add_assoc]; exact hwrep j a
    width_β' j σ := (hbal j σ).2.trans (by gcongr; linarith)
    β_lower' j σ := le_trans (by gcongr; linarith) (hbal j σ).1
  }, hn⟩

end
