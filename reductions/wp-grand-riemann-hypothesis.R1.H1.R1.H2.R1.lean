import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R1

/-
Sound reduction for `wp-grand-riemann-hypothesis.R1.H1.R1.H2` (`2 < [K : ℚ]`, GL(1) Grand
Riemann Hypothesis).

Unconditionally constructs the reciprocal Dirichlet series `LSeries a z = L^S(z, φ)⁻¹` for
every unitary GL(1) automorphic eigenform `φ` over every number field `K` (via square-free
ideal Möbius coefficients `μ_K(I) · ∏_{v ∣ I} c_v(1)`), proves its Euler product inverse
identity `L^S(z, φ) · LSeries a z = 1` on `Re(z) > 1` and its `O(n²)` absolute summatory
bound, and applies Mellin-transform analytic continuation (adapting the Mellin interpolant
method of @kumagi from `wp-grand-riemann-hypothesis.R1.H2.R1`) to reduce GL(1) Grand RH for
`2 < [K : ℚ]` completely to square-root cancellation of the reciprocal Dirichlet coefficients
for totally real number fields (`H1`) and number fields with a complex place (`H2`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R1_H2_R1

open NumberField IsDedekindDomain Classical OMA.S_wp_grand_riemann_hypothesis
open Finset Filter MeasureTheory Topology Complex Asymptotics

section Helpers

-- ### Part 1: Prime-Norm Summability & Square-Free Reciprocal Euler Product

private noncomputable def heightOneToRatPrime (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) : Nat.Primes :=
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  have hpZ_prime : pZ.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ (𝓞 E))
  have hpZ_ne : pZ ≠ ⊥ := by
    intro h0
    have hmem : (Ideal.absNorm 𝔮.asIdeal : ℤ) ∈ pZ := by
      rw [Ideal.mem_comap]
      simpa using Ideal.absNorm_mem 𝔮.asIdeal
    rw [h0, Ideal.mem_bot] at hmem
    have hne : Ideal.absNorm 𝔮.asIdeal ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff (I := 𝔮.asIdeal)).not.mpr 𝔮.ne_bot
    exact hne (Int.natCast_eq_zero.mp hmem)
  let g : ℤ := Submodule.IsPrincipal.generator pZ
  have hg_prime : Prime g := by
    have hspan : Ideal.span {g} = pZ := Ideal.span_singleton_generator pZ
    rw [← Ideal.span_singleton_prime (by
      intro hg0
      apply hpZ_ne
      rw [← hspan, hg0, Ideal.span_singleton_zero])]
    rwa [hspan]
  let p : ℕ := Int.natAbs g
  have hp_prime : Nat.Prime p := Int.prime_iff_natAbs_prime.mp hg_prime
  ⟨p, hp_prime⟩

private lemma heightOneToRatPrime_comap (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) :
    𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((heightOneToRatPrime E 𝔮).val : ℤ)} := by
  let pZ : Ideal ℤ := 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
  change pZ = Ideal.span {(Int.natAbs (Submodule.IsPrincipal.generator pZ) : ℤ)}
  conv_lhs => rw [← Ideal.span_singleton_generator pZ]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs _)

private lemma absNorm_prime_ge_two (E : Type) [Field E] [NumberField E]
    (𝔮 : HeightOneSpectrum (𝓞 E)) : 2 ≤ Ideal.absNorm 𝔮.asIdeal := by
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  have : Finite (𝓞 E ⧸ 𝔮.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔮.ne_bot
  have : Nontrivial (𝓞 E ⧸ 𝔮.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr 𝔮.isPrime.ne_top
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card (α := 𝓞 E ⧸ 𝔮.asIdeal)

private lemma summable_absNorm_rpow (E : Type) [Field E] [NumberField E] (r : ℝ) (hr : 1 < r) :
    Summable (fun 𝔮 : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)) := by
  have hZ : Summable (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) := Real.summable_nat_rpow_inv.mpr hr
  have hZ' : Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-r)) := by
    have h1 : Summable (fun p : Nat.Primes => ((p.val : ℝ) ^ r)⁻¹) :=
      hZ.comp_injective Subtype.val_injective
    exact h1.congr fun p => (Real.rpow_neg (Nat.cast_nonneg p.val) r).symm
  let toPrime : HeightOneSpectrum (𝓞 E) → Nat.Primes := heightOneToRatPrime E
  have hcomap_span : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E)) = Ideal.span {((toPrime 𝔮).val : ℤ)} :=
    heightOneToRatPrime_comap E
  have habs_ge_p : ∀ 𝔮 : HeightOneSpectrum (𝓞 E),
      (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) ≤ ((toPrime 𝔮).val : ℝ) ^ (-r) := by
    intro 𝔮
    have : 𝔮.asIdeal.LiesOver (Ideal.span {((toPrime 𝔮).val : ℤ)}) := ⟨(hcomap_span 𝔮).symm⟩
    have : (Ideal.span {((toPrime 𝔮).val : ℤ)} : Ideal ℤ).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp (toPrime 𝔮).prop).irreducible
    have hpow : Ideal.absNorm 𝔮.asIdeal = (toPrime 𝔮).val ^ (𝔮.asIdeal.inertiaDeg ℤ) := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg' 𝔮.asIdeal (toPrime 𝔮).prop,
        Ideal.inertiaDeg'_eq_inertiaDeg]
    have hpos : 0 < 𝔮.asIdeal.inertiaDeg ℤ := 𝔮.asIdeal.inertiaDeg_pos ℤ
    have hle : (toPrime 𝔮).val ≤ Ideal.absNorm 𝔮.asIdeal := by
      rw [hpow]
      exact Nat.le_self_pow hpos.ne' (toPrime 𝔮).val
    have hp_pos : (0 : ℝ) < ((toPrime 𝔮).val : ℝ) := by exact_mod_cast (toPrime 𝔮).prop.pos
    have hN_pos : (0 : ℝ) < (Ideal.absNorm 𝔮.asIdeal : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (toPrime 𝔮).prop.pos hle
    rw [Real.rpow_neg hp_pos.le, Real.rpow_neg hN_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _)
      (Real.rpow_le_rpow hp_pos.le (by exact_mod_cast hle) (by linarith))
  refine summable_of_sum_le (fun 𝔮 => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r)) fun t => ?_
  let ps : Finset Nat.Primes := t.image toPrime
  calc ∑ 𝔮 ∈ t, (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
      = ∑ p ∈ ps, ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem _ h) _).symm
    _ ≤ ∑ p ∈ ps, ((Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hcard : (t.filter (fun 𝔮 => toPrime 𝔮 = p)).card ≤ Module.finrank ℚ E := by
          let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
          have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
            (Nat.prime_iff_prime_int.mp p.prop).irreducible
          have hpZ_ne : pZ ≠ ⊥ := by
            intro h0
            have : (p.val : ℤ) ∈ (⊥ : Ideal ℤ) := h0 ▸ Ideal.subset_span (Set.mem_singleton _)
            exact p.prop.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp this))
          have hle_fin : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card ≤ Module.finrank ℚ E := by
            have : Fintype (pZ.primesOver (𝓞 E)) := Set.Finite.fintype (by
              have hset : pZ.primesOver (𝓞 E) = (IsDedekindDomain.primesOverFinset pZ (𝓞 E) : Set (Ideal (𝓞 E))) := by
                ext P; exact (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).symm
              rw [hset]; exact Finset.finite_toSet _)
            have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 E) (p := pZ)
            have hrank : Module.finrank ℤ (𝓞 E) = Module.finrank ℚ E := NumberField.RingOfIntegers.rank E
            rw [hrank] at hsum
            have hcard_eq : (IsDedekindDomain.primesOverFinset pZ (𝓞 E)).card =
                Fintype.card (pZ.primesOver (𝓞 E)) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr (Equiv.subtypeEquivRight fun P => ?_)
              exact IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)
            rw [hcard_eq, ← hsum, ← Finset.card_univ, Finset.card_eq_sum_ones]
            refine Finset.sum_le_sum fun P _ => ?_
            have : P.1.IsPrime := P.2.1
            have : P.1.LiesOver pZ := P.2.2
            exact Nat.mul_pos (P.1.ramificationIdx_pos ℤ) (P.1.inertiaDeg_pos ℤ)
          refine le_trans ?_ hle_fin
          refine Finset.card_le_card_of_injOn HeightOneSpectrum.asIdeal (fun 𝔮 h𝔮 => ?_)
            (fun _ _ _ _ h => HeightOneSpectrum.ext h)
          rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)]
          refine ⟨𝔮.isPrime, ⟨?_⟩⟩
          have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
          change Ideal.span {(p.val : ℤ)} = 𝔮.asIdeal.comap (algebraMap ℤ (𝓞 E))
          rw [← htp]
          exact (hcomap_span 𝔮).symm
        calc ∑ 𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r)
            ≤ ∑ _𝔮 ∈ t.filter (fun 𝔮 => toPrime 𝔮 = p), (p.val : ℝ) ^ (-r) :=
              Finset.sum_le_sum fun 𝔮 h𝔮 => by
                have htp : toPrime 𝔮 = p := (Finset.mem_filter.mp h𝔮).2
                simpa [htp] using habs_ge_p 𝔮
          _ = ((t.filter (fun 𝔮 => toPrime 𝔮 = p)).card : ℝ) * (p.val : ℝ) ^ (-r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Module.finrank ℚ E : ℝ) * (p.val : ℝ) ^ (-r) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (Module.finrank ℚ E : ℝ) * ∑ p ∈ ps, (p.val : ℝ) ^ (-r) := by rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ E : ℝ) * ∑' p : Nat.Primes, (p.val : ℝ) ^ (-r) :=
        mul_le_mul_of_nonneg_left (hZ'.sum_le_tsum ps fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Nat.cast_nonneg _)

private noncomputable def finsuppAbsNorm (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ℕ :=
  ∏ p ∈ f.support, (Ideal.absNorm p.asIdeal) ^ (f p)

private noncomputable def finsuppCoeff (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ℂ :=
  ∏ p ∈ f.support, (b p) ^ (f p)

private noncomputable def muCoeff (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ℂ :=
  if ∀ p ∈ f.support, f p = 1 then ∏ p ∈ f.support, (-b p) else 0

private lemma finsuppAbsNorm_pos (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : 0 < finsuppAbsNorm E f := by
  unfold finsuppAbsNorm
  refine Finset.prod_pos fun p _ => pow_pos ?_ _
  exact lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two E p)

private lemma finsuppAbsNorm_zero (E : Type) [Field E] [NumberField E] :
    finsuppAbsNorm E 0 = 1 := by
  simp [finsuppAbsNorm]

private lemma finsuppCoeff_zero (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) : finsuppCoeff E b 0 = 1 := by
  simp [finsuppCoeff]

private lemma muCoeff_zero (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) : muCoeff E b 0 = 1 := by
  simp [muCoeff]

private lemma norm_finsuppCoeff_le_one (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) (hb : ∀ p, ‖b p‖ ≤ 1)
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ‖finsuppCoeff E b f‖ ≤ 1 := by
  unfold finsuppCoeff
  rw [norm_prod]
  refine Finset.prod_le_one (fun p _ => norm_nonneg _) fun p _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hb p)

private lemma norm_muCoeff_le_one (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) (hb : ∀ p, ‖b p‖ ≤ 1)
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ‖muCoeff E b f‖ ≤ 1 := by
  unfold muCoeff
  split_ifs
  · rw [norm_prod]
    refine Finset.prod_le_one (fun p _ => norm_nonneg _) fun p _ => ?_
    rw [norm_neg]
    exact hb p
  · simp

private lemma finsuppAbsNorm_single_add (E : Type) [Field E] [NumberField E]
    (p : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (hpS : p ∉ S)
    (k : ℕ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) (hf : f.support ⊆ S) :
    finsuppAbsNorm E (Finsupp.single p k + f) =
      (Ideal.absNorm p.asIdeal) ^ k * finsuppAbsNorm E f := by
  have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
  unfold finsuppAbsNorm
  have hdisj : Disjoint (Finsupp.single p k).support f.support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
    subst this; exact hpS (hf hx2)
  rw [Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
  congr 1
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [Finsupp.support_single, hk, hfp]
  · refine Finset.prod_congr rfl fun x hx => ?_
    have hxp : x ≠ p := fun h => hpS (h ▸ hf hx)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxp, zero_add]

private lemma finsuppCoeff_single_add (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ)
    (p : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (hpS : p ∉ S)
    (k : ℕ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) (hf : f.support ⊆ S) :
    finsuppCoeff E b (Finsupp.single p k + f) = (b p) ^ k * finsuppCoeff E b f := by
  have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
  unfold finsuppCoeff
  have hdisj : Disjoint (Finsupp.single p k).support f.support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
    subst this; exact hpS (hf hx2)
  rw [Finsupp.support_add_eq hdisj, Finset.prod_union hdisj]
  congr 1
  · by_cases hk : k = 0
    · subst hk; simp
    · simp [Finsupp.support_single, hk, hfp]
  · refine Finset.prod_congr rfl fun x hx => ?_
    have hxp : x ≠ p := fun h => hpS (h ▸ hf hx)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxp, zero_add]

private lemma muCoeff_single_add (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ)
    (p : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (hpS : p ∉ S)
    (k : ℕ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) (hf : f.support ⊆ S) :
    muCoeff E b (Finsupp.single p k + f) =
      (if k = 0 then 1 else if k = 1 then -b p else 0) * muCoeff E b f := by
  have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
  have hdisj : Disjoint (Finsupp.single p k).support f.support := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
    subst this; exact hpS (hf hx2)
  by_cases hk0 : k = 0
  · subst hk0; simp [Finsupp.single_zero]
  · by_cases hk1 : k = 1
    · subst hk1
      rw [if_neg hk0, if_pos rfl]
      unfold muCoeff
      have hsupp : (Finsupp.single p 1 + f).support = insert p f.support := by
        rw [Finsupp.support_add_eq hdisj, Finsupp.support_single (hb := one_ne_zero), Finset.singleton_union]
      have hiff : (∀ q ∈ (Finsupp.single p 1 + f).support,
            (Finsupp.single p 1 + f : HeightOneSpectrum (𝓞 E) →₀ ℕ) q = 1) ↔
          (∀ q ∈ f.support, f q = 1) := by
        rw [hsupp]
        constructor
        · intro h q hq
          have hqp : q ≠ p := fun heq => hpS (heq ▸ hf hq)
          have := h q (Finset.mem_insert_of_mem hq)
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hqp, zero_add] at this
        · intro h q hq
          rcases Finset.mem_insert.mp hq with rfl | hqf
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, hfp, add_zero]
          · have hqp : q ≠ p := fun heq => hpS (heq ▸ hf hqf)
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hqp, zero_add]
            exact h q hqf
      by_cases hsf : ∀ q ∈ f.support, f q = 1
      · rw [if_pos (hiff.mpr hsf), if_pos hsf, hsupp,
          Finset.prod_insert (fun hp_in => hpS (hf hp_in))]
      · rw [if_neg (mt hiff.mp hsf), if_neg hsf, mul_zero]
    · rw [if_neg hk0, if_neg hk1, zero_mul]
      unfold muCoeff
      rw [if_neg]
      intro hall
      have hp_mem : p ∈ (Finsupp.single p k + f).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same, hfp, add_zero]
        exact hk0
      have h1 := hall p hp_mem
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hfp, add_zero] at h1
      exact hk1 h1

private noncomputable def finsuppInsertEquiv {α : Type*} [DecidableEq α]
    (p : α) (S : Finset α) (hpS : p ∉ S) :
    ℕ × {f : α →₀ ℕ // f.support ⊆ S} ≃ {f : α →₀ ℕ // f.support ⊆ insert p S} where
  toFun := fun ⟨k, ⟨f, hf⟩⟩ => ⟨Finsupp.single p k + f, by
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
    · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hx1)
      subst this; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hf hx2)⟩
  invFun := fun ⟨f, hf⟩ => ⟨f p, ⟨f - Finsupp.single p (f p), by
    intro x hx
    have hxp : x ≠ p := by
      intro heq; subst heq
      rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_same, tsub_self] at hx
      exact hx rfl
    have hxf : x ∈ f.support := by
      rw [Finsupp.mem_support_iff] at hx ⊢
      rwa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hxp, tsub_zero] at hx
    exact (Finset.mem_insert.mp (hf hxf)).resolve_left hxp⟩⟩
  left_inv := fun ⟨k, ⟨f, hf⟩⟩ => by
    have hfp : f p = 0 := Finsupp.notMem_support_iff.mp (fun h => hpS (hf h))
    apply Prod.ext
    · simp [hfp]
    · apply Subtype.ext; ext x
      by_cases hxp : x = p
      · subst hxp; simp [hfp]
      · simp [Finsupp.single_eq_of_ne hxp]
  right_inv := fun ⟨f, _⟩ => by
    apply Subtype.ext; ext x
    by_cases hxp : x = p
    · subst hxp; simp
    · simp

private lemma hasSum_finset_euler_real (E : Type) [Field E] [NumberField E]
    (r : ℝ) (hr : 1 < r) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        (finsuppAbsNorm E f.1 : ℝ) ^ (-r))
      (∏ q ∈ S, (1 - (Ideal.absNorm q.asIdeal : ℝ) ^ (-r))⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext q; by_contra hne; exact Finset.notMem_empty q (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      (finsuppAbsNorm E f.1 : ℝ) ^ (-r))
    convert hu using 1
    change (1 : ℝ) = (finsuppAbsNorm E 0 : ℝ) ^ (-r)
    rw [finsuppAbsNorm_zero, Nat.cast_one, Real.one_rpow]
  | @insert q U hqU ihU =>
    rw [Finset.prod_insert hqU]
    have hq2 : (2 : ℝ) ≤ (Ideal.absNorm q.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E q
    have hqpos : (0 : ℝ) < (Ideal.absNorm q.asIdeal : ℝ) := by linarith
    have hqlt : (Ideal.absNorm q.asIdeal : ℝ) ^ (-r) < 1 := by
      calc (Ideal.absNorm q.asIdeal : ℝ) ^ (-r)
          ≤ (2 : ℝ) ^ (-r) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hq2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    set α : ℕ → ℝ := fun k => ((Ideal.absNorm q.asIdeal : ℝ) ^ (-r)) ^ k
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ U} → ℝ :=
      fun f => (finsuppAbsNorm E f.1 : ℝ) ^ (-r)
    have hqg : HasSum α (1 - (Ideal.absNorm q.asIdeal : ℝ) ^ (-r))⁻¹ :=
      hasSum_geometric_of_lt_one (Real.rpow_nonneg hqpos.le _) hqlt
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ U} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hqg.summable.norm ihU.summable.norm
    have hprod := HasSum.mul hqg ihU hmul_sum
    refine (finsuppInsertEquiv q U hqU).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E q U hqU k f hf
    change (finsuppAbsNorm E (Finsupp.single q k + f) : ℝ) ^ (-r) =
        ((Ideal.absNorm q.asIdeal : ℝ) ^ (-r)) ^ k * (finsuppAbsNorm E f : ℝ) ^ (-r)
    rw [hN_eq, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, mul_comm (k : ℝ), Real.rpow_mul hqpos.le,
      Real.rpow_natCast]

private lemma summable_finsuppAbsNorm (E : Type) [Field E] [NumberField E]
    (r : ℝ) (hr : 1 < r) :
    Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ => (finsuppAbsNorm E f : ℝ) ^ (-r)) := by
  have hsum_p := summable_absNorm_rpow E r hr
  refine summable_of_sum_le (fun f => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := Real.exp (∑' p : HeightOneSpectrum (𝓞 E), (3 / 2 : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))) fun T => ?_
  let S : Finset (HeightOneSpectrum (𝓞 E)) := T.biUnion Finsupp.support
  have hsub : ∀ f ∈ T, f.support ⊆ S := fun f hf => Finset.subset_biUnion_of_mem Finsupp.support hf
  have hre := hasSum_finset_euler_real E r hr S
  have hT_le : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-r) ≤
      ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ := by
    let T' : Finset {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} :=
      T.attach.map ⟨fun f => ⟨f.1, hsub f.1 f.2⟩,
        fun a b h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have hsum_eq : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-r) =
        ∑ f ∈ T', (finsuppAbsNorm E f.1 : ℝ) ^ (-r) := by
      rw [Finset.sum_map, ← Finset.sum_attach T]
      rfl
    rw [hsum_eq, ← hre.tsum_eq]
    exact hre.summable.sum_le_tsum T' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine le_trans hT_le ?_
  have hprod_le : ∏ p ∈ S, (1 - (Ideal.absNorm p.asIdeal : ℝ) ^ (-r))⁻¹ ≤
      Real.exp (∑ p ∈ S, (3 / 2 : ℝ) * (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
    · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
      have hlt : (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) ≤ 1 / 2 := by
        calc (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)
            ≤ (2 : ℝ) ^ (-r) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      exact inv_nonneg.mpr (by linarith)
    · have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
      set x : ℝ := (Ideal.absNorm p.asIdeal : ℝ) ^ (-r)
      have hx0 : 0 ≤ x := Real.rpow_nonneg (by linarith) _
      have hx2 : x ≤ 1 / 2 := by
        calc x = (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) := rfl
          _ ≤ (2 : ℝ) ^ (-r) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      have h1 : 1 ≤ Real.exp ((3 / 2 : ℝ) * x) * (1 - x) := by
        have hexp : 1 + (3 / 2 : ℝ) * x + ((3 / 2 : ℝ) * x) ^ 2 / 2 ≤ Real.exp ((3 / 2 : ℝ) * x) := by
          have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ (3 / 2 : ℝ) * x) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hpoly : 1 ≤ (1 + (3 / 2 : ℝ) * x + ((3 / 2 : ℝ) * x) ^ 2 / 2) * (1 - x) := by
          nlinarith
        exact le_trans hpoly (mul_le_mul_of_nonneg_right hexp (by linarith))
      exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr h1
  refine le_trans hprod_le (Real.exp_le_exp.mpr ?_)
  exact (hsum_p.mul_left (3 / 2)).sum_le_tsum S (fun _ _ => by positivity)

private lemma hasSum_finset_euler_twisted (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) (hb : ∀ p, ‖b p‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        finsuppCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
      (∏ p ∈ S, (1 - b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext p; by_contra hne; exact Finset.notMem_empty p (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      finsuppCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
    convert hu using 1
    change (1 : ℂ) = finsuppCoeff E b 0 * (finsuppAbsNorm E 0 : ℂ) ^ (-s)
    rw [finsuppCoeff_zero, finsuppAbsNorm_zero, Nat.cast_one, Complex.one_cpow, one_mul]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
    have hNpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
    have hlt1 : ‖b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, show (Ideal.absNorm p.asIdeal : ℂ) = ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
      calc ‖b p‖ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
          ≤ 1 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (hb p) (Real.rpow_nonneg hNpos.le _)
        _ = (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) := one_mul _
        _ ≤ (2 : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    set α : ℕ → ℂ := fun k => (b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} → ℂ :=
      fun f => finsuppCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)
    have hgeom : HasSum α (1 - b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt1
    have hnorm_sum_geom : Summable (fun k : ℕ => ‖α k‖) := by
      simp_rw [α, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hlt1
    have hnorm_sum_ih : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        ‖β f‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => ?_)
        (hasSum_finset_euler_real E s.re hs S).summable
      have hp : (0 : ℝ) < (finsuppAbsNorm E f.1 : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f.1
      change ‖finsuppCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤ (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)
      rw [norm_mul, show (finsuppAbsNorm E f.1 : ℂ) = ((finsuppAbsNorm E f.1 : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (norm_finsuppCoeff_le_one E b hb f.1)
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hnorm_sum_geom hnorm_sum_ih
    have hprod := HasSum.mul hgeom ih hmul_sum
    refine (finsuppInsertEquiv p S hpS).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E p S hpS k f hf
    have hC_eq := finsuppCoeff_single_add E b p S hpS k f hf
    change finsuppCoeff E b (Finsupp.single p k + f) *
          (finsuppAbsNorm E (Finsupp.single p k + f) : ℂ) ^ (-s) =
        (b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k *
          (finsuppCoeff E b f * (finsuppAbsNorm E f : ℂ) ^ (-s))
    rw [hC_eq, hN_eq, Nat.cast_mul, Nat.cast_pow, mul_pow]
    have hmul : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) * ((finsuppAbsNorm E f : ℝ) : ℂ) =
        ((Ideal.absNorm p.asIdeal : ℂ) ^ k) * (finsuppAbsNorm E f : ℂ) := by
      push_cast; rfl
    rw [← hmul, Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg _)]
    have hcp : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) ^ (-s) =
        ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k := by
      rw [← Complex.cpow_nat_mul]
      have h1 : (((Ideal.absNorm p.asIdeal : ℝ) ^ k : ℝ) : ℂ) =
          (((Ideal.absNorm p.asIdeal : ℝ) ^ (k : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_natCast]
      rw [h1, ← Complex.cpow_mul_ofReal_nonneg hNpos.le]
      push_cast; rfl
    rw [hcp]
    push_cast
    ring

private lemma hasSum_finset_euler_mobius (E : Type) [Field E] [NumberField E]
    (b : HeightOneSpectrum (𝓞 E) → ℂ) (hb : ∀ p, ‖b p‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        muCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
      (∏ p ∈ S, (1 - b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext p; by_contra hne; exact Finset.notMem_empty p (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      muCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
    convert hu using 1
    change (1 : ℂ) = muCoeff E b 0 * (finsuppAbsNorm E 0 : ℂ) ^ (-s)
    rw [muCoeff_zero, finsuppAbsNorm_zero, Nat.cast_one, Complex.one_cpow, one_mul]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hNpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two E p)
    set α : ℕ → ℂ := fun k =>
      if k = 0 then 1 else if k = 1 then -(b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) else 0
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} → ℂ :=
      fun f => muCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)
    have hα : HasSum α (1 - b p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) := by
      have hfin : HasSum α (∑ k ∈ Finset.range 2, α k) :=
        hasSum_sum_of_ne_finset_zero fun k hk => by
          rw [Finset.mem_range] at hk
          dsimp only [α]
          rw [if_neg (by omega), if_neg (by omega)]
      simpa [α, Finset.sum_range_succ, sub_eq_add_neg] using hfin
    have hnorm_sum_α : Summable (fun k : ℕ => ‖α k‖) := hα.summable.norm
    have hnorm_sum_ih : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        ‖β f‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => ?_)
        (hasSum_finset_euler_real E s.re hs S).summable
      have hp : (0 : ℝ) < (finsuppAbsNorm E f.1 : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f.1
      change ‖muCoeff E b f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤ (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)
      rw [norm_mul, show (finsuppAbsNorm E f.1 : ℂ) = ((finsuppAbsNorm E f.1 : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (norm_muCoeff_le_one E b hb f.1)
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hnorm_sum_α hnorm_sum_ih
    have hprod := HasSum.mul hα ih hmul_sum
    refine (finsuppInsertEquiv p S hpS).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E p S hpS k f hf
    have hM_eq := muCoeff_single_add E b p S hpS k f hf
    change muCoeff E b (Finsupp.single p k + f) *
          (finsuppAbsNorm E (Finsupp.single p k + f) : ℂ) ^ (-s) =
        α k * (muCoeff E b f * (finsuppAbsNorm E f : ℂ) ^ (-s))
    rw [hM_eq, hN_eq, Nat.cast_mul, Nat.cast_pow]
    by_cases hk0 : k = 0
    · subst hk0; simp [α]
    · by_cases hk1 : k = 1
      · subst hk1
        dsimp only [α]
        rw [if_neg one_ne_zero, if_pos rfl, pow_one]
        have hmul : ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) * ((finsuppAbsNorm E f : ℝ) : ℂ) =
            (Ideal.absNorm p.asIdeal : ℂ) * (finsuppAbsNorm E f : ℂ) := by
          push_cast; rfl
        rw [← hmul, Complex.mul_cpow_ofReal_nonneg hNpos.le (Nat.cast_nonneg _)]
        push_cast
        ring
      · dsimp only [α]
        rw [if_neg hk0, if_neg hk1, zero_mul, zero_mul, if_neg hk0, if_neg hk1, zero_mul]

private lemma hasProd_of_finset_euler (E : Type) [Field E] [NumberField E]
    (coeff : (HeightOneSpectrum (𝓞 E) →₀ ℕ) → ℂ) (hcoeff : ∀ f, ‖coeff f‖ ≤ 1)
    (factor : HeightOneSpectrum (𝓞 E) → ℂ)
    (s : ℂ) (hs : 1 < s.re)
    (hfin : ∀ S : Finset (HeightOneSpectrum (𝓞 E)),
      HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
          coeff f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
        (∏ p ∈ S, factor p)) :
    HasProd factor
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, coeff f * (finsuppAbsNorm E f : ℂ) ^ (-s)) := by
  have hnorm_le_f : ∀ f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
      ‖coeff f * (finsuppAbsNorm E f : ℂ) ^ (-s)‖ ≤ (finsuppAbsNorm E f : ℝ) ^ (-s.re) := by
    intro f
    have hp : (0 : ℝ) < (finsuppAbsNorm E f : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f
    rw [norm_mul, show (finsuppAbsNorm E f : ℂ) = ((finsuppAbsNorm E f : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (hcoeff f)
  have hsum_norm : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      (finsuppAbsNorm E f : ℝ) ^ (-s.re)) := summable_finsuppAbsNorm E s.re hs
  have hsum_f : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      coeff f * (finsuppAbsNorm E f : ℂ) ^ (-s)) :=
    Summable.of_norm_bounded hsum_norm hnorm_le_f
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have htail := hsum_norm.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at htail
  obtain ⟨T, hT⟩ := htail ε hε
  refine ⟨T.biUnion Finsupp.support, fun S hS => ?_⟩
  rw [dist_eq_norm, ← (hfin S).tsum_eq]
  have hsplit : ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
        coeff f * (finsuppAbsNorm E f : ℂ) ^ (-s) =
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S},
        coeff f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) +
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        coeff f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) :=
    (hsum_f.tsum_subtype_add_tsum_subtype_compl {f | f.support ⊆ S}).symm
  have hdiff : (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S},
        coeff f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) -
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
        coeff f * (finsuppAbsNorm E f : ℂ) ^ (-s)) =
      -(∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        coeff f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) := by
    rw [hsplit]; ring
  rw [hdiff, norm_neg]
  have hnorm_le : ‖∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        coeff f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤
      ∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
    have hsub_norm : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S} =>
        ‖coeff f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖) :=
      hsum_f.norm.subtype {f | ¬ f.support ⊆ S}
    have h1 := norm_tsum_le_tsum_norm hsub_norm
    exact le_trans h1 (Summable.tsum_le_tsum (fun f => hnorm_le_f f.1) hsub_norm
      (hsum_norm.subtype {f | ¬ f.support ⊆ S}))
  have hsplitR :
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)) +
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)) =
      ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, (finsuppAbsNorm E f : ℝ) ^ (-s.re) :=
    hsum_norm.tsum_subtype_add_tsum_subtype_compl {f | f.support ⊆ S}
  have hT_sub : ∀ f ∈ T, f.support ⊆ S := fun f hf =>
    Finset.Subset.trans (Finset.subset_biUnion_of_mem Finsupp.support hf) hS
  have hT_le_S : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-s.re) ≤
      ∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S}, (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
    let T' : Finset {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} :=
      T.attach.map ⟨fun f => ⟨f.1, hT_sub f.1 f.2⟩,
        fun a b h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
    have heq : ∑ f ∈ T, (finsuppAbsNorm E f : ℝ) ^ (-s.re) =
        ∑ f ∈ T', (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
      rw [Finset.sum_map, ← Finset.sum_attach T]; rfl
    rw [heq]
    exact (hsum_norm.subtype _).sum_le_tsum T' (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hT_dist := hT T le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    (hsum_norm.sum_le_tsum T fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)), neg_sub] at hT_dist
  linarith

private lemma tsum_eq_tsum_fiber {α β : Type*} (f : α → ℂ) (π : α → β) (hf : Summable f) :
    ∑' a : α, f a = ∑' b : β, ∑' a : {a : α // π a = b}, f a.1 := by
  let e := Equiv.sigmaFiberEquiv π
  have hsum_sig : Summable (fun x : Σ b : β, {a : α // π a = b} => f x.2.1) :=
    e.summable_iff.mpr hf
  have h1 : ∑' x : Σ b : β, {a : α // π a = b}, f x.2.1 = ∑' a : α, f a := e.tsum_eq f
  rw [← h1]
  exact Summable.tsum_sigma' (fun b => hsum_sig.comp_injective sigma_mk_injective) hsum_sig

private lemma exists_reciprocal_dirichlet_series (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ)
    (hnorm : ∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 1‖ = 1) :
    ∃ a : ℕ → ℂ,
      ((fun n => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n => (n : ℝ) ^ (2 : ℝ)) ∧
      ∀ z : ℂ, 1 < z.re →
        (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹) * LSeries a z = 1 := by
  let b : HeightOneSpectrum (𝓞 K) → ℂ := fun v => if v ∈ S then 0 else c v 1
  have hb : ∀ v, ‖b v‖ ≤ 1 := fun v => by
    dsimp only [b]
    split_ifs with hv
    · simp
    · rw [(hnorm v hv).2]
  let a : ℕ → ℂ := fun k =>
    ∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k}, muCoeff K b f.1
  refine ⟨a, ?_, ?_⟩
  · have hsum2 : Summable (fun f : HeightOneSpectrum (𝓞 K) →₀ ℕ => (finsuppAbsNorm K f : ℝ) ^ (-(2 : ℝ))) :=
      summable_finsuppAbsNorm K 2 (by norm_num)
    let C : ℝ := ∑' f : HeightOneSpectrum (𝓞 K) →₀ ℕ, (finsuppAbsNorm K f : ℝ) ^ (-(2 : ℝ))
    have hC0 : 0 ≤ C := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hterm_le : ∀ k ∈ Icc 1 n, ‖a k‖ * (n : ℝ) ^ (-(2 : ℝ)) ≤
          ∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k},
            (finsuppAbsNorm K f.1 : ℝ) ^ (-(2 : ℝ)) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
        have hpow_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ (k : ℝ) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hk_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos _)
            (Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkn) (by norm_num))
        have hfib_sum : Summable (fun f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k} =>
            ‖muCoeff K b f.1‖ * (k : ℝ) ^ (-(2 : ℝ))) := by
          refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hk_pos.le _))
            (fun f => ?_) (hsum2.subtype _)
          change ‖muCoeff K b f.1‖ * (k : ℝ) ^ (-(2 : ℝ)) ≤ (finsuppAbsNorm K f.1 : ℝ) ^ (-(2 : ℝ))
          rw [f.2]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_muCoeff_le_one K b hb f.1)
        have hfib_mu : Summable (fun f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k} =>
            ‖muCoeff K b f.1‖) := by
          have hk2_pos : (0 : ℝ) < (k : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hk_pos 2
          refine (hfib_sum.mul_right ((k : ℝ) ^ (2 : ℝ))).congr fun f => ?_
          rw [mul_assoc, Real.rpow_neg hk_pos.le, inv_mul_cancel₀ hk2_pos.ne', mul_one]
        calc ‖a k‖ * (n : ℝ) ^ (-(2 : ℝ))
            ≤ ‖a k‖ * (k : ℝ) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
          _ ≤ (∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k},
                ‖muCoeff K b f.1‖) * (k : ℝ) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hfib_mu) (Real.rpow_nonneg hk_pos.le _)
          _ = ∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k},
                ‖muCoeff K b f.1‖ * (k : ℝ) ^ (-(2 : ℝ)) := tsum_mul_right.symm
          _ ≤ ∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k},
                (finsuppAbsNorm K f.1 : ℝ) ^ (-(2 : ℝ)) :=
              Summable.tsum_le_tsum (fun f => by
                rw [f.2]
                exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  (norm_muCoeff_le_one K b hb f.1)) hfib_sum (hsum2.subtype _)
      have hsum_le_C : ∑ k ∈ Icc 1 n, ‖a k‖ * (n : ℝ) ^ (-(2 : ℝ)) ≤ C := by
        have h1 : ∑ k ∈ Icc 1 n, ‖a k‖ * (n : ℝ) ^ (-(2 : ℝ)) ≤
            ∑ k ∈ Icc 1 n, ∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k},
              (finsuppAbsNorm K f.1 : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm_le
        have h2 : ∑ k ∈ Icc 1 n, ∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k},
              (finsuppAbsNorm K f.1 : ℝ) ^ (-(2 : ℝ)) ≤ C := by
          have heq_ind : ∀ k : ℕ, ∑' f : {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = k},
              (finsuppAbsNorm K f.1 : ℝ) ^ (-(2 : ℝ)) =
              ∑' f : HeightOneSpectrum (𝓞 K) →₀ ℕ,
                Set.indicator {f | finsuppAbsNorm K f = k} (fun f => (finsuppAbsNorm K f : ℝ) ^ (-(2 : ℝ))) f :=
            fun k => _root_.tsum_subtype {f : HeightOneSpectrum (𝓞 K) →₀ ℕ | finsuppAbsNorm K f = k}
              (fun f => (finsuppAbsNorm K f : ℝ) ^ (-(2 : ℝ)))
          simp_rw [heq_ind]
          rw [← Summable.tsum_finsetSum (fun k _ => hsum2.indicator _)]
          refine Summable.tsum_le_tsum (fun f => ?_)
            (summable_sum fun k _ => hsum2.indicator _) hsum2
          by_cases hf : finsuppAbsNorm K f ∈ Icc 1 n
          · have hneq : ∀ k ∈ Icc 1 n, k ≠ finsuppAbsNorm K f →
                Set.indicator {g : HeightOneSpectrum (𝓞 K) →₀ ℕ | finsuppAbsNorm K g = k}
                  (fun g => (finsuppAbsNorm K g : ℝ) ^ (-(2 : ℝ))) f = 0 :=
              fun k _ hne => Set.indicator_of_notMem
                (s := {g : HeightOneSpectrum (𝓞 K) →₀ ℕ | finsuppAbsNorm K g = k}) (a := f)
                (fun (h : finsuppAbsNorm K f = k) => hne h.symm) _
            rw [Finset.sum_eq_single (finsuppAbsNorm K f) hneq (fun h => absurd hf h),
              Set.indicator_of_mem (s := {g | finsuppAbsNorm K g = finsuppAbsNorm K f}) (a := f) rfl]
          · have hzero : ∀ k ∈ Icc 1 n,
                Set.indicator {g | finsuppAbsNorm K g = k}
                  (fun g => (finsuppAbsNorm K g : ℝ) ^ (-(2 : ℝ))) f = 0 :=
              fun k hk => Set.indicator_of_notMem (s := {g | finsuppAbsNorm K g = k}) (a := f)
                (fun (h : finsuppAbsNorm K f = k) => hf (h ▸ hk)) _
            rw [Finset.sum_eq_zero hzero]
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        exact le_trans h1 h2
      rw [← Finset.sum_mul] at hsum_le_C
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hn_pos 2
      have hmul := mul_le_mul_of_nonneg_right hsum_le_C hn2_pos.le
      rw [mul_assoc, Real.rpow_neg hn_pos.le, inv_mul_cancel₀ hn2_pos.ne', mul_one] at hmul
      exact hmul
  · intro z hz
    have hprod_pos := hasProd_of_finset_euler K (finsuppCoeff K b) (norm_finsuppCoeff_le_one K b hb)
      (fun v => (1 - b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹) z hz
      (hasSum_finset_euler_twisted K b hb z hz)
    have hprod_mu := hasProd_of_finset_euler K (muCoeff K b) (norm_muCoeff_le_one K b hb)
      (fun v => 1 - b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) z hz
      (hasSum_finset_euler_mobius K b hb z hz)
    have hne0 : ∀ v : HeightOneSpectrum (𝓞 K), 1 - b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) ≠ 0 := by
      intro v h0
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two K v
      have hNpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
      have hlt1 : ‖b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)‖ < 1 := by
        rw [norm_mul, show (Ideal.absNorm v.asIdeal : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
        calc ‖b v‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-z.re)
            ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-z.re) :=
              mul_le_mul_of_nonneg_right (hb v) (Real.rpow_nonneg hNpos.le _)
          _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-z.re) := one_mul _
          _ ≤ (2 : ℝ) ^ (-z.re) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
                (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
          _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
          _ = 1 := by norm_num
      have h1 : b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hlt1
      exact lt_irrefl 1 hlt1
    have hmul_prod : HasProd (fun _ : HeightOneSpectrum (𝓞 K) => (1 : ℂ))
        ((∑' f : HeightOneSpectrum (𝓞 K) →₀ ℕ, finsuppCoeff K b f * (finsuppAbsNorm K f : ℂ) ^ (-z)) *
         (∑' f : HeightOneSpectrum (𝓞 K) →₀ ℕ, muCoeff K b f * (finsuppAbsNorm K f : ℂ) ^ (-z))) :=
      (hprod_pos.mul hprod_mu).congr_fun fun v => (inv_mul_cancel₀ (hne0 v)).symm
    have hprod_eq1 : (∏' v : HeightOneSpectrum (𝓞 K), (1 - b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹) *
        (∑' f : HeightOneSpectrum (𝓞 K) →₀ ℕ, muCoeff K b f * (finsuppAbsNorm K f : ℂ) ^ (-z)) = 1 := by
      rw [hprod_pos.tprod_eq]
      exact hmul_prod.unique hasProd_one
    have htprod_sub : (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹) =
        ∏' v : HeightOneSpectrum (𝓞 K), (1 - b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹ := by
      have hinj := Function.Injective.tprod_eq
        (f := fun v : HeightOneSpectrum (𝓞 K) => (1 - b v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹)
        (g := (Subtype.val : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} → HeightOneSpectrum (𝓞 K)))
        Subtype.val_injective fun v hv => by
          by_cases hvS : v ∈ S
          · exfalso; apply hv; simp [b, hvS]
          · exact ⟨⟨v, hvS⟩, rfl⟩
      rw [← hinj]
      refine tprod_congr fun v => ?_
      simp [b, v.2]
    have hLSeries_eq : LSeries a z =
        ∑' f : HeightOneSpectrum (𝓞 K) →₀ ℕ, muCoeff K b f * (finsuppAbsNorm K f : ℂ) ^ (-z) := by
      have hsum_mu : Summable (fun f : HeightOneSpectrum (𝓞 K) →₀ ℕ =>
          muCoeff K b f * (finsuppAbsNorm K f : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded (summable_finsuppAbsNorm K z.re hz) fun f => ?_
        have hp : (0 : ℝ) < (finsuppAbsNorm K f : ℝ) := by exact_mod_cast finsuppAbsNorm_pos K f
        rw [norm_mul, show (finsuppAbsNorm K f : ℂ) = ((finsuppAbsNorm K f : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (norm_muCoeff_le_one K b hb f)
      rw [tsum_eq_tsum_fiber _ (finsuppAbsNorm K) hsum_mu]
      unfold LSeries
      refine tsum_congr fun k => ?_
      by_cases hk : k = 0
      · subst hk
        rw [LSeries.term_zero]
        have : IsEmpty {f : HeightOneSpectrum (𝓞 K) →₀ ℕ // finsuppAbsNorm K f = 0} :=
          ⟨fun ⟨f, hf⟩ => (finsuppAbsNorm_pos K f).ne' hf⟩
        exact (tsum_empty).symm
      · rw [LSeries.term_of_ne_zero hk, div_eq_mul_inv, ← Complex.cpow_neg]
        dsimp only [a]
        rw [← tsum_mul_right]
        refine tsum_congr fun f => by rw [f.2]
    rw [htprod_sub, hLSeries_eq]
    exact hprod_eq1

-- ### Part 2: Mellin Analytic Continuation & Zero Exclusion (adapted from @kumagi)

private lemma inverse_interpolant (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (habs : (fun n => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n => (n : ℝ) ^ r)
    (hcan : ∀ b : ℝ, 1 / 2 < b →
      (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ b) :
    ∃ M : ℂ → ℂ, DifferentiableOn ℂ M {z | 1 / 2 < z.re} ∧
      ∀ z : ℂ, r < z.re → M z = LSeries a z := by
  let A (x : ℝ) := ∑ k ∈ Icc 1 ⌊x⌋₊, a k
  have hsmall (x : ℝ) (hx : x < 1) : A x = 0 := by
    simp [A, Nat.floor_eq_zero.mpr hx]
  have hloc : LocallyIntegrableOn A (Set.Ici 0) := by
    simpa [A] using locallyIntegrableOn_mul_sum_Icc (m := 1) a (a := (0 : ℝ))
      le_rfl (locallyIntegrableOn_const (1 : ℂ))
  refine ⟨fun z => z * mellin A (-z), ?_, ?_⟩
  · intro z hz
    change 1 / 2 < z.re at hz
    obtain ⟨b, hb, hbz⟩ := exists_between hz
    have hb0 : 0 ≤ b := by linarith
    have htop : A =O[atTop] fun x : ℝ => x ^ b :=
      ((hcan b hb).comp_tendsto tendsto_nat_floor_atTop).trans
        (isEquivalent_nat_floor.isBigO.rpow hb0 (eventually_ge_atTop 0))
    have hbot : A =ᶠ[𝓝[>] 0] (0 : ℝ → ℂ) :=
      ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds).mono
        (fun x hx => hsmall x hx)
    have hd : DifferentiableAt ℂ (mellin A) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow (a := -b) (b := (-z).re - 1)
        (hloc.mono_set Set.Ioi_subset_Ici_self) (by simpa using htop)
        (by simpa using hbz) (hbot.isBigO.trans (Asymptotics.isBigO_zero _ _)) (by linarith)
    exact (differentiableAt_id.mul (hd.comp z differentiableAt_id.neg)).differentiableWithinAt
  · intro z hz
    rw [LSeries_eq_mul_integral' a hr hz habs]
    simp only [mellin, smul_eq_mul, neg_add_rev, sub_eq_add_neg, add_comm (-1 : ℂ) (-z)]
    rw [← integral_Ici_eq_integral_Ioi (x := (1 : ℝ))]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 from fun x hx =>
        lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (show 1 ≤ x from hx))
      (fun x hx => by rw [hsmall x (lt_of_not_ge hx.2), mul_zero])]
    apply congrArg (fun q : ℂ => z * q)
    apply setIntegral_congr_fun measurableSet_Ici
    intro x _
    simp [A, mul_comm]

private lemma halfplane_punctured (b : ℝ) (E : Finset ℂ) :
    IsPreconnected ({z : ℂ | b < z.re} ∩ (↑E : Set ℂ)ᶜ) := by
  let p (w : ℂ) : ℂ := ⟨b + Real.exp w.re, w.im⟩
  have hp : Continuous p := by
    have he (w : ℂ) : p w = ((b + Real.exp w.re : ℝ) : ℂ) + (w.im : ℂ) * I :=
      (Complex.re_add_im (p w)).symm
    simp_rw [funext he]
    fun_prop
  have hinj : Function.Injective p := by
    intro w v he
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    exact Complex.ext (Real.exp_injective (add_left_cancel (show b + Real.exp w.re =
      b + Real.exp v.re from hre))) him
  have hfinite := E.finite_toSet.preimage hinj.injOn
  have hc := (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    hfinite.countable).isPreconnected
  have hi : p '' (p ⁻¹' (↑E : Set ℂ))ᶜ = {z : ℂ | b < z.re} ∩ (↑E : Set ℂ)ᶜ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨lt_add_of_pos_right _ (Real.exp_pos _), hw⟩
    · intro hz
      have hpos : 0 < z.re - b := sub_pos.mpr hz.1
      let w : ℂ := ⟨Real.log (z.re - b), z.im⟩
      have he : p w = z := by
        apply Complex.ext
        · change b + Real.exp (Real.log (z.re - b)) = z.re
          rw [Real.exp_log hpos]
          ring
        · rfl
      exact ⟨w, fun hx => hz.2 (he ▸ hx : z ∈ E), he⟩
  rw [← hi]
  exact hc.image _ hp.continuousOn

private lemma inverse_excludes_zero {F M : ℂ → ℂ} {E : Finset ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hF : DifferentiableOn ℂ F (↑E)ᶜ) (hM : DifferentiableOn ℂ M {z | 1 / 2 < z.re})
    (hinv : ∀ z : ℂ, r < z.re → F z * M z = 1) {s : ℂ}
    (hE : s ∉ E) (hs : 1 / 2 < s.re) : F s ≠ 0 := by
  let U := {z : ℂ | 1 / 2 < z.re} ∩ (↑E : Set ℂ)ᶜ
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    E.finite_toSet.isClosed.isOpen_compl
  have hprod : AnalyticOnNhd ℂ (fun z => F z * M z) U :=
    ((hF.mono Set.inter_subset_right).mul (hM.mono Set.inter_subset_left)).analyticOnNhd ho
  let T : ℝ := ∑ w ∈ E, |w.re|
  have hT : 0 ≤ T := sum_nonneg fun _ _ => abs_nonneg _
  let u : ℂ := ((T + r + 1 : ℝ) : ℂ)
  have hu : u.re = T + r + 1 := rfl
  have hur : r < u.re := by linarith
  have huU : u ∈ U := by
    refine ⟨(by change 1 / 2 < u.re; linarith), ?_⟩
    intro h
    have ht : |u.re| ≤ T := single_le_sum (f := fun w : ℂ => |w.re|)
      (fun _ _ => abs_nonneg _) (show u ∈ E from h)
    linarith [le_abs_self u.re]
  have hev : (fun z => F z * M z) =ᶠ[𝓝 u] (fun _ => 1) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hur) hinv
  have one_at := hprod.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (halfplane_punctured _ E) huU hev (show s ∈ U from ⟨hs, hE⟩)
  intro h
  simp [h] at one_at

end Helpers

/-- Square-root cancellation for the reciprocal Dirichlet series of every GL(1) unitary
automorphic L-function over totally real number fields with `2 < [K : ℚ]`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 1 → ℂ) (ω : (Adeles K)ˣ → ℂ), 2 < Module.finrank ℚ K →
    (∀ v : InfinitePlace K, v.IsReal) → IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 1‖ = 1) →
    ∀ a : ℕ → ℂ,
      ((fun n => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n => (n : ℝ) ^ (2 : ℝ)) →
      (∀ z : ℂ, 1 < z.re →
        (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹) * LSeries a z = 1) →
      ∀ b : ℝ, 1 / 2 < b → (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ b

/-- Square-root cancellation for the reciprocal Dirichlet series of every GL(1) unitary
automorphic L-function over number fields with `2 < [K : ℚ]` admitting a complex place. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (φ : GLA K 1 → ℂ) (ω : (Adeles K)ˣ → ℂ), 2 < Module.finrank ℚ K →
    (∃ v : InfinitePlace K, v.IsComplex) → IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v 1‖ = 1) →
    ∀ a : ℕ → ℂ,
      ((fun n => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n => (n : ℝ) ^ (2 : ℝ)) →
      (∀ z : ℂ, 1 < z.re →
        (∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
          (1 - c v.1 1 * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-z))⁻¹) * LSeries a z = 1) →
      ∀ b : ℝ, 1 / 2 < b → (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ b

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R1_H1_R1.H2 := by
  intro h1 h2 K _ _ φ ω hdim hcusp S c hhecke hnorm F E hF hagree s hsE hs hzero _
  obtain ⟨a, habs, hinv⟩ := exists_reciprocal_dirichlet_series K S c hnorm
  have hcan : ∀ b : ℝ, 1 / 2 < b → (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ b := by
    by_cases htr : ∀ v : InfinitePlace K, v.IsReal
    · exact h1 K φ ω hdim htr hcusp S c hhecke hnorm a habs hinv
    · push Not at htr
      obtain ⟨v, hv⟩ := htr
      exact h2 K φ ω hdim ⟨v, (InfinitePlace.not_isReal_iff_isComplex (w := v)).mp hv⟩
        hcusp S c hhecke hnorm a habs hinv
  obtain ⟨M, hM, hML⟩ := inverse_interpolant a (by norm_num : (0 : ℝ) ≤ 2) habs hcan
  exact inverse_excludes_zero (by norm_num : (1 : ℝ) ≤ 2) hF hM
    (fun z hz => by
      rw [hagree z (by linarith), hML z hz]
      exact hinv z (by linarith)) hsE hs hzero

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R1_H2_R1
