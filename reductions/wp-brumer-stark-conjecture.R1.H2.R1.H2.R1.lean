import OMAReductions.R_wp_brumer_stark_conjecture_R1_H2_R1

/-
Sound reduction for `wp-brumer-stark-conjecture.R1.H2.R1.H2` (`2 < [k : ℚ]`, even-degree
abelian extensions `K/k`).

Reduces the even-degree Brumer-Stark Conjecture for every higher-degree base field `2 < [k : ℚ]`
cleanly to the genuine CM case (`H1`: `k` totally real and `K` totally complex) plus the
non-CM vanishing-at-0 theorem (`H2`: when `k` has a complex place or `K` has a real place,
every `S`-imprimitive twisted abelian L-function vanishes at `s = 0`), by formalizing:
1. Multiplicativity of the Artin symbol `artin k K` on nonzero integral ideals of `𝓞 k`.
2. The full `S`-removed Euler product identity on `Re(s) > 1` for every character
   `χ : (K ≃ₐ[k] K) →* ℂ`:
     `∑ σ, χ σ * partialZetaSeries k K S σ s =`
       `∏' p : HeightOneSpectrum (𝓞 k), (1 - a_χ(p) * N(p)^(-s))⁻¹`
   where `a_χ(p) = 0` for `p ∈ S` and `a_χ(p) = χ (frob k K p)` for `p ∉ S`.
3. Finite abelian Fourier orthogonality and inversion on `Gal(K/k)`, deducing `Z σ 0 = 0`
   and hence `n σ = 0` for every `σ`, contradicting the non-vanishing Stickelberger valuation.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wp_brumer_stark_conjecture_R1_H2_R1_H2_R1

open NumberField IsDedekindDomain Classical OMA.S_wp_brumer_stark_conjecture
open scoped nonZeroDivisors

section Helpers

-- ### Part 1: Prime-Norm Summability & Twisted Ideal Euler Product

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
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ℂ :=
  ∏ p ∈ f.support, (a p) ^ (f p)

private lemma finsuppAbsNorm_pos (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : 0 < finsuppAbsNorm E f := by
  unfold finsuppAbsNorm
  refine Finset.prod_pos fun p _ => pow_pos ?_ _
  exact lt_of_lt_of_le (by norm_num : 0 < 2) (absNorm_prime_ge_two E p)

private lemma finsuppAbsNorm_zero (E : Type) [Field E] [NumberField E] :
    finsuppAbsNorm E 0 = 1 := by
  simp [finsuppAbsNorm]

private lemma finsuppCoeff_zero (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) : finsuppCoeff E a 0 = 1 := by
  simp [finsuppCoeff]

private lemma norm_finsuppCoeff_le_one (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) : ‖finsuppCoeff E a f‖ ≤ 1 := by
  unfold finsuppCoeff
  rw [norm_prod]
  refine Finset.prod_le_one (fun p _ => norm_nonneg _) fun p _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (ha p)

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
    (a : HeightOneSpectrum (𝓞 E) → ℂ)
    (p : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (hpS : p ∉ S)
    (k : ℕ) (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) (hf : f.support ⊆ S) :
    finsuppCoeff E a (Finsupp.single p k + f) = (a p) ^ k * finsuppCoeff E a f := by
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

private lemma coeIdeal_prod (E : Type) [Field E] [NumberField E] {ι : Type*}
    (s : Finset ι) (g : ι → Ideal (𝓞 E)) :
    ((∏ i ∈ s, g i : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      ∏ i ∈ s, (g i : FractionalIdeal (𝓞 E)⁰ E) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, FractionalIdeal.coeIdeal_mul, ih]

private noncomputable def idealFactorEquiv (E : Type) [Field E] [NumberField E] :
    (HeightOneSpectrum (𝓞 E) →₀ ℕ) ≃ {I : Ideal (𝓞 E) // I ≠ ⊥} where
  toFun f :=
    ⟨f.prod (fun p k => p.asIdeal ^ k), by
      rw [Finsupp.prod]
      intro h0
      rw [← Ideal.zero_eq_bot (R := 𝓞 E), Finset.prod_eq_zero_iff] at h0
      obtain ⟨p, _, hp0⟩ := h0
      exact pow_ne_zero (f p) (Ideal.zero_eq_bot (R := 𝓞 E) ▸ p.ne_bot) hp0⟩
  invFun I :=
    Finsupp.onFinset
      (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 E)⁰ E))).toFinset
      (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat)
      (fun p hp => by
        rw [Set.Finite.mem_toFinset]
        intro h0
        apply hp
        change (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat = 0
        rw [h0]; rfl)
  left_inv f := by
    ext p
    simp only [Finsupp.onFinset_apply, Finsupp.prod]
    have hcoe : ((∏ q ∈ f.support, q.asIdeal ^ f q : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
        ∏ q ∈ f.support, (q.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ f q := by
      rw [coeIdeal_prod]
      refine Finset.prod_congr rfl fun q _ => by rw [FractionalIdeal.coeIdeal_pow]
    rw [hcoe, FractionalIdeal.count_prod]
    · have hterm : ∀ q ∈ f.support,
          FractionalIdeal.count E p ((q.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ f q) =
            if q = p then (f q : ℤ) else 0 := by
        intro q _
        rw [FractionalIdeal.count_pow, FractionalIdeal.count_maximal]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hp : p ∈ f.support
      · rw [Finset.sum_ite_eq' f.support p (fun q => (f q : ℤ)), if_pos hp, Int.toNat_natCast]
      · rw [Finset.sum_ite_eq' f.support p (fun q => (f q : ℤ)), if_neg hp]
        exact (Finsupp.notMem_support_iff.mp hp).symm
    · intro q _
      exact pow_ne_zero _ ((FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 E) (K := E)).mpr q.ne_bot)
  right_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Finsupp.prod]
    have hI0 : (I.1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
      (FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 E) (K := E)).mpr I.2
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization' E hI0
    apply FractionalIdeal.coeIdeal_injective (R := 𝓞 E) (K := E)
    dsimp only
    rw [coeIdeal_prod]
    simp only [Finsupp.onFinset_apply]
    set Sfin : Set (HeightOneSpectrum (𝓞 E)) :=
      {v : HeightOneSpectrum (𝓞 E) | FractionalIdeal.count E v (I.1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0}
    have hSfin : Sfin.Finite :=
      Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I.1 : FractionalIdeal (𝓞 E)⁰ E))
    have hmem_Sfin : ∀ p : HeightOneSpectrum (𝓞 E),
        (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat ≠ 0 → p ∈ hSfin.toFinset := by
      intro p hp
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply hp
      rw [h0]; rfl
    have hcoe_eq : ∏ x ∈ (Finsupp.onFinset hSfin.toFinset
          (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat) hmem_Sfin).support,
        ((x.asIdeal ^ (FractionalIdeal.count E x (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat : Ideal (𝓞 E)) :
          FractionalIdeal (𝓞 E)⁰ E) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 E),
          (v.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ FractionalIdeal.count E v (I.1 : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := hSfin.toFinset)
        (fun v hv => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          rw [Function.mem_mulSupport] at hv
          intro h0; apply hv; rw [h0, zpow_zero])]
      have hsupp_sub : (Finsupp.onFinset hSfin.toFinset
          (fun p => (FractionalIdeal.count E p (I.1 : FractionalIdeal (𝓞 E)⁰ E)).toNat) hmem_Sfin).support ⊆
          hSfin.toFinset := by
        intro v hv
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hv
        exact hmem_Sfin v hv
      rw [Finset.prod_subset hsupp_sub]
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast,
          Int.toNat_of_nonneg (FractionalIdeal.count_coe_nonneg E v I.1)]
      · intro v _ hv
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply, not_not] at hv
        rw [hv, pow_zero]
        simp
    rw [hcoe_eq]
    exact hfac

private lemma absNorm_idealFactorEquiv (E : Type) [Field E] [NumberField E]
    (f : HeightOneSpectrum (𝓞 E) →₀ ℕ) :
    Ideal.absNorm (idealFactorEquiv E f).1 = finsuppAbsNorm E f := by
  change Ideal.absNorm (f.prod fun p k => p.asIdeal ^ k) = _
  rw [Finsupp.prod, map_prod]
  unfold finsuppAbsNorm
  refine Finset.prod_congr rfl fun p _ => map_pow _ _ _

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

private lemma hasSum_finset_euler_twisted (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) (S : Finset (HeightOneSpectrum (𝓞 E))) :
    HasSum (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
      (∏ p ∈ S, (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let : Unique {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨f, hf⟩ => Subtype.ext (by
          ext p; by_contra hne; exact Finset.notMem_empty p (hf (Finsupp.mem_support_iff.mpr hne))) }
    have hu := hasSum_unique (f := fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ ∅} =>
      finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s))
    convert hu using 1
    change (1 : ℂ) = finsuppCoeff E a 0 * (finsuppAbsNorm E 0 : ℂ) ^ (-s)
    rw [finsuppCoeff_zero, finsuppAbsNorm_zero, Nat.cast_one, Complex.one_cpow, one_mul]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast absNorm_prime_ge_two E p
    have hNpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
    have hlt1 : ‖a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, show (Ideal.absNorm p.asIdeal : ℂ) = ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
      calc ‖a p‖ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re)
          ≤ 1 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (ha p) (Real.rpow_nonneg hNpos.le _)
        _ = (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) := one_mul _
        _ ≤ (2 : ℝ) ^ (-s.re) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
              (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := by norm_num
    set α : ℕ → ℂ := fun k => (a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k
    set β : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} → ℂ :=
      fun f => finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)
    have hgeom : HasSum α (1 - a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ :=
      hasSum_geometric_of_norm_lt_one hlt1
    have hnorm_sum_geom : Summable (fun k : ℕ => ‖α k‖) := by
      simp_rw [α, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hlt1
    have hnorm_sum_ih : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        ‖β f‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun f => ?_)
        (hasSum_finset_euler_real E s.re hs S).summable
      have hp : (0 : ℝ) < (finsuppAbsNorm E f.1 : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f.1
      change ‖finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤ (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re)
      rw [norm_mul, show (finsuppAbsNorm E f.1 : ℂ) = ((finsuppAbsNorm E f.1 : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (norm_finsuppCoeff_le_one E a ha f.1)
    have hmul_sum : Summable (fun x : ℕ × {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S} =>
        α x.1 * β x.2) :=
      summable_mul_of_summable_norm (f := α) (g := β) hnorm_sum_geom hnorm_sum_ih
    have hprod := HasSum.mul hgeom ih hmul_sum
    refine (finsuppInsertEquiv p S hpS).hasSum_iff.mp (hprod.congr_fun fun ⟨k, ⟨f, hf⟩⟩ => ?_)
    have hN_eq := finsuppAbsNorm_single_add E p S hpS k f hf
    have hC_eq := finsuppCoeff_single_add E a p S hpS k f hf
    change finsuppCoeff E a (Finsupp.single p k + f) *
          (finsuppAbsNorm E (Finsupp.single p k + f) : ℂ) ^ (-s) =
        (a p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ k *
          (finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s))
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

private lemma hasProd_euler_twisted (E : Type) [Field E] [NumberField E]
    (a : HeightOneSpectrum (𝓞 E) → ℂ) (ha : ∀ p, ‖a p‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun 𝔮 : HeightOneSpectrum (𝓞 E) =>
        (1 - a 𝔮 * (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s))⁻¹)
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ, finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)) := by
  have hnorm_le_f : ∀ f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
      ‖finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)‖ ≤ (finsuppAbsNorm E f : ℝ) ^ (-s.re) := by
    intro f
    have hp : (0 : ℝ) < (finsuppAbsNorm E f : ℝ) := by exact_mod_cast finsuppAbsNorm_pos E f
    rw [norm_mul, show (finsuppAbsNorm E f : ℂ) = ((finsuppAbsNorm E f : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (norm_finsuppCoeff_le_one E a ha f)
  have hsum_norm : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      (finsuppAbsNorm E f : ℝ) ^ (-s.re)) := summable_finsuppAbsNorm E s.re hs
  have hsum_f : Summable (fun f : HeightOneSpectrum (𝓞 E) →₀ ℕ =>
      finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)) :=
    Summable.of_norm_bounded hsum_norm hnorm_le_f
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have htail := hsum_norm.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at htail
  obtain ⟨T, hT⟩ := htail ε hε
  refine ⟨T.biUnion Finsupp.support, fun S hS => ?_⟩
  rw [dist_eq_norm, ← (hasSum_finset_euler_twisted E a ha s hs S).tsum_eq]
  have hsplit : ∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
        finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s) =
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) +
      (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) :=
    (hsum_f.tsum_subtype_add_tsum_subtype_compl {f | f.support ⊆ S}).symm
  have hdiff : (∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) -
      (∑' f : HeightOneSpectrum (𝓞 E) →₀ ℕ,
        finsuppCoeff E a f * (finsuppAbsNorm E f : ℂ) ^ (-s)) =
      -(∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)) := by
    rw [hsplit]; ring
  rw [hdiff, norm_neg]
  have hnorm_le : ‖∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖ ≤
      ∑' f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S},
        (finsuppAbsNorm E f.1 : ℝ) ^ (-s.re) := by
    have hsub_norm : Summable (fun f : {f : HeightOneSpectrum (𝓞 E) →₀ ℕ // ¬ f.support ⊆ S} =>
        ‖finsuppCoeff E a f.1 * (finsuppAbsNorm E f.1 : ℂ) ^ (-s)‖) :=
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

-- ### Part 2: Artin Symbol Multiplicativity & Twisted Partial Zeta Euler Product

private lemma ideal_unit_eq_one (k : Type) [Field k] [NumberField k]
    (u : (Ideal (𝓞 k))ˣ) : (u : Ideal (𝓞 k)) = 1 := by
  have hmul : (u : Ideal (𝓞 k)) * (↑u⁻¹ : Ideal (𝓞 k)) = 1 := u.mul_inv
  have hle : (1 : Ideal (𝓞 k)) ≤ (u : Ideal (𝓞 k)) := by
    rw [← hmul]
    exact Ideal.mul_le_left (I := (u : Ideal (𝓞 k))) (J := (↑u⁻¹ : Ideal (𝓞 k)))
  exact le_antisymm (by rw [Ideal.one_eq_top]; exact le_top) hle

private lemma ideal_associated_eq (k : Type) [Field k] [NumberField k]
    {I J : Ideal (𝓞 k)} (h : Associated I J) : I = J := by
  obtain ⟨u, rfl⟩ := h
  rw [ideal_unit_eq_one k u, mul_one]

private lemma normalizedFactors_finset_prod (k : Type) [Field k] [NumberField k]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (e : HeightOneSpectrum (𝓞 k) → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ S, p.asIdeal ^ e p) =
      ∑ p ∈ S, e p • ({p.asIdeal} : Multiset (Ideal (𝓞 k))) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, UniqueFactorizationMonoid.normalizedFactors_one]
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.sum_insert hpS]
    have hp_ne : p.asIdeal ^ e p ≠ 0 := pow_ne_zero _ (Ideal.zero_eq_bot (R := 𝓞 k) ▸ p.ne_bot)
    have hS_ne : (∏ q ∈ S, q.asIdeal ^ e q) ≠ 0 := by
      intro h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨q, _, hq0⟩ := h0
      exact pow_ne_zero _ (Ideal.zero_eq_bot (R := 𝓞 k) ▸ q.ne_bot) hq0
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hp_ne hS_ne, ih]
    congr 1
    rw [UniqueFactorizationMonoid.normalizedFactors_pow]
    have hirr : Irreducible p.asIdeal := (Ideal.prime_of_isPrime p.ne_bot p.isPrime).irreducible
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
      ideal_associated_eq k (normalize_associated p.asIdeal)]

private lemma chi_artin_idealFactorEquiv (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K]
    (χ : (K ≃ₐ[k] K) →* ℂ) (f : HeightOneSpectrum (𝓞 k) →₀ ℕ) :
    χ (artin k K (idealFactorEquiv k f).1) =
      ∏ p ∈ f.support, (χ (frob k K p.asIdeal)) ^ (f p) := by
  unfold artin
  rw [map_list_prod, List.map_map]
  have hlist : (List.map (⇑χ ∘ frob k K)
      (UniqueFactorizationMonoid.normalizedFactors (idealFactorEquiv k f).1).toList).prod =
      ((UniqueFactorizationMonoid.normalizedFactors (idealFactorEquiv k f).1).map
        (fun p => χ (frob k K p))).prod := by
    change ((↑(List.map (⇑χ ∘ frob k K)
      (UniqueFactorizationMonoid.normalizedFactors (idealFactorEquiv k f).1).toList) : Multiset ℂ)).prod = _
    rw [← Multiset.map_coe, Multiset.coe_toList]
    rfl
  rw [hlist]
  have hnf : UniqueFactorizationMonoid.normalizedFactors (idealFactorEquiv k f).1 =
      ∑ p ∈ f.support, f p • ({p.asIdeal} : Multiset (Ideal (𝓞 k))) :=
    normalizedFactors_finset_prod k f.support f
  rw [hnf]
  have hprod_sum : ∀ (S : Finset (HeightOneSpectrum (𝓞 k))),
      ((∑ p ∈ S, f p • ({p.asIdeal} : Multiset (Ideal (𝓞 k)))).map
        (fun q => χ (frob k K q))).prod =
      ∏ p ∈ S, (χ (frob k K p.asIdeal)) ^ (f p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
      rw [Finset.sum_insert hpS, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert hpS]
      congr 1
      rw [Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton]
  exact hprod_sum f.support

private lemma coprime_S_iff_support (k : Type) [Field k] [NumberField k]
    (S : Finset (Ideal (𝓞 k))) (hS_prime : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥)
    (f : HeightOneSpectrum (𝓞 k) →₀ ℕ) :
    (∀ q ∈ S, ¬ (idealFactorEquiv k f).1 ≤ q) ↔ ∀ p ∈ f.support, p.asIdeal ∉ S := by
  constructor
  · intro h p hp hmem
    apply h p.asIdeal hmem
    change ∏ r ∈ f.support, r.asIdeal ^ f r ≤ p.asIdeal
    have hfp : 1 ≤ f p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
    have hdvd : p.asIdeal ∣ ∏ r ∈ f.support, r.asIdeal ^ f r :=
      dvd_trans (dvd_pow_self p.asIdeal (by omega)) (Finset.dvd_prod_of_mem _ hp)
    exact Ideal.le_of_dvd hdvd
  · intro h q hq hle
    have hqp : q.IsPrime := (hS_prime q hq).1
    change ∏ r ∈ f.support, r.asIdeal ^ f r ≤ q at hle
    obtain ⟨p, hp, hple⟩ := (Ideal.IsPrime.prod_le hqp).mp hle
    have hpq : p.asIdeal ≤ q := fun x hx => hqp.mem_of_pow_mem (f p) (hple (Ideal.pow_mem_pow hx (f p)))
    have heq : p.asIdeal = q := p.isMaximal.eq_of_le hqp.ne_top hpq
    exact h p hp (heq ▸ hq)

private lemma norm_char_eq_one {G : Type} [Group G] [Fintype G]
    (χ : G →* ℂ) (g : G) : ‖χ g‖ = 1 := by
  have hpow : (χ g) ^ Fintype.card G = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hn : ‖χ g‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have h1 : ‖χ g‖ ^ Fintype.card G = 1 ^ Fintype.card G := by rw [hn, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hpos.ne').mp h1

private lemma sum_chi_partialZeta_eq_euler (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K]
    (S : Finset (Ideal (𝓞 k))) (hS_prime : ∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥)
    (χ : (K ≃ₐ[k] K) →* ℂ) (s : ℂ) (hs : 1 < s.re) :
    ∑ σ : K ≃ₐ[k] K, χ σ * partialZetaSeries k K S σ s =
      ∏' p : HeightOneSpectrum (𝓞 k),
        (1 - (if p.asIdeal ∈ S then 0 else χ (frob k K p.asIdeal)) *
          (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
  let a : HeightOneSpectrum (𝓞 k) → ℂ := fun p =>
    if p.asIdeal ∈ S then 0 else χ (frob k K p.asIdeal)
  have ha : ∀ p, ‖a p‖ ≤ 1 := fun p => by
    dsimp only [a]
    split_ifs
    · simp
    · rw [norm_char_eq_one χ]
  have hsum_norm_f : Summable (fun f : HeightOneSpectrum (𝓞 k) →₀ ℕ =>
      (finsuppAbsNorm k f : ℝ) ^ (-s.re)) := summable_finsuppAbsNorm k s.re hs
  have hsum_I_norm : Summable (fun I : Ideal (𝓞 k) =>
      if I ≠ ⊥ then (Ideal.absNorm I : ℝ) ^ (-s.re) else 0) := by
    have hsub : Summable (fun I : {I : Ideal (𝓞 k) // I ≠ ⊥} => (Ideal.absNorm I.1 : ℝ) ^ (-s.re)) := by
      refine (idealFactorEquiv k).summable_iff.mp ?_
      exact hsum_norm_f.congr fun f => by
        change (finsuppAbsNorm k f : ℝ) ^ (-s.re) = (Ideal.absNorm (idealFactorEquiv k f).1 : ℝ) ^ (-s.re)
        rw [absNorm_idealFactorEquiv k f]
    exact (Function.Injective.summable_iff (f := fun I : Ideal (𝓞 k) =>
        if I ≠ ⊥ then (Ideal.absNorm I : ℝ) ^ (-s.re) else 0) Subtype.val_injective
      (fun I hI => if_neg fun hne => hI ⟨⟨I, hne⟩, rfl⟩)).mp
      (hsub.congr fun I => (if_pos I.2).symm)
  have hsum_sig : ∀ σ : K ≃ₐ[k] K, Summable (fun I : Ideal (𝓞 k) =>
      χ σ * (if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) ∧ artin k K I = σ then (Ideal.absNorm I : ℂ) ^ (-s) else 0)) := by
    intro σ
    refine Summable.of_norm_bounded hsum_I_norm fun I => ?_
    by_cases hI : I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) ∧ artin k K I = σ
    · rw [if_pos hI, if_pos hI.1, norm_mul, norm_char_eq_one χ, one_mul]
      have hpos : (0 : ℝ) < (Ideal.absNorm I : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := I)).not.mpr hI.1)
      rw [show (Ideal.absNorm I : ℂ) = ((Ideal.absNorm I : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    · rw [if_neg hI, mul_zero, norm_zero]
      split_ifs
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · exact le_rfl
  have hLHS1 : ∑ σ : K ≃ₐ[k] K, χ σ * partialZetaSeries k K S σ s =
      ∑' I : Ideal (𝓞 k),
        if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) then χ (artin k K I) * (Ideal.absNorm I : ℂ) ^ (-s) else 0 := by
    unfold partialZetaSeries
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun σ _ => hsum_sig σ)]
    refine tsum_congr fun I => ?_
    by_cases hI : I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p)
    · rw [if_pos hI]
      rw [Finset.sum_eq_single (artin k K I)]
      · rw [if_pos ⟨hI.1, hI.2, rfl⟩]
      · intro σ _ hne
        rw [if_neg (fun h => hne h.2.2.symm), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hI]
      exact Finset.sum_eq_zero fun σ _ => by
        rw [if_neg (fun h => hI ⟨h.1, h.2.1⟩), mul_zero]
  rw [hLHS1]
  have htsum_sub : (∑' I : Ideal (𝓞 k),
        if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) then χ (artin k K I) * (Ideal.absNorm I : ℂ) ^ (-s) else 0) =
      ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥},
        if I.1 ≠ ⊥ ∧ (∀ p ∈ S, ¬ I.1 ≤ p) then χ (artin k K I.1) * (Ideal.absNorm I.1 : ℂ) ^ (-s) else 0 := by
    have hinj := Function.Injective.tsum_eq
      (f := fun I : Ideal (𝓞 k) =>
        if I ≠ ⊥ ∧ (∀ p ∈ S, ¬ I ≤ p) then χ (artin k K I) * (Ideal.absNorm I : ℂ) ^ (-s) else 0)
      (g := (Subtype.val : {I : Ideal (𝓞 k) // I ≠ ⊥} → Ideal (𝓞 k)))
      Subtype.val_injective (fun I hI => ⟨⟨I, fun hbot => hI (by simp [hbot])⟩, rfl⟩)
    exact hinj.symm
  rw [htsum_sub]
  have hsub_clean : (∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥},
        if I.1 ≠ ⊥ ∧ (∀ p ∈ S, ¬ I.1 ≤ p) then χ (artin k K I.1) * (Ideal.absNorm I.1 : ℂ) ^ (-s) else 0) =
      ∑' f : HeightOneSpectrum (𝓞 k) →₀ ℕ,
        finsuppCoeff k a f * (finsuppAbsNorm k f : ℂ) ^ (-s) := by
    rw [← (idealFactorEquiv k).tsum_eq]
    refine tsum_congr fun f => ?_
    rw [absNorm_idealFactorEquiv k f]
    have hne : (idealFactorEquiv k f).1 ≠ ⊥ := (idealFactorEquiv k f).2
    by_cases hcop : ∀ p ∈ f.support, p.asIdeal ∉ S
    · have hcopI : ∀ q ∈ S, ¬ (idealFactorEquiv k f).1 ≤ q := (coprime_S_iff_support k S hS_prime f).mpr hcop
      rw [if_pos ⟨hne, hcopI⟩, chi_artin_idealFactorEquiv k K χ f]
      congr 1
      unfold finsuppCoeff
      refine Finset.prod_congr rfl fun p hp => ?_
      dsimp only [a]
      rw [if_neg (hcop p hp)]
    · have hncopI : ¬ (∀ q ∈ S, ¬ (idealFactorEquiv k f).1 ≤ q) :=
        mt (coprime_S_iff_support k S hS_prime f).mp hcop
      rw [if_neg (fun h => hncopI h.2)]
      push Not at hcop
      obtain ⟨p₀, hp₀_supp, hp₀_S⟩ := hcop
      have hC0 : finsuppCoeff k a f = 0 := by
        unfold finsuppCoeff
        refine Finset.prod_eq_zero hp₀_supp ?_
        dsimp only [a]
        rw [if_pos hp₀_S, zero_pow (Finsupp.mem_support_iff.mp hp₀_supp)]
      rw [hC0, zero_mul]
  rw [hsub_clean]
  exact (hasProd_euler_twisted k a ha s hs).tprod_eq.symm

-- ### Part 3: Finite Abelian Fourier Orthogonality

private lemma finite_abelian_fourier_orthogonality (G : Type) [CommGroup G] [Fintype G] :
    ∃ (ι' : Type) (_ : Fintype ι') (χ : ι' → (G →* ℂ)),
      ∀ σ₀ σ : G, ∑ a : ι', (χ a σ₀)⁻¹ * χ a σ = if σ = σ₀ then (Fintype.card G : ℂ) else 0 := by
  obtain ⟨ι, _, m, hm, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hmi_pos : ∀ i : ι, 0 < m i := fun i => by have := hm i; omega
  have hneZ : ∀ i : ι, NeZero (m i) := fun i => ⟨(hmi_pos i).ne'⟩
  let _ : ∀ i : ι, Fintype (ZMod (m i)) := fun i =>
    have := hneZ i; inferInstance
  let ι' := ∀ i : ι, ZMod (m i)
  have hcardG : (Fintype.card G : ℂ) = ∏ i : ι, (m i : ℂ) := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_pi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hneZ i
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let ζ : ∀ i : ι, ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I / (m i : ℂ))
  have hζ_pow : ∀ (i : ι) (k : ℕ), ζ i ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m i : ℂ)) := by
    intro i k
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hζ_mi : ∀ i : ι, ζ i ^ m i = 1 := by
    intro i
    rw [hζ_pow]
    have hmi0 : (m i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hmi_pos i).ne'
    have hsimp : 2 * Real.pi * Complex.I * (m i : ℂ) / (m i : ℂ) = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hmi0]; ring
    rw [hsimp, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_zmod_add : ∀ (i : ι) (a b : ZMod (m i)),
      ζ i ^ (a + b).val = ζ i ^ a.val * ζ i ^ b.val := by
    intro i a b
    have := hneZ i
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) (m i)
    have h1 : ζ i ^ (a.val + b.val) = ζ i ^ (m i * ((a.val + b.val) / m i) + (a.val + b.val) % m i) :=
      congrArg (ζ i ^ ·) hdiv.symm
    rw [h1, pow_add, pow_mul, hζ_mi, one_pow, one_mul]
  let coordChar : ∀ (i : ι) (c : ZMod (m i)), Multiplicative (ZMod (m i)) →* ℂ := fun i c =>
    { toFun := fun x => ζ i ^ (c * Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change ζ i ^ (c * (Multiplicative.toAdd x + Multiplicative.toAdd y)).val = _
        rw [mul_add, hζ_zmod_add] }
  let χ : ι' → (G →* ℂ) := fun a =>
    { toFun := fun g => ∏ i : ι, coordChar i (a i) (φ g i)
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Pi.mul_apply, ← Finset.prod_mul_distrib] }
  refine ⟨ι', inferInstance, χ, fun σ₀ σ => ?_⟩
  have hinv_eq : ∀ (a : ι'), (χ a σ₀)⁻¹ * χ a σ = ∏ i : ι, coordChar i (a i) (φ (σ₀⁻¹ * σ) i) := by
    intro a
    have hne0 : χ a σ₀ ≠ 0 := by
      change (∏ i : ι, ζ i ^ (a i * Multiplicative.toAdd (φ σ₀ i)).val) ≠ 0
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Complex.exp_ne_zero _)
    have hmul : χ a σ₀ * (∏ i : ι, coordChar i (a i) (φ (σ₀⁻¹ * σ) i)) = χ a σ := by
      change χ a σ₀ * χ a (σ₀⁻¹ * σ) = χ a σ
      rw [← map_mul, mul_inv_cancel_left]
    exact (inv_mul_eq_iff_eq_mul₀ hne0).mpr hmul.symm
  simp_rw [hinv_eq]
  rw [← Fintype.prod_sum (fun i c => coordChar i c (φ (σ₀⁻¹ * σ) i))]
  by_cases hEq : σ = σ₀
  · subst hEq
    rw [if_pos rfl, inv_mul_cancel, hcardG]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hneZ i
    simp [coordChar, ZMod.card]
  · rw [if_neg hEq]
    have hne1 : φ (σ₀⁻¹ * σ) ≠ 1 := fun h1 =>
      hEq ((inv_mul_eq_one.mp (φ.injective (h1.trans (map_one φ).symm))).symm)
    have hex_i : ∃ i : ι, φ (σ₀⁻¹ * σ) i ≠ 1 := by
      by_contra hall; push Not at hall; apply hne1; ext i; exact hall i
    obtain ⟨i₀, hi₀⟩ := hex_i
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have := hneZ i₀
    let x : ZMod (m i₀) := Multiplicative.toAdd (φ (σ₀⁻¹ * σ) i₀)
    have hx0 : x ≠ 0 := fun h0 => hi₀ (Multiplicative.toAdd.injective (by simpa [x] using h0))
    have hx_val_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0)
    have hx_val_lt : x.val < m i₀ := ZMod.val_lt x
    let w : ℂ := ζ i₀ ^ x.val
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      dsimp only [w] at hw1
      rw [hζ_pow, Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨n, hn⟩
      have hmi0 : (m i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hmi_pos i₀).ne'
      have h2pi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have h1 : (x.val : ℂ) = (n : ℂ) * (m i₀ : ℂ) := by
        have h2 : 2 * Real.pi * Complex.I * (x.val : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) * (m i₀ : ℂ) := by
          exact (div_eq_iff hmi0).mp hn
        have h3 : 2 * Real.pi * Complex.I * (x.val : ℂ) = 2 * Real.pi * Complex.I * ((n : ℂ) * (m i₀ : ℂ)) := by
          rw [h2]; ring
        exact mul_left_cancel₀ h2pi0 h3
      have hZ : (x.val : ℤ) = n * (m i₀ : ℤ) := by exact_mod_cast h1
      have hdvd : (m i₀ : ℤ) ∣ (x.val : ℤ) := ⟨n, by linarith⟩
      have hdvdN : m i₀ ∣ x.val := Int.ofNat_dvd.mp hdvd
      have hle : m i₀ ≤ x.val := Nat.le_of_dvd hx_val_pos hdvdN
      omega
    have hw_pow : w ^ m i₀ = 1 := by
      dsimp only [w]
      rw [← pow_mul, mul_comm, pow_mul, hζ_mi, one_pow]
    have hsum_eq : ∑ c : ZMod (m i₀), coordChar i₀ c (φ (σ₀⁻¹ * σ) i₀) =
        ∑ k ∈ Finset.range (m i₀), w ^ k := by
      have hterm : ∀ c : ZMod (m i₀), coordChar i₀ c (φ (σ₀⁻¹ * σ) i₀) = w ^ c.val := fun c => by
        change ζ i₀ ^ (c * x).val = (ζ i₀ ^ x.val) ^ c.val
        rw [ZMod.val_mul, ← pow_mul]
        have hdiv := Nat.div_add_mod (c.val * x.val) (m i₀)
        have h1 : ζ i₀ ^ (c.val * x.val) =
            ζ i₀ ^ (m i₀ * ((c.val * x.val) / m i₀) + (c.val * x.val) % m i₀) :=
          congrArg (ζ i₀ ^ ·) hdiv.symm
        rw [mul_comm x.val c.val, h1, pow_add, pow_mul, hζ_mi, one_pow, one_mul]
      simp_rw [hterm]
      refine Finset.sum_bij (fun c _ => c.val) (fun c _ => Finset.mem_range.mpr (ZMod.val_lt c))
        (fun a _ b _ hab => ZMod.val_injective (m i₀) hab)
        (fun k hk => ⟨(k : ZMod (m i₀)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ => rfl)
    rw [hsum_eq]
    have hgeom := geom_sum_mul w (m i₀)
    rw [hw_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

end Helpers

/-- Genuine CM even-degree Brumer-Stark Conjecture over higher-degree totally real base fields
`2 < [k : ℚ]` (`k` totally real and `K` totally complex). -/
def H1 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], 2 < Module.finrank ℚ k →
    (∀ v : InfinitePlace k, v.IsReal) →
    (∀ w : InfinitePlace K, w.IsComplex) →
    (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Even (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
    ∀ Z : (K ≃ₐ[k] K) → ℂ → ℂ, IsPartialZeta k K S Z →
    ∀ n : (K ≃ₐ[k] K) → ℤ, (∀ σ, (Units.torsionOrder K : ℂ) * Z σ 0 = n σ) →
    ∀ I : FractionalIdeal (𝓞 K)⁰ K, I ≠ 0 → I ≠ 1 →
      (∃ v : HeightOneSpectrum (𝓞 K),
        (∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
          (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ≠ 0) →
      ∃ ε : K, (∀ φ : K →+* ℂ, ‖φ ε‖ = 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 K),
          FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ ε) =
            ∑ σ : K ≃ₐ[k] K, n σ * FractionalIdeal.count K
              (HeightOneSpectrum.equivOfRingEquiv (res k K σ).toRingEquiv v) I) ∧
        AbelianRootExtension k K ε (Units.torsionOrder K)

/-- Non-CM vanishing at `s = 0` of every `S`-imprimitive abelian L-function `L_S(s, χ)` when
`2 < [k : ℚ]` and either `k` has a complex place or `K` has a real place. -/
def H2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    [IsGalois k K], 2 < Module.finrank ℚ k →
    ((∃ v : InfinitePlace k, v.IsComplex) ∨ (∃ w : InfinitePlace K, w.IsReal)) →
    (∀ σ τ : K ≃ₐ[k] K, σ * τ = τ * σ) →
    Even (Nat.card (K ≃ₐ[k] K)) →
    ∀ S : Finset (Ideal (𝓞 k)),
      (∀ p ∈ S, p.IsPrime ∧ p ≠ ⊥) →
      (∀ p : Ideal (𝓞 k), p.IsPrime → p ≠ ⊥ → IsRamified k K p → p ∈ S) →
      2 ≤ Fintype.card (InfinitePlace k) + S.card →
      ∀ χ : (K ≃ₐ[k] K) →* ℂ,
        ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | s ≠ 1} →
          (∀ s : ℂ, 1 < s.re →
            F s = ∏' p : HeightOneSpectrum (𝓞 k),
              (1 - (if p.asIdeal ∈ S then 0 else χ (frob k K p.asIdeal)) *
                (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹) →
          F 0 = 0

theorem main : H1 → H2 → OMA.R_wp_brumer_stark_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k K _ _ _ _ _ _ hdim hab heven S hS_prime hS_ram hS_card Z hZ n hn I hI0 hI1 hne0
  by_cases hCM : (∀ v : InfinitePlace k, v.IsReal) ∧ (∀ w : InfinitePlace K, w.IsComplex)
  · exact h1 k K hdim hCM.1 hCM.2 hab heven S hS_prime hS_ram hS_card Z hZ n hn I hI0 hI1 hne0
  · exfalso
    have hnonCM : (∃ v : InfinitePlace k, v.IsComplex) ∨ (∃ w : InfinitePlace K, w.IsReal) := by
      by_cases hk : ∀ v : InfinitePlace k, v.IsReal
      · right
        have hK : ¬ ∀ w : InfinitePlace K, w.IsComplex := fun h => hCM ⟨hk, h⟩
        push Not at hK
        obtain ⟨w, hw⟩ := hK
        exact ⟨w, (InfinitePlace.not_isComplex_iff_isReal (w := w)).mp hw⟩
      · left
        push Not at hk
        obtain ⟨v, hv⟩ := hk
        exact ⟨v, (InfinitePlace.not_isReal_iff_isComplex (w := v)).mp hv⟩
    let : CommGroup (K ≃ₐ[k] K) := { (inferInstance : Group (K ≃ₐ[k] K)) with mul_comm := hab }
    obtain ⟨ι', _, χ, horth⟩ := finite_abelian_fourier_orthogonality (K ≃ₐ[k] K)
    have hF0 : ∀ a : ι', ∑ σ : K ≃ₐ[k] K, χ a σ * Z σ 0 = 0 := by
      intro a
      let Fa : ℂ → ℂ := fun s => ∑ σ : K ≃ₐ[k] K, χ a σ * Z σ s
      have hFa_diff : DifferentiableOn ℂ Fa {s : ℂ | s ≠ 1} :=
        DifferentiableOn.fun_sum fun σ _ => (hZ σ).1.const_mul (χ a σ)
      have hFa_euler : ∀ s : ℂ, 1 < s.re →
          Fa s = ∏' p : HeightOneSpectrum (𝓞 k),
            (1 - (if p.asIdeal ∈ S then 0 else χ a (frob k K p.asIdeal)) *
              (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
        intro s hs
        dsimp only [Fa]
        have hsub : ∑ σ : K ≃ₐ[k] K, χ a σ * Z σ s =
            ∑ σ : K ≃ₐ[k] K, χ a σ * partialZetaSeries k K S σ s :=
          Finset.sum_congr rfl fun σ _ => by rw [(hZ σ).2 s hs]
        rw [hsub]
        exact sum_chi_partialZeta_eq_euler k K S hS_prime (χ a) s hs
      exact h2 k K hdim hnonCM hab heven S hS_prime hS_ram hS_card (χ a) Fa hFa_diff hFa_euler
    have hZ0 : ∀ σ₀ : K ≃ₐ[k] K, Z σ₀ 0 = 0 := by
      intro σ₀
      have hcard0 : (Fintype.card (K ≃ₐ[k] K) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hsum : (Fintype.card (K ≃ₐ[k] K) : ℂ) * Z σ₀ 0 = 0 := by
        have h1' : ∑ a : ι', (χ a σ₀)⁻¹ * (∑ σ : K ≃ₐ[k] K, χ a σ * Z σ 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hF0 a, mul_zero]
        simp_rw [Finset.mul_sum] at h1'
        rw [Finset.sum_comm] at h1'
        have hinner : ∀ σ : K ≃ₐ[k] K,
            ∑ a : ι', (χ a σ₀)⁻¹ * (χ a σ * Z σ 0) =
              (if σ = σ₀ then (Fintype.card (K ≃ₐ[k] K) : ℂ) else 0) * Z σ 0 := by
          intro σ
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, horth σ₀ σ]
        simp_rw [hinner] at h1'
        simpa using h1'
      exact (mul_eq_zero.mp hsum).resolve_left hcard0
    have hn0 : ∀ σ : K ≃ₐ[k] K, n σ = 0 := fun σ => by
      have h := hn σ
      rw [hZ0 σ, mul_zero] at h
      exact Int.cast_eq_zero.mp h.symm
    obtain ⟨v, hv⟩ := hne0
    exact hv (Finset.sum_eq_zero fun σ _ => by rw [hn0 σ, zero_mul])

end OMA.R_wp_brumer_stark_conjecture_R1_H2_R1_H2_R1
