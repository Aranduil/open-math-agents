import OMAReductions.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension

/-
Reduction `wp-artin-conjecture-l-functions.R1.H1.R1.H2.R1.H1.R1`:
Reduces abelian Artin holomorphy over number fields `K` with `[K : ℚ] ≤ 2` to:
- `H1`: the Kronecker-Weber theorem (every finite abelian Galois extension of `ℚ` embeds into
  a cyclotomic field `ℚ(ζ_n)`), and
- `H2`: abelian Artin holomorphy over quadratic number fields `[K : ℚ] = 2`.

Inside `theorem main` we prove unconditionally in Lean 4:
1. Canonical identification `ℚ ≃ₐ[ℚ] K`, `ℤ ≃+* 𝓞 K`, and `Nat.Primes ≃ HeightOneSpectrum (𝓞 K)`
   preserving `Ideal.absNorm` whenever `Module.finrank ℚ K = 1`.
2. Existence of primes above and Frobenius automorphisms (`IsFrobeniusAt`) in any finite Galois
   extension of number fields via `Ideal.Quotient.stabilizerHom_surjective` and
   `FiniteField.frobeniusAlgEquivOfAlgebraic`.
3. Cyclotomic Artin reciprocity and the conductor-ramification theorem: passing to the conductor
   field `ℚ(ζ_d)` of the induced Dirichlet character `ψ` with primitive character `ψ₀`, every
   prime `p ∤ d` is unramified in `M` with `χ(Frob_p) = ψ₀(p)`, while every prime `p ∣ d`
   ramifies in `M` (via inertia in `ℚ(ζ_d) / ℚ(ζ_{d/p^e})` and primitivity of `ψ₀`), so every
   local Artin Euler factor matches `(1 - ψ₀(p) p^{-s})⁻¹`.
4. Identification of the Artin Euler product with `DirichletCharacter.LFunction ψ₀` on `1 < s.re`
   and entirety via `DirichletCharacter.differentiable_LFunction`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1_H1_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions
open scoped Pointwise

section Helpers

private lemma isScalarTower_rat (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] : IsScalarTower ℚ K M :=
  IsScalarTower.of_algebraMap_eq fun q => by
    have h1 : algebraMap ℚ K q = (q : K) := rfl
    have h2 : algebraMap ℚ M q = (q : M) := rfl
    rw [h1, h2, map_ratCast]

private lemma algebraMap_rat_surjective_of_finrank_eq_one (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) : Function.Surjective (algebraMap ℚ K) := by
  have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
  have hfin : Module.finrank ℚ ℚ = Module.finrank ℚ K := by rw [Module.finrank_self, hdim]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj

private noncomputable def ratRingEquiv (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) : ℚ ≃+* K :=
  RingEquiv.ofBijective (algebraMap ℚ K)
    ⟨(algebraMap ℚ K).injective, algebraMap_rat_surjective_of_finrank_eq_one K hdim⟩

private lemma int_algebraMap_ringOfIntegers_surjective (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) : Function.Surjective (algebraMap ℤ (𝓞 K)) := by
  intro x
  obtain ⟨q, hq⟩ := algebraMap_rat_surjective_of_finrank_eq_one K hdim (x : K)
  have hint : IsIntegral ℤ q := by
    have hx : IsIntegral ℤ (x : K) := x.2
    rw [← hq] at hx
    exact (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hx
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨n, Subtype.ext ?_⟩
  change algebraMap ℤ K n = (x : K)
  rw [← hq, ← hn]
  simp

private noncomputable def intEquivRingOfIntegers (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) : ℤ ≃+* 𝓞 K :=
  RingEquiv.ofBijective (algebraMap ℤ (𝓞 K))
    ⟨RingHom.injective_int _, int_algebraMap_ringOfIntegers_surjective K hdim⟩

private lemma intEquivRingOfIntegers_apply (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) (n : ℤ) :
    intEquivRingOfIntegers K hdim n = algebraMap ℤ (𝓞 K) n := rfl

private lemma span_prime_isPrime_int (p : Nat.Primes) :
    (Ideal.span {(p.val : ℤ)}).IsPrime := by
  rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr p.prop.ne_zero)]
  exact Nat.prime_iff_prime_int.mp p.prop

private lemma span_prime_ne_bot_int (p : Nat.Primes) :
    Ideal.span {(p.val : ℤ)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact Int.natCast_ne_zero.mpr p.prop.ne_zero

private noncomputable def primeToHeightOne (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) (p : Nat.Primes) : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.map (intEquivRingOfIntegers K hdim).toRingHom (Ideal.span {(p.val : ℤ)})
  isPrime := by
    have : (Ideal.span {(p.val : ℤ)}).IsPrime := span_prime_isPrime_int p
    exact Ideal.map_isPrime_of_equiv (intEquivRingOfIntegers K hdim)
  ne_bot := by
    intro h
    have h0 := congrArg (Ideal.comap (intEquivRingOfIntegers K hdim : ℤ →+* 𝓞 K)) h
    change Ideal.comap (intEquivRingOfIntegers K hdim)
        (Ideal.map (intEquivRingOfIntegers K hdim) (Ideal.span {(p.val : ℤ)})) =
      Ideal.comap (intEquivRingOfIntegers K hdim) ⊥ at h0
    rw [Ideal.comap_map_of_bijective _ (intEquivRingOfIntegers K hdim).bijective,
      Ideal.comap_bot_of_injective _ (intEquivRingOfIntegers K hdim).injective] at h0
    exact span_prime_ne_bot_int p h0

private lemma primeToHeightOne_asIdeal (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) (p : Nat.Primes) :
    (primeToHeightOne K hdim p).asIdeal =
      Ideal.span {(intEquivRingOfIntegers K hdim (p.val : ℤ))} := by
  simp [primeToHeightOne, Ideal.map_span]

private lemma primeToHeightOne_comap_int (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) (p : Nat.Primes) :
    (primeToHeightOne K hdim p).asIdeal.comap (algebraMap ℤ (𝓞 K)) = Ideal.span {(p.val : ℤ)} := by
  change (Ideal.map (intEquivRingOfIntegers K hdim).toRingHom (Ideal.span {(p.val : ℤ)})).comap
      (intEquivRingOfIntegers K hdim).toRingHom = Ideal.span {(p.val : ℤ)}
  exact Ideal.comap_map_of_bijective _ (intEquivRingOfIntegers K hdim).bijective

private lemma primeToHeightOne_bijective (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) : Function.Bijective (primeToHeightOne K hdim) := by
  constructor
  · intro p₁ p₂ h
    have h1 := congrArg (fun I : HeightOneSpectrum (𝓞 K) =>
      I.asIdeal.comap (algebraMap ℤ (𝓞 K))) h
    rw [primeToHeightOne_comap_int, primeToHeightOne_comap_int] at h1
    have hdvd1 : (p₁.val : ℤ) ∣ (p₂.val : ℤ) :=
      Ideal.mem_span_singleton.mp (h1 ▸ Ideal.subset_span (Set.mem_singleton _))
    have hdvd2 : (p₂.val : ℤ) ∣ (p₁.val : ℤ) :=
      Ideal.mem_span_singleton.mp (h1.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    have hn1 : p₁.val ∣ p₂.val := Int.ofNat_dvd.mp hdvd1
    have hn2 : p₂.val ∣ p₁.val := Int.ofNat_dvd.mp hdvd2
    exact Subtype.ext (Nat.dvd_antisymm hn1 hn2)
  · intro P
    let I : Ideal ℤ := P.asIdeal.comap (intEquivRingOfIntegers K hdim)
    have hIp : I.IsPrime := Ideal.IsPrime.comap _
    have hIbot : I ≠ ⊥ := by
      intro h
      have h0 : P.asIdeal = ⊥ := by
        have := congrArg (Ideal.map (intEquivRingOfIntegers K hdim)) h
        change Ideal.map (intEquivRingOfIntegers K hdim)
            (Ideal.comap (intEquivRingOfIntegers K hdim) P.asIdeal) =
          Ideal.map (intEquivRingOfIntegers K hdim) ⊥ at this
        rw [Ideal.map_comap_of_surjective _ (intEquivRingOfIntegers K hdim).surjective,
          Ideal.map_bot] at this
        exact this
      exact P.ne_bot h0
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at ha
      simp only [Ideal.submodule_span_eq, Ideal.span_singleton_zero] at ha
      exact hIbot ha
    have hap : Prime a := by
      rw [ha] at hIp
      exact (Ideal.span_singleton_prime ha0).mp hIp
    have hnatp : a.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hap
    refine ⟨⟨a.natAbs, hnatp⟩, ?_⟩
    apply HeightOneSpectrum.ext
    change Ideal.map (intEquivRingOfIntegers K hdim) (Ideal.span {(a.natAbs : ℤ)}) =
      P.asIdeal
    have hspan : Ideal.span {(a.natAbs : ℤ)} = I := by
      rw [ha]
      exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs a).symm
    rw [hspan]
    exact Ideal.map_comap_of_surjective (intEquivRingOfIntegers K hdim)
      (intEquivRingOfIntegers K hdim).surjective P.asIdeal

private noncomputable def primesEquivHeightOne (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) : Nat.Primes ≃ HeightOneSpectrum (𝓞 K) :=
  Equiv.ofBijective (primeToHeightOne K hdim) (primeToHeightOne_bijective K hdim)

private lemma absNorm_primeToHeightOne (K : Type) [Field K] [NumberField K]
    (hdim : Module.finrank ℚ K = 1) (p : Nat.Primes) :
    Ideal.absNorm (primeToHeightOne K hdim p).asIdeal = p.val := by
  rw [Ideal.absNorm_apply]
  change Nat.card (𝓞 K ⧸ (primeToHeightOne K hdim p).asIdeal) = p.val
  let eQ : (ℤ ⧸ Ideal.span {(p.val : ℤ)}) ≃+* (𝓞 K ⧸ (primeToHeightOne K hdim p).asIdeal) :=
    Ideal.quotientEquiv (Ideal.span {(p.val : ℤ)}) (primeToHeightOne K hdim p).asIdeal
      (intEquivRingOfIntegers K hdim) rfl
  rw [← Nat.card_congr eQ.toEquiv]
  have : Fact p.val.Prime := ⟨p.prop⟩
  exact Int.card_ideal_quot p.val

private noncomputable def galRatEquivGalK (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M]
    (hdim : Module.finrank ℚ K = 1) : (M ≃ₐ[ℚ] M) ≃* (M ≃ₐ[K] M) :=
  letI : IsScalarTower ℚ K M := isScalarTower_rat K M
  { toFun := fun σ =>
      { σ.toRingEquiv with
        commutes' := fun k => by
          obtain ⟨q, rfl⟩ := algebraMap_rat_surjective_of_finrank_eq_one K hdim k
          change σ (algebraMap K M (algebraMap ℚ K q)) = algebraMap K M (algebraMap ℚ K q)
          rw [← IsScalarTower.algebraMap_apply ℚ K M]
          exact σ.commutes q }
    invFun := fun σ =>
      { σ.toRingEquiv with
        commutes' := fun q => by
          change σ (algebraMap ℚ M q) = algebraMap ℚ M q
          rw [IsScalarTower.algebraMap_apply ℚ K M]
          exact σ.commutes (algebraMap ℚ K q) }
    left_inv := fun σ => by ext x; rfl
    right_inv := fun σ => by ext x; rfl
    map_mul' := fun σ τ => by ext x; rfl }

private lemma isGalois_rat_of_finrank_eq_one (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (hdim : Module.finrank ℚ K = 1) : IsGalois ℚ M := by
  have : IsScalarTower ℚ K M := isScalarTower_rat K M
  have hnorm : Normal ℚ M := by
    have : Algebra.IsAlgebraic ℚ M := Algebra.IsAlgebraic.of_finite ℚ M
    refine ⟨fun x => ?_⟩
    have hsplitK : ((minpoly K x).map (algebraMap K M)).Splits :=
      Normal.splits (F := K) (K := M) inferInstance x
    let eK : ℚ ≃+* K := ratRingEquiv K hdim
    have hirr : Irreducible ((minpoly ℚ x).map (algebraMap ℚ K)) := by
      have hmin_irr : Irreducible (minpoly ℚ x) := minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
      refine ⟨fun hu => hmin_irr.not_isUnit ?_, fun a b hab => ?_⟩
      · have h1 := hu.map (Polynomial.mapRingHom eK.symm.toRingHom)
        have hcomp : Polynomial.map eK.symm.toRingHom ((minpoly ℚ x).map (algebraMap ℚ K)) = minpoly ℚ x := by
          rw [Polynomial.map_map]
          have : eK.symm.toRingHom.comp (algebraMap ℚ K) = RingHom.id ℚ := RingHom.ext fun q => eK.symm_apply_apply q
          rw [this, Polynomial.map_id]
        rwa [← hcomp]
      · have hback : minpoly ℚ x = a.map eK.symm.toRingHom * b.map eK.symm.toRingHom := by
          have h1 := congrArg (Polynomial.map eK.symm.toRingHom) hab
          rw [Polynomial.map_map, Polynomial.map_mul] at h1
          have : eK.symm.toRingHom.comp (algebraMap ℚ K) = RingHom.id ℚ := RingHom.ext fun q => eK.symm_apply_apply q
          rwa [this, Polynomial.map_id] at h1
        rcases hmin_irr.isUnit_or_isUnit hback with ha | hb
        · left
          have h1 := ha.map (Polynomial.mapRingHom (algebraMap ℚ K))
          have : (a.map eK.symm.toRingHom).map (algebraMap ℚ K) = a := by
            rw [Polynomial.map_map]
            have : (algebraMap ℚ K).comp eK.symm.toRingHom = RingHom.id K := RingHom.ext fun k => eK.apply_symm_apply k
            rw [this, Polynomial.map_id]
          rwa [← this]
        · right
          have h1 := hb.map (Polynomial.mapRingHom (algebraMap ℚ K))
          have : (b.map eK.symm.toRingHom).map (algebraMap ℚ K) = b := by
            rw [Polynomial.map_map]
            have : (algebraMap ℚ K).comp eK.symm.toRingHom = RingHom.id K := RingHom.ext fun k => eK.apply_symm_apply k
            rw [this, Polynomial.map_id]
          rwa [← this]
    have haeval : Polynomial.aeval x ((minpoly ℚ x).map (algebraMap ℚ K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      exact minpoly.aeval ℚ x
    have hmon : ((minpoly ℚ x).map (algebraMap ℚ K)).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
    have hmin : minpoly K x = (minpoly ℚ x).map (algebraMap ℚ K) :=
      (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm
    have heq : Polynomial.map (algebraMap ℚ M) (minpoly ℚ x) =
        Polynomial.map (algebraMap K M) (minpoly K x) := by
      rw [hmin, Polynomial.map_map]
      congr 1
      ext q
      exact IsScalarTower.algebraMap_apply ℚ K M q
    rw [heq]
    exact hsplitK
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

private lemma exists_frobenius_at_prime (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) [hq : q.IsPrime]
    (hcomap : q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal) :
    ∃ σ : M ≃ₐ[K] M, IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) := by
  classical
  have : q.LiesOver p.asIdeal := ⟨hcomap.symm⟩
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q p.asIdeal
  have : IsGaloisGroup (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing (M ≃ₐ[K] M) (𝓞 K) (𝓞 M) K M
  have : Algebra.IsInvariant (𝓞 K) (𝓞 M) (M ≃ₐ[K] M) := inferInstance
  have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have : Finite (𝓞 M ⧸ q) := by
    have hq0 : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q
    exact Ring.HasFiniteQuotients.finiteQuotient hq0
  let : Fintype (𝓞 K ⧸ p.asIdeal) := Fintype.ofFinite _
  let : Fintype (𝓞 M ⧸ q) := Fintype.ofFinite _
  let : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field q
  have hcard : Fintype.card (𝓞 K ⧸ p.asIdeal) = Ideal.absNorm p.asIdeal := by
    rw [Ideal.absNorm_apply]
    change Fintype.card (𝓞 K ⧸ p.asIdeal) = Nat.card (𝓞 K ⧸ p.asIdeal)
    exact (Nat.card_eq_fintype_card).symm
  let frob : (𝓞 M ⧸ q) ≃ₐ[𝓞 K ⧸ p.asIdeal] (𝓞 M ⧸ q) :=
    FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ p.asIdeal) (𝓞 M ⧸ q)
  obtain ⟨⟨σ, hσstab⟩, hσfrob⟩ := Ideal.Quotient.stabilizerHom_surjective (M ≃ₐ[K] M) p.asIdeal q frob
  refine ⟨σ, fun x => ?_⟩
  have hqeq : Ideal.Quotient.mk q (σ • x) = (Ideal.Quotient.mk q x) ^ Ideal.absNorm p.asIdeal := by
    have h1 := congrArg (fun f : (𝓞 M ⧸ q) ≃ₐ[𝓞 K ⧸ p.asIdeal] (𝓞 M ⧸ q) =>
      f (Ideal.Quotient.mk q x)) hσfrob
    rw [Ideal.Quotient.stabilizerHom_apply] at h1
    change Ideal.Quotient.mk q (σ • x) = frob (Ideal.Quotient.mk q x) at h1
    rw [h1, ← hcard]
    rfl
  have hmem : σ • x - x ^ Ideal.absNorm p.asIdeal ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    exact hqeq
  refine ⟨σ • x - x ^ Ideal.absNorm p.asIdeal, hmem, ?_⟩
  change (algebraMap (𝓞 M) M) (σ • x - x ^ Ideal.absNorm p.asIdeal) =
    σ (algebraMap (𝓞 M) M x) - (algebraMap (𝓞 M) M x) ^ Ideal.absNorm p.asIdeal
  rw [map_sub, map_pow]
  rfl

private lemma isInInertia_iff_quot_eq {K M : Type} [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] (τ : M ≃ₐ[K] M) (q : Ideal (𝓞 M)) :
    IsInInertia τ q ↔ ∀ x : 𝓞 M, τ • x - x ∈ q := by
  constructor
  · intro h x
    obtain ⟨y, hy, heq⟩ := h x
    have hyx : y = τ • x - x := Subtype.ext (by
      change (y : M) = (algebraMap (𝓞 M) M) (τ • x - x)
      rw [map_sub]
      exact heq)
    rwa [← hyx]
  · intro h x
    refine ⟨τ • x - x, h x, ?_⟩
    change (algebraMap (𝓞 M) M) (τ • x - x) = τ (algebraMap (𝓞 M) M x) - algebraMap (𝓞 M) M x
    rw [map_sub]
    rfl

private lemma isFrobeniusAt_iff_quot_eq {K M : Type} [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] (σ : M ≃ₐ[K] M) (q : Ideal (𝓞 M)) (N : ℕ) :
    IsFrobeniusAt σ q N ↔ ∀ x : 𝓞 M, σ • x - x ^ N ∈ q := by
  constructor
  · intro h x
    obtain ⟨y, hy, heq⟩ := h x
    have hyx : y = σ • x - x ^ N := Subtype.ext (by
      change (y : M) = (algebraMap (𝓞 M) M) (σ • x - x ^ N)
      rw [map_sub, map_pow]
      exact heq)
    rwa [← hyx]
  · intro h x
    refine ⟨σ • x - x ^ N, h x, ?_⟩
    change (algebraMap (𝓞 M) M) (σ • x - x ^ N) =
      σ (algebraMap (𝓞 M) M x) - (algebraMap (𝓞 M) M x) ^ N
    rw [map_sub, map_pow]
    rfl

private lemma ramified_inertia_nontrivial (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [IsGalois ℚ M]
    (χ : (M ≃ₐ[K] M) →* ℂ) (hdim : Module.finrank ℚ K = 1)
    (d : ℕ) [NeZero d] (Ld : Type) [Field Ld] [NumberField Ld] [IsCyclotomicExtension {d} ℚ Ld]
    [Algebra M Ld] [IsScalarTower ℚ M Ld]
    (ψ₀ : DirichletCharacter ℂ d) (hψ₀_prim : ψ₀.IsPrimitive)
    (hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χ (galRatEquivGalK K M hdim (AlgEquiv.restrictNormalHom M σ)) =
        ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ))
    (p : Nat.Primes) (hpd : p.val ∣ d)
    (Q : Ideal (𝓞 Ld)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    ∃ τ : M ≃ₐ[K] M, IsInInertia τ (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) ∧ τ ≠ 1 := by
  classical
  have : IsGalois ℚ M := isGalois_rat_of_finrank_eq_one K M hdim
  have : IsGalois ℚ Ld := IsCyclotomicExtension.isGalois {d} ℚ Ld
  have : Fact p.val.Prime := ⟨p.prop⟩
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  let e : ℕ := d.factorization p.val
  have he_pos : 0 < e :=
    Nat.Prime.factorization_pos_of_dvd p.prop (NeZero.ne d) hpd
  let k : ℕ := e - 1
  have hk : k + 1 = e := Nat.sub_add_cancel he_pos
  let m : ℕ := d / p.val ^ e
  have hpe_dvd : p.val ^ e ∣ d := Nat.ordProj_dvd d p.val
  have hd_eq : d = p.val ^ (k + 1) * m := by
    rw [hk]
    exact (Nat.mul_div_cancel' hpe_dvd).symm
  have hm_ndvd : ¬ p.val ∣ m := by
    intro hdiv
    have hpe1 : p.val ^ (e + 1) ∣ d := by
      rw [pow_succ]
      have : p.val ^ e * m = d := Nat.mul_div_cancel' hpe_dvd
      rw [← this]
      exact mul_dvd_mul_left (p.val ^ e) hdiv
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization p.prop (NeZero.ne d)).mp hpe1
    omega
  have hm_dvd : m ∣ d := ⟨p.val ^ (k + 1), by rw [mul_comm, ← hd_eq]⟩
  have : NeZero m := ⟨fun h0 => hm_ndvd (h0 ▸ dvd_zero _)⟩
  have hm_lt : m < d := by
    have hgt : 1 < p.val ^ (k + 1) := one_lt_pow₀ p.prop.one_lt (Nat.succ_ne_zero k)
    calc m = 1 * m := (one_mul m).symm
      _ < p.val ^ (k + 1) * m := Nat.mul_lt_mul_of_pos_right hgt (NeZero.pos m)
      _ = d := hd_eq.symm
  have hnot_fac : ¬ ψ₀.FactorsThrough m := by
    intro hfac
    have hle : ψ₀.conductor ≤ m := Nat.sInf_le hfac
    rw [hψ₀_prim] at hle
    omega
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd] at hnot_fac
  have hex_u : ∃ u : (ZMod d)ˣ, ZMod.unitsMap hm_dvd u = 1 ∧ ψ₀ u ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hnot_fac fun u hu => by
      rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
      simpa [MulChar.coe_toUnitHom] using hall u hu
  obtain ⟨u, hu_ker, hu_ne⟩ := hex_u
  let τ₀ : Ld ≃ₐ[ℚ] Ld := (IsCyclotomicExtension.Rat.galEquivZMod d Ld).symm u
  let ζd : Ld := IsCyclotomicExtension.zeta d ℚ Ld
  have hζd : IsPrimitiveRoot ζd d := IsCyclotomicExtension.zeta_spec d ℚ Ld
  have hζm : IsPrimitiveRoot (ζd ^ (p.val ^ (k + 1))) m := hζd.pow (NeZero.pos d) hd_eq
  let Fm : IntermediateField ℚ Ld := IntermediateField.adjoin ℚ {ζd ^ (p.val ^ (k + 1))}
  have : IsCyclotomicExtension {m} ℚ Fm :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ Ld Fm hζm).mpr rfl
  have : IsGalois ℚ Fm := IsCyclotomicExtension.isGalois {m} ℚ Fm
  have hτ₀_fix : τ₀ ∈ Fm.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hres1 : τ₀.restrictNormal Fm = 1 := by
      apply (IsCyclotomicExtension.Rat.galEquivZMod m Fm).injective
      rw [map_one, IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply d Ld Fm hm_dvd τ₀]
      have hsymm : IsCyclotomicExtension.Rat.galEquivZMod d Ld τ₀ = u :=
        MulEquiv.apply_symm_apply _ u
      rw [hsymm]
      exact hu_ker
    intro x hx
    have h1 := congrArg (fun φ : Fm ≃ₐ[ℚ] Fm => algebraMap Fm Ld (φ ⟨x, hx⟩)) hres1
    change algebraMap Fm Ld (τ₀.restrictNormal Fm ⟨x, hx⟩) = algebraMap Fm Ld ⟨x, hx⟩ at h1
    rwa [AlgEquiv.restrictNormal_commutes τ₀ Fm ⟨x, hx⟩] at h1
  let τ₀F : Ld ≃ₐ[Fm] Ld :=
    { τ₀.toRingEquiv with
      commutes' := fun x => (IntermediateField.mem_fixingSubgroup_iff Fm τ₀).mp hτ₀_fix x x.2 }
  let Pm : Ideal (𝓞 Fm) := Q.comap (algebraMap (𝓞 Fm) (𝓞 Ld))
  have : Pm.IsPrime := Ideal.IsPrime.comap _
  have : Pm.LiesOver pZ := ⟨by
    change pZ = (Q.comap (algebraMap (𝓞 Fm) (𝓞 Ld))).comap (algebraMap ℤ (𝓞 Fm))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 Fm) (𝓞 Ld)).comp (algebraMap ℤ (𝓞 Fm)) = algebraMap ℤ (𝓞 Ld) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def Q pZ⟩
  have : Q.LiesOver Pm := ⟨rfl⟩
  have : Pm.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Pm pZ
  have : IsGalois Fm Ld := IsGalois.tower_top_of_isGalois ℚ Fm Ld
  have : IsGaloisGroup (Ld ≃ₐ[Fm] Ld) (𝓞 Fm) (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[Fm] Ld) (𝓞 Fm) (𝓞 Ld) Fm Ld
  have : IsGaloisGroup (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) ℚ Ld
  have : IsGaloisGroup (Fm ≃ₐ[ℚ] Fm) ℤ (𝓞 Fm) :=
    IsGaloisGroup.of_isFractionRing (Fm ≃ₐ[ℚ] Fm) ℤ (𝓞 Fm) ℚ Fm
  have hcard_mul : (Pm.primesOver (𝓞 Ld)).ncard *
      (Pm.ramificationIdxIn (𝓞 Ld) * Pm.inertiaDegIn (𝓞 Ld)) =
      Nat.card (Ld ≃ₐ[Fm] Ld) :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn Pm (𝓞 Ld) (Ld ≃ₐ[Fm] Ld)
  have hgal_card : Nat.card (Ld ≃ₐ[Fm] Ld) = p.val ^ k * (p.val - 1) := by
    rw [IsGalois.card_aut_eq_finrank]
    have hmul : Module.finrank ℚ Fm * Module.finrank Fm Ld = Module.finrank ℚ Ld :=
      Module.finrank_mul_finrank ℚ Fm Ld
    rw [IsCyclotomicExtension.Rat.finrank m Fm, IsCyclotomicExtension.Rat.finrank d Ld,
      hd_eq, Nat.totient_mul (Nat.Coprime.pow_left (k + 1)
        (p.prop.coprime_iff_not_dvd.mpr hm_ndvd)),
      Nat.totient_prime_pow p.prop (Nat.succ_pos k), Nat.succ_sub_one] at hmul
    have hpos : 0 < Nat.totient m := Nat.totient_pos.mpr (NeZero.pos m)
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  have hram : Pm.ramificationIdxIn (𝓞 Ld) = p.val ^ k * (p.val - 1) := by
    have hmul := Ideal.ramificationIdxIn_mul_ramificationIdxIn (p := pZ) Pm
      (Fm ≃ₐ[ℚ] Fm) (𝓞 Ld) (Ld ≃ₐ[ℚ] Ld) (Ld ≃ₐ[Fm] Ld)
    rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p.val Fm hm_ndvd, one_mul,
      IsCyclotomicExtension.Rat.ramificationIdxIn_eq d Ld hd_eq hm_ndvd] at hmul
    exact hmul
  have hram_pos : 0 < p.val ^ k * (p.val - 1) :=
    mul_pos (pow_pos p.prop.pos k) (Nat.sub_pos_of_lt p.prop.one_lt)
  have hnc_in : (Pm.primesOver (𝓞 Ld)).ncard * Pm.inertiaDegIn (𝓞 Ld) = 1 := by
    rw [hgal_card, hram] at hcard_mul
    have : (Pm.primesOver (𝓞 Ld)).ncard * Pm.inertiaDegIn (𝓞 Ld) * (p.val ^ k * (p.val - 1)) =
        1 * (p.val ^ k * (p.val - 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_right hram_pos this
  have hnc1 : (Pm.primesOver (𝓞 Ld)).ncard = 1 := Nat.eq_one_of_mul_eq_one_right hnc_in
  have hin1 : Pm.inertiaDegIn (𝓞 Ld) = 1 := Nat.eq_one_of_mul_eq_one_left hnc_in
  have hQ_stab : τ₀F • Q = Q := by
    obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp hnc1
    have hQmem : Q ∈ Pm.primesOver (𝓞 Ld) := ⟨inferInstance, inferInstance⟩
    have hτQmem : τ₀F • Q ∈ Pm.primesOver (𝓞 Ld) := by
      refine ⟨Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (Ld ≃ₐ[Fm] Ld) (𝓞 Ld) τ₀F), ⟨?_⟩⟩
      ext x
      change x ∈ Pm ↔ algebraMap (𝓞 Fm) (𝓞 Ld) x ∈ τ₀F • Q
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hfix : τ₀F⁻¹ • algebraMap (𝓞 Fm) (𝓞 Ld) x = algebraMap (𝓞 Fm) (𝓞 Ld) x := by
        apply Subtype.ext
        change τ₀F⁻¹ (algebraMap Fm Ld (x : Fm)) = algebraMap Fm Ld (x : Fm)
        exact τ₀F⁻¹.commutes (x : Fm)
      rw [hfix]
      rfl
    rw [hP₀, Set.mem_singleton_iff] at hQmem hτQmem
    exact hτQmem.trans hQmem.symm
  have hQ_in : ∀ x : 𝓞 Ld, τ₀ • x - x ∈ Q := by
    have hdeg1 : Q.inertiaDeg (𝓞 Fm) = 1 := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg Pm Q (Ld ≃ₐ[Fm] Ld), hin1]
    let : Field (𝓞 Fm ⧸ Pm) := Ideal.Quotient.field Pm
    let : Field (𝓞 Ld ⧸ Q) := Ideal.Quotient.field Q
    have hfin1 : Module.finrank (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := Pm) (q := Q), hdeg1]
    have hsurj : Function.Surjective (algebraMap (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Algebra.linearMap (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q))
        (by rw [Module.finrank_self, hfin1])).mp (algebraMap (𝓞 Fm ⧸ Pm) (𝓞 Ld ⧸ Q)).injective
    intro x
    obtain ⟨ybar, hybar⟩ := hsurj (Ideal.Quotient.mk Q x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    have hxy : x - algebraMap (𝓞 Fm) (𝓞 Ld) y ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hybar.symm
    have hτy : τ₀ • algebraMap (𝓞 Fm) (𝓞 Ld) y = algebraMap (𝓞 Fm) (𝓞 Ld) y := by
      apply Subtype.ext
      change τ₀ ((y : Fm) : Ld) = ((y : Fm) : Ld)
      exact (IntermediateField.mem_fixingSubgroup_iff Fm τ₀).mp hτ₀_fix ((y : Fm) : Ld) (y : Fm).2
    have hτmem : τ₀ • (x - algebraMap (𝓞 Fm) (𝓞 Ld) y) ∈ Q := by
      have : τ₀F • (x - algebraMap (𝓞 Fm) (𝓞 Ld) y) ∈ τ₀F • Q :=
        Ideal.smul_mem_pointwise_smul _ _ _ hxy
      rw [hQ_stab] at this
      exact this
    rw [smul_sub, hτy] at hτmem
    have hdiff : τ₀ • x - x =
        (τ₀ • x - algebraMap (𝓞 Fm) (𝓞 Ld) y) - (x - algebraMap (𝓞 Fm) (𝓞 Ld) y) := by ring
    rw [hdiff]
    exact Q.sub_mem hτmem hxy
  let τ : M ≃ₐ[K] M := galRatEquivGalK K M hdim (AlgEquiv.restrictNormalHom M τ₀)
  refine ⟨τ, ?_, ?_⟩
  · rw [isInInertia_iff_quot_eq]
    intro x
    change algebraMap (𝓞 M) (𝓞 Ld) (τ • x - x) ∈ Q
    have hcomm : algebraMap (𝓞 M) (𝓞 Ld) (τ • x) = τ₀ • algebraMap (𝓞 M) (𝓞 Ld) x := by
      apply Subtype.ext
      change algebraMap M Ld (τ₀.restrictNormal M (x : M)) = τ₀ (algebraMap M Ld (x : M))
      exact AlgEquiv.restrictNormal_commutes τ₀ M (x : M)
    rw [map_sub, hcomm]
    exact hQ_in (algebraMap (𝓞 M) (𝓞 Ld) x)
  · intro h1
    have hχ1 : χ τ = 1 := by rw [h1, map_one]
    have hχu : χ τ = ψ₀ u := by
      have h := hχ_resMd τ₀
      have hsymm : IsCyclotomicExtension.Rat.galEquivZMod d Ld τ₀ = u :=
        MulEquiv.apply_symm_apply _ u
      rw [hsymm] at h
      exact h
    exact hu_ne (hχu.symm.trans hχ1)

private lemma unramified_inertia_triv_and_frob (K M : Type) [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    [IsGalois ℚ M]
    (χ : (M ≃ₐ[K] M) →* ℂ) (hdim : Module.finrank ℚ K = 1)
    (d : ℕ) [NeZero d] (Ld : Type) [Field Ld] [NumberField Ld] [IsCyclotomicExtension {d} ℚ Ld]
    [Algebra M Ld] [IsScalarTower ℚ M Ld]
    (ψ₀ : DirichletCharacter ℂ d)
    (hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χ (galRatEquivGalK K M hdim (AlgEquiv.restrictNormalHom M σ)) =
        ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ))
    (p : Nat.Primes) (hpd : ¬ p.val ∣ d)
    (Q : Ideal (𝓞 Ld)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p.val : ℤ)})] :
    (∀ τ : M ≃ₐ[K] M, IsInInertia τ (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) → τ = 1) ∧
    ∃ σ : M ≃ₐ[K] M,
      IsFrobeniusAt σ (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))) p.val ∧ χ σ = ψ₀ p.val := by
  classical
  have : IsGalois ℚ M := isGalois_rat_of_finrank_eq_one K M hdim
  have : IsGalois ℚ Ld := IsCyclotomicExtension.isGalois {d} ℚ Ld
  have : IsGalois M Ld := IsGalois.tower_top_of_isGalois ℚ M Ld
  have : Fact p.val.Prime := ⟨p.prop⟩
  let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp p.prop).irreducible
  let q : Ideal (𝓞 M) := Q.comap (algebraMap (𝓞 M) (𝓞 Ld))
  have : q.IsPrime := Ideal.IsPrime.comap _
  have : q.LiesOver pZ := ⟨by
    change pZ = (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))).comap (algebraMap ℤ (𝓞 M))
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 M) (𝓞 Ld)).comp (algebraMap ℤ (𝓞 M)) = algebraMap ℤ (𝓞 Ld) :=
      RingHom.ext fun z => by simp
    rw [hcomp]
    exact Ideal.over_def Q pZ⟩
  have : Q.LiesOver q := ⟨rfl⟩
  have : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q pZ
  have : IsGaloisGroup (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[ℚ] Ld) ℤ (𝓞 Ld) ℚ Ld
  have : IsGaloisGroup (Ld ≃ₐ[M] Ld) (𝓞 M) (𝓞 Ld) :=
    IsGaloisGroup.of_isFractionRing (Ld ≃ₐ[M] Ld) (𝓞 M) (𝓞 Ld) M Ld
  let eGal : (M ≃ₐ[ℚ] M) ≃* (M ≃ₐ[K] M) := galRatEquivGalK K M hdim
  let resMd : (Ld ≃ₐ[ℚ] Ld) →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hcop : p.val.Coprime d := p.prop.coprime_iff_not_dvd.mpr hpd
  have hζd := IsCyclotomicExtension.zeta_spec d ℚ Ld
  have hζd_mod : IsPrimitiveRoot (Ideal.Quotient.mk Q hζd.toInteger) d := by
    refine ⟨?_, ?_⟩
    · rw [← map_pow, hζd.toInteger_isPrimitiveRoot.pow_eq_one, map_one]
    · intro l hl
      by_contra hndvd
      have hne1 : hζd.toInteger ^ l ≠ 1 :=
        mt (hζd.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd l).mp hndvd
      have hpowd : (hζd.toInteger ^ l) ^ d = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζd.toInteger_isPrimitiveRoot.pow_eq_one, one_pow]
      have hdvd_d : hζd.toInteger ^ l - 1 ∣ (d : 𝓞 Ld) :=
        sub_one_dvd_natCast_of_pow_eq_one hpowd hne1
      have hmemQ : hζd.toInteger ^ l - 1 ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hl, sub_self]
      have hd_memQ : (d : 𝓞 Ld) ∈ Q := by
        obtain ⟨c, hc⟩ := hdvd_d
        rw [hc]
        exact Q.mul_mem_right c hmemQ
      have hd_mempZ : (d : ℤ) ∈ pZ := by
        rw [Ideal.over_def Q pZ]
        change algebraMap ℤ (𝓞 Ld) (d : ℤ) ∈ Q
        simpa using hd_memQ
      rw [Ideal.mem_span_singleton] at hd_mempZ
      exact hpd (Int.ofNat_dvd.mp hd_mempZ)
  have hinertia_Ld_triv : ∀ η : Ld ≃ₐ[ℚ] Ld, (∀ x : 𝓞 Ld, η • x - x ∈ Q) → η = 1 := by
    intro η hη
    apply (IsCyclotomicExtension.Rat.galEquivZMod d Ld).injective
    rw [map_one]
    have h1 : Ideal.Quotient.mk Q (η • hζd.toInteger) = Ideal.Quotient.mk Q hζd.toInteger := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hη hζd.toInteger
    rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq d Ld η
      hζd.toInteger_isPrimitiveRoot.pow_eq_one, map_pow] at h1
    have hpow : (Ideal.Quotient.mk Q hζd.toInteger) ^
        (IsCyclotomicExtension.Rat.galEquivZMod d Ld η).val.val =
        (Ideal.Quotient.mk Q hζd.toInteger) ^ (1 : ℕ) := by simpa using h1
    have hmod := (hζd_mod.isOfFinOrder (NeZero.ne d)).pow_inj_mod.mp hpow
    rw [← hζd_mod.eq_orderOf, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val,
      ZMod.cast_id, Nat.cast_one] at hmod
    exact Units.ext hmod
  constructor
  · intro τ hτ
    rw [isInInertia_iff_quot_eq] at hτ
    let τQ : M ≃ₐ[ℚ] M := eGal.symm τ
    let σL : Ld ≃ₐ[ℚ] Ld := AlgEquiv.liftNormal τQ Ld
    have hσL_res : resMd σL = τQ := by
      ext x
      apply (algebraMap M Ld).injective
      change algebraMap M Ld (σL.restrictNormal M x) = algebraMap M Ld (τQ x)
      rw [AlgEquiv.restrictNormal_commutes σL M x]
      exact AlgEquiv.liftNormal_commutes τQ Ld x
    let Q' : Ideal (𝓞 Ld) := σL • Q
    have hQ'_prime : Q'.IsPrime :=
      Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (Ld ≃ₐ[ℚ] Ld) (𝓞 Ld) σL)
    have hQ'_over : Q'.LiesOver q := by
      constructor
      ext x
      change x ∈ q ↔ algebraMap (𝓞 M) (𝓞 Ld) x ∈ σL • Q
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hinv : σL⁻¹ • algebraMap (𝓞 M) (𝓞 Ld) x =
          algebraMap (𝓞 M) (𝓞 Ld) (τ⁻¹ • x) := by
        apply Subtype.ext
        change σL⁻¹ (algebraMap M Ld (x : M)) = algebraMap M Ld ((eGal.symm τ)⁻¹ (x : M))
        have hres_inv : resMd σL⁻¹ = (eGal.symm τ)⁻¹ := by
          rw [map_inv, hσL_res]
        rw [← hres_inv]
        exact (AlgEquiv.restrictNormal_commutes σL⁻¹ M (x : M)).symm
      rw [hinv]
      have hτinv_q : ∀ y : 𝓞 M, τ⁻¹ • y - y ∈ q := by
        intro y
        have h1 := hτ (τ⁻¹ • y)
        have h2 : τ • (τ⁻¹ • y) = y := smul_inv_smul τ y
        rw [h2] at h1
        have : τ⁻¹ • y - y = -(y - τ⁻¹ • y) := by ring
        rw [this]
        exact q.neg_mem h1
      have hdiff := hτinv_q x
      constructor
      · intro hx
        change τ⁻¹ • x ∈ q
        have : τ⁻¹ • x = (τ⁻¹ • x - x) + x := by ring
        rw [this]
        exact q.add_mem hdiff hx
      · intro hx
        change τ⁻¹ • x ∈ q at hx
        have : x = τ⁻¹ • x - (τ⁻¹ • x - x) := by ring
        rw [this]
        exact q.sub_mem hx hdiff
    have : Q'.IsPrime := hQ'_prime
    have : Q'.LiesOver q := hQ'_over
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (G := Ld ≃ₐ[M] Ld) (p := q) Q' Q
    let gQ : Ld ≃ₐ[ℚ] Ld := g.restrictScalars ℚ
    let σ₁ : Ld ≃ₐ[ℚ] Ld := gQ * σL
    have hσ₁_stab : σ₁ • Q = Q := by
      change (gQ * σL) • Q = Q
      rw [mul_smul]
      exact hg
    have hσ₁_res : resMd σ₁ = τQ := by
      rw [map_mul, hσL_res]
      have hg1 : resMd gQ = 1 := by
        ext x
        apply (algebraMap M Ld).injective
        change algebraMap M Ld (gQ.restrictNormal M x) = algebraMap M Ld x
        rw [AlgEquiv.restrictNormal_commutes gQ M x]
        exact g.commutes x
      rw [hg1, one_mul]
    let φ : (𝓞 Ld ⧸ Q) ≃ₐ[𝓞 M ⧸ q] (𝓞 Ld ⧸ Q) :=
      { (Ideal.Quotient.stabilizerHom Q pZ (Ld ≃ₐ[ℚ] Ld) ⟨σ₁, hσ₁_stab⟩).toRingEquiv with
        commutes' := fun ybar => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
          change Ideal.Quotient.mk Q (σ₁ • algebraMap (𝓞 M) (𝓞 Ld) y) =
            Ideal.Quotient.mk Q (algebraMap (𝓞 M) (𝓞 Ld) y)
          have hcomm : σ₁ • algebraMap (𝓞 M) (𝓞 Ld) y = algebraMap (𝓞 M) (𝓞 Ld) (τ • y) := by
            apply Subtype.ext
            change σ₁ (algebraMap M Ld (y : M)) = algebraMap M Ld (τQ (y : M))
            rw [← hσ₁_res]
            exact (AlgEquiv.restrictNormal_commutes σ₁ M (y : M)).symm
          rw [hcomm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← map_sub]
          exact hτ y }
    obtain ⟨⟨δ, hδstab⟩, hδeq⟩ :=
      Ideal.Quotient.stabilizerHom_surjective (Ld ≃ₐ[M] Ld) q Q φ
    let δQ : Ld ≃ₐ[ℚ] Ld := δ.restrictScalars ℚ
    have hη_eq : δQ⁻¹ * σ₁ = 1 := by
      apply hinertia_Ld_triv
      intro x
      have h1 := congrArg (fun f : (𝓞 Ld ⧸ Q) ≃ₐ[𝓞 M ⧸ q] (𝓞 Ld ⧸ Q) =>
        f (Ideal.Quotient.mk Q x)) hδeq
      rw [Ideal.Quotient.stabilizerHom_apply] at h1
      have h2 : δ • x - σ₁ • x ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact h1
      have h2' : σ₁ • x - δ • x ∈ Q := by
        have : σ₁ • x - δ • x = -(δ • x - σ₁ • x) := by ring
        rw [this]
        exact Q.neg_mem h2
      have h3 : δ⁻¹ • (σ₁ • x - δ • x) ∈ δ⁻¹ • Q :=
        Ideal.smul_mem_pointwise_smul _ _ _ h2'
      have hδinv_stab : δ⁻¹ • Q = Q := by
        have := congrArg (fun I => δ⁻¹ • I) hδstab
        simpa [inv_smul_smul] using this.symm
      rw [hδinv_stab, smul_sub, inv_smul_smul] at h3
      exact h3
    have hσ₁_eq : σ₁ = δQ := (eq_of_inv_mul_eq_one hη_eq).symm
    have hτQ1 : τQ = 1 := by
      rw [← hσ₁_res, hσ₁_eq]
      ext x
      apply (algebraMap M Ld).injective
      change algebraMap M Ld (δQ.restrictNormal M x) = algebraMap M Ld x
      rw [AlgEquiv.restrictNormal_commutes δQ M x]
      exact δ.commutes x
    exact eGal.symm.injective (hτQ1.trans (map_one eGal.symm).symm)
  · have : Finite (ℤ ⧸ pZ) := Ring.HasFiniteQuotients.finiteQuotient (span_prime_ne_bot_int p)
    have : Finite (𝓞 Ld ⧸ Q) :=
      Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot (span_prime_ne_bot_int p) Q)
    let : Fintype (ℤ ⧸ pZ) := Fintype.ofFinite _
    let : Fintype (𝓞 Ld ⧸ Q) := Fintype.ofFinite _
    let : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
    let : Field (𝓞 Ld ⧸ Q) := Ideal.Quotient.field Q
    have hcard_pZ : Fintype.card (ℤ ⧸ pZ) = p.val := by
      rw [← Nat.card_eq_fintype_card, Int.card_ideal_quot]
    let frobLd : (𝓞 Ld ⧸ Q) ≃ₐ[ℤ ⧸ pZ] (𝓞 Ld ⧸ Q) :=
      FiniteField.frobeniusAlgEquivOfAlgebraic (ℤ ⧸ pZ) (𝓞 Ld ⧸ Q)
    obtain ⟨⟨σ₀, hσ₀stab⟩, hσ₀frob⟩ :=
      Ideal.Quotient.stabilizerHom_surjective (Ld ≃ₐ[ℚ] Ld) pZ Q frobLd
    have hσ₀_cong : ∀ x : 𝓞 Ld, σ₀ • x - x ^ p.val ∈ Q := by
      intro x
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      have h1 := congrArg (fun f : (𝓞 Ld ⧸ Q) ≃ₐ[ℤ ⧸ pZ] (𝓞 Ld ⧸ Q) =>
        f (Ideal.Quotient.mk Q x)) hσ₀frob
      rw [Ideal.Quotient.stabilizerHom_apply] at h1
      change Ideal.Quotient.mk Q (σ₀ • x) = frobLd (Ideal.Quotient.mk Q x) at h1
      rw [h1, ← hcard_pZ]
      rfl
    have hσ₀_unit : IsCyclotomicExtension.Rat.galEquivZMod d Ld σ₀ = ZMod.unitOfCoprime p.val hcop := by
      have h1 : Ideal.Quotient.mk Q (σ₀ • hζd.toInteger) =
          (Ideal.Quotient.mk Q hζd.toInteger) ^ p.val := by
        rw [← sub_eq_zero, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hσ₀_cong hζd.toInteger
      rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq d Ld σ₀
        hζd.toInteger_isPrimitiveRoot.pow_eq_one, map_pow] at h1
      have hmod := (hζd_mod.isOfFinOrder (NeZero.ne d)).pow_inj_mod.mp h1
      rw [← hζd_mod.eq_orderOf, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val,
        ZMod.cast_id] at hmod
      exact Units.ext (by simpa [ZMod.coe_unitOfCoprime] using hmod)
    let σ : M ≃ₐ[K] M := eGal (resMd σ₀)
    refine ⟨σ, ?_, ?_⟩
    · rw [isFrobeniusAt_iff_quot_eq]
      intro x
      change algebraMap (𝓞 M) (𝓞 Ld) (σ • x - x ^ p.val) ∈ Q
      have hcomm : algebraMap (𝓞 M) (𝓞 Ld) (σ • x) = σ₀ • algebraMap (𝓞 M) (𝓞 Ld) x := by
        apply Subtype.ext
        change algebraMap M Ld (σ₀.restrictNormal M (x : M)) = σ₀ (algebraMap M Ld (x : M))
        exact AlgEquiv.restrictNormal_commutes σ₀ M (x : M)
      rw [map_sub, map_pow, hcomm]
      exact hσ₀_cong (algebraMap (𝓞 M) (𝓞 Ld) x)
    · rw [hχ_resMd σ₀, hσ₀_unit, ZMod.coe_unitOfCoprime]

private lemma artin_of_cyclotomic_embedding
    (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (χ : (M ≃ₐ[K] M) →* ℂ) (hdim : Module.finrank ℚ K = 1)
    (hχinj : Function.Injective χ) (hχne : ∃ g, χ g ≠ 1)
    (f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ)
    (hf : ∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
      q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
      IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s : ℂ,
        ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
          f p s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
        ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) → f p s = 1))
    (n : ℕ) [NeZero n] (L : Type) [Field L] [NumberField L]
    [hLcyc : IsCyclotomicExtension {n} ℚ L] (ι : M →ₐ[ℚ] L) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s := by
  classical
  have : IsScalarTower ℚ K M := isScalarTower_rat K M
  have : IsGalois ℚ M := isGalois_rat_of_finrank_eq_one K M hdim
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {n} ℚ L
  let Fsub : IntermediateField ℚ L := ι.fieldRange
  let eF : M ≃ₐ[ℚ] Fsub := AlgEquiv.ofInjectiveField ι
  have : IsGalois ℚ Fsub := IsGalois.of_algEquiv eF
  let resF : (L ≃ₐ[ℚ] L) →* (Fsub ≃ₐ[ℚ] Fsub) := AlgEquiv.restrictNormalHom Fsub
  let eGal : (M ≃ₐ[ℚ] M) ≃* (M ≃ₐ[K] M) := galRatEquivGalK K M hdim
  let χF : (Fsub ≃ₐ[ℚ] Fsub) →* ℂ := χ.comp (eGal.toMonoidHom.comp eF.autCongr.symm.toMonoidHom)
  have hχFinj : Function.Injective χF :=
    hχinj.comp (eGal.injective.comp eF.autCongr.symm.injective)
  let χL : (L ≃ₐ[ℚ] L) →* ℂ := χF.comp resF
  let ψ : DirichletCharacter ℂ n :=
    MulChar.ofUnitHom (MonoidHom.toHomUnits (χL.comp (IsCyclotomicExtension.Rat.galEquivZMod n L).symm.toMonoidHom))
  have hψ_eval : ∀ σ : L ≃ₐ[ℚ] L, ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = χL σ := by
    intro σ
    change MulChar.ofUnitHom (MonoidHom.toHomUnits
        (χL.comp (IsCyclotomicExtension.Rat.galEquivZMod n L).symm.toMonoidHom))
        ((IsCyclotomicExtension.Rat.galEquivZMod n L σ : (ZMod n)ˣ) : ZMod n) = χL σ
    rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    change χL ((IsCyclotomicExtension.Rat.galEquivZMod n L).symm
        (IsCyclotomicExtension.Rat.galEquivZMod n L σ)) = χL σ
    rw [MulEquiv.symm_apply_apply]
  have hψ_ne_one : ψ ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ := hχne
    let gF : Fsub ≃ₐ[ℚ] Fsub := eF.autCongr (eGal.symm g)
    let σ : L ≃ₐ[ℚ] L := AlgEquiv.liftNormal gF L
    have hσ : resF σ = gF := by
      ext x
      change algebraMap Fsub L (σ.restrictNormal Fsub x) = algebraMap Fsub L (gF x)
      rw [AlgEquiv.restrictNormal_commutes σ Fsub x]
      exact AlgEquiv.liftNormal_commutes gF L x
    have hval : ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1 := by
      rw [h1]
      exact MulChar.one_apply (Units.isUnit (IsCyclotomicExtension.Rat.galEquivZMod n L σ))
    rw [hψ_eval] at hval
    have hχg : χL σ = χ g := by
      change χF (resF σ) = χ g
      rw [hσ]
      change χ (eGal (eF.autCongr.symm (eF.autCongr (eGal.symm g)))) = χ g
      rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
    exact hg (hχg.symm.trans hval)
  let d : ℕ := ψ.conductor
  have : NeZero d := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
  have hd_dvd : d ∣ n := DirichletCharacter.conductor_dvd_level ψ
  let ψ₀ : DirichletCharacter ℂ d := ψ.primitiveCharacter
  have hψ₀_prim : ψ₀.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive ψ
  have hψ₀_ne_one : ψ₀ ≠ 1 := by
    intro h1
    have hch := DirichletCharacter.changeLevel_primitiveCharacter ψ
    change (DirichletCharacter.changeLevel hd_dvd) ψ₀ = ψ at hch
    rw [h1, map_one] at hch
    exact hψ_ne_one hch.symm
  let ζn : L := IsCyclotomicExtension.zeta n ℚ L
  have hζn : IsPrimitiveRoot ζn n := IsCyclotomicExtension.zeta_spec n ℚ L
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
  have hζd : IsPrimitiveRoot (ζn ^ (n / d)) d :=
    hζn.pow (NeZero.pos n) (mul_comm d (n / d) ▸ hnd)
  let Ld : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζn ^ (n / d)}
  have : IsCyclotomicExtension {d} ℚ Ld :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin d ℚ L Ld hζd).mpr rfl
  have : IsGalois ℚ Ld := IsCyclotomicExtension.isGalois {d} ℚ Ld
  have : IsAbelianGalois ℚ Ld := IsCyclotomicExtension.isAbelianGalois {d} ℚ Ld
  have hF_le_Ld : Fsub ≤ Ld := by
    rw [← (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)).le_iff_le]
    change Ld.fixingSubgroup ≤ Fsub.fixingSubgroup
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hresLd : σ.restrictNormal Ld = 1 := by
      ext x
      change algebraMap Ld L (σ.restrictNormal Ld x) = algebraMap Ld L x
      rw [AlgEquiv.restrictNormal_commutes σ Ld x]
      exact (IntermediateField.mem_fixingSubgroup_iff Ld σ).mp hσ x x.2
    have hu1 : ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1 := by
      rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n L Ld hd_dvd σ, hresLd, map_one]
    have hψ1 : ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1 := by
      rw [← DirichletCharacter.changeLevel_primitiveCharacter ψ]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change ψ₀ ((ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n L σ) : (ZMod d)ˣ) : ZMod d) = 1
      rw [hu1, Units.val_one, map_one]
    rw [hψ_eval] at hψ1
    have hresF1 : resF σ = 1 := hχFinj (hψ1.trans (map_one χF).symm)
    intro x hx
    have h1 := congrArg (fun φ : Fsub ≃ₐ[ℚ] Fsub => algebraMap Fsub L (φ ⟨x, hx⟩)) hresF1
    change algebraMap Fsub L (σ.restrictNormal Fsub ⟨x, hx⟩) = algebraMap Fsub L ⟨x, hx⟩ at h1
    rwa [AlgEquiv.restrictNormal_commutes σ Fsub ⟨x, hx⟩] at h1
  let ιFLd : Fsub →ₐ[ℚ] Ld := IntermediateField.inclusion hF_le_Ld
  let : Algebra M Ld := (ιFLd.comp eF.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower ℚ M Ld :=
    IsScalarTower.of_algebraMap_eq fun q => ((ιFLd.comp eF.toAlgHom).commutes q).symm
  let resMd : (Ld ≃ₐ[ℚ] Ld) →* (M ≃ₐ[ℚ] M) := AlgEquiv.restrictNormalHom M
  have hχ_resMd : ∀ σ : Ld ≃ₐ[ℚ] Ld,
      χ (eGal (resMd σ)) = ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ) := by
    intro σ
    let σL : L ≃ₐ[ℚ] L := AlgEquiv.liftNormal σ L
    have hσL : σL.restrictNormal Ld = σ := by
      ext x
      change algebraMap Ld L (σL.restrictNormal Ld x) = algebraMap Ld L (σ x)
      rw [AlgEquiv.restrictNormal_commutes σL Ld x]
      exact AlgEquiv.liftNormal_commutes σ L x
    have hψeq : ψ (IsCyclotomicExtension.Rat.galEquivZMod n L σL) =
        ψ₀ (IsCyclotomicExtension.Rat.galEquivZMod d Ld σ) := by
      rw [← DirichletCharacter.changeLevel_primitiveCharacter ψ]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
      change ψ₀ ((ZMod.unitsMap hd_dvd (IsCyclotomicExtension.Rat.galEquivZMod n L σL) : (ZMod d)ˣ) : ZMod d) = _
      rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n L Ld hd_dvd σL, hσL]
    rw [← hψeq, hψ_eval]
    change χ (eGal (resMd σ)) = χ (eGal (eF.autCongr.symm (resF σL)))
    congr 2
    symm
    ext x
    apply eF.injective
    have h1 : eF (eF.autCongr.symm (resF σL) x) = resF σL (eF x) := by
      change eF (eF.symm (resF σL (eF x))) = resF σL (eF x)
      exact eF.apply_symm_apply _
    rw [h1]
    apply Subtype.ext
    change algebraMap Fsub L (σL.restrictNormal Fsub (eF x)) = (eF (resMd σ x) : L)
    rw [AlgEquiv.restrictNormal_commutes σL Fsub (eF x)]
    have h2 : (eF (resMd σ x) : L) = algebraMap Ld L (ιFLd (eF (resMd σ x))) := rfl
    rw [h2]
    have h3 : ιFLd (eF (resMd σ x)) = σ (ιFLd (eF x)) :=
      AlgEquiv.restrictNormal_commutes σ M x
    rw [h3, ← hσL]
    exact (AlgEquiv.restrictNormal_commutes σL Ld (ιFLd (eF x))).symm
  have hfactor : ∀ (p : Nat.Primes) (s : ℂ),
      f (primesEquivHeightOne K hdim p) s = (1 - ψ₀ p.val * (p.val : ℂ) ^ (-s))⁻¹ := by
    intro p s
    let 𝔭 : HeightOneSpectrum (𝓞 K) := primesEquivHeightOne K hdim p
    have habs : Ideal.absNorm 𝔭.asIdeal = p.val := absNorm_primeToHeightOne K hdim p
    let pZ : Ideal ℤ := Ideal.span {(p.val : ℤ)}
    have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp p.prop).irreducible
    obtain ⟨Q, hQmax, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ld) pZ
    have : Q.IsMaximal := hQmax
    have : Q.IsPrime := hQmax.isPrime
    have : Q.LiesOver pZ := hQover
    let q : Ideal (𝓞 M) := Q.comap (algebraMap (𝓞 M) (𝓞 Ld))
    have : q.IsPrime := Ideal.IsPrime.comap _
    have hq_comap_int : q.comap (algebraMap ℤ (𝓞 M)) = pZ := by
      change (Q.comap (algebraMap (𝓞 M) (𝓞 Ld))).comap (algebraMap ℤ (𝓞 M)) = pZ
      rw [Ideal.comap_comap]
      have hcomp : (algebraMap (𝓞 M) (𝓞 Ld)).comp (algebraMap ℤ (𝓞 M)) = algebraMap ℤ (𝓞 Ld) :=
        RingHom.ext fun z => by simp
      rw [hcomp]
      exact (Ideal.over_def Q pZ).symm
    have hq_comap : q.comap (algebraMap (𝓞 K) (𝓞 M)) = 𝔭.asIdeal := by
      have h1 : (q.comap (algebraMap (𝓞 K) (𝓞 M))).comap (intEquivRingOfIntegers K hdim).toRingHom =
          𝔭.asIdeal.comap (intEquivRingOfIntegers K hdim).toRingHom := by
        have hcc : (q.comap (algebraMap (𝓞 K) (𝓞 M))).comap (intEquivRingOfIntegers K hdim).toRingHom =
            q.comap ((algebraMap (𝓞 K) (𝓞 M)).comp (intEquivRingOfIntegers K hdim).toRingHom) :=
          Ideal.comap_comap (intEquivRingOfIntegers K hdim).toRingHom (algebraMap (𝓞 K) (𝓞 M))
        have hcomp : (algebraMap (𝓞 K) (𝓞 M)).comp (intEquivRingOfIntegers K hdim).toRingHom =
            algebraMap ℤ (𝓞 M) := RingHom.ext fun z => by simp
        rw [hcc, hcomp, hq_comap_int]
        exact (primeToHeightOne_comap_int K hdim p).symm
      have h2 := congrArg (Ideal.map (intEquivRingOfIntegers K hdim).toRingHom) h1
      rwa [Ideal.map_comap_of_surjective (intEquivRingOfIntegers K hdim).toRingHom
          (intEquivRingOfIntegers K hdim).surjective,
        Ideal.map_comap_of_surjective (intEquivRingOfIntegers K hdim).toRingHom
          (intEquivRingOfIntegers K hdim).surjective] at h2
    by_cases hpd : p.val ∣ d
    · have hψ0_zero : ψ₀ p.val = 0 := by
        rw [MulChar.map_nonunit]
        intro hu
        have hcop : Nat.Coprime p.val d := (ZMod.isUnit_iff_coprime p.val d).mp hu
        have : p.val ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl p.val) hpd
        exact p.prop.not_dvd_one this
      obtain ⟨τ, hτ_in, hτ_ne⟩ := ramified_inertia_nontrivial K M χ hdim d Ld ψ₀ hψ₀_prim hχ_resMd p hpd Q
      obtain ⟨σ, hσ⟩ := exists_frobenius_at_prime K M 𝔭 q hq_comap
      have hfp : f 𝔭 s = 1 := (hf 𝔭 q σ inferInstance hq_comap hσ s).2 ⟨τ, hτ_in, hτ_ne⟩
      rw [hfp, hψ0_zero, zero_mul, sub_zero, inv_one]
    · obtain ⟨hinertia_M_triv, σ, hσ_frob, hχσ⟩ :=
        unramified_inertia_triv_and_frob K M χ hdim d Ld ψ₀ hχ_resMd p hpd Q
      have hσ_frob' : IsFrobeniusAt σ q (Ideal.absNorm 𝔭.asIdeal) := by rwa [habs]
      have hfp := (hf 𝔭 q σ inferInstance hq_comap hσ_frob' s).1 hinertia_M_triv
      rw [hfp, habs, hχσ, mul_comm]
  refine ⟨ψ₀.LFunction, DirichletCharacter.differentiable_LFunction hψ₀_ne_one, fun s hs => ?_⟩
  rw [DirichletCharacter.LFunction_eq_LSeries ψ₀ hs,
    ← DirichletCharacter.LSeries_eulerProduct_tprod ψ₀ hs]
  rw [← Equiv.tprod_eq (primesEquivHeightOne K hdim)]
  congr 1
  ext p
  exact (hfactor p s).symm

end Helpers

/-- Kronecker-Weber theorem: every finite abelian Galois extension of `ℚ` embeds into a
cyclotomic field `ℚ(ζ_n)`. -/
def H1 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] [IsGalois ℚ M],
    (∀ g h : M ≃ₐ[ℚ] M, g * h = h * g) →
    ∃ (n : ℕ) (_ : NeZero n) (L : Type) (_ : Field L) (_ : NumberField L)
      (_ : IsCyclotomicExtension {n} ℚ L), Nonempty (M →ₐ[ℚ] L)

/-- Abelian Artin conjecture for faithful nontrivial characters over quadratic number fields. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (χ : (M ≃ₐ[K] M) →* ℂ), Module.finrank ℚ K = 2 → Function.Injective χ →
    (∀ g h : M ≃ₐ[K] M, g * h = h * g) → (∃ g, χ g ≠ 1) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s : ℂ,
          ((∀ τ : M ≃ₐ[K] M, IsInInertia τ q → τ = 1) →
            f p s = (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) * χ σ)⁻¹) ∧
          ((∃ τ : M ≃ₐ[K] M, IsInInertia τ q ∧ τ ≠ 1) →
            f p s = 1)) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1.H1 := by
  intro hKW hQuad K M _ _ _ _ _ _ _ χ hdim hχinj hcomm hχne f hf
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hcases : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 2 := by omega
  rcases hcases with h1 | h2
  · have : IsGalois ℚ M := isGalois_rat_of_finrank_eq_one K M h1
    have hcommQ : ∀ g h : M ≃ₐ[ℚ] M, g * h = h * g := by
      intro g h
      apply (galRatEquivGalK K M h1).injective
      rw [map_mul, map_mul]
      exact hcomm _ _
    obtain ⟨n, hn, L, hFL, hNL, hCyc, ⟨ι⟩⟩ := hKW M hcommQ
    exact artin_of_cyclotomic_embedding K M χ h1 hχinj hχne f hf n L ι
  · exact hQuad K M χ h2 hχinj hcomm hχne f hf

end OMA.R_wp_artin_conjecture_l_functions_R1_H1_R1_H2_R1_H1_R1
