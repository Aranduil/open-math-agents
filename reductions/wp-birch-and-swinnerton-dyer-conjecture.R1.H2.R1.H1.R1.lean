-- Reduction R1 for Hasse-Weil Meromorphic Continuation of Elliptic Curves over
-- Number Fields of Degree <= 2 (wp-birch-and-swinnerton-dyer-conjecture.R1.H2.R1.H1.R1).
--
-- Proves unconditionally:
--   1. The Hecke-Weil Mellin-transform global meromorphic continuation theorem from a
--      rapid-decay locally integrable kernel f on (0, infty) matching
--      Gamma(s)^d * c^s * E.LSeries(s) on Re(s) > 3/2.
--   2. Base-field transport of E.LSeries along K ≃+* Q when [K : Q] = 1, eliminating the
--      arbitrary degree-1 field K in favor of Q.
-- Splits degree <= 2 into three classical pillars:
--   H1: Elliptic curves over Q (Wiles-Taylor-BCDT modularity Mellin kernel),
--   H2: Elliptic curves over real quadratic fields (Freitas-Le Hung-Siksek),
--   H3: Elliptic curves over imaginary quadratic fields (Caraiani-Newton).
--
-- Local Euler factor and L-function ring-equivalence invariance (heightOne_asIdeal_map,
-- adicValuation_eq_of_ringEquiv, isIntegral_map_of_commute, continuous_of_valued_ringHom,
-- adicCompletion_transport, variableChange_integral_parameters,
-- integralModels_variableChange_of_discr_val_eq, card_point_variableChange_eq,
-- splitPoly_variableChange, localPolynomial_eq_of_isMinimal,
-- localPolynomial_eq_of_isMinimal_eq, localEulerFactor_map_eq, LFunction_map_eq) is
-- adapted from upstream reductions/wp-birch-and-swinnerton-dyer-conjecture.R1.lean and
-- reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.lean (credit: @carterleffen).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.CauchyIntegral

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H1_R1

section MellinContinuation

private lemma gamma_add_nat_eq_prod (z : ℂ) :
    ∀ k : ℕ, (∀ j ∈ Finset.range k, z + (j : ℂ) ≠ 0) →
      Complex.Gamma (z + (k : ℂ)) =
        (∏ j ∈ Finset.range k, (z + (j : ℂ))) * Complex.Gamma z
  | 0, _ => by simp
  | k + 1, hne => by
    have hk_ne : z + (k : ℂ) ≠ 0 := hne k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hprev : ∀ j ∈ Finset.range k, z + (j : ℂ) ≠ 0 :=
      fun j hj => hne j (Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self k)))
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hk_ne,
      gamma_add_nat_eq_prod z k hprev, Finset.prod_range_succ]
    ring

private lemma meromorphic_Gamma : Meromorphic Complex.Gamma := by
  intro s
  let m : ℕ := Nat.ceil (max (0 : ℝ) (-s.re)) + 1
  have hm_pos : (0 : ℝ) < s.re + (m : ℝ) := by
    have hle : -s.re ≤ (Nat.ceil (max (0 : ℝ) (-s.re)) : ℝ) :=
      (le_max_right (0 : ℝ) (-s.re)).trans (Nat.le_ceil _)
    have hm_cast : (m : ℝ) = (Nat.ceil (max (0 : ℝ) (-s.re)) : ℝ) + 1 := by
      simp [m]
    linarith
  let U : Set ℂ := {z : ℂ | -(m : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by
    show -(m : ℝ) < s.re
    linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.Gamma (z + (m : ℂ))) U := by
    intro z hz
    have hz_pos : (0 : ℝ) < (z + (m : ℂ)).re := by
      have hz' : -(m : ℝ) < z.re := hz
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    have hne : ∀ k : ℕ, z + (m : ℂ) ≠ -(k : ℂ) := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hd1 : DifferentiableAt ℂ Complex.Gamma (z + (m : ℂ)) :=
      Complex.differentiableAt_Gamma (z + (m : ℂ)) hne
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => w + (m : ℂ)) z :=
      differentiableAt_id.add (differentiableAt_const (m : ℂ))
    exact (hd1.comp z hd2).differentiableWithinAt
  have hnum : MeromorphicAt (fun z : ℂ => Complex.Gamma (z + (m : ℂ))) s :=
    (hdiff.analyticAt (hU_open.mem_nhds hsU)).meromorphicAt
  have hden : MeromorphicAt (fun z : ℂ => ∏ j ∈ Finset.range m, (z + (j : ℂ))) s := by
    refine MeromorphicAt.fun_prod fun j _ => ?_
    exact (MeromorphicAt.id s).add (MeromorphicAt.const (j : ℂ) s)
  have hquot : MeromorphicAt
      (fun z : ℂ => Complex.Gamma (z + (m : ℂ)) / ∏ j ∈ Finset.range m, (z + (j : ℂ))) s :=
    hnum.div hden
  refine hquot.congr ?_
  have hev_j : ∀ j ∈ Finset.range m, ∀ᶠ z in nhdsWithin s ({s}ᶜ), z + (j : ℂ) ≠ 0 := by
    intro j _
    by_cases hsj : s + (j : ℂ) = 0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro hzj
      have hzs : z = s := by
        have h1 : z + (j : ℂ) = s + (j : ℂ) := hzj.trans hsj.symm
        exact add_right_cancel h1
      exact hz hzs
    · have hcont : ContinuousAt (fun z : ℂ => z + (j : ℂ)) s :=
        continuousAt_id.add continuousAt_const
      exact nhdsWithin_le_nhds (hcont.eventually_ne hsj)
  have hev_all : ∀ᶠ z in nhdsWithin s ({s}ᶜ), ∀ j ∈ Finset.range m, z + (j : ℂ) ≠ 0 :=
    (Filter.eventually_all_finset (Finset.range m)).mpr hev_j
  filter_upwards [hev_all] with z hz
  have hprod_ne : (∏ j ∈ Finset.range m, (z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hz
  rw [gamma_add_nat_eq_prod z m hz, mul_div_cancel_left₀ _ hprod_ne]

private lemma meromorphic_of_mellin_continuation
    (d : ℕ) (f : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (hloc : MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0))
    (htop : ∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M)))
    (hbot : ∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M))
    (g : ℂ → ℂ)
    (heq : ∀ s : ℂ, 3 / 2 < s.re → mellin f s = Complex.Gamma s ^ d * (c : ℂ) ^ s * g s) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = g s := by
  let L : ℂ → ℂ := fun s =>
    mellin f s / (Complex.Gamma s ^ d * Complex.exp (s * Complex.log (c : ℂ)))
  have hmellin_diff : Differentiable ℂ (mellin f) := by
    intro s
    have h1 : s.re < s.re + 1 := by linarith
    have h2 : s.re - 1 < s.re := by linarith
    have hb : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ (-(s.re - 1))) := by
      simpa only [neg_sub] using hbot (1 - s.re)
    exact mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) h1 hb h2
  have hmellin_mero : Meromorphic (mellin f) :=
    fun s => (hmellin_diff.analyticAt s).meromorphicAt
  have hexp_diff : Differentiable ℂ (fun s : ℂ => Complex.exp (s * Complex.log (c : ℂ))) :=
    (differentiable_id.mul (differentiable_const (Complex.log (c : ℂ)))).cexp
  have hexp_mero : Meromorphic (fun s : ℂ => Complex.exp (s * Complex.log (c : ℂ))) :=
    fun s => (hexp_diff.analyticAt s).meromorphicAt
  have hL_mero : Meromorphic L :=
    hmellin_mero.div ((meromorphic_Gamma.pow (n := d)).mul hexp_mero)
  refine ⟨L, hL_mero, fun s hs => ?_⟩
  have hre_pos : (0 : ℝ) < s.re := by linarith
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hcpow : (c : ℂ) ^ s = Complex.exp (s * Complex.log (c : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hc_ne, mul_comm]
  have hdenom_ne : Complex.Gamma s ^ d * Complex.exp (s * Complex.log (c : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero d hG_ne) (Complex.exp_ne_zero _)
  change mellin f s / (Complex.Gamma s ^ d * Complex.exp (s * Complex.log (c : ℂ))) = g s
  rw [heq s hs, hcpow, mul_div_cancel_left₀ _ hdenom_ne]

end MellinContinuation

section LSeriesTransport

open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

private lemma heightOne_asIdeal_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (v : HeightOneSpectrum R) :
    (HeightOneSpectrum.equivOfRingEquiv e v).asIdeal = v.asIdeal.map e.toRingHom := by
  change v.asIdeal.comap e.symm.toRingHom = _
  exact Ideal.comap_symm e

private lemma adicValuation_eq_of_ringEquiv {R S F L : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] [IsFractionRing R F] [IsFractionRing S L]
    (eR : R ≃+* S) (eF : F ≃+* L)
    (he : ∀ a, eF (algebraMap R F a) = algebraMap S L (eR a))
    (v : HeightOneSpectrum R) (x : F) :
    (HeightOneSpectrum.equivOfRingEquiv eR v).valuation L (eF x) = v.valuation F x := by
  classical
  let w := HeightOneSpectrum.equivOfRingEquiv eR v
  let φ : Ideal R ≃* Ideal S :=
    { toFun := Ideal.map eR.toRingHom
      invFun := Ideal.comap eR.toRingHom
      left_inv := fun _ => Ideal.comap_map_of_bijective eR.toRingHom eR.bijective
      right_inv := Ideal.map_comap_eq_self_of_equiv eR
      map_mul' := Ideal.map_mul eR.toRingHom }
  have hv (a : R) : (HeightOneSpectrum.equivOfRingEquiv eR v).intValuation (eR a) = v.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    change w.intValuation (eR a) = v.intValuation a
    rw [w.intValuation_eq_exp_neg_multiplicity ((map_ne_zero_iff eR eR.injective).mpr ha),
      v.intValuation_eq_exp_neg_multiplicity ha]
    have hm := emultiplicity_map_eq φ (a := v.asIdeal) (b := Ideal.span {a})
    change emultiplicity (v.asIdeal.map eR.toRingHom) ((Ideal.span {a}).map eR.toRingHom) = _ at hm
    rw [← heightOne_asIdeal_map, Ideal.map_span, Set.image_singleton] at hm
    change emultiplicity w.asIdeal (Ideal.span {eR a}) = _ at hm
    rw [multiplicity_eq_of_emultiplicity_eq hm]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
  simp only [map_div₀, he, HeightOneSpectrum.valuation_of_algebraMap, hv]

private lemma isIntegral_map_of_commute {R S F L : Type*} [CommRing R] [CommRing S]
    [Field F] [Field L] [Algebra R F] [Algebra S L] (eR : R →+* S) (eF : F →+* L)
    (he : eF.comp (algebraMap R F) = (algebraMap S L).comp eR)
    {W : WeierstrassCurve F} (h : IsIntegral R W) : IsIntegral S (W.map eF) := by
  obtain ⟨U, rfl⟩ := h.integral
  exact ⟨⟨U.map eR, by simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, he]⟩⟩

private lemma continuous_of_valued_ringHom {A B Γ : Type*}
    [Ring A] [Ring B] [LinearOrderedCommGroupWithZero Γ]
    [Valued A Γ] [Valued B Γ] (f : A →+* B)
    (hs : Function.Surjective (Valued.v : Valuation A Γ))
    (hf : ∀ a, Valued.v (f a) = (Valued.v : Valuation A Γ) a) : Continuous f := by
  apply (uniformContinuous_of_continuousAt_zero f.toAddMonoidHom ?_).continuous
  simp only [ContinuousAt, map_zero]
  rw [(Valued.hasBasis_nhds_zero A Γ).tendsto_iff (Valued.hasBasis_nhds_zero B Γ)]
  intro γ _
  obtain ⟨a, ha⟩ := hs (MonoidWithZeroHom.ValueGroup₀.embedding γ.val)
  have ha' : (Valued.v : Valuation A Γ) a =
      MonoidWithZeroHom.ValueGroup₀.embedding γ.val := ha
  have hn : (Valued.v (R := A)).restrict a ≠ 0 := by
    intro hz
    have hh := congrArg (fun y => MonoidWithZeroHom.ValueGroup₀.embedding y) hz
    change _ = MonoidWithZeroHom.ValueGroup₀.embedding 0 at hh
    rw [show MonoidWithZeroHom.ValueGroup₀.embedding ((Valued.v (R := A)).restrict a) =
      (Valued.v : Valuation A Γ) a from MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ _,
      ha', map_zero] at hh
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_injective hh)
  refine ⟨Units.mk0 _ hn, trivial, fun b hb => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hb
  change (Valued.v (R := B)).restrict (f b) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, hf, ← ha']
  exact hb

open scoped WithZeroTopology in
private lemma adicCompletion_transport {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] (e : F ≃+* L)
    (eR : 𝓞 F ≃+* 𝓞 L) (he : ∀ a, e (algebraMap (𝓞 F) F a) = algebraMap (𝓞 L) L (eR a))
    (v : HeightOneSpectrum (𝓞 F)) :
    let w := HeightOneSpectrum.equivOfRingEquiv eR v
    ∃ (eV : v.adicCompletion F ≃+* w.adicCompletion L)
      (eI : v.adicCompletionIntegers F ≃+* w.adicCompletionIntegers L),
      (∀ a, eV (algebraMap F (v.adicCompletion F) a) =
        algebraMap L (w.adicCompletion L) (e a)) ∧
      (∀ a, eV (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) a) =
        algebraMap (w.adicCompletionIntegers L) (w.adicCompletion L) (eI a)) := by
  let w := HeightOneSpectrum.equivOfRingEquiv eR v
  let g := WithVal.congr (v.valuation F) (w.valuation L) e
  have hv := adicValuation_eq_of_ringEquiv eR e he v
  have hg (x : WithVal (v.valuation F)) : Valued.v (g x) = Valued.v x :=
    hv x.ofVal
  have hh (x : WithVal (w.valuation L)) : Valued.v (g.symm x) = Valued.v x := by
    simpa only [g.apply_symm_apply] using (hg (g.symm x)).symm
  have hsurjF : Function.Surjective (Valued.v : Valuation (WithVal (v.valuation F)) _) :=
    (v.valuation_surjective F).comp (WithVal.equiv _).surjective
  have hsurjL : Function.Surjective (Valued.v : Valuation (WithVal (w.valuation L)) _) :=
    (w.valuation_surjective L).comp (WithVal.equiv _).surjective
  have hc := continuous_of_valued_ringHom g.toRingHom hsurjF hg
  have hc' := continuous_of_valued_ringHom g.symm.toRingHom hsurjL hh
  let G := UniformSpace.Completion.mapRingEquiv g hc hc'
  let eV := (adicCompletion.equiv F v).trans (G.trans (adicCompletion.equiv L w).symm)
  have hG (x : WithVal (v.valuation F)) :
      G (x : (v.valuation F).Completion) = (g x : (w.valuation L).Completion) :=
    UniformSpace.Completion.mapRingHom_coe hc x
  have heV (a : F) : eV (algebraMap F (v.adicCompletion F) a) =
      algebraMap L (w.adicCompletion L) (e a) := by
    apply adicCompletion.ext
    exact hG (WithVal.toVal _ a)
  have hcont : Continuous eV :=
    (adicCompletion.continuous_ofCompletion L w).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion F v))
  have hvF := Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective F v)
  have hvL := Valued.continuous_valuation_of_surjective (valuedAdicCompletion_surjective L w)
  have hval (x : v.adicCompletion F) : Valued.v (eV x) = Valued.v x := by
    apply congrFun ((denseRange_algebraMap F v).equalizer (hvL.comp hcont) hvF ?_) x
    funext a
    change Valued.v (eV (algebraMap F (v.adicCompletion F) a)) =
      Valued.v (algebraMap F (v.adicCompletion F) a)
    rw [heV]
    exact (valuedAdicCompletion_eq_valuation' (v := w) (e a)).trans
      ((hv a).trans (valuedAdicCompletion_eq_valuation' (v := v) a).symm)
  have hm (x : v.adicCompletion F) :
      eV x ∈ w.adicCompletionIntegers L ↔ x ∈ v.adicCompletionIntegers F := by
    rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers, hval]
  let eI : v.adicCompletionIntegers F ≃+* w.adicCompletionIntegers L :=
    { toFun := fun a => ⟨eV a, (hm a).2 a.property⟩
      invFun := fun a => ⟨eV.symm a, (hm _).1 (by simpa only [eV.apply_symm_apply] using a.property)⟩
      left_inv := fun a => Subtype.ext (eV.symm_apply_apply a)
      right_inv := fun a => Subtype.ext (eV.apply_symm_apply a)
      map_mul' := fun a b => Subtype.ext (eV.map_mul a b)
      map_add' := fun a b => Subtype.ext (eV.map_add a b) }
  exact ⟨eV, eI, heV, fun _ => rfl⟩

open Polynomial in
private lemma variableChange_integral_parameters {R F : Type*}
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (A B : WeierstrassCurve R) (r s t : F)
    (h₁ : 2 * s = algebraMap R F (B.a₁ - A.a₁))
    (h₂ : 3 * r = s ^ 2 + algebraMap R F A.a₁ * s + algebraMap R F (B.a₂ - A.a₂))
    (h₃ : 2 * t = algebraMap R F (B.a₃ - A.a₃) - algebraMap R F A.a₁ * r)
    (h₄ : algebraMap R F A.a₁ * t = 3 * r ^ 2 + 2 * algebraMap R F A.a₂ * r -
      algebraMap R F B.a₃ * s + algebraMap R F (A.a₄ - B.a₄))
    (h₆ : t ^ 2 = r ^ 3 + algebraMap R F A.a₂ * r ^ 2 + algebraMap R F A.a₄ * r -
      (algebraMap R F A.a₃ + algebraMap R F A.a₁ * r) * t + algebraMap R F (A.a₆ - B.a₆)) :
    (∃ x, algebraMap R F x = r) ∧ (∃ x, algebraMap R F x = s) ∧
      (∃ x, algebraMap R F x = t) := by
  let j := algebraMap R F
  have inv_unit (u : Rˣ) : j (↑u⁻¹ : R) * j (u : R) = 1 := by
    rw [← map_mul, show (↑u⁻¹ : R) * ↑u = 1 from u.inv_val, map_one]
  have hunit : IsUnit (2 : R) ∨ IsUnit (3 : R) := by
    have h := IsLocalRing.isUnit_or_isUnit_one_sub_self (-(2 : R))
    rw [show 1 - (-(2 : R)) = 3 by ring] at h
    exact h.imp (fun h₂ => by simpa only [neg_neg] using h₂.neg) id
  have hrs : IsIntegral R r ∧ IsIntegral R s := by
    rcases hunit with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hunit₂ : j (↑u⁻¹ : R) * 2 = 1 := by
        have h := inv_unit u
        rw [hu] at h
        simpa only [j, map_ofNat] using h
      have hs : j ((↑u⁻¹ : R) * (B.a₁ - A.a₁)) = s := by
        rw [map_mul, ← h₁, ← mul_assoc, hunit₂, one_mul]
      let q : R[X] := C (↑u⁻¹ : R) * (C (B.a₃ - A.a₃) - C A.a₁ * X)
      have hq : q.eval₂ j r = t := by
        simp only [q, eval₂_mul, eval₂_sub, eval₂_C, eval₂_X]
        rw [← h₃, ← mul_assoc, hunit₂, one_mul]
      let p : R[X] := X ^ 3 + C A.a₂ * X ^ 2 + C A.a₄ * X -
        (C A.a₃ + C A.a₁ * X) * q + C (A.a₆ - B.a₆) - q ^ 2
      have hm : p.Monic := by dsimp only [p, q]; monicity!
      exact ⟨⟨p, hm, by
        change p.eval₂ j r = 0
        simp only [p, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, hq]
        linear_combination -h₆⟩, hs ▸ isIntegral_algebraMap⟩
    · have hunit₃ : j (↑u⁻¹ : R) * 3 = 1 := by
        have h := inv_unit u
        rw [hu] at h
        simpa only [j, map_ofNat] using h
      let g : R[X] := X ^ 2 + C A.a₁ * X + C (B.a₂ - A.a₂)
      have hg : g.eval₂ j s = 3 * r := by
        simp only [g, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
        exact h₂.symm
      let q : R[X] := C (↑u⁻¹ : R) * g
      have hq : q.eval₂ j s = r := by
        simp only [q, eval₂_mul, eval₂_C, hg]
        rw [← mul_assoc, hunit₃, one_mul]
      let p : R[X] := g ^ 2 + C A.a₂ * C 2 * g - C 3 * C B.a₃ * X + C 3 * C (A.a₄ - B.a₄)
      have hp : p.eval₂ j s = 3 * j A.a₁ * t := by
        simp only [p, eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X, hg]
        simp only [j, map_ofNat]
        linear_combination -3 * h₄
      let P : R[X] := p ^ 2 - (C 9 * C A.a₁ ^ 2 *
        (q ^ 3 + C A.a₂ * q ^ 2 + C A.a₄ * q + C (A.a₆ - B.a₆)) -
        C 3 * C A.a₁ * (C A.a₃ + C A.a₁ * q) * p)
      have hm : P.Monic := by dsimp only [P, p, q, g]; monicity!
      have hs : IsIntegral R s := ⟨P, hm, by
        change P.eval₂ j s = 0
        simp only [P, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, hq, hp]
        simp only [j, map_ofNat]
        linear_combination 9 * (algebraMap R F A.a₁) ^ 2 * h₆⟩
      have hr : IsIntegral R r := by
        obtain ⟨s₀, hs₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
        have H : j (↑u⁻¹ * (s₀ ^ 2 + A.a₁ * s₀ + (B.a₂ - A.a₂))) = r := by
          rw [← hq]
          simp only [q, g, eval₂_mul, eval₂_C, eval₂_add, eval₂_pow, eval₂_X, map_mul, map_add,
            map_pow, j, hs₀]
        exact H ▸ isIntegral_algebraMap
      exact ⟨hr, hs⟩
  obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrs.1
  have ht : IsIntegral R t := by
    let p : R[X] := X ^ 2 + (C A.a₃ + C A.a₁ * C r₀) * X -
      (C r₀ ^ 3 + C A.a₂ * C r₀ ^ 2 + C A.a₄ * C r₀ + C (A.a₆ - B.a₆))
    refine ⟨p, by dsimp only [p]; monicity!, ?_⟩
    simp only [p, eval₂_pow, eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, hr₀]
    linear_combination h₆
  exact ⟨⟨r₀, hr₀⟩, IsIntegrallyClosed.isIntegral_iff.mp hrs.2,
    IsIntegrallyClosed.isIntegral_iff.mp ht⟩

private lemma integralModels_variableChange_of_discr_val_eq {R F : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] (A B : WeierstrassCurve R) (C : VariableChange F)
    (hC : C • (A⁄F) = B⁄F) (hΔ : (A⁄F).Δ ≠ 0)
    (hval : (IsDiscreteValuationRing.maximalIdeal R).valuation F (A⁄F).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation F (B⁄F).Δ) :
    ∃ D : VariableChange R, D • A = B := by
  let v := IsDiscreteValuationRing.maximalIdeal R
  let j := algebraMap R F
  have hv : v.valuation F (C.u : F) = 1 := by
    rw [← hC, variableChange_Δ, map_mul, map_pow] at hval
    have Hcancel : 1 * v.valuation F (A⁄F).Δ =
        v.valuation F (↑C.u⁻¹ : F) ^ 12 * v.valuation F (A⁄F).Δ := by
      simpa only [one_mul] using hval
    have H := mul_right_cancel₀ ((v.valuation F).ne_zero_iff.mpr hΔ) Hcancel
    have H' := (pow_eq_one_iff_of_nonneg (zero_le (a := v.valuation F (↑C.u⁻¹ : F)))
      (by decide : (12 : ℕ) ≠ 0)).mp H.symm
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at H'
    exact H'
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : R, j u₀ = C.u := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one F (C.u : F)
    intro w
    have hw : w = v := by
      apply HeightOneSpectrum.ext
      exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
    rw [hw, hv]
  have hu' : IsUnit u₀ := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    apply (v.valuation_eq_one_iff_notMem (K := F)).mp
    change v.valuation F (j u₀) = 1
    rw [hu₀, hv]
  let u := hu'.unit
  have hu : j (↑u : R) = C.u := hu'.unit_spec ▸ hu₀
  let T : VariableChange F := ⟨1, C.r, C.s, C.t⟩
  let B' : WeierstrassCurve R := ⟨(u : R) * B.a₁, (u : R) ^ 2 * B.a₂,
    (u : R) ^ 3 * B.a₃, (u : R) ^ 4 * B.a₄, (u : R) ^ 6 * B.a₆⟩
  have hscale (n : ℕ) (x y : F) (h : (↑C.u⁻¹ : F) ^ n * x = y) :
      (C.u : F) ^ n * y = x := by
    rw [← h, ← mul_assoc, ← mul_pow, show (C.u : F) * ↑C.u⁻¹ = 1 from C.u.val_inv,
      one_pow, one_mul]
  have H₁ := congrArg WeierstrassCurve.a₁ hC
  have H₂ := congrArg WeierstrassCurve.a₂ hC
  have H₃ := congrArg WeierstrassCurve.a₃ hC
  have H₄ := congrArg WeierstrassCurve.a₄ hC
  have H₆ := congrArg WeierstrassCurve.a₆ hC
  simp only [variableChange_def, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    at H₁ H₂ H₃ H₄ H₆
  have K₁ := hscale 1 _ _ (by simpa only [pow_one] using H₁)
  have K₂ := hscale 2 _ _ H₂
  have K₃ := hscale 3 _ _ H₃
  have K₄ := hscale 4 _ _ H₄
  have K₆ := hscale 6 _ _ H₆
  simp only [pow_one] at K₁
  have hT : T • (A⁄F) = B'⁄F := by
    ext1
    all_goals
      simp only [T, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
        WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, B', map_mul, map_pow]
      rw [show algebraMap R F (u : R) = C.u from hu]
      first | exact K₁.symm | exact K₂.symm | exact K₃.symm | exact K₄.symm | exact K₆.symm
  have h₁ := congrArg WeierstrassCurve.a₁ hT
  have h₂ := congrArg WeierstrassCurve.a₂ hT
  have h₃ := congrArg WeierstrassCurve.a₃ hT
  have h₄ := congrArg WeierstrassCurve.a₄ hT
  have h₆ := congrArg WeierstrassCurve.a₆ hT
  simp only [T, variableChange_def, inv_one, Units.val_one, one_pow, one_mul,
    WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h₁ h₂ h₃ h₄ h₆
  obtain ⟨⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ :=
    variableChange_integral_parameters A B' C.r C.s C.t
      (by rw [map_sub]; linear_combination h₁)
      (by rw [map_sub]; linear_combination h₂)
      (by rw [map_sub]; linear_combination h₃)
      (by rw [map_sub]; linear_combination -h₄ - C.s * h₃)
      (by rw [map_sub]; linear_combination -h₆)
  let D : VariableChange R := ⟨u, r₀, s₀, t₀⟩
  have hDC : D.map j = C := by
    ext
    · exact hu
    · exact hr₀
    · exact hs₀
    · exact ht₀
  refine ⟨D, ?_⟩
  have h := (map_variableChange A D j).symm.trans (hDC.symm ▸ hC)
  ext1
  all_goals
    apply IsFractionRing.injective R F
    first
    | exact congrArg WeierstrassCurve.a₁ h
    | exact congrArg WeierstrassCurve.a₂ h
    | exact congrArg WeierstrassCurve.a₃ h
    | exact congrArg WeierstrassCurve.a₄ h
    | exact congrArg WeierstrassCurve.a₆ h

private lemma card_point_variableChange_eq {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hns : ∀ (C : VariableChange F) (W : WeierstrassCurve F) (x y : F),
      (C • W).toAffine.Nonsingular x y →
        W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
    intro C W x y h
    rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
    set W0 := VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) • W
    set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
    have hcomp : VariableChange.mk 1 x 0 y * C = D *
        VariableChange.mk 1 (C.u ^ 2 * x + C.r) 0 (C.u ^ 3 * y + C.s * C.u ^ 2 * x + C.t) := by
      ext <;> simp [D, VariableChange.mul_def] <;> ring
    have hsmul : VariableChange.mk 1 x 0 y • (C • W) = D • W0 := by
      rw [← mul_smul, hcomp, mul_smul]
    rw [hsmul] at h
    rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
    simp only [D, variableChange_a₆, variableChange_a₃, variableChange_a₄, zero_mul, mul_zero,
      add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
    have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
    have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
    refine ⟨ha6, ?_⟩
    rcases h.2 with ha3 | ha4
    · left
      intro h0
      exact ha3 (by rw [h0, mul_zero])
    · by_cases h3 : W0.a₃ = 0
      · right
        intro h4
        exact ha4 (by rw [h3, h4]; ring)
      · exact Or.inl h3
  refine Nat.card_congr
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hns C W x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (by
            have h' := hns C⁻¹ (C • W) x y (by simpa [inv_smul_smul] using h)
            exact h')
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def,
            Units.val_inv_eq_inv_val]
          constructor <;> field_simp [C.u.ne_zero] <;> ring }

private lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) :
    let Q (E : WeierstrassCurve F) : Polynomial F :=
      Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
        Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    Q (C • W) = Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) := by
  intro Q
  have hcomp :
      (Q W).comp (Polynomial.C (C.u : F) * Polynomial.X + Polynomial.C C.s) =
      Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
      Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [Q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, map_add, map_sub, map_mul,
      map_pow, map_ofNat, Polynomial.ofNat_comp]
    ring
  rw [hcomp]
  have hrhs :
      Polynomial.C ((C.u⁻¹ : Fˣ) ^ 6 : F) *
        (Polynomial.C (W.c₄ * (C.u : F) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) * Polynomial.X +
        Polynomial.C (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
          (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) =
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2)) * Polynomial.X ^ 2 +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F)))) *
        Polynomial.X +
      Polynomial.C (((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄))) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs]
  have h0 : -((54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * C.s ^ 2 + W.a₁ * W.c₄ * C.s -
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [b₂, b₄, b₆, c₄, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    ring
  have h1 : (C • W).a₁ * (C • W).c₄ =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (2 * (C.u : F) * C.s + W.a₁ * (C.u : F))) := by
    simp only [variableChange_a₁, variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
    ring
  have h2 : (C • W).c₄ = ((C.u⁻¹ : Fˣ) : F) ^ 6 * (W.c₄ * (C.u : F) ^ 2) := by
    simp only [variableChange_c₄, Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
  have hQ : Q (C • W) =
      Polynomial.C ((C • W).c₄) * Polynomial.X ^ 2 +
      Polynomial.C ((C • W).a₁ * (C • W).c₄) * Polynomial.X +
      Polynomial.C (-(54 * (C • W).b₆ - 3 * (C • W).b₂ * (C • W).b₄ + (C • W).a₂ * (C • W).c₄)) := by
    simp only [Q, map_neg, sub_eq_add_neg]
  rw [hQ, h0, h1, h2]

private lemma localPolynomial_eq_of_isMinimal {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [hE : W.IsElliptic]
    {C : VariableChange K} [hW : IsMinimal R W] [hCW : IsMinimal R (C • W)] :
    let q : ℤ := Nat.card (ResidueField R)
    let a₁ : ℤ := q + 1 - (Nat.card (W.reduction R).toAffine.Point)
    let a₂ : ℤ := q + 1 - (Nat.card ((C • W).reduction R).toAffine.Point)
    (if W.HasGoodReduction R then 1 - Polynomial.C a₁ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if W.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if (C • W).HasGoodReduction R then 1 - Polynomial.C a₂ * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
      else if (C • W).HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if (C • W).HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  have hW_int : IsIntegral R W := inferInstance
  have hCW_int : IsIntegral R (C • W) := inferInstance
  have hΔ_le1 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
    have hm := hW.val_Δ_maximal.2 hCW_int
    simp only [one_smul] at hm
    have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
      rcases le_total (valuation_Δ_aux R (C • W)) (valuation_Δ_aux R W) with h | h
      · exact h
      · exact hm h
    rw [← valuation_Δ_aux_eq_of_isIntegral R, ← valuation_Δ_aux_eq_of_isIntegral R]
    exact hle
  have hΔ_le2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ ≤
      (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ := by
    have hinv : C⁻¹ • (C • W) = W := inv_smul_smul C W
    have hinv_int : IsIntegral R (C⁻¹ • (C • W)) := hinv.symm ▸ hW_int
    have hm := hCW.val_Δ_maximal.2 hinv_int
    simp only [one_smul] at hm
    have hle : valuation_Δ_aux R (C⁻¹ • (C • W)) ≤ valuation_Δ_aux R (C • W) := by
      rcases le_total (valuation_Δ_aux R (C⁻¹ • (C • W))) (valuation_Δ_aux R (C • W)) with h | h
      · exact h
      · exact hm h
    let _ := hinv_int
    conv_lhs => rw [← hinv]
    rw [← valuation_Δ_aux_eq_of_isIntegral R, ← valuation_Δ_aux_eq_of_isIntegral R]
    exact hle
  have hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := le_antisymm hΔ_le1 hΔ_le2
  have hΔ0 : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact W.Δ'.ne_zero
  have hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C.u : K) = 1 := by
    have hval := hΔ.symm
    rw [variableChange_Δ, map_mul, map_pow] at hval
    have Hcancel : 1 * (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ =
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K) ^ 12 *
          (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ := by
      simpa only [one_mul] using hval
    have H := mul_right_cancel₀ (((IsDiscreteValuationRing.maximalIdeal R).valuation K).ne_zero_iff.mpr hΔ0) Hcancel
    have H' := (pow_eq_one_iff_of_nonneg
      (zero_le (a := (IsDiscreteValuationRing.maximalIdeal R).valuation K (↑C.u⁻¹ : K)))
      (by decide : (12 : ℕ) ≠ 0)).mp H.symm
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at H'
    exact H'
  have hA : (integralModel R W)⁄K = W := baseChange_integralModel_eq R W
  have hB : (integralModel R (C • W))⁄K = C • W := baseChange_integralModel_eq R (C • W)
  obtain ⟨CR, hCR⟩ := integralModels_variableChange_of_discr_val_eq
    (integralModel R W) (integralModel R (C • W)) C (by rw [hA, hB]) (by rw [hA]; exact hΔ0)
    (by rw [hA, hB]; exact hΔ.symm)
  set Cκ : VariableChange (ResidueField R) := CR.map (residue R)
  have hred : (C • W).reduction R = Cκ • W.reduction R := by
    simp only [reduction, ← hCR, ← WeierstrassCurve.map_variableChange, Cκ]
  have hcard : Nat.card ((C • W).reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
    rw [hred]
    exact card_point_variableChange_eq (W.reduction R) Cκ
  have hc4 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).c₄ =
      (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀, hu, inv_one,
      one_pow, one_mul]
  have hgood : W.HasGoodReduction R ↔ (C • W).HasGoodReduction R := by
    simp only [hasGoodReduction_iff, hW, hCW, true_and, hΔ]
  have hmult : W.HasMultiplicativeReduction R ↔ (C • W).HasMultiplicativeReduction R := by
    simp only [hasMultiplicativeReduction_iff, hW, hCW, true_and, hΔ, hc4]
  have hsplit : W.HasSplitMultiplicativeReduction R ↔ (C • W).HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : ∀ E : WeierstrassCurve R,
        Polynomial.map (algebraMap R (ResidueField R))
          (Polynomial.C E.c₄ * Polynomial.X ^ 2 + Polynomial.C (E.a₁ * E.c₄) * Polynomial.X -
            Polynomial.C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)) =
        Polynomial.C (E.map (residue R)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((E.map (residue R)).a₁ * (E.map (residue R)).c₄) * Polynomial.X -
          Polynomial.C (54 * (E.map (residue R)).b₆ -
            3 * (E.map (residue R)).b₂ * (E.map (residue R)).b₄ +
            (E.map (residue R)).a₂ * (E.map (residue R)).c₄) := by
      intro E
      have hres : algebraMap R (ResidueField R) = residue R := rfl
      rw [hres]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap, hmap]
    change Polynomial.Splits _ ↔ Polynomial.Splits _
    have hpoly := splitPoly_variableChange (W.reduction R) Cκ
    have hred' : (integralModel R (C • W)).map (residue R) = Cκ • (integralModel R W).map (residue R) := hred
    rw [hred']
    dsimp only [reduction] at hpoly
    rw [hpoly]
    have hdeg_lin : ∀ a b : ResidueField R,
        (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ 1 := fun a b => by
      have h1 : (Polynomial.C a * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <| by
          have hC : (Polynomial.C a).degree ≤ 0 := Polynomial.degree_C_le
          have hX : (Polynomial.X : Polynomial (ResidueField R)).degree ≤ 1 := Polynomial.degree_X_le
          simpa using add_le_add hC hX
      exact (Polynomial.degree_add_le _ _).trans
        (max_le h1 (Polynomial.degree_C_le.trans (by norm_num)))
    constructor
    · intro hs
      have h1 := Polynomial.Splits.comp_of_degree_le_one hs
        (hdeg_lin (Cκ.u : ResidueField R) Cκ.s)
      exact (Polynomial.Splits.C _).mul h1
    · intro hs
      have h1 : (Polynomial.C (W.reduction R).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((W.reduction R).a₁ * (W.reduction R).c₄) * Polynomial.X -
            Polynomial.C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
              (W.reduction R).a₂ * (W.reduction R).c₄)).comp
            (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s) |>.Splits := by
        have hmul := (Polynomial.Splits.C ((Cκ.u : ResidueField R) ^ 6)).mul hs
        have hcancel : Polynomial.C ((Cκ.u : ResidueField R) ^ 6) *
            Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) ^ 6 : ResidueField R) = 1 := by
          rw [← Polynomial.C_mul, ← mul_pow, Cκ.u.mul_inv, one_pow, map_one]
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      have hinv := Polynomial.Splits.comp_of_degree_le_one h1
        (hdeg_lin ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R)
          (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s))
      have hcancel : (Polynomial.C (Cκ.u : ResidueField R) * Polynomial.X + Polynomial.C Cκ.s).comp
          (Polynomial.C ((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Polynomial.X +
            Polynomial.C (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s)) =
          Polynomial.X := by
        simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        have hu' : (Cκ.u : ResidueField R) * (Cκ.u⁻¹ : (ResidueField R)ˣ) = 1 := Cκ.u.mul_inv
        rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, hu', map_one, one_mul, ← Polynomial.C_mul]
        have : (Cκ.u : ResidueField R) * (-((Cκ.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * Cκ.s) +
            Cκ.s = 0 := by linear_combination -Cκ.s * hu'
        rw [add_assoc, ← Polynomial.C_add, this, map_zero, add_zero]
      rwa [Polynomial.comp_assoc, hcancel, Polynomial.comp_X] at hinv
  simp only [hgood, hsplit, hmult, hcard]

private lemma localPolynomial_eq_of_isMinimal_eq {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W₁ W₂ : WeierstrassCurve K) [hE : W₁.IsElliptic] [hW₁ : IsMinimal R W₁] [hW₂ : IsMinimal R W₂]
    (C : WeierstrassCurve.VariableChange K) (hEq : W₂ = C • W₁) :
    (if W₁.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₁.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₁.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) =
    (if W₂.HasGoodReduction R then
        1 - Polynomial.C ((Nat.card (ResidueField R) : ℤ) + 1 -
          (Nat.card (W₂.reduction R).toAffine.Point : ℤ)) * Polynomial.X +
          Polynomial.C (Nat.card (ResidueField R) : ℤ) * Polynomial.X ^ 2
      else if W₂.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
      else if W₂.HasMultiplicativeReduction R then 1 + Polynomial.X
      else 1) := by
  subst hEq
  exact localPolynomial_eq_of_isMinimal (W := W₁) (C := C) (hE := hE) (hW := hW₁) (hCW := hW₂)

private lemma localEulerFactor_map_eq {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁]
    [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    {K₁ K₂ : Type*} [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, eK (algebraMap R₁ K₁ r) = algebraMap R₂ K₂ (eR r))
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map eK.toRingHom).localEulerFactor R₂ = W.localEulerFactor R₁ := by
  have hcomm_symm : ∀ r : R₂, eK.symm (algebraMap R₂ K₂ r) = algebraMap R₁ K₁ (eR.symm r) := by
    intro r
    apply eK.injective
    rw [eK.apply_symm_apply, hcomm, eR.apply_symm_apply]
  have heq_max : HeightOneSpectrum.equivOfRingEquiv eR (IsDiscreteValuationRing.maximalIdeal R₁) =
      IsDiscreteValuationRing.maximalIdeal R₂ := by
    apply HeightOneSpectrum.ext
    rw [heightOne_asIdeal_map]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eR
  have hval : ∀ x : K₁,
      (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂ (eK.toRingHom x) =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ x := by
    intro x
    have hv := adicValuation_eq_of_ringEquiv eR eK hcomm (IsDiscreteValuationRing.maximalIdeal R₁) x
    rwa [heq_max] at hv
  have hint_iff : ∀ E : WeierstrassCurve K₁, IsIntegral R₁ E ↔ IsIntegral R₂ (E.map eK.toRingHom) := by
    intro E
    constructor
    · intro hI
      exact isIntegral_map_of_commute eR.toRingHom eK.toRingHom (RingHom.ext hcomm) hI
    · intro hI
      have h1 : (E.map eK.toRingHom).map eK.symm.toRingHom = E := by
        rw [WeierstrassCurve.map_map]
        have hcomp : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id K₁ := by ext x; simp
        rw [hcomp, WeierstrassCurve.map_id]
      have h2 := isIntegral_map_of_commute eR.symm.toRingHom eK.symm.toRingHom (RingHom.ext hcomm_symm) hI
      rwa [h1] at h2
  set W₁ := W.minimal R₁ with hW₁_def
  have hW₁_min : IsMinimal R₁ W₁ := inferInstance
  have hW₁_int : IsIntegral R₁ W₁ := inferInstance
  have hW₁_map_int : IsIntegral R₂ (W₁.map eK.toRingHom) := (hint_iff W₁).mp hW₁_int
  have hW₁_map_min : IsMinimal R₂ (W₁.map eK.toRingHom) := by
    refine ⟨⟨by simpa [one_smul] using hW₁_map_int, ?_⟩⟩
    intro C₂ hC₂ hle
    have hC₁_int : IsIntegral R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      rw [hint_iff, ← WeierstrassCurve.map_variableChange]
      have : (C₂.map eK.symm.toRingHom).map eK.toRingHom = C₂ := by
        ext <;> simp [VariableChange.map]
      rw [this]
      exact hC₂
    have hval_C : (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂ (C₂ • W₁.map eK.toRingHom).Δ =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ (C₂.map eK.symm.toRingHom • W₁).Δ := by
      have : (C₂.map eK.symm.toRingHom • W₁).map eK.toRingHom = C₂ • W₁.map eK.toRingHom := by
        rw [← WeierstrassCurve.map_variableChange]
        congr 1
        ext <;> simp [VariableChange.map]
      rw [← this, WeierstrassCurve.map_Δ, hval]
    have hval_1 : (IsDiscreteValuationRing.maximalIdeal R₂).valuation K₂
          ((1 : VariableChange K₂) • W₁.map eK.toRingHom).Δ =
        (IsDiscreteValuationRing.maximalIdeal R₁).valuation K₁ ((1 : VariableChange K₁) • W₁).Δ := by
      simp only [one_smul, WeierstrassCurve.map_Δ, hval]
    have hle1 : valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) ≤
        valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) := by
      change (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) ≤ _
      have hle' : (valuation_Δ_aux R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) :
          WithZero (Multiplicative ℤ)) ≤
          (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) := hle
      have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by
        simpa [one_smul] using hW₁_map_int
      have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C] at hle'
      rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
        valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)]
      exact hle'
    have hge1 := hW₁_min.val_Δ_maximal.2 hC₁_int hle1
    change (valuation_Δ_aux R₂ (C₂ • W₁.map eK.toRingHom) : WithZero (Multiplicative ℤ)) ≤ _
    have hge1' : (valuation_Δ_aux R₁ (C₂.map eK.symm.toRingHom • W₁) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R₁ ((1 : VariableChange K₁) • W₁) : WithZero (Multiplicative ℤ)) := hge1
    have h1' : IsIntegral R₂ ((1 : VariableChange K₂) • W₁.map eK.toRingHom) := by
      simpa [one_smul] using hW₁_map_int
    have h1'' : IsIntegral R₁ ((1 : VariableChange K₁) • W₁) := by simpa [one_smul] using hW₁_int
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1''),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₁_int)] at hge1'
    rw [valuation_Δ_aux_eq_of_isIntegral (hW := h1'),
      valuation_Δ_aux_eq_of_isIntegral (hW := hC₂), hval_1, hval_C]
    exact hge1'
  set C₁ := (W.exists_isMinimal R₁).choose
  set C₂ := ((W.map eK.toRingHom).exists_isMinimal R₂).choose
  set W₂ := (W.map eK.toRingHom).minimal R₂
  have hW₁_ell : (W₁.map eK.toRingHom).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, hW₁_def, WeierstrassCurve.minimal,
      WeierstrassCurve.variableChange_Δ]
    exact (((Units.isUnit _).pow 12).mul (W.isElliptic_iff.mp hE)).map eK.toRingHom
  have hW₂_eq : W₂ = (C₂ * (C₁.map eK.toRingHom)⁻¹) • (W₁.map eK.toRingHom) := by
    change C₂ • (W.map eK.toRingHom) = (C₂ * (C₁.map eK.toRingHom)⁻¹) • ((C₁ • W).map eK.toRingHom)
    rw [← WeierstrassCurve.map_variableChange, mul_smul, inv_smul_smul]
  have hpoly_min := localPolynomial_eq_of_isMinimal_eq (R := R₂)
    (W₁ := W₁.map eK.toRingHom) (W₂ := W₂) (C := C₂ * (C₁.map eK.toRingHom)⁻¹)
    (hE := hW₁_ell) (hW₁ := hW₁_map_min) hW₂_eq
  have : IsLocalHom eR.toRingHom :=
    ⟨fun a ha => by
      obtain ⟨u, hu⟩ := ha
      exact isUnit_iff_exists_inv.mpr ⟨eR.symm (u⁻¹ : R₂ˣ),
        eR.injective (by simp [hu])⟩⟩
  set eκ : ResidueField R₁ ≃+* ResidueField R₂ := ResidueField.mapEquiv eR
  have hq : Nat.card (ResidueField R₂) = Nat.card (ResidueField R₁) :=
    Nat.card_congr eκ.symm.toEquiv
  have hIM : integralModel R₂ (W₁.map eK.toRingHom) = (integralModel R₁ W₁).map eR.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R₂ K₂)
    change (integralModel R₂ (W₁.map eK.toRingHom))⁄K₂ =
      ((integralModel R₁ W₁).map eR.toRingHom).map (algebraMap R₂ K₂)
    rw [baseChange_integralModel_eq, WeierstrassCurve.map_map]
    conv_lhs => rw [← baseChange_integralModel_eq R₁ W₁]
    change ((integralModel R₁ W₁).map (algebraMap R₁ K₁)).map eK.toRingHom = _
    rw [WeierstrassCurve.map_map]
    congr 1
    ext r
    exact hcomm r
  have hred : (W₁.map eK.toRingHom).reduction R₂ = (W₁.reduction R₁).map eκ.toRingHom := by
    simp only [reduction, hIM, WeierstrassCurve.map_map]
    rfl
  have hcard : Nat.card ((W₁.map eK.toRingHom).reduction R₂).toAffine.Point =
      Nat.card (W₁.reduction R₁).toAffine.Point := by
    rw [hred]
    refine Nat.card_congr
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ.symm x) (eκ.symm y) <| by
              have hx : eκ.toRingHom (eκ.symm x) = x := eκ.apply_symm_apply x
              have hy : eκ.toRingHom (eκ.symm y) = y := eκ.apply_symm_apply y
              rw [← hx, ← hy] at h
              exact (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective (eκ.symm x) (eκ.symm y)).mp h
        invFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (eκ x) (eκ y) <|
              (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.reduction R₁).toAffine)
                eκ.injective x y).mpr h
        left_inv := fun P => by cases P <;> simp [eκ.apply_symm_apply]
        right_inv := fun P => by cases P <;> simp [eκ.symm_apply_apply] }
  have hgood : (W₁.map eK.toRingHom).HasGoodReduction R₂ ↔ W₁.HasGoodReduction R₁ := by
    simp only [hasGoodReduction_iff, hW₁_map_min, hW₁_min, true_and, WeierstrassCurve.map_Δ, hval]
  have hmult : (W₁.map eK.toRingHom).HasMultiplicativeReduction R₂ ↔
      W₁.HasMultiplicativeReduction R₁ := by
    simp only [hasMultiplicativeReduction_iff, hW₁_map_min, hW₁_min, true_and,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, hval]
  have hsplit : (W₁.map eK.toRingHom).HasSplitMultiplicativeReduction R₂ ↔
      W₁.HasSplitMultiplicativeReduction R₁ := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ => ?_
    have hmap : Polynomial.map (algebraMap R₂ (ResidueField R₂))
        (Polynomial.C (integralModel R₂ (W₁.map eK.toRingHom)).c₄ * Polynomial.X ^ 2 +
          Polynomial.C ((integralModel R₂ (W₁.map eK.toRingHom)).a₁ *
            (integralModel R₂ (W₁.map eK.toRingHom)).c₄) * Polynomial.X -
          Polynomial.C (54 * (integralModel R₂ (W₁.map eK.toRingHom)).b₆ -
            3 * (integralModel R₂ (W₁.map eK.toRingHom)).b₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).b₄ +
            (integralModel R₂ (W₁.map eK.toRingHom)).a₂ *
              (integralModel R₂ (W₁.map eK.toRingHom)).c₄)) =
        Polynomial.map eκ.toRingHom (Polynomial.map (algebraMap R₁ (ResidueField R₁))
          (Polynomial.C (integralModel R₁ W₁).c₄ * Polynomial.X ^ 2 +
            Polynomial.C ((integralModel R₁ W₁).a₁ * (integralModel R₁ W₁).c₄) * Polynomial.X -
            Polynomial.C (54 * (integralModel R₁ W₁).b₆ -
              3 * (integralModel R₁ W₁).b₂ * (integralModel R₁ W₁).b₄ +
              (integralModel R₁ W₁).a₂ * (integralModel R₁ W₁).c₄))) := by
      have hres1 : algebraMap R₁ (ResidueField R₁) = residue R₁ := rfl
      have hres2 : algebraMap R₂ (ResidueField R₂) = residue R₂ := rfl
      rw [hres1, hres2, Polynomial.map_map, hIM]
      have hcomp : eκ.toRingHom.comp (residue R₁) = (residue R₂).comp eR.toRingHom := by
        ext r; exact ResidueField.map_residue eR.toRingHom r
      rw [hcomp, ← Polynomial.map_map]
      congr 1
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul,
        map_ofNat, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
        WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]
    rw [hmap]
    exact ⟨fun hs => by
      have := hs.map eκ.symm.toRingHom
      have hcomp : eκ.symm.toRingHom.comp eκ.toRingHom = RingHom.id _ := by ext x; simp
      rwa [Polynomial.map_map, hcomp, Polynomial.map_id] at this,
      fun hs => hs.map eκ.toRingHom⟩
  have hpoly : (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
    unfold WeierstrassCurve.localPolynomial
    rw [← hpoly_min]
    simp only [hgood, hsplit, hmult, hq, hcard]
    rfl
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hq, hpoly]

private lemma LFunction_map_eq {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂)
    (W : WeierstrassCurve K₁) [hE : W.IsElliptic] :
    (W.map e.toRingHom).LFunction = W.LFunction := by
  let f : K₁ ≃ₐ[ℚ] K₂ := AlgEquiv.ofRingEquiv (f := e) (fun _ => by simp)
  let eR : 𝓞 K₁ ≃+* 𝓞 K₂ := (f.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  let eP := HeightOneSpectrum.equivOfRingEquiv eR
  have hlocal : ∀ v : HeightOneSpectrum (𝓞 K₁),
      ((W.map e.toRingHom).baseChange ((eP v).adicCompletion K₂)).localEulerFactor
          ((eP v).adicCompletionIntegers K₂) =
        (W.baseChange (v.adicCompletion K₁)).localEulerFactor (v.adicCompletionIntegers K₁) := by
    intro v
    obtain ⟨ev, eI, hV, hI⟩ := adicCompletion_transport e eR (fun _ => rfl) v
    have hbc_eq : (W.map e.toRingHom).baseChange ((eP v).adicCompletion K₂) =
        (W.baseChange (v.adicCompletion K₁)).map ev.toRingHom := by
      change (W.map e.toRingHom).map (algebraMap K₂ ((eP v).adicCompletion K₂)) =
        (W.map (algebraMap K₁ (v.adicCompletion K₁))).map ev.toRingHom
      rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
      exact congrArg W.map (RingHom.ext hV).symm
    have hEll_v : (W.baseChange (v.adicCompletion K₁)).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact (W.isElliptic_iff.mp hE).map _
    rw [hbc_eq]
    exact localEulerFactor_map_eq eI ev hI (W.baseChange (v.adicCompletion K₁)) (hE := hEll_v)
  let _ : UniformSpace (ArithmeticFunction ℤ) :=
    let _ : UniformSpace ℤ := ⊥
    .comap ((↑) : ArithmeticFunction ℤ → (ℕ → ℤ)) inferInstance
  unfold WeierstrassCurve.LFunction ArithmeticFunction.eulerProduct
  rw [← eP.tprod_eq]
  congr 1
  funext v
  exact hlocal v

private lemma ringEquiv_rat_of_finrank_eq_one (K : Type) [Field K] [NumberField K]
    (h1 : Module.finrank ℚ K = 1) : Nonempty (K ≃+* ℚ) := by
  have hfin : Module.finrank ℚ ℚ = Module.finrank ℚ K := by
    rw [Module.finrank_self, h1]
  have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
  have hsurj : Function.Surjective (Algebra.linearMap ℚ K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact ⟨(RingEquiv.ofBijective (algebraMap ℚ K) ⟨hinj, hsurj⟩).symm⟩

end LSeriesTransport

/-- Rapid-decay Mellin kernel realization of the completed elliptic L-function over Q
(Wiles-Taylor-BCDT modularity). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (f : ℝ → ℂ) (c : ℝ), 0 < c ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M))) ∧
      (∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M)) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        mellin f s = Complex.Gamma s * (c : ℂ) ^ s * E.LSeries s

/-- Rapid-decay Mellin kernel realization of the completed elliptic L-function over real
quadratic fields (Freitas-Le Hung-Siksek modularity). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → (∀ v : NumberField.InfinitePlace K, v.IsReal) →
    ∃ (f : ℝ → ℂ) (c : ℝ), 0 < c ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M))) ∧
      (∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M)) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        mellin f s = Complex.Gamma s ^ 2 * (c : ℂ) ^ s * E.LSeries s

/-- Rapid-decay Mellin kernel realization of the completed elliptic L-function over imaginary
quadratic fields (Caraiani-Newton modularity). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → (∃ v : NumberField.InfinitePlace K, v.IsComplex) →
    ∃ (f : ℝ → ℂ) (c : ℝ), 0 < c ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ M : ℝ, Asymptotics.IsBigO Filter.atTop f (fun t : ℝ => t ^ (-M))) ∧
      (∀ M : ℝ, Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f (fun t : ℝ => t ^ M)) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        mellin f s = Complex.Gamma s ^ 2 * (c : ℂ) ^ s * E.LSeries s

theorem main : H1 → H2 → H3 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ E hE hdeg
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases Nat.lt_or_eq_of_le hdeg with hlt | hdeg2
  · have hdeg1 : Module.finrank ℚ K = 1 := by omega
    obtain ⟨e⟩ := ringEquiv_rat_of_finrank_eq_one K hdeg1
    let E' : WeierstrassCurve.Affine ℚ := (E.map e.toRingHom).toAffine
    have hE' : E'.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff]
      change IsUnit (E.map e.toRingHom).Δ
      rw [WeierstrassCurve.map_Δ]
      exact (E.isElliptic_iff.mp hE).map e.toRingHom
    let _ : E'.IsElliptic := hE'
    obtain ⟨f, c, hc, hloc, htop, hbot, heq⟩ := h1 E'
    have heq' : ∀ s : ℂ, 3 / 2 < s.re →
        mellin f s = Complex.Gamma s ^ 1 * (c : ℂ) ^ s * E.LSeries s := by
      intro s hs
      rw [pow_one, heq s hs]
      congr 1
      change (E.map e.toRingHom).LSeries s = E.LSeries s
      unfold WeierstrassCurve.LSeries
      rw [LFunction_map_eq e E (hE := hE)]
    exact meromorphic_of_mellin_continuation 1 f c hc hloc htop hbot E.LSeries heq'
  · by_cases hreal : ∀ v : NumberField.InfinitePlace K, v.IsReal
    · obtain ⟨f, c, hc, hloc, htop, hbot, heq⟩ := h2 K E hdeg2 hreal
      exact meromorphic_of_mellin_continuation 2 f c hc hloc htop hbot E.LSeries heq
    · have hcpx : ∃ v : NumberField.InfinitePlace K, v.IsComplex := by
        rw [Classical.not_forall] at hreal
        obtain ⟨v, hv⟩ := hreal
        exact ⟨v, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv⟩
      obtain ⟨f, c, hc, hloc, htop, hbot, heq⟩ := h3 K E hdeg2 hcpx
      exact meromorphic_of_mellin_continuation 2 f c hc hloc htop hbot E.LSeries heq

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H1_R1
