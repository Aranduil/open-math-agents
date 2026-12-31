import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- Direct comparison at each good prime, with no appeal to the global law.
-- Attribution and version information for the ingredients appear below.

noncomputable section

-- Copyright (c) 2025 Bryan Wang. Apache-2.0.
-- Backport of section UIntegral from Mathlib.
-- https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean#L203-L246
namespace WeierstrassCurve
section UIntegral

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] {W W' : WeierstrassCurve K} [IsIntegral R W] [IsIntegral R W']
  {CK : VariableChange K} (hCK : CK • W = W') {u : Rˣ} (hu : algebraMap R K u = CK.u)

include hCK hu

lemma r_integral_of_u_integral : ∃ r : R, algebraMap R K r = CK.r := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - C (integralModel R W).b₄ * X ^ 2 -
    C (u ^ 6 * (integralModel R W').b₆ + 2 * (integralModel R W).b₆) * X -
    C ((integralModel R W).b₈ - u ^ 8 * (integralModel R W').b₈), by monicity!, ?_⟩
  simp [map_ofNat, hu, ← hCK, integralModel_b₄_eq, integralModel_b₆_eq,
    integralModel_b₈_eq, variableChange_b₆, variableChange_b₈]
  ring1

lemma s_integral_of_u_integral : ∃ s : R, algebraMap R K s = CK.s := by
  rcases r_integral_of_u_integral hCK hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 + C (integralModel R W).a₁ * X +
    C (u ^ 2 * (integralModel R W').a₂ - (integralModel R W).a₂ - 3 * r), by monicity!, ?_⟩
  simp [map_ofNat, hu, hr, ← hCK, integralModel_a₁_eq, integralModel_a₂_eq,
    variableChange_a₂]
  ring1

lemma t_integral_of_u_integral : ∃ t : R, algebraMap R K t = CK.t := by
  rcases r_integral_of_u_integral hCK hu with ⟨r, hr⟩
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 +
    C ((integralModel R W).a₃ + r * (integralModel R W).a₁) * X +
    C (u ^ 6 * (integralModel R W').a₆ - (integralModel R W).a₆ - r * (integralModel R W).a₄
      - r ^ 2 * (integralModel R W).a₂ - r ^ 3), by monicity!, ?_⟩
  simp [hu, hr, ← hCK, integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₃_eq,
    integralModel_a₄_eq, integralModel_a₆_eq, variableChange_a₆]
  ring1

/-- A variable change over the fraction field between integral Weierstrass equations descends to the
base ring if its `u` coefficient descends to a unit of the base ring. -/
theorem variableChange_integral_of_u_integral : ∃ CR : VariableChange R, CR.baseChange K = CK := by
  rcases r_integral_of_u_integral hCK hu, s_integral_of_u_integral hCK hu,
    t_integral_of_u_integral hCK hu with ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩
  exact ⟨⟨u, r, s, t⟩, by ext <;> simpa⟩

end UIntegral
end WeierstrassCurve

-- Affine counts, invariance and comparison with the local minimal model
-- adapted from constantterm/gln under Apache-2.0.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Motives/EllipticExample/LocalFactors.lean#L5-L29
namespace LocalCubic
open WeierstrassCurve Polynomial IsLocalRing

def count {k : Type*} [CommRing k] (W : WeierstrassCurve k) : ℕ := Nat.card {q : k × k // W.toAffine.Equation q.1 q.2}

section
variable {k k' : Type*} [Field k] [Field k'] (W : WeierstrassCurve k)

theorem card_point [Finite k] (h : W.Δ ≠ 0) : Nat.card W.toAffine.Point = count W + 1 := by
  have : W.IsElliptic := ⟨h.isUnit⟩
  rw [Nat.card_congr W.toAffine.pointEquiv]; exact Finite.card_option

theorem count_map (e : k ≃+* k') : count (W.map e.toRingHom) = count W :=
  (Nat.card_congr <| (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun q => (W.toAffine.map_equation (f := e.toRingHom) e.injective q.1 q.2).symm).symm

theorem count_smul (c : VariableChange k) : count (c • W) = count W := by
  have u := c.u.ne_zero
  let e : k × k ≃ k × k := ⟨fun q => (c.u ^ 2 * q.1 + c.r, c.u ^ 3 * q.2 + c.s * c.u ^ 2 * q.1 + c.t),
    fun q => ((q.1 - c.r) / c.u ^ 2, (q.2 - c.s * (q.1 - c.r) - c.t) / c.u ^ 3),
    fun q => by ext <;> dsimp only <;> field_simp <;> ring, fun q => by ext <;> dsimp only <;> field_simp <;> ring⟩
  refine Nat.card_congr (e.subtypeEquiv fun q => ?_)
  rw [Affine.equation_iff', Affine.equation_iff', ← mul_eq_zero_iff_left (pow_ne_zero 6 u)]
  refine Eq.congr_left ?_
  simp only [e, Equiv.coe_fn_mk, toAffine, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp; ring
end

-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/GoodReduction.lean#L10-L32
open NumberField IsDedekindDomain HeightOneSpectrum
theorem local_model {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {E : WeierstrassCurve K} {V : WeierstrassCurve R} {c : VariableChange K} (v : V.map (algebraMap R K) = c • E) (unit : IsUnit V.Δ) :
    (E.minimal R).HasGoodReduction R ∧ count ((E.minimal R).reduction R) = count (V.map (residue R)) := by
  have i : WeierstrassCurve.IsIntegral R (c • E) := ⟨V, v.symm⟩
  obtain ⟨k, hk⟩ : ∃ k : VariableChange K, k • c • E = E.minimal R := ⟨(E.exists_isMinimal R).choose * c⁻¹, by rw [mul_smul, inv_smul_smul]; rfl⟩
  have ker := IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid (A := R) (K := K)
  have one : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c • E).Δ = 1 := ker.ge ⟨V.Δ, unit, by rw [← v, map_Δ V]⟩
  have one' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (E.minimal R).Δ = 1 := by
    have b : k⁻¹ • E.minimal R = c • E := by rw [← hk, inv_smul_smul]
    have mx := (IsMinimal.val_Δ_maximal (R := R) (W := E.minimal R)).2 (j := k⁻¹) (by simpa only [b] using i)
    have l := (valuation_Δ_aux R (E.minimal R)).2
    simp only [b, one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral, one] at mx l
    exact l.antisymm (mx l)
  have vu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (k.u : K) = 1 := by
    rw [← hk, variableChange_Δ, map_mul, one, mul_one, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at one'
    simpa using (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 one'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := ker.le vu
  obtain ⟨r, hr⟩ := variableChange_integral_of_u_integral (R := R) hk (u := u) hu
  have model : integralModel R (E.minimal R) = r • V := map_injective (IsFractionRing.injective R K) <| by
    dsimp only
    rw [← map_variableChange, v]
    exact (baseChange_integralModel_eq R _).trans (hk.symm.trans (by rw [← hr]; rfl))
  exact ⟨⟨one'⟩, by rw [reduction, model, ← map_variableChange, count_smul]⟩

-- Finite field count by @Oceanswave, reused from the accepted R2.H1 proof.
-- https://github.com/lefttosolve2/open-math-agents/blob/ffeb3c271db9d2dcea966833d88563830b017bb9/proofs/SatoTateConjecture.satoTate_conjecture.R2.H1.lean#L59-L131
private def legSum (A B : ℤ) (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ x : ZMod p, legendreSym p ((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B)
/-- Exact fiber count for `y² = a` over `ZMod p` (`p` odd prime). -/
private lemma card_sq_eq_one_add_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)).card : ℤ) =
      1 + legendreSym p a := by
  by_cases ha0 : (a : ZMod p) = 0
  · have hleg : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha0
    have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ha0]
      exact sq_eq_zero_iff
    rw [hleg, hfilt, Finset.card_singleton]; norm_num
  · by_cases hsq : IsSquare (a : ZMod p)
    · have hleg : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha0).mpr hsq
      rcases hsq with ⟨u, hu⟩
      have hu0 : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact ha0 hu
      have hune : u ≠ -u := by
        intro heq
        have h2u : (2 : ZMod p) * u = 0 := by linear_combination heq
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
          have hp : p.Prime := Fact.out
          exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hp.two_le)
        exact hu0 ((mul_eq_zero.mp h2u).resolve_left h2ne)
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = {u, -u} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hu, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hleg, hfilt, Finset.card_pair hune]; norm_num
    · have hleg : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (a : ZMod p)) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hleg, hfilt, Finset.card_empty]; norm_num

private lemma card_short_eq_add_legSum (A B : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card : ℤ) =
      (p : ℤ) + legSum A B p := by
  classical
  have hfiber :
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p =>
        y ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy ⊢
      exact hxy
    · intro xy₁ _ xy₂ _ heq
      cases xy₁; cases xy₂
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      exact Prod.ext heq.1 heq.2
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
  rw [hfiber]
  push_cast
  have hterm : ∀ x : ZMod p,
      ((Finset.univ.filter fun y : ZMod p =>
        y ^ 2 = x ^ 3 + (A : ZMod p) * x + (B : ZMod p)).card : ℤ) =
      1 + legendreSym p ((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B) := by
    intro x
    have hcast : (((x.val : ℤ) ^ 3 + A * (x.val : ℤ) + B : ℤ) : ZMod p) =
        x ^ 3 + (A : ZMod p) * x + (B : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast]
    exact card_sq_eq_one_add_legendreSym hp2 _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rfl

def curve (A B : ℤ) (R : Type) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

theorem delta (A B : ℤ) (R : Type) [CommRing R] :
    (curve A B R).Δ = ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : R) := by
  simp [curve, Δ, b₂, b₄, b₆]
  ring

theorem elliptic (A B : ℤ) (hd : (-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) ≠ 0) :
    (curve A B ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, delta, isUnit_iff_ne_zero]
  exact_mod_cast hd

theorem curve_map (A B : ℤ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (curve A B R).map f = curve A B S := by ext <;> simp [curve]

lemma count_short (A B : ℤ) {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) :
    (count (curve A B (ZMod p)) : ℤ) = p +
      (∑ x ∈ Finset.range p, legendreSym p ((x : ℤ) ^ 3 + A * (x : ℤ) + B)) := by
  classical
  have e : count (curve A B (ZMod p)) =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)).card := by
    simp [count, curve, Affine.equation_iff, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [e, card_short_eq_add_legSum A B (by omega)]
  congr 1
  unfold legSum
  refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr x.val_lt)
    (fun x _ y _ h => ZMod.val_injective p h)
    (fun n hn => ⟨(n : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
    (fun _ _ => rfl)

lemma compare_at (A B : ℤ) (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ}
    (en : (Rat.HeightOneSpectrum.primesEquiv v).val = p) (hp : p.Prime)
    (h5 : 5 ≤ p) (d : ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2) :
    let W := ((curve A B ℚ).baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)
    W.HasGoodReduction (v.adicCompletionIntegers ℚ) ∧
    (p : ℤ) + 1 - (Nat.card (W.reduction (v.adicCompletionIntegers ℚ)).toAffine.Point : ℤ) =
      -(∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B)) := by
  let R := v.adicCompletionIntegers ℚ
  haveI : Fact p.Prime := ⟨hp⟩
  have e : ResidueField R ≃+* ZMod p := by
    subst p
    exact (ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField
  have unit : IsUnit (curve A B R).Δ := by
    rw [← residue_ne_zero_iff_isUnit]
    intro h
    have hd := congrArg e h
    rw [delta, map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h2 : ¬(p : ℤ) ∣ 2 := by
      intro h
      have hu : p ∣ 2 := by exact_mod_cast h
      have := Nat.le_of_dvd (by decide) hu
      omega
    have h16 : ¬(p : ℤ) ∣ -16 := by
      rw [show (-16 : ℤ) = -(2^4) by norm_num, dvd_neg]
      exact fun h => h2 (prime.dvd_of_dvd_pow h)
    exact (prime.dvd_or_dvd hd).elim h16 d
  let E := (curve A B ℚ).baseChange (v.adicCompletion ℚ)
  have hm : (curve A B R).map (algebraMap _ (v.adicCompletion ℚ)) =
      (1 : VariableChange (v.adicCompletion ℚ)) • E := by
    rw [one_smul, curve_map]
    exact (curve_map A B (algebraMap ℚ (v.adicCompletion ℚ))).symm
  obtain ⟨g,n⟩ := local_model hm unit
  refine ⟨g, ?_⟩
  haveI : Finite (ResidueField R) := Finite.of_equiv (ZMod p) e.symm.toEquiv
  rw [card_point _ ((hasGoodReduction_iff_isElliptic_reduction R).1 g).isUnit.ne_zero, n,
    ← count_map _ e, curve_map, curve_map, Nat.cast_add, Nat.cast_one, count_short A B h5]
  ring

end LocalCubic
open NumberField

theorem OMA.solution :
    OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1_H2_R1.H3 := by
  intro A B h
  refine ⟨LocalCubic.curve A B ℚ, LocalCubic.elliptic _ _ (mul_ne_zero (by norm_num) h), ?_⟩
  dsimp only
  intro p hp hd
  exact LocalCubic.compare_at A B _
    (congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p))
    p.property hp hd
