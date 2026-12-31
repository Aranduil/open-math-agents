/-
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H1.R2.H2.R1.H1`:
Meromorphic (in fact entire) continuation of the Hasse–Weil L-series of an elliptic curve
over `ℚ` attached to a weight-2 cusp form on `Γ₀(N)`.

Author: Xavier Butler (with AI research assistance).
-/
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2_H2_R1
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.CauchyIntegral

namespace WeakBsdCuspLContSub2

open scoped Real MatrixGroups
open Complex Filter MeasureTheory Topology Asymptotics
open UpperHalfPlane hiding I
open IsDedekindDomain NumberField Polynomial

/- ==========================================================================
   Section 1: Residue fields of completions of `ℚ` at finite places
   ========================================================================== -/

section ResidueFieldRat

private lemma exists_rat_sub_valued_lt_one (v : HeightOneSpectrum (𝓞 ℚ))
    (x : v.adicCompletionIntegers ℚ) :
    ∃ q : ℚ,
      Valued.v ((x : v.adicCompletion ℚ) - algebraMap ℚ (v.adicCompletion ℚ) q) < 1 := by
  have hnhds : {y : v.adicCompletion ℚ | Valued.v ((x : v.adicCompletion ℚ) - y) < 1} ∈
      𝓝 (x : v.adicCompletion ℚ) := by
    rw [Valued.mem_nhds]
    refine ⟨1, fun y hy => ?_⟩
    have hy' : Valued.v (y - (x : v.adicCompletion ℚ)) < 1 := by
      have h1 : Valued.v.restrict (y - (x : v.adicCompletion ℚ)) < (1 : _) := hy
      simpa [Valuation.restrict_lt_iff_lt_embedding] using h1
    change Valued.v ((x : v.adicCompletion ℚ) - y) < 1
    rwa [Valuation.map_sub_swap] at hy'
  have hdense : DenseRange (algebraMap ℚ (v.adicCompletion ℚ)) :=
    v.denseRange_algebraMap (K := ℚ)
  obtain ⟨y, ⟨q, hqy⟩, hy⟩ := hdense.inter_nhds_nonempty hnhds
  exact ⟨q, hqy ▸ hy⟩

private lemma exists_int_sub_rat_valuation_lt_one (v : HeightOneSpectrum (𝓞 ℚ))
    {q : ℚ} (hq : v.valuation ℚ q ≤ 1) :
    ∃ a : 𝓞 ℚ, v.valuation ℚ (q - algebraMap (𝓞 ℚ) ℚ a) < 1 := by
  let numO : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm q.num
  let denO : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm (q.den : ℤ)
  have hnum_coe : algebraMap (𝓞 ℚ) ℚ numO = (q.num : ℚ) := by
    simp [numO]
  have hden_coe : algebraMap (𝓞 ℚ) ℚ denO = (q.den : ℚ) := by
    simp [denO]
  have hq_eq : q = algebraMap (𝓞 ℚ) ℚ numO / algebraMap (𝓞 ℚ) ℚ denO := by
    rw [hnum_coe, hden_coe, Rat.num_div_den]
  have hden_not_mem : denO ∉ v.asIdeal := by
    intro hden_mem
    have hnum_lt : v.intValuation numO < 1 := by
      have h1 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ numO) ≤
          v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ denO) := by
        have hden0 : algebraMap (𝓞 ℚ) ℚ denO ≠ 0 := by
          rw [hden_coe]
          exact_mod_cast q.den_ne_zero
        have hdiv : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ numO) /
            v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ denO) ≤ 1 := by
          rwa [← map_div₀, ← hq_eq]
        have hpos : 0 < v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ denO) :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hden0)
        exact (div_le_one₀ hpos).mp hdiv
      rw [v.valuation_of_algebraMap, v.valuation_of_algebraMap] at h1
      exact lt_of_le_of_lt h1 ((v.intValuation_lt_one_iff_mem denO).mpr hden_mem)
    have hnum_mem : numO ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem numO).mp hnum_lt
    have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
    obtain ⟨u, w, huw⟩ := hcop
    let uO : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm u
    let wO : 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm w
    have h1_mem : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
      have hlin : uO * numO + wO * denO = 1 := by
        apply Rat.ringOfIntegersEquiv.injective
        simp [uO, wO, numO, denO, huw]
      rw [← hlin]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left uO hnum_mem)
        (v.asIdeal.mul_mem_left wO hden_mem)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr h1_mem)
  have htop : Ideal.span {denO} ⊔ v.asIdeal = ⊤ := by
    by_contra hne
    have heq := v.isMaximal.eq_of_le hne le_sup_right
    have hmem : denO ∈ v.asIdeal := by
      rw [heq]
      exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton denO))
    exact hden_not_mem hmem
  have h1_sup : (1 : 𝓞 ℚ) ∈ Ideal.span {denO} ⊔ v.asIdeal := by
    rw [htop]
    trivial
  rw [Submodule.mem_sup] at h1_sup
  obtain ⟨y, hy, z, hz, hyz⟩ := h1_sup
  rw [Ideal.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  refine ⟨numO * c, ?_⟩
  have hden0 : algebraMap (𝓞 ℚ) ℚ denO ≠ 0 := by
    rw [hden_coe]
    exact_mod_cast q.den_ne_zero
  have hdiff : q - algebraMap (𝓞 ℚ) ℚ (numO * c) =
      algebraMap (𝓞 ℚ) ℚ (numO * z) / algebraMap (𝓞 ℚ) ℚ denO := by
    rw [hq_eq, map_mul, map_mul]
    have hcz : algebraMap (𝓞 ℚ) ℚ denO * algebraMap (𝓞 ℚ) ℚ c + algebraMap (𝓞 ℚ) ℚ z = 1 := by
      rw [← map_mul, ← map_add, hyz, map_one]
    rw [div_sub' hden0, div_eq_div_iff hden0 hden0]
    linear_combination -(algebraMap (𝓞 ℚ) ℚ numO * algebraMap (𝓞 ℚ) ℚ denO) * hcz
  rw [hdiff, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]
  have hden_val : v.intValuation denO = 1 :=
    (v.intValuation_eq_one_iff).mpr hden_not_mem
  rw [hden_val, div_one]
  exact (v.intValuation_lt_one_iff_mem _).mpr (v.asIdeal.mul_mem_left numO hz)

private noncomputable def residueFieldHom (v : HeightOneSpectrum (𝓞 ℚ)) :
    𝓞 ℚ →+* IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) :=
  (IsLocalRing.residue (v.adicCompletionIntegers ℚ)).comp
    (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ))

private lemma ker_residueFieldHom (v : HeightOneSpectrum (𝓞 ℚ)) :
    RingHom.ker (residueFieldHom v) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, residueFieldHom, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one (K := ℚ) (v := v)]
  have hval : Valued.v ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) r : v.adicCompletion ℚ)) =
      v.intValuation r := by
    have h1 : Valued.v ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) r : v.adicCompletion ℚ)) =
        v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ r) := by
      change Valued.v (r : v.adicCompletion ℚ) = v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ r)
      exact v.valuedAdicCompletion_eq_valuation (K := ℚ) r
    rw [h1, v.valuation_of_algebraMap]
  rw [hval]
  have hle : v.intValuation r ≤ 1 := v.intValuation_le_one r
  constructor
  · intro hne
    exact (v.intValuation_lt_one_iff_mem r).mp (lt_of_le_of_ne hle hne)
  · intro hmem
    exact ne_of_lt ((v.intValuation_lt_one_iff_mem r).mpr hmem)

private lemma surjective_residueFieldHom (v : HeightOneSpectrum (𝓞 ℚ)) :
    Function.Surjective (residueFieldHom v) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨q, hq⟩ := exists_rat_sub_valued_lt_one v x
  let qC : v.adicCompletion ℚ := algebraMap ℚ (v.adicCompletion ℚ) q
  have hqv : v.valuation ℚ q ≤ 1 := by
    have h1 : Valued.v qC ≤
        max (Valued.v (x : v.adicCompletion ℚ)) (Valued.v ((x : v.adicCompletion ℚ) - qC)) := by
      have hsub : qC = (x : v.adicCompletion ℚ) - ((x : v.adicCompletion ℚ) - qC) := by ring
      conv_lhs => rw [hsub]
      exact (Valued.v (R := v.adicCompletion ℚ)).map_sub _ _
    have hx_le : Valued.v (x : v.adicCompletion ℚ) ≤ (1 : WithZero (Multiplicative ℤ)) := x.2
    have hle1 : Valued.v qC ≤ (1 : WithZero (Multiplicative ℤ)) :=
      le_trans h1 (max_le hx_le (le_of_lt hq))
    have hvalq : Valued.v qC = v.valuation ℚ q := by
      have hcoe : qC = ((q : WithVal (v.valuation ℚ)) : v.adicCompletion ℚ) := rfl
      rw [hcoe]
      exact v.valuedAdicCompletion_eq_valuation' q
    rwa [hvalq] at hle1
  obtain ⟨a, ha⟩ := exists_int_sub_rat_valuation_lt_one v hqv
  refine ⟨a, ?_⟩
  rw [residueFieldHom, RingHom.comp_apply, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one (K := ℚ) (v := v)]
  have hsub_val : Valued.v ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a - x :
      v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) < 1 := by
    let diffC : v.adicCompletion ℚ := algebraMap ℚ (v.adicCompletion ℚ) (q - algebraMap (𝓞 ℚ) ℚ a)
    have hsplit : ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a - x :
        v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
        -diffC - ((x : v.adicCompletion ℚ) - qC) := by
      have hcoe_sub : ((algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) a - x :
          v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
          algebraMap ℚ (v.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ a) - (x : v.adicCompletion ℚ) :=
        rfl
      have hdiff_coe : diffC = qC - algebraMap ℚ (v.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ a) :=
        map_sub (algebraMap ℚ (v.adicCompletion ℚ)) q (algebraMap (𝓞 ℚ) ℚ a)
      rw [hcoe_sub, hdiff_coe]
      ring
    rw [hsplit]
    have h1 : Valued.v (-diffC) < 1 := by
      rw [Valuation.map_neg]
      have hval_diff : Valued.v diffC = v.valuation ℚ (q - algebraMap (𝓞 ℚ) ℚ a) := by
        have hcoe : diffC =
            (((q - algebraMap (𝓞 ℚ) ℚ a : ℚ) : WithVal (v.valuation ℚ)) : v.adicCompletion ℚ) :=
          rfl
        rw [hcoe]
        exact v.valuedAdicCompletion_eq_valuation' (q - algebraMap (𝓞 ℚ) ℚ a)
      rw [hval_diff]
      exact ha
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hq)
  exact ne_of_lt hsub_val

private noncomputable def residueFieldEquivQuot (v : HeightOneSpectrum (𝓞 ℚ)) :
    (𝓞 ℚ ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) :=
  (Ideal.quotEquivOfEq (ker_residueFieldHom v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_residueFieldHom v))

private lemma natCard_residueField_eq_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquivQuot v).toEquiv, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply]

private lemma exists_prime_asIdeal (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, Nat.Prime p ∧
      Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) v.asIdeal = Ideal.span {(p : ℤ)} := by
  let I : Ideal ℤ := Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) v.asIdeal
  have hI_prime : I.IsPrime :=
    Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    have h1 : Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) I = v.asIdeal :=
      Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.bijective
    rw [← h1, hbot]
    exact Ideal.comap_bot_of_injective _ Rat.ringOfIntegersEquiv.injective
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hI_eq : I = Ideal.span {g} := hg
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hI_ne_bot
    rw [hI_eq, h0, Ideal.span_singleton_eq_bot]
  have hg_prime : Prime g := by
    rw [← Ideal.span_singleton_prime hg_ne, ← hI_eq]
    exact hI_prime
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
  change I = Ideal.span {(g.natAbs : ℤ)}
  rw [hI_eq]
  rcases Int.natAbs_eq g with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    exact Ideal.span_singleton_neg _

private lemma absNorm_asIdeal_eq_prime (v : HeightOneSpectrum (𝓞 ℚ))
    {p : ℕ} (hp : Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) v.asIdeal =
      Ideal.span {(p : ℤ)}) :
    Ideal.absNorm v.asIdeal = p := by
  have heq : (𝓞 ℚ ⧸ v.asIdeal) ≃+* (ℤ ⧸ Ideal.span {(p : ℤ)}) := by
    rw [← hp]
    exact Ideal.quotientEquiv v.asIdeal
      (Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) v.asIdeal)
      Rat.ringOfIntegersEquiv rfl
  have heq2 : (ℤ ⧸ Ideal.span {(p : ℤ)}) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (heq.trans heq2).toEquiv, Nat.card_zmod]

private lemma natCard_residueField_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.Prime (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  obtain ⟨p, hp, hmap⟩ := exists_prime_asIdeal v
  rw [natCard_residueField_eq_absNorm, absNorm_asIdeal_eq_prime v hmap]
  exact hp

private lemma natCard_residueField_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  intro v₁ v₂ h
  simp only [natCard_residueField_eq_absNorm] at h
  obtain ⟨p₁, _, hmap₁⟩ := exists_prime_asIdeal v₁
  obtain ⟨p₂, _, hmap₂⟩ := exists_prime_asIdeal v₂
  rw [absNorm_asIdeal_eq_prime v₁ hmap₁, absNorm_asIdeal_eq_prime v₂ hmap₂] at h
  subst h
  apply HeightOneSpectrum.ext
  have h1 : Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
      (Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) v₁.asIdeal) = v₁.asIdeal :=
    Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.bijective
  have h2 : Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
      (Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) v₂.asIdeal) = v₂.asIdeal :=
    Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.bijective
  rw [← h1, ← h2, hmap₁, hmap₂]

private lemma northcott_natCard_residueField :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun B => ?_⟩
  exact (Set.finite_Iic B).preimage natCard_residueField_injective.injOn

private lemma finite_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
  Nat.finite_of_card_ne_zero (natCard_residueField_prime v).ne_zero

end ResidueFieldRat

/- ==========================================================================
   Section 2: Point count bounds on Weierstrass curves over finite fields
   ========================================================================== -/

section PointCountBounds

private lemma quadratic_roots_card_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b c : F) :
    (Finset.univ.filter (fun y : F => y ^ 2 + b * y + c = 0)).card ≤ 2 := by
  let P : F[X] := X ^ 2 + C b * X + C c
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff 2 = 0 := by rw [h0]; simp
    simp [P] at hcoeff
  have hdeg : P.natDegree ≤ 2 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hsub : (Finset.univ.filter (fun y : F => y ^ 2 + b * y + c = 0)).val ⊆ P.roots := by
    intro y hy
    rw [Finset.mem_val, Finset.mem_filter] at hy
    rw [mem_roots hP_ne, IsRoot.def]
    simpa [P] using hy.2
  have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  exact le_trans hle (le_trans (Polynomial.card_roots' P) hdeg)

private lemma natCard_point_bounds_trivial {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S := Finset.univ.filter (fun xy : F × F => W.toAffine.Equation xy.1 xy.2)
  have hcard_S : S.card ≤ 2 * Fintype.card F := by
    have hfib : S.card = ∑ x : F, (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).card := by
      have hbi : S = Finset.univ.biUnion (fun x : F =>
          (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).map
            ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, y⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro h; exact ⟨x, y, h, rfl⟩
        · rintro ⟨_, _, h, heq⟩; cases heq; exact h
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        exact Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨_, _, heq1⟩ := h1
          obtain ⟨_, _, heq2⟩ := h2
          exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    rw [hfib]
    calc ∑ x : F, (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).card
        ≤ ∑ _x : F, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have heq : Finset.univ.filter (fun y : F => W.toAffine.Equation x y) =
              Finset.univ.filter (fun y : F =>
                y ^ 2 + (W.a₁ * x + W.a₃) * y + (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              WeierstrassCurve.Affine.equation_iff]
            constructor <;> intro h <;> linear_combination h
          rw [heq]
          exact quadratic_roots_card_le_two _ _
      _ = 2 * Fintype.card F := by simp [mul_comm]
  let f : W.toAffine.Point → Option S := fun P =>
    match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩⟩
  have hf_inj : Function.Injective f := by
    intro P₁ P₂ heq
    cases P₁ with
    | zero =>
      cases P₂ with
      | zero => rfl
      | some x₂ y₂ h₂ => simp [f] at heq
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => simp [f] at heq
      | some x₂ y₂ h₂ =>
        simp only [f, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
  have : Finite W.toAffine.Point := Finite.of_injective f hf_inj
  let _ : Fintype W.toAffine.Point := Fintype.ofFinite _
  constructor
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨WeierstrassCurve.Affine.Point.zero⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc Fintype.card W.toAffine.Point
        ≤ Fintype.card (Option S) := Fintype.card_le_of_injective f hf_inj
      _ = S.card + 1 := by simp
      _ ≤ 2 * Fintype.card F + 1 := by omega

private lemma abs_ap_le_q_trivial {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) :
    |((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ))| ≤ (Nat.card F : ℤ) := by
  obtain ⟨h1, h2⟩ := natCard_point_bounds_trivial W
  rw [abs_le]
  omega

/- --- Stepanov's polynomial method for finite fields of prime order p ≥ 10000 --- -/

private lemma charP_of_card_prime {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p) : CharP F p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (p : F) = 0 := by
    have hadd : p • (1 : F) = 0 := by
      rw [← hcard]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (1 : F)))
    simpa using hadd
  exact (CharP.charP_iff_prime_eq_zero hp).mpr h1

private lemma natDegree_iterate_derivative_le {F : Type*} [CommRing F] (r : ℕ) (P : F[X]) :
    (derivative^[r] P).natDegree + r ≤ P.natDegree ∨ derivative^[r] P = 0 := by
  induction r generalizing P with
  | zero => left; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    rcases ih (derivative P) with h | h
    · by_cases hd : derivative P = 0
      · right; rw [hd, iterate_derivative_zero]
      · left
        have h1 : (derivative P).natDegree + 1 ≤ P.natDegree := by
          have hpos : 0 < P.natDegree := by
            by_contra h0
            have hdeg0 : P.natDegree = 0 := by omega
            rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C] at hd
            exact hd rfl
          have hle := natDegree_derivative_le P
          omega
        omega
    · right; exact h

private lemma eval_iterate_derivative_X_sub_C_pow_mul {F : Type*} [CommRing F]
    (x : F) (k : ℕ) (Q : F[X]) :
    (derivative^[k] ((X - C x) ^ k * Q)).eval x = (k.factorial : F) * Q.eval x := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hderiv : derivative ((X - C x) ^ (k + 1) * Q) =
        (X - C x) ^ k * (((k + 1 : ℕ) : F[X]) * Q + (X - C x) * derivative Q) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, C_eq_natCast, Nat.add_sub_cancel]
      ring
    rw [hderiv, ih]
    simp [Nat.factorial_succ]
    ring

private lemma dvd_pow_of_eval_iterate_derivative_eq_zero {F : Type*} [Field F]
    {p : ℕ} (hp : Nat.Prime p) [CharP F p]
    (P : F[X]) (x : F) {K : ℕ} (hKp : K ≤ p)
    (hvan : ∀ r < K, (derivative^[r] P).eval x = 0) :
    (X - C x) ^ K ∣ P := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨Q, hQ⟩ := ih (by omega) (fun r hr => hvan r (by omega))
    have hK : (derivative^[K] P).eval x = 0 := hvan K (by omega)
    rw [hQ, eval_iterate_derivative_X_sub_C_pow_mul] at hK
    have hfac_ne : (K.factorial : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ K.factorial := (CharP.cast_eq_zero_iff F p K.factorial).mp h0
      have hle : p ≤ K := hp.dvd_factorial.mp hdvd
      omega
    have hQx : Q.eval x = 0 := (mul_eq_zero.mp hK).resolve_left hfac_ne
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQx
    refine ⟨R, ?_⟩
    rw [hQ, hR]
    ring

private lemma prod_X_sub_C_pow_dvd {F : Type*} [Field F] (S : Finset F) (K : ℕ) (P : F[X])
    (h : ∀ x ∈ S, (X - C x) ^ K ∣ P) :
    (∏ x ∈ S, (X - C x) ^ K) ∣ P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : (X - C a) ^ K ∣ P := h a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ x ∈ s, (X - C x) ^ K) ∣ P :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hcop : IsCoprime ((X - C a) ^ K) (∏ x ∈ s, (X - C x) ^ K) := by
      refine IsCoprime.prod_right fun b hb => ?_
      have hne : a ≠ b := fun heq => ha (heq ▸ hb)
      have hlin : IsCoprime (X - C a) (X - C b) := by
        refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
        calc C (b - a)⁻¹ * (X - C a) + (-C (b - a)⁻¹) * (X - C b)
            = C ((b - a)⁻¹ * (b - a)) := by simp [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]
      exact (hlin.pow_left).pow_right
    exact hcop.mul_dvd ha_dvd hs_dvd

private lemma derivative_mul_X_pow_p_mul {F : Type*} [CommRing F]
    {p : ℕ} [CharP F p] (A : F[X]) (j : ℕ) :
    derivative (A * X ^ (p * j)) = derivative A * X ^ (p * j) := by
  rw [derivative_mul, derivative_X_pow]
  have hp0 : C ((p * j : ℕ) : F) = 0 := by
    rw [Nat.cast_mul, CharP.cast_eq_zero F p, zero_mul, map_zero]
  rw [hp0, zero_mul, mul_zero, add_zero]

private lemma g_mul_derivative_pow {F : Type*} [CommRing F] (g : F[X]) (r : ℕ) :
    g * derivative (g ^ r) = ((r : ℕ) : F[X]) * g ^ r * derivative g := by
  cases r with
  | zero => simp
  | succ r =>
    rw [derivative_pow, C_eq_natCast, Nat.add_sub_cancel]
    ring

private noncomputable def stepanovOp {F : Type*} [CommRing F] (g : F[X]) (h : ℕ) :
    ℕ → F[X] →ₗ[F] F[X]
  | 0 => LinearMap.id
  | r + 1 =>
    let Tr := stepanovOp g h r
    { toFun := fun v => g * derivative (Tr v) + C ((h : F) - (r : F)) * derivative g * Tr v
      map_add' := fun v₁ v₂ => by simp only [map_add]; ring
      map_smul' := fun c v => by
        rw [LinearMap.map_smul, derivative_smul]
        simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul]
        ring }

private lemma stepanovOp_identity {F : Type*} [CommRing F] {p : ℕ} [CharP F p]
    (g : F[X]) (h : ℕ) (v : F[X]) (j : ℕ) :
    ∀ r : ℕ,
      g ^ r * derivative^[r] (g ^ h * v * X ^ (p * j)) =
        g ^ h * stepanovOp g h r v * X ^ (p * j) := by
  intro r
  induction r with
  | zero => simp [stepanovOp]
  | succ r ih =>
    have hdiff := congr_arg (fun P => g * derivative P) ih
    have hlhs : g * derivative (g ^ r * derivative^[r] (g ^ h * v * X ^ (p * j))) =
        ((r : ℕ) : F[X]) * derivative g * (g ^ r * derivative^[r] (g ^ h * v * X ^ (p * j))) +
          g ^ (r + 1) * derivative^[r + 1] (g ^ h * v * X ^ (p * j)) := by
      rw [derivative_mul, mul_add, ← mul_assoc, g_mul_derivative_pow,
        Function.iterate_succ_apply']
      ring
    have hrhs : g * derivative (g ^ h * stepanovOp g h r v * X ^ (p * j)) =
        ((h : ℕ) : F[X]) * derivative g * (g ^ h * stepanovOp g h r v * X ^ (p * j)) +
          g ^ h * (g * derivative (stepanovOp g h r v)) * X ^ (p * j) := by
      rw [derivative_mul_X_pow_p_mul, derivative_mul]
      have h1 : g * ((derivative (g ^ h) * stepanovOp g h r v +
          g ^ h * derivative (stepanovOp g h r v)) * X ^ (p * j)) =
          (g * derivative (g ^ h)) * stepanovOp g h r v * X ^ (p * j) +
            g ^ h * (g * derivative (stepanovOp g h r v)) * X ^ (p * j) := by ring
      rw [h1, g_mul_derivative_pow]
      ring
    rw [hlhs, hrhs, ih] at hdiff
    have hsub : g ^ (r + 1) * derivative^[r + 1] (g ^ h * v * X ^ (p * j)) =
        g ^ h * (g * derivative (stepanovOp g h r v) +
          C ((h : F) - (r : F)) * derivative g * stepanovOp g h r v) * X ^ (p * j) := by
      have hC : C ((h : F) - (r : F)) = ((h : ℕ) : F[X]) - ((r : ℕ) : F[X]) := by
        simp [map_sub]
      rw [hC]
      linear_combination hdiff
    simpa [stepanovOp] using hsub

private lemma stepanovOp_mem_degreeLT {F : Type*} [Field F] (g : F[X]) (hg_deg : g.natDegree ≤ 3)
    (h L : ℕ) (v : F[X]) (hv : v ∈ degreeLT F L) :
    ∀ r : ℕ, stepanovOp g h r v ∈ degreeLT F (L + 2 * r) := by
  intro r
  induction r with
  | zero => simpa [stepanovOp] using hv
  | succ r ih =>
    simp only [stepanovOp, LinearMap.coe_mk, AddHom.coe_mk, mem_degreeLT]
    rw [mem_degreeLT] at ih
    have hdg : (derivative g).degree < 3 := by
      by_cases hd : derivative g = 0
      · rw [hd, degree_zero]; exact WithBot.bot_lt_coe 3
      · rw [degree_eq_natDegree hd]
        have h1 : (derivative g).natDegree ≤ g.natDegree - 1 := natDegree_derivative_le g
        have h2 : (derivative g).natDegree < 3 := by
          by_cases hg0 : g.natDegree = 0
          · rw [eq_C_of_natDegree_eq_zero hg0, derivative_C] at hd; exact (hd rfl).elim
          · omega
        exact_mod_cast h2
    have hterm1 : (g * derivative (stepanovOp g h r v)).degree < ↑(L + 2 * (r + 1)) := by
      by_cases h0 : derivative (stepanovOp g h r v) = 0
      · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
      · have htr_ne : stepanovOp g h r v ≠ 0 := by
          intro htr; rw [htr, derivative_zero] at h0; exact h0 rfl
        rw [degree_eq_natDegree htr_ne] at ih
        have htr_lt : (stepanovOp g h r v).natDegree < L + 2 * r := by exact_mod_cast ih
        have hder_lt : (derivative (stepanovOp g h r v)).natDegree + 1 < L + 2 * r := by
          have hpos : 0 < (stepanovOp g h r v).natDegree := by
            by_contra hle0
            have hdeg0 : (stepanovOp g h r v).natDegree = 0 := by omega
            rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C] at h0
            exact h0 rfl
          have hle := natDegree_derivative_le (stepanovOp g h r v)
          omega
        by_cases hg0 : g = 0
        · rw [hg0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_mul, degree_eq_natDegree hg0, degree_eq_natDegree h0]
          norm_cast
          omega
    have hterm2 : (C ((h : F) - (r : F)) * derivative g * stepanovOp g h r v).degree <
        ↑(L + 2 * (r + 1)) := by
      by_cases h0 : C ((h : F) - (r : F)) * derivative g * stepanovOp g h r v = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      · have hc_ne : ((h : F) - (r : F)) ≠ 0 := by
          intro hc; rw [hc, map_zero, zero_mul, zero_mul] at h0; exact h0 rfl
        have hdg_ne : derivative g ≠ 0 := by
          intro hdg0; rw [hdg0, mul_zero, zero_mul] at h0; exact h0 rfl
        have htr_ne : stepanovOp g h r v ≠ 0 := by
          intro htr0; rw [htr0, mul_zero] at h0; exact h0 rfl
        rw [degree_eq_natDegree htr_ne] at ih
        rw [degree_eq_natDegree hdg_ne] at hdg
        have htr_lt : (stepanovOp g h r v).natDegree < L + 2 * r := by exact_mod_cast ih
        have hdg_lt : (derivative g).natDegree < 3 := by exact_mod_cast hdg
        rw [degree_mul, degree_mul, degree_C hc_ne, zero_add,
          degree_eq_natDegree hdg_ne, degree_eq_natDegree htr_ne]
        norm_cast
        omega
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hterm1 hterm2)

private noncomputable def stepanovUOp {F : Type*} [CommRing F] (g : F[X]) (r : ℕ) :
    F[X] →ₗ[F] F[X] where
  toFun u := g ^ r * derivative^[r] u
  map_add' u₁ u₂ := by
    have hadd : ∀ k (a b : F[X]), derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
      intro k; induction k with
      | zero => intro a b; rfl
      | succ k ih => intro a b; rw [Function.iterate_succ_apply, derivative_add, ih]; rfl
    rw [hadd, mul_add]
  map_smul' c u := by
    have hsmul : ∀ k (a : F[X]), derivative^[k] (c • a) = c • derivative^[k] a := by
      intro k; induction k with
      | zero => intro a; rfl
      | succ k ih => intro a; rw [Function.iterate_succ_apply, derivative_smul, ih]; rfl
    rw [hsmul, RingHom.id_apply, mul_smul_comm]

private lemma stepanovUOp_mem_degreeLT {F : Type*} [Field F] (g : F[X]) (hg_deg : g.natDegree ≤ 3)
    (L r : ℕ) (u : F[X]) (hu : u ∈ degreeLT F L) :
    stepanovUOp g r u ∈ degreeLT F (L + 2 * r) := by
  cases r with
  | zero =>
    simpa [stepanovUOp] using hu
  | succ r =>
    simp only [stepanovUOp, LinearMap.coe_mk, AddHom.coe_mk, mem_degreeLT]
    rw [mem_degreeLT] at hu
    by_cases h0 : g ^ (r + 1) * derivative^[r + 1] u = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · have hg_ne : g ≠ 0 := by
        intro hg0
        rw [hg0, zero_pow (Nat.succ_ne_zero r), zero_mul] at h0
        exact h0 rfl
      have hdu_ne : derivative^[r + 1] u ≠ 0 := by
        intro hd; rw [hd, mul_zero] at h0; exact h0 rfl
      have hu_ne : u ≠ 0 := by
        intro hu0; rw [hu0, iterate_derivative_zero] at hdu_ne; exact hdu_ne rfl
      rw [degree_eq_natDegree hu_ne] at hu
      have hu_lt : u.natDegree < L := by exact_mod_cast hu
      have hdu_le : (derivative^[r + 1] u).natDegree + (r + 1) ≤ u.natDegree :=
        (natDegree_iterate_derivative_le (r + 1) u).resolve_right hdu_ne
      have hgr_ne : g ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hg_ne
      rw [degree_mul, degree_eq_natDegree hgr_ne, degree_eq_natDegree hdu_ne]
      have hgr_le : (g ^ (r + 1)).natDegree ≤ 3 * (r + 1) :=
        le_trans natDegree_pow_le (Nat.mul_le_mul_left (r + 1) hg_deg |> fun h => by linarith)
      norm_cast
      omega

private lemma iterate_derivative_mul_X_pow_p_mul {F : Type*} [CommRing F] {p : ℕ} [CharP F p]
    (u : F[X]) (j r : ℕ) :
    derivative^[r] (u * X ^ (p * j)) = derivative^[r] u * X ^ (p * j) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, derivative_mul_X_pow_p_mul, ih,
      Function.iterate_succ_apply]

private lemma finset_sum_iterate_derivative {F : Type*} [CommRing F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) (r : ℕ) :
    derivative^[r] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[r] (f i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, derivative_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply']

private lemma coeff_p_expansion {F : Type*} [CommRing F] {p M L : ℕ} (hLp : L ≤ p)
    (u : Fin M → F[X]) (hu : ∀ j, u j ∈ degreeLT F L)
    (j : Fin M) (d : ℕ) (hd : d < L) :
    (∑ i : Fin M, u i * X ^ (p * i.1)).coeff (p * j.1 + d) = (u j).coeff d := by
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_mul_X_pow']
    split_ifs with h
    · congr 1; omega
    · omega
  · intro i _ hij
    rw [coeff_mul_X_pow']
    split_ifs with h
    · have hne : i.1 ≠ j.1 := fun heq => hij (Fin.ext heq)
      have hlt : i.1 < j.1 := by
        by_contra hge
        have hgt : j.1 < i.1 := by omega
        have hmul : p * (j.1 + 1) ≤ p * i.1 := Nat.mul_le_mul_left p (by omega)
        have hmul' : p * j.1 + p ≤ p * i.1 := by linarith
        omega
      have hmul : p * (i.1 + 1) ≤ p * j.1 := Nat.mul_le_mul_left p (by omega)
      have hmul' : p * i.1 + p ≤ p * j.1 := by linarith
      have hsub_ge : L ≤ p * j.1 + d - p * i.1 := by omega
      exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (hu i))
        (by exact_mod_cast hsub_ge))
    · rfl
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

private lemma natDegree_mod_p_lt_L {F : Type*} [CommRing F] {p M L : ℕ} (hLp : L ≤ p)
    (u : Fin M → F[X]) (hu : ∀ j, u j ∈ degreeLT F L)
    (hU : ∑ i : Fin M, u i * X ^ (p * i.1) ≠ 0) :
    (∑ i : Fin M, u i * X ^ (p * i.1)).natDegree % p < L := by
  set U := ∑ i : Fin M, u i * X ^ (p * i.1)
  have hlc : U.coeff U.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hU
  rw [finsetSum_coeff] at hlc
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlc
  rw [coeff_mul_X_pow'] at hj
  split_ifs at hj with hle
  · have hd_lt : U.natDegree - p * j.1 < L := by
      by_contra hge
      push Not at hge
      have h0 : (u j).coeff (U.natDegree - p * j.1) = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (hu j))
          (by exact_mod_cast hge))
      exact hj h0
    have heq : U.natDegree = p * j.1 + (U.natDegree - p * j.1) := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hd_lt hLp)]
    exact hd_lt
  · exact (hj rfl).elim

private lemma p_expansion_ne_zero {F : Type*} [CommRing F] {p M L : ℕ} (hLp : L ≤ p)
    (u : Fin M → F[X]) (hu : ∀ j, u j ∈ degreeLT F L) (hne : u ≠ 0) :
    ∑ i : Fin M, u i * X ^ (p * i.1) ≠ 0 := by
  intro hzero
  apply hne
  funext j
  ext d
  by_cases hd : d < L
  · have h := coeff_p_expansion hLp u hu j d hd
    rw [hzero, coeff_zero] at h
    exact h.symm
  · push Not at hd
    simp only [Pi.zero_apply, coeff_zero]
    exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.mp (hu j))
      (by exact_mod_cast hd))

private lemma p_expansion_natDegree_le {F : Type*} [CommRing F] {p M L : ℕ} (hM : 0 < M)
    (u : Fin M → F[X]) (hu : ∀ j, u j ∈ degreeLT F L) :
    (∑ i : Fin M, u i * X ^ (p * i.1)).natDegree ≤ (M - 1) * p + L := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  by_cases hui : u i = 0
  · simp [hui]
  · have hdeg : (u i).natDegree < L := by
      have h1 := mem_degreeLT.mp (hu i)
      rw [degree_eq_natDegree hui] at h1
      exact_mod_cast h1
    calc (u i * X ^ (p * i.1)).natDegree
        ≤ (u i).natDegree + (X ^ (p * i.1) : F[X]).natDegree := natDegree_mul_le
      _ ≤ (u i).natDegree + p * i.1 := by gcongr; exact natDegree_X_pow_le _
      _ ≤ (M - 1) * p + L := by
        have hi : i.1 ≤ M - 1 := by omega
        have hmul : i.1 * p ≤ (M - 1) * p := Nat.mul_le_mul_right p hi
        nlinarith

private lemma finrank_degreeLT_eq {F : Type*} [Field F] (n : ℕ) :
    Module.finrank F (degreeLT F n) = n := by
  rw [(Polynomial.degreeLTEquiv F n).finrank_eq, Module.finrank_fin_fun]

private lemma finiteDimensional_degreeLT {F : Type*} [Field F] (n : ℕ) :
    FiniteDimensional F (degreeLT F n) :=
  (Polynomial.degreeLTEquiv F n).symm.finiteDimensional

private lemma stepanov_param_ineqs {p m M K L : ℕ}
    (hp_ge : 10000 ≤ p) (hm : m = Nat.sqrt p) (hM : M = m / 10)
    (hK : K = 2 * M - 1) (hL : L = 20 * M ^ 2) :
    10 ≤ M ∧ 2 * L + 3 < p ∧ L ≤ p ∧ K ≤ p ∧ K * (L + 2 * K + M) < 2 * M * L := by
  have hm_ge : 100 ≤ m := by
    rw [hm]; exact Nat.le_sqrt.mpr (by omega)
  have hm_sq_le : m ^ 2 ≤ p := by
    rw [hm]; simpa [sq] using Nat.sqrt_le p
  have hM_ge : 10 ≤ M := by omega
  have h10M_le : 10 * M ≤ m := by omega
  have h100M2_le : 100 * M ^ 2 ≤ p := by
    have h1 : (10 * M) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h10M_le 2
    nlinarith
  have h2L3_lt : 2 * L + 3 < p := by
    rw [hL]; nlinarith
  have hLp : L ≤ p := by omega
  have hKp : K ≤ p := by
    have hK_le : K ≤ 2 * M := by rw [hK]; exact Nat.sub_le _ _
    have h2M_le : 2 * M ≤ 100 * M ^ 2 := by nlinarith
    omega
  have hdim_lt : K * (L + 2 * K + M) < 2 * M * L := by
    zify [show 1 ≤ 2 * M by omega] at hK ⊢
    have hLZ : (L : ℤ) = 20 * (M : ℤ) ^ 2 := by exact_mod_cast hL
    have hM10 : (10 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_ge
    nlinarith
  exact ⟨hM_ge, h2L3_lt, hLp, hKp, hdim_lt⟩

private lemma stepanov_card_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p) (hp_ge : 10000 ≤ p)
    (g : F[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = 3)
    (ε : F) (hε : ε = 1 ∨ ε = -1) :
    let m := Nat.sqrt p
    let M := m / 10
    let L := 20 * M ^ 2
    2 * (2 * M - 1) *
      (Finset.univ.filter (fun x : F => (g.eval x) ^ ((p - 1) / 2) = ε)).card ≤
      (2 * M + 1) * p + 2 * L := by
  have : CharP F p := charP_of_card_prime hp hcard
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let h : ℕ := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    obtain ⟨k, hk⟩ := hp_odd
    omega
  let m := Nat.sqrt p
  let M := m / 10
  let K := 2 * M - 1
  let L := 20 * M ^ 2
  obtain ⟨hM_ge, h2L3_lt, hLp, hKp, hdim_lt⟩ :=
    stepanov_param_ineqs hp_ge rfl rfl rfl rfl
  let Dom := (Fin M → degreeLT F L) × (Fin M → degreeLT F L)
  let Cod := Fin K → degreeLT F (L + 2 * K + M)
  have : FiniteDimensional F (degreeLT F L) := finiteDimensional_degreeLT L
  have : FiniteDimensional F (degreeLT F (L + 2 * K + M)) :=
    finiteDimensional_degreeLT (L + 2 * K + M)
  have hmem_cod : ∀ (r : Fin K) (u v : Fin M → degreeLT F L),
      (∑ j : Fin M, (stepanovUOp g r.1 (u j).1 + ε • stepanovOp g h r.1 (v j).1) * X ^ j.1) ∈
        degreeLT F (L + 2 * K + M) := by
    intro r u v
    refine Submodule.sum_mem _ fun j _ => ?_
    have hu_mem : stepanovUOp g r.1 (u j).1 ∈ degreeLT F (L + 2 * r.1) :=
      stepanovUOp_mem_degreeLT g hg_deg.le L r.1 (u j).1 (u j).2
    have hv_mem : ε • stepanovOp g h r.1 (v j).1 ∈ degreeLT F (L + 2 * r.1) :=
      Submodule.smul_mem _ ε (stepanovOp_mem_degreeLT g hg_deg.le h L (v j).1 (v j).2 r.1)
    have hsum_mem : stepanovUOp g r.1 (u j).1 + ε • stepanovOp g h r.1 (v j).1 ∈
        degreeLT F (L + 2 * r.1) := Submodule.add_mem _ hu_mem hv_mem
    rw [mem_degreeLT] at hsum_mem ⊢
    by_cases h0 : (stepanovUOp g r.1 (u j).1 + ε • stepanovOp g h r.1 (v j).1) * X ^ j.1 = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · have hne1 : stepanovUOp g r.1 (u j).1 + ε • stepanovOp g h r.1 (v j).1 ≠ 0 := by
        intro h1; rw [h1, zero_mul] at h0; exact h0 rfl
      rw [degree_eq_natDegree hne1] at hsum_mem
      have hd1 : (stepanovUOp g r.1 (u j).1 + ε • stepanovOp g h r.1 (v j).1).natDegree <
          L + 2 * r.1 := by exact_mod_cast hsum_mem
      rw [degree_mul, degree_eq_natDegree hne1, degree_X_pow]
      norm_cast
      omega
  let ΦMap : Dom →ₗ[F] Cod :=
    { toFun := fun uv r =>
        ⟨∑ j : Fin M,
            (stepanovUOp g r.1 (uv.1 j).1 + ε • stepanovOp g h r.1 (uv.2 j).1) * X ^ j.1,
          hmem_cod r uv.1 uv.2⟩
      map_add' := fun uv₁ uv₂ => by
        funext r
        apply Subtype.ext
        change ∑ j : Fin M,
            (stepanovUOp g r.1 ((uv₁.1 j).1 + (uv₂.1 j).1) +
              ε • stepanovOp g h r.1 ((uv₁.2 j).1 + (uv₂.2 j).1)) * X ^ j.1 =
          (∑ j : Fin M,
            (stepanovUOp g r.1 (uv₁.1 j).1 + ε • stepanovOp g h r.1 (uv₁.2 j).1) * X ^ j.1) +
          (∑ j : Fin M,
            (stepanovUOp g r.1 (uv₂.1 j).1 + ε • stepanovOp g h r.1 (uv₂.2 j).1) * X ^ j.1)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, map_add, smul_add]
        ring
      map_smul' := fun c uv => by
        funext r
        apply Subtype.ext
        change ∑ j : Fin M,
            (stepanovUOp g r.1 (c • (uv.1 j).1) +
              ε • stepanovOp g h r.1 (c • (uv.2 j).1)) * X ^ j.1 =
          c • ∑ j : Fin M,
            (stepanovUOp g r.1 (uv.1 j).1 + ε • stepanovOp g h r.1 (uv.2 j).1) * X ^ j.1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, smul_comm ε c, ← smul_add, smul_mul_assoc] }
  have hfinrank_dom : Module.finrank F Dom = 2 * M * L := by
    have hpi : Module.finrank F (Fin M → degreeLT F L) = M * L := by
      rw [Module.finrank_pi_fintype]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        finrank_degreeLT_eq]
    rw [Module.finrank_prod, hpi]
    ring
  have hfinrank_cod : Module.finrank F Cod = K * (L + 2 * K + M) := by
    rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      finrank_degreeLT_eq]
  have hker_nontriv : ∃ uv : Dom, uv ≠ 0 ∧ ΦMap uv = 0 := by
    have hlt : Module.finrank F Cod < Module.finrank F Dom := by
      rw [hfinrank_dom, hfinrank_cod]
      exact hdim_lt
    have hne_bot : LinearMap.ker ΦMap ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
    obtain ⟨uv, huv_ker, huv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨uv, huv_ne, LinearMap.mem_ker.mp huv_ker⟩
  obtain ⟨⟨u, v⟩, huv_ne, hker⟩ := hker_nontriv
  let U : F[X] := ∑ j : Fin M, (u j).1 * X ^ (p * j.1)
  let V : F[X] := ∑ j : Fin M, (v j).1 * X ^ (p * j.1)
  let Φ : F[X] := U + g ^ h * V
  have hΦ_ne : Φ ≠ 0 := by
    intro hΦ0
    have hU_ne : U ≠ 0 := by
      intro hU0
      have hu0 : u = 0 := by
        by_contra hune
        have hfne : (fun j : Fin M => (u j).1) ≠ 0 := by
          intro h0; apply hune; funext j; exact Subtype.ext (congr_fun h0 j)
        exact p_expansion_ne_zero hLp (fun j => (u j).1) (fun j => (u j).2) hfne hU0
      have hgV0 : g ^ h * V = 0 := by simpa [Φ, hU0] using hΦ0
      have hV0 : V = 0 := (mul_eq_zero.mp hgV0).resolve_left (pow_ne_zero h hg_monic.ne_zero)
      have hv0 : v = 0 := by
        by_contra hvne
        have hfne : (fun j : Fin M => (v j).1) ≠ 0 := by
          intro h0; apply hvne; funext j; exact Subtype.ext (congr_fun h0 j)
        exact p_expansion_ne_zero hLp (fun j => (v j).1) (fun j => (v j).2) hfne hV0
      exact huv_ne (Prod.ext hu0 hv0)
    have hV_ne : V ≠ 0 := by
      intro hV0
      have hU0 : U = 0 := by simpa [Φ, hV0] using hΦ0
      exact hU_ne hU0
    have hU_eq : U = -(g ^ h * V) := eq_neg_of_add_eq_zero_left hΦ0
    have hsq : g * U ^ 2 = g ^ p * V ^ 2 := by
      rw [hU_eq, neg_sq, mul_pow, ← pow_mul, ← mul_assoc, ← pow_succ']
      have hexp : h * 2 + 1 = p := by omega
      rw [hexp]
    have hdeg_eq : (g * U ^ 2).natDegree = (g ^ p * V ^ 2).natDegree :=
      congr_arg natDegree hsq
    have hdeg_lhs : (g * U ^ 2).natDegree = 3 + 2 * U.natDegree := by
      rw [natDegree_mul hg_monic.ne_zero (pow_ne_zero 2 hU_ne), hg_deg, natDegree_pow]
    have hdeg_rhs : (g ^ p * V ^ 2).natDegree = p * 3 + 2 * V.natDegree := by
      rw [natDegree_mul (pow_ne_zero p hg_monic.ne_zero) (pow_ne_zero 2 hV_ne),
        hg_monic.natDegree_pow, hg_deg, natDegree_pow]
    rw [hdeg_lhs, hdeg_rhs] at hdeg_eq
    have hmod := congr_arg (· % p) hdeg_eq
    have hU_mod : U.natDegree % p < L :=
      natDegree_mod_p_lt_L hLp (fun j => (u j).1) (fun j => (u j).2) hU_ne
    have hV_mod : V.natDegree % p < L :=
      natDegree_mod_p_lt_L hLp (fun j => (v j).1) (fun j => (v j).2) hV_ne
    have h2L3_lt' : 2 * L + 3 < p := h2L3_lt
    have hlhs_mod : (3 + 2 * U.natDegree) % p = 3 + 2 * (U.natDegree % p) := by
      have hlt : 3 + 2 * (U.natDegree % p) < p := by omega
      conv_lhs => rw [show U.natDegree = p * (U.natDegree / p) + U.natDegree % p from
        (Nat.div_add_mod U.natDegree p).symm]
      have hrew : 3 + 2 * (p * (U.natDegree / p) + U.natDegree % p) =
          p * (2 * (U.natDegree / p)) + (3 + 2 * (U.natDegree % p)) := by ring
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hrhs_mod : (p * 3 + 2 * V.natDegree) % p = 2 * (V.natDegree % p) := by
      have hlt : 2 * (V.natDegree % p) < p := by omega
      conv_lhs => rw [show V.natDegree = p * (V.natDegree / p) + V.natDegree % p from
        (Nat.div_add_mod V.natDegree p).symm]
      have hrew : p * 3 + 2 * (p * (V.natDegree / p) + V.natDegree % p) =
          p * (3 + 2 * (V.natDegree / p)) + 2 * (V.natDegree % p) := by ring
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hlhs_mod, hrhs_mod] at hmod
    omega
  let Sε := Finset.univ.filter (fun x : F => (g.eval x) ^ h = ε)
  have hdiv : ∀ x ∈ Sε, (X - C x) ^ K ∣ Φ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hgx_pow : (g.eval x) ^ h = ε := hx.2
    have hε_ne : ε ≠ 0 := by
      rcases hε with rfl | rfl
      · exact one_ne_zero
      · exact neg_ne_zero.mpr one_ne_zero
    have hgx_ne : g.eval x ≠ 0 := by
      intro h0
      have hh_ne : h ≠ 0 := by omega
      rw [h0, zero_pow hh_ne] at hgx_pow
      exact hε_ne hgx_pow.symm
    have hxp : x ^ p = x := by
      rw [← hcard]
      exact FiniteField.pow_card x
    refine dvd_pow_of_eval_iterate_derivative_eq_zero hp Φ x hKp fun r hr => ?_
    have hΦ_der : g ^ r * derivative^[r] Φ =
        ∑ j : Fin M, (stepanovUOp g r (u j).1 * X ^ (p * j.1) +
          g ^ h * stepanovOp g h r (v j).1 * X ^ (p * j.1)) := by
      have hΦ_eq : Φ = ∑ j : Fin M, ((u j).1 * X ^ (p * j.1) + g ^ h * (v j).1 * X ^ (p * j.1)) := by
        simp only [Φ, U, V, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hΦ_eq, finset_sum_iterate_derivative, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hadd : ∀ k (a b : F[X]), derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
        intro k; induction k with
        | zero => intro a b; rfl
        | succ k ih => intro a b; rw [Function.iterate_succ_apply, derivative_add, ih]; rfl
      rw [hadd, mul_add, iterate_derivative_mul_X_pow_p_mul, ← mul_assoc,
        stepanovOp_identity g h (v j).1 j.1 r]
      rfl
    have heval : (g ^ r * derivative^[r] Φ).eval x = (ΦMap (u, v) ⟨r, hr⟩).1.eval x := by
      rw [hΦ_der]
      simp only [ΦMap, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_add, eval_mul,
        eval_pow, eval_X, eval_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_mul, hxp, hgx_pow]
      ring
    have hzero : (ΦMap (u, v) ⟨r, hr⟩).1.eval x = 0 := by
      have hker_r : ΦMap (u, v) ⟨r, hr⟩ = 0 := congr_fun hker ⟨r, hr⟩
      rw [hker_r]
      simp
    rw [eval_mul, eval_pow] at heval
    exact (mul_eq_zero.mp (heval.trans hzero)).resolve_left (pow_ne_zero r hgx_ne)
  have hprod_dvd : (∏ x ∈ Sε, (X - C x) ^ K) ∣ Φ := prod_X_sub_C_pow_dvd Sε K Φ hdiv
  have hprod_deg : (∏ x ∈ Sε, (X - C x) ^ K).natDegree = K * Sε.card := by
    have hmonic : ∀ x ∈ Sε, ((X - C x) ^ K).Monic := fun x _ => (monic_X_sub_C x).pow K
    rw [natDegree_prod_of_monic Sε _ hmonic]
    have hterm : ∀ x ∈ Sε, ((X - C x) ^ K).natDegree = K := fun x _ => by
      rw [(monic_X_sub_C x).natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle_deg : K * Sε.card ≤ Φ.natDegree := by
    rw [← hprod_deg]
    exact natDegree_le_of_dvd hprod_dvd hΦ_ne
  have hU_deg : U.natDegree ≤ (M - 1) * p + L :=
    p_expansion_natDegree_le (by omega) (fun j => (u j).1) (fun j => (u j).2)
  have hV_deg : V.natDegree ≤ (M - 1) * p + L :=
    p_expansion_natDegree_le (by omega) (fun j => (v j).1) (fun j => (v j).2)
  have hΦ_deg : Φ.natDegree ≤ 3 * h + (M - 1) * p + L := by
    refine le_trans (natDegree_add_le _ _) (max_le (by omega) ?_)
    calc (g ^ h * V).natDegree
        ≤ (g ^ h).natDegree + V.natDegree := natDegree_mul_le
      _ ≤ 3 * h + ((M - 1) * p + L) := by
        rw [hg_monic.natDegree_pow, hg_deg]
        omega
      _ = 3 * h + (M - 1) * p + L := by omega
  have h2deg : 2 * Φ.natDegree ≤ (2 * M + 1) * p + 2 * L := by
    have hstep1 : 2 * (3 * h + (M - 1) * p + L) = 3 * (2 * h) + 2 * ((M - 1) * p) + 2 * L := by
      ring
    have hstep2 : 2 * ((M - 1) * p) + 2 * p = 2 * M * p := by
      have hM1 : M - 1 + 1 = M := by omega
      calc 2 * ((M - 1) * p) + 2 * p = 2 * ((M - 1 + 1) * p) := by ring
        _ = 2 * M * p := by rw [hM1]; ring
    have hstep3 : 2 * h ≤ p := by omega
    have hstep4 : 3 * (2 * h) + 2 * ((M - 1) * p) + 2 * L ≤ (2 * M + 1) * p + 2 * L := by
      have : (2 * M + 1) * p = 2 * M * p + p := by ring
      omega
    omega
  exact le_trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hle_deg) h2deg

private lemma finiteField_sq_dichotomy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p) (hp_odd : 2 < p) (z : F) :
    (z = 0 → (Finset.univ.filter (fun y : F => y ^ 2 = z)).card = 1) ∧
    (z ^ ((p - 1) / 2) = 1 → (Finset.univ.filter (fun y : F => y ^ 2 = z)).card = 2) ∧
    (z ^ ((p - 1) / 2) = -1 → (Finset.univ.filter (fun y : F => y ^ 2 = z)).card = 0) := by
  have : CharP F p := charP_of_card_prime hp hcard
  have htwo_ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h0
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hneg1_ne : (-1 : F) ≠ 1 := by
    intro h
    have : (2 : F) = 0 := by linear_combination -h
    exact htwo_ne this
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let h := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have hhh : 0 < h := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    subst hz
    have : Finset.univ.filter (fun y : F => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [this, Finset.card_singleton]
  · intro hz1
    let Ssq := (Finset.univ.filter (fun y : F => y ≠ 0)).image (fun y : F => y ^ 2)
    let Sh := Finset.univ.filter (fun w : F => w ^ h = 1)
    have hSsq_sub : Ssq ⊆ Sh := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← pow_mul, h2h, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one y hy.2
    have hSh_le : Sh.card ≤ h := by
      let P : F[X] := X ^ h - 1
      have hP_ne : P ≠ 0 := by
        intro h0
        have hc : P.coeff h = 0 := by rw [h0]; simp
        simp [P, coeff_one, hhh.ne'] at hc
      have hsub : Sh.val ⊆ P.roots := by
        intro w hw
        rw [Finset.mem_val, Finset.mem_filter] at hw
        rw [mem_roots hP_ne, IsRoot.def]
        simp [P, hw.2]
      have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
      have hdeg : P.natDegree ≤ h := by
        refine le_trans (natDegree_sub_le _ _) (max_le (natDegree_X_pow_le h) (by simp))
      exact le_trans hle (le_trans (Polynomial.card_roots' P) hdeg)
    have hSsq_card : 2 * Ssq.card = p - 1 := by
      have hfib : (Finset.univ.filter (fun y : F => y ≠ 0)).card =
          ∑ w ∈ Ssq, ((Finset.univ.filter (fun y : F => y ≠ 0)).filter (fun y => y ^ 2 = w)).card :=
        Finset.card_eq_sum_card_image (fun y : F => y ^ 2) _
      have hne0_card : (Finset.univ.filter (fun y : F => y ≠ 0)).card = p - 1 := by
        have hcomp : Finset.univ.filter (fun y : F => y ≠ 0) = Finset.univ.erase (0 : F) := by
          ext y; simp
        rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      rw [hne0_card] at hfib
      have htwo : ∀ w ∈ Ssq,
          ((Finset.univ.filter (fun y : F => y ≠ 0)).filter (fun y => y ^ 2 = w)).card = 2 := by
        intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨y₀, hy₀, rfl⟩ := hw
        rw [Finset.mem_filter] at hy₀
        have heq : (Finset.univ.filter (fun y : F => y ≠ 0)).filter (fun y => y ^ 2 = y₀ ^ 2) =
            {y₀, -y₀} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl)
            · exact ⟨hy₀.2, Or.inl rfl⟩
            · exact ⟨neg_ne_zero.mpr hy₀.2, Or.inr rfl⟩
        rw [heq, Finset.card_pair]
        intro hneg
        have : (2 : F) * y₀ = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp this).elim htwo_ne hy₀.2
      rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
      exact hfib.symm
    have hSsq_eq_Sh : Ssq = Sh :=
      Finset.eq_of_subset_of_card_le hSsq_sub (by omega)
    have hz_mem : z ∈ Ssq := by
      rw [hSsq_eq_Sh]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩
    rw [Finset.mem_image] at hz_mem
    obtain ⟨y₀, hy₀, rfl⟩ := hz_mem
    rw [Finset.mem_filter] at hy₀
    have heq : Finset.univ.filter (fun y : F => y ^ 2 = y₀ ^ 2) = {y₀, -y₀} := by
      ext y
      simp [sq_eq_sq_iff_eq_or_eq_neg]
    rw [heq, Finset.card_pair]
    intro hneg
    have : (2 : F) * y₀ = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp this).elim htwo_ne hy₀.2
  · intro hzneg
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ hy
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hy
      have h01 : (0 : F) = -1 := by rw [← zero_pow hhh.ne', hy]; exact hzneg
      exact zero_ne_one (neg_eq_zero.mp h01.symm).symm
    have h1 : (y ^ 2) ^ h = 1 := by
      rw [← pow_mul, h2h, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one y hy_ne
    rw [hy, hzneg] at h1
    exact hneg1_ne h1

private lemma stepanov_int_arith {p m M L s0 sp sm : ℤ}
    (hm100 : 100 ≤ m) (hp_lt : p ≤ (m + 1) ^ 2 - 1)
    (h10M : 10 * M ≤ m) (hm_lt : m ≤ 10 * M + 9)
    (hL : L = 20 * M ^ 2)
    (hsum : s0 + sp + sm = p) (hs0 : s0 ≤ 3)
    (hSp : 2 * (2 * M - 1) * sp ≤ (2 * M + 1) * p + 2 * L)
    (hSm : 2 * (2 * M - 1) * sm ≤ (2 * M + 1) * p + 2 * L) :
    |sm - sp| ≤ 20 * m := by
  have hpos : 0 < 2 * M - 1 := by omega
  have haux : 2 * p + 2 * L + 3 * (2 * M - 1) ≤ 20 * m * (2 * M - 1) := by
    nlinarith
  rw [abs_le]
  constructor
  · have h1 : (2 * M - 1) * (sp - sm) ≤ (2 * M - 1) * (20 * m) := by nlinarith
    nlinarith
  · have h1 : (2 * M - 1) * (sm - sp) ≤ (2 * M - 1) * (20 * m) := by nlinarith
    nlinarith

private lemma abs_ap_le_twenty_sqrt_of_prime_ge {F : Type*} [Field F] [Finite F]
    {p : ℕ} (hp : Nat.Prime p) (hcard : Nat.card F = p) (hp_ge : 10000 ≤ p)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    |((p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ))| ≤ 20 * (Nat.sqrt p : ℤ) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hfc : Fintype.card F = p := by rwa [← Nat.card_eq_fintype_card]
  have : CharP F p := charP_of_card_prime hp hfc
  have htwo_ne : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h0
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hneg1_ne : (-1 : F) ≠ 1 := by
    intro h
    have : (2 : F) = 0 := by linear_combination -h
    exact htwo_ne this
  let h : ℕ := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  let g : F[X] :=
    X ^ 3 + C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X +
      C (W.a₆ + W.a₃ ^ 2 / 4)
  have hg_monic : g.Monic := by
    have hlt : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X +
        C (W.a₆ + W.a₃ ^ 2 / 4)).degree < (X ^ 3 : F[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_C_le (by norm_num)))
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_mul_le _ _)
          (lt_of_le_of_lt (add_le_add degree_C_le (by rw [degree_X_pow])) (by norm_num))
      · exact lt_of_le_of_lt (degree_mul_le _ _)
          (lt_of_le_of_lt (add_le_add degree_C_le (by rw [degree_X])) (by norm_num))
    have heq : g = X ^ 3 + (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
        C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)) := by
      simp only [g, add_assoc]
    rw [heq]
    exact (monic_X_pow 3).add_of_left hlt
  have hg_deg : g.natDegree = 3 := by
    have hlt : (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 + C (W.a₄ + W.a₁ * W.a₃ / 2) * X +
        C (W.a₆ + W.a₃ ^ 2 / 4)).natDegree < (X ^ 3 : F[X]).natDegree := by
      rw [natDegree_X_pow]
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by simp))
      refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    have heq : g = X ^ 3 + (C (W.a₂ + W.a₁ ^ 2 / 4) * X ^ 2 +
        C (W.a₄ + W.a₁ * W.a₃ / 2) * X + C (W.a₆ + W.a₃ ^ 2 / 4)) := by
      simp only [g, add_assoc]
    rw [heq, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  let S0 := Finset.univ.filter (fun x : F => g.eval x = 0)
  let Sp := Finset.univ.filter (fun x : F => (g.eval x) ^ h = 1)
  let Sm := Finset.univ.filter (fun x : F => (g.eval x) ^ h = -1)
  have hpart : ∀ x : F, g.eval x = 0 ∨ (g.eval x) ^ h = 1 ∨ (g.eval x) ^ h = -1 := by
    intro x
    by_cases hx : g.eval x = 0
    · exact Or.inl hx
    · right
      have hsq : ((g.eval x) ^ h) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, h2h, ← hfc]
        exact FiniteField.pow_card_sub_one_eq_one (g.eval x) hx
      have hsq1 : ((g.eval x) ^ h) ^ 2 = (1 : F) ^ 2 := by simpa using hsq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq1
  have hh_pos : 0 < h := by omega
  have hdisj0p : Disjoint S0 Sp := by
    rw [Finset.disjoint_left]
    intro x hx0 hxp
    rw [Finset.mem_filter] at hx0 hxp
    rw [hx0.2, zero_pow hh_pos.ne'] at hxp
    exact zero_ne_one hxp.2
  have hdisj0m : Disjoint S0 Sm := by
    rw [Finset.disjoint_left]
    intro x hx0 hxm
    rw [Finset.mem_filter] at hx0 hxm
    have h01 : (0 : F) = -1 := by
      simpa [hx0.2, zero_pow hh_pos.ne'] using hxm.2
    exact zero_ne_one (neg_eq_zero.mp h01.symm).symm
  have hdisjpm : Disjoint Sp Sm := by
    rw [Finset.disjoint_left]
    intro x hxp hxm
    rw [Finset.mem_filter] at hxp hxm
    exact hneg1_ne (hxm.2.symm.trans hxp.2)
  have hunion : S0 ∪ Sp ∪ Sm = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, Sp, Sm, Finset.mem_filter,
      true_and]
    rcases hpart x with h0 | hp1 | hm1
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr hp1)
    · exact Or.inr hm1
  have hsum_card : S0.card + Sp.card + Sm.card = p := by
    rw [← hfc, ← Finset.card_univ, ← hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj0m, hdisjpm⟩),
      Finset.card_union_of_disjoint hdisj0p]
  have : W.toAffine.IsElliptic := ‹W.IsElliptic›
  have hpt_card : Nat.card W.toAffine.Point = 1 + S0.card + 2 * Sp.card := by
    let eqv := WeierstrassCurve.Affine.pointEquiv (W' := W.toAffine)
    have hcard_eq : Nat.card W.toAffine.Point =
        1 + (Finset.univ.filter (fun xy : F × F => W.toAffine.Equation xy.1 xy.2)).card := by
      rw [Nat.card_congr eqv]
      let _ : Fintype {xy : F × F // W.toAffine.Equation xy.1 xy.2} := Fintype.ofFinite _
      change Nat.card (Option {xy : F × F // W.toAffine.Equation xy.1 xy.2}) = _
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
      omega
    rw [hcard_eq]
    have hfib : (Finset.univ.filter (fun xy : F × F => W.toAffine.Equation xy.1 xy.2)).card =
        ∑ x : F, (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).card := by
      have hbi : Finset.univ.filter (fun xy : F × F => W.toAffine.Equation xy.1 xy.2) =
          Finset.univ.biUnion (fun x : F =>
            (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).map
              ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro h; exact ⟨x, y, h, rfl⟩
        · rintro ⟨_, _, h, heq⟩; cases heq; exact h
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
      · intro x₁ _ x₂ _ hne
        exact Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨_, _, heq1⟩ := h1
          obtain ⟨_, _, heq2⟩ := h2
          exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero htwo_ne htwo_ne
    have hsq_iff : ∀ x y : F, W.toAffine.Equation x y ↔
        (y + (W.a₁ * x + W.a₃) / 2) ^ 2 = g.eval x := by
      intro x y
      rw [WeierstrassCurve.Affine.equation_iff]
      have hgx : g.eval x =
          x ^ 3 + (W.a₂ + W.a₁ ^ 2 / 4) * x ^ 2 + (W.a₄ + W.a₁ * W.a₃ / 2) * x +
            (W.a₆ + W.a₃ ^ 2 / 4) := by
        simp [g]
      rw [hgx]
      have h2d : ∀ u : F, 2 * (u / 2) = u := fun u => mul_div_cancel₀ u htwo_ne
      have h4d : ∀ u : F, 4 * (u / 4) = u := fun u => mul_div_cancel₀ u h4
      have hkey : 4 * ((y + (W.a₁ * x + W.a₃) / 2) ^ 2 -
          (x ^ 3 + (W.a₂ + W.a₁ ^ 2 / 4) * x ^ 2 + (W.a₄ + W.a₁ * W.a₃ / 2) * x +
            (W.a₆ + W.a₃ ^ 2 / 4))) =
          4 * ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
        have hsq2 : 4 * ((W.a₁ * x + W.a₃) / 2) ^ 2 = (W.a₁ * x + W.a₃) ^ 2 := by
          calc 4 * ((W.a₁ * x + W.a₃) / 2) ^ 2 = (2 * ((W.a₁ * x + W.a₃) / 2)) ^ 2 := by ring
            _ = (W.a₁ * x + W.a₃) ^ 2 := by rw [h2d]
        have hlin2 : 4 * (y * ((W.a₁ * x + W.a₃) / 2)) = 2 * y * (W.a₁ * x + W.a₃) := by
          calc 4 * (y * ((W.a₁ * x + W.a₃) / 2)) = 2 * y * (2 * ((W.a₁ * x + W.a₃) / 2)) := by ring
            _ = 2 * y * (W.a₁ * x + W.a₃) := by rw [h2d]
        have h4a1 : 4 * (W.a₁ ^ 2 / 4) = W.a₁ ^ 2 := h4d _
        have h4a3 : 4 * (W.a₃ ^ 2 / 4) = W.a₃ ^ 2 := h4d _
        have h4a13 : 4 * (W.a₁ * W.a₃ / 2) = 2 * (W.a₁ * W.a₃) := by
          calc 4 * (W.a₁ * W.a₃ / 2) = 2 * (2 * (W.a₁ * W.a₃ / 2)) := by ring
            _ = 2 * (W.a₁ * W.a₃) := by rw [h2d]
        linear_combination hsq2 + 2 * hlin2 - x ^ 2 * h4a1 - x * h4a13 - h4a3
      constructor
      · intro heq
        have h0 : 4 * ((y + (W.a₁ * x + W.a₃) / 2) ^ 2 -
            (x ^ 3 + (W.a₂ + W.a₁ ^ 2 / 4) * x ^ 2 + (W.a₄ + W.a₁ * W.a₃ / 2) * x +
              (W.a₆ + W.a₃ ^ 2 / 4))) = 0 := by
          rw [hkey, heq, sub_self, mul_zero]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4)
      · intro heq
        have h0 : 4 * ((y ^ 2 + W.a₁ * x * y + W.a₃ * y) -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = 0 := by
          rw [← hkey, heq, sub_self, mul_zero]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4)
    have hfiber_sq : ∀ x : F,
        (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).card =
          (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card := by
      intro x
      refine Finset.card_bij (fun y _ => y + (W.a₁ * x + W.a₃) / 2) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ _, (hsq_iff x y).mp hy.2⟩
      · intro y₁ _ y₂ _ heq
        linear_combination heq
      · intro Y hY
        rw [Finset.mem_filter] at hY
        refine ⟨Y - (W.a₁ * x + W.a₃) / 2, ?_, by ring⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (hsq_iff x _).mpr ?_⟩
        simpa [sub_add_cancel] using hY.2
    rw [hfib, Finset.sum_congr rfl (fun x _ => hfiber_sq x)]
    have hsum_split : ∑ x : F, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card =
        (∑ x ∈ S0, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card) +
        (∑ x ∈ Sp, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card) +
        (∑ x ∈ Sm, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card) := by
      rw [← Finset.sum_union hdisj0p,
        ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj0m, hdisjpm⟩), hunion]
    rw [hsum_split]
    have hsum0 : ∑ x ∈ S0, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card = S0.card := by
      have : ∀ x ∈ S0, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card = 1 :=
        fun x hx => (finiteField_sq_dichotomy hp hfc (by omega) (g.eval x)).1
          (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this]; simp
    have hsump : ∑ x ∈ Sp, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card =
        2 * Sp.card := by
      have : ∀ x ∈ Sp, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card = 2 :=
        fun x hx => (finiteField_sq_dichotomy hp hfc (by omega) (g.eval x)).2.1
          (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have hsumm : ∑ x ∈ Sm, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card = 0 := by
      have : ∀ x ∈ Sm, (Finset.univ.filter (fun Y : F => Y ^ 2 = g.eval x)).card = 0 :=
        fun x hx => (finiteField_sq_dichotomy hp hfc (by omega) (g.eval x)).2.2
          (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl this]; simp
    rw [hsum0, hsump, hsumm]
    omega
  have hS0_le : S0.card ≤ 3 := by
    have hsub : S0.val ⊆ g.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_filter] at hx
      exact (mem_roots hg_monic.ne_zero).mpr hx.2
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    exact le_trans hle (hg_deg ▸ Polynomial.card_roots' g)
  have hSp : 2 * (2 * (Nat.sqrt p / 10) - 1) * Sp.card ≤
      (2 * (Nat.sqrt p / 10) + 1) * p + 2 * (20 * (Nat.sqrt p / 10) ^ 2) :=
    stepanov_card_bound hp hfc hp_ge g hg_monic hg_deg 1 (Or.inl rfl)
  have hSm : 2 * (2 * (Nat.sqrt p / 10) - 1) * Sm.card ≤
      (2 * (Nat.sqrt p / 10) + 1) * p + 2 * (20 * (Nat.sqrt p / 10) ^ 2) :=
    stepanov_card_bound hp hfc hp_ge g hg_monic hg_deg (-1) (Or.inr rfl)
  set m := Nat.sqrt p
  set M := m / 10
  set L := 20 * M ^ 2
  have hm_ge : 100 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hp_lt : p < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt p
  have h10M_le : 10 * M ≤ m := by omega
  have hm_lt_10M : m < 10 * M + 10 := by omega
  have hSp' : 2 * (2 * M - 1) * Sp.card ≤ (2 * M + 1) * p + 2 * L := hSp
  have hSm' : 2 * (2 * M - 1) * Sm.card ≤ (2 * M + 1) * p + 2 * L := hSm
  have hM1 : 1 ≤ 2 * M := by omega
  have hSpZ : (2 : ℤ) * (2 * (M : ℤ) - 1) * (Sp.card : ℤ) ≤
      (2 * (M : ℤ) + 1) * (p : ℤ) + 2 * (L : ℤ) := by
    zify [hM1] at hSp'
    exact hSp'
  have hSmZ : (2 : ℤ) * (2 * (M : ℤ) - 1) * (Sm.card : ℤ) ≤
      (2 * (M : ℤ) + 1) * (p : ℤ) + 2 * (L : ℤ) := by
    zify [hM1] at hSm'
    exact hSm'
  have hdiff : (p : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) = (Sm.card : ℤ) - (Sp.card : ℤ) := by
    omega
  rw [hdiff]
  have hpZ : (p : ℤ) ≤ ((m : ℤ) + 1) ^ 2 - 1 := by
    have : (p : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast hp_lt
    omega
  have hmZ : (m : ℤ) ≤ 10 * (M : ℤ) + 9 := by
    have : (m : ℤ) < 10 * (M : ℤ) + 10 := by exact_mod_cast hm_lt_10M
    omega
  have hsumZ : (S0.card : ℤ) + (Sp.card : ℤ) + (Sm.card : ℤ) = (p : ℤ) := by
    exact_mod_cast hsum_card
  have hS0Z : (S0.card : ℤ) ≤ 3 := by exact_mod_cast hS0_le
  exact stepanov_int_arith
    (by exact_mod_cast hm_ge) hpZ (by exact_mod_cast h10M_le) hmZ
    (by exact_mod_cast (rfl : L = 20 * M ^ 2)) hsumZ hS0Z hSpZ hSmZ

end PointCountBounds

/- ==========================================================================
   Section 3: Absolute convergence of `E.LSeries` on `Re(s) > 3/2`
   ========================================================================== -/

section LSeriesConvergence

private def majorantSeq (B q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => B
  | k + 2 => B * majorantSeq B q (k + 1) + q * majorantSeq B q k

private lemma majorantSeq_nonneg {B q : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) :
    ∀ k : ℕ, 0 ≤ majorantSeq B q k
  | 0 => zero_le_one
  | 1 => hB
  | k + 2 => by
    unfold majorantSeq
    exact add_nonneg (mul_nonneg hB (majorantSeq_nonneg hB hq (k + 1)))
      (mul_nonneg hq (majorantSeq_nonneg hB hq k))

private lemma one_le_majorantSeq {B q : ℝ} (hB : 1 ≤ B) (hq : 0 ≤ q) :
    ∀ k : ℕ, 1 ≤ majorantSeq B q k
  | 0 => le_rfl
  | 1 => hB
  | k + 2 => by
    unfold majorantSeq
    have h1 := one_le_majorantSeq hB hq (k + 1)
    have h2 := majorantSeq_nonneg (B := B) (by linarith) hq k
    nlinarith

private lemma sum_majorantSeq_le {B q r : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hδ : B * r + q * r ^ 2 < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, majorantSeq B q k * r ^ k ≤ 1 / (1 - (B * r + q * r ^ 2)) := by
  have h1 : (1 - (B * r + q * r ^ 2)) * (∑ k ∈ Finset.range N, majorantSeq B q k * r ^ k) ≤ 1 := by
    have hnn : ∀ k, 0 ≤ majorantSeq B q k * r ^ k :=
      fun k => mul_nonneg (majorantSeq_nonneg hB hq k) (pow_nonneg hr k)
    match N with
    | 0 => simp
    | 1 =>
      simp only [Finset.sum_range_one, majorantSeq, pow_zero, mul_one]
      have : 0 ≤ B * r + q * r ^ 2 := by positivity
      linarith
    | m + 2 =>
      set S := ∑ k ∈ Finset.range (m + 2), majorantSeq B q k * r ^ k
      have hsplit : S = 1 + B * r +
          ∑ k ∈ Finset.range m,
            (B * majorantSeq B q (k + 1) + q * majorantSeq B q k) * r ^ (k + 2) := by
        simp only [S]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [majorantSeq, pow_zero, mul_one]
        ring
      have hsum1 : ∑ k ∈ Finset.range m, B * majorantSeq B q (k + 1) * r ^ (k + 2) =
          B * r * (∑ k ∈ Finset.range m, majorantSeq B q (k + 1) * r ^ (k + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hsum2 : ∑ k ∈ Finset.range m, q * majorantSeq B q k * r ^ (k + 2) =
          q * r ^ 2 * (∑ k ∈ Finset.range m, majorantSeq B q k * r ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hbound1 : 1 + ∑ k ∈ Finset.range m, majorantSeq B q (k + 1) * r ^ (k + 1) ≤ S := by
        have h1' : 1 + ∑ k ∈ Finset.range m, majorantSeq B q (k + 1) * r ^ (k + 1) =
            ∑ k ∈ Finset.range (m + 1), majorantSeq B q k * r ^ k := by
          rw [Finset.sum_range_succ']
          simp [majorantSeq, add_comm]
        rw [h1']
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ => hnn k)
      have hbound2 : ∑ k ∈ Finset.range m, majorantSeq B q k * r ^ k ≤ S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ => hnn k)
      have hdist : ∑ k ∈ Finset.range m,
          (B * majorantSeq B q (k + 1) + q * majorantSeq B q k) * r ^ (k + 2) =
          (∑ k ∈ Finset.range m, B * majorantSeq B q (k + 1) * r ^ (k + 2)) +
          (∑ k ∈ Finset.range m, q * majorantSeq B q k * r ^ (k + 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hS_le : S ≤ 1 + B * r * S + q * r ^ 2 * S := by
        rw [hsplit, hdist, hsum1, hsum2]
        nlinarith [mul_nonneg hB hr, mul_nonneg hq (sq_nonneg r)]
      linarith
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private lemma localPowerSeries_coeff_abs_le
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) {B : ℝ} (hB1 : 1 ≤ B)
    (ha : W.minimal R |>.HasGoodReduction R →
      |((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ) : ℝ)| ≤ B) :
    ∀ k : ℕ, |((W.localPowerSeries R).coeff k : ℝ)| ≤
      majorantSeq B (Nat.card (IsLocalRing.ResidueField R) : ℝ) k := by
  let P : ℤ[X] := W.localPolynomial R
  let S : PowerSeries ℤ := W.localPowerSeries R
  have hq_nn : (0 : ℝ) ≤ (Nat.card (IsLocalRing.ResidueField R) : ℝ) := Nat.cast_nonneg _
  have hB_nn : (0 : ℝ) ≤ B := by linarith
  have hP0 : (P : PowerSeries ℤ).constantCoeff = 1 := by
    simp only [P, WeierstrassCurve.localPolynomial, Polynomial.constantCoeff_coe]
    split_ifs <;> simp
  have hmul : (P : PowerSeries ℤ) * S = 1 := by
    change (P : PowerSeries ℤ) * PowerSeries.invOfUnit (P : PowerSeries ℤ) 1 = 1
    exact PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) (1 : ℤˣ) (by simpa using hP0)
  have hc0 : S.coeff 0 = 1 := by
    have h0 := congr_arg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, hP0, one_mul] at h0
    rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  by_cases hgood : (W.minimal R).HasGoodReduction R
  · let qZ : ℤ := Nat.card (IsLocalRing.ResidueField R)
    let aZ : ℤ := qZ + 1 - (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ)
    have hP_eq : P = 1 - Polynomial.C aZ * Polynomial.X + Polynomial.C qZ * Polynomial.X ^ 2 := by
      simp [P, WeierstrassCurve.localPolynomial, hgood, qZ, aZ]
    have hP0' : (P : PowerSeries ℤ).coeff 0 = 1 := by
      rw [Polynomial.coeff_coe, hP_eq]; simp [Polynomial.coeff_one]
    have hP1' : (P : PowerSeries ℤ).coeff 1 = -aZ := by
      rw [Polynomial.coeff_coe, hP_eq]; simp [Polynomial.coeff_one]
    have hP2' : (P : PowerSeries ℤ).coeff 2 = qZ := by
      rw [Polynomial.coeff_coe, hP_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      simp
    have hP3' : ∀ j : ℕ, (P : PowerSeries ℤ).coeff (j + 3) = 0 := by
      intro j
      simp only [hP_eq, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      have h3 : j + 3 ≠ 2 := by omega
      simp [h3]
    have hc1 : S.coeff 1 = aZ := by
      have h1 := congr_arg (PowerSeries.coeff 1) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_one] at h1
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_zero, Nat.sub_self, hP0', hP1', hc0] at h1
      linarith
    have hrec : ∀ k : ℕ, S.coeff (k + 2) = aZ * S.coeff (k + 1) - qZ * S.coeff k := by
      intro k
      have hk := congr_arg (PowerSeries.coeff (k + 2)) hmul
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        PowerSeries.coeff_one] at hk
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hk
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at hk
      have hrest : ∑ x ∈ Finset.range k,
          (P : PowerSeries ℤ).coeff (x + 1 + 1 + 1) * S.coeff (k + 2 - (x + 1 + 1 + 1)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hP3' x, zero_mul]
      rw [hrest, zero_add] at hk
      simp only [Nat.sub_zero, Nat.add_sub_cancel_right, hP0', hP1', hP2'] at hk
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      rw [hsub1] at hk
      linarith
    have ha_le : |(aZ : ℝ)| ≤ B := by
      simpa [aZ, qZ] using ha hgood
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [S, hc0, majorantSeq]
      | 1 => simpa [S, hc1, majorantSeq] using ha_le
      | k + 2 =>
        rw [show (S.coeff (k + 2) : ℝ) = (aZ : ℝ) * (S.coeff (k + 1) : ℝ) -
            (qZ : ℝ) * (S.coeff k : ℝ) by exact_mod_cast hrec k]
        unfold majorantSeq
        have h1 := ih (k + 1) (by omega)
        have h2 := ih k (by omega)
        have hqZ_eq : (qZ : ℝ) = (Nat.card (IsLocalRing.ResidueField R) : ℝ) := by simp [qZ]
        calc |(aZ : ℝ) * (S.coeff (k + 1) : ℝ) - (qZ : ℝ) * (S.coeff k : ℝ)|
            ≤ |(aZ : ℝ) * (S.coeff (k + 1) : ℝ)| + |(qZ : ℝ) * (S.coeff k : ℝ)| := abs_sub _ _
          _ = |(aZ : ℝ)| * |(S.coeff (k + 1) : ℝ)| + (qZ : ℝ) * |(S.coeff k : ℝ)| := by
            rw [abs_mul, abs_mul, hqZ_eq, abs_of_nonneg hq_nn]
          _ ≤ B * majorantSeq B (Nat.card (IsLocalRing.ResidueField R) : ℝ) (k + 1) +
              (Nat.card (IsLocalRing.ResidueField R) : ℝ) *
                majorantSeq B (Nat.card (IsLocalRing.ResidueField R) : ℝ) k := by
            rw [hqZ_eq]
            gcongr
  · by_cases hsplit : (W.minimal R).HasSplitMultiplicativeReduction R
    · have hP_eq : P = 1 - Polynomial.X := by
        simp [P, WeierstrassCurve.localPolynomial, hgood, hsplit]
      have hP0' : (P : PowerSeries ℤ).coeff 0 = 1 := by simp [hP_eq]
      have hP1' : (P : PowerSeries ℤ).coeff 1 = -1 := by simp [hP_eq]
      have hP2' : ∀ j : ℕ, (P : PowerSeries ℤ).coeff (j + 2) = 0 := by
        intro j
        simp only [hP_eq, Polynomial.coeff_coe, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_X]
        simp
      have hrec : ∀ k : ℕ, S.coeff (k + 1) = S.coeff k := by
        intro k
        have hk := congr_arg (PowerSeries.coeff (k + 1)) hmul
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          PowerSeries.coeff_one] at hk
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hk
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hk
        have hrest : ∑ x ∈ Finset.range k,
            (P : PowerSeries ℤ).coeff (x + 1 + 1) * S.coeff (k + 1 - (x + 1 + 1)) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hP2' x, zero_mul]
        rw [hrest, zero_add] at hk
        simp only [Nat.sub_zero, Nat.add_sub_cancel_right, hP0', hP1'] at hk
        linarith
      have hck : ∀ k, S.coeff k = 1 := by
        intro k; induction k with
        | zero => exact hc0
        | succ k ih => rw [hrec, ih]
      intro k
      rw [hck k]
      simpa using one_le_majorantSeq hB1 hq_nn k
    · by_cases hmult : (W.minimal R).HasMultiplicativeReduction R
      · have hP_eq : P = 1 + Polynomial.X := by
          simp [P, WeierstrassCurve.localPolynomial, hgood, hsplit, hmult]
        have hP0' : (P : PowerSeries ℤ).coeff 0 = 1 := by simp [hP_eq]
        have hP1' : (P : PowerSeries ℤ).coeff 1 = 1 := by simp [hP_eq]
        have hP2' : ∀ j : ℕ, (P : PowerSeries ℤ).coeff (j + 2) = 0 := by
          intro j
          simp only [hP_eq, Polynomial.coeff_coe, Polynomial.coeff_add,
            Polynomial.coeff_one, Polynomial.coeff_X]
          simp
        have hrec : ∀ k : ℕ, S.coeff (k + 1) = -S.coeff k := by
          intro k
          have hk := congr_arg (PowerSeries.coeff (k + 1)) hmul
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            PowerSeries.coeff_one] at hk
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hk
          rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hk
          have hrest : ∑ x ∈ Finset.range k,
              (P : PowerSeries ℤ).coeff (x + 1 + 1) * S.coeff (k + 1 - (x + 1 + 1)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [hP2' x, zero_mul]
          rw [hrest, zero_add] at hk
          simp only [Nat.sub_zero, Nat.add_sub_cancel_right, hP0', hP1'] at hk
          linarith
        have hck : ∀ k, |(S.coeff k : ℝ)| = 1 := by
          intro k; induction k with
          | zero => simp [hc0]
          | succ k ih => rw [hrec, Int.cast_neg, abs_neg, ih]
        intro k
        rw [hck k]
        exact one_le_majorantSeq hB1 hq_nn k
      · have hP_eq : P = 1 := by
          simp [P, WeierstrassCurve.localPolynomial, hgood, hsplit, hmult]
        have hS1 : S = 1 := by
          have : (1 : PowerSeries ℤ) * S = 1 := by
            simpa [hP_eq] using hmul
          simpa using this
        intro k
        change |(S.coeff k : ℝ)| ≤ _
        rw [hS1, PowerSeries.coeff_one]
        split_ifs
        · simpa using one_le_majorantSeq hB1 hq_nn k
        · simpa using majorantSeq_nonneg hB_nn hq_nn k

private lemma dirichlet_mul_sum_le (f g : ArithmeticFunction ℤ) (t : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, |((f * g) n : ℝ)| / (n : ℝ) ^ t ≤
      (∑ a ∈ Finset.range N, |(f a : ℝ)| / (a : ℝ) ^ t) *
        (∑ b ∈ Finset.range N, |(g b : ℝ)| / (b : ℝ) ^ t) := by
  have hstep1 : ∑ n ∈ Finset.range N, |((f * g) n : ℝ)| / (n : ℝ) ^ t ≤
      ∑ n ∈ Finset.range N, ∑ d ∈ n.divisorsAntidiagonal,
        (|(f d.1 : ℝ)| / (d.1 : ℝ) ^ t) * (|(g d.2 : ℝ)| / (d.2 : ℝ) ^ t) := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc |∑ d ∈ n.divisorsAntidiagonal, ((f d.1 * g d.2 : ℤ) : ℝ)| / (n : ℝ) ^ t
        ≤ (∑ d ∈ n.divisorsAntidiagonal, |((f d.1 * g d.2 : ℤ) : ℝ)|) / (n : ℝ) ^ t := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ n.divisorsAntidiagonal, |((f d.1 * g d.2 : ℤ) : ℝ)| / (n : ℝ) ^ t :=
          Finset.sum_div _ _ _
      _ = ∑ d ∈ n.divisorsAntidiagonal,
            (|(f d.1 : ℝ)| / (d.1 : ℝ) ^ t) * (|(g d.2 : ℝ)| / (d.2 : ℝ) ^ t) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hmul : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
          rw [Int.cast_mul, abs_mul, ← hmul, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]
  refine le_trans hstep1 ?_
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) (fun n => n.divisorsAntidiagonal) := by
    intro n₁ _ n₂ _ hne
    exact Finset.disjoint_left.mpr fun d hd1 hd2 => by
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hd1).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hd2).1
      exact hne (h1.symm.trans h2)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => by positivity)
  intro d hd
  rw [Finset.mem_biUnion] at hd
  obtain ⟨n, hn, hdn⟩ := hd
  rw [Finset.mem_range] at hn
  obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hdn
  have hd1_pos : 0 < d.1 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, zero_mul]))
  have hd2_pos : 0 < d.2 := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, mul_zero]))
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right d.1 hd2_pos) (hmul.symm ▸ hn),
    lt_of_le_of_lt (Nat.le_mul_of_pos_left d.2 hd1_pos) (hmul.symm ▸ hn)⟩

private lemma finset_prod_dirichlet_sum_le {ι : Type*} (S : Finset ι)
    (f : ι → ArithmeticFunction ℤ) (t : ℝ) (N : ℕ) (hN : 1 < N) :
    ∑ n ∈ Finset.range N, |((∏ i ∈ S, f i) n : ℝ)| / (n : ℝ) ^ t ≤
      ∏ i ∈ S, (∑ n ∈ Finset.range N, |(f i n : ℝ)| / (n : ℝ) ^ t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    have h1 : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn
      simp [ArithmeticFunction.one_apply_ne hn]
    · intro h; exact (h h1).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine le_trans (dirichlet_mul_sum_le (f a) (∏ i ∈ s, f i) t N) ?_
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)

private lemma localEulerFactor_sum_le (E : WeierstrassCurve ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (t : ℝ) (N : ℕ) {B : ℝ} (hB1 : 1 ≤ B)
    (ha : ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ) →
      |((Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) + 1 -
        (Nat.card (((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).reduction
            (v.adicCompletionIntegers ℚ)).toAffine.Point : ℤ) : ℝ)| ≤ B)
    (hδ : B * (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℝ) ^ (-t) +
        (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℝ) *
          ((Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℝ) ^ (-t)) ^ 2 < 1) :
    ∑ n ∈ Finset.range N,
      |(((E.baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ)) n : ℝ)| / (n : ℝ) ^ t ≤
      1 / (1 - (B * (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℝ) ^ (-t) +
        (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℝ) *
          ((Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℝ) ^ (-t)) ^ 2)) := by
  let q := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  have hq_prime : Nat.Prime q := natCard_residueField_prime v
  have hq1 : 1 < q := hq_prime.one_lt
  let S := (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let r : ℝ := (q : ℝ) ^ (-t)
  have hstep1 : ∑ n ∈ Finset.range N,
      |((ArithmeticFunction.ofPowerSeries q S) n : ℝ)| / (n : ℝ) ^ t ≤
      ∑ k ∈ Finset.range N, |(S.coeff k : ℝ)| * r ^ k := by
    let img := (Finset.range N).image (fun k => q ^ k)
    have hsum_eq : ∑ n ∈ Finset.range N,
        |((ArithmeticFunction.ofPowerSeries q S) n : ℝ)| / (n : ℝ) ^ t =
        ∑ n ∈ (Finset.range N) ∩ img,
          |((ArithmeticFunction.ofPowerSeries q S) n : ℝ)| / (n : ℝ) ^ t := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun n hn hnot => ?_
      have hnot_pow : ¬ ∃ k, q ^ k = n := by
        rintro ⟨k, rfl⟩
        apply hnot
        refine Finset.mem_inter.mpr ⟨hn, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
        exact Finset.mem_range.mpr (lt_trans (Nat.lt_pow_self hq1) (Finset.mem_range.mp hn))
      rw [ArithmeticFunction.ofPowerSeries_apply hq1,
        Function.extend_apply' _ _ _ hnot_pow, Pi.zero_apply]
      simp
    rw [hsum_eq]
    have hsub : (Finset.range N) ∩ img ⊆ img := Finset.inter_subset_right
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
    rw [Finset.sum_image (fun a _ b _ hab => Nat.pow_right_injective hq1 hab)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [ArithmeticFunction.ofPowerSeries_apply_pow hq1]
    have hpow : ((q ^ k : ℕ) : ℝ) ^ t = (r ^ k)⁻¹ := by
      simp only [r, Nat.cast_pow]
      rw [Real.rpow_neg (Nat.cast_nonneg q), inv_pow, inv_inv,
        ← Real.rpow_natCast_mul (Nat.cast_nonneg q), mul_comm,
        Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_natCast]
    rw [hpow, div_inv_eq_mul]
  have hcoeff := localPowerSeries_coeff_abs_le (E.baseChange (v.adicCompletion ℚ)) hB1 ha
  refine le_trans hstep1 ?_
  refine le_trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg (by positivity) k)) ?_
  exact sum_majorantSeq_le (by linarith) (Nat.cast_nonneg q) (by positivity) hδ N

private lemma summable_norm_E_LFunction (E : WeierstrassCurve ℚ) {t : ℝ} (ht : 3 / 2 < t) :
    Summable (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ t) := by
  have hnorm_eq : (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ t) =
      (fun n : ℕ => |(E.LFunction n : ℝ)| / (n : ℝ) ^ t) := by
    ext n
    simp [Complex.norm_intCast]
  rw [hnorm_eq]
  have h_exp_neg : 1 / 2 - t < -1 := by linarith
  have h_tendsto : Tendsto (fun n : ℕ => (21 : ℝ) * (n : ℝ) ^ (1 / 2 - t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 - t)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < t - 1 / 2)).comp
        tendsto_natCast_atTop_atTop
      refine h1.congr fun n => ?_
      simp [Function.comp_apply]
    simpa using h0.const_mul (21 : ℝ)
  obtain ⟨P₀, hP₀⟩ := (Metric.tendsto_atTop.mp h_tendsto (1 / 2) (by norm_num))
  let P₁ : ℕ := max 10000 P₀
  let δ₀ : ℝ := (2 : ℝ) ^ (1 - t) + (2 : ℝ) ^ (1 - 2 * t)
  have hδ₀_lt : δ₀ < 1 := by
    have h1 : (2 : ℝ) ^ (1 - t) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (1 - 2 * t) < (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
    have h4 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 3 / 4 := by
      have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 / 2 : ℝ))]
    calc δ₀ = (2 : ℝ) ^ (1 - t) + (2 : ℝ) ^ (1 - 2 * t) := rfl
      _ < (2 : ℝ) ^ (-(1 / 2 : ℝ)) + (2 : ℝ) ^ (-2 : ℝ) := add_lt_add h1 h2
      _ < 3 / 4 + 1 / 4 := by linarith
      _ = 1 := by norm_num
  have hδ₀_pos : 0 < 1 - δ₀ := by linarith
  let C₀ : ℝ := 1 / (1 - δ₀)
  have hC₀_ge : 1 ≤ C₀ := by
    have hδ₀_nn : 0 ≤ δ₀ := by positivity
    rw [one_le_div hδ₀_pos]
    linarith
  have hsumm_p : Summable (fun n : ℕ => (n : ℝ) ^ (1 / 2 - t)) :=
    Real.summable_nat_rpow.mpr h_exp_neg
  let C : ℝ := C₀ ^ P₁ * Real.exp (42 * ∑' n : ℕ, (n : ℝ) ^ (1 / 2 - t))
  refine summable_of_sum_range_le (fun n => by positivity) (c := C) fun N => ?_
  by_cases hN1 : N ≤ 1
  · have hsum0 : ∑ n ∈ Finset.range N, |(E.LFunction n : ℝ)| / (n : ℝ) ^ t = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn0 : n = 0 := by rw [Finset.mem_range] at hn; omega
      simp [hn0]
    rw [hsum0]
    positivity
  · push Not at hN1
    have hev : ∀ n ∈ Finset.range N, ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 ℚ)) in atTop,
        (∏ v ∈ S, (E.baseChange (v.adicCompletion ℚ)).localEulerFactor
          (v.adicCompletionIntegers ℚ)) n = E.LFunction n := by
      intro n _
      have : Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) :=
        northcott_natCard_residueField
      refine ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
        (fun v : HeightOneSpectrum (𝓞 ℚ) =>
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
        (fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries
          (v.adicCompletionIntegers ℚ))
        (fun v => ?_) n
      have hP0 : ((E.baseChange (v.adicCompletion ℚ)).localPolynomial
          (v.adicCompletionIntegers ℚ) : PowerSeries ℤ).constantCoeff = 1 := by
        simp only [WeierstrassCurve.localPolynomial, Polynomial.constantCoeff_coe]
        split_ifs <;> simp
      have hmul : ((E.baseChange (v.adicCompletion ℚ)).localPolynomial
          (v.adicCompletionIntegers ℚ) : PowerSeries ℤ) *
          (E.baseChange (v.adicCompletion ℚ)).localPowerSeries
            (v.adicCompletionIntegers ℚ) = 1 :=
        PowerSeries.mul_invOfUnit _ (1 : ℤˣ) (by simpa using hP0)
      have h0 := congr_arg PowerSeries.constantCoeff hmul
      rw [map_mul, map_one, hP0, one_mul] at h0
      exact h0
    have hall := (Filter.eventually_all_finset (Finset.range N)).mpr hev
    obtain ⟨S, hS⟩ := hall.exists
    have hrewrite : ∑ n ∈ Finset.range N, |(E.LFunction n : ℝ)| / (n : ℝ) ^ t =
        ∑ n ∈ Finset.range N,
          |((∏ v ∈ S, (E.baseChange (v.adicCompletion ℚ)).localEulerFactor
            (v.adicCompletionIntegers ℚ)) n : ℝ)| / (n : ℝ) ^ t := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hS n hn]
    rw [hrewrite]
    refine le_trans (finset_prod_dirichlet_sum_le S _ t N hN1) ?_
    classical
    let qOf (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
    let Ssmall := S.filter (fun v => qOf v < P₁)
    let Slarge := S.filter (fun v => ¬ qOf v < P₁)
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun v => qOf v < P₁)]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity)
    · have hsmall_each : ∀ v ∈ Ssmall,
          ∑ n ∈ Finset.range N,
            |(((E.baseChange (v.adicCompletion ℚ)).localEulerFactor
              (v.adicCompletionIntegers ℚ)) n : ℝ)| / (n : ℝ) ^ t ≤ C₀ := by
        intro v _
        have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
          finite_residueField v
        have hq2 : (2 : ℝ) ≤ (qOf v : ℝ) := by
          exact_mod_cast (natCard_residueField_prime v).two_le
        have hq_pos : (0 : ℝ) < (qOf v : ℝ) := by linarith
        have hδv_le : (qOf v : ℝ) * (qOf v : ℝ) ^ (-t) +
            (qOf v : ℝ) * ((qOf v : ℝ) ^ (-t)) ^ 2 ≤ δ₀ := by
          have h1 : (qOf v : ℝ) * (qOf v : ℝ) ^ (-t) = (qOf v : ℝ) ^ (1 - t) := by
            rw [← Real.rpow_one_add' hq_pos.le (by linarith : (1 : ℝ) + (-t) ≠ 0)]
            ring_nf
          have h2 : (qOf v : ℝ) * ((qOf v : ℝ) ^ (-t)) ^ 2 = (qOf v : ℝ) ^ (1 - 2 * t) := by
            rw [← Real.rpow_mul_natCast hq_pos.le,
              ← Real.rpow_one_add' hq_pos.le (by push_cast; linarith)]
            ring_nf
          rw [h1, h2]
          exact add_le_add
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith))
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith))
        have hloc := localEulerFactor_sum_le E v t N (B := (qOf v : ℝ))
          (by linarith)
          (fun _ => by
            exact_mod_cast abs_ap_le_q_trivial
              (((E.baseChange (v.adicCompletion ℚ)).minimal
                (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)))
          (lt_of_le_of_lt hδv_le hδ₀_lt)
        refine le_trans hloc ?_
        exact one_div_le_one_div_of_le hδ₀_pos (by linarith)
      calc ∏ v ∈ Ssmall,
            ∑ n ∈ Finset.range N,
              |(((E.baseChange (v.adicCompletion ℚ)).localEulerFactor
                (v.adicCompletionIntegers ℚ)) n : ℝ)| / (n : ℝ) ^ t
          ≤ ∏ _v ∈ Ssmall, C₀ :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hsmall_each
        _ = C₀ ^ Ssmall.card := by simp
        _ ≤ C₀ ^ P₁ := by
          refine pow_le_pow_right₀ hC₀_ge ?_
          have hinj : (Ssmall.image qOf).card = Ssmall.card :=
            Finset.card_image_of_injective Ssmall natCard_residueField_injective
          have hsub : Ssmall.image qOf ⊆ Finset.range P₁ := by
            intro q hq
            rw [Finset.mem_image] at hq
            obtain ⟨v, hv, rfl⟩ := hq
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
          rw [← hinj]
          exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hlarge_each : ∀ v ∈ Slarge,
          ∑ n ∈ Finset.range N,
            |(((E.baseChange (v.adicCompletion ℚ)).localEulerFactor
              (v.adicCompletionIntegers ℚ)) n : ℝ)| / (n : ℝ) ^ t ≤
            Real.exp (42 * (qOf v : ℝ) ^ (1 / 2 - t)) := by
        intro v hv
        have hq_ge_P1 : P₁ ≤ qOf v := by
          have := (Finset.mem_filter.mp hv).2; omega
        have hq_ge_10000 : 10000 ≤ qOf v := le_trans (le_max_left _ _) hq_ge_P1
        have hq_ge_P0 : P₀ ≤ qOf v := le_trans (le_max_right _ _) hq_ge_P1
        have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
          finite_residueField v
        have hq_pos : (0 : ℝ) < (qOf v : ℝ) := by
          exact_mod_cast (natCard_residueField_prime v).pos
        have h21_le : (21 : ℝ) * (qOf v : ℝ) ^ (1 / 2 - t) ≤ 1 / 2 := by
          have hd := hP₀ (qOf v) hq_ge_P0
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
          exact hd.le
        let Bv : ℝ := 20 * (qOf v : ℝ) ^ (1 / 2 : ℝ)
        have hBv1 : 1 ≤ Bv := by
          have h1 : (1 : ℝ) ≤ (qOf v : ℝ) ^ (1 / 2 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (natCard_residueField_prime v).one_lt.le)
              (by norm_num)
          linarith
        have hδv_le : Bv * (qOf v : ℝ) ^ (-t) + (qOf v : ℝ) * ((qOf v : ℝ) ^ (-t)) ^ 2 ≤
            21 * (qOf v : ℝ) ^ (1 / 2 - t) := by
          have h1 : Bv * (qOf v : ℝ) ^ (-t) = 20 * (qOf v : ℝ) ^ (1 / 2 - t) := by
            simp only [Bv, mul_assoc]
            rw [← Real.rpow_add hq_pos]
            ring_nf
          have h2 : (qOf v : ℝ) * ((qOf v : ℝ) ^ (-t)) ^ 2 = (qOf v : ℝ) ^ (1 - 2 * t) := by
            rw [← Real.rpow_mul_natCast hq_pos.le,
              ← Real.rpow_one_add' hq_pos.le (by push_cast; linarith)]
            ring_nf
          have h3 : (qOf v : ℝ) ^ (1 - 2 * t) ≤ (qOf v : ℝ) ^ (1 / 2 - t) :=
            Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (natCard_residueField_prime v).one_lt.le) (by linarith)
          linarith
        have hha : ((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) →
            |((qOf v : ℤ) + 1 - (Nat.card (((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).reduction
                (v.adicCompletionIntegers ℚ)).toAffine.Point : ℤ) : ℝ)| ≤ Bv := by
          intro hgood
          have : (((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).reduction
                (v.adicCompletionIntegers ℚ)).IsElliptic :=
            (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction
              (v.adicCompletionIntegers ℚ)).mp hgood
          have hstep := abs_ap_le_twenty_sqrt_of_prime_ge (natCard_residueField_prime v) rfl
            hq_ge_10000 (((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ))
          have hstepR : |((qOf v : ℤ) + 1 - (Nat.card (((E.baseChange (v.adicCompletion ℚ)).minimal
              (v.adicCompletionIntegers ℚ)).reduction
                (v.adicCompletionIntegers ℚ)).toAffine.Point : ℤ) : ℝ)| ≤
              20 * (Nat.sqrt (qOf v) : ℝ) := by
            exact_mod_cast hstep
          have hsqrt : (Nat.sqrt (qOf v) : ℝ) ≤ (qOf v : ℝ) ^ (1 / 2 : ℝ) := by
            have hsqN : (Nat.sqrt (qOf v)) ^ 2 ≤ qOf v := by
              simpa [sq] using Nat.sqrt_le (qOf v)
            have hsq : ((Nat.sqrt (qOf v) : ℝ)) ^ 2 ≤ ((qOf v : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [← Real.rpow_mul_natCast hq_pos.le]
              norm_num
              exact_mod_cast hsqN
            nlinarith [Real.rpow_nonneg hq_pos.le (1 / 2 : ℝ)]
          linarith
        have hloc := localEulerFactor_sum_le E v t N hBv1 hha (by linarith)
        refine le_trans hloc ?_
        set x := 21 * (qOf v : ℝ) ^ (1 / 2 - t)
        have hx_nn : 0 ≤ x := by positivity
        have hx_le : x ≤ 1 / 2 := h21_le
        calc 1 / (1 - (Bv * (qOf v : ℝ) ^ (-t) + (qOf v : ℝ) * ((qOf v : ℝ) ^ (-t)) ^ 2))
            ≤ 1 / (1 - x) := one_div_le_one_div_of_le (by linarith) (by linarith)
          _ ≤ 1 + 2 * x := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          _ ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
          _ = Real.exp (42 * (qOf v : ℝ) ^ (1 / 2 - t)) := by congr 1; ring
      calc ∏ v ∈ Slarge,
            ∑ n ∈ Finset.range N,
              |(((E.baseChange (v.adicCompletion ℚ)).localEulerFactor
                (v.adicCompletionIntegers ℚ)) n : ℝ)| / (n : ℝ) ^ t
          ≤ ∏ v ∈ Slarge, Real.exp (42 * (qOf v : ℝ) ^ (1 / 2 - t)) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hlarge_each
        _ = Real.exp (∑ v ∈ Slarge, 42 * (qOf v : ℝ) ^ (1 / 2 - t)) := by
            rw [Real.exp_sum]
        _ ≤ Real.exp (42 * ∑' n : ℕ, (n : ℝ) ^ (1 / 2 - t)) := by
            apply Real.exp_le_exp.mpr
            rw [← Finset.mul_sum]
            gcongr
            rw [← Finset.sum_image (f := fun n : ℕ => (n : ℝ) ^ (1 / 2 - t))
              (fun a _ b _ hab => natCard_residueField_injective hab)]
            exact hsumm_p.sum_le_tsum (Slarge.image qOf) (fun n _ => by positivity)

end LSeriesConvergence

/- ==========================================================================
   Section 4: Hecke Mellin continuation for weight-2 cusp forms on `Γ₀(N)`
   ========================================================================== -/

section HeckeMellinContinuation

private lemma one_mem_strictPeriods_gamma0 (N : ℕ) :
    (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem]
    simp [ModularGroup.T]
  · ext i j
    change (ModularGroup.T.1.map (Int.castRingHom ℝ)) i j =
      (Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]

private lemma tendsto_ofComplex_I_mul_atTop_atImInfty :
    Tendsto (fun t : ℝ => ofComplex (I * t)) atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [ofComplex_apply_of_im_pos, ht, ← coe_im]

private lemma isBigO_comp_ofComplex_I_mul_sub_valueAtInfty
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k]
    (f : F) (r : ℝ) :
    (fun t : ℝ => f (ofComplex (I * t)) - valueAtInfty f) =O[atTop] (fun t => t ^ r) := by
  obtain ⟨C, hCpos, hCO⟩ := ModularFormClass.exp_decay_sub_atImInfty' f
  refine (hCO.comp_tendsto tendsto_ofComplex_I_mul_atTop_atImInfty).trans ?_
  refine (EventuallyEq.isBigO ?_).trans (isLittleO_exp_neg_mul_rpow_atTop hCpos r).isBigO
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [ht, ofComplex_apply_of_im_pos, ← coe_im]

open ConjAct Pointwise in
private lemma isArithmetic_conj_S (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] :
    Subgroup.IsArithmetic (toConjAct (ModularGroup.S : GL (Fin 2) ℝ)⁻¹ • Γ) := by
  convert Subgroup.IsArithmetic.conj Γ ↑(ModularGroup.S⁻¹)
  simp only [ModularGroup.S_inv, ← map_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

private noncomputable def cuspWeakFEPair {N : ℕ} (hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) : WeakFEPair ℂ := by
  have : NeZero N := ⟨hN.ne'⟩
  have : Subgroup.IsArithmetic ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) := inferInstance
  have := isArithmetic_conj_S
    ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
  exact
    { f := fun t => f (ofComplex (I * t))
      g := fun t => CuspForm.translate f ModularGroup.S (ofComplex (I * t))
      k := (2 : ℤ)
      hk := by norm_num
      ε := I ^ (2 : ℤ)
      hε := zpow_ne_zero _ I_ne_zero
      f₀ := valueAtInfty f
      g₀ := valueAtInfty (CuspForm.translate f ModularGroup.S)
      hf_int := ContinuousOn.locallyIntegrableOn (by fun_prop) measurableSet_Ioi
      hg_int := ContinuousOn.locallyIntegrableOn (by fun_prop) measurableSet_Ioi
      h_feq := fun t (ht : 0 < t) => by
        rw [CuspForm.coe_translate, ModularForm.SL_slash_def]
        suffices f (ofComplex (I * t⁻¹)) = I ^ (2 : ℤ) * (t : ℂ) ^ (2 : ℤ) *
            (f ((ModularGroup.S : GL (Fin 2) ℝ) • ofComplex (I * t)) *
              (ofComplex (I * t) : ℂ) ^ (-(2 : ℤ))) by
          simpa [σ, denom]
        rw [ofComplex_apply_of_im_pos (by simpa), ofComplex_apply_of_im_pos (by simpa),
          mul_comm (f _), ← mul_assoc, ← mul_zpow, zpow_neg,
          mul_inv_cancel₀ (zpow_ne_zero _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht.ne')))]
        simp only [one_mul]
        congr 1
        ext
        rw [coe_smul_of_det_pos (by simp)]
        simp [num, denom, div_eq_mul_inv, mul_comm]
      hf_top := fun r => isBigO_comp_ofComplex_I_mul_sub_valueAtInfty f r
      hg_top := fun r =>
        isBigO_comp_ofComplex_I_mul_sub_valueAtInfty
          (CuspForm.translate f ModularGroup.S) r }

private lemma cuspIsStrongFEPair {N : ℕ} (hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    IsStrongFEPair (cuspWeakFEPair hN f) := by
  have : NeZero N := ⟨hN.ne'⟩
  have := isArithmetic_conj_S
    ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
  exact
    { hf₀ := (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
      hg₀ := (CuspFormClass.zero_at_infty
        (CuspForm.translate f ModularGroup.S)).valueAtInfty_eq_zero }

private theorem exists_meromorphicContinuation_of_cuspForm
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hN : 0 < N)
    (hcoeff : ∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n = (E.LFunction n : ℂ)) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
  have : NeZero N := ⟨hN.ne'⟩
  let P := cuspWeakFEPair hN f
  have hStrong : IsStrongFEPair P := cuspIsStrongFEPair hN f
  let L : ℂ → ℂ := fun s => P.Λ s * (2 / Gammaℂ s)
  refine ⟨L, ?_, ?_⟩
  · have hdiff : Differentiable ℂ L := by
      have hΛ : Differentiable ℂ P.Λ := hStrong.differentiable_Λ
      have hinv : Differentiable ℂ (fun s : ℂ => 2 * (Gammaℂ s)⁻¹) := by fun_prop
      have hL_eq : L = fun s : ℂ => P.Λ s * (2 * (Gammaℂ s)⁻¹) := by
        ext s; simp [L, div_eq_mul_inv]
      rw [hL_eq]
      exact hΛ.mul hinv
    intro s
    exact (hdiff.analyticAt s).meromorphicAt
  · intro s hs
    have hs_pos : 0 < s.re := by linarith
    have hs_ne : s ≠ 0 := fun h0 => by rw [h0, zero_re] at hs_pos; exact lt_irrefl _ hs_pos
    have h1_mem := one_mem_strictPeriods_gamma0 N
    have hcoeff0 : (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff 0 = 0 := by
      rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero f one_pos h1_mem)
        (SlashInvariantFormClass.periodic_comp_ofComplex f h1_mem)]
      exact (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
    have hcoeff_all : ∀ n : ℕ, (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n =
        (E.LFunction n : ℂ) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hcoeff0]
      · exact hcoeff n hn
    have hΛ_eq : P.Λ s = mellin (fun t : ℝ => f (ofComplex (I * t))) s :=
      congr_fun hStrong.Λ_eq s
    have hsum_dir : Summable (fun n : ℕ =>
        ‖(UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n‖ / (2 * (n : ℝ)) ^ s.re) := by
      have hbase := summable_norm_E_LFunction E hs
      have hrew : (fun n : ℕ =>
          ‖(UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n‖ / (2 * (n : ℝ)) ^ s.re) =
          (fun n : ℕ => (‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ s.re) / (2 : ℝ) ^ s.re) := by
        ext n
        rw [hcoeff_all n, Real.mul_rpow zero_le_two (Nat.cast_nonneg n), div_div, mul_comm]
      rw [hrew]
      exact hbase.div_const _
    have hhasSum_Λ : HasSum (fun n : ℕ =>
        (π : ℂ) ^ (-s) * Gamma s * (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n /
          ((2 * (n : ℝ) : ℝ) : ℂ) ^ s) (P.Λ s) := by
      rw [hΛ_eq]
      refine hasSum_mellin_pi_mul₀ (fun n : ℕ => by positivity) hs_pos ?_ hsum_dir
      intro t (ht : 0 < t)
      have hq := UpperHalfPlane.hasSum_qExpansion one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex f h1_mem)
        (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) (ofComplex (I * t))
      have hterm : (fun n : ℕ => if (2 * (n : ℝ) : ℝ) = 0 then (0 : ℂ)
          else (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n *
            (Real.exp (-π * (2 * (n : ℝ)) * t) : ℂ)) =
          (fun n : ℕ => (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n *
            Function.Periodic.qParam (1 : ℝ) (ofComplex (I * t)) ^ n) := by
        ext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hcoeff0]
        · have hne0 : (2 * (n : ℝ) : ℝ) ≠ 0 := by positivity
          rw [if_neg hne0]
          congr 1
          have him : (0 : ℝ) < (I * (t : ℂ)).im := by simp [ht]
          simp only [Function.Periodic.qParam, ofComplex_apply_of_im_pos him,
            ← Complex.exp_nat_mul, Complex.ofReal_exp]
          congr 1
          push_cast
          have hI2 : (I : ℂ) * I = -1 := I_mul_I
          linear_combination -(2 * (n : ℂ) * (π : ℂ) * (t : ℂ)) * hI2
      rw [hterm]
      exact hq
    have hhasSum_L : HasSum (fun n : ℕ =>
        (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n / (n : ℂ) ^ s) (L s) := by
      have hmul := hhasSum_Λ.mul_right (2 / Gammaℂ s)
      refine hmul.congr_fun fun n => ?_
      have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs_pos
      have h2s : (2 : ℂ) ^ s ≠ 0 :=
        (cpow_ne_zero_iff (x := (2 : ℂ)) (y := s)).mpr (Or.inl two_ne_zero)
      have hπs : (π : ℂ) ^ s ≠ 0 :=
        (cpow_ne_zero_iff (x := (π : ℂ)) (y := s)).mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
      have h2n : ((2 * (n : ℝ) : ℝ) : ℂ) ^ s = (2 : ℂ) ^ s * (n : ℂ) ^ s := by
        rw [ofReal_mul, mul_cpow_ofReal_nonneg zero_le_two (Nat.cast_nonneg n)]
        simp
      rw [h2n, Gammaℂ, cpow_neg, cpow_neg,
        show (2 * (π : ℂ)) ^ s = (2 : ℂ) ^ s * (π : ℂ) ^ s by
          simpa using mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le (r := s)]
      by_cases hn0 : n = 0
      · subst hn0
        simp [hcoeff0, zero_cpow hs_ne]
      · have hns : (n : ℂ) ^ s ≠ 0 :=
          (cpow_ne_zero_iff (x := (n : ℂ)) (y := s)).mpr
            (Or.inl (Nat.cast_ne_zero.mpr hn0))
        field_simp [hG, h2s, hπs, hns]
    have hhasSum_E : HasSum (LSeries.term ((↑) ∘ E.LFunction) s) (L s) := by
      refine hhasSum_L.congr_fun fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.term, hcoeff0]
      · simp [LSeries.term, hn.ne', hcoeff n hn]
    exact hhasSum_E.tsum_eq.symm

end HeckeMellinContinuation

end WeakBsdCuspLContSub2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2_H2_R1.H1 := by
  intro E _ N f _ hN hcoeff
  exact WeakBsdCuspLContSub2.exists_meromorphicContinuation_of_cuspForm E N f hN hcoeff
