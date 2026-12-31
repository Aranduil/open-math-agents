import OMAStatements.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold
import Mathlib
/-
本文件改编自 dgaz52/manin72 的 Mathproof，按 Apache License 2.0 发布。
原始源码见 https://github.com/dgaz52/manin72 。已调整依赖、定理接口和 Lean 版本。
-/

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2
open scoped BigOperators NumberField
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

private lemma hasIntegralSolution_of_ringEquiv {K₁ K₂ : Type*}
    [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
    {degree : ℕ} (e : 𝓞 K₁ ≃+* 𝓞 K₂)
    (basis₁ : Module.Basis (Fin degree) ℤ (𝓞 K₁))
    (input : PolynomialInput degree) :
    HasIntegralSolution (basis₁.map (e.toIntAlgEquiv.toLinearEquiv)) input ↔
      HasIntegralSolution basis₁ input := by
  unfold HasIntegralSolution
  constructor <;> rintro ⟨hlen, x, hx⟩
  · refine ⟨hlen, fun i => e.symm (x i), ?_⟩
    apply e.injective
    rw [map_zero, map_list_sum, List.map_map]
    rw [← hx]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, map_mul, map_prod, map_pow, RingEquiv.apply_symm_apply]
    congr 1
  · refine ⟨hlen, fun i => e (x i), ?_⟩
    have h0 : e ((input.2.map fun monomial =>
        basis₁.equivFun.symm monomial.2 *
          ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0).sum) = 0 := by
      rw [hx, map_zero]
    rw [map_list_sum, List.map_map] at h0
    rw [← h0]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, map_mul, map_prod, map_pow]
    congr 1

open IsDedekindDomain NumberField NumberField.InfinitePlace
open Module Ideal Finset Real MeasureTheory Classical
open Complex (I)

def H1 : Prop :=
  (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L], Module.finrank K L = 2 →
    ∃ W : WeierstrassCurve K, W.IsElliptic ∧
      Module.finrank ℤ (W.baseChange L).toAffine.Point = Module.finrank ℤ W.toAffine.Point ∧
      0 < Module.finrank ℤ W.toAffine.Point) →
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) (b : Module.Basis (Fin d) ℤ (𝓞 K)),
    ¬ ComputablePred (HasIntegralSolution b)

def H2 : Prop :=
  ∀(K:Type)[Field K][NumberField K](A B:ℝ),0<A→0<B→∃ C L:ℝ,∀ X:ℝ,L≤X→∀(q:ℕ)[NeZero q],(q:ℝ)≤log X^B→
 ∀(k:InfinitePlace K → ℤ)(t:InfinitePlace K → ℝ),(∑ w,(|(k w:ℝ)|+|t w|))≤log X^B→
 ∀ f:Ideal (𝓞 K) →* ℂ,let u (J:Ideal (𝓞 K)):=J≠⊥ ∧ J ⊔ span {(q:𝓞 K)}=⊤;
 (∀ J,‖f J‖=if u J then 1 else 0)→
 (∀ a:𝓞 K,a≠0→(q:𝓞 K)∣a-1→f (span {a})=∏ w:InfinitePlace K,
 let z:=w.embedding a;(z/‖z‖)^k w*Complex.exp (I*((t w*log ‖z‖:ℝ):ℂ)))→
 let c:=if h:∃ r:ℝ,(∀ w:InfinitePlace K,t w=r*mult w ∧ (w.IsReal→Even (k w)) ∧ (w.IsComplex→k w=0)) ∧
 ∀ J,u J→f J=((absNorm J:ℝ):ℂ)^((r:ℂ)*I) then let i:=1+(h.choose:ℂ)*I;(X:ℂ)^i/i else 0;
 ‖(∑ J ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (R:=𝓞 K) ⌊X⌋₊).toFinset,
 ((if h:∃ p:Ideal (𝓞 K),p.IsPrime ∧ p≠⊥ ∧ ∃ j:ℕ,1≤j ∧ J=p^j then log (absNorm h.choose) else 0:ℝ):ℂ)*f J)-c‖≤C*X*log X^(-A)

def H3 : Prop :=
  (∀(K:Type)[Field K][NumberField K](A B:ℝ),0<A→0<B→∃ C L:ℝ,∀ X:ℝ,L≤X→∀(q:ℕ)[NeZero q],(q:ℝ)≤log X^B→
 ∀(k:InfinitePlace K → ℤ)(t:InfinitePlace K → ℝ),(∑ w,(|(k w:ℝ)|+|t w|))≤log X^B→
 ∀ f:Ideal (𝓞 K) →* ℂ,let u (J:Ideal (𝓞 K)):=J≠⊥ ∧ J ⊔ span {(q:𝓞 K)}=⊤;
 (∀ J,‖f J‖=if u J then 1 else 0)→
 (∀ a:𝓞 K,a≠0→(q:𝓞 K)∣a-1→f (span {a})=∏ w:InfinitePlace K,
 let z:=w.embedding a;(z/‖z‖)^k w*Complex.exp (I*((t w*log ‖z‖:ℝ):ℂ)))→
 let c:=if h:∃ r:ℝ,(∀ w:InfinitePlace K,t w=r*mult w ∧ (w.IsReal→Even (k w)) ∧ (w.IsComplex→k w=0)) ∧
 ∀ J,u J→f J=((absNorm J:ℝ):ℂ)^((r:ℂ)*I) then let i:=1+(h.choose:ℂ)*I;(X:ℂ)^i/i else 0;
 ‖(∑ J ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (R:=𝓞 K) ⌊X⌋₊).toFinset,
 ((if h:∃ p:Ideal (𝓞 K),p.IsPrime ∧ p≠⊥ ∧ ∃ j:ℕ,1≤j ∧ J=p^j then log (absNorm h.choose) else 0:ℝ):ℂ)*f J)-c‖≤C*X*log X^(-A)) →
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (x y : HeightOneSpectrum (𝓞 K) → K) (n : ℕ) (e : ℝ), 0 < e →
  ∃ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, a ≠ 0 ∧ b ≠ 0 ∧
  (∀ p ∈ S, p.valuation K ((a : K) - x p) ≤ WithZero.exp (-(n : ℤ)) ∧
    p.valuation K ((b : K) - y p) ≤ WithZero.exp (-(n : ℤ))) ∧
  (∀ (w : InfinitePlace K) (h : w.IsReal), let f := embedding_of_isReal h;
    |f a / f b - 1 / 2| < e ∧ 0 < f b) ∧
  Prime a ∧ Prime (a+b) ∧ Prime (a-b) ∧ ¬Associated a (a+b) ∧
    ¬Associated a (a-b) ∧ ¬Associated (a+b) (a-b)

def H4 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (x y : HeightOneSpectrum (𝓞 K) → K) (n : ℕ) (e : ℝ), 0 < e →
  ∃ a b : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, a ≠ 0 ∧ b ≠ 0 ∧
  (∀ p ∈ S, p.valuation K ((a : K) - x p) ≤ WithZero.exp (-(n : ℤ)) ∧
    p.valuation K ((b : K) - y p) ≤ WithZero.exp (-(n : ℤ))) ∧
  (∀ (w : InfinitePlace K) (h : w.IsReal), let f := embedding_of_isReal h;
    |f a / f b - 1 / 2| < e ∧ 0 < f b) ∧
  Prime a ∧ Prime (a+b) ∧ Prime (a-b) ∧ ¬Associated a (a+b) ∧
    ¬Associated a (a-b) ∧ ¬Associated (a+b) (a-b)) →
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [DecidableEq K] [DecidableEq L], Module.finrank K L = 2 →
    ∃ W : WeierstrassCurve K, W.IsElliptic ∧
      Module.finrank ℤ (W.baseChange L).toAffine.Point = Module.finrank ℤ W.toAffine.Point ∧
      0 < Module.finrank ℤ W.toAffine.Point

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold.main := by
  intro hp hg ha hs K _ _ degree basis hcomp
  have : Small.{0} K := small_of_surjective (Module.finBasis ℚ K).equivFun.symm.surjective
  let e : Shrink.{0} K ≃ K := (equivShrink K).symm
  let : Field (Shrink.{0} K) := e.field
  let eRing : Shrink.{0} K ≃+* K := e.ringEquiv
  have : CharZero (Shrink.{0} K) :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa [map_natCast] using congrArg eRing hab)⟩
  let eAlg : Shrink.{0} K ≃ₐ[ℚ] K :=
    { eRing with
      commutes' := fun q => by
        change eRing (algebraMap ℚ (Shrink.{0} K) q) = algebraMap ℚ K q
        exact map_ratCast eRing q }
  have : FiniteDimensional ℚ (Shrink.{0} K) :=
    eAlg.symm.toLinearEquiv.finiteDimensional
  have : NumberField (Shrink.{0} K) := NumberField.mk
  let eO : 𝓞 K ≃+* 𝓞 (Shrink.{0} K) :=
    NumberField.RingOfIntegers.mapRingEquiv eRing.symm
  let basis₀ : Module.Basis (Fin degree) ℤ (𝓞 (Shrink.{0} K)) :=
    basis.map eO.toIntAlgEquiv.toLinearEquiv
  have hcomp₀ : ComputablePred (HasIntegralSolution basis₀) :=
    hcomp.of_eq fun inp => (hasIntegralSolution_of_ringEquiv eO basis inp).symm
  exact hp (hs (ha hg)) _ degree basis₀ hcomp₀

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R2
