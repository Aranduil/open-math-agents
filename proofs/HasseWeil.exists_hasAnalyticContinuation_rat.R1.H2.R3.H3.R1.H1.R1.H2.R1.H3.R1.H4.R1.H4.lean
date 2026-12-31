import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recovering the trace from one nonzero five-torsion point

An injection on torsion suffices at every prime of good reduction.
Use the same lift of Frobenius on both curves and transport its quadratic
equation along the given equivalence. The two equations differ only by
an integer multiple of a point of order five.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1

open WeierstrassCurve
open scoped Classical

/-- Geometric nontriviality, without a choice of basis or a rank computation. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ P : E.toAffine.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0

/-- Reduction on prime-to-characteristic torsion and compatibility with one
lift of arithmetic Frobenius, simultaneously for every good integral model. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 →
    let K := AlgebraicClosure ℚ
    let L := AlgebraicClosure (ZMod p)
    ∃ σ : K ≃ₐ[ℚ] K, ∀ W : WeierstrassCurve ℤ, ¬ ((p : ℤ) ∣ W.Δ) →
      let T := AddSubgroup.torsionBy (W.baseChange K).toAffine.Point 5
      let E := W.map (Int.castRingHom (ZMod p))
      ∃ r : T →+ (E.baseChange L).toAffine.Point, Function.Injective r ∧
        ∀ P Q : T, Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = Q.val →
          Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L) (r P) = r Q

/-- The Frobenius equation over a finite field, restricted to five-torsion. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 →
    ∀ E : WeierstrassCurve (ZMod p), E.Δ ≠ 0 →
      let L := AlgebraicClosure (ZMod p)
      let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
      ∀ P : (E.baseChange L).toAffine.Point, (5 : ℕ) • P = 0 →
        F (F P) + p • P = ((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) • F P

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro existsPoint reduce quadratic W V hW _ he p hp hp5 hwp hvp
  letI : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure ℚ
  let T := fun U : WeierstrassCurve ℤ => AddSubgroup.torsionBy (U.baseChange K).toAffine.Point 5
  let card := fun U : WeierstrassCurve ℤ =>
    Nat.card (U.map (Int.castRingHom (ZMod p))).toAffine.Point
  let a := fun U : WeierstrassCurve ℤ => (p : ℤ) + 1 - (card U : ℤ)
  obtain ⟨σ, hr⟩ := reduce p hp5
  let act := fun U : WeierstrassCurve ℤ => Affine.Point.map (W' := U.toAffine) σ.toAlgHom
  have law (U : WeierstrassCurve ℤ) (hu : ¬ ((p : ℤ) ∣ U.Δ)) (P Q R : T U)
      (hPQ : act U P.val = Q.val) (hQR : act U Q.val = R.val) :
      R + p • P = a U • Q := by
    let E := U.map (Int.castRingHom (ZMod p))
    have hE : E.Δ ≠ 0 := by
      rw [show E = U.map (Int.castRingHom (ZMod p)) from rfl, map_Δ]
      exact fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd U.Δ p).mp h)
    obtain ⟨r, inj, comp⟩ := hr U hu
    have hP : (5 : ℕ) • r P = 0 := by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul (n := 5), map_zero]
    have eq := quadratic p hp5 E hE (r P) hP
    rw [comp P Q hPQ, comp Q R hQR] at eq
    apply inj
    rw [map_add, map_nsmul, map_zsmul]
    exact eq
  haveI : (W.baseChange K).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, WeierstrassCurve.baseChange, map_Δ]
    simpa using (Int.cast_ne_zero (α := K)).mpr hW
  obtain ⟨x, hx, hx5⟩ := existsPoint K (W.baseChange K)
  let P : T W := ⟨x, AddSubgroup.torsionBy.nsmul_iff (n := 5) |>.mpr hx5⟩
  have step (Y : T W) : act W Y.val ∈ T W := by
    apply (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mpr
    rw [← map_nsmul, (AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp Y.property, map_zero]
  let Q : T W := ⟨act W P.val, step P⟩
  let R : T W := ⟨act W Q.val, step Q⟩
  have hn : Q ≠ 0 := by
    intro h
    apply hx
    apply Affine.Point.map_injective (W' := W.toAffine) σ.toAlgHom
    rw [map_zero]
    exact congrArg Subtype.val h
  obtain ⟨e, commute⟩ := he
  have hw := law W hwp P Q R rfl rfl
  have hv := law V hvp (e P) (e Q) (e R) (commute σ P Q rfl) (commute σ Q R rfl)
  have eq : a W • Q = a V • Q := by
    apply e.injective
    rw [← hw, map_add, map_nsmul, map_zsmul]
    exact hv
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ho : addOrderOf Q = 5 := addOrderOf_eq_prime (AddSubgroup.torsionBy.nsmul (n := 5) Q) hn
  have hd : (addOrderOf Q : ℤ) ∣ a W - a V :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr (by rw [sub_zsmul, eq, add_neg_cancel])
  rw [ho] at hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd
  have diff : a W - a V = (card V : ℤ) - (card W : ℤ) := by unfold a; ring
  rw [diff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hz
  exact sub_eq_zero.mp hz

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1

section

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_nonsingular_nsmul_eq_zero_and_two_nsmul_ne_zero_of_eval_prePsi_eq_zero.lean
-- The quadratic lifting argument is adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A point of order five via the duplication map

The x-coordinate of doubling is x − u/d, where u is the 3-division
polynomial and d is the square of the tangent denominator. The polynomial
d⁴ − l u d² + u³ has degree twelve and every root has exact period two
under this map. Thus 4P has the same abscissa as P. The positive sign
would give 3P = 0 and make the abscissa fixed, so 4P = −P.
-/

namespace PeriodTwo

open Polynomial WeierstrassCurve

noncomputable section

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable (E : WeierstrassCurve K) [E.IsElliptic]

private def tangent (x : K) := 6 * x ^ 2 + E.b₂ * x + E.b₄

private lemma relation (x : K) :
    4 * E.Ψ₃.eval x = (12 * x + E.b₂) * E.Ψ₂Sq.eval x - tangent E x ^ 2 := by
  simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination E.b_relation

private lemma liftX (x : K) : ∃ y : K, E.toAffine.Nonsingular x y := by
  let q : K[X] := X ^ 2 + C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
  have hq : q.degree = 2 := by unfold q; compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q (by rw [hq]; norm_num)
  refine ⟨y, Affine.equation_iff_nonsingular.mp ?_⟩
  rw [Affine.equation_iff]
  simp only [q, IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hy
  linear_combination hy

private lemma denom {x y : K} (h : E.toAffine.Nonsingular x y) :
    E.Ψ₂Sq.eval x = (y - E.toAffine.negY x y) ^ 2 := by
  have he := (Affine.equation_iff ..).mp h.1
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, b₂, b₄, b₆, Affine.negY]
  linear_combination -4 * he

private lemma no_common (x : K) (hd : E.Ψ₂Sq.eval x = 0) (hu : E.Ψ₃.eval x = 0) :
    False := by
  obtain ⟨y, hy⟩ := liftX E x
  have hr := relation E x
  rw [hd, hu] at hr
  have hl : tangent E x = 0 := sq_eq_zero_iff.mp (by linear_combination hr)
  rw [denom E hy] at hd
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  rcases ((Affine.nonsingular_iff ..).mp hy).2 with hn | hn
  · apply hn
    simp only [tangent, b₂, b₄] at hl
    unfold Affine.negY at he
    linear_combination (1 / 2 : K) * (E.a₁ * he - hl)
  · exact hn he

variable [DecidableEq K]

private lemma double_x {x y : K} (h : E.toAffine.Nonsingular x y) (hd : E.Ψ₂Sq.eval x ≠ 0) :
    ∃ (z : K) (hz : E.toAffine.Nonsingular (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) z),
      Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some _ z hz := by
  have hy : y ≠ E.toAffine.negY x y := fun he => hd (by rw [denom E h, sub_eq_zero.mpr he]; norm_num)
  have hg : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy, denom E h]
    have hr := relation E x
    rw [denom E h] at hr
    simp only [tangent, b₂, b₄, Affine.negY] at hr
    field_simp
    unfold Affine.negY
    linear_combination (1 / 4 : K) * hr
  rw [← hx]
  exact ⟨_, _, Affine.Point.add_self_of_Y_ne (h₁ := h) hy⟩

private lemma cycle :
    ∃ x : K, E.Ψ₂Sq.eval x ≠ 0 ∧
      let z := x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x
      z ≠ x ∧ E.Ψ₂Sq.eval z ≠ 0 ∧ z - E.Ψ₃.eval z / E.Ψ₂Sq.eval z = x := by
  let l : K[X] := 6 * X ^ 2 + C E.b₂ * X + C E.b₄
  let g := E.Ψ₂Sq ^ 4 - l * E.Ψ₃ * E.Ψ₂Sq ^ 2 + E.Ψ₃ ^ 3
  have hg : g.degree = 12 := by
    unfold g l
    rw [Ψ₂Sq, Ψ₃]
    compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g (by rw [hg]; norm_num)
  have he : E.Ψ₂Sq.eval x ^ 4 - tangent E x * E.Ψ₃.eval x * E.Ψ₂Sq.eval x ^ 2 +
      E.Ψ₃.eval x ^ 3 = 0 := by
    simpa only [IsRoot, g, l, tangent, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C, eval_ofNat] using hx
  have hd : E.Ψ₂Sq.eval x ≠ 0 := by
    intro h
    apply no_common E x h
    simpa [h] using he
  have hu : E.Ψ₃.eval x ≠ 0 := by
    intro h
    apply hd
    simpa [h] using he
  refine ⟨x, hd, ?_⟩
  let t := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have hshift (r : K) : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hh : E.Ψ₃.eval (x + t) = t * E.Ψ₂Sq.eval (x + t) := by
    rw [← sub_eq_zero, hshift]
    unfold t
    field_simp
    linear_combination -E.Ψ₃.eval x * he
  have hd' : E.Ψ₂Sq.eval (x + t) ≠ 0 := fun h =>
    no_common E _ h (by rw [hh, h, mul_zero])
  simp only [sub_eq_add_neg]
  change x + t ≠ x ∧ E.Ψ₂Sq.eval (x + t) ≠ 0 ∧
    x + t + -(E.Ψ₃.eval (x + t) / E.Ψ₂Sq.eval (x + t)) = x
  refine ⟨fun h => (neg_ne_zero.mpr (div_ne_zero hu hd)) (add_left_cancel (h.trans (add_zero x).symm)), hd', ?_⟩
  rw [hh, mul_div_cancel_right₀ _ hd', ← sub_eq_add_neg, add_sub_cancel_right]

theorem exists_five : ∃ P : E.toAffine.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0 := by
  obtain ⟨x, hd, hn, hd', he⟩ := cycle E
  obtain ⟨y, h⟩ := liftX E x
  obtain ⟨z, hz, htwo⟩ := double_x E h hd
  obtain ⟨w, hw, hfour⟩ := double_x E hz hd'
  let P := Affine.Point.some x y h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero _
  refine ⟨P, hp, ?_⟩
  rw [← htwo] at hfour
  rcases (Affine.Point.X_eq_iff (h₁ := hw) (h₂ := h)).mp he with eq | eq
  · exfalso
    apply hn
    apply (Affine.Point.X_eq_iff (h₁ := hz) (h₂ := h)).mpr
    right
    rw [← htwo]
    apply eq_neg_of_add_eq_zero_left
    change P + P + P = 0
    change P + P + (P + P) = _ at hfour
    have h3 : P + P + P + P = 0 + P := by rw [add_assoc (P + P) P P, hfour, eq, zero_add]
    exact add_right_cancel h3
  · change (5 : ℕ) • P = 0
    calc
      _ = (P + P + (P + P)) + P := by abel
      _ = 0 := by rw [hfour, eq, neg_add_cancel]

end
end PeriodTwo

theorem omaChildProof0 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro K f c a d E hE
  exact PeriodTwo.exists_five E

end

section

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_nonsingular_nsmul_eq_zero_and_two_nsmul_ne_zero_of_eval_prePsi_eq_zero.lean
-- The quadratic in the ordinate follows Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A common lift of arithmetic Frobenius

Take the integral closure of ℤ[1/5] in the algebraic closure of ℚ. The
absolute Galois group acts continuously on this discrete ring because
each element has open stabiliser. Its invariant ring is ℤ[1/5] by the
infinite Galois correspondence. At a prime above p, profinite
surjectivity of the decomposition group therefore supplies one lift
of residue Frobenius, independent of the curve.
-/

namespace FrobeniusTrace

open scoped Pointwise

set_option maxHeartbeats 1000000 in
private lemma residue_lift (A B G : Type) [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B]
    [Group G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    (p : ℕ) [Fact p.Prime] (f : A →+* ZMod p) :
    ∃ (φ : B →+* AlgebraicClosure (ZMod p)) (g : G), ∀ b : B, φ (g • b) = φ b ^ p := by
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n, map_natCast f n⟩
  let P : Ideal A := RingHom.ker f
  haveI : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) P
  haveI : Q.IsMaximal := hQ
  haveI : Q.LiesOver P := hQP
  letI : Field (A ⧸ P) := Ideal.Quotient.field P
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let e : (A ⧸ P) ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hf
  letI : Fintype (A ⧸ P) := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  have hc : Fintype.card (A ⧸ P) = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  let L := AlgebraicClosure (ZMod p)
  letI : Algebra (A ⧸ P) L := ((algebraMap (ZMod p) L).comp e.toRingHom).toAlgebra
  let ι : (B ⧸ Q) →ₐ[A ⧸ P] L := IsAlgClosed.lift
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (A ⧸ P) (B ⧸ Q)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q F
  refine ⟨ι.toRingHom.comp (Ideal.Quotient.mk Q), g.val, ?_⟩
  intro b
  have he := DFunLike.congr_fun hg (Ideal.Quotient.mk Q b)
  change Ideal.Quotient.mk Q (g.val • b) = (Ideal.Quotient.mk Q b) ^ Fintype.card (A ⧸ P) at he
  change ι (Ideal.Quotient.mk Q (g.val • b)) = ι (Ideal.Quotient.mk Q b) ^ p
  rw [he, hc, map_pow]

private abbrev Kbar := AlgebraicClosure ℚ

private lemma canonical (F : Type) [Field F] : IsAlgClosure F (AlgebraicClosure F) :=
  inferInstance

private instance : IsAlgClosure ℚ Kbar := by
  convert! canonical ℚ using 1
  all_goals exact Subsingleton.elim _ _

private lemma invariants (A : Subalgebra ℤ ℚ) [IsIntegrallyClosed A] :
    Algebra.IsInvariant A (integralClosure A Kbar) (Kbar ≃ₐ[ℚ] Kbar) := by
  refine ⟨fun b hb => ?_⟩
  have hfix (σ : Kbar ≃ₐ[ℚ] Kbar) : σ b.val = b.val := congrArg Subtype.val (hb σ)
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) b.val).mpr hfix
  have hint : IsIntegral A q := by
    apply (isIntegral_algebraMap_iff (R := A) (algebraMap ℚ Kbar).injective).mp
    rw [hq]
    exact b.property
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  exact ⟨a, Subtype.ext ((congrArg (algebraMap ℚ Kbar) ha).trans hq)⟩

private lemma continuous_action (A : Subalgebra ℤ ℚ)
    [TopologicalSpace (integralClosure A Kbar)] [DiscreteTopology (integralClosure A Kbar)] :
    ContinuousSMul (Kbar ≃ₐ[ℚ] Kbar) (integralClosure A Kbar) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro b
  have eq : (MulAction.stabilizer (Kbar ≃ₐ[ℚ] Kbar) b : Set (Kbar ≃ₐ[ℚ] Kbar)) =
      (MulAction.stabilizer (Kbar ≃ₐ[ℚ] Kbar) b.val : Set (Kbar ≃ₐ[ℚ] Kbar)) := by
    ext σ
    change σ • b = b ↔ σ b.val = b.val
    exact Subtype.ext_iff
  rw [eq]
  exact stabilizer_isOpen_of_isIntegral (K := ℚ) b.val

private lemma inverse_five (A : Subalgebra ℤ ℚ) [IsLocalization.Away (5 : ℤ) A] :
    (5 : Kbar)⁻¹ ∈ integralClosure A Kbar := by
  let a : A := IsLocalization.Away.invSelf (5 : ℤ)
  have ha : (5 : A) * a = 1 := by
    simpa only [map_ofNat] using IsLocalization.Away.mul_invSelf (S := A) (5 : ℤ)
  have h : (5 : Kbar) * algebraMap A Kbar a = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using congrArg (algebraMap A Kbar) ha
  rw [inv_eq_of_mul_eq_one_right h]
  exact (integralClosure A Kbar).algebraMap_mem a

set_option maxHeartbeats 1000000 in
theorem exists_frobenius_lift (p : ℕ) [Fact p.Prime] (hp : p ≠ 5) :
    let K := AlgebraicClosure ℚ
    let L := AlgebraicClosure (ZMod p)
    ∃ (R : Subring K) (φ : R →+* L) (σ : K ≃ₐ[ℚ] K),
      (5 : K)⁻¹ ∈ R ∧ (∀ x : K, IsIntegral R x → x ∈ R) ∧
      ∀ x y : R, σ x.val = y.val → φ y = φ x ^ p := by
  have nd := powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (5 : ℤ) ≠ 0)
  let A := Localization.subalgebra ℚ (Submonoid.powers (5 : ℤ)) nd
  haveI : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A (Submonoid.powers (5 : ℤ)) nd
  have hu : IsUnit (Int.castRingHom (ZMod p) (5 : ℤ)) := by
    simpa [isUnit_iff_ne_zero] using
      CharP.cast_ne_zero_of_ne_of_prime (ZMod p) (by decide : Nat.Prime 5) hp
  let f : A →+* ZMod p := IsLocalization.Away.lift (5 : ℤ) (g := Int.castRingHom (ZMod p)) hu
  let B := integralClosure A Kbar
  haveI : FaithfulSMul A B := FaithfulSMul.tower_bot A B Kbar
  haveI : Algebra.IsInvariant A B (Kbar ≃ₐ[ℚ] Kbar) := invariants A
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul (Kbar ≃ₐ[ℚ] Kbar) B := continuous_action A
  haveI : SMulCommClass (Kbar ≃ₐ[ℚ] Kbar) A B :=
    ⟨fun g a b => Subtype.ext (smul_comm g a (b : Kbar))⟩
  obtain ⟨φ, σ, hσ⟩ := residue_lift A B (Kbar ≃ₐ[ℚ] Kbar) p f
  refine ⟨B.toSubring, φ, σ, inverse_five A, ?_, ?_⟩
  · intro x hx
    exact Subring.isIntegrallyClosedIn_iff.mp
      (inferInstance : IsIntegrallyClosedIn B.toSubring Kbar) hx
  · change ∀ x y : B, σ x.val = y.val → φ y = φ x ^ p
    intro x y h
    have he : σ • x = y := Subtype.ext h
    rw [← he, hσ]

end FrobeniusTrace

namespace GoodReductionFive

open Polynomial WeierstrassCurve
open scoped Classical

noncomputable section

section Doubling

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K)

private def tangent (x : K) := 6 * x ^ 2 + E.b₂ * x + E.b₄

private lemma relation (x : K) :
    4 * E.Ψ₃.eval x = (12 * x + E.b₂) * E.Ψ₂Sq.eval x - tangent E x ^ 2 := by
  simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination E.b_relation

variable [DecidableEq K]

private lemma double_x {x y : K} (h : E.toAffine.Nonsingular x y)
    (hn : Affine.Point.some x y h + Affine.Point.some x y h ≠ 0) :
    E.Ψ₂Sq.eval x ≠ 0 ∧
    ∃ (z : K) (hz : E.toAffine.Nonsingular (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) z),
      Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some _ z hz := by
  have hy : y ≠ E.toAffine.negY x y := fun he =>
    hn (Affine.Point.add_self_of_Y_eq (h₁ := h) he)
  have hg : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hd : E.Ψ₂Sq.eval x = (y - E.toAffine.negY x y) ^ 2 := by
    have he := (Affine.equation_iff ..).mp h.1
    simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, b₂, b₄, b₆, Affine.negY]
    linear_combination -4 * he
  refine ⟨by rw [hd]; exact pow_ne_zero 2 hg, ?_⟩
  have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy, hd]
    have hr := relation E x
    rw [hd] at hr
    simp only [tangent, b₂, b₄, Affine.negY] at hr
    field_simp
    unfold Affine.negY
    linear_combination (1 / 4 : K) * hr
  rw [← hx]
  exact ⟨_, _, Affine.Point.add_self_of_Y_ne (h₁ := h) hy⟩

private lemma clear_shift {u d r l : K} (hu : u ≠ 0) (hr : u = -(r * d))
    (hs : u + 2 * d * r + l * r ^ 2 - r ^ 4 = 0) :
    d ^ 4 - l * u * d ^ 2 + u ^ 3 = 0 := by
  apply mul_left_cancel₀ hu
  subst u
  linear_combination -d ^ 4 * hs

-- For an affine point killed by five, x(2P) differs from x(P),
-- whereas x(4P) = x(P). Clear the two duplication denominators.
private lemma period_zero {x y : K} (h : E.toAffine.Nonsingular x y)
    (ht : (5 : ℕ) • Affine.Point.some x y h = 0) :
    E.Ψ₂Sq.eval x ^ 4 - tangent E x * E.Ψ₃.eval x * E.Ψ₂Sq.eval x ^ 2 +
      E.Ψ₃.eval x ^ 3 = 0 := by
  let P := Affine.Point.some x y h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero h
  have hfour : P + P + (P + P) = -P := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (5 : ℕ) • P := by abel
      _ = 0 := ht
  have hn4 : P + P + (P + P) ≠ 0 := by rw [hfour]; exact neg_ne_zero.mpr hp
  have hn2 : P + P ≠ 0 := by
    intro he
    exact hn4 (by rw [he, add_zero])
  obtain ⟨hd, z, hz, htwo⟩ := double_x E h hn2
  have hu : E.Ψ₃.eval x ≠ 0 := by
    intro he
    have hx : x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x = x := by rw [he, zero_div, sub_zero]
    rcases (Affine.Point.X_eq_iff (h₁ := hz) (h₂ := h)).mp hx with hpos | hneg
    · have hh : P + P = P := htwo.trans hpos
      exact hp (add_left_cancel (hh.trans (add_zero P).symm))
    · have hh : P + P + (P + P) = P + P := hfour.trans (htwo.trans hneg).symm
      exact hn2 (add_left_cancel (hh.trans (add_zero (P + P)).symm))
  have hn : Affine.Point.some _ z hz + Affine.Point.some _ z hz ≠ 0 := by
    rw [← htwo]
    exact hn4
  obtain ⟨hd', w, hw, htwice⟩ := double_x E hz hn
  let r := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have he : x + r - E.Ψ₃.eval (x + r) / E.Ψ₂Sq.eval (x + r) = x := by
    have hx := (Affine.Point.X_eq_iff (h₁ := hw) (h₂ := h)).mpr (Or.inr (by
      rw [← htwice, ← htwo]
      exact hfour))
    simpa only [r, sub_eq_add_neg] using hx
  have hr : E.Ψ₃.eval x = -(r * E.Ψ₂Sq.eval x) := by
    unfold r
    rw [neg_mul, div_mul_cancel₀ _ hd, neg_neg]
  have hd2 : E.Ψ₂Sq.eval (x + r) ≠ 0 := by simpa only [r, sub_eq_add_neg] using hd'
  have hh : E.Ψ₃.eval (x + r) = r * E.Ψ₂Sq.eval (x + r) := by
    apply (div_eq_iff hd2).mp
    linear_combination -he
  apply clear_shift hu hr
  have hshift : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  rw [← hshift, hh, sub_self]

end Doubling

private def period (W : WeierstrassCurve ℤ) : ℤ[X] :=
  W.Ψ₂Sq ^ 4 - (6 * X ^ 2 + C W.b₂ * X + C W.b₄) * W.Ψ₃ * W.Ψ₂Sq ^ 2 + W.Ψ₃ ^ 3

private lemma period_leading (W : WeierstrassCurve ℤ) : (period W).leadingCoeff = -5 := by
  have hd : (period W).natDegree = 12 := by
    unfold period
    rw [Ψ₂Sq, Ψ₃]
    compute_degree!
  rw [leadingCoeff, hd]
  unfold period
  rw [Ψ₂Sq, Ψ₃]
  compute_degree!

-- Normalisation of the integral polynomial first gives integrality of -5x.
private lemma integral_x {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve ℤ) {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y)
    (ht : (5 : ℕ) • Affine.Point.some x y h = 0) : _root_.IsIntegral ℤ (-(5 : K) * x) := by
  have he : aeval x (period W) = 0 := by
    rw [← eval_map_algebraMap]
    simp only [period, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    simpa only [tangent, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_Ψ₂Sq, map_Ψ₃]
      using period_zero (W.baseChange K) h ht
  have hi := isIntegral_leadingCoeff_smul (period W) x he
  rw [period_leading, zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat] at hi
  exact hi

private lemma integral_y {K : Type} [Field K] (R : Subring K) (W : WeierstrassCurve ℤ)
    {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) (hx : x ∈ R) :
    _root_.IsIntegral R y := by
  let z : R := ⟨x, hx⟩
  let a : R := (W.a₁ : R) * z + W.a₃
  let b : R := z ^ 3 + (W.a₂ : R) * z ^ 2 + (W.a₄ : R) * z + W.a₆
  refine ⟨X ^ 2 + C a * X - C b, by monicity!, ?_⟩
  change aeval y (X ^ 2 + C a * X - C b) = 0
  simp only [a, b, map_sub, map_add, map_mul, map_pow, map_intCast, aeval_X, aeval_C]
  change y ^ 2 + ((W.a₁ : K) * x + W.a₃) * y -
      (x ^ 3 + (W.a₂ : K) * x ^ 2 + (W.a₄ : K) * x + W.a₆) = 0
  rw [add_mul, ← add_assoc, sub_eq_zero]
  exact (Affine.equation_iff ..).mp h.1

theorem integral_coords (R : Subring (AlgebraicClosure ℚ))
    (h5 : (5 : AlgebraicClosure ℚ)⁻¹ ∈ R)
    (hInt : ∀ x : AlgebraicClosure ℚ, _root_.IsIntegral R x → x ∈ R)
    (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) {x y : AlgebraicClosure ℚ}
    (h : (W.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y)
    (ht : (5 : ℕ) • Affine.Point.some x y h = 0) : x ∈ R ∧ y ∈ R := by
  have hx : x ∈ R := by
    have hn := hInt _ (integral_x W h ht).tower_top
    have hm := R.mul_mem (R.neg_mem h5) hn
    rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ (by norm_num), one_mul] at hm
    exact hm
  exact ⟨hx, hInt y (integral_y R W h hx)⟩

end
end GoodReductionFive

/-!
# Reduction of integral subgroups on a smooth Weierstrass cubic

The abscissa of the sum gives a monic quadratic for the slope. Two
polynomial identities for this integral slope survive arbitrary reduction.
At coincident abscissae the first identity identifies the ordinates and
the second gives the tangent, since the reduced point is smooth.
-/

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_some (hd : (W.map φ).Δ ≠ 0) (x y : R)
    (a : (W.map R.subtype).Nonsingular x y) :
    (W.map φ).Nonsingular (φ x) (φ y) := by
  have he : W.Equation x y := (W.map_equation R.subtype_injective x y).mp a.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (he.map φ)

private lemma red_of_values {x y : K} {z w : L}
    {a : (W.map R.subtype).Nonsingular x y} {b : (W.map φ).Nonsingular z w}
    (r s : R) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    Red W φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r,s,a,b,rfl,rfl⟩

set_option maxHeartbeats 380000 in
private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  apply red_of_values (W.addX x z r) (W.addY x z y r)
  · exact Affine.map_addX (W' := W) R.subtype x z r
  · exact Affine.map_addY (W' := W) R.subtype x y z r
  · rw [he, Affine.map_addX]
  · rw [he, Affine.map_addY]

private theorem lift_points (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R) (hd : (W.map φ).Δ ≠ 0)
    (T : AddSubgroup (W.map R.subtype).Point)
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      Affine.Point.some _ _ a ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ (W.map φ).Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        P.val = Affine.Point.some _ _ a →
          ∃ b : (W.map φ).Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ b := by
  have hred (P : T) : ∃ Q, Red W φ P.val Q := by
    cases he : P.val with
    | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    | some x y a =>
      obtain ⟨hx,hy⟩ := hc x y a (he ▸ P.property)
      have b := red_some hd ⟨x,hx⟩ ⟨y,hy⟩ a
      exact ⟨Affine.Point.some _ _ b, Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩,a,b,rfl,rfl⟩⟩
  choose f hf using hred
  let r : T →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨rfl,rfl⟩)
      map_add' := by
        intro P Q
        apply red_unique (hf (P + Q))
        apply red_add hi (hf P) (hf Q)
        intro x y a he
        exact (hc x y a (he ▸ T.add_mem P.property Q.property)).1 }
  refine ⟨r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro P e
    rcases hf P with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext h
    · change f P = 0 at e
      rw [h] at e
      cases e
  · intro P x y a he
    have b := red_some hd x y a
    exact ⟨b, red_unique (hf P) (Or.inr ⟨x,y,a,b,he,rfl⟩)⟩

end IntegralSubgroup

open WeierstrassCurve

private theorem reduceIntegral :
  ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (R : Subring K) (φ : R →+* L), (∀ x : K, _root_.IsIntegral R x → x ∈ R) →
    ∀ (W : WeierstrassCurve ℤ) (V : WeierstrassCurve L), V = W.baseChange L → V.Δ ≠ 0 →
    ∀ T : AddSubgroup (W.baseChange K).toAffine.Point,
      (∀ x y : K, ∀ h : (W.baseChange K).toAffine.Nonsingular x y,
        Affine.Point.some x y h ∈ T → x ∈ R ∧ y ∈ R) →
      ∃ r : T →+ V.toAffine.Point, Function.Injective r ∧
        ∀ (P : T) (x y : R) (h : (W.baseChange K).toAffine.Nonsingular (x : K) (y : K)),
          P.val = Affine.Point.some _ _ h →
            ∃ h' : V.toAffine.Nonsingular (φ x) (φ y),
              r P = Affine.Point.some _ _ h' := by
  intro K L _ _ _ _ R φ hi W V he
  subst V
  have hK : (W.baseChange R).map R.subtype = W.baseChange K := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
  have hL : (W.baseChange R).map φ = W.baseChange L := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hK, ← hL]
  exact IntegralSubgroup.lift_points (W.baseChange R).toAffine φ hi

open scoped Classical

theorem omaChildProof1 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro p hp h5 K L
  obtain ⟨R, φ, σ, hu, hi, hf⟩ := FrobeniusTrace.exists_frobenius_lift p h5
  refine ⟨σ, ?_⟩
  intro W hgood T E
  have hΔ : W.Δ ≠ 0 := fun h => hgood (by rw [h]; exact dvd_zero _)
  have hV : E.baseChange L = W.baseChange L := by
    unfold E WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
  have hd : (E.baseChange L).Δ ≠ 0 := by
    have he : E.Δ ≠ 0 := by
      unfold E
      rw [map_Δ]
      exact fun h => hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h)
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr he
  have hc (x y : K) (h : (W.baseChange K).toAffine.Nonsingular x y)
      (hmem : Affine.Point.some _ _ h ∈ T) : x ∈ R ∧ y ∈ R :=
    GoodReductionFive.integral_coords R hu hi W hΔ h ((AddSubgroup.torsionBy.nsmul_iff (n := 5)).mp hmem)
  obtain ⟨r₀, hr, hr'⟩ := reduceIntegral K L R φ hi W (E.baseChange L) hV hd T hc
  let r : T →+ (E.baseChange L).toAffine.Point := r₀
  refine ⟨r, hr, ?_⟩
  intro P Q e
  cases eP : P.val with
  | zero =>
    have hP : P = 0 := Subtype.ext eP
    rw [hP] at e
    have hQ : Q = 0 := Subtype.ext (e.symm.trans (map_zero _))
    rw [hP, hQ, map_zero, map_zero]
  | some x y h =>
    obtain ⟨hx,hy⟩ := hc x y h (eP ▸ P.property)
    rw [eP, Affine.Point.map_some] at e
    have hxy := ((W.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h)
    obtain ⟨hx',hy'⟩ := hc (σ x) (σ y) hxy (e.symm ▸ Q.property)
    obtain ⟨a, ha⟩ := hr' P ⟨x,hx⟩ ⟨y,hy⟩ h eP
    obtain ⟨b, hb⟩ := hr' Q ⟨σ x,hx'⟩ ⟨σ y,hy'⟩ hxy e.symm
    erw [ha, hb, Affine.Point.map_some, Affine.Point.some.injEq]
    change (φ ⟨x,hx⟩) ^ Fintype.card (ZMod p) = _ ∧ (φ ⟨y,hy⟩) ^ Fintype.card (ZMod p) = _
    rw [ZMod.card]
    exact ⟨(hf _ _ rfl).symm, (hf _ _ rfl).symm⟩

end

section

-- Credit: @drdedge

/-!
# Recovering the Frobenius equation from two fibres

If all points were in the negative fibre, translating by any one of them
would exceed the bound on points sent to their negatives. Thus the positive
fibre is a translate of the fixed subgroup. Applying the endomorphism twice
to the combined sum gives twice the desired equation. The factor two is
invertible on points killed by five.
-/

namespace FrobeniusTrace

variable {G : Type*} [AddCommGroup G]

private lemma positive_fibre_card (F : G →+ G) (R : G) (p : ℕ) (A B : Finset G)
    (hA : ∀ Q, Q ∈ A ↔ F Q = Q + R)
    (hB : ∀ Q ∈ B, F Q = -(Q + R))
    (hcount : A.card + B.card = 2 * p + 2)
    (hbound : ∀ S : Finset G, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1) :
    A.card = Nat.card {Q : G // F Q = Q} := by
  have hne : A.Nonempty := by
    by_contra h
    have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hz, Finset.card_empty, zero_add] at hcount
    obtain ⟨Z, hZ⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have hle := hbound (B.map (Equiv.subRight Z).toEmbedding) (by
      intro T hT
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hT
      change F (Q - Z) = -(Q - Z)
      rw [map_sub, hB Q hQ, hB Z hZ]
      abel)
    rw [Finset.card_map] at hle
    omega
  obtain ⟨Z, hZ⟩ := hne
  have hz := (hA Z).mp hZ
  let e : ↥A ≃ {Q : G // F Q = Q} :=
    { toFun := fun Q => ⟨Q.val - Z, by
        rw [map_sub, (hA Q.val).mp Q.property, hz]
        abel⟩
      invFun := fun Q => ⟨Q.val + Z, (hA _).mpr (by
        rw [map_add, Q.property, hz, add_assoc])⟩
      left_inv := fun Q => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun Q => Subtype.ext (add_sub_cancel_right _ _) }
  exact (Nat.card_eq_finsetCard A).symm.trans (Nat.card_congr e)

private lemma twice_iterate (F : G →+ G) (R x y : G) (p N M : ℕ)
    (hR : (5 : ℕ) • R = 0)
    (hcount : N + M = 2 * p + 2)
    (hsum : x + y = -(R + R))
    (hx : F x = x + (N : ℤ) • R)
    (hy : F y = -(y + (M : ℤ) • R)) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  have hm : (M : ℤ) = 2 * (p : ℤ) + 2 - (N : ℤ) := by omega
  have h₂ := congrArg (fun z : G => F (F z)) hsum
  simp only [map_add, map_neg, map_zsmul, hx, hy, hm] at h₂
  let D := F (F R) + (p : ℤ) • R - ((p : ℤ) + 1 - (N : ℤ)) • F R
  have twice : D + D = 0 := by
    dsimp only [D]
    linear_combination (norm := module) h₂ - hsum
  have hFR : (5 : ℕ) • F R = 0 := by rw [← map_nsmul, hR, map_zero]
  have hFFR : (5 : ℕ) • F (F R) = 0 := by rw [← map_nsmul, hFR, map_zero]
  have five : (5 : ℕ) • D = 0 := by
    dsimp only [D]
    rw [nsmul_sub, nsmul_add, hFFR, smul_comm (5 : ℕ) (p : ℤ) R, hR,
      smul_comm (5 : ℕ) ((p : ℤ) + 1 - (N : ℤ)) (F R), hFR]
    simp
  rw [← natCast_zsmul R p, ← sub_eq_zero]
  change D = 0
  calc
    D = (5 : ℕ) • D - (D + D) - (D + D) := by abel
    _ = 0 := by rw [five, twice, sub_zero, sub_zero]

theorem equation_of_fibres (F : G →+ G) (R : G) (p N : ℕ) (A B : Finset G)
    (hR : (5 : ℕ) • R = 0)
    (hA : ∀ Q, Q ∈ A ↔ F Q = Q + R)
    (hB : ∀ Q ∈ B, F Q = -(Q + R))
    (hcount : A.card + B.card = 2 * p + 2)
    (hsum : (∑ Q ∈ A, Q) + (∑ Q ∈ B, Q) = -(R + R))
    (hbound : ∀ S : Finset G, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1)
    (hfixed : Nat.card {Q : G // F Q = Q} = N) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  have hN := (positive_fibre_card F R p A B hA hB hcount hbound).trans hfixed
  rw [hN] at hcount
  refine twice_iterate F R _ _ p N B.card hR hcount hsum ?_ ?_
  · calc
      F (∑ Q ∈ A, Q) = ∑ Q ∈ A, (Q + R) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun Q hQ => (hA Q).mp hQ
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, hN, natCast_zsmul]
  · calc
      F (∑ Q ∈ B, Q) = ∑ Q ∈ B, -(Q + R) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun Q hQ => hB Q hQ
      _ = _ := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, natCast_zsmul]

end FrobeniusTrace

/-!
Frobenius fixes a nonsingular affine point precisely when both coordinates
belong to the prime field. If it sends a point to its negative, only the
first coordinate needs to descend. Each such coordinate contributes at
most two points, and infinity contributes at most one.
-/

namespace FrobeniusTrace

open WeierstrassCurve
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p))

private lemma fixed_coordinate {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : FiniteField.frobeniusAlgHom (ZMod p) L x = x) :
    ∃ a : ZMod p, algebraMap (ZMod p) L a = x := by
  haveI : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  change x ^ Fintype.card (ZMod p) = x at hx
  rw [ZMod.card] at hx
  have h := (Subfield.mem_bot_iff_pow_eq_self L p).mpr hx
  rw [Subfield.bot_eq_of_zMod_algebra p] at h
  exact RingHom.mem_fieldRange.mp h

theorem fixed_card :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    Nat.card {Q : (E.baseChange L).toAffine.Point // F Q = Q} = Nat.card E.toAffine.Point := by
  let L := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  let F := Affine.Point.map (W' := E.toAffine) φ
  let lift := Affine.Point.baseChange (W' := E.toAffine) (ZMod p) L
  let e : E.toAffine.Point → {Q : (E.baseChange L).toAffine.Point // F Q = Q} :=
    fun P => ⟨lift P, Affine.Point.map_baseChange (W' := E.toAffine) φ P⟩
  dsimp only
  symm
  refine Nat.card_eq_of_bijective e ⟨?_, ?_⟩
  · intro P Q h
    apply Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId (ZMod p) L)
    exact congrArg Subtype.val h
  · rintro ⟨Q, hQ⟩
    cases Q with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y hxy =>
      change Affine.Point.map (W' := E.toAffine) φ (.some x y hxy) = .some x y hxy at hQ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
      obtain ⟨a, rfl⟩ := fixed_coordinate p hQ.1
      obtain ⟨b, rfl⟩ := fixed_coordinate p hQ.2
      have h : E.toAffine.Nonsingular a b :=
        (E.toAffine.map_nonsingular (algebraMap (ZMod p) L).injective a b).mp hxy
      exact ⟨.some a b h, Subtype.ext rfl⟩

private lemma x_fibre_le_two {L : Type*} [Field L] [DecidableEq L]
    {W : WeierstrassCurve.Affine L} (S : Finset W.Point) (v : Fin 2 → L) :
    (S.filter fun Q => Q.xRep = v).card ≤ 2 := by
  by_cases h : (S.filter fun Q => Q.xRep = v).Nonempty
  · obtain ⟨P, hP⟩ := h
    refine (Finset.card_le_card (t := {P, -P}) ?_).trans Finset.card_le_two
    intro Q hQ
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
      ((Finset.mem_filter.mp hQ).2.trans (Finset.mem_filter.mp hP).2.symm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

theorem negative_bound :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    ∀ S : Finset (E.baseChange L).toAffine.Point, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1 := by
  let L := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  change ∀ S : Finset (E.baseChange L).toAffine.Point,
    (∀ Q ∈ S, Affine.Point.map (W' := E.toAffine) φ Q = -Q) → S.card ≤ 2 * p + 1
  intro S hS
  let U : Finset (Fin 2 → L) :=
    Finset.univ.image (fun a : ZMod p => ![algebraMap (ZMod p) L a, 1])
  have hU : U.card ≤ p := by
    unfold U
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card])
  have hm : Set.MapsTo (fun Q : (E.baseChange L).toAffine.Point => Q.xRep) (S.erase 0) U := by
    intro Q hQ
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hQ
    have e := hS Q hmem
    cases Q with
    | zero => exact (hne rfl).elim
    | some x y hxy =>
      rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq] at e
      obtain ⟨a, ha⟩ := fixed_coordinate p e.1
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      change ![algebraMap (ZMod p) L a, 1] = ![x, 1]
      rw [ha]
  have hs : (S.erase 0).card ≤ U.card * 2 := by
    calc
      _ = ∑ v ∈ U, ((S.erase 0).filter fun Q => Q.xRep = v).card :=
        Finset.card_eq_sum_card_fiberwise hm
      _ ≤ ∑ _v ∈ U, 2 := Finset.sum_le_sum fun v _ => x_fibre_le_two (S.erase 0) v
      _ = _ := by simp
  have he := Finset.pred_card_le_card_erase (s := S) (a := 0)
  omega

end FrobeniusTrace

/-!
# Sums of intersections with a polynomial graph

The product of the point ideals over any submultiset of the intersections
is generated by its polynomial in X and by Y - f. At a multiple intersection
the partial derivative with respect to Y is nonzero by nonsingularity.
This gives the same product formula there, without assuming distinct roots.
The full product is principal, so its class and the sum of the points vanish.
-/

namespace FrobeniusTrace

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open Polynomial
open scoped nonZeroDivisors Polynomial.Bivariate

noncomputable section

private lemma pair_mul {A : Type*} [CommRing A] (x v d k : A)
    (hd : x * v ∣ d * (d + k)) (hc : IsCoprime x v ∨ IsCoprime x k) :
    (Ideal.span {x, d} : Ideal A) * Ideal.span {v, d} = Ideal.span {x * v, d} := by
  let I : Ideal A := Ideal.span {x, d} * Ideal.span {v, d}
  let J : Ideal A := Ideal.span {x * v, d}
  have hx : x ∈ (Ideal.span {x, d} : Ideal A) := Ideal.subset_span (by simp)
  have hv : v ∈ (Ideal.span {v, d} : Ideal A) := Ideal.subset_span (by simp)
  have hdx : d ∈ (Ideal.span {x, d} : Ideal A) := Ideal.subset_span (by simp)
  have hdv : d ∈ (Ideal.span {v, d} : Ideal A) := Ideal.subset_span (by simp)
  have hxv : x * v ∈ I := Ideal.mul_mem_mul hx hv
  have hxd : x * d ∈ I := Ideal.mul_mem_mul hx hdv
  have hvd : v * d ∈ I := by rw [mul_comm]; exact Ideal.mul_mem_mul hdx hv
  have hdd : d * d ∈ I := Ideal.mul_mem_mul hdx hdv
  have hkd : k * d ∈ I := by
    obtain ⟨t, ht⟩ := hd
    have hsub := I.sub_mem (I.mul_mem_right t hxv) hdd
    rwa [← ht, mul_add, add_sub_cancel_left, mul_comm d k] at hsub
  have hbez : ∀ a, IsCoprime x a → a * d ∈ I → d ∈ I := by
    rintro a ⟨b, c, hbc⟩ ha
    have h := I.add_mem (I.mul_mem_left b hxd) (I.mul_mem_left c ha)
    rwa [← mul_assoc, ← mul_assoc, ← add_mul, hbc, one_mul] at h
  have hdi : d ∈ I := hc.elim (fun h => hbez v h hvd) (fun h => hbez k h hkd)
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    have h0 : x * v ∈ J := Ideal.subset_span (by simp)
    have h1 : d ∈ J := Ideal.subset_span (by simp)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h0
    · exact J.mul_mem_left x h1
    · exact J.mul_mem_right v h1
    · exact J.mul_mem_left d h1
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxv
    · exact hdi

variable {K : Type*} [Field K]

private abbrev embedX (W : Affine K) : K[X] →+* W.CoordinateRing :=
  (CoordinateRing.mk W).comp Polynomial.C

private def graphY (W : Affine K) (f : K[X]) : K[X] :=
  2 * f + C W.a₁ * X + C W.a₃

private lemma graph_relation (W : Affine K) (f : K[X]) :
    embedX W (W.polynomial.eval f) = -(YClass W f * (YClass W f + embedX W (graphY W f))) := by
  change CoordinateRing.mk W (C (W.polynomial.eval f)) =
    -(CoordinateRing.mk W (Y - C f) *
      (CoordinateRing.mk W (Y - C f) + CoordinateRing.mk W (C (graphY W f))))
  rw [← _root_.map_add, ← _root_.map_mul, ← _root_.map_neg]
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨1, ?_⟩
  simp only [Affine.polynomial, graphY, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    C_pow, C_add, C_sub, C_mul, C_ofNat]
  ring

private lemma graph_ideal (W : Affine K) (f : K[X]) (x : K) :
    XYIdeal W x (C (f.eval x)) = XYIdeal W x f := by
  obtain ⟨q, hq⟩ : X - C x ∣ f - C (f.eval x) := X_sub_C_dvd_sub_C_eval
  have he : YClass W (C (f.eval x)) = YClass W f + XClass W x * embedX W q := by
    change CoordinateRing.mk W (Y - C (C (f.eval x))) = CoordinateRing.mk W (Y - C f) +
      CoordinateRing.mk W (C (X - C x)) * CoordinateRing.mk W (C q)
    rw [← _root_.map_mul (CoordinateRing.mk W), ← _root_.map_add (CoordinateRing.mk W)]
    apply congrArg (CoordinateRing.mk W)
    rw [← C_mul, ← hq, C_sub]
    ring
  unfold XYIdeal
  rw [he, Ideal.span_pair_add_left_mul]

private lemma graphY_ne_zero (W : Affine K) (f : K[X]) (x : K)
    (h : W.Nonsingular x (f.eval x)) (hd : (X - C x) ^ 2 ∣ W.polynomial.eval f) :
    (graphY W f).eval x ≠ 0 := by
  obtain ⟨q, hq⟩ := hd
  have hz : (derivative (W.polynomial.eval f)).eval x = 0 := by
    rw [hq, derivative_mul, derivative_sq]
    simp
  intro hk
  simp only [graphY, eval_add, eval_mul, eval_X, eval_C, eval_ofNat] at hk
  apply ((Affine.nonsingular_iff' ..).mp h).2.resolve_right (fun hne => hne hk)
  simp only [Affine.polynomial, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_mul,
    derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_X,
    Nat.reduceSub, Nat.cast_ofNat, eval_ofNat, eval_zero, eval_one, pow_one, mul_one] at hz
  linear_combination hz - (derivative f).eval x * hk

private lemma graph_mul (W : Affine K) (f v : K[X]) (x : K)
    (h : W.Nonsingular x (f.eval x)) (hd : (X - C x) * v ∣ W.polynomial.eval f) :
    XYIdeal W x (C (f.eval x)) * Ideal.span {embedX W v, YClass W f} =
      Ideal.span {embedX W ((X - C x) * v), YClass W f} := by
  have hd' := _root_.map_dvd (embedX W) hd
  rw [_root_.map_mul, graph_relation, dvd_neg] at hd'
  rw [graph_ideal, _root_.map_mul (embedX W)]
  apply pair_mul (embedX W (X - C x)) (embedX W v) (YClass W f) (embedX W (graphY W f)) hd'
  have cop {z : K[X]} (hz : z.eval x ≠ 0) : IsCoprime (X - C x) z :=
    (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun hdiv => hz (dvd_iff_isRoot.mp hdiv))
  by_cases hv : v.eval x = 0
  · have hv' : X - C x ∣ v := dvd_iff_isRoot.mpr hv
    have hsq : (X - C x) ^ 2 ∣ W.polynomial.eval f := by
      rw [pow_two]
      exact (mul_dvd_mul_left (X - C x) hv').trans hd
    exact Or.inr ((cop (graphY_ne_zero W f x h hsq)).map (embedX W))
  · exact Or.inl ((cop hv).map (embedX W))

variable [DecidableEq K]

private lemma graph_divisor (W : Affine K) (f : K[X]) (Q : K → W.Point) (S : Multiset K)
    (hd : (S.map fun x => X - C x).prod ∣ W.polynomial.eval f)
    (hQ : ∀ x ∈ S, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    ∃ J : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ,
      (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        (Ideal.span {embedX W ((S.map fun x => X - C x).prod), YClass W f} :
          Ideal W.CoordinateRing) ∧
      Point.toClass (W := W) (S.map Q).sum = ClassGroup.mk W.FunctionField J := by
  induction S using Multiset.induction_on
  · refine ⟨1, ?_, ?_⟩
    · simp only [Multiset.map_zero, Multiset.prod_zero, _root_.map_one, Units.val_one]
      rw [show Ideal.span ({1, YClass W f} : Set W.CoordinateRing) = ⊤ from
        (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp)), FractionalIdeal.coeIdeal_top]
    · simp only [Multiset.map_zero, Multiset.sum_zero, _root_.map_zero, _root_.map_one] <;> rfl
  · rename_i x S ih
    rw [Multiset.map_cons, Multiset.prod_cons] at hd
    obtain ⟨h, hx⟩ := hQ x (Multiset.mem_cons_self ..)
    obtain ⟨J, hJ, hc⟩ := ih (dvd_of_mul_left_dvd hd)
      (fun y hy => hQ y (Multiset.mem_cons.mpr (Or.inr hy)))
    refine ⟨XYIdeal' (W := W) h * J, ?_, ?_⟩
    · rw [Units.val_mul, XYIdeal'_eq, hJ, ← FractionalIdeal.coeIdeal_mul]
      apply FractionalIdeal.coeIdeal_inj.mpr
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact graph_mul W f _ x h hd
    · rw [Multiset.map_cons, Multiset.sum_cons, _root_.map_add, hx, Point.toClass_some, hc]
      exact (_root_.map_mul (ClassGroup.mk W.FunctionField) (XYIdeal' (W := W) h) J).symm

/-- A factored graph polynomial gives a vanishing point sum, counting multiplicities. -/
theorem graph_sum_zero (W : Affine K) (f : K[X]) (S : Multiset K) (Q : K → W.Point)
    (u : K) (hu : u ≠ 0)
    (hg : W.polynomial.eval f = C u * (S.map fun x => X - C x).prod)
    (hQ : ∀ x ∈ S, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    (S.map Q).sum = 0 := by
  let b := (S.map fun x => X - C x).prod
  have hd : b ∣ W.polynomial.eval f := ⟨C u, hg.trans (mul_comm _ _)⟩
  obtain ⟨J, hJ, hc⟩ := graph_divisor W f Q S hd hQ
  apply (Point.toClass_eq_zero (W := W) _).mp
  rw [hc]
  refine (ClassGroup.mk_eq_one_of_coe_ideal hJ).mpr
    ⟨YClass W f, YClass_ne_zero (W' := W) f, ?_⟩
  apply Ideal.span_pair_eq_span_right_iff_dvd.mpr
  have hb : b = C u⁻¹ * W.polynomial.eval f := by
    rw [hg, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul]
  change YClass W f ∣ embedX W b
  rw [hb, _root_.map_mul, graph_relation]
  exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right _ _)) _

/-- Remove a prescribed double intersection from a graph over an algebraically closed field. -/
theorem graph_sum_double [IsAlgClosed K] (W : Affine K) (f P : K[X]) (r : K) (Q : K → W.Point)
    (u : K) (hu : u ≠ 0) (hm : P.Monic)
    (hg : W.polynomial.eval f = C u * (X - C r) ^ 2 * P)
    (hr : ∃ h : W.Nonsingular r (f.eval r), Q r = Point.some r (f.eval r) h)
    (hQ : ∀ x ∈ P.roots, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    (P.roots.map Q).sum = -(2 • Q r) := by
  have hs := graph_sum_zero W f (r ::ₘ r ::ₘ P.roots) Q u hu (by
    rw [hg, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    ring) (by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hr
    · exact hr
    · exact hQ x hx)
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    ← add_assoc, ← two_nsmul, add_comm] at hs
  exact eq_neg_of_add_eq_zero_left hs

end

end FrobeniusTrace

/-!
# Intersecting the two Frobenius graphs

Fix R=(r,s) of order five. At Q=(x,y) the condition that Q+R have
abscissa x^p forces the slope m of RQ, including the tangent case.
Its denominator is the nonzero vertical derivative at R. A monic
polynomial of degree 2p+2 cuts out exactly the required abscissae.
The derivative on this locus is the product of vertical derivatives
at R and Q+R. In particular the roots are simple, even in characteristic
two or three.
-/

namespace FrobeniusTrace

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {K : Type} [Field K]
variable (W : Affine K) (p : ℕ) (r s : K)

private def dy : K := s - W.negY r s
private def dx : K := 3*r^2 + 2*W.a₂*r + W.a₄ - W.a₁*s
private def ell : K[X] := (X^p - C r)*(X-C r) - C (dx W r s)
private def curveY : K[X] :=
  C s - (X-C r) * ell W p r s * C (dy W r s)⁻¹
private def incid : K[X] :=
  ell W p r s ^ 2 - C (W.a₁ * dy W r s) * ell W p r s -
    C (dy W r s ^ 2) * (X^p + C W.a₂ + X + C r)

private lemma correct_degree (hp : 0 < p) : (incid W p r s).IsMonicOfDegree (2*p+2) := by
  have hm : (ell W p r s).IsMonicOfDegree (p+1) := by
    apply (((isMonicOfDegree_X_pow K p).sub (q := C r) (by simpa using hp)).mul
      (isMonicOfDegree_X_sub_one r)).sub
    simp
  have h₁ : (C (W.a₁ * dy W r s) * ell W p r s).natDegree ≤ p+1 :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add, hm.natDegree_eq])
  have h₂ : (C (dy W r s ^ 2) * (X^p + C W.a₂ + X + C r)).natDegree ≤ p := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_ <;> simp <;> omega
  unfold incid
  rw [show 2*p+2 = (p+1)*2 by omega]
  exact ((hm.pow 2).sub (by omega)).sub (by omega)

private def tangentSlope (x : K) : K :=
  (dx W r s + (r - x ^ p)*(x-r)) / dy W r s

private lemma curveY_value (x : K) :
    (curveY W p r s).eval x = s + (x-r) * tangentSlope W p r s x := by
  simp only [curveY, ell, tangentSlope, eval_C, eval_X, eval_sub, eval_mul, eval_pow, div_eq_mul_inv]
  ring

private lemma incid_value (hn : dy W r s ≠ 0) (x : K) :
    (incid W p r s).eval x =
      dy W r s ^ 2 * (W.addX r x (tangentSlope W p r s x) - x ^ p) := by
  simp only [incid, ell, tangentSlope, eval_C, eval_X, eval_sub, eval_mul, eval_add, eval_pow, addX]
  field_simp
  ring

private lemma moving_line (x m : K) (hR : W.Equation r s) :
    let y := s + (x-r)*m
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
      (x-r) * (dy W r s*m - dx W r s + (x-r)*(W.addX r x m - r)) := by
  intro y
  unfold y dy negY dx addX
  linear_combination (W.equation_iff' r s).mp hR

private lemma graph_factor [Infinite K] (hR : W.Equation r s) (hn : dy W r s ≠ 0) :
    W.polynomial.eval (curveY W p r s) = C ((dy W r s)⁻¹ ^ 2) * (X - C r) ^ 2 * incid W p r s := by
  apply Polynomial.funext
  intro x
  simp only [Affine.polynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    curveY_value, incid_value W p r s hn]
  rw [add_mul, ← add_assoc, moving_line W r s x _ hR]
  have he : dy W r s * tangentSlope W p r s x = dx W r s + (r-x^p)*(x-r) :=
    mul_div_cancel₀ _ hn
  rw [he]
  field_simp
  ring

private lemma on_graph [Infinite K] (hΔ : W.Δ ≠ 0) (hR : W.Equation r s)
    (hn : dy W r s ≠ 0) (x : K) (hx : x = r ∨ (incid W p r s).eval x = 0) :
    W.Nonsingular x ((curveY W p r s).eval x) := by
  rw [← W.equation_iff_nonsingular_of_Δ_ne_zero hΔ, W.equation_iff']
  have hg := congrArg (eval x) (graph_factor W p r s hR hn)
  simp only [Affine.polynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hg
  rw [add_mul, ← add_assoc] at hg
  rw [hg]
  rcases hx with rfl | hx <;> simp_all only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]

private lemma point_ne_self_neg {x y : K} {h : W.Nonsingular x y}
    (hn : Point.some x y h ≠ -(Point.some x y h)) : y ≠ W.negY x y := by
  intro e
  apply hn
  rw [Point.neg_some]
  rw [Point.some.injEq]
  exact ⟨rfl,e⟩

private lemma negative_ne (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (R Q : W.Point) (hR : R ≠ -R) (h : F Q = R + Q ∨ F Q = -(R + Q)) :
    R + Q ≠ -(R + Q) := by
  intro ha
  have hQ : Q = -Q := by
    apply hf
    rw [map_neg]
    rcases h with h|h
    · rw [h]; exact ha
    · rw [h, neg_neg]; exact ha.symm
  rw [neg_add, ← hQ] at ha
  exact hR (add_right_cancel ha)

private lemma slope_at (hn : dy W r s ≠ 0) (x : K) :
    let y := (curveY W p r s).eval x
    ¬(r = x ∧ s = W.negY x y) ∧ W.slope r x s y = tangentSlope W p r s x := by
  intro y
  have e : y = s + (x-r)*tangentSlope W p r s x := curveY_value W p r s x
  by_cases he : r = x
  · subst x
    have ey : y = s := by simpa only [sub_self, zero_mul, add_zero] using e
    rw [ey]
    have h : s ≠ W.negY r s := sub_ne_zero.mp hn
    refine ⟨fun a => h a.2, ?_⟩
    rw [slope_of_Y_ne rfl h]
    simp only [tangentSlope, sub_self, mul_zero, add_zero, dx, dy]
  · refine ⟨fun a => he a.1, ?_⟩
    rw [slope_of_X_ne he, e, div_eq_iff (sub_ne_zero.mpr he)]
    ring

private lemma derivative_at [CharP K p] (hn : dy W r s ≠ 0) (x : K)
    (hx : W.addX r x (tangentSlope W p r s x) = x ^ p) :
    (derivative (incid W p r s)).eval x = dy W r s *
      dy W (x^p) (W.addY r x s (tangentSlope W p r s x)) := by
  have ex : derivative (X ^ p : K[X]) = 0 := by
    rw [derivative_X_pow, CharP.cast_eq_zero K p, C_0, zero_mul]
  have el : derivative (ell W p r s) = X ^ p - C r := by
    simp only [ell, derivative_sub, derivative_mul, derivative_C, ex, derivative_X,
      sub_zero, zero_mul, mul_one, zero_add]
  simp only [incid, pow_two, derivative_sub, derivative_add, derivative_mul, derivative_C,
    ex, el, derivative_X, zero_add, add_zero, mul_one, zero_mul, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_C]
  rw [addY, negAddY, hx]
  have hl : eval x (ell W p r s) = -(dy W r s * tangentSlope W p r s x) := by
    rw [tangentSlope, mul_div_cancel₀ _ hn]
    simp only [ell, eval_C, eval_mul, eval_sub, eval_X, eval_pow]
    ring
  rw [hl]
  unfold dy negY
  ring

private lemma root_sign (F : W.Point →+ W.Point)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (hn : dy W r s ≠ 0)
    (x : K) (hx : (incid W p r s).eval x = 0)
    (hQ : W.Nonsingular x ((curveY W p r s).eval x)) :
    let Q := Point.some x _ hQ
    let R := Point.some r s hR
    F Q = R + Q ∨ F Q = -(R + Q) := by
  intro Q R
  rw [incid_value W p r s hn] at hx
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hn))
  obtain ⟨hxy, hs⟩ := slope_at W p r s hn x
  apply Point.eq_or_eq_neg_of_xRep_eq_xRep
  unfold Q R
  rw [hF, Point.add_some hxy, Point.xRep_some, hs, he]

private lemma distinct [CharP K p] [Infinite K] (hΔ : W.Δ ≠ 0) (F : W.Point →+ W.Point)
    (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (h : Point.some r s hR ≠ -(Point.some r s hR))
    (x : K) (hx : (incid W p r s).eval x = 0) :
    (derivative (incid W p r s)).eval x ≠ 0 := by
  have hn : dy W r s ≠ 0 := sub_ne_zero.mpr (point_ne_self_neg W h)
  have hQ := on_graph W p r s hΔ hR.1 hn x (Or.inr hx)
  have hrs := root_sign W p r s F hF hR hn x hx hQ
  have hneg := negative_ne W F hf (Point.some _ _ hR) (Point.some _ _ hQ) h hrs
  obtain ⟨hxy, hs⟩ := slope_at W p r s hn x
  rw [Point.add_some hxy] at hneg
  have hv := point_ne_self_neg W hneg
  rw [incid_value W p r s hn] at hx
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hn))
  rw [derivative_at W p r s hn x he]
  rw [hs, he] at hv
  exact mul_ne_zero hn (sub_ne_zero.mpr hv)

private lemma converse_slope (hn : dy W r s ≠ 0) {x y : K}
    (hR : W.Equation r s) (hQ : W.Equation x y) (hxy : ¬(r=x ∧ s=W.negY x y))
    (h : W.addX r x (W.slope r x s y) = x ^ p) :
    y = (curveY W p r s).eval x ∧ (incid W p r s).eval x = 0 := by
  let m := W.slope r x s y
  have e : y = s + (x-r) * m := by
    by_cases hr : r = x
    · have hh := Y_eq_of_Y_ne hR hQ hr (fun h => hxy ⟨hr,h⟩)
      rw [← hr, sub_self, zero_mul, add_zero]; exact hh.symm
    · have hm : m * (r-x) = s-y := (eq_div_iff (sub_ne_zero.mpr hr)).mp
        (slope_of_X_ne hr)
      linear_combination hm
  have em : m = tangentSlope W p r s x := by
    by_cases hr : r = x
    · subst x
      rw [show m = _ from slope_of_Y_ne rfl (fun e => hxy ⟨rfl,e⟩)]
      simp only [tangentSlope, dx, dy, sub_self, mul_zero, add_zero]
    · have he := (W.equation_iff' x y).mp hQ
      rw [e, moving_line W r s x m hR] at he
      have hl := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm hr))
      change W.addX r x m = _ at h
      rw [h] at hl
      apply (eq_div_iff hn).mpr
      linear_combination hl
  rw [curveY_value, incid_value W p r s hn, ← em, ← e]
  exact ⟨rfl, by rw [show W.addX r x m = _ from h, sub_self, mul_zero]⟩

private lemma positive_graph (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (hn : dy W r s ≠ 0)
    (Q : W.Point) (he : F Q = Point.some _ _ hR + Q) :
    ∃ x : K, (incid W p r s).eval x = 0 ∧
      ∃ hQ : W.Nonsingular x ((curveY W p r s).eval x), Point.some _ _ hQ = Q := by
  cases Q with
  | zero => rw [← Point.zero_def, map_zero, add_zero] at he; exact absurd he (by simp)
  | some x y hQ =>
    have hxy : ¬ (r=x ∧ s=W.negY x y) := by
      rintro ⟨rfl, hy⟩
      rw [Point.add_of_Y_eq rfl hy, ← map_zero F] at he
      have := hf he
      contradiction
    have hX : W.addX r x (W.slope r x s y) = x ^ p := by
      have h₀ := hF x y hQ
      rw [he, Point.add_some hxy, Point.xRep_some] at h₀
      exact congrFun h₀ 0
    obtain ⟨ey, ex⟩ := converse_slope W p r s hn hR.1 hQ.1 hxy hX
    subst y
    exact ⟨x, ex, hQ, rfl⟩

end
end FrobeniusTrace

namespace FrobeniusTrace

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private theorem trace_equation {K : Type} [Field K] [IsAlgClosed K]
    (W : Affine K) (p N : ℕ) [CharP K p] (hp : 0 < p) (hΔ : W.Δ ≠ 0)
    (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hfixed : Nat.card {Q : W.Point // F Q = Q} = N)
    (hbound : ∀ S : Finset W.Point, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2*p+1)
    (R : W.Point) (h5 : (5 : ℕ) • R = 0) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  cases R with
  | zero => simp [← Point.zero_def]
  | some r s hR =>
    let R := Point.some r s hR
    have hneg : R ≠ -R := by
      intro e
      have h2 : R + R = 0 := neg_eq_iff_add_eq_zero.mp e.symm
      have hz : R = 0 := calc
        R = (R+R)+(R+R)+R := by rw [h2, zero_add, zero_add]
        _ = (5 : ℕ) • R := by abel
        _ = 0 := h5
      contradiction
    have hn : dy W r s ≠ 0 := sub_ne_zero.mpr (point_ne_self_neg W hneg)
    let P := incid W p r s
    let f := curveY W p r s
    let Q : K → W.Point := fun x =>
      if h : W.Nonsingular x (f.eval x) then Point.some _ _ h else 0
    have hm := correct_degree W p r s hp
    have hmem (x : K) (hx : x ∈ P.roots) : P.eval x = 0 := (mem_roots hm.ne_zero).mp hx
    have qx (x : K) (h : W.Nonsingular x (f.eval x)) : Q x = Point.some _ _ h := dif_pos h
    have hx (x : K) (he : x ∈ P.roots) : W.Nonsingular x (f.eval x) :=
      on_graph W p r s hΔ hR.1 hn x (Or.inr (hmem x he))
    have hQr : Q r = R := by
      have h := on_graph W p r s hΔ hR.1 hn r (Or.inl rfl)
      rw [qx r h]
      rw [Point.some.injEq]
      exact ⟨rfl, by simp [f, curveY]⟩
    have hsep : P.Separable := by
      apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K P P.derivative).mpr
      intro x
      simp only [coe_aeval_eq_eval]
      by_cases hz : P.eval x = 0
      · exact Or.inr (distinct W p r s hΔ F hf hF hR hneg x hz)
      exact Or.inl hz
    have nd := nodup_roots hsep
    let U := P.roots.toFinset
    let S := U.image Q
    have inj : Set.InjOn Q U := by
      intro x ex y ey e
      rw [qx x (hx x (Multiset.mem_toFinset.mp ex)), qx y (hx y (Multiset.mem_toFinset.mp ey)),
        Point.some.injEq] at e
      exact e.1
    have card : S.card = 2*p+2 := by
      rw [Finset.card_image_of_injOn inj, Multiset.toFinset_card_of_nodup nd,
        IsAlgClosed.card_roots_eq_natDegree]
      exact hm.natDegree_eq
    have hsum : ∑ z ∈ S, z = -(R+R) := by
      have he := graph_sum_double W f P r Q ((dy W r s)⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hn)) hm.monic (graph_factor W p r s hR.1 hn)
        (by
          have h := on_graph W p r s hΔ hR.1 hn r (Or.inl rfl)
          exact ⟨h, qx _ h⟩) (fun x e => ⟨hx x e, qx x (hx x e)⟩)
      rw [hQr, two_nsmul] at he
      rw [Finset.sum_image inj]
      change (U.val.map Q).sum = _
      rw [show U.val = P.roots from (Multiset.toFinset_val P.roots).trans
        (Multiset.dedup_eq_self.mpr nd)]
      exact he
    have hs (z : W.Point) (hz : z ∈ S) : F z = R+z ∨ F z = -(R+z) := by
      obtain ⟨x, ex, rfl⟩ := Finset.mem_image.mp hz
      have he := Multiset.mem_toFinset.mp ex
      rw [qx x (hx x he)]
      exact root_sign W p r s F hF hR hn x (hmem x he) (hx x he)
    let test : W.Point → Prop := fun z => F z = z + R
    refine equation_of_fibres F R p N (S.filter test) (S.filter fun z => ¬ test z) h5
      ?_ ?_ ?_ ?_ hbound hfixed
    · intro z
      rw [Finset.mem_filter]
      refine ⟨fun he => he.2, fun he => ⟨?_, he⟩⟩
      rw [add_comm] at he
      obtain ⟨x, ex, hx', hQ⟩ := positive_graph W p r s F hf hF hR hn z he
      exact Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ex),
        (qx x hx').trans hQ⟩
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      change F z ≠ z + R at he
      rw [add_comm] at he ⊢
      exact (hs z hz).resolve_left he
    · rw [Finset.card_filter_add_card_filter_not]; exact card
    · rw [Finset.sum_filter_add_sum_filter_not]; exact hsum

end FrobeniusTrace

open WeierstrassCurve
open scoped Classical

theorem omaChildProof2 : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro p hp _ E hΔ L F R hR
  haveI : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  have hd : (E.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hΔ
  refine FrobeniusTrace.trace_equation (E.baseChange L).toAffine p (Nat.card E.toAffine.Point)
    hp.out.pos hd F (Affine.Point.map_injective (W' := E.toAffine) _) ?_
    (FrobeniusTrace.fixed_card p E) (FrobeniusTrace.negative_bound p E) R hR
  intro x y h
  change ![x ^ Fintype.card (ZMod p), (1 : L)] = _
  rw [ZMod.card]

end

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 :=
  OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.main _root_.omaChildProof0 _root_.omaChildProof1 _root_.omaChildProof2
