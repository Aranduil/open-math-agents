import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R1
import Mathlib

/-!
# Six bodies with five equal masses: the sixth body at the origin with mass 1/4

What is proved: H2 of the imported split. Bodies 0 to 4 have mass 1 and body 5 has mass 1/4.
Consider the normalised planar central configurations with body 5 at the origin, collinear
ones included. There is a finite set of configurations of six points such that each of these
central configurations is the image of a member under an invertible linear map of the plane.
The proof gives finitely many vectors of squared distances (`SixQuarter.centredFinite`), and
the maps found are isometries.

Scope. Only the mass μ = 1/4 is treated here; H1 of the split is the case μ ≠ 1/4.
Configurations with body 5 away from the origin are not covered. No number of
configurations is computed.

Shared text. Most of the comparison of sizes (the lemmas on `Near` and `Far`) repeats the
Lean text written for H1 of the same split, by the same author. The parts written for this
file are those on `Core`, `Special` and `speedLarge`, and the changes in `pairMass` and
`coreMass`, which now produce a core. The part for fixed distances to body 5 and for the finiteness of the
angular parameter (namespace `SixQuarterRadii`) is repeated from the solution submitted for step
R1.H2.R1.H2 and was written by GPT-6.3 Astra.

Credit. Following singular sequences of complex normalised configurations and comparing the
orders of growth of their terms is the method of A. Albouy and V. Kaloshin (Finiteness of
central configurations of five bodies in the plane, Annals of Mathematics, 2012); a valuation
takes the place of the sequences here. K.-M. Chang and K.-C. Chen apply that method to six
bodies by symbolic computation (arXiv 2303.02853), and Z. Chen and Z. Tong (arXiv 2610.23329)
confine infinite families for six positive masses to exceptional sets of masses. Neither paper
gives finiteness for the masses (1, 1, 1, 1, 1, 1/4): the first leaves 24 diagrams unsolved, and
the exceptional set of the second contains these masses. The separation lemma is
taken from the reduction R1.H3.R2 of this problem, and the finiteness of the angular parameter
was also proved in the solution of step R2.H2.R1.H1 of this problem. No priority is claimed.

Outline. The angular parameter L takes finitely many values, so it may be fixed. If the
distances to the origin take finitely many values, `SixQuarterRadii.PA.centredAtSpeed` applies.
Otherwise a valuation on an ultrapower of the complex numbers, trivial on the constants, gives
one squared distance to the origin a pole. As for μ ≠ 1/4, comparing sizes excludes every
pattern except a core: two unit masses nearly opposite about body 5, with small product of
coordinates (`Core`). For the three outer bodies a second comparison leaves one pattern
(`Core.Star`), in which four inverse distances have leading terms whose cubes are L/2, L, L
and 4L. Up to small terms the first three plus a quarter of the fourth add up to L
(`Core.energy`). Taking absolute values in the complex numbers gives L < 7, but real
configurations have L ≥ 7 (`speedLarge`).
-/

namespace SixQuarterRadii
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter
noncomputable section

def AtSpeed (μ L : ℝ) (q : Fin 6 → Vec2) : Prop :=
  ∀ i : Fin 6, ∑ j : Fin 6, (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -L • q i

def axis (u : ℂ) : Vec2 →ₗ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + u * (x 1 : ℂ)
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Complex.real_smul]; ring

lemma axes (x : Vec2) : axis Complex.I x * axis (-Complex.I) x = (↑(‖x‖ ^ 2) : ℂ) := by
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  rw [hn, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  change ((x 0 : ℂ) + Complex.I * x 1) * ((x 0 : ℂ) + -Complex.I * x 1) = _
  linear_combination -(x 1 : ℂ) ^ 2 * Complex.I_sq

def spoke (q : Fin 6 → Vec2) (i : Fin 5) := q i.castSucc - q 5

lemma outer {μ L : ℝ} {q : Fin 6 → Vec2} (h : AtSpeed μ L q)
    (u : ℂ) (i : Fin 5) :
    ∑ j : Fin 5, (↑(‖q j.castSucc - q i.castSucc‖⁻¹) : ℂ) ^ 3 *
      (axis u (spoke q j) - axis u (spoke q i)) =
      (↑(μ * (‖spoke q i‖⁻¹) ^ 3 - L) : ℂ) * axis u (spoke q i) +
        (-↑L) * axis u (q 5) := by
  have g := congrArg (axis u) (h i.castSucc)
  have hm (j : Fin 5) : mass μ j.castSucc = 1 := if_pos j.isLt
  have hl : mass μ 5 = μ := by simp [mass]
  have last : Fin.last 5 = 5 := rfl
  rw [map_sum, Fin.sum_univ_castSucc] at g
  simp only [hm, hl, last, map_smul, Complex.real_smul, div_eq_mul_inv,
    one_mul, ← inv_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, map_sub] at g
  rw [norm_sub_rev (q 5) (q i.castSucc)] at g
  simp only [spoke, map_sub, sub_sub_sub_cancel_right, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination g

-- Valuation separation from the reduction R1.H3.R2 of this problem.
lemma separate {f : ℕ → ℂ} (hf : Function.Injective f) :
    ∃ V : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) ℂ),
      (∀ z : ℂ, Germ.const z ∈ V) ∧
      (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) f) ∉ V := by
  let U := (hyperfilter ℕ : Filter ℕ)
  let K := Germ U ℂ
  let x : K := Germ.coeRingHom U f
  have hx (z : ℂ) : x ≠ Germ.const z := by
    intro h
    have eq : ∀ᶠ n in U, f n = z := (Germ.coe_eq (f := f) (g := fun _ => z)).mp h
    have ne : ∀ᶠ n in U, f n ≠ z := by
      apply Eventually.filter_mono hyperfilter_le_cofinite
      rw [eventually_cofinite]
      simp only [ne_eq, not_not]
      exact (Set.finite_singleton z).preimage hf.injOn
    obtain ⟨_, he, hn⟩ := (eq.and ne).exists
    exact hn he
  let : Algebra ℂ K := ((Germ.coeRingHom U).comp (Pi.constRingHom ℕ ℂ)).toAlgebra
  let A := integralClosure ℂ K
  have out : x ∉ A.toSubring := by
    intro h
    obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ℂ) (K := A)).2 ⟨x,h⟩
    exact hx z (congrArg (fun a : A => (a : K)) hz.symm)
  have : IsIntegrallyClosedIn A.toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn A K)
  obtain ⟨V,hv,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn out
  exact ⟨V, fun z => hv (A.algebraMap_mem z), hn⟩


abbrev ExtC := Germ (hyperfilter ℕ : Filter ℕ) ℂ

def liftC : (ℕ → ℂ) →+* ExtC := Germ.coeRingHom _
def scal : ℂ →+* ExtC := liftC.comp (Pi.constRingHom ℕ ℂ)

def Z (q : ℕ → Fin 6 → Vec2) (u : ℂ) (i : Fin 5) : ℕ → ℂ :=
  fun n => axis u (spoke (q n) i)

def B (q : ℕ → Fin 6 → Vec2) (u : ℂ) : ℕ → ℂ :=
  fun n => axis u (q n 5)

def T (q : ℕ → Fin 6 → Vec2) (i j : Fin 5) : ℕ → ℂ :=
  fun n => ↑(‖q n j.castSucc - q n i.castSucc‖⁻¹)

lemma prodAxes (p : Fin 6 → Vec2) (i j : Fin 5) :
    (axis Complex.I (spoke p j) - axis Complex.I (spoke p i)) *
    (axis (-Complex.I) (spoke p j) - axis (-Complex.I) (spoke p i)) =
      (↑(‖p j.castSucc - p i.castSucc‖ ^ 2) : ℂ) := by
  rw [← map_sub, ← map_sub, axes, spoke, spoke, sub_sub_sub_cancel_right]

lemma normLift (q : ℕ → Fin 6 → Vec2) (hq : ∀ n, Function.Injective (q n))
    (i j : Fin 5) (hne : i ≠ j) :
    liftC (T q i j) ^ 2 * ((liftC (Z q Complex.I j) - liftC (Z q Complex.I i)) *
      (liftC (Z q (-Complex.I) j) - liftC (Z q (-Complex.I) i))) = 1 := by
  have h : T q i j ^ 2 * ((Z q Complex.I j - Z q Complex.I i) *
      (Z q (-Complex.I) j - Z q (-Complex.I) i)) = 1 := by
    funext n
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      ((hq n).ne (Fin.castSucc_injective _ |>.ne hne.symm)))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, T, Z, prodAxes]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hn), Complex.ofReal_one]
  simpa only [map_mul, map_sub, map_pow, map_one] using congrArg liftC h

lemma forceLift {μ L : ℝ} (q : ℕ → Fin 6 → Vec2) (hf : ∀ n, AtSpeed μ L (q n))
    (hr : ∀ n (i : Fin 5), ‖spoke (q n) i‖ = ‖spoke (q 0) i‖)
    (u : ℂ) (i : Fin 5) :
    ∑ j : Fin 5, liftC (T q i j) ^ 3 * (liftC (Z q u j) - liftC (Z q u i)) =
      scal (↑(μ * (‖spoke (q 0) i‖⁻¹) ^ 3 - L)) * liftC (Z q u i) +
        scal (-↑L) * liftC (B q u) := by
  let c := Pi.constRingHom ℕ ℂ
  have e : ∑ j : Fin 5, T q i j ^ 3 * (Z q u j - Z q u i) =
      c (↑(μ * (‖spoke (q 0) i‖⁻¹) ^ 3 - L)) * Z q u i + c (-↑L) * B q u := by
    funext n
    have g := outer (hf n) u i
    rw [hr n] at g
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.add_apply, T, Z, B]
    exact g
  have eq := congrArg liftC e
  simp only [map_sum, map_mul, map_pow, map_sub, map_add] at eq
  exact eq

def starRadii (q : Fin 6 → Vec2) (i : Fin 6) : ℝ := ‖q i - q 5‖ ^ 2

-- This is the statement of step R2.H2.R1.H1; it is proved below as `speeds`.
def Speeds : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ S : Finset ℝ, ∀ q, IsCentralConfig μ q →
    ∃ t ∈ S, AtSpeed μ (t * (5 + μ)) q

end
end SixQuarterRadii



namespace SixQuarterRadii.PB
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open TrivSqZeroExt
noncomputable section

variable {F K : Type} [Field F] [Field K]

-- A first-order perturbation of the base ring extends to K if the
-- extension is formally smooth. Use the perturbation for the algebra
-- structure on the dual numbers, keeping the usual one on K.
lemma extendDual {R : Type} [CommRing R] [Algebra R K]
    [Algebra.FormallySmooth R K] (p : R →+* TrivSqZeroExt K K)
    (hp : ∀ a, (p a).fst = algebraMap R K a) :
    ∃ f : K →+* TrivSqZeroExt K K, (∀ z, (f z).fst = z) ∧
      ∀ a, f (algebraMap R K a) = p a := by
  let : Algebra R (TrivSqZeroExt K K) := p.toAlgebra
  let g : TrivSqZeroExt K K →ₐ[R] K :=
    { (fstHom K K K).toRingHom with commutes' := hp }
  have hs : Function.Surjective g := fun z => ⟨inl z, rfl⟩
  have hn : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq K K⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) g hs hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) g hs hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma smoothBasis [Algebra F K] [CharZero K] {ι : Type} {v : ι → K}
    (h : IsTranscendenceBasis F v) :
    Algebra.FormallySmooth (Algebra.adjoin F (Set.range v)) K := by
  let E := IntermediateField.adjoin F (Set.range v)
  have : Algebra.IsAlgebraic E K := h.isAlgebraic_field
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have : Algebra.FormallySmooth (Algebra.adjoin F (Set.range v)) E :=
    .of_isLocalization (nonZeroDivisors _)
  exact Algebra.FormallySmooth.comp _ E _

-- Give every basis element derivative one. We will only use the
-- derivative of the specified element.
lemma moveBasis [Algebra F K] [CharZero K] {ι : Type} {v : ι → K}
    (h : IsTranscendenceBasis F v) :
    ∃ f : K →+* TrivSqZeroExt K K, (∀ z, (f z).fst = z) ∧
      (∀ a : F, (f (algebraMap F K a)).snd = 0) ∧ ∀ i, (f (v i)).snd = 1 := by
  let R := Algebra.adjoin F (Set.range v)
  let w : ι → TrivSqZeroExt K K := fun i => (v i, 1)
  let p : R →ₐ[F] TrivSqZeroExt K K := (MvPolynomial.aeval w).comp h.1.repr
  have hp (a : R) : (p a).fst = algebraMap R K a := by
    change fstHom F K K (MvPolynomial.aeval w (h.1.repr a)) = _
    rw [MvPolynomial.comp_aeval_apply]
    exact h.1.aeval_repr a
  have : Algebra.FormallySmooth R K := smoothBasis h
  obtain ⟨f,hf,he⟩ := extendDual p.toRingHom hp
  refine ⟨f,hf,?_,?_⟩
  · intro a
    have e : f (algebraMap F K a) = p (algebraMap F R a) := he (algebraMap F R a)
    exact congrArg TrivSqZeroExt.snd (e.trans (p.commutes a))
  · intro i
    have e := he (h.1.aevalEquiv (MvPolynomial.X i))
    change f (MvPolynomial.aeval v (MvPolynomial.X i)) =
      MvPolynomial.aeval w (h.1.aevalEquiv.symm (h.1.aevalEquiv (MvPolynomial.X i))) at e
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at e
    exact congrArg TrivSqZeroExt.snd e

theorem vary [Algebra F K] [CharZero K] {x : K} (hx : Transcendental F x) :
    ∃ D : K →+ K, (∀ a b, D (a * b) = a * D b + b * D a) ∧
      (∀ c : F, D (algebraMap F K c) = 0) ∧ D x = 1 := by
  have hi : AlgebraicIndepOn F id {x} :=
    (algebraicIndependent_singleton_iff (R := F) (x := fun i : ({x} : Set K) => (i : K))
      ⟨x,rfl⟩).mpr hx
  obtain ⟨s,hs,h⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨f,hf,hc,hv⟩ := moveBasis h
  refine ⟨(sndHom K K).toAddMonoidHom.comp f.toAddMonoidHom, ?_, hc, hv ⟨x,hs rfl⟩⟩
  intro a b
  change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
  rw [map_mul, snd_mul, hf, hf]
  exact congrArg (a * (f b).snd + ·) (mul_comm (f a).snd b)

end

noncomputable section

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

-- Test the equations against arbitrary coordinate vectors (u,v).
-- Both orientations appear, so no division by two is needed.
lemma test (m x y : ι → K) (d : ι → ι → K) (L : K)
    (sym : ∀ i j, d i j = d j i)
    (fx : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (x j - x i) = -L * x i)
    (fy : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (y j - y i) = -L * y i)
    (u v : ι → K) :
    ∑ i, ∑ j, m i * m j * (d i j)⁻¹ ^ 3 *
      ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) =
      2 * L * ∑ i, m i * (x i * u i + y i * v i) := by
  let A := fun i j => -m i * (m j * (d i j)⁻¹ ^ 3 * (x j - x i) * u i +
    m j * (d i j)⁻¹ ^ 3 * (y j - y i) * v i)
  have row (i) : ∑ j, A i j = L * (m i * (x i * u i + y i * v i)) := by
    dsimp only [A]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      fx, fy]
    ring
  calc
    _ = ∑ i, ∑ j, (A i j + A j i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [A]
      rw [sym j i]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => A j i), ← two_mul]
      simp_rw [row]
      rw [← Finset.mul_sum, mul_assoc]

variable (D : K →+ K) (prod : ∀ a b, D (a * b) = a * D b + b * D a)

include prod in
lemma derivOne : D 1 = 0 := by
  have e := prod 1 1
  simp only [one_mul] at e
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [add_zero]; exact e.symm)

variable [CharZero K]

include prod in
lemma reciprocal (x y d : K) (hd : d ^ 2 = x ^ 2 + y ^ 2) :
    D d⁻¹ = -d⁻¹ ^ 3 * (x * D x + y * D y) := by
  by_cases h : d = 0
  · simp [h]
  have h1 := derivOne D prod
  have e := congrArg D hd
  simp only [sq, map_add, prod] at e
  have h2 : d * D d = x * D x + y * D y := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination e
  have h3 := prod d d⁻¹
  rw [mul_inv_cancel₀ h, h1] at h3
  apply mul_left_cancel₀ h
  rw [← h2, eq_neg_of_add_eq_zero_left h3.symm]
  field_simp

-- The derivative of the inertia vanishes, so the derivative of the
-- potential vanishes by the same test identity that gives the virial.
include prod in
theorem stationary (m x y : ι → K) (d : ι → ι → K) (L : K)
    (dm : ∀ i, D (m i) = 0)
    (inertia : ∑ i, m i * (x i ^ 2 + y i ^ 2) = 1)
    (sym : ∀ i j, d i j = d j i)
    (dist : ∀ i j, d i j ^ 2 = (x j - x i) ^ 2 + (y j - y i) ^ 2)
    (fx : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (x j - x i) = -L * x i)
    (fy : ∀ i, ∑ j, m j * (d i j)⁻¹ ^ 3 * (y j - y i) = -L * y i) :
    D L = 0 := by
  have weight (i) (a : K) : D (m i * a) = m i * D a := by rw [prod, dm, mul_zero, add_zero]
  have one := derivOne D prod
  have tangent : ∑ i, m i * (x i * D (x i) + y i * D (y i)) = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    rw [mul_zero, ← one, ← inertia, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weight, map_add, sq, sq, prod, prod]
    ring
  have virial : ∑ i, ∑ j, m i * m j * (d i j)⁻¹ = 2 * L := by
    have e := test m x y d L sym fx fy x y
    simp only [← sq, inertia, mul_one] at e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← dist]
    by_cases h : d i j = 0
    · simp [h]
    field_simp
  have e := test m x y d L sym fx fy (D ∘ x) (D ∘ y)
  simp only [Function.comp_apply, tangent, mul_zero] at e
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  rw [mul_zero, two_mul, ← map_add, ← two_mul, ← virial, ← neg_zero, ← e]
  simp only [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, weight, weight, reciprocal D prod _ _ _ (dist i j), map_sub, map_sub]
  ring

end

open Filter
noncomputable section
abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev K := Germ U ℝ
def liftR : (ℕ → ℝ) →+* K := Germ.coeRingHom U
def constantR : ℝ →+* K := liftR.comp (Pi.constRingHom ℕ ℝ)

-- In an injective sequence, any nonzero polynomial vanishes at
-- only finitely many terms. Its value at the germ cannot be zero.
theorem moveParameter {L : ℕ → ℝ} (hi : Function.Injective L) :
    ∃ D : K →+ K, (∀ a b, D (a * b) = a * D b + b * D a) ∧
      (∀ c, D (constantR c) = 0) ∧ D (liftR L) = 1 := by
  let : Algebra ℝ K := constantR.toAlgebra
  have : CharZero K := charZero_of_injective_ringHom constantR.injective
  let j : (ℕ → ℝ) →ₐ[ℝ] K := { liftR with commutes' := fun _ => rfl }
  have ht : Transcendental ℝ (j L) := by
    rintro ⟨p,hp,he⟩
    rw [Polynomial.aeval_algHom_apply] at he
    have hz : ∀ᶠ n in U, p.IsRoot (L n) := by
      have e : ∀ᶠ n in U, Polynomial.aeval L p n = 0 :=
        (Germ.coe_eq (f := Polynomial.aeval L p) (g := fun _ => 0)).mp he
      exact e.mono fun n hn => by rw [Polynomial.aeval_fn_apply] at hn; exact hn
    have hn : ∀ᶠ n in U, ¬ p.IsRoot (L n) := by
      apply Eventually.filter_mono hyperfilter_le_cofinite
      rw [eventually_cofinite]
      simp only [not_not]
      exact (Polynomial.finite_setOfPred_isRoot hp).preimage hi.injOn
    exact (hz.and hn).exists.elim fun _ h => h.2 h.1
  exact vary ht

end
end SixQuarterRadii.PB

namespace SixQuarterRadii
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter
noncomputable section


namespace PB
lemma square (z : Vec2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]

lemma coordinate {μ L : ℝ} {q : Fin 6 → Vec2} (h : AtSpeed μ L q)
    (k : Fin 2) (i : Fin 6) :
    ∑ j, mass μ j * ‖q j - q i‖⁻¹ ^ 3 * (q j k - q i k) = -L * q i k := by
  have e := congrArg (EuclideanSpace.projₗ (𝕜 := ℝ) k) (h i)
  simp only [map_sum, map_smul, map_sub, smul_eq_mul, div_eq_mul_inv, ← inv_pow] at e
  exact e

lemma noSequence {μ : ℝ} {L : ℕ → ℝ} (hi : Function.Injective L)
    (q : ℕ → Fin 6 → Vec2) (hq : ∀ n, IsCentralConfig μ (q n))
    (hf : ∀ n, AtSpeed μ (L n) (q n)) : False := by
  have : CharZero K := charZero_of_injective_ringHom constantR.injective
  obtain ⟨D,prod,dc,dl⟩ := moveParameter hi
  let m := fun i => Pi.constRingHom ℕ ℝ (mass μ i)
  let x := fun (k : Fin 2) (i : Fin 6) (n : ℕ) => q n i k
  let d := fun (i j : Fin 6) (n : ℕ) => ‖q n j - q n i‖
  have inertia : ∑ i, m i * (x 0 i ^ 2 + x 1 i ^ 2) = 1 := by
    funext n
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.one_apply]
    have e := (hq n).2.2.1
    simp_rw [square] at e
    exact e
  have sym (i j) : d i j = d j i := funext fun _ => norm_sub_rev _ _
  have dist (i j) : d i j ^ 2 = (x 0 j - x 0 i) ^ 2 + (x 1 j - x 1 i) ^ 2 := by
    funext n
    exact square (q n j - q n i)
  have force (k : Fin 2) (i : Fin 6) :
      ∑ j, liftR (m j) * (liftR (d i j))⁻¹ ^ 3 *
        (liftR (x k j) - liftR (x k i)) = -liftR L * liftR (x k i) := by
    have e : ∑ j, m j * (d i j)⁻¹ ^ 3 * (x k j - x k i) = -L * x k i := by
      funext n
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply,
        Pi.sub_apply, Pi.neg_apply]
      exact coordinate (hf n) k i
    have g := congrArg liftR e
    simp only [map_sum, map_mul, map_pow, map_sub, map_neg] at g
    exact g
  have h := stationary D prod (fun i => liftR (m i)) (fun i => liftR (x 0 i))
    (fun i => liftR (x 1 i)) (fun i j => liftR (d i j)) (liftR L)
    (fun i => dc (mass μ i))
    (by simpa only [map_sum, map_mul, map_pow, map_add, map_one] using congrArg liftR inertia)
    (fun i j => congrArg liftR (sym i j))
    (fun i j => by simpa only [map_pow, map_add, map_sub] using congrArg liftR (dist i j))
    (force 0) (force 1)
  exact zero_ne_one (h.symm.trans dl)

lemma finiteParameters (μ : ℝ) :
    {L : ℝ | ∃ q, IsCentralConfig μ q ∧ AtSpeed μ L q}.Finite := by
  by_contra h
  let g := Set.Infinite.natEmbedding _ h
  choose q hq hf using fun n => (g n).property
  exact noSequence (L := fun n => (g n).val) (Subtype.val_injective.comp g.injective) q hq hf

end PB

theorem speeds : Speeds := by
  classical
  intro μ hμ
  let S := (PB.finiteParameters μ).image (fun L => L / (5 + μ))
  refine ⟨S.toFinset, ?_⟩
  intro q hq
  obtain ⟨ω,_,hω⟩ := hq.2.2.2
  have hf : AtSpeed μ (ω ^ 2) q := by
    intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hω]
    simp only [sub_self, smul_zero, add_zero]
  refine ⟨ω ^ 2 / (5 + μ), S.mem_toFinset.mpr ⟨ω ^ 2, ⟨q,hq,hf⟩, rfl⟩, ?_⟩
  rw [div_mul_cancel₀ _ (by positivity : 5 + μ ≠ 0)]
  exact hf

end
end SixQuarterRadii

namespace SixQuarterRadii
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
namespace PA

-- At fixed speed the two complex axes satisfy these equations over the
-- field of germs. The proof first treats an arbitrary valued field.
def weight (s : ℝ) : ℝ := (s⁻¹) ^ 3

structure System {K : Type} [Field K] (C : ℝ →+* K) (μ L : ℝ)
    (r : Fin 5 → ℝ) (t : Fin 5 → Fin 5 → K) (x y : Fin 5 → K) : Prop where
  pos : ∀ i, 0 < r i
  prod : ∀ i, x i * y i = C (r i ^ 2)
  symm : ∀ i j, t i j = t j i
  chord : ∀ i j, i ≠ j → t i j ^ 2 * ((x j - x i) * (y j - y i)) = 1
  sx : ∑ i, x i = 0
  sy : ∑ i, y i = 0
  wx : ∑ i, C (weight (r i)) * x i = 0
  wy : ∑ i, C (weight (r i)) * y i = 0
  fx : ∀ i, ∑ j, t i j ^ 3 * (x j - x i) = C (μ * weight (r i) - L) * x i
  fy : ∀ i, ∑ j, t i j ^ 3 * (y j - y i) = C (μ * weight (r i) - L) * y i

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {r : Fin 5 → ℝ} {t : Fin 5 → Fin 5 → K} {x y : Fin 5 → K}

def Trivial (v : Valuation K Γ) (C : ℝ →+* K) : Prop :=
  ∀ a : ℝ, a ≠ 0 → v (C a) = 1

lemma Trivial.le (h : Trivial v C) (a : ℝ) : v (C a) ≤ 1 := by
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
    exact zero_le
  exact (h a ha).le

lemma Trivial.small {g : Γ} (h : Trivial v C) (a : ℝ) {u : K} (hu : v u < g) :
    v (C a * u) < g := by
  rw [map_mul]
  exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (h.le a) zero_le).trans
    (one_mul _).le) hu

lemma Trivial.eq (h : Trivial v C) {a b : ℝ} (hab : v (C a - C b) < 1) : a = b := by
  rw [← map_sub] at hab
  exact sub_eq_zero.mp (Classical.byContradiction fun ne => hab.ne (h _ ne))

lemma sum5 {M : Type} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + (f 3 + f 4) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  simp only [add_assoc]

lemma System.flip (h : System C μ L r t x y) : System C μ L r t y x := by
  refine ⟨h.pos, fun i => (mul_comm _ _).trans (h.prod i), h.symm, ?_,
    h.sy, h.sx, h.wy, h.wx, h.fy, h.fx⟩
  intro i j hij
  rw [mul_comm (_ - _) (_ - _)]
  exact h.chord i j hij

lemma System.permute (h : System C μ L r t x y) (e : Equiv.Perm (Fin 5)) :
    System C μ L (r ∘ e) (fun i j => t (e i) (e j)) (x ∘ e) (y ∘ e) := by
  refine ⟨fun i => h.pos _, fun i => h.prod _, fun i j => h.symm _ _,
    fun i j hij => h.chord _ _ (e.injective.ne hij),
    (Equiv.sum_comp e x).trans h.sx, (Equiv.sum_comp e y).trans h.sy,
    (Equiv.sum_comp e (fun i => C (weight (r i)) * x i)).trans h.wx,
    (Equiv.sum_comp e (fun i => C (weight (r i)) * y i)).trans h.wy, ?_, ?_⟩
  · intro i
    exact (Equiv.sum_comp e (fun j => t (e i) j ^ 3 * (x j - x (e i)))).trans (h.fx _)
  · intro i
    exact (Equiv.sum_comp e (fun j => t (e i) j ^ 3 * (y j - y (e i)))).trans (h.fy _)

lemma System.unit (h : System C μ L r t x y) (hc : Trivial v C) (i) :
    v (x i) * v (y i) = 1 := by
  rw [← map_mul, h.prod, hc _ (pow_ne_zero _ (h.pos _).ne')]

lemma valPos {a b : Γ} (h : a * b = 1) : 0 < a := by
  refine lt_of_le_of_ne zero_le ?_
  intro e
  rw [← e, zero_mul] at h
  exact zero_ne_one h

lemma opposite {a b c d : Γ} (h : a * b = 1) (k : c * d = 1) (ha : a ≤ c) :
    d ≤ b := by
  apply le_of_mul_le_mul_left _ (valPos h)
  exact (mul_le_mul_of_nonneg_right ha zero_le).trans (k.le.trans h.ge)

lemma oppositeLt {a b c d : Γ} (h : a * b = 1) (k : c * d = 1) (ha : a < c) :
    d < b := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ a from zero_le)
  exact (mul_lt_mul_of_pos_right ha (valPos ((mul_comm _ _).trans k))).trans_eq
    (k.trans h.symm)

structure Split (v : Valuation K Γ) (x : Fin 5 → K) : Prop where
  lo : v (x 0) ≤ v (x 1)
  mid : v (x 1) ≤ v (x 2)
  gap : v (x 2) < v (x 3)
  hi : v (x 3) = v (x 4)

lemma splitOfSorted (v : Valuation K Γ) (x : Fin 5 → K)
    (hs : ∑ i, x i = 0) (hm : Monotone (v ∘ x)) (hg : v (x 2) < v (x 4)) :
    Split v x := by
  have h₀ : v (x 0) ≤ v (x 1) := hm (by decide : (0 : Fin 5) ≤ 1)
  have h₁ : v (x 1) ≤ v (x 2) := hm (by decide : (1 : Fin 5) ≤ 2)
  have e : v (x 3) = v (x 4) := by
    rw [sum5] at hs
    have h' : v (x 3 + x 4) < v (x 4) := by
      rw [eq_neg_of_add_eq_zero_right hs, v.map_neg]
      exact v.map_add_lt (v.map_add_lt ((h₀.trans h₁).trans_lt hg) (h₁.trans_lt hg)) hg
    by_contra! bad
    have lt : v (x 3) < v (x 4) :=
      lt_of_le_of_ne (hm (by decide : (3 : Fin 5) ≤ 4)) bad
    exact h'.ne (v.map_add_eq_of_lt_right lt)
  exact ⟨h₀,h₁,hg.trans_eq e.symm,e⟩

-- Sort the five valuations. If the median is already maximal, swap
-- axes and reverse the order. A pole rules out all five being equal.
lemma arrange (h : System C μ L r t x y) (hc : Trivial v C)
    (i j : Fin 5) (pole : 1 < v ((x j - x i) * (y j - y i))) :
    ∃ (e : Equiv.Perm (Fin 5)) (z w : Fin 5 → K),
      System C μ L (r ∘ e) (fun a b => t (e a) (e b)) z w ∧ Split v z := by
  let e := Tuple.sort (v ∘ x)
  have hm : Monotone (v ∘ (x ∘ e)) := Tuple.monotone_sort (v ∘ x)
  by_cases g : v (x (e 2)) < v (x (e 4))
  · exact ⟨e, _, _, h.permute e, splitOfSorted v _ (h.permute e).sx hm g⟩
  have gap : v (x (e 0)) < v (x (e 2)) := by
    by_contra! he
    have same (k) : v (x k) = v (x (e 0)) := by
      obtain ⟨l,rfl⟩ := e.surjective k
      exact le_antisymm ((show v (x (e l)) ≤ v (x (e 4)) from hm (by omega : l ≤ 4)).trans
        ((le_of_not_gt g).trans he)) (hm (by omega : (0 : Fin 5) ≤ l))
    apply pole.not_ge
    rw [map_mul, ← h.unit hc 0]
    exact mul_le_mul' (v.map_sub_le ((same j).trans (same 0).symm).le
      ((same i).trans (same 0).symm).le) (v.map_sub_le
      (opposite (h.unit hc 0) (h.unit hc j) ((same 0).trans (same j).symm).le)
      (opposite (h.unit hc 0) (h.unit hc i) ((same 0).trans (same i).symm).le))
  let d := Fin.revPerm.trans e
  have hy : Monotone (v ∘ (y ∘ d)) := by
    intro a b hab
    exact opposite (h.unit hc (d b)) (h.unit hc (d a)) (hm (Fin.rev_le_rev.mpr hab))
  exact ⟨d, _, _, h.flip.permute d, splitOfSorted v _ (h.flip.permute d).sx hy
    (oppositeLt (h.unit hc (e 0)) (h.unit hc (e 2)) gap)⟩

-- Strict version of the cross estimate, for both endpoints.
lemma across {u w U W t : K} (hu : v u * v w = 1) (hU : v U * v W = 1)
    (hlt : v u < v U) (ht : t ^ 2 * ((U - u) * (W - w)) = 1) :
    v t < 1 ∧ v (t ^ 3 * (U - u)) < v u := by
  have hw := oppositeLt hu hU hlt
  have h := congrArg v ht
  rw [map_mul, map_one, map_pow, map_mul, v.map_sub_eq_of_lt_left hlt,
    v.map_sub_eq_of_lt_right hw, ← mul_assoc] at h
  have e := mul_right_cancel₀ (valPos ((mul_comm _ _).trans hu)).ne' (h.trans hu.symm)
  have small : v t < 1 := by
    by_contra! bad
    have le : 1 ≤ v t ^ 2 := one_le_pow₀ bad
    exact hlt.not_ge (by simpa only [one_mul, e] using
      mul_le_mul_of_nonneg_right le (show 0 ≤ v U from zero_le))
  refine ⟨small, ?_⟩
  rw [map_mul, map_pow, v.map_sub_eq_of_lt_left hlt, pow_succ', mul_assoc, e]
  simpa only [one_mul] using mul_lt_mul_of_pos_right small (valPos hu)

lemma pairSmall (h : System C μ L r t x y) (s : Split v x) :
    v (x 3 + x 4) < v (x 3) := by
  have e := h.sx
  rw [sum5] at e
  rw [eq_neg_of_add_eq_zero_right e, v.map_neg]
  exact v.map_add_lt (v.map_add_lt ((s.lo.trans s.mid).trans_lt s.gap)
    (s.mid.trans_lt s.gap)) s.gap

lemma weightInj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e : weight a = weight b) :
    a = b :=
  inv_injective ((pow_left_inj₀ (inv_pos.mpr ha).le
    (inv_pos.mpr hb).le (by decide : 3 ≠ 0)).mp e)

lemma pairEqual (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x) :
    r 3 = r 4 := by
  have p : v (C (weight (r 3)) * x 3 + C (weight (r 4)) * x 4) < v (x 3) := by
    have e := h.wx
    rw [sum5] at e
    rw [eq_neg_of_add_eq_zero_right e, v.map_neg]
    exact v.map_add_lt (v.map_add_lt (hc.small _ ((s.lo.trans s.mid).trans_lt s.gap))
      (hc.small _ (s.mid.trans_lt s.gap))) (hc.small _ s.gap)
  have e : weight (r 3) = weight (r 4) := by
    have g := v.map_sub_lt p (hc.small (weight (r 4)) (pairSmall h s))
    rw [mul_add, add_sub_add_right_eq_sub, ← sub_mul, ← map_sub, map_mul] at g
    by_contra bad
    rw [hc _ (sub_ne_zero.mpr bad), one_mul] at g
    exact lt_irrefl _ g
  exact weightInj (h.pos 3) (h.pos 4) e

lemma pairSquare (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) :
    v ((x 4 - x 3) * (y 4 - y 3) - C ((2 * r 3) ^ 2)) < 1 := by
  have e : (x 4 - x 3) * (y 4 - y 3) - C ((2 * r 3) ^ 2) =
      -((x 3 + x 4) * (y 3 + y 4)) := by
    have p := h.prod 4
    rw [← hr] at p
    rw [mul_pow, map_mul, map_pow C 2, map_ofNat]
    linear_combination 2 * h.prod 3 + 2 * p
  rw [e, v.map_neg, map_mul, ← h.unit hc 3]
  have hy := opposite (h.unit hc 3) (h.unit hc 4) s.hi.le
  exact (mul_le_mul_of_nonneg_left (v.map_add_le le_rfl hy) zero_le).trans_lt
    (mul_lt_mul_of_pos_right (pairSmall h s) (valPos (h.flip.unit hc 3)))

lemma inverseUnit {u D : K} {H : ℝ} (hc : Trivial v C) (hH : 0 < H)
    (hd : v (D - C (H ^ 2)) < 1) (hu : u ^ 2 * D = 1) : v u = 1 := by
  have e := hc _ (pow_ne_zero 2 hH.ne')
  have d := v.map_eq_of_sub_lt (hd.trans_eq e.symm)
  have p := congrArg v hu
  rw [map_mul, map_pow, d, e, mul_one, map_one] at p
  exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp (p.trans (one_pow _).symm)

lemma external (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (j : Fin 5) (hj : v (x 3) ≤ v (x j)) :
    v (t j 0 ^ 3 * (x 0 - x j) + t j 1 ^ 3 * (x 1 - x j) +
      t j 2 ^ 3 * (x 2 - x j)) < v (x 2) := by
  have term (i : Fin 5) (hi : v (x i) ≤ v (x 2)) :
      v (t j i ^ 3 * (x i - x j)) < v (x 2) := by
    have l := hi.trans_lt (s.gap.trans_le hj)
    have ne : i ≠ j := fun e => l.ne (congrArg (v ∘ x) e)
    have p := (across (h.unit hc i) (h.unit hc j) l (h.chord i j ne)).2
    rw [h.symm j i, map_mul, v.map_sub_swap]
    rw [← map_mul]
    exact p.trans_le hi
  exact v.map_add_lt (v.map_add_lt (term 0 (s.lo.trans s.mid)) (term 1 s.mid)) (term 2 le_rfl)

-- The pair interaction has full size, so its coefficient cannot vanish.
lemma coeffNe (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) : μ * weight (r 3) - L ≠ 0 := by
  have hu := inverseUnit hc (mul_pos (by norm_num : (0 : ℝ) < 2) (h.pos 3))
    (pairSquare h hc s hr) (h.chord 3 4 (by decide))
  have two : v (2 : K) = 1 := by
    simpa only [map_ofNat] using hc 2 (by norm_num)
  have hd : v (x 4 - x 3) = v (x 3) := by
    have g : v (2 * x 3) = v (x 3) := by rw [map_mul, two, one_mul]
    rw [show x 4 - x 3 = (x 3 + x 4) - 2 * x 3 by ring,
      v.map_sub_eq_of_lt_right ((pairSmall h s).trans_eq g.symm), g]
  intro bad
  have f := h.fx 3
  rw [sum5, bad, map_zero, zero_mul, sub_self, mul_zero, zero_add] at f
  have p := external h hc s 3 le_rfl
  rw [eq_neg_of_add_eq_zero_left f, v.map_neg, map_mul, map_pow, hu,
    one_pow, one_mul, hd] at p
  exact s.gap.not_ge p.le

-- Sum the pair equations before estimating. Their internal force
-- cancels, and the centre of mass gives the complementary sum.
lemma sumSmall (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) : v (x 0 + x 1 + x 2) < v (x 2) := by
  have a := h.fx 3
  have b := h.fx 4
  rw [sum5, sub_self, mul_zero, zero_add] at a
  rw [sum5, ← hr, sub_self, mul_zero, add_zero, h.symm 4 3,
    ← neg_sub (x 4) (x 3), mul_neg] at b
  have p := v.map_add_lt (external h hc s 3 le_rfl) (external h hc s 4 s.hi.le)
  rw [eq_sub_of_add_eq a, eq_sub_of_add_eq b, sub_neg_eq_add,
    sub_add_add_cancel, ← mul_add, map_mul, hc _ (coeffNe h hc s hr), one_mul] at p
  have z := h.sx
  rw [sum5] at z
  rw [eq_neg_of_add_eq_zero_left z, v.map_neg]
  exact p

structure Balanced (v : Valuation K Γ) (x : Fin 5 → K) : Prop where
  first : v (x 0) = v (x 1)
  second : v (x 1) = v (x 2)
  small : v (x 0 + x 1 + x 2) < v (x 2)

lemma balance (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (hr : r 3 = r 4) : Balanced v x ∧ Balanced v y := by
  have px := sumSmall h hc s hr
  have py : v (y 0 + y 1 + y 2) < v (y 2) := by
    have z := h.sy
    rw [sum5] at z
    rw [eq_neg_of_add_eq_zero_left z, v.map_neg]
    exact v.map_add_lt (oppositeLt (h.unit hc 2) (h.unit hc 3) s.gap)
      (oppositeLt (h.unit hc 2) (h.unit hc 4) (s.gap.trans_eq s.hi))
  have a : v (x 1) = v (x 2) := by
    by_contra bad
    have l := s.mid.lt_of_ne bad
    exact px.ne (v.map_add_eq_of_lt_right (v.map_add_lt (s.lo.trans_lt l) l))
  have b : v (y 0) = v (y 1) := by
    have l := opposite (h.unit hc 0) (h.unit hc 1) s.lo
    have k := opposite (h.unit hc 1) (h.unit hc 2) s.mid
    by_contra bad
    rw [add_assoc, v.map_add_eq_of_lt_left
      (v.map_add_lt (l.lt_of_ne (Ne.symm bad)) (k.trans_lt (l.lt_of_ne (Ne.symm bad))))] at py
    exact py.not_ge (k.trans l)
  exact ⟨⟨le_antisymm s.lo (opposite (h.flip.unit hc 0) (h.flip.unit hc 1) b.le), a, px⟩,
    ⟨b, le_antisymm (opposite (h.unit hc 2) (h.unit hc 1) a.ge)
      (opposite (h.unit hc 1) (h.unit hc 2) a.le), py⟩⟩

end PA
end
end SixQuarterRadii

namespace SixQuarterRadii
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
namespace PA

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {r : Fin 5 → ℝ} {t : Fin 5 → Fin 5 → K} {x y : Fin 5 → K}

-- Work modulo elements of size strictly less than one, without choosing
-- representatives in a separate residue field.
lemma productSmall {A B D E : K} {X Y : Γ} (hu : X * Y = 1)
    (ha : v (A + D) < X) (hb : v (B + E) < Y) (hd : v D ≤ X) (he : v B ≤ Y) :
    v (A * B - D * E) < 1 := by
  rw [show A * B - D * E = (A + D) * B - D * (B + E) by ring]
  apply v.map_sub_lt
  · rw [map_mul, ← hu]
    exact (mul_le_mul_of_nonneg_left he zero_le).trans_lt
      (mul_lt_mul_of_pos_right ha (valPos ((mul_comm _ _).trans hu)))
  · rw [map_mul, ← hu]
    exact (mul_le_mul_of_nonneg_right hd zero_le).trans_lt
      (mul_lt_mul_of_pos_left hb (valPos hu))

lemma Balanced.bound (b : Balanced v x) (i : Fin 5) (hi : i ≤ 2) : v (x i) ≤ v (x 2) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact (b.first.trans b.second).le
  · exact b.second.le
  · exact le_rfl

def TripleOrder (K : Type) [Field K] (i j k : Fin 5) : Prop :=
  ∀ f : Fin 5 → K, f i + f j + f k = f 0 + f 1 + f 2

lemma linearSmall (h : System C μ L r t x y) (hc : Trivial v C) (hr : r 3 = r 4)
    (b : Balanced v x) {i j k : Fin 5} (o : TripleOrder K i j k) :
    v (C (weight (r j) - weight (r i)) * x j +
      C (weight (r k) - weight (r i)) * x k) < v (x 2) := by
  have f := h.wx
  have g := h.sx
  rw [sum5, ← hr, ← mul_add, ← o (fun l => C (weight (r l)) * x l)] at f
  rw [sum5] at g
  rw [eq_neg_of_add_eq_zero_right g] at f
  have p : C (weight (r j) - weight (r i)) * x j +
      C (weight (r k) - weight (r i)) * x k =
      C (weight (r 3) - weight (r i)) * (x 0 + x 1 + x 2) := by
    simp only [map_sub]
    rw [← o x] at f ⊢
    linear_combination f
  rw [p]
  exact hc.small _ b.small

def EqualSquares (a b c : ℝ) : Prop :=
  ((weight b - weight a) * b) ^ 2 = ((weight c - weight a) * c) ^ 2

-- With each choice of base i, multiply the reduced linear relations
-- on the two axes. The surviving products are real constants.
lemma squares (h : System C μ L r t x y) (hc : Trivial v C) (hr : r 3 = r 4)
    (bx : Balanced v x) (by' : Balanced v y)
    {i j k : Fin 5} (o : TripleOrder K i j k) (hj : j ≤ 2) (hk : k ≤ 2) :
    EqualSquares (r i) (r j) (r k) := by
  have bound (z : Fin 5 → K) (b : Balanced v z) (l : Fin 5) (hl : l ≤ 2) :
      v (C (weight (r l) - weight (r i)) * z l) ≤ v (z 2) := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (hc.le _) zero_le).trans
      ((one_mul _).le.trans (b.bound l hl))
  have p := productSmall (h.unit hc 2) (linearSmall h hc hr bx o)
    (linearSmall h.flip hc hr by' o) (bound x bx k hk) (bound y by' j hj)
  have e (l : Fin 5) : C (weight (r l) - weight (r i)) * x l *
      (C (weight (r l) - weight (r i)) * y l) =
      C (((weight (r l) - weight (r i)) * r l) ^ 2) := by
    rw [mul_mul_mul_comm, ← sq, h.prod, ← map_pow, ← map_mul, ← mul_pow]
  rw [e j, e k] at p
  exact hc.eq p

lemma maxEqual {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ba : b ≤ a) (ca : c ≤ a) (p : EqualSquares a b c) (q : EqualSquares b c a) :
    a = b ∧ b = c := by
  have nn (s : ℝ) (hs : 0 < s) (sa : s ≤ a) : 0 ≤ (weight s - weight a) * s :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (inv_pos.mpr ha).le
      (inv_anti₀ hs sa) _)) hs.le
  have eq := (pow_left_inj₀ (nn b hb ba) (nn c hc ca) (by decide : 2 ≠ 0)).mp p
  have decreasing (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (st : s < t) :
      (weight t - weight a) * t < (weight s - weight a) * s := by
    have form (x : ℝ) (hx : 0 < x) : (weight x - weight a) * x =
        (x ^ 2)⁻¹ - weight a * x := by
      rw [sub_mul, weight, pow_succ, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one, inv_pow]
    rw [form _ ht, form _ hs]
    exact sub_lt_sub (inv_strictAnti₀ (sq_pos_of_pos hs)
      (pow_lt_pow_left₀ st hs.le (by decide : 2 ≠ 0)))
      (mul_lt_mul_of_pos_left st (pow_pos (inv_pos.mpr ha) 3))
  have bc : b = c := by
    rcases lt_trichotomy b c with l|e|l
    · exact False.elim ((decreasing _ _ hb hc l).ne eq.symm)
    · exact e
    · exact False.elim ((decreasing _ _ hc hb l).ne eq)
  unfold EqualSquares at q
  rw [← bc, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0)] at q
  have w := (mul_eq_zero.mp (sq_eq_zero_iff.mp q.symm)).resolve_right ha.ne'
  exact ⟨weightInj ha hb (sub_eq_zero.mp w), bc⟩

lemma allEqual {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (p : EqualSquares a b c) (q : EqualSquares b c a) (s : EqualSquares c a b) :
    a = b ∧ b = c := by
  rcases (show (b ≤ a ∧ c ≤ a) ∨ (c ≤ b ∧ a ≤ b) ∨ (a ≤ c ∧ b ≤ c) by
    rcases le_total a b with l|l
    · rcases le_total b c with e|e
      · exact Or.inr (Or.inr ⟨l.trans e,e⟩)
      · exact Or.inr (Or.inl ⟨e,l⟩)
    · rcases le_total a c with e|e
      · exact Or.inr (Or.inr ⟨e,l.trans e⟩)
      · exact Or.inl ⟨l,e⟩) with ⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  · exact maxEqual ha hb hc l m p q
  · obtain ⟨bc,ca⟩ := maxEqual hb hc ha l m q s
    exact ⟨(bc.trans ca).symm,bc⟩
  · obtain ⟨ca,ab⟩ := maxEqual hc ha hb l m s p
    exact ⟨ab,(ca.trans ab).symm⟩

lemma tripleEqual (h : System C μ L r t x y) (hc : Trivial v C) (hr : r 3 = r 4)
    (bx : Balanced v x) (by' : Balanced v y) : r 0 = r 1 ∧ r 1 = r 2 :=
  allEqual (h.pos 0) (h.pos 1) (h.pos 2)
    (squares h hc hr bx by' (fun _ => rfl) (by decide) (by decide))
    (squares h hc hr bx by' (fun f => by ac_rfl) (by decide) (by decide))
    (squares h hc hr bx by' (fun f => by ac_rfl) (by decide) (by decide))

lemma triangleSquare (h : System C μ L r t x y) (hc : Trivial v C)
    (bx : Balanced v x) (by' : Balanced v y) {i j k : Fin 5}
    (o : TripleOrder K i j k) (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2)
    {S : ℝ} (ri : r i = S) (rj : r j = S) (rk : r k = S) :
    v ((x j - x i) * (y j - y i) - C ((Real.sqrt 3 * S) ^ 2)) < 1 := by
  have px := bx.small
  have py := by'.small
  rw [← o x] at px
  rw [← o y] at py
  have p := productSmall (h.unit hc 2) px py (bx.bound k hk)
    (v.map_add_le (by'.bound i hi) (by'.bound j hj))
  have e : (x j - x i) * (y j - y i) - C ((Real.sqrt 3 * S) ^ 2) =
      -((x i + x j) * (y i + y j) - x k * y k) := by
    have a := h.prod i
    have b := h.prod j
    have c := h.prod k
    rw [ri] at a
    rw [rj] at b
    rw [rk] at c
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), map_mul, map_ofNat]
    linear_combination 2 * a + 2 * b - c
  rw [e, v.map_neg]
  exact p

lemma signedInverse {u D : K} {H : ℝ} (hc : Trivial v C) (hH : 0 < H)
    (hd : v (D - C (H ^ 2)) < 1) (hu : u ^ 2 * D = 1) :
    ∃ a : ℝ, a ≤ H⁻¹ ∧ v (u - C a) < 1 := by
  have g := inverseUnit hc hH hd hu
  have e : (u - C H⁻¹) * (u - C (-H⁻¹)) =
      -(u ^ 2 * C ((H ^ 2)⁻¹) * (D - C (H ^ 2))) := by
    have w : C ((H ^ 2)⁻¹) * C (H ^ 2) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hH.ne'), map_one]
    rw [map_neg, sub_neg_eq_add, mul_comm (_ - _) (_ + _), ← sq_sub_sq, ← map_pow, inv_pow]
    linear_combination C ((H ^ 2)⁻¹) * hu - u ^ 2 * w
  have p : v ((u - C H⁻¹) * (u - C (-H⁻¹))) < 1 := by
    rw [e, v.map_neg, map_mul, map_mul, map_pow, g, one_pow,
      hc _ (inv_ne_zero (pow_ne_zero _ hH.ne')), one_mul, one_mul]
    exact hd
  rw [map_mul] at p
  by_cases l : v (u - C H⁻¹) < 1
  · exact ⟨_,le_rfl,l⟩
  refine ⟨-H⁻¹, neg_le_self (inv_pos.mpr hH).le, ?_⟩
  by_contra! bad
  exact p.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt l) bad)

def edges {M : Type} [Add M] (a : Fin 5 → Fin 5 → M) : M :=
  a 3 4 + (a 0 1 + a 0 2 + a 1 2) +
    ((a 0 3 + a 0 4) + (a 1 3 + a 1 4) + (a 2 3 + a 2 4))

lemma twiceEdges (hs : ∀ i j, t i j = t j i) (hd : ∀ i, t i i = 0) :
    ∑ i, ∑ j, t i j = 2 * edges t := by
  simp only [sum5, hd, hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1,
    hs 3 2, hs 4 2, hs 4 3, zero_add, add_zero, two_mul, edges]
  ac_rfl

-- Test the five outer force equations against the other axis.
-- This gives the outer potential without using the inertia equation.
lemma virial (h : System C μ L r t x y) (hd : ∀ i, t i i = 0) :
    edges t = C (-(∑ i, (μ * weight (r i) - L) * r i ^ 2)) := by
  let f := fun i j => y i * (t i j ^ 3 * (x j - x i))
  have pair (i j) : t i j = -(f i j + f j i) := by
    dsimp only [f]
    by_cases e : i = j
    · subst j
      simp [hd]
    rw [h.symm j i]
    linear_combination -t i j * h.chord i j e
  have row (i) : ∑ j, f i j = C ((μ * weight (r i) - L) * r i ^ 2) := by
    dsimp only [f]
    rw [← Finset.mul_sum, h.fx, map_mul C (_ - _), ← h.prod]
    ring
  have two : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using C.injective.ne (by norm_num : (2 : ℝ) ≠ 0)
  apply mul_left_cancel₀ two
  rw [← twiceEdges h.symm hd]
  simp only [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  simp only [row, map_neg, map_sum, two_mul, neg_add]

lemma crossSum (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x) :
    v ((t 0 3 + t 0 4) + (t 1 3 + t 1 4) + (t 2 3 + t 2 4)) < 1 := by
  have row (i : Fin 5) (hi : v (x i) ≤ v (x 2)) : v (t i 3 + t i 4) < 1 := by
    have term (j : Fin 5) (hj : v (x 3) ≤ v (x j)) : v (t i j) < 1 := by
      have l := hi.trans_lt (s.gap.trans_le hj)
      have ne : i ≠ j := fun e => l.ne (congrArg (v ∘ x) e)
      exact (across (h.unit hc i) (h.unit hc j) l (h.chord i j ne)).1
    exact v.map_add_lt (term 3 le_rfl) (term 4 s.hi.le)
  exact v.map_add_lt (v.map_add_lt (row 0 (s.lo.trans s.mid)) (row 1 s.mid)) (row 2 le_rfl)

lemma addSmall {a b : K} {p q : ℝ} (ha : v (a - C p) < 1) (hb : v (b - C q) < 1) :
    v (a + b - C (p + q)) < 1 := by
  rw [map_add, add_sub_add_comm]
  exact v.map_add_lt ha hb

lemma reducedBound (h : System C μ L r t x y) (hc : Trivial v C) (s : Split v x)
    (a : ℝ) (ha : edges t = C a) :
    r 3 = r 4 ∧ r 0 = r 1 ∧ r 1 = r 2 ∧
      a ≤ (2 * r 3)⁻¹ + 3 * (Real.sqrt 3 * r 0)⁻¹ := by
  have hr := pairEqual h hc s
  obtain ⟨bx,by'⟩ := balance h hc s hr
  obtain ⟨ab,bc⟩ := tripleEqual h hc hr bx by'
  refine ⟨hr,ab,bc,?_⟩
  obtain ⟨p,hp,ep⟩ := signedInverse hc (mul_pos (by norm_num : (0 : ℝ) < 2) (h.pos 3))
    (pairSquare h hc s hr) (h.chord 3 4 (by decide))
  have pos : 0 < Real.sqrt 3 * r 0 :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (h.pos 0)
  have side (i j k : Fin 5) (ne : i ≠ j) (o : TripleOrder K i j k)
      (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2)
      (ri : r i = r 0) (rj : r j = r 0) (rk : r k = r 0) :=
    signedInverse hc pos (triangleSquare h hc bx by' o hi hj hk ri rj rk) (h.chord i j ne)
  have ac := ab.trans bc
  obtain ⟨u,hu,eu⟩ := side 0 1 2 (by decide) (fun _ => rfl)
    (by decide) (by decide) (by decide) rfl ab.symm ac.symm
  obtain ⟨w,hw,ew⟩ := side 0 2 1 (by decide) (fun f => by ac_rfl)
    (by decide) (by decide) (by decide) rfl ac.symm ab.symm
  obtain ⟨z,hz,ez⟩ := side 1 2 0 (by decide) (fun f => by ac_rfl)
    (by decide) (by decide) (by decide) ab.symm ac.symm rfl
  have e : a = p + (u + w + z) := by
    apply hc.eq
    rw [← ha, edges, add_sub_right_comm]
    exact v.map_add_lt (addSmall ep (addSmall (addSmall eu ew) ez)) (crossSum h hc s)
  rw [e]
  linarith only [hp,hu,hw,hz]

-- Real comparison, using the tangent inequality separately on the three sides.
lemma tangent {a H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    3 * H ^ 2 - a ^ 2 ≤ 2 * H ^ 3 * a⁻¹ := by
  apply le_of_mul_le_mul_right _ ha
  rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  have h := mul_nonneg (sq_nonneg (a - H))
    (add_pos ha (mul_pos (by norm_num : (0 : ℝ) < 2) hH)).le
  linarith only [h]

lemma reciprocalSum {a b c H : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H)
    (g : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 * H ^ 2) :
    3 * H⁻¹ ≤ a⁻¹ + b⁻¹ + c⁻¹ := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * H ^ 3 by positivity)
  have e : 2 * H ^ 3 * (3 * H⁻¹) = 6 * H ^ 2 := by
    field_simp
    ring
  rw [e]
  linarith only [g, tangent ha hH, tangent hb hH, tangent hc hH]

lemma triangleReal (a b c : Vec2) (S : ℝ) (ha : ‖a‖ = S) (hb : ‖b‖ = S) (hc : ‖c‖ = S) :
    ‖b - a‖ ^ 2 + ‖c - a‖ ^ 2 + ‖c - b‖ ^ 2 ≤ 3 * (Real.sqrt 3 * S) ^ 2 := by
  have p := sq_nonneg ‖c + b + a‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, ha, hb, hc] at p
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, ha, hb, hc,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [p]

def recip (p : Fin 5 → Vec2) (i j : Fin 5) : ℝ := ‖p j - p i‖⁻¹

lemma strictBound (p : Fin 5 → Vec2) (hi : Function.Injective p)
    (hn : ∀ i, ‖p i‖ = r i) (hp : ∀ i, 0 < r i)
    (hr : r 3 = r 4) (hab : r 0 = r 1) (hbc : r 1 = r 2) :
    (2 * r 3)⁻¹ + 3 * (Real.sqrt 3 * r 0)⁻¹ < edges (recip p) := by
  have pos (i j : Fin 5) (ne : i ≠ j) : 0 < ‖p j - p i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne ne.symm))
  have cross (i j : Fin 5) (ne : i ≠ j) : 0 < recip p i j := inv_pos.mpr (pos i j ne)
  have pair : (2 * r 3)⁻¹ ≤ recip p 3 4 := by
    apply inv_anti₀ (pos 3 4 (by decide))
    apply (norm_sub_le _ _).trans
    rw [hn, hn, ← hr, two_mul]
  have triple : 3 * (Real.sqrt 3 * r 0)⁻¹ ≤ recip p 0 1 + recip p 0 2 + recip p 1 2 :=
    reciprocalSum (pos 0 1 (by decide)) (pos 0 2 (by decide)) (pos 1 2 (by decide))
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hp 0))
      (triangleReal _ _ _ _ (hn 0) ((hn 1).trans hab.symm) ((hn 2).trans (hab.trans hbc).symm))
  apply lt_of_le_of_lt (add_le_add pair triple)
  exact lt_add_of_pos_right _ (add_pos (add_pos
    (add_pos (cross 0 3 (by decide)) (cross 0 4 (by decide)))
    (add_pos (cross 1 3 (by decide)) (cross 1 4 (by decide))))
    (add_pos (cross 2 3 (by decide)) (cross 2 4 (by decide))))

end PA
end
end SixQuarterRadii

namespace SixQuarterRadii
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
noncomputable section
namespace PA

open Filter


def cc : ℝ →+* ExtC := scal.comp Complex.ofRealHom

lemma sums {μ L : ℝ} {p : Fin 6 → Vec2}
    (hp : IsCentralConfig μ p) (hf : AtSpeed μ L p) (h0 : p 5 = 0) (u : ℂ) :
    (∑ i, axis u (spoke p i)) = 0 ∧
    (∑ i, (↑(weight ‖spoke p i‖) : ℂ) * axis u (spoke p i)) = 0 := by
  have hm (i : Fin 5) : mass μ i.castSucc = 1 := if_pos i.isLt
  have last : Fin.last 5 = 5 := rfl
  constructor
  · have g := hp.2.1
    rw [Fin.sum_univ_castSucc] at g
    simp only [hm, last, h0, smul_zero, one_smul, add_zero] at g
    simp only [spoke, h0, sub_zero, ← map_sum, g, map_zero]
  · have g := congrArg (axis u) (hf 5)
    rw [map_sum, Fin.sum_univ_castSucc] at g
    simp only [last, sub_self, smul_zero, map_zero, add_zero, hm, h0, sub_zero,
      map_smul, Complex.real_smul, one_div, ← inv_pow] at g
    simp only [spoke, h0, sub_zero, weight]
    exact g

lemma liftSystem {μ L : ℝ} (q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig μ (q n)) (hf : ∀ n, AtSpeed μ L (q n))
    (h0 : ∀ n, q n 5 = 0)
    (hr : ∀ n (i : Fin 5), ‖spoke (q n) i‖ = ‖spoke (q 0) i‖) :
    System cc μ L (fun i => ‖spoke (q 0) i‖) (fun i j => liftC (T q i j))
      (fun i => liftC (Z q Complex.I i)) (fun i => liftC (Z q (-Complex.I) i)) := by
  have su (u : ℂ) : ∑ i, liftC (Z q u i) = 0 := by
    have e : ∑ i, Z q u i = 0 := by
      funext n
      rw [Finset.sum_apply]
      exact (sums (hq n) (hf n) (h0 n) u).1
    rw [← map_sum, e, map_zero]
  have sw (u : ℂ) : ∑ i, cc (weight ‖spoke (q 0) i‖) * liftC (Z q u i) = 0 := by
    let c := Pi.constRingHom ℕ ℂ
    have e : ∑ i, c (↑(weight ‖spoke (q 0) i‖)) * Z q u i = 0 := by
      funext n
      have g := (sums (hq n) (hf n) (h0 n) u).2
      simp only [hr] at g
      simp only [Finset.sum_apply, Pi.mul_apply]
      exact g
    have p := congrArg liftC e
    simp only [map_sum, map_mul, map_zero] at p
    exact p
  have row (u : ℂ) (i : Fin 5) :
      ∑ j, liftC (T q i j) ^ 3 * (liftC (Z q u j) - liftC (Z q u i)) =
        cc (μ * weight ‖spoke (q 0) i‖ - L) * liftC (Z q u i) := by
    have b : B q u = 0 := by funext n; simp [B, h0]
    rw [forceLift q hf hr, b, map_zero, mul_zero, add_zero]
    rfl
  refine ⟨?_, ?_, ?_, normLift q (fun n => (hq n).1), su _, su _, sw _, sw _, row _, row _⟩
  · intro i
    have ne : i.castSucc ≠ (5 : Fin 6) := fun e => i.isLt.ne (congrArg Fin.val e)
    exact norm_pos_iff.mpr (sub_ne_zero.mpr ((hq 0).1.ne ne))
  · intro i
    have e : Z q Complex.I i * Z q (-Complex.I) i =
        Pi.constRingHom ℕ ℂ (↑(‖spoke (q 0) i‖ ^ 2)) := by
      funext n
      simp only [Pi.mul_apply, Z, axes, hr]
      rfl
    rw [← map_mul, e]
    rfl
  · intro i j
    apply congrArg liftC
    funext n
    simp only [T, norm_sub_rev (q n j.castSucc) (q n i.castSucc)]

-- An equality of germs yields an actual member of the sequence with
-- exactly that real potential, in the order selected by the valuation.
lemma witness (q : ℕ → Fin 6 → Vec2) (e : Equiv.Perm (Fin 5)) (a : ℝ)
    (he : edges (fun i j => liftC (T q (e i) (e j))) = cc a) :
    ∃ n, edges (recip (fun i => spoke (q n) (e i))) = a := by
  let f := edges (fun i j => T q (e i) (e j))
  have h : liftC f = cc a := by
    simpa only [f, edges, map_add] using he
  have ev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = (↑a : ℂ) :=
    (Germ.coe_eq (f := f) (g := fun _ => (↑a : ℂ))).mp h
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨n, Complex.ofReal_injective ?_⟩
  simp only [edges, recip, spoke, sub_sub_sub_cancel_right, Complex.ofReal_add]
  exact hn

lemma centredNoPole {μ L : ℝ} (q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig μ (q n)) (hf : ∀ n, AtSpeed μ L (q n))
    (h0 : ∀ n, q n 5 = 0)
    (hr : ∀ n i, ‖q n i - q n 5‖ ^ 2 = ‖q 0 i - q 0 5‖ ^ 2)
    (i j : Fin 5) (hinj : Function.Injective
      (fun n => ‖q n j.castSucc - q n i.castSucc‖ ^ 2)) : False := by
  let f : ℕ → ℂ := fun n => ↑(‖q n j.castSucc - q n i.castSucc‖ ^ 2)
  obtain ⟨V,hv,out⟩ := separate (show Function.Injective f from
    Complex.ofReal_injective.comp hinj)
  let v := V.valuation
  have small (z : ℂ) : v (scal z) ≤ 1 := (V.valuation_le_one_iff _).mpr (hv z)
  have hc : Trivial v cc := by
    intro z hz
    change v (scal (↑z)) = 1
    apply le_antisymm (small (↑z))
    have h := mul_le_mul_of_nonneg_left (small (↑z : ℂ)⁻¹)
      (show 0 ≤ v (scal (↑z)) from zero_le)
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz),
      map_one, map_one, mul_one] at h
    exact h
  have r (n : ℕ) (k : Fin 5) : ‖spoke (q n) k‖ = ‖spoke (q 0) k‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp (hr n k.castSucc)
  have hs := liftSystem q hq hf h0 r
  have pole : 1 < v (liftC f) := by
    exact lt_of_not_ge (fun h => out ((V.valuation_le_one_iff _).mp h))
  have factor : f = (Z q Complex.I j - Z q Complex.I i) *
      (Z q (-Complex.I) j - Z q (-Complex.I) i) :=
    funext fun n => (prodAxes (q n) i j).symm
  rw [factor, map_mul liftC, map_sub, map_sub] at pole
  obtain ⟨e,z,w,g,s⟩ := arrange hs hc i j pole
  have hd (k : Fin 5) : liftC (T q (e k) (e k)) = 0 := by
    have d : T q (e k) (e k) = 0 := by funext n; simp [T]
    rw [d, map_zero]
  have he := virial g hd
  obtain ⟨hab,hcd,hde,le⟩ := reducedBound g hc s _ he
  obtain ⟨n,hn⟩ := witness q e _ he
  have inj : Function.Injective (fun k => spoke (q n) (e k)) := by
    intro a b eq
    exact e.injective (Fin.castSucc_injective _ ((hq n).1 (sub_left_inj.mp eq)))
  exact le.not_gt ((strictBound _ inj (fun k => r n (e k)) g.pos hab hcd hde).trans_eq hn)

theorem centredAtSpeed (μ L : ℝ) (r : Fin 6 → ℝ) :
    (squaredDistanceVector '' {q | IsCentralConfig μ q ∧ q 5 = 0 ∧
      AtSpeed μ L q ∧ starRadii q = r}).Finite := by
  classical
  let s := {q | IsCentralConfig μ q ∧ q 5 = 0 ∧ AtSpeed μ L q ∧ starRadii q = r}
  have pair (i j : Fin 5) :
      ((fun q : Fin 6 → Vec2 => ‖q j.castSucc - q i.castSucc‖ ^ 2) '' s).Finite := by
    by_contra bad
    let g := Set.Infinite.natEmbedding _ bad
    choose q hq he using fun n => (g n).property
    apply centredNoPole q (fun n => (hq n).1) (fun n => (hq n).2.2.1) (fun n => (hq n).2.1) _ i j
    · intro m n h
      apply g.injective
      apply Subtype.ext
      rw [← he m, ← he n]
      exact h
    · intro n k
      exact congrFun ((hq n).2.2.2.trans (hq 0).2.2.2.symm) k
  let D := fun p : PairIdx => (fun q => squaredDistanceVector q p) '' s
  have finite (p : PairIdx) : (D p).Finite := by
    rcases p with ⟨⟨i,j⟩,hij⟩
    by_cases hj : j = 5
    · subst j
      apply (Set.finite_singleton (r i)).subset
      rintro _ ⟨q,hq,rfl⟩
      exact congrFun hq.2.2.2 i
    have hj' : j.val ≠ 5 := fun e => hj (Fin.ext e)
    have hb : j.val < 5 := by omega
    have ha : i.val < 5 := lt_trans hij hb
    exact pair ⟨j.val,hb⟩ ⟨i.val,ha⟩
  apply (Set.Finite.pi' finite).subset
  rintro _ ⟨q,hq,rfl⟩ p
  exact ⟨q,hq,rfl⟩

end PA
end
end SixQuarterRadii

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Logarithm of the value, with junk value zero at zero. -/
def lg (v : Valuation K Γ) (a : K) : Additive Γˣ :=
  if h : v a = 0 then 0 else Additive.ofMul (Units.mk0 (v a) h)

variable {v : Valuation K Γ}

lemma vne {a : K} (h : a ≠ 0) : v a ≠ 0 := (v.ne_zero_iff).mpr h

lemma lg_of {a : K} (h : a ≠ 0) : lg v a = Additive.ofMul (Units.mk0 (v a) (vne h)) :=
  dif_neg (vne h)

lemma lg_le {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : lg v a ≤ lg v b ↔ v a ≤ v b := by
  rw [lg_of ha, lg_of hb]
  exact Iff.rfl

lemma lg_lt {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : lg v a < lg v b ↔ v a < v b := by
  rw [← not_le, ← not_le, lg_le hb ha]

lemma lg_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : lg v (a * b) = lg v a + lg v b := by
  rw [lg_of ha, lg_of hb, lg_of (mul_ne_zero ha hb), ← ofMul_mul]
  congr 1
  exact Units.ext (map_mul v a b)

lemma lg_one : lg v (1 : K) = 0 := by
  rw [lg_of one_ne_zero, ← ofMul_one]
  congr 1
  exact Units.ext (map_one v)

lemma lg_neg (a : K) : lg v (-a) = lg v a := by
  unfold lg
  simp only [v.map_neg]

lemma lg_pow {a : K} (ha : a ≠ 0) (n : ℕ) : lg v (a ^ n) = n • lg v a := by
  induction n with
  | zero => simp [lg_one]
  | succ n ih => rw [pow_succ, lg_mul (pow_ne_zero n ha) ha, ih, succ_nsmul]

lemma v_eq {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : lg v a = lg v b) : v a = v b :=
  le_antisymm ((lg_le ha hb).mp h.le) ((lg_le hb ha).mp h.ge)

lemma dom {ι : Type} {s : Finset ι} {f : ι → K} (h : ∑ i ∈ s, f i = 0)
    {i : ι} (hi : i ∈ s) (hf : f i ≠ 0) : ∃ j ∈ s, j ≠ i ∧ v (f i) ≤ v (f j) := by
  classical
  by_contra bad
  push Not at bad
  have e : f i = -∑ j ∈ s.erase i, f j := by
    rw [← Finset.sum_erase_add _ _ hi] at h
    exact eq_neg_of_add_eq_zero_right h
  have p : v (∑ j ∈ s.erase i, f j) < v (f i) :=
    v.map_sum_lt (vne hf) fun j hj =>
      bad j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  rw [e, v.map_neg] at p
  exact lt_irrefl _ p

/-- Residue class of a bounded element; zero otherwise. -/
def rs (v : Valuation K Γ) (a : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : v a ≤ 1 then IsLocalRing.residue _ ⟨a, h⟩ else 0

lemma rs_of {a : K} (h : v a ≤ 1) :
    rs v a = IsLocalRing.residue v.valuationSubring ⟨a, h⟩ := dif_pos h

lemma rs_add {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : rs v (a + b) = rs v a + rs v b := by
  rw [rs_of ha, rs_of hb, rs_of (v.map_add_le ha hb), ← map_add]
  rfl

lemma rs_mul {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : rs v (a * b) = rs v a * rs v b := by
  have h : v (a * b) ≤ 1 := by rw [map_mul]; exact mul_le_one' ha hb
  rw [rs_of ha, rs_of hb, rs_of h, ← map_mul]
  rfl

lemma rs_one : rs v (1 : K) = 1 := by
  rw [rs_of (map_one v).le, ← map_one (IsLocalRing.residue v.valuationSubring)]
  rfl

lemma rs_neg {a : K} (ha : v a ≤ 1) : rs v (-a) = -rs v a := by
  have h : v (-a) ≤ 1 := by rwa [v.map_neg]
  rw [rs_of ha, rs_of h, ← map_neg]
  rfl

lemma rs_sub {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : rs v (a - b) = rs v a - rs v b := by
  rw [sub_eq_add_neg, rs_add ha (by rwa [v.map_neg]), rs_neg hb, sub_eq_add_neg]

lemma rs_pow {a : K} (ha : v a ≤ 1) (n : ℕ) : rs v (a ^ n) = rs v a ^ n := by
  induction n with
  | zero => simp [rs_one]
  | succ n ih =>
    have h : v (a ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one' ha n
    rw [pow_succ, rs_mul h ha, ih, pow_succ]

lemma rs_zero {a : K} (ha : v a < 1) : rs v a = 0 := by
  rw [rs_of ha.le, IsLocalRing.residue_eq_zero_iff]
  exact (v.valuationSubring.valuation_lt_one_iff ⟨a, ha.le⟩).mpr
    ((v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).mp ha)

lemma rs_ne {a : K} (ha : v a = 1) : rs v a ≠ 0 := by
  have ne : a ≠ 0 := by rintro rfl; simp at ha
  have h : v a⁻¹ ≤ 1 := by rw [map_inv₀, ha, inv_one]
  intro z
  have e := rs_mul ha.le h
  rw [mul_inv_cancel₀ ne, rs_one, z, zero_mul] at e
  exact one_ne_zero e

end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators

/-- Masses, the centre being label 5. -/
def ms (μ : ℝ) (j : Fin 6) : ℝ := if j = 5 then μ else 1

/-- The equations of a configuration with body 5 at the origin, on two axes over a field K. -/
structure Sys {K : Type} [Field K] (C : ℝ →+* K) (μ L : ℝ)
    (t : Fin 6 → Fin 6 → K) (x y : Fin 6 → K) : Prop where
  x5 : x 5 = 0
  y5 : y 5 = 0
  symm : ∀ i j, t i j = t j i
  chord : ∀ i j, i ≠ j → t i j ^ 2 * ((x j - x i) * (y j - y i)) = 1
  sx : ∑ i, x i = 0
  sy : ∑ i, y i = 0
  fx : ∀ i, ∑ j, C (ms μ j) * (t i j ^ 3 * (x j - x i)) = -(C L * x i)
  fy : ∀ i, ∑ j, C (ms μ j) * (t i j ^ 3 * (y j - y i)) = -(C L * y i)
  inertia : ∑ i, x i * y i = 1

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

/-- The valuation is trivial on constants; the masses and the speed are positive. -/
structure Good (v : Valuation K Γ) (C : ℝ →+* K) (μ L : ℝ) : Prop where
  triv : ∀ a : ℝ, a ≠ 0 → v (C a) = 1
  mu : 0 < μ
  speed : 0 < L

lemma Good.mass (g : Good v C μ L) (j : Fin 6) : v (C (ms μ j)) = 1 := by
  apply g.triv
  unfold ms
  split_ifs
  · exact g.mu.ne'
  · exact one_ne_zero

lemma Good.nat (g : Good v C μ L) (n : ℕ) (h : n ≠ 0) : v (n : K) = 1 := by
  simpa using g.triv n (Nat.cast_ne_zero.mpr h)

lemma Good.speed' (g : Good v C μ L) : v (C L) = 1 := g.triv L g.speed.ne'

/-- Logarithmic sizes of coordinate differences and of inverse chords. -/
abbrev Df (v : Valuation K Γ) (x : Fin 6 → K) (i j : Fin 6) : Additive Γˣ := lg v (x j - x i)
abbrev Tl (v : Valuation K Γ) (t : Fin 6 → Fin 6 → K) (i j : Fin 6) : Additive Γˣ := lg v (t i j)

namespace Sys

lemma flip (h : Sys C μ L t x y) : Sys C μ L t y x :=
  ⟨h.y5, h.x5, h.symm, fun i j hij => by rw [mul_comm (_ - _) (_ - _)]; exact h.chord i j hij,
    h.sy, h.sx, h.fy, h.fx, by simpa only [mul_comm] using h.inertia⟩

lemma tne (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) : t i j ≠ 0 := by
  intro e
  have p := h.chord i j hij
  rw [e] at p
  simp at p

lemma xne (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) : x j - x i ≠ 0 := by
  intro e
  have p := h.chord i j hij
  rw [e] at p
  simp at p

lemma yne (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) : y j - y i ≠ 0 := h.flip.xne hij

lemma xz (h : Sys C μ L t x y) {i : Fin 6} (hi : i ≠ 5) : x i ≠ 0 := by
  have p := h.xne hi.symm
  rwa [h.x5, sub_zero] at p

lemma fne (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) : t i j ^ 3 * (x j - x i) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 3 (h.tne hij)) (h.xne hij)

lemma rel (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) :
    2 • Tl v t i j + Df v x i j + Df v y i j = 0 := by
  have p := congrArg (lg v) (h.chord i j hij)
  rw [lg_mul (pow_ne_zero 2 (h.tne hij)) (mul_ne_zero (h.xne hij) (h.yne hij)),
    lg_mul (h.xne hij) (h.yne hij), lg_pow (h.tne hij), lg_one, ← add_assoc] at p
  exact p

lemma lgf (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) :
    lg v (t i j ^ 3 * (x j - x i)) = 3 • Tl v t i j + Df v x i j := by
  rw [lg_mul (pow_ne_zero 3 (h.tne hij)) (h.xne hij), lg_pow (h.tne hij)]

lemma tsymm (h : Sys C μ L t x y) (i j : Fin 6) : Tl v t i j = Tl v t j i := by
  unfold Tl
  rw [h.symm]

end Sys

lemma Df_symm (x : Fin 6 → K) (i j : Fin 6) : Df v x i j = Df v x j i := by
  unfold Df
  rw [← lg_neg, neg_sub]

namespace Sys

lemma um (h : Sys C μ L t x y) {i j k : Fin 6} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Df v x i k ≤ max (Df v x i j) (Df v x j k) := by
  rw [le_max_iff, lg_le (h.xne hik) (h.xne hij), lg_le (h.xne hik) (h.xne hjk), ← le_max_iff]
  have e : x k - x i = (x j - x i) + (x k - x j) := by ring
  rw [e]
  exact v.map_add _ _

lemma d5 (h : Sys C μ L t x y) (i : Fin 6) : Df v x i 5 = lg v (x i) := by
  unfold Df
  rw [h.x5, zero_sub, lg_neg]

lemma vC (g : Good v C μ L) (j : Fin 6) (a : K) : v (C (ms μ j) * a) = v a := by
  rw [map_mul, g.mass, one_mul]

lemma fdom (h : Sys C μ L t x y) (g : Good v C μ L) {i j : Fin 6} (hij : i ≠ j)
    (big : i ≠ 5 → Df v x i 5 < 3 • Tl v t i j + Df v x i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ 3 • Tl v t i j + Df v x i j ≤ 3 • Tl v t i k + Df v x i k := by
  classical
  have e : ∑ k : Option (Fin 6), (k.elim (C L * x i)
      fun j => C (ms μ j) * (t i j ^ 3 * (x j - x i))) = 0 := by
    rw [Fintype.sum_option]
    simp only [Option.elim, h.fx i, add_neg_cancel]
  have fj := h.fne hij
  have cj : C (ms μ j) ≠ 0 := by
    intro z
    have q := g.mass j
    rw [z, map_zero] at q
    exact zero_ne_one q
  obtain ⟨k, _, hk, le⟩ := dom (v := v) e (Finset.mem_univ (some j)) (mul_ne_zero cj fj)
  rcases k with _ | k
  · exfalso
    change v (C (ms μ j) * (t i j ^ 3 * (x j - x i))) ≤ v (C L * x i) at le
    rw [vC g, map_mul v (C L), g.speed', one_mul] at le
    by_cases hi : i = 5
    · subst hi
      rw [show v (x 5) = 0 by rw [h.x5, map_zero]] at le
      exact vne fj (le_antisymm le zero_le)
    · have b := big hi
      rw [← h.lgf hij, h.d5, lg_lt (h.xz hi) fj] at b
      exact b.not_ge le
  · have kj : k ≠ j := fun e => hk (congrArg some e)
    change v (C (ms μ j) * (t i j ^ 3 * (x j - x i))) ≤
      v (C (ms μ k) * (t i k ^ 3 * (x k - x i))) at le
    rw [vC g, vC g] at le
    have ki : k ≠ i := by
      rintro rfl
      rw [sub_self, mul_zero, map_zero] at le
      exact vne fj (le_antisymm le zero_le)
    refine ⟨k, ki, kj, ?_⟩
    rw [← h.lgf hij, ← h.lgf ki.symm]
    exact (lg_le fj (h.fne ki.symm)).mpr le

lemma pdom (h : Sys C μ L t x y) (g : Good v C μ L) {i : Fin 6} (hi : i ≠ 5) :
    ∃ k, k ≠ i ∧ Df v x i 5 ≤ 3 • Tl v t i k + Df v x i k := by
  by_contra bad
  push Not at bad
  have p : v (∑ j, C (ms μ j) * (t i j ^ 3 * (x j - x i))) < v (x i) := by
    apply v.map_sum_lt (vne (h.xz hi))
    intro j _
    rw [vC g]
    by_cases e : j = i
    · subst e
      rw [sub_self, mul_zero, map_zero]
      exact zero_lt_iff.mpr (vne (h.xz hi))
    · have b := bad j e
      rw [← h.lgf (Ne.symm e), h.d5, lg_lt (h.fne (Ne.symm e)) (h.xz hi)] at b
      exact b
  rw [h.fx, v.map_neg, map_mul, g.speed', one_mul] at p
  exact lt_irrefl _ p

lemma group (h : Sys C μ L t x y) (S : Finset (Fin 6)) :
    ∑ i ∈ S, ∑ j ∈ Sᶜ, C (ms μ i) * (C (ms μ j) * (t i j ^ 3 * (x j - x i))) =
      -(C L * ∑ i ∈ S, C (ms μ i) * x i) := by
  classical
  let F := fun i j => C (ms μ i) * (C (ms μ j) * (t i j ^ 3 * (x j - x i)))
  have anti (i j) : F i j = -F j i := by
    dsimp only [F]
    rw [h.symm i j]
    ring
  have inner : ∑ i ∈ S, ∑ j ∈ S, F i j = 0 := by
    have two : (∑ i ∈ S, ∑ j ∈ S, F i j) = -∑ i ∈ S, ∑ j ∈ S, F i j := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => anti j i
    have c0 : (2 : K) ≠ 0 := by
      have e : C 2 = (2 : K) := map_ofNat C 2
      rw [← e]
      exact (map_ne_zero C).mpr two_ne_zero
    have z : (2 : K) * ∑ i ∈ S, ∑ j ∈ S, F i j = 0 := by linear_combination two
    exact (mul_eq_zero.mp z).resolve_left c0
  have all (i) : ∑ j ∈ S, F i j + ∑ j ∈ Sᶜ, F i j = -(C L * (C (ms μ i) * x i)) := by
    rw [Finset.sum_add_sum_compl]
    simp only [F, ← Finset.mul_sum, h.fx]
    ring
  have tot : ∑ i ∈ S, (∑ j ∈ S, F i j + ∑ j ∈ Sᶜ, F i j) =
      ∑ i ∈ S, -(C L * (C (ms μ i) * x i)) := Finset.sum_congr rfl fun i _ => all i
  rw [Finset.sum_add_distrib, inner, zero_add, Finset.sum_neg_distrib, ← Finset.mul_sum] at tot
  exact tot

end Sys
end
end SixQuarter

namespace SixQuarter
noncomputable section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

lemma rs_nat (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (n : ℕ) (h : n ≠ 0) :
    (n : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
  have e : ∀ m : ℕ, rs v (m : K) = m := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero, rs_zero (by rw [map_zero]; exact zero_lt_one), Nat.cast_zero]
    | succ m ih =>
      have b : v (m : K) ≤ 1 := by
        by_cases z : m = 0
        · subst z; rw [Nat.cast_zero, map_zero]; exact zero_le
        · exact (hn m z).le
      rw [Nat.cast_succ, rs_add b (map_one v).le, ih, rs_one, Nat.cast_succ]
  rw [← e]
  exact rs_ne (hn n h)

lemma le_of_near {a b : K} (hb : v b ≤ 1) (h : v (a - b) < 1) : v a ≤ 1 := by
  have e : a = (a - b) + b := by ring
  rw [e]
  exact v.map_add_le h.le hb

lemma rs_near {a b : K} (hb : v b ≤ 1) (h : v (a - b) < 1) : rs v a = rs v b := by
  have ha := le_of_near hb h
  have e := rs_zero h
  rw [rs_sub ha hb] at e
  exact sub_eq_zero.mp e

lemma near_div {a b c : K} (hc : c ≠ 0) (h : v (a - b) < v c) : v (a / c - b / c) < 1 := by
  rw [← sub_div, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (vne hc))]
  exact h

lemma pow_le_one_iff' {a : K} {n : ℕ} (hn : n ≠ 0) : v (a ^ n) ≤ 1 ↔ v a ≤ 1 := by
  rw [map_pow]
  exact pow_le_one_iff hn

section algebra
variable {k : Type} [Field k]

lemma algMid {A B : k} (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    (hA : A ^ 3 = -2) (hB : B ^ 3 = -2) (h : 2 * (A ^ 2 + B ^ 2) = A ^ 2 * B ^ 2) : False := by
  have e1 : (12 : k) * ((A * B) ^ 4 + 4) = 0 := by
    have c : (2 * (A ^ 2 + B ^ 2)) ^ 3 = (A ^ 2 * B ^ 2) ^ 3 := by rw [h]
    have a6 : A ^ 6 = 4 := by linear_combination (A ^ 3 - 2) * hA
    have b6 : B ^ 6 = 4 := by linear_combination (B ^ 3 - 2) * hB
    linear_combination c - 8 * a6 - 8 * b6 + B ^ 6 * a6 + 4 * b6 - 12 * A ^ 2 * B ^ 2 * h
  have n12 : (12 : k) ≠ 0 := by
    have : (12 : k) = 2 * 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have e2 := (mul_eq_zero.mp e1).resolve_left n12
  have e3 : (A * B) ^ 3 = 4 := by linear_combination B ^ 3 * hA - 2 * hB
  have e4 : (A * B) = -1 := by
    have f : (4 : k) * (A * B + 1) = 0 := by linear_combination e2 - A * B * e3
    have n4 : (4 : k) ≠ 0 := by
      have : (4 : k) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp f).resolve_left n4)
  rw [e4] at e3
  apply h5
  linear_combination -e3

lemma algTri {A B : k} (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0)
    (hA : A ^ 4 = 1) (hB : B ^ 4 = 1) (h : 1 + A + B = 0) : False := by
  have b : B = -1 - A := by linear_combination h
  rw [b] at hB
  have f : (A - 1) * ((A + 1) * (A ^ 2 + 1)) = 0 := by linear_combination hA
  rcases mul_eq_zero.mp f with f | f
  · have a : A = 1 := sub_eq_zero.mp f
    rw [a] at hB
    apply mul_ne_zero h3 h5
    linear_combination hB
  rcases mul_eq_zero.mp f with f | f
  · have a : A = -1 := eq_neg_of_add_eq_zero_left f
    rw [a] at hB
    norm_num at hB
  · apply h5
    linear_combination -hB + (A ^ 2 + 4 * A + 5) * f
end algebra

variable (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
include hn

lemma middle {P p Q q t₁ t₂ t₃ : K}
    (c₁ : t₁ ^ 2 * (P * p) = 1) (c₂ : t₂ ^ 2 * (Q * q) = 1)
    (c₃ : t₃ ^ 2 * ((P - Q) * (p - q)) = 1)
    (b₁ : v (t₁ ^ 3 * p + t₃ ^ 3 * (p - q)) < v (t₁ ^ 3 * p))
    (b₂ : v (t₂ ^ 3 * q + t₃ ^ 3 * (q - p)) < v (t₂ ^ 3 * q))
    (o : v (p + q) < v p) : False := by
  have hp : p ≠ 0 := by rintro rfl; simp at c₁
  have hq : q ≠ 0 := by rintro rfl; simp at c₂
  have ht₁ : t₁ ≠ 0 := by rintro rfl; simp at c₁
  have ht₂ : t₂ ≠ 0 := by rintro rfl; simp at c₂
  have ht₃ : t₃ ≠ 0 := by rintro rfl; simp at c₃
  let k := IsLocalRing.ResidueField v.valuationSubring
  have n2 : v (2 : K) = 1 := by simpa using hn 2 (by decide)
  have k2 : (2 : k) ≠ 0 := by simpa using rs_nat hn 2 (by decide)
  have k3 : (3 : k) ≠ 0 := by simpa using rs_nat hn 3 (by decide)
  have k5 : (5 : k) ≠ 0 := by simpa using rs_nat hn 5 (by decide)
  have one : v (1 : K) = 1 := map_one v
  have mone : v (-1 : K) = 1 := by rw [v.map_neg, one]
  have main (T s p q : K) (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) (hT : T ≠ 0)
      (b : v (T ^ 3 * p + s ^ 3 * (p - q)) < v (T ^ 3 * p)) (o : v (q / p - -1) < 1) :
      v (T / s) ≤ 1 ∧ rs v (T / s) ^ 3 = -2 := by
    have e : v ((T / s) ^ 3 + (1 - q / p)) < v ((T / s) ^ 3) := by
      have c0 : s ^ 3 * p ≠ 0 := mul_ne_zero (pow_ne_zero 3 hs) hp
      have x : (T / s) ^ 3 + (1 - q / p) = (T ^ 3 * p + s ^ 3 * (p - q)) / (s ^ 3 * p) := by
        field_simp
      have y : (T / s) ^ 3 = (T ^ 3 * p) / (s ^ 3 * p) := by field_simp
      rw [x, y, map_div₀, map_div₀]
      exact div_lt_div_of_pos_right b (zero_lt_iff.mpr (vne c0))
    have bq := le_of_near mone.le o
    have rq := rs_near mone.le o
    have b2 : v (1 - q / p) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact v.map_add_le one.le (by rwa [v.map_neg])
    have bd : v ((T / s) ^ 3) ≤ 1 := by
      by_contra bad
      push Not at bad
      rw [v.map_add_eq_of_lt_left (b2.trans_lt bad)] at e
      exact lt_irrefl _ e
    have z := rs_zero (e.trans_le bd)
    have bT := (pow_le_one_iff' (by decide : 3 ≠ 0)).mp bd
    rw [rs_add bd b2, rs_sub one.le bq, rq, rs_pow bT, rs_one, rs_neg one.le, rs_one] at z
    exact ⟨bT, by linear_combination z⟩
  have o₁ : v (q / p - -1) < 1 := by
    have := near_div hp (a := q) (b := -p) (c := p) (by rwa [sub_neg_eq_add, add_comm])
    rwa [neg_div, div_self hp] at this
  have vq : v q = v p := by
    have e : q = (p + q) + -p := by ring
    rw [e, v.map_add_eq_of_lt_right (by rwa [v.map_neg]), v.map_neg]
  have o₂ : v (p / q - -1) < 1 := by
    have := near_div hq (a := p) (b := -q) (c := q) (by rwa [sub_neg_eq_add, vq])
    rwa [neg_div, div_self hq] at this
  obtain ⟨bA, hA⟩ := main t₁ t₃ p q hp hq ht₃ ht₁ b₁ o₁
  obtain ⟨bB, hB⟩ := main t₂ t₃ q p hq hp ht₃ ht₂ b₂ o₂
  have be := le_of_near mone.le o₁
  have re := rs_near mone.le o₁
  rw [rs_neg one.le, rs_one] at re
  have ch : ((t₂ / t₃) ^ 2 * (q / p) - (t₁ / t₃) ^ 2) * (1 - q / p) =
      (t₁ / t₃) ^ 2 * (t₂ / t₃) ^ 2 * (q / p) := by
    have hP : P = 1 / (t₁ ^ 2 * p) := by field_simp; linear_combination c₁
    have hQ : Q = 1 / (t₂ ^ 2 * q) := by field_simp; linear_combination c₂
    rw [hP, hQ] at c₃
    field_simp at c₃ ⊢
    linear_combination c₃
  have bA2 : v ((t₁ / t₃) ^ 2) ≤ 1 := (pow_le_one_iff' two_ne_zero).mpr bA
  have bB2 : v ((t₂ / t₃) ^ 2) ≤ 1 := (pow_le_one_iff' two_ne_zero).mpr bB
  have m (a b : K) (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' ha hb
  have s (a b : K) (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a - b) ≤ 1 := by
    rw [sub_eq_add_neg]; exact v.map_add_le ha (by rwa [v.map_neg])
  have r := congrArg (rs v) ch
  rw [rs_mul (s _ _ (m _ _ bB2 be) bA2) (s _ _ one.le be), rs_sub (m _ _ bB2 be) bA2,
    rs_sub one.le be, rs_mul bB2 be, rs_mul (m _ _ bA2 bB2) be, rs_mul bA2 bB2, rs_pow bA,
    rs_pow bB, re, rs_one] at r
  exact algMid k2 k3 k5 hA hB (by linear_combination -r)

end
end SixQuarter

namespace SixQuarter
noncomputable section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

lemma vmone : v (-1 : K) = 1 := by rw [v.map_neg, map_one]

lemma vsub_le {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]; exact v.map_add_le ha (by rwa [v.map_neg])

lemma vmul_le {a b : K} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

lemma rs_mone : rs v (-1 : K) = -1 := by rw [rs_neg (map_one v).le, rs_one]

lemma near_neg {a b : K} (hb : b ≠ 0) (h : v (b + a) < v b) : v (a / b - -1) < 1 := by
  have := near_div hb (a := a) (b := -b) (c := b) (by rwa [sub_neg_eq_add, add_comm])
  rwa [neg_div, div_self hb] at this

lemma ratio {X x Y y U u : K} (c₁ : U ^ 2 * (X * Y) = 1) (c₂ : u ^ 2 * (x * y) = 1)
    (hx : v (U ^ 3 * X + u ^ 3 * x) < v (U ^ 3 * X))
    (hy : v (U ^ 3 * Y + u ^ 3 * y) < v (U ^ 3 * Y)) :
    v (u / U) = 1 ∧ rs v (u / U) ^ 4 = 1 ∧ v (x / X) ≤ 1 ∧ v (y / Y) ≤ 1 ∧
      rs v (u / U) ^ 3 * rs v (x / X) = -1 ∧ rs v (u / U) ^ 3 * rs v (y / Y) = -1 := by
  have hX : X ≠ 0 := by rintro rfl; simp at c₁
  have hY : Y ≠ 0 := by rintro rfl; simp at c₁
  have hU : U ≠ 0 := by rintro rfl; simp at c₁
  have hu : u ≠ 0 := by rintro rfl; simp at c₂
  have hX' : U ^ 3 * X ≠ 0 := mul_ne_zero (pow_ne_zero 3 hU) hX
  have hY' : U ^ 3 * Y ≠ 0 := mul_ne_zero (pow_ne_zero 3 hU) hY
  have a := near_neg hX' hx
  have b := near_neg hY' hy
  have ra := (rs_near vmone.le a).trans rs_mone
  have rb := (rs_near vmone.le b).trans rs_mone
  have va := le_of_near vmone.le a
  have vb := le_of_near vmone.le b
  have e : (u ^ 3 * x / (U ^ 3 * X)) * (u ^ 3 * y / (U ^ 3 * Y)) = (u / U) ^ 4 := by
    field_simp
    linear_combination U ^ 2 * X * Y * c₂ - u ^ 2 * x * y * c₁
  have r4 := congrArg (rs v) e
  have u4 : v ((u / U) ^ 4) ≤ 1 := by rw [← e]; exact vmul_le va vb
  have u1 := (pow_le_one_iff' (by decide : 4 ≠ 0)).mp u4
  rw [rs_mul va vb, ra, rb, rs_pow u1] at r4
  have w : v (u / U) = 1 := by
    by_contra ne
    have z := rs_zero (lt_of_le_of_ne u1 ne)
    rw [z] at r4
    norm_num at r4
  have w3 : v ((u / U) ^ 3) = 1 := by rw [map_pow, w, one_pow]
  have fx : u ^ 3 * x / (U ^ 3 * X) = (u / U) ^ 3 * (x / X) := by field_simp
  have fy : u ^ 3 * y / (U ^ 3 * Y) = (u / U) ^ 3 * (y / Y) := by field_simp
  rw [fx] at ra va
  rw [fy] at rb vb
  have bx : v (x / X) ≤ 1 := by rwa [map_mul, w3, one_mul] at va
  have by' : v (y / Y) ≤ 1 := by rwa [map_mul, w3, one_mul] at vb
  rw [rs_mul w3.le bx, rs_pow u1] at ra
  rw [rs_mul w3.le by', rs_pow u1] at rb
  exact ⟨w, by linear_combination -r4, bx, by', ra, rb⟩

variable (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)

lemma ofRes {X x : K} (hX : X ≠ 0) (b : v (x / X) ≤ 1) (r : rs v (x / X) = -1) :
    v (X + x) < v X := by
  have o : v (1 : K) ≤ 1 := (map_one v).le
  have w : v (x / X + 1) < 1 := by
    refine lt_of_le_of_ne (v.map_add_le b o) fun q => rs_ne q ?_
    rw [rs_add b o, r, rs_one]; ring
  have e : X + x = X * (x / X + 1) := by field_simp; ring
  rw [e, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (vne hX)) w

lemma algHalf {k : Type} [Field k] {A B : k} (h3 : (3 : k) ≠ 0) (h9 : (9 : k) ≠ 0)
    (hB : B ^ 3 = 1) (hA : 8 * A ^ 3 = -1) (h : 2 * A ^ 2 * (1 + B ^ 2) = B ^ 2) : B = 1 := by
  have c : (1 + B ^ 2) ^ 3 = 8 := by
    have q : 8 * A ^ 6 * (1 + B ^ 2) ^ 3 = B ^ 6 := by
      linear_combination ((2 * A ^ 2 * (1 + B ^ 2)) ^ 2 + 2 * A ^ 2 * (1 + B ^ 2) * B ^ 2 +
        B ^ 4) * h
    linear_combination 8 * q - (8 * A ^ 3 - 1) * (1 + B ^ 2) ^ 3 * hA + 8 * (B ^ 3 + 1) * hB
  have f : 3 * ((B - 1) * (B + 2)) = 0 := by
    linear_combination c - (3 * B + B ^ 3 + 1) * hB
  rcases mul_eq_zero.mp ((mul_eq_zero.mp f).resolve_left h3) with z | z
  · linear_combination z
  · exact (h9 (by linear_combination (B ^ 2 - 2 * B + 4) * z - hB)).elim

lemma algMinus {k : Type} [Field k] {r : k} (h2 : (2 : k) ≠ 0) (h : (4480 : k) ≠ 0)
    (a : r ^ 4 = 1) (b : (r - 1) ^ 4 = 16) : r = -1 := by
  have f : 2 * ((r + 1) * (2 * r ^ 2 - 5 * r + 7)) = 0 := by linear_combination a - b
  rcases mul_eq_zero.mp ((mul_eq_zero.mp f).resolve_left h2) with z | z
  · linear_combination z
  · exfalso
    have l : 15 * r + 85 = 0 := by
      linear_combination (4 * r ^ 2 + 10 * r + 11) * z - 8 * a
    exact h (by linear_combination 45 * z + (49 - 6 * r) * l)

include hn in
lemma ratioFour {X x Y y U u : K} (c₁ : U ^ 2 * (X * Y) = 1) (c₂ : u ^ 2 * (x * y) = 1)
    (hx : v (U ^ 3 * X + u ^ 3 * x) < v (U ^ 3 * X))
    (hy : v (U ^ 3 * Y + u ^ 3 * y) < v (U ^ 3 * Y))
    (h : v (x + 4 * X) < v X) : False := by
  obtain ⟨-, r4, bx, -, rx, -⟩ := ratio c₁ c₂ hx hy
  have hX : X ≠ 0 := by rintro rfl; simp at c₁
  have n4 : v (4 : K) = 1 := by simpa using hn 4 (by decide)
  have e := near_div hX (a := x) (b := -(4 * X)) (c := X) (by rwa [sub_neg_eq_add])
  have f : -(4 * X) / X = -4 := by field_simp
  rw [f] at e
  have m4 : v (-4 : K) ≤ 1 := by rw [v.map_neg]; exact n4.le
  have g := rs_near m4 e
  have four : rs v (4 : K) = 4 := by
    have : (4 : K) = 1 + 1 + 1 + 1 := by norm_num
    have o : v (1 : K) ≤ 1 := (map_one v).le
    rw [this, rs_add (v.map_add_le (v.map_add_le o o) o) o, rs_add (v.map_add_le o o) o,
      rs_add o o, rs_one]
    norm_num
  rw [rs_neg n4.le, four] at g
  rw [g] at rx
  have p := rs_nat hn 255 (by decide)
  apply p
  push_cast
  generalize rs v (u / U) = s at *
  linear_combination (-256 * (s ^ 8 + s ^ 4 + 1)) * r4 - (4 * s ^ 3 + 1) * (16 * s ^ 6 + 1) * rx

include hn in
lemma pairMass {X x Y y U u t M : K} (c₁ : U ^ 2 * (X * Y) = 1) (c₂ : u ^ 2 * (x * y) = 1)
    (c₃ : t ^ 2 * ((x - X) * (y - Y)) = 1)
    (hy : v (U ^ 3 * Y + u ^ 3 * y) < v (U ^ 3 * Y)) (o : v (Y + y) < v Y)
    (hd : v (t ^ 3 * (y - Y) - M * (U ^ 3 * Y)) < v (U ^ 3 * Y))
    (vM : v M = 1) (m4 : 4 * M = 1) : v (X + x) < v X := by
  have hY : Y ≠ 0 := by rintro rfl; simp at c₁
  have hU : U ≠ 0 := by rintro rfl; simp at c₁
  have hy0 : y ≠ 0 := by rintro rfl; simp at c₂
  have hu : u ≠ 0 := by rintro rfl; simp at c₂
  have hY' : U ^ 3 * Y ≠ 0 := mul_ne_zero (pow_ne_zero 3 hU) hY
  have one : v (1 : K) ≤ 1 := (map_one v).le
  have n16 : v (16 : K) = 1 := by simpa using hn 16 (by decide)
  have n2 : v (2 : K) = 1 := by simpa using hn 2 (by decide)
  have r2 : rs v (2 : K) = 2 := by
    rw [← one_add_one_eq_two, rs_add one one, rs_one, one_add_one_eq_two]
  have r4 : rs v (4 : K) = 4 := by
    have e : (4 : K) = 2 * 2 := by norm_num
    rw [e, rs_mul n2.le n2.le, r2]; norm_num
  have n4 : v (4 : K) = 1 := by simpa using hn 4 (by decide)
  have r16 : rs v (16 : K) = 16 := by
    have e : (16 : K) = 4 * 4 := by norm_num
    rw [e, rs_mul n4.le n4.le, r4]; norm_num
  have oe := near_neg hY o
  have be := le_of_near vmone.le oe
  have re := (rs_near vmone.le oe).trans rs_mone
  have b := near_neg hY' hy
  have rb := (rs_near vmone.le b).trans rs_mone
  have vb := le_of_near vmone.le b
  have ve : v (y / Y) = 1 := by
    refine le_antisymm be (le_of_not_gt fun l => ?_)
    rw [rs_zero l] at re
    norm_num at re
  have fy : u ^ 3 * y / (U ^ 3 * Y) = (u / U) ^ 3 * (y / Y) := by field_simp
  rw [fy] at vb rb
  have bB : v (u / U) ≤ 1 := by
    rw [map_mul, ve, mul_one] at vb
    exact (pow_le_one_iff' (by decide : 3 ≠ 0)).mp vb
  have pB3 : v ((u / U) ^ 3) ≤ 1 := (pow_le_one_iff' (by decide)).mpr bB
  rw [rs_mul pB3 be, rs_pow bB, re] at rb
  have d := near_div hY' hd
  have e1 : t ^ 3 * (y - Y) / (U ^ 3 * Y) = (t / U) ^ 3 * (y / Y - 1) := by field_simp
  have e2 : M * (U ^ 3 * Y) / (U ^ 3 * Y) = M := by field_simp
  rw [e1, e2] at d
  have rd := rs_near vM.le d
  have bd := le_of_near vM.le d
  have bw := vsub_le be one
  have vw : v (y / Y - 1) = 1 := by
    refine le_antisymm bw (le_of_not_gt fun l => ?_)
    have z := rs_zero l
    rw [rs_sub be one, re, rs_one] at z
    have k2 := rs_nat hn 2 (by decide)
    apply k2
    push_cast
    linear_combination -z
  have bA : v (t / U) ≤ 1 := by
    rw [map_mul, vw, mul_one] at bd
    exact (pow_le_one_iff' (by decide : 3 ≠ 0)).mp bd
  have pA3 : v ((t / U) ^ 3) ≤ 1 := (pow_le_one_iff' (by decide)).mpr bA
  rw [rs_mul pA3 bw, rs_pow bA, rs_sub be one, re, rs_one] at rd
  have ch : (t / U) ^ 2 * (1 - (u / U) ^ 2 * (y / Y)) * (y / Y - 1) = (u / U) ^ 2 * (y / Y) := by
    have hX : X = 1 / (U ^ 2 * Y) := by field_simp; linear_combination c₁
    have hx' : x = 1 / (u ^ 2 * y) := by field_simp; linear_combination c₂
    rw [hX, hx'] at c₃
    field_simp at c₃ ⊢
    linear_combination c₃
  have pA2 : v ((t / U) ^ 2) ≤ 1 := (pow_le_one_iff' two_ne_zero).mpr bA
  have pB2 : v ((u / U) ^ 2) ≤ 1 := (pow_le_one_iff' two_ne_zero).mpr bB
  have r := congrArg (rs v) ch
  rw [rs_mul (vmul_le pA2 (vsub_le one (vmul_le pB2 be))) bw,
    rs_mul pA2 (vsub_le one (vmul_le pB2 be)), rs_sub one (vmul_le pB2 be), rs_sub be one,
    rs_mul pB2 be, rs_pow bA, rs_pow bB, re, rs_one] at r
  have rm : 4 * rs v M = 1 := by
    have := congrArg (rs v) m4
    rwa [rs_mul n4.le vM.le, r4, rs_one] at this
  have k3 : (3 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    simpa using rs_nat hn 3 (by decide)
  have k9 : (9 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    simpa using rs_nat hn 9 (by decide)
  have B1 := algHalf k3 k9 (A := rs v (t / U)) (B := rs v (u / U)) (by linear_combination -rb)
    (by linear_combination (-4 : IsLocalRing.ResidueField v.valuationSubring) * rd - rm) (by linear_combination -r)
  have vu : v (u / U) = 1 := by
    refine le_antisymm bB (le_of_not_gt fun l => ?_)
    rw [rs_zero l] at B1
    exact zero_ne_one B1
  have pr : (u / U) ^ 2 * (y / Y) * (x / X) = 1 := by
    have hX : X ≠ 0 := by rintro rfl; simp at c₁
    field_simp
    linear_combination c₂ - c₁
  have vx : v (x / X) = 1 := by
    have := congrArg v pr
    rwa [map_mul, map_mul, map_pow, vu, ve, one_pow, one_mul, one_mul, map_one] at this
  have rp := congrArg (rs v) pr
  rw [rs_mul (vmul_le pB2 be) vx.le, rs_mul pB2 be, rs_pow bB, B1, re, rs_one] at rp
  exact ofRes (by rintro rfl; simp at c₁) vx.le (by linear_combination -rp)

include hn in
lemma coreMass {X x Y y U u t M : K} (c₁ : U ^ 2 * (X * Y) = 1) (c₂ : u ^ 2 * (x * y) = 1)
    (c₃ : t ^ 2 * ((x - X) * (y - Y)) = 1)
    (hx : v (U ^ 3 * X + u ^ 3 * x) < v (U ^ 3 * X))
    (hy : v (U ^ 3 * Y + u ^ 3 * y) < v (U ^ 3 * Y))
    (hd : v (t ^ 3 * (x - X) - M * (U ^ 3 * X)) < v (U ^ 3 * X))
    (vM : v M = 1) (m4 : 4 * M = 1) : v (X + x) < v X ∧ v (Y + y) < v Y := by
  obtain ⟨w, r4, bx, by', rx, ry⟩ := ratio c₁ c₂ hx hy
  have hX : X ≠ 0 := by rintro rfl; simp at c₁
  have hY : Y ≠ 0 := by rintro rfl; simp at c₁
  have hU : U ≠ 0 := by rintro rfl; simp at c₁
  have hX' : U ^ 3 * X ≠ 0 := mul_ne_zero (pow_ne_zero 3 hU) hX
  have one : v (1 : K) ≤ 1 := (map_one v).le
  have n2 : v (2 : K) = 1 := by simpa using hn 2 (by decide)
  have r2 : rs v (2 : K) = 2 := by
    rw [← one_add_one_eq_two, rs_add one one, rs_one, one_add_one_eq_two]
  have n4 : v (4 : K) = 1 := by simpa using hn 4 (by decide)
  have rr4 : rs v (4 : K) = 4 := by
    have e : (4 : K) = 2 * 2 := by norm_num
    rw [e, rs_mul n2.le n2.le, r2]; norm_num
  have n16 : v (16 : K) = 1 := by simpa using hn 16 (by decide)
  have r16 : rs v (16 : K) = 16 := by
    have e : (16 : K) = 4 * 4 := by norm_num
    rw [e, rs_mul n4.le n4.le, rr4]; norm_num
  have d := near_div hX' hd
  have e1 : t ^ 3 * (x - X) / (U ^ 3 * X) = (t / U) ^ 3 * (x / X - 1) := by field_simp
  have e2 : M * (U ^ 3 * X) / (U ^ 3 * X) = M := by field_simp
  rw [e1, e2] at d
  have rd := rs_near vM.le d
  have bd := le_of_near vM.le d
  have ch : ((t / U) ^ 3 * (x / X - 1)) ^ 2 * ((x / X - 1) * (y / Y - 1) ^ 3) = 1 := by
    have g : (t / U) ^ 2 * ((x / X - 1) * (y / Y - 1)) = 1 := by
      have f : (t / U) ^ 2 * ((x / X - 1) * (y / Y - 1)) =
          t ^ 2 * ((x - X) * (y - Y)) / (U ^ 2 * (X * Y)) := by field_simp
      rw [f, c₁, c₃, div_one]
    have g3 := congrArg (· ^ 3) g
    simp only [one_pow] at g3
    linear_combination g3
  have bw := vsub_le bx one
  have bz := vsub_le by' one
  have pz : v ((y / Y - 1) ^ 3) ≤ 1 := (pow_le_one_iff' (by decide)).mpr bz
  have p2 : v (((t / U) ^ 3 * (x / X - 1)) ^ 2) ≤ 1 := (pow_le_one_iff' two_ne_zero).mpr bd
  have r := congrArg (rs v) ch
  rw [rs_mul p2 (vmul_le bw pz), rs_mul bw pz, rs_pow bd, rd, rs_pow bz, rs_sub bx one,
    rs_sub by' one, rs_one] at r
  have nz : rs v (u / U) ^ 3 ≠ 0 := by
    intro z
    rw [z, zero_mul] at rx
    norm_num at rx
  have same : rs v (y / Y) = rs v (x / X) := mul_left_cancel₀ nz (ry.trans rx.symm)
  have val : rs v (x / X) = -rs v (u / U) := by
    apply mul_left_cancel₀ nz
    linear_combination rx + r4
  have rm : 4 * rs v M = 1 := by
    have := congrArg (rs v) m4
    rwa [rs_mul n4.le vM.le, rr4, rs_one] at this
  have k4480 : (4480 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    simpa using rs_nat hn 4480 (by decide)
  have k2 : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    simpa using rs_nat hn 2 (by decide)
  have R1 := algMinus k2 k4480 (r := rs v (x / X)) (by rw [val]; linear_combination r4) (by
    rw [same] at r
    linear_combination 16 * r - (4 * rs v M + 1) * (rs v (x / X) - 1) ^ 4 * rm)
  exact ⟨ofRes hX bx R1, ofRes hY by' (same.trans R1)⟩

include hn in
lemma threeEqual {P P' R Q Q' S t₁ t₂ t₃ : K}
    (c₁ : t₁ ^ 2 * (P * Q) = 1) (c₂ : t₂ ^ 2 * (P' * Q') = 1) (c₃ : t₃ ^ 2 * (R * S) = 1)
    (hs : P + P' + R = 0)
    (a₁ : v (t₂ ^ 3 * P' - t₁ ^ 3 * P) < v (t₁ ^ 3 * P))
    (a₂ : v (t₃ ^ 3 * R - t₁ ^ 3 * P) < v (t₁ ^ 3 * P))
    (b₁ : v (t₂ ^ 3 * Q' - t₁ ^ 3 * Q) < v (t₁ ^ 3 * Q))
    (b₂ : v (t₃ ^ 3 * S - t₁ ^ 3 * Q) < v (t₁ ^ 3 * Q)) : False := by
  have hP : P ≠ 0 := by rintro rfl; simp at c₁
  have flip {a b : K} (h : v (a - b) < v b) : v (b + -a) < v b := by
    rwa [← sub_eq_add_neg, v.map_sub_swap]
  have q (T R S : K) (c : T ^ 2 * (R * S) = 1) (a : v (T ^ 3 * R - t₁ ^ 3 * P) < v (t₁ ^ 3 * P))
      (b : v (T ^ 3 * S - t₁ ^ 3 * Q) < v (t₁ ^ 3 * Q)) :
      rs v (T / t₁) ^ 4 = 1 ∧ v (R / P) ≤ 1 ∧ rs v (R / P) = rs v (T / t₁) := by
    have c' : T ^ 2 * (-R * -S) = 1 := by linear_combination c
    obtain ⟨-, r4, bx, -, rx, -⟩ := ratio c₁ c' (by simpa only [mul_neg] using flip a)
      (by simpa only [mul_neg] using flip b)
    have e : R / P = -(-R / P) := by ring
    have nz : rs v (T / t₁) ^ 3 ≠ 0 := by
      intro z
      rw [z, zero_mul] at rx
      norm_num at rx
    refine ⟨r4, by rw [e, v.map_neg]; exact bx, ?_⟩
    rw [e, rs_neg bx]
    apply mul_left_cancel₀ nz
    linear_combination -rx - r4
  obtain ⟨r, bA, eA⟩ := q t₂ P' Q' c₂ a₁ b₁
  obtain ⟨s, bB, eB⟩ := q t₃ R S c₃ a₂ b₂
  have e : 1 + P' / P + R / P = 0 := by field_simp; rw [mul_zero]; exact hs
  have z := congrArg (rs v) e
  have one : v (1 : K) ≤ 1 := (map_one v).le
  rw [rs_add (v.map_add_le one bA) bB, rs_add one bA, rs_one, eA, eB,
    rs_zero (a := 0) (by rw [map_zero]; exact zero_lt_one)] at z
  exact algTri (by simpa using rs_nat hn 3 (by decide)) (by simpa using rs_nat hn 5 (by decide)) r s z

end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

lemma ms_unit {j : Fin 6} (h : j ≠ 5) : C (ms μ j) = 1 := by
  rw [ms, if_neg h, map_one]

namespace Sys

lemma v5 (h : Sys C μ L t x y) {i j k : Fin 6} (a : i ≠ j) (b : k ≠ 5) :
    v (x j - x i) < v (x k) ↔ Df v x i j < Df v x k 5 := by
  rw [h.d5]
  exact (lg_lt (h.xne a) (h.xz b)).symm

lemma v55 (h : Sys C μ L t x y) {i k : Fin 6} (a : i ≠ 5) (b : k ≠ 5) :
    v (x i) < v (x k) ↔ Df v x i 5 < Df v x k 5 := by
  rw [h.d5, h.d5]
  exact (lg_lt (h.xz a) (h.xz b)).symm

lemma two (h : Sys C μ L t x y) (g : Good v C μ L) {i j k : Fin 6} (hjk : j ≠ k)
    {E : K} (hE : E ≠ 0)
    (small : ∀ l, l ≠ i → l ≠ j → l ≠ k → 3 • Tl v t i l + Df v x i l < lg v E)
    (pos : i ≠ 5 → Df v x i 5 < lg v E) :
    v (C (ms μ j) * (t i j ^ 3 * (x j - x i)) + C (ms μ k) * (t i k ^ 3 * (x k - x i))) < v E := by
  classical
  let f := fun l => C (ms μ l) * (t i l ^ 3 * (x l - x i))
  have e : f j + f k = -(C L * x i) - ∑ l ∈ (Finset.univ.erase j).erase k, f l := by
    have a := Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
    have b := Finset.sum_erase_add (Finset.univ.erase j) f
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
    have c := h.fx i
    change ∑ l, f l = _ at c
    linear_combination a + b + c
  change v (f j + f k) < v E
  rw [e]
  apply v.map_sub_lt
  · rw [v.map_neg, map_mul, g.speed', one_mul]
    by_cases hi : i = 5
    · subst hi
      rw [h.x5, map_zero]
      exact zero_lt_iff.mpr (vne hE)
    · have p := pos hi
      rwa [h.d5, lg_lt (h.xz hi) hE] at p
  · apply v.map_sum_lt (vne hE)
    intro l hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    dsimp only [f]
    rw [vC g]
    by_cases li : l = i
    · subst li
      rw [sub_self, mul_zero, map_zero]
      exact zero_lt_iff.mpr (vne hE)
    · have s := small l li hl.2 hl.1
      rwa [← h.lgf (Ne.symm li), lg_lt (h.fne (Ne.symm li)) hE] at s

lemma near2 (h : Sys C μ L t x y) (g : Good v C μ L) {a : Fin 6} (ha : a ≠ 5)
    (pole : 0 < Df v x a 5 + Df v y a 5) (far : ∀ j, j ≠ a → Df v y a j = Df v y a 5) :
    ∃ j k, j ≠ a ∧ k ≠ a ∧ j ≠ k ∧ Df v x a j < -Df v y a 5 ∧ Df v x a k = Df v x a j ∧
      ∀ l, l ≠ a → Df v x a j ≤ Df v x a l := by
  classical
  obtain ⟨k, ka, hk⟩ := h.pdom g ha
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image (Finset.univ.erase a) (fun l => Df v x a l)
    ⟨k, Finset.mem_erase.mpr ⟨ka, Finset.mem_univ k⟩⟩
  have ja := Finset.ne_of_mem_erase hj
  have mn (l) (hl : l ≠ a) : Df v x a j ≤ Df v x a l :=
    hm l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
  have r1 := h.rel (v := v) ka.symm
  have r2 := h.rel (v := v) ja.symm
  have f1 := far k ka
  have f2 := far j ja
  have m := mn k ka
  have lt : Df v x a j < -Df v y a 5 := by grind
  obtain ⟨l, la, lj, hl⟩ := h.flip.fdom g ja.symm (fun _ => by grind)
  have r3 := h.rel (v := v) la.symm
  have f3 := far l la
  have m2 := mn l la
  exact ⟨j, l, ja, la, lj.symm, lt, by grind, mn⟩

lemma sizeSum {a b : K} (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (h : v (a + b) < v a) :
    v b = v a ∧ v (b - a) = v a := by
  have n2 : v (2 : K) = 1 := by simpa using hn 2 (by decide)
  constructor
  · have e : b = (a + b) + -a := by ring
    rw [e, v.map_add_eq_of_lt_right (by rwa [v.map_neg]), v.map_neg]
  · have e : b - a = (a + b) + -(2 * a) := by ring
    have s : v (-(2 * a)) = v a := by rw [v.map_neg, map_mul, n2, one_mul]
    rw [e, v.map_add_eq_of_lt_right (by rwa [s]), s]

lemma twoPoles (h : Sys C μ L t x y) (g : Good v C μ L) {a b : Fin 6} (ha : a ≠ 5) (hb : b ≠ 5)
    (hab : a ≠ b) (o : v (y a + y b) < v (y a))
    (pa : 0 < Df v x a 5 + Df v y a 5) (pb : 0 < Df v x b 5 + Df v y b 5)
    (low : ∀ j, j ≠ a → j ≠ b → j ≠ 5 → Df v y j 5 < Df v y a 5)
    (sep : ∀ j k, j ≠ a → j ≠ b → j ≠ 5 → k ≠ a → k ≠ b → k ≠ 5 → j ≠ k →
      -Df v y a 5 ≤ Df v x j k) : False := by
  obtain ⟨e1, e2⟩ := sizeSum g.nat o
  have yb : Df v y b 5 = Df v y a 5 := by
    rw [h.flip.d5, h.flip.d5]
    exact le_antisymm ((lg_le (h.flip.xz hb) (h.flip.xz ha)).mpr e1.le)
      ((lg_le (h.flip.xz ha) (h.flip.xz hb)).mpr e1.ge)
  have yab : Df v y a b = Df v y a 5 := by
    rw [h.flip.d5]
    exact le_antisymm ((lg_le (h.yne hab) (h.flip.xz ha)).mpr e2.le)
      ((lg_le (h.flip.xz ha) (h.yne hab)).mpr e2.ge)
  have fa (j) (ja : j ≠ a) : Df v y a j = Df v y a 5 := by
    by_cases jb : j = b
    · rw [jb, yab]
    by_cases j5 : j = 5
    · rw [j5]
    have l := low j ja jb j5
    have u1 := h.flip.um (v := v) ja.symm j5 ha
    have u2 := h.flip.um (v := v) ha (Ne.symm j5) ja.symm
    have s := Df_symm (v := v) y 5 j
    grind
  have fb (j) (jb : j ≠ b) : Df v y b j = Df v y b 5 := by
    by_cases ja : j = a
    · rw [ja, Df_symm, yab, yb]
    by_cases j5 : j = 5
    · rw [j5]
    have l := low j ja jb j5
    have u1 := h.flip.um (v := v) jb.symm j5 hb
    have u2 := h.flip.um (v := v) hb (Ne.symm j5) jb.symm
    have s := Df_symm (v := v) y 5 j
    grind
  -- a near body is not the centre, and two near bodies other than a, b coincide
  have n5 {i j : Fin 6} (p : 0 < Df v x i 5 + Df v y i 5) (yi : Df v y i 5 = Df v y a 5)
      (l : Df v x i j < -Df v y a 5) : j ≠ 5 := by
    rintro rfl
    grind
  have pick {i i' : Fin 6} (ii : i ≠ i') (hi : i ≠ 5) (yi : Df v y i 5 = Df v y a 5)
      (p : 0 < Df v x i 5 + Df v y i 5) (f : ∀ j, j ≠ i → Df v y i j = Df v y i 5)
      (ee : ∀ j, j ≠ i → j ≠ i' → j ≠ a ∧ j ≠ b) :
      ∃ k, k ≠ i ∧ k ≠ i' ∧ k ≠ 5 ∧ Df v x i k = Df v x i i' ∧
        Df v x i i' < -Df v y a 5 ∧ ∀ l, l ≠ i → Df v x i i' ≤ Df v x i l := by
    obtain ⟨j, k, ji, ki, jk, lt, e, mn⟩ := h.near2 g hi p f
    rw [yi] at lt
    have j5 := n5 p yi lt
    have k5 := n5 (j := k) p yi (by rw [e]; exact lt)
    by_cases j' : j = i'
    · subst j'
      exact ⟨k, ki, jk.symm, k5, e, lt, mn⟩
    by_cases k' : k = i'
    · subst k'
      exact ⟨j, ji, jk, j5, e.symm, by rw [e]; exact lt, fun l hl => by rw [e]; exact mn l hl⟩
    exfalso
    have q1 := ee j ji j'
    have q2 := ee k ki k'
    have s := sep j k q1.1 q1.2 j5 q2.1 q2.2 k5 jk
    have u := h.um (v := v) ji ki.symm jk
    have w := Df_symm (v := v) x j i
    grind
  obtain ⟨k, ka, kb, k5, ek, lt, mn⟩ := pick hab ha rfl pa fa (fun j p q => ⟨p, q⟩)
  obtain ⟨k', kb', ka', k5', ek', lt', mn'⟩ := pick hab.symm hb yb pb fb (fun j p q => ⟨q, p⟩)
  have sb := Df_symm (v := v) x a b
  have kk : k = k' := by
    by_contra ne
    have s := sep k k' ka kb k5 ka' kb' k5' ne
    have u := h.um (v := v) ka (Ne.symm ka') ne
    have u' := h.um (v := v) hab (Ne.symm kb') (Ne.symm ka')
    have w := Df_symm (v := v) x k a
    grind
  subst kk
  -- all remaining bodies are farther away
  have away {i i' : Fin 6} (yi : Df v y i 5 = Df v y a 5) (p : 0 < Df v x i 5 + Df v y i 5)
      (ek : Df v x i k = Df v x i i') (lt : Df v x i i' < -Df v y a 5)
      (mn : ∀ l, l ≠ i → Df v x i i' ≤ Df v x i l) (ki : k ≠ i)
      (f : ∀ j, j ≠ i → Df v y i j = Df v y i 5)
      (ee : ∀ j, j ≠ i → j ≠ i' → j ≠ a ∧ j ≠ b) (l : Fin 6) (li : l ≠ i) (lk : l ≠ k)
      (li' : l ≠ i') : 3 • Tl v t i l + Df v y i l < 3 • Tl v t i k + Df v y i k := by
    have r1 := h.rel (v := v) li.symm
    have r2 := h.rel (v := v) ki.symm
    have f1 := f l li
    have f2 := f k ki
    have m := mn l li
    have ne : Df v x i l ≠ Df v x i i' := by
      intro e
      have l5 := n5 (j := l) p yi (by rw [e]; exact lt)
      have q := ee l li li'
      have s := sep l k q.1 q.2 l5 ka kb k5 lk
      have u := h.um (v := v) li ki.symm lk
      have w := Df_symm (v := v) x l i
      grind
    grind
  have ba := h.flip.two g (i := a) (j := k) (k := b) kb (h.flip.fne ka.symm)
    (fun l la lk lb => by
      rw [h.flip.lgf ka.symm]
      exact away rfl pa ek lt mn ka fa (fun j p q => ⟨p, q⟩) l la lk lb)
    (fun _ => by
      rw [h.flip.lgf ka.symm]
      have r := h.rel (v := v) ka.symm
      have f := fa k ka
      grind)
  have bb := h.flip.two g (i := b) (j := k) (k := a) ka (h.flip.fne kb.symm)
    (fun l lb lk la => by
      rw [h.flip.lgf kb.symm]
      exact away yb pb ek' lt' mn' kb fb (fun j p q => ⟨q, p⟩) l lb lk la)
    (fun _ => by
      rw [h.flip.lgf kb.symm]
      have r := h.rel (v := v) kb.symm
      have f := fb k kb
      grind)
  rw [ms_unit k5, ms_unit hb, one_mul, one_mul] at ba
  rw [ms_unit k5, ms_unit ha, one_mul, one_mul] at bb
  have ykl : v (y k) < v (y a) := (h.flip.v55 k5 ha).mpr (low k ka kb k5)
  have yka : v (y a - y k) = v (y a) := v.map_sub_eq_of_lt_left ykl
  have n2 : v (2 : K) = 1 := by simpa using g.nat 2 (by decide)
  refine middle g.nat (P := x a - x k) (p := y a - y k) (Q := x b - x k) (q := y b - y k)
    (t₁ := t a k) (t₂ := t b k) (t₃ := t a b) ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination h.chord a k ka.symm
  · linear_combination h.chord b k kb.symm
  · linear_combination h.chord a b hab
  · have e1 : t a k ^ 3 * (y a - y k) + t a b ^ 3 * (y a - y k - (y b - y k)) =
        -(t a k ^ 3 * (y k - y a) + t a b ^ 3 * (y b - y a)) := by ring
    have e2 : t a k ^ 3 * (y a - y k) = -(t a k ^ 3 * (y k - y a)) := by ring
    rw [e1, e2, v.map_neg, v.map_neg]
    exact ba
  · have e1 : t b k ^ 3 * (y b - y k) + t a b ^ 3 * (y b - y k - (y a - y k)) =
        -(t b k ^ 3 * (y k - y b) + t b a ^ 3 * (y a - y b)) := by rw [h.symm b a]; ring
    have e2 : t b k ^ 3 * (y b - y k) = -(t b k ^ 3 * (y k - y b)) := by ring
    rw [e1, e2, v.map_neg, v.map_neg]
    exact bb
  · rw [yka]
    have e : y a - y k + (y b - y k) = (y a + y b) - 2 * y k := by ring
    rw [e]
    exact v.map_sub_lt o (by rwa [map_mul, n2, one_mul])

end Sys
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}
namespace Sys

lemma noFour (h : Sys C μ L t x y) (g : Good v C μ L) {a b : Fin 6} (ha : a ≠ 5) (hb : b ≠ 5)
    (hab : a ≠ b) (o : v (x b + 4 * x a) < v (x a))
    (sx : ∀ l, l ≠ 5 → l ≠ a → l ≠ b →
      3 • Tl v t 5 l + Df v x 5 l < 3 • Tl v t 5 a + Df v x 5 a)
    (sy : ∀ l, l ≠ 5 → l ≠ a → l ≠ b →
      3 • Tl v t 5 l + Df v y 5 l < 3 • Tl v t 5 a + Df v y 5 a) : False := by
  have bx := h.two g hab (h.fne ha.symm) (i := 5) (fun l l5 la lb => by
    rw [h.lgf ha.symm]; exact sx l l5 la lb) (fun q => (q rfl).elim)
  have by' := h.flip.two g hab (h.flip.fne ha.symm) (i := 5) (fun l l5 la lb => by
    rw [h.flip.lgf ha.symm]; exact sy l l5 la lb) (fun q => (q rfl).elim)
  rw [ms_unit ha, ms_unit hb, one_mul, one_mul, h.x5, sub_zero, sub_zero] at bx
  rw [ms_unit ha, ms_unit hb, one_mul, one_mul, h.y5, sub_zero, sub_zero] at by'
  have ca := h.chord 5 a ha.symm
  have cb := h.chord 5 b hb.symm
  rw [h.x5, h.y5, sub_zero, sub_zero] at ca cb
  exact ratioFour g.nat ca cb bx by' o

lemma fourOne (h : Sys C μ L t x y) (g : Good v C μ L) {a s : Fin 6} (ha : a ≠ 5) (hs : s ≠ 5)
    (has : a ≠ s) (near : ∀ i, i ≠ s → i ≠ 5 → i ≠ a → Df v x a i < Df v x a 5)
    {θ : Additive Γˣ} (ts : Df v y s 5 ≤ θ)
    (sep : ∀ i j, i ≠ s → i ≠ 5 → j ≠ s → j ≠ 5 → i ≠ j → θ < Df v y i j) : False := by
  classical
  have xa := h.xz ha
  have n4 : v (4 : K) = 1 := by simpa using g.nat 4 (by decide)
  let U := ((Finset.univ : Finset (Fin 6)).erase 5).erase s
  have near' (i) (is : i ≠ s) (i5 : i ≠ 5) : v (x i - x a) < v (x a) := by
    by_cases ia : i = a
    · rw [ia, sub_self, map_zero]; exact zero_lt_iff.mpr (vne xa)
    · exact (h.v5 (Ne.symm ia) ha).mpr (near i is i5 ia)
  have o : v (x s + 4 * x a) < v (x a) := by
    have c : U.card = 4 := by
      have m : s ∈ (Finset.univ : Finset (Fin 6)).erase 5 :=
        Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩
      rw [Finset.card_erase_of_mem m, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rfl
    have e : x s + 4 * x a = -∑ i ∈ U, (x i - x a) := by
      have p := h.sx
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (5 : Fin 6)),
        ← Finset.sum_erase_add _ _ (show s ∈ (Finset.univ : Finset (Fin 6)).erase 5 from
          Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩), h.x5] at p
      rw [Finset.sum_sub_distrib, Finset.sum_const, c, nsmul_eq_mul]
      push_cast
      linear_combination p
    rw [e, v.map_neg]
    apply v.map_sum_lt (vne xa)
    intro i hi
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    exact near' i hi.1 hi.2
  have vxs : v (x s) = v (x a) := by
    have e : x s = (x s + 4 * x a) + -(4 * x a) := by ring
    have q : v (-(4 * x a)) = v (x a) := by rw [v.map_neg, map_mul, n4, one_mul]
    rw [e, v.map_add_eq_of_lt_right (by rwa [q]), q]
  have xs : Df v x s 5 = Df v x a 5 := by
    rw [h.d5, h.d5]
    exact le_antisymm ((lg_le (h.xz hs) xa).mpr vxs.le) ((lg_le xa (h.xz hs)).mpr vxs.ge)
  have xi (i) (i5 : i ≠ 5) : Df v x 5 i = Df v x a 5 := by
    rw [Df_symm]
    by_cases is : i = s
    · rw [is, xs]
    by_cases ia : i = a
    · rw [ia]
    have n := near i is i5 ia
    have u1 := h.um (v := v) ia ha i5
    have u2 := h.um (v := v) (Ne.symm ia) i5 ha
    have s := Df_symm (v := v) x i a
    grind
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image (Finset.univ.erase (5 : Fin 6))
    (fun l => Df v y l 5) ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
  have b5 := Finset.ne_of_mem_erase hb
  have mn (l) (hl : l ≠ 5) : Df v y b 5 ≤ Df v y l 5 :=
    hm l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
  obtain ⟨k, k5, kb, hk⟩ := h.fdom g b5.symm (fun q => (q rfl).elim)
  have two (p q : Fin 6) (ps : p ≠ s) (p5 : p ≠ 5) (qs : q ≠ s) (q5 : q ≠ 5) (pq : p ≠ q)
      (a : Df v y p 5 ≤ θ) (b : Df v y q 5 ≤ θ) : False := by
    have s := sep p q ps p5 qs q5 pq
    have u := h.flip.um (v := v) p5 (Ne.symm q5) pq
    have w := Df_symm (v := v) y 5 q
    grind
  have yk : Df v y k 5 = Df v y b 5 := by
    have r1 := h.rel (v := v) b5.symm
    have r2 := h.rel (v := v) k5.symm
    have e1 := xi b b5
    have e2 := xi k k5
    have m := mn k k5
    have w1 := Df_symm (v := v) y 5 b
    have w2 := Df_symm (v := v) y 5 k
    grind
  have ms := mn s hs
  obtain ⟨i, i5, is, yi⟩ : ∃ i, i ≠ 5 ∧ i ≠ s ∧ Df v y i 5 = Df v y b 5 ∧ Df v y s 5 = Df v y b 5 := by
    by_cases bs : b = s
    · subst bs
      exact ⟨k, k5, kb, yk, rfl⟩
    by_cases ks : k = s
    · subst ks
      exact ⟨b, b5, bs, rfl, yk⟩
    exact (two b k bs b5 ks k5 (Ne.symm kb) (ms.trans ts) (yk.le.trans (ms.trans ts))).elim
  have big (l) (l5 : l ≠ 5) (li : l ≠ i) (ls : l ≠ s) : Df v y i 5 < Df v y l 5 := by
    by_contra c
    push Not at c
    exact two l i ls l5 is i5 li (c.trans ((yi.1.le.trans ms).trans ts))
      ((yi.1.le.trans ms).trans ts)
  apply h.noFour g i5 hs is
  · have e : x s + 4 * x i = (x s + 4 * x a) + 4 * (x i - x a) := by ring
    have n := near' i is i5
    have vi : v (x i) = v (x a) := by
      have e : x i = (x i - x a) + x a := by ring
      rw [e, v.map_add_eq_of_lt_right n]
    rw [e, vi]
    exact v.map_add_lt o (by rwa [map_mul, n4, one_mul])
  · intro l l5 li ls
    have r1 := h.rel (v := v) l5.symm
    have r2 := h.rel (v := v) i5.symm
    have e1 := xi l l5
    have e2 := xi i i5
    have m := big l l5 li ls
    have w1 := Df_symm (v := v) y 5 l
    have w2 := Df_symm (v := v) y 5 i
    grind
  · intro l l5 li ls
    have r1 := h.rel (v := v) l5.symm
    have r2 := h.rel (v := v) i5.symm
    have e1 := xi l l5
    have e2 := xi i i5
    have m := big l l5 li ls
    have w1 := Df_symm (v := v) y 5 l
    have w2 := Df_symm (v := v) y 5 i
    grind

lemma poles (h : Sys C μ L t x y) {a : Fin 6} (ha : a ≠ 5)
    (p : 0 < Df v x a 5 + Df v y a 5) : ∃ b, b ≠ 5 ∧ b ≠ a ∧ 0 < Df v x b 5 + Df v y b 5 := by
  classical
  have lp (i) (i5 : i ≠ 5) : Df v x i 5 + Df v y i 5 = lg v (x i * y i) := by
    rw [h.d5, h.flip.d5, lg_mul (h.xz i5) (h.flip.xz i5)]
  have nz (i) (i5 : i ≠ 5) : x i * y i ≠ 0 := mul_ne_zero (h.xz i5) (h.flip.xz i5)
  have big (i) (i5 : i ≠ 5) : 0 < Df v x i 5 + Df v y i 5 ↔ 1 < v (x i * y i) := by
    rw [lp i i5, ← lg_one (v := v), lg_lt one_ne_zero (nz i i5), map_one]
  by_contra bad
  push Not at bad
  have e : x a * y a = 1 - ∑ i ∈ Finset.univ.erase a, x i * y i := by
    have q := h.inertia
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at q
    linear_combination q
  have s : v (x a * y a) ≤ 1 := by
    rw [e]
    apply vsub_le (map_one v).le
    apply v.map_sum_le
    intro i hi
    have ia := Finset.ne_of_mem_erase hi
    by_cases i5 : i = 5
    · rw [i5, h.x5, zero_mul, map_zero]; exact zero_le
    · exact not_lt.mp (fun q => (bad i i5 ia).not_gt ((big i i5).mpr q))
  exact ((big a ha).mp p).not_ge s

end Sys
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators

/-- Five labels exhausting the outer bodies. -/
def Lab (a b c d e : Fin 6) : Prop := [a, b, c, d, e, 5].Nodup

namespace Lab
variable {a b c d e : Fin 6}

lemma cov (L : Lab a b c d e) (i : Fin 6) :
    i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = 5 := by
  have c6 : ([a, b, c, d, e, 5] : List (Fin 6)).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup L]
    rfl
  have m : i ∈ ([a, b, c, d, e, 5] : List (Fin 6)).toFinset := by rw [c6]; exact Finset.mem_univ i
  simpa using m

lemma ne (L : Lab a b c d e) : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ 5) ∧
    (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ 5) ∧ (c ≠ d ∧ c ≠ e ∧ c ≠ 5) ∧ (d ≠ e ∧ d ≠ 5) ∧ e ≠ 5 := by
  unfold Lab at L
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at L
  tauto

lemma mk' (h : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ 5) ∧
    (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ 5) ∧ (c ≠ d ∧ c ≠ e ∧ c ≠ 5) ∧ (d ≠ e ∧ d ≠ 5) ∧ e ≠ 5) :
    Lab a b c d e := by
  unfold Lab
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
  simp only [List.nodup_nil, not_false_eq_true, and_true]
  tauto

lemma s1 (L : Lab a b c d e) : Lab b a c d e := by
  have := L.ne; apply mk'; simp only [ne_comm] at *; tauto
lemma s2 (L : Lab a b c d e) : Lab a c b d e := by
  have := L.ne; apply mk'; simp only [ne_comm] at *; tauto
lemma s3 (L : Lab a b c d e) : Lab a b d c e := by
  have := L.ne; apply mk'; simp only [ne_comm] at *; tauto
lemma s4 (L : Lab a b c d e) : Lab a b c e d := by
  have := L.ne; apply mk'; simp only [ne_comm] at *; tauto

lemma sum {M : Type} [AddCommMonoid M] (L : Lab a b c d e) (f : Fin 6 → M) :
    ∑ i, f i = f a + (f b + (f c + (f d + (f e + f 5)))) := by
  have c6 : ([a, b, c, d, e, 5] : List (Fin 6)).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup L]
    rfl
  rw [← c6, List.sum_toFinset _ L]
  simp

lemma two : ∀ a b : Fin 6, a ≠ b → a ≠ 5 → b ≠ 5 → ∃ c d e, Lab a b c d e := by
  unfold Lab
  decide
end Lab

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

lemma lg_inv {a : K} (ha : a ≠ 0) : lg v a⁻¹ = -lg v a := by
  have e := lg_mul (v := v) ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, lg_one] at e
  exact eq_neg_of_add_eq_zero_right e.symm

/-- Body a is a unit, and no coordinate or force on the first axis exceeds its coordinate. -/
structure Near (v : Valuation K Γ) (t : Fin 6 → Fin 6 → K) (x : Fin 6 → K) (a : Fin 6) : Prop where
  unit : a ≠ 5
  pos : ∀ i, i ≠ 5 → Df v x i 5 ≤ Df v x a 5
  force : ∀ i j, i ≠ j → 3 • Tl v t i j + Df v x i j ≤ Df v x a 5

namespace Near
variable {o : Fin 6}

lemma dx (N : Near v t x o) (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) :
    Df v x i j ≤ Df v x o 5 := by
  by_cases hi : i = 5
  · subst hi; rw [Df_symm]; exact N.pos j hij.symm
  by_cases hj : j = 5
  · subst hj; exact N.pos i hi
  have u := h.um (v := v) hi (Ne.symm hj) hij
  have s := Df_symm (v := v) x 5 j
  have p := N.pos i hi
  have q := N.pos j hj
  grind

lemma dy (N : Near v t x o) (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j) :
    -Df v x o 5 ≤ Df v y i j ∧ (Df v x i j < Df v x o 5 → -Df v x o 5 < Df v y i j) := by
  have r := h.rel (v := v) hij
  have f := N.force i j hij
  have d := N.dx h hij
  constructor
  · grind
  · intro l; grind

lemma gy (N : Near v t x o) (h : Sys C μ L t x y) {i j : Fin 6} (hij : i ≠ j)
    (e : Df v x i j = Df v x o 5) : 3 • Tl v t i j + Df v y i j ≤ -Df v x o 5 := by
  have r := h.rel (v := v) hij
  have f := (N.dy h hij).1
  grind

lemma ysum (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) (S : Finset (Fin 6))
    (far : ∀ i ∈ S, ∀ j, j ∉ S → Df v x i j = Df v x o 5) :
    v (∑ i ∈ S, C (ms μ i) * y i) ≤ v (x o)⁻¹ := by
  have e := h.flip.group S
  have b : v (∑ i ∈ S, ∑ j ∈ Sᶜ, C (ms μ i) * (C (ms μ j) * (t i j ^ 3 * (y j - y i)))) ≤
      v (x o)⁻¹ := by
    apply v.map_sum_le
    intro i hi
    apply v.map_sum_le
    intro j hj
    have hj' := Finset.mem_compl.mp hj
    have ij : i ≠ j := by rintro rfl; exact hj' hi
    rw [Sys.vC g, Sys.vC g, ← lg_le (h.flip.fne ij) (inv_ne_zero (h.xz N.unit)), h.flip.lgf ij,
      lg_inv (h.xz N.unit), ← h.d5]
    exact N.gy h ij (far i hi j hj')
  rwa [e, v.map_neg, map_mul, g.speed', one_mul] at b

lemma xsum (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) (S : Finset (Fin 6))
    (far : ∀ i ∈ S, ∀ j, j ∉ S → 3 • Tl v t i j + Df v x i j < Df v x o 5) :
    v (∑ i ∈ S, C (ms μ i) * x i) < v (x o) := by
  have e := h.group S
  have b : v (∑ i ∈ S, ∑ j ∈ Sᶜ, C (ms μ i) * (C (ms μ j) * (t i j ^ 3 * (x j - x i)))) <
      v (x o) := by
    apply v.map_sum_lt (vne (h.xz N.unit))
    intro i hi
    apply v.map_sum_lt (vne (h.xz N.unit))
    intro j hj
    have hj' := Finset.mem_compl.mp hj
    have ij : i ≠ j := by rintro rfl; exact hj' hi
    rw [Sys.vC g, Sys.vC g, ← lg_lt (h.fne ij) (h.xz N.unit), h.lgf ij, ← h.d5]
    exact far i hi j hj'
  rwa [e, v.map_neg, map_mul, g.speed', one_mul] at b

lemma vy (N : Near v t x o) (h : Sys C μ L t x y) {i : Fin 6} (hi : i ≠ 5) :
    v (y i) ≤ v (x o)⁻¹ ↔ Df v y i 5 ≤ -Df v x o 5 := by
  rw [h.flip.d5, h.d5, ← lg_inv (h.xz N.unit)]
  exact (lg_le (h.flip.xz hi) (inv_ne_zero (h.xz N.unit))).symm

lemma single (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {i : Fin 6} (hi : i ≠ 5)
    (far : ∀ j, j ≠ i → Df v x i j = Df v x o 5) : Df v y i 5 = -Df v x o 5 := by
  have s := N.ysum h g {i} (fun k hk j hj => by
    rw [Finset.mem_singleton] at hk hj
    subst hk
    exact far j hj)
  rw [Finset.sum_singleton, Sys.vC g] at s
  exact le_antisymm ((N.vy h hi).mp s) (N.dy h hi).1

lemma pair (N : Near v t x o) (h : Sys C μ L t x y) {i j : Fin 6} (hi : i ≠ 5)
    (hj : j ≠ 5) (hij : i ≠ j) (near : Df v x i j < Df v x o 5) (s : v (y i + y j) ≤ v (x o)⁻¹) :
    -Df v x o 5 < Df v y i 5 ∧ Df v y j 5 = Df v y i 5 ∧ v (y i + y j) < v (y i) := by
  have d := (N.dy h hij).2 near
  have u := h.flip.um (v := v) hi (Ne.symm hj) hij
  have w := Df_symm (v := v) y 5 j
  have big {i j : Fin 6} (hi : i ≠ 5) (hj : j ≠ 5) (s : v (y i + y j) ≤ v (x o)⁻¹)
      (b : -Df v x o 5 < Df v y i 5) : Df v y j 5 = Df v y i 5 ∧ v (y i + y j) < v (y i) := by
    have b' : v (x o)⁻¹ < v (y i) := by
      rw [h.flip.d5, h.d5, ← lg_inv (h.xz N.unit)] at b
      exact (lg_lt (inv_ne_zero (h.xz N.unit)) (h.flip.xz hi)).mp b
    have l := s.trans_lt b'
    have e : y j = (y i + y j) + -y i := by ring
    have q : v (y j) = v (y i) := by
      rw [e, v.map_add_eq_of_lt_right (by rwa [v.map_neg]), v.map_neg]
    refine ⟨?_, l⟩
    rw [h.flip.d5, h.flip.d5]
    exact le_antisymm ((lg_le (h.flip.xz hj) (h.flip.xz hi)).mpr q.le)
      ((lg_le (h.flip.xz hi) (h.flip.xz hj)).mpr q.ge)
  by_cases b : -Df v x o 5 < Df v y i 5
  · exact ⟨b, big hi hj s b⟩
  · have b' : -Df v x o 5 < Df v y j 5 := by grind
    have q := (big hj hi (by rwa [add_comm]) b').1
    grind

lemma centre (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {i : Fin 6} (hi : i ≠ 5)
    (ci : Df v x i 5 = Df v x o 5) (yi : Df v y i 5 = -Df v x o 5) :
    ∃ k, k ≠ 5 ∧ k ≠ i ∧ 3 • Tl v t 5 k + Df v x 5 k = Df v x o 5 ∧
      (Df v x k 5 = Df v x o 5 → Df v y k 5 = -Df v x o 5) := by
  obtain ⟨k, k5, ki, le⟩ := h.fdom g hi.symm (fun q => (q rfl).elim)
  have r := h.rel (v := v) hi.symm
  have r' := h.rel (v := v) k5.symm
  have a1 := Df_symm (v := v) x 5 i
  have a2 := Df_symm (v := v) y 5 i
  have a3 := Df_symm (v := v) x 5 k
  have a4 := Df_symm (v := v) y 5 k
  have f := N.force 5 k k5.symm
  refine ⟨k, k5, ki, by grind, fun e => by grind⟩

end Near
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

lemma multNe {p s : K} {n : ℕ} (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (n0 : n ≠ 0)
    (h : v (s - n * p) < v p) : v s = v p := by
  have e : s = (s - n * p) + n * p := by ring
  have q : v ((n : K) * p) = v p := by rw [map_mul, hn n n0, one_mul]
  rw [e, v.map_add_eq_of_lt_right (by rwa [q]), q]

lemma twoNe {p q : K} (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (h : v (q - p) < v p) :
    v (p + q) = v p := by
  apply multNe (n := 2) hn (by decide)
  have e : p + q - (2 : ℕ) * p = q - p := by push_cast; ring
  rwa [e]

lemma threeNe {p q r : K} (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (h : v (q - p) < v p)
    (h' : v (r - p) < v p) : v (p + (q + r)) = v p := by
  apply multNe (n := 3) hn (by decide)
  have e : p + (q + r) - (3 : ℕ) * p = (q - p) + (r - p) := by push_cast; ring
  rw [e]
  exact v.map_add_lt h h'

lemma fiveNe {p q r s w : K} (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (h : v (q - p) < v p)
    (h' : v (r - p) < v p) (h'' : v (s - p) < v p) (h''' : v (w - p) < v p) :
    v (p + (q + (r + (s + w)))) = v p := by
  apply multNe (n := 5) hn (by decide)
  have e : p + (q + (r + (s + w))) - (5 : ℕ) * p =
      (q - p) + (r - p) + ((s - p) + (w - p)) := by push_cast; ring
  rw [e]
  exact v.map_add_lt (v.map_add_lt h h') (v.map_add_lt h'' h''')

namespace Sys
lemma gsum (h : Sys C μ L t x y) (g : Good v C μ L) (S : Finset (Fin 6)) {E : K} (hE : E ≠ 0)
    (far : ∀ i ∈ S, ∀ j, j ∉ S → 3 • Tl v t i j + Df v x i j < lg v E) :
    v (∑ i ∈ S, C (ms μ i) * x i) < v E := by
  have e := h.group S
  have b : v (∑ i ∈ S, ∑ j ∈ Sᶜ, C (ms μ i) * (C (ms μ j) * (t i j ^ 3 * (x j - x i)))) < v E := by
    apply v.map_sum_lt (vne hE)
    intro i hi
    apply v.map_sum_lt (vne hE)
    intro j hj
    have hj' := Finset.mem_compl.mp hj
    have ij : i ≠ j := by rintro rfl; exact hj' hi
    rw [Sys.vC g, Sys.vC g, ← lg_lt (h.fne ij) hE, h.lgf ij]
    exact far i hi j hj'
  rwa [e, v.map_neg, map_mul, g.speed', one_mul] at b

lemma sums (h : Sys C μ L t x y) {a b c d e : Fin 6} (N : Lab a b c d e) :
    x a + (x b + (x c + (x d + x e))) = 0 := by
  have p := h.sx
  rw [N.sum, h.x5, add_zero] at p
  exact p
end Sys

namespace Near
variable {o : Fin 6}

/-- Closeness on the first axis relative to the largest coordinate. -/
def Nr (v : Valuation K Γ) (x : Fin 6 → K) (o i j : Fin 6) : Prop :=
  i = j ∨ Df v x i j < Df v x o 5

lemma nsym {i j : Fin 6} (n : Nr v x o i j) : Nr v x o j i := by
  rcases n with rfl | n
  · exact Or.inl rfl
  · exact Or.inr (by rwa [Df_symm])

lemma ntr (h : Sys C μ L t x y) {i j k : Fin 6} (n : Nr v x o i j) (m : Nr v x o j k) :
    Nr v x o i k := by
  by_cases ik : i = k
  · exact Or.inl ik
  rcases n with rfl | n
  · exact m
  rcases m with rfl | m
  · exact Or.inr n
  by_cases ij : i = j
  · subst ij; exact Or.inr m
  by_cases jk : j = k
  · subst jk; exact Or.inr n
  exact Or.inr ((h.um ij jk ik).trans_lt (max_lt n m))

lemma nfar (N : Near v t x o) (h : Sys C μ L t x y) {i j : Fin 6} (n : ¬Nr v x o i j) :
    Df v x i j = Df v x o 5 := by
  unfold Nr at n
  push Not at n
  exact le_antisymm (N.dx h n.1) n.2

lemma nlt {i j : Fin 6} (n : Nr v x o i j) (ij : i ≠ j) : Df v x i j < Df v x o 5 :=
  n.resolve_left ij

lemma cls (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) (a : Fin 6)
    (S : Finset (Fin 6)) (iff : ∀ i, i ∈ S ↔ Nr v x o a i) :
    v (∑ i ∈ S, C (ms μ i) * y i) ≤ v (x o)⁻¹ :=
  N.ysum h g S fun i hi j hj => N.nfar h fun n =>
    hj ((iff j).mpr (ntr h ((iff i).mp hi) n))

lemma solo (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {i : Fin 6} (hi : i ≠ 5)
    (n : ∀ j, j ≠ i → ¬Nr v x o i j) : Df v y i 5 = -Df v x o 5 :=
  N.single h g hi fun j hj => N.nfar h (n j hj)

lemma duo (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {a b : Fin 6} (ha : a ≠ 5)
    (hb : b ≠ 5) (ab : a ≠ b) (n : Nr v x o a b)
    (out : ∀ j, j ≠ a → j ≠ b → ¬Nr v x o a j) :
    -Df v x o 5 < Df v y a 5 ∧ Df v y b 5 = Df v y a 5 ∧ v (y a + y b) < v (y a) := by
  have s := N.cls h g a {a, b} (fun i => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact n
    · intro m
      by_contra c
      push Not at c
      exact out i c.1 c.2 m)
  rw [Finset.sum_pair ab, ms_unit ha, ms_unit hb, one_mul, one_mul] at s
  exact N.pair h ha hb ab (nlt n ab) s

lemma p2111 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {a b c d e : Fin 6}
    (l : Lab a b c d e) (n : Nr v x o a b) (n5 : ¬Nr v x o a 5)
    (oc : ∀ j, j ≠ c → ¬Nr v x o c j) (od : ∀ j, j ≠ d → ¬Nr v x o d j)
    (oe : ∀ j, j ≠ e → ¬Nr v x o e j) : False := by
  obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  obtain ⟨big, eq, lt⟩ := N.duo h g a5 b5 ab n (fun j ja jb m => by
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ja rfl
    · exact jb rfl
    · exact oc a ac (nsym m)
    · exact od a ad (nsym m)
    · exact oe a ae (nsym m)
    · exact n5 m)
  have pa := N.nfar h n5
  have pb := N.nfar h (fun m : Nr v x o b 5 => n5 (ntr h n m))
  have sg (j) (ja : j ≠ a) (jb : j ≠ b) (j5 : j ≠ 5) : ∀ k, k ≠ j → ¬Nr v x o j k := by
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (ja rfl).elim
    · exact (jb rfl).elim
    · exact oc
    · exact od
    · exact oe
    · exact (j5 rfl).elim
  refine h.twoPoles g a5 b5 ab lt (by grind) (by grind) ?_ ?_
  · intro j ja jb j5
    rw [N.solo h g j5 (sg j ja jb j5)]
    exact big
  · intro j k ja jb j5 ka kb k5 jk
    rw [N.nfar h (sg j ja jb j5 k jk.symm)]
    grind

lemma p221 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {a b c d e : Fin 6}
    (l : Lab a b c d e) (n : Nr v x o a b) (n5 : ¬Nr v x o a 5) (m : Nr v x o c d)
    (m5 : ¬Nr v x o c 5) (ac' : ¬Nr v x o a c) (oe : ∀ j, j ≠ e → ¬Nr v x o e j) : False := by
  obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  obtain ⟨big, eq, -⟩ := N.duo h g a5 b5 ab n (fun j ja jb q => by
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ja rfl
    · exact jb rfl
    · exact ac' q
    · exact ac' (ntr h q (nsym m))
    · exact oe a ae (nsym q)
    · exact n5 q)
  obtain ⟨big', eq', -⟩ := N.duo h g c5 d5 cd m (fun j ja jb q => by
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ac' (nsym q)
    · exact ac' (ntr h n (nsym q))
    · exact ja rfl
    · exact jb rfl
    · exact oe c ce (nsym q)
    · exact m5 q)
  have pa := N.nfar h n5
  have pb := N.nfar h (fun q : Nr v x o b 5 => n5 (ntr h n q))
  have pc := N.nfar h m5
  have pd := N.nfar h (fun q : Nr v x o d 5 => m5 (ntr h m q))
  obtain ⟨k, k5, ke, -, im⟩ := N.centre h g e5 (N.nfar h (oe 5 e5.symm)) (N.solo h g e5 oe)
  rcases l.cov k with rfl|rfl|rfl|rfl|rfl|rfl
  · have := im pa; grind
  · have := im pb; grind
  · have := im pc; grind
  · have := im pd; grind
  · exact ke rfl
  · exact k5 rfl

lemma vx (h : Sys C μ L t x y) (N : Near v t x o) {a i : Fin 6} (ha : a ≠ 5)
    (pa : Df v x a 5 = Df v x o 5) (n : Nr v x o a i) : v (x i - x a) < v (x a) := by
  by_cases ai : a = i
  · subst ai; rw [sub_self, map_zero]; exact zero_lt_iff.mpr (vne (h.xz ha))
  · rw [h.v5 ai ha, pa]; exact nlt n ai

lemma vtop (h : Sys C μ L t x y) (N : Near v t x o) {a : Fin 6} (ha : a ≠ 5)
    (pa : Df v x a 5 = Df v x o 5) : v (x a) = v (x o) := by
  rw [h.d5, h.d5] at pa
  exact v_eq (h.xz ha) (h.xz N.unit) pa

lemma p311 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {a b c d e : Fin 6}
    (l : Lab a b c d e) (n : Nr v x o a b) (n' : Nr v x o a c) (n5 : ¬Nr v x o a 5)
    (od : ∀ j, j ≠ d → ¬Nr v x o d j)
    (oe : ∀ j, j ≠ e → ¬Nr v x o e j) : False := by
  have key {a b c : Fin 6} (l : Lab a b c d e) (n : Nr v x o a b) (n' : Nr v x o a c)
      (n5 : ¬Nr v x o a 5) (ya : Df v y a 5 = -Df v x o 5)
      (s : v (y a + (y b + y c)) ≤ v (x o)⁻¹) : False := by
    obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
    have s' : v (y b + y c) ≤ v (x o)⁻¹ := by
      have e : y b + y c = (y a + (y b + y c)) - y a := by ring
      rw [e]
      exact (v.map_sub _ _).trans (max_le s ((N.vy h a5).mpr ya.le))
    have nbc := ntr h (nsym n) n'
    obtain ⟨big, eq, lt⟩ := N.pair h b5 c5 bc (nlt nbc bc) s'
    have pb := N.nfar h (fun q : Nr v x o b 5 => n5 (ntr h n q))
    have pc := N.nfar h (fun q : Nr v x o c 5 => n5 (ntr h n' q))
    refine h.twoPoles g b5 c5 bc lt (by grind) (by grind) ?_ ?_
    · intro j jb jc j5
      rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · grind
      · exact (jb rfl).elim
      · exact (jc rfl).elim
      · rw [N.solo h g j5 od]; exact big
      · rw [N.solo h g j5 oe]; exact big
      · exact (j5 rfl).elim
    · intro j k jb jc j5 kb kc k5 jk
      have w : Df v x j k = Df v x o 5 := by
        by_cases jd : j = d
        · subst jd; exact N.nfar h (od k jk.symm)
        by_cases je : j = e
        · subst je; exact N.nfar h (oe k jk.symm)
        by_cases kd : k = d
        · subst kd; rw [Df_symm]; exact N.nfar h (od j jk)
        by_cases ke : k = e
        · subst ke; rw [Df_symm]; exact N.nfar h (oe j jk)
        exfalso
        rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
        rcases l.cov k with rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
      grind
  obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  have nS : a ∉ ({b, c} : Finset (Fin 6)) := by simp [ab, ac]
  have s := N.cls h g a {a, b, c} (fun i => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact n
      · exact n'
    · intro m
      rcases l.cov i with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (od a ad (nsym m)).elim
      · exact (oe a ae (nsym m)).elim
      · exact (n5 m).elim)
  rw [Finset.sum_insert nS, Finset.sum_pair bc, ms_unit a5, ms_unit b5, ms_unit c5, one_mul,
    one_mul, one_mul] at s
  by_cases ya : Df v y a 5 = -Df v x o 5
  · exact key l n n' n5 ya s
  by_cases yb : Df v y b 5 = -Df v x o 5
  · exact key l.s1 (nsym n) (ntr h (nsym n) n') (fun q => n5 (ntr h n q)) yb
      (by have e : y b + (y a + y c) = y a + (y b + y c) := by ring
          rwa [e])
  by_cases yc : Df v y c 5 = -Df v x o 5
  · exact key l.s2.s1 (nsym n') (ntr h (nsym n') n) (fun q => n5 (ntr h n' q)) yc
      (by have e : y c + (y a + y b) = y a + (y b + y c) := by ring
          rwa [e])
  have pa := N.nfar h n5
  have yd := N.solo h g d5 od
  have ye := N.solo h g e5 oe
  have gt (i) (i5 : i ≠ 5) (ne : Df v y i 5 ≠ -Df v x o 5) : -Df v x o 5 < Df v y i 5 :=
    lt_of_le_of_ne (N.dy h i5).1 (Ne.symm ne)
  have sm (i j) (i5 : i ≠ 5) (ij : i ≠ j) (dx : Df v x i j = Df v x o 5) (gi : -Df v x o 5 < Df v y i 5)
      (yj : j = 5 ∨ Df v y j 5 = -Df v x o 5) :
      3 • Tl v t i j + Df v x i j < Df v x o 5 := by
    have r := h.rel (v := v) ij
    have dY : Df v y i 5 ≤ Df v y i j := by
      rcases yj with rfl | yj
      · exact le_rfl
      by_cases j5 : j = 5
      · subst j5; exact le_rfl
      have u := h.flip.um (v := v) ij j5 i5
      grind
    grind
  have z := N.xsum h g {a, b, c} (fun i hi j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
    have yj : j = 5 ∨ Df v y j 5 = -Df v x o 5 := by
      rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (hj.1 rfl).elim
      · exact (hj.2.1 rfl).elim
      · exact (hj.2.2 rfl).elim
      · exact Or.inr yd
      · exact Or.inr ye
      · exact Or.inl rfl
    have na : ¬Nr v x o a j := by
      rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (hj.1 rfl).elim
      · exact (hj.2.1 rfl).elim
      · exact (hj.2.2 rfl).elim
      · exact fun q => od a ad (nsym q)
      · exact fun q => oe a ae (nsym q)
      · exact n5
    rcases hi with rfl | rfl | rfl
    · exact sm i j a5 (Ne.symm hj.1) (N.nfar h na) (gt i a5 ya) yj
    · exact sm i j b5 (Ne.symm hj.2.1) (N.nfar h fun q => na (ntr h n q)) (gt i b5 yb) yj
    · exact sm i j c5 (Ne.symm hj.2.2) (N.nfar h fun q => na (ntr h n' q)) (gt i c5 yc) yj)
  rw [Finset.sum_insert nS, Finset.sum_pair bc, ms_unit a5, ms_unit b5, ms_unit c5, one_mul,
    one_mul, one_mul, threeNe g.nat (vx h N a5 pa n) (vx h N a5 pa n'), vtop h N a5 pa] at z
  exact lt_irrefl _ z

lemma p41 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {a b c d e : Fin 6}
    (l : Lab a b c d e) (n5 : ¬Nr v x o a 5) (n : Nr v x o a b) (n' : Nr v x o a c)
    (n'' : Nr v x o a d) (oe : ∀ j, j ≠ e → ¬Nr v x o e j) : False := by
  obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  have all (i) (ie : i ≠ e) (i5 : i ≠ 5) : Nr v x o a i := by
    rcases l.cov i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact n
    · exact n'
    · exact n''
    · exact (ie rfl).elim
    · exact (i5 rfl).elim
  refine h.fourOne g (a := a) (s := e) a5 e5 ae ?_ (θ := -Df v x o 5) (N.solo h g e5 oe).le ?_
  · intro i ie i5 ia
    rw [N.nfar h n5]
    exact nlt (all i ie i5) (Ne.symm ia)
  · intro i j ie i5 je j5 ij
    exact (N.dy h ij).2 (nlt (ntr h (nsym (all i ie i5)) (all j je j5)) ij)

end Near
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

structure Core (v : Valuation K Γ) (x y : Fin 6 → K) (d e : Fin 6) (p q : Additive Γˣ) : Prop where
  d5 : d ≠ 5
  e5 : e ≠ 5
  de : d ≠ e
  xd : Df v x d 5 = p
  xe : Df v x e 5 = p
  xde : Df v x d e = p
  yd : Df v y d 5 = q
  ye : Df v y e 5 = q
  yde : Df v y d e = q
  neg : p + q < 0
  sx : v (x d + x e) < v (x d)
  sy : v (y d + y e) < v (y d)

namespace Core
variable {a b c d e : Fin 6} {p q : Additive Γˣ}

lemma flip (Q : Core v x y d e p q) : Core v y x d e q p :=
  ⟨Q.d5, Q.e5, Q.de, Q.yd, Q.ye, Q.yde, Q.xd, Q.xe, Q.xde, by rw [add_comm]; exact Q.neg, Q.sy, Q.sx⟩

lemma symm (Q : Core v x y d e p q) (h : Sys C μ L t x y) : Core v x y e d p q := by
  have a0 := h.xz Q.d5
  have b0 := h.xz Q.e5
  have a1 := h.flip.xz Q.d5
  have b1 := h.flip.xz Q.e5
  refine ⟨Q.e5, Q.d5, Q.de.symm, Q.xe, Q.xd, by rw [Df_symm]; exact Q.xde, Q.ye, Q.yd,
    by rw [Df_symm]; exact Q.yde, Q.neg, ?_, ?_⟩
  · rw [add_comm, v_eq b0 a0 (by rw [← h.d5, ← h.d5, Q.xe, Q.xd])]
    exact Q.sx
  · rw [add_comm, v_eq b1 a1 (by rw [← h.flip.d5, ← h.flip.d5, Q.ye, Q.yd])]
    exact Q.sy

lemma cs (Q : Core v x y d e p q) (h : Sys C μ L t x y) (N : Lab a b c d e) :
    v (x a + (x b + x c)) < v (x d) := by
  have e' : x a + (x b + x c) = -(x d + x e) := by linear_combination h.sums N
  rw [e', v.map_neg]
  exact Q.sx

lemma near3 (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (ab : Df v x a b < Df v x a 5) (ac : Df v x a c < Df v x a 5) :
    Df v x a 5 < p := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, -⟩ := N.ne
  have w := threeNe G.nat ((h.v5 nab na).mpr ab) ((h.v5 nac na).mpr ac)
  have s := Q.cs h N
  rw [w] at s
  rw [← Q.xd]
  exact (h.v55 na Q.d5).mp s

lemma close2 (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (ab : Df v x a b < Df v x a 5) (big : p ≤ Df v x a 5) :
    Df v x b 5 = Df v x a 5 ∧ Df v x c 5 = Df v x a 5 ∧ Df v x c a = Df v x a 5 ∧
      Df v x c b = Df v x a 5 := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
  have a0 := h.xz na
  have c0 := h.xz nc
  have s1 := (h.v5 nab na).mpr ab
  have s2 : v (x d + x e) < v (x a) := by
    refine Q.sx.trans_le ?_
    rw [← lg_le (h.xz Q.d5) a0, ← h.d5, ← h.d5, Q.xd]
    exact big
  have sm := v.map_add_lt s1 s2
  have q1 : v (-x c) = v (x a) := multNe (n := 2) G.nat (by norm_num) (by
    have e' : -x c - ((2 : ℕ) : K) * x a = (x b - x a) + (x d + x e) := by
      push_cast; linear_combination (-1 : K) * h.sums N
    rwa [e'])
  have q2 : v (x a - x c) = v (x a) := multNe (n := 3) G.nat (by norm_num) (by
    have e' : x a - x c - ((3 : ℕ) : K) * x a = (x b - x a) + (x d + x e) := by
      push_cast; linear_combination (-1 : K) * h.sums N
    rwa [e'])
  rw [v.map_neg] at q1
  have r1 : Df v x c 5 = Df v x a 5 := by
    rw [h.d5, h.d5]
    exact le_antisymm ((lg_le c0 a0).mpr q1.le) ((lg_le a0 c0).mpr q1.ge)
  have r2 : Df v x c a = Df v x a 5 := by
    rw [h.d5]
    exact le_antisymm ((lg_le (h.xne nac.symm) a0).mpr q2.le)
      ((lg_le a0 (h.xne nac.symm)).mpr q2.ge)
  have w := Df_symm (v := v) x a b
  have u1 := h.um (v := v) nab nb na
  have u2 := h.um (v := v) nab.symm na nb
  have u3 := h.um (v := v) nac.symm nab nbc.symm
  have u4 := h.um (v := v) nbc.symm nab.symm nac.symm
  refine ⟨?_, r1, r2, ?_⟩ <;> grind

lemma far (Q : Core v x y d e p q) (h : Sys C μ L t x y) (na : a ≠ 5) (nad : a ≠ d)
    (nae : a ≠ e) (big : p < Df v x a 5) :
    Df v x a d = Df v x a 5 ∧ Df v x a e = Df v x a 5 := by
  have a1 := Q.xd
  have a2 := Q.xe
  have w1 := Df_symm (v := v) x d 5
  have w2 := Df_symm (v := v) x e 5
  have u1 := h.um (v := v) nad Q.d5 na
  have u2 := h.um (v := v) na Q.d5.symm nad
  have u3 := h.um (v := v) nae Q.e5 na
  have u4 := h.um (v := v) na Q.e5.symm nae
  constructor <;> grind

lemma one (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xa : p < Df v x a 5) (ya : q < Df v y a 5)
    (ab : Df v x a b = Df v x a 5) (ac : Df v x a c = Df v x a 5)
    (pole : 0 < Df v x a 5 + Df v y a 5) : False := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, -⟩ := N.ne
  obtain ⟨f1, f2⟩ := Q.far h na nad nae xa
  obtain ⟨g1, g2⟩ := Q.flip.far h.flip na nad nae ya
  obtain ⟨j, k, ja, ka, jk, s1, s2, -⟩ := h.flip.near2 G na (by rwa [add_comm]) (fun j ja => by
    rcases N.cov j with r|r|r|r|r|r
    · exact (ja r).elim
    · rw [r]; exact ab
    · rw [r]; exact ac
    · rw [r]; exact f1
    · rw [r]; exact f2
    · rw [r])
  have key (m) (ma : m ≠ a) (s : Df v y a m < -Df v x a 5) : m = b ∨ m = c := by
    rcases N.cov m with r|r|r|r|r|r
    · exact (ma r).elim
    · exact Or.inl r
    · exact Or.inr r
    · rw [r] at s; grind
    · rw [r] at s; grind
    · rw [r] at s; grind
  have s3 : Df v y a k < -Df v x a 5 := by rw [s2]; exact s1
  have both : Df v y a b < -Df v x a 5 ∧ Df v y a c < -Df v x a 5 := by
    rcases key j ja s1 with r|r <;> rcases key k ka s3 with r'|r'
    · exact (jk (r.trans r'.symm)).elim
    · rw [r] at s1; rw [r'] at s3; exact ⟨s1, s3⟩
    · rw [r] at s1; rw [r'] at s3; exact ⟨s3, s1⟩
    · exact (jk (r.trans r'.symm)).elim
  have := Q.flip.near3 h.flip G N (by grind) (by grind)
  exact absurd ya this.not_gt

lemma top (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xa : p < Df v x a 5) (ya : q < Df v y a 5)
    (xb : Df v x b 5 ≤ Df v x a 5) (xc : Df v x c 5 ≤ Df v x a 5)
    (yb : Df v y b 5 ≤ Df v y a 5) (yc : Df v y c 5 ≤ Df v y a 5)
    (pole : 0 < Df v x a 5 + Df v y a 5) : False := by
  have go {b c : Fin 6} (N : Lab a b c d e)
      (xb : Df v x b 5 ≤ Df v x a 5) (yb : Df v y b 5 ≤ Df v y a 5)
      (w : Df v x a b < Df v x a 5)
      (z : Df v y a b < Df v y a 5 ∨ Df v y a c < Df v y a 5) : False := by
    obtain ⟨⟨nab, nac, nad, nae, na⟩, -⟩ := N.ne
    obtain ⟨r1, r2, r3, r4⟩ := Q.close2 h G N w xa.le
    rcases z with z | z
    · obtain ⟨-, z2, -, -⟩ := Q.flip.close2 h.flip G N z ya.le
      have M : Lab c a b d e := N.s2.s1
      exact Q.one h G M (by rwa [r2]) (by rwa [z2]) (by rw [r3, r2]) (by rw [r4, r2])
        (by rwa [r2, z2])
    · obtain ⟨-, z2, z3, z4⟩ := Q.flip.close2 h.flip G N.s2 z ya.le
      have M : Lab b a c d e := N.s1
      exact Q.flip.one h.flip G M (by rwa [z2]) (by rwa [r1]) (by rw [z3, z2]) (by rw [z4, z2])
        (by rwa [r1, z2, add_comm])
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
  have u1 := h.um (v := v) na nb.symm nab
  have u2 := h.um (v := v) na nc.symm nac
  have u3 := h.flip.um (v := v) na nb.symm nab
  have u4 := h.flip.um (v := v) na nc.symm nac
  rw [Df_symm (v := v) x 5 b] at u1
  rw [Df_symm (v := v) x 5 c] at u2
  rw [Df_symm (v := v) y 5 b] at u3
  rw [Df_symm (v := v) y 5 c] at u4
  rw [max_eq_left xb] at u1
  rw [max_eq_left xc] at u2
  rw [max_eq_left yb] at u3
  rw [max_eq_left yc] at u4
  rcases u1.lt_or_eq with w1 | w1
  · rcases u3.lt_or_eq with w3 | w3
    · exact go N xb yb w1 (Or.inl w3)
    · rcases u4.lt_or_eq with w4 | w4
      · exact go N xb yb w1 (Or.inr w4)
      · exact Q.flip.one h.flip G N ya xa w3 w4 (by rwa [add_comm])
  · rcases u2.lt_or_eq with w2 | w2
    · rcases u3.lt_or_eq with w3 | w3
      · exact go N.s2 xc yc w2 (Or.inr w3)
      · rcases u4.lt_or_eq with w4 | w4
        · exact go N.s2 xc yc w2 (Or.inl w4)
        · exact Q.flip.one h.flip G N ya xa w3 w4 (by rwa [add_comm])
    · exact Q.one h G N xa ya w1 w2 pole

lemma twice (Q : Core v x y d e p q) (h : Sys C μ L t x y)
    (N : Lab a b c d e) (xa : p < Df v x a 5)
    (xb : Df v x b 5 ≤ Df v x a 5) (xc : Df v x c 5 ≤ Df v x a 5) :
    Df v x b 5 = Df v x a 5 ∨ Df v x c 5 = Df v x a 5 := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
  by_contra bad
  push Not at bad
  have s := v.map_add_lt ((h.v55 nb na).mpr (lt_of_le_of_ne xb bad.1))
    ((h.v55 nc na).mpr (lt_of_le_of_ne xc bad.2))
  have w := (Q.cs h N).trans ((h.v55 Q.d5 na).mpr (by rw [Q.xd]; exact xa))
  rw [v.map_add_eq_of_lt_left s] at w
  exact lt_irrefl _ w

lemma pairOf (Q : Core v x y d e p q) (h : Sys C μ L t x y) (N : Lab a b c d e)
    (hx : p < Df v x a 5 ∨ p < Df v x b 5 ∨ p < Df v x c 5) :
    ∃ A, p < A ∧ Df v x a 5 ≤ A ∧ Df v x b 5 ≤ A ∧ Df v x c 5 ≤ A ∧
      ((Df v x a 5 = A ∧ Df v x b 5 = A) ∨ (Df v x a 5 = A ∧ Df v x c 5 = A) ∨
        (Df v x b 5 = A ∧ Df v x c 5 = A)) := by
  have big {r : Additive Γˣ} (h1 : Df v x a 5 ≤ r) (h2 : Df v x b 5 ≤ r)
      (h3 : Df v x c 5 ≤ r) : p < r := by
    rcases hx with w | w | w
    · exact w.trans_le h1
    · exact w.trans_le h2
    · exact w.trans_le h3
  rcases le_total (Df v x a 5) (Df v x b 5) with w | w
  · rcases le_total (Df v x b 5) (Df v x c 5) with w' | w'
    · have B := big (w.trans w') w' le_rfl
      refine ⟨_, B, w.trans w', w', le_rfl, ?_⟩
      rcases Q.twice h N.s2.s1 B (w.trans w') w' with r | r
      · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · exact Or.inr (Or.inr ⟨r, rfl⟩)
    · have B := big w le_rfl w'
      refine ⟨_, B, w, le_rfl, w', ?_⟩
      rcases Q.twice h N.s1 B w w' with r | r
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, r⟩)
  · rcases le_total (Df v x a 5) (Df v x c 5) with w' | w'
    · have B := big w' (w.trans w') le_rfl
      refine ⟨_, B, w', w.trans w', le_rfl, ?_⟩
      rcases Q.twice h N.s2.s1 B w' (w.trans w') with r | r
      · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · exact Or.inr (Or.inr ⟨r, rfl⟩)
    · have B := big le_rfl w w'
      refine ⟨_, B, le_rfl, w, w', ?_⟩
      rcases Q.twice h N B w w' with r | r
      · exact Or.inl ⟨rfl, r⟩
      · exact Or.inr (Or.inl ⟨rfl, r⟩)

lemma case1 (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (hx : p < Df v x a 5 ∨ p < Df v x b 5 ∨ p < Df v x c 5)
    (hy : q < Df v y a 5 ∨ q < Df v y b 5 ∨ q < Df v y c 5)
    (pole : 0 < Df v x a 5 + Df v y a 5 ∨ 0 < Df v x b 5 + Df v y b 5 ∨
      0 < Df v x c 5 + Df v y c 5) : False := by
  obtain ⟨A, pA, a1, a2, a3, wA⟩ := Q.pairOf h N hx
  obtain ⟨B, qB, b1, b2, b3, wB⟩ := Q.flip.pairOf h.flip N hy
  have pos : 0 < A + B := by
    rcases pole with w | w | w
    · exact w.trans_le (add_le_add a1 b1)
    · exact w.trans_le (add_le_add a2 b2)
    · exact w.trans_le (add_le_add a3 b3)
  have go {a b c : Fin 6} (N : Lab a b c d e) (e1 : Df v x a 5 = A) (e2 : Df v y a 5 = B)
      (a2 : Df v x b 5 ≤ A) (a3 : Df v x c 5 ≤ A) (b2 : Df v y b 5 ≤ B)
      (b3 : Df v y c 5 ≤ B) : False :=
    Q.top h G N (by rwa [e1]) (by rwa [e2]) (by rwa [e1]) (by rwa [e1]) (by rwa [e2])
      (by rwa [e2]) (by rwa [e1, e2])
  have ga (e1 : Df v x a 5 = A) (e2 : Df v y a 5 = B) := go N e1 e2 a2 a3 b2 b3
  have gb (e1 : Df v x b 5 = A) (e2 : Df v y b 5 = B) := go N.s1 e1 e2 a1 a3 b1 b3
  have gc (e1 : Df v x c 5 = A) (e2 : Df v y c 5 = B) := go N.s2.s1 e1 e2 a1 a2 b1 b2
  rcases wA with ⟨u1, u2⟩ | ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
    rcases wB with ⟨z1, z2⟩ | ⟨z1, z2⟩ | ⟨z1, z2⟩ <;>
    first
    | exact ga (by assumption) (by assumption)
    | exact gb (by assumption) (by assumption)
    | exact gc (by assumption) (by assumption)

end Core
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

namespace Core
variable {a b c d e : Fin 6} {p q : Additive Γˣ}

lemma nearTwo (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xa : Df v x a 5 ≤ p) (ya : q < Df v y a 5)
    (yab : Df v y a b = Df v y a 5) (yac : Df v y a c = Df v y a 5)
    (pole : 0 < Df v x a 5 + Df v y a 5) :
    (Df v x a b < -Df v y a 5 ∧ Df v x a c < -Df v y a 5) ∨
      ((Df v x a d < -Df v y a 5 ∨ Df v x a e < -Df v y a 5) ∧
        (Df v x a b < -Df v y a 5 ∨ Df v x a c < -Df v y a 5)) := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, -⟩ := N.ne
  obtain ⟨g1, g2⟩ := Q.flip.far h.flip na nad nae ya
  obtain ⟨j, k, ja, ka, jk, s1, s2, -⟩ := h.near2 G na pole (fun j ja => by
    rcases N.cov j with r|r|r|r|r|r
    · exact (ja r).elim
    · rw [r]; exact yab
    · rw [r]; exact yac
    · rw [r]; exact g1
    · rw [r]; exact g2
    · rw [r])
  have s3 : Df v x a k < -Df v y a 5 := by rw [s2]; exact s1
  have n5 : ¬Df v x a 5 < -Df v y a 5 := by grind
  have nde (z1 : Df v x a d < -Df v y a 5) (z2 : Df v x a e < -Df v y a 5) : False := by
    have u := h.um (v := v) nad.symm nae Q.de
    have w := Df_symm (v := v) x a d
    have := Q.xde
    grind
  rcases N.cov j with r|r|r|r|r|r <;> rcases N.cov k with r'|r'|r'|r'|r'|r' <;>
    rw [r] at s1 ja <;> rw [r'] at s3 ka <;>
    first
    | exact (ja rfl).elim
    | exact (ka rfl).elim
    | exact (n5 s1).elim
    | exact (n5 s3).elim
    | exact (jk (r.trans r'.symm)).elim
    | exact (nde s1 s3).elim
    | exact (nde s3 s1).elim
    | exact Or.inl ⟨s1, s3⟩
    | exact Or.inl ⟨s3, s1⟩
    | exact Or.inr ⟨Or.inl s1, Or.inl s3⟩
    | exact Or.inr ⟨Or.inl s1, Or.inr s3⟩
    | exact Or.inr ⟨Or.inr s1, Or.inl s3⟩
    | exact Or.inr ⟨Or.inr s1, Or.inr s3⟩
    | exact Or.inr ⟨Or.inl s3, Or.inl s1⟩
    | exact Or.inr ⟨Or.inl s3, Or.inr s1⟩
    | exact Or.inr ⟨Or.inr s3, Or.inl s1⟩
    | exact Or.inr ⟨Or.inr s3, Or.inr s1⟩

lemma bunch (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (ya : q < Df v y a 5)
    (yb : Df v y b 5 = Df v y a 5) (yc : Df v y c 5 = Df v y a 5)
    (pole : 0 < Df v x a 5 + Df v y a 5)
    (ab : Df v x a b < -Df v y a 5) (ac : Df v x a c < -Df v y a 5) : False := by
  classical
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
  have ab' : Df v x a b < Df v x a 5 := by grind
  have ac' : Df v x a c < Df v x a 5 := by grind
  have xp := Q.near3 h G N ab' ac'
  have a0 := h.xz na
  have three := threeNe G.nat ((h.v5 nab na).mpr ab') ((h.v5 nac na).mpr ac')
  have F {i : Fin 6} (i5 : i ≠ 5) (id' : i ≠ d) (ie : i ≠ e) (yi : Df v y i 5 = Df v y a 5)
      (xi : Df v x i 5 = Df v x a 5) (j) (hj : j = d ∨ j = e ∨ j = 5) :
      3 • Tl v t i j + Df v x i j < lg v (x a) := by
    obtain ⟨g1, g2⟩ := Q.flip.far h.flip i5 id' ie (by rw [yi]; exact ya)
    rw [← h.d5]
    have xj : Df v x i 5 ≤ Df v x i j := by
      have w1 := Q.xd
      have w2 := Q.xe
      have u1 := h.um (v := v) id'.symm i5 Q.d5
      have u2 := h.um (v := v) ie.symm i5 Q.e5
      have s1 := Df_symm (v := v) x i d
      have s2 := Df_symm (v := v) x i e
      rcases hj with r|r|r
      · rw [r]; grind
      · rw [r]; grind
      · rw [r]
    have ij : i ≠ j := by
      rcases hj with r|r|r
      · rw [r]; exact id'
      · rw [r]; exact ie
      · rw [r]; exact i5
    have yj : Df v y i j = Df v y a 5 := by
      rcases hj with r|r|r
      · rw [r, g1, yi]
      · rw [r, g2, yi]
      · rw [r, yi]
    have r := h.rel (v := v) ij
    grind
  have xb : Df v x b 5 = Df v x a 5 := by
    have u1 := h.um (v := v) nab nb na
    have u2 := h.um (v := v) nab.symm na nb
    have s1 := Df_symm (v := v) x a b
    grind
  have xc : Df v x c 5 = Df v x a 5 := by
    have u1 := h.um (v := v) nac nc na
    have u2 := h.um (v := v) nac.symm na nc
    have s1 := Df_symm (v := v) x a c
    grind
  have s := h.gsum G {a, b, c} a0 (fun i hi j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    push Not at hj
    have hj' : j = d ∨ j = e ∨ j = 5 := by
      rcases N.cov j with r|r|r|r|r|r
      · exact (hj.1 r).elim
      · exact (hj.2.1 r).elim
      · exact (hj.2.2 r).elim
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr r)
    rcases hi with r|r|r
    · rw [r]; exact F na nad nae rfl rfl j hj'
    · rw [r]; exact F nb nbd nbe yb xb j hj'
    · rw [r]; exact F nc ncd nce yc xc j hj')
  rw [Finset.sum_insert (by simp [nab, nac]), Finset.sum_pair nbc, ms_unit na, ms_unit nb,
    ms_unit nc, one_mul, one_mul, one_mul, three] at s
  exact lt_irrefl _ s

lemma opp (Q : Core v x y d e p q) (h : Sys C μ L t x y) (N : Lab a b c d e)
    (ad : Df v x a d < p) (bd : Df v x b d < p) : Df v x c e = p := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
  have d0 := h.xz Q.d5
  have s1 : v (x d - x a) < v (x d) := (h.v5 nad Q.d5).mpr (by rw [Q.xd]; exact ad)
  have s2 : v (x d - x b) < v (x d) := (h.v5 nbd Q.d5).mpr (by rw [Q.xd]; exact bd)
  have e2 : x e - x c = x d + (-((x d - x a) + (x d - x b)) + ((x d + x e) + (x d + x e))) := by
    linear_combination (-1 : K) * h.sums N
  have sm' : v (-((x d - x a) + (x d - x b)) + ((x d + x e) + (x d + x e))) < v (x d) :=
    v.map_add_lt (by rw [v.map_neg]; exact v.map_add_lt s1 s2) (v.map_add_lt Q.sx Q.sx)
  have w : v (x e - x c) = v (x d) := by
    rw [e2]; exact v.map_add_eq_of_lt_left sm'
  rw [← Q.xd, h.d5]
  exact le_antisymm ((lg_le (h.xne nce) d0).mpr w.le) ((lg_le d0 (h.xne nce)).mpr w.ge)

lemma pull (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (ab : Df v x a b < p) (ad : Df v x a d < p) :
    Df v x c 5 = p ∧ Df v x c a = p ∧ Df v x c b = p ∧ Df v x c d = p ∧ Df v x c e = p := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
  have w1 := Q.xd
  have s1 := Df_symm (v := v) x a d
  have s2 := Df_symm (v := v) x a b
  have xa : Df v x a 5 = p := by
    have u1 := h.um (v := v) nad Q.d5 na
    have u2 := h.um (v := v) nad.symm na Q.d5
    grind
  obtain ⟨r1, r2, r3, r4⟩ := Q.close2 h G N (by rwa [xa]) xa.ge
  have bd : Df v x b d < p := by
    have u1 := h.um (v := v) nab.symm nad nbd
    grind
  refine ⟨by rw [r2, xa], by rw [r3, xa], by rw [r4, xa], ?_, Q.opp h N ad bd⟩
  have u1 := h.um (v := v) nac.symm nad ncd
  have u2 := h.um (v := v) ncd nad.symm nac.symm
  grind

lemma apart3 (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xa : Df v x a 5 ≤ p) (ya : q < Df v y a 5)
    (yb : Df v y b 5 = Df v y a 5) (yc : Df v y c 5 = Df v y a 5)
    (yab : Df v y a b = Df v y a 5) (yac : Df v y a c = Df v y a 5)
    (ybc : Df v y b c = Df v y a 5) (pole : 0 < Df v x a 5 + Df v y a 5) : False := by
  have pB : -Df v y a 5 < p := by grind
  have go {b c d e : Fin 6} (Q : Core v x y d e p q) (N : Lab a b c d e)
      (yc : Df v y c 5 = Df v y a 5) (yac : Df v y a c = Df v y a 5)
      (ybc : Df v y b c = Df v y a 5) (ad : Df v x a d < -Df v y a 5)
      (ab : Df v x a b < -Df v y a 5) : False := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := Q.pull h G N (ab.trans pB) (ad.trans pB)
    rcases Q.nearTwo h G N.s2.s1 r1.le (by rwa [yc]) (by rw [Df_symm, yac, yc])
      (by rw [Df_symm, ybc, yc]) (by rw [r1, yc]; grind) with w | w
    · have := w.1; rw [r2, yc] at this; grind
    · rcases w.2 with w | w
      · rw [r2, yc] at w; grind
      · rw [r3, yc] at w; grind
  have ycb : Df v y c b = Df v y a 5 := by rw [Df_symm]; exact ybc
  rcases Q.nearTwo h G N xa ya yab yac pole with w | ⟨w | w, z | z⟩
  · exact Q.bunch h G N ya yb yc pole w.1 w.2
  · exact go Q N yc yac ybc w z
  · exact go Q N.s2 yb yab ycb w z
  · exact go (Q.symm h) N.s4 yc yac ybc w z
  · exact go (Q.symm h) N.s2.s4 yb yab ycb w z

lemma pairPole (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xc : Df v x c 5 ≤ p) (yc : q < Df v y c 5)
    (ya : Df v y a 5 = Df v y c 5) (yb : Df v y b 5 = Df v y c 5)
    (yac : Df v y c a = Df v y c 5) (ybc : Df v y c b = Df v y c 5)
    (pole : 0 < Df v x c 5 + Df v y c 5) : False := by
  have pB : -Df v y c 5 < p := by grind
  have go {a b d e : Fin 6} (Q : Core v x y d e p q) (N : Lab c a b d e)
      (yb : Df v y b 5 = Df v y c 5) (ybc : Df v y c b = Df v y c 5)
      (cd : Df v x c d < -Df v y c 5) (ca : Df v x c a < -Df v y c 5) : False := by
    obtain ⟨⟨nca, ncb, ncd, nce, nc⟩, ⟨nab, nad, nae, na⟩, ⟨nbd, nbe, nb⟩, -⟩ := N.ne
    obtain ⟨r1, r2, r3, r4, r5⟩ := Q.pull h G N (ca.trans pB) (cd.trans pB)
    obtain ⟨g1, g2⟩ := Q.flip.far h.flip nb nbd nbe (by rwa [yb])
    obtain ⟨j, k, jb, kb, jk, s1, s2, -⟩ := h.flip.near2 G nb (by rw [r1, yb]; grind)
      (fun j jb => by
        rcases N.cov j with r|r|r|r|r|r
        · rw [r, r2, r1]
        · rw [r, r3, r1]
        · exact (jb r).elim
        · rw [r, r4, r1]
        · rw [r, r5, r1]
        · rw [r])
    rw [r1] at s1
    have key (m) (mb : m ≠ b) (s : Df v y b m < -p) : m = a := by
      rcases N.cov m with r|r|r|r|r|r
      · rw [r, Df_symm, ybc] at s; grind
      · exact r
      · exact (mb r).elim
      · rw [r, g1, yb] at s; grind
      · rw [r, g2, yb] at s; grind
      · rw [r, yb] at s; grind
    exact jk ((key j jb s1).trans (key k kb (by rw [s2]; exact s1)).symm)
  have M : Lab c a b d e := N.s2.s1
  rcases Q.nearTwo h G M xc yc yac ybc pole with w | ⟨w | w, z | z⟩
  · exact Q.bunch h G M yc ya yb pole w.1 w.2
  · exact go Q M yb ybc w z
  · exact go Q M.s2 ya yac w z
  · exact go (Q.symm h) M.s4 yb ybc w z
  · exact go (Q.symm h) M.s2.s4 ya yac w z

lemma twoLarge (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xa : Df v x a 5 ≤ p) (xb : Df v x b 5 ≤ p) (xc : Df v x c 5 ≤ p)
    (ya : q < Df v y a 5) (yb : Df v y b 5 = Df v y a 5) (yc : Df v y c 5 < Df v y a 5)
    {i : Fin 6} (i5 : i ≠ 5) (pole : 0 < Df v x i 5 + Df v y i 5) : False := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨-, nd⟩, ne⟩ := N.ne
  have a0 := h.flip.xz na
  have sm : v (y a + y b) < v (y a) := by
    have e' : y a + y b = -(y c + (y d + y e)) := by linear_combination h.flip.sums N
    rw [e', v.map_neg]
    exact v.map_add_lt ((h.flip.v55 nc na).mpr yc)
      (Q.sy.trans ((h.flip.v55 Q.d5 na).mpr (by rw [Q.yd]; exact ya)))
  obtain ⟨-, z⟩ := Sys.sizeSum G.nat sm
  have yab : Df v y a b = Df v y a 5 := by
    rw [h.flip.d5]
    exact le_antisymm ((lg_le (h.yne nab) a0).mpr z.le) ((lg_le a0 (h.yne nab)).mpr z.ge)
  have yac : Df v y a c = Df v y a 5 := by
    have u1 := h.flip.um (v := v) nac nc na
    have u2 := h.flip.um (v := v) na nc.symm nac
    have s1 := Df_symm (v := v) y c 5
    grind
  have ybc : Df v y b c = Df v y a 5 := by
    have u1 := h.flip.um (v := v) nbc nc nb
    have u2 := h.flip.um (v := v) nb nc.symm nbc
    have s1 := Df_symm (v := v) y c 5
    grind
  -- one of a, b is not a pole
  have single {a b d e : Fin 6} (Q : Core v x y d e p q) (N : Lab a b c d e)
      (xa : Df v x a 5 ≤ p) (ya : q < Df v y a 5)
      (yab : Df v y a b = Df v y a 5) (yac : Df v y a c = Df v y a 5)
      (pa : 0 < Df v x a 5 + Df v y a 5) (nb' : ¬0 < Df v x b 5 + Df v y a 5) : False := by
    obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, -⟩ := N.ne
    have ab : ¬Df v x a b < -Df v y a 5 := by
      have u := h.um (v := v) nab nb na
      grind
    have pB : -Df v y a 5 < p := by grind
    rcases Q.nearTwo h G N xa ya yab yac pa with w | ⟨w, z⟩
    · exact ab w.1
    have ac := z.resolve_left ab
    rcases w with w | w
    · have := (Q.pull h G N.s2 (ac.trans pB) (w.trans pB)).1
      grind
    · have := ((Q.symm h).pull h G N.s2.s4 (ac.trans pB) (w.trans pB)).1
      grind
  have yba : Df v y b a = Df v y b 5 := by rw [Df_symm, yab, yb]
  have ybc' : Df v y b c = Df v y b 5 := by rw [ybc, yb]
  have pab : 0 < Df v x a 5 + Df v y a 5 ∧ 0 < Df v x b 5 + Df v y b 5 := by
    obtain ⟨j, j5, ij, pj⟩ := h.poles i5 pole
    have out (m) (m5 : m ≠ 5) (pm : 0 < Df v x m 5 + Df v y m 5) : m = a ∨ m = b ∨ m = c := by
      have n := Q.neg
      rcases N.cov m with r|r|r|r|r|r
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr r)
      · rw [r, Q.xd, Q.yd] at pm; exact absurd n pm.not_gt
      · rw [r, Q.xe, Q.ye] at pm; exact absurd n pm.not_gt
      · exact (m5 r).elim
    have some1 : 0 < Df v x a 5 + Df v y a 5 ∨ 0 < Df v x b 5 + Df v y b 5 := by
      rcases out i i5 pole with r|r|r
      · rw [r] at pole; exact Or.inl pole
      · rw [r] at pole; exact Or.inr pole
      · rcases out j j5 pj with r'|r'|r'
        · rw [r'] at pj; exact Or.inl pj
        · rw [r'] at pj; exact Or.inr pj
        · exact (ij (by rw [r, r'])).elim
    by_contra bad
    rcases some1 with w | w
    · exact single Q N xa ya yab yac w (fun q => bad ⟨w, by rwa [yb]⟩)
    · exact single Q N.s1 xb (by rwa [yb]) yba ybc' w (fun q => bad ⟨by rwa [← yb], w⟩)
  obtain ⟨pa, pb⟩ := pab
  have pB : -Df v y a 5 < p := by grind
  -- c is close to d or e
  have tight {d e : Fin 6} (Q : Core v x y d e p q) (N : Lab a b c d e)
      (cd : Df v x c d < -Df v y a 5) : False := by
    obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
    have no {a b : Fin 6} (N : Lab a b c d e) (yab : Df v y a b = Df v y a 5)
        (yac : Df v y a c = Df v y a 5) (xa : Df v x a 5 ≤ p) (ya : q < Df v y a 5)
        (cd : Df v x c d < -Df v y a 5) (pa : 0 < Df v x a 5 + Df v y a 5) :
        Df v x a c < -Df v y a 5 := by
      obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
      have pB : -Df v y a 5 < p := by grind
      rcases Q.nearTwo h G N xa ya yab yac pa with w | ⟨w | w, z | z⟩
      · exact w.2
      · have u := h.um (v := v) nad ncd.symm nac
        have s := Df_symm (v := v) x c d
        grind
      · exact z
      · have := (Q.symm h).pull h G N.s4 (z.trans pB) (w.trans pB)
        have := this.2.2.2.2
        grind
      · exact z
    have w1 := no N yab yac xa ya cd pa
    have w2 := no N.s1 yba ybc' xb (by rwa [yb]) (by rwa [yb]) pb
    rw [yb] at w2
    have ad : Df v x a d < p := by
      have u := h.um (v := v) nac ncd nad
      grind
    have := (Q.pull h G N.s2 (w1.trans pB) ad).2.2.1
    rw [this] at w2
    grind
  by_cases c1 : Df v x c d < -Df v y a 5
  · exact tight Q N c1
  by_cases c2 : Df v x c e < -Df v y a 5
  · exact tight (Q.symm h) N.s4 c2
  refine h.twoPoles G na nb nab sm pa pb ?_ ?_
  · intro j ja jb j5
    rcases N.cov j with r|r|r|r|r|r
    · exact (ja r).elim
    · exact (jb r).elim
    · rw [r]; exact yc
    · rw [r, Q.yd]; exact ya
    · rw [r, Q.ye]; exact ya
    · exact (j5 r).elim
  · have pd : ¬Df v x d e < -Df v y a 5 := by rw [Q.xde]; exact pB.not_gt
    intro j k ja jb j5 ka kb k5 jk
    refine le_of_not_gt fun s => ?_
    rcases N.cov j with r|r|r|r|r|r <;> rcases N.cov k with r'|r'|r'|r'|r'|r' <;>
      rw [r, r'] at s <;>
      first
      | exact ja r | exact jb r | exact j5 r | exact ka r' | exact kb r' | exact k5 r'
      | exact jk (r.trans r'.symm)
      | exact c1 s | exact c2 s | exact pd s
      | exact c1 (by rw [Df_symm]; exact s) | exact c2 (by rw [Df_symm]; exact s)
      | exact pd (by rw [Df_symm]; exact s)

end Core
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

namespace Core
variable {a b c d e : Fin 6} {p q B : Additive Γˣ}

/-- a and b have size p on the first axis, with a close to d and b close to e; all three outer bodies have size B on the second, where a and b are close. -/
structure Star (v : Valuation K Γ) (x y : Fin 6 → K) (a b c d e : Fin 6)
    (p B : Additive Γˣ) : Prop where
  lab : Lab a b c d e
  xa : Df v x a 5 = p
  xb : Df v x b 5 = p
  xab : Df v x a b = p
  xac : Df v x a c = p
  xbc : Df v x b c = p
  xae : Df v x a e = p
  xbd : Df v x b d = p
  xcd : Df v x c d = p
  xce : Df v x c e = p
  ya : Df v y a 5 = B
  yb : Df v y b 5 = B
  yc : Df v y c 5 = B
  yac : Df v y a c = B
  ybc : Df v y b c = B
  yad : Df v y a d = B
  yae : Df v y a e = B
  ybd : Df v y b d = B
  ybe : Df v y b e = B
  ycd : Df v y c d = B
  yce : Df v y c e = B
  pos : 0 < p + B
  xad : Df v x a d < p
  xbe : Df v x b e < p
  yab : Df v y a b < B
  xc : Df v x c 5 ≤ -B
  sx : v (x a + x b) < v (x a)

lemma makeStar (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xa : Df v x a 5 ≤ p) (qB : q < B)
    (ya : Df v y a 5 = B) (yb : Df v y b 5 = B) (yc : Df v y c 5 = B)
    (yac : Df v y a c = B) (ybc : Df v y b c = B) (yab : Df v y a b < B)
    (xc : Df v x c 5 ≤ -B) (pa : 0 < Df v x a 5 + B) (ad : Df v x a d ≤ -B) :
    Star v x y a b c d e p B := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨-, nd⟩, ne⟩ := N.ne
  have pB : 0 < p + B := pa.trans_le (add_le_add_left xa B)
  have d1 := Q.xd
  have d2 := Q.xe
  have d3 := Q.xde
  have s1 := Df_symm (v := v) x a d
  have s2 := Df_symm (v := v) x a c
  have s3 := Df_symm (v := v) x c d
  have xa' : Df v x a 5 = p := by
    have u1 := h.um (v := v) nad.symm na nd
    grind
  have a0 := h.xz na
  have ce : Df v x c d = p ∧ Df v x c e = p := by
    have w1 := Df_symm (v := v) x d 5
    have w2 := Df_symm (v := v) x e 5
    have w3 := Df_symm (v := v) x c 5
    have u1 := h.um (v := v) nc nd.symm ncd
    have u2 := h.um (v := v) nc.symm ncd nd.symm
    have u3 := h.um (v := v) nc ne.symm nce
    have u4 := h.um (v := v) nc.symm nce ne.symm
    constructor <;> grind
  have sum : v (x a + x b) < v (x a) := by
    have e' : x a + x b = -(x c + (x d + x e)) := by linear_combination h.sums N
    rw [e', v.map_neg]
    refine v.map_add_lt ((h.v55 nc na).mpr (by grind)) (Q.sx.trans_le ?_)
    rw [← lg_le (h.xz nd) a0, ← h.d5, ← h.d5, Q.xd, xa']
  obtain ⟨z1, z2⟩ := Sys.sizeSum G.nat sum
  have xb : Df v x b 5 = p := by
    rw [← xa', h.d5, h.d5]
    exact le_antisymm ((lg_le (h.xz nb) a0).mpr z1.le) ((lg_le a0 (h.xz nb)).mpr z1.ge)
  have xab : Df v x a b = p := by
    rw [← xa', h.d5]
    exact le_antisymm ((lg_le (h.xne nab) a0).mpr z2.le) ((lg_le a0 (h.xne nab)).mpr z2.ge)
  obtain ⟨g1, g2⟩ := Q.flip.far h.flip na nad nae (by rwa [ya])
  obtain ⟨g3, g4⟩ := Q.flip.far h.flip nb nbd nbe (by rwa [yb])
  obtain ⟨g5, g6⟩ := Q.flip.far h.flip nc ncd nce (by rwa [yc])
  have oc {i : Fin 6} (i5 : i ≠ 5) (ic : i ≠ c) (xi : Df v x i 5 = p) : Df v x i c = p := by
    have w3 := Df_symm (v := v) x c 5
    have u1 := h.um (v := v) i5 nc.symm ic
    have u2 := h.um (v := v) ic nc i5
    grind
  have xbd : Df v x b d = p := by
    have w3 := Df_symm (v := v) x a b
    have w4 := Df_symm (v := v) x b d
    have u1 := h.um (v := v) nab.symm nad nbd
    have u2 := h.um (v := v) nad nbd.symm nab
    grind
  have xbc := oc nb nbc xb
  have xbe : Df v x b e < p := by
    have le : Df v x b e ≤ p := by
      have u1 := h.um (v := v) nbd Q.de nbe
      grind
    refine lt_of_le_of_ne le fun xbe => ?_
    obtain ⟨j, k, jb, kb, jk, t1, t2, -⟩ := h.flip.near2 G nb (by rw [xb, yb, add_comm]; exact pB)
      (fun j jb => by
        rcases N.cov j with r|r|r|r|r|r
        · rw [r, Df_symm, xab, xb]
        · exact (jb r).elim
        · rw [r, xbc, xb]
        · rw [r, xbd, xb]
        · rw [r, xbe, xb]
        · rw [r])
    rw [xb] at t1
    have key (m) (mb : m ≠ b) (s : Df v y b m < -p) : m = a := by
      rcases N.cov m with r|r|r|r|r|r
      · exact r
      · exact (mb r).elim
      · rw [r, ybc] at s; grind
      · rw [r, g3, yb] at s; grind
      · rw [r, g4, yb] at s; grind
      · rw [r, yb] at s; grind
    exact jk ((key j jb t1).trans (key k kb (by rw [t2]; exact t1)).symm)
  refine ⟨N, xa', xb, xab, oc na nac xa', xbc, ?_, xbd, ce.1, ce.2, ya, yb, yc, yac, ybc,
    by rw [g1, ya], by rw [g2, ya], by rw [g3, yb], by rw [g4, yb], by rw [g5, yc],
    by rw [g6, yc], pB, by grind, xbe, yab, xc, sum⟩
  have u1 := h.um (v := v) nad.symm nae Q.de
  have u2 := h.um (v := v) nad Q.de nae
  grind

lemma attach (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (qB : q < B)
    (ya : Df v y a 5 = B) (yb : Df v y b 5 = B)
    (yac : Df v y a c = B) (ybc : Df v y b c = B) (yab : Df v y a b < B)
    (xc : Df v x c 5 ≤ -B) (pa : 0 < Df v x a 5 + B) (pb : 0 < Df v x b 5 + B) :
    (Df v x a d ≤ -B ∨ Df v x a e ≤ -B) ∨ (Df v x b d ≤ -B ∨ Df v x b e ≤ -B) := by
  classical
  by_contra bad
  push Not at bad
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := bad
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨-, nd⟩, ne⟩ := N.ne
  have a0 := h.flip.xz na
  have F {i : Fin 6} (i5 : i ≠ 5) (ic : i ≠ c) (id' : i ≠ d) (ie : i ≠ e) (yi : Df v y i 5 = B)
      (yic : Df v y i c = B) (xi : 0 < Df v x i 5 + B) (d1 : -B < Df v x i d)
      (d2 : -B < Df v x i e) (j) (hj : j = c ∨ j = d ∨ j = e ∨ j = 5) :
      3 • Tl v t i j + Df v y i j < lg v (y a) := by
    obtain ⟨g1, g2⟩ := Q.flip.far h.flip i5 id' ie (by rwa [yi])
    rw [← h.flip.d5, ya]
    have fin (m) (im : i ≠ m) (y1 : Df v y i m = B) (x1 : -B < Df v x i m) :
        3 • Tl v t i m + Df v y i m < B := by
      have r := h.rel (v := v) im
      grind
    rcases hj with r|r|r|r
    · rw [r]
      refine fin c ic yic ?_
      have u := h.um (v := v) ic nc i5
      grind
    · rw [r]; exact fin d id' (by rw [g1, yi]) d1
    · rw [r]; exact fin e ie (by rw [g2, yi]) d2
    · rw [r]; exact fin 5 i5 yi (by grind)
  have s := h.flip.gsum G {a, b} a0 (fun i hi j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    push Not at hj
    have hj' : j = c ∨ j = d ∨ j = e ∨ j = 5 := by
      rcases N.cov j with r|r|r|r|r|r
      · exact (hj.1 r).elim
      · exact (hj.2 r).elim
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (Or.inl r))
      · exact Or.inr (Or.inr (Or.inr r))
    rcases hi with r|r
    · rw [r]; exact F na nac nad nae ya yac pa b1 b2 j hj'
    · rw [r]; exact F nb nbc nbd nbe yb ybc pb b3 b4 j hj')
  rw [Finset.sum_pair nab, ms_unit na, ms_unit nb, one_mul, one_mul,
    twoNe G.nat ((h.flip.v5 nab na).mpr (by rw [ya]; exact yab))] at s
  exact lt_irrefl _ s

def StarOut (v : Valuation K Γ) (x y : Fin 6 → K) (p q : Additive Γˣ) : Prop :=
  ∀ a b c d e B, Core v x y d e p q → q < B → Star v x y a b c d e p B → False

lemma rot {P R S : Prop} (o : P ∨ R ∨ S) : R ∨ S ∨ P := by
  rcases o with o | o | o
  · exact Or.inr (Or.inr o)
  · exact Or.inl o
  · exact Or.inr (Or.inl o)

lemma closeCase (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    {i : Fin 6} (i5 : i ≠ 5) (pole : 0 < Df v x i 5 + Df v y i 5)
    (star : StarOut v x y p q) (qB : q < B) (N : Lab a b c d e) (xa : Df v x a 5 ≤ p) (xb : Df v x b 5 ≤ p)
    (xc : Df v x c 5 ≤ p) (ya : Df v y a 5 = B) (yb : Df v y b 5 = B) (yc : Df v y c 5 = B)
    (yab : Df v y a b < B) (out : (0 < Df v x a 5 + B) ∨ (0 < Df v x b 5 + B) ∨
      (0 < Df v x c 5 + B)) : False := by
  have n := Q.neg
  obtain ⟨-, z2, z3, z4⟩ := Q.flip.close2 h.flip G N (by rwa [ya]) (by rw [ya]; exact qB.le)
  rw [ya] at z3 z4
  by_cases pc : 0 < Df v x c 5 + B
  · exact Q.pairPole h G N xc (by rwa [yc]) (by rw [ya, yc]) (by rw [yb, yc])
      (by rw [z3, yc]) (by rw [z4, yc]) (by rwa [yc])
  have both : 0 < Df v x a 5 + B ∧ 0 < Df v x b 5 + B := by
    have out' (m) (m5 : m ≠ 5) (pm : 0 < Df v x m 5 + Df v y m 5) : m = a ∨ m = b := by
      rcases N.cov m with r|r|r|r|r|r
      · exact Or.inl r
      · exact Or.inr r
      · rw [r, yc] at pm; exact (pc pm).elim
      · rw [r, Q.xd, Q.yd] at pm; exact absurd n pm.not_gt
      · rw [r, Q.xe, Q.ye] at pm; exact absurd n pm.not_gt
      · exact (m5 r).elim
    obtain ⟨j, j5, ij, pj⟩ := h.poles i5 pole
    rcases out' i i5 pole with r|r <;> rcases out' j j5 pj with r'|r'
    · exact (ij (r'.trans r.symm)).elim
    · rw [r, ya] at pole; rw [r', yb] at pj; exact ⟨pole, pj⟩
    · rw [r, yb] at pole; rw [r', ya] at pj; exact ⟨pj, pole⟩
    · exact (ij (r'.trans r.symm)).elim
  have xc' : Df v x c 5 ≤ -B := by grind
  have yac : Df v y a c = B := by rw [Df_symm]; exact z3
  have ybc : Df v y b c = B := by rw [Df_symm]; exact z4
  have yba : Df v y b a < B := by rw [Df_symm]; exact yab
  rcases Q.attach h G N qB ya yb yac ybc yab xc' both.1 both.2 with (w | w) | (w | w)
  · exact star _ _ _ _ _ _ Q qB (Q.makeStar h G N xa qB ya yb yc yac ybc yab xc' both.1 w)
  · exact star _ _ _ _ _ _ (Q.symm h) qB
      ((Q.symm h).makeStar h G N.s4 xa qB ya yb yc yac ybc yab xc' both.1 w)
  · exact star _ _ _ _ _ _ Q qB
      (Q.makeStar h G N.s1 xb qB yb ya yc ybc yac yba xc' both.2 w)
  · exact star _ _ _ _ _ _ (Q.symm h) qB
      ((Q.symm h).makeStar h G N.s1.s4 xb qB yb ya yc ybc yac yba xc' both.2 w)

lemma largeCase (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    {i : Fin 6} (i5 : i ≠ 5) (pole : 0 < Df v x i 5 + Df v y i 5)
    (star : StarOut v x y p q) (qB : q < B) (N : Lab a b c d e) (xa : Df v x a 5 ≤ p) (xb : Df v x b 5 ≤ p)
    (xc : Df v x c 5 ≤ p) (ya : Df v y a 5 = B) (yb : Df v y b 5 = B) (yc : Df v y c 5 ≤ B)
    (out : (0 < Df v x a 5 + Df v y a 5) ∨ (0 < Df v x b 5 + Df v y b 5) ∨
      (0 < Df v x c 5 + Df v y c 5)) : False := by
  rcases yc.lt_or_eq with w | w
  · exact Q.twoLarge h G N xa xb xc (by rwa [ya]) (by rw [ya, yb]) (by rwa [ya]) i5 pole
  rw [ya, yb, w] at out
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := N.ne
  have le {i j : Fin 6} (i5 : i ≠ 5) (j5 : j ≠ 5) (ij : i ≠ j) (y1 : Df v y i 5 = B)
      (y2 : Df v y j 5 = B) : Df v y i j ≤ B := by
    have u := h.flip.um (v := v) i5 j5.symm ij
    have s := Df_symm (v := v) y j 5
    grind
  rcases (le na nb nab ya yb).lt_or_eq with w1 | w1
  · exact Q.closeCase h G i5 pole star qB N xa xb xc ya yb w w1 out
  rcases (le na nc nac ya w).lt_or_eq with w2 | w2
  · exact Q.closeCase h G i5 pole star qB N.s2 xa xc xb ya w yb w2 (out.imp_right Or.symm)
  rcases (le nb nc nbc yb w).lt_or_eq with w3 | w3
  · exact Q.closeCase h G i5 pole star qB N.s1.s2 xb xc xa yb w ya w3 (rot out)
  have r1 : Df v y b a = B := by rw [Df_symm]; exact w1
  have r2 : Df v y c a = B := by rw [Df_symm]; exact w2
  have r3 : Df v y c b = B := by rw [Df_symm]; exact w3
  rcases out with o | o | o
  · exact Q.apart3 h G N xa (by rwa [ya]) (by rw [ya, yb]) (by rw [ya, w]) (by rw [ya, w1])
      (by rw [ya, w2]) (by rw [ya, w3]) (by rwa [ya])
  · exact Q.apart3 h G N.s1 xb (by rwa [yb]) (by rw [ya, yb]) (by rw [yb, w])
      (by rw [yb, r1]) (by rw [yb, w3]) (by rw [yb, w2]) (by rwa [yb])
  · exact Q.apart3 h G N.s2.s1 xc (by rwa [w]) (by rw [ya, w]) (by rw [yb, w])
      (by rw [w, r2]) (by rw [w, r3]) (by rw [w, w1]) (by rwa [w])

lemma small (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    (N : Lab a b c d e) (xa : Df v x a 5 ≤ p) (xb : Df v x b 5 ≤ p) (xc : Df v x c 5 ≤ p)
    {i : Fin 6} (i5 : i ≠ 5) (pole : 0 < Df v x i 5 + Df v y i 5)
    (star : StarOut v x y p q) :
    False := by
  have n := Q.neg
  have out : (0 < Df v x a 5 + Df v y a 5) ∨ (0 < Df v x b 5 + Df v y b 5) ∨
      (0 < Df v x c 5 + Df v y c 5) := by
    rcases N.cov i with r|r|r|r|r|r
    · rw [r] at pole; exact Or.inl pole
    · rw [r] at pole; exact Or.inr (Or.inl pole)
    · rw [r] at pole; exact Or.inr (Or.inr pole)
    · rw [r, Q.xd, Q.yd] at pole; exact absurd n pole.not_gt
    · rw [r, Q.xe, Q.ye] at pole; exact absurd n pole.not_gt
    · exact (i5 r).elim
  have hy : q < Df v y a 5 ∨ q < Df v y b 5 ∨ q < Df v y c 5 := by
    rcases out with w|w|w
    · exact Or.inl (by grind)
    · exact Or.inr (Or.inl (by grind))
    · exact Or.inr (Or.inr (by grind))
  obtain ⟨B, qB, b1, b2, b3, wB⟩ := Q.flip.pairOf h.flip N hy
  rcases wB with ⟨u1, u2⟩ | ⟨u1, u2⟩ | ⟨u1, u2⟩
  · exact Q.largeCase h G i5 pole star qB N xa xb xc u1 u2 b3 out
  · exact Q.largeCase h G i5 pole star qB N.s2 xa xc xb u1 u2 b2 (out.imp_right Or.symm)
  · exact Q.largeCase h G i5 pole star qB N.s1.s2 xb xc xa u1 u2 b1 (rot out)

theorem reduce (Q : Core v x y d e p q) (h : Sys C μ L t x y) (G : Good v C μ L)
    {i : Fin 6} (i5 : i ≠ 5) (pole : 0 < Df v x i 5 + Df v y i 5)
    (s1 : StarOut v x y p q)
    (s2 : StarOut v y x q p) :
    False := by
  obtain ⟨a, b, c, N⟩ := Lab.two d e Q.de Q.d5 Q.e5
  have M : Lab a b c d e := by
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨k1, k2, k3, k4⟩, ⟨l1, l2, l3⟩, ⟨m1, m2⟩, n1⟩ := N.ne
    exact Lab.mk' ⟨⟨l1, l2, h2.symm, k1.symm, l3⟩, ⟨m1, h3.symm, k2.symm, m2⟩,
      ⟨h4.symm, k3.symm, n1⟩, ⟨h1, h5⟩, k4⟩
  have n := Q.neg
  by_cases X : Df v x a 5 ≤ p ∧ Df v x b 5 ≤ p ∧ Df v x c 5 ≤ p
  · exact Q.small h G M X.1 X.2.1 X.2.2 i5 pole s1
  by_cases Y : Df v y a 5 ≤ q ∧ Df v y b 5 ≤ q ∧ Df v y c 5 ≤ q
  · exact Q.flip.small h.flip G M Y.1 Y.2.1 Y.2.2 i5 (by rwa [add_comm]) s2
  have X' : p < Df v x a 5 ∨ p < Df v x b 5 ∨ p < Df v x c 5 := by
    by_contra q; push Not at q; exact X q
  have Y' : q < Df v y a 5 ∨ q < Df v y b 5 ∨ q < Df v y c 5 := by
    by_contra q; push Not at q; exact Y q
  refine Q.case1 h G M X' Y' ?_
  rcases M.cov i with r|r|r|r|r|r
  · rw [r] at pole; exact Or.inl pole
  · rw [r] at pole; exact Or.inr (Or.inl pole)
  · rw [r] at pole; exact Or.inr (Or.inr pole)
  · rw [r, Q.xd, Q.yd] at pole; exact absurd n pole.not_gt
  · rw [r, Q.xe, Q.ye] at pole; exact absurd n pole.not_gt
  · exact (i5 r).elim

end Core
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

lemma ltOne {a z : K} (_ : a ≠ 0) (w : v (a * z) < v a) : v z < 1 := by
  rw [map_mul] at w
  by_contra bad
  exact w.not_ge (le_mul_of_one_le_right zero_le (not_lt.mp bad))

lemma oneOf {a : K} (ha : a ≠ 0) (w : lg v a = 0) : v a = 1 := by
  rw [← map_one v]; exact v_eq ha one_ne_zero (by rw [w, lg_one])

lemma Sys.weak (h : Sys C μ L t x y) (G : Good v C μ L) {i j : Fin 6} (i5 : i ≠ 5) (ij : i ≠ j)
    (w : 3 • Tl v t i j + Df v x i j < Df v x i 5) :
    v (C (ms μ j) * (t i j ^ 3 * (x j - x i))) < v (x i) := by
  rw [Sys.vC G, ← lg_lt (h.fne ij) (h.xz i5), h.lgf ij, ← h.d5]
  exact w

lemma Sys.row (h : Sys C μ L t x y) {a b c d e : Fin 6} (N : Lab a b c d e) :
    C (ms μ b) * (t a b ^ 3 * (x b - x a)) + (C (ms μ c) * (t a c ^ 3 * (x c - x a)) +
      (C (ms μ d) * (t a d ^ 3 * (x d - x a)) + (C (ms μ e) * (t a e ^ 3 * (x e - x a)) +
        C (ms μ 5) * (t a 5 ^ 3 * (x 5 - x a))))) = -(C L * x a) := by
  have g := h.fx a
  rw [N.sum] at g
  linear_combination g

lemma legs (h : Sys C μ L t x y) (G : Good v C μ L) {a b c d e : Fin 6} {p B : Additive Γˣ}
    (N : Lab a b c d e) (xa : Df v x a 5 = p) (ya : Df v y a 5 = B)
    (xab : Df v x a b = p) (yab : Df v y a b < B) (xad : Df v x a d < p) (yad : Df v y a d = B)
    (xac : Df v x a c = p) (yac : Df v y a c = B) (xae : Df v x a e = p) (yae : Df v y a e = B)
    (pos : 0 < p + B) :
    Tl v t a b = 0 ∧ Tl v t a d = 0 ∧ Tl v t a c < 0 ∧ Tl v t a e < 0 ∧ Tl v t a 5 < 0 := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, -⟩ := N.ne
  have rb := h.rel (v := v) nab
  have rc := h.rel (v := v) nac
  have rd := h.rel (v := v) nad
  have re := h.rel (v := v) nae
  have r5 := h.rel (v := v) na
  rw [xab] at rb
  rw [xac, yac] at rc
  rw [yad] at rd
  rw [xae, yae] at re
  rw [xa, ya] at r5
  have tc : Tl v t a c < 0 := by grind
  have te : Tl v t a e < 0 := by grind
  have t5 : Tl v t a 5 < 0 := by grind
  have px : p ≤ 3 • Tl v t a b + Df v x a b ∨ p ≤ 3 • Tl v t a d + Df v x a d := by
    obtain ⟨k, ka, w⟩ := h.pdom G na
    rw [xa] at w
    rcases N.cov k with r|r|r|r|r|r
    · exact (ka r).elim
    · rw [r] at w; exact Or.inl w
    · rw [r, xac] at w; grind
    · rw [r] at w; exact Or.inr w
    · rw [r, xae] at w; grind
    · rw [r, xa] at w; grind
  have py : B ≤ 3 • Tl v t a b + Df v y a b ∨ B ≤ 3 • Tl v t a d + Df v y a d := by
    obtain ⟨k, ka, w⟩ := h.flip.pdom G na
    rw [ya] at w
    rcases N.cov k with r|r|r|r|r|r
    · exact (ka r).elim
    · rw [r] at w; exact Or.inl w
    · rw [r, yac] at w; grind
    · rw [r] at w; exact Or.inr w
    · rw [r, yae] at w; grind
    · rw [r, ya] at w; grind
  have fb : 3 • Tl v t a b + Df v x a b ≤ p ∨
      3 • Tl v t a b + Df v x a b ≤ 3 • Tl v t a d + Df v x a d := by
    by_contra bad
    push Not at bad
    obtain ⟨k, ka, kb, w⟩ := h.fdom G nab (fun _ => by rw [xa]; exact bad.1)
    rcases N.cov k with r|r|r|r|r|r
    · exact ka r
    · exact kb r
    · rw [r, xac] at w; grind
    · rw [r] at w; grind
    · rw [r, xae] at w; grind
    · rw [r, xa] at w; grind
  have fd : 3 • Tl v t a d + Df v x a d ≤ p ∨
      3 • Tl v t a d + Df v x a d ≤ 3 • Tl v t a b + Df v x a b := by
    by_contra bad
    push Not at bad
    obtain ⟨k, ka, kb, w⟩ := h.fdom G nad (fun _ => by rw [xa]; exact bad.1)
    rcases N.cov k with r|r|r|r|r|r
    · exact ka r
    · rw [r] at w; grind
    · rw [r, xac] at w; grind
    · exact kb r
    · rw [r, xae] at w; grind
    · rw [r, xa] at w; grind
  have gd : 3 • Tl v t a d + Df v y a d ≤ B ∨
      3 • Tl v t a d + Df v y a d ≤ 3 • Tl v t a b + Df v y a b := by
    by_contra bad
    push Not at bad
    obtain ⟨k, ka, kb, w⟩ := h.flip.fdom G nad (fun _ => by rw [ya]; exact bad.1)
    rcases N.cov k with r|r|r|r|r|r
    · exact ka r
    · rw [r] at w; grind
    · rw [r, yac] at w; grind
    · exact kb r
    · rw [r, yae] at w; grind
    · rw [r, ya] at w; grind
  rw [xab] at px fb fd
  rw [yad] at py gd
  clear xa ya xac yac xae yae rc re r5
  refine ⟨?_, ?_, tc, te, t5⟩ <;> grind

namespace Core
variable {a b c d e : Fin 6} {p q B : Additive Γˣ}

lemma Star.swap (h : Sys C μ L t x y) (S : Star v x y a b c d e p B) :
    Star v x y b a c e d p B := by
  have a0 := h.xz S.lab.ne.1.2.2.2.2
  have b0 := h.xz S.lab.ne.2.1.2.2.2
  exact ⟨S.lab.s1.s4, S.xb, S.xa, by rw [Df_symm]; exact S.xab, S.xbc, S.xac, S.xbd, S.xae, S.xce, S.xcd,
    S.yb, S.ya, S.yc, S.ybc, S.yac, S.ybe, S.ybd, S.yae, S.yad, S.yce, S.ycd, S.pos, S.xbe,
    S.xad, by rw [Df_symm]; exact S.yab, S.xc, by
      rw [add_comm, v_eq b0 a0 (by rw [← h.d5, ← h.d5, S.xb, S.xa])]; exact S.sx⟩

lemma pairLead (Q : Core v x y d e p q) (qB : q < B) (S : Star v x y a b c d e p B)
    (h : Sys C μ L t x y) (G : Good v C μ L) :
    Tl v t a b = 0 ∧ Tl v t a d = 0 ∧ Tl v t a c < 0 ∧ Tl v t a e < 0 ∧ Tl v t a 5 < 0 ∧
      v (2 * t a b ^ 3 - C L) < 1 ∧ v (t a d ^ 3 - C L) < 1 := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨-, nd⟩, ne⟩ := S.lab.ne
  obtain ⟨tb, td, tc, te, t5⟩ := legs h G S.lab S.xa S.ya S.xab S.yab S.xad S.yad S.xac S.yac
    S.xae S.yae S.pos
  have xad := S.xad
  have yab := S.yab
  have a0 := h.xz na
  have a1 := h.flip.xz na
  have vb := oneOf (h.tne nab) tb
  have vd := oneOf (h.tne nad) td
  have R := h.row S.lab
  have R' := h.flip.row S.lab
  have mb : C (ms μ b) = 1 := ms_unit nb
  have md : C (ms μ d) = 1 := ms_unit nd
  refine ⟨tb, td, tc, te, t5, ?_, ?_⟩
  · have wc := h.weak G na nac (by rw [S.xac, S.xa]; grind)
    have wd := h.weak G na nad (by rw [td, S.xa]; grind)
    have we := h.weak G na nae (by rw [S.xae, S.xa]; grind)
    have w5 := h.weak G na na (by grind)
    have ws : v (t a b ^ 3 * (x a + x b)) < v (x a) := by
      rw [map_mul, map_pow, vb, one_pow, one_mul]; exact S.sx
    apply ltOne a0
    have e' : x a * (2 * t a b ^ 3 - C L) = t a b ^ 3 * (x a + x b) +
        (C (ms μ c) * (t a c ^ 3 * (x c - x a)) + (C (ms μ d) * (t a d ^ 3 * (x d - x a)) +
          (C (ms μ e) * (t a e ^ 3 * (x e - x a)) + C (ms μ 5) * (t a 5 ^ 3 * (x 5 - x a))))) := by
      rw [mb] at R
      linear_combination (-1 : K) * R
    rw [e']
    exact v.map_add_lt ws (v.map_add_lt wc (v.map_add_lt wd (v.map_add_lt we w5)))
  · have wb := h.flip.weak G na nab (by rw [tb, S.ya]; grind)
    have wc := h.flip.weak G na nac (by rw [S.yac, S.ya]; grind)
    have we := h.flip.weak G na nae (by rw [S.yae, S.ya]; grind)
    have w5 := h.flip.weak G na na (by grind)
    have ws : v (t a d ^ 3 * y d) < v (y a) := by
      rw [map_mul, map_pow, vd, one_pow, one_mul]
      exact (h.flip.v55 nd na).mpr (by rw [Q.yd, S.ya]; exact qB)
    apply ltOne a1
    have e' : y a * (t a d ^ 3 - C L) = t a d ^ 3 * y d +
        (C (ms μ b) * (t a b ^ 3 * (y b - y a)) + (C (ms μ c) * (t a c ^ 3 * (y c - y a)) +
          (C (ms μ e) * (t a e ^ 3 * (y e - y a)) + C (ms μ 5) * (t a 5 ^ 3 * (y 5 - y a))))) := by
      rw [md] at R'
      linear_combination (-1 : K) * R'
    rw [e']
    exact v.map_add_lt ws (v.map_add_lt wb (v.map_add_lt wc (v.map_add_lt we w5)))

lemma Star.singleLead (S : Star v x y a b c d e p B)
    (h : Sys C μ L t x y) (G : Good v C μ L) :
    Tl v t c 5 = 0 ∧ Tl v t c d < 0 ∧ Tl v t c e < 0 ∧ v (C μ * t c 5 ^ 3 - C L) < 1 := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨-, nd⟩, ne⟩ := S.lab.ne
  have pos := S.pos
  have xc := S.xc
  have xca : Df v x c a = p := by rw [Df_symm]; exact S.xac
  have yca : Df v y c a = B := by rw [Df_symm]; exact S.yac
  have xcb : Df v x c b = p := by rw [Df_symm]; exact S.xbc
  have ycb : Df v y c b = B := by rw [Df_symm]; exact S.ybc
  have ra := h.rel (v := v) nac.symm
  have rb := h.rel (v := v) nbc.symm
  have rd := h.rel (v := v) ncd
  have re := h.rel (v := v) nce
  have r5 := h.rel (v := v) nc
  rw [xca, yca] at ra
  rw [xcb, ycb] at rb
  rw [S.xcd, S.ycd] at rd
  rw [S.xce, S.yce] at re
  rw [S.yc] at r5
  have ta : Tl v t c a < 0 := by grind
  have tb : Tl v t c b < 0 := by grind
  have td : Tl v t c d < 0 := by grind
  have te : Tl v t c e < 0 := by grind
  have t5 : Tl v t c 5 = 0 := by
    have ge : 0 ≤ Tl v t c 5 := by grind
    by_contra bad
    have gt : 0 < Tl v t c 5 := lt_of_le_of_ne ge (Ne.symm bad)
    obtain ⟨k, kc, k5, w⟩ := h.flip.fdom G nc (fun _ => by grind)
    rw [S.yc] at w
    rcases S.lab.cov k with r|r|r|r|r|r
    · rw [r, yca] at w; grind
    · rw [r, ycb] at w; grind
    · exact kc r
    · rw [r, S.ycd] at w; grind
    · rw [r, S.yce] at w; grind
    · exact k5 r
  refine ⟨t5, td, te, ?_⟩
  have R := h.flip.row S.lab.s2.s1
  have wa := h.flip.weak G nc nac.symm (by rw [yca, S.yc]; grind)
  have wb := h.flip.weak G nc nbc.symm (by rw [ycb, S.yc]; grind)
  have wd := h.flip.weak G nc ncd (by rw [S.ycd, S.yc]; grind)
  have we := h.flip.weak G nc nce (by rw [S.yce, S.yc]; grind)
  have m5 : ms μ 5 = μ := if_pos rfl
  apply ltOne (h.flip.xz nc)
  have e' : y c * (C μ * t c 5 ^ 3 - C L) = C (ms μ a) * (t c a ^ 3 * (y a - y c)) +
      (C (ms μ b) * (t c b ^ 3 * (y b - y c)) + (C (ms μ d) * (t c d ^ 3 * (y d - y c)) +
        C (ms μ e) * (t c e ^ 3 * (y e - y c)))) := by
    rw [m5, h.y5] at R
    linear_combination (-1 : K) * R
  rw [e']
  exact v.map_add_lt wa (v.map_add_lt wb (v.map_add_lt wd we))

lemma energy (Q : Core v x y d e p q) (qB : q < B) (S : Star v x y a b c d e p B)
    (h : Sys C μ L t x y) (G : Good v C μ L) :
    v (t a b + (t a d + (t b e + C μ * t c 5)) - C L) < 1 := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨-, nd⟩, ne⟩ := S.lab.ne
  obtain ⟨ab, ad, ac, ae, a5, -, -⟩ := Q.pairLead qB S h G
  obtain ⟨-, be, bc, bd, b5, -, -⟩ := (Q.symm h).pairLead qB (S.swap h) h G
  obtain ⟨c5, cd, ce, -⟩ := S.singleLead h G
  have pos := S.pos
  have neg := Q.neg
  have l1 {i j : Fin 6} (ij : i ≠ j) (w : Tl v t i j < 0) : v (t i j) < 1 := by
    rw [← map_one v, ← lg_lt (h.tne ij) one_ne_zero, lg_one]; exact w
  have l5 {i : Fin 6} (i5 : i ≠ 5) (w : Tl v t i 5 < 0) : v (C μ * t i 5) < 1 := by
    rw [map_mul, G.triv μ G.mu.ne', one_mul]; exact l1 i5 w
  have l2 {i j : Fin 6} (ij : i ≠ j) (j5 : j ≠ 5)
      (w : Df v y j 5 + (3 • Tl v t i j + Df v x i j) < 0) :
      v (y j * (t i j ^ 3 * (x j - x i))) < 1 := by
    rw [← map_one v, ← lg_lt (mul_ne_zero (h.flip.xz j5) (h.fne ij)) one_ne_zero, lg_one,
      lg_mul (h.flip.xz j5) (h.fne ij), h.lgf ij, ← h.flip.d5]
    exact w
  have l3 {i : Fin 6} (i5 : i ≠ 5) (w : Df v x i 5 + Df v y i 5 < 0) :
      v (C L * (x i * y i)) < 1 := by
    rw [map_mul, G.speed', one_mul, ← map_one v,
      ← lg_lt (mul_ne_zero (h.xz i5) (h.flip.xz i5)) one_ne_zero, lg_one,
      lg_mul (h.xz i5) (h.flip.xz i5), ← h.d5, ← h.flip.d5]
    exact w
  have rad := h.rel (v := v) nad
  have rae := h.rel (v := v) nae
  have rbd := h.rel (v := v) nbd
  have rbe := h.rel (v := v) nbe
  have rcd := h.rel (v := v) ncd
  have rce := h.rel (v := v) nce
  rw [S.yad, ad] at rad
  rw [S.xae, S.yae] at rae
  rw [S.xbd, S.ybd] at rbd
  rw [S.ybe, be] at rbe
  rw [S.xcd, S.ycd] at rcd
  rw [S.xce, S.yce] at rce
  have f1 := l2 nad nd (by rw [Q.yd, ad]; grind)
  have f2 := l2 nbd nd (by rw [Q.yd, S.xbd]; grind)
  have f3 := l2 ncd nd (by rw [Q.yd, S.xcd]; grind)
  have f4 := l2 nae ne (by rw [Q.ye, S.xae]; grind)
  have f5 := l2 nbe ne (by rw [Q.ye, be]; grind)
  have f6 := l2 nce ne (by rw [Q.ye, S.xce]; grind)
  have g1 := l3 nd (by rw [Q.xd, Q.yd]; exact neg)
  have g2 := l3 ne (by rw [Q.xe, Q.ye]; exact neg)
  have I := h.inertia
  rw [S.lab.sum, h.x5, zero_mul, add_zero] at I
  have Ra := h.row S.lab
  have Rb := h.row S.lab.s1
  have Rc := h.row S.lab.s2.s1
  have m5 : ms μ 5 = μ := if_pos rfl
  simp only [ms_unit na, ms_unit nb, ms_unit nc, ms_unit nd, ms_unit ne, m5, h.x5] at Ra Rb Rc
  rw [h.symm b a] at Rb
  rw [h.symm c a, h.symm c b] at Rc
  have c5' := h.chord c 5 nc
  have a5' := h.chord a 5 na
  have b5' := h.chord b 5 nb
  rw [h.x5, h.y5] at a5' b5' c5'
  have e' : t a b + (t a d + (t b e + C μ * t c 5)) - C L =
      -(t a c + (t b c + (t a e + (C μ * t a 5 + (t b d + (C μ * t b 5 + (t c d + t c e))))))) +
      (-(C L * (x d * y d) + C L * (x e * y e)) +
      ((y d * (t a d ^ 3 * (x d - x a)) + (y d * (t b d ^ 3 * (x d - x b)) +
        y d * (t c d ^ 3 * (x d - x c)))) +
      (y e * (t a e ^ 3 * (x e - x a)) + (y e * (t b e ^ 3 * (x e - x b)) +
        y e * (t c e ^ 3 * (x e - x c)))))) := by
    linear_combination (-y a) * Ra - y b * Rb - y c * Rc + C L * I
      - t a b * h.chord a b nab - t a c * h.chord a c nac - t b c * h.chord b c nbc
      - t a d * h.chord a d nad - t a e * h.chord a e nae - t b d * h.chord b d nbd
      - t b e * h.chord b e nbe - t c d * h.chord c d ncd - t c e * h.chord c e nce
      - C μ * t a 5 * a5' - C μ * t b 5 * b5' - C μ * t c 5 * c5'
  rw [e']
  refine v.map_add_lt ?_ (v.map_add_lt ?_ (v.map_add_lt (v.map_add_lt f1 (v.map_add_lt f2 f3))
    (v.map_add_lt f4 (v.map_add_lt f5 f6))))
  · rw [v.map_neg]
    exact v.map_add_lt (l1 nac ac) (v.map_add_lt (l1 nbc bc) (v.map_add_lt (l1 nae ae)
      (v.map_add_lt (l5 na a5) (v.map_add_lt (l1 nbd bd) (v.map_add_lt (l5 nb b5)
        (v.map_add_lt (l1 ncd cd) (l1 nce ce)))))))
  · rw [v.map_neg]
    exact v.map_add_lt g1 g2

end Core

lemma cubeRoot {F : Type} [Field F] (κ : ℂ →+* F) (τ : F) (z : ℂ) (w : τ ^ 3 = κ z) :
    ∃ r : ℂ, r ^ 3 = z ∧ κ r = τ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 3) (by decide)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by decide)
  let u : ℂ := (-1 + s) / 2
  have hu : u ^ 2 + u + 1 = 0 := by
    dsimp only [u]; linear_combination hs / 4
  have u3 : u ^ 3 = 1 := by linear_combination (u - 1) * hu
  have ku : κ u ^ 2 + κ u + 1 = 0 := by
    have := congrArg κ hu
    simpa only [map_add, map_pow, map_one, map_zero] using this
  have kr : κ r ^ 3 = κ z := by rw [← map_pow, hr]
  have f : (τ - κ r) * ((τ - κ (u * r)) * (τ - κ (u ^ 2 * r))) = 0 := by
    simp only [map_mul, map_pow]
    linear_combination w - kr + (-(τ ^ 2 * κ r) + τ * κ r ^ 2 * κ u - κ r ^ 3 * (κ u - 1)) * ku
  rcases mul_eq_zero.mp f with f | f
  · exact ⟨r, hr, (sub_eq_zero.mp f).symm⟩
  rcases mul_eq_zero.mp f with f | f
  · exact ⟨u * r, by linear_combination r ^ 3 * u3 + hr, (sub_eq_zero.mp f).symm⟩
  · exact ⟨u ^ 2 * r, by linear_combination r ^ 3 * (u ^ 3 + 1) * u3 + hr, (sub_eq_zero.mp f).symm⟩

lemma tooLarge {L : ℝ} (big : 7 ≤ L) {r s u w : ℂ} (hr : 2 * r ^ 3 = L) (hs : s ^ 3 = L)
    (hu : u ^ 3 = L) (hw : (1 / 4 : ℂ) * w ^ 3 = L)
    (sum : r + (s + (u + (1 / 4 : ℂ) * w)) = L) : False := by
  have pos : 0 < L := by linarith
  have nL : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_of_nonneg pos.le]
  have s3 : ‖s‖ ^ 3 = L := by rw [← norm_pow, hs, nL]
  have u3 : ‖u‖ ^ 3 = L := by rw [← norm_pow, hu, nL]
  have r3 : 2 * ‖r‖ ^ 3 = L := by
    rw [← nL, ← hr, norm_mul, norm_pow]; norm_num
  have w3 : (1 / 4) * ‖w‖ ^ 3 = L := by
    rw [← nL, ← hw, norm_mul, norm_pow]; norm_num
  have ns := norm_nonneg s
  have us : ‖u‖ = ‖s‖ := (pow_left_inj₀ (norm_nonneg u) ns (by decide : 3 ≠ 0)).mp (u3.trans s3.symm)
  have rs' : ‖r‖ ≤ ‖s‖ := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) ns (by linarith)
  have ws : ‖w‖ ≤ 2 * ‖s‖ := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by linarith) (by
    rw [mul_pow]; linarith)
  have tri : L ≤ ‖r‖ + (‖s‖ + (‖u‖ + (1 / 4) * ‖w‖)) := by
    have q : ‖(1 / 4 : ℂ) * w‖ = (1 / 4) * ‖w‖ := by rw [norm_mul]; norm_num
    calc
      L = ‖r + (s + (u + (1 / 4 : ℂ) * w))‖ := by rw [sum, nL]
      _ ≤ ‖r‖ + (‖s‖ + (‖u‖ + ‖(1 / 4 : ℂ) * w‖)) :=
        (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
          (add_le_add_right (norm_add_le _ _) _)) _)
      _ = _ := by rw [q]
  have b : ‖s‖ ^ 3 ≤ 7 / 2 * ‖s‖ := by rw [s3]; linarith
  have two : 2 ≤ ‖s‖ := by linarith
  nlinarith [mul_nonneg ns (sub_nonneg.mpr two), mul_nonneg (sub_nonneg.mpr two) (mul_nonneg ns ns)]

/-- The mass is 1/4, the angular parameter L is at least 7, and the constants extend to the complex numbers with values at most 1. -/
structure Special (v : Valuation K Γ) (C : ℝ →+* K) (μ L : ℝ) : Prop where
  mu : μ = 1 / 4
  big : 7 ≤ L
  ext : ∃ D : ℂ →+* K, (∀ r : ℝ, C r = D r) ∧ ∀ z, v (D z) ≤ 1

lemma Core.noStar {a b c d e : Fin 6} {p q B : Additive Γˣ} (Q : Core v x y d e p q) (qB : q < B)
    (S : Star v x y a b c d e p B) (h : Sys C μ L t x y) (G : Good v C μ L)
    (P : Special v C μ L) : False := by
  obtain ⟨D, hD, le⟩ := P.ext
  let κ : ℂ →+* IsLocalRing.ResidueField v.valuationSubring :=
    (IsLocalRing.residue v.valuationSubring).comp (D.codRestrict v.valuationSubring.toSubring le)
  have kr (z : ℂ) : rs v (D z) = κ z := rs_of (le z)
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, -⟩ := S.lab.ne
  obtain ⟨ab, ad, -, -, -, r1, r2⟩ := Q.pairLead qB S h G
  obtain ⟨-, be, -, -, -, -, r3⟩ := (Q.symm h).pairLead qB (S.swap h) h G
  obtain ⟨c5, -, -, r4⟩ := S.singleLead h G
  have E := Q.energy qB S h G
  have v1 := (oneOf (h.tne nab) ab).le
  have v2 := (oneOf (h.tne nad) ad).le
  have v3 := (oneOf (h.tne nbe) be).le
  have v4 := (oneOf (h.tne nc) c5).le
  have p3 {a : K} (w : v a ≤ 1) : v (a ^ 3) ≤ 1 := (pow_le_one_iff' (by decide)).mpr w
  have cL : C L = D (L : ℂ) := hD L
  have cm : C μ = D (1 / 4 : ℂ) := by
    rw [hD, P.mu]; norm_num
  have two : (2 : K) = D 2 := (map_ofNat D 2).symm
  have diff {a : K} (ha : v a ≤ 1) (w : v (a - C L) < 1) : rs v a = κ L := by
    have z := rs_zero w
    rw [cL, rs_sub ha (le _), kr] at z
    exact sub_eq_zero.mp z
  rw [two] at r1
  rw [cm] at r4 E
  have q1 := diff (vmul_le (le _) (p3 v1)) r1
  have q2 := diff (p3 v2) r2
  have q3 := diff (p3 v3) r3
  have q4 := diff (vmul_le (le _) (p3 v4)) r4
  have m4 := vmul_le (le (1 / 4 : ℂ)) v4
  have q5 := diff (v.map_add_le v1 (v.map_add_le v2 (v.map_add_le v3 m4))) E
  rw [rs_mul (le _) (p3 v1), rs_pow v1, kr] at q1
  rw [rs_pow v2] at q2
  rw [rs_pow v3] at q3
  rw [rs_mul (le _) (p3 v4), rs_pow v4, kr] at q4
  rw [rs_add v1 (v.map_add_le v2 (v.map_add_le v3 m4)), rs_add v2 (v.map_add_le v3 m4),
    rs_add v3 m4, rs_mul (le _) v4, kr] at q5
  obtain ⟨r, hr, er⟩ := cubeRoot κ (rs v (t a b)) (L / 2) (by
    rw [map_div₀, eq_div_iff (by simp : κ 2 ≠ 0), ← q1]; ring)
  obtain ⟨s, hs, es⟩ := cubeRoot κ (rs v (t a d)) L q2
  obtain ⟨u, hu, eu⟩ := cubeRoot κ (rs v (t b e)) L q3
  obtain ⟨w, hw, ew⟩ := cubeRoot κ (rs v (t c 5)) (4 * L) (by
    rw [map_mul, ← q4, ← mul_assoc, ← map_mul]; norm_num)
  refine tooLarge P.big (r := r) (s := s) (u := u) (w := w) (by rw [hr]; ring) hs hu
    (by rw [hw]; ring) (κ.injective ?_)
  simp only [map_add, map_mul, er, es, eu, ew]
  exact q5

theorem Core.false {d e : Fin 6} {p q : Additive Γˣ} (Q : Core v x y d e p q)
    (h : Sys C μ L t x y) (G : Good v C μ L) (P : Special v C μ L)
    {i : Fin 6} (i5 : i ≠ 5) (pole : 0 < Df v x i 5 + Df v y i 5) : False :=
  Q.reduce h G i5 pole (fun _ _ _ _ _ _ Q' qB S => Q'.noStar qB S h G P)
    (fun _ _ _ _ _ _ Q' qB S => Q'.noStar qB S h.flip G P)

end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}
namespace Near
variable {o : Fin 6}

lemma p32 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {a b c d e : Fin 6}
    (l : Lab a b c d e) (n : Nr v x o a b) (n' : Nr v x o a c) (n5 : ¬Nr v x o a 5)
    (m : Nr v x o d e) (ad' : ¬Nr v x o a d) (m5 : ¬Nr v x o d 5) : False := by
  obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  have oa (j) (h1 : j ≠ a) (h2 : j ≠ b) (h3 : j ≠ c) : ¬Nr v x o a j := by
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · exact (h3 rfl).elim
    · exact ad'
    · exact fun q => ad' (ntr h q (nsym m))
    · exact n5
  have trip (j) (h1 : j = a ∨ j = b ∨ j = c) : Nr v x o a j := by
    rcases h1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact n
    · exact n'
  obtain ⟨big, eq, lt⟩ := N.duo h g d5 e5 de m (fun j ja jb q => by
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ad' (nsym q)
    · exact ad' (ntr h n (nsym q))
    · exact ad' (ntr h n' (nsym q))
    · exact ja rfl
    · exact jb rfl
    · exact m5 q)
  have xd := N.nfar h m5
  have xe := N.nfar h (fun q : Nr v x o e 5 => m5 (ntr h m q))
  have xt (j) (h1 : j = a ∨ j = b ∨ j = c) : j ≠ 5 ∧ Df v x j 5 = Df v x o 5 := by
    refine ⟨by rcases h1 with rfl | rfl | rfl <;> assumption, ?_⟩
    exact N.nfar h fun q => n5 (ntr h (trip j h1) q)
  -- the centre is not at the least separation from the triple
  have yt (j) (h1 : j = a ∨ j = b ∨ j = c) : -Df v x o 5 < Df v y j 5 := by
    obtain ⟨j5, xj⟩ := xt j h1
    refine lt_of_le_of_ne (N.dy h j5).1 fun q => ?_
    obtain ⟨k, k5, kj, -, im⟩ := N.centre h g j5 xj q.symm
    have hk : k = a ∨ k = b ∨ k = c := by
      rcases l.cov k with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · have := im xd; grind
      · have := im xe; grind
      · exact (k5 rfl).elim
    have yk := im (xt k hk).2
    have w := (N.dy h kj).2 (nlt (ntr h (nsym (trip k hk)) (trip j h1)) kj)
    have u := h.flip.um (v := v) k5 (Ne.symm j5) kj
    have s := Df_symm (v := v) y 5 j
    grind
  -- each member of the pair is linked to a member of the triple
  have link {p q : Fin 6} (pq : p ≠ q) (p5 : p ≠ 5) (xp : Df v x p 5 = Df v x o 5)
      (yp : -Df v x o 5 < Df v y p 5) (ypq : Df v y p q = Df v y p 5)
      (hp : ∀ j, j ≠ p → j ≠ q → j ≠ 5 → j = a ∨ j = b ∨ j = c)
      (fp : ∀ j, j ≠ p → j ≠ q → j ≠ 5 → ¬Nr v x o p j) :
      ∃ k, (k = a ∨ k = b ∨ k = c) ∧ k ≠ p ∧ Df v y p k = -Df v x o 5 := by
    obtain ⟨k, kp, hk⟩ := h.pdom g p5
    have r := h.rel (v := v) (Ne.symm kp)
    have f := N.force p k (Ne.symm kp)
    have k5 : k ≠ 5 := by rintro rfl; grind
    by_cases kq : k = q
    · subst kq
      exfalso
      obtain ⟨j, jp, jk, hj⟩ := h.flip.fdom g pq (fun _ => by grind)
      have rj := h.rel (v := v) (Ne.symm jp)
      have xj : Df v x p j = Df v x o 5 := by
        by_cases j5 : j = 5
        · subst j5; exact xp
        · exact N.nfar h (fp j jp jk j5)
      have w := N.gy h (Ne.symm jp) xj
      grind
    · refine ⟨k, hp k kp kq k5, kp, ?_⟩
      have w := N.nfar h (fp k kp kq k5)
      grind
  obtain ⟨s1, s2⟩ := Sys.sizeSum g.nat lt
  have yde : Df v y d e = Df v y d 5 := by
    rw [h.flip.d5]
    exact le_antisymm ((lg_le (h.yne de) (h.flip.xz d5)).mpr s2.le)
      ((lg_le (h.flip.xz d5) (h.yne de)).mpr s2.ge)
  have nd (j) (q : j = a ∨ j = b ∨ j = c) : ¬Nr v x o d j :=
    fun w => ad' (ntr h (trip j q) (nsym w))
  have rest (j) (h1 : j ≠ d) (h2 : j ≠ e) (h3 : j ≠ 5) : j = a ∨ j = b ∨ j = c := by
    rcases l.cov j with q|q|q|q|q|q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
    · exact (h1 q).elim
    · exact (h2 q).elim
    · exact (h3 q).elim
  obtain ⟨k, hk, kd, yk⟩ := link de d5 xd big yde rest (fun j p q r => nd j (rest j p q r))
  obtain ⟨k', hk', ke, yk'⟩ := link de.symm e5 xe (by grind)
    (by rw [Df_symm, yde, eq]) (fun j p q r => rest j q p r)
    (fun j p q r w => nd j (rest j q p r) (ntr h m w))
  have kk : k ≠ k' := by
    rintro rfl
    have u := h.flip.um (v := v) (Ne.symm kd) ke de
    have s := Df_symm (v := v) y k e
    grind
  -- the third member of the triple lies at the least separation from the centre
  have third {a b c : Fin 6} (l : Lab a b c d e) (h1 : Df v y d a = -Df v x o 5)
      (h2 : Df v y e b = -Df v x o 5) (s : v (y a + (y b + y c)) ≤ v (x o)⁻¹)
      (big' : -Df v x o 5 < Df v y c 5) : False := by
    obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
    have cv {i j : Fin 6} (ij : i ≠ j) (q : Df v y i j = -Df v x o 5) :
        v (y j - y i) ≤ v (x o)⁻¹ := by
      rw [h.d5, ← lg_inv (h.xz N.unit)] at q
      exact (lg_le (h.yne ij) (inv_ne_zero (h.xz N.unit))).mp q.le
    have sde : v (y d + y e) ≤ v (x o)⁻¹ := by
      have w := N.cls h g d {d, e} (fun i => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact m
        · intro w
          by_contra q
          push Not at q
          by_cases i5 : i = 5
          · subst i5; exact m5 w
          · exact nd i (rest i q.1 q.2 i5) w)
      rwa [Finset.sum_pair de, ms_unit d5, ms_unit e5, one_mul, one_mul] at w
    have e' : y c = (y a + (y b + y c)) - ((y a - y d) + (y b - y e) + (y d + y e)) := by ring
    have w : v (y c) ≤ v (x o)⁻¹ := by
      rw [e']
      exact (v.map_sub _ _).trans (max_le s (v.map_add_le (v.map_add_le
        (cv (Ne.symm ad) h1) (cv (Ne.symm be) h2)) sde))
    exact big'.not_ge ((N.vy h c5).mp w)
  have nS : a ∉ ({b, c} : Finset (Fin 6)) := by simp [ab, ac]
  have s := N.cls h g a {a, b, c} (fun i => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact trip i
    · intro w
      by_contra q
      push Not at q
      exact oa i q.1 q.2.1 q.2.2 w)
  rw [Finset.sum_insert nS, Finset.sum_pair bc, ms_unit a5, ms_unit b5, ms_unit c5, one_mul,
    one_mul, one_mul] at s
  have ya := yt a (Or.inl rfl)
  have yb := yt b (Or.inr (Or.inl rfl))
  have yc := yt c (Or.inr (Or.inr rfl))
  rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl
  · exact kk rfl
  · exact third l yk yk' s yc
  · exact third l.s2 yk yk' (by rwa [add_comm (y _) (y b)]) yb
  · exact third l.s1 yk yk' (by rwa [add_left_comm]) yc
  · exact kk rfl
  · exact third l.s1.s2 yk yk' (by rwa [add_comm (y _) (y a), add_left_comm] ) ya
  · exact third l.s2.s1 yk yk' (by rwa [add_left_comm, add_comm (y _) (y b)]) yb
  · exact third l.s2.s1.s2 yk yk' (by
      have e' : y k + (y k' + y a) = y a + (y k' + y k) := by ring
      rwa [e']) ya
  · exact kk rfl

lemma outer (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L)
    (n5 : ∀ i, i ≠ 5 → ¬Nr v x o i 5) {p : Fin 6} (hp : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  have xp := N.nfar h (n5 p hp)
  have nf (i) (i5 : i ≠ 5) : ¬Nr v x o 5 i := fun q => n5 i i5 (nsym q)
  obtain ⟨q, qp, n⟩ : ∃ q, q ≠ p ∧ Nr v x o p q := by
    by_contra c
    push Not at c
    have := N.solo h g hp c
    grind
  have q5 : q ≠ 5 := by rintro rfl; exact n5 p hp n
  obtain ⟨c, d, e, l⟩ := Lab.two p q (Ne.symm qp) hp q5
  obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  -- a body not close to the four others is alone
  have alone {a b c d e : Fin 6} (l : Lab a b c d e) (h1 : ¬Nr v x o a e) (h2 : ¬Nr v x o b e)
      (h3 : ¬Nr v x o c e) (h4 : ¬Nr v x o d e) : ∀ j, j ≠ e → ¬Nr v x o e j := by
    intro j je w
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1 (nsym w)
    · exact h2 (nsym w)
    · exact h3 (nsym w)
    · exact h4 (nsym w)
    · exact je rfl
    · exact n5 e l.ne.2.2.2.2 w
  have two1 {c d e : Fin 6} (l : Lab p q c d e) (h1 : Nr v x o p c) (h2 : Nr v x o p d)
      (h3 : ¬Nr v x o p e) : False :=
    N.p41 h g l (n5 p hp) n h1 h2 (alone l h3 (fun w => h3 (ntr h n w))
      (fun w => h3 (ntr h h1 w)) (fun w => h3 (ntr h h2 w)))
  have one1 {c d e : Fin 6} (l : Lab p q c d e) (h1 : Nr v x o p c) (h2 : ¬Nr v x o p d)
      (h3 : ¬Nr v x o p e) : False := by
    by_cases w : Nr v x o d e
    · exact N.p32 h g l n h1 (n5 p hp) w h2 (n5 d l.ne.2.2.2.1.2)
    · exact N.p311 h g l n h1 (n5 p hp)
        (alone l.s4 h2 (fun w => h2 (ntr h n w)) (fun w => h2 (ntr h h1 w)) (fun q => w (nsym q)))
        (alone l h3 (fun w => h3 (ntr h n w)) (fun w => h3 (ntr h h1 w)) w)
  by_cases h1 : Nr v x o p c <;> by_cases h2 : Nr v x o p d <;> by_cases h3 : Nr v x o p e
  · have z := h.sums l
    have w := fiveNe g.nat (vx h N hp xp n) (vx h N hp xp h1) (vx h N hp xp h2) (vx h N hp xp h3)
    rw [z, map_zero] at w
    exact vne (h.xz hp) w.symm
  · exact two1 l h1 h2 h3
  · exact two1 l.s4 h1 h3 h2
  · exact one1 l h1 h2 h3
  · exact two1 l.s3.s4 h2 h3 h1
  · exact one1 l.s3 h2 h1 h3
  · exact one1 l.s4.s3 h3 h1 h2
  · -- the pair is a class
    have pair1 {c d e : Fin 6} (l : Lab p q c d e) (h1 : ¬Nr v x o p c) (h2 : ¬Nr v x o p d)
        (h3 : ¬Nr v x o p e) (w : Nr v x o c d) (w' : ¬Nr v x o c e) : False :=
      N.p221 h g l n (n5 p hp) w (n5 c l.ne.2.2.1.2.2) h1
        (alone l h3 (fun q => h3 (ntr h n q)) w' (fun q => w' (ntr h w q)))
    by_cases w1 : Nr v x o c d <;> by_cases w2 : Nr v x o c e
    · exact N.p32 h g (a := c) (b := d) (c := e) (d := p) (e := q)
        l.s2.s1.s3.s2.s4.s3 w1 w2 (n5 c c5) n (fun q => h1 (nsym q)) (n5 p hp)
    · exact pair1 l h1 h2 h3 w1 w2
    · exact pair1 l.s4 h1 h3 h2 w2 w1
    · by_cases w3 : Nr v x o d e
      · exact pair1 l.s3.s4 h2 h3 h1 w3 (fun q => w1 (nsym q))
      · exact N.p2111 h g l n (n5 p hp)
          (alone l.s3.s4 h1 (fun w => h1 (ntr h n w)) (fun w => w1 (nsym w)) (fun w => w2 (nsym w)))
          (alone l.s4 h2 (fun w => h2 (ntr h n w)) w1 (fun w => w3 (nsym w)))
          (alone l h3 (fun w => h3 (ntr h n w)) w2 w3)

end Near
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

lemma Special.four (P : Special v C μ L) : 4 * C μ = 1 := by
  rw [P.mu, ← map_ofNat C 4, ← map_mul, ← map_one C]
  norm_num

lemma coreOf (h : Sys C μ L t x y) (G : Good v C μ L) {d e : Fin 6} (d5 : d ≠ 5) (e5 : e ≠ 5)
    (de : d ≠ e) (neg : Df v x d 5 + Df v y d 5 < 0) (sx : v (x d + x e) < v (x d))
    (sy : v (y d + y e) < v (y d)) :
    Core v x y d e (Df v x d 5) (Df v y d 5) := by
  have go {x y : Fin 6 → K} (h : Sys C μ L t x y) (sx : v (x d + x e) < v (x d)) :
      Df v x e 5 = Df v x d 5 ∧ Df v x d e = Df v x d 5 := by
    obtain ⟨z1, z2⟩ := Sys.sizeSum G.nat sx
    have a := h.xz d5
    have b := h.xz e5
    rw [h.d5, h.d5]
    exact ⟨le_antisymm ((lg_le b a).mpr z1.le) ((lg_le a b).mpr z1.ge),
      le_antisymm ((lg_le (h.xne de) a).mpr z2.le) ((lg_le a (h.xne de)).mpr z2.ge)⟩
  obtain ⟨a1, a2⟩ := go h sx
  obtain ⟨b1, b2⟩ := go h.flip sy
  exact ⟨d5, e5, de, rfl, a1, a2, rfl, b1, b2, neg, sx, sy⟩

namespace Near
variable {o : Fin 6}

lemma xsmall (N : Near v t x o) (h : Sys C μ L t x y) {i : Fin 6} (i5 : i ≠ 5)
    (n : Nr v x o i 5) : v (x i) < v (x o) := (h.v55 i5 N.unit).mpr (nlt n i5)

lemma inner1 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) {d : Fin 6} (d5 : d ≠ 5)
    (n : Nr v x o d 5) (out : ∀ j, j ≠ d → j ≠ 5 → ¬Nr v x o d j) : False := by
  have s := N.cls h g d {d, 5} (fun i => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact n
    · intro m
      by_contra c
      push Not at c
      exact out i c.1 c.2 m)
  rw [Finset.sum_pair d5, ms_unit d5, h.y5, mul_zero, add_zero, one_mul, N.vy h d5] at s
  exact ((N.dy h d5).2 (nlt n d5)).not_ge s

lemma inner2 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) (hμ : Special v C μ L)
    {a b c d e : Fin 6}
    (l : Lab a b c d e) (nd : Nr v x o d 5) (ne : Nr v x o e 5) (na : ¬Nr v x o a 5)
    (nb : ¬Nr v x o b 5) (nc : ¬Nr v x o c 5) {p : Fin 6} (hp : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  have nde := ntr h nd (nsym ne)
  have s := N.cls h g 5 {d, e, 5} (fun i => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact nsym nd
      · exact nsym ne
      · exact Or.inl rfl
    · intro m
      rcases l.cov i with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (na (nsym m)).elim
      · exact (nb (nsym m)).elim
      · exact (nc (nsym m)).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  rw [Finset.sum_insert (by simp [de, d5]), Finset.sum_pair e5, ms_unit d5, ms_unit e5, h.y5,
    mul_zero, add_zero, one_mul, one_mul] at s
  obtain ⟨big, eq, lt⟩ := N.pair h d5 e5 de (nlt nde de) s
  have xa := N.nfar h na
  have xb := N.nfar h nb
  have xc := N.nfar h nc
  -- the case of a pair and a separate body
  have two1 {a b c : Fin 6} (l : Lab a b c d e) (na : ¬Nr v x o a 5) (nb : ¬Nr v x o b 5)
      (nc : ¬Nr v x o c 5) (w : Nr v x o a b) (w' : ¬Nr v x o a c) : False := by
    obtain ⟨⟨ab, ac, ad, ae, a5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
    obtain ⟨ba, eb, -⟩ := N.duo h g a5 b5 ab w (fun j ja jb q => by
      rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ja rfl
      · exact jb rfl
      · exact w' q
      · exact na (ntr h q nd)
      · exact na (ntr h q ne)
      · exact na q)
    have oc : ∀ j, j ≠ c → ¬Nr v x o c j := by
      intro j jc q
      rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact w' (nsym q)
      · exact w' (ntr h w (nsym q))
      · exact jc rfl
      · exact nc (ntr h q nd)
      · exact nc (ntr h q ne)
      · exact nc q
    have yc := N.solo h g c5 oc
    obtain ⟨k, k5, kc, fk, im⟩ := N.centre h g c5 (N.nfar h nc) yc
    have xa := N.nfar h na
    have xb := N.nfar h nb
    have xc := N.nfar h nc
    have main {d e : Fin 6} (l : Lab a b c d e) (nd : Nr v x o d 5) (ne : Nr v x o e 5)
        (fd : 3 • Tl v t 5 d + Df v x 5 d = Df v x o 5)
        (big : -Df v x o 5 < Df v y d 5) (eq : Df v y e 5 = Df v y d 5)
        (lt : v (y d + y e) < v (y d)) : False := by
      obtain ⟨-, ⟨-, -, -, -⟩, -, ⟨de, d5⟩, e5⟩ := l.ne
      have sy := Df_symm (v := v) y d 5
      have rd := h.rel (v := v) d5.symm
      have off (i) (hi : Nr v x o i 5) (j) (j5 : j ≠ 5) (jd : j ≠ d) (je : j ≠ e) :
          i ≠ j ∧ 3 • Tl v t i j + Df v y i j ≤ -Df v x o 5 := by
        have w : ¬Nr v x o i j := by
          intro q
          have q' := ntr h (nsym q) hi
          rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
          · exact na q'
          · exact nb q'
          · exact nc q'
          · exact jd rfl
          · exact je rfl
          · exact j5 rfl
        have ij : i ≠ j := fun q => w (Or.inl q)
        exact ⟨ij, N.gy h ij (N.nfar h w)⟩
      have G : Df v y d 5 < 3 • Tl v t 5 d + Df v y 5 d := by grind
      have ts := h.tsymm (v := v) d 5
      have h1 := h.flip.two g de (h.flip.fne d5.symm) (i := 5) (fun j j5 jd je => by
        rw [h.flip.lgf d5.symm]
        have := (off 5 (Or.inl rfl) j j5 jd je).2
        grind) (fun q => (q rfl).elim)
      have h2 := h.flip.two g e5 (h.flip.fne d5.symm) (i := d) (fun j jd je j5 => by
        rw [h.flip.lgf d5.symm]
        have := (off d nd j j5 jd je).2
        grind) (fun _ => by rw [h.flip.lgf d5.symm]; exact G)
      rw [ms_unit d5, ms_unit e5, one_mul, one_mul, h.y5, sub_zero, sub_zero] at h1
      have m5 : ms μ 5 = μ := if_pos rfl
      rw [ms_unit e5, m5, one_mul, h.y5, zero_sub, sub_zero, h.symm d 5] at h2
      have c1 := h.chord 5 d d5.symm
      have c2 := h.chord 5 e e5.symm
      rw [h.x5, h.y5, sub_zero, sub_zero] at c1 c2
      have m := pairMass g.nat c1 c2 (h.chord d e de) h1 lt (by
        have r : t d e ^ 3 * (y e - y d) - C μ * (t 5 d ^ 3 * y d) =
          t d e ^ 3 * (y e - y d) + C μ * (t 5 d ^ 3 * -y d) := by ring
        rw [r]; exact h2) (g.triv μ g.mu.ne') hμ.four
      have sx := Df_symm (v := v) x d 5
      exact (coreOf h g d5 e5 de (by grind) m lt).false h g hμ hp pole
    rcases l.cov k with rfl|rfl|rfl|rfl|rfl|rfl
    · have := im xa; grind
    · have := im xb; grind
    · exact kc rfl
    · exact main l nd ne fk big eq lt
    · obtain ⟨s1, -⟩ := Sys.sizeSum g.nat lt
      exact main l.s4 ne nd fk (by rwa [eq]) eq.symm (by rwa [add_comm, s1])
    · exact k5 rfl
  by_cases w1 : Nr v x o a b <;> by_cases w2 : Nr v x o a c
  · have z := h.sums l
    have u := threeNe g.nat (vx h N a5 xa w1) (vx h N a5 xa w2)
    have e' : x a + (x b + x c) = -(x d + x e) := by linear_combination z
    rw [e', v.map_neg, vtop h N a5 xa] at u
    exact lt_irrefl _ (u ▸ v.map_add_lt (N.xsmall h d5 nd) (N.xsmall h e5 ne))
  · exact two1 l na nb nc w1 w2
  · exact two1 l.s2 na nc nb w2 w1
  by_cases w3 : Nr v x o b c
  · exact two1 l.s1.s2 nb nc na w3 (fun q => w1 (nsym q))
  have sg (i) (i5 : i ≠ 5) (id : i ≠ d) (ie : i ≠ e) : ∀ j, j ≠ i → ¬Nr v x o i j := by
    have q (i j) (ni : ¬Nr v x o i 5) (hj : Nr v x o j 5) : ¬Nr v x o i j :=
      fun r => ni (ntr h r hj)
    intro j ji
    rcases l.cov i with rfl|rfl|rfl|rfl|rfl|rfl
    · rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (ji rfl).elim
      · exact w1
      · exact w2
      · exact q _ _ na nd
      · exact q _ _ na ne
      · exact na
    · rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun r => w1 (nsym r)
      · exact (ji rfl).elim
      · exact w3
      · exact q _ _ nb nd
      · exact q _ _ nb ne
      · exact nb
    · rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun r => w2 (nsym r)
      · exact fun r => w3 (nsym r)
      · exact (ji rfl).elim
      · exact q _ _ nc nd
      · exact q _ _ nc ne
      · exact nc
    · exact (id rfl).elim
    · exact (ie rfl).elim
    · exact (i5 rfl).elim
  have low (i) (i5 : i ≠ 5) (id : i ≠ d) (ie : i ≠ e) : Df v y i 5 = -Df v x o 5 :=
    N.solo h g i5 (sg i i5 id ie)
  have pde (i) (i5 : i ≠ 5) (q : 0 < Df v x i 5 + Df v y i 5) : i = d ∨ i = e := by
    by_contra r
    push Not at r
    have := low i i5 r.1 r.2
    have := N.pos i i5
    grind
  obtain ⟨q, q5, qp, pole'⟩ := h.poles hp pole
  have pd : 0 < Df v x d 5 + Df v y d 5 ∧ 0 < Df v x e 5 + Df v y e 5 := by
    rcases pde p hp pole with rfl | rfl <;> rcases pde q q5 pole' with rfl | rfl
    · exact (qp rfl).elim
    · exact ⟨pole, pole'⟩
    · exact ⟨pole', pole⟩
    · exact (qp rfl).elim
  refine h.twoPoles g d5 e5 de lt pd.1 pd.2 ?_ ?_
  · intro j jd je j5
    rw [low j j5 jd je]; exact big
  · intro j k jd je j5 kd ke k5 jk
    rw [N.nfar h (sg j j5 jd je k jk.symm)]
    have := N.pos d d5
    grind

end Near
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

namespace Near
variable {o : Fin 6}

structure Tri (v : Valuation K Γ) (x y : Fin 6 → K) (o a b d e f : Fin 6) : Prop where
  lab : Lab a b d e f
  ya : Df v y a 5 = -Df v x o 5
  yb : Df v y b 5 = -Df v x o 5
  xab : Df v x a b = Df v x o 5
  xa : ∀ i, i = d ∨ i = e ∨ i = f ∨ i = 5 → Df v x i a = Df v x o 5
  xb : ∀ i, i = d ∨ i = e ∨ i = f ∨ i = 5 → Df v x i b = Df v x o 5
  sum : v (y d + (y e + y f)) ≤ v (x o)⁻¹

namespace Tri
variable {a b d e f : Fin 6}

lemma s4 (T : Tri v x y o a b d e f) : Tri v x y o a b d f e :=
  ⟨T.lab.s4, T.ya, T.yb, T.xab, fun i hi => T.xa i (by tauto), fun i hi => T.xb i (by tauto),
    by rw [add_comm (y f)]; exact T.sum⟩

lemma s3 (T : Tri v x y o a b d e f) : Tri v x y o a b e d f :=
  ⟨T.lab.s3, T.ya, T.yb, T.xab, fun i hi => T.xa i (by tauto), fun i hi => T.xb i (by tauto),
    by rw [add_left_comm]; exact T.sum⟩

end Tri

variable {a b d e f : Fin 6}

lemma alpha (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L)
    (T : Tri v x y o a b d e f) (big : -Df v x o 5 < Df v y d 5) (eq : Df v y e 5 = Df v y d 5)
    (low : Df v y f 5 < Df v y d 5) (lt : v (y d + y e) < v (y d))
    (pp : (0 < Df v x d 5 + Df v y d 5) ∨ (0 < Df v x e 5 + Df v y e 5)) : False := by
  obtain ⟨⟨ab, ad, ae, af, a5⟩, ⟨bd, be, bf, b5⟩, ⟨de, df, d5⟩, ⟨ef, e5⟩, f5⟩ := T.lab.ne
  obtain ⟨s1, s2⟩ := Sys.sizeSum g.nat lt
  have yde : Df v y d e = Df v y d 5 := by
    rw [h.flip.d5]
    exact le_antisymm ((lg_le (h.yne de) (h.flip.xz d5)).mpr s2.le)
      ((lg_le (h.flip.xz d5) (h.yne de)).mpr s2.ge)
  have small (j) (jd : j ≠ d) (je : j ≠ e) (j5 : j ≠ 5) : Df v y j 5 < Df v y d 5 := by
    have ya := T.ya
    have yb := T.yb
    rcases T.lab.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [ya]; exact big
    · rw [yb]; exact big
    · exact (jd rfl).elim
    · exact (je rfl).elim
    · exact low
    · exact (j5 rfl).elim
  have single {d e : Fin 6} (T : Tri v x y o a b d e f) (small : ∀ j, j ≠ d → j ≠ e → j ≠ 5 →
      Df v y j 5 < Df v y d 5) (yde : Df v y d e = Df v y d 5) (big : -Df v x o 5 < Df v y d 5)
      (eq : Df v y e 5 = Df v y d 5)
      (p : 0 < Df v x d 5 + Df v y d 5) (q : ¬0 < Df v x e 5 + Df v y e 5) : False := by
    obtain ⟨⟨ab, ad, ae, af, a5⟩, ⟨bd, be, bf, b5⟩, ⟨de, df, d5⟩, ⟨ef, e5⟩, f5⟩ := T.lab.ne
    have far (j) (jd : j ≠ d) : Df v y d j = Df v y d 5 := by
      by_cases je : j = e
      · subst je; exact yde
      by_cases j5 : j = 5
      · subst j5; rfl
      have l := small j jd je j5
      have u1 := h.flip.um (v := v) jd.symm j5 d5
      have u2 := h.flip.um (v := v) d5 (Ne.symm j5) jd.symm
      have s := Df_symm (v := v) y 5 j
      grind
    obtain ⟨j, k, jd, kd, jk, l1, l2, -⟩ := h.near2 g d5 p far
    have must (j) (jd : j ≠ d) (l : Df v x d j < -Df v y d 5) : j = f := by
      have w1 := T.xa d (Or.inl rfl)
      have w2 := T.xb d (Or.inl rfl)
      rcases T.lab.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · grind
      · grind
      · exact (jd rfl).elim
      · have u1 := h.um (v := v) de e5 d5
        grind
      · rfl
      · grind
    exact jk ((must j jd l1).trans (must k kd (by rw [l2]; exact l1)).symm)
  by_cases p : 0 < Df v x d 5 + Df v y d 5 <;> by_cases q : 0 < Df v x e 5 + Df v y e 5
  · refine h.twoPoles g d5 e5 de lt p q small ?_
    intro j k jd je j5 kd ke k5 jk
    have xab := T.xab
    have w1 := T.xa f (Or.inr (Or.inr (Or.inl rfl)))
    have w2 := T.xb f (Or.inr (Or.inr (Or.inl rfl)))
    have w3 := Df_symm (v := v) x j k
    have : Df v x j k = Df v x o 5 := by
      rcases T.lab.cov j with rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
      all_goals rcases T.lab.cov k with rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
      all_goals first | exact xab | exact w1 | exact w2 | (rw [w3]; first | exact xab | exact w1 | exact w2)
    rw [this]
    have := N.pos d d5
    grind
  · exact single T small yde big eq p q
  · refine single T.s3 (fun j je jd j5 => by rw [eq]; exact small j jd je j5)
      (by rw [Df_symm, yde, eq]) (by rwa [eq]) eq.symm q p
  · exact pp.elim p q

lemma beta0 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L)
    (T : Tri v x y o a b d e f) (big : -Df v x o 5 < Df v y d 5) (eq : Df v y e 5 = Df v y d 5)
    (eq' : Df v y f 5 = Df v y d 5) (y1 : Df v y d e = Df v y d 5) (y2 : Df v y d f = Df v y d 5)
    (p : 0 < Df v x d 5 + Df v y d 5) : False := by
  obtain ⟨⟨ab, ad, ae, af, a5⟩, ⟨bd, be, bf, b5⟩, ⟨de, df, d5⟩, ⟨ef, e5⟩, f5⟩ := T.lab.ne
  have xd := N.pos d d5
  have yo (i) (i5 : i ≠ 5) (yi : Df v y i 5 = Df v y d 5) (j) (hj : j = a ∨ j = b ∨ j = 5)
      (ij : i ≠ j) : Df v y i j = Df v y d 5 := by
    have q : j = 5 ∨ (j ≠ 5 ∧ Df v y j 5 = -Df v x o 5) := by
      rcases hj with rfl | rfl | rfl
      · exact Or.inr ⟨a5, T.ya⟩
      · exact Or.inr ⟨b5, T.yb⟩
      · exact Or.inl rfl
    rcases q with rfl | ⟨j5, yj⟩
    · exact yi
    have u1 := h.flip.um (v := v) ij j5 i5
    have u2 := h.flip.um (v := v) i5 (Ne.symm j5) ij
    have s := Df_symm (v := v) y 5 j
    grind
  have far (j) (jd : j ≠ d) : Df v y d j = Df v y d 5 := by
    rcases T.lab.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact yo d d5 rfl _ (Or.inl rfl) jd.symm
    · exact yo d d5 rfl _ (Or.inr (Or.inl rfl)) jd.symm
    · exact (jd rfl).elim
    · exact y1
    · exact y2
    · rfl
  obtain ⟨j, k, jd, kd, jk, l1, l2, -⟩ := h.near2 g d5 p far
  have must (j) (jd : j ≠ d) (l : Df v x d j < -Df v y d 5) : j = e ∨ j = f := by
    have w1 := T.xa d (Or.inl rfl)
    have w2 := T.xb d (Or.inl rfl)
    rcases T.lab.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · grind
    · grind
    · exact (jd rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · grind
  have l3 : Df v x d k < -Df v y d 5 := by rw [l2]; exact l1
  have both : Df v x d e < -Df v y d 5 ∧ Df v x d f < -Df v y d 5 := by
    rcases must j jd l1 with rfl | rfl <;> rcases must k kd l3 with rfl | rfl
    · exact (jk rfl).elim
    · exact ⟨l1, l3⟩
    · exact ⟨l3, l1⟩
    · exact (jk rfl).elim
  have x5 (i) (id : i ≠ d) (i5 : i ≠ 5) (l : Df v x d i < -Df v y d 5) :
      Df v x i 5 = Df v x d 5 := by
    have u1 := h.um (v := v) id d5 i5
    have u2 := h.um (v := v) (Ne.symm id) i5 d5
    have s := Df_symm (v := v) x i d
    grind
  have z := h.gsum g {d, e, f} (h.xz d5) (fun i hi j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
    have hj' : j = a ∨ j = b ∨ j = 5 := by
      rcases T.lab.cov j with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hj.1 rfl).elim
      · exact (hj.2.1 rfl).elim
      · exact (hj.2.2 rfl).elim
      · exact Or.inr (Or.inr rfl)
    have ij : i ≠ j := by rintro rfl; tauto
    have hi' : i ≠ 5 ∧ Df v y i 5 = Df v y d 5 ∧ Df v x i 5 = Df v x d 5 := by
      rcases hi with rfl | rfl | rfl
      · exact ⟨d5, rfl, rfl⟩
      · exact ⟨e5, eq, x5 i de.symm e5 both.1⟩
      · exact ⟨f5, eq', x5 i df.symm f5 both.2⟩
    have yy := yo i hi'.1 hi'.2.1 j hj' ij
    have r := h.rel (v := v) ij
    rw [← h.d5]
    rcases hj' with rfl | rfl | rfl
    · have := T.xa i (by tauto)
      grind
    · have := T.xb i (by tauto)
      grind
    · have := hi'.2.2
      grind)
  rw [Finset.sum_insert (by simp [de, df]), Finset.sum_pair ef, ms_unit d5, ms_unit e5,
    ms_unit f5, one_mul, one_mul, one_mul, threeNe g.nat ((h.v5 de d5).mpr (by grind))
      ((h.v5 df d5).mpr (by grind))] at z
  exact lt_irrefl _ z

lemma beta1 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L)
    (T : Tri v x y o a b d e f) (big : -Df v x o 5 < Df v y d 5) (eq : Df v y e 5 = Df v y d 5)
    (eq' : Df v y f 5 = Df v y d 5) (y1 : Df v y d e < Df v y d 5)
    (pp : (0 < Df v x f 5 + Df v y f 5) ∨
      (0 < Df v x d 5 + Df v y d 5 ∧ 0 < Df v x e 5 + Df v y e 5)) : False := by
  obtain ⟨⟨ab, ad, ae, af, a5⟩, ⟨bd, be, bf, b5⟩, ⟨de, df, d5⟩, ⟨ef, e5⟩, f5⟩ := T.lab.ne
  have c1 : v (y e - y d) < v (y d) := (h.flip.v5 de d5).mpr y1
  have y2 : Df v y d f = Df v y d 5 := by
    have u1 := h.flip.um (v := v) d5 (Ne.symm f5) df
    have s := Df_symm (v := v) y 5 f
    refine le_antisymm (by grind) (le_of_not_gt fun l => ?_)
    have w := threeNe g.nat c1 ((h.flip.v5 df d5).mpr l)
    have q := T.sum
    rw [w, N.vy h d5] at q
    exact big.not_ge q
  have y3 : Df v y e f = Df v y d 5 := by
    have u1 := h.flip.um (v := v) e5 (Ne.symm f5) ef
    have u2 := h.flip.um (v := v) de ef df
    have s := Df_symm (v := v) y 5 f
    grind
  have fpole (q : 0 < Df v x f 5 + Df v y f 5) : False := by
    refine N.beta0 h g T.s4.s3 (by rwa [eq']) eq'.symm (by rw [eq, eq']) ?_ ?_ q
    · rw [Df_symm, y2, eq']
    · rw [Df_symm, y3, eq']
  by_cases q : 0 < Df v x f 5 + Df v y f 5
  · exact fpole q
  obtain ⟨p1, p2⟩ := pp.resolve_left q
  have z := h.flip.gsum g {d, e} (h.flip.xz d5) (fun i hi j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
    have hi' : i ≠ 5 ∧ i ≠ f ∧ Df v y i 5 = Df v y d 5 ∧ Df v y i f = Df v y d 5 ∧
        0 < Df v x i 5 + Df v y i 5 := by
      rcases hi with rfl | rfl
      · exact ⟨d5, df, rfl, y2, p1⟩
      · exact ⟨e5, ef, eq, y3, p2⟩
    have ij : i ≠ j := by rintro rfl; tauto
    have r := h.rel (v := v) ij
    rw [← h.flip.d5]
    have yo (j5 : j ≠ 5) (ij : i ≠ j) (yj : Df v y j 5 = -Df v x o 5) :
        Df v y i j = Df v y d 5 := by
      have u1 := h.flip.um (v := v) ij j5 hi'.1
      have u2 := h.flip.um (v := v) hi'.1 (Ne.symm j5) ij
      have s := Df_symm (v := v) y 5 j
      grind
    have xi := N.pos i hi'.1
    rcases T.lab.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · have := T.xa i (by tauto)
      have := yo a5 ij T.ya
      grind
    · have := T.xb i (by tauto)
      have := yo b5 ij T.yb
      grind
    · exact (hj.1 rfl).elim
    · exact (hj.2 rfl).elim
    · have u2 := h.um (v := v) hi'.2.1 f5 hi'.1
      grind
    · grind)
  rw [Finset.sum_pair de, ms_unit d5, ms_unit e5, one_mul, one_mul, twoNe g.nat c1] at z
  exact lt_irrefl _ z

end Near
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

lemma Lab.any : ∀ a : Fin 6, a ≠ 5 → ∃ b c d e, Lab a b c d e := by
  unfold Lab
  decide

namespace Near
variable {o : Fin 6}

lemma tw1 {A B D : Prop} (h : (A ∧ B) ∨ (A ∧ D) ∨ (B ∧ D)) : (A ∧ D) ∨ (A ∧ B) ∨ (D ∧ B) := by
  tauto
lemma tw2 {A B D : Prop} (h : (A ∧ B) ∨ (A ∧ D) ∨ (B ∧ D)) : (B ∧ A) ∨ (B ∧ D) ∨ (A ∧ D) := by
  tauto

lemma triGo (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L)
    {a b d e f : Fin 6} (T : Tri v x y o a b d e f)
    (big : -Df v x o 5 < Df v y d 5) {P : Fin 6 → Prop}
    (hP : ∀ i, P i → 0 < Df v x i 5 + Df v y i 5)
    (two : (P d ∧ P e) ∨ (P d ∧ P f) ∨ (P e ∧ P f))
    (l1 : Df v y f 5 < Df v y d 5) (l2 : Df v y e 5 ≤ Df v y d 5) : False := by
  obtain ⟨-, -, ⟨de, df, d5⟩, ⟨ef, e5⟩, f5⟩ := T.lab.ne
  have b1 : v (x o)⁻¹ < v (y d) := by
    rw [h.flip.d5, h.d5, ← lg_inv (h.xz N.unit)] at big
    exact (lg_lt (inv_ne_zero (h.xz N.unit)) (h.flip.xz d5)).mp big
  have lt : v (y d + y e) < v (y d) := by
    have e' : y d + y e = (y d + (y e + y f)) - y f := by ring
    rw [e']
    exact v.map_sub_lt (T.sum.trans_lt b1) ((h.flip.v55 f5 d5).mpr l1)
  obtain ⟨s1, -⟩ := Sys.sizeSum g.nat lt
  have eq : Df v y e 5 = Df v y d 5 := by
    rw [h.flip.d5, h.flip.d5]
    exact le_antisymm ((lg_le (h.flip.xz e5) (h.flip.xz d5)).mpr s1.le)
      ((lg_le (h.flip.xz d5) (h.flip.xz e5)).mpr s1.ge)
  exact N.alpha h g T big eq l1 lt (by
    rcases two with w | w | w
    · exact Or.inl (hP _ w.1)
    · exact Or.inl (hP _ w.1)
    · exact Or.inr (hP _ w.1))

lemma triEnd (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L)
    {a b d e f : Fin 6} (T : Tri v x y o a b d e f)
    (bd : -Df v x o 5 < Df v y d 5) (be' : -Df v x o 5 < Df v y e 5)
    (bf' : -Df v x o 5 < Df v y f 5) {P : Fin 6 → Prop}
    (hP : ∀ i, P i → 0 < Df v x i 5 + Df v y i 5)
    (two : (P d ∧ P e) ∨ (P d ∧ P f) ∨ (P e ∧ P f)) : False := by
  obtain ⟨-, -, ⟨de, df, d5⟩, ⟨ef, e5⟩, f5⟩ := T.lab.ne
  have g1 := N.triGo h g T bd hP two
  have g2 := N.triGo h g T.s4 bd hP (tw1 two)
  have g3 := N.triGo h g T.s3 be' hP (tw2 two)
  have g4 := N.triGo h g T.s3.s4 be' hP (tw1 (tw2 two))
  have g5 := N.triGo h g T.s4.s3 bf' hP (tw2 (tw1 two))
  have g6 := N.triGo h g T.s4.s3.s4 bf' hP (tw1 (tw2 (tw1 two)))
  have eqs : Df v y e 5 = Df v y d 5 ∧ Df v y f 5 = Df v y d 5 := by
    clear two T
    rcases lt_trichotomy (Df v y e 5) (Df v y d 5) with q1 | q1 | q1 <;>
    rcases lt_trichotomy (Df v y f 5) (Df v y d 5) with q2 | q2 | q2
    · exact (g1 q2 q1.le).elim
    · exact (g2 q1 q2.le).elim
    · exact (g6 q2 (q1.trans q2).le).elim
    · exact (g1 q2 q1.le).elim
    · exact ⟨q1, q2⟩
    · exact (g6 q2 (by rw [q1]; exact q2.le)).elim
    · exact (g3 (q2.trans q1) q1.le).elim
    · exact (g3 (by rw [q2]; exact q1) q1.le).elim
    · rcases le_total (Df v y e 5) (Df v y f 5) with q3 | q3
      · exact (g6 q2 q3).elim
      · exact (g4 q1 q3).elim
  obtain ⟨e1, e2⟩ := eqs
  have le {i j : Fin 6} (i5 : i ≠ 5) (j5 : j ≠ 5) (ij : i ≠ j) (q : Df v y j 5 = Df v y i 5) :
      Df v y i j ≤ Df v y i 5 := by
    have u := h.flip.um (v := v) i5 (Ne.symm j5) ij
    have s := Df_symm (v := v) y 5 j
    grind
  have l1 := le d5 e5 de e1
  have l2 := le d5 f5 df e2
  have l3 := le e5 f5 ef (by rw [e1, e2])
  have hd := hP d
  have he := hP e
  have hf := hP f
  rcases l1.lt_or_eq with q1 | q1
  · exact N.beta1 h g T bd e1 e2 q1 (by
      rcases two with w | w | w
      · exact Or.inr ⟨hd w.1, he w.2⟩
      · exact Or.inl (hf w.2)
      · exact Or.inl (hf w.2))
  rcases l2.lt_or_eq with q2 | q2
  · exact N.beta1 h g T.s4 bd e2 e1 q2 (by
      rcases two with w | w | w
      · exact Or.inl (he w.2)
      · exact Or.inr ⟨hd w.1, hf w.2⟩
      · exact Or.inl (he w.1))
  rcases l3.lt_or_eq with q3 | q3
  · exact N.beta1 h g T.s3.s4 be' (by rw [e1, e2]) e1.symm q3 (by
      rcases two with w | w | w
      · exact Or.inl (hd w.1)
      · exact Or.inl (hd w.1)
      · exact Or.inr ⟨he w.1, hf w.2⟩)
  rcases two with w | w | w
  · exact N.beta0 h g T bd e1 e2 q1 q2 (hd w.1)
  · exact N.beta0 h g T bd e1 e2 q1 q2 (hd w.1)
  · exact N.beta0 h g T.s3 be' e1.symm (by rw [e1, e2]) (by rw [Df_symm, q1, e1]) q3 (he w.1)

lemma inner3 (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L)
    {a b d e f : Fin 6} (l : Lab a b d e f) (na : ¬Nr v x o a 5) (nb : ¬Nr v x o b 5)
    (nd : Nr v x o d 5) (ne : Nr v x o e 5) (nf : Nr v x o f 5) {p : Fin 6} (hp : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨⟨ab, ad, ae, af, a5⟩, ⟨bd, be, bf, b5⟩, ⟨de, df, d5⟩, ⟨ef, e5⟩, f5⟩ := l.ne
  have xa := N.nfar h na
  have xb := N.nfar h nb
  have nab : ¬Nr v x o a b := by
    intro w
    have z := h.sums l
    have u := twoNe g.nat (vx h N a5 xa w)
    have e' : x a + x b = -(x d + x e + x f) := by linear_combination z
    rw [e', v.map_neg, vtop h N a5 xa] at u
    exact lt_irrefl _ (u ▸ v.map_add_lt (v.map_add_lt (N.xsmall h d5 nd) (N.xsmall h e5 ne))
      (N.xsmall h f5 nf))
  have near (i) (hi : i = d ∨ i = e ∨ i = f ∨ i = 5) : Nr v x o i 5 := by
    rcases hi with rfl | rfl | rfl | rfl
    · exact nd
    · exact ne
    · exact nf
    · exact Or.inl rfl
  have cross (i j) (hi : i = d ∨ i = e ∨ i = f ∨ i = 5) (nj : ¬Nr v x o j 5) :
      ¬Nr v x o i j := fun w => nj (ntr h (nsym w) (near i hi))
  have T : Tri v x y o a b d e f := by
    refine ⟨l, ?_, ?_, N.nfar h nab, fun i hi => N.nfar h (cross i a hi na),
      fun i hi => N.nfar h (cross i b hi nb), ?_⟩
    · apply N.solo h g a5
      intro j ja
      rcases l.cov j with q|q|q|q|q|q
      · exact (ja q).elim
      · rw [q]; exact nab
      all_goals exact fun w => cross j a (by tauto) na (nsym w)
    · apply N.solo h g b5
      intro j jb
      rcases l.cov j with q|q|q|q|q|q
      · rw [q]; exact fun w => nab (nsym w)
      · exact (jb q).elim
      all_goals exact fun w => cross j b (by tauto) nb (nsym w)
    · have s := N.cls h g 5 {d, e, f, 5} (fun i => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun w => nsym (near i w)
        · intro w
          rcases l.cov i with q|q|q|q|q|q
          · rw [q] at w; exact (na (nsym w)).elim
          · rw [q] at w; exact (nb (nsym w)).elim
          all_goals tauto)
      rw [Finset.sum_insert (by simp [de, df, d5]), Finset.sum_insert (by simp [ef, e5]),
        Finset.sum_pair f5, ms_unit d5, ms_unit e5, ms_unit f5, h.y5,
        mul_zero, add_zero, one_mul, one_mul, one_mul] at s
      exact s
  have big (i) (i5 : i ≠ 5) (n : Nr v x o i 5) : -Df v x o 5 < Df v y i 5 :=
    (N.dy h i5).2 (nlt n i5)
  have np (i) (i5 : i ≠ 5) (q : 0 < Df v x i 5 + Df v y i 5) : i = d ∨ i = e ∨ i = f := by
    have := N.pos i i5
    rcases l.cov i with r|r|r|r|r|r
    · rw [r] at q this; have := T.ya; grind
    · rw [r] at q this; have := T.yb; grind
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr r)
    · exact (i5 r).elim
  obtain ⟨q, q5, qp, pole'⟩ := h.poles hp pole
  let P := fun i => 0 < Df v x i 5 + Df v y i 5
  have two : (P d ∧ P e) ∨ (P d ∧ P f) ∨ (P e ∧ P f) := by
    have h1 := np p hp pole
    have h2 := np q q5 pole'
    have h3 : P p := pole
    have h4 : P q := pole'
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      (first | exact (qp rfl).elim | exact Or.inl ⟨h3, h4⟩ | exact Or.inl ⟨h4, h3⟩ | exact Or.inr (Or.inl ⟨h3, h4⟩) | exact Or.inr (Or.inl ⟨h4, h3⟩) | exact Or.inr (Or.inr ⟨h3, h4⟩) | exact Or.inr (Or.inr ⟨h4, h3⟩))
  exact N.triEnd h g T (big d d5 nd) (big e e5 ne) (big f f5 nf) (P := P) (fun _ q => q) two

/-- Under `Good` and `Special` (so μ = 1/4), a system satisfying `Near` has no pole at a unit. -/
theorem false (N : Near v t x o) (h : Sys C μ L t x y) (g : Good v C μ L) (hμ : Special v C μ L)
    {p : Fin 6} (hp : p ≠ 5) (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨b, c, d, e, l⟩ := Lab.any o N.unit
  obtain ⟨⟨ob, oc, od, oe, o5⟩, ⟨bc, bd, be, b5⟩, ⟨cd, ce, c5⟩, ⟨de, d5⟩, e5⟩ := l.ne
  have no : ¬Nr v x o o 5 := by
    rintro (q | q)
    · exact o5 q
    · exact lt_irrefl _ q
  have i1 {b c d e : Fin 6} (l : Lab o b c d e) (n1 : Nr v x o b 5) (n2 : ¬Nr v x o c 5)
      (n3 : ¬Nr v x o d 5) (n4 : ¬Nr v x o e 5) : False := by
    refine N.inner1 h g l.ne.2.1.2.2.2 n1 fun j jb j5 q => ?_
    have q' := ntr h (nsym q) n1
    rcases l.cov j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact no q'
    · exact jb rfl
    · exact n2 q'
    · exact n3 q'
    · exact n4 q'
    · exact j5 rfl
  have i2 {b c d e : Fin 6} (l : Lab o b c d e) (n1 : Nr v x o d 5) (n2 : Nr v x o e 5)
      (n3 : ¬Nr v x o b 5) (n4 : ¬Nr v x o c 5) : False :=
    N.inner2 h g hμ l n1 n2 no n3 n4 hp pole
  have i3 {b c d e : Fin 6} (l : Lab o b c d e) (n1 : ¬Nr v x o b 5) (n2 : Nr v x o c 5)
      (n3 : Nr v x o d 5) (n4 : Nr v x o e 5) : False :=
    N.inner3 h g l no n1 n2 n3 n4 hp pole
  by_cases nb : Nr v x o b 5 <;> by_cases nc : Nr v x o c 5 <;>
    by_cases nd : Nr v x o d 5 <;> by_cases ne : Nr v x o e 5
  · have z := h.sums l
    have e' : x o = -(x b + x c + (x d + x e)) := by linear_combination z
    have w : v (x o) < v (x o) := by
      conv_lhs => rw [e', v.map_neg]
      exact v.map_add_lt (v.map_add_lt (N.xsmall h b5 nb) (N.xsmall h c5 nc))
        (v.map_add_lt (N.xsmall h d5 nd) (N.xsmall h e5 ne))
    exact lt_irrefl _ w
  · exact i3 l.s4.s3.s2 ne nb nc nd
  · exact i3 l.s3.s2 nd nb nc ne
  · exact i2 l.s3.s2.s4.s3 nb nc nd ne
  · exact i3 l.s2 nc nb nd ne
  · exact i2 l.s2.s4.s3 nb nd nc ne
  · exact i2 l.s2.s3 nb ne nc nd
  · exact i1 l nb nc nd ne
  · exact i3 l nb nc nd ne
  · exact i2 l.s4.s3 nc nd nb ne
  · exact i2 l.s3 nc ne nb nd
  · exact i1 l.s2 nc nb nd ne
  · exact i2 l nd ne nb nc
  · exact i1 l.s3.s2 nd nb nc ne
  · exact i1 l.s4.s3.s2 ne nb nc nd
  · refine N.outer h g (fun i i5 => ?_) hp pole
    rcases l.cov i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact no
    · exact nb
    · exact nc
    · exact nd
    · exact ne
    · exact (i5 rfl).elim

end Near
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K}

/-- The forces on the two axes are at most f and g, and the coordinates are smaller than f and g. -/
structure Far (v : Valuation K Γ) (t : Fin 6 → Fin 6 → K) (x y : Fin 6 → K)
    (f g : Additive Γˣ) : Prop where
  fx : ∀ i j, i ≠ j → 3 • Tl v t i j + Df v x i j ≤ f
  fy : ∀ i j, i ≠ j → 3 • Tl v t i j + Df v y i j ≤ g
  px : ∀ i, i ≠ 5 → Df v x i 5 < f
  py : ∀ i, i ≠ 5 → Df v y i 5 < g

/-- Closeness of two bodies on the axis z, relative to f and g. -/
def Cl (v : Valuation K Γ) (z : Fin 6 → K) (f g : Additive Γˣ) (i j : Fin 6) : Prop :=
  i = j ∨ 4 • Df v z i j + 3 • g ≤ f

/-- Two distinct bodies whose force on the axis z attains f. -/
def St (v : Valuation K Γ) (t : Fin 6 → Fin 6 → K) (z : Fin 6 → K) (f : Additive Γˣ)
    (i j : Fin 6) : Prop := i ≠ j ∧ 3 • Tl v t i j + Df v z i j = f

variable {f g : Additive Γˣ}

lemma Cl.symm {z : Fin 6 → K} {i j : Fin 6} (n : Cl v z f g i j) : Cl v z f g j i := by
  rcases n with rfl | n
  · exact Or.inl rfl
  · exact Or.inr (by rwa [Df_symm])

lemma Cl.trans (h : Sys C μ L t x y) {i j k : Fin 6} (n : Cl v x f g i j)
    (m : Cl v x f g j k) : Cl v x f g i k := by
  by_cases ik : i = k
  · exact Or.inl ik
  by_cases ij : i = j
  · subst ij; exact m
  by_cases jk : j = k
  · subst jk; exact n
  have n' := n.resolve_left ij
  have m' := m.resolve_left jk
  have u := h.um (v := v) ij jk ik
  exact Or.inr (by grind)

lemma St.symm (h : Sys C μ L t x y) {z : Fin 6 → K} {i j : Fin 6} (n : St v t z f i j) :
    St v t z f j i := by
  refine ⟨n.1.symm, ?_⟩
  rw [h.tsymm, Df_symm]
  exact n.2

namespace Far

lemma flip (F : Far v t x y f g) : Far v t y x g f := ⟨F.fy, F.fx, F.py, F.px⟩

lemma dlt (F : Far v t x y f g) (h : Sys C μ L t x y) {i j : Fin 6} (ij : i ≠ j) :
    Df v x i j < f := by
  by_cases i5 : i = 5
  · subst i5; rw [Df_symm]; exact F.px j ij.symm
  by_cases j5 : j = 5
  · subst j5; exact F.px i i5
  have u := h.um (v := v) i5 (Ne.symm j5) ij
  have s := Df_symm (v := v) x 5 j
  have a := F.px i i5
  have b := F.px j j5
  grind

lemma st (F : Far v t x y f g) (h : Sys C μ L t x y) {i j : Fin 6} (s : St v t x f i j) :
    Cl v y g f i j ∧ 0 < Tl v t i j ∧ Df v x i j = f - 3 • Tl v t i j ∧
      Df v y i j = Tl v t i j - f ∧ 4 • Tl v t i j ≤ f + g := by
  obtain ⟨ij, e⟩ := s
  have r := h.rel (v := v) ij
  have a := F.fy i j ij
  have b := F.dlt h ij
  refine ⟨Or.inr ?_, ?_, ?_, ?_, ?_⟩ <;> grind

lemma both (F : Far v t x y f g) (h : Sys C μ L t x y) {i j : Fin 6} (ij : i ≠ j)
    (a : Cl v x f g i j) (b : Cl v y g f i j) : St v t x f i j ∧ St v t y g i j ∧
      4 • Df v x i j + 3 • g = f ∧ 4 • Df v y i j + 3 • f = g := by
  have a' := a.resolve_left ij
  have b' := b.resolve_left ij
  have r := h.rel (v := v) ij
  have c := F.fy i j ij
  have d := F.fx i j ij
  refine ⟨⟨ij, ?_⟩, ⟨ij, ?_⟩, ?_, ?_⟩ <;> grind

lemma next (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {i j : Fin 6}
    (s : St v t x f i j) : ∃ k, k ≠ j ∧ St v t x f i k := by
  obtain ⟨k, ki, kj, l⟩ := h.fdom G s.1 (fun i5 => by rw [s.2]; exact F.px i i5)
  refine ⟨k, kj, ki.symm, le_antisymm (F.fx i k ki.symm) ?_⟩
  rw [← s.2]
  exact l

lemma mid (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {i j k : Fin 6}
    (i5 : i ≠ 5) (j5 : j ≠ 5) (k5 : k ≠ 5) (ij : St v t x f j i) (ik : St v t x f k i)
    (jk : St v t x f j k)
    (oj : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t x f j l)
    (ok : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t x f k l) :
    ¬v ((x j - x i) + (x k - x i)) < v (x j - x i) := by
  intro o
  have lt {p l : Fin 6} (pl : p ≠ l) (n : ¬St v t x f p l) :
      3 • Tl v t p l + Df v x p l < f :=
    lt_of_le_of_ne (F.fx p l pl) fun e => n ⟨pl, e⟩
  have b1 := h.two G (i := j) (j := i) (k := k) ik.1.symm (h.fne ij.1)
    (fun l lj li lk => by rw [h.lgf ij.1, ij.2]; exact lt lj.symm (oj l li lj lk))
    (fun q => by rw [h.lgf ij.1, ij.2]; exact F.px j q)
  have b2 := h.two G (i := k) (j := i) (k := j) ij.1.symm (h.fne ik.1)
    (fun l lk li lj => by rw [h.lgf ik.1, ik.2]; exact lt lk.symm (ok l li lj lk))
    (fun q => by rw [h.lgf ik.1, ik.2]; exact F.px k q)
  rw [ms_unit i5, ms_unit k5, one_mul, one_mul] at b1
  rw [ms_unit i5, ms_unit j5, one_mul, one_mul] at b2
  refine middle G.nat (P := y j - y i) (p := x j - x i) (Q := y k - y i) (q := x k - x i)
    (t₁ := t j i) (t₂ := t k i) (t₃ := t j k) ?_ ?_ ?_ ?_ ?_ o
  · linear_combination h.chord j i ij.1
  · linear_combination h.chord k i ik.1
  · linear_combination h.chord j k jk.1
  · have e1 : t j i ^ 3 * (x j - x i) + t j k ^ 3 * (x j - x i - (x k - x i)) =
        -(t j i ^ 3 * (x i - x j) + t j k ^ 3 * (x k - x j)) := by ring
    have e2 : t j i ^ 3 * (x j - x i) = -(t j i ^ 3 * (x i - x j)) := by ring
    rw [e1, e2, v.map_neg, v.map_neg]
    exact b1
  · have e1 : t k i ^ 3 * (x k - x i) + t j k ^ 3 * (x k - x i - (x j - x i)) =
        -(t k i ^ 3 * (x i - x k) + t k j ^ 3 * (x j - x k)) := by rw [h.symm k j]; ring
    have e2 : t k i ^ 3 * (x k - x i) = -(t k i ^ 3 * (x i - x k)) := by ring
    rw [e1, e2, v.map_neg, v.map_neg]
    exact b2

lemma tri (F : Far v t x y f g) (h : Sys C μ L t x y) {i j k : Fin 6}
    (ij : St v t x f i j) (ik : St v t x f i k) (jk : St v t x f j k) :
    Tl v t i k = Tl v t i j ∧ Tl v t j k = Tl v t i j := by
  obtain ⟨-, -, a1, b1, -⟩ := F.st h ij
  obtain ⟨-, -, a2, b2, -⟩ := F.st h ik
  obtain ⟨-, -, a3, b3, -⟩ := F.st h jk
  have u1 := h.um (v := v) ij.1 jk.1 ik.1
  have u2 := h.um (v := v) ik.1 jk.1.symm ij.1
  have u3 := h.um (v := v) ij.1.symm ik.1 jk.1
  have w1 := h.flip.um (v := v) ij.1 jk.1 ik.1
  have w2 := h.flip.um (v := v) ik.1 jk.1.symm ij.1
  have w3 := h.flip.um (v := v) ij.1.symm ik.1 jk.1
  rw [Df_symm (v := v) x k j] at u2
  rw [Df_symm (v := v) y k j] at w2
  rw [Df_symm (v := v) x j i] at u3
  rw [Df_symm (v := v) y j i] at w3
  constructor <;> grind

lemma npole (h : Sys C μ L t x y) {i : Fin 6} (i5 : i ≠ 5) (p : 0 < Df v x i 5 + Df v y i 5) :
    Tl v t i 5 < 0 := by
  have r := h.rel (v := v) i5
  grind

end Far

lemma vlt1 {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (l : lg v a + lg v b < 0) : v (a * b) < 1 := by
  rw [← lg_mul ha hb, ← lg_one (v := v), lg_lt (mul_ne_zero ha hb) one_ne_zero, map_one] at l
  exact l

end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

lemma Sys.inert (h : Sys C μ L t x y) {a b c d e : Fin 6} (l : Lab a b c d e) :
    x a * y a + (x b * y b + (x c * y c + (x d * y d + x e * y e))) = 1 := by
  have p := h.inertia
  rw [l.sum, h.x5, zero_mul, add_zero] at p
  exact p

namespace Far

lemma da (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {a b d e k : Fin 6}
    (l : Lab a b d e k) (s1 : St v t x f 5 a) (s2 : St v t x f 5 b) (s3 : St v t x f a b)
    (r1 : St v t y g d e) (r2 : St v t y g d k) (r3 : St v t y g e k) : False := by
  obtain ⟨⟨ab, ad, ae, ak, a5⟩, ⟨bd, be, bk, b5⟩, ⟨de, dk, d5⟩, ⟨ek, e5⟩, k5⟩ := l.ne
  obtain ⟨e1, -⟩ := F.tri h s1 s2 s3
  obtain ⟨e2, e3⟩ := F.flip.tri h.flip r1 r2 r3
  obtain ⟨-, t1, x1, y1, q1⟩ := F.st h s1
  obtain ⟨-, -, x2, y2, -⟩ := F.st h s2
  obtain ⟨-, t2, y3, x3, q2⟩ := F.flip.st h.flip r1
  obtain ⟨-, -, y4, x4, -⟩ := F.flip.st h.flip r2
  have sx := Df_symm (v := v) x 5
  have sy := Df_symm (v := v) y 5
  have xa : lg v (x a) = f - 3 • Tl v t 5 a := by rw [← h.d5, ← sx, x1]
  have xb : lg v (x b) = f - 3 • Tl v t 5 a := by rw [← h.d5, ← sx, x2, e1]
  have ya : lg v (y a) = Tl v t 5 a - f := by rw [← h.flip.d5, ← sy, y1]
  have yb : lg v (y b) = Tl v t 5 a - f := by rw [← h.flip.d5, ← sy, y2, e1]
  have xz {i : Fin 6} (i5 : i ≠ 5) := h.xz i5
  have yz {i : Fin 6} (i5 : i ≠ 5) := h.flip.xz i5
  -- the bounds of the coordinates of the triple
  have top {z : Fin 6 → K} {m : Additive Γˣ} (zd : ∀ i, i ≠ 5 → z i ≠ 0)
      (sum : z a + (z b + (z d + (z e + z k))) = 0) (za : lg v (z a) ≤ m) (zb : lg v (z b) ≤ m)
      (n1 : z e - z d ≠ 0) (n2 : z k - z d ≠ 0) (ze : lg v (z e - z d) ≤ m)
      (zk : lg v (z k - z d) ≤ m) : lg v (z d) ≤ m := by
    refine le_of_not_gt fun q => ?_
    have c1 := (lg_lt n1 (zd d d5)).mp (ze.trans_lt q)
    have c2 := (lg_lt n2 (zd d d5)).mp (zk.trans_lt q)
    have c3 := (lg_lt (zd a a5) (zd d d5)).mp (za.trans_lt q)
    have c4 := (lg_lt (zd b b5) (zd d d5)).mp (zb.trans_lt q)
    have w := threeNe G.nat c1 c2
    have e' : z d + (z e + z k) = -(z a + z b) := by linear_combination sum
    rw [e', v.map_neg] at w
    exact lt_irrefl _ (w ▸ v.map_add_lt c3 c4)
  have mx (p q : Additive Γˣ) : p ≤ max p q ∧ q ≤ max p q := ⟨le_max_left _ _, le_max_right _ _⟩
  have m1 := mx (f - 3 • Tl v t 5 a) (Tl v t d e - g)
  have m2 := mx (Tl v t 5 a - f) (g - 3 • Tl v t d e)
  have xd := top (z := x) (fun i i5 => xz i5) (h.sums l) (m := max (f - 3 • Tl v t 5 a) (Tl v t d e - g))
    (by rw [xa]; exact m1.1) (by rw [xb]; exact m1.1) (h.xne de) (h.xne dk)
    (by rw [show lg v (x e - x d) = _ from x3]; exact m1.2)
    (by rw [show lg v (x k - x d) = _ from x4, e2]; exact m1.2)
  have yd := top (z := y) (fun i i5 => yz i5) (h.flip.sums l) (m := max (Tl v t 5 a - f) (g - 3 • Tl v t d e))
    (by rw [ya]; exact m2.1) (by rw [yb]; exact m2.1) (h.yne de) (h.yne dk)
    (by rw [show lg v (y e - y d) = _ from y3]; exact m2.2)
    (by rw [show lg v (y k - y d) = _ from y4, e2]; exact m2.2)
  have bd (i) (i5 : i ≠ 5) (di : d ≠ i) (w : Df v y d i ≤ g - 3 • Tl v t d e) :
      lg v (y i) ≤ max (Tl v t 5 a - f) (g - 3 • Tl v t d e) := by
    have u := h.flip.um (v := v) di.symm d5 i5
    rw [Df_symm (v := v) y i d, h.flip.d5, h.flip.d5] at u
    exact u.trans (max_le (w.trans m2.2) yd)
  have ye := bd e e5 de (by rw [y3])
  have yk := bd k k5 dk (by rw [y4, e2])
  have E := h.inert l
  have S := h.flip.sums l
  have e' : (1 : K) = (x a * y a + x b * y b) + (-(x d * y a) + -(x d * y b)) +
      ((x e - x d) * y e + (x k - x d) * y k) := by
    linear_combination -E + x d * S
  have o1 := vlt1 (v := v) (xz a5) (yz a5) (by rw [xa, ya]; grind)
  have o2 := vlt1 (v := v) (xz b5) (yz b5) (by rw [xb, yb]; grind)
  have o3 := vlt1 (v := v) (xz d5) (yz a5) (by rw [ya]; grind)
  have o4 := vlt1 (v := v) (xz d5) (yz b5) (by rw [yb]; grind)
  have o5 := vlt1 (v := v) (h.xne de) (yz e5) (by
    rw [show lg v (x e - x d) = _ from x3]; grind)
  have o6 := vlt1 (v := v) (h.xne dk) (yz k5) (by
    rw [show lg v (x k - x d) = _ from x4, e2]; grind)
  have w : v (1 : K) < 1 := by
    rw [e']
    exact v.map_add_lt (v.map_add_lt (v.map_add_lt o1 o2)
      (v.map_add_lt (by rwa [v.map_neg]) (by rwa [v.map_neg]))) (v.map_add_lt o5 o6)
  rw [map_one] at w
  exact lt_irrefl _ w

lemma db4 (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {i a j k b : Fin 6}
    (l : Lab i a j k b) (s1 : St v t x f 5 i) (s2 : St v t x f 5 a)
    (e : Tl v t 5 a = Tl v t 5 i)
    (n1 : Df v x i j < Df v x i 5) (n2 : Df v x i k < Df v x i 5) (n3 : Df v x i b < Df v x i 5)
    (w1 : ¬Cl v y g f j 5) (w2 : ¬Cl v y g f k 5) (w3 : ¬Cl v y g f b 5) : False := by
  obtain ⟨⟨ia, ij, ik, ib, i5⟩, ⟨aj, ak, ab, a5⟩, ⟨jk, jb, j5⟩, ⟨kb, k5⟩, b5⟩ := l.ne
  have n4 : v (4 : K) = 1 := by simpa using G.nat 4 (by decide)
  obtain ⟨c1, -, -, -, -⟩ := F.st h s1
  have near {j : Fin 6} (ij : i ≠ j) (n : Df v x i j < Df v x i 5) : v (x j - x i) < v (x i) :=
    (h.v5 ij i5).mpr n
  refine h.noFour G i5 a5 ia ?_ ?_ ?_
  · have z := h.sums l
    have e' : x a + 4 * x i = -((x j - x i) + (x k - x i) + (x b - x i)) := by
      linear_combination z
    rw [e', v.map_neg]
    exact v.map_add_lt (v.map_add_lt (near ij n1) (near ik n2)) (near ib n3)
  all_goals
    intro m m5 mi ma
    have hm : i ≠ m ∧ Df v x i m < Df v x i 5 ∧ ¬Cl v y g f m 5 := by
      rcases l.cov m with q|q|q|q|q|q
      · exact (mi q).elim
      · exact (ma q).elim
      · rw [q]; exact ⟨ij, n1, w1⟩
      · rw [q]; exact ⟨ik, n2, w2⟩
      · rw [q]; exact ⟨ib, n3, w3⟩
      · exact (m5 q).elim
    obtain ⟨im, nm, wm⟩ := hm
    have r1 := h.rel (v := v) m5.symm
    have r2 := h.rel (v := v) i5.symm
    have u1 := h.um (v := v) im.symm i5 m5
    have u2 := h.um (v := v) im m5 i5
    have sx := Df_symm (v := v) x m i
    have s3 := Df_symm (v := v) x 5 m
    have s4 := Df_symm (v := v) x 5 i
    have s5 := Df_symm (v := v) y 5 m
    have s6 := Df_symm (v := v) y 5 i
    have c1' := c1.resolve_left i5.symm
    unfold Cl at wm
    push Not at wm
    have wm' := wm.2
    clear w1 w2 w3 n1 n2 n3 near
    grind

lemma dc (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {i a b j k : Fin 6}
    (l : Lab i a b j k) (ci : Cl v y g f i 5) (ca : Cl v y g f a 5) (cb : Cl v y g f b 5)
    (nj : ¬Cl v y g f i j)
    (r1 : St v t y g j i) (r2 : St v t y g k i) (r3 : St v t y g j k)
    (oj : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t y g j l)
    (ok : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t y g k l) : False := by
  obtain ⟨⟨ia, ib, ij, ik, i5⟩, ⟨ab, aj, ak, a5⟩, ⟨bj, bk, b5⟩, ⟨jk, j5⟩, k5⟩ := l.ne
  refine F.flip.mid h.flip G i5 j5 k5 r1 r2 r3 oj ok ?_
  have s := h.flip.sums l
  have e' : y j - y i + (y k - y i) = -(3 * y i + (y a + y b)) := by linear_combination s
  have n3 : v (3 : K) = 1 := by simpa using G.nat 3 (by decide)
  have nj' : g < 4 • Df v y i j + 3 • f := by
    unfold Cl at nj
    push Not at nj
    exact nj.2
  have sm {m : Fin 6} (m5 : m ≠ 5) (c : Cl v y g f m 5) : v (y m) < v (y j - y i) := by
    rw [← lg_lt (h.flip.xz m5) (h.yne ij), ← h.flip.d5]
    have c' := c.resolve_left m5
    change _ < Df v y i j
    grind
  rw [e', v.map_neg]
  exact v.map_add_lt (by rw [map_mul, n3, one_mul]; exact sm i5 ci)
    (v.map_add_lt (sm a5 ca) (sm b5 cb))

end Far
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

lemma Sys.five (h : Sys C μ L t x y) (G : Good v C μ L) {i j k l m : Fin 6} (N : Lab i j k l m)
    (o : ¬v ((x j - x i) + (x k - x i)) < v (x j - x i))
    (e : v (x k - x i) = v (x j - x i)) (hl : v (x l - x i) < v (x j - x i))
    (hm : v (x m - x i) < v (x j - x i)) : v (x i) = v (x j - x i) := by
  have n5 : v (5 : K) = 1 := by simpa using G.nat 5 (by decide)
  have s := h.sums N
  have e1 : 5 * x i = -((x j - x i) + (x k - x i) + ((x l - x i) + (x m - x i))) := by
    linear_combination s
  have e2 : (x j - x i) + (x k - x i) = -(5 * x i + ((x l - x i) + (x m - x i))) := by
    linear_combination s
  have w : v (5 * x i) = v (x i) := by rw [map_mul, n5, one_mul]
  apply le_antisymm
  · rw [← w, e1, v.map_neg]
    exact v.map_add_le (v.map_add_le le_rfl e.le) (v.map_add_le hl.le hm.le)
  · refine le_of_not_gt fun q => o ?_
    rw [e2, v.map_neg]
    exact v.map_add_lt (by rwa [w]) (v.map_add_lt hl hm)

namespace Far

lemma dd (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {i j k l m : Fin 6}
    (N : Lab i j k l m) (s1 : St v t x f j i) (s2 : St v t x f k i) (s3 : St v t x f j k)
    (r1 : St v t y g l i) (r2 : St v t y g m i) (r3 : St v t y g l m)
    (oj : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t x f j l)
    (ok : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t x f k l)
    (ol : ∀ n, n ≠ i → n ≠ l → n ≠ m → ¬St v t y g l n)
    (om : ∀ n, n ≠ i → n ≠ l → n ≠ m → ¬St v t y g m n)
    (n1 : ¬Cl v x f g i j) (n2 : ¬Cl v y g f i l) {p : Fin 6} (p5 : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨⟨ij, ik, il, im, i5⟩, ⟨jk, jl, jm, j5⟩, ⟨kl, km, k5⟩, ⟨lm, l5⟩, m5⟩ := N.ne
  have mx := F.mid h G i5 j5 k5 s1 s2 s3 oj ok
  have my := F.flip.mid h.flip G i5 l5 m5 r1 r2 r3 ol om
  obtain ⟨e1, e2⟩ := F.tri h (s1.symm h) (s2.symm h) s3
  obtain ⟨e3, e4⟩ := F.flip.tri h.flip (r1.symm h.flip) (r2.symm h.flip) r3
  obtain ⟨-, t1, x1, y1, q1⟩ := F.st h (s1.symm h)
  obtain ⟨-, -, x2, y2, -⟩ := F.st h (s2.symm h)
  obtain ⟨-, t2, y3, x3, q2⟩ := F.flip.st h.flip (r1.symm h.flip)
  obtain ⟨-, -, y4, x4, -⟩ := F.flip.st h.flip (r2.symm h.flip)
  rw [e1] at x2 y2
  rw [e3] at x4 y4
  unfold Cl at n1 n2
  push Not at n1 n2
  have n1' := n1.2
  have n2' := n2.2
  have xi := h.five G N mx (v_eq (h.xne ik) (h.xne ij) (x2.trans x1.symm))
    ((lg_lt (h.xne il) (h.xne ij)).mp (by change Df v x i l < Df v x i j; grind))
    ((lg_lt (h.xne im) (h.xne ij)).mp (by change Df v x i m < Df v x i j; grind))
  have N' : Lab i l m j k := N.s3.s4.s2.s3
  have yi := h.flip.five G N' my (v_eq (h.yne im) (h.yne il) (y4.trans y3.symm))
    ((lg_lt (h.yne ij) (h.yne il)).mp (by change Df v y i j < Df v y i l; grind))
    ((lg_lt (h.yne ik) (h.yne il)).mp (by change Df v y i k < Df v y i l; grind))
  have lge {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (e : v a = v b) : lg v a = lg v b :=
    le_antisymm ((lg_le ha hb).mpr e.le) ((lg_le hb ha).mpr e.ge)
  have xi' : Df v x i 5 = f - 3 • Tl v t i j := by
    rw [h.d5, lge (h.xz i5) (h.xne ij) xi]; exact x1
  have yi' : Df v y i 5 = g - 3 • Tl v t i l := by
    rw [h.flip.d5, lge (h.flip.xz i5) (h.yne il) yi]; exact y3
  have bx (n) (n5 : n ≠ 5) (ni : i ≠ n) (w : Df v x i n ≤ f - 3 • Tl v t i j) :
      Df v x n 5 ≤ f - 3 • Tl v t i j := by
    have u := h.um (v := v) ni.symm i5 n5
    rw [Df_symm (v := v) x n i, xi'] at u
    exact u.trans (max_le w le_rfl)
  have by' (n) (n5 : n ≠ 5) (ni : i ≠ n) (w : Df v y i n ≤ g - 3 • Tl v t i l) :
      Df v y n 5 ≤ g - 3 • Tl v t i l := by
    have u := h.flip.um (v := v) ni.symm i5 n5
    rw [Df_symm (v := v) y n i, yi'] at u
    exact u.trans (max_le w le_rfl)
  have xj := bx j j5 ij x1.le
  have xk := bx k k5 ik x2.le
  have xl := bx l l5 il (by grind)
  have xm := bx m m5 im (by grind)
  have yl := by' l l5 il y3.le
  have ym := by' m m5 im y4.le
  have yj := by' j j5 ij (by grind)
  have yk := by' k k5 ik (by grind)
  have pos : 0 < (f - 3 • Tl v t i j) + (g - 3 • Tl v t i l) := by
    rcases N.cov p with q|q|q|q|q|q
    · subst q; rwa [xi', yi'] at pole
    · subst q; exact pole.trans_le (add_le_add xj yj)
    · subst q; exact pole.trans_le (add_le_add xk yk)
    · subst q; exact pole.trans_le (add_le_add xl yl)
    · subst q; exact pole.trans_le (add_le_add xm ym)
    · exact (p5 q).elim
  have E := h.inert N
  have Sx := h.sums N
  have Sy := h.flip.sums N
  have e' : 5 * (x i * y i) = -1 + -(y i * (x l - x i)) + -(y i * (x m - x i)) +
      (-(x i * (y j - y i)) + -(x i * (y k - y i))) +
      (x j * (y j - y i) + x k * (y k - y i)) + ((x l - x i) * y l + (x m - x i) * y m) := by
    linear_combination (-1 : K) * E + y i * Sx + x i * Sy
  rw [h.d5] at xi' xj xk
  rw [h.flip.d5] at yi' yl ym
  have xz {i : Fin 6} (i5 : i ≠ 5) := h.xz i5
  have yz {i : Fin 6} (i5 : i ≠ 5) := h.flip.xz i5
  have ng {a : K} (q : v a < 1) : v (-a) < 1 := by rwa [v.map_neg]
  have o1 := ng (vlt1 (v := v) (yz i5) (h.xne il) (by
    rw [yi', show lg v (x l - x i) = _ from x3]; grind))
  have o2 := ng (vlt1 (v := v) (yz i5) (h.xne im) (by
    rw [yi', show lg v (x m - x i) = _ from x4]; grind))
  have o3 := ng (vlt1 (v := v) (xz i5) (h.yne ij) (by
    rw [xi', show lg v (y j - y i) = _ from y1]; grind))
  have o4 := ng (vlt1 (v := v) (xz i5) (h.yne ik) (by
    rw [xi', show lg v (y k - y i) = _ from y2]; grind))
  have o5 := vlt1 (v := v) (xz j5) (h.yne ij) (by
    rw [show lg v (y j - y i) = _ from y1]; grind)
  have o6 := vlt1 (v := v) (xz k5) (h.yne ik) (by
    rw [show lg v (y k - y i) = _ from y2]; grind)
  have o7 := vlt1 (v := v) (h.xne il) (yz l5) (by
    rw [show lg v (x l - x i) = _ from x3]; grind)
  have o8 := vlt1 (v := v) (h.xne im) (yz m5) (by
    rw [show lg v (x m - x i) = _ from x4]; grind)
  have one : v (-1 : K) ≤ 1 := vmone.le
  have w : v (5 * (x i * y i)) ≤ 1 := by
    rw [e']
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le one o1.le) o2.le)
      (v.map_add_le o3.le o4.le)) (v.map_add_le o5.le o6.le)) (v.map_add_le o7.le o8.le)
  have n5 : v (5 : K) = 1 := by simpa using G.nat 5 (by decide)
  rw [map_mul, n5, one_mul, ← map_one v, ← lg_le (mul_ne_zero (xz i5) (yz i5)) one_ne_zero,
    lg_one, lg_mul (xz i5) (yz i5), xi', yi'] at w
  exact pos.not_ge w

lemma db3 (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {i a j k b : Fin 6}
    (N : Lab i a j k b) (s1 : St v t x f 5 i) (s2 : St v t x f 5 a) (s3 : St v t x f i a)
    (r1 : St v t y g j i) (r2 : St v t y g k i) (r3 : St v t y g j k)
    (oj : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t y g j l)
    (ok : ∀ l, l ≠ i → l ≠ j → l ≠ k → ¬St v t y g k l)
    (n1 : ¬Cl v x f g i 5) (n2 : ¬Cl v y g f i j)
    (w1 : ¬Cl v y g f j 5) (w2 : ¬Cl v y g f k 5) (w3 : ¬Cl v y g f b 5) {p : Fin 6} (p5 : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨⟨ia, ij, ik, ib, i5⟩, ⟨aj, ak, ab, a5⟩, ⟨jk, jb, j5⟩, ⟨kb, k5⟩, b5⟩ := N.ne
  have my := F.flip.mid h.flip G i5 j5 k5 r1 r2 r3 oj ok
  obtain ⟨e1, -⟩ := F.tri h s1 s2 s3
  obtain ⟨e3, -⟩ := F.flip.tri h.flip (r1.symm h.flip) (r2.symm h.flip) r3
  obtain ⟨-, t1, x1, y1, q1⟩ := F.st h s1
  obtain ⟨-, -, x2, y2, -⟩ := F.st h s2
  obtain ⟨-, t2, y3, x3, q2⟩ := F.flip.st h.flip (r1.symm h.flip)
  obtain ⟨-, -, y4, x4, -⟩ := F.flip.st h.flip (r2.symm h.flip)
  rw [e1] at x2 y2
  rw [e3] at x4 y4
  unfold Cl at n1 n2
  push Not at n1 n2
  have n1' := n1.2
  have n2' := n2.2
  have sx := Df_symm (v := v) x 5
  have sy := Df_symm (v := v) y 5
  have xi : Df v x i 5 = f - 3 • Tl v t 5 i := by rw [← sx, x1]
  have xa : Df v x a 5 = f - 3 • Tl v t 5 i := by rw [← sx, x2]
  have yi : Df v y i 5 = Tl v t 5 i - f := by rw [← sy, y1]
  have ya : Df v y a 5 = Tl v t 5 i - f := by rw [← sy, y2]
  have xz {i : Fin 6} (i5 : i ≠ 5) := h.xz i5
  have yz {i : Fin 6} (i5 : i ≠ 5) := h.flip.xz i5
  have bx (n) (n5 : n ≠ 5) (ni : i ≠ n) (w : Df v x i n ≤ f - 3 • Tl v t 5 i) :
      Df v x n 5 ≤ f - 3 • Tl v t 5 i := by
    have u := h.um (v := v) ni.symm i5 n5
    rw [Df_symm (v := v) x n i, xi] at u
    exact u.trans (max_le w le_rfl)
  have by' (n) (n5 : n ≠ 5) (ni : i ≠ n) (w : Df v y i n ≤ g - 3 • Tl v t i j) :
      Df v y n 5 ≤ g - 3 • Tl v t i j := by
    have u := h.flip.um (v := v) ni.symm i5 n5
    rw [Df_symm (v := v) y n i, yi] at u
    exact u.trans (max_le w (by grind))
  have xj := bx j j5 ij (by grind)
  have xk := bx k k5 ik (by grind)
  have yj := by' j j5 ij y3.le
  have yk := by' k k5 ik y4.le
  have n2k : v (2 : K) = 1 := by simpa using G.nat 2 (by decide)
  have n3k : v (3 : K) = 1 := by simpa using G.nat 3 (by decide)
  have Sx := h.sums N
  have Sy := h.flip.sums N
  have E := h.inert N
  -- the size of the second sum of the pair
  have small : v (y i) < v (y j - y i) := by
    rw [← lg_lt (yz i5) (h.yne ij), ← h.flip.d5, yi]
    change _ < Df v y i j
    grind
  have kj : v (y k - y i) = v (y j - y i) := v_eq (h.yne ik) (h.yne ij) (y4.trans y3.symm)
  have vS : v (y j + y k) = v (y j - y i) := by
    have q1 : v ((y j - y i) + (y k - y i)) = v (y j - y i) :=
      le_antisymm (v.map_add_le le_rfl kj.le) (not_lt.mp my)
    have e' : y j + y k = ((y j - y i) + (y k - y i)) + 2 * y i := by ring
    rw [e', v.map_add_eq_of_lt_left (by rwa [map_mul, n2k, one_mul, q1]), q1]
  have nS : y j + y k ≠ 0 := by
    intro z
    rw [z, map_zero] at vS
    exact vne (h.yne ij) vS.symm
  have lS : lg v (y j + y k) = g - 3 • Tl v t i j := by
    rw [← y3]
    exact le_antisymm ((lg_le nS (h.yne ij)).mpr vS.le) ((lg_le (h.yne ij) nS).mpr vS.ge)
  have yb : Df v y b 5 ≤ g - 3 • Tl v t i j := by
    rw [h.flip.d5, ← lS]
    refine (lg_le (yz b5) nS).mpr ?_
    have e' : y b = -((y j + y k) + (y i + y a)) := by linear_combination Sy
    have ya' : v (y a) = v (y i) := by
      rw [h.flip.d5] at yi ya
      exact v_eq (yz a5) (yz i5) (ya.trans yi.symm)
    rw [e', v.map_neg]
    exact v.map_add_le le_rfl (v.map_add_le (by rw [vS]; exact small.le)
      (by rw [vS, ya']; exact small.le))
  have xa' : v (x a) = v (x i) := by
    rw [h.d5] at xi xa
    exact v_eq (xz a5) (xz i5) (xa.trans xi.symm)
  have dj : v (x j - x i) < v (x i) := (h.v5 ij i5).mpr (by grind)
  have dk : v (x k - x i) < v (x i) := (h.v5 ik i5).mpr (by grind)
  have xb : Df v x b 5 ≤ f - 3 • Tl v t 5 i := by
    rw [← xi, h.d5, h.d5]
    refine (lg_le (xz b5) (xz i5)).mpr ?_
    have e' : x b = -(3 * x i + x a + ((x j - x i) + (x k - x i))) := by linear_combination Sx
    rw [e', v.map_neg]
    exact v.map_add_le (v.map_add_le (by rw [map_mul, n3k, one_mul]) xa'.le)
      (v.map_add_le dj.le dk.le)
  have pos : 0 < (f - 3 • Tl v t 5 i) + (g - 3 • Tl v t i j) := by
    rcases N.cov p with q|q|q|q|q|q
    · subst q; rw [xi, yi] at pole; grind
    · subst q; rw [xa, ya] at pole; grind
    · subst q; exact pole.trans_le (add_le_add xj yj)
    · subst q; exact pole.trans_le (add_le_add xk yk)
    · subst q; exact pole.trans_le (add_le_add xb yb)
    · exact (p5 q).elim
  have xi0 := xi
  rw [h.d5] at xi xa
  rw [h.flip.d5] at yi ya yj yk
  have ng {a : K} (q : v a < 1) : v (-a) < 1 := by rwa [v.map_neg]
  have m {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (l : lg v a + lg v b < 0) : v (a * b) ≤ 1 :=
    (vlt1 ha hb l).le
  have Xj : lg v (x j - x i) = Tl v t i j - g := x3
  have Xk : lg v (x k - x i) = Tl v t i j - g := x4
  have q : v (x a + 4 * x i) < v (x i) := by
    refine lt_of_not_ge fun big => ?_
    have nq : x a + 4 * x i ≠ 0 := by
      intro z
      rw [z, map_zero] at big
      exact vne (xz i5) (le_antisymm big zero_le)
    have lq : f - 3 • Tl v t 5 i ≤ lg v (x a + 4 * x i) := by
      rw [← xi]; exact (lg_le (xz i5) nq).mpr big
    have e' : (y j + y k) * (x a + 4 * x i) = 1 -
        ((x i * y i + x a * y a + ((x j - x i) * y j + (x k - x i) * y k)) +
        ((x j - x i) * (y j + y k) + (x k - x i) * (y j + y k)) +
        (3 * (x i * y i + x i * y a) + (x a * y i + x a * y a) +
          (((x j - x i) * y i + (x j - x i) * y a) + ((x k - x i) * y i + (x k - x i) * y a)))) := by
      linear_combination E + (y i + y a + (y j + y k)) * Sx - x b * Sy
    have w : v ((y j + y k) * (x a + 4 * x i)) ≤ 1 := by
      rw [e']
      refine vsub_le (map_one v).le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
        (m (xz i5) (yz i5) ?_) (m (xz a5) (yz a5) ?_)) (v.map_add_le
        (m (h.xne ij) (yz j5) ?_) (m (h.xne ik) (yz k5) ?_))) (v.map_add_le
        (m (h.xne ij) nS ?_) (m (h.xne ik) nS ?_))) (v.map_add_le (v.map_add_le
        (vmul_le n3k.le (v.map_add_le (m (xz i5) (yz i5) ?_) (m (xz i5) (yz a5) ?_)))
        (v.map_add_le (m (xz a5) (yz i5) ?_) (m (xz a5) (yz a5) ?_))) (v.map_add_le
        (v.map_add_le (m (h.xne ij) (yz i5) ?_) (m (h.xne ij) (yz a5) ?_))
        (v.map_add_le (m (h.xne ik) (yz i5) ?_) (m (h.xne ik) (yz a5) ?_)))))
      all_goals grind
    rw [← map_one v, ← lg_le (mul_ne_zero nS nq) one_ne_zero, lg_one, lg_mul nS nq, lS] at w
    grind
  refine F.db4 h G N s1 s2 e1 (by grind) (by grind) ?_ w1 w2 w3
  refine (h.v5 ib i5).mp ?_
  have e' : x b - x i = -((x a + 4 * x i) + ((x j - x i) + (x k - x i))) := by
    linear_combination Sx
  rw [e', v.map_neg]
  exact v.map_add_lt q (v.map_add_lt dj dk)

end Far
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

lemma Lab.three : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → a ≠ 5 → b ≠ 5 → c ≠ 5 →
    ∃ d e, Lab a b c d e := by
  unfold Lab
  decide +kernel

/-- No two bodies are close on both axes. -/
def Thin (v : Valuation K Γ) (x y : Fin 6 → K) (f g : Additive Γˣ) : Prop :=
  ∀ p q, p ≠ q → Cl v x f g p q → ¬Cl v y g f p q

namespace Far

lemma full (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {a b c p q : Fin 6}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (only : ∀ m, Cl v y g f a m → m = a ∨ m = b ∨ m = c)
    (s : St v t x f p q) (hp : Cl v y g f a p) :
    St v t x f a b ∧ St v t x f a c ∧ St v t x f b c := by
  have mem (m n) (w : St v t x f m n) (hm : Cl v y g f a m) : n = a ∨ n = b ∨ n = c :=
    only n (hm.trans h.flip (F.st h w).1)
  have two (m n) (w : St v t x f m n) (hm : Cl v y g f a m) :
      ∀ r, (r = a ∨ r = b ∨ r = c) → r ≠ m → St v t x f m r := by
    obtain ⟨k, kn, w'⟩ := F.next h G w
    have h1 := mem m n w hm
    have h2 := mem m k w' hm
    have h3 := only m hm
    have h4 := w.1
    have h5 := w'.1
    intro r hr rm
    have : r = n ∨ r = k := by
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        rcases h3 with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> simp_all
    rcases this with rfl | rfl
    · exact w
    · exact w'
  -- every member carries a leading force
  have all (r) (hr : r = a ∨ r = b ∨ r = c) : ∃ n, St v t x f r n ∧ Cl v y g f a r := by
    by_cases rp : r = p
    · subst rp; exact ⟨q, s, hp⟩
    have w := two p q s hp r hr rp
    exact ⟨p, w.symm h, hp.trans h.flip (F.st h w).1⟩
  obtain ⟨n, w, ca⟩ := all a (Or.inl rfl)
  obtain ⟨n', w', cb⟩ := all b (Or.inr (Or.inl rfl))
  exact ⟨two a n w ca b (Or.inr (Or.inl rfl)) ab.symm,
    two a n w ca c (Or.inr (Or.inr rfl)) ac.symm, two b n' w' cb c (Or.inr (Or.inr rfl)) bc.symm⟩

lemma none (F : Far v t x y f g) (h : Sys C μ L t x y) {a b c j : Fin 6}
    (only : ∀ m, Cl v y g f a m → m = a ∨ m = b ∨ m = c) (hj : Cl v y g f a j) (l : Fin 6)
    (la : l ≠ a) (lb : l ≠ b) (lc : l ≠ c) : ¬St v t x f j l := by
  intro w
  rcases only l (hj.trans h.flip (F.st h w).1) with q | q | q
  · exact la q
  · exact lb q
  · exact lc q

lemma meet (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (T : Thin v x y f g) {i j k a b : Fin 6} (N : Lab i j k a b)
    (ri : Cl v y g f i 5) (rj : ¬Cl v y g f j 5) (rk : ¬Cl v y g f k 5)
    (cj : Cl v x f g i j) (ck : Cl v x f g i k)
    {r s : Fin 6} (sy : St v t y g r s) (cr : Cl v x f g i r)
    {p q : Fin 6} (sx : St v t x f p q) (rp : Cl v y g f 5 p) {o : Fin 6} (o5 : o ≠ 5)
    (pole : 0 < Df v x o 5 + Df v y o 5) : False := by
  obtain ⟨⟨ij, ik, ia, ib, i5⟩, ⟨jk, ja, jb, j5⟩, ⟨ka, kb, k5⟩, ⟨ab, a5⟩, b5⟩ := N.ne
  have c5 : ¬Cl v x f g i 5 := fun w => T i 5 i5 w ri
  have nij : ¬Cl v y g f i j := T i j ij cj
  have out {m : Fin 6} (im : i ≠ m) (rm : Cl v y g f m 5) : ¬Cl v x f g i m :=
    fun w => T i m im w (ri.trans h.flip rm.symm)
  -- the column when it has three members
  have col (na : ¬Cl v x f g i a) (nb : ¬Cl v x f g i b) :
      ∀ m, Cl v x f g i m → m = i ∨ m = j ∨ m = k := by
    intro m w
    rcases N.cov m with q|q|q|q|q|q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
    · rw [q] at w; exact (na w).elim
    · rw [q] at w; exact (nb w).elim
    · rw [q] at w; exact (c5 w).elim
  -- exactly one further body in the row
  have one {a b : Fin 6} (N : Lab i j k a b) (ra : Cl v y g f a 5) (rb : ¬Cl v y g f b 5)
      (col : ¬Cl v x f g i a → ¬Cl v x f g i b → ∀ m, Cl v x f g i m → m = i ∨ m = j ∨ m = k) :
      False := by
    obtain ⟨⟨ij, ik, ia, ib, i5⟩, ⟨jk, ja, jb, j5⟩, ⟨ka, kb, k5⟩, ⟨ab, a5⟩, b5⟩ := N.ne
    obtain ⟨s1, s2, s3⟩ := F.full h G (a := 5) (b := i) (c := a) i5.symm a5.symm ia (fun m w => by
      rcases N.cov m with q|q|q|q|q|q
      · exact Or.inr (Or.inl q)
      · rw [q] at w; exact (rj w.symm).elim
      · rw [q] at w; exact (rk w.symm).elim
      · exact Or.inr (Or.inr q)
      · rw [q] at w; exact (rb w.symm).elim
      · exact Or.inl q) sx rp
    have N' : Lab i a j k b := N.s3.s2
    by_cases cb : Cl v x f g i b
    · have lt {m : Fin 6} (im : i ≠ m) (c : Cl v x f g i m) : Df v x i m < Df v x i 5 := by
        have c' := c.resolve_left im
        unfold Cl at c5
        push Not at c5
        have := c5.2
        grind
      exact F.db4 h G N' s1 s2 (F.tri h s1 s2 s3).1 (lt ij cj) (lt ik ck) (lt ib cb) rj rk rb
    · have O := col (out ia ra) cb
      obtain ⟨r1, r2, r3⟩ := F.flip.full h.flip G ij ik jk O sy cr
      exact F.db3 h G N' s1 s2 s3 (r1.symm h.flip) (r2.symm h.flip) r3
        (fun l li lj lk => F.flip.none h.flip O cj l li lj lk)
        (fun l li lj lk => F.flip.none h.flip O ck l li lj lk) c5 nij rj rk rb o5 pole
  by_cases ra : Cl v y g f a 5 <;> by_cases rb : Cl v y g f b 5
  · have O := col (out ia ra) (out ib rb)
    obtain ⟨r1, r2, r3⟩ := F.flip.full h.flip G ij ik jk O sy cr
    exact F.dc h G (N.s3.s4.s2.s3 : Lab i a b j k) ri ra rb nij (r1.symm h.flip)
      (r2.symm h.flip) r3
      (fun l li lj lk => F.flip.none h.flip O cj l li lj lk)
      (fun l li lj lk => F.flip.none h.flip O ck l li lj lk)
  · exact one N ra rb col
  · exact one N.s4 rb ra (fun x y => col y x)
  · -- the row has only two members
    have only (m) (w : Cl v y g f 5 m) : m = 5 ∨ m = i := by
      rcases N.cov m with q|q|q|q|q|q
      · exact Or.inr q
      · rw [q] at w; exact (rj w.symm).elim
      · rw [q] at w; exact (rk w.symm).elim
      · rw [q] at w; exact (ra w.symm).elim
      · rw [q] at w; exact (rb w.symm).elim
      · exact Or.inl q
    obtain ⟨n, nq, w⟩ := F.next h G sx
    have h1 := only p rp
    have h2 := only q (rp.trans h.flip (F.st h sx).1)
    have h3 := only n (rp.trans h.flip (F.st h w).1)
    have h4 := sx.1
    have h5 := w.1
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;>
      simp_all

lemma rowOnly (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (T : Thin v x y f g) {p q r s : Fin 6} (sx : St v t x f p q) (rp : Cl v y g f 5 p)
    (sy : St v t y g r s) (cr : ¬Cl v x f g r 5) {o : Fin 6} (o5 : o ≠ 5)
    (pole : 0 < Df v x o 5 + Df v y o 5) : False := by
  obtain ⟨w, ws, sy'⟩ := F.flip.next h.flip G sy
  have crs := (F.flip.st h.flip sy).1
  have crw := (F.flip.st h.flip sy').1
  have r5 : r ≠ 5 := by rintro rfl; exact cr (Or.inl rfl)
  have s5 : s ≠ 5 := by rintro rfl; exact cr crs
  have w5 : w ≠ 5 := by rintro rfl; exact cr crw
  obtain ⟨a, b, N⟩ := Lab.three r s w sy.1 sy'.1 (Ne.symm ws) r5 s5 w5
  obtain ⟨⟨rs, rw', ra, rb, -⟩, ⟨sw, sa, sb, -⟩, ⟨wa, wb, -⟩, ⟨ab, a5⟩, b5⟩ := N.ne
  have csw := crs.symm.trans h crw
  have ex {m n : Fin 6} (mn : m ≠ n) (c : Cl v x f g m n) (rm : Cl v y g f m 5) :
      ¬Cl v y g f n 5 := fun q => T m n mn c (rm.trans h.flip q.symm)
  by_cases h1 : Cl v y g f r 5
  · exact F.meet h G T N h1 (ex rs crs h1) (ex rw' crw h1) crs crw sy (Or.inl rfl) sx rp o5 pole
  by_cases h2 : Cl v y g f s 5
  · exact F.meet h G T N.s1 h2 h1 (ex sw csw h2) crs.symm csw sy crs.symm sx rp o5 pole
  by_cases h3 : Cl v y g f w 5
  · exact F.meet h G T N.s2.s1 h3 h1 h2 crw.symm csw.symm sy crw.symm sx rp o5 pole
  -- the row is the centre with a and b
  have only (m) (c : Cl v y g f 5 m) : m = 5 ∨ m = a ∨ m = b := by
    rcases N.cov m with q|q|q|q|q|q
    · rw [q] at c; exact (h1 c.symm).elim
    · rw [q] at c; exact (h2 c.symm).elim
    · rw [q] at c; exact (h3 c.symm).elim
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
    · exact Or.inl q
  obtain ⟨s1, s2, s3⟩ := F.full h G a5.symm b5.symm ab only sx rp
  have ra' := (F.st h s1).1.symm
  have rb' := (F.st h s2).1.symm
  have big {a b : Fin 6} (N : Lab r s w a b) (ra' : Cl v y g f a 5) (rb' : Cl v y g f b 5)
      (s1 : St v t x f 5 a) (s2 : St v t x f 5 b) (s3 : St v t x f a b)
      (c : Cl v x f g r a) : False := by
    have a5 := N.ne.2.2.2.1.2
    have c5 : ¬Cl v x f g a 5 := fun q => T a 5 a5 q ra'
    have lt {m : Fin 6} (im : a ≠ m) (c : Cl v x f g a m) : Df v x a m < Df v x a 5 := by
      have c' := c.resolve_left im
      unfold Cl at c5
      push Not at c5
      have := c5.2
      grind
    have n := N.ne
    exact F.db4 h G (N.s3.s2.s1.s4.s3.s2 : Lab a b r s w) s1 s2 (F.tri h s1 s2 s3).1
      (lt n.1.2.2.1.symm c.symm) (lt n.2.1.2.1.symm (c.symm.trans h crs))
      (lt n.2.2.1.1.symm (c.symm.trans h crw)) h1 h2 h3
  by_cases ca : Cl v x f g r a
  · exact big N ra' rb' s1 s2 s3 ca
  by_cases cb : Cl v x f g r b
  · exact big N.s4 rb' ra' s2 s1 (s3.symm h) cb
  obtain ⟨r1, r2, r3⟩ := F.flip.full h.flip G rs rw' sw (fun m c => by
    rcases N.cov m with q|q|q|q|q|q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr q)
    · rw [q] at c; exact (ca c).elim
    · rw [q] at c; exact (cb c).elim
    · rw [q] at c; exact (cr c).elim) sy (Or.inl rfl)
  exact F.da h G (N.s3.s2.s1.s4.s3.s2 : Lab a b r s w) s1 s2 s3 r1 r2 r3

lemma cross (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (T : Thin v x y f g) {p q r s : Fin 6} (sx : St v t x f p q) (rp : Cl v y g f 5 p)
    (sy : St v t y g r s) (cr : Cl v x f g 5 r) {o : Fin 6} (o5 : o ≠ 5)
    (pole : 0 < Df v x o 5 + Df v y o 5) : False := by
  -- without a leading force at the centre on the first axis, the row is full
  have side {x y : Fin 6 → K} {f g : Additive Γˣ} (F : Far v t x y f g) (h : Sys C μ L t x y)
      (T : Thin v x y f g) {p q r s : Fin 6} (sx : St v t x f p q) (rp : Cl v y g f 5 p)
      (sy : St v t y g r s) (cr : Cl v x f g 5 r) (no : ∀ u, ¬St v t x f 5 u) : False := by
    obtain ⟨w, wq, sx'⟩ := F.next h G sx
    have cpq := (F.st h sx).1
    have cpw := (F.st h sx').1
    have p5 : p ≠ 5 := by rintro rfl; exact no _ sx
    have q5 : q ≠ 5 := by rintro rfl; exact no _ (sx.symm h)
    have w5 : w ≠ 5 := by rintro rfl; exact no _ (sx'.symm h)
    obtain ⟨a, b, N⟩ := Lab.three p q w sx.1 sx'.1 (Ne.symm wq) p5 q5 w5
    obtain ⟨⟨pq, pw, pa, pb, -⟩, ⟨qw, qa, qb, -⟩, ⟨wa, wb, -⟩, ⟨ab, a5⟩, b5⟩ := N.ne
    have rq := rp.trans h.flip cpq
    have rw' := rp.trans h.flip cpw
    have out {m : Fin 6} (m5 : m ≠ 5) (c : Cl v y g f 5 m) : ¬Cl v x f g 5 m :=
      fun q => T 5 m m5.symm q c
    obtain ⟨r1, r2, r3⟩ := F.flip.full h.flip G a5.symm b5.symm ab (fun m c => by
      rcases N.cov m with e|e|e|e|e|e
      · rw [e] at c; exact (out p5 rp c).elim
      · rw [e] at c; exact (out q5 rq c).elim
      · rw [e] at c; exact (out w5 rw' c).elim
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e) sy cr
    have ca := (F.flip.st h.flip r1).1
    have cb := (F.flip.st h.flip r2).1
    obtain ⟨n, np, u⟩ := F.next h G (sx.symm h)
    have nw : n = w := by
      have c := rq.trans h.flip (F.st h u).1
      rcases N.cov n with e|e|e|e|e|e
      · exact (np e).elim
      · exact (u.1 e.symm).elim
      · exact e
      · rw [e] at c; exact (out a5 c ca).elim
      · rw [e] at c; exact (out b5 c cb).elim
      · rw [e] at u; exact (no _ (u.symm h)).elim
    rw [nw] at u
    exact F.flip.da h.flip G (N.s3.s2.s1.s4.s3.s2 : Lab a b p q w) r1 r2 r3 sx sx' u
  by_cases n1 : ∀ u, ¬St v t x f 5 u
  · exact side F h T sx rp sy cr n1
  by_cases n2 : ∀ u, ¬St v t y g 5 u
  · exact side F.flip h.flip (fun p q pq c d => T p q pq d c) sy cr sx rp n2
  push Not at n1 n2
  obtain ⟨a, sa⟩ := n1
  obtain ⟨d, sd⟩ := n2
  obtain ⟨b, ba, sb⟩ := F.next h G sa
  obtain ⟨e, ed, se⟩ := F.flip.next h.flip G sd
  obtain ⟨o', o5', oo, pole'⟩ := h.poles o5 pole
  have np {u : Fin 6} (w : 0 < Tl v t 5 u) (u5 : u ≠ 5) : ¬0 < Df v x u 5 + Df v y u 5 := by
    intro q
    have := Far.npole h u5 q
    rw [h.tsymm] at this
    exact lt_irrefl _ (this.trans w)
  have na := np (F.st h sa).2.1 sa.1.symm
  have nb := np (F.st h sb).2.1 sb.1.symm
  have nd := np (F.flip.st h.flip sd).2.1 sd.1.symm
  have ne := np (F.flip.st h.flip se).2.1 se.1.symm
  have sep {m n : Fin 6} (sm : St v t x f 5 m) (sn : St v t y g 5 n) : m ≠ n := by
    rintro rfl
    exact T 5 m sm.1 (F.flip.st h.flip sn).1 (F.st h sm).1
  obtain ⟨c, N⟩ : ∃ c, Lab a b d e c := by
    obtain ⟨m, n, N⟩ := Lab.three a b d (Ne.symm ba) (sep sa sd) (sep sb sd) sa.1.symm sb.1.symm
      sd.1.symm
    rcases N.cov e with q|q|q|q|q|q
    · exact (sep sa se q.symm).elim
    · exact (sep sb se q.symm).elim
    · exact (ed q).elim
    · rw [q]; exact ⟨n, N⟩
    · rw [q]; exact ⟨m, N.s4⟩
    · exact (se.1 q.symm).elim
  have only (u) (u5 : u ≠ 5) (q : 0 < Df v x u 5 + Df v y u 5) : u = c := by
    rcases N.cov u with e|e|e|e|e|e
    · rw [e] at q; exact (na q).elim
    · rw [e] at q; exact (nb q).elim
    · rw [e] at q; exact (nd q).elim
    · rw [e] at q; exact (ne q).elim
    · exact e
    · exact (u5 e).elim
  exact oo ((only o' o5' pole').trans (only o o5 pole).symm)

lemma apart (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (T : Thin v x y f g) {p q r s : Fin 6} (sx : St v t x f p q) (rp : ¬Cl v y g f p 5)
    (sy : St v t y g r s) (cr : ¬Cl v x f g r 5) {o : Fin 6} (o5 : o ≠ 5)
    (pole : 0 < Df v x o 5 + Df v y o 5) : False := by
  obtain ⟨w, wq, sx'⟩ := F.next h G sx
  have cpq := (F.st h sx).1
  have cpw := (F.st h sx').1
  have p5 : p ≠ 5 := by rintro rfl; exact rp (Or.inl rfl)
  have q5 : q ≠ 5 := by rintro rfl; exact rp cpq
  have w5 : w ≠ 5 := by rintro rfl; exact rp cpw
  obtain ⟨a, b, N⟩ := Lab.three p q w sx.1 sx'.1 (Ne.symm wq) p5 q5 w5
  obtain ⟨⟨pq, pw, pa, pb, -⟩, ⟨qw, qa, qb, -⟩, ⟨wa, wb, -⟩, ⟨ab, a5⟩, b5⟩ := N.ne
  obtain ⟨u, us, sy'⟩ := F.flip.next h.flip G sy
  have crs := (F.flip.st h.flip sy).1
  have cru := (F.flip.st h.flip sy').1
  -- three members of the column
  let R := fun m => m = p ∨ m = q ∨ m = w
  have rowR (m) (hm : R m) : Cl v y g f p m := by
    rcases hm with e | e | e
    · exact Or.inl e.symm
    · rw [e]; exact cpq
    · rw [e]; exact cpw
  have uniq (m n) (hm : R m) (hn : R n) (cm : Cl v x f g r m) (cn : Cl v x f g r n) : m = n := by
    by_contra mn
    exact T m n mn (cm.symm.trans h cn) ((rowR m hm).symm.trans h.flip (rowR n hn))
  have cov' (m) (cm : Cl v x f g r m) : R m ∨ m = a ∨ m = b := by
    rcases N.cov m with e|e|e|e|e|e
    · exact Or.inl (Or.inl e)
    · exact Or.inl (Or.inr (Or.inl e))
    · exact Or.inl (Or.inr (Or.inr e))
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    · rw [e] at cm; exact (cr cm).elim
  have three : ∃ i, R i ∧ Cl v x f g r i ∧ Cl v x f g r a ∧ Cl v x f g r b := by
    have h1 := cov' r (Or.inl rfl)
    have h2 := cov' s crs
    have h3 := cov' u cru
    have rs := sy.1
    have ru := sy'.1
    have pick (m n k : Fin 6) (mn : m ≠ n) (mk : m ≠ k) (nk : n ≠ k) (cm : Cl v x f g r m)
        (cn : Cl v x f g r n) (ck : Cl v x f g r k) (hm : R m) (hn : R n ∨ n = a ∨ n = b)
        (hk : R k ∨ k = a ∨ k = b) :
        ∃ i, R i ∧ Cl v x f g r i ∧ Cl v x f g r a ∧ Cl v x f g r b := by
      rcases hn with hn | e | e
      · exact (mn (uniq m n hm hn cm cn)).elim
      · rcases hk with hk | e' | e'
        · exact (mk (uniq m k hm hk cm ck)).elim
        · exact (nk (e.trans e'.symm)).elim
        · exact ⟨m, hm, cm, e ▸ cn, e' ▸ ck⟩
      · rcases hk with hk | e' | e'
        · exact (mk (uniq m k hm hk cm ck)).elim
        · exact ⟨m, hm, cm, e' ▸ ck, e ▸ cn⟩
        · exact (nk (e.trans e'.symm)).elim
    rcases h1 with z | z
    · exact pick r s u rs ru us.symm (Or.inl rfl) crs cru z h2 h3
    rcases h2 with z' | z'
    · exact pick s r u rs.symm us.symm ru crs (Or.inl rfl) cru z' (Or.inr z) h3
    rcases h3 with z'' | z''
    · exact pick u r s ru.symm us rs cru (Or.inl rfl) crs z'' (Or.inr z) (Or.inr z')
    exfalso
    rcases z with e | e <;> rcases z' with e' | e' <;> rcases z'' with e'' | e''
    · exact rs (e.trans e'.symm)
    · exact rs (e.trans e'.symm)
    · exact ru (e.trans e''.symm)
    · exact us (e''.trans e'.symm)
    · exact us (e''.trans e'.symm)
    · exact ru (e.trans e''.symm)
    · exact rs (e.trans e'.symm)
    · exact rs (e.trans e'.symm)
  obtain ⟨i, hi, ci, ca, cb⟩ := three
  have fin {p q w : Fin 6} (N : Lab p q w a b) (cpq : Cl v y g f p q) (cpw : Cl v y g f p w)
      (rp : ¬Cl v y g f p 5) (cp : Cl v x f g r p) {m n : Fin 6} (sx : St v t x f m n)
      (pm : Cl v y g f p m) : False := by
    obtain ⟨⟨pq, pw, pa, pb, p5⟩, ⟨qw, qa, qb, -⟩, ⟨wa, wb, -⟩, ⟨ab, a5⟩, b5⟩ := N.ne
    have cpa := cp.symm.trans h ca
    have cpb := cp.symm.trans h cb
    have O1 : ∀ m, Cl v y g f p m → m = p ∨ m = q ∨ m = w := by
      intro m c
      rcases N.cov m with e|e|e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · rw [e] at c; exact (T p a pa cpa c).elim
      · rw [e] at c; exact (T p b pb cpb c).elim
      · rw [e] at c; exact (rp c).elim
    have O2 : ∀ m, Cl v x f g p m → m = p ∨ m = a ∨ m = b := by
      intro m c
      rcases N.cov m with e|e|e|e|e|e
      · exact Or.inl e
      · rw [e] at c; exact (T p q pq c cpq).elim
      · rw [e] at c; exact (T p w pw c cpw).elim
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · rw [e] at c; exact (cr (cp.trans h c)).elim
    obtain ⟨s1, s2, s3⟩ := F.full h G pq pw qw O1 sx pm
    obtain ⟨r1, r2, r3⟩ := F.flip.full h.flip G pa pb ab O2 sy cp.symm
    exact F.dd h G N (s1.symm h) (s2.symm h) s3 (r1.symm h.flip) (r2.symm h.flip) r3
      (fun l a b c => F.none h O1 cpq l a b c) (fun l a b c => F.none h O1 cpw l a b c)
      (fun l a b c => F.flip.none h.flip O2 cpa l a b c)
      (fun l a b c => F.flip.none h.flip O2 cpb l a b c)
      (fun c => T p q pq c cpq) (fun c => T p a pa cpa c) o5 pole
  rcases hi with e | e | e
  · rw [e] at ci
    exact fin N cpq cpw rp ci sx (Or.inl rfl)
  · rw [e] at ci
    exact fin N.s1 cpq.symm (cpq.symm.trans h.flip cpw)
      (fun c => rp (cpq.trans h.flip c)) ci sx cpq.symm
  · rw [e] at ci
    exact fin N.s2.s1 cpw.symm (cpw.symm.trans h.flip cpq)
      (fun c => rp (cpw.trans h.flip c)) ci sx cpw.symm

/-- For a good valuation, in a system satisfying `Far` and `Thin`, with f and g attained by forces, no unit has a pole. -/
theorem thin (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (T : Thin v x y f g) {p q r s : Fin 6} (sx : St v t x f p q) (sy : St v t y g r s)
    {o : Fin 6} (o5 : o ≠ 5) (pole : 0 < Df v x o 5 + Df v y o 5) : False := by
  by_cases h1 : Cl v y g f p 5 <;> by_cases h2 : Cl v x f g r 5
  · exact F.cross h G T sx h1.symm sy h2.symm o5 pole
  · exact F.rowOnly h G T sx h1.symm sy h2 o5 pole
  · exact F.flip.rowOnly h.flip G (fun p q pq c d => T p q pq d c) sy h2.symm sx h1 o5
      (by rwa [add_comm])
  · exact F.apart h G T sx h1 sy h2 o5 pole

end Far
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

/-- Closeness on both axes. -/
def Bc (v : Valuation K Γ) (x y : Fin 6 → K) (f g : Additive Γˣ) (i j : Fin 6) : Prop :=
  Cl v x f g i j ∧ Cl v y g f i j

lemma Bc.symm {i j : Fin 6} (n : Bc v x y f g i j) : Bc v x y f g j i := ⟨n.1.symm, n.2.symm⟩
lemma Bc.flip {i j : Fin 6} (n : Bc v x y f g i j) : Bc v y x g f i j := ⟨n.2, n.1⟩
lemma Bc.trans (h : Sys C μ L t x y) {i j k : Fin 6} (n : Bc v x y f g i j)
    (m : Bc v x y f g j k) : Bc v x y f g i k := ⟨n.1.trans h m.1, n.2.trans h.flip m.2⟩

lemma cover6 {a b c d e k : Fin 6} (N : [a, b, c, d, e, k].Nodup) (i : Fin 6) :
    i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = k := by
  have c6 : ([a, b, c, d, e, k] : List (Fin 6)).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup N]
    rfl
  have m : i ∈ ([a, b, c, d, e, k] : List (Fin 6)).toFinset := by rw [c6]; exact Finset.mem_univ i
  simpa using m

namespace Far

lemma strict (F : Far v t x y f g) (h : Sys C μ L t x y) {i j : Fin 6} (s : St v t x f i j)
    (n : ¬Bc v x y f g i j) : 4 • Df v y i j + 3 • f < g := by
  obtain ⟨c, -, e1, e2, e3⟩ := F.st h s
  have n' : ¬Cl v x f g i j := fun q => n ⟨q, c⟩
  unfold Cl at n'
  push Not at n'
  have := n'.2
  grind

lemma noTwo (F : Far v t x y f g) (h : Sys C μ L t x y) {i j a : Fin 6} (ij : i ≠ j)
    (b : Bc v x y f g i j) (s : St v t x f i a) (s' : St v t x f j a)
    (n : ¬Bc v x y f g i a) : False := by
  have n' : ¬Bc v x y f g j a := fun q => n (b.trans h q)
  have e1 := F.strict h s n
  have e2 := F.strict h s' n'
  have e3 := (F.both h ij b.1 b.2).2.2.2
  have u := h.flip.um (v := v) s.1 s'.1.symm ij
  have w := Df_symm (v := v) y a j
  grind

lemma clump (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {i j : Fin 6}
    (ij : i ≠ j) (B : Bc v x y f g i j) : ∃ k, k ≠ i ∧ k ≠ j ∧ Bc v x y f g i k := by
  by_contra bad
  push Not at bad
  obtain ⟨sx, sy, ex, ey⟩ := F.both h ij B.1 B.2
  have nj (m) (mi : m ≠ i) (mj : m ≠ j) : ¬Bc v x y f g j m := fun q => bad m mi mj (B.trans h q)
  obtain ⟨a, aj, sa⟩ := F.next h G sx
  obtain ⟨a', aj', sa'⟩ := F.flip.next h.flip G sy
  obtain ⟨b, bi, sb⟩ := F.next h G (sx.symm h)
  obtain ⟨b', bi', sb'⟩ := F.flip.next h.flip G (sy.symm h.flip)
  have ca := (F.st h sa).1
  have cb := (F.st h sb).1
  have ca' := (F.flip.st h.flip sa').1
  have cb' := (F.flip.st h.flip sb').1
  have na : ¬Cl v x f g i a := fun q => bad a sa.1.symm aj ⟨q, ca⟩
  have nb : ¬Cl v x f g j b := fun q => nj b bi sb.1.symm ⟨q, cb⟩
  have na' : ¬Cl v y g f i a' := fun q => bad a' sa'.1.symm aj' ⟨ca', q⟩
  have nb' : ¬Cl v y g f j b' := fun q => nj b' bi' sb'.1.symm ⟨cb', q⟩
  have nBa := bad a sa.1.symm aj
  have nBb := nj b bi sb.1.symm
  have ab : a ≠ b := by rintro rfl; exact F.noTwo h ij B sa sb nBa
  have ab1 : a' ≠ b' := by
    rintro rfl
    exact F.flip.noTwo h.flip ij B.flip sa' sb' (fun q => bad a' sa'.1.symm aj' q.flip)
  have aa' : a ≠ a' := by rintro rfl; exact na ca'
  have bb' : b ≠ b' := by rintro rfl; exact nb cb'
  have ab' : a ≠ b' := by rintro rfl; exact na (B.1.trans h cb')
  have ba' : b ≠ a' := by rintro rfl; exact nb (B.symm.1.trans h ca')
  have N : [i, j, a, b, a', b'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ij, sa.1, bi.symm, sa'.1, bi'.symm⟩, ⟨aj.symm, sb.1, aj'.symm, sb'.1⟩,
      ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, ab1⟩
  -- the second leading force at a goes to b
  obtain ⟨k, ki, sk⟩ := F.next h G (sa.symm h)
  have ck := (F.st h sk).1
  have kb : k = b := by
    rcases cover6 N k with q|q|q|q|q|q
    · exact (ki q).elim
    · rw [q] at sk; exact (F.noTwo h ij B sa (sk.symm h) nBa).elim
    · exact (sk.1 q.symm).elim
    · exact q
    · rw [q] at ck; exact (na' (ca.trans h.flip ck)).elim
    · rw [q] at ck; exact (nb' (B.2.symm.trans h.flip (ca.trans h.flip ck))).elim
  rw [kb] at sk
  have e1 := F.strict h sa nBa
  have e2 := F.strict h sb nBb
  obtain ⟨-, -, e3, e4, e5⟩ := F.st h sk
  have u1 := h.flip.um (v := v) sa.1 aj ij
  have u2 := h.flip.um (v := v) ab sb.1.symm aj
  have w := Df_symm (v := v) y b j
  have cab : Cl v x f g a b := Or.inr (by grind)
  have sab := (F.both h ab cab (F.st h sk).1).2.1
  obtain ⟨m, mb, sm⟩ := F.flip.next h.flip G sab
  have cm := (F.flip.st h.flip sm).1
  rcases cover6 N m with q|q|q|q|q|q
  · rw [q] at cm; exact na cm.symm
  · rw [q] at cm; exact na (B.1.trans h cm.symm)
  · exact sm.1 q.symm
  · exact mb q
  · rw [q] at cm; exact na (ca'.trans h cm.symm)
  · rw [q] at cm; exact na (B.1.trans h (cb'.trans h cm.symm))

lemma bal (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (S : Finset (Fin 6)) {i : Fin 6} (hi : i ∈ S)
    (cls : ∀ m, m ∈ S ↔ Bc v x y f g i m)
    (ne : ∀ p q, p ∉ S → q ∉ S → p ≠ q → Bc v x y f g p q → ¬Cl v y g f i p)
    {E : K} (hE : E ≠ 0) (lE : lg v E = f) :
    v (∑ w ∈ S.erase i, C (ms μ w) * (t i w ^ 3 * (x w - x i))) < v E := by
  classical
  let A := (Sᶜ).filter fun w => 4 • Df v y i w + 3 • f < g
  let Φ := fun i j => C (ms μ j) * (t i j ^ 3 * (x j - x i))
  have small {p q : Fin 6} (n : p ≠ q → ¬St v t x f p q) : v (Φ p q) < v E := by
    dsimp only [Φ]
    rw [Sys.vC G]
    by_cases pq : p = q
    · subst pq; rw [sub_self, mul_zero, map_zero]; exact zero_lt_iff.mpr (vne hE)
    · rw [← lg_lt (h.fne pq) hE, h.lgf pq, lE]
      exact lt_of_le_of_ne (F.fx p q pq) fun e => n pq ⟨pq, e⟩
  have xs (p : Fin 6) : v (x p) < v E := by
    by_cases p5 : p = 5
    · subst p5; rw [h.x5, map_zero]; exact zero_lt_iff.mpr (vne hE)
    · rw [← lg_lt (h.xz p5) hE, ← h.d5, lE]; exact F.px p p5
  have iA : i ∉ A := fun q => (Finset.mem_compl.mp (Finset.mem_filter.mp q).1) hi
  -- outside A, only i receives a leading force from A
  have cross (p) (hp : p ∈ A) (q) (hq : q ∉ A) (qi : q ≠ i) : p ≠ q → ¬St v t x f p q := by
    intro pq s
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have pS := Finset.mem_compl.mp hp1
    have ip : i ≠ p := by rintro rfl; exact pS hi
    have cip : Cl v y g f i p := Or.inr hp2.le
    by_cases B : Bc v x y f g p q
    · by_cases qS : q ∈ S
      · exact pS ((cls p).mpr (((cls q).mp qS).trans h B.symm))
      · exact ne p q pS qS pq B cip
    · have e1 := F.strict h s B
      have u := h.flip.um (v := v) ip pq (Ne.symm qi)
      have e2 : 4 • Df v y i q + 3 • f < g := by grind
      by_cases qS : q ∈ S
      · have B' := (cls q).mp qS
        have := (F.both h (Ne.symm qi) B'.1 B'.2).2.2.2
        grind
      · exact hq (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr qS, e2⟩)
  -- the forces of A on i
  have fromA : v (∑ p ∈ A, Φ i p) < v E := by
    have g1 := h.group A
    have split (p) : ∑ q ∈ Aᶜ, C (ms μ p) * Φ p q =
        C (ms μ p) * Φ p i + ∑ q ∈ (Aᶜ).erase i, C (ms μ p) * Φ p q := by
      rw [add_comm]
      exact (Finset.sum_erase_add _ _ (Finset.mem_compl.mpr iA)).symm
    have e0 : ∑ p ∈ A, ∑ q ∈ Aᶜ, C (ms μ p) * Φ p q = -(C L * ∑ p ∈ A, C (ms μ p) * x p) := g1
    simp only [split, Finset.sum_add_distrib] at e0
    have e1 : ∑ p ∈ A, C (ms μ p) * Φ p i = -(C (ms μ i) * ∑ p ∈ A, Φ i p) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [Φ]
      rw [h.symm p i]
      ring
    rw [e1] at e0
    have e2 : C (ms μ i) * ∑ p ∈ A, Φ i p = C L * ∑ p ∈ A, C (ms μ p) * x p +
        ∑ p ∈ A, ∑ q ∈ (Aᶜ).erase i, C (ms μ p) * Φ p q := by linear_combination -e0
    rw [← Sys.vC G i, e2]
    apply v.map_add_lt
    · rw [map_mul, G.speed', one_mul]
      refine v.map_sum_lt (vne hE) fun p _ => ?_
      rw [Sys.vC G]; exact xs p
    · refine v.map_sum_lt (vne hE) fun p hp => v.map_sum_lt (vne hE) fun q hq => ?_
      rw [Sys.vC G]
      exact small (cross p hp q (Finset.mem_compl.mp (Finset.mem_of_mem_erase hq))
        (Finset.ne_of_mem_erase hq))
  have rest : v (∑ p ∈ (Sᶜ) \ A, Φ i p) < v E := by
    refine v.map_sum_lt (vne hE) fun p hp => small fun ip s => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
    have nB : ¬Bc v x y f g i p := fun q => (Finset.mem_compl.mp h1) ((cls p).mpr q)
    exact h2 (Finset.mem_filter.mpr ⟨h1, F.strict h s nB⟩)
  have tot : ∑ w ∈ S.erase i, Φ i w =
      -(C L * x i) - (∑ p ∈ (Sᶜ) \ A, Φ i p + ∑ p ∈ A, Φ i p) := by
    have e1 : ∑ w, Φ i w = -(C L * x i) := h.fx i
    rw [Finset.sum_sdiff (Finset.filter_subset _ _)]
    rw [← Finset.sum_add_sum_compl S, ← Finset.sum_erase_add S _ hi] at e1
    have e2 : Φ i i = 0 := by dsimp only [Φ]; ring
    linear_combination e1 - e2
  change v (∑ w ∈ S.erase i, Φ i w) < v E
  rw [tot]
  apply v.map_sub_lt
  · rw [v.map_neg, map_mul, G.speed', one_mul]; exact xs i
  · exact v.map_add_lt rest fromA

end Far
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

/-- The logarithmic differences of a pair are α and β. -/
def Cp (v : Valuation K Γ) (x y : Fin 6 → K) (α β : Additive Γˣ) (i j : Fin 6) : Prop :=
  Df v x i j = α ∧ Df v y i j = β

variable {α β : Additive Γˣ}

lemma Cp.flip {i j : Fin 6} (q : Cp v x y α β i j) : Cp v y x β α i j := ⟨q.2, q.1⟩
lemma Cp.symm {i j : Fin 6} (q : Cp v x y α β i j) : Cp v x y α β j i :=
  ⟨by rw [Df_symm]; exact q.1, by rw [Df_symm]; exact q.2⟩

namespace Sys

lemma core4 (h : Sys C μ L t x y) (G : Good v C μ L) {a b c d e : Fin 6} (N : Lab a b c d e)
    (a5 : Cp v x y α β a 5) (b5 : Cp v x y α β b 5) (c5 : Cp v x y α β c 5)
    (ab : Cp v x y α β a b) (ac : Cp v x y α β a c) (bc : Cp v x y α β b c)
    (neg : α + β < 0) (pole : 0 < Df v x d 5 + Df v y d 5) (W : β < Df v y d 5) : False := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨nde, nd⟩, ne⟩ := N.ne
  have Sy := h.flip.sums N
  have sm : v (y d + y e) < v (y d) := by
    have e' : y d + y e = -(y a + (y b + y c)) := by linear_combination Sy
    rw [e', v.map_neg]
    refine v.map_add_lt ((h.flip.v55 na nd).mpr ?_) (v.map_add_lt ((h.flip.v55 nb nd).mpr ?_)
      ((h.flip.v55 nc nd).mpr ?_))
    · rw [a5.2]; exact W
    · rw [b5.2]; exact W
    · rw [c5.2]; exact W
  obtain ⟨z1, z2⟩ := sizeSum G.nat sm
  have yd := h.flip.xz nd
  have ye := h.flip.xz ne
  have Ye : Df v y e 5 = Df v y d 5 := by
    rw [h.flip.d5, h.flip.d5]
    exact le_antisymm ((lg_le ye yd).mpr z1.le) ((lg_le yd ye).mpr z1.ge)
  have Yde : Df v y d e = Df v y d 5 := by
    rw [h.flip.d5]
    exact le_antisymm ((lg_le (h.yne nde) yd).mpr z2.le) ((lg_le yd (h.yne nde)).mpr z2.ge)
  by_cases Xd : Df v x d 5 ≤ α
  · refine twoPoles h G nd ne nde sm pole ?_ ?_ ?_
    · by_contra bad
      have E := h.inert N
      have xe := h.xz ne
      have small {i : Fin 6} (i5 : i ≠ 5) (q : Cp v x y α β i 5) : v (x i * y i) < 1 :=
        vlt1 (h.xz i5) (h.flip.xz i5) (by rw [← h.d5, ← h.flip.d5, q.1, q.2]; exact neg)
      have q1 : v (x e * y e) ≤ 1 := by
        rw [← map_one v, ← lg_le (mul_ne_zero xe ye) one_ne_zero, lg_one, lg_mul xe ye,
          ← h.d5, ← h.flip.d5]
        exact le_of_not_gt bad
      have q2 : v (x d * y d) ≤ 1 := by
        have e' : x d * y d = 1 - (x a * y a + (x b * y b + (x c * y c + x e * y e))) := by
          linear_combination E
        rw [e']
        exact vsub_le (map_one v).le (v.map_add_le (small na a5).le
          (v.map_add_le (small nb b5).le (v.map_add_le (small nc c5).le q1)))
      rw [← map_one v, ← lg_le (mul_ne_zero (h.xz nd) yd) one_ne_zero, lg_one,
        lg_mul (h.xz nd) yd, ← h.d5, ← h.flip.d5] at q2
      exact absurd pole (not_lt.mpr q2)
    · intro j jd je j5
      rcases N.cov j with q|q|q|q|q|q
      · rw [q, a5.2]; exact W
      · rw [q, b5.2]; exact W
      · rw [q, c5.2]; exact W
      · exact (jd q).elim
      · exact (je q).elim
      · exact (j5 q).elim
    · intro j k jd je j5 kd ke k5 jk
      have key : Df v x j k = α := by
        rcases N.cov j with q|q|q|q|q|q <;> rcases N.cov k with r|r|r|r|r|r <;>
          first
          | exact (jd q).elim | exact (je q).elim | exact (j5 q).elim
          | exact (kd r).elim | exact (ke r).elim | exact (k5 r).elim
          | exact (jk (q.trans r.symm)).elim
          | (rw [q, r]; first | exact ab.1 | exact ac.1 | exact bc.1
                              | exact ab.symm.1 | exact ac.symm.1 | exact bc.symm.1)
      rw [key]
      grind
  · have far1 {i : Fin 6} (i5 : i ≠ 5) (di : d ≠ i) (q : Cp v x y α β i 5) :
        Df v y d i = Df v y d 5 ∧ Df v x d i = Df v x d 5 := by
      have u1 := h.flip.um (v := v) di i5 nd
      have u2 := h.flip.um (v := v) nd i5.symm di
      have u3 := h.um (v := v) di i5 nd
      have u4 := h.um (v := v) nd i5.symm di
      have w1 := q.symm
      have q1 := q.1
      have q2 := q.2
      have w2 := w1.1
      have w3 := w1.2
      constructor <;> grind
    obtain ⟨j, k, jd, kd, jk, s1, s2, -⟩ := near2 h G nd pole (fun j jd => by
      rcases N.cov j with q|q|q|q|q|q
      · rw [q]; exact (far1 na nad.symm a5).1
      · rw [q]; exact (far1 nb nbd.symm b5).1
      · rw [q]; exact (far1 nc ncd.symm c5).1
      · exact (jd q).elim
      · rw [q]; exact Yde
      · rw [q])
    have key (m : Fin 6) (md : m ≠ d) (me : m ≠ e) : Df v x d m = Df v x d 5 := by
      rcases N.cov m with q|q|q|q|q|q
      · rw [q]; exact (far1 na nad.symm a5).2
      · rw [q]; exact (far1 nb nbd.symm b5).2
      · rw [q]; exact (far1 nc ncd.symm c5).2
      · exact (md q).elim
      · exact (me q).elim
      · rw [q]
    by_cases je : j = e
    · have := key k kd (fun q => jk (je.trans q.symm))
      grind
    · have := key j jd je
      grind

lemma spread (h : Sys C μ L t x y) (G : Good v C μ L) {a b c d e : Fin 6} (N : Lab a b c d e)
    (ab : Df v x a b < Df v x a 5) (ac : Df v x a c < Df v x a 5)
    (ad : Df v x a d < Df v x a 5) :
    ∀ j, j ≠ e → Df v x e j = Df v x a 5 := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨nde, nd⟩, ne⟩ := N.ne
  have S := h.sums N
  have sm : v ((x b - x a) + ((x c - x a) + (x d - x a))) < v (x a) :=
    v.map_add_lt ((h.v5 nab na).mpr ab) (v.map_add_lt ((h.v5 nac na).mpr ac)
      ((h.v5 nad na).mpr ad))
  have q1 : v (-x e) = v (x a) := multNe (n := 4) G.nat (by norm_num) (by
    have e' : -x e - ((4 : ℕ) : K) * x a = (x b - x a) + ((x c - x a) + (x d - x a)) := by
      push_cast; linear_combination (-1 : K) * S
    rwa [e'])
  have q2 : v (x a - x e) = v (x a) := multNe (n := 5) G.nat (by norm_num) (by
    have e' : x a - x e - ((5 : ℕ) : K) * x a = (x b - x a) + ((x c - x a) + (x d - x a)) := by
      push_cast; linear_combination (-1 : K) * S
    rwa [e'])
  rw [v.map_neg] at q1
  have a0 := h.xz na
  have e0 := h.xz ne
  have E5 : Df v x e 5 = Df v x a 5 := by
    rw [h.d5, h.d5]
    exact le_antisymm ((lg_le e0 a0).mpr q1.le) ((lg_le a0 e0).mpr q1.ge)
  have Ea : Df v x e a = Df v x a 5 := by
    rw [h.d5]
    exact le_antisymm ((lg_le (h.xne nae.symm) a0).mpr q2.le)
      ((lg_le a0 (h.xne nae.symm)).mpr q2.ge)
  have go {i : Fin 6} (ai : a ≠ i) (ei : e ≠ i) (q : Df v x a i < Df v x a 5) :
      Df v x e i = Df v x a 5 := by
    have u1 := h.um (v := v) nae.symm ai ei
    have u2 := h.um (v := v) ei ai.symm nae.symm
    have w := Df_symm (v := v) x a i
    grind
  intro j je
  rcases N.cov j with q|q|q|q|q|q
  · rw [q]; exact Ea
  · rw [q]; exact go nab nbe.symm ab
  · rw [q]; exact go nac nce.symm ac
  · rw [q]; exact go nad nde.symm ad
  · exact (je q).elim
  · rw [q]; exact E5

lemma four (h : Sys C μ L t x y) (G : Good v C μ L) {a b c d e : Fin 6} (N : Lab a b c d e)
    (ab : Cp v x y α β a b) (ac : Cp v x y α β a c) (ad : Cp v x y α β a d)
    (bc : Cp v x y α β b c) (bd : Cp v x y α β b d) (cd : Cp v x y α β c d)
    (neg : α + β < 0) (X1 : α < Df v x a 5) {p : Fin 6} (p5 : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨nde, nd⟩, ne⟩ := N.ne
  have X := h.spread G N (by rw [ab.1]; exact X1) (by rw [ac.1]; exact X1)
    (by rw [ad.1]; exact X1)
  have pr (j k : Fin 6) (je : j ≠ e) (ke : k ≠ e) (j5 : j ≠ 5) (k5 : k ≠ 5) (jk : j ≠ k) :
      Cp v x y α β j k := by
    rcases N.cov j with q|q|q|q|q|q <;> rcases N.cov k with r|r|r|r|r|r <;>
      first
      | exact (je q).elim | exact (j5 q).elim
      | exact (ke r).elim | exact (k5 r).elim
      | exact (jk (q.trans r.symm)).elim
      | (rw [q, r]; first | exact ab | exact ac | exact ad | exact bc | exact bd | exact cd
                          | exact ab.symm | exact ac.symm | exact ad.symm | exact bc.symm
                          | exact bd.symm | exact cd.symm)
  have Xj (j : Fin 6) (j5 : j ≠ 5) : Df v x j 5 = Df v x a 5 := by
    by_cases ja : j = a
    · rw [ja]
    by_cases je : j = e
    · rw [je]; exact X 5 ne.symm
    have c := (pr a j nae je na j5 (Ne.symm ja)).1
    have c' := (pr j a je nae j5 na ja).1
    have u1 := h.um (v := v) ja na j5
    have u2 := h.um (v := v) (Ne.symm ja) j5 na
    grind
  by_cases Y1 : β < Df v y a 5
  · have Y := h.flip.spread G N (by rw [ab.2]; exact Y1)
      (by rw [ac.2]; exact Y1) (by rw [ad.2]; exact Y1)
    have Yj : Df v y p 5 = Df v y a 5 := by
      by_cases pa : p = a
      · rw [pa]
      by_cases pe : p = e
      · rw [pe]; exact Y 5 ne.symm
      have c := (pr a p nae pe na p5 (Ne.symm pa)).2
      have c' := (pr p a pe nae p5 na pa).2
      have u1 := h.flip.um (v := v) pa na p5
      have u2 := h.flip.um (v := v) (Ne.symm pa) p5 na
      grind
    have E5 := X 5 ne.symm
    have F5 := Y 5 ne.symm
    rw [Xj p p5, Yj] at pole
    obtain ⟨j, k, je, -, -, s, -, -⟩ := near2 h G ne (by rw [E5, F5]; exact pole)
      (fun j je => (Y j je).trans F5.symm)
    rw [X j je, F5] at s
    grind
  · have Yu (j : Fin 6) (j5 : j ≠ 5) (je : j ≠ e) : Df v y j 5 ≤ β := by
      by_cases ja : j = a
      · rw [ja]; exact le_of_not_gt Y1
      have c := (pr j a je nae j5 na ja).2
      have u1 := h.flip.um (v := v) ja na j5
      grind
    have Ye : Df v y e 5 ≤ β := by
      have b0 := h.yne nab
      have vb {j : Fin 6} (j5 : j ≠ 5) (je : j ≠ e) : v (y j) ≤ v (y b - y a) := by
        rw [← lg_le (h.flip.xz j5) b0, ← h.flip.d5, show lg v (y b - y a) = β from ab.2]
        exact Yu j j5 je
      have e' : y e = -(y a + (y b + (y c + y d))) := by linear_combination h.flip.sums N
      rw [h.flip.d5, ← show lg v (y b - y a) = β from ab.2, lg_le (h.flip.xz ne) b0, e', v.map_neg]
      exact v.map_add_le (vb na nae) (v.map_add_le (vb nb nbe) (v.map_add_le (vb nc nce)
        (vb nd nde)))
    have big : 0 < Df v x a 5 + β := by
      rw [Xj p p5] at pole
      by_cases pe : p = e
      · rw [pe] at pole; exact pole.trans_le (add_le_add le_rfl Ye)
      · exact pole.trans_le (add_le_add le_rfl (Yu p p5 pe))
    have E5 := X 5 ne.symm
    by_cases pe : 0 < Df v y e 5 + Df v x e 5
    · obtain ⟨j, k, je, ke, jk, s1, s2, -⟩ := near2 h.flip G ne pe
        (fun j je => (X j je).trans E5.symm)
      have j5 : j ≠ 5 := by rintro rfl; grind
      have k5 : k ≠ 5 := by rintro rfl; grind
      have c := (pr j k je ke j5 k5 jk).2
      have u := h.flip.um (v := v) je ke.symm jk
      have w := Df_symm (v := v) y j e
      grind
    · refine h.fourOne G (a := a) (s := e) na ne nae (θ := -Df v x a 5) ?_ ?_ ?_
      · intro i ie i5 ia
        rw [(pr a i nae ie na i5 (Ne.symm ia)).1]; exact X1
      · grind
      · intro i j ie i5 je j5 ij
        rw [(pr i j ie je i5 j5 ij).2]
        grind

end Sys
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

lemma quarter {a b c d : Additive Γˣ} (p : 4 • a + 3 • c = d) (q : 4 • b + 3 • c = d) :
    a = b := by
  have e := add_right_cancel (p.trans q.symm)
  rcases lt_trichotomy a b with l|l|l
  · exact absurd e (nsmul_lt_nsmul_right (by decide) l).ne
  · exact l
  · exact absurd e (nsmul_lt_nsmul_right (by decide) l).ne'

namespace Far

lemma cpOf (F : Far v t x y f g) (h : Sys C μ L t x y) {i j k l : Fin 6} (ij : i ≠ j) (kl : k ≠ l)
    (a : Bc v x y f g i j) (b : Bc v x y f g k l) :
    Cp v x y (Df v x i j) (Df v y i j) k l := by
  obtain ⟨-, -, e1, e2⟩ := F.both h ij a.1 a.2
  obtain ⟨-, -, e3, e4⟩ := F.both h kl b.1 b.2
  exact ⟨quarter e3 e1, quarter e4 e2⟩

lemma bal3 (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {a b c : Fin 6}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (cls : ∀ m, Bc v x y f g a m ↔ m = a ∨ m = b ∨ m = c)
    (ne : ∀ p q, ¬Bc v x y f g a p → ¬Bc v x y f g a q → p ≠ q → Bc v x y f g p q →
      ¬Cl v y g f a p)
    {E : K} (hE : E ≠ 0) (lE : lg v E = f) {i : Fin 6} (hi : Bc v x y f g a i) :
    v (C (ms μ a) * (t i a ^ 3 * (x a - x i)) + (C (ms μ b) * (t i b ^ 3 * (x b - x i)) +
      C (ms μ c) * (t i c ^ 3 * (x c - x i)))) < v E := by
  classical
  have mS (m : Fin 6) : m ∈ ({a, b, c} : Finset (Fin 6)) ↔ Bc v x y f g a m := by
    rw [cls]; simp
  have q := F.bal h G {a, b, c} ((mS i).mpr hi)
    (fun m => (mS m).trans ⟨fun q => hi.symm.trans h q, fun q => hi.trans h q⟩)
    (fun p q hp hq pq B c => ne p q (fun r => hp ((mS p).mpr r)) (fun r => hq ((mS q).mpr r))
      pq B (hi.2.trans h.flip c)) hE lE
  let φ := fun w => C (ms μ w) * (t i w ^ 3 * (x w - x i))
  have z : φ i = 0 := by dsimp only [φ]; ring
  have e1 := Finset.sum_erase_add {a, b, c} φ ((mS i).mpr hi)
  rw [z, add_zero, Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc] at e1
  exact lt_of_eq_of_lt (congrArg v e1.symm) q

lemma flipCls {a b c : Fin 6} (cls : ∀ m, Bc v x y f g a m ↔ m = a ∨ m = b ∨ m = c) :
    ∀ m, Bc v y x g f a m ↔ m = a ∨ m = b ∨ m = c :=
  fun m => ⟨fun q => (cls m).mp q.flip, fun q => ((cls m).mpr q).flip⟩

lemma three (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L) {a b c d e : Fin 6}
    (N : Lab a b c d e) (cls : ∀ m, Bc v x y f g a m ↔ m = a ∨ m = b ∨ m = c)
    (iso : ∀ m, m ≠ 5 → ¬Bc v x y f g 5 m) : False := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨nde, nd⟩, ne⟩ := N.ne
  have Ba : Bc v x y f g a a := (cls a).mpr (Or.inl rfl)
  have Bb : Bc v x y f g a b := (cls b).mpr (Or.inr (Or.inl rfl))
  have Bc' : Bc v x y f g a c := (cls c).mpr (Or.inr (Or.inr rfl))
  have no (p q) (hp : ¬Bc v x y f g a p) (hq : ¬Bc v x y f g a q) (pq : p ≠ q)
      (B : Bc v x y f g p q) : False := by
    have p5 : p ≠ 5 := by rintro rfl; exact iso q pq.symm B
    have q5 : q ≠ 5 := by rintro rfl; exact iso p pq B.symm
    obtain ⟨k, kp, kq, B'⟩ := F.clump h G pq B
    have k5 : k ≠ 5 := by rintro rfl; exact iso p p5 B'.symm
    have hk : ¬Bc v x y f g a k := fun r => hp (r.trans h B'.symm)
    have de (m) (m5 : m ≠ 5) (hm : ¬Bc v x y f g a m) : m = d ∨ m = e := by
      rcases N.cov m with r|r|r|r|r|r
      · rw [r] at hm; exact (hm Ba).elim
      · rw [r] at hm; exact (hm Bb).elim
      · rw [r] at hm; exact (hm Bc').elim
      · exact Or.inl r
      · exact Or.inr r
      · exact (m5 r).elim
    rcases de p p5 hp with r1|r1 <;> rcases de q q5 hq with r2|r2 <;>
      rcases de k k5 hk with r3|r3 <;>
      first
      | exact pq (r1.trans r2.symm)
      | exact kp (r3.trans r1.symm)
      | exact kq (r3.trans r2.symm)
  have s := F.both h nab Bb.1 Bb.2
  have fE := h.fne nab
  have gE := h.flip.fne nab
  have lf : lg v (t a b ^ 3 * (x b - x a)) = f := by rw [h.lgf nab]; exact s.1.2
  have lg' : lg v (t a b ^ 3 * (y b - y a)) = g := by rw [h.flip.lgf nab]; exact s.2.1.2
  have X {i} (hi : Bc v x y f g a i) := F.bal3 h G nab nac nbc cls
    (fun p q a b c d => (no p q a b c d).elim) fE lf hi
  have Y {i} (hi : Bc v x y f g a i) := F.flip.bal3 h.flip G nab nac nbc (flipCls cls)
    (fun p q a b c d => (no p q (fun r => a r.flip) (fun r => b r.flip) c d.flip).elim)
    gE lg' hi.flip
  have ma : C (ms μ a) = 1 := ms_unit na
  have mb : C (ms μ b) = 1 := ms_unit nb
  have mc : C (ms μ c) = 1 := ms_unit nc
  have X1 := X Ba
  have X2 := X Bb
  have Y1 := Y Ba
  have Y2 := Y Bb
  rw [ma, mb, mc] at X1 X2 Y1 Y2
  refine threeEqual G.nat (h.chord a b nab) (h.chord b c nbc) (h.chord c a nac.symm)
    (by ring) ?_ ?_ ?_ ?_
  · refine lt_of_eq_of_lt (congrArg v ?_) X2
    rw [h.symm b a]; ring
  · rw [← v.map_neg]
    refine lt_of_eq_of_lt (congrArg v ?_) X1
    rw [h.symm c a]; ring
  · refine lt_of_eq_of_lt (congrArg v ?_) Y2
    rw [h.symm b a]; ring
  · rw [← v.map_neg]
    refine lt_of_eq_of_lt (congrArg v ?_) Y1
    rw [h.symm c a]; ring


end Far
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

namespace Far

lemma outRow (F : Far v t x y f g) (h : Sys C μ L t x y) {a b p q k : Fin 6}
    (N : Lab a b p q k) (Ba : Bc v x y f g 5 a) (Bb : Bc v x y f g 5 b)
    (Bq : Bc v x y f g p q) (Bk : Bc v x y f g p k) (G : Good v C μ L) : Cl v x f g 5 p := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨nde, nd⟩, ne⟩ := N.ne
  have a0 := h.xz na
  have p0 := h.xz nc
  have c1 := (F.cpOf h na.symm nb.symm Ba Bb).1
  have c2 := (F.cpOf h na.symm ncd Ba Bq).1
  have c3 := (F.cpOf h na.symm nce Ba Bk).1
  have w := (F.both h na.symm Ba.1 Ba.2).2.2.1
  rw [Df_symm (v := v) x 5 a, h.d5] at w c1 c2 c3
  rw [Df_symm, h.d5] at c1
  have le1 : v (x b) ≤ v (x a) := by rw [← lg_le (h.xz nb) a0]; exact c1.le
  have le2 : v (x q - x p) ≤ v (x a) := by
    rw [← lg_le (h.xne ncd) a0, ← c2]
  have le3 : v (x k - x p) ≤ v (x a) := by
    rw [← lg_le (h.xne nce) a0, ← c3]
  have n3 : v (3 : K) = 1 := by simpa using G.nat 3 (by decide)
  have big : v (x p) ≤ v (x a) := by
    rw [← one_mul (v (x p)), ← n3, ← map_mul]
    have e' : 3 * x p = -(x a + (x b + ((x q - x p) + (x k - x p)))) := by
      linear_combination h.sums N
    rw [e', v.map_neg]
    exact v.map_add_le le_rfl (v.map_add_le le1 (v.map_add_le le2 le3))
  rw [← lg_le p0 a0] at big
  right
  rw [Df_symm, h.d5]
  grind

lemma coreThree (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (hμ : Special v C μ L) {a b : Fin 6} (na : a ≠ 5) (nb : b ≠ 5) (nab : a ≠ b)
    (cls : ∀ m, Bc v x y f g 5 m ↔ m = 5 ∨ m = a ∨ m = b) {p : Fin 6} (p5 : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  have B5 : Bc v x y f g 5 5 := (cls 5).mpr (Or.inl rfl)
  have Ba : Bc v x y f g 5 a := (cls a).mpr (Or.inr (Or.inl rfl))
  have Bb : Bc v x y f g 5 b := (cls b).mpr (Or.inr (Or.inr rfl))
  have get (p q) (hp : ¬Bc v x y f g 5 p) (pq : p ≠ q) (B : Bc v x y f g p q) :
      ∃ k, Lab a b p q k ∧ Bc v x y f g p k := by
    obtain ⟨k, kp, kq, B'⟩ := F.clump h G pq B
    have hq : ¬Bc v x y f g 5 q := fun r => hp (r.trans h B.symm)
    have hk : ¬Bc v x y f g 5 k := fun r => hp (r.trans h B'.symm)
    rw [cls] at hp hq hk
    push Not at hp hq hk
    exact ⟨k, Lab.mk' ⟨⟨nab, hp.2.1.symm, hq.2.1.symm, hk.2.1.symm, na⟩,
      ⟨hp.2.2.symm, hq.2.2.symm, hk.2.2.symm, nb⟩, ⟨pq, kp.symm, hp.1⟩, ⟨kq.symm, hq.1⟩, hk.1⟩,
      B'⟩
  have s := F.both h na.symm Ba.1 Ba.2
  have fE := h.fne na.symm
  have gE := h.flip.fne na.symm
  have lf : lg v (t 5 a ^ 3 * (x a - x 5)) = f := by rw [h.lgf na.symm]; exact s.1.2
  have lg' : lg v (t 5 a ^ 3 * (y a - y 5)) = g := by rw [h.flip.lgf na.symm]; exact s.2.1.2
  have X {i} (hi : Bc v x y f g 5 i) := F.bal3 h G na.symm nb.symm nab cls
    (fun p q hp _ pq B c => by
      obtain ⟨k, N, B'⟩ := get p q hp pq B
      exact hp ⟨F.outRow h N Ba Bb B B' G, c⟩) fE lf hi
  have Y {i} (hi : Bc v x y f g 5 i) := F.flip.bal3 h.flip G na.symm nb.symm nab (flipCls cls)
    (fun p q hp _ pq B c => by
      obtain ⟨k, N, B'⟩ := get p q (fun r => hp r.flip) pq B.flip
      exact hp ⟨F.flip.outRow h.flip N Ba.flip Bb.flip B B'.flip G, c⟩) gE lg' hi.flip
  have ma : C (ms μ a) = 1 := ms_unit na
  have mb : C (ms μ b) = 1 := ms_unit nb
  have m5 : C (ms μ 5) = C μ := by simp [ms]
  have X1 := X B5
  have X2 := X Ba
  have Y1 := Y B5
  rw [ma, mb, m5, h.x5] at X1 X2
  rw [ma, mb, m5, h.y5] at Y1
  have c1 := h.chord 5 a na.symm
  have c2 := h.chord 5 b nb.symm
  rw [h.x5, h.y5, sub_zero, sub_zero] at c1 c2
  obtain ⟨m1, m2⟩ := coreMass G.nat c1 c2 (h.chord a b nab)
    (by refine lt_of_eq_of_lt (congrArg v ?_) (X1.trans_eq (congrArg v ?_)) <;> ring)
    (by refine lt_of_eq_of_lt (congrArg v ?_) (Y1.trans_eq (congrArg v ?_)) <;> ring)
    (by
      refine lt_of_eq_of_lt (congrArg v ?_) (X2.trans_eq (congrArg v ?_))
      · rw [h.symm a 5]; ring
      · ring) (G.triv μ G.mu.ne') hμ.four
  have T := (F.st h s.1).2.1
  have R := h.rel (v := v) na.symm
  have z1 := Df_symm (v := v) x 5 a
  have z2 := Df_symm (v := v) y 5 a
  exact (coreOf h G na nb nab (by grind) m1 m2).false h G hμ p5 pole


end Far
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

namespace Far

lemma coreBig (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    {a b c d e : Fin 6} (N : Lab a b c d e) (Ba : Bc v x y f g 5 a) (Bb : Bc v x y f g 5 b)
    (Bk : Bc v x y f g 5 c) {p : Fin 6} (p5 : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨nde, nd⟩, ne⟩ := N.ne
  obtain ⟨s, -, e1, e2⟩ := F.both h na Ba.symm.1 Ba.symm.2
  have tp := (F.st h s).2.1
  have nl := h.rel (v := v) na
  have neg : Df v x a 5 + Df v y a 5 < 0 := by grind
  have a5 := F.cpOf h na na Ba.symm Ba.symm
  have b5 := F.cpOf h na nb Ba.symm Bb.symm
  have c5 := F.cpOf h na nc Ba.symm Bk.symm
  have ab := F.cpOf h na nab Ba.symm (Ba.symm.trans h Bb)
  have ac := F.cpOf h na nac Ba.symm (Ba.symm.trans h Bk)
  have bc := F.cpOf h na nbc Ba.symm (Bb.symm.trans h Bk)
  have go {d e : Fin 6} (N : Lab a b c d e) (pole : 0 < Df v x d 5 + Df v y d 5) : False := by
    by_cases W : Df v y a 5 < Df v y d 5
    · exact h.core4 G N a5 b5 c5 ab ac bc neg pole W
    · refine h.flip.core4 G N a5.flip b5.flip c5.flip ab.flip ac.flip bc.flip
        (by rwa [add_comm]) (by rwa [add_comm]) ?_
      grind
  rcases N.cov p with q|q|q|q|q|q
  · rw [q] at pole; exact absurd neg pole.not_gt
  · rw [q, b5.1, b5.2] at pole; exact absurd neg pole.not_gt
  · rw [q, c5.1, c5.2] at pole; exact absurd neg pole.not_gt
  · rw [q] at pole; exact go N pole
  · rw [q] at pole; exact go N.s4 pole
  · exact p5 q

lemma fourUnits (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    {a b c d e : Fin 6} (N : Lab a b c d e) (Bb : Bc v x y f g a b) (Bk : Bc v x y f g a c)
    (Bd : Bc v x y f g a d) (iso : ∀ m, m ≠ 5 → ¬Bc v x y f g 5 m) {p : Fin 6} (p5 : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  obtain ⟨⟨nab, nac, nad, nae, na⟩, ⟨nbc, nbd, nbe, nb⟩, ⟨ncd, nce, nc⟩, ⟨nde, nd⟩, ne⟩ := N.ne
  obtain ⟨s, -, e1, e2⟩ := F.both h nab Bb.1 Bb.2
  have tp := (F.st h s).2.1
  have nl := h.rel (v := v) nab
  have neg : Df v x a b + Df v y a b < 0 := by grind
  have ab := F.cpOf h nab nab Bb Bb
  have ac := F.cpOf h nab nac Bb Bk
  have ad := F.cpOf h nab nad Bb Bd
  have bc := F.cpOf h nab nbc Bb (Bb.symm.trans h Bk)
  have bd := F.cpOf h nab nbd Bb (Bb.symm.trans h Bd)
  have cd := F.cpOf h nab ncd Bb (Bk.symm.trans h Bd)
  by_cases W : Df v x a b < Df v x a 5
  · exact h.four G N ab ac ad bc bd cd neg W p5 pole
  by_cases W' : Df v y a b < Df v y a 5
  · exact h.flip.four G N ab.flip ac.flip ad.flip bc.flip bd.flip cd.flip
      (by rwa [add_comm]) W' p5 (by rwa [add_comm])
  refine iso a na (Bc.symm ⟨Or.inr ?_, Or.inr ?_⟩)
  · grind
  · grind


end Far
end
end SixQuarter

namespace SixQuarter
noncomputable section
open scoped BigOperators
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {C : ℝ →+* K} {μ L : ℝ}
  {t : Fin 6 → Fin 6 → K} {x y : Fin 6 → K} {f g : Additive Γˣ}

namespace Far

/-- Under `Good` and `Special` (so μ = 1/4), in a system satisfying `Far` with two distinct bodies close on both axes, no unit has a pole. -/
theorem clumped (F : Far v t x y f g) (h : Sys C μ L t x y) (G : Good v C μ L)
    (hμ : Special v C μ L) {i j : Fin 6} (ij : i ≠ j) (B : Bc v x y f g i j) {p : Fin 6} (p5 : p ≠ 5)
    (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  by_cases c5 : ∃ m, m ≠ 5 ∧ Bc v x y f g 5 m
  · obtain ⟨a, na, Ba⟩ := c5
    obtain ⟨b, nb, nab, Bb⟩ := F.clump h G na.symm Ba
    obtain ⟨c, d, e, N⟩ := Lab.two a b nab.symm na nb
    by_cases kc : Bc v x y f g 5 c
    · exact F.coreBig h G N Ba Bb kc p5 pole
    by_cases kd : Bc v x y f g 5 d
    · exact F.coreBig h G N.s3 Ba Bb kd p5 pole
    by_cases ke : Bc v x y f g 5 e
    · exact F.coreBig h G N.s4.s3 Ba Bb ke p5 pole
    refine F.coreThree h G hμ na nb nab.symm (fun m => ⟨fun q => ?_, ?_⟩) p5 pole
    · rcases N.cov m with r|r|r|r|r|r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr r)
      · rw [r] at q; exact (kc q).elim
      · rw [r] at q; exact (kd q).elim
      · rw [r] at q; exact (ke q).elim
      · exact Or.inl r
    · rintro (r|r|r)
      · rw [r]; exact Ba.trans h Ba.symm
      · rw [r]; exact Ba
      · rw [r]; exact Bb
  · push Not at c5
    obtain ⟨k, ki, kj, B'⟩ := F.clump h G ij B
    have i5 : i ≠ 5 := by rintro rfl; exact c5 j ij.symm B
    have j5 : j ≠ 5 := by rintro rfl; exact c5 i ij B.symm
    have k5 : k ≠ 5 := by rintro rfl; exact c5 i i5 B'.symm
    obtain ⟨d, e, N⟩ := Lab.three i j k ij ki.symm kj.symm i5 j5 k5
    by_cases kd : Bc v x y f g i d
    · exact F.fourUnits h G N B B' kd c5 p5 pole
    by_cases ke : Bc v x y f g i e
    · exact F.fourUnits h G N.s4 B B' ke c5 p5 pole
    refine F.three h G N (fun m => ⟨fun q => ?_, ?_⟩) c5
    · rcases N.cov m with r|r|r|r|r|r
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr r)
      · rw [r] at q; exact (kd q).elim
      · rw [r] at q; exact (ke q).elim
      · rw [r] at q; exact (c5 i i5 q.symm).elim
    · rintro (r|r|r)
      · rw [r]; exact B.trans h B.symm
      · rw [r]; exact B
      · rw [r]; exact B'

end Far

/-- Under `Good` and `Special` (so μ = 1/4), the product of the two coordinates of a unit has no pole. -/
theorem Sys.noPole (h : Sys C μ L t x y) (G : Good v C μ L) (hμ : Special v C μ L) {p : Fin 6}
    (p5 : p ≠ 5) (pole : 0 < Df v x p 5 + Df v y p 5) : False := by
  classical
  let D : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun q => q.1 ≠ q.2
  have D0 : D.Nonempty := ⟨(0, 1), by simp [D]⟩
  let U : Finset (Fin 6) := Finset.univ.erase 5
  have U0 : U.Nonempty := ⟨0, by simp [U]⟩
  have side {x y : Fin 6 → K} (h : Sys C μ L t x y)
      (pole : 0 < Df v x p 5 + Df v y p 5) :
      ∃ f, (∀ i j, i ≠ j → 3 • Tl v t i j + Df v x i j ≤ f) ∧ (∀ i, i ≠ 5 → Df v x i 5 < f) ∧
        ∃ i j, i ≠ j ∧ 3 • Tl v t i j + Df v x i j = f := by
    obtain ⟨⟨i, j⟩, ij, mx⟩ := D.exists_max_image
      (fun q => 3 • Tl v t q.1 q.2 + Df v x q.1 q.2) D0
    obtain ⟨o, ho, mo⟩ := U.exists_max_image (fun q => Df v x q 5) U0
    have ij' : i ≠ j := by simpa [D] using ij
    have o5 : o ≠ 5 := by simpa [U] using ho
    have mx' (a b) (ab : a ≠ b) := mx (a, b) (by simpa [D] using ab)
    have mo' (a) (a5 : a ≠ 5) := mo a (by simpa [U] using a5)
    refine ⟨_, mx', fun a a5 => (mo' a a5).trans_lt ?_, i, j, ij', rfl⟩
    by_contra bad
    exact Near.false (⟨o5, mo', fun a b ab => (mx' a b ab).trans (le_of_not_gt bad)⟩ :
      Near v t x o) h G hμ p5 pole
  obtain ⟨f, f1, f2, i, j, ij, sx⟩ := side h pole
  obtain ⟨g, g1, g2, k, l, kl, sy⟩ := side h.flip (by rwa [add_comm])
  have F : Far v t x y f g := ⟨f1, g1, f2, g2⟩
  by_cases T : Thin v x y f g
  · exact F.thin h G T ⟨ij, sx⟩ ⟨kl, sy⟩ p5 pole
  · unfold Thin at T
    push Not at T
    obtain ⟨a, b, q⟩ := T
    exact F.clumped h G hμ q.1 ⟨q.2.1, q.2.2⟩ p5 pole

end
end SixQuarter

namespace SixQuarter
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open SixQuarterRadii Filter
open scoped BigOperators
noncomputable section

/-- The coordinate of body i along the isotropic direction u. -/
def cx (q : ℕ → Fin 6 → Vec2) (u : ℂ) (i : Fin 6) : ℕ → ℂ := fun n => axis u (q n i)
/-- The inverse distance of two bodies. -/
def ct (q : ℕ → Fin 6 → Vec2) (i j : Fin 6) : ℕ → ℂ := fun n => ↑(‖q n j - q n i‖⁻¹)

lemma massEq (μ : ℝ) (i : Fin 6) : mass μ i = ms μ i := by
  unfold mass ms
  have : i.val < 5 ↔ i ≠ 5 := by
    constructor
    · rintro a rfl; exact absurd a (by decide)
    · intro a
      have := i.isLt
      have : i.val ≠ 5 := fun e => a (Fin.ext e)
      omega
  by_cases h : i = 5
  · rw [if_neg (by rw [this]; exact not_not.mpr h), if_pos h]
  · rw [if_pos (this.mpr h), if_neg h]

lemma liftSys {μ L : ℝ} (q : ℕ → Fin 6 → Vec2) (hq : ∀ n, IsCentralConfig μ (q n))
    (hf : ∀ n, AtSpeed μ L (q n)) (h0 : ∀ n, q n 5 = 0) :
    Sys PA.cc μ L (fun i j => liftC (ct q i j)) (fun i => liftC (cx q Complex.I i))
      (fun i => liftC (cx q (-Complex.I) i)) := by
  let c := Pi.constRingHom ℕ ℂ
  have cen (u : ℂ) : liftC (cx q u 5) = 0 := by
    have e : cx q u 5 = 0 := by funext n; simp [cx, h0]
    rw [e, map_zero]
  have su (u : ℂ) : ∑ i, liftC (cx q u i) = 0 := by
    have e : ∑ i, cx q u i = 0 := by
      funext n
      rw [Finset.sum_apply]
      have g := congrArg (axis u) (hq n).2.1
      rw [map_sum, map_zero] at g
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) g
      by_cases i5 : i = 5
      · simp [cx, i5, h0]
      · rw [massEq, ms, if_neg i5, one_smul]; rfl
    rw [← map_sum, e, map_zero]
  have row (u : ℂ) (i : Fin 6) : ∑ j, PA.cc (ms μ j) * (liftC (ct q i j) ^ 3 *
      (liftC (cx q u j) - liftC (cx q u i))) = -(PA.cc L * liftC (cx q u i)) := by
    have e : ∑ j, c (↑(ms μ j)) * (ct q i j ^ 3 * (cx q u j - cx q u i)) =
        -(c ↑L * cx q u i) := by
      funext n
      have g := congrArg (axis u) (hf n i)
      simp only [map_sum, map_smul, Complex.real_smul, map_sub, massEq] at g
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.neg_apply,
        ct, cx]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (g.trans ?_)
      · change (↑(ms μ j) : ℂ) * _ = _
        push_cast
        ring
      · change _ = -((L : ℂ) * _)
        push_cast
        ring
    have g := congrArg liftC e
    simp only [map_sum, map_mul, map_pow, map_sub, map_neg] at g
    exact g
  refine ⟨cen _, cen _, ?_, ?_, su _, su _, row _, row _, ?_⟩
  · intro i j
    apply congrArg liftC
    funext n
    simp only [ct, norm_sub_rev (q n j) (q n i)]
  · intro i j ij
    have e : ct q i j ^ 2 * ((cx q Complex.I j - cx q Complex.I i) *
        (cx q (-Complex.I) j - cx q (-Complex.I) i)) = 1 := by
      funext n
      have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hq n).1.ne ij.symm))
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, ct, cx]
      rw [← map_sub, ← map_sub, axes, ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ hn), Complex.ofReal_one]
    simpa only [map_mul, map_sub, map_pow, map_one] using congrArg liftC e
  · have e : ∑ i, cx q Complex.I i * cx q (-Complex.I) i = 1 := by
      funext n
      have g := (hq n).2.2.1
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.one_apply, cx, axes]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_one, ← g]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases i5 : i = 5
      · simp [i5, h0]
      · rw [massEq, ms, if_neg i5, one_mul]
    simpa only [map_sum, map_mul, map_one] using congrArg liftC e

lemma speedLarge {μ L : ℝ} (hμ : 0 < μ) {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (hf : AtSpeed μ L q) : 7 ≤ L := by
  let P := fun i j => mass μ i * (mass μ j / ‖q j - q i‖ ^ 3 * inner ℝ (q j - q i) (q i))
  have row (i : Fin 6) : ∑ j, P i j = -L * (mass μ i * ‖q i‖ ^ 2) := by
    have g := congrArg (fun z => mass μ i * inner ℝ z (q i)) (hf i)
    simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at g
    rw [Finset.mul_sum] at g
    rw [show ∑ j, P i j = _ from g]
    ring
  have total : ∑ i, ∑ j, P i j = -L := by
    simp_rw [row]
    rw [← Finset.mul_sum, hq.2.2.1, mul_one]
  have pair (i j : Fin 6) : mass μ i * mass μ j / ‖q j - q i‖ = -(P i j + P j i) := by
    dsimp only [P]
    by_cases ij : i = j
    · subst ij; simp
    have r0 : ‖q j - q i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq.1.ne (Ne.symm ij)))
    have e : inner ℝ (q j - q i) (q i) + inner ℝ (q i - q j) (q j) = -‖q j - q i‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (q i) (q j)]
      ring
    rw [norm_sub_rev (q i) (q j)]
    field_simp
    linear_combination (mass μ i * mass μ j) * e
  have pot : ∑ i, ∑ j, mass μ i * mass μ j / ‖q j - q i‖ = 2 * L := by
    simp_rw [pair, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [total, Finset.sum_comm, total]
    ring
  have mp (i : Fin 6) : 0 ≤ mass μ i := by unfold mass; split <;> linarith
  have low (i j : Fin 6) : (if i ≠ j ∧ i ≠ 5 ∧ j ≠ 5 then (7 / 10 : ℝ) else 0) ≤
      mass μ i * mass μ j / ‖q j - q i‖ := by
    split_ifs with c
    · obtain ⟨ij, i5, j5⟩ := c
      have mi : mass μ i = 1 := by rw [massEq, ms, if_neg i5]
      have mj : mass μ j = 1 := by rw [massEq, ms, if_neg j5]
      have two : ‖q i‖ ^ 2 + ‖q j‖ ^ 2 ≤ 1 := by
        have g := Finset.add_le_sum (fun k _ => mul_nonneg (mp k) (sq_nonneg ‖q k‖))
          (Finset.mem_univ i) (Finset.mem_univ j) ij
        rw [hq.2.2.1, mi, mj, one_mul, one_mul] at g
        exact g
      have pos : 0 < ‖q j - q i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.1.ne (Ne.symm ij)))
      have up : ‖q j - q i‖ ≤ 10 / 7 := by
        have a := norm_sub_le (q j) (q i)
        have b := sq_nonneg (‖q j‖ - ‖q i‖)
        have c := norm_nonneg (q j)
        have d := norm_nonneg (q i)
        nlinarith
      rw [mi, mj, one_mul, le_div_iff₀ pos]
      linarith
    · exact div_nonneg (mul_nonneg (mp i) (mp j)) (norm_nonneg _)
  have g := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => low i j
  rw [pot] at g
  have n : ∑ i : Fin 6, ∑ j : Fin 6, (if i ≠ j ∧ i ≠ 5 ∧ j ≠ 5 then (7 / 10 : ℝ) else 0) = 14 := by
    have (i j : Fin 6) : (if i ≠ j ∧ i ≠ 5 ∧ j ≠ 5 then (7 / 10 : ℝ) else 0) =
        ((if i ≠ j ∧ i ≠ 5 ∧ j ≠ 5 then 1 else 0 : ℕ) : ℝ) * (7 / 10) := by
      split_ifs <;> simp
    simp_rw [this, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [show (∑ i : Fin 6, ∑ j : Fin 6, if i ≠ j ∧ i ≠ 5 ∧ j ≠ 5 then 1 else 0 : ℕ) = 20 by decide]
    norm_num
  linarith

lemma noSequence {μ L : ℝ} (hμ : 0 < μ) (h4 : μ = 1 / 4) (hL : 0 < L) (q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig μ (q n)) (hf : ∀ n, AtSpeed μ L (q n)) (h0 : ∀ n, q n 5 = 0)
    (p : Fin 6) (inj : Function.Injective fun n => ‖q n p‖ ^ 2) : False := by
  have p5 : p ≠ 5 := by
    rintro rfl
    exact absurd (inj (show ‖q 0 5‖ ^ 2 = ‖q 1 5‖ ^ 2 by rw [h0, h0])) (by decide)
  let f : ℕ → ℂ := fun n => ↑(‖q n p‖ ^ 2)
  obtain ⟨V, hv, out⟩ := separate (show Function.Injective f from
    Complex.ofReal_injective.comp inj)
  let v := V.valuation
  have small (z : ℂ) : v (scal z) ≤ 1 := (V.valuation_le_one_iff _).mpr (hv z)
  have hc : ∀ a : ℝ, a ≠ 0 → v (PA.cc a) = 1 := by
    intro z hz
    change v (scal (↑z)) = 1
    apply le_antisymm (small (↑z))
    have h := mul_le_mul_of_nonneg_left (small (↑z : ℂ)⁻¹)
      (show 0 ≤ v (scal (↑z)) from zero_le)
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz),
      map_one, map_one, mul_one] at h
    exact h
  have h := liftSys q hq hf h0
  have pole : 1 < v (liftC f) := lt_of_not_ge fun h => out ((V.valuation_le_one_iff _).mp h)
  have factor : f = cx q Complex.I p * cx q (-Complex.I) p := funext fun n => (axes (q n p)).symm
  rw [factor, map_mul liftC] at pole
  refine h.noPole ⟨hc, hμ, hL⟩
    ⟨h4, speedLarge hμ (hq 0) (hf 0), scal, fun _ => rfl, small⟩ p5 ?_
  have a0 := h.xz p5
  have b0 := h.flip.xz p5
  rw [h.d5, h.flip.d5, ← lg_mul a0 b0, ← lg_one (v := v), lg_lt one_ne_zero (mul_ne_zero a0 b0),
    map_one]
  exact pole

lemma atSpeedFinite {μ L : ℝ} (hμ : 0 < μ) (h4 : μ = 1 / 4) (hL : 0 < L) :
    (squaredDistanceVector '' {q | IsCentralConfig μ q ∧ q 5 = 0 ∧ AtSpeed μ L q}).Finite := by
  classical
  let s := {q | IsCentralConfig μ q ∧ q 5 = 0 ∧ AtSpeed μ L q}
  have one (i : Fin 6) : ((fun q : Fin 6 → Vec2 => ‖q i‖ ^ 2) '' s).Finite := by
    by_contra bad
    let g := Set.Infinite.natEmbedding _ bad
    choose q hq he using fun n => (g n).property
    refine noSequence hμ h4 hL q (fun n => (hq n).1) (fun n => (hq n).2.2) (fun n => (hq n).2.1) i ?_
    intro m n h
    apply g.injective
    apply Subtype.ext
    rw [← he m, ← he n]
    exact h
  have rad : (starRadii '' s).Finite := by
    apply (Set.Finite.pi' one).subset
    rintro _ ⟨q, hq, rfl⟩ i
    exact ⟨q, hq, by simp [starRadii, hq.2.1]⟩
  apply (rad.biUnion fun r _ => PA.centredAtSpeed μ L r).subset
  rintro _ ⟨q, hq, rfl⟩
  exact Set.mem_biUnion ⟨q, hq, rfl⟩ ⟨q, ⟨hq.1, hq.2.1, hq.2.2, rfl⟩, rfl⟩

/-- For μ = 1/4, the configurations with body 5 at the origin have finitely many vectors of squared distances. -/
theorem centredFinite {μ : ℝ} (hμ : 0 < μ) (h4 : μ = 1 / 4) :
    (squaredDistanceVector '' {q | IsCentralConfig μ q ∧ q 5 = 0}).Finite := by
  classical
  obtain ⟨S, hS⟩ := speeds μ hμ
  let U := {L ∈ (fun t => t * (5 + μ)) '' (S : Set ℝ) | 0 < L}
  have hu : U.Finite := (S.finite_toSet.image (fun t => t * (5 + μ))).subset (fun _ h => h.1)
  apply (hu.biUnion fun L hL => atSpeedFinite hμ h4 hL.2).subset
  rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
  obtain ⟨t, ht, hf⟩ := hS _ hq
  obtain ⟨ω, hω, hωf⟩ := hq.2.2.2
  have e := hf 0
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), hωf] at e
  simp only [sub_self, smul_zero, add_zero] at e
  have q0 : q 0 ≠ 0 := fun z => absurd (hq.1 (z.trans h0.symm)) (by decide)
  have eq : ω ^ 2 = t * (5 + μ) := neg_injective (smul_left_injective ℝ q0 e)
  have pos : 0 < t * (5 + μ) := by rw [← eq]; exact sq_pos_of_pos hω
  exact Set.mem_biUnion (show t * (5 + μ) ∈ U from ⟨⟨t, ht, rfl⟩, pos⟩)
    ⟨q, ⟨hq, h0, hf⟩, rfl⟩

/-- Two families of vectors of the plane with equal squared norms and equal squared distances correspond under an invertible linear map. -/
lemma congruent {ι : Type} [Fintype ι] (x q : ι → Vec2) (hn : ∀ i, ‖x i‖ ^ 2 = ‖q i‖ ^ 2)
    (hd : ∀ i j, ‖x i - x j‖ ^ 2 = ‖q i - q j‖ ^ 2) :
    ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i := by
  classical
  have gram (i j) : inner ℝ (x i) (x j) = inner ℝ (q i) (q j) := by
    have a := hd i j
    rw [norm_sub_sq_real, norm_sub_sq_real, hn, hn] at a
    linarith
  let P := Fintype.linearCombination ℝ x
  let Q := Fintype.linearCombination ℝ q
  have nrm (c : ι → ℝ) : ‖Q c‖ = ‖P c‖ := by
    have s : ‖Q c‖ ^ 2 = ‖P c‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [P, Q, Fintype.linearCombination_apply, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, gram]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp s
  have ker : LinearMap.ker P ≤ LinearMap.ker Q := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, nrm, hc, norm_zero]
  let e := P.quotKerEquivRange
  let f : LinearMap.range P →ₗ[ℝ] Vec2 := ((LinearMap.ker P).liftQ Q ker).comp e.symm.toLinearMap
  have fP (c : ι → ℝ) : f ⟨P c, LinearMap.mem_range_self P c⟩ = Q c := by
    have h : e.symm ⟨P c, LinearMap.mem_range_self P c⟩ = (LinearMap.ker P).mkQ c := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker P).liftQ Q ker (e.symm _) = _
    rw [h]
    rfl
  let F : LinearMap.range P →ₗᵢ[ℝ] Vec2 := ⟨f, by
    rintro ⟨_, c, rfl⟩
    rw [fP, nrm]
    rfl⟩
  let A := LinearEquiv.ofInjectiveEndo F.extend.toLinearMap F.extend.injective
  refine ⟨A, fun i => ?_⟩
  have px : P (Pi.single i 1) = x i := by simp [P, Fintype.linearCombination_apply_single]
  have qx : Q (Pi.single i 1) = q i := by simp [Q, Fintype.linearCombination_apply_single]
  have h1 := F.extend_apply ⟨P (Pi.single i 1), LinearMap.mem_range_self P _⟩
  have h2 : F ⟨P (Pi.single i 1), LinearMap.mem_range_self P _⟩ = Q (Pi.single i 1) := fP _
  rw [h2, qx] at h1
  simp only [px] at h1
  exact h1

theorem shapes {μ : ℝ} (hμ : 0 < μ) (h4 : μ = 1 / 4) : ∃ S : Set (Fin 6 → Vec2), S.Finite ∧
    ∀ q, IsCentralConfig μ q → q 5 = 0 →
      ∃ x ∈ S, ∃ A : Vec2 ≃ₗ[ℝ] Vec2, ∀ i, A (x i) = q i := by
  classical
  let s := {q | IsCentralConfig μ q ∧ q 5 = 0}
  have fin := centredFinite hμ h4
  have : Finite (squaredDistanceVector '' s) := fin
  choose pick hp he using fun d : squaredDistanceVector '' s => d.property
  refine ⟨Set.range pick, Set.finite_range pick, fun q hq h0 => ?_⟩
  let d : squaredDistanceVector '' s := ⟨_, q, ⟨hq, h0⟩, rfl⟩
  have eq : squaredDistanceVector (pick d) = squaredDistanceVector q := he d
  have dist (i j : Fin 6) : ‖pick d i - pick d j‖ ^ 2 = ‖q i - q j‖ ^ 2 := by
    rcases lt_trichotomy i j with l|l|l
    · exact congrFun eq ⟨(i, j), l⟩
    · rw [l, sub_self, sub_self]
    · rw [norm_sub_rev (pick d i), norm_sub_rev (q i)]
      exact congrFun eq ⟨(j, i), l⟩
  refine ⟨pick d, ⟨d, rfl⟩, congruent _ _ (fun i => ?_) dist⟩
  have := dist i 5
  rwa [(hp d).2, h0, sub_zero, sub_zero] at this

end
end SixQuarter

theorem OMA.solution : OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R3_H1_R1.H2 := SixQuarter.shapes (by norm_num) rfl
