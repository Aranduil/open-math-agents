import OMAReductions.R_mo_384850_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Interpolation via a finite projection

First place the marked points in one affine chart by homogeneous prime avoidance.
Project finitely to affine space by Noether normalization. For each projected
point choose a parameter in a finite extension that generates that extension
and avoids the preceding parameters. Interpolation then gives a whole congruence
class of paths through the projected points.

The remaining arithmetic input is Hilbert specialization in this congruence
class. Going down along the finite projection then puts every marked point
above the same prime. The last two inputs concern only curves and properness.
-/

namespace OMA.R_mo_384850_R1_H2_R1

open AlgebraicGeometry CategoryTheory OMA.S_mo_384850
open OMA.R_mo_384850_R1.Curves
open scoped Polynomial

/-- Polynomial Hilbert specialization with prescribed congruences. In a finite
dominant cover of affine space, specialize the coordinates along a polynomial
path so the generic point of its image has just one prime above it and that
prime defines a geometrically irreducible variety. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (d : ℕ), 2 ≤ d →
    ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
      [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
      (f : MvPolynomial (Fin d) k →ₐ[k] A), Function.Injective f → f.toRingHom.IsIntegral →
    ∀ (b : Fin d → k[X]) (m : k[X]), m ≠ 0 →
      ∃ u : Fin d → k[X],
        let g := (MvPolynomial.aeval (R := k) (fun i => b i + m * u i)).toRingHom
        g.IsIntegral ∧ ∃ P : Ideal A, P.IsPrime ∧ P.comap f.toRingHom = RingHom.ker g ∧
          (∀ Q : Ideal A, Q.IsPrime → Q.comap f.toRingHom = RingHom.ker g → Q = P) ∧
          GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ P))))

/-- Existence of a smooth projective model of a geometrically irreducible
affine integral curve over a finite field. Only dominance on an open is needed. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (A : Type) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))],
    ringKrullDim A = 1 →
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ (U : Scheme.{0}) (j : U ⟶ C.left) (p : U ⟶ Spec (.of A)),
        IsOpenImmersion j ∧ IsDominant p ∧
        p ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = j ≫ C.hom

/-- Extension of a map from an open of a smooth projective curve to a proper target. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (C X : Over (Spec (.of k))) [IsProper X.hom],
    IsSmoothProjectiveCurve C →
    ∀ (U : Scheme.{0}) [Nonempty U] (j : U ⟶ C.left) [IsOpenImmersion j] (p : U ⟶ X.left),
      p ≫ X.hom = j ≫ C.hom → ∃ i : C ⟶ X, j ≫ i.left = p

section Avoidance

open TopologicalSpace
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

lemma positive_basic {U : (Proj 𝒜).Opens} {x : Proj 𝒜} (hx : x ∈ U) :
    ∃ (d : ℕ) (f : A), 0 < d ∧ f ∈ 𝒜 d ∧ x ∈ Proj.basicOpen 𝒜 f ∧
      Proj.basicOpen 𝒜 f ≤ U := by
  classical
  obtain ⟨_,⟨a,rfl⟩,ha,hle⟩ := Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜) hx
  rw [Proj.basicOpen_eq_iSup_proj] at ha hle
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ha
  have hex : ∃ (j : ℕ) (b : A), 0 < j ∧ b ∈ 𝒜 j ∧ x ∈ Proj.basicOpen 𝒜 b := by
    by_contra! he
    apply x.not_irrelevant_le
    intro b hb
    change b ∈ x.asHomogeneousIdeal.toIdeal
    rw [← DirectSum.sum_support_decompose 𝒜 b]
    refine Ideal.sum_mem _ fun j _ => ?_
    by_cases hj : j = 0
    · subst j
      convert! Ideal.zero_mem _
    · by_contra h
      exact he j _ (Nat.pos_of_ne_zero hj) (((DirectSum.decompose 𝒜) b j).property) h
  obtain ⟨j,b,hj,hb,hx'⟩ := hex
  refine ⟨i+j, GradedRing.proj 𝒜 i a * b, by omega,
    SetLike.mul_mem_graded (((DirectSum.decompose 𝒜) a i).property) hb, ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hi,hx'⟩
  · exact (Proj.basicOpen_mul 𝒜 _ _).le.trans (inf_le_left.trans ((le_iSup _ i).trans hle))

lemma avoid_finite (s : Set (Proj 𝒜)) (hs : s.Finite) (hc : s ⊆ closedPoints (Proj 𝒜)) :
    ∃ (d : ℕ) (f : A), 0 < d ∧ f ∈ 𝒜 d ∧ s ⊆ Proj.basicOpen 𝒜 f := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,0,by decide,zero_mem _,Set.empty_subset _⟩
  | @insert x s hx hs ih =>
    have hcs : s ⊆ closedPoints (Proj 𝒜) := (Set.subset_insert _ _).trans hc
    obtain ⟨d,f,hd,hf,hsf⟩ := ih hcs
    by_cases hxf : x ∈ Proj.basicOpen 𝒜 f
    · exact ⟨d,f,hd,hf,Set.insert_subset hxf hsf⟩
    have hclosed : IsClosed s := by
      rw [← Set.biUnion_of_singleton s]
      exact hs.isClosed_biUnion fun y hy => hcs hy
    obtain ⟨e,g,he,hg,hxg,hsg⟩ := positive_basic 𝒜 (U := ⟨sᶜ,hclosed.isOpen_compl⟩) hx
    have hp : f ^ e ∈ 𝒜 (e*d) := by simpa using SetLike.pow_mem_graded e hf
    have hq : g ^ d ∈ 𝒜 (e*d) := by simpa [mul_comm] using SetLike.pow_mem_graded d hg
    refine ⟨e*d, f ^ e + g ^ d, Nat.mul_pos he hd, add_mem hp hq, ?_⟩
    rintro y (rfl | hy) h
    · apply (show y ∈ Proj.basicOpen 𝒜 (g ^ d) by rwa [Proj.basicOpen_pow _ _ _ hd])
      have hm : f ^ e ∈ y.asHomogeneousIdeal.toIdeal := by
        by_contra hn
        apply hxf
        rw [← Proj.basicOpen_pow 𝒜 f e he]
        exact hn
      simpa using y.asHomogeneousIdeal.toIdeal.sub_mem h hm
    · apply (show y ∈ Proj.basicOpen 𝒜 (f ^ e) by
        rw [Proj.basicOpen_pow _ _ _ he]
        exact hsf hy)
      have hm : g ^ d ∈ y.asHomogeneousIdeal.toIdeal := by
        by_contra hn
        apply hsg (show y ∈ Proj.basicOpen 𝒜 g by
          rw [← Proj.basicOpen_pow 𝒜 g d hd]
          exact hn) hy
      simpa using y.asHomogeneousIdeal.toIdeal.sub_mem h hm

end Avoidance

variable {k : Type} [Field k]

lemma common_chart (X : Over (Spec (.of k))) (hp : ProjectiveOver X)
    (s : Set X.left) (hs : s.Finite) (hc : s ⊆ closedPoints X.left) :
    ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ X.left), IsOpenImmersion i ∧ s ⊆ Set.range i := by
  obtain ⟨n,j,hj,-⟩ := hp
  let := MvPolynomial.gradedAlgebra (σ := Fin (n+1)) (R := k)
  have h : j '' s ⊆ closedPoints (projectiveSpace k n) := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using j.isClosedMap _ (show IsClosed {x} from hc hx)
  obtain ⟨d,f,hd,hf,hsub⟩ := avoid_finite (projectiveGrading k n) _ (hs.image j) h
  let U : (projectiveSpace k n).Opens := Proj.basicOpen (projectiveGrading k n) f
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ f hf hd
  have hu := hU.preimage j
  refine ⟨_,hu.fromSpec,inferInstance,?_⟩
  rw [hu.range_fromSpec]
  exact fun x hx => hsub ⟨x,hx,rfl⟩

section Interpolation

variable [Finite k] {d : ℕ}

lemma finite_adjoin (s : Set (AlgebraicClosure k)) (hs : s.Finite) :
    Finite (IntermediateField.adjoin k s) := by
  have := hs.to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := k) (S := s)
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact Module.finite_of_finite k

lemma extension (v : Fin d → AlgebraicClosure k) (m : k[X]) (hm : m ≠ 0) :
    ∃ (E : IntermediateField k (AlgebraicClosure k)) (a : E),
      (∀ i, v i ∈ E) ∧ Polynomial.aeval a m ≠ 0 ∧
        Function.Surjective (Polynomial.aeval (R := k) a) := by
  let L := AlgebraicClosure k
  let r := m.map (algebraMap k L)
  have hr : r ≠ 0 := Polynomial.map_ne_zero hm
  let S := {z : L | r.IsRoot z}
  have hs : S.Finite := Polynomial.finite_setOfPred_isRoot hr
  let K := IntermediateField.adjoin k S
  have : Finite K := finite_adjoin S hs
  obtain ⟨y,hy⟩ := (Set.finite_coe_iff.mp (show Finite (K : Set L) from this)).exists_notMem
  let T := insert y (Set.range v)
  let E := IntermediateField.adjoin k T
  have : Finite E := finite_adjoin T ((Set.finite_range v).insert y)
  obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_top k E
  have sur : Function.Surjective (Polynomial.aeval (R := k) a) := by
    intro b
    change b ∈ (Polynomial.aeval (R := k) a).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := k) a), ha]
    trivial
  refine ⟨E,a,fun i => IntermediateField.subset_adjoin k T (Set.mem_insert_of_mem _ ⟨i,rfl⟩),
    ?_,sur⟩
  intro h
  have har : E.val a ∈ S := by
    change Polynomial.eval (E.val a) (m.map (algebraMap k L)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, h, map_zero]
  have hak : E.val a ∈ K := IntermediateField.subset_adjoin k S har
  obtain ⟨p,hp⟩ := sur ⟨y,IntermediateField.subset_adjoin k T (Set.mem_insert _ _)⟩
  apply hy
  have he : Polynomial.aeval (E.val a) p = y := by
    rw [Polynomial.aeval_algHom_apply, hp]
    rfl
  rw [← he]
  change Polynomial.aeval (K.val ⟨_,hak⟩) p ∈ K
  rw [Polynomial.aeval_algHom_apply]
  exact Subtype.property _

lemma interpolate (s : Set (Fin d → AlgebraicClosure k)) (hs : s.Finite) :
    ∃ (b : Fin d → k[X]) (m : k[X]), m ≠ 0 ∧
      ∀ (u : Fin d → k[X]) (v : Fin d → AlgebraicClosure k), v ∈ s →
        ∃ a : AlgebraicClosure k, ∀ i, Polynomial.aeval a (b i + m * u i) = v i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,fun _ _ h => h.elim⟩
  | @insert v s _ _ ih =>
    obtain ⟨b,m,hm,hb⟩ := ih
    obtain ⟨E,a,hv,hne,sur⟩ := extension v m hm
    let w (i : Fin d) : E := ⟨v i,hv i⟩
    choose c hc using fun i => sur ((w i - Polynomial.aeval a (b i)) / Polynomial.aeval a m)
    let p := minpoly k a
    have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    refine ⟨fun i => b i + m * c i, m * p, mul_ne_zero hm hp, ?_⟩
    rintro u z (hz | hz)
    · subst z
      refine ⟨E.val a, fun i => ?_⟩
      rw [Polynomial.aeval_algHom_apply]
      change E.val _ = E.val (w i)
      apply congrArg E.val
      rw [map_add, map_add, map_mul, hc i, map_mul, map_mul, minpoly.aeval,
        mul_zero, zero_mul, add_zero, mul_div_cancel₀ _ hne, add_sub_cancel]
    · obtain ⟨a,ha⟩ := hb (fun i => c i + p * u i) z hz
      refine ⟨a, fun i => ?_⟩
      rw [add_assoc, mul_assoc, ← mul_add]
      exact ha i

end Interpolation

section Projection

variable {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {d : ℕ}

lemma geometric_point (x : PrimeSpectrum A) (hx : IsClosed {x}) :
    ∃ φ : A →ₐ[k] AlgebraicClosure k, RingHom.ker φ = x.asIdeal := by
  have : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  let := Ideal.Quotient.field x.asIdeal
  have : Module.Finite k (A ⧸ x.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
  let e : (A ⧸ x.asIdeal) →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  refine ⟨e.comp (Ideal.Quotient.mkₐ k x.asIdeal),?_⟩
  ext a
  rw [RingHom.mem_ker, AlgHom.comp_apply, ← map_zero e, (show Function.Injective e from e.injective).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

lemma congruences [Finite k] (f : MvPolynomial (Fin d) k →ₐ[k] A)
    (s : Set (PrimeSpectrum A)) (hs : s.Finite) (hc : s ⊆ closedPoints (PrimeSpectrum A)) :
    ∃ (b : Fin d → k[X]) (m : k[X]), m ≠ 0 ∧
      ∀ (u : Fin d → k[X]) (x : PrimeSpectrum A), x ∈ s →
        RingHom.ker (MvPolynomial.aeval (R := k) (fun i => b i + m * u i)).toRingHom ≤
          x.asIdeal.comap f.toRingHom := by
  have := hs.to_subtype
  choose φ hφ using fun x : s => geometric_point (k := k) x.val (hc x.property)
  let v (x : s) (i : Fin d) := φ x (f (MvPolynomial.X i))
  obtain ⟨b,m,hm,hb⟩ := interpolate _ (Set.finite_range v)
  refine ⟨b,m,hm,?_⟩
  intro u x hx
  let y : s := ⟨x,hx⟩
  obtain ⟨a,ha⟩ := hb u (v y) ⟨y,rfl⟩
  let g := MvPolynomial.aeval (R := k) (fun i => b i + m * u i)
  have he : (Polynomial.aeval a).comp g = (φ y).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show g (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ i]
    exact ha i
  intro z hz
  change f z ∈ y.val.asIdeal
  rw [← hφ y, RingHom.mem_ker, ← AlgHom.comp_apply, ← he, AlgHom.comp_apply,
    show g z = 0 from hz, map_zero]

lemma kernel_dim {R : Type} [CommRing R] (g : R →+* k[X]) (hg : g.IsIntegral) :
    ringKrullDim (R ⧸ RingHom.ker g) = 1 := by
  let := g.toAlgebra
  let := g.kerLift.toAlgebra
  have : Algebra.IsIntegral R k[X] := ⟨hg⟩
  have : IsScalarTower R (R ⧸ RingHom.ker g) k[X] :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (R ⧸ RingHom.ker g) k[X] := Algebra.IsIntegral.tower_top R
  rw [← Ruling.integral_dim (A := R ⧸ RingHom.ker g) (B := k[X]) g.kerLift_injective,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

lemma lift_unique {R B : Type} [CommRing R] [CommRing B] [IsDomain B]
    [IsIntegrallyClosed R] [Algebra R B] [FaithfulSMul R B] [Algebra.IsIntegral R B]
    {p : Ideal R} [p.IsPrime] {P : Ideal B}
    (hu : ∀ Q : Ideal B, Q.IsPrime → Q.comap (algebraMap R B) = p → Q = P)
    (x : PrimeSpectrum B) (hx : p ≤ x.asIdeal.comap (algebraMap R B)) : P ≤ x.asIdeal := by
  have : x.asIdeal.LiesOver (x.asIdeal.comap (algebraMap R B)) := ⟨rfl⟩
  obtain ⟨Q,hQ,hp,hq⟩ := Ideal.exists_ideal_le_liesOver_of_le x.asIdeal hx
  rwa [← hu Q hp (Ideal.over_def Q p).symm]

lemma affine_curve [Finite k] [IsDomain A]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (h : H1) (n : ℕ) (hn : 2 ≤ n) (hd : ringKrullDim A = n)
    (s : Set (PrimeSpectrum A)) (hs : s.Finite) (hc : s ⊆ closedPoints (PrimeSpectrum A)) :
    ∃ P : Ideal A, P.IsPrime ∧ ringKrullDim (A ⧸ P) = 1 ∧
      GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ P)))) ∧
      ∀ x ∈ s, P ≤ x.asIdeal := by
  obtain ⟨d,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨fun x => hi x⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hf
  have he : d = n := by
    rw [Ruling.integral_dim (A := R) (B := A) hf] at hd
    simp [R,MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at hd
    exact_mod_cast hd
  obtain ⟨b,m,hm,hb⟩ := congruences f s hs hc
  obtain ⟨u,hg,P,hp,hP,hu,hgeom⟩ := h k d (he.symm ▸ hn) A f hf hi b m hm
  have : (RingHom.ker (MvPolynomial.aeval (R := k) (fun i => b i + m * u i)).toRingHom).IsPrime :=
    RingHom.ker_isPrime _
  refine ⟨P,hp,?_,hgeom,fun x hx => lift_unique (R := R) hu x (hb u x hx)⟩
  rw [Ruling.integral_dim (A := R ⧸ P.comap (algebraMap R A)) (B := A ⧸ P)
    Ideal.algebraMap_quotient_injective]
  change ringKrullDim (R ⧸ P.comap f.toRingHom) = 1
  rw [hP]
  exact kernel_dim _ hg

end Projection

section Models

variable [Finite k] {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

lemma cover_affine (h₂ : H2) (h₃ : H3)
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (hd : ringKrullDim A = 1) (X : Over (Spec (.of k))) [IsProper X.hom]
    (a : Spec (.of A) ⟶ X.left) (ha : a ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, Set.range a ⊆ Set.range i.left := by
  obtain ⟨C,hC,U,j,p,hj,hp,he⟩ := h₂ k A hd
  have : Nonempty U := p.denseRange.nonempty
  obtain ⟨i,hi⟩ := h₃ k C X hC U j (p ≫ a) (by rw [Category.assoc,ha,he])
  have : IsProper (i.left ≫ X.hom) := by rw [Over.w]; exact proper hC.2.1
  have := IsProper.of_comp i.left X.hom
  have hall : closure (Set.range p) ⊆ a ⁻¹' Set.range i.left := by
    refine closure_minimal ?_ (i.left.isClosedMap.isClosed_range.preimage a.continuous)
    rintro _ ⟨x,rfl⟩
    exact ⟨j x,congrArg (fun f : U ⟶ X.left => f x) hi⟩
  refine ⟨C,hC,i,?_⟩
  rintro _ ⟨y,rfl⟩
  exact hall (p.denseRange y)

omit [IsDomain A] [Algebra.FiniteType k A] [Algebra k A] [Finite k] in
lemma quotient_range (P : Ideal A) (x : PrimeSpectrum A) (h : P ≤ x.asIdeal) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))) := by
  let q := Ideal.Quotient.mk P
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q ≤ x.asIdeal := by rwa [Ideal.mk_ker]
  refine ⟨(⟨x.asIdeal.map q, Ideal.map_isPrime_of_surjective hs hk⟩ : PrimeSpectrum (A ⧸ P)),?_⟩
  apply PrimeSpectrum.ext
  change (x.asIdeal.map q).comap q = x.asIdeal
  exact (x.asIdeal.comap_map_of_surjective _ hs).trans (sup_eq_left.mpr hk)

lemma solve_chart (h₁ : H1) (h₂ : H2) (h₃ : H3)
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (n : ℕ) (hn : 2 ≤ n) (hd : ringKrullDim A = n)
    (X : Over (Spec (.of k))) [IsProper X.hom]
    (a : Spec (.of A) ⟶ X.left) [IsOpenImmersion a]
    (ha : a ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (s : Set X.left) (hs : s.Finite) (hc : s ⊆ closedPoints X.left) (hs' : s ⊆ Set.range a) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, s ⊆ Set.range i.left := by
  have ht : (a ⁻¹' s).Finite := hs.preimage a.isOpenEmbedding.injective.injOn
  have htc : a ⁻¹' s ⊆ closedPoints (Spec (.of A)) := by
    intro x hx
    have h : IsClosed {a x} := hc hx
    have he : a ⁻¹' {a x} = {x} := Set.ext fun _ => a.isOpenEmbedding.injective.eq_iff
    change IsClosed {x}
    rw [← he]
    exact h.preimage a.continuous
  obtain ⟨P,hP,hdim,hg,hsub⟩ := affine_curve (A := A) (k := k) h₁ n hn hd _ ht htc
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))
  have he : (q ≫ a) ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ P))) := by
    rw [Category.assoc,ha,← Spec.map_comp]
    rfl
  obtain ⟨C,hC,i,hi⟩ := cover_affine (A := A ⧸ P) h₂ h₃ hdim X (q ≫ a) he
  refine ⟨C,hC,i,Set.Subset.trans ?_ hi⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hs' hx
  obtain ⟨z,hz⟩ := quotient_range P y (hsub y hx)
  exact ⟨z,congrArg a hz⟩

end Models

lemma pass_to_chart [Finite k] (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (X : Over (Spec (.of k))) [Smooth X.hom] [GeometricallyIntegral X.hom]
    [IsProper X.hom] (n : ℕ) (hn : 2 ≤ n) (hd : topologicalKrullDim X.left = n)
    (s : Set X.left) (hs : s.Finite) (hc : s ⊆ closedPoints X.left)
    (A : CommRingCat.{0}) (a : Spec A ⟶ X.left) [IsOpenImmersion a]
    [Nonempty (Spec A)] (ha : s ⊆ Set.range a) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, s ⊆ Set.range i.left := by
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion a)
  let g := Spec.preimage (a ≫ X.hom)
  let := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  have hgeom : GeometricallyIrreducible (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A))) := hgeom
  exact solve_chart (A := A) h₁ h₂ h₃ n hn ((Ruling.chart_dim X.hom a).symm.trans hd)
    X a (Spec.map_preimage _).symm s hs hc ha

lemma dimension_one (X : Over (Spec (.of k))) [Smooth X.hom] [GeometricallyIntegral X.hom]
    (hp : ProjectiveOver X) (hd : topologicalKrullDim X.left = 1) (s : Set X.left) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, s ⊆ Set.range i.left := by
  refine ⟨X,⟨inferInstance,hp,inferInstance,hd⟩,𝟙 X,?_⟩
  exact fun x _ => ⟨x,rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_384850_R1.H2 := by
  intro h₁ h₂ h₃ k _ _ X _ _ hp n hn hd s hs hc
  by_cases he : n = 1
  · subst n
    exact dimension_one X hp (by simpa using hd) s
  have := proper hp
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.left))
    isOpen_univ.isLocallyClosed
  obtain ⟨A,a,ha,hsub⟩ := common_chart X hp (insert x s) (hs.insert x) (Set.insert_subset hx hc)
  obtain ⟨y,-⟩ := hsub (Set.mem_insert x s)
  have : Nonempty (Spec A) := ⟨y⟩
  exact pass_to_chart h₁ h₂ h₃ X n (by omega) hd s hs hc A a ((Set.subset_insert _ _).trans hsub)

end OMA.R_mo_384850_R1_H2_R1
