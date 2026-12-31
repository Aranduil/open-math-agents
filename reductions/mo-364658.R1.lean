import OMAStatements.S_mo_364658
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# A normal model from a finite projection with full residual degree

MO 364658. See the complete proposed mathematical argument on Left to Solve,
notes 3413486 and 3413493. Cut a smooth curve by g-1 sections through the
origin. The compact Jacobian supplies two disjoint divisors of large degree
mD supported in two residue discs. Lift their sections and rescale the
transverse coordinates. In residue coordinates the projection is

  [ (Z-1)^(mD) : Z^(mD) : U_1^m : ... : U_(g-1)^m ].

Up to constant factors it is a power map in the birational coordinates
Z/(Z-1), U_i/(Z-1)^D. All degrees count inseparability.

H1 asks for the geometry before the degree comparison. On any scalar
extension of the special fibre take the generic algebra B of the finite
projection. Its dimension is the generic degree, bounded by the product
of the exponents. The map j from its spectrum detects sections because
the Cartier fibre of the normal model has no embedded components and
the finite projection sends each component onto the base. The map r
evaluates on the affine chart, so each coordinate has a lift. No
reducedness or irreducibility of the special fibre is assumed.

H2 is a rational function identity. The proof below turns the box of
monomials into a basis of B and excludes both extra factors and
nilpotents, then descends integrality on all opens of every base change.
-/
namespace OMA.R_mo_364658_R1
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open OMA.S_mo_364658 (NormalModel)

/-- A finite projection with a marked smooth chart. B is the entire
generic algebra in the closed fibre. r is restriction to the chart. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Over (Spec (.of ℚ_[p]))) [GrpObj A],
    IsProper A.hom → Smooth A.hom → GeometricallyIntegral A.hom →
    let generic := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
    let closed := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    ∃ (X : Scheme) (f : X ⟶ Spec (.of ℤ_[p])), NormalModel X ∧
      IsProper f ∧ Flat f ∧
      (∃ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) ∧
        ∀ (K : Type) [Field K] (x : Spec (.of K) ⟶ Spec (.of (ZMod p))),
        let R := MvPolynomial (Fin n) K
        let F := FractionRing R
        ∃ (B : Type) (_ : CommRing B) (_ : Algebra F B) (_ : FiniteDimensional F B)
          (j : Spec (.of B) ⟶ pullback (pullback.snd f closed) x)
          (r : B →+* F) (σ : F →+* F),
          (∀ U, Function.Injective (j.app U).hom) ∧
          Module.finrank F B ≤ ∏ i, e i ∧
          (∀ c, r (algebraMap F B c) = σ c) ∧
          (∀ P : R, σ (algebraMap R F P) = algebraMap R F
            (MvPolynomial.aeval (fun i => (MvPolynomial.X i : R) ^ e i) P)) ∧
          (∀ i, ∃ b, r b = algebraMap R F (MvPolynomial.X i))) ∧
      ∃ (a : pullback f generic ≅ A.left) (s : Spec (.of ℤ_[p]) ⟶ X),
        a.hom ≫ A.hom = pullback.snd f generic ∧ s ≫ f = 𝟙 _ ∧
        η[A].left ≫ a.inv ≫ pullback.fst f generic = generic ≫ s ∧
        ∃ U : (pullback f closed).Opens, Smooth (U.ι ≫ pullback.snd f closed) ∧
          ∀ y, ∃ z, z ∈ U ∧ (pullback.fst f closed) z = (closed ≫ s) y

/-- Distinct exponent classes modulo the coordinatewise powers
are linearly independent over the smaller rational function field. -/
def H2 : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, 0 < e i) →
    ∀ (K : Type) [Field K],
    let R := MvPolynomial (Fin n) K
    let F := FractionRing R
    ∀ (σ : F →+* F),
      (∀ P : R, σ (algebraMap R F P) = algebraMap R F
        (MvPolynomial.aeval (fun i => (MvPolynomial.X i : R) ^ e i) P)) →
      ∀ c : (∀ i, Fin (e i)) → F,
        (∑ a, σ (c a) * ∏ i, algebraMap R F (MvPolynomial.X i) ^ (a i).val) = 0 →
        ∀ a, c a = 0

lemma integral_of_sections (Y : Scheme) {B : Type} [CommRing B] [IsDomain B]
    (j : Spec (.of B) ⟶ Y) (hj : ∀ U, Function.Injective (j.app U).hom) :
    AlgebraicGeometry.IsIntegral Y := by
  refine ⟨Nonempty.map j inferInstance, ?_⟩
  intro U hU
  have hn : Nonempty (j ⁻¹ᵁ U) := by
    by_contra h
    have he : j ⁻¹ᵁ U = ⊥ := by
      ext x
      exact iff_of_false (fun hx => h ⟨⟨x,hx⟩⟩) (by simp)
    have hs : Subsingleton Γ(Spec (.of B), j ⁻¹ᵁ U) := he ▸ inferInstance
    exact zero_ne_one (hj U (Subsingleton.elim _ _))
  exact (hj U).isDomain (j.app U).hom

lemma detect_algebra {F B : Type} [Field F] [CommRing B] [Algebra F B]
    [FiniteDimensional F B] (r : B →+* F) (σ : F →+* F)
    (hs : ∀ x, r (algebraMap F B x) = σ x)
    {I : Type} [Fintype I] [Nonempty I] (v : I → B)
    (hsize : Module.finrank F B ≤ Fintype.card I)
    (h : ∀ c : I → F, (∑ i, σ (c i) * r (v i)) = 0 → ∀ i, c i = 0) :
    IsDomain B := by
  classical
  have hc (c : I → F) (hz : r (∑ i, c i • v i) = 0) : ∀ i, c i = 0 := by
    apply h c
    simpa only [map_sum, Algebra.smul_def, map_mul, hs] using hz
  have hi : LinearIndependent F v := Fintype.linearIndependent_iff.mpr fun c he =>
    hc c (by rw [he, map_zero])
  have ht := hi.span_eq_top_of_card_eq_finrank (hi.fintype_card_le_finrank.antisymm hsize)
  let b := Module.Basis.mk hi ht.ge
  have hb (i : I) : b i = v i := Module.Basis.mk_apply _ _ i
  have hir : Function.Injective r := by
    intro x y he
    apply sub_eq_zero.mp
    have e : r (∑ i, b.repr (x-y) i • v i) = 0 := by
      simp_rw [← hb]
      rw [b.sum_repr, map_sub, he, sub_self]
    have hz := hc _ e
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.zero_apply]
    exact hz i
  exact hir.isDomain r

theorem main : H1 → H2 → type_of% @OMA.S_mo_364658.main := by
  intro h₁ h₂ p hp A hA hpr hsm hgi
  let closed := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
  have hc : IsClosedImmersion closed := by
    apply IsClosedImmersion.spec_of_surjective
    intro a
    change ∃ b : ℤ_[p], PadicInt.toZMod b = (a : ZMod p)
    exact ⟨(a.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  obtain ⟨X, f, hN, hP, hFl, ⟨n, e, he, h⟩, a, s, ha, hs, hz, U, hU, ho⟩ :=
    h₁ p A hpr hsm hgi
  have hw : (closed ≫ s) ≫ f = (𝟙 _) ≫ closed := by rw [Category.assoc, hs, Category.comp_id,
    Category.id_comp]
  let t := pullback.lift (closed ≫ s) (𝟙 _) hw
  have ht : t ≫ pullback.fst f closed = closed ≫ s := pullback.lift_fst _ _ _
  refine ⟨X, f, hN, hP, hFl, ?_, a, s, ha, hs, hz, t, ht, pullback.lift_snd _ _ _,
    U, ?_, hU⟩
  · refine ⟨?_⟩
    intro K hK x Y l q hY
    let R := MvPolynomial (Fin n) K
    let F := FractionRing R
    obtain ⟨B, hB, hBF, hfin, j, r, σ, hj, hd, hr, hσ, hx⟩ := h K x
    choose v hv using hx
    let w : (∀ i, Fin (e i)) → B := fun a => ∏ i, (v i) ^ (a i).val
    have hcard : Module.finrank F B ≤ Fintype.card (∀ i, Fin (e i)) := by
      simpa only [Fintype.card_pi, Fintype.card_fin] using hd
    have hne : Nonempty (∀ i, Fin (e i)) := ⟨fun i => ⟨0, he i⟩⟩
    have hb : IsDomain B := by
      apply detect_algebra r σ hr w hcard
      intro c hc
      apply h₂ n e he K σ hσ c
      simpa only [w, map_prod, map_pow, hv] using hc
    have hI := integral_of_sections _ j hj
    have hYne : Nonempty Y := Nonempty.map hY.isoPullback.inv inferInstance
    exact isIntegral_of_isOpenImmersion hY.isoPullback.hom
  · intro y
    obtain ⟨z, hzU, heq⟩ := ho y
    have eq : t y = z := by
      apply (pullback.fst f closed).isClosedEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ht, heq]
    exact eq.symm ▸ hzU

end OMA.R_mo_364658_R1

