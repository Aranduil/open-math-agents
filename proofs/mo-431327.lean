import OMAStatements.S_mo_431327
-- Earlier partial proof by: claude-opus-5-6
section
/-!
# An unramified Albanese morphism with singular image

Use the elliptic curve E with equation y² = x³ − x and quotient map
q = 5 + 1/(x+2). Take the reduced incidence surface in E⁴ × ℙ¹ whose
coordinates satisfy, in homogeneous form,

  q(P₀) = u,   q(P₁) = uz,
  q(P₂) = (u−1)z / ((u−2)(1+z²)),
  q(P₃) = (u−1)z / ((u−3)(1+2z²)).

The morphism to E⁴ forgets z. The equations are imposed by cross multiplication
even at their base points. The proof proceeds through these geometric facts.

* The branch intersections and base points give étale plane charts. Tangents
  inject under projection, and the first coordinate has a finite nonempty
  critical locus. Equality of translated tangent planes preserves criticality.
* The coordinate axes and the sign involutions put the full fiber over u = 1
  in one component. A disjoint clopen set would have finite image on E and
  would consist of critical points, which the plane charts exclude.
* Rigidity on products, the sections and the sign involutions give the
  unpointed Albanese property.
* Over the same point of E⁴, the lifts with z = 0 and z = ∞ give two tangent
  directions whose sum is incompatible with smoothness of the image.
-/

open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection

section
variable {X Y Z : Space}

abbrev center : Base := IsLocalRing.closedPoint ℂ

theorem closed_point (y : Point ⟶ Y) [LocallyOfFiniteType Y.hom] :
    IsClosed {y.left center} :=
  ((pointEquivClosedPoint Y.hom) ⟨y.left, y.w⟩).2

theorem point_eq [LocallyOfFiniteType X.hom] {x y : Point ⟶ X}
    (h : x.left center = y.left center) : x = y := by
  apply Over.OverMorphism.ext
  exact ext_of_apply_closedPoint_eq X.hom x.w y.w h

theorem proper_map (f : X ⟶ Y) [IsProper X.hom] [IsSeparated Y.hom] :
    IsProper f.left := by
  have : IsProper (f.left ≫ Y.hom) := by rw [f.w]; infer_instance
  exact .of_comp f.left Y.hom

theorem pointwise (f g : X ⟶ Y) [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (h : ∀ x : Point ⟶ X, x ≫ f = x ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [f.w]; infer_instance
  refine ext_of_apply_eq Y.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    (f.w.trans g.w.symm)
  intro x _ hx
  let p : Point ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
    (pointOfClosedPoint_comp X.hom x hx)
  have H : f.left (p.left center) = g.left (p.left center) :=
    congrArg (fun q : Point ⟶ Y ↦ q.left center) (h p)
  rwa [show p.left center = x from pointOfClosedPoint_apply _ _ _ _] at H

theorem image_of_const_fiber (p : X ⟶ Y) (g : X ⟶ Z)
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    (y : Point ⟶ Y) (z : Point ⟶ Z)
    (h : ∀ x : Point ⟶ X, x ≫ p = y → x ≫ g = z) :
    g.left '' (p.left ⁻¹' {y.left center}) ⊆ {z.left center} := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  rw [Set.image_subset_iff]
  have hp := (closed_point y).preimage p.left.continuous
  have hg := (closed_point z).preimage g.left.continuous
  refine (closure_inter_closedPoints hp).ge.trans (closure_minimal ?_ hg)
  rintro x ⟨hx,hxc⟩
  let a : Point ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hxc)
    (pointOfClosedPoint_comp X.hom x hxc)
  have ha : a.left center = x := pointOfClosedPoint_apply _ _ _ _
  have ha' : a ≫ p = y := by
    apply point_eq
    change p.left (a.left center) = _
    rw [ha]
    exact hx
  change g.left x = z.left center
  rw [← ha]
  exact congrArg (fun q : Point ⟶ Z ↦ q.left center) (h a ha')

end

-- The finiteness argument uses the proof of commutativity in Mathlib's
-- AlgebraicGeometry/Group/Abelian.lean, with an arbitrary map and section.
section

variable {S T : Scheme.{0}} (g : S ⟶ T) {R : Scheme.{0}} (r : T ⟶ R)
  [IsProper (g ≫ r)] [IsSeparated r] [LocallyOfFiniteType r]

theorem discrete_near (y : R) (h : (g '' ((g ≫ r) ⁻¹' {y})).Finite) :
    ∃ U : R.Opens, y ∈ U ∧ ∀ x x' : S, x ⤳ x' → (g ≫ r) x ∈ U →
      (g ≫ r) x = (g ≫ r) x' → g x = g x' := by
  have : IsProper g := .of_comp _ r
  obtain ⟨U, hy, hfin⟩ :=
    exists_finite_imageι_comp_morphismRestrict_of_finite_image_preimage g r y h
  refine ⟨U,hy,?_⟩
  intro x x' hs hx he
  let i := g.imageι ≫ r
  have hi (z : S) : i (g.toImage z) = (g ≫ r) z := by
    change (g.toImage ≫ g.imageι ≫ r) z = _
    rw [← Category.assoc, g.toImage_imageι]
  let W := i ⁻¹ᵁ U
  let t : (W : Scheme) := ⟨g.toImage x, by change i (g.toImage x) ∈ U; rw [hi]; exact hx⟩
  let t' : (W : Scheme) := ⟨g.toImage x', by change i (g.toImage x') ∈ U; rw [hi,← he]; exact hx⟩
  have ht : t ⤳ t' :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (hs.map g.toImage.continuous)
  have hti : (i ∣_ U) t = (i ∣_ U) t' := by
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,morphismRestrict_ι]
    change i (g.toImage x) = i (g.toImage x')
    rw [hi,hi,he]
  have heq := ((i ∣_ U).isDiscrete_preimage_singleton _).eq_of_specializes ht hti rfl
  have hval : g.toImage x = g.toImage x' := congrArg Subtype.val heq
  rw [← g.toImage_imageι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hval]

end

section
variable {X Y Z : Space}

theorem fiber_rigidity (p : X ⟶ Y) (s : Y ⟶ X) (ps : s ≫ p = 𝟙 Y)
    [IsIntegral X.left] [IsProper X.hom] [IsIntegral Y.left] [IsProper Y.hom]
    [IsProper Z.hom]
    (g : X ⟶ Z) (y : Point ⟶ Y) (z : Point ⟶ Z)
    (h : ∀ x : Point ⟶ X, x ≫ p = y → x ≫ g = z) :
    g = p ≫ s ≫ g := by
  let r := fst Y Z
  let f := lift p g
  have hr : IsProper r.left := by
    change IsProper (pullback.fst Y.hom Z.hom)
    infer_instance
  have hYZ : IsProper (Y ⊗ Z).hom := by
    change IsProper (pullback.fst Y.hom Z.hom ≫ Y.hom)
    infer_instance
  have hpf : f.left ≫ r.left = p.left := by
    rw [← Over.comp_left]
    simp [f, r]
  have hp := proper_map p
  have hf := proper_map f
  have hfr : IsProper (f.left ≫ r.left) := hpf.symm ▸ hp
  have hss : ∀ x : Y.left, p.left (s.left x) = x := fun x ↦
    congrArg (fun a : Y ⟶ Y ↦ a.left x) ps
  obtain ⟨U,hy,hU⟩ := discrete_near f.left r.left (y.left center) (by
    rw [hpf]
    apply (Set.finite_singleton ((lift y z).left center)).subset
    apply image_of_const_fiber p f y (lift y z)
    intro x hx
    simp [f, hx, h x hx])
  let η := genericPoint X.left
  have hη : p.left η ∈ U :=
    ((genericPoint_specializes (s.left (y.left center))).map p.left.continuous).mem_open
      U.isOpen (by rw [hss]; exact hy)
  have heq : f.left η = f.left (s.left (p.left η)) :=
    hU _ _ (genericPoint_specializes _) (by rw [hpf]; exact hη) (by rw [hpf,hss])
  have hs := proper_map (s ≫ f)
  have hη' : f.left η ∈ Set.range (s ≫ f).left := ⟨_,heq.symm⟩
  have hsub (x : X.left) : f.left x ∈ Set.range (s ≫ f).left :=
    ((genericPoint_specializes x).map f.left.continuous).mem_closed
      (s ≫ f).left.isClosedMap.isClosed_range hη'
  have hfg : f.left ≫ (snd Y Z).left = g.left := by
    rw [← Over.comp_left]
    simp [f]
  apply pointwise
  intro x
  apply point_eq
  obtain ⟨b,hb⟩ := hsub (x.left center)
  change f.left (s.left b) = f.left (x.left center) at hb
  have hb' : b = p.left (x.left center) := by
    have H := congrArg r.left hb
    change (f.left ≫ r.left) (s.left b) = (f.left ≫ r.left) (x.left center) at H
    rwa [hpf,hss] at H
  subst b
  change g.left (x.left center) = g.left (s.left (p.left (x.left center)))
  rw [← hfg]
  exact congrArg (snd Y Z).left hb.symm

end
end QuadraticProjection
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection

section
variable {Y E Z : Space}

theorem slice_constancy [IsIntegral Y.left] [IsProper Y.hom] [Smooth E.hom]
    [IsProper E.hom] [GeometricallyIntegral E.hom] [IsProper Z.hom]
    (f : Y ⊗ E ⟶ Z) (y : Point ⟶ Y) (z : Point ⟶ Z)
    (hy : ∀ e : Point ⟶ E, lift y e ≫ f = z) (x : Point ⟶ Y) (u v : Point ⟶ E) :
    lift x u ≫ f = lift x v ≫ f := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsIntegral (Y ⊗ E).left := inferInstanceAs <| IsIntegral (pullback Y.hom E.hom)
  have : IsProper (Y ⊗ E).hom := by
    change IsProper (pullback.fst Y.hom E.hom ≫ Y.hom)
    infer_instance
  let s := lift (𝟙 Y) (toUnit Y ≫ v)
  have hs : s ≫ fst Y E = 𝟙 Y := lift_fst _ _
  have hh : ∀ a : Point ⟶ Y ⊗ E, a ≫ fst Y E = y → a ≫ f = z := by
    intro a ha
    simpa only [← ha, lift_comp_fst_snd] using hy (a ≫ snd Y E)
  have H := fiber_rigidity _ s hs f y z hh
  rw [H, lift_fst_assoc, lift_fst_assoc]

end

section
variable {E B : CommGrp Space}

theorem map_product (hE : IsAbelianVariety E) (hg : GeometricallyIntegral E.X.hom)
    (hB : IsAbelianVariety B) (g : E.X ⟶ B.X) (x y : Point ⟶ E.X) :
    (x * y) ≫ g / y ≫ g = x ≫ g / (1 : Point ⟶ E.X) ≫ g := by
  obtain ⟨hI,hs,hp⟩ := hE
  have := hB.2.2
  let f : E.X ⊗ E.X ⟶ B.X := (MonObj.mul ≫ g) / (snd _ _ ≫ g)
  have h (u v : Point ⟶ E.X) : lift u v ≫ f = (u * v) ≫ g / v ≫ g := by
    simp only [f, GrpObj.comp_div, lift_snd_assoc, CategoryTheory.Hom.mul_def, Category.assoc]
  have hc : ∀ v : Point ⟶ E.X, lift 1 v ≫ f = 1 := by
    intro v
    rw [h, one_mul, div_eq_mul_inv, mul_inv_cancel]
  simpa only [h, mul_one] using slice_constancy f 1 1 hc x y 1

def HasHalves (E : CommGrp Space) : Prop :=
  ∀ x : Point ⟶ E.X, ∃ y : Point ⟶ E.X, y * y = x

theorem even_constant (hE : IsAbelianVariety E) (hg : GeometricallyIntegral E.X.hom)
    (hhalf : HasHalves E) (hB : IsAbelianVariety B) (g : E.X ⟶ B.X)
    (heven : ∀ x : Point ⟶ E.X, x⁻¹ ≫ g = x ≫ g) (x : Point ⟶ E.X) :
    x ≫ g = (1 : Point ⟶ E.X) ≫ g := by
  obtain ⟨y,rfl⟩ := hhalf x
  have h₁ := map_product hE hg hB g y y
  have h₂ := map_product hE hg hB g y y⁻¹
  rw [mul_inv_cancel, heven] at h₂
  have H := h₁.trans h₂.symm
  rw [div_eq_mul_inv, div_eq_mul_inv] at H
  exact mul_right_cancel H

end
end QuadraticProjection
end
end

section

-- The two affine charts, properness and chord law below are adapted from the
-- cubic in mo-352457. The twist and reduction arguments are omitted.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
namespace QuadraticProjection.Elliptic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d7419e8f263df4721cbafe1236bd78c6e4327af/proofs/mo-352457.lean#L14-L404 (via LTS Wiki)
open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

private abbrev ChartIndex := ULift.{u} Bool

private abbrev leftChart : ChartIndex.{u} := ⟨false⟩
private abbrev rightChart : ChartIndex.{u} := ⟨true⟩

section
variable {U : ChartIndex.{u} → Scheme.{u}} {V : Scheme.{u}} (v : ∀ i, V ⟶ U i)

private abbrev twoOverlap (U : ChartIndex.{u} → Scheme.{u}) (V : Scheme.{u}) :
    ChartIndex.{u} → ChartIndex.{u} → Scheme.{u}
  | ⟨false⟩, ⟨false⟩ => U leftChart
  | ⟨true⟩, ⟨true⟩ => U rightChart
  | ⟨false⟩, ⟨true⟩ => V
  | ⟨true⟩, ⟨false⟩ => V

private abbrev twoF : (i j : ChartIndex.{u}) → twoOverlap U V i j ⟶ U i
  | ⟨false⟩, ⟨false⟩ => 𝟙 _
  | ⟨true⟩, ⟨true⟩ => 𝟙 _
  | ⟨false⟩, ⟨true⟩ => v leftChart
  | ⟨true⟩, ⟨false⟩ => v rightChart

private abbrev twoT : (i j : ChartIndex.{u}) → twoOverlap U V i j ⟶ twoOverlap U V j i
  | ⟨false⟩, ⟨false⟩ => 𝟙 _
  | ⟨true⟩, ⟨true⟩ => 𝟙 _
  | ⟨false⟩, ⟨true⟩ => 𝟙 _
  | ⟨true⟩, ⟨false⟩ => 𝟙 _

variable [∀ i, IsOpenImmersion (v i)]

private instance twoF_open (i j : ChartIndex.{u}) : IsOpenImmersion (twoF v i j) := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
  · exact IsOpenImmersion.of_isIso _
  · exact ‹∀ i, IsOpenImmersion (v i)› leftChart
  · exact ‹∀ i, IsOpenImmersion (v i)› rightChart
  · exact IsOpenImmersion.of_isIso _

private def twoT' : (i j k : ChartIndex.{u}) →
    pullback (twoF v i j) (twoF v i k) ⟶ pullback (twoF v j k) (twoF v j i)
  | ⟨false⟩, ⟨false⟩, ⟨false⟩ => (pullbackSymmetry _ _).hom
  | ⟨false⟩, ⟨false⟩, ⟨true⟩ => (pullbackSymmetry _ _).hom
  | ⟨false⟩, ⟨true⟩, ⟨false⟩ => pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  | ⟨false⟩, ⟨true⟩, ⟨true⟩ =>
    pullback.lift (pullback.fst _ _ ≫ v rightChart) (pullback.fst _ _) (Category.comp_id _)
  | ⟨true⟩, ⟨false⟩, ⟨false⟩ =>
    pullback.lift (pullback.fst _ _ ≫ v leftChart) (pullback.fst _ _) (Category.comp_id _)
  | ⟨true⟩, ⟨false⟩, ⟨true⟩ => pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  | ⟨true⟩, ⟨true⟩, ⟨false⟩ => (pullbackSymmetry _ _).hom
  | ⟨true⟩, ⟨true⟩, ⟨true⟩ => (pullbackSymmetry _ _).hom

private def twoGlue : Scheme.GlueData where
  toGlueData :=
    { J := ChartIndex.{u}
      U := U
      V := fun ij => twoOverlap U V ij.1 ij.2
      f := twoF v
      f_id := fun i => by obtain ⟨_ | _⟩ := i <;> infer_instance
      t := twoT
      t_id := fun i => by obtain ⟨_ | _⟩ := i <;> rfl
      t' := twoT' v
      t_fac := fun i j k => by
        obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;> obtain ⟨_ | _⟩ := k <;>
          simp [twoT', twoF, twoT, twoOverlap, leftChart, rightChart,
            pullback.lift_snd, fst_eq_snd_of_mono_eq]
      cocycle := fun i j k => by
        obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;> obtain ⟨_ | _⟩ := k <;>
          apply pullback.hom_ext <;>
          simp [twoT', twoF, twoOverlap, leftChart, rightChart, Category.assoc,
            pullback.lift_snd, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_fst_assoc,
            pullback.condition, fst_eq_snd_of_mono_eq] }
  f_open := twoF_open v

private abbrev twoGlued := (twoGlue v).glued
private abbrev twoι (i : ChartIndex.{u}) : U i ⟶ twoGlued v := (twoGlue v).ι i

private lemma two_isPullback : IsPullback (v leftChart) (v rightChart) (twoι v leftChart) (twoι v rightChart) := by
  have h : IsPullback ((twoGlue v).f leftChart rightChart)
      ((twoGlue v).t leftChart rightChart ≫ (twoGlue v).f rightChart leftChart)
      (twoι v leftChart) (twoι v rightChart) :=
    ⟨⟨(twoGlue v).glue_condition leftChart rightChart |>.symm⟩,
      ⟨(twoGlue v).vPullbackConeIsLimit leftChart rightChart⟩⟩
  change IsPullback (v leftChart) (𝟙 V ≫ v rightChart) _ _ at h
  simpa only [Category.id_comp] using h

private lemma twoCondition : v leftChart ≫ twoι v leftChart = v rightChart ≫ twoι v rightChart :=
  (two_isPullback v).w

variable {Y : Scheme.{u}} (g : ∀ i, U i ⟶ Y)
  (hg : v leftChart ≫ g leftChart = v rightChart ≫ g rightChart)

include hg in
private lemma twoDescRefl (i j : ChartIndex.{u}) :
    (twoGlue v).f i j ≫ g i = (twoGlue v).t i j ≫ (twoGlue v).f j i ≫ g j := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;>
    change _ = 𝟙 _ ≫ _
  · rw [Category.id_comp]
  · change v leftChart ≫ g leftChart = 𝟙 V ≫ v rightChart ≫ g rightChart
    simpa only [Category.id_comp] using hg
  · change v rightChart ≫ g rightChart = 𝟙 V ≫ v leftChart ≫ g leftChart
    simpa only [Category.id_comp] using hg.symm
  · rw [Category.id_comp]

private def twoDesc : twoGlued v ⟶ Y :=
  Multicoequalizer.desc (twoGlue v).toGlueData.diagram _ g fun ij =>
    twoDescRefl v g hg ij.1 ij.2

private lemma twoι_desc (i : ChartIndex.{u}) : twoι v i ≫ twoDesc v g hg = g i :=
  Multicoequalizer.π_desc (twoGlue v).toGlueData.diagram _ _ _ i

private lemma two_hom_ext {g₁ g₂ : twoGlued v ⟶ Y}
    (h : ∀ i, twoι v i ≫ g₁ = twoι v i ≫ g₂) : g₁ = g₂ :=
  Multicoequalizer.hom_ext (twoGlue v).toGlueData.diagram g₁ g₂ h

private lemma twoGlued_cover (x : twoGlued v) :
    x ∈ Set.range (twoι v leftChart) ∨ x ∈ Set.range (twoι v rightChart) := by
  obtain ⟨i, y, hy⟩ := (twoGlue v).ι_jointly_surjective x
  obtain ⟨_ | _⟩ := i
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩
end
section
variable {F : Type u} [CommRing F] (d : Bool) (τ : F)

private abbrev curveScale (d : Bool) (τ : F) := if d then τ else 1

private abbrev curveRhs (d : Bool) {B : Type u} [CommRing B] (T z : B) :=
  if d then z ^ 4 - T ^ 2 else z ^ 3 - T * z

open MvPolynomial in
private def quarticRelation (s : F) : MvPolynomial (Fin 2) F :=
  C (curveScale d τ) * X 1 ^ 2 - C s * curveRhs d (C τ) (X 0)

private abbrev quarticChart (s : F) : Type u :=
  MvPolynomial (Fin 2) F ⧸ Ideal.span {quarticRelation d τ s}

private abbrev quarticVar (s : F) (i : Fin 2) : quarticChart d τ s :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

private lemma quarticEquation (s : F) :
    algebraMap F (quarticChart d τ s) (curveScale d τ) * quarticVar d τ s 1 ^ 2 =
      algebraMap F (quarticChart d τ s) s * curveRhs d (algebraMap F (quarticChart d τ s) τ) (quarticVar d τ s 0) := by
  have h : Ideal.Quotient.mk (Ideal.span {quarticRelation d τ s}) (quarticRelation d τ s) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have he : Ideal.Quotient.mk (Ideal.span {quarticRelation d τ s})
      (MvPolynomial.C (curveScale d τ) * MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C s * curveRhs d (MvPolynomial.C τ) (MvPolynomial.X 0)) = 0 := h
  have hc (c : F) : Ideal.Quotient.mk (Ideal.span {quarticRelation d τ s}) (MvPolynomial.C c) =
      algebraMap F (quarticChart d τ s) c := rfl
  cases d <;> simpa only [curveRhs, Bool.false_eq_true, if_false, if_true, map_sub, map_mul,
    map_pow, hc, quarticVar, sub_eq_zero] using he

section
variable {B : Type u} [CommRing B] [Algebra F B]

private def quarticHom (s : F) (z q : B)
    (h : algebraMap F B (curveScale d τ) * q ^ 2 =
      algebraMap F B s * curveRhs d (algebraMap F B τ) z) : quarticChart d τ s →ₐ[F] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![z, q]) (by
    have he : MvPolynomial.aeval ![z, q] (quarticRelation d τ s) = 0 := by
      cases d <;> simpa [quarticRelation, curveRhs, sub_eq_zero] using h
    intro a ha
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [map_mul, he, zero_mul])

@[simp] private lemma quarticHom_var_zero (s : F) (z q : B) (h) :
    quarticHom d τ s z q h (quarticVar d τ s 0) = z := by
  change MvPolynomial.aeval ![z,q] (MvPolynomial.X 0) = z
  simp

@[simp] private lemma quarticHom_var_one (s : F) (z q : B) (h) :
    quarticHom d τ s z q h (quarticVar d τ s 1) = q := by
  change MvPolynomial.aeval ![z,q] (MvPolynomial.X 1) = q
  simp

private lemma quarticHom_ext (s : F) (a b : quarticChart d τ s →ₐ[F] B)
    (h0 : a (quarticVar d τ s 0) = b (quarticVar d τ s 0)) (h1 : a (quarticVar d τ s 1) = b (quarticVar d τ s 1)) :
    a = b := by
  have h : a.comp (Ideal.Quotient.mkₐ _ _) = b.comp (Ideal.Quotient.mkₐ _ _) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective F (Ideal.span {quarticRelation d τ s}) x
  exact DFunLike.congr_fun h y
end

end

section
variable {F : Type u} [Field F] (d : Bool) (τ : F) (ht : τ ≠ 0)

private abbrev quarticAway (s : F) := Localization.Away (quarticVar d τ s 0)

private abbrev awayMap (s : F) : quarticChart d τ s →+* quarticAway d τ s :=
  algebraMap (quarticChart d τ s) (Localization.Away (quarticVar d τ s 0))

private abbrev awayVar (s : F) (i : Fin 2) : quarticAway d τ s :=
  awayMap d τ s (quarticVar d τ s i)

private abbrev awayInv (s : F) : quarticAway d τ s :=
  IsLocalization.Away.invSelf (S := quarticAway d τ s) (quarticVar d τ s 0)

private lemma away_mul_inv (s : F) : awayVar d τ s 0 * awayInv d τ s = 1 :=
  IsLocalization.Away.mul_invSelf (S := quarticAway d τ s) (quarticVar d τ s 0)

private lemma away_inv_isUnit (s : F) : IsUnit (awayInv d τ s) :=
  IsUnit.of_mul_eq_one_right (awayVar d τ s 0) (away_mul_inv d τ s)

private def quarticToAway (s : F) : quarticChart d τ (-s) →ₐ[F] quarticAway d τ s :=
  quarticHom d τ (-s) (algebraMap F _ τ * awayInv d τ s)
    (algebraMap F _ τ * awayVar d τ s 1 * (awayInv d τ s)^2) (by
      let T := algebraMap F (quarticAway d τ s) τ
      let A := algebraMap F (quarticAway d τ s) (curveScale d τ)
      let S := algebraMap F (quarticAway d τ s) s
      let Z := awayVar d τ s 0
      let Q := awayVar d τ s 1
      let J := awayInv d τ s
      have hp : A * Q ^ 2 = S * curveRhs d T Z := by
        have he := congrArg (awayMap d τ s) (quarticEquation d τ s)
        cases d <;> simpa only [curveRhs, Bool.false_eq_true, if_false, if_true, map_sub, map_mul,
          map_pow, ← IsScalarTower.algebraMap_apply] using he
      have hp' : Z^4 * J^4 = 1 := by
        rw [← mul_pow, away_mul_inv d τ s, one_pow]
      rw [map_neg]
      change A * (T * Q * J ^ 2) ^ 2 = -S * curveRhs d T (T * J)
      cases d
      · change A * Q ^ 2 = S * (Z ^ 3 - T * Z) at hp
        change A * (T * Q * J ^ 2) ^ 2 = -S * ((T * J) ^ 3 - T * (T * J))
        have h1 : Z * J = 1 := away_mul_inv false τ s
        have h3 : Z ^ 3 * J ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
        linear_combination T^2 * J^4 * hp + S * T^2 * J * h3 - S * T^3 * J^3 * h1
      · change A * Q ^ 2 = S * (Z ^ 4 - T ^ 2) at hp
        change A * (T * Q * J ^ 2) ^ 2 = -S * ((T * J) ^ 4 - T ^ 2)
        linear_combination T^2 * J^4 * hp + S * T^2 * hp')

include ht in
private lemma quarticToAway_unit (s : F) : IsUnit (quarticToAway d τ s (quarticVar d τ (-s) 0)) := by
  rw [quarticToAway, quarticHom_var_zero]
  exact (IsUnit.map _ (isUnit_iff_ne_zero.mpr ht)).mul (away_inv_isUnit d τ s)

private def quarticTransition (s : F) : quarticAway d τ (-s) →ₐ[F] quarticAway d τ s :=
  IsLocalization.Away.liftAlgHom (S := quarticAway d τ (-s)) (f := quarticToAway d τ s)
    (quarticVar d τ (-s) 0) (quarticToAway_unit d τ ht s)

private lemma quarticTransition_var (s : F) (i : Fin 2) :
    quarticTransition d τ ht s (awayVar d τ (-s) i) = quarticToAway d τ s (quarticVar d τ (-s) i) := by
  exact IsLocalization.Away.lift_eq (S := quarticAway d τ (-s)) (quarticVar d τ (-s) 0)
    (quarticToAway_unit d τ ht s) (quarticVar d τ (-s) i)

private lemma quarticTransition_zero (s : F) :
    quarticTransition d τ ht s (awayVar d τ (-s) 0) = algebraMap F _ τ * awayInv d τ s := by
  rw [quarticTransition_var, quarticToAway, quarticHom_var_zero]

private lemma quarticTransition_one (s : F) :
    quarticTransition d τ ht s (awayVar d τ (-s) 1) = algebraMap F _ τ * awayVar d τ s 1 * (awayInv d τ s)^2 := by
  rw [quarticTransition_var, quarticToAway, quarticHom_var_one]

private lemma quarticTransition_inv (s : F) :
    quarticTransition d τ ht s (awayInv d τ (-s)) = algebraMap F _ τ⁻¹ * awayVar d τ s 0 := by
  have he := congrArg (quarticTransition d τ ht s) (away_mul_inv d τ (-s))
  rw [map_mul, map_one, quarticTransition_zero] at he
  have hu : IsUnit (algebraMap F (quarticAway d τ s) τ * awayInv d τ s) :=
    (IsUnit.map _ (isUnit_iff_ne_zero.mpr ht)).mul (away_inv_isUnit d τ s)
  apply hu.mul_left_cancel
  rw [he]
  have ht : algebraMap F (quarticAway d τ s) τ * algebraMap F (quarticAway d τ s) τ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  linear_combination -(algebraMap F (quarticAway d τ s) τ * algebraMap F (quarticAway d τ s) τ⁻¹) *
    away_mul_inv d τ s - ht

private def quarticBack (s s' : F) (h : s' = -s) : quarticAway d τ s' →ₐ[F] quarticAway d τ s := by
  subst s'
  exact quarticTransition d τ ht s

private lemma quarticBack_zero (s s' : F) (h : s' = -s) :
    quarticBack d τ ht s s' h (awayVar d τ s' 0) = algebraMap F _ τ * awayInv d τ s := by
  subst s'
  exact quarticTransition_zero d τ ht s

private lemma quarticBack_one (s s' : F) (h : s' = -s) :
    quarticBack d τ ht s s' h (awayVar d τ s' 1) = algebraMap F _ τ * awayVar d τ s 1 * awayInv d τ s ^ 2 := by
  subst s'
  exact quarticTransition_one d τ ht s

private lemma quarticBack_inv (s s' : F) (h : s' = -s) :
    quarticBack d τ ht s s' h (awayInv d τ s') = algebraMap F _ τ⁻¹ * awayVar d τ s 0 := by
  subst s'
  exact quarticTransition_inv d τ ht s

private lemma quarticBack_comp (s s' : F) (h : s' = -s) (h' : s = -s') :
    (quarticBack d τ ht s s' h).comp (quarticBack d τ ht s' s h') = AlgHom.id F (quarticAway d τ s) := by
  let T := algebraMap F (quarticAway d τ s) τ
  let U := algebraMap F (quarticAway d τ s) τ⁻¹
  have htu : T * U = 1 := by
    change algebraMap F (quarticAway d τ s) τ * algebraMap F (quarticAway d τ s) τ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  apply IsLocalization.algHom_ext (Submonoid.powers (quarticVar d τ s 0))
  apply quarticHom_ext d τ
  · change quarticBack d τ ht s s' h (quarticBack d τ ht s' s h' (awayVar d τ s 0)) = awayVar d τ s 0
    rw [quarticBack_zero d τ ht _ _ h', map_mul, AlgHom.commutes, quarticBack_inv]
    change T * (U * awayVar d τ s 0) = awayVar d τ s 0
    rw [← mul_assoc, htu, one_mul]
  · change quarticBack d τ ht s s' h (quarticBack d τ ht s' s h' (awayVar d τ s 1)) = awayVar d τ s 1
    rw [quarticBack_one d τ ht _ _ h', map_mul, map_mul, map_pow, AlgHom.commutes,
      quarticBack_one d τ ht, quarticBack_inv]
    change T * (T * awayVar d τ s 1 * awayInv d τ s ^ 2) * (U * awayVar d τ s 0)^2 = awayVar d τ s 1
    have hh : awayInv d τ s * awayVar d τ s 0 = 1 := by rw [mul_comm, away_mul_inv]
    calc
      _ = (T * U)^2 * (awayInv d τ s * awayVar d τ s 0)^2 * awayVar d τ s 1 := by ring
      _ = _ := by rw [htu, hh, one_pow, one_mul, one_mul]

private def quarticAwayEquiv (s s' : F) (h : s' = -s) : quarticAway d τ s' ≃ₐ[F] quarticAway d τ s :=
  AlgEquiv.ofAlgHom (quarticBack d τ ht s s' h) (quarticBack d τ ht s' s (by rw [h, neg_neg]))
    (quarticBack_comp d τ ht s s' h _) (quarticBack_comp d τ ht s' s _ h)

end

section
variable {F : Type u} [Field F] (d : Bool) (τ : F) (ht : τ ≠ 0)

private abbrev quarticSign (i : ChartIndex.{u}) : F := if i.down then -1 else 1

private abbrev quarticPatch (i : ChartIndex.{u}) : Scheme.{u} :=
  Spec (CommRingCat.of (quarticChart d τ (quarticSign i)))

private abbrev quarticOverlap : Scheme.{u} := Spec (CommRingCat.of (quarticAway d τ 1))

private def quarticInclusion : ∀ i, quarticOverlap d τ ⟶ quarticPatch d τ i
  | ⟨false⟩ => Spec.map (CommRingCat.ofHom (awayMap d τ 1))
  | ⟨true⟩ => Spec.map (CommRingCat.ofHom
      ((quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))

private instance quarticInclusion_open (i) : IsOpenImmersion (quarticInclusion d τ ht i) := by
  obtain ⟨_ | _⟩ := i
  · exact Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (quarticChart d τ 1))
      (quarticVar d τ 1 0)
  · let e := (quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toCommRingCatIso
    change IsOpenImmersion (Spec.map e.hom ≫ Spec.map (CommRingCat.ofHom (awayMap d τ (-1))))
    haveI : IsOpenImmersion (Spec.map e.hom) := IsOpenImmersion.of_isIso _
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))) :=
      Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (quarticChart d τ (-1)))
        (quarticVar d τ (-1) 0)
    exact IsOpenImmersion.comp _ _

private abbrev quarticStruct (i : ChartIndex.{u}) :
    quarticPatch d τ i ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F (quarticChart d τ (quarticSign i))))

include ht in
private lemma quartic_agree :
    quarticInclusion d τ ht leftChart ≫ quarticStruct d τ leftChart =
      quarticInclusion d τ ht rightChart ≫ quarticStruct d τ rightChart := by
  change Spec.map (CommRingCat.ofHom (awayMap d τ 1)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (quarticChart d τ 1))) =
    (Spec.map (CommRingCat.ofHom (quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (quarticChart d τ (-1))))
  rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change awayMap d τ 1 (algebraMap F (quarticChart d τ 1) c) =
    quarticAwayEquiv d τ ht 1 (-1) rfl (awayMap d τ (-1) (algebraMap F (quarticChart d τ (-1)) c))
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]

private def quarticCurve : Over (Spec (CommRingCat.of F)) :=
  Over.mk (twoDesc (quarticInclusion d τ ht) (quarticStruct d τ) (quartic_agree d τ ht))

private abbrev quarticι (i : ChartIndex.{u}) : quarticPatch d τ i ⟶ (quarticCurve d τ ht).left :=
  twoι (quarticInclusion d τ ht) i

private instance quarticι_open (i) : IsOpenImmersion (quarticι d τ ht i) :=
  (twoGlue (quarticInclusion d τ ht)).ι_isOpenImmersion i

private lemma quarticι_fac (i) : quarticι d τ ht i ≫ (quarticCurve d τ ht).hom = quarticStruct d τ i :=
  twoι_desc (quarticInclusion d τ ht) (quarticStruct d τ) (quartic_agree d τ ht) i

private lemma quartic_cover (x : (quarticCurve d τ ht).left) :
    x ∈ Set.range (quarticι d τ ht leftChart) ∨ x ∈ Set.range (quarticι d τ ht rightChart) :=
  twoGlued_cover (quarticInclusion d τ ht) x

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d7419e8f263df4721cbafe1236bd78c6e4327af/proofs/mo-352457.lean#L666-L706 (via LTS Wiki)
section
variable {U : ChartIndex.{u} → Scheme.{u}} {V : Scheme.{u}}
    (v : ∀ i, V ⟶ U i) [∀ i, IsOpenImmersion (v i)]

private lemma two_cross (i j : ChartIndex.{u}) (hne : i ≠ j) (x : U j) :
    twoι v j x ∈ Set.range (twoι v i) ↔ x ∈ Set.range (v j) := by
  have hpb : IsPullback (v i) (v j) (twoι v i) (twoι v j) := by
    obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
    · exact (hne rfl).elim
    · exact two_isPullback v
    · exact (two_isPullback v).flip
    · exact (hne rfl).elim
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨p, _, hp⟩ := Scheme.exists_preimage_of_isPullback hpb y x hy
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨v i p, by simpa only [Scheme.Hom.comp_apply] using congrArg (fun f => f p) hpb.w⟩

end

section
variable {F : Type u} [Field F] (d : Bool) (τ : F) (ht : τ ≠ 0)

private lemma quarticInclusion_range (i : ChartIndex.{u}) :
    Set.range (quarticInclusion d τ ht i) =
      (PrimeSpectrum.basicOpen (quarticVar d τ (quarticSign i) 0)).1 := by
  obtain ⟨_ | _⟩ := i
  · exact congrArg (fun U : (quarticPatch d τ leftChart).Opens => U.carrier)
      (Scheme.Hom.opensRange_localizationAway (R := .of (quarticChart d τ 1))
        (quarticVar d τ 1 0))
  · let e := (quarticAwayEquiv d τ ht 1 (-1) rfl).toRingEquiv.toCommRingCatIso
    let l := Spec.map (CommRingCat.ofHom (awayMap d τ (-1)))
    change Set.range (Spec.map e.hom ≫ l) = _
    have hs : Function.Surjective (Spec.map e.hom) := (Spec.map e.hom).homeomorph.surjective
    rw [show (⇑(Spec.map e.hom ≫ l)) = l ∘ Spec.map e.hom from rfl, hs.range_comp]
    exact congrArg (fun U : (quarticPatch d τ rightChart).Opens => U.carrier)
      (Scheme.Hom.opensRange_localizationAway (R := .of (quarticChart d τ (-1)))
        (quarticVar d τ (-1) 0))

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d7419e8f263df4721cbafe1236bd78c6e4327af/proofs/mo-352457.lean#L1034-L1056 (via LTS Wiki)
open Polynomial

private lemma quadratic_irreducible_of_squarefree {F : Type u} [Field F]
    (p : F[X]) (hp : Squarefree p) (hn : ¬ IsUnit p) :
    Irreducible (X ^ 2 - C p : Polynomial (F[X])) := by
  let E := FractionRing (F[X])
  apply ((monic_X_pow_sub_C p (n := 2) (by decide)).irreducible_iff_irreducible_map_fraction_map
    (K := E)).mpr
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]
    decide
  · intro x hx
    change eval x _ = 0 at hx
    have hsq : x ^ 2 = algebraMap F[X] E p := by
      simpa only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hx
    obtain ⟨y, hy⟩ :=
      IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
        (R := F[X]) (K := E) (n := 2) (by decide) (hsq ▸ isIntegral_algebraMap)
    have he : y ^ 2 = p := IsFractionRing.injective F[X] E (by rw [map_pow, hy, hsq])
    have hyu : IsUnit y := hp y ⟨1, by rw [mul_one, ← pow_two, he]⟩
    exact hn (he ▸ hyu.pow 2)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d7419e8f263df4721cbafe1236bd78c6e4327af/proofs/mo-352457.lean#L1197-L1273 (via LTS Wiki)
section
open Algebra.TensorProduct
open scoped TensorProduct
variable {F L : Type u} [CommRing F] [CommRing L] [Algebra F L] (d : Bool) (τ s : F)

private lemma algebraMap_curveScale :
    algebraMap F L (curveScale d τ) = curveScale d (algebraMap F L τ) := by
  cases d <;> simp [curveScale]

private lemma map_curveRhs {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (T z : A) :
    f (curveRhs d T z) = curveRhs d (f T) (f z) := by
  cases d <;> simp [curveRhs]

private abbrev baseChart := quarticChart d (algebraMap F L τ) (algebraMap F L s)

private def quarticChartBaseMap :
    quarticChart d τ s →ₐ[F] baseChart (L := L) d τ s :=
  quarticHom d τ s (quarticVar d (algebraMap F L τ) (algebraMap F L s) 0)
    (quarticVar d (algebraMap F L τ) (algebraMap F L s) 1) (by
      simp only [IsScalarTower.algebraMap_apply F L (baseChart (L := L) d τ s),
        algebraMap_curveScale (F := F) (L := L)]
      exact quarticEquation d (algebraMap F L τ) (algebraMap F L s))

private def quarticChartTensorMap :
    baseChart (L := L) d τ s →ₐ[L] L ⊗[F] quarticChart d τ s :=
  quarticHom d (algebraMap F L τ) (algebraMap F L s)
    (B := L ⊗[F] quarticChart d τ s)
    (includeRight (R := F) (A := L) (quarticVar d τ s 0))
    (includeRight (R := F) (A := L) (quarticVar d τ s 1)) (by
      rw [← algebraMap_curveScale (F := F) (L := L)]
      simp only [← IsScalarTower.algebraMap_apply F L (L ⊗[F] quarticChart d τ s)]
      let r : quarticChart d τ s →ₐ[F] L ⊗[F] quarticChart d τ s := includeRight
      have hr (T z : quarticChart d τ s) :
          r (curveRhs d T z) = curveRhs d (r T) (r z) :=
        map_curveRhs d (A := quarticChart d τ s) (B := L ⊗[F] quarticChart d τ s) r.toRingHom T z
      have he := congrArg r (quarticEquation d τ s)
      change r (_ * _) = r (_ * _) at he
      have hp : r (quarticVar d τ s 1 ^ 2) = r (quarticVar d τ s 1) ^ 2 :=
        r.toRingHom.map_pow _ _
      rw [map_mul, hp, map_mul, hr, AlgHom.commutes, AlgHom.commutes,
        AlgHom.commutes] at he
      exact he)

private def quarticChartTensorEquiv :
    (L ⊗[F] quarticChart d τ s) ≃ₐ[L] baseChart (L := L) d τ s := by
  let l := quarticChartBaseMap (L := L) d τ s
  let f := AlgHom.liftEquiv F L (quarticChart d τ s) (baseChart (L := L) d τ s) l
  let g := quarticChartTensorMap (L := L) d τ s
  have h (a : quarticChart d τ s) : f (includeRight a) = l a := by
    simp [f]
  have h₀ : l (quarticVar d τ s 0) =
      quarticVar d (algebraMap F L τ) (algebraMap F L s) 0 := quarticHom_var_zero d τ s _ _ _
  have h₁ : l (quarticVar d τ s 1) =
      quarticVar d (algebraMap F L τ) (algebraMap F L s) 1 := quarticHom_var_one d τ s _ _ _
  have g₀ : g (quarticVar d (algebraMap F L τ) (algebraMap F L s) 0) =
      includeRight (R := F) (A := L) (quarticVar d τ s 0) := by
    exact quarticHom_var_zero d (algebraMap F L τ) (algebraMap F L s) _ _ _
  have g₁ : g (quarticVar d (algebraMap F L τ) (algebraMap F L s) 1) =
      includeRight (R := F) (A := L) (quarticVar d τ s 1) := by
    exact quarticHom_var_one d (algebraMap F L τ) (algebraMap F L s) _ _ _
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply quarticHom_ext d (algebraMap F L τ)
    · change f (g _) = _
      rw [g₀, h, h₀]
      rfl
    · change f (g _) = _
      rw [g₁, h, h₁]
      rfl
  · apply Algebra.TensorProduct.ext_ring
    apply quarticHom_ext (B := L ⊗[F] quarticChart d τ s) d τ s
    · change g (f (includeRight (quarticVar d τ s 0))) = includeRight (quarticVar d τ s 0)
      rw [h, h₀, g₀]
    · change g (f (includeRight (quarticVar d τ s 1))) = includeRight (quarticVar d τ s 1)
      rw [h, h₁, g₁]

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d7419e8f263df4721cbafe1236bd78c6e4327af/proofs/mo-352457.lean#L1358-L1446 (via LTS Wiki)
private lemma cubicCorrection {C : Type u} [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)
    (s T U x y : C) (hT : 2*T = 1) (hU : U*s = T)
    (he : y^2 - s*(x^3-x) ∈ I) :
    ∃ x' y', y'^2 = s*(x'^3-x') ∧ x'-x ∈ I ∧ y'-y ∈ I := by
  let e := y^2 - s*(x^3-x)
  have hee : e*e = 0 := by
    change e ∈ I at he
    have h := Ideal.mul_mem_mul he he
    rw [← pow_two, hI, Ideal.mem_bot] at h
    exact h
  let dx := U*(2-3*x^2)
  let dy := -(9*T*U*x*y)
  refine ⟨x-dx*e, y-dy*e, ?_, ?_, ?_⟩
  · have heq : e = y^2 - s*(x^3-x) := rfl
    have hbez : (s*(1-3*x^2)*dx+2*y*dy)*e=e := by
      dsimp only [dx,dy]
      linear_combination
        2*e*hU + (1-9*U*x*y^2)*e*hT + (-9*U*x)*hee + 9*U*x*e*heq
    linear_combination -hbez - heq + (dy^2 - 3*s*x*dx^2+s*dx^3*e)*hee
  · convert I.neg_mem (I.mul_mem_left dx he) using 1 <;> ring
  · convert I.neg_mem (I.mul_mem_left dy he) using 1 <;> ring

section
variable {F : Type u} [Field F] [CharZero F]

private lemma cubicChart_smooth (s : F) (hs : s ≠ 0) :
    Algebra.Smooth F (quarticChart false (1 : F) s) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro C _ _ I hI g
  let j := Ideal.Quotient.mkₐ F I
  let X := quarticVar false (1 : F) s 0
  let Y := quarticVar false (1 : F) s 1
  let S := algebraMap F C s
  let T := algebraMap F C ((2 : F)⁻¹)
  let U := algebraMap F C ((2 : F)⁻¹*s⁻¹)
  have hT : 2*T = 1 := by
    rw [show (2 : C) = algebraMap F C 2 from (map_ofNat (algebraMap F C) 2).symm]
    change algebraMap F C 2 * algebraMap F C (2 : F)⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hU : U*S=T := by
    change algebraMap F C _ * algebraMap F C _ = _
    rw [← map_mul, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (g X)
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (g Y)
  have hXY : (g Y)^2 = algebraMap F _ s * ((g X)^3 - g X) := by
    have h := quarticEquation false (1 : F) s
    simp only [curveScale, curveRhs, if_false, Bool.false_eq_true, map_one, one_mul] at h
    change Y^2 = _ * (X^3-X) at h
    simpa only [map_mul, map_pow, map_sub, AlgHom.commutes] using congrArg g h
  have he : y^2 - S*(x^3-x) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change j (y^2 - S*(x^3-x)) = 0
    rw [map_sub, map_mul, map_pow, map_sub, map_pow, show j y = g Y from hy,
      show j x = g X from hx, AlgHom.commutes, sub_eq_zero]
    exact hXY
  obtain ⟨x',y',h',hx',hy'⟩ := cubicCorrection I hI S T U x y hT hU he
  have h'' : algebraMap F C (curveScale false (1 : F)) * y'^2 =
      algebraMap F C s * curveRhs false (algebraMap F C (1 : F)) x' := by
    simpa [curveScale,curveRhs] using h'
  refine ⟨quarticHom false (1 : F) s x' y' h'', ?_⟩
  apply quarticHom_ext false (1 : F)
  · change j (quarticHom false (1 : F) s x' y' h'' X) = g X
    rw [quarticHom_var_zero, ← hx]
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hx'
    change j (x'-x) = 0 at h
    rwa [map_sub, sub_eq_zero] at h
  · change j (quarticHom false (1 : F) s x' y' h'' Y) = g Y
    rw [quarticHom_var_one, ← hy]
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hy'
    change j (y'-y) = 0 at h
    rwa [map_sub, sub_eq_zero] at h

private lemma cubic_smooth : Smooth (quarticCurve false (1 : F) one_ne_zero).hom := by
  letI := @HasRingHomProperty.instIsZariskiLocalAtSource.{u} @Smooth _
    AlgebraicGeometry.instHasRingHomPropertySmoothSmooth
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth)
    (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover
  intro i
  change ChartIndex.{u} at i
  change Smooth (quarticι false (1 : F) one_ne_zero i ≫ (quarticCurve false (1 : F) one_ne_zero).hom)
  rw [quarticι_fac]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom
    (algebraMap F (quarticChart false (1 : F) (quarticSign i))))).mpr
  change (algebraMap F (quarticChart false (1 : F) (quarticSign i))).Smooth
  rw [RingHom.smooth_algebraMap]
  exact cubicChart_smooth _ (by obtain ⟨_ | _⟩ := i <;> simp [quarticSign])

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d7419e8f263df4721cbafe1236bd78c6e4327af/proofs/mo-352457.lean#L1679-L4081 (via LTS Wiki)
open scoped TensorProduct
open Algebra.TensorProduct

namespace CubicBase
variable {F L : Type u} [Field F] [Field L] [Algebra F L]

abbrev C (F : Type u) [Field F] : Over (Spec (CommRingCat.of F)) :=
  quarticCurve false (1 : F) one_ne_zero
abbrev B (s : F) := quarticChart false (1 : F) s
abbrev D (s : F) := quarticAway false (1 : F) s
abbrev j (F L : Type u) [Field F] [Field L] [Algebra F L] :=
  Spec.map (CommRingCat.ofHom (algebraMap F L))

lemma sign_map (i : ChartIndex.{u}) :
    algebraMap F L (quarticSign i) = quarticSign i := by
  obtain ⟨_ | _⟩ := i <;> simp [quarticSign]

def chartMap (s : F) (s' : L) (h : algebraMap F L s = s') : B s →ₐ[F] B s' :=
  quarticHom false (1 : F) s (quarticVar false (1 : L) s' 0)
    (quarticVar false (1 : L) s' 1) (by
      rw [IsScalarTower.algebraMap_apply F L (B s') s, h]
      simpa [curveScale, curveRhs] using quarticEquation false (1 : L) s')

lemma chartMap_var (s : F) (s' : L) (h : algebraMap F L s = s') (i : Fin 2) :
    chartMap s s' h (quarticVar false (1 : F) s i) = quarticVar false (1 : L) s' i := by
  fin_cases i
  · exact quarticHom_var_zero false (1 : F) s _ _ _
  · exact quarticHom_var_one false (1 : F) s _ _ _

lemma chartMapAway_unit (s : F) (s' : L) (h : algebraMap F L s = s') :
    IsUnit (((IsScalarTower.toAlgHom F (B s') (D s')).comp (chartMap s s' h)).toRingHom
      (quarticVar false (1 : F) s 0)) := by
  change IsUnit (awayMap false (1 : L) s' (chartMap s s' h (quarticVar false (1 : F) s 0)))
  rw [chartMap_var]
  exact IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : L) s')

def chartMapAway (s : F) (s' : L) (h : algebraMap F L s = s') : D s →ₐ[F] D s' :=
  IsLocalization.Away.liftAlgHom (S := D s)
    (f := (IsScalarTower.toAlgHom F (B s') (D s')).comp (chartMap s s' h))
    (quarticVar false (1 : F) s 0)
    (chartMapAway_unit s s' h)

lemma chartMapAway_apply (s : F) (s' : L) (h : algebraMap F L s = s') (a : B s) :
    chartMapAway s s' h (awayMap false (1 : F) s a) =
      awayMap false (1 : L) s' (chartMap s s' h a) := by
  unfold chartMapAway
  exact IsLocalization.Away.lift_eq (S := D s) (g :=
    ((IsScalarTower.toAlgHom F (B s') (D s')).comp (chartMap s s' h)).toRingHom) _ (chartMapAway_unit s s' h) a

lemma chartMapAway_var (s : F) (s' : L) (h : algebraMap F L s = s') (i : Fin 2) :
    chartMapAway s s' h (awayVar false (1 : F) s i) = awayVar false (1 : L) s' i := by
  rw [awayVar,chartMapAway_apply,chartMap_var]

lemma chartMapAway_inv (s : F) (s' : L) (h : algebraMap F L s = s') :
    chartMapAway s s' h (awayInv false (1 : F) s) = awayInv false (1 : L) s' := by
  apply (IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : L) s')).mul_left_cancel
  have he := congrArg (chartMapAway s s' h) (away_mul_inv false (1 : F) s)
  rw [map_mul, chartMapAway_var, map_one] at he
  rw [he, away_mul_inv]

lemma chartMapAway_back (s t : F) (s' t' : L) (hs : algebraMap F L s = s')
    (ht : algebraMap F L t = t') (h : t = -s) (h' : t' = -s') :
    (chartMapAway s s' hs).comp (quarticBack false (1 : F) one_ne_zero s t h) =
    ((quarticBack false (1 : L) one_ne_zero s' t' h').restrictScalars F).comp
      (chartMapAway t t' ht) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (quarticVar false (1 : F) t 0))
  apply quarticHom_ext false (1 : F)
  · change chartMapAway s s' hs (quarticBack false (1 : F) one_ne_zero s t h
        (awayVar false (1 : F) t 0)) =
      quarticBack false (1 : L) one_ne_zero s' t' h'
        (chartMapAway t t' ht (awayVar false (1 : F) t 0))
    simp only [quarticBack_zero, map_one, one_mul, chartMapAway_inv, chartMapAway_var]
  · change chartMapAway s s' hs (quarticBack false (1 : F) one_ne_zero s t h
        (awayVar false (1 : F) t 1)) =
      quarticBack false (1 : L) one_ne_zero s' t' h'
        (chartMapAway t t' ht (awayVar false (1 : F) t 1))
    simp only [quarticBack_one, map_one, one_mul, map_mul, map_pow, chartMapAway_inv, chartMapAway_var]

abbrev patch (i : ChartIndex.{u}) : quarticPatch false (1 : L) i ⟶ quarticPatch false (1 : F) i :=
  Spec.map (CommRingCat.ofHom (chartMap (quarticSign i : F) (quarticSign i : L) (sign_map i)).toRingHom)

abbrev overlap : quarticOverlap false (1 : L) ⟶ quarticOverlap false (1 : F) :=
  Spec.map (CommRingCat.ofHom (chartMapAway (1 : F) (1 : L) (map_one _)).toRingHom)

lemma incl_agree (i : ChartIndex.{u}) :
    quarticInclusion false (1 : L) one_ne_zero i ≫ patch (F := F) (L := L) i =
      overlap (F := F) (L := L) ≫ quarticInclusion false (1 : F) one_ne_zero i := by
  obtain ⟨_ | _⟩ := i
  · change Spec.map (CommRingCat.ofHom (awayMap false (1 : L) 1)) ≫
      Spec.map (CommRingCat.ofHom (chartMap (1 : F) (1 : L) (map_one _)).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartMapAway (1 : F) (1 : L) (map_one _)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap false (1 : F) 1))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => (chartMapAway_apply 1 1 (map_one _) a).symm)
  · let bF := quarticBack false (1 : F) one_ne_zero 1 (-1) rfl
    let bL := quarticBack false (1 : L) one_ne_zero 1 (-1) rfl
    let h : algebraMap F L (-1) = -1 := by rw [map_neg,map_one]
    change (Spec.map (CommRingCat.ofHom bL.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap false (1 : L) (-1)))) ≫
      Spec.map (CommRingCat.ofHom (chartMap (-1 : F) (-1 : L) h).toRingHom) =
      Spec.map (CommRingCat.ofHom (chartMapAway (1 : F) (1 : L) (map_one _)).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom bF.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (awayMap false (1 : F) (-1))))
    simp only [Category.assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change bL (awayMap false (1 : L) (-1) (chartMap (-1 : F) (-1 : L) h a)) =
      chartMapAway (1 : F) (1 : L) (map_one _) (bF (awayMap false (1 : F) (-1) a))
    rw [← chartMapAway_apply]
    exact (DFunLike.congr_fun
      (chartMapAway_back (1 : F) (-1) (1 : L) (-1) (map_one _) h rfl rfl)
      (awayMap false (1 : F) (-1) a)).symm

def mapCurve : (C L).left ⟶ (C F).left :=
  twoDesc (quarticInclusion false (1 : L) one_ne_zero)
    (fun i => patch (F := F) (L := L) i ≫ quarticι false (1 : F) one_ne_zero i)
    (by
      change quarticInclusion false (1 : L) one_ne_zero leftChart ≫
          (patch (F := F) leftChart ≫ quarticι false (1 : F) one_ne_zero leftChart) =
        quarticInclusion false (1 : L) one_ne_zero rightChart ≫
          (patch (F := F) rightChart ≫ quarticι false (1 : F) one_ne_zero rightChart)
      rw [← Category.assoc, incl_agree, ← Category.assoc, incl_agree]
      simp only [Category.assoc]
      exact congrArg (fun m => overlap (F := F) (L := L) ≫ m)
        (twoCondition (quarticInclusion false (1 : F) one_ne_zero)))

lemma mapCurve_fac (i : ChartIndex.{u}) :
    quarticι false (1 : L) one_ne_zero i ≫ mapCurve =
      patch (F := F) (L := L) i ≫ quarticι false (1 : F) one_ne_zero i :=
  twoι_desc _ _ _ i

lemma patch_over (i : ChartIndex.{u}) :
    patch (F := F) (L := L) i ≫ quarticStruct false (1 : F) i =
    quarticStruct false (1 : L) i ≫ j F L := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (chartMap (quarticSign i : F) (quarticSign i : L) (sign_map i)).commutes a

lemma patch_pullback (i : ChartIndex.{u}) :
    IsPullback (patch (F := F) (L := L) i) (quarticι false (1 : L) one_ne_zero i)
      (quarticι false (1 : F) one_ne_zero i) (mapCurve (F := F) (L := L)) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (mapCurve_fac i)
  ext p
  change mapCurve (F := F) (L := L) p ∈ Set.range (quarticι false (1 : F) one_ne_zero i) ↔
    p ∈ Set.range (quarticι false (1 : L) one_ne_zero i)
  obtain ⟨i', q, rfl⟩ := (twoGlue (quarticInclusion false (1 : L) one_ne_zero)).ι_jointly_surjective p
  change ChartIndex.{u} at i'
  change (quarticPatch false (1 : L) i').carrier at q
  change mapCurve (F := F) (L := L) (quarticι false (1 : L) one_ne_zero i' q) ∈ _ ↔
    quarticι false (1 : L) one_ne_zero i' q ∈ _
  rw [← Scheme.Hom.comp_apply, mapCurve_fac, Scheme.Hom.comp_apply]
  by_cases hie : i = i'
  · subst i'
    exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  · refine (two_cross (quarticInclusion false (1 : F) one_ne_zero) i i' hie
      (patch (F := F) (L := L) i' q)).trans (?_ : _ ↔ _)
    refine Iff.trans ?_ ((two_cross (quarticInclusion false (1 : L) one_ne_zero) i i' hie q).symm)
    rw [quarticInclusion_range, quarticInclusion_range]
    change (chartMap (quarticSign i' : F) (quarticSign i' : L) (sign_map i')
      (quarticVar false (1 : F) (quarticSign i') 0) ∉ q.asIdeal) ↔ _
    rw [chartMap_var]
    rfl

lemma chartTensor_right (s : F) (a : B s) :
    quarticChartTensorEquiv (L := L) false (1 : F) s (includeRight a) =
      quarticChartBaseMap (L := L) false (1 : F) s a := by
  unfold quarticChartTensorEquiv
  change (AlgHom.liftEquiv F L (B s) (baseChart (L := L) false (1 : F) s)
    (quarticChartBaseMap (L := L) false (1 : F) s)) (includeRight a) = _
  simp

def chartCast {p q p' q' : L} (hp : p = p') (hq : q = q') :
    quarticChart false p q ≃ₐ[L] quarticChart false p' q' := by
  subst p' q'
  exact AlgEquiv.refl

lemma chartCast_var {p q p' q' : L} (hp : p = p') (hq : q = q') (i : Fin 2) :
    chartCast hp hq (quarticVar false p q i) = quarticVar false p' q' i := by
  subst p' q'
  rfl

set_option maxHeartbeats 1000000 in
open Algebra.TensorProduct in
lemma chart_pullback (i : ChartIndex.{u}) :
    IsPullback (patch (F := F) (L := L) i) (quarticStruct false (1 : L) i)
      (quarticStruct false (1 : F) i) (j F L) := by
  let s : F := quarticSign i
  let s' : L := quarticSign i
  let e : (L ⊗[F] B s) ≃ₐ[L] B s' :=
    (quarticChartTensorEquiv (L := L) false (1 : F) s).trans (chartCast (map_one _) (sign_map i))
  let eRing : CommRingCat.of (L ⊗[F] B s) ≅ CommRingCat.of (B s') :=
    e.toRingEquiv.toCommRingCatIso
  let eSpec : Spec (CommRingCat.of (B s')) ≅ Spec (CommRingCat.of (L ⊗[F] B s)) :=
    Scheme.Spec.mapIso eRing.op
  let ePb := eSpec ≪≫ (pullbackSpecIso F L (B s)).symm ≪≫ pullbackSymmetry _ _
  refine IsPullback.of_iso_pullback ⟨patch_over i⟩ ePb ?_ ?_
  · simp only [ePb, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd, eSpec, Functor.mapIso_hom,
      Iso.op_hom, Scheme.Spec_map, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    have hmap : ((e.restrictScalars F).toAlgHom.comp
        (includeRight : B s →ₐ[F] L ⊗[F] B s)) = chartMap s s' (sign_map i) := by
      apply quarticHom_ext false (1 : F)
      · change chartCast (map_one _) (sign_map i) (quarticChartTensorEquiv false (1 : F) s
            (includeRight (quarticVar false (1 : F) s 0))) = _
        rw [chartTensor_right]
        rw [show quarticChartBaseMap (L := L) false (1 : F) s (quarticVar false (1 : F) s 0) = _ from
          quarticHom_var_zero false (1 : F) s _ _ _, chartCast_var, chartMap_var]
      · change chartCast (map_one _) (sign_map i) (quarticChartTensorEquiv false (1 : F) s
            (includeRight (quarticVar false (1 : F) s 1))) = _
        rw [chartTensor_right]
        rw [show quarticChartBaseMap (L := L) false (1 : F) s (quarticVar false (1 : F) s 1) = _ from
          quarticHom_var_one false (1 : F) s _ _ _, chartCast_var, chartMap_var]
    exact congrArg AlgHom.toRingHom hmap
  · simp only [ePb, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst', eSpec, Functor.mapIso_hom,
      Iso.op_hom, Scheme.Spec_map, ← Spec.map_comp]
    unfold quarticStruct
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun a => e.commutes a)

lemma curve_pullback :
    IsPullback (mapCurve (F := F) (L := L)) (C L).hom (C F).hom (j F L) := by
  let U : (C F).left.OpenCover := (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover
  apply Scheme.isPullback_of_openCover _ _ _ _ U
  intro i
  change ChartIndex.{u} at i
  let h := patch_pullback (F := F) (L := L) i
  have hi : quarticι false (1 : L) one_ne_zero i ≫ (C L).hom =
    quarticStruct false (1 : L) i := quarticι_fac false (1 : L) one_ne_zero i
  have k : IsPullback (patch (F := F) (L := L) i)
      (quarticι false (1 : L) one_ne_zero i ≫ (C L).hom)
      (quarticι false (1 : F) one_ne_zero i ≫ (C F).hom) (j F L) := by
    rw [hi, quarticι_fac]
    exact chart_pullback i
  refine k.of_iso h.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change patch (F := F) (L := L) i ≫ 𝟙 _ = h.flip.isoPullback.hom ≫ pullback.snd _ (quarticι false (1 : F) one_ne_zero i)
    rw [Category.comp_id]
    exact h.flip.isoPullback_hom_snd.symm
  · change (quarticι false (1 : L) one_ne_zero i ≫ (C L).hom) ≫ 𝟙 _ =
      h.flip.isoPullback.hom ≫ pullback.fst _ (quarticι false (1 : F) one_ne_zero i) ≫ (C L).hom
    rw [Category.comp_id, ← Category.assoc, h.flip.isoPullback_hom_fst]
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ (quarticι false (1 : F) one_ne_zero i ≫ (C F).hom)
    simp
  · simp

end CubicBase

section
open Polynomial

section
variable {F : Type u} [Field F] [CharZero F] (s : F) (hs : s ≠ 0)

abbrev cubicPolynomial : F[X] := C s * (X^3 - X)

include hs in
lemma cubicPolynomial_squarefree : Squarefree (cubicPolynomial s) := by
  have h : (X^3 - X : F[X]).Separable := by
    change IsCoprime _ _
    have hd : derivative (X^3 - X : F[X]) = C 3 * X^2 - 1 := by
      simp
      rw [← map_one C, ← map_add]
      norm_num
    refine ⟨-C ((9 : F)/2) * X, C (3/2 : F) * X^2 - 1, ?_⟩
    rw [hd]
    have hhalf : C ((2 : F)⁻¹) * (2 : F[X]) = 1 := by
      rw [show (2 : F[X]) = C (2 : F) from (map_ofNat C 2).symm]
      rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, map_ofNat, map_ofNat]
    linear_combination (3 * X^2) * hhalf
  exact (Associated.squarefree_iff (associated_unit_mul_left _ _ ((isUnit_iff_ne_zero.mpr hs).map C))).mpr h.squarefree

include hs in
lemma cubicPolynomial_not_unit : ¬ IsUnit (cubicPolynomial s) := by
  intro h
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
  rw [cubicPolynomial, natDegree_C_mul hs, natDegree_sub_eq_left_of_natDegree_lt] at hdeg
  · rw [natDegree_X_pow] at hdeg
    omega
  · rw [natDegree_X, natDegree_X_pow]
    decide

abbrev cubicRootPoly : (F[X])[X] := X^2 - C (cubicPolynomial s)

def cubicChartToRoot : quarticChart false (1 : F) s →ₐ[F] AdjoinRoot (cubicRootPoly s) :=
  quarticHom false (1 : F) s (AdjoinRoot.of _ X) (AdjoinRoot.root _) (by
    let p := cubicRootPoly s
    let z := AdjoinRoot.of p X
    have hr := AdjoinRoot.eval₂_root p
    change eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) (X^2 - C (cubicPolynomial s)) = 0 at hr
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at hr
    have he : AdjoinRoot.root p ^ 2 = algebraMap F (AdjoinRoot p) s * (z^3 - z) := by
      rw [hr]
      change AdjoinRoot.of p (C s * (X^3 - X)) = _
      simp only [map_mul, map_sub, map_pow]
      rfl
    simpa only [curveScale,curveRhs,if_false,Bool.false_eq_true,map_one,one_mul] using he)

def cubicChartFromRoot : AdjoinRoot (cubicRootPoly s) →ₐ[F] quarticChart false (1 : F) s :=
  AdjoinRoot.liftAlgHom _ (aeval (quarticVar false (1 : F) s 0)) (quarticVar false (1 : F) s 1) (by
    let B := quarticChart false (1 : F) s
    let z := quarticVar false (1 : F) s 0
    let q := quarticVar false (1 : F) s 1
    change eval₂ (aeval z : F[X] →ₐ[F] B) q (X^2 - C (cubicPolynomial s)) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    change q^2 = aeval z (C s * (X^3-X))
    simp only [map_mul, map_sub, map_pow, aeval_X, aeval_C]
    simpa only [curveScale,curveRhs,if_false,Bool.false_eq_true,map_one,one_mul] using
      quarticEquation false (1 : F) s)

lemma cubicChartToRoot_var_zero :
    cubicChartToRoot s (quarticVar false (1 : F) s 0) = AdjoinRoot.of _ X :=
  quarticHom_var_zero false (1 : F) s _ _ _

lemma cubicChartToRoot_var_one :
    cubicChartToRoot s (quarticVar false (1 : F) s 1) = AdjoinRoot.root _ :=
  quarticHom_var_one false (1 : F) s _ _ _

lemma cubicChartFromRoot_X :
    cubicChartFromRoot s (AdjoinRoot.of _ X) = quarticVar false (1 : F) s 0 := by
  rw [cubicChartFromRoot, AdjoinRoot.liftAlgHom_of, aeval_X]

lemma cubicChartFromRoot_root :
    cubicChartFromRoot s (AdjoinRoot.root _) = quarticVar false (1 : F) s 1 := by
  rw [cubicChartFromRoot, AdjoinRoot.liftAlgHom_root]

def cubicChartRootEquiv : quarticChart false (1 : F) s ≃ₐ[F] AdjoinRoot (cubicRootPoly s) := by
  refine AlgEquiv.ofAlgHom (cubicChartToRoot s) (cubicChartFromRoot s) ?_ ?_
  · have h (r : F[X]) :
        cubicChartToRoot s (cubicChartFromRoot s (AdjoinRoot.of _ r)) =
          AdjoinRoot.of _ r := by
      have e : ((cubicChartToRoot s).comp (aeval (quarticVar false (1 : F) s 0))) =
          IsScalarTower.toAlgHom F F[X] (AdjoinRoot (cubicRootPoly s)) := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, aeval_X, cubicChartToRoot_var_zero]
        rfl
      rw [cubicChartFromRoot, AdjoinRoot.liftAlgHom_of]
      exact DFunLike.congr_fun e r
    have hroot :
        cubicChartToRoot s (cubicChartFromRoot s (AdjoinRoot.root _)) =
          AdjoinRoot.root _ := by
      rw [cubicChartFromRoot_root, cubicChartToRoot_var_one]
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    change ((cubicChartToRoot s).comp (cubicChartFromRoot s)) (aeval (AdjoinRoot.root _) p) = _
    have he :
        ((cubicChartToRoot s).comp (cubicChartFromRoot s)).comp
          ((aeval (AdjoinRoot.root _) : (F[X])[X] →ₐ[F[X]] _).restrictScalars F) =
        (aeval (AdjoinRoot.root _) : (F[X])[X] →ₐ[F[X]] _).restrictScalars F := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro r
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, CAlgHom_apply, aeval_C]
        change cubicChartToRoot s (cubicChartFromRoot s (AdjoinRoot.of _ r)) =
          AdjoinRoot.of _ r
        exact h r
      · simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, aeval_X] using hroot
    exact DFunLike.congr_fun he p
  · apply quarticHom_ext false (1 : F)
    · change cubicChartFromRoot s (cubicChartToRoot s _) = _
      rw [cubicChartToRoot_var_zero, cubicChartFromRoot_X]
      rfl
    · change cubicChartFromRoot s (cubicChartToRoot s _) = _
      rw [cubicChartToRoot_var_one, cubicChartFromRoot_root]
      rfl

include hs in
lemma cubicChart_isDomain : IsDomain (quarticChart false (1 : F) s) := by
  haveI : IsDomain (AdjoinRoot (cubicRootPoly s)) :=
    AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp
      (quadratic_irreducible_of_squarefree _ (cubicPolynomial_squarefree s hs)
        (cubicPolynomial_not_unit s hs)))
  exact (cubicChartRootEquiv s).toRingEquiv.isDomain_iff.mpr inferInstance

lemma cubicVar_zero_ne : quarticVar false (1 : F) s 0 ≠ 0 := by
  intro h
  have h' : AdjoinRoot.of (cubicRootPoly s) X = 0 := by
    rw [← cubicChartToRoot_var_zero s, h, map_zero]
  have hdeg : (cubicRootPoly s).degree ≠ 0 := by
    change (X^2 - C (cubicPolynomial s)).degree ≠ 0
    rw [Polynomial.degree_eq_natDegree (monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)).ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
    decide
  rw [← map_zero (AdjoinRoot.of (cubicRootPoly s))] at h'
  exact Polynomial.X_ne_zero (AdjoinRoot.of.injective_of_degree_ne_zero hdeg h')

end

end

namespace CubicGeometry

variable {F : Type u} [Field F] [CharZero F]

lemma chart_domain (i : ChartIndex.{u}) : IsDomain (quarticChart false (1 : F) (quarticSign i)) :=
  cubicChart_isDomain _ (by obtain ⟨_ | _⟩ := i <;> simp [quarticSign])

lemma overlap_nonempty : Nonempty (quarticOverlap false (1 : F)) := by
  letI := cubicChart_isDomain (1 : F) one_ne_zero
  have h : (⊥ : PrimeSpectrum (quarticChart false (1 : F) (1 : F))) ∈
      Set.range (quarticInclusion false (1 : F) one_ne_zero leftChart) := by
    rw [quarticInclusion_range]
    exact cubicVar_zero_ne _
  obtain ⟨q, _⟩ := h
  exact ⟨q⟩

lemma integral : IsIntegral (CubicBase.C F).left := by
  let iota (i : ChartIndex.{u}) := quarticι false (1 : F) one_ne_zero i
  let U : (CubicBase.C F).left.OpenCover := (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  have hR : ∀ i, IsReduced (U.X i) := by
    intro i
    change ChartIndex.{u} at i
    change IsReduced (Spec (CommRingCat.of (quarticChart false (1 : F) (quarticSign i))))
    letI := chart_domain (F := F) i
    infer_instance
  refine ⟨?_, (IsReduced.iff_of_openCover _ U).mpr hR⟩
  obtain ⟨q⟩ := overlap_nonempty (F := F)
  let p := iota leftChart (quarticInclusion false (1 : F) one_ne_zero leftChart q)
  have hp : ∀ i, p ∈ Set.range (iota i) := by
    rintro ⟨_ | _⟩
    · exact ⟨_, rfl⟩
    · refine ⟨quarticInclusion false (1 : F) one_ne_zero rightChart q, ?_⟩
      exact (congrArg (fun f : quarticOverlap false (1 : F) ⟶ (CubicBase.C F).left => f q)
        (twoCondition (quarticInclusion false (1 : F) one_ne_zero))).symm
  letI : Nonempty (CubicBase.C F).left := ⟨p⟩
  letI : PreirreducibleSpace (CubicBase.C F).left := by
    apply PreirreducibleSpace.of_isOpenCover (U := fun i => (U.f i).opensRange)
    · intro i j _ hd
      have hd' := (disjoint_iff_inf_le.mp hd)
      have hp' : p ∈ (U.f i).opensRange ⊓ (U.f j).opensRange := ⟨hp i, hp j⟩
      exact (hd' hp' : p ∈ (⊥ : (CubicBase.C F).left.Opens))
    · exact U.isOpenCover_opensRange
    · intro i
      change ChartIndex.{u} at i
      change PreirreducibleSpace (iota i).opensRange
      letI := chart_domain (F := F) i
      let e := (iota i).isOpenEmbedding.toHomeomorph
      exact Function.Surjective.preirreducibleSpace e.continuous e.surjective
  exact ⟨inferInstance⟩

lemma geometricallyIntegral : GeometricallyIntegral (CubicBase.C F).hom := by
  rw [GeometricallyIntegral.eq_geometrically]
  apply (geometrically_iff_of_commRing
    (P := IsIntegral) (f := (CubicBase.C F).hom)).mpr
  intro L _ _ Y p q hpq
  letI : CharZero L := CharZero.of_addMonoidHom (algebraMap F L).toAddMonoidHom
    ((algebraMap F L).map_one) (algebraMap F L).injective
  letI := integral (F := L)
  let e := (CubicBase.curve_pullback (F := F) (L := L)).isoPullback ≪≫ hpq.isoPullback.symm
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨e.hom.homeomorph.irreducibleSpace_iff.mp inferInstance,
    isReduced_of_isOpenImmersion e.inv⟩

end CubicGeometry

namespace CubicProper
variable {F : Type u} [Field F]

abbrev E : Over (Spec (CommRingCat.of F)) := quarticCurve false (1 : F) one_ne_zero
abbrev chart (i : ChartIndex.{u}) := quarticChart false (1 : F) (quarticSign i)
abbrev ι (i : ChartIndex.{u}) := quarticι false (1 : F) one_ne_zero i
abbrev B (s : F) := quarticChart false (1 : F) s
abbrev D (s : F) := quarticAway false (1 : F) s
abbrev x (s : F) := quarticVar false (1 : F) s 0
abbrev y (s : F) := quarticVar false (1 : F) s 1

lemma factorLocal {A : Type u} [CommRing A] [IsLocalRing A]
    (p : Spec (CommRingCat.of A) ⟶ (E (F := F)).left) :
    ∃ (i : ChartIndex.{u}) (p' : Spec (CommRingCat.of A) ⟶ quarticPatch false (1 : F) i),
      p' ≫ ι (F := F) i = p := by
  let a := p (IsLocalRing.closedPoint A)
  obtain ⟨i, q, hq⟩ := (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).ι_jointly_surjective a
  change ChartIndex.{u} at i
  have hr : Set.range p ⊆ Set.range (ι (F := F) i) := by
    rintro _ ⟨b,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint b).map p.continuous).mem_open
      (ι (F := F) i).opensRange.isOpen ⟨q,hq⟩
  exact ⟨i,IsOpenImmersion.lift (ι (F := F) i) p hr, IsOpenImmersion.lift_fac _ _ _⟩

def fromChart {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) :
    Spec (CommRingCat.of A) ⟶ (E (F := F)).left :=
  Spec.map (CommRingCat.ofHom (g.toRingHom : chart (F := F) i →+* A)) ≫ ι (F := F) i

lemma fromChart_over {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) :
    fromChart (F := F) i g ≫ (E (F := F)).hom = Spec.map (CommRingCat.ofHom (algebraMap F A)) := by
  rw [fromChart, Category.assoc, quarticι_fac]
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext g.comp_algebraMap

lemma fromChart_exists {A : Type u} [CommRing A] [IsLocalRing A] [Algebra F A]
    (p : Spec (CommRingCat.of A) ⟶ (E (F := F)).left)
    (hp : p ≫ (E (F := F)).hom = Spec.map (CommRingCat.ofHom (algebraMap F A))) :
    ∃ (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A), fromChart (F := F) i g = p := by
  obtain ⟨i,p',rfl⟩ := factorLocal p
  let e := Spec.preimage p'
  have he : Spec.map e = p' := Spec.map_preimage p'
  have h : CommRingCat.ofHom (algebraMap F (chart (F := F) i)) ≫ e =
      CommRingCat.ofHom (algebraMap F A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, he]
    rw [Category.assoc, quarticι_fac] at hp
    exact hp
  let g : chart (F := F) i →ₐ[F] A :=
    { e.hom with commutes' := fun a => congr(($h).hom a) }
  exact ⟨i,g,by rw [fromChart, show CommRingCat.ofHom g.toRingHom = e from rfl, he]⟩

lemma equation {A : Type u} [CommRing A] [Algebra F A]
    (s : F) (g : B s →ₐ[F] A) :
    g (y s)^2 = algebraMap F A s * (g (x s)^3 - g (x s)) := by
  have h : y s ^ 2 = algebraMap F (B s) s * (x s ^ 3 - x s) := by
    simpa [curveScale,curveRhs] using quarticEquation false (1 : F) s
  simpa only [map_pow,map_mul,map_sub,AlgHom.commutes] using congrArg g h

def opposite (i : ChartIndex.{u}) : ChartIndex.{u} := ⟨!i.down⟩

lemma sign_opposite (i : ChartIndex.{u}) : quarticSign (F := F) (opposite i) = -quarticSign i := by
  obtain ⟨_ | _⟩ := i <;> simp [opposite,quarticSign]

def invertChart {A : Type u} [CommRing A] [Algebra F A]
    (s s' : F) (h : s' = -s) (g : B s →ₐ[F] A) (hg : IsUnit (g (x s))) :
    B s' →ₐ[F] A :=
  ((IsLocalization.Away.liftAlgHom (S := D s) (x s) hg).comp
    (quarticBack false (1 : F) one_ne_zero s s' h)).comp (IsScalarTower.toAlgHom F (B s') (D s'))

lemma invertChart_x {L : Type u} [Field L] [Algebra F L]
    (s s' : F) (h : s' = -s) (g : B s →ₐ[F] L) (hg : IsUnit (g (x s))) :
    invertChart s s' h g hg (x s') = (g (x s))⁻¹ := by
  let l := IsLocalization.Away.liftAlgHom (S := D s) (x s) hg
  change l (quarticBack false (1 : F) one_ne_zero s s' h (awayVar false (1 : F) s' 0)) = _
  rw [quarticBack_zero, map_one, one_mul]
  have hu : g (x s) * l (awayInv false (1 : F) s) = 1 := by
    have he := congrArg l (away_mul_inv false (1 : F) s)
    change l (awayVar false (1 : F) s 0 * awayInv false (1 : F) s) = l 1 at he
    rw [map_mul, map_one] at he
    have hl : l (awayVar false (1 : F) s 0) = g (x s) :=
      IsLocalization.Away.lift_eq (S := D s) (x s) hg (x s)
    rwa [hl] at he
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hu)

lemma fromCharts_agree (i : ChartIndex.{u}) {T : Scheme.{u}}
    (m : T ⟶ quarticOverlap false (1 : F)) :
    (m ≫ quarticInclusion false (1 : F) one_ne_zero (opposite i)) ≫ ι (F := F) (opposite i) =
      (m ≫ quarticInclusion false (1 : F) one_ne_zero i) ≫ ι (F := F) i := by
  rw [Category.assoc, Category.assoc]
  obtain ⟨_ | _⟩ := i
  · exact congrArg (m ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero)).symm
  · exact congrArg (m ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero))

lemma fromCharts_of_factors (i : ChartIndex.{u}) {T : Scheme.{u}}
    {p : T ⟶ quarticPatch false (1 : F) i}
    {q : T ⟶ quarticPatch false (1 : F) (opposite i)}
    (m : T ⟶ quarticOverlap false (1 : F))
    (hp : p = m ≫ quarticInclusion false (1 : F) one_ne_zero i)
    (hq : q = m ≫ quarticInclusion false (1 : F) one_ne_zero (opposite i)) :
    q ≫ ι (F := F) (opposite i) = p ≫ ι (F := F) i :=
  (congrArg (· ≫ ι (F := F) (opposite i)) hq).trans
    ((fromCharts_agree (F := F) i m).trans (congrArg (· ≫ ι (F := F) i) hp.symm))

lemma invertChart_spec {A : Type u} [CommRing A] [Algebra F A]
    (s s' : F) (h : s' = -s) (g : B s →ₐ[F] A) (hg : IsUnit (g (x s))) :
    Spec.map (CommRingCat.ofHom (invertChart s s' h g hg).toRingHom) =
      Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.liftAlgHom (S := D s) (x s) hg).comp
          (quarticBack false (1 : F) one_ne_zero s s' h)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (awayMap false (1 : F) s')) :=
  Spec.map_comp (CommRingCat.ofHom (awayMap false (1 : F) s')) (CommRingCat.ofHom
    (((IsLocalization.Away.liftAlgHom (S := D s) (x s) hg).comp
      (quarticBack false (1 : F) one_ne_zero s s' h)).toRingHom))

lemma invertChart_left {A : Type u} [CommRing A] [Algebra F A]
    (g : B (1 : F) →ₐ[F] A) (hg : IsUnit (g (x 1))) :
    fromChart rightChart (invertChart (1 : F) (-1) rfl g hg) = fromChart leftChart g := by
  let l := IsLocalization.Away.liftAlgHom (S := D (1 : F)) (x 1) hg
  apply fromCharts_of_factors (F := F) leftChart (Spec.map (CommRingCat.ofHom l.toRingHom))
  · rw [quarticInclusion, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a =>
      (IsLocalization.Away.lift_eq (S := D (1 : F)) (x 1) hg a).symm)
  · change Spec.map (CommRingCat.ofHom (invertChart (1 : F) (-1) rfl g hg).toRingHom) =
      Spec.map (CommRingCat.ofHom l.toRingHom) ≫ quarticInclusion false (1 : F) one_ne_zero rightChart
    have h := invertChart_spec (1 : F) (-1) rfl g hg
    let k := CommRingCat.ofHom (quarticBack false (1 : F) one_ne_zero 1 (-1) rfl).toRingHom
    let z := CommRingCat.ofHom l.toRingHom
    let loc := CommRingCat.ofHom (awayMap false (1 : F) (-1))
    change Spec.map (CommRingCat.ofHom (invertChart (1 : F) (-1) rfl g hg).toRingHom) =
      Spec.map z ≫ (Spec.map k ≫ Spec.map loc)
    change _ = Spec.map (k ≫ z) ≫ Spec.map loc at h
    exact h.trans ((congrArg (· ≫ Spec.map loc) (Spec.map_comp k z)).trans (Category.assoc _ _ _))

lemma invertChart_right_ring {A : Type u} [CommRing A] [Algebra F A]
    (l : D (-1 : F) →ₐ[F] A) :
    (l.comp (quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg _).symm)).comp
        (quarticBack false (1 : F) one_ne_zero 1 (-1) rfl) = l := by
  rw [AlgHom.comp_assoc, quarticBack_comp, AlgHom.comp_id]

lemma invertChart_right_map {A : Type u} [CommRing A] [Algebra F A]
    (g : B (-1 : F) →ₐ[F] A) (hg : IsUnit (g (x (-1)))) :
    Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.liftAlgHom (S := D (-1 : F)) (x (-1)) hg).comp
          (quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg _).symm)).toRingHom) ≫
      quarticInclusion false (1 : F) one_ne_zero rightChart =
      Spec.map (CommRingCat.ofHom g.toRingHom) := by
  let l := IsLocalization.Away.liftAlgHom (S := D (-1 : F)) (x (-1)) hg
  let back := quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg (1 : F)).symm
  let forth := quarticBack false (1 : F) one_ne_zero 1 (-1) rfl
  let loc := IsScalarTower.toAlgHom F (B (-1 : F)) (D (-1 : F))
  let cat {P Q : Type u} [CommRing P] [CommRing Q] [Algebra F P] [Algebra F Q]
      (f : P →ₐ[F] Q) := CommRingCat.ofHom f.toRingHom
  have H : cat forth ≫ cat (l.comp back) = cat l :=
    congrArg (fun h : D (-1 : F) →ₐ[F] A => cat h) (invertChart_right_ring l)
  have H' : cat loc ≫ cat l = cat g := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (IsLocalization.Away.lift_eq (S := D (-1 : F)) (x (-1)) hg)
  change Spec.map (cat (l.comp back)) ≫ (Spec.map (cat forth) ≫ Spec.map (cat loc)) = Spec.map (cat g)
  rw [← Category.assoc, ← Spec.map_comp, H, ← Spec.map_comp, H']

lemma invertChart_right_left_map {A : Type u} [CommRing A] [Algebra F A]
    (g : B (-1 : F) →ₐ[F] A) (hg : IsUnit (g (x (-1)))) :
    Spec.map (CommRingCat.ofHom (invertChart (-1 : F) 1 (neg_neg _).symm g hg).toRingHom) =
      Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.liftAlgHom (S := D (-1 : F)) (x (-1)) hg).comp
          (quarticBack false (1 : F) one_ne_zero (-1) 1 (neg_neg _).symm)).toRingHom) ≫
      quarticInclusion false (1 : F) one_ne_zero leftChart :=
  invertChart_spec (-1 : F) 1 (neg_neg _).symm g hg

lemma glue_from_right {T : Scheme.{u}} (m : T ⟶ quarticOverlap false (1 : F))
    (p : T ⟶ quarticPatch false (1 : F) leftChart) (q : T ⟶ quarticPatch false (1 : F) rightChart)
    (hp : p = m ≫ quarticInclusion false (1 : F) one_ne_zero leftChart)
    (hq : m ≫ quarticInclusion false (1 : F) one_ne_zero rightChart = q) :
    p ≫ ι (F := F) leftChart = q ≫ ι (F := F) rightChart := by
  rw [hp, ← hq, Category.assoc, Category.assoc]
  exact congrArg (m ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero))

lemma invertChart_right {A : Type u} [CommRing A] [Algebra F A]
    (g : B (-1 : F) →ₐ[F] A) (hg : IsUnit (g (x (-1)))) :
    fromChart leftChart (invertChart (-1 : F) 1 (neg_neg _).symm g hg) = fromChart rightChart g :=
  glue_from_right _ _ _ (invertChart_right_left_map g hg) (invertChart_right_map g hg)

lemma invertChart_same {A : Type u} [CommRing A] [Algebra F A]
    (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) (hg : IsUnit (g (x (quarticSign (F := F) i)))) :
    fromChart (opposite i) (invertChart (F := F) _ _ (sign_opposite (F := F) i) g hg) = fromChart (F := F) i g := by
  obtain ⟨_ | _⟩ := i
  · exact invertChart_left g hg
  · exact invertChart_right g hg

lemma chart_valuation_extend (S : ValuativeCommSq (E (F := F)).hom)
    [Algebra F S.R] [Algebra F S.K] [IsScalarTower F S.R S.K]
    (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] S.K)
    (hg : ∃ a, algebraMap S.R S.K a = g (x (quarticSign (F := F) i))) :
    ∃ l : chart (F := F) i →ₐ[F] S.R, (IsScalarTower.toAlgHom F S.R S.K).comp l = g := by
  obtain ⟨a, ha⟩ := hg
  let s := quarticSign (F := F) i
  letI : IsIntegrallyClosed S.R :=
    IsIntegrallyClosed.of_equiv (ValuationRing.equivInteger S.R S.K).symm
  have he : g (y s)^2 = algebraMap S.R S.K (algebraMap F S.R s * (a^3-a)) := by
    rw [equation, map_mul, map_sub, map_pow, ha, ← IsScalarTower.algebraMap_apply]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := S.R) (K := S.K) (n := 2) (by decide) (he ▸ isIntegral_algebraMap)
  have h : b^2 = algebraMap F S.R s * (a^3-a) := by
    apply IsFractionRing.injective S.R S.K
    rw [map_pow, hb, he]
  have h' : algebraMap F S.R (curveScale false (1 : F)) * b^2 =
      algebraMap F S.R s * curveRhs false (algebraMap F S.R (1 : F)) a := by
    simpa [curveScale,curveRhs] using h
  let l := quarticHom false (1 : F) s a b h'
  refine ⟨l,?_⟩
  apply quarticHom_ext false (1 : F)
  · change algebraMap S.R S.K (l (x s)) = g (x s)
    rw [show l (x s) = a from quarticHom_var_zero _ _ _ _ _ _,ha]
  · change algebraMap S.R S.K (l (y s)) = g (y s)
    rw [show l (y s) = b from quarticHom_var_one _ _ _ _ _ _,hb]

lemma integral_or_inverse (S : ValuativeCommSq (E (F := F)).hom) (z : S.K) :
    (∃ a, algebraMap S.R S.K a = z) ∨ (∃ a, algebraMap S.R S.K a = z⁻¹) := by
  let v := ValuationRing.valuation S.R S.K
  simp only [← ValuationRing.mem_integer_iff S.R S.K, Valuation.mem_integer_iff]
  rcases le_total (v z) 1 with h|h
  · exact Or.inl h
  · exact Or.inr (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

lemma cubic_exists_valuative : ValuativeCriterion.Existence (E (F := F)).hom := by
  intro S
  obtain ⟨r, hr⟩ := Spec.map_surjective S.i₂
  letI : Algebra F S.R := r.hom.toAlgebra
  letI : Algebra F S.K := Algebra.compHom S.K (algebraMap F S.R)
  letI : IsScalarTower F S.R S.K :=
    IsScalarTower.of_algebraMap_eq' (R := F) (S := S.R) (A := S.K) rfl
  let j := Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))
  have hs : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap F S.R)) := hr.symm
  have hS : S.i₁ ≫ (E (F := F)).hom = Spec.map (CommRingCat.ofHom (algebraMap F S.K)) := by
    rw [S.commSq.w, hs, ← Spec.map_comp]
    rfl
  obtain ⟨i,g,hg⟩ := fromChart_exists S.i₁ hS
  have hadd (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] S.K) (hg : fromChart (F := F) i g = S.i₁)
      (hi : ∃ a, algebraMap S.R S.K a = g (x (quarticSign (F := F) i))) :
        S.commSq.HasLift := by
    obtain ⟨l, hl⟩ := chart_valuation_extend S i g hi
    refine ⟨⟨fromChart (F := F) i l, ?_, ?_⟩⟩
    · change j ≫ fromChart (F := F) i l = S.i₁
      rw [← hg,fromChart,fromChart,← Category.assoc,← Spec.map_comp]
      congr 2
      exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom hl)
    · exact (fromChart_over i l).trans hs.symm
  rcases integral_or_inverse S (g (x (quarticSign (F := F) i))) with h | h
  · exact hadd i g hg h
  · by_cases hz : g (x (quarticSign (F := F) i)) = 0
    · exact hadd i g hg ⟨0, by rw [map_zero,hz]⟩
    · let hu := isUnit_iff_ne_zero.mpr hz
      refine hadd (opposite i) (invertChart (F := F) _ _ (sign_opposite (F := F) i) g hu) ?_ ?_
      · exact (invertChart_same i g hu).trans hg
      · rw [invertChart_x]
        exact h

lemma fromChart_injective {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u}) :
    Function.Injective (fromChart (F := F) (A := A) i) := by
  intro g h H
  unfold fromChart at H
  have He := (cancel_mono (ι (F := F) i)).mp H
  exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective He))

lemma fromChart_comp {A L : Type u} [CommRing A] [CommRing L] [Algebra F A] [Algebra F L]
    (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] A) (r : A →ₐ[F] L) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ fromChart (F := F) i g =
    fromChart (F := F) i (r.comp g) := by
  rw [fromChart, ← Category.assoc, ← Spec.map_comp, fromChart]
  rfl

lemma otherChart_x_unit {L : Type u} [Field L] [Algebra F L] {i j : ChartIndex.{u}}
    (hij : i ≠ j) (g : chart (F := F) i →ₐ[F] L) (h : chart (F := F) j →ₐ[F] L)
    (he : fromChart (F := F) i g = fromChart (F := F) j h) :
    IsUnit (g (x (quarticSign (F := F) i))) := by
  let q := Spec.map (CommRingCat.ofHom g.toRingHom) (⊥ : PrimeSpectrum L)
  have hmem : ι (F := F) i q ∈ Set.range (ι (F := F) j) := by
    refine ⟨Spec.map (CommRingCat.ofHom h.toRingHom) (⊥ : PrimeSpectrum L), ?_⟩
    exact (congrArg (fun m : Spec (.of L) ⟶ (E (F := F)).left =>
      m (⊥ : PrimeSpectrum L)) he).symm
  have he' := (two_cross (quarticInclusion false (1 : F) one_ne_zero) j i hij.symm q).mp hmem
  rw [quarticInclusion_range] at he'
  apply isUnit_iff_ne_zero.mpr
  intro hz
  exact he' (by change g (x (quarticSign (F := F) i)) ∈ (⊥ : Ideal L); simp [hz])

lemma opposite_eq {i j : ChartIndex.{u}} (h : j ≠ i) : opposite i = j := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

lemma cubic_unique_valuative : ValuativeCriterion.Uniqueness (E (F := F)).hom := by
  intro S
  obtain ⟨r, hr⟩ := Spec.map_surjective S.i₂
  letI : Algebra F S.R := r.hom.toAlgebra
  letI : Algebra F S.K := Algebra.compHom S.K (algebraMap F S.R)
  letI : IsScalarTower F S.R S.K :=
    IsScalarTower.of_algebraMap_eq' (R := F) (S := S.R) (A := S.K) rfl
  let a := IsScalarTower.toAlgHom F S.R S.K
  let j := Spec.map (CommRingCat.ofHom a.toRingHom)
  have hs : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap F S.R)) := hr.symm
  constructor
  intro l₁ l₂
  ext : 1
  obtain ⟨i,g,hg⟩ := fromChart_exists (F := F) l₁.l (l₁.fac_right.trans hs)
  obtain ⟨i',h,hh⟩ := fromChart_exists (F := F) l₂.l (l₂.fac_right.trans hs)
  have he : fromChart (F := F) i (a.comp g) = fromChart (F := F) i' (a.comp h) := by
    rw [← fromChart_comp, ← fromChart_comp, hg, hh]
    exact l₁.fac_left.trans l₂.fac_left.symm
  rw [← hg, ← hh]
  have cancel (i : ChartIndex.{u}) (g h : chart (F := F) i →ₐ[F] S.R)
      (he : fromChart (F := F) i (a.comp g) = fromChart (F := F) i (a.comp h)) :
      fromChart (F := F) i g = fromChart (F := F) i h := by
    congr 1
    ext z
    exact IsFractionRing.injective S.R S.K (DFunLike.congr_fun (fromChart_injective i he) z)
  by_cases hi : i = i'
  · subst i'
    exact cancel i g h he
  · have hu := otherChart_x_unit hi (a.comp g) (a.comp h) he
    have hi' : opposite i = i' := opposite_eq (Ne.symm hi)
    have hfield := invertChart_same (F := F) i (a.comp g) hu
    have hcoord := invertChart_x (F := F) _ _ (sign_opposite (F := F) i) (a.comp g) hu
    have heconj : a (g (x (quarticSign (F := F) i))) *
        a (h (x (quarticSign (F := F) i'))) = 1 := by
      subst i'
      have heq := fromChart_injective (opposite i) (hfield.trans he)
      change (a.comp g) (x (quarticSign (F := F) i)) *
        (a.comp h) (x (quarticSign (F := F) (opposite i))) = 1
      rw [← DFunLike.congr_fun heq _, hcoord]
      exact mul_inv_cancel₀ (isUnit_iff_ne_zero.mp hu)
    have hunit : IsUnit (g (x (quarticSign (F := F) i))) := by
      refine IsUnit.of_mul_eq_one (h (x (quarticSign (F := F) i'))) (IsFractionRing.injective S.R S.K ?_)
      rw [map_mul, map_one]
      exact heconj
    rw [← invertChart_same (F := F) i g hunit]
    revert heconj
    subst i'
    intro _
    apply cancel (opposite i)
    rw [← fromChart_comp, invertChart_same]
    rw [fromChart_comp]
    exact he

lemma compactSpace_cubic : CompactSpace (E (F := F)).left := by
  have h : Set.range (ι (F := F) leftChart) ∪ Set.range (ι (F := F) rightChart) = Set.univ :=
    Set.eq_univ_of_forall (quartic_cover false (1 : F) one_ne_zero)
  exact ⟨h ▸ (isCompact_range (ι (F := F) leftChart).continuous).union
    (isCompact_range (ι (F := F) rightChart).continuous)⟩

lemma cubic_proper [Smooth (E (F := F)).hom] : IsProper (E (F := F)).hom := by
  letI := compactSpace_cubic (F := F)
  letI := LocallyOfFiniteType.isLocallyNoetherian (E (F := F)).hom
  exact IsProper.of_valuativeCriterion (E (F:=F)).hom
    (ValuativeCriterion.iff.mpr ⟨cubic_exists_valuative,cubic_unique_valuative⟩)

end CubicProper

open CartesianMonoidalCategory MonoidalCategory

namespace PointGroup
variable {F : Type u} [Field F] [IsAlgClosed F]

abbrev S (F : Type u) [Field F] := Spec (CommRingCat.of F)
abbrev P (X : Over (S F)) := 𝟙_ (Over (S F)) ⟶ X

lemma checked_on_points {X Y : Over (S F)} [IsReduced X.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    {f g : X ⟶ Y} (h : ∀ p : P X, p ≫ f = p ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  haveI : LocallyOfFiniteType (f.left ≫ Y.hom) := f.w.symm ▸ inferInstance
  apply ext_of_apply_eq Y.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let p : P X := Over.homMk (pointOfClosedPoint X.hom x hx)
      (pointOfClosedPoint_comp X.hom x hx)
    have e : p.left ≫ f.left = p.left ≫ g.left := congrArg (fun q : P Y => q.left) (h p)
    have h' : f.left (p.left (IsLocalRing.closedPoint F)) =
        g.left (p.left (IsLocalRing.closedPoint F)) :=
      congrArg (fun q : S F ⟶ Y.left => q (IsLocalRing.closedPoint F)) e
    rw [show p.left (IsLocalRing.closedPoint F) = x from pointOfClosedPoint_apply _ _ _ _] at h'
    exact h' 
  · exact f.w.trans g.w.symm

section
variable {X : Over (S F)} [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]

lemma smooth_tensor {Y Z : Over (S F)} [Smooth Y.hom] [Smooth Z.hom] :
    Smooth (Y ⊗ Z).hom := by
  change Smooth (pullback.fst Y.hom Z.hom ≫ Y.hom)
  infer_instance

def from_additive_group {G : Type*} [AddCommGroup G]
    (e : P X ≃ G) (mu : X ⊗ X ⟶ X) (nu : X ⟶ X)
    (hmul : ∀ p : P (X ⊗ X), e (p ≫ mu) =
      e (p ≫ fst X X) + e (p ≫ snd X X))
    (hinv : ∀ p : P X, e (p ≫ nu) = -e p) : CommGrp (Over (S F)) := by
  haveI : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : IsIntegral (X ⊗ X).left := inferInstanceAs (IsIntegral (pullback X.hom X.hom))
  haveI : Smooth (X ⊗ X).hom := smooth_tensor
  haveI : IsLocallyNoetherian (X ⊗ X).left := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ X).hom
  haveI : IsIntegral ((X ⊗ X) ⊗ X).left :=
    inferInstanceAs (IsIntegral (pullback (X ⊗ X).hom X.hom))
  haveI : Smooth ((X ⊗ X) ⊗ X).hom := smooth_tensor
  haveI : IsIntegral (𝟙_ (Over (S F)) ⊗ X).left :=
    inferInstanceAs (IsIntegral (pullback (𝟙 (S F)) X.hom))
  haveI : IsIntegral (X ⊗ 𝟙_ (Over (S F))).left :=
    inferInstanceAs (IsIntegral (pullback X.hom (𝟙 (S F))))
  haveI : Smooth (𝟙_ (Over (S F))).hom := inferInstanceAs (Smooth (𝟙 (S F)))
  haveI : Smooth (𝟙_ (Over (S F)) ⊗ X).hom := smooth_tensor
  haveI : Smooth (X ⊗ 𝟙_ (Over (S F))).hom := smooth_tensor
  let z := e.symm 0
  have hz : e z = 0 := e.apply_symm_apply 0
  have eval_mu {T : Over (S F)} (p : P T) (a : T ⟶ X ⊗ X) :
      e (p ≫ a ≫ mu) = e (p ≫ a ≫ fst X X) + e (p ≫ a ≫ snd X X) := by
    simpa only [Category.assoc] using hmul (p ≫ a)
  have eval_eta {T : Over (S F)} (p : P T) (a : T ⟶ 𝟙_ (Over (S F))) :
      e (p ≫ a ≫ z) = 0 := by
    rw [← Category.assoc, show p ≫ a = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp, hz]
  letI : GrpObj X :=
    { one := z
      mul := mu
      inv := nu
      one_mul := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, whiskerRight_fst, whiskerRight_snd, eval_eta, zero_add]
        rfl
      mul_one := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, whiskerLeft_fst, whiskerLeft_snd, eval_eta, add_zero]
        rfl
      mul_assoc := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, whiskerRight_fst, whiskerRight_snd, eval_mu]
        rw [← Category.assoc p (α_ X X X).hom, eval_mu, whiskerLeft_fst, whiskerLeft_snd]
        rw [eval_mu]
        simp only [Category.assoc, associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd, add_assoc]
      left_inv := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, lift_fst, lift_snd, Category.comp_id, hinv, neg_add_cancel, eval_eta]
      right_inv := by
        apply checked_on_points
        intro p
        apply e.injective
        rw [eval_mu, lift_fst, lift_snd, Category.comp_id, hinv, add_neg_cancel, eval_eta] }
  letI : IsCommMonObj X :=
    { mul_comm := by
        apply checked_on_points
        intro p
        apply e.injective
        change e (p ≫ (β_ X X).hom ≫ mu) = e (p ≫ mu)
        rw [eval_mu, hmul]
        simp [add_comm] }
  exact ⟨X⟩

end
end PointGroup

section

universe v

open Classical WeierstrassCurve.Affine

section
variable {B : Type u} [CommRing B]

def chordDenom (x w u v : B) : B := u^2 - (x+w)*v^2

def chordNumer (x w y u v : B) : B :=
  u*(x*v^2-chordDenom x w u v)-y*v^3

lemma chordEquation (x w y z u v : B) (hy : y^2=x^3-x)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1)) :
    chordNumer x w y u v ^ 2 =
      chordDenom x w u v ^ 3 - chordDenom x w u v * v^4 := by
  have h : 2*u*v*y-v*v*(w*w+x*w+x*x-1)+u*u*(w-x)=0 := by
    linear_combination u*h₁+v*h₂
  dsimp only [chordNumer,chordDenom]
  linear_combination v^6*hy + (u^2-(x+w)*v^2-x*v^2)*v^2*h

lemma chordRelations (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) :
    (z-y)*(z+y)=(w-x)*(w^2+x*w+x^2-1) := by
  linear_combination hz-hy

lemma chordAffineEquation (D N v v' : B) (h : N^2=D^3-D*v^4) (hi : v*v'=1) :
    (N*v'^3)^2 = (D*v'^2)^3 - D*v'^2 := by
  linear_combination v'^6*h-D*v'^2*(1+v*v'+(v*v')^2+(v*v')^3)*hi

lemma chordReciprocalEquation (D N v D' : B) (h : N^2=D^3-D*v^4) (hi : D*D'=1) :
    (N*v*D'^2)^2 = -((v^2*D')^3 - v^2*D') := by
  linear_combination v^2*D'^4*h+(-v^6*D'^3+v^2*D'*(1+D*D'+(D*D')^2))*hi

end

lemma chordDomains_cover {F : Type u} [Field F] [CharZero F]
    (x w y z : F) (hy : y^2 = x^3-x) :
    w-x ≠ 0 ∨ chordDenom x w (z-y) (w-x) ≠ 0 ∨
      z+y ≠ 0 ∨ chordDenom x w (w^2+x*w+x^2-1) (z+y) ≠ 0 := by
  by_contra! h
  obtain ⟨hx,h₁,h₂,h₃⟩ := h
  have hw : w=x := sub_eq_zero.mp hx
  subst w
  have hz : z=y := sub_eq_zero.mp (by simpa [chordDenom] using h₁)
  subst z
  have hy0 : y = 0 := by
    have h : (2 : F)*y=0 := by rwa [two_mul]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  subst y
  have hp : x^3-x=0 := by simpa using hy.symm
  have hq : x^2+x*x+x^2-1=0 := by
    simpa [chordDenom] using h₃
  have H : (2 : F) = 0 := by
    linear_combination -9*x*hp+(3*x^2-2)*hq
  norm_num at H

namespace CubicProduct
open Algebra.TensorProduct
variable {F : Type u} [Field F]

abbrev E := quarticCurve false (1 : F) one_ne_zero
abbrev B (i : ChartIndex.{u}) := quarticChart false (1 : F) (quarticSign i)
abbrev A (i j : ChartIndex.{u}) := B (F := F) i ⊗[F] B (F := F) j

def nx (i : ChartIndex.{u}) : B (F := F) i :=
  if i.down then -(quarticVar false (1 : F) (quarticSign i) 0) else quarticVar false (1 : F) (quarticSign i) 0

abbrev ny (i : ChartIndex.{u}) : B (F := F) i := quarticVar false (1 : F) (quarticSign i) 1

lemma eqn (i : ChartIndex.{u}) : ny (F := F) i ^ 2 = nx i ^ 3 - nx i := by
  have h := quarticEquation false (1 : F) (quarticSign i)
  obtain ⟨_ | _⟩ := i
  · simpa [nx, ny, quarticSign, curveScale, curveRhs] using h
  · simp [nx, ny, quarticSign, curveScale, curveRhs] at h ⊢
    linear_combination h

abbrev x (i j : ChartIndex.{u}) : A (F := F) i j := (includeLeft (R := F) (S := F) (A := B (F := F) i) (B := B (F := F) j)) (nx i)
abbrev y (i j : ChartIndex.{u}) : A (F := F) i j := (includeLeft (R := F) (S := F) (A := B (F := F) i) (B := B (F := F) j)) (ny i)
abbrev w (i j : ChartIndex.{u}) : A (F := F) i j := (includeRight (R := F) (A := B (F := F) i) (B := B (F := F) j)) (nx j)
abbrev z (i j : ChartIndex.{u}) : A (F := F) i j := (includeRight (R := F) (A := B (F := F) i) (B := B (F := F) j)) (ny j)

lemma eqn_left (i j : ChartIndex.{u}) : y (F := F) i j ^ 2 = x i j ^ 3 - x i j := by
  simpa only [map_pow,map_sub] using congrArg (includeLeft (R := F) (S := F) (A := B (F := F) i) (B := B (F := F) j)) (eqn i)

lemma eqn_right (i j : ChartIndex.{u}) : z (F := F) i j ^ 2 = w i j ^ 3 - w i j := by
  simpa only [map_pow,map_sub] using congrArg (includeRight (R := F) (A := B (F := F) i) (B := B (F := F) j)) (eqn j)

abbrev baseCover : (E (F := F)).left.OpenCover :=
  (twoGlue (quarticInclusion false (1 : F) one_ne_zero)).openCover

abbrev prodCover : (pullback (E (F := F)).hom (E (F := F)).hom).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight baseCover baseCover (E (F := F)).hom (E (F := F)).hom

def chartIso (i j : ChartIndex.{u}) :
    (prodCover (F := F)).X (i,j) ≅ Spec (CommRingCat.of (A (F := F) i j)) :=
  pullback.congrHom (quarticι_fac false (1 : F) one_ne_zero i)
    (quarticι_fac false (1 : F) one_ne_zero j) ≪≫ pullbackSpecIso F _ _

abbrev map (i j : ChartIndex.{u}) :=
  (chartIso (F := F) i j).inv ≫ (prodCover (F := F)).f (i,j)

def cover : (pullback (E (F := F)).hom (E (F := F)).hom).OpenCover :=
  Scheme.Cover.mkOfCovers (ChartIndex.{u} × ChartIndex.{u})
    (fun ij => Spec (CommRingCat.of (A (F := F) ij.1 ij.2))) (fun ij => map ij.1 ij.2)
    (fun p => by
      obtain ⟨⟨i,j⟩,q,hq⟩ := (prodCover (F := F)).exists_eq p
      refine ⟨(i,j), (chartIso i j).hom q,?_⟩
      change ((chartIso i j).hom ≫ (chartIso i j).inv ≫ (prodCover (F := F)).f (i,j)) q = p
      rwa [Iso.hom_inv_id_assoc])
    (fun ij => by
      haveI : IsOpenImmersion (chartIso (F := F) ij.1 ij.2).inv := IsOpenImmersion.of_isIso _
      haveI : IsOpenImmersion ((prodCover (F := F)).f (ij.1, ij.2)) := (prodCover (F := F)).map_prop _
      exact IsOpenImmersion.comp _ _)

abbrev leftAlg (i j : ChartIndex.{u}) : B (F := F) i →ₐ[F] A (F := F) i j := includeLeft
abbrev rightAlg (i j : ChartIndex.{u}) : B (F := F) j →ₐ[F] A (F := F) i j := includeRight

lemma comp_congr_fst {X Y Z : Scheme.{u}} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (h : f = f') (k : g = g') :
    (pullback.congrHom h k).inv ≫ pullback.fst f g = pullback.fst f' g' := by
  rw [pullback.congrHom_inv, pullback.map, pullback.lift_fst, Category.comp_id]

lemma comp_congr_snd {X Y Z : Scheme.{u}} {f f' : X ⟶ Z} {g g' : Y ⟶ Z}
    (h : f = f') (k : g = g') :
    (pullback.congrHom h k).inv ≫ pullback.snd f g = pullback.snd f' g' := by
  rw [pullback.congrHom_inv, pullback.map, pullback.lift_snd, Category.comp_id]

lemma cover_fst (i j : ChartIndex.{u}) :
    (prodCover (F := F)).f (i,j) ≫ pullback.fst (E (F := F)).hom (E (F := F)).hom =
      pullback.fst (quarticι false (1 : F) one_ne_zero i ≫ (E (F := F)).hom)
        (quarticι false (1 : F) one_ne_zero j ≫ (E (F := F)).hom) ≫
          quarticι false (1 : F) one_ne_zero i := by
  rw [Scheme.Pullback.openCoverOfLeftRight_f]
  change pullback.map _ _ _ _ _ _ _ _ _ ≫ _ = _
  rw [pullback.map, pullback.lift_fst]
  rfl

lemma cover_snd (i j : ChartIndex.{u}) :
    (prodCover (F := F)).f (i,j) ≫ pullback.snd (E (F := F)).hom (E (F := F)).hom =
      pullback.snd (quarticι false (1 : F) one_ne_zero i ≫ (E (F := F)).hom)
        (quarticι false (1 : F) one_ne_zero j ≫ (E (F := F)).hom) ≫
          quarticι false (1 : F) one_ne_zero j := by
  rw [Scheme.Pullback.openCoverOfLeftRight_f]
  change pullback.map _ _ _ _ _ _ _ _ _ ≫ _ = _
  rw [pullback.map, pullback.lift_snd]
  rfl

lemma map_fst (i j : ChartIndex.{u}) :
    map (F := F) i j ≫ pullback.fst (E (F := F)).hom (E (F := F)).hom =
      Spec.map (CommRingCat.ofHom (leftAlg (F := F) i j).toRingHom) ≫
        quarticι false (1 : F) one_ne_zero i := by
  let e := pullback.congrHom (quarticι_fac false (1 : F) one_ne_zero i)
    (quarticι_fac false (1 : F) one_ne_zero j)
  let d := pullbackSpecIso F (B (F := F) i) (B (F := F) j)
  change ((d.inv ≫ e.inv) ≫ (prodCover (F := F)).f (i,j)) ≫ pullback.fst _ _ = _
  calc
    _ = (d.inv ≫ e.inv) ≫ ((prodCover (F := F)).f (i,j) ≫ pullback.fst _ _) :=
      Category.assoc _ _ _
    _ = (d.inv ≫ e.inv) ≫ (pullback.fst _ _ ≫ quarticι false (1 : F) one_ne_zero i) :=
      congrArg ((d.inv ≫ e.inv) ≫ ·) (cover_fst i j)
    _ = _ := by
      have he := comp_congr_fst (quarticι_fac false (1 : F) one_ne_zero i)
        (quarticι_fac false (1 : F) one_ne_zero j)
      change e.inv ≫ _ = _ at he
      rw [Category.assoc, ← Category.assoc e.inv, he, ← Category.assoc, pullbackSpecIso_inv_fst]
      rfl

lemma map_snd (i j : ChartIndex.{u}) :
    map (F := F) i j ≫ pullback.snd (E (F := F)).hom (E (F := F)).hom =
      Spec.map (CommRingCat.ofHom (rightAlg (F := F) i j).toRingHom) ≫
        quarticι false (1 : F) one_ne_zero j := by
  let e := pullback.congrHom (quarticι_fac false (1 : F) one_ne_zero i)
    (quarticι_fac false (1 : F) one_ne_zero j)
  let d := pullbackSpecIso F (B (F := F) i) (B (F := F) j)
  change ((d.inv ≫ e.inv) ≫ (prodCover (F := F)).f (i,j)) ≫ pullback.snd _ _ = _
  calc
    _ = (d.inv ≫ e.inv) ≫ ((prodCover (F := F)).f (i,j) ≫ pullback.snd _ _) :=
      Category.assoc _ _ _
    _ = (d.inv ≫ e.inv) ≫ (pullback.snd _ _ ≫ quarticι false (1 : F) one_ne_zero j) :=
      congrArg ((d.inv ≫ e.inv) ≫ ·) (cover_snd i j)
    _ = _ := by
      have he := comp_congr_snd (quarticι_fac false (1 : F) one_ne_zero i)
        (quarticι_fac false (1 : F) one_ne_zero j)
      change e.inv ≫ _ = _ at he
      rw [Category.assoc, ← Category.assoc e.inv, he, ← Category.assoc, pullbackSpecIso_inv_snd]
      rfl

end CubicProduct

namespace CubicSwap

variable {F : Type u} [Field F]

abbrev E : Over (Spec (CommRingCat.of F)) := quarticCurve false (1 : F) one_ne_zero
abbrev B (s : F) := quarticChart false (1 : F) s
abbrev D (s : F) := quarticAway false (1 : F) s
abbrev x (s : F) := quarticVar false (1 : F) s 0
abbrev y (s : F) := quarticVar false (1 : F) s 1
abbrev X (s : F) := awayVar false (1 : F) s 0
abbrev Y (s : F) := awayVar false (1 : F) s 1
abbrev J (s : F) := awayInv false (1 : F) s

def swapRing (s s' : F) (h : s' = -s) : B s' →ₐ[F] B s :=
  quarticHom false (1 : F) s' (-x s) (y s) (by
    have h0 : y s ^ 2 = algebraMap F (B s) s * (x s ^ 3 - x s) := by
      simpa [curveScale,curveRhs] using quarticEquation false (1 : F) s
    simp only [curveScale,curveRhs, Bool.false_eq_true, if_false, map_one, one_mul, h, map_neg]
    rw [h0]
    ring)

lemma swapRing_x (s s' : F) (h : s' = -s) : swapRing s s' h (x s') = -x s :=
  quarticHom_var_zero _ _ _ _ _ _

lemma swapRing_y (s s' : F) (h : s' = -s) : swapRing s s' h (y s') = y s :=
  quarticHom_var_one _ _ _ _ _ _

abbrev incAlg (s : F) : B s →ₐ[F] D s := IsScalarTower.toAlgHom F (B s) (D s)

lemma swapRing_isUnit (s s' : F) (h : s' = -s) :
    IsUnit (((incAlg s).comp (swapRing s s' h)) (x s')) := by
  rw [AlgHom.comp_apply, swapRing_x, map_neg]
  exact (IsUnit.of_mul_eq_one (J s) (away_mul_inv false (1 : F) s)).neg

def swapLocalization (s s' : F) (h : s' = -s) : D s' →ₐ[F] D s :=
  IsLocalization.Away.liftAlgHom (S := D s') (f := (incAlg s).comp (swapRing s s' h)) (x s')
    (swapRing_isUnit s s' h)

lemma swapLocalization_comp (s s' : F) (h : s' = -s) :
    (swapLocalization s s' h).comp (incAlg s') = (incAlg s).comp (swapRing s s' h) := by
  ext a
  exact IsLocalization.Away.lift_eq (S := D s') (x s') (swapRing_isUnit s s' h) a

lemma swapLocalization_X (s s' : F) (h : s' = -s) :
    swapLocalization s s' h (X s') = -X s := by
  calc
    _ = incAlg s (swapRing s s' h (x s')) := DFunLike.congr_fun (swapLocalization_comp s s' h) (x s')
    _ = _ := by rw [swapRing_x, map_neg]; rfl

lemma swapLocalization_Y (s s' : F) (h : s' = -s) :
    swapLocalization s s' h (Y s') = Y s := by
  rw [show swapLocalization s s' h (Y s') = incAlg s (swapRing s s' h (y s')) from
    DFunLike.congr_fun (swapLocalization_comp s s' h) (y s')]
  rw [swapRing_y]
  rfl

lemma swapLocalization_J (s s' : F) (h : s' = -s) :
    swapLocalization s s' h (J s') = -J s := by
  have hx : IsUnit (-X s) := (IsUnit.of_mul_eq_one (J s) (away_mul_inv false (1 : F) s)).neg
  apply hx.mul_left_cancel
  have he := congrArg (swapLocalization s s' h) (away_mul_inv false (1 : F) s')
  change swapLocalization s s' h (X s' * J s') = _ at he
  rw [map_mul, swapLocalization_X, map_one] at he
  rw [he, neg_mul_neg]
  exact (away_mul_inv false (1 : F) s).symm

abbrev back (s s' : F) (h : s' = -s) :=
  quarticBack false (1 : F) one_ne_zero s s' h

lemma back_X (s s' : F) (h : s' = -s) : back s s' h (X s') = J s := by
  simpa only [map_one, one_mul] using quarticBack_zero false (1 : F) one_ne_zero s s' h

lemma back_Y (s s' : F) (h : s' = -s) : back s s' h (Y s') = Y s * J s^2 := by
  simpa only [map_one, one_mul] using quarticBack_one false (1 : F) one_ne_zero s s' h

lemma swap_back (s s' : F) (h : s' = -s) (h' : s = -s') :
    (swapLocalization s s' h).comp (back s' s h') =
      (back s s' h).comp (swapLocalization s' s h') := by
  apply IsLocalization.algHom_ext (Submonoid.powers (x s))
  apply quarticHom_ext false (1 : F)
  · change swapLocalization s s' h (back s' s h' (X s)) =
      back s s' h (swapLocalization s' s h' (X s))
    rw [back_X, swapLocalization_J, swapLocalization_X, map_neg, back_X]
  · change swapLocalization s s' h (back s' s h' (Y s)) =
      back s s' h (swapLocalization s' s h' (Y s))
    rw [back_Y, map_mul, map_pow, swapLocalization_Y, swapLocalization_J,
      swapLocalization_Y, back_Y]
    ring

def flipPatch : ∀ i : ChartIndex.{u}, quarticPatch false (1 : F) i ⟶ (E (F := F)).left
  | ⟨false⟩ => Spec.map (CommRingCat.ofHom (swapRing (1 : F) (-1) rfl).toRingHom) ≫
    quarticι false (1 : F) one_ne_zero rightChart
  | ⟨true⟩ => Spec.map (CommRingCat.ofHom (swapRing (-1 : F) 1 (neg_neg (1 : F)).symm).toRingHom) ≫
    quarticι false (1 : F) one_ne_zero leftChart

lemma flipPatch_agree :
    quarticInclusion false (1 : F) one_ne_zero leftChart ≫ flipPatch leftChart =
      quarticInclusion false (1 : F) one_ne_zero rightChart ≫ flipPatch rightChart := by
  let h : (1 : F) = -(-1) := (neg_neg (1 : F)).symm
  let δ := (back (1 : F) (-1) rfl).comp (swapLocalization (-1) 1 h)
  let p := Spec.map (CommRingCat.ofHom δ.toRingHom)
  have hpL : p ≫ quarticInclusion false (1 : F) one_ne_zero leftChart =
      quarticInclusion false (1 : F) one_ne_zero rightChart ≫
        Spec.map (CommRingCat.ofHom (swapRing (-1 : F) 1 h).toRingHom) := by
    change Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (incAlg 1).toRingHom) =
      (Spec.map (CommRingCat.ofHom (back (1 : F) (-1) rfl).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (incAlg (-1)).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (swapRing (-1 : F) 1 h).toRingHom)
    simp only [Category.assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact congrArg (back (1 : F) (-1) rfl)
      (DFunLike.congr_fun (swapLocalization_comp (-1 : F) 1 h) a)
  have hpR : p ≫ quarticInclusion false (1 : F) one_ne_zero rightChart =
      quarticInclusion false (1 : F) one_ne_zero leftChart ≫
        Spec.map (CommRingCat.ofHom (swapRing (1 : F) (-1) rfl).toRingHom) := by
    change Spec.map (CommRingCat.ofHom δ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (back (1 : F) (-1) rfl).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (incAlg (-1)).toRingHom)) =
      Spec.map (CommRingCat.ofHom (incAlg 1).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (swapRing (1 : F) (-1) rfl).toRingHom)
    simp only [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change δ (back (1 : F) (-1) rfl (incAlg (-1) a)) =
      incAlg (1 : F) (swapRing 1 (-1) rfl a)
    have hδ : δ = (swapLocalization (1 : F) (-1) rfl).comp (back (-1) 1 h) :=
      (swap_back (1 : F) (-1) rfl h).symm
    rw [hδ, AlgHom.comp_apply]
    have hc := DFunLike.congr_fun (quarticBack_comp false (1 : F) one_ne_zero (-1) 1 h rfl)
      (incAlg (-1 : F) a)
    change back (-1 : F) 1 h (back (1 : F) (-1) rfl (incAlg (-1) a)) = _ at hc
    rw [hc]
    exact DFunLike.congr_fun (swapLocalization_comp (1 : F) (-1) rfl) a
  change quarticInclusion false (1 : F) one_ne_zero leftChart ≫ (_ ≫ _) =
    quarticInclusion false (1 : F) one_ne_zero rightChart ≫ (_ ≫ _)
  rw [← Category.assoc, ← hpR, ← Category.assoc, ← hpL, Category.assoc, Category.assoc]
  exact congrArg (p ≫ ·) (twoCondition (quarticInclusion false (1 : F) one_ne_zero)).symm

def flip : (E (F := F)).left ⟶ (E (F := F)).left :=
  twoDesc (quarticInclusion false (1 : F) one_ne_zero) flipPatch flipPatch_agree

lemma flip_fac (i : ChartIndex.{u}) : quarticι false (1 : F) one_ne_zero i ≫ flip = flipPatch i :=
  twoι_desc _ _ _ i

end CubicSwap

namespace CubicNeg
open CubicProper
variable {F : Type u} [Field F]

def reflectRing (s : F) : CubicProper.B s →ₐ[F] CubicProper.B s :=
  quarticHom false (1 : F) s (x s) (-y s) (by
    have h : (-y s) ^ 2 = (y s) ^ 2 := by ring
    rw [h]
    exact quarticEquation false (1 : F) s)

lemma reflectRing_x (s : F) : reflectRing s (x s) = x s :=
  quarticHom_var_zero _ _ _ _ _ _

lemma reflectRing_y (s : F) : reflectRing s (y s) = -y s :=
  quarticHom_var_one _ _ _ _ _ _

abbrev inc (s : F) := IsScalarTower.toAlgHom F (CubicProper.B s) (D s)

lemma reflectUnit (s : F) : IsUnit (((inc s).comp (reflectRing s)) (x s)) := by
  rw [AlgHom.comp_apply, reflectRing_x]
  exact IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : F) s)

def reflectLoc (s : F) : D s →ₐ[F] D s :=
  IsLocalization.Away.liftAlgHom (S := D s) (f := (inc s).comp (reflectRing s)) _ (reflectUnit s)

lemma reflectLoc_inc (s : F) (a : CubicProper.B s) :
    reflectLoc s (inc s a) = inc s (reflectRing s a) :=
  IsLocalization.Away.lift_eq (S := D s) (x s) (reflectUnit s) a

lemma reflectLoc_x (s : F) : reflectLoc s (awayVar false (1 : F) s 0) = awayVar false (1 : F) s 0 := by
  rw [show awayVar false (1 : F) s 0 = inc s (x s) from rfl, reflectLoc_inc, reflectRing_x]

lemma reflectLoc_y (s : F) : reflectLoc s (awayVar false (1 : F) s 1) = -awayVar false (1 : F) s 1 := by
  rw [show awayVar false (1 : F) s 1 = inc s (y s) from rfl, reflectLoc_inc, reflectRing_y, map_neg]

lemma reflectLoc_inv (s : F) : reflectLoc s (awayInv false (1 : F) s) = awayInv false (1 : F) s := by
  apply (IsUnit.of_mul_eq_one _ (away_mul_inv false (1 : F) s)).mul_left_cancel
  have h := congrArg (reflectLoc s) (away_mul_inv false (1 : F) s)
  rw [map_mul, reflectLoc_x, map_one] at h
  rw [h, away_mul_inv]

lemma reflectLoc_back (s t : F) (h : t = -s) :
    (reflectLoc s).comp (quarticBack false (1 : F) one_ne_zero s t h) =
    (quarticBack false (1 : F) one_ne_zero s t h).comp (reflectLoc t) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (x t))
  apply quarticHom_ext false (1 : F)
  · change reflectLoc s (quarticBack false (1 : F) one_ne_zero s t h (awayVar false (1 : F) t 0)) =
      quarticBack false (1 : F) one_ne_zero s t h (reflectLoc t (awayVar false (1 : F) t 0))
    simp only [reflectLoc_x, quarticBack_zero, map_one, one_mul, reflectLoc_inv]
  · change reflectLoc s (quarticBack false (1 : F) one_ne_zero s t h (awayVar false (1 : F) t 1)) =
      quarticBack false (1 : F) one_ne_zero s t h (reflectLoc t (awayVar false (1 : F) t 1))
    simp only [reflectLoc_y, quarticBack_one, map_one, one_mul, map_mul, map_pow, reflectLoc_inv, map_neg, neg_mul]

abbrev patch (i : ChartIndex.{u}) : quarticPatch false (1 : F) i ⟶ quarticPatch false (1 : F) i :=
  Spec.map (CommRingCat.ofHom (reflectRing (quarticSign i : F)).toRingHom)

abbrev overlap : quarticOverlap false (1 : F) ⟶ quarticOverlap false (1 : F) :=
  Spec.map (CommRingCat.ofHom (reflectLoc (1 : F)).toRingHom)

lemma patch_agree (i : ChartIndex.{u}) :
    quarticInclusion false (1 : F) one_ne_zero i ≫ patch i =
      overlap ≫ quarticInclusion false (1 : F) one_ne_zero i := by
  obtain ⟨_ | _⟩ := i
  · rw [quarticInclusion, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun a => (reflectLoc_inc (1 : F) a).symm)
  · rw [quarticInclusion]
    simp only [Category.assoc, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    let b := quarticBack false (1 : F) one_ne_zero (1 : F) (-1) rfl
    change b (inc (-1) (reflectRing (-1) a)) = reflectLoc 1 (b (inc (-1) a))
    rw [← reflectLoc_inc]
    exact (DFunLike.congr_fun (reflectLoc_back (1 : F) (-1) rfl) (inc (-1) a)).symm

def reflect : (E (F := F)).left ⟶ (E (F := F)).left :=
  twoDesc (quarticInclusion false (1 : F) one_ne_zero) (fun i => patch i ≫ ι i)
    (by
      change quarticInclusion false (1 : F) one_ne_zero leftChart ≫ (patch leftChart ≫ ι leftChart) =
        quarticInclusion false (1 : F) one_ne_zero rightChart ≫ (patch rightChart ≫ ι rightChart)
      rw [← Category.assoc, patch_agree, ← Category.assoc, patch_agree]
      simp only [Category.assoc]
      exact congrArg (overlap (F := F) ≫ ·)
        (twoCondition (quarticInclusion false (1 : F) one_ne_zero)))

lemma reflect_fac (i : ChartIndex.{u}) : ι (F := F) i ≫ reflect = patch i ≫ ι i :=
  twoι_desc _ _ _ i

lemma reflect_on_chart {A : Type u} [CommRing A] [Algebra F A] (i : ChartIndex.{u})
    (a : chart (F := F) i →ₐ[F] A) :
    fromChart i a ≫ reflect = fromChart i (a.comp (reflectRing (quarticSign (F := F) i))) := by
  unfold fromChart
  rw [Category.assoc, reflect_fac, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma patch_over (i : ChartIndex.{u}) :
    patch (F := F) i ≫ quarticStruct false (1 : F) i = quarticStruct false (1 : F) i := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    ((reflectRing (quarticSign i : F)).comp_algebraMap))

lemma reflect_over : reflect ≫ (E (F := F)).hom = (E (F := F)).hom := by
  apply two_hom_ext (quarticInclusion false (1 : F) one_ne_zero)
  intro i
  change ι i ≫ (reflect ≫ (E (F := F)).hom) = ι i ≫ (E (F := F)).hom
  rw [← Category.assoc, reflect_fac, Category.assoc, quarticι_fac, patch_over]

end CubicNeg

namespace CubicPoints
open CubicProper
variable {F : Type u} [Field F] [CharZero F]

abbrev W (F : Type u) [Field F] : WeierstrassCurve.Affine F := ⟨0,0,0,-1,0⟩

lemma singular_absurd {x y : F} (h : y^2 = x^3-x) (hy : y = 0)
    (hx : 3*x^2 - 1 = 0) : False := by
  have hp : x^3-x=0 := by simpa [hy] using h.symm
  have hh : (2 : F) = 0 := by
    linear_combination -9*x*hp+(3*x^2-2)*hx
  norm_num at hh

lemma nonsingular (x y : F) (h : y^2=x^3-x) : (W F).Nonsingular x y := by
  rw [nonsingular_iff']
  constructor
  · simpa [equation_iff, sub_eq_add_neg] using h
  · by_contra! hn
    obtain ⟨hx,hy⟩ := hn
    simp only [W, zero_mul, mul_zero, add_zero, zero_sub, neg_eq_zero, ← sub_eq_add_neg] at hx hy
    exact singular_absurd h ((mul_eq_zero.mp hy).resolve_left (by norm_num)) hx

lemma equation_of {x y : F} (h : (W F).Nonsingular x y) : y^2=x^3-x := by
  simpa [equation_iff, sub_eq_add_neg] using h.1

def affineCoord (s a b : F) (h : b^2=s*(a^3-a)) : CubicProper.B s →ₐ[F] F :=
  quarticHom false (1 : F) s a b (by simpa [curveScale,curveRhs] using h)

lemma affineCoord_x (s a b : F) (h : b^2=s*(a^3-a)) :
    affineCoord s a b h (CubicProper.x s) = a :=
  quarticHom_var_zero _ _ _ _ _ _

lemma affineCoord_y (s a b : F) (h : b^2=s*(a^3-a)) :
    affineCoord s a b h (CubicProper.y s) = b :=
  quarticHom_var_one _ _ _ _ _ _

lemma affineCoord_eq {s : F} (g : CubicProper.B s →ₐ[F] F) :
    affineCoord s (g (CubicProper.x s)) (g (CubicProper.y s)) (by simpa using CubicProper.equation s g) = g := by
  apply quarticHom_ext false (1 : F)
  · exact affineCoord_x _ _ _ _
  · exact affineCoord_y _ _ _ _

abbrev infinity : CubicProper.B (-1 : F) →ₐ[F] F := affineCoord (-1) 0 0 (by ring)

def toScheme : (W F).Point → (Spec (CommRingCat.of F) ⟶ (E (F := F)).left)
  | .zero => fromChart rightChart infinity
  | .some a b h => fromChart leftChart (affineCoord 1 a b (by simpa using equation_of h))

lemma toScheme_over (p : (W F).Point) : toScheme p ≫ (E (F := F)).hom = 𝟙 _ := by
  have hh (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] F) :
      fromChart i g ≫ (E (F := F)).hom = 𝟙 _ := by
    rw [fromChart_over]
    exact Spec.map_id _
  cases p with
  | zero => exact hh rightChart infinity
  | some a b h => exact hh leftChart _

lemma leftChart_eq (g : chart (F := F) leftChart →ₐ[F] F) :
    fromChart leftChart g =
      toScheme (.some _ _ (nonsingular _ _ (by simpa using CubicProper.equation 1 g))) := by
  change fromChart leftChart g = fromChart leftChart (affineCoord 1 _ _ _)
  rw [affineCoord_eq]

lemma rightChart_eq_zero (g : chart (F := F) rightChart →ₐ[F] F)
    (hx : g (CubicProper.x (-1)) = 0) :
    fromChart rightChart g = toScheme (0 : (W F).Point) := by
  have hy := CubicProper.equation (-1) g
  rw [hx, zero_pow (by decide : 3 ≠ 0), sub_self, mul_zero] at hy
  have hy' : g (CubicProper.y (-1)) = 0 := by
    by_contra hc
    exact pow_ne_zero 2 hc hy
  change fromChart rightChart g = fromChart rightChart infinity
  congr 1
  apply quarticHom_ext false (1 : F)
  · change g (CubicProper.x (-1)) = infinity (CubicProper.x (-1))
    exact hx.trans (affineCoord_x _ _ _ _).symm
  · change g (CubicProper.y (-1)) = infinity (CubicProper.y (-1))
    exact hy'.trans (affineCoord_y _ _ _ _).symm

lemma toScheme_surj (p : Spec (CommRingCat.of F) ⟶ (E (F := F)).left)
    (hp : p ≫ (E (F := F)).hom = 𝟙 _) : ∃ q : (W F).Point, toScheme q = p := by
  obtain ⟨i,g,rfl⟩ := fromChart_exists p (hp.trans (Spec.map_id _).symm)
  obtain ⟨_ | _⟩ := i
  · exact ⟨_, (leftChart_eq g).symm⟩
  · by_cases hx : g (CubicProper.x (-1)) = 0
    · exact ⟨_, (rightChart_eq_zero g hx).symm⟩
    · let hu := isUnit_iff_ne_zero.mpr hx
      have hg := invertChart_same (F := F) rightChart g hu
      exact ⟨_, (leftChart_eq _).symm.trans hg⟩

lemma infinity_distinct (a b : F) (h : (W F).Nonsingular a b) :
    toScheme (0 : (W F).Point) ≠ toScheme (.some a b h) := by
  intro he
  change fromChart rightChart infinity =
    fromChart leftChart (affineCoord 1 a b (by simpa using equation_of h)) at he
  have hu := otherChart_x_unit (by decide : rightChart ≠ leftChart) _ _ he
  exact (isUnit_iff_ne_zero.mp hu) (affineCoord_x _ _ _ _)

lemma toScheme_inj : Function.Injective (toScheme (F := F)) := by
  intro p q h
  cases p with
  | zero =>
    cases q with
    | zero => rfl
    | some x y hn => exact (infinity_distinct x y hn h).elim
  | some x y hn =>
    cases q with
    | zero => exact (infinity_distinct x y hn h.symm).elim
    | some a b hm =>
      change fromChart leftChart (affineCoord 1 x y (by simpa using equation_of hn)) =
        fromChart leftChart (affineCoord 1 a b (by simpa using equation_of hm)) at h
      have h' := fromChart_injective leftChart h
      have hx := DFunLike.congr_fun h' (CubicProper.x (1 : F))
      have hy := DFunLike.congr_fun h' (CubicProper.y (1 : F))
      simp only [affineCoord_x] at hx
      simp only [affineCoord_y] at hy
      subst a b
      rfl

def pointEquiv [IsAlgClosed F] : (W F).Point ≃ PointGroup.P (E (F := F)) :=
  Equiv.ofBijective (fun p => Over.homMk (toScheme p) (toScheme_over p)) ⟨
    fun _ _ h => toScheme_inj (congrArg (fun p : PointGroup.P (E (F := F)) => p.left) h),
    fun p => by
      obtain ⟨q,hq⟩ := toScheme_surj p.left p.w
      refine ⟨q,?_⟩
      apply Over.OverMorphism.ext
      exact hq⟩

lemma invertChart_y {L : Type u} [Field L] [Algebra F L]
    (s s' : F) (h : s' = -s) (g : CubicProper.B s →ₐ[F] L) (hg : IsUnit (g (CubicProper.x s))) :
    invertChart s s' h g hg (CubicProper.y s') = g (CubicProper.y s) * (g (CubicProper.x s))⁻¹ ^ 2 := by
  let l := IsLocalization.Away.liftAlgHom (S := D s) (CubicProper.x s) hg
  change l (quarticBack false (1 : F) one_ne_zero s s' h (awayVar false (1 : F) s' 1)) = _
  rw [quarticBack_one, map_one, one_mul, map_mul, map_pow]
  have hl : ∀ a, l (awayMap false (1 : F) s a) = g a :=
    IsLocalization.Away.lift_eq (S := D s) _ hg
  rw [hl]
  have hj : l (awayInv false (1 : F) s) = (g (CubicProper.x s))⁻¹ := by
    have hi := invertChart_x s s' h g hg
    change l (quarticBack false (1 : F) one_ne_zero s s' h (awayVar false (1 : F) s' 0)) = _ at hi
    rwa [quarticBack_zero, map_one, one_mul] at hi
  rw [hj]

lemma negY (x y : F) : (W F).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, W]

lemma addXY (x w y a : F) :
    (W F).addX x w a = a^2 - (x+w) ∧
    (W F).addY x w y a = a*(x-(a^2-(x+w)))-y := by
  constructor <;> simp [WeierstrassCurve.Affine.addY, negY, W] <;> ring

lemma chord_affine_add {x w y z u v : F}
    (hy : (W F).Nonsingular x y) (hz : (W F).Nonsingular w z)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1))
    (hv : v ≠ 0) :
    ∃ h : (W F).Nonsingular (chordDenom x w u v * v⁻¹^2) (chordNumer x w y u v * v⁻¹^3),
      Point.some x y hy + Point.some w z hz = Point.some _ _ h := by
  have hne : ¬(x = w ∧ y = (W F).negY w z) := by
    rintro ⟨rfl,hneg⟩
    rw [negY] at hneg
    have hnon : z-y = 0 := by
      rw [sub_self,mul_zero,eq_comm] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left hv
    have he : z = y := sub_eq_zero.mp hnon
    subst z
    have hzero : (2 : F)*y = 0 := by linear_combination hneg
    have hd : y = 0 := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
    rw [hd, add_zero, mul_zero, eq_comm] at h₂
    exact singular_absurd (equation_of hy) hd (by
      have h := (mul_eq_zero.mp h₂).resolve_left hv
      linear_combination h)
  have hs : (W F).slope x w y z = u/v := by
    by_cases hx : x = w
    · have hz' : z = y := by
        rw [← hx, sub_self,mul_zero,eq_comm] at h₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hv)
      subst w z
      have hneg : y ≠ (W F).negY x y := fun h => hne ⟨rfl,h⟩
      have hsum : y+y ≠ 0 := by
        rw [negY] at hneg
        exact fun h => hneg (eq_neg_of_add_eq_zero_left h)
      rw [slope_of_Y_ne rfl hneg, negY]
      simp only [W, mul_zero, zero_mul, zero_add, add_zero, sub_zero, sub_neg_eq_add]
      apply (div_eq_div_iff hsum hv).mpr
      linear_combination -h₂
    · have hx' : x-w ≠ 0 := sub_ne_zero.mpr hx
      rw [slope_of_X_ne hx]
      field_simp
      linear_combination h₁
  have hD : (W F).addX x w ((W F).slope x w y z) = chordDenom x w u v * v⁻¹^2 := by
    rw [(addXY x w y _).1, hs]
    unfold chordDenom
    field_simp
  have hN : (W F).addY x w y ((W F).slope x w y z) = chordNumer x w y u v * v⁻¹^3 := by
    rw [(addXY x w y _).2, hs]
    unfold chordNumer chordDenom
    field_simp
    <;> ring
  have he := Point.add_some (h₁ := hy) (h₂ := hz) hne
  have same {a b c d : F} (h : (W F).Nonsingular a b) (ha : a = c) (hb : b = d) :
      ∃ h' : (W F).Nonsingular c d, Point.some a b h = Point.some c d h' := by
    subst c d
    exact ⟨h,rfl⟩
  obtain ⟨h,hh⟩ := same _ hD hN
  exact ⟨h,he.trans hh⟩

lemma chord_zero_add {x w y z u v : F}
    (hy : (W F).Nonsingular x y) (hz : (W F).Nonsingular w z)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1))
    (hv : v = 0) (hD : chordDenom x w u v ≠ 0) :
    Point.some x y hy + Point.some w z hz = 0 := by
  subst v
  have hu : u ≠ 0 := by
    intro h; subst u; simp [chordDenom] at hD
  simp only [zero_mul] at h₁ h₂
  exact Point.add_of_Y_eq (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hu)).symm
    (by rw [negY]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (mul_eq_zero.mp h₂).resolve_left hu))


open Polynomial in
lemma quartic_root [IsAlgClosed F] (x : F) :
    ∃ r : F, (r^2+1)^2 = 4*x*(r^3-r) := by
  let p : F[X] := (X^2+1)^2 - C (4*x)*(X^3-X)
  have hd : p.natDegree = 4 := by
    unfold p
    compute_degree!
  have hp : p.degree ≠ 0 := by
    intro h
    apply_fun WithBot.unbotD 0 at h
    change p.natDegree = 0 at h
    exact (by decide : (4 : ℕ) ≠ 0) (hd.symm.trans h)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p hp
  exact ⟨r,by simpa [Polynomial.IsRoot,p,sub_eq_zero] using hr⟩

lemma half_coordinates [IsAlgClosed F] (x : F) :
    ∃ r s : F, s^2 = r^3-r ∧ 2*s ≠ 0 ∧
      chordDenom r r (3*r^2-1) (2*s) * (2*s)⁻¹^2 = x := by
  obtain ⟨r,hr⟩ := quartic_root x
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (r^3-r) (by decide : 0 < 2)
  have hns : s ≠ 0 := by
    intro h
    have hz : r^3-r = 0 := by rw [← hs,h]; norm_num
    rw [hz,mul_zero] at hr
    have he := eq_zero_of_pow_eq_zero hr
    have he' : (2:F)*r = 0 := by linear_combination r*he-hz
    have h' := (mul_eq_zero.mp he').resolve_left (by norm_num)
    rw [h'] at he
    norm_num at he
  have hv : 2*s ≠ 0 := mul_ne_zero (by norm_num) hns
  refine ⟨r,s,hs,hv,?_⟩
  rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hv)]
  unfold chordDenom
  linear_combination hr - (8*r+4*x)*hs

lemma halves [IsAlgClosed F] (p : (W F).Point) :
    ∃ q : (W F).Point, q+q=p := by
  cases p with
  | zero => exact ⟨0,add_zero _⟩
  | some x y h =>
    obtain ⟨r,s,hs,hv,hx⟩ := half_coordinates x
    let q := Point.some r s (nonsingular _ _ hs)
    obtain ⟨h',hq⟩ := chord_affine_add (nonsingular r s hs) (nonsingular r s hs)
      (u := 3*r^2-1) (v := 2*s) (by ring) (by ring) hv
    obtain ⟨z,hz,hq'⟩ : ∃ z : F, ∃ hz : (W F).Nonsingular x z, q+q = Point.some x z hz := by
      rw [← hx]
      exact ⟨_,h',hq⟩
    have hy : z^2 = y^2 := (equation_of hz).trans (equation_of h).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with he | he
    · subst z
      exact ⟨q,hq'⟩
    · refine ⟨-q,?_⟩
      rw [← neg_add, hq', Point.neg_some, Point.some.injEq, negY, he, neg_neg]
      exact ⟨rfl,rfl⟩

end CubicPoints

namespace CubicPointMaps
open CubicProper CubicPoints
variable {F : Type u} [Field F] [CharZero F]

lemma chart_coords {i : ChartIndex.{u}} {g h : chart (F := F) i →ₐ[F] F}
    (hx : g (x (quarticSign i)) = h (x (quarticSign i)))
    (hy : g (y (quarticSign i)) = h (y (quarticSign i))) :
    fromChart i g = fromChart i h := by
  congr 1
  exact quarticHom_ext false (1 : F) (quarticSign i) g h hx hy

lemma leftChart_coords (g : chart (F := F) leftChart →ₐ[F] F) {a b : F}
    (h : (W F).Nonsingular a b) (hx : g (x 1) = a) (hy : g (y 1) = b) :
    fromChart leftChart g = toScheme (.some a b h) := by
  change fromChart leftChart g = fromChart leftChart (affineCoord 1 a b _)
  exact chart_coords (hx.trans (affineCoord_x _ _ _ _).symm)
    (hy.trans (affineCoord_y _ _ _ _).symm)

lemma rightChart_coords (g : chart (F := F) rightChart →ₐ[F] F) {a b : F}
    (h : (W F).Nonsingular a b) (hx : g (x (-1)) = a⁻¹)
    (hy : g (y (-1)) = b * a⁻¹^2) (ha : a ≠ 0) :
    fromChart rightChart g = toScheme (.some a b h) := by
  let hu : IsUnit (g (x (-1))) := isUnit_iff_ne_zero.mpr (fun e => inv_ne_zero ha (hx.symm.trans e))
  rw [← invertChart_right g hu]
  apply leftChart_coords _ h
  · rw [invertChart_x, hx, inv_inv]
  · rw [invertChart_y, hx, hy, inv_inv]
    field_simp

abbrev torsion : (W F).Point := .some 0 0 (nonsingular 0 0 (by ring))

lemma torsion_add_self : (torsion : (W F).Point) + torsion = 0 :=
  Point.add_of_Y_eq rfl (by rw [CubicPoints.negY, neg_zero])

lemma affine_add_torsion {a b : F} (h : (W F).Nonsingular a b) (ha : a ≠ 0) :
    ∃ h' : (W F).Nonsingular (-a⁻¹) (b*a⁻¹^2),
      Point.some a b h + torsion = Point.some _ _ h' := by
  have he := Point.add_some (W := W F) (h₁ := h)
    (h₂ := nonsingular 0 0 (by ring)) (fun hc => ha hc.1)
  have hs : (W F).slope a 0 b 0 = b/a := by
    rw [slope_of_X_ne ha]
    simp
  have hx : (W F).addX a 0 ((W F).slope a 0 b 0) = -a⁻¹ := by
    rw [(addXY a 0 b _).1, hs]
    field_simp
    linear_combination equation_of h
  have hy : (W F).addY a 0 b ((W F).slope a 0 b 0) = b*a⁻¹^2 := by
    rw [(addXY a 0 b _).2, hs]
    have hc : (b/a)^2-(a+0) = -a⁻¹ := by
      rw [← hs, ← (addXY a 0 b _).1, hx]
    rw [hc]
    field_simp
    <;> ring
  have same {x y z w : F} (h : (W F).Nonsingular x y) (hx : x = z) (hy : y = w) :
      ∃ h' : (W F).Nonsingular z w, Point.some x y h = Point.some z w h' := by
    subst z w
    exact ⟨h,rfl⟩
  obtain ⟨h',hh⟩ := same _ hx hy
  exact ⟨h',he.trans hh⟩

lemma flip_from_left (g : chart (F := F) leftChart →ₐ[F] F) :
    fromChart leftChart g ≫ CubicSwap.flip =
      fromChart rightChart (g.comp (CubicSwap.swapRing 1 (-1) rfl)) := by
  unfold fromChart
  rw [Category.assoc, CubicSwap.flip_fac]
  change _ ≫ (_ ≫ _) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

lemma flip_from_right (g : chart (F := F) rightChart →ₐ[F] F) :
    fromChart rightChart g ≫ CubicSwap.flip =
      fromChart leftChart (g.comp (CubicSwap.swapRing (-1) 1 (neg_neg _).symm)) := by
  unfold fromChart
  rw [Category.assoc, CubicSwap.flip_fac]
  change _ ≫ (_ ≫ _) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

lemma flip_point (p : (W F).Point) :
    toScheme p ≫ CubicSwap.flip = toScheme (p + torsion) := by
  cases p with
  | zero =>
    rw [show (Point.zero : (W F).Point) = 0 from rfl, zero_add]
    change fromChart rightChart infinity ≫ CubicSwap.flip = toScheme torsion
    rw [flip_from_right]
    apply leftChart_coords _ (nonsingular 0 0 (by ring))
    · simp only [AlgHom.comp_apply, CubicSwap.swapRing_x, map_neg]
      change -infinity (x (-1)) = 0
      rw [affineCoord_x, neg_zero]
    · simp only [AlgHom.comp_apply, CubicSwap.swapRing_y]
      exact affineCoord_y _ _ _ _
  | some a b h =>
    let g := affineCoord 1 a b (by simpa using equation_of h)
    change fromChart leftChart g ≫ CubicSwap.flip = _
    rw [flip_from_left]
    let g' := g.comp (CubicSwap.swapRing 1 (-1) rfl)
    change fromChart rightChart g' = _
    have hx : g' (x (-1)) = -a := by
      change g (CubicSwap.swapRing 1 (-1) rfl (x (-1))) = _
      rw [CubicSwap.swapRing_x, map_neg]
      exact congrArg Neg.neg (affineCoord_x _ _ _ _)
    have hy : g' (y (-1)) = b := by
      change g (CubicSwap.swapRing 1 (-1) rfl (y (-1))) = _
      rw [CubicSwap.swapRing_y]
      exact affineCoord_y _ _ _ _
    by_cases ha : a = 0
    · have hb : b = 0 := by
        have hh := equation_of h
        simpa [ha] using hh
      have he : Point.some a b h = (torsion : (W F).Point) := by
        change Point.some a b h = Point.some 0 0 _
        simp only [Point.some.injEq, ha, hb, and_self]
      rw [he, torsion_add_self]
      exact rightChart_eq_zero _ (by rw [hx,ha,neg_zero])
    · obtain ⟨h',hh⟩ := affine_add_torsion h ha
      rw [hh]
      apply rightChart_coords g' h'
      · rw [hx, inv_neg, inv_inv]
      · rw [hy, inv_neg, inv_inv]
        field_simp
        <;> ring
      · exact neg_ne_zero.mpr (inv_ne_zero ha)

lemma reflect_point (p : (W F).Point) :
    toScheme p ≫ CubicNeg.reflect = toScheme (-p) := by
  cases p with
  | zero =>
    change fromChart rightChart infinity ≫ CubicNeg.reflect = toScheme 0
    rw [CubicNeg.reflect_on_chart]
    apply rightChart_eq_zero
    change infinity (CubicNeg.reflectRing (-1) (x (-1))) = 0
    rw [CubicNeg.reflectRing_x]
    exact affineCoord_x _ _ _ _
  | some a b h =>
    rw [Point.neg_some]
    let g := affineCoord 1 a b (by simpa using equation_of h)
    change fromChart leftChart g ≫ CubicNeg.reflect = _
    rw [CubicNeg.reflect_on_chart]
    apply leftChart_coords
    · change g (CubicNeg.reflectRing 1 (x 1)) = a
      rw [CubicNeg.reflectRing_x]
      exact affineCoord_x _ _ _ _
    · change g (CubicNeg.reflectRing 1 (y 1)) = (W F).negY a b
      rw [CubicNeg.reflectRing_y, map_neg, CubicPoints.negY]
      exact congrArg Neg.neg (affineCoord_y _ _ _ _)

end CubicPointMaps

namespace ChordCover

variable {F B : Type u} [Field F] [CommRing B] [Algebra F B]

def rise (x w y z : B) : Bool → B
  | false => z-y
  | true => w^2+x*w+x^2-1

def run (x w y z : B) : Bool → B
  | false => w-x
  | true => z+y

def D (x w y z : B) (i : Bool) := chordDenom x w (rise x w y z i) (run x w y z i)
def N (x w y z : B) (i : Bool) := chordNumer x w y (rise x w y z i) (run x w y z i)

def away (x w y z : B) (i : Bool × Bool) : B :=
  if i.2 then D x w y z i.1 else run x w y z i.1

lemma identities (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) (i : Bool) :
    rise x w y z i * (w-x) = run x w y z i * (z-y) ∧
    rise x w y z i * (z+y) = run x w y z i * (w^2+x*w+x^2-1) := by
  cases i
  · exact ⟨mul_comm _ _, chordRelations x w y z hy hz⟩
  · exact ⟨by simpa [rise,run,mul_comm] using (chordRelations x w y z hy hz).symm, mul_comm _ _⟩

abbrev localRing (x w y z : B) (i : Bool × Bool) := Localization.Away (away x w y z i)

abbrev localMap (x w y z : B) (i : Bool × Bool) :=
  algebraMap B (localRing x w y z i)

def outputX (x w y z : B) (i : Bool × Bool) : localRing x w y z i :=
  let a := localMap x w y z i
  let q := IsLocalization.Away.invSelf (S := localRing x w y z i) (away x w y z i)
  if i.2 then a (run x w y z i.1)^2*q else a (D x w y z i.1)*q^2

def outputY (x w y z : B) (i : Bool × Bool) : localRing x w y z i :=
  let a := localMap x w y z i
  let q := IsLocalization.Away.invSelf (S := localRing x w y z i) (away x w y z i)
  if i.2 then a (N x w y z i.1)*a (run x w y z i.1)*q^2 else a (N x w y z i.1)*q^3

lemma output_eq (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) (i : Bool × Bool) :
    outputY x w y z i ^ 2 =
      (if i.2 then -1 else 1)*(outputX x w y z i ^ 3 - outputX x w y z i) := by
  let a := localMap x w y z i
  let q := IsLocalization.Away.invSelf (S := localRing x w y z i) (away x w y z i)
  let v := run x w y z i.1
  let d := D x w y z i.1
  let n := N x w y z i.1
  have h : n^2 = d^3 - d*v^4 :=
    chordEquation x w y z _ _ hy (identities x w y z hy hz i.1).1
      (identities x w y z hy hz i.1).2
  have ha : a n ^ 2 = a d ^ 3 - a d * a v ^ 4 := by
    simpa only [map_sub, map_mul, map_pow] using congrArg a h
  have hi : a (away x w y z i)*q = 1 := IsLocalization.Away.mul_invSelf (away x w y z i)
  obtain ⟨i,j⟩ := i
  cases j
  · change (a n*q^3)^2 = 1*((a d*q^2)^3-a d*q^2)
    rw [one_mul]
    exact chordAffineEquation (a d) (a n) (a v) q ha hi
  · change (a n*a v*q^2)^2 = (-1)*((a v^2*q)^3-a v^2*q)
    rw [neg_one_mul]
    exact chordReciprocalEquation (a d) (a n) (a v) q ha hi

lemma cover_prime [CharZero F] (x w y z : B) (hy : y^2=x^3-x)
    (p : PrimeSpectrum B) : ∃ i : Bool × Bool, away x w y z i ∉ p.asIdeal := by
  let L := p.asIdeal.ResidueField
  let a := algebraMap B L
  let b := a.comp (algebraMap F B)
  letI : CharZero L := CharZero.of_addMonoidHom b.toAddMonoidHom b.map_one b.injective
  have ha : a y ^ 2 = a x ^ 3 - a x := by
    simpa only [map_pow,map_sub] using congrArg a hy
  have h (i : Bool × Bool) (hi : away (a x) (a w) (a y) (a z) i ≠ 0) :
      away x w y z i ∉ p.asIdeal := by
    rw [← Ideal.ker_algebraMap_residueField p.asIdeal, RingHom.mem_ker]
    obtain ⟨i,j⟩ := i
    cases i <;> cases j <;>
      simpa [a, away, D, chordDenom, rise, run, map_sub, map_pow, map_add, map_mul, map_one] using hi
  rcases chordDomains_cover (a x) (a w) (a y) (a z) ha with h₀ | h₁ | h₂ | h₃
  · exact ⟨(false,false),h _ h₀⟩
  · exact ⟨(false,true),h _ h₁⟩
  · exact ⟨(true,false),h _ h₂⟩
  · exact ⟨(true,true),h _ h₃⟩

def map (x w y z : B) (i : Bool × Bool) : Spec (CommRingCat.of (localRing x w y z i)) ⟶
    Spec (CommRingCat.of B) := Spec.map (CommRingCat.ofHom (localMap x w y z i))

instance (x w y z : B) (i : Bool × Bool) : IsOpenImmersion (map x w y z i) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of B) (away x w y z i)

def cover [CharZero F] (x w y z : B) (hy : y^2=x^3-x) :
    (Spec (CommRingCat.of B)).OpenCover :=
  Scheme.Cover.mkOfCovers (Bool × Bool) (fun i => Spec (CommRingCat.of (localRing x w y z i))) (map x w y z)
    (fun p => by
      obtain ⟨i,hi⟩ := cover_prime (F := F) x w y z hy p
      have e : Set.range (map x w y z i) = (PrimeSpectrum.basicOpen (away x w y z i)).1 :=
        congrArg (fun U : (Spec (CommRingCat.of B)).Opens => U.carrier)
          (Scheme.Hom.opensRange_localizationAway (R := .of B) (away x w y z i))
      have hr : p ∈ Set.range (map x w y z i) := e.symm ▸ hi
      obtain ⟨q,hq⟩ := hr
      exact ⟨i,q,hq⟩) (fun i => inferInstanceAs (IsOpenImmersion (map x w y z i)))

end ChordCover

namespace CubicLocal

variable {F B : Type u} [Field F] [CommRing B] [Algebra F B]
variable (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w)
variable (i : Bool × Bool)

abbrev E := quarticCurve false (1 : F) one_ne_zero
abbrev s (i : Bool × Bool) : F := quarticSign (⟨i.2⟩ : ChartIndex.{u})
abbrev L := ChordCover.localRing x w y z i

instance : Algebra F (L x w y z i) := Algebra.compHom _ (algebraMap F B)

def localAlg : B →ₐ[F] L x w y z i :=
  { (ChordCover.localMap x w y z i) with commutes' := fun _ => rfl }

def chordRing :
    quarticChart false (1 : F) (s i) →ₐ[F] L x w y z i :=
  quarticHom false (1 : F) (s i) (ChordCover.outputX x w y z i) (ChordCover.outputY x w y z i) (by
    obtain ⟨a,b⟩ := i
    cases b
    · simpa [curveScale,curveRhs,s,quarticSign] using
        ChordCover.output_eq x w y z hy hz (a,false)
    · simpa [curveScale,curveRhs,s,quarticSign] using
        ChordCover.output_eq x w y z hy hz (a,true))

lemma chordRing_x :
    chordRing (F := F) x w y z hy hz i (CubicProper.x (s i)) = ChordCover.outputX x w y z i :=
  quarticHom_var_zero _ _ _ _ _ _

lemma chordRing_y :
    chordRing (F := F) x w y z hy hz i (CubicProper.y (s i)) = ChordCover.outputY x w y z i :=
  quarticHom_var_one _ _ _ _ _ _

lemma flipPatch_over (j : ChartIndex.{u}) :
    CubicSwap.flipPatch (F := F) j ≫ (E (F := F)).hom = quarticStruct false (1 : F) j := by
  obtain ⟨_ | _⟩ := j
  · rw [CubicSwap.flipPatch, Category.assoc, quarticι_fac, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (CubicSwap.swapRing (1 : F) (-1) rfl).comp_algebraMap)
  · rw [CubicSwap.flipPatch, Category.assoc, quarticι_fac, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (CubicSwap.swapRing (-1 : F) 1 (neg_neg _).symm).comp_algebraMap)

lemma flip_over : CubicSwap.flip ≫ (E (F := F)).hom = (E (F := F)).hom := by
  apply two_hom_ext (quarticInclusion false (1 : F) one_ne_zero)
  intro j
  change quarticι false (1 : F) one_ne_zero j ≫ (CubicSwap.flip ≫ (E (F := F)).hom) =
    quarticι false (1 : F) one_ne_zero j ≫ (E (F := F)).hom
  rw [← Category.assoc, CubicSwap.flip_fac, flipPatch_over, quarticι_fac]

end CubicLocal

namespace ChordEval
open CubicLocal CubicPointMaps CubicPoints
variable {F B : Type u} [Field F] [CharZero F] [CommRing B] [Algebra F B]

lemma chord_point_aux {x w y z u v : F}
    (hy : (W F).Nonsingular x y) (hz : (W F).Nonsingular w z)
    (h₁ : u*(w-x)=v*(z-y)) (h₂ : u*(z+y)=v*(w^2+x*w+x^2-1))
    (j : ChartIndex.{u}) (g : CubicProper.chart (F := F) j →ₐ[F] F)
    (hx : g (CubicProper.x (quarticSign j)) =
      if j.down then v^2*(chordDenom x w u v)⁻¹ else chordDenom x w u v*v⁻¹^2)
    (hy' : g (CubicProper.y (quarticSign j)) =
      if j.down then chordNumer x w y u v*v*(chordDenom x w u v)⁻¹^2
      else chordNumer x w y u v*v⁻¹^3)
    (hn : (if j.down then chordDenom x w u v else v) ≠ 0) :
    CubicProper.fromChart j g = toScheme (Point.some x y hy + Point.some w z hz) := by
  obtain ⟨_ | _⟩ := j
  · change v ≠ 0 at hn
    obtain ⟨h,hh⟩ := chord_affine_add hy hz h₁ h₂ hn
    rw [hh]
    exact leftChart_coords g h hx hy'
  · change chordDenom x w u v ≠ 0 at hn
    by_cases hv : v = 0
    · rw [chord_zero_add hy hz h₁ h₂ hv hn]
      apply rightChart_eq_zero
      change g (CubicProper.x (-1)) = _ at hx
      simpa [hv] using hx
    · obtain ⟨h,hh⟩ := chord_affine_add hy hz h₁ h₂ hv
      rw [hh]
      apply rightChart_coords g h
      · change g (CubicProper.x (-1)) = v^2*(chordDenom x w u v)⁻¹ at hx
        rw [hx]
        field_simp
      · change g (CubicProper.y (-1)) =
          chordNumer x w y u v*v*(chordDenom x w u v)⁻¹^2 at hy'
        rw [hy']
        field_simp
        <;> ring
      · exact mul_ne_zero hn (pow_ne_zero _ (inv_ne_zero hv))

lemma chord_point (x w y z : B) (hy : y^2=x^3-x) (hz : z^2=w^3-w) (i : Bool × Bool)
    (r : L x w y z i →ₐ[F] F)
    (p q : (W F).Point)
    (hp : ∃ h, p = Point.some ((r.comp (localAlg x w y z i)) x) ((r.comp (localAlg x w y z i)) y) h)
    (hq : ∃ h, q = Point.some ((r.comp (localAlg x w y z i)) w) ((r.comp (localAlg x w y z i)) z) h) :
    CubicProper.fromChart ⟨i.2⟩ (r.comp (chordRing x w y z hy hz i)) = toScheme (p+q) := by
  obtain ⟨hp,rfl⟩ := hp
  obtain ⟨hq,rfl⟩ := hq
  let f := r.comp (localAlg x w y z i)
  let u := ChordCover.rise x w y z i.1
  let v := ChordCover.run x w y z i.1
  let d := chordDenom (f x) (f w) (f u) (f v)
  let n := chordNumer (f x) (f w) (f y) (f u) (f v)
  have hd : f (ChordCover.D x w y z i.1) = d := by
    simp only [ChordCover.D, chordDenom, d, u, v, map_sub, map_add, map_pow, map_mul]
  have hn : f (ChordCover.N x w y z i.1) = n := by
    change f (chordNumer x w y u v) = n
    unfold n chordNumer chordDenom
    simp only [map_sub, map_add, map_mul, map_pow]
  have h₁ : f u*(f w-f x)=f v*(f z-f y) := by
    simpa only [map_mul,map_sub,u,v] using congrArg f (ChordCover.identities x w y z hy hz i.1).1
  have h₂ : f u*(f z+f y)=f v*(f w^2+f x*f w+f x^2-1) := by
    simpa only [map_mul,map_sub,map_add,map_pow,map_one,u,v] using
      congrArg f (ChordCover.identities x w y z hy hz i.1).2
  let q := IsLocalization.Away.invSelf (S := L x w y z i) (ChordCover.away x w y z i)
  have hq' : f (ChordCover.away x w y z i) * r q = 1 := by
    change r (ChordCover.localMap x w y z i (ChordCover.away x w y z i)) * r q = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hq_inv : r q = (f (ChordCover.away x w y z i))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have haway : f (ChordCover.away x w y z i) = if i.2 then d else f v := by
    unfold ChordCover.away
    split <;> first | exact hd | rfl
  have hnon : (if i.2 then d else f v) ≠ 0 := by
    intro h
    rw [haway,h,zero_mul] at hq'
    exact zero_ne_one hq'
  apply chord_point_aux hp hq h₁ h₂
  · rw [AlgHom.comp_apply, chordRing_x]
    unfold ChordCover.outputX
    split <;> rename_i hi
    · rw [map_mul, map_pow]
      change f v^2*r q = _
      rw [hq_inv,haway,if_pos hi]
    · rw [map_mul, map_pow]
      change f (ChordCover.D x w y z i.1)*(r q)^2 = _
      rw [hd,hq_inv,haway,if_neg hi]
  · rw [AlgHom.comp_apply, chordRing_y]
    unfold ChordCover.outputY
    split <;> rename_i hi
    · rw [map_mul, map_mul, map_pow]
      change f (ChordCover.N x w y z i.1)*f v*(r q)^2 = _
      rw [hn,hq_inv,haway,if_pos hi]
    · rw [map_mul, map_pow]
      change f (ChordCover.N x w y z i.1)*(r q)^3 = _
      rw [hn,hq_inv,haway,if_neg hi]
  · exact hnon

end ChordEval

namespace AffinePoints
open PointGroup
variable {F A B : Type u} [Field F] [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]

abbrev spec (F A : Type u) [Field F] [CommRing A] [Algebra F A] : Over (S F) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F A)))

lemma spec_over (g : A →ₐ[F] B) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (spec F A).hom = (spec F B).hom := by
  change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap F A)) = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext g.comp_algebraMap)

def point (g : A →ₐ[F] F) : P (spec F A) :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) ((spec_over g).trans (Spec.map_id _))

def alg (p : P (spec F A)) : A →ₐ[F] F := by
  let e := Spec.preimage p.left
  have he : Spec.map e = p.left := Spec.map_preimage _
  have h : CommRingCat.ofHom (algebraMap F A) ≫ e = 𝟙 (CommRingCat.of F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, he, Spec.map_id]
    exact p.w
  exact { e.hom with commutes' := fun a => congr(($h).hom a) }

lemma point_alg (p : P (spec F A)) : point (alg p) = p := by
  apply Over.OverMorphism.ext
  exact Spec.map_preimage p.left

end AffinePoints

namespace PointGroup
variable {F : Type u} [Field F] [IsAlgClosed F]
variable {T X : Over (S F)} [IsReduced T.left] [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
variable (U : T.left.OpenCover.{v})

abbrev patch (i : U.I₀) : Over (S F) := Over.mk (U.f i ≫ T.hom)
abbrev incl (i : U.I₀) : patch U i ⟶ T := Over.homMk (U.f i) rfl

lemma factor (p : P T) : ∃ (i : U.I₀) (q : P (patch U i)), q ≫ incl U i = p := by
  obtain ⟨i,t,ht⟩ := U.exists_eq (p.left (⊥ : PrimeSpectrum F))
  have hr : Set.range p.left ⊆ Set.range (U.f i) := by
    rintro _ ⟨s,rfl⟩
    have he : s = (⊥ : PrimeSpectrum F) := Subsingleton.elim (α := PrimeSpectrum F) _ _
    exact ⟨t,by simpa only [he] using ht⟩
  let q := IsOpenImmersion.lift (U.f i) p.left hr
  have hq : q ≫ U.f i = p.left := IsOpenImmersion.lift_fac _ _ _
  have hw : q ≫ (patch U i).hom = 𝟙 _ := by
    change q ≫ U.f i ≫ T.hom = _
    rw [← Category.assoc, hq]
    exact p.w
  exact ⟨i, Over.homMk q hw, Over.OverMorphism.ext hq⟩

set_option maxHeartbeats 3000000 in
lemma agree_on_overlap (eval : P T → P X)
    (f : ∀ i : U.I₀, patch U i ⟶ X)
    (hf : ∀ i (q : P (patch U i)), q ≫ f i = eval (q ≫ incl U i))
    (i j : U.I₀) : pullback.fst (U.f i) (U.f j) ≫ (f i).left =
      pullback.snd (U.f i) (U.f j) ≫ (f j).left := by
  let fi := pullback.fst (U.f i) (U.f j)
  let fj := pullback.snd (U.f i) (U.f j)
  let Z : Over (S F) := Over.mk (fi ≫ (patch U i).hom)
  let a : Z ⟶ patch U i := Over.homMk fi rfl
  let b : Z ⟶ patch U j := Over.homMk fj (by
    change fj ≫ U.f j ≫ T.hom = fi ≫ U.f i ≫ T.hom
    rw [← Category.assoc, ← Category.assoc, show fi ≫ U.f i = fj ≫ U.f j from pullback.condition])
  have hab : a ≫ incl U i = b ≫ incl U j := Over.OverMorphism.ext pullback.condition
  haveI : IsReduced Z.left := isReduced_of_isOpenImmersion (fi ≫ U.f i)
  haveI : LocallyOfFiniteType Z.hom := inferInstanceAs
    (LocallyOfFiniteType (fi ≫ U.f i ≫ T.hom))
  have hh : a ≫ f i = b ≫ f j := by
    apply checked_on_points
    intro p
    calc
      p ≫ a ≫ f i = eval ((p ≫ a) ≫ incl U i) := (Category.assoc _ _ _).symm.trans (hf i (p ≫ a))
      _ = eval ((p ≫ b) ≫ incl U j) :=
        congrArg eval ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hab).trans (Category.assoc _ _ _).symm))
      _ = p ≫ b ≫ f j := (hf j (p ≫ b)).symm.trans (Category.assoc _ _ _)
  exact congrArg (fun k : Z ⟶ X => k.left) hh

set_option maxHeartbeats 3000000 in
lemma glue_on_points (eval : P T → P X)
    (f : ∀ i : U.I₀, patch U i ⟶ X)
    (hf : ∀ i (q : P (patch U i)), q ≫ f i = eval (q ≫ incl U i)) :
    ∃ g : T ⟶ X, ∀ p : P T, p ≫ g = eval p := by
  let agree := agree_on_overlap U eval f hf
  let g := U.glueMorphisms (fun i => (f i).left) agree
  have hw : g ≫ X.hom = T.hom := by
    apply U.hom_ext
    intro i
    rw [← Category.assoc, U.ι_glueMorphisms]
    exact (f i).w
  let gg : T ⟶ X := Over.homMk g hw
  refine ⟨gg,?_⟩
  intro p
  obtain ⟨i,q,rfl⟩ := factor U p
  have hi : incl U i ≫ gg = f i := Over.OverMorphism.ext (U.ι_glueMorphisms _ _ _)
  exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hi).trans (hf i q))

end PointGroup

namespace CubicAssembly
open CubicProper CubicPoints CubicPointMaps PointGroup
variable {F : Type u} [Field F] [CharZero F] [IsAlgClosed F]

abbrev T (F : Type u) [Field F] := (E (F := F)) ⊗ (E (F := F))

def translate (b : Bool) (p : (W F).Point) : (W F).Point :=
  if b then p+torsion else p

lemma translate_add (b c : Bool) (p q : (W F).Point) :
    translate (b != c) (translate b p + translate c q) = p+q := by
  cases b <;> cases c
  · rfl
  · change (p+(q+torsion))+torsion = _
    calc
      _ = (p+q)+(torsion+torsion) := by ac_rfl
      _ = _ := by rw [torsion_add_self,add_zero]
  · change ((p+torsion)+q)+torsion = _
    calc
      _ = (p+q)+(torsion+torsion) := by ac_rfl
      _ = _ := by rw [torsion_add_self,add_zero]
  · change (p+torsion)+(q+torsion) = _
    calc
      _ = (p+q)+(torsion+torsion) := by ac_rfl
      _ = _ := by rw [torsion_add_self,add_zero]

def shift (b : Bool) : (E (F := F)).left ⟶ (E (F := F)).left :=
  if b then CubicSwap.flip else 𝟙 _

lemma shift_over (b : Bool) : shift b ≫ (E (F := F)).hom = (E (F := F)).hom := by
  cases b
  · exact Category.id_comp _
  · exact CubicLocal.flip_over

lemma shift_point (b : Bool) (p : (W F).Point) :
    toScheme p ≫ shift b = toScheme (translate b p) := by
  cases b
  · exact Category.comp_id _
  · exact flip_point p

lemma normalized_chart (i : ChartIndex.{u}) (g : chart (F := F) i →ₐ[F] F)
    (p : (W F).Point) (hp : fromChart i g = toScheme p) :
    ∃ h, translate i.down p = Point.some (g (CubicProduct.nx i)) (g (CubicProduct.ny i)) h := by
  have hq : g (CubicProduct.ny i)^2 = g (CubicProduct.nx i)^3-g (CubicProduct.nx i) := by
    simpa only [map_pow,map_sub] using congrArg g (CubicProduct.eqn i)
  let h := nonsingular _ _ hq
  refine ⟨h,toScheme_inj ?_⟩
  rw [← shift_point, ← hp]
  obtain ⟨_ | _⟩ := i
  · change fromChart leftChart g ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact leftChart_coords g h rfl rfl
  · change fromChart rightChart g ≫ CubicSwap.flip = _
    rw [flip_from_right]
    apply leftChart_coords _ h
    · change g (CubicSwap.swapRing (-1) 1 (neg_neg _).symm (x 1)) = g (-x (-1))
      rw [CubicSwap.swapRing_x]
    · change g (CubicSwap.swapRing (-1) 1 (neg_neg _).symm (y 1)) = g (y (-1))
      rw [CubicSwap.swapRing_y]

abbrev productCover : (T F).left.OpenCover := CubicProduct.cover (F := F)

abbrev A (i j : ChartIndex.{u}) := CubicProduct.A (F := F) i j
abbrev x₁ (i j : ChartIndex.{u}) := CubicProduct.x (F := F) i j
abbrev x₂ (i j : ChartIndex.{u}) := CubicProduct.w (F := F) i j
abbrev y₁ (i j : ChartIndex.{u}) := CubicProduct.y (F := F) i j
abbrev y₂ (i j : ChartIndex.{u}) := CubicProduct.z (F := F) i j

set_option maxHeartbeats 1500000 in
def localCover (i j : ChartIndex.{u}) :
    (Spec (CommRingCat.of (A (F := F) i j))).OpenCover :=
  ChordCover.cover (F := F) (B := A (F := F) i j)
    (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j)
    (CubicProduct.eqn_left (F := F) i j)

abbrev localization (i j : ChartIndex.{u}) (t : Bool × Bool) :=
  CubicLocal.L (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j) t

abbrev loc (i j : ChartIndex.{u}) (t : Bool × Bool) :
    A (F := F) i j →ₐ[F] localization (F := F) i j t :=
  CubicLocal.localAlg (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j) t

set_option maxHeartbeats 1000000 in
def ring (i j : ChartIndex.{u}) (t : Bool × Bool) :
    chart (F := F) ⟨t.2⟩ →ₐ[F] localization (F := F) i j t :=
  CubicLocal.chordRing (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j)
    (CubicProduct.eqn_left (F := F) i j) (CubicProduct.eqn_right (F := F) i j) t

abbrev locMap (i j : ChartIndex.{u}) (t : Bool × Bool) :
    Spec (CommRingCat.of (localization (F := F) i j t)) ⟶ Spec (CommRingCat.of (A (F := F) i j)) :=
  Spec.map (CommRingCat.ofHom (loc (F := F) i j t).toRingHom)

set_option maxHeartbeats 1500000 in
def cover : (T F).left.OpenCover :=
  Scheme.Cover.mkOfCovers ((ChartIndex.{u} × ChartIndex.{u}) × (Bool × Bool))
    (fun p => Spec (CommRingCat.of (localization (F := F) p.1.1 p.1.2 p.2)))
    (fun p => locMap (F := F) p.1.1 p.1.2 p.2 ≫ CubicProduct.map (F := F) p.1.1 p.1.2)
    (fun p => by
      obtain ⟨⟨i,j⟩,q,hq⟩ := (productCover (F := F)).exists_eq p
      obtain ⟨t,r,hr⟩ := (localCover (F := F) i j).exists_eq q
      refine ⟨((i,j),t), r, ?_⟩
      change (CubicProduct.map (F := F) i j) (locMap (F := F) i j t r) = p
      change locMap (F := F) i j t r = q at hr
      exact (congrArg (CubicProduct.map (F := F) i j : _ → _) hr).trans hq)
    (fun ⟨⟨i,j⟩,t⟩ => by
      haveI : IsOpenImmersion (locMap (F := F) i j t) := (localCover (F := F) i j).map_prop t
      haveI : IsOpenImmersion (CubicProduct.map (F := F) i j) := (productCover (F := F)).map_prop (i,j)
      exact IsOpenImmersion.comp _ _)

set_option maxHeartbeats 1500000 in
lemma map_base (i j : ChartIndex.{u}) :
    CubicProduct.map (F := F) i j ≫ (T F).hom = (AffinePoints.spec F (A (F := F) i j)).hom := by
  let g := CubicProduct.leftAlg (F := F) i j
  let a : CommRingCat.of F ⟶ CommRingCat.of (chart (F := F) i) :=
    CommRingCat.ofHom (algebraMap F (chart (F := F) i))
  let b : CommRingCat.of (chart (F := F) i) ⟶ CommRingCat.of (A (F := F) i j) :=
    CommRingCat.ofHom g.toRingHom
  let c : CommRingCat.of F ⟶ CommRingCat.of (A (F := F) i j) :=
    CommRingCat.ofHom (algebraMap F (A (F := F) i j))
  change CubicProduct.map (F := F) i j ≫ pullback.fst (E (F := F)).hom (E (F := F)).hom ≫
    (E (F := F)).hom = Spec.map c
  rw [← Category.assoc, CubicProduct.map_fst (F := F) i j, Category.assoc, quarticι_fac]
  change Spec.map b ≫ Spec.map a = Spec.map c
  have h : a ≫ b = c := CommRingCat.hom_ext g.comp_algebraMap
  exact (Spec.map_comp a b).symm.trans (congrArg Spec.map h)

set_option maxHeartbeats 1500000 in
lemma cover_base (i j : ChartIndex.{u}) (t : Bool × Bool) :
    (cover (F := F)).f ⟨(i,j),t⟩ ≫ (T F).hom =
      (AffinePoints.spec F (localization (F := F) i j t)).hom := by
  let a := locMap (F := F) i j t
  let b := CubicProduct.map (F := F) i j
  let c := (T F).hom
  change (a ≫ b) ≫ c = _
  have h := AffinePoints.spec_over (F := F) (A := A (F := F) i j)
    (B := localization (F := F) i j t) (loc (F := F) i j t)
  exact (Category.assoc a b c).trans ((congrArg (a ≫ ·) (map_base (F := F) i j)).trans h)

set_option maxHeartbeats 1500000 in
def localAdd (i j : ChartIndex.{u}) (t : Bool × Bool) :
    PointGroup.patch (cover (F := F)) ⟨(i,j),t⟩ ⟶ E (F := F) := by
  let g := ring (F := F) i j t
  let d := fromChart ⟨t.2⟩ g
  let s := shift (F := F) (i.down != j.down)
  let c := (E (F := F)).hom
  refine Over.homMk (d ≫ s) ?_
  exact (Category.assoc d s c).trans
    ((congrArg (d ≫ ·) (shift_over (F := F) (i.down != j.down))).trans
      ((fromChart_over (F := F) (A := localization (F := F) i j t) ⟨t.2⟩ g).trans
        (cover_base (F := F) i j t).symm))

abbrev pointAdd (p : P (T F)) : P (E (F := F)) :=
  pointEquiv ((pointEquiv (F := F)).symm (p ≫ fst _ _) + (pointEquiv (F := F)).symm (p ≫ snd _ _))

lemma pointEquiv_left (p : (W F).Point) : (pointEquiv (F := F) p).left = toScheme p := rfl

set_option maxHeartbeats 1500000 in
lemma localized_projection (i j k : ChartIndex.{u}) (t : Bool × Bool)
    (r : localization (F := F) i j t →ₐ[F] F)
    (pr : (T F).left ⟶ (E (F := F)).left)
    (g : chart (F := F) k →ₐ[F] A (F := F) i j)
    (hp : CubicProduct.map (F := F) i j ≫ pr = fromChart k g) :
    fromChart k ((r.comp (loc (F := F) i j t)).comp g) =
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫
        locMap (F := F) i j t ≫ CubicProduct.map (F := F) i j ≫ pr := by
  let R : CommRingCat.of (localization (F := F) i j t) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom r.toRingHom
  let L : CommRingCat.of (A (F := F) i j) ⟶ CommRingCat.of (localization (F := F) i j t) :=
    CommRingCat.ofHom (loc (F := F) i j t).toRingHom
  let G : CommRingCat.of (chart (F := F) k) ⟶ CommRingCat.of (A (F := F) i j) :=
    CommRingCat.ofHom g.toRingHom
  let I := CubicProper.ι (F := F) k
  rw [hp]
  change Spec.map (G ≫ L ≫ R) ≫ I = Spec.map R ≫ Spec.map L ≫ Spec.map G ≫ I
  simp only [Spec.map_comp, Category.assoc]

set_option maxHeartbeats 3000000 in
lemma local_eval (i j : ChartIndex.{u}) (t : Bool × Bool)
    (q : P (PointGroup.patch (cover (F := F)) ⟨(i,j),t⟩)) :
    q ≫ localAdd (F := F) i j t = pointAdd (q ≫ incl (cover (F := F)) ⟨(i,j),t⟩) := by
  let q' : P (AffinePoints.spec F (localization (F := F) i j t)) :=
    Over.homMk q.left ((congrArg (q.left ≫ ·) (cover_base (F := F) i j t).symm).trans q.w)
  let r := AffinePoints.alg q'
  have hr : Spec.map (CommRingCat.ofHom r.toRingHom) = q.left :=
    congrArg (fun p : P (AffinePoints.spec F (localization (F := F) i j t)) => p.left)
      (AffinePoints.point_alg q')
  let p := q ≫ incl (cover (F := F)) ⟨(i,j),t⟩
  let p₁ := (pointEquiv (F := F)).symm (p ≫ fst _ _)
  let p₂ := (pointEquiv (F := F)).symm (p ≫ snd _ _)
  have h₁ : fromChart i ((r.comp (loc (F := F) i j t)).comp (CubicProduct.leftAlg (F := F) i j)) = toScheme p₁ := by
    rw [← pointEquiv_left, Equiv.apply_symm_apply]
    let a := locMap (F := F) i j t
    let b := CubicProduct.map (F := F) i j
    let pr := pullback.fst (E (F := F)).hom (E (F := F)).hom
    let g := CubicProduct.leftAlg (F := F) i j
    let m := Spec.map (CommRingCat.ofHom r.toRingHom)
    let l : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (localization (F := F) i j t)) := q.left
    have hb : b ≫ pr = fromChart i g := CubicProduct.map_fst (F := F) i j
    change _ = l ≫ (a ≫ b) ≫ pr
    calc
      _ = m ≫ a ≫ b ≫ pr := localized_projection (F := F) i j i t r pr g hb
      _ = l ≫ a ≫ b ≫ pr := congrArg (· ≫ a ≫ b ≫ pr) hr
      _ = _ := congrArg (l ≫ ·) (Category.assoc a b pr).symm
  have h₂ : fromChart j ((r.comp (loc (F := F) i j t)).comp (CubicProduct.rightAlg (F := F) i j)) = toScheme p₂ := by
    rw [← pointEquiv_left, Equiv.apply_symm_apply]
    let a := locMap (F := F) i j t
    let b := CubicProduct.map (F := F) i j
    let pr := pullback.snd (E (F := F)).hom (E (F := F)).hom
    let g := CubicProduct.rightAlg (F := F) i j
    let m := Spec.map (CommRingCat.ofHom r.toRingHom)
    let l : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (localization (F := F) i j t)) := q.left
    have hb : b ≫ pr = fromChart j g := CubicProduct.map_snd (F := F) i j
    change _ = l ≫ (a ≫ b) ≫ pr
    calc
      _ = m ≫ a ≫ b ≫ pr := localized_projection (F := F) i j j t r pr g hb
      _ = l ≫ a ≫ b ≫ pr := congrArg (· ≫ a ≫ b ≫ pr) hr
      _ = _ := congrArg (l ≫ ·) (Category.assoc a b pr).symm
  have h := ChordEval.chord_point (F := F) (B := A (F := F) i j) (x₁ (F := F) i j) (x₂ (F := F) i j) (y₁ (F := F) i j) (y₂ (F := F) i j)
    (CubicProduct.eqn_left (F := F) i j) (CubicProduct.eqn_right (F := F) i j) t r
    (translate i.down p₁) (translate j.down p₂)
    (normalized_chart i _ p₁ h₁) (normalized_chart j _ p₂ h₂)
  apply Over.OverMorphism.ext
  let g := ring (F := F) i j t
  let d := fromChart ⟨t.2⟩ g
  let b := i.down != j.down
  let s := shift (F := F) b
  change q.left ≫ d ≫ s = toScheme (p₁+p₂)
  calc
    q.left ≫ d ≫ s = (q.left ≫ d) ≫ s := (Category.assoc _ _ _).symm
    _ = (Spec.map (CommRingCat.ofHom r.toRingHom) ≫ d) ≫ s :=
      congrArg (fun l => (l ≫ d) ≫ s) hr.symm
    _ = fromChart ⟨t.2⟩ (r.comp g) ≫ s := congrArg (· ≫ s) (fromChart_comp ⟨t.2⟩ g r)
    _ = toScheme (translate i.down p₁ + translate j.down p₂) ≫ s := congrArg (· ≫ s) h
    _ = toScheme (translate b (translate i.down p₁ + translate j.down p₂)) := shift_point b _
    _ = toScheme (p₁+p₂) := congrArg toScheme (translate_add i.down j.down p₁ p₂)

set_option maxHeartbeats 3000000 in
lemma multiplication [Smooth (E (F := F)).hom] [IsProper (E (F := F)).hom]
    [GeometricallyIntegral (E (F := F)).hom] :
    ∃ mu : T F ⟶ E (F := F), ∀ p : P (T F), p ≫ mu = pointAdd p := by
  haveI : IsIntegral (E (F := F)).left := GeometricallyIntegral.isIntegral_of_subsingleton (E (F := F)).hom
  haveI : IsLocallyNoetherian (E (F := F)).left := LocallyOfFiniteType.isLocallyNoetherian (E (F := F)).hom
  haveI : IsIntegral (T F).left := inferInstanceAs (IsIntegral
    (pullback (E (F := F)).hom (E (F := F)).hom))
  haveI : Smooth (T F).hom := smooth_tensor
  refine glue_on_points (T := T F) (X := E (F := F)) (cover (F := F)) (pointAdd (F := F))
    (fun ⟨⟨i,j⟩,t⟩ => localAdd (F := F) i j t) ?_
  rintro ⟨⟨i,j⟩,t⟩ q
  exact local_eval (F := F) i j t q

open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 2000000 in
lemma group_exists [Smooth (E (F := F)).hom] [IsProper (E (F := F)).hom]
    [GeometricallyIntegral (E (F := F)).hom] :
    ∃ G : CommGrp (Over (Spec (CommRingCat.of F))), ∃ h : G.X = E (F := F),
      (∀ p : P G.X, ∃ q : P G.X, q * q = p) ∧
      ∃ e : P G.X ≃ (W F).Point, (∀ p : P G.X, e p⁻¹ = -e p) ∧
        ∀ p : P G.X, pointEquiv (e p) = p ≫ eqToHom h := by
  obtain ⟨mu,hmu⟩ := multiplication (F := F)
  let nu : E (F := F) ⟶ E (F := F) := Over.homMk CubicNeg.reflect CubicNeg.reflect_over
  let e := (pointEquiv (F := F)).symm
  have hmul (p : P (T F)) : e (p ≫ mu) = e (p ≫ fst _ _) + e (p ≫ snd _ _) := by
    rw [hmu]
    exact e.apply_symm_apply _
  have hinv (p : P (E (F := F))) : e (p ≫ nu) = -e p := by
    apply (pointEquiv (F := F)).injective
    rw [show (pointEquiv (F := F)) (e (p ≫ nu)) = p ≫ nu from Equiv.apply_symm_apply _ _]
    apply Over.OverMorphism.ext
    have h := reflect_point (e p)
    rw [← pointEquiv_left, Equiv.apply_symm_apply] at h
    exact h
  refine ⟨from_additive_group e mu nu hmul hinv,rfl,?_,e,hinv,
    fun p ↦ ((pointEquiv (F := F)).apply_symm_apply p).trans (Category.comp_id p).symm⟩
  intro p
  obtain ⟨q,hq⟩ := halves (e p)
  refine ⟨e.symm q,?_⟩
  change CartesianMonoidalCategory.lift (e.symm q) (e.symm q) ≫ mu = p
  apply e.injective
  rw [hmul,lift_fst,lift_snd,Equiv.apply_symm_apply,hq]

end CubicAssembly

end

end

open OMA.S_mo_431327

open scoped CategoryTheory.MonObj in
theorem exists_cubic :
    ∃ E : CommGrp Space, ∃ h : E.X = CubicBase.C ℂ, IsAbelianVariety E ∧ HasHalves E ∧
      ∃ e : (OMA.S_mo_431327.Point ⟶ E.X) ≃ (CubicPoints.W ℂ).Point,
        (∀ p, e p⁻¹ = -e p) ∧ ∀ p, CubicPoints.pointEquiv (e p) = p ≫ eqToHom h := by
  letI : Smooth (CubicBase.C ℂ).hom := cubic_smooth
  letI : IsProper (CubicBase.C ℂ).hom := CubicProper.cubic_proper
  letI : GeometricallyIntegral (CubicBase.C ℂ).hom := CubicGeometry.geometricallyIntegral
  obtain ⟨E,hE,hh,e,he,hc⟩ := CubicAssembly.group_exists (F := ℂ)
  refine ⟨E,hE,?_,hh,e,he,hc⟩
  unfold IsAbelianVariety
  rw [hE]
  exact ⟨CubicGeometry.integral, inferInstance, inferInstance⟩

end QuadraticProjection.Elliptic
end

section

namespace QuadraticProjection.Pencils

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

namespace Quartic

def value (p : Quartic) (z : ℂ) : ℂ :=
  p.a + p.b*z + p.c*z^2 + p.d*z^3 + p.e*z^4

def deriv (p : Quartic) : Quartic := ⟨p.b,2*p.c,3*p.d,4*p.e,0⟩

def constant (p : Quartic) : Bool :=
  p.a != 0 && p.b == 0 && p.c == 0 && p.d == 0 && p.e == 0

theorem not_root {p : Quartic} (h : p.constant) (z : ℂ) : p.value z ≠ 0 := by
  rcases p with ⟨a,b,c,d,e⟩
  simp [constant] at h
  obtain ⟨⟨⟨⟨ha,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  simpa [value] using ha

def eliminate (p q : Quartic) : Quartic :=
  ⟨p.a*q.b-q.a*p.b,p.a*q.c-q.a*p.c,p.a*q.d-q.a*p.d,p.a*q.e-q.a*p.e,0⟩

theorem eliminate_value (p q : Quartic) (z : ℂ) :
    z * (eliminate p q).value z = p.a * q.value z - q.a * p.value z := by
  simp only [eliminate,value,Int.cast_sub,Int.cast_mul,Int.cast_zero]
  ring

theorem eliminate_root {p q : Quartic} {z : ℂ} (hz : z ≠ 0)
    (hp : p.value z = 0) (hq : q.value z = 0) :
    (eliminate p q).value z = 0 := by
  apply (mul_eq_zero.mp _).resolve_left hz
  rw [eliminate_value,hp,hq,mul_zero,mul_zero,sub_self]

def separate : ℕ → Quartic → Quartic → Bool
  | 0, p, q => p.constant || q.constant
  | n+1, p, q =>
    let l := eliminate p q
    p.constant || q.constant || separate n l (eliminate p l)

theorem separate_sound (n : ℕ) (p q : Quartic) (h : separate n p q)
    {z : ℂ} (hz : z ≠ 0) (hp : p.value z = 0) (hq : q.value z = 0) : False := by
  induction n generalizing p q with
  | zero =>
    simp only [separate, Bool.or_eq_true] at h
    exact h.elim (fun h ↦ not_root h z hp) (fun h ↦ not_root h z hq)
  | succ n ih =>
    simp only [separate, Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact not_root h z hp
    · exact not_root h z hq
    · have hl := eliminate_root hz hp hq
      exact ih _ _ h hl (eliminate_root hz hp hl)

def disjoint (p q : Quartic) : Bool := (p.a != 0) && separate 4 p q

theorem disjoint_sound {p q : Quartic} (h : disjoint p q) (z : ℂ) (hp : p.value z = 0) :
    q.value z ≠ 0 := by
  simp only [disjoint,Bool.and_eq_true,bne_iff_ne] at h
  have hz : z ≠ 0 := by
    intro he
    subst z
    exact h.1 (by simpa [value] using hp)
  exact separate_sound _ _ _ h.2 hz hp

end Quartic

structure Binary where
  a : ℤ
  b : ℤ
  c : ℤ

def Binary.value (p : Binary) (z : ℂ) : ℂ := p.a + p.b*z + p.c*z^2

def Binary.slope (p : Binary) (z : ℂ) : ℂ := p.b + 2*p.c*z

def multiply (p q : Binary) : Quartic :=
  ⟨p.a*q.a,p.a*q.b+p.b*q.a,p.a*q.c+p.b*q.b+p.c*q.a,p.b*q.c+p.c*q.b,p.c*q.c⟩

def difference (p q : Quartic) : Quartic := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d,p.e-q.e⟩

structure Graph where
  n : Binary
  d : Binary

def determinant (p q : Graph) : Quartic :=
  difference (multiply p.n q.d) (multiply q.n p.d)

theorem determinant_value (p q : Graph) (z : ℂ) :
    (determinant p q).value z = p.n.value z * q.d.value z - q.n.value z * p.d.value z := by
  simp only [determinant,difference,multiply,Binary.value,Quartic.value]
  push_cast
  ring

theorem determinant_deriv (p q : Graph) (z : ℂ) :
    (determinant p q).deriv.value z =
      p.n.slope z * q.d.value z + p.n.value z * q.d.slope z -
      (q.n.slope z * p.d.value z + q.n.value z * p.d.slope z) := by
  simp only [determinant,difference,multiply,Binary.value,Binary.slope,Quartic.value,Quartic.deriv]
  push_cast
  ring

inductive Level where
  | inf
  | zero
  | pos
  | neg
  deriving DecidableEq

def Level.num : Level → ℤ
  | inf => 5
  | zero => 11
  | pos => 16
  | neg => 6

def Level.den : Level → ℤ
  | inf => 1
  | zero => 2
  | pos => 3
  | neg => 1

inductive Pencil where
  | base
  | first
  | second
  | third
  deriving DecidableEq

def graph (i : Pencil) (t : Level) : Graph :=
  let n := t.num
  let d := t.den
  match i with
  | .base => ⟨⟨n,0,0⟩,⟨d,0,0⟩⟩
  | .first => ⟨⟨n,0,0⟩,⟨0,d,0⟩⟩
  | .second => ⟨⟨2*n,-d,2*n⟩,⟨n,-d,n⟩⟩
  | .third => ⟨⟨3*n,-d,6*n⟩,⟨n,-d,2*n⟩⟩

def allLevels (P : Level → Bool) : Bool := P .inf && P .zero && P .pos && P .neg

theorem allLevels_sound {P : Level → Bool} (h : allLevels P) (i : Level) : P i := by
  simp only [allLevels, Bool.and_eq_true] at h
  cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def simplePair (i j : Pencil) : Bool :=
  allLevels fun b ↦ allLevels fun c ↦
    let p := determinant (graph i b) (graph j c)
    p.disjoint p.deriv

def noTriple (i j k : Pencil) : Bool :=
  allLevels fun b ↦ allLevels fun c ↦ allLevels fun d ↦
    (determinant (graph i b) (graph k d)).disjoint (determinant (graph i b) (graph j c))

end QuadraticProjection.Pencils
end

section
namespace QuadraticProjection.Pencils

inductive Earlier : Pencil → Pencil → Prop where
  | p01 : Earlier .base .first
  | p02 : Earlier .base .second
  | p03 : Earlier .base .third
  | p12 : Earlier .first .second
  | p13 : Earlier .first .third
  | p23 : Earlier .second .third

set_option maxHeartbeats 3000000 in
theorem test_pairs {i j : Pencil} (h : Earlier i j) : simplePair i j := by
  cases h <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem test_triples {i j k : Pencil} (h₁ : Earlier i j) (h₂ : Earlier j k) :
    noTriple i j k := by
  cases h₁ <;> cases h₂ <;> decide +kernel

def cross (i j : Pencil) (b c : Level) := determinant (graph i b) (graph j c)

theorem simple_cross {i j : Pencil} (h : Earlier i j) (b c : Level) (z : ℂ)
    (hz : (cross i j b c).value z = 0) : (cross i j b c).deriv.value z ≠ 0 := by
  have ht := allLevels_sound (allLevels_sound (test_pairs h) b) c
  exact Quartic.disjoint_sound ht z hz

theorem no_triple_cross {i j k : Pencil} (h₁ : Earlier i j) (h₂ : Earlier j k)
    (b c d : Level) (z : ℂ) (hij : (cross i j b c).value z = 0)
    (hik : (cross i k b d).value z = 0) : False := by
  have ht := allLevels_sound (allLevels_sound (allLevels_sound (test_triples h₁ h₂) b) c) d
  exact Quartic.disjoint_sound ht z hik hij

def onGraph (i : Pencil) (b : Level) (u v z : ℂ) : Prop :=
  (graph i b).n.value z * v = (graph i b).d.value z * u

theorem det_onGraph {i j : Pencil} {b c : Level} {u v z : ℂ} (hne : u ≠ 0 ∨ v ≠ 0)
    (hi : onGraph i b u v z) (hj : onGraph j c u v z) :
    (cross i j b c).value z = 0 := by
  unfold onGraph at hi hj
  rw [cross,determinant_value]
  rcases hne with hu | hv
  · apply (mul_eq_zero.mp _).resolve_left hu
    linear_combination (graph j c).n.value z * hi - (graph i b).n.value z * hj
  · apply (mul_eq_zero.mp _).resolve_left hv
    linear_combination (graph j c).d.value z * hi - (graph i b).d.value z * hj

theorem transverse {i j : Pencil} {b c : Level} {u v z : ℂ} (h : Earlier i j)
    (hne : u ≠ 0 ∨ v ≠ 0) (hi : onGraph i b u v z) (hj : onGraph j c u v z) :
    (graph i b).n.slope z * (graph j c).d.value z +
      (graph i b).n.value z * (graph j c).d.slope z ≠
    (graph j c).n.slope z * (graph i b).d.value z +
      (graph j c).n.value z * (graph i b).d.slope z := by
  have H := simple_cross h b c z (det_onGraph hne hi hj)
  rwa [cross,determinant_deriv, Ne, sub_eq_zero] at H

theorem no_triple {i j k : Pencil} {b c d : Level} {u v z : ℂ}
    (h₁ : Earlier i j) (h₂ : Earlier j k) (hne : u ≠ 0 ∨ v ≠ 0)
    (hi : onGraph i b u v z) (hj : onGraph j c u v z) (hk : onGraph k d u v z) :
    False :=
  no_triple_cross h₁ h₂ b c d z (det_onGraph hne hi hj) (det_onGraph hne hi hk)

noncomputable def infinity (i : Pencil) (b : Level) : ℂ :=
  match i with
  | .base => b.num / (b.den : ℂ)
  | .first => 0
  | .second => 2
  | .third => 3

theorem disjoint_at_infinity {i j : Pencil} (h : Earlier i j) (b c : Level) :
    infinity i b ≠ infinity j c := by
  cases h <;> cases b <;> norm_num [infinity,Level.num,Level.den]

theorem graph_regular (i : Pencil) (b : Level) (z : ℂ) :
    (graph i b).n.value z ≠ 0 ∨ (graph i b).d.value z ≠ 0 := by
  have hb : (b.den : ℂ) ≠ 0 := by cases b <;> norm_num [Level.den]
  have hn : (b.num : ℂ) ≠ 0 := by cases b <;> norm_num [Level.num]
  by_contra! hh
  obtain ⟨h,g⟩ := hh
  cases i <;> simp only [graph, Binary.value] at h g <;> push_cast at h g
  · exact hn (by simpa using h)
  · exact hn (by simpa using h)
  · have hz : (b.den : ℂ)*z = 0 := by linear_combination h - 2*g
    exact hn (by simpa [(mul_eq_zero.mp hz).resolve_left hb] using g)
  · have hz : (b.den : ℂ)*z = 0 := by linear_combination h/2 - 3*g/2
    exact hn (by simpa [(mul_eq_zero.mp hz).resolve_left hb] using g)

end QuadraticProjection.Pencils
end

section
noncomputable section
namespace QuadraticProjection.Pencils

instance : Finite Pencil := by
  let f : Fin 4 → Pencil := ![.base,.first,.second,.third]
  apply Finite.of_surjective f
  intro i
  cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

instance : Finite Level := by
  let f : Fin 4 → Level := ![.inf,.zero,.pos,.neg]
  apply Finite.of_surjective f
  intro i
  cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

open Polynomial in
theorem finite_roots (p : Quartic) (ha : p.a ≠ 0) :
    {z | p.value z = 0}.Finite := by
  let Q : ℂ[X] := C (p.a : ℂ) + C (p.b : ℂ)*X + C (p.c : ℂ)*X^2 +
    C (p.d : ℂ)*X^3 + C (p.e : ℂ)*X^4
  have he (z : ℂ) : Q.eval z = p.value z := by simp [Q,Quartic.value]
  have h : Q ≠ 0 := by
    intro h
    have h₀ := he 0
    simp [h, Quartic.value] at h₀
    exact ha (by exact_mod_cast h₀.symm)
  apply Q.roots.toFinset.finite_toSet.subset
  intro z hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h, Polynomial.IsRoot.def, he]
  exact hz

theorem finite_cross {i j : Pencil} (hij : Earlier i j) (b c : Level) :
    {z | (cross i j b c).value z = 0}.Finite := by
  have ht := allLevels_sound (allLevels_sound (test_pairs hij) b) c
  apply finite_roots
  simp only [Quartic.disjoint,Bool.and_eq_true,bne_iff_ne] at ht
  exact ht.1

def wronskian (p : Graph) : Quartic :=
  difference (multiply ⟨p.n.b,2*p.n.c,0⟩ p.d) (multiply ⟨p.d.b,2*p.d.c,0⟩ p.n)

theorem wronskian_value (p : Graph) (z : ℂ) : (wronskian p).value z =
    p.n.slope z * p.d.value z - p.d.slope z * p.n.value z := by
  simp only [wronskian,difference,multiply,Binary.value,Binary.slope,Quartic.value]
  push_cast
  ring

theorem finite_vertical (i : Pencil) (hi : i ≠ .base) (b : Level) :
    {z | (wronskian (graph i b)).value z = 0}.Finite := by
  apply finite_roots
  cases i <;> cases b <;> first | exact (hi rfl).elim | decide +kernel

abbrev Line := Option ℂ
abbrev Quadric := Line × Line

def ratio (a b : ℂ) : Line := if b = 0 then none else some (a/b)

def branchPoint (i : Pencil) (b : Level) (z : ℂ) : Quadric :=
  (ratio ((graph i b).n.value z) ((graph i b).d.value z),some z)

def nodes : Set Quadric :=
  {(some 0,none),(none,some 0),(some 2,some 0),(some 2,none),(some 3,some 0),(some 3,none)}
    ∪ (fun z : ℂ ↦ (some 1,some z)) '' {z | 1+z^2 = 0}
    ∪ (fun z : ℂ ↦ (some 1,some z)) '' {z | 1+2*z^2 = 0}

theorem nodes_finite : nodes.Finite := by
  have h₁ := finite_roots ⟨1,0,1,0,0⟩ (by decide)
  have h₂ := finite_roots ⟨1,0,2,0,0⟩ (by decide)
  simp [Quartic.value] at h₁ h₂
  unfold nodes
  exact (Set.Finite.union (by simp) (h₁.image _)).union (h₂.image _)

def exceptional : Set Quadric :=
  nodes ∪
  (⋃ (i : Pencil) (b : Level), {(some (infinity i b),none)}) ∪
  (⋃ (i : Pencil) (_ : i ≠ .base) (b : Level),
    branchPoint i b '' {z | (wronskian (graph i b)).value z = 0}) ∪
  (⋃ (i : Pencil) (j : Pencil) (_ : Earlier i j) (b : Level) (c : Level),
    branchPoint i b '' {z | (cross i j b c).value z = 0})

theorem exceptional_finite : exceptional.Finite := by
  unfold exceptional
  refine ((nodes_finite.union ?_).union ?_).union ?_
  · exact Set.finite_iUnion fun i ↦ Set.finite_iUnion fun b ↦ Set.finite_singleton _
  · refine Set.finite_iUnion fun i ↦ Set.finite_iUnion fun hi ↦ Set.finite_iUnion fun b ↦ ?_
    exact (finite_vertical i hi b).image _
  · refine Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ Set.finite_iUnion fun h ↦
      Set.finite_iUnion fun b ↦ Set.finite_iUnion fun c ↦ ?_
    exact (finite_cross h b c).image _

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry OMA.S_mo_431327
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Pencils

def shift (c : ℂ) (x : Line) : Line := Option.map (fun z ↦ z+c) x

def invert : Line → Line
  | none => some 0
  | some z => if z = 0 then none else some z⁻¹

theorem invert_twice (x : Line) : invert (invert x) = x := by
  cases x with
  | none => simp [invert]
  | some z =>
    by_cases h : z = 0
    · simp [h,invert]
    · simp [h,invert]

theorem shift_bijective (c : ℂ) : Function.Bijective (shift c) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨shift (-c),?_,?_⟩
  · intro x
    cases x <;> simp [shift]
  · intro x
    cases x <;> simp [shift]

def coordinate (x : Line) : Line := shift 5 (invert (shift 2 x))

theorem coordinate_bijective : Function.Bijective coordinate :=
  (shift_bijective 5).comp ((Function.Involutive.bijective invert_twice).comp (shift_bijective 2))

def branchValue (b : Level) : Line := some (b.num / (b.den : ℂ))

def torsion : Level → Line
  | .inf => none
  | .zero => some 0
  | .pos => some 1
  | .neg => some (-1)

theorem coordinate_branch (b : Level) : coordinate (torsion b) = branchValue b := by
  cases b <;> norm_num [torsion,coordinate,shift,invert,branchValue,Level.num,Level.den]

structure DoubleCover (E : CommGrp Space) where
  q : (Point ⟶ E.X) → Line
  onto : Function.Surjective q
  identifies : ∀ p r, q p = q r ↔ p = r ∨ p = r⁻¹
  ramification : ∀ p, p⁻¹ = p ↔ ∃ b : Level, q p = branchValue b

variable {E : CommGrp Space}

theorem DoubleCover.sheets (Q : DoubleCover E) (t : Line) : (Q.q ⁻¹' {t}).Finite := by
  obtain ⟨r,rfl⟩ := Q.onto t
  apply (Set.finite_singleton r⁻¹).insert r |>.subset
  intro p hp
  exact (Q.identifies p r).mp hp

theorem DoubleCover.nontrivial (Q : DoubleCover E) : Nontrivial (Point ⟶ E.X) := by
  obtain ⟨p,hp⟩ := Q.onto none
  obtain ⟨r,hr⟩ := Q.onto (some 0)
  exact ⟨p,r,fun h ↦ by rw [h,hr] at hp; contradiction⟩

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection

abbrev product (E A : CommGrp Space) : CommGrp Space := ⟨E.X ⊗ A.X⟩

theorem product_abelian {E A : CommGrp Space} (hE : IsAbelianVariety E)
    (hgeo : GeometricallyIntegral E.X.hom) (hA : IsAbelianVariety A) :
    IsAbelianVariety (product E A) := by
  obtain ⟨hI, hS, hP⟩ := hE
  obtain ⟨hI', hS', hP'⟩ := hA
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  change IsIntegral (pullback E.X.hom A.X.hom) ∧
    Smooth (pullback.fst E.X.hom A.X.hom ≫ E.X.hom) ∧
    IsProper (pullback.fst E.X.hom A.X.hom ≫ E.X.hom)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

abbrev fourthPower (E : CommGrp Space) : CommGrp Space := product E (product E (product E E))

theorem fourthPower_abelian {E : CommGrp Space} (hE : IsAbelianVariety E)
    (hgeo : GeometricallyIntegral E.X.hom) : IsAbelianVariety (fourthPower E) :=
  product_abelian hE hgeo (product_abelian hE hgeo (product_abelian hE hgeo hE))

end QuadraticProjection
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection

variable {T U : Space} (E : CommGrp Space)

def coord : Fin 4 → ((fourthPower E).X ⟶ E.X) :=
  ![fst _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _ ≫ fst _ _,
    snd _ _ ≫ snd _ _ ≫ snd _ _]

def pack (f : Fin 4 → (T ⟶ E.X)) : T ⟶ (fourthPower E).X :=
  lift (f 0) (lift (f 1) (lift (f 2) (f 3)))

theorem coord_hom (i : Fin 4) : IsMonHom (coord E i) := by
  fin_cases i
  · exact inferInstanceAs (IsMonHom (fst E.X (E.X ⊗ E.X ⊗ E.X)))
  · exact inferInstanceAs (IsMonHom (snd E.X (E.X ⊗ E.X ⊗ E.X) ≫ fst E.X (E.X ⊗ E.X)))
  · exact inferInstanceAs (IsMonHom (snd E.X (E.X ⊗ E.X ⊗ E.X) ≫ snd E.X (E.X ⊗ E.X) ≫ fst E.X E.X))
  · exact inferInstanceAs (IsMonHom (snd E.X (E.X ⊗ E.X ⊗ E.X) ≫ snd E.X (E.X ⊗ E.X) ≫ snd E.X E.X))

theorem pack_coord (f : Fin 4 → (T ⟶ E.X)) (i : Fin 4) : pack E f ≫ coord E i = f i := by
  fin_cases i <;> simp [pack, coord]

theorem pack_ext (f g : T ⟶ (fourthPower E).X)
    (h : ∀ i, f ≫ coord E i = g ≫ coord E i) : f = g := by
  apply CartesianMonoidalCategory.hom_ext
  · exact h 0
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact h 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc]
    exact h 2
  · simp only [Category.assoc]
    exact h 3

theorem pack_precomp (g : U ⟶ T) (f : Fin 4 → (T ⟶ E.X)) :
    g ≫ pack E f = pack E (fun i ↦ g ≫ f i) := by
  simp only [pack, comp_lift]

end QuadraticProjection
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection

variable {X T : Space} {E B : CommGrp Space}

def constant (T : Space) {Y : Space} (y : Point ⟶ Y) : T ⟶ Y := toUnit T ≫ y

theorem eval_constant {Y : Space} (x : Point ⟶ T) (y : Point ⟶ Y) :
    x ≫ constant T y = y := by
  unfold constant
  rw [← Category.assoc, show x ≫ toUnit T = 𝟙 Point from Subsingleton.elim _ _,Category.id_comp]

theorem pre_constant {Y : Space} (x : X ⟶ T) (y : Point ⟶ Y) :
    x ≫ constant T y = constant X y := by
  simp only [constant, comp_toUnit_assoc]

structure Axes (a : X ⟶ (fourthPower E).X) where
  s : Fin 4 → (E.X ⟶ X)
  section_eq : ∀ i, s i ≫ a ≫ coord E i = 𝟙 _
  other : ∀ i j, j ≠ i → ∃ b : Point ⟶ E.X, s i ≫ a ≫ coord E j = constant E.X b

variable {a : X ⟶ (fourthPower E).X}

def replaceCoord (E : CommGrp Space) (i : Fin 4) :
    (fourthPower E).X ⊗ E.X ⟶ (fourthPower E).X :=
  pack E (fun j ↦ if j = i then snd _ _ else fst _ _ ≫ coord E j)

theorem replaceCoord_at (i j : Fin 4) (x : Point ⟶ (fourthPower E).X) (z : Point ⟶ E.X) :
    lift x z ≫ replaceCoord E i ≫ coord E j = if j = i then z else x ≫ coord E j := by
  rw [replaceCoord, pack_coord]
  split <;> simp

theorem Axes.replace_section (S : Axes a) (i : Fin 4) (z : Point ⟶ E.X) :
    lift ((1 : Point ⟶ E.X) ≫ S.s i ≫ a) z ≫ replaceCoord E i = z ≫ S.s i ≫ a := by
  apply pack_ext E
  intro j
  simp only [Category.assoc, replaceCoord_at]
  split
  · subst j
    rw [S.section_eq,Category.comp_id]
  · rename_i h
    obtain ⟨b,hb⟩ := S.other i j h
    rw [hb,eval_constant,eval_constant]

theorem Axes.independent (S : Axes a) (hE : IsAbelianVariety E)
    (hg : GeometricallyIntegral E.X.hom) (hB : IsAbelianVariety B)
    (f : (fourthPower E).X ⟶ B.X) (hf : a ≫ f = 1)
    (i : Fin 4) (x y : Point ⟶ (fourthPower E).X)
    (hxy : ∀ j, j ≠ i → x ≫ coord E j = y ≫ coord E j) : x ≫ f = y ≫ f := by
  obtain ⟨hI,_,hP⟩ := fourthPower_abelian hE hg
  have := hE.2.1
  have := hE.2.2
  have := hB.2.2
  let w := (1 : Point ⟶ E.X) ≫ S.s i ≫ a
  have hw (z : Point ⟶ E.X) : lift w z ≫ replaceCoord E i ≫ f = 1 := by
    rw [← Category.assoc, S.replace_section]
    simp only [Category.assoc, hf, MonObj.comp_one]
  have he := slice_constancy (replaceCoord E i ≫ f) w 1 hw x
    (x ≫ coord E i) (y ≫ coord E i)
  have hx : lift x (x ≫ coord E i) ≫ replaceCoord E i = x := by
    apply pack_ext E
    intro j
    rw [Category.assoc, replaceCoord_at]
    split
    · subst j; rfl
    · rfl
  have hy : lift x (y ≫ coord E i) ≫ replaceCoord E i = y := by
    apply pack_ext E
    intro j
    rw [Category.assoc, replaceCoord_at]
    split
    · subst j; rfl
    · exact hxy j ‹_›
  rwa [← Category.assoc, ← Category.assoc _ _ f, hx, hy] at he

theorem Axes.cancel (S : Axes a) (hE : IsAbelianVariety E)
    (hg : GeometricallyIntegral E.X.hom) (hB : IsAbelianVariety B)
    (u v : (fourthPower E).X ⟶ B.X) (h : a ≫ u = a ≫ v) : u = v := by
  obtain ⟨hI,_,hP⟩ := fourthPower_abelian hE hg
  have := hB.2.2
  let f := u / v
  have hf : a ≫ f = 1 := by
    unfold f
    rw [GrpObj.comp_div, h, div_eq_mul_inv, mul_inv_cancel]
  let w := (1 : Point ⟶ E.X) ≫ S.s 0 ≫ a
  have hw : w ≫ f = 1 := by simp only [w,Category.assoc,hf,MonObj.comp_one]
  have H (J : Finset (Fin 4)) (x : Point ⟶ (fourthPower E).X)
      (hx : ∀ j, j ∉ J → x ≫ coord E j = w ≫ coord E j) : x ≫ f = 1 := by
    induction J using Finset.induction_on generalizing x with
    | empty =>
      rw [pack_ext E x w (fun j ↦ hx j (by simp))]
      exact hw
    | @insert i J hi ih =>
      let y := lift x (w ≫ coord E i) ≫ replaceCoord E i
      have hy (j : Fin 4) : y ≫ coord E j = if j = i then w ≫ coord E i else x ≫ coord E j := by
        rw [show y = _ from rfl, Category.assoc, replaceCoord_at]
      rw [S.independent hE hg hB f hf i x y (fun j hj ↦ by rw [hy, if_neg hj])]
      apply ih
      intro j hj
      rw [hy]
      split
      · subst j; rfl
      · rename_i hji
        exact hx j (by simp [hji,hj])
  apply pointwise
  intro x
  have he := H Finset.univ x (by simp)
  rw [show f = _ from rfl, GrpObj.comp_div, div_eq_one] at he
  exact he

end QuadraticProjection
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection

section
variable {X T Z : Space} [GrpObj Z] [IsCommMonObj Z]

theorem precomp_prod (g : T ⟶ X) (J : Finset (Fin 4)) (u : Fin 4 → (X ⟶ Z)) :
    g ≫ (∏ i ∈ J, u i) = ∏ i ∈ J, g ≫ u i := by
  induction J using Finset.induction_on with
  | empty => simp [MonObj.comp_one]
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,MonObj.comp_mul,ih]

end

variable {X : Space} {E B : CommGrp Space} {a : X ⟶ (fourthPower E).X}

structure Reflections (a : X ⟶ (fourthPower E).X) extends Axes a where
  σ : Fin 4 → (X ⟶ X)
  preserves : ∀ i, s i ≫ σ i = GrpObj.inv ≫ s i
  fixed : ∀ i, ∃ y : Point ⟶ E.X, ∀ x : Point ⟶ X, x ≫ a ≫ coord E i = y → x ≫ σ i = x

def Axes.extend (S : Axes a) (f : X ⟶ B.X) : (fourthPower E).X ⟶ B.X :=
  ∏ i, coord E i ≫ S.s i ≫ f

def Axes.remainder (S : Axes a) (f : X ⟶ B.X) : X ⟶ B.X := f / (a ≫ S.extend f)

theorem Axes.remainder_eq (S : Axes a) (f : X ⟶ B.X) (i : Fin 4) (g : E.X ⟶ E.X) :
    g ≫ S.s i ≫ S.remainder f = S.s i ≫ S.remainder f := by
  let u (j : Fin 4) := coord E j ≫ S.s j ≫ f
  let J := Finset.univ.erase i
  have hext : S.extend f = u i * ∏ j ∈ J, u j :=
    (Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i)).symm
  let t := S.s i ≫ a ≫ (∏ j ∈ J, u j)
  have ht : g ≫ t = t := by
    dsimp only [t]
    rw [precomp_prod, precomp_prod, precomp_prod]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨b,hb⟩ := S.other i j (Finset.mem_erase.mp hj).1
    have hh : S.s i ≫ a ≫ u j = constant E.X b ≫ S.s j ≫ f := by
      rw [← hb]
      simp only [u,Category.assoc]
    rw [hh, ← Category.assoc g, pre_constant]
  have hrest : S.s i ≫ S.remainder f = t⁻¹ := by
    have hsec : S.s i ≫ a ≫ u i = S.s i ≫ f := by
      dsimp only [u]
      rw [← Category.assoc a, ← Category.assoc, S.section_eq, Category.id_comp]
    unfold remainder
    rw [GrpObj.comp_div, hext, MonObj.comp_mul, MonObj.comp_mul, hsec]
    change S.s i ≫ f / (S.s i ≫ f * t) = t⁻¹
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hrest, GrpObj.comp_inv, ht]

theorem Reflections.invariant (S : Reflections a) [IsIntegral X.left] [IsProper X.hom]
    (hE : IsAbelianVariety E) (hB : IsAbelianVariety B) (f : X ⟶ B.X) (i : Fin 4) :
    S.σ i ≫ S.toAxes.remainder f = S.toAxes.remainder f := by
  obtain ⟨hI,_,hP⟩ := hE
  have := hB.2.2
  let g := S.toAxes.remainder f
  let d := (S.σ i ≫ g) / g
  obtain ⟨y,hy⟩ := S.fixed i
  have hfix (x : Point ⟶ X) (hx : x ≫ a ≫ coord E i = y) : x ≫ d = 1 := by
    unfold d
    rw [GrpObj.comp_div, ← Category.assoc, hy x hx, div_eq_one]
  have hd := fiber_rigidity _ (S.s i) (S.section_eq i) d y 1 hfix
  have hs : S.s i ≫ d = 1 := by
    unfold d g
    rw [GrpObj.comp_div, ← Category.assoc, S.preserves, Category.assoc,
      S.toAxes.remainder_eq, div_eq_one]
  rw [hs, MonObj.comp_one] at hd
  exact div_eq_one.mp hd

end QuadraticProjection
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection

variable {X : Space} {E B : CommGrp Space} {a : X ⟶ (fourthPower E).X}

def Reflections.joined (S : Reflections a) :=
  Relation.EqvGen (fun x y : Point ⟶ X ↦
    (∃ i, x ≫ S.σ i = y) ∨
    ∃ (i : Fin 4) (l : E.X ⟶ X) (u v : Point ⟶ E.X),
      l ≫ S.σ i = GrpObj.inv ≫ l ∧ u ≫ l = x ∧ v ≫ l = y)

def Reflections.grid (S : Reflections a) : Prop :=
  ∃ (y : Point ⟶ E.X) (w : Point ⟶ X),
    ∀ x : Point ⟶ X, x ≫ a ≫ coord E 0 = y → S.joined x w

theorem Reflections.joined_eq (S : Reflections a) (hE : IsAbelianVariety E)
    (hg : GeometricallyIntegral E.X.hom) (hhalf : HasHalves E)
    (hB : IsAbelianVariety B) (g : X ⟶ B.X) (hinv : ∀ i, S.σ i ≫ g = g)
    {x y : Point ⟶ X} (h : S.joined x y) : x ≫ g = y ≫ g := by
  induction h with
  | rel x y h =>
    rcases h with ⟨i,rfl⟩ | ⟨i,l,u,v,hl,rfl,rfl⟩
    · rw [Category.assoc,hinv]
    · have heven (w : Point ⟶ E.X) : w⁻¹ ≫ l ≫ g = w ≫ l ≫ g := by
        rw [CategoryTheory.Hom.inv_def, Category.assoc, ← Category.assoc GrpObj.inv,
          ← hl, Category.assoc, hinv]
      rw [Category.assoc,Category.assoc,even_constant hE hg hhalf hB _ heven u,
        even_constant hE hg hhalf hB _ heven v]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem albanese_of_grid [IsIntegral X.left] [IsProper X.hom]
    (hE : IsAbelianVariety E) (hg : GeometricallyIntegral E.X.hom)
    (hhalf : HasHalves E) (S : Reflections a) (D : S.grid) :
    IsAlbanese (fourthPower E) a := by
  have := hE.1
  have := hE.2.2
  obtain ⟨y,w,hw⟩ := D
  refine ⟨fourthPower_abelian hE hg,?_⟩
  intro B hB f
  have := hB.2.2
  let u := S.toAxes.extend f
  let g := S.toAxes.remainder f
  let v := coord E 0 ≫ S.s 0 ≫ g
  have hf := fiber_rigidity _ _ (S.section_eq 0) g y (w ≫ g) (fun x hx ↦
    S.joined_eq hE hg hhalf hB g (S.invariant hE hB f) (hw x hx))
  rw [Category.assoc] at hf
  have hv : a ≫ v = g := hf.symm
  have h : a ≫ (v * u) = f := by
    rw [MonObj.comp_mul, hv]
    exact div_mul_cancel f (a ≫ u)
  exact ⟨v * u, h, fun k hk ↦ S.toAxes.cancel hE hg hB _ _ (hk.trans h.symm)⟩

end QuadraticProjection
end
end

section
open CategoryTheory AlgebraicGeometry OMA.S_mo_431327
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Pencils

def num : Line → ℂ
  | none => 1
  | some x => x

def den : Line → ℂ
  | none => 0
  | some _ => 1

def formula (u z : Line) : Fin 4 → ℂ × ℂ :=
  ![(num u,den u),
    (num u*num z,den u*den z),
    ((num u-den u)*num z*den z,(num u-2*den u)*(den z^2+num z^2)),
    ((num u-den u)*num z*den z,(num u-3*den u)*(den z^2+2*num z^2))]

def matchesLine (p : ℂ × ℂ) (y : Line) : Prop := p.1 * den y = p.2 * num y

theorem matchesLine_self (u : Line) : matchesLine (num u,den u) u := mul_comm _ _

theorem matchesLine_unique {p : ℂ × ℂ} {y : Line} (h : matchesLine p y)
    (hp : p ≠ (0,0)) : y = ratio p.1 p.2 := by
  rcases p with ⟨a,b⟩
  cases y with
  | none =>
    simp [matchesLine, num, den] at h
    simp [ratio,h]
  | some y =>
    simp [matchesLine,num,den] at h
    have hb : b ≠ 0 := by
      intro hb
      exact hp (by simp [h,hb])
    simp only [ratio,hb,if_false,Option.some.injEq]
    rw [h,mul_div_cancel_left₀ _ hb]

def incidence (v : Fin 4 → Line) (z : Line) : Prop :=
  ∀ i, matchesLine (formula (v 0) z i) (v i)

theorem incidence_axis0 (x : Line) :
    incidence ![x, some 0,some 0,some 0] (some 0) := by
  intro i
  fin_cases i
  · exact matchesLine_self x
  all_goals simp [formula,matchesLine,num,den]

theorem incidence_axis1 (x : Line) :
    incidence ![some 1,x,some 0,some 0] x := by
  intro i
  fin_cases i
  · exact matchesLine_self _
  · simpa [formula,num,den] using matchesLine_self x
  all_goals simp [formula,matchesLine,num,den]

theorem incidence_axis2 (x : Line) :
    incidence ![some 2,some 0,x,some 0] (some 0) := by
  intro i
  fin_cases i <;> norm_num [formula,matchesLine,num,den]

theorem incidence_axis3 (x : Line) :
    incidence ![some 3,some 0,some 0,x] (some 0) := by
  intro i
  fin_cases i <;> norm_num [formula,matchesLine,num,den]

theorem grid_values {v : Fin 4 → Line} {z : Line} (hv : incidence v z) (hu : v 0 = some 1) :
    v 1 = z ∧ (v 2 = some 0 ∨ v 3 = some 0) := by
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  simp [formula,hu,num,den,matchesLine] at h1 h2 h3
  constructor
  · cases z <;> cases h : v 1 <;> simp [h] at h1 ⊢ <;> exact h1.symm
  have h0 (a : Line) (ha : a ≠ some 0) : num a ≠ 0 := by
    cases a <;> simp [num] at ha ⊢
    exact ha
  by_contra! h
  have ha := h0 (v 2) h.1
  have hb := h0 (v 3) h.2
  have s : den z^2+num z^2 = 0 := by
    exact (h2.resolve_right ha).resolve_left (by norm_num)
  have t : den z^2+2*num z^2 = 0 := by
    exact (h3.resolve_right hb).resolve_left (by norm_num)
  have hn : num z^2 = 0 := by linear_combination t-s
  have hd : den z^2 = 0 := by linear_combination 2*s-t
  cases z <;> simp [num,den] at hn hd

variable {E : CommGrp Space} (Q : DoubleCover E) {X : Space}
  (a : X ⟶ (fourthPower E).X)

abbrev EP (E : CommGrp Space) := Point ⟶ E.X

def axis (v : Fin 4 → EP E) (i : Fin 4) (p : EP E) : Fin 4 → EP E :=
  fun j ↦ if j = i then p else v j

def components (x : Point ⟶ X) (i : Fin 4) : EP E := x ≫ a ≫ coord E i

structure GraphData where
  z : (Point ⟶ X) → Line
  lies : ∀ x, incidence (Q.q ∘ components a x) (z x)
  injective : ∀ x y, components a x = components a y → z x = z y → x = y
  flip : Fin 4 → (X ⟶ X)
  flip_z : ∀ i x, z (x ≫ flip i) = z x
  flip_eq : ∀ i x, components a (x ≫ flip i) = axis (components a x) i (components a x i)⁻¹
  lines : ∀ (v : Fin 4 → EP E) (i : Fin 4) (t : EP E → Line),
    ((∃ z, ∀ p, t p = z) ∨ t = Q.q) →
    (∀ p, incidence (Q.q ∘ axis v i p) (t p)) →
    ∃ l : E.X ⟶ X, ∀ p : EP E, components a (p ≫ l) = axis v i p ∧ z (p ≫ l) = t p

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
variable {E : CommGrp Space} (Q : DoubleCover E) (T : Space) (L : Line → (Base ⟶ T.left))

abbrev ambient (E : CommGrp Space) (T : Space) := (fourthPower E).X ⊗ T

def points : Set (ambient E T).left :=
  {y | ∃ (p : Point ⟶ ambient E T) (z : Line), p.left center = y ∧
    (p ≫ snd _ _).left = L z ∧ incidence (Q.q ∘ components (fst _ _) p) z}

def graphIdeal : (ambient E T).left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure (points Q T L))

def surface : Space := Over.mk ((graphIdeal Q T L).subschemeι ≫ (ambient E T).hom)

def inclusion : surface Q T L ⟶ ambient E T :=
  Over.homMk (graphIdeal Q T L).subschemeι rfl

abbrev project := inclusion Q T L ≫ fst _ _
abbrev parameterMap := inclusion Q T L ≫ snd _ _

theorem inclusion_range : Set.range (inclusion Q T L).left = closure (points Q T L) := by
  change Set.range (graphIdeal Q T L).subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι,graphIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal,TopologicalSpace.Closeds.coe_closure]

theorem coordinates_injective (x y : Point ⟶ surface Q T L)
    (ha : components (project Q T L) x = components (project Q T L) y)
    (hz : x ≫ parameterMap Q T L = y ≫ parameterMap Q T L) : x = y := by
  have he : x ≫ inclusion Q T L = y ≫ inclusion Q T L := by
    apply CartesianMonoidalCategory.hom_ext
    · apply pack_ext E
      intro i
      simp only [Category.assoc]
      exact congrFun ha i
    · rw [Category.assoc,Category.assoc]
      exact hz
  apply Over.OverMorphism.ext
  apply (cancel_mono (graphIdeal Q T L).subschemeι).mp
  exact congrArg (fun p : Point ⟶ ambient E T ↦ p.left) he

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry OMA.S_mo_431327
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Pencils

variable {E : CommGrp Space} {Q : DoubleCover E} {X : Space}
  {a : X ⟶ (fourthPower E).X}

def DoubleCover.pick (Q : DoubleCover E) (x : Line) : EP E := (Q.onto x).choose

theorem pick_spec (x : Line) : Q.q (Q.pick x) = x := (Q.onto x).choose_spec

theorem DoubleCover.sign (Q : DoubleCover E) (p : EP E) : Q.q p⁻¹ = Q.q p :=
  (Q.identifies _ _).mpr (.inr rfl)

def start (Q : DoubleCover E) (i : Fin 4) : Fin 4 → EP E :=
  ![Q.pick (some (i.val : ℂ)), Q.pick (some 0), Q.pick (some 0), Q.pick (some 0)]

def axisZ (Q : DoubleCover E) (i : Fin 4) (p : EP E) : Line :=
  if i = 1 then Q.q p else some 0

theorem section_lies (Q : DoubleCover E) (i : Fin 4) (p : EP E) :
    incidence (Q.q ∘ axis (start Q i) i p) (axisZ Q i p) := by
  fin_cases i
  · convert incidence_axis0 (Q.q p) using 1
    funext j
    fin_cases j <;> simp [axis,start,pick_spec]
    rfl
  · convert incidence_axis1 (Q.q p) using 1
    funext j
    fin_cases j <;> simp [axis,start,pick_spec]
    rfl
  · convert incidence_axis2 (Q.q p) using 1
    funext j
    fin_cases j <;> simp [axis,start,pick_spec]
    rfl
  · convert incidence_axis3 (Q.q p) using 1
    funext j
    fin_cases j <;> simp [axis,start,pick_spec]
    rfl

theorem axisZ_type (Q : DoubleCover E) (i : Fin 4) :
    (∃ z, ∀ p, axisZ Q i p = z) ∨ axisZ Q i = Q.q := by
  by_cases hi : i = 1
  · right
    funext p
    simp [axisZ,hi]
  · exact .inl ⟨some 0,fun p ↦ by simp [axisZ,hi]⟩

theorem axisZ_sign (Q : DoubleCover E) (i : Fin 4) (p : EP E) :
    axisZ Q i p⁻¹ = axisZ Q i p := by simp [axisZ,Q.sign]

theorem GraphData.equivariant (D : GraphData Q a) [IsProper X.hom]
    (hE : IsAbelianVariety E) (i : Fin 4) (l : E.X ⟶ X) (v : Fin 4 → EP E)
    (hl : ∀ p : EP E, components a (p ≫ l) = axis v i p)
    (hz : ∀ p : EP E, D.z (p ≫ l) = D.z (p⁻¹ ≫ l)) :
    l ≫ D.flip i = GrpObj.inv ≫ l := by
  have := hE.1
  have := hE.2.2
  apply pointwise
  intro p
  rw [← Category.assoc,← Category.assoc,← CategoryTheory.Hom.inv_def]
  apply D.injective
  · rw [D.flip_eq,hl,hl]
    funext j
    by_cases h : j = i <;> simp [axis,h]
  · rw [D.flip_z,hz p]

theorem GraphData.reflections (D : GraphData Q a) [IsProper X.hom]
    (hE : IsAbelianVariety E) :
    ∃ S : Reflections a, S.σ = D.flip := by
  have := hE.1
  have := hE.2.2
  choose s hs using fun i ↦ D.lines (start Q i) i _ (axisZ_type Q i) (section_lies Q i)
  have h0 (i : Fin 4) : s i ≫ a ≫ coord E i = 𝟙 _ := by
    apply pointwise
    intro p
    rw [Category.comp_id,← Category.assoc]
    change components a (p ≫ s i) i = p
    rw [(hs i p).1]
    simp [axis]
  have h1 (i j : Fin 4) (hji : j ≠ i) :
      ∃ b : EP E, s i ≫ a ≫ coord E j = constant E.X b := by
    refine ⟨start Q i j,?_⟩
    apply pointwise
    intro p
    rw [eval_constant,← Category.assoc]
    change components a (p ≫ s i) j = _
    rw [(hs i p).1]
    simp [axis,hji]
  refine ⟨⟨⟨s,h0,h1⟩,D.flip,?_,?_⟩,rfl⟩
  · intro i
    exact D.equivariant hE i (s i) (start Q i) (fun p ↦ (hs i p).1) (fun p ↦ by
      rw [(hs i p).2,(hs i p⁻¹).2,axisZ_sign])
  · intro i
    refine ⟨Q.pick (branchValue .inf),?_⟩
    intro x hx
    have hf : (components a x i)⁻¹ = components a x i := by
      apply (Q.ramification _).mpr
      exact ⟨.inf, by rw [show components a x i = _ from hx,pick_spec]⟩
    apply D.injective
    · rw [D.flip_eq,hf]
      funext j
      by_cases h : j = i <;> simp [axis,h]
    · exact D.flip_z _ _

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry OMA.S_mo_431327
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Pencils

variable {E : CommGrp Space} {Q : DoubleCover E} {X : Space}
  {a : X ⟶ (fourthPower E).X} [IsProper X.hom]

theorem GraphData.change_component (D : GraphData Q a) (hE : IsAbelianVariety E)
    (S : Reflections a) (hs : S.σ = D.flip) (x : Point ⟶ X) (i : Fin 4) (hi : i ≠ 0)
    (p : EP E) (hp : matchesLine (formula (Q.q (components a x 0)) (D.z x) i) (Q.q p)) :
    ∃ y : Point ⟶ X, S.joined x y ∧ D.z y = D.z x ∧ components a y = axis (components a x) i p := by
  let v := components a x
  let w := formula (Q.q (v 0)) (D.z x) i
  by_cases hw : w = (0,0)
  · have h (r : EP E) : incidence (Q.q ∘ axis v i r) (D.z x) := by
      intro j
      have he : axis v i r 0 = v 0 := if_neg (Ne.symm hi)
      rw [Function.comp_apply,he,Function.comp_apply]
      by_cases hj : j = i
      · subst j
        change matchesLine w _
        rw [hw]
        simp [matchesLine]
      · rw [show axis v i r j = v j from if_neg hj]
        exact D.lies x j
    obtain ⟨l,hl⟩ := D.lines v i (fun _ ↦ D.z x) (.inl ⟨_,fun _ ↦ rfl⟩) h
    have hx : v i ≫ l = x := by
      refine D.injective _ _ ?_ (hl _).2
      rw [(hl _).1]
      change axis v i (v i) = v
      funext j
      by_cases hj : j = i <;> simp [axis,hj]
    have he : l ≫ S.σ i = GrpObj.inv ≫ l := by
      rw [hs]
      exact D.equivariant hE i l v (fun r ↦ (hl r).1)
        (fun r ↦ (hl r).2.trans (hl r⁻¹).2.symm)
    exact ⟨p ≫ l,.rel _ _ (.inr ⟨i,l,v i,p,he,hx,rfl⟩),(hl p).2,(hl p).1⟩
  · have hq : Q.q p = Q.q (v i) :=
      (matchesLine_unique hp hw).trans (matchesLine_unique (D.lies x i) hw).symm
    rcases (Q.identifies p (v i)).mp hq with he | he
    · refine ⟨x,.refl _,rfl,?_⟩
      rw [he]
      change v = axis v i (v i)
      funext j
      by_cases hj : j = i <;> simp [axis,hj]
    · refine ⟨x ≫ D.flip i,.rel _ _ (.inl ⟨i,by rw [hs]⟩),D.flip_z _ _,?_⟩
      rw [D.flip_eq,he]

theorem GraphData.grid_at (D : GraphData Q a) (hE : IsAbelianVariety E)
    (S : Reflections a) (hs : S.σ = D.flip) :
    ∃ w, ∀ x : Point ⟶ X, components a x 0 = Q.pick (some 1) → S.joined x w := by
  obtain ⟨l,hl⟩ := D.lines (start Q 1) 1 _ (axisZ_type Q 1) (section_lies Q 1)
  have he : l ≫ S.σ 1 = GrpObj.inv ≫ l := by
    rw [hs]
    exact D.equivariant hE 1 l (start Q 1) (fun p ↦ (hl p).1)
      (fun p ↦ by rw [(hl p).2,(hl p⁻¹).2,axisZ_sign])
  refine ⟨(1 : EP E) ≫ l,?_⟩
  intro x hx
  change components a x 0 = _ at hx
  have hu : Q.q (components a x 0) = some 1 := by rw [hx,pick_spec]
  have hz : Q.q (components a x 1) = D.z x := (grid_values (D.lies x) hu).1
  let b := Q.pick (some 0)
  obtain ⟨y,hxy,hyz,hy⟩ := D.change_component hE S hs x 2 (by decide) b
    (by simp [hu,b,pick_spec,matchesLine,formula,num,den])
  have huy : Q.q (components a y 0) = some 1 := by simpa [hy,axis] using hu
  obtain ⟨w,hyw,hwz,hw⟩ := D.change_component hE S hs y 3 (by decide) b
    (by simp [huy,b,pick_spec,matchesLine,formula,num,den])
  let p := components a x 1
  have hwl : w = p ≫ l := by
    apply D.injective
    · rw [hw,hy,(hl p).1]
      funext j
      fin_cases j <;> simp [axis,start,b,p,hx]
    · rw [hwz,hyz,(hl p).2]
      exact hz.symm
  exact .trans _ _ _ hxy (.trans _ _ _ hyw (.rel _ _ (.inr ⟨1,l,p,1,he,hwl.symm,rfl⟩)))

theorem GraphData.grid (D : GraphData Q a) (hE : IsAbelianVariety E)
    (S : Reflections a) (hs : S.σ = D.flip) : S.grid :=
  ⟨Q.pick (some 1), D.grid_at hE S hs⟩

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry OMA.S_mo_431327
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Pencils

variable {E : CommGrp Space} {Q : DoubleCover E} {X : Space}
  {a : X ⟶ (fourthPower E).X} [IsProper X.hom]

theorem same_component (hE : IsAbelianVariety E) (l : E.X ⟶ X) (u v : EP E) :
    connectedComponent ((u ≫ l).left center) = connectedComponent ((v ≫ l).left center) := by
  have := hE.1
  apply connectedComponent_eq
  apply l.left.continuous.mapsTo_connectedComponent (u.left center)
  change v.left center ∈ connectedComponent (u.left center)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

theorem GraphData.flip_twice (D : GraphData Q a) (i : Fin 4) (x : Point ⟶ X) :
    (x ≫ D.flip i) ≫ D.flip i = x := by
  apply D.injective
  · rw [D.flip_eq, D.flip_eq]
    funext j
    by_cases hj : j = i <;> simp [axis,hj]
  · rw [D.flip_z,D.flip_z]

theorem GraphData.fixed_component (D : GraphData Q a) (hE : IsAbelianVariety E)
    (S : Reflections a) (hs : S.σ = D.flip) :
    ∃ w : X.left, (∀ p : EP E, ∃ y : Point ⟶ X, y.left center ∈ connectedComponent w ∧
      components a y 0 = p) ∧
      ∀ i (x : Point ⟶ X), x.left center ∈ connectedComponent w ↔
        (x ≫ S.σ i).left center ∈ connectedComponent w := by
  choose l hl using fun i ↦ D.lines (start Q i) i _ (axisZ_type Q i) (section_lies Q i)
  let b := Q.pick (some 0)
  let w := (b ≫ l 0).left center
  have inC (i : Fin 4) (p : EP E) : (p ≫ l i).left center ∈ connectedComponent w := by
    have he : b ≫ l i = Q.pick (some (i.val : ℂ)) ≫ l 0 := by
      apply D.injective
      · rw [(hl i b).1,(hl 0 _).1]
        funext j
        fin_cases i <;> fin_cases j <;> simp [axis, start, b]
      · rw [(hl i b).2,(hl 0 _).2]
        simp [axisZ,b,pick_spec]
    unfold w
    rw [same_component hE _ b (Q.pick (some (i.val : ℂ))), ← he, same_component hE (l i) b p]
    exact mem_connectedComponent
  refine ⟨w,fun p ↦ ⟨p ≫ l 0, inC 0 p, ?_⟩, ?_⟩
  · rw [(hl _ _).1]
    simp [axis]
  intro i x
  obtain ⟨y,hy⟩ := S.fixed i
  have hf : (y ≫ l i) ≫ S.σ i = y ≫ l i := by
    apply hy
    change components a (y ≫ l i) i = y
    rw [(hl i y).1]
    simp [axis]
  have hmap : Set.MapsTo (S.σ i).left (connectedComponent w) (connectedComponent w) := by
    let z := (y ≫ l i).left center
    have he : (S.σ i).left z = z :=
      congrArg (fun r : Point ⟶ X ↦ r.left center) hf
    have ht := (S.σ i).left.continuous.mapsTo_connectedComponent z
    rw [he] at ht
    rw [connectedComponent_eq (inC i y)]
    exact ht
  refine ⟨fun hx ↦ hmap hx, fun hx ↦ ?_⟩
  have hx' : ((x ≫ S.σ i) ≫ S.σ i).left center ∈ connectedComponent w := hmap hx
  rwa [hs, D.flip_twice] at hx'

theorem GraphData.fiber_component (D : GraphData Q a) (hE : IsAbelianVariety E) :
    ∃ w : X.left, ∀ x : Point ⟶ X, Q.q (components a x 0) = some 1 →
      x.left center ∈ connectedComponent w := by
  obtain ⟨S, hs⟩ := D.reflections hE
  obtain ⟨w, hw, hf⟩ := D.fixed_component hE S hs
  have hj {x y : Point ⟶ X} (hj : S.joined x y) :
      x.left center ∈ connectedComponent w ↔ y.left center ∈ connectedComponent w := by
    induction hj with
    | rel x y h =>
      rcases h with ⟨i,rfl⟩ | ⟨i,l,u,v,_,rfl,rfl⟩
      · exact hf i _
      · rw [← connectedComponent_eq_iff_mem (x := (u ≫ l).left center),
          ← connectedComponent_eq_iff_mem (x := (v ≫ l).left center), same_component hE l u v]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  obtain ⟨z,hz⟩ := D.grid_at hE S hs
  obtain ⟨y,hy,hye⟩ := hw (Q.pick (some 1))
  have hm (x : Point ⟶ X) (hx : components a x 0 = Q.pick (some 1)) :
      x.left center ∈ connectedComponent w :=
    (hj (hz x hx)).mpr ((hj (hz y hye)).mp hy)
  refine ⟨w,fun x hx ↦ ?_⟩
  rcases (Q.identifies _ (Q.pick (some 1))).mp (hx.trans (pick_spec _).symm) with e|e
  · exact hm x e
  · apply (hf 0 x).mpr
    apply hm
    rw [hs,D.flip_eq]
    simp [axis,e]

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection

variable {X : Space} {A : CommGrp Space} (a : X ⟶ A.X)

def critical {Y : Space} (p : X ⟶ Y) (x : Point ⟶ X) : Prop :=
  ∀ v : DualPoint ⟶ X, origin ≫ v.left = x.left → v ≫ p = projection ≫ x ≫ p

theorem critical_of_same_gauss {Y : Space} [GrpObj Y] (π : A.X ⟶ Y) [IsMonHom π]
    {x y : Point ⟶ X} (h : gauss A a y = gauss A a x) (hx : critical (a ≫ π) x) :
    critical (a ≫ π) y := by
  intro v hv
  have hw : ((v ≫ a) * (projection ≫ y ≫ a)⁻¹) ∈ gauss A a y := by
    refine ⟨v,hv,?_⟩
    simp only [CategoryTheory.Hom.mul_def, CategoryTheory.Hom.inv_def, Category.assoc]
  rw [h] at hw
  obtain ⟨u,hu,heq⟩ := hw
  have heq' : ((v ≫ a) * (projection ≫ y ≫ a)⁻¹) =
      ((u ≫ a) * (projection ≫ x ≫ a)⁻¹) := by
    simpa only [CategoryTheory.Hom.mul_def, CategoryTheory.Hom.inv_def, Category.assoc] using heq
  have H := congrArg (fun f : DualPoint ⟶ A.X ↦ f ≫ π) heq'
  simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hx u hu,
    mul_inv_cancel] at H
  exact mul_inv_eq_one.mp H

theorem generalType_of_critical {Y : Space} [GrpObj Y] (π : A.X ⟶ Y) [IsMonHom π]
    (hne : Set.Nonempty {x | critical (a ≫ π) x})
    (hfin : Set.Finite {x | critical (a ≫ π) x}) : GeneralTypeForImmersion A a := by
  obtain ⟨x,hx⟩ := hne
  exact ⟨x, hfin.subset (fun _ hy ↦ critical_of_same_gauss a π hy hx)⟩

end QuadraticProjection
end
end

section
open CategoryTheory AlgebraicGeometry OMA.S_mo_431327
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Pencils

variable {E : CommGrp Space} {Q : DoubleCover E} {X : Space} {a : X ⟶ (fourthPower E).X}

def GraphData.param (D : GraphData Q a) (x : Point ⟶ X) : Quadric :=
  (Q.q (components a x 0), D.z x)

def endpoints (D : GraphData Q a) (x : Point ⟶ X) : Prop :=
  ∀ i, formula (D.param x).1 (D.param x).2 i = (0,0) →
    Q.q (components a x i) = some 0 ∨ Q.q (components a x i) = none

def options (Q : DoubleCover E) (w : Quadric) (i : Fin 4) : Set (EP E) :=
  let p := formula w.1 w.2 i
  Q.q ⁻¹' {some 0} ∪ Q.q ⁻¹' {none} ∪ Q.q ⁻¹' {ratio p.1 p.2}

theorem options_finite (Q : DoubleCover E) (w : Quadric) (i : Fin 4) :
    (options Q w i).Finite :=
  ((Q.sheets _).union (Q.sheets _)).union (Q.sheets _)

theorem finite_at (D : GraphData Q a) (w : Quadric) :
    {x | endpoints D x ∧ D.param x = w}.Finite := by
  let V := {f : Fin 4 → EP E | ∀ i, f i ∈ options Q w i}
  have hv : V.Finite := Set.Finite.pi' (options_finite Q w)
  apply Set.Finite.of_injOn (f := components a) _ _ hv
  · intro x hx
    obtain ⟨he,hw⟩ := hx
    intro i
    subst w
    by_cases hp : formula (D.param x).1 (D.param x).2 i = (0,0)
    · exact .inl (he i hp)
    · exact .inr (matchesLine_unique (D.lies x i) hp)
  · intro x hx y hy h
    exact D.injective x y h (congrArg Prod.snd (hx.2.trans hy.2.symm))

theorem finite_marked (D : GraphData Q a) :
    {x | endpoints D x ∧ D.param x ∈ exceptional}.Finite := by
  apply Set.Finite.of_finite_fibers D.param
  · exact exceptional_finite.subset (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)
  · intro w _
    exact (finite_at D w).subset fun x hx ↦ ⟨hx.1.1,hx.2⟩

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry Order
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection

abbrev PlaneRing := MvPolynomial (Fin 2) ℂ
abbrev Plane : Space :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ PlaneRing)))

theorem plane_dimension : topologicalKrullDim Plane.left = 2 := by
  change topologicalKrullDim (PrimeSpectrum PlaneRing) = 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  unfold PlaneRing
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  simp

theorem plane_smooth : Smooth Plane.hom := by
  unfold Plane
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ PlaneRing)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap ℂ PlaneRing).Smooth
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance,inferInstance⟩

def PlaneCharts (X : Space) : Prop :=
  ∀ x : X.left, ∃ (U : X.left.Opens) (_ : x ∈ U) (p : (U : Scheme) ⟶ Plane.left),
    Etale p ∧ p ≫ Plane.hom = U.ι ≫ X.hom

variable {X : Space}

theorem PlaneCharts.smooth (H : PlaneCharts X) : Smooth X.hom := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7d7419e8f263df4721cbafe1236bd78c6e4327af/proofs/mo-352457.lean#L1431-L1446 (via LTS Wiki)
  let := @HasRingHomProperty.instIsZariskiLocalAtSource.{0} @Smooth _
    AlgebraicGeometry.instHasRingHomPropertySmoothSmooth
  choose U hU p hp he using H
  have htop : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hU x⟩
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) U htop]
  intro x
  rw [← he x]
  have := hp x
  have := plane_smooth
  infer_instance

theorem scheme_dimension (Y : Scheme.{0}) : topologicalKrullDim Y = krullDim Y :=
  krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))

theorem PlaneCharts.dim_le (H : PlaneCharts X) : topologicalKrullDim X.left ≤ 2 := by
  rw [scheme_dimension, krullDim_eq_iSup_coheight, iSup_le_iff]
  intro x
  obtain ⟨U,hx,p,hp,_⟩ := H x
  let y : (U : Scheme) := ⟨x,hx⟩
  let : PartialOrder Plane.left := specializationOrder _
  have : LocallyQuasiFinite p := by
    constructor
    intro V hV W hW e
    have h₁ := p.formallyUnramified_appLE hV hW e
    have h₂ := p.finiteType_appLE hV hW e
    algebraize [(p.appLE V W e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Plane.left,V) Γ((U : Scheme),W))
  have hmono : StrictMono p := by
    intro a b hab
    apply lt_of_le_of_ne
    · exact Specializes.map (show b ⤳ a from hab.le) p.continuous
    · intro he
      have hba := (p.isDiscrete_preimage_singleton _).eq_of_specializes
        (show b ⤳ a from hab.le) he.symm rfl
      exact hab.ne hba.symm
  have hd := coheight_le_krullDim (p y)
  rw [← scheme_dimension, plane_dimension] at hd
  have hu : coheight x = coheight y := coheight_eq_of_isOpenImmersion U.ι (x := y)
  rw [hu]
  exact le_trans (WithBot.coe_le_coe.mpr (coheight_le_coheight_apply_of_strictMono _ hmono y)) hd

variable {E : CommGrp Space} {a : X ⟶ (fourthPower E).X}

theorem Axes.dim_ge (S : Axes a) [IsIntegral X.left] (hE : IsAbelianVariety E)
    (h : Nontrivial (Point ⟶ E.X)) : 2 ≤ topologicalKrullDim X.left := by
  have := hE.1
  have := hE.2.2
  let e := genericPoint E.X.left
  have hn (t : Point ⟶ E.X) : t.left center ≠ e := by
    intro ht
    have H (p : Point ⟶ E.X) : p = t := by
      apply point_eq
      have hs : t.left center ⤳ p.left center := by rw [ht]; exact genericPoint_specializes _
      exact hs.mem_closed (closed_point t) rfl
    obtain ⟨v,w,hne⟩ := h
    exact hne ((H v).trans (H w).symm)
  let q (i : Fin 4) := a ≫ coord E i
  have hs (i : Fin 4) (b : E.X.left) : (q i).left ((S.s i).left b) = b :=
    congrArg (fun k : E.X ⟶ E.X ↦ k.left b) (S.section_eq i)
  let b := (1 : Point ⟶ E.X).left center
  let : PartialOrder X.left := specializationOrder _
  let : Subsingleton Point.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  let x := (S.s 0).left b
  let y := (S.s 0).left e
  let z := genericPoint X.left
  have hxy : x < y := by
    apply lt_of_le_of_ne
    · exact (genericPoint_specializes b).map (S.s 0).left.continuous
    · intro he
      have hv := congrArg (q 0).left he
      unfold x y at hv
      rw [hs,hs] at hv
      exact hn 1 hv
  have hyz : y < z := by
    apply lt_of_le_of_ne (show y ≤ z from genericPoint_specializes y)
    intro he
    obtain ⟨t,ht⟩ := S.other 0 1 (by decide)
    have hty : (q 1).left y = t.left center := by
      change (S.s 0 ≫ a ≫ coord E 1).left e = _
      rw [ht]
      exact congrArg t.left (Subsingleton.elim _ _)
    have hv := (genericPoint_specializes ((S.s 1).left e)).map (q 1).left.continuous
    change (q 1).left z ⤳ (q 1).left ((S.s 1).left e) at hv
    rw [← he,hty,hs] at hv
    exact hn t (Eq.symm (show e = t.left center from hv.mem_closed (closed_point t) rfl))
  rw [scheme_dimension]
  have hh : 2 ≤ coheight x := by
    have h₁ := coheight_add_one_le hxy
    have h₂ := coheight_add_one_le hyz
    calc
      (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ coheight z + 1 + 1 := by gcongr; exact bot_le
      _ ≤ coheight y + 1 := by gcongr
      _ ≤ _ := h₁
  have hl := (WithBot.coe_le_coe.mpr hh).trans (coheight_le_krullDim x)
  rw [show (2 : ℕ∞) = ↑(2:ℕ) from rfl, WithBot.coe_natCast] at hl
  exact hl

end QuadraticProjection
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection

theorem etale_reduced_field {K : Type} [Field K] {T : Scheme.{0}}
    (q : T ⟶ Spec (.of K)) [Etale q] : IsReduced T := by
  apply +allowSynthFailures @IsReduced.of_openCover T T.affineCover
  intro i
  let V := T.affineCover.X i
  let R := Γ(V,⊤)
  let f : Spec R ⟶ Spec (.of K) := V.isoSpec.inv ≫ T.affineCover.f i ≫ q
  have hf : Etale f := inferInstanceAs (Etale (V.isoSpec.inv ≫ T.affineCover.f i ≫ q))
  obtain ⟨φ,hφ⟩ := Spec.map_surjective f
  rw [← hφ, HasRingHomProperty.Spec_iff (P := @Etale)] at hf
  algebraize [φ.hom]
  have : IsReduced (Spec R) :=
    (affine_isReduced_iff R).mpr (Algebra.FormallyUnramified.isReduced_of_field K R)
  exact isReduced_of_isOpenImmersion V.isoSpec.hom

theorem etale_geo {U V : Scheme.{0}} (f : U ⟶ V) [Etale f] : GeometricallyReduced f := by
  constructor
  intro K _ y Z fst snd H
  have : Etale snd := MorphismProperty.of_isPullback H (inferInstanceAs (Etale f))
  exact etale_reduced_field snd

theorem PlaneCharts.reduced {X : Space} (D : PlaneCharts X) : IsReduced X.left := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  obtain ⟨U,hx,p,hp,_⟩ := D x
  have hq := etale_geo p
  have : IsReduced Plane.left := (affine_isReduced_iff (.of PlaneRing)).mpr inferInstance
  have : IsLocallyNoetherian Plane.left := by
    have := plane_smooth
    exact LocallyOfFiniteType.isLocallyNoetherian Plane.hom
  have : IsReduced (U : Scheme) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  let t : (U : Scheme) := ⟨x,hx⟩
  exact isReduced_of_injective _ (asIso (U.ι.stalkMap t)).commRingCatIsoToRingEquiv.injective

end QuadraticProjection
end
end

section
open scoped TensorProduct
noncomputable section
namespace QuadraticProjection.Pencils

theorem regular_element {B : Type} [CommRing B] [IsArtinianRing B] [_root_.IsReduced B] (r : B) :
    ∃ y, r = r * (r * y) := by
  obtain ⟨n,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (R := B) (M := B) r 1
  refine ⟨y,?_⟩
  rw [smul_eq_mul, smul_eq_mul, mul_one] at hy
  have h : (r - r*(r*y))^(n+1) = 0 := by
    have h1 : (r - r*(r*y))^(n+1) = (r^n - r^n.succ*y) * (r * (1-r*y)^n) := by
      rw [show r - r*(r*y) = r*(1-r*y) by ring, mul_pow, pow_succ (1-r*y), Nat.succ_eq_add_one,
        pow_succ r]
      ring
    rw [h1,hy,sub_self,zero_mul]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)

end QuadraticProjection.Pencils
end
end

section
noncomputable section
namespace QuadraticProjection.Pencils

theorem irreducible_of_local {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U) : IrreducibleSpace X := by
  have hp : PreirreducibleSpace X := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hU hV hUn hVn
    have ho : IsOpen (closure U) := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨O,hO,hxO,hirr⟩ := h x
      refine ⟨O,fun y hy ↦ mem_closure_iff.mpr fun N hN hyN ↦ ?_,hO,hxO⟩
      obtain ⟨z,-,hz⟩ := hirr N U hN hU ⟨y,hy,hyN⟩ (mem_closure_iff.mp hx O hO hxO)
      exact ⟨z,hz⟩
    have hall : closure U = Set.univ :=
      IsClopen.eq_univ ⟨isClosed_closure,ho⟩ hUn.closure
    obtain ⟨v,hv⟩ := hVn
    obtain ⟨z,hz⟩ := mem_closure_iff.mp (hall ▸ Set.mem_univ v) V hV hv
    exact ⟨z,hz.2,hz.1⟩
  exact { hp with toNonempty := inferInstance }

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace QuadraticProjection.Pencils

theorem etale_idempotents {A T : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing T]
    [Algebra A T] [Algebra.Etale A T]
    : _root_.IsReduced T ∧
      ∀ a : T, ∃ t : T, t*t = t ∧ a*t = a ∧ ∀ y, a*y = 0 → t*y = 0 := by
  let K := FractionRing A
  let B := T ⊗[A] K
  have : Module.Flat A T := inferInstance
  have hinj : Function.Injective (algebraMap T B) := by
    intro x y h
    have hh := Module.Flat.lTensor_preserves_injective_linearMap (M := T)
      (Algebra.linearMap A K) (IsFractionRing.injective A K)
    have hx (z : T) : (Algebra.linearMap A K).lTensor T (z ⊗ₜ[A] (1:A)) = algebraMap T B z := by
      rw [LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]
      rfl
    have he := hh ((hx x).trans (h.trans (hx y).symm))
    have h1 := congrArg (TensorProduct.rid A T) he
    simpa using h1
  let e := Algebra.TensorProduct.comm A T K
  have : Algebra.Etale K (K ⊗[A] T) := inferInstance
  have : Module.Finite K (K ⊗[A] T) := Algebra.FormallyUnramified.finite_of_free K _
  have : IsArtinianRing (K ⊗[A] T) := IsArtinianRing.of_finite K _
  have : _root_.IsReduced (K ⊗[A] T) := Algebra.FormallyUnramified.isReduced_of_field K _
  have : IsArtinianRing B := e.symm.toRingEquiv.surjective.isArtinianRing
  have : _root_.IsReduced B := isReduced_of_injective e.toRingEquiv e.injective
  have hint (b : B) (hb : b*b = b) : ∃ t : T, algebraMap T B t = b := by
    have hi : IsIntegral T b := ⟨Polynomial.X^2 - Polynomial.X,
      by monicity!, by simp [pow_two,hb]⟩
    obtain ⟨z,hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := T)
      (B := K)).2 ⟨b,hi⟩
    have hz' : Algebra.TensorProduct.map (.id T T) (integralClosure A K).val z = b :=
      congrArg Subtype.val hz
    rw [← hz']
    clear hz hz'
    induction z with
    | zero => exact ⟨0,by simp⟩
    | add x y hx hy =>
      obtain ⟨s,hs⟩ := hx
      obtain ⟨t,ht⟩ := hy
      exact ⟨s+t,by rw [map_add,map_add,hs,ht]⟩
    | tmul x y =>
      obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp y.2
      refine ⟨a • x,?_⟩
      change (a • x) ⊗ₜ[A] (1:K) = x ⊗ₜ[A] (y:K)
      rw [TensorProduct.smul_tmul, ← ha, Algebra.smul_def, mul_one]
  refine ⟨isReduced_of_injective (algebraMap T B) hinj,fun x ↦ ?_⟩
  obtain ⟨c,hcx⟩ := regular_element (algebraMap T B x)
  have hbb : algebraMap T B x * c * (algebraMap T B x * c) = algebraMap T B x * c := by
    calc _ = (algebraMap T B x * (algebraMap T B x * c)) * c := by ring
      _ = _ := by rw [← hcx]
  obtain ⟨t,ht⟩ := hint _ hbb
  refine ⟨t,hinj (by rw [map_mul,ht,hbb]),hinj (by rw [map_mul,ht,← hcx]),fun y hy ↦ hinj ?_⟩
  calc algebraMap T B (t*y) = algebraMap T B (x*y) * c := by rw [map_mul,map_mul,ht]; ring
    _ = algebraMap T B 0 := by rw [hy,map_zero,zero_mul]

theorem local_irreducible {T : Type} [CommRing T] [IsNoetherianRing T] [_root_.IsReduced T]
    (H : ∀ a : T, ∃ t : T, t*t = t ∧ a*t = a ∧ ∀ y, a*y = 0 → t*y = 0) (x : PrimeSpectrum T) :
    ∃ O : Set (PrimeSpectrum T), IsOpen O ∧ x ∈ O ∧ IsPreirreducible O := by
  let S : Set (Ideal T) := {J | ∃ t : T, t*t = t ∧ t ∉ x.asIdeal ∧ J = Ideal.span {1-t}}
  have hS : S.Nonempty := ⟨_,1,one_mul 1,(Ideal.ne_top_iff_one _).mp x.2.ne_top,rfl⟩
  obtain ⟨J,⟨t,ht,htx,rfl⟩,hmax⟩ := (wellFounded_gt (α := Ideal T)).has_min S hS
  have min (s : T) (hs : s*s = s) (hst : s*t = s) (hsx : s ∉ x.asIdeal) : s = t := by
    have hle : Ideal.span {1-t} ≤ Ideal.span {1-s} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨1-t,by linear_combination -hst⟩
    have he : Ideal.span {1-t} = Ideal.span {1-s} :=
      hle.eq_of_not_lt (hmax _ ⟨s,hs,hsx,rfl⟩)
    have hm : 1-s ∈ Ideal.span {1-t} := he ▸ Ideal.mem_span_singleton_self _
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hm
    linear_combination -hst - t*hz + z*ht
  refine ⟨PrimeSpectrum.basicOpen t,(PrimeSpectrum.basicOpen t).isOpen,htx,?_⟩
  intro u v hu hv ⟨y,hy,hyu⟩ ⟨z,hz,hzv⟩
  obtain ⟨_,⟨a,rfl⟩,hya,hau⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hyu hu
  obtain ⟨_,⟨b,rfl⟩,hzb,hbv⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzv hv
  by_contra hn
  have hab : t*a*b = 0 := by
    apply IsNilpotent.eq_zero
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
    ext q
    constructor
    · intro hq
      have h1 : t*a*b ∉ q.asIdeal := hq
      exact (hn ⟨q,fun h ↦ h1 (by
        rw [mul_assoc]; exact q.asIdeal.mul_mem_right _ h),hau (fun h ↦ h1 (by
        rw [mul_comm t a, mul_assoc]; exact q.asIdeal.mul_mem_right _ h)),hbv (fun h ↦ h1
          (q.asIdeal.mul_mem_left _ h))⟩).elim
    · exact fun h ↦ h.elim
  obtain ⟨s,hs,has,hsy⟩ := H (t*a)
  have hsb := hsy b hab
  by_cases hsx : s*t ∈ x.asIdeal
  · have h1 : t - s*t = t := by
      apply min
      · linear_combination (1-2*s+s*s)*ht + t*hs
      · linear_combination (1-s)*ht
      · exact fun h ↦ htx (by simpa using x.asIdeal.add_mem h hsx)
    have h2 : t*a = 0 := by linear_combination -has - a*h1 - (a*s)*ht + (a*s)*ht
    have hty : t*a ∈ y.asIdeal := h2 ▸ y.asIdeal.zero_mem
    exact (y.2.mem_or_mem hty).elim hy hya
  · have h1 : s*t = t := by
      apply min
      · linear_combination t*t*hs + s*ht
      · linear_combination s*ht
      · exact hsx
    have h2 : t*b = 0 := by linear_combination -b*h1 + t*hsb
    have htz : t*b ∈ z.asIdeal := h2 ▸ z.asIdeal.zero_mem
    exact (z.2.mem_or_mem htz).elim hz hzb

theorem _root_.QuadraticProjection.PlaneCharts.irreducible {X : Space} (H : PlaneCharts X)
    [ConnectedSpace X.left] : IrreducibleSpace X.left := by
  apply irreducible_of_local
  intro x
  obtain ⟨U,hx,p,hp,-⟩ := H x
  obtain ⟨V,hV,hxV,-⟩ := exists_isAffineOpen_mem_and_subset
    (X := (U : Scheme)) (x := ⟨x,hx⟩) (U := ⊤) trivial
  let φ : PlaneRing →+* Γ((U : Scheme),V) := (Spec.preimage (hV.fromSpec ≫ p)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = hV.fromSpec ≫ p := Spec.map_preimage _
  letI := φ.toAlgebra
  have : Algebra.Etale PlaneRing Γ((U : Scheme),V) := by
    have hl : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ)) := by
      rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mp hl
  have : IsNoetherianRing Γ((U : Scheme),V) := Algebra.FiniteType.isNoetherianRing PlaneRing _
  obtain ⟨hr,hi⟩ := etale_idempotents (A := PlaneRing) (T := Γ((U : Scheme),V))
  have hxr : (⟨x,hx⟩ : (U : Scheme)) ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]; exact hxV
  obtain ⟨y,hy⟩ := hxr
  obtain ⟨O,hO,hyO,hirr⟩ := local_irreducible hi y
  let k := hV.fromSpec ≫ U.ι
  refine ⟨k '' O,k.isOpenEmbedding.isOpenMap O hO,⟨y,hyO,?_⟩,hirr.image _ k.continuous.continuousOn⟩
  change (hV.fromSpec ≫ U.ι) y = x
  rw [Scheme.Hom.comp_apply, hy]
  rfl

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
noncomputable section

namespace QuadraticProjection

open scoped KaehlerDifferential

section Tangents

variable {k R K : Type} [CommRing k] [CommRing R] [CommRing K]
  [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]

theorem lift_derivation [Algebra.FormallySmooth k R]
    (hp : Function.Surjective (algebraMap R K)) (d : Derivation k R K) :
    ∃ D : Derivation k R R, ∀ r, algebraMap R K (D r) = d r := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Algebra.linearMap R K) d.liftKaehlerDifferential hp
  refine ⟨g.compDer (KaehlerDifferential.D k R), fun r ↦ ?_⟩
  exact (LinearMap.congr_fun hg (KaehlerDifferential.D k R r)).trans
    (d.liftKaehlerDifferential_comp_D r)

theorem mixed_derivative [Algebra.FormallySmooth k R]
    (hp : Function.Surjective (algebraMap R K)) (d e : Derivation k R K)
    (s t u v : R) (h : s * v = t * u)
    (hs : algebraMap R K s = 0) (ht : algebraMap R K t = 0)
    (hu : algebraMap R K u = 0) (hv : algebraMap R K v = 0) :
    d v * e s + d s * e v = d u * e t + d t * e u := by
  obtain ⟨D, hD⟩ := lift_derivation hp d
  have H := congrArg e (congrArg D h)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, Algebra.smul_def,
    hs, ht, hu, hv, hD, zero_mul, zero_add] at H
  exact H

end Tangents

end QuadraticProjection
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection

section

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

def tangentDerivation [Algebra R k] (f : R →ₐ[k] DualNumber k)
    (h : ∀ r, (f r).fst = algebraMap R k r) : Derivation k R k :=
  Derivation.mk' ((TrivSqZeroExt.sndHom k k).comp f.toLinearMap) fun a b ↦ by
    change (f (a*b)).snd = a • (f b).snd + b • (f a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, h, h,
      Algebra.smul_def a, Algebra.smul_def b, smul_eq_mul, smul_eq_mul]

end
end QuadraticProjection
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Pencils

/-- coordinates on a chart: `none` is the parameter, `some (i,false)`, `some (i,true)` are x_i, y_i -/
abbrev Var := Option (Fin 4 × Bool)
abbrev Eqn := Fin 4 ⊕ Fin 3

section
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- homogeneous coordinates of 5+1/(x+2); `true` is the chart at infinity -/
def qNum (r : Bool) (x : A) : A := if r then 5+11*x else 5*x+11
def qDen (r : Bool) (x : A) : A := if r then 1+2*x else x+2
def chartSign (r : Bool) : ℂ := if r then -1 else 1
def cubicEq (r : Bool) (x y : A) : A := y^2 - algebraMap ℂ A (chartSign r) * (x^3-x)

def pencilEq (N D : Fin 4 → A) (n d : A) : Fin 3 → A :=
  ![N 0 * n * D 1 - D 0 * d * N 1,
    (N 0 - D 0)*n*d*D 2 - (N 0 - 2*D 0)*(d^2+n^2)*N 2,
    (N 0 - D 0)*n*d*D 3 - (N 0 - 3*D 0)*(d^2+2*n^2)*N 3]

def eqs (τ : Bool) (σ : Fin 4 → Bool) (w : Var → A) : Eqn → A :=
  Sum.elim (fun i ↦ cubicEq (σ i) (w (some (i,false))) (w (some (i,true))))
    (pencilEq (fun i ↦ qNum (σ i) (w (some (i,false)))) (fun i ↦ qDen (σ i) (w (some (i,false))))
      (qNum τ (w none)) (qDen τ (w none)))

theorem map_qNum (f : A →ₐ[ℂ] B) (r : Bool) (x : A) : f (qNum r x) = qNum r (f x) := by
  unfold qNum; split <;> simp [map_ofNat]

theorem map_qDen (f : A →ₐ[ℂ] B) (r : Bool) (x : A) : f (qDen r x) = qDen r (f x) := by
  unfold qDen; split <;> simp [map_ofNat]

theorem map_cubicEq (f : A →ₐ[ℂ] B) (r : Bool) (x y : A) :
    f (cubicEq r x y) = cubicEq r (f x) (f y) := by simp [cubicEq]

theorem map_eqs (f : A →ₐ[ℂ] B) (τ : Bool) (σ : Fin 4 → Bool) (w : Var → A) (k : Eqn) :
    f (eqs τ σ w k) = eqs τ σ (f ∘ w) k := by
  rcases k with i | i
  · exact map_cubicEq f _ _ _
  · fin_cases i <;> simp [eqs,pencilEq,map_qNum,map_qDen,map_ofNat]
end

/-- first-order displacement of `p` in direction `v` -/
def jet {ι : Type} (p v : ι → ℂ) : ι → DualNumber ℂ :=
  fun i ↦ TrivSqZeroExt.inl (p i) + TrivSqZeroExt.inr (v i)

/-- `v` is tangent at `p` to the incidence surface in the chart -/
def IsTangent (τ : Bool) (σ : Fin 4 → Bool) (p v : Var → ℂ) : Prop :=
  ∀ k, eqs τ σ (jet p v) k = 0

/-- the defining polynomials and coordinate ring of the surface chart -/
def polys (τ : Bool) (σ : Fin 4 → Bool) : Eqn → MvPolynomial Var ℂ := eqs τ σ MvPolynomial.X

abbrev ChartRing (τ : Bool) (σ : Fin 4 → Bool) : Type :=
  MvPolynomial Var ℂ ⧸ Ideal.span (Set.range (polys τ σ))

/-- coordinate ring of the ambient chart (only the four cubics) -/
abbrev AmbientRing (σ : Fin 4 → Bool) : Type :=
  MvPolynomial Var ℂ ⧸ Ideal.span (Set.range (fun i : Fin 4 ↦
    cubicEq (σ i) (MvPolynomial.X (R := ℂ) (some (i,false) : Var)) (MvPolynomial.X (some (i,true)))))

/-- coordinate ring of the chart of the fourth power -/
abbrev PowerRing (σ : Fin 4 → Bool) : Type :=
  MvPolynomial (Fin 4 × Bool) ℂ ⧸ Ideal.span (Set.range (fun i : Fin 4 ↦
    cubicEq (σ i) (MvPolynomial.X (R := ℂ) (i,false)) (MvPolynomial.X (i,true))))

/-- the affine scheme of an algebra, over the base -/
abbrev aff (A : Type) [CommRing A] [Algebra ℂ A] : Space :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

abbrev affMap {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) : aff B ⟶ aff A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext f.comp_algebraMap)

/-- a complex point of the affine scheme -/
abbrev affPoint {A : Type} [CommRing A] [Algebra ℂ A] (f : A →ₐ[ℂ] ℂ) : Point ⟶ aff A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp]
    exact (congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap)).trans (Spec.map_id _))

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
noncomputable section
namespace QuadraticProjection.Pencils

theorem ratio_scale {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ a = c * num (ratio a b) ∧ b = c * den (ratio a b) := by
  by_cases hb : b = 0
  · subst hb
    exact ⟨a,h.resolve_right (fun h ↦ h rfl),by simp [ratio,num],by simp [ratio,den]⟩
  · refine ⟨b,hb,?_,?_⟩
    · simp only [ratio,hb,if_false,num]
      field_simp
    · simp [ratio,hb,den]

theorem incidence_iff (N D : Fin 4 → ℂ) (n d : ℂ) (h : ∀ i, N i ≠ 0 ∨ D i ≠ 0)
    (h' : n ≠ 0 ∨ d ≠ 0) :
    incidence (fun i ↦ ratio (N i) (D i)) (ratio n d) ↔ ∀ k, pencilEq N D n d k = 0 := by
  obtain ⟨c0,hc0,n0,d0⟩ := ratio_scale (h 0)
  obtain ⟨c1,hc1,n1,d1⟩ := ratio_scale (h 1)
  obtain ⟨c2,hc2,n2,d2⟩ := ratio_scale (h 2)
  obtain ⟨c3,hc3,n3,d3⟩ := ratio_scale (h 3)
  obtain ⟨c,hc,hn,hd⟩ := ratio_scale h'
  set u0 := ratio (N 0) (D 0)
  set u1 := ratio (N 1) (D 1)
  set u2 := ratio (N 2) (D 2)
  set u3 := ratio (N 3) (D 3)
  set z := ratio n d
  have t1 : pencilEq N D n d 0 = c0*c*c1*(num u0*num z*den u1 - den u0*den z*num u1) := by
    change N 0 * n * D 1 - D 0 * d * N 1 = _
    rw [n0,d0,n1,d1,hn,hd]; ring
  have t2 : pencilEq N D n d 1 = c0*c^2*c2*((num u0-den u0)*num z*den z*den u2 -
      (num u0-2*den u0)*(den z^2+num z^2)*num u2) := by
    change (N 0 - D 0)*n*d*D 2 - (N 0 - 2*D 0)*(d^2+n^2)*N 2 = _
    rw [n0,d0,n2,d2,hn,hd]; ring
  have t3 : pencilEq N D n d 2 = c0*c^2*c3*((num u0-den u0)*num z*den z*den u3 -
      (num u0-3*den u0)*(den z^2+2*num z^2)*num u3) := by
    change (N 0 - D 0)*n*d*D 3 - (N 0 - 3*D 0)*(d^2+2*n^2)*N 3 = _
    rw [n0,d0,n3,d3,hn,hd]; ring
  have k1 : c0*c*c1 ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hc) hc1
  have k2 : c0*c^2*c2 ≠ 0 := mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero _ hc)) hc2
  have k3 : c0*c^2*c3 ≠ 0 := mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero _ hc)) hc3
  constructor
  · intro H k
    have h1 : num u0*num z*den u1 = den u0*den z*num u1 := H 1
    have h2 : (num u0-den u0)*num z*den z*den u2 =
      (num u0-2*den u0)*(den z^2+num z^2)*num u2 := H 2
    have h3 : (num u0-den u0)*num z*den z*den u3 =
      (num u0-3*den u0)*(den z^2+2*num z^2)*num u3 := H 3
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl|rfl|rfl
    · rw [t1,h1,sub_self,mul_zero]
    · rw [t2,h2,sub_self,mul_zero]
    · rw [t3,h3,sub_self,mul_zero]
  · intro H i
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp (t1.symm.trans (H 0))).resolve_left k1)
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp (t2.symm.trans (H 1))).resolve_left k2)
    have h3 := sub_eq_zero.mp ((mul_eq_zero.mp (t3.symm.trans (H 2))).resolve_left k3)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl|rfl|rfl|rfl
    · exact matchesLine_self u0
    · exact h1
    · exact h2
    · exact h3

end QuadraticProjection.Pencils
end
end

section
noncomputable section
namespace QuadraticProjection.Pencils
open MvPolynomial

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- first-order Taylor formula with square-zero displacements -/
theorem taylor {B : Type} [CommRing B] [Algebra ℂ B] (w e : ι → B) (he : ∀ i j, e i * e j = 0)
    (f : MvPolynomial ι ℂ) :
    aeval (fun i ↦ w i + e i) f = aeval w f + ∑ i, aeval w (pderiv i f) * e i := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have h1 (i : ι) : aeval w (pderiv i (p * X j)) * e i =
        aeval w (pderiv i p) * e i * w j + aeval w p * (if i = j then e i else 0) := by
      rw [Derivation.leibniz, pderiv_X]
      by_cases hij : i = j
      · subst hij
        simp
        ring
      · simp [Pi.single_apply, hij, Ne.symm hij]
        ring
    have h2 : (∑ i, aeval w (pderiv i p) * e i) * e j = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc,he,mul_zero]
    simp only [h1,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [map_mul,map_mul,hp,aeval_X,aeval_X]
    linear_combination h2

theorem aeval_jet (p v : ι → ℂ) (f : MvPolynomial ι ℂ) :
    aeval (jet p v) f = TrivSqZeroExt.inl (eval p f) +
      TrivSqZeroExt.inr (∑ i, eval p (pderiv i f) * v i) := by
  have h0 (q : MvPolynomial ι ℂ) :
      aeval (fun i ↦ (TrivSqZeroExt.inl (p i) : DualNumber ℂ)) q = TrivSqZeroExt.inl (eval p q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp; rfl
    | add a b ha hb => simp only [map_add,ha,hb,TrivSqZeroExt.inl_add]
    | mul_X a i ha => simp only [map_mul,ha,aeval_X,eval_X,TrivSqZeroExt.inl_mul]
  have h := taylor (B := DualNumber ℂ) (fun i ↦ TrivSqZeroExt.inl (p i))
    (fun i ↦ TrivSqZeroExt.inr (v i)) (fun i j ↦ TrivSqZeroExt.inr_mul_inr _ _ _) f
  refine h.trans ?_
  rw [h0]
  congr 1
  simp only [h0]
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_sum]
  · simp [TrivSqZeroExt.snd_sum,mul_comm]

/-- the square matrix of the linear parts of the equations and two coordinates -/
def bigMatrix (g : κ → MvPolynomial ι ℂ) (c : Fin 2 → ι) (r : κ ⊕ Fin 2 ≃ ι) :
    Matrix (κ ⊕ Fin 2) (κ ⊕ Fin 2) (MvPolynomial ι ℂ) :=
  fun a j ↦ Sum.elim (fun k ↦ pderiv (r j) (g k)) (fun b ↦ if r j = c b then 1 else 0) a

theorem bigMatrix_mulVec {B : Type} [CommRing B] [Algebra ℂ B] (g : κ → MvPolynomial ι ℂ)
    (c : Fin 2 → ι) (r : κ ⊕ Fin 2 ≃ ι) (w e : ι → B) :
    ((bigMatrix g c r).map (aeval w)).mulVec (e ∘ r) =
      Sum.elim (fun k ↦ ∑ i, aeval w (pderiv i (g k)) * e i) (fun b ↦ e (c b)) := by
  funext a
  rcases a with k | b
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, bigMatrix, Sum.elim_inl,
      Function.comp_apply]
    exact Equiv.sum_comp r (fun i ↦ aeval w (pderiv i (g k)) * e i)
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, bigMatrix, Sum.elim_inr,
      Function.comp_apply]
    rw [Equiv.sum_comp r (fun i ↦ aeval w (if i = c b then (1 : MvPolynomial ι ℂ) else 0) * e i)]
    rw [Finset.sum_eq_single (c b)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

theorem jacobian_ne_zero (g : κ → MvPolynomial ι ℂ) (p : ι → ℂ) (hp : ∀ k, eval p (g k) = 0)
    (c : Fin 2 → ι) (r : κ ⊕ Fin 2 ≃ ι)
    (hv : ∀ v : ι → ℂ, (∀ k, aeval (jet p v) (g k) = 0) → (∀ b, v (c b) = 0) → v = 0) :
    eval p (bigMatrix g c r).det ≠ 0 := by
  intro h
  have hd : ((bigMatrix g c r).map (aeval p)).det = 0 := by
    have h1 := (RingHom.map_det (aeval p : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toRingHom (bigMatrix g c r))
    refine h1.symm.trans ?_
    rw [← h]
    exact MvPolynomial.coe_aeval_eq_eval p ▸ rfl
  obtain ⟨v,hv0,hvz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  apply hv0
  have he : (v ∘ r.symm) ∘ r = v := by funext j; simp
  rw [← he, bigMatrix_mulVec] at hvz
  have hz : v ∘ r.symm = 0 := by
    apply hv
    · intro k
      have hk := congrFun hvz (Sum.inl k)
      rw [aeval_jet, hp]
      have hk' : ∑ i, eval p (pderiv i (g k)) * (v ∘ r.symm) i = 0 := by
        simpa [MvPolynomial.coe_aeval_eq_eval] using hk
      rw [hk']
      simp
    · intro b
      exact congrFun hvz (Sum.inr b)
  rw [← he, hz]
  rfl

/-- Newton correction modulo a square-zero ideal -/
theorem newton {B : Type} [CommRing B] [Algebra ℂ B] (I : Ideal B) (hI : ∀ x ∈ I, ∀ y ∈ I, x*y = 0)
    (g : κ → MvPolynomial ι ℂ) (c : Fin 2 → ι) (r : κ ⊕ Fin 2 ≃ ι) (w : ι → B)
    (hw : ∀ k, aeval w (g k) ∈ I) (hu : IsUnit (aeval w (bigMatrix g c r).det)) :
    ∃! e : ι → B, (∀ i, e i ∈ I) ∧ (∀ b, e (c b) = 0) ∧
      ∀ k, aeval (fun i ↦ w i + e i) (g k) = 0 := by
  let N := (bigMatrix g c r).map (aeval w)
  have hN : IsUnit N.det := by
    have h1 := (RingHom.map_det (aeval w : MvPolynomial ι ℂ →ₐ[ℂ] B).toRingHom (bigMatrix g c r))
    exact (show N.det = aeval w (bigMatrix g c r).det from h1.symm) ▸ hu
  let s : κ ⊕ Fin 2 → B := Sum.elim (fun k ↦ -aeval w (g k)) (fun _ ↦ 0)
  have key (e : ι → B) (he : ∀ i, e i ∈ I) :
      ((∀ b, e (c b) = 0) ∧ ∀ k, aeval (fun i ↦ w i + e i) (g k) = 0) ↔ N.mulVec (e ∘ r) = s := by
    rw [bigMatrix_mulVec]
    constructor
    · rintro ⟨h1,h2⟩
      funext a
      rcases a with k | b
      · have hk := h2 k
        rw [taylor w e (fun i j ↦ hI _ (he i) _ (he j))] at hk
        exact eq_neg_of_add_eq_zero_right hk
      · exact h1 b
    · intro h
      refine ⟨fun b ↦ congrFun h (Sum.inr b),fun k ↦ ?_⟩
      rw [taylor w e (fun i j ↦ hI _ (he i) _ (he j))]
      have hk : ∑ i, aeval w (pderiv i (g k)) * e i = -aeval w (g k) := congrFun h (Sum.inl k)
      rw [hk,add_neg_cancel]
  let u := N⁻¹.mulVec s
  have hs (a) : s a ∈ I := by
    rcases a with k | b
    · exact I.neg_mem (hw k)
    · exact I.zero_mem
  have hui (j) : u j ∈ I := I.sum_mem fun a _ ↦ I.mul_mem_left _ (hs a)
  have hur : (u ∘ r.symm) ∘ r = u := by funext j; simp
  refine ⟨u ∘ r.symm,⟨fun i ↦ hui _,(key _ fun i ↦ hui _).mpr ?_⟩,?_⟩
  · change N.mulVec ((u ∘ r.symm) ∘ r) = s
    rw [hur]
    change N.mulVec (N⁻¹.mulVec s) = s
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hN, Matrix.one_mulVec]
  · rintro e ⟨he,hc⟩
    have h1 := (key e he).mp hc
    funext i
    have h2 : e ∘ r = u := by
      change _ = N⁻¹.mulVec s
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec]
    have h3 := congrFun h2 (r.symm i)
    simpa using h3

end QuadraticProjection.Pencils
end
end

section
noncomputable section
namespace QuadraticProjection.Pencils
open MvPolynomial

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev Loc (g : κ → MvPolynomial ι ℂ) (h : MvPolynomial ι ℂ) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) h)

def toLoc (g : κ → MvPolynomial ι ℂ) (h : MvPolynomial ι ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] Loc g h :=
  (IsScalarTower.toAlgHom ℂ (MvPolynomial ι ℂ ⧸ Ideal.span (Set.range g)) (Loc g h)).comp
    (Ideal.Quotient.mkₐ ℂ _)

theorem toLoc_zero (g : κ → MvPolynomial ι ℂ) (h : MvPolynomial ι ℂ) (k : κ) :
    toLoc g h (g k) = 0 := by
  change algebraMap _ (Loc g h) (Ideal.Quotient.mk (Ideal.span (Set.range g)) (g k)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k)), map_zero]

theorem toLoc_unit (g : κ → MvPolynomial ι ℂ) (h : MvPolynomial ι ℂ) : IsUnit (toLoc g h h) :=
  IsLocalization.Away.algebraMap_isUnit (S := Loc g h)
    (Ideal.Quotient.mk (Ideal.span (Set.range g)) h)

theorem loc_ext {B : Type} [CommRing B] {g : κ → MvPolynomial ι ℂ} {h : MvPolynomial ι ℂ}
    {u v : Loc g h →+* B} (huv : ∀ f, u (toLoc g h f) = v (toLoc g h f)) : u = v := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span (Set.range g)) h))
  apply Ideal.Quotient.ringHom_ext
  exact RingHom.ext huv

theorem loc_desc {B : Type} [CommRing B] [Algebra ℂ B] {g : κ → MvPolynomial ι ℂ}
    {h : MvPolynomial ι ℂ} (w : ι → B) (hw : ∀ k, aeval w (g k) = 0) (hu : IsUnit (aeval w h)) :
    ∃ u : Loc g h →+* B, ∀ f, u (toLoc g h f) = aeval w f := by
  let q : (MvPolynomial ι ℂ ⧸ Ideal.span (Set.range g)) →+* B :=
    Ideal.Quotient.lift _ (aeval w : MvPolynomial ι ℂ →ₐ[ℂ] B).toRingHom (by
      intro a ha
      have hle : Ideal.span (Set.range g) ≤
          RingHom.ker (aeval w : MvPolynomial ι ℂ →ₐ[ℂ] B).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨k,rfl⟩
        exact hw k
      exact hle ha)
  have hq (f) : q (Ideal.Quotient.mk _ f) = aeval w f := rfl
  refine ⟨IsLocalization.Away.lift (S := Loc g h) (Ideal.Quotient.mk _ h) (g := q)
    (by rw [hq]; exact hu),fun f ↦ ?_⟩
  exact IsLocalization.Away.lift_eq _ _ _

theorem unit_mod {B : Type} [CommRing B] (I : Ideal B) (hI : I^2 = ⊥) (u : B)
    (hu : IsUnit (Ideal.Quotient.mk I u)) : IsUnit u := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  have hz : u*y-1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy, map_one, sub_self]
  have hs : (u*y-1)*(u*y-1) = 0 := by
    have hm : (u*y-1)*(u*y-1) ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hz hz
    rwa [hI] at hm
  apply IsUnit.of_mul_eq_one (y*(2-u*y))
  linear_combination -hs

theorem etale_core {T : Type} [CommRing T] [Algebra ℂ T] (l : MvPolynomial ι ℂ →ₐ[ℂ] T)
    (g : κ → MvPolynomial ι ℂ) (c : Fin 2 → ι) (hc : Function.Injective c)
    (r : κ ⊕ Fin 2 ≃ ι) (h : MvPolynomial ι ℂ) (hh : h = (bigMatrix g c r).det)
    (lz : ∀ k, l (g k) = 0) (lu : IsUnit (l h))
    (lext : ∀ {B : Type} [CommRing B] {u v : T →+* B}, (∀ f, u (l f) = v (l f)) → u = v)
    (ldesc : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (w : ι → B), (∀ k, aeval w (g k) = 0) →
      IsUnit (aeval w h) → ∃ u : T →+* B, ∀ f, u (l f) = aeval w f)
    (lfp : Algebra.FinitePresentation ℂ T) :
    (aeval (fun b ↦ l (X (c b))) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] T).toRingHom.Etale := by
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] T := aeval (fun b ↦ l (X (c b)))
  letI : Algebra (MvPolynomial (Fin 2) ℂ) T := φ.toRingHom.toAlgebra
  have tw : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) (T) :=
    .of_algebraMap_eq fun z ↦ (φ.commutes z).symm
  have hX (b) : algebraMap (MvPolynomial (Fin 2) ℂ) (T) (X b) = l (X (c b)) :=
    aeval_X _ _
  change Algebra.Etale (MvPolynomial (Fin 2) ℂ) (T)
  have hfp : Algebra.FinitePresentation (MvPolynomial (Fin 2) ℂ) (T) := by
    exact Algebra.FinitePresentation.of_restrict_scalars_finitePresentation ℂ _ _
  have hfe : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) (T) := by
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro B _ _ I hI
    have hI' : ∀ x ∈ I, ∀ y ∈ I, x*y = 0 := by
      intro x hx y hy
      have hm : x*y ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
      rwa [hI] at hm
    let _ : Algebra ℂ B := ((algebraMap (MvPolynomial (Fin 2) ℂ) B).comp C).toAlgebra
    have ev {D : Type} [CommRing D] [Algebra ℂ D] [Algebra (MvPolynomial (Fin 2) ℂ) D]
        (hD : ∀ z : ℂ, algebraMap (MvPolynomial (Fin 2) ℂ) D (C z) = algebraMap ℂ D z)
        (u : T →ₐ[MvPolynomial (Fin 2) ℂ] D) (f : MvPolynomial ι ℂ) :
        u (l f) = aeval (fun i ↦ u (l (X i))) f := by
      have he : (u : T →+* D).comp (l).toRingHom =
          (aeval (fun i ↦ u (l (X i))) : MvPolynomial ι ℂ →ₐ[ℂ] D).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro z
          change u (l (C z)) = aeval _ (C z)
          rw [aeval_C, ← hD, ← u.commutes]
          congr 1
          exact ((l).commutes z).trans (φ.commutes z).symm
        · intro i
          change u (l (X i)) = aeval _ (X i)
          rw [aeval_X]
      exact RingHom.congr_fun he f
    constructor
    · intro u v huv
      have huv' (t) : Ideal.Quotient.mk I (u t) = Ideal.Quotient.mk I (v t) :=
        DFunLike.congr_fun huv t
      let w : ι → B := fun i ↦ u (l (X i))
      let w' : ι → B := fun i ↦ v (l (X i))
      have hwz (k) : aeval w (g k) = 0 := by rw [← ev (fun _ ↦ rfl) u, lz, map_zero]
      have hwz' (k) : aeval w' (g k) = 0 := by rw [← ev (fun _ ↦ rfl) v, lz, map_zero]
      have hwu : IsUnit (aeval w h) := by
        rw [← ev (fun _ ↦ rfl) u]
        exact lu.map u
      have hN := newton I hI' g c r w (fun k ↦ by rw [hwz]; exact I.zero_mem) (hh ▸ hwu)
      have hz : (fun i ↦ w' i - w i) = fun _ ↦ 0 := by
        apply hN.unique
        · refine ⟨fun i ↦ ?_,fun b ↦ ?_,fun k ↦ ?_⟩
          · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
            exact (huv' _).symm
          · change v (l (X (c b))) - u (l (X (c b))) = 0
            rw [← hX, u.commutes, v.commutes, sub_self]
          · simpa using hwz' k
        · exact ⟨fun _ ↦ I.zero_mem,fun _ ↦ rfl,fun k ↦ by simpa using hwz k⟩
      have hww : w = w' := by
        funext i
        exact (sub_eq_zero.mp (congrFun hz i)).symm
      apply AlgHom.coe_ringHom_injective
      apply lext
      intro f
      change u _ = v _
      rw [ev (fun _ ↦ rfl) u, ev (fun _ ↦ rfl) v]
      exact congrArg (fun q ↦ aeval q f) hww
    · intro u
      choose w₀ hw₀ using fun i ↦ Ideal.Quotient.mk_surjective (u (l (X i)))
      let w : ι → B := Function.extend c (fun b ↦ algebraMap (MvPolynomial (Fin 2) ℂ) B (X b)) w₀
      have hwc (b) : w (c b) = algebraMap (MvPolynomial (Fin 2) ℂ) B (X b) := hc.extend_apply _ _ _
      have hw (i) : Ideal.Quotient.mk I (w i) = u (l (X i)) := by
        by_cases hi : ∃ b, c b = i
        · obtain ⟨b,rfl⟩ := hi
          rw [hwc, ← hX, u.commutes]
          rfl
        · rw [show w i = w₀ i from Function.extend_apply' _ _ _ hi]
          exact hw₀ i
      have red (w' : ι → B) (h' : ∀ i, Ideal.Quotient.mk I (w' i) = u (l (X i))) (f) :
          Ideal.Quotient.mk I (aeval w' f) = u (l f) := by
        rw [ev (fun _ ↦ rfl) u]
        have hc' : (Ideal.Quotient.mkₐ ℂ I).comp (aeval w') =
            aeval (fun i ↦ Ideal.Quotient.mk I (w' i)) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp
        exact (DFunLike.congr_fun hc' f).trans (congrArg (fun q ↦ aeval q f) (funext h'))
      have hunit (w' : ι → B) (h' : ∀ i, Ideal.Quotient.mk I (w' i) = u (l (X i))) :
          IsUnit (aeval w' h) := by
        apply unit_mod I hI
        rw [red w' h']
        exact lu.map u
      obtain ⟨e,⟨he,hec,hek⟩,-⟩ := newton I hI' g c r w (fun k ↦ by
        rw [← Ideal.Quotient.eq_zero_iff_mem, red w hw, lz, map_zero]) (hh ▸ hunit w hw)
      have hwe (i) : Ideal.Quotient.mk I (w i + e i) = u (l (X i)) := by
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (he i), add_zero, hw]
      obtain ⟨v,hv⟩ := ldesc (fun i ↦ w i + e i) hek (hunit _ hwe)
      have hvA (a) : v (algebraMap (MvPolynomial (Fin 2) ℂ) (T) a) = algebraMap (MvPolynomial (Fin 2) ℂ) B a := by
        have hs : v.comp (algebraMap (MvPolynomial (Fin 2) ℂ) (T)) = algebraMap (MvPolynomial (Fin 2) ℂ) B := by
          apply MvPolynomial.ringHom_ext
          · intro z
            change v (φ (C z)) = _
            rw [show φ (C z) = l (C z) from
              (φ.commutes z).trans ((l).commutes z).symm, hv, aeval_C]
            rfl
          · intro b
            change v (algebraMap (MvPolynomial (Fin 2) ℂ) T (X b)) = _
            rw [hX, hv, aeval_X, hec, add_zero, hwc]
        exact RingHom.congr_fun hs a
      refine ⟨{ v with commutes' := hvA },?_⟩
      apply AlgHom.coe_ringHom_injective
      apply lext
      intro f
      change Ideal.Quotient.mk I (v (l f)) = u (l f)
      rw [hv]
      exact red _ hwe f
  exact ⟨hfe,hfp⟩

theorem etale_of_matrix (g : κ → MvPolynomial ι ℂ) (c : Fin 2 → ι) (hc : Function.Injective c)
    (r : κ ⊕ Fin 2 ≃ ι) :
    (aeval (fun b ↦ toLoc g (bigMatrix g c r).det (X (c b))) :
      MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Loc g (bigMatrix g c r).det).toRingHom.Etale := by
  have h1 : Algebra.FinitePresentation ℂ (MvPolynomial ι ℂ ⧸ Ideal.span (Set.range g)) :=
    .quotient ⟨(Set.finite_range g).toFinset,by simp⟩
  have h2 : Algebra.FinitePresentation (MvPolynomial ι ℂ ⧸ Ideal.span (Set.range g))
      (Loc g (bigMatrix g c r).det) :=
    IsLocalization.Away.finitePresentation
      (Ideal.Quotient.mk (Ideal.span (Set.range g)) (bigMatrix g c r).det)
  exact etale_core (toLoc g _) g c hc r _ rfl (toLoc_zero g _) (toLoc_unit g _)
    (fun hf ↦ loc_ext hf) (fun w h1 h2 ↦ loc_desc w h1 h2) (.trans ℂ (MvPolynomial ι ℂ ⧸ Ideal.span (Set.range g)) _)

theorem etale_of_jets (hcard : Fintype.card ι = Fintype.card κ + 2) (g : κ → MvPolynomial ι ℂ)
    (p : ι → ℂ) (hp : ∀ k, eval p (g k) = 0) (c₁ c₂ : ι)
    (hv : ∀ v : ι → ℂ, (∀ k, aeval (jet p v) (g k) = 0) → v c₁ = 0 → v c₂ = 0 → v = 0) :
    ∃ h : MvPolynomial ι ℂ, eval p h ≠ 0 ∧
      ∃ φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Loc g h, φ.toRingHom.Etale := by
  let r : κ ⊕ Fin 2 ≃ ι := Fintype.equivOfCardEq (by simp [hcard])
  let c : Fin 2 → ι := ![c₁,c₂]
  have hd := jacobian_ne_zero g p hp c r (fun v h1 h2 ↦ hv v h1 (h2 0) (h2 1))
  have hc : Function.Injective c := by
    by_contra hn
    apply hd
    have h01 : c 0 = c 1 := by
      by_contra h01
      apply hn
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (h01 hab).elim
      · exact (h01 hab.symm).elim
      · rfl
    rw [Matrix.det_zero_of_row_eq (i := Sum.inr 0) (j := Sum.inr 1) (by simp) (by
      funext j
      simp only [bigMatrix, Sum.elim_inr, h01]), map_zero]
  exact ⟨_,hd,_,etale_of_matrix g c hc r⟩

end
end QuadraticProjection.Pencils
end
end

section
noncomputable section
namespace QuadraticProjection.Pencils

theorem aeval_polys {B : Type} [CommRing B] [Algebra ℂ B] (τ : Bool) (σ : Fin 4 → Bool)
    (w : Var → B) (k : Eqn) : MvPolynomial.aeval w (polys τ σ k) = eqs τ σ w k := by
  rw [polys, map_eqs]
  congr 1
  funext i
  exact MvPolynomial.aeval_X w i

theorem chart_etale (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ) (hp : ∀ k, eqs τ σ p k = 0)
    (h : ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0) :
    ∃ s : MvPolynomial Var ℂ, MvPolynomial.eval p s ≠ 0 ∧
      ∃ φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Loc (polys τ σ) s, φ.toRingHom.Etale := by
  obtain ⟨c₁,c₂,h⟩ := h
  refine etale_of_jets (by simp [Fintype.card_option]) (polys τ σ) p (fun k ↦ ?_) c₁ c₂
    (fun v hv ↦ h v fun k ↦ ?_)
  · rw [← MvPolynomial.coe_aeval_eq_eval, ← hp k]
    exact aeval_polys τ σ p k
  · rw [← aeval_polys]
    exact hv k

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Pencils

theorem exists_hom {S A : Type} [CommRing S] [CommRing A] {Z : Scheme.{0}}
    (κ : Spec (CommRingCat.of S) ⟶ Z) [IsOpenImmersion κ] (g : Spec (CommRingCat.of A) ⟶ Z)
    (H : Set.range g ⊆ Set.range κ) :
    ∃ φ : S →+* A, Spec.map (CommRingCat.ofHom φ) ≫ κ = g := by
  refine ⟨(Spec.preimage (IsOpenImmersion.lift κ g H)).hom,?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem factor_not_smooth {X Y : Space} (f : X ⟶ Y) [AlgebraicGeometry.IsReduced X.left]
    [LocallyOfFiniteType X.hom] {V : Scheme.{0}} (π : X.left ⟶ V) (ι : V ⟶ Y.left)
    [IsClosedImmersion ι] (hπ : π ≫ ι = f.left)
    (hinj : ∀ U : Y.left.affineOpens, Function.Injective (π.app (ι ⁻¹ᵁ U)).hom)
    {R : Type} [CommRing R] [Algebra ℂ R] (k : aff R ⟶ Y) [IsOpenImmersion k.left]
    (a b c d : R)
    (hrel : ∀ (x : Point ⟶ X) (r : R →ₐ[ℂ] ℂ), x ≫ f = affPoint r ≫ k → r a * r b = r c * r d)
    (δ ε : R →ₐ[ℂ] DualNumber ℂ) (vδ vε : DualPoint ⟶ X)
    (hδ : vδ.left ≫ f.left = Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ k.left)
    (hε : vε.left ≫ f.left = Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ k.left)
    (same : ∀ r, (δ r).fst = (ε r).fst)
    (ha : (δ a).fst = 0) (hb : (δ b).fst = 0) (hc : (δ c).fst = 0) (hd : (δ d).fst = 0)
    (hne : (δ b).snd*(ε a).snd + (δ a).snd*(ε b).snd ≠
      (δ d).snd*(ε c).snd + (δ c).snd*(ε d).snd) :
    ¬ AlgebraicGeometry.Smooth (ι ≫ Y.hom) := by
  intro hsm
  have : IsAffine (aff R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  let U : Y.left.Opens := k.left.opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange k.left
  let W := ι ⁻¹ᵁ U
  have hW : IsAffineOpen W := hU.preimage ι
  have hr : Set.range (hW.fromSpec ≫ ι) ⊆ Set.range k.left := by
    rintro _ ⟨y,rfl⟩
    have hy : hW.fromSpec y ∈ (W : Set _) := by rw [← hW.range_fromSpec]; exact ⟨y,rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hy
  obtain ⟨q,hq⟩ := exists_hom k.left (hW.fromSpec ≫ ι) hr
  have lift {A : Type} [CommRing A] (w : Spec (CommRingCat.of A) ⟶ X.left) (φ : R →+* A)
      (hw : w ≫ f.left = Spec.map (CommRingCat.ofHom φ) ≫ k.left) :
      ∃ ψ : Γ(V,W) →+* A,
        Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec = w ≫ π ∧ ψ.comp q = φ := by
    obtain ⟨ψ,hψ⟩ := exists_hom hW.fromSpec (w ≫ π) (by
      rw [hW.range_fromSpec]
      rintro _ ⟨y,rfl⟩
      change ι ((w ≫ π) y) ∈ Set.range k.left
      rw [← Scheme.Hom.comp_apply, Category.assoc, hπ, hw]
      exact ⟨_,(Scheme.Hom.comp_apply _ _ _).symm⟩)
    refine ⟨ψ,hψ,?_⟩
    have hh : CommRingCat.ofHom q ≫ CommRingCat.ofHom ψ = CommRingCat.ofHom φ := by
      apply Spec.map_injective
      rw [← cancel_mono k.left, Spec.map_comp, Category.assoc, hq, ← Category.assoc, hψ,
        Category.assoc, hπ, hw]
    exact congrArg CommRingCat.Hom.hom hh
  have hrelT : q a * q b = q c * q d := by
    have hinj' : Function.Injective (π.app W).hom := hinj ⟨U,hU⟩
    rw [← sub_eq_zero]
    generalize ht : q a * q b - q c * q d = t
    apply hinj'
    rw [map_zero]
    apply eq_zero_of_basicOpen_eq_bot
    by_contra hn
    have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
    have hO : (X.left.basicOpen ((π.app W).hom t) : Set X.left).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact fun h ↦ hn (TopologicalSpace.Opens.ext h)
    obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints hO
      (X.left.basicOpen ((π.app W).hom t)).isOpen.isLocallyClosed
    let p : Point ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hxc)
      (pointOfClosedPoint_comp X.hom x hxc)
    have hpx : p.left center = x := pointOfClosedPoint_apply _ _ _ _
    have hx1 : π x ∈ V.basicOpen t := by
      have h2 : x ∈ X.left.basicOpen ((π.app W).hom t) := hx
      rw [← Scheme.preimage_basicOpen] at h2
      exact h2
    have hxW : π x ∈ W := Scheme.basicOpen_le _ _ hx1
    obtain ⟨φ,hφ⟩ := exists_hom k.left (p.left ≫ f.left) (by
      rintro _ ⟨y,rfl⟩
      have hy : y = center := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
      subst hy
      rw [← hπ, Scheme.Hom.comp_apply, hpx, Scheme.Hom.comp_apply]
      exact hxW)
    have hlin : CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom φ =
        𝟙 (CommRingCat.of ℂ) := by
      apply Spec.map_injective
      have hk : k.left ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := Over.w k
      have h1 : (Spec.map (CommRingCat.ofHom φ) ≫ k.left) ≫ Y.hom = 𝟙 Base := by
        rw [hφ, Category.assoc, Over.w f]
        exact Over.w p
      rw [Spec.map_comp, Spec.map_id, ← hk, ← Category.assoc]
      exact h1
    let r : R →ₐ[ℂ] ℂ := { φ with commutes' := fun z ↦ congr(($hlin).hom z) }
    have he := hrel p r (Over.OverMorphism.ext hφ.symm)
    obtain ⟨ψ,hψ,hψq⟩ := lift p.left φ hφ.symm
    have hz : ψ t = 0 := by
      have hq' (z : R) : ψ (q z) = r z := RingHom.congr_fun hψq z
      rw [← ht, map_sub, map_mul, map_mul, hq', hq', hq', hq', he, sub_self]
    have hmem : (Spec.map (CommRingCat.ofHom ψ)) center ∈
        hW.fromSpec ⁻¹ᵁ V.basicOpen t := by
      change hW.fromSpec ((Spec.map (CommRingCat.ofHom ψ)) center) ∈ V.basicOpen t
      rw [← Scheme.Hom.comp_apply, hψ, Scheme.Hom.comp_apply, hpx]
      exact hx1
    rw [hW.fromSpec_preimage_basicOpen] at hmem
    apply hmem
    change ψ t ∈ (center : PrimeSpectrum ℂ).asIdeal
    rw [hz]
    exact zero_mem _
  let cT : ℂ →+* Γ(V,W) := (Spec.preimage (hW.fromSpec ≫ ι ≫ Y.hom)).hom
  have sT : Spec.map (CommRingCat.ofHom cT) = hW.fromSpec ≫ ι ≫ Y.hom := Spec.map_preimage _
  let _ := cT.toAlgebra
  have : Algebra.FormallySmooth ℂ Γ(V,W) := by
    have hl : AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom cT)) := by
      have : AlgebraicGeometry.Smooth (ι ≫ Y.hom) := hsm
      rw [sT]; infer_instance
    have hs := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mp hl
    exact hs.formallySmooth
  have lin (v : DualPoint ⟶ X) (ψ : Γ(V,W) →+* DualNumber ℂ)
      (hψ : Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec = v.left ≫ π) :
      ψ.comp cT = algebraMap ℂ (DualNumber ℂ) := by
    have hh : CommRingCat.ofHom cT ≫ CommRingCat.ofHom ψ =
        CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)) := by
      apply Spec.map_injective
      have h1 : (v.left ≫ π) ≫ ι ≫ Y.hom = DualPoint.hom := by
        rw [Category.assoc, ← Category.assoc π, hπ, Over.w f, Over.w v]
      rw [Spec.map_comp, sT, ← Category.assoc, hψ]
      exact h1
    exact congrArg CommRingCat.Hom.hom hh
  obtain ⟨D₀,hD,hDq⟩ := lift vδ.left δ.toRingHom hδ
  obtain ⟨E₀,hE,hEq⟩ := lift vε.left ε.toRingHom hε
  let D : Γ(V,W) →ₐ[ℂ] DualNumber ℂ :=
    { D₀ with commutes' := RingHom.congr_fun (lin vδ D₀ hD) }
  let F : Γ(V,W) →ₐ[ℂ] DualNumber ℂ :=
    { E₀ with commutes' := RingHom.congr_fun (lin vε E₀ hE) }
  have hDv (r : R) : D (q r) = δ r := RingHom.congr_fun hDq r
  have hFv (r : R) : F (q r) = ε r := RingHom.congr_fun hEq r
  let fs : DualNumber ℂ →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
  have hsame : fs.comp D₀ = fs.comp E₀ := by
    have hh : CommRingCat.ofHom D₀ ≫ CommRingCat.ofHom fs =
        CommRingCat.ofHom E₀ ≫ CommRingCat.ofHom fs := by
      apply Spec.map_injective
      rw [← cancel_mono hW.fromSpec, ← cancel_mono ι]
      have hrs : CommRingCat.ofHom δ.toRingHom ≫ CommRingCat.ofHom fs =
          CommRingCat.ofHom ε.toRingHom ≫ CommRingCat.ofHom fs :=
        CommRingCat.hom_ext (RingHom.ext same)
      have hk := congrArg (fun z ↦ Spec.map z ≫ k.left) hrs
      simp only [Spec.map_comp, Category.assoc] at hk ⊢
      have e₁ : (vδ.left ≫ π) ≫ ι = vδ.left ≫ f.left := by rw [Category.assoc, hπ]
      have e₂ : (vε.left ≫ π) ≫ ι = vε.left ≫ f.left := by rw [Category.assoc, hπ]
      rw [← Category.assoc (Spec.map (CommRingCat.ofHom D₀)), hD,
        ← Category.assoc (Spec.map (CommRingCat.ofHom E₀)), hE]
      exact (congrArg (fun z ↦ Spec.map (CommRingCat.ofHom fs) ≫ z) (e₁.trans hδ)).trans
        (hk.trans (congrArg (fun z ↦ Spec.map (CommRingCat.ofHom fs) ≫ z) (e₂.trans hε)).symm)
    exact congrArg CommRingCat.Hom.hom hh
  let P : Γ(V,W) →ₐ[ℂ] ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp D
  let _ : Algebra Γ(V,W) ℂ := P.toRingHom.toAlgebra
  have hP (z : Γ(V,W)) : algebraMap Γ(V,W) ℂ z = (D z).fst := rfl
  have hsurj : Function.Surjective (algebraMap Γ(V,W) ℂ) :=
    fun z ↦ ⟨algebraMap ℂ _ z,P.commutes z⟩
  have : IsScalarTower ℂ Γ(V,W) ℂ := .of_algebraMap_eq fun z ↦ (P.commutes z).symm
  let d₁ := tangentDerivation D (fun _ ↦ rfl)
  let d₂ := tangentDerivation F (fun z ↦ (RingHom.congr_fun hsame z).symm)
  have H := mixed_derivative hsurj d₁ d₂ (q a) (q c) (q d) (q b) hrelT
    (by rw [hP, hDv, ha]) (by rw [hP, hDv, hc]) (by rw [hP, hDv, hd]) (by rw [hP, hDv, hb])
  apply hne
  have e₁ (r : R) : d₁ (q r) = (δ r).snd := congrArg TrivSqZeroExt.snd (hDv r)
  have e₂ (r : R) : d₂ (q r) = (ε r).snd := congrArg TrivSqZeroExt.snd (hFv r)
  simpa only [e₁,e₂] using H

theorem image_not_smooth {X Y : Space} (f : X ⟶ Y) [AlgebraicGeometry.IsReduced X.left]
    [LocallyOfFiniteType X.hom] [QuasiCompact f.left]
    {R : Type} [CommRing R] [Algebra ℂ R] (k : aff R ⟶ Y) [IsOpenImmersion k.left]
    (a b c d : R)
    (hrel : ∀ (x : Point ⟶ X) (r : R →ₐ[ℂ] ℂ), x ≫ f = affPoint r ≫ k → r a * r b = r c * r d)
    (δ ε : R →ₐ[ℂ] DualNumber ℂ) (vδ vε : DualPoint ⟶ X)
    (hδ : vδ.left ≫ f.left = Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ k.left)
    (hε : vε.left ≫ f.left = Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ k.left)
    (same : ∀ r, (δ r).fst = (ε r).fst)
    (ha : (δ a).fst = 0) (hb : (δ b).fst = 0) (hc : (δ c).fst = 0) (hd : (δ d).fst = 0)
    (hne : (δ b).snd*(ε a).snd + (δ a).snd*(ε b).snd ≠
      (δ d).snd*(ε c).snd + (δ c).snd*(ε d).snd) :
    ¬ AlgebraicGeometry.Smooth (f.left.imageι ≫ Y.hom) :=
  factor_not_smooth f f.left.toImage f.left.imageι f.left.toImage_imageι
    (fun U ↦ f.left.toImage_app_injective U) k a b c d hrel δ ε vδ vε hδ hε same ha hb hc hd hne

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace QuadraticProjection.Pencils

/-- a closed subscheme of an open piece with the same points is open in a reduced closed subscheme -/
theorem closed_local_model {M X N W : Scheme.{0}} (i : X ⟶ M) [IsClosedImmersion i]
    [AlgebraicGeometry.IsReduced X] (k : N ⟶ M) [IsOpenImmersion k] (m : W ⟶ N)
    [IsClosedImmersion m] (j : W ⟶ X) (hj : j ≫ i = m ≫ k)
    (hs : ∀ n : N, k n ∈ Set.range i → n ∈ Set.range m) : IsOpenImmersion j := by
  let t : W ⟶ pullback i k := pullback.lift j m hj
  have h1 : t ≫ pullback.fst i k = j := pullback.lift_fst _ _ _
  have h2 : t ≫ pullback.snd i k = m := pullback.lift_snd _ _ _
  have hr : AlgebraicGeometry.IsReduced (pullback i k) :=
    isReduced_of_isOpenImmersion (pullback.fst i k)
  have hc : IsClosedImmersion t := by
    have : IsClosedImmersion (t ≫ pullback.snd i k) := by rw [h2]; infer_instance
    exact .of_comp t (pullback.snd i k)
  have hsurj : Surjective t := by
    constructor
    intro z
    obtain ⟨w,hw⟩ := hs (pullback.snd i k z) ⟨pullback.fst i k z,by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]⟩
    refine ⟨w,(pullback.snd i k).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, h2, hw]
  have hiso : IsIso t := isIso_of_isClosedImmersion_of_surjective t
  rw [← h1]
  infer_instance

/-- a map from a reduced scheme into a closed set factors through the reduced closed subscheme -/
theorem factor_reduced {M C : Scheme.{0}} [AlgebraicGeometry.IsReduced C] (g : C ⟶ M)
    [QuasiCompact g] (Z : TopologicalSpace.Closeds M) (h : Set.range g ⊆ Z) :
    ∃ l : C ⟶ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme,
      l ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = g := by
  have H : (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.ker ≤ g.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot,
      ← Scheme.nilradical_eq_bot (X := C),
      ← Scheme.IdealSheafData.vanishingIdeal_top (X := C),
      Scheme.IdealSheafData.map_vanishingIdeal]
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    rw [TopologicalSpace.Closeds.closure_le, TopologicalSpace.Closeds.coe_top, Set.image_univ]
    exact h
  exact ⟨IsClosedImmersion.lift _ g H,IsClosedImmersion.lift_fac _ g H⟩

end QuadraticProjection.Pencils
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open scoped KaehlerDifferential
noncomputable section
namespace QuadraticProjection.Pencils

theorem unramified_alg {A S : Type} [CommRing A] [CommRing S] [Algebra ℂ A] [Algebra ℂ S]
    [Algebra A S] [IsScalarTower ℂ A S] [Algebra.FiniteType ℂ S]
    (h : ∀ δ : S →ₐ[ℂ] DualNumber ℂ, (∀ a : A, (δ (algebraMap A S a)).snd = 0) →
      ∀ s, (δ s).snd = 0) : Algebra.FormallyUnramified A S := by
  have : Algebra.FiniteType A S := .of_restrictScalars_finiteType ℂ A S
  have : Module.Finite S (Ω[S⁄A]) := inferInstance
  refine ⟨?_⟩
  by_contra hn
  rw [not_subsingleton_iff_nontrivial] at hn
  obtain ⟨N, hN, -⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule S (Ω[S⁄A]))).resolve_left bot_ne_top
  have hsimple : IsSimpleModule S ((Ω[S⁄A]) ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
  let φ : (Ω[S⁄A]) →ₗ[S] S ⧸ m := e.toLinearMap.comp N.mkQ
  have hφ : Function.Surjective φ := e.surjective.comp N.mkQ_surjective
  let D : Derivation A S (S ⧸ m) := φ.compDer (KaehlerDifferential.D A S)
  letI : Field (S ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite ℂ (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (S ⧸ m)
  have hb : Function.Bijective (algebraMap ℂ (S ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let r : ℂ ≃ₐ[ℂ] S ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hb
  have hsmul (a : S) (z : S ⧸ m) : a • z = Ideal.Quotient.mk m a * z := Algebra.smul_def _ _
  have hconst (c : ℂ) : D (algebraMap ℂ S c) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ A S]
    exact D.map_algebraMap _
  let δ : S →ₐ[ℂ] DualNumber ℂ :=
    { toFun := fun s ↦ TrivSqZeroExt.inl (r.symm (Ideal.Quotient.mk m s)) +
        TrivSqZeroExt.inr (r.symm (D s))
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun a b ↦ by
        apply TrivSqZeroExt.ext <;> simp
      map_mul' := fun a b ↦ by
        apply TrivSqZeroExt.ext
        · simp
        · simp only [Derivation.leibniz, hsmul, map_add, map_mul, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, smul_eq_mul,
            op_smul_eq_mul]
          ring
      commutes' := fun c ↦ by
        change TrivSqZeroExt.inl (r.symm (algebraMap ℂ (S ⧸ m) c)) +
          TrivSqZeroExt.inr (r.symm (D (algebraMap ℂ S c))) = _
        rw [hconst, map_zero, TrivSqZeroExt.inr_zero, add_zero, r.symm.commutes]
        rfl }
  have hsnd (s : S) : (δ s).snd = r.symm (D s) := by
    change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : DualNumber ℂ).snd = _
    simp
  have hD (s : S) : D s = 0 := by
    have h0 := h δ (fun a ↦ by rw [hsnd, D.map_algebraMap, map_zero]) s
    rw [hsnd] at h0
    exact r.symm.injective (h0.trans (map_zero _).symm)
  have hz : φ = 0 := by
    apply LinearMap.ext_on (KaehlerDifferential.span_range_derivation A S)
    rintro _ ⟨s, rfl⟩
    exact hD s
  obtain ⟨w, hw⟩ := hφ 1
  rw [hz] at hw
  exact zero_ne_one hw

theorem unramified_of_jets {X Y : Space} [LocallyOfFiniteType X.hom] (f : X ⟶ Y)
    (h : ∀ (x : Point ⟶ X) (v : DualPoint ⟶ X), origin ≫ v.left = x.left →
      v ≫ f = projection ≫ x ≫ f → v = projection ≫ x) :
    AlgebraicGeometry.FormallyUnramified f.left := by
  constructor
  intro U hU V hV e
  let cU : ℂ →+* Γ(Y.left,U) := (Spec.preimage (hU.fromSpec ≫ Y.hom)).hom
  let cV : ℂ →+* Γ(X.left,V) := (Spec.preimage (hV.fromSpec ≫ X.hom)).hom
  have sU : Spec.map (CommRingCat.ofHom cU) = hU.fromSpec ≫ Y.hom := Spec.map_preimage _
  have sV : Spec.map (CommRingCat.ofHom cV) = hV.fromSpec ≫ X.hom := Spec.map_preimage _
  let g := (f.left.appLE U V e).hom
  have hg : Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec = hV.fromSpec ≫ f.left :=
    hU.SpecMap_appLE_fromSpec f.left hV e
  have hc : g.comp cU = cV := by
    have hh : CommRingCat.ofHom cU ≫ CommRingCat.ofHom g = CommRingCat.ofHom cV := by
      apply Spec.map_injective
      rw [Spec.map_comp, sU, sV, ← Category.assoc, hg, Category.assoc, Over.w f]
    exact congrArg CommRingCat.Hom.hom hh
  letI := cU.toAlgebra
  letI := cV.toAlgebra
  letI := g.toAlgebra
  haveI : IsScalarTower ℂ Γ(Y.left,U) Γ(X.left,V) := .of_algebraMap_eq' hc.symm
  haveI : Algebra.FiniteType ℂ Γ(X.left,V) := by
    have hl : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom cV)) := by
      rw [sV]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hl
  change Algebra.FormallyUnramified Γ(Y.left,U) Γ(X.left,V)
  apply unramified_alg
  intro δ hδ s
  let ρ : Γ(X.left,V) →ₐ[ℂ] ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp δ
  let v : DualPoint ⟶ X := Over.homMk
    (Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ hV.fromSpec) (by
      change (_ ≫ _) ≫ X.hom = Spec.map _
      rw [Category.assoc, ← sV, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext δ.comp_algebraMap)
  let x : Point ⟶ X := Over.homMk
    (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ hV.fromSpec) (by
      change (_ ≫ _) ≫ X.hom = 𝟙 _
      rw [Category.assoc, ← sV, ← Spec.map_comp]
      exact (congrArg Spec.map (CommRingCat.hom_ext ρ.comp_algebraMap)).trans (Spec.map_id _))
  have hx : origin ≫ v.left = x.left := by
    change Spec.map _ ≫ Spec.map _ ≫ hV.fromSpec = Spec.map _ ≫ hV.fromSpec
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  let ε := CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))
  have key : CommRingCat.ofHom g ≫ CommRingCat.ofHom δ.toRingHom =
      CommRingCat.ofHom g ≫ CommRingCat.ofHom ρ.toRingHom ≫ ε := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · rfl
    · exact hδ a
  have hv : v = projection ≫ x := by
    apply h x v hx
    apply Over.OverMorphism.ext
    change (Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ hV.fromSpec) ≫ f.left =
      Spec.map ε ≫ (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ hV.fromSpec) ≫ f.left
    have hk := congrArg (fun q ↦ Spec.map q ≫ hU.fromSpec) key
    simp only [Spec.map_comp, Category.assoc, hg] at hk ⊢
    exact hk
  have hl : Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ hV.fromSpec =
      Spec.map ε ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ hV.fromSpec :=
    congrArg (fun q : DualPoint ⟶ X ↦ q.left) hv
  rw [← Category.assoc, cancel_mono, ← Spec.map_comp] at hl
  have hs := congrArg (fun q ↦ (q.hom s).snd) (Spec.map_injective hl)
  exact hs

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
noncomputable section
namespace QuadraticProjection.Pencils

def qNS (r : Bool) : ℂ := if r then 11 else 5
def qDS (r : Bool) : ℂ := if r then 2 else 1

def jN (σ : Fin 4 → Bool) (p : Var → ℂ) (i : Fin 4) : ℂ := qNum (σ i) (p (some (i,false)))
def jD (σ : Fin 4 → Bool) (p : Var → ℂ) (i : Fin 4) : ℂ := qDen (σ i) (p (some (i,false)))
def jdN (σ : Fin 4 → Bool) (v : Var → ℂ) (i : Fin 4) : ℂ := qNS (σ i) * v (some (i,false))
def jdD (σ : Fin 4 → Bool) (v : Var → ℂ) (i : Fin 4) : ℂ := qDS (σ i) * v (some (i,false))
def jn (τ : Bool) (p : Var → ℂ) : ℂ := qNum τ (p none)
def jd (τ : Bool) (p : Var → ℂ) : ℂ := qDen τ (p none)
def jdn (τ : Bool) (v : Var → ℂ) : ℂ := qNS τ * v none
def jdd (τ : Bool) (v : Var → ℂ) : ℂ := qDS τ * v none

/-- derivative of the pencil equations -/
def dpencil (N D dN dD : Fin 4 → ℂ) (n d dn dd : ℂ) : Fin 3 → ℂ :=
  ![dN 0 * n * D 1 + N 0 * dn * D 1 + N 0 * n * dD 1 -
      (dD 0 * d * N 1 + D 0 * dd * N 1 + D 0 * d * dN 1),
    (dN 0 - dD 0)*n*d*D 2 + (N 0 - D 0)*(dn*d*D 2 + n*dd*D 2 + n*d*dD 2) -
      ((dN 0 - 2*dD 0)*(d^2+n^2)*N 2 + (N 0 - 2*D 0)*((2*d*dd+2*n*dn)*N 2 + (d^2+n^2)*dN 2)),
    (dN 0 - dD 0)*n*d*D 3 + (N 0 - D 0)*(dn*d*D 3 + n*dd*D 3 + n*d*dD 3) -
      ((dN 0 - 3*dD 0)*(d^2+2*n^2)*N 3 + (N 0 - 3*D 0)*((2*d*dd+4*n*dn)*N 3 + (d^2+2*n^2)*dN 3))]

theorem qNS_ne (r : Bool) : qNS r ≠ 0 := by cases r <;> norm_num [qNS]
theorem qDS_ne (r : Bool) : qDS r ≠ 0 := by cases r <;> norm_num [qDS]
theorem chartSign_sq (r : Bool) : chartSign r * chartSign r = 1 := by
  cases r <;> norm_num [chartSign]

theorem qWronskian (r : Bool) (x : ℂ) : qNum r x * qDS r - qDen r x * qNS r = chartSign r := by
  cases r <;> simp [qNum, qDen, qNS, qDS, chartSign] <;> ring

theorem qPair (r : Bool) (x : ℂ) : qNum r x ≠ 0 ∨ qDen r x ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := qWronskian r x
  rw [h.1, h.2] at h1
  have h2 := chartSign_sq r
  rw [← h1] at h2
  norm_num at h2

theorem dfst2 : TrivSqZeroExt.fst (2 : DualNumber ℂ) = 2 := rfl
theorem dfst3 : TrivSqZeroExt.fst (3 : DualNumber ℂ) = 3 := rfl
theorem dfst5 : TrivSqZeroExt.fst (5 : DualNumber ℂ) = 5 := rfl
theorem dfst11 : TrivSqZeroExt.fst (11 : DualNumber ℂ) = 11 := rfl
theorem dsnd2 : TrivSqZeroExt.snd (2 : DualNumber ℂ) = 0 := rfl
theorem dsnd3 : TrivSqZeroExt.snd (3 : DualNumber ℂ) = 0 := rfl
theorem dsnd5 : TrivSqZeroExt.snd (5 : DualNumber ℂ) = 0 := rfl
theorem dsnd11 : TrivSqZeroExt.snd (11 : DualNumber ℂ) = 0 := rfl

theorem jet_fst {ι : Type} (p v : ι → ℂ) (i : ι) : (jet p v i).fst = p i := by simp [jet]
theorem jet_snd {ι : Type} (p v : ι → ℂ) (i : ι) : (jet p v i).snd = v i := by simp [jet]

theorem qNum_fst (r : Bool) (x : DualNumber ℂ) : (qNum r x).fst = qNum r x.fst := by
  cases r <;> simp [qNum, dfst2, dfst3, dfst5, dfst11]
theorem qNum_snd (r : Bool) (x : DualNumber ℂ) : (qNum r x).snd = qNS r * x.snd := by
  cases r <;> simp [qNum, qNS, dfst2, dfst3, dfst5, dfst11, dsnd2, dsnd3, dsnd5, dsnd11]
theorem qDen_fst (r : Bool) (x : DualNumber ℂ) : (qDen r x).fst = qDen r x.fst := by
  cases r <;> simp [qDen, dfst2, dfst3, dfst5, dfst11]
theorem qDen_snd (r : Bool) (x : DualNumber ℂ) : (qDen r x).snd = qDS r * x.snd := by
  cases r <;> simp [qDen, qDS, dfst2, dfst3, dfst5, dfst11, dsnd2, dsnd3, dsnd5, dsnd11]

section
variable (τ : Bool) (σ : Fin 4 → Bool) (p v : Var → ℂ)

theorem fst_eqs (k : Eqn) : (eqs τ σ (jet p v) k).fst = eqs τ σ p k := by
  calc (eqs τ σ (jet p v) k).fst = TrivSqZeroExt.fstHom ℂ ℂ ℂ (eqs τ σ (jet p v) k) := rfl
    _ = eqs τ σ (TrivSqZeroExt.fstHom ℂ ℂ ℂ ∘ jet p v) k := map_eqs _ _ _ _ _
    _ = eqs τ σ p k := by
      congr 1
      funext w
      exact jet_fst p v w

theorem snd_cubic (i : Fin 4) : (eqs τ σ (jet p v) (Sum.inl i)).snd =
    2 * p (some (i,true)) * v (some (i,true)) -
      chartSign (σ i) * (3 * p (some (i,false))^2 - 1) * v (some (i,false)) := by
  simp only [eqs, Sum.elim_inl, cubicEq, sq, pow_three, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    jet_fst, jet_snd, smul_eq_mul, op_smul_eq_mul]
  ring

theorem snd_pencil (k : Fin 3) : (eqs τ σ (jet p v) (Sum.inr k)).snd =
    dpencil (jN σ p) (jD σ p) (jdN σ v) (jdD σ v) (jn τ p) (jd τ p) (jdn τ v) (jdd τ v) k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;>
  simp only [eqs, Sum.elim_inr, pencilEq, dpencil, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val, sq, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add,
    qNum_fst, qNum_snd, qDen_fst, qDen_snd, jet_fst, jet_snd, dfst2, dfst3, dfst5, dfst11, dsnd2, dsnd3, dsnd5, dsnd11,
    smul_eq_mul, op_smul_eq_mul, jN, jD, jdN, jdD, jn, jd, jdn, jdd] <;>
  ring

variable {τ σ p v}

theorem tangent_cubic (hv : IsTangent τ σ p v) (i : Fin 4) :
    2 * p (some (i,true)) * v (some (i,true)) =
      chartSign (σ i) * (3 * p (some (i,false))^2 - 1) * v (some (i,false)) := by
  have h := congrArg TrivSqZeroExt.snd (hv (Sum.inl i))
  rw [snd_cubic, TrivSqZeroExt.snd_zero] at h
  exact sub_eq_zero.mp h

theorem tangent_pencil (hv : IsTangent τ σ p v) (k : Fin 3) :
    dpencil (jN σ p) (jD σ p) (jdN σ v) (jdD σ v) (jn τ p) (jd τ p) (jdn τ v) (jdd τ v) k = 0 := by
  have h := congrArg TrivSqZeroExt.snd (hv (Sum.inr k))
  rwa [snd_pencil, TrivSqZeroExt.snd_zero] at h

theorem isTangent_of (hp : ∀ k, eqs τ σ p k = 0)
    (hc : ∀ i : Fin 4, 2 * p (some (i,true)) * v (some (i,true)) =
      chartSign (σ i) * (3 * p (some (i,false))^2 - 1) * v (some (i,false)))
    (hk : ∀ k, dpencil (jN σ p) (jD σ p) (jdN σ v) (jdD σ v) (jn τ p) (jd τ p) (jdn τ v)
      (jdd τ v) k = 0) : IsTangent τ σ p v := by
  intro k
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_eqs, TrivSqZeroExt.fst_zero]
    exact hp k
  · rw [TrivSqZeroExt.snd_zero]
    rcases k with i | k
    · rw [snd_cubic, hc i, sub_self]
    · rw [snd_pencil]
      exact hk k
end

theorem unram_alg (N D : Fin 4 → ℂ) (n d a b s t : ℂ) (hs : s*s = 1) (W : n*b - d*a = s)
    (ht : t ≠ 0) (hN : ∀ i, N i ≠ 0 ∨ D i ≠ 0)
    (e0 : N 0 * n * D 1 - D 0 * d * N 1 = 0)
    (e1 : (N 0 - D 0)*n*d*D 2 - (N 0 - 2*D 0)*(d^2+n^2)*N 2 = 0)
    (e2 : (N 0 - D 0)*n*d*D 3 - (N 0 - 3*D 0)*(d^2+2*n^2)*N 3 = 0)
    (d0 : N 0 * (a*t) * D 1 - D 0 * (b*t) * N 1 = 0)
    (d1 : (N 0 - D 0)*((a*t)*d + n*(b*t))*D 2 - (N 0 - 2*D 0)*(2*d*(b*t)+2*n*(a*t))*N 2 = 0)
    (d2 : (N 0 - D 0)*((a*t)*d + n*(b*t))*D 3 - (N 0 - 3*D 0)*(2*d*(b*t)+4*n*(a*t))*N 3 = 0) :
    False := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hst : s * t ≠ 0 := mul_ne_zero hs0 ht
  have h1 : N 0 * D 1 * (s*t) = 0 := by linear_combination (b*t)*e0 - d*d0 - N 0*D 1*t*W
  have h2 : D 0 * N 1 * (s*t) = 0 := by linear_combination a*t*e0 - n*d0 - D 0*N 1*t*W
  have p1 : ((N 0 - D 0)*D 2*d - 2*((N 0 - 2*D 0)*N 2)*n) * (s*t) = 0 := by
    linear_combination 2*b*t*e1 - d*d1 - ((N 0 - D 0)*D 2*d - 2*((N 0 - 2*D 0)*N 2)*n)*t*W
  have p2 : ((N 0 - D 0)*D 2*n - 2*((N 0 - 2*D 0)*N 2)*d) * (s*t) = 0 := by
    linear_combination n*d1 - 2*a*t*e1 - ((N 0 - D 0)*D 2*n - 2*((N 0 - 2*D 0)*N 2)*d)*t*W
  have q1 : ((N 0 - D 0)*D 3*d - 4*((N 0 - 3*D 0)*N 3)*n) * (s*t) = 0 := by
    linear_combination 2*b*t*e2 - d*d2 - ((N 0 - D 0)*D 3*d - 4*((N 0 - 3*D 0)*N 3)*n)*t*W
  have q2 : ((N 0 - D 0)*D 3*n - 2*((N 0 - 3*D 0)*N 3)*d) * (s*t) = 0 := by
    linear_combination n*d2 - 2*a*t*e2 - ((N 0 - D 0)*D 3*n - 2*((N 0 - 3*D 0)*N 3)*d)*t*W
  replace h1 := (mul_eq_zero.mp h1).resolve_right hst
  replace h2 := (mul_eq_zero.mp h2).resolve_right hst
  replace p1 := (mul_eq_zero.mp p1).resolve_right hst
  replace p2 := (mul_eq_zero.mp p2).resolve_right hst
  replace q1 := (mul_eq_zero.mp q1).resolve_right hst
  replace q2 := (mul_eq_zero.mp q2).resolve_right hst
  have hnd : n ≠ 0 ∨ d ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at W
    exact hs0 (by linear_combination -W)
  have hk : N 0 - D 0 ≠ 0 ∧ N 0 - 2*D 0 ≠ 0 ∧ N 0 - 3*D 0 ≠ 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · have hD : D 0 ≠ 0 := (hN 0).resolve_left (not_not.mpr h)
      rw [h]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hD]
    · have hN1 : N 1 ≠ 0 := (hN 1).resolve_right (not_not.mpr h)
      have hD : D 0 = 0 := (mul_eq_zero.mp h2).resolve_right hN1
      have hN0 : N 0 ≠ 0 := (hN 0).resolve_right (not_not.mpr hD)
      rw [hD]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hN0]
  obtain ⟨k1, k2, k3⟩ := hk
  by_cases hsq : n^2 = d^2
  · have hn0 : n ≠ 0 := by
      intro h
      rw [h] at hsq
      have : d = 0 := by
        have h' : d^2 = 0 := by linear_combination -hsq
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
      exact hnd.elim (fun h' ↦ h' h) (fun h' ↦ h' this)
    have hC : (N 0 - D 0) * D 3 * n^2 = 0 := by
      linear_combination (-((N 0 - D 0) * D 3))*hsq - d*q1 + 2*n*q2
    have hK : (N 0 - 3*D 0) * N 3 * n^2 = 0 := by
      linear_combination (-n/2)*q1 + (d/2)*q2 - ((N 0 - 3*D 0) * N 3)*hsq
    have hn2 : n^2 ≠ 0 := pow_ne_zero 2 hn0
    have hD3 : D 3 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right hn2)).resolve_left k1
    have hN3 : N 3 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hK).resolve_right hn2)).resolve_left k3
    exact (hN 3).elim (fun h ↦ h hN3) (fun h ↦ h hD3)
  · have hsq' : n^2 - d^2 ≠ 0 := sub_ne_zero.mpr hsq
    have hA : (N 0 - D 0) * D 2 * (n^2 - d^2) = 0 := by linear_combination n*p2 - d*p1
    have hB : (N 0 - 2*D 0) * N 2 * (n^2 - d^2) = 0 := by
      linear_combination (-n/2)*p1 + (d/2)*p2
    have hD2 : D 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_right hsq')).resolve_left k1
    have hN2 : N 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hsq')).resolve_left k2
    exact (hN 2).elim (fun h ↦ h hN2) (fun h ↦ h hD2)

/-- (L2) a tangent vector with vanishing fourfold part vanishes -/
theorem tangent_unramified (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (v : Var → ℂ) (hv : IsTangent τ σ p v)
    (h : ∀ q : Fin 4 × Bool, v (some q) = 0) : v = 0 := by
  have hx : ∀ i : Fin 4, v (some (i,false)) = 0 := fun i ↦ h _
  have ht : v none = 0 := by
    by_contra ht
    have d0 := tangent_pencil hv 0
    have d1 := tangent_pencil hv 1
    have d2 := tangent_pencil hv 2
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx] at d0 d1 d2
    have W : jn τ p * qDS τ - jd τ p * qNS τ = chartSign τ := qWronskian τ (p none)
    exact unram_alg (jN σ p) (jD σ p) (jn τ p) (jd τ p) (qNS τ) (qDS τ) (chartSign τ) (v none)
      (chartSign_sq τ) (by linear_combination W) ht (fun i ↦ qPair _ _)
      (hp (Sum.inr 0)) (hp (Sum.inr 1)) (hp (Sum.inr 2))
      (by linear_combination d0) (by linear_combination d1) (by linear_combination d2)
  funext w
  cases w with
  | none => exact ht
  | some q => exact h q

theorem y_ne_of_num (r : Bool) (x y : ℂ) (hc : cubicEq r x y = 0) (h : qNum r x = 0) :
    y ≠ 0 := by
  intro hy
  rw [hy] at hc
  cases r
  · have hx : x = -11/5 := by
      simp [qNum] at h
      linear_combination h/5
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc
  · have hx : x = -5/11 := by
      simp [qNum] at h
      linear_combination h/11
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc

/-- (L4) at N_0 = 0, z = ∞, N_1 = 0 the first factor does not move to first order -/
theorem critical_origin (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (h0 : qNum (σ 0) (p (some (0,false))) = 0)
    (hd : qDen τ (p none) = 0) (h1 : qNum (σ 1) (p (some (1,false))) = 0)
    (v : Var → ℂ) (hv : IsTangent τ σ p v) :
    v (some (0,false)) = 0 ∧ v (some (0,true)) = 0 := by
  have d0 := tangent_pencil hv 0
  simp only [dpencil, Matrix.cons_val_zero, jN, jD, jn, jd, jdN, jdD, jdn, jdd, h0, hd,
    h1] at d0
  have hn : qNum τ (p none) ≠ 0 := (qPair τ (p none)).resolve_right (not_not.mpr hd)
  have hD1 : qDen (σ 1) (p (some (1,false))) ≠ 0 := (qPair _ _).resolve_left (not_not.mpr h1)
  have hx : v (some (0,false)) = 0 := by
    have e : qNS (σ 0) * v (some (0,false)) *
        (qNum τ (p none) * qDen (σ 1) (p (some (1,false)))) = 0 := by linear_combination d0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero hn hD1))).resolve_left
      (qNS_ne _)
  refine ⟨hx, ?_⟩
  have hc := tangent_cubic hv 0
  rw [hx, mul_zero] at hc
  have hy : p (some (0,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 0)) h0
  exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero two_ne_zero hy)

theorem relation_alg (N0 N1 N2 N3 D0 D1 D2 D3 n d : ℂ) (hnd : n ≠ 0 ∨ d ≠ 0)
    (e0 : N0*n*D1 - D0*d*N1 = 0)
    (e1 : (N0-D0)*n*d*D2 - (N0-2*D0)*(d^2+n^2)*N2 = 0)
    (e2 : (N0-D0)*n*d*D3 - (N0-3*D0)*(d^2+2*n^2)*N3 = 0) :
    N1*D0*(N0-D0)*(2*(N3*(N0-3*D0))*D2 - (N2*(N0-2*D0))*D3) =
      (N0*D1)*((N2*(N0-2*D0))*(N3*(N0-3*D0))) := by
  have key : (N1*D0*(N0-D0)*(2*(N3*(N0-3*D0))*D2 - (N2*(N0-2*D0))*D3) -
      (N0*D1)*((N2*(N0-2*D0))*(N3*(N0-3*D0)))) * (n*d) = 0 := by
    linear_combination N1*D0*(2*(N3*(N0-3*D0))*e1 - (N2*(N0-2*D0))*e2) -
      d*(N2*(N0-2*D0))*(N3*(N0-3*D0))*e0
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · have ha : N2*(N0-2*D0) = 0 ∧ N3*(N0-3*D0) = 0 := by
      rcases mul_eq_zero.mp h with hn | hd
      · have hd : d ≠ 0 := hnd.resolve_left (not_not.mpr hn)
        subst hn
        have h2 : N2*(N0-2*D0) * d^2 = 0 := by linear_combination -e1
        have h3 : N3*(N0-3*D0) * d^2 = 0 := by linear_combination -e2
        exact ⟨(mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 hd),
          (mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hd)⟩
      · have hn : n ≠ 0 := hnd.resolve_right (not_not.mpr hd)
        subst hd
        have h2 : N2*(N0-2*D0) * n^2 = 0 := by linear_combination -e1
        have h3 : N3*(N0-3*D0) * (2*n^2) = 0 := by linear_combination -e2
        exact ⟨(mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 hn),
          (mul_eq_zero.mp h3).resolve_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn))⟩
    linear_combination (2*N1*D0*(N0-D0)*D2 - N0*D1*(N2*(N0-2*D0)))*ha.2 -
      (N1*D0*(N0-D0)*D3)*ha.1

/-- (L5) the relation behind the singular image -/
theorem relation (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ) (hp : ∀ k, eqs τ σ p k = 0) :
    jN σ p 1 * jD σ p 0 * (jN σ p 0 - jD σ p 0) *
      (2 * (jN σ p 3 * (jN σ p 0 - 3 * jD σ p 0)) * jD σ p 2 -
        (jN σ p 2 * (jN σ p 0 - 2 * jD σ p 0)) * jD σ p 3) =
    (jN σ p 0 * jD σ p 1) *
      ((jN σ p 2 * (jN σ p 0 - 2 * jD σ p 0)) * (jN σ p 3 * (jN σ p 0 - 3 * jD σ p 0))) :=
  relation_alg _ _ _ _ _ _ _ _ (jn τ p) (jd τ p) (qPair τ (p none))
    (hp (Sum.inr 0)) (hp (Sum.inr 1)) (hp (Sum.inr 2))

/-- the explicit points of (L6): x_i = -11/5, y_i = r, parameter t -/
def explicitPoint (r t : ℂ) : Var → ℂ :=
  fun w ↦ Option.elim w t (fun q ↦ if q.2 then r else -11/5)

def slopeZero (i : Fin 4) : ℂ := if i = 2 then 1/2 else if i = 3 then 1/3 else 0
def slopeInfinity (i : Fin 4) : ℂ := if i = 1 then 1 else 0

/-- a tangent vector with dx_i = c i, dt = e; dy_i = (3x_i^2-1)dx_i/(2y_i) -/
def explicitTangent (r e : ℂ) (c : Fin 4 → ℂ) : Var → ℂ :=
  fun w ↦ Option.elim w e (fun q ↦ if q.2 then 338/25 * c q.1 / (2*r) else c q.1)

theorem explicit_solution (r t : ℂ) (hr : r^2 = (-11/5)^3 - (-11/5)) (ht : t = -11/5 ∨ t = -2) :
    ∀ k, eqs false (fun _ ↦ false) (explicitPoint r t) k = 0 := by
  intro k
  rcases k with i | k
  · show r^2 - algebraMap ℂ ℂ (chartSign false) * ((-11/5)^3 - (-11/5)) = 0
    rw [hr]
    norm_num [chartSign]
  · fin_cases k <;> rcases ht with rfl | rfl <;>
      norm_num [eqs, pencilEq, explicitPoint, qNum, qDen]

theorem explicit_cubic (r e : ℂ) (c : Fin 4 → ℂ) (t : ℂ) (hr0 : r ≠ 0) (i : Fin 4) :
    2 * explicitPoint r t (some (i,true)) * explicitTangent r e c (some (i,true)) =
      chartSign ((fun _ ↦ false) i) * (3 * explicitPoint r t (some (i,false))^2 - 1) *
        explicitTangent r e c (some (i,false)) := by
  show 2 * r * (338/25 * c i / (2*r)) = chartSign false * (3 * (-11/5)^2 - 1) * c i
  have h1 : chartSign false = 1 := rfl
  rw [h1]
  field_simp
  ring

/-- (L6) at z = 0 (t = -11/5): dx = (0,0,1/2,1/3), dt = 1 -/
theorem tangent_at_zero (r : ℂ) (hr : r^2 = (-11/5)^3 - (-11/5)) (hr0 : r ≠ 0) :
    IsTangent false (fun _ ↦ false) (explicitPoint r (-11/5)) (explicitTangent r 1 slopeZero) := by
  apply isTangent_of (explicit_solution r _ hr (.inl rfl)) (explicit_cubic r _ _ _ hr0)
  have f : (1:Fin 4) ≠ 2 ∧ (1:Fin 4) ≠ 3 ∧ (3:Fin 4) ≠ 2 ∧ (2:Fin 4) ≠ 1 ∧ (3:Fin 4) ≠ 1 ∧
      (0:Fin 4) ≠ 1 ∧ (0:Fin 4) ≠ 2 ∧ (0:Fin 4) ≠ 3 ∧ (2:Fin 4) ≠ 3 := by decide
  intro k
  fin_cases k <;>
    norm_num [f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1,
      f.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2, dpencil, jN, jD, jdN, jdD, jn, jd, jdn, jdd, explicitPoint, explicitTangent,
      slopeZero, qNum, qDen, qNS, qDS]

/-- (L6) at z = ∞ (t = -2): dx = (0,1,0,0), dt = 0 -/
theorem tangent_at_infinity (r : ℂ) (hr : r^2 = (-11/5)^3 - (-11/5)) (hr0 : r ≠ 0) :
    IsTangent false (fun _ ↦ false) (explicitPoint r (-2))
      (explicitTangent r 0 slopeInfinity) := by
  apply isTangent_of (explicit_solution r _ hr (.inr rfl)) (explicit_cubic r _ _ _ hr0)
  have f : (1:Fin 4) ≠ 2 ∧ (1:Fin 4) ≠ 3 ∧ (3:Fin 4) ≠ 2 ∧ (2:Fin 4) ≠ 1 ∧ (3:Fin 4) ≠ 1 ∧
      (0:Fin 4) ≠ 1 ∧ (0:Fin 4) ≠ 2 ∧ (0:Fin 4) ≠ 3 ∧ (2:Fin 4) ≠ 3 := by decide
  intro k
  fin_cases k <;>
    norm_num [f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1,
      f.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2, dpencil, jN, jD, jdN, jdD, jn, jd, jdn, jdd, explicitPoint, explicitTangent,
      slopeInfinity, qNum, qDen, qNS, qDS]


theorem chartSign_ne (r : Bool) : chartSign r ≠ 0 := by cases r <;> norm_num [chartSign]

/-- a non-degenerate pencil equation A*D - B*N = 0 determines the slope of its factor -/
theorem determined (A B Ni Di a b s x : ℂ) (hs : Ni*b - Di*a = s) (hs0 : s ≠ 0)
    (hAB : A ≠ 0 ∨ B ≠ 0) (e : A*Di - B*Ni = 0) (de : (A*b - B*a)*x = 0) : x = 0 := by
  by_contra hx
  have h : A*b - B*a = 0 := (mul_eq_zero.mp de).resolve_right hx
  have hA : A*s = 0 := by linear_combination Ni*h - a*e - A*hs
  have hB : B*s = 0 := by linear_combination Di*h - b*e - B*hs
  exact hAB.elim (fun h' ↦ h' ((mul_eq_zero.mp hA).resolve_right hs0))
    (fun h' ↦ h' ((mul_eq_zero.mp hB).resolve_right hs0))

/-- at a ramification point of a factor (y_i = 0) its x-coordinate does not move -/
theorem tangent_branch {τ : Bool} {σ : Fin 4 → Bool} {p v : Var → ℂ}
    (hp : ∀ k, eqs τ σ p k = 0) (hv : IsTangent τ σ p v) (i : Fin 4)
    (hy : p (some (i,true)) = 0) : v (some (i,false)) = 0 := by
  have hc := tangent_cubic hv i
  have he : p (some (i,true))^2 - chartSign (σ i) *
      (p (some (i,false))^3 - p (some (i,false))) = 0 := hp (Sum.inl i)
  rw [hy] at hc he
  have h0 : p (some (i,false))^3 - p (some (i,false)) = 0 := by
    have : chartSign (σ i) * (p (some (i,false))^3 - p (some (i,false))) = 0 := by
      linear_combination -he
    exact (mul_eq_zero.mp this).resolve_left (chartSign_ne _)
  have h3 : 3 * p (some (i,false))^2 - 1 ≠ 0 := by
    intro h3
    have hx : p (some (i,false)) = 0 := by linear_combination (-3/2)*h0 + (p (some (i,false))/2)*h3
    rw [hx] at h3
    norm_num at h3
  have : chartSign (σ i) * (3 * p (some (i,false))^2 - 1) * v (some (i,false)) = 0 := by
    linear_combination -hc
  exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (chartSign_ne _) h3)

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
noncomputable section
namespace QuadraticProjection.Pencils

/-- (1) a ramification point of a factor sits over one of the four levels -/
theorem branch (r : Bool) (x y : ℂ) (hc : cubicEq r x y = 0) (hy : y = 0) :
    ∃ b : Level, qNum r x * (b.den : ℂ) = qDen r x * (b.num : ℂ) := by
  subst hy
  have he : (0:ℂ)^2 - chartSign r * (x^3 - x) = 0 := hc
  have h0 : x^3 - x = 0 := by
    have : chartSign r * (x^3 - x) = 0 := by linear_combination -he
    exact (mul_eq_zero.mp this).resolve_left (chartSign_ne r)
  have h : x * ((x - 1) * (x + 1)) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp h with h | h
  · subst h
    cases r
    · exact ⟨.zero, by norm_num [qNum, qDen, Level.num, Level.den]⟩
    · exact ⟨.inf, by norm_num [qNum, qDen, Level.num, Level.den]⟩
  · rcases mul_eq_zero.mp h with h | h
    · have hx : x = 1 := by linear_combination h
      subst hx
      exact ⟨.pos, by cases r <;> norm_num [qNum, qDen, Level.num, Level.den]⟩
    · have hx : x = -1 := by linear_combination h
      subst hx
      exact ⟨.neg, by cases r <;> norm_num [qNum, qDen, Level.num, Level.den]⟩

theorem level_ne (b : Level) : (b.num : ℂ) ≠ 0 ∧ (b.den : ℂ) ≠ 0 := by
  cases b <;> norm_num [Level.num, Level.den]

theorem level_factor (b : Level) (N D : ℂ) (hpair : N ≠ 0 ∨ D ≠ 0)
    (hb : N * b.den = D * b.num) : N ≠ 0 ∧ D ≠ 0 := by
  obtain ⟨h1, h2⟩ := level_ne b
  constructor
  · intro hN
    rw [hN, zero_mul] at hb
    have hD : D = 0 := (mul_eq_zero.mp hb.symm).resolve_right h1
    exact hpair.elim (fun h ↦ h hN) (fun h ↦ h hD)
  · intro hD
    rw [hD, zero_mul] at hb
    have hN : N = 0 := (mul_eq_zero.mp hb).resolve_right h2
    exact hpair.elim (fun h ↦ h hN) (fun h ↦ h hD)

/-- (2) the base factor at level b lies on the base graph -/
theorem graph_base (b : Level) (N0 D0 z : ℂ) (hb : N0 * b.den = D0 * b.num) :
    onGraph .base b N0 D0 z := by
  simp only [onGraph, graph, Binary.value]
  push_cast
  linear_combination -hb

theorem graph_first (b : Level) (N0 D0 N1 D1 n d z : ℂ) (hpair : N1 ≠ 0 ∨ D1 ≠ 0)
    (hb : N1 * b.den = D1 * b.num) (e0 : N0 * n * D1 - D0 * d * N1 = 0) (hd : d ≠ 0)
    (hz : n = z * d) : onGraph .first b N0 D0 z := by
  subst hz
  have h1 : D1 * (N0 * (z * d) * b.den - D0 * d * b.num) = 0 := by
    linear_combination (b.den : ℂ) * e0 + D0 * d * hb
  have h2 := (mul_eq_zero.mp h1).resolve_left (level_factor b N1 D1 hpair hb).2
  simp only [onGraph, graph, Binary.value]
  push_cast
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_left hd
  linear_combination -h2

theorem graph_second (b : Level) (N0 D0 N2 D2 n d z : ℂ) (hpair : N2 ≠ 0 ∨ D2 ≠ 0)
    (hb : N2 * b.den = D2 * b.num)
    (e1 : (N0 - D0)*n*d*D2 - (N0 - 2*D0)*(d^2+n^2)*N2 = 0) (hd : d ≠ 0)
    (hz : n = z * d) : onGraph .second b N0 D0 z := by
  subst hz
  have h1 : D2 * ((N0 - D0)*(z*d)*d*b.den - (N0 - 2*D0)*(d^2+(z*d)^2)*b.num) = 0 := by
    linear_combination (b.den : ℂ) * e1 + (N0 - 2*D0)*(d^2+(z*d)^2) * hb
  have h2 := (mul_eq_zero.mp h1).resolve_left (level_factor b N2 D2 hpair hb).2
  simp only [onGraph, graph, Binary.value]
  push_cast
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hd)
  linear_combination h2

theorem graph_third (b : Level) (N0 D0 N3 D3 n d z : ℂ) (hpair : N3 ≠ 0 ∨ D3 ≠ 0)
    (hb : N3 * b.den = D3 * b.num)
    (e2 : (N0 - D0)*n*d*D3 - (N0 - 3*D0)*(d^2+2*n^2)*N3 = 0) (hd : d ≠ 0)
    (hz : n = z * d) : onGraph .third b N0 D0 z := by
  subst hz
  have h1 : D3 * ((N0 - D0)*(z*d)*d*b.den - (N0 - 3*D0)*(d^2+2*(z*d)^2)*b.num) = 0 := by
    linear_combination (b.den : ℂ) * e2 + (N0 - 3*D0)*(d^2+2*(z*d)^2) * hb
  have h2 := (mul_eq_zero.mp h1).resolve_left (level_factor b N3 D3 hpair hb).2
  simp only [onGraph, graph, Binary.value]
  push_cast
  rw [← sub_eq_zero]
  refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hd)
  linear_combination h2

/-- (2, at z = ∞) the factor at level b meets the line z = ∞ at `infinity` -/
theorem infinity_base (b : Level) (N0 D0 : ℂ) (hb : N0 * b.den = D0 * b.num) :
    N0 = infinity .base b * D0 := by
  show N0 = (b.num : ℂ) / (b.den : ℂ) * D0
  rw [div_mul_eq_mul_div, eq_div_iff (level_ne b).2]
  linear_combination hb

theorem infinity_first (b : Level) (N0 D0 N1 D1 n : ℂ) (hpair : N1 ≠ 0 ∨ D1 ≠ 0)
    (hb : N1 * b.den = D1 * b.num) (e0 : N0 * n * D1 - D0 * 0 * N1 = 0) (hn : n ≠ 0) :
    N0 = infinity .first b * D0 := by
  show N0 = 0 * D0
  have h : N0 * (n * D1) = 0 := by linear_combination e0
  rw [zero_mul]
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hn (level_factor b N1 D1 hpair hb).2)

theorem infinity_second (b : Level) (N0 D0 N2 D2 n : ℂ) (hpair : N2 ≠ 0 ∨ D2 ≠ 0)
    (hb : N2 * b.den = D2 * b.num)
    (e1 : (N0 - D0)*n*0*D2 - (N0 - 2*D0)*(0^2+n^2)*N2 = 0) (hn : n ≠ 0) :
    N0 = infinity .second b * D0 := by
  show N0 = 2 * D0
  have h : (N0 - 2*D0) * (n^2 * N2) = 0 := by linear_combination -e1
  have h' := (mul_eq_zero.mp h).resolve_right
    (mul_ne_zero (pow_ne_zero 2 hn) (level_factor b N2 D2 hpair hb).1)
  linear_combination h'

theorem infinity_third (b : Level) (N0 D0 N3 D3 n : ℂ) (hpair : N3 ≠ 0 ∨ D3 ≠ 0)
    (hb : N3 * b.den = D3 * b.num)
    (e2 : (N0 - D0)*n*0*D3 - (N0 - 3*D0)*(0^2+2*n^2)*N3 = 0) (hn : n ≠ 0) :
    N0 = infinity .third b * D0 := by
  show N0 = 3 * D0
  have h : (N0 - 3*D0) * (2*n^2 * N3) = 0 := by linear_combination -e2
  have h' := (mul_eq_zero.mp h).resolve_right
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn)) (level_factor b N3 D3 hpair hb).1)
  linear_combination h'

/-- (3) a node of the first pencil equation -/
theorem node_first (N0 D0 n d : ℂ) (hN : N0 ≠ 0 ∨ D0 ≠ 0) (hnd : n ≠ 0 ∨ d ≠ 0)
    (hA : N0 * n = 0) (hB : D0 * d = 0) : (N0 = 0 ∧ d = 0) ∨ (D0 = 0 ∧ n = 0) := by
  rcases mul_eq_zero.mp hA with h | h
  · left
    exact ⟨h, (mul_eq_zero.mp hB).resolve_left (hN.resolve_left (not_not.mpr h))⟩
  · right
    exact ⟨(mul_eq_zero.mp hB).resolve_right (hnd.resolve_left (not_not.mpr h)), h⟩

theorem node_second (N0 D0 n d : ℂ) (hnd : n ≠ 0 ∨ d ≠ 0)
    (hA : (N0 - D0) * n * d = 0) (hB : (N0 - 2*D0) * (d^2 + n^2) = 0) :
    N0 = D0 ∨ N0 = 2 * D0 := by
  by_cases h : N0 = D0
  · exact .inl h
  · right
    have hnd0 : n * d = 0 := by
      have : (N0 - D0) * (n * d) = 0 := by linear_combination hA
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)
    have hs : d^2 + n^2 ≠ 0 := by
      rcases mul_eq_zero.mp hnd0 with hn | hd
      · rw [hn]; simpa using hnd.resolve_left (not_not.mpr hn)
      · rw [hd]; simpa using hnd.resolve_right (not_not.mpr hd)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hs)

theorem node_third (N0 D0 n d : ℂ) (hnd : n ≠ 0 ∨ d ≠ 0)
    (hA : (N0 - D0) * n * d = 0) (hB : (N0 - 3*D0) * (d^2 + 2*n^2) = 0) :
    N0 = D0 ∨ N0 = 3 * D0 := by
  by_cases h : N0 = D0
  · exact .inl h
  · right
    have hnd0 : n * d = 0 := by
      have : (N0 - D0) * (n * d) = 0 := by linear_combination hA
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)
    have hs : d^2 + 2*n^2 ≠ 0 := by
      rcases mul_eq_zero.mp hnd0 with hn | hd
      · rw [hn]; simpa using hnd.resolve_left (not_not.mpr hn)
      · rw [hd]; simpa using hnd.resolve_right (not_not.mpr hd)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hs)

end QuadraticProjection.Pencils
namespace QuadraticProjection.Pencils

/-- (4, ramified first factor alone) y_1 = 0: y_1 and t control the tangent space -/
theorem ramified_first (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hy1 : p (some (1,true)) = 0)
    (hy : ∀ i : Fin 4, i ≠ 1 → p (some (i,true)) ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0)
    (v : Var → ℂ) (hv : IsTangent τ σ p v) (hc : v (some (1,true)) = 0)
    (ht : v none = 0) : v = 0 := by
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 :=
    hp (Sum.inr 2)
  have hx1 : v (some (1,false)) = 0 := tangent_branch hp hv 1 hy1
  obtain ⟨b, hb⟩ := branch (σ 1) _ _ (hp (Sum.inl 1)) hy1
  have hND := level_factor b (jN σ p 1) (jD σ p 1) (qPair _ _) hb
  have d0 := tangent_pencil hv 0
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx1, ht] at d0
  have hAB : jd τ p * jN σ p 1 ≠ 0 ∨ jn τ p * jD σ p 1 ≠ 0 := by
    rcases qPair τ (p none) with h | h
    · exact .inr (mul_ne_zero h hND.2)
    · exact .inl (mul_ne_zero h hND.1)
  have hx0 : v (some (0,false)) = 0 :=
    determined _ _ (jN σ p 0) (jD σ p 0) (qNS (σ 0)) (qDS (σ 0)) _ _
      (qWronskian (σ 0) _) (chartSign_ne _) hAB (by linear_combination -e0)
      (by linear_combination -d0)
  have d1 := tangent_pencil hv 1
  have d2 := tangent_pencil hv 2
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, ht] at d1 d2
  have hx2 : v (some (2,false)) = 0 :=
    determined _ _ (jN σ p 2) (jD σ p 2) (qNS (σ 2)) (qDS (σ 2)) _ _
      (qWronskian (σ 2) _) (chartSign_ne _) h2 (by linear_combination e1)
      (by linear_combination d1)
  have hx3 : v (some (3,false)) = 0 :=
    determined _ _ (jN σ p 3) (jD σ p 3) (qNS (σ 3)) (qDS (σ 3)) _ _
      (qWronskian (σ 3) _) (chartSign_ne _) h3 (by linear_combination e2)
      (by linear_combination d2)
  have hxs : ∀ i : Fin 4, v (some (i,false)) = 0 := by
    intro i
    fin_cases i
    exacts [hx0, hx1, hx2, hx3]
  have hys : ∀ i : Fin 4, v (some (i,true)) = 0 := by
    intro i
    by_cases hi : i = 1
    · rw [hi]; exact hc
    · have hc' := tangent_cubic hv i
      rw [hxs i, mul_zero] at hc'
      exact (mul_eq_zero.mp hc').resolve_left (mul_ne_zero two_ne_zero (hy i hi))
  funext w
  rcases w with _ | ⟨i, _ | _⟩
  · exact ht
  · exact hxs i
  · exact hys i

theorem sum_sq_ne (n d : ℂ) (c : ℂ) (hc : c ≠ 0) (hnd : n ≠ 0 ∨ d ≠ 0) (h : n * d = 0) :
    d^2 + c * n^2 ≠ 0 := by
  rcases mul_eq_zero.mp h with hn | hd
  · rw [hn]; simpa using hnd.resolve_left (not_not.mpr hn)
  · rw [hd]; simpa [hc] using hnd.resolve_right (not_not.mpr hd)

/-- (4, ramified second factor alone) y_2 = 0: y_2 and t control the tangent space -/
theorem ramified_second (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hy2 : p (some (2,true)) = 0)
    (hy : ∀ i : Fin 4, i ≠ 2 → p (some (i,true)) ≠ 0)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0)
    (v : Var → ℂ) (hv : IsTangent τ σ p v) (hc : v (some (2,true)) = 0)
    (ht : v none = 0) : v = 0 := by
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 :=
    hp (Sum.inr 2)
  have hx2 : v (some (2,false)) = 0 := tangent_branch hp hv 2 hy2
  obtain ⟨b, hb⟩ := branch (σ 2) _ _ (hp (Sum.inl 2)) hy2
  have hND := level_factor b (jN σ p 2) (jD σ p 2) (qPair _ _) hb
  have d1 := tangent_pencil hv 1
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx2, ht] at d1
  have hAB : (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 ≠ 0 ∨ jn τ p * jd τ p * jD σ p 2 ≠ 0 := by
    by_cases hnd : jn τ p * jd τ p = 0
    · exact .inl (mul_ne_zero (by
        have hs := sum_sq_ne _ _ 1 one_ne_zero (qPair τ (p none)) hnd
        rwa [one_mul] at hs)
        hND.1)
    · exact .inr (mul_ne_zero hnd hND.2)
  have hx0 : v (some (0,false)) = 0 :=
    determined _ _ (jN σ p 0 - jD σ p 0) (jN σ p 0 - 2 * jD σ p 0)
      (qNS (σ 0) - qDS (σ 0)) (qNS (σ 0) - 2 * qDS (σ 0)) (-chartSign (σ 0)) _
      (by
        have W : jN σ p 0 * qDS (σ 0) - jD σ p 0 * qNS (σ 0) = chartSign (σ 0) := qWronskian _ _
        linear_combination -W)
      (neg_ne_zero.mpr (chartSign_ne _)) hAB (by linear_combination -e1)
      (by linear_combination -d1)
  have d0 := tangent_pencil hv 0
  have d2 := tangent_pencil hv 2
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, ht] at d0 d2
  have hx1 : v (some (1,false)) = 0 :=
    determined _ _ (jN σ p 1) (jD σ p 1) (qNS (σ 1)) (qDS (σ 1)) _ _
      (qWronskian (σ 1) _) (chartSign_ne _) h1 (by linear_combination e0)
      (by linear_combination d0)
  have hx3 : v (some (3,false)) = 0 :=
    determined _ _ (jN σ p 3) (jD σ p 3) (qNS (σ 3)) (qDS (σ 3)) _ _
      (qWronskian (σ 3) _) (chartSign_ne _) h3 (by linear_combination e2)
      (by linear_combination d2)
  have hxs : ∀ i : Fin 4, v (some (i,false)) = 0 := by
    intro i
    fin_cases i
    exacts [hx0, hx1, hx2, hx3]
  have hys : ∀ i : Fin 4, v (some (i,true)) = 0 := by
    intro i
    by_cases hi : i = 2
    · rw [hi]; exact hc
    · have hc' := tangent_cubic hv i
      rw [hxs i, mul_zero] at hc'
      exact (mul_eq_zero.mp hc').resolve_left (mul_ne_zero two_ne_zero (hy i hi))
  funext w
  rcases w with _ | ⟨i, _ | _⟩
  · exact ht
  · exact hxs i
  · exact hys i

/-- (4, ramified third factor alone) y_3 = 0: y_3 and t control the tangent space -/
theorem ramified_third (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hy3 : p (some (3,true)) = 0)
    (hy : ∀ i : Fin 4, i ≠ 3 → p (some (i,true)) ≠ 0)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (v : Var → ℂ) (hv : IsTangent τ σ p v) (hc : v (some (3,true)) = 0)
    (ht : v none = 0) : v = 0 := by
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 :=
    hp (Sum.inr 2)
  have hx3 : v (some (3,false)) = 0 := tangent_branch hp hv 3 hy3
  obtain ⟨b, hb⟩ := branch (σ 3) _ _ (hp (Sum.inl 3)) hy3
  have hND := level_factor b (jN σ p 3) (jD σ p 3) (qPair _ _) hb
  have d2 := tangent_pencil hv 2
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx3, ht] at d2
  have hAB : (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 ≠ 0 ∨ jn τ p * jd τ p * jD σ p 3 ≠ 0 := by
    by_cases hnd : jn τ p * jd τ p = 0
    · exact .inl (mul_ne_zero (sum_sq_ne _ _ 2 two_ne_zero (qPair τ (p none)) hnd) hND.1)
    · exact .inr (mul_ne_zero hnd hND.2)
  have hx0 : v (some (0,false)) = 0 :=
    determined _ _ (jN σ p 0 - jD σ p 0) (jN σ p 0 - 3 * jD σ p 0)
      (qNS (σ 0) - qDS (σ 0)) (qNS (σ 0) - 3 * qDS (σ 0)) (-2 * chartSign (σ 0)) _
      (by
        have W : jN σ p 0 * qDS (σ 0) - jD σ p 0 * qNS (σ 0) = chartSign (σ 0) := qWronskian _ _
        linear_combination -2 * W)
      (mul_ne_zero (by norm_num) (chartSign_ne _)) hAB (by linear_combination -e2)
      (by linear_combination -d2)
  have d0 := tangent_pencil hv 0
  have d1 := tangent_pencil hv 1
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, ht] at d0 d1
  have hx1 : v (some (1,false)) = 0 :=
    determined _ _ (jN σ p 1) (jD σ p 1) (qNS (σ 1)) (qDS (σ 1)) _ _
      (qWronskian (σ 1) _) (chartSign_ne _) h1 (by linear_combination e0)
      (by linear_combination d0)
  have hx2 : v (some (2,false)) = 0 :=
    determined _ _ (jN σ p 2) (jD σ p 2) (qNS (σ 2)) (qDS (σ 2)) _ _
      (qWronskian (σ 2) _) (chartSign_ne _) h2 (by linear_combination e1)
      (by linear_combination d1)
  have hxs : ∀ i : Fin 4, v (some (i,false)) = 0 := by
    intro i
    fin_cases i
    exacts [hx0, hx1, hx2, hx3]
  have hys : ∀ i : Fin 4, v (some (i,true)) = 0 := by
    intro i
    by_cases hi : i = 3
    · rw [hi]; exact hc
    · have hc' := tangent_cubic hv i
      rw [hxs i, mul_zero] at hc'
      exact (mul_eq_zero.mp hc').resolve_left (mul_ne_zero two_ne_zero (hy i hi))
  funext w
  rcases w with _ | ⟨i, _ | _⟩
  · exact ht
  · exact hxs i
  · exact hys i

end QuadraticProjection.Pencils

namespace QuadraticProjection.Pencils

/-- with dx_0 = dt = 0, a non-degenerate first pencil equation fixes dx_1 -/
theorem rest_first {τ : Bool} {σ : Fin 4 → Bool} {p v : Var → ℂ}
    (hp : ∀ k, eqs τ σ p k = 0) (hv : IsTangent τ σ p v)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (hx0 : v (some (0,false)) = 0) (ht : v none = 0) : v (some (1,false)) = 0 := by
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have d0 := tangent_pencil hv 0
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, ht] at d0
  exact determined _ _ (jN σ p 1) (jD σ p 1) (qNS (σ 1)) (qDS (σ 1)) _ _
    (qWronskian (σ 1) _) (chartSign_ne _) h1 (by linear_combination e0)
    (by linear_combination d0)

/-- with dx_0 = dt = 0, non-degenerate second and third equations fix dx_2, dx_3 -/
theorem rest_second_third {τ : Bool} {σ : Fin 4 → Bool} {p v : Var → ℂ}
    (hp : ∀ k, eqs τ σ p k = 0) (hv : IsTangent τ σ p v)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0)
    (hx0 : v (some (0,false)) = 0) (ht : v none = 0) :
    v (some (2,false)) = 0 ∧ v (some (3,false)) = 0 := by
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 :=
    hp (Sum.inr 2)
  have d1 := tangent_pencil hv 1
  have d2 := tangent_pencil hv 2
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, ht] at d1 d2
  exact ⟨determined _ _ (jN σ p 2) (jD σ p 2) (qNS (σ 2)) (qDS (σ 2)) _ _
      (qWronskian (σ 2) _) (chartSign_ne _) h2 (by linear_combination e1)
      (by linear_combination d1),
    determined _ _ (jN σ p 3) (jD σ p 3) (qNS (σ 3)) (qDS (σ 3)) _ _
      (qWronskian (σ 3) _) (chartSign_ne _) h3 (by linear_combination e2)
      (by linear_combination d2)⟩

/-- once all dx_i and dt vanish, dy_i vanishes wherever y_i ≠ 0 -/
theorem tangent_of_x {τ : Bool} {σ : Fin 4 → Bool} {p v : Var → ℂ}
    (hv : IsTangent τ σ p v) (hxs : ∀ i : Fin 4, v (some (i,false)) = 0) (ht : v none = 0)
    (hy : ∀ i : Fin 4, p (some (i,true)) ≠ 0 ∨ v (some (i,true)) = 0) : v = 0 := by
  funext w
  rcases w with _ | ⟨i, _ | _⟩
  · exact ht
  · exact hxs i
  · rcases hy i with h | h
    · have hc := tangent_cubic hv i
      rw [hxs i, mul_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero two_ne_zero h)
    · exact h

/-- (4, ramified base factor alone) y_0 = 0 and no node: y_0 and t control the tangent space -/
theorem ramified_base (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hy0 : p (some (0,true)) = 0)
    (hy : ∀ i : Fin 4, i ≠ 0 → p (some (i,true)) ≠ 0)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0)
    (v : Var → ℂ) (hv : IsTangent τ σ p v) (hc : v (some (0,true)) = 0)
    (ht : v none = 0) : v = 0 := by
  have hx0 : v (some (0,false)) = 0 := tangent_branch hp hv 0 hy0
  have hx1 := rest_first hp hv h1 hx0 ht
  have hx23 := rest_second_third hp hv h2 h3 hx0 ht
  refine tangent_of_x hv ?_ ht ?_
  · intro i
    fin_cases i
    exacts [hx0, hx1, hx23.1, hx23.2]
  · intro i
    by_cases hi : i = 0
    · rw [hi]; exact .inr hc
    · exact .inl (hy i hi)

/-- (L1 without ramification) all y_i ≠ 0, no node: x_0 and t control the tangent space -/
theorem two_coordinates_unramified (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hy : ∀ i : Fin 4, p (some (i,true)) ≠ 0)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0) :
    ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0 :=
  ⟨some (0,false), none, fun v hv hx0 ht ↦ by
    have hx1 := rest_first hp hv h1 hx0 ht
    have hx23 := rest_second_third hp hv h2 h3 hx0 ht
    refine tangent_of_x hv ?_ ht (fun i ↦ .inl (hy i))
    intro i
    fin_cases i
    exacts [hx0, hx1, hx23.1, hx23.2]⟩

end QuadraticProjection.Pencils

namespace QuadraticProjection.Pencils


/-- At a base point of a pencil, the base is one of the two local parameters
unless the free elliptic coordinate is at an endpoint. -/
def NodeChart (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ) (i : Fin 4) : Prop :=
  ∃ c₁ c₂ : Var, (c₂ = some (0,false) ∨ jN σ p i = 0 ∨ jD σ p i = 0) ∧
    ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0

theorem NodeChart.pair {τ : Bool} {σ : Fin 4 → Bool} {p : Var → ℂ} {i : Fin 4}
    (h : NodeChart τ σ p i) :
    ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0 := by
  obtain ⟨c₁, c₂, -, h⟩ := h
  exact ⟨c₁, c₂, h⟩

/-- (4, node of the first equation at u = 0, z = ∞) x_1 (or y_1 if y_1 = 0) with t or x_0 -/
theorem node_first_infinity (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hN0 : jN σ p 0 = 0) (hd : jd τ p = 0) :
    NodeChart τ σ p 1 := by
  have hn : jn τ p ≠ 0 := (qPair τ (p none)).resolve_right (not_not.mpr hd)
  have hD0 : jD σ p 0 ≠ 0 := (qPair _ _).resolve_left (not_not.mpr hN0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 :=
    hp (Sum.inr 2)
  rw [hN0, hd] at e1 e2
  have hN2 : jN σ p 2 = 0 := by
    have h : (2 * jD σ p 0 * jn τ p ^ 2) * jN σ p 2 = 0 := by linear_combination e1
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hD0) (pow_ne_zero 2 hn))
  have hN3 : jN σ p 3 = 0 := by
    have h : (6 * jD σ p 0 * jn τ p ^ 2) * jN σ p 3 = 0 := by linear_combination e2
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hD0) (pow_ne_zero 2 hn))
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 0)) hN0
  have hy2 : p (some (2,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 2)) hN2
  have hy3 : p (some (3,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 3)) hN3
  have h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) =
        (-2 * jD σ p 0) * jn τ p ^ 2 := by rw [hN0, hd]; ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hD0) (pow_ne_zero 2 hn)
  have h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) =
        (-6 * jD σ p 0) * jn τ p ^ 2 := by rw [hN0, hd]; ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hD0) (pow_ne_zero 2 hn)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (1,false)) = 0 ∧ (p (some (1,true)) ≠ 0 ∨ v (some (1,true)) = 0) := by
    by_cases hy1 : p (some (1,true)) = 0
    · exact ⟨some (1,true), fun v hv h ↦ ⟨tangent_branch hp hv 1 hy1, .inr h⟩⟩
    · exact ⟨some (1,false), fun v hv h ↦ ⟨h, .inl hy1⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (1,false)) = 0 →
      (p (some (1,true)) ≠ 0 ∨ v (some (1,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx1 hy1 hx0 ht
    have hx23 := rest_second_third hp hv h2 h3 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx23.1, hx23.2]
    · intro i
      fin_cases i
      exacts [.inl hy0, hy1, .inl hy2, .inl hy3]
  by_cases hN1 : jN σ p 1 ≠ 0
  · refine ⟨c₁, some (0,false), .inl rfl, fun v hv h1 hx0 ↦ ?_⟩
    obtain ⟨hx1, hy1⟩ := hc₁ v hv h1
    have d0 := tangent_pencil hv 0
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, hx1, hN0, hd] at d0
    have ht : v none = 0 := by
      have h : (jD σ p 0 * qDS τ * jN σ p 1) * v none = 0 := by linear_combination -d0
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hD0 (qDS_ne τ)) hN1)
    exact finish v hv hx1 hy1 hx0 ht
  · have hend := not_not.mp hN1
    have hD1 : jD σ p 1 ≠ 0 := (qPair _ _).resolve_left hN1
    refine ⟨c₁, none, .inr (.inl hend), fun v hv h1 ht ↦ ?_⟩
    obtain ⟨hx1, hy1⟩ := hc₁ v hv h1
    have d0 := tangent_pencil hv 0
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, ht, hx1, hN0, hd] at d0
    have hx0 : v (some (0,false)) = 0 := by
      have h : (qNS (σ 0) * jn τ p * jD σ p 1) * v (some (0,false)) = 0 := by
        linear_combination d0
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (qNS_ne _) hn) hD1)
    exact finish v hv hx1 hy1 hx0 ht

end QuadraticProjection.Pencils

namespace QuadraticProjection.Pencils

theorem y_ne_of_den (r : Bool) (x y : ℂ) (hc : cubicEq r x y = 0) (h : qDen r x = 0) :
    y ≠ 0 := by
  intro hy
  rw [hy] at hc
  cases r
  · have h' : x + 2 = 0 := h
    have hx : x = -2 := by linear_combination h'
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc
  · have h' : 1 + 2 * x = 0 := h
    have hx : x = -1/2 := by linear_combination h'/2
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc

/-- (4, node of the first equation at v = 0, z = 0) x_1 (or y_1 if y_1 = 0) with t or x_0 -/
theorem node_first_zero (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hD0 : jD σ p 0 = 0) (hn : jn τ p = 0) :
    NodeChart τ σ p 1 := by
  have hd : jd τ p ≠ 0 := (qPair τ (p none)).resolve_left (not_not.mpr hn)
  have hN0 : jN σ p 0 ≠ 0 := (qPair _ _).resolve_right (not_not.mpr hD0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 :=
    hp (Sum.inr 2)
  rw [hD0, hn] at e1 e2
  have hN2 : jN σ p 2 = 0 := by
    have h : (jN σ p 0 * jd τ p ^ 2) * jN σ p 2 = 0 := by linear_combination -e1
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hN0 (pow_ne_zero 2 hd))
  have hN3 : jN σ p 3 = 0 := by
    have h : (jN σ p 0 * jd τ p ^ 2) * jN σ p 3 = 0 := by linear_combination -e2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hN0 (pow_ne_zero 2 hd))
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_den _ _ _ (hp (Sum.inl 0)) hD0
  have hy2 : p (some (2,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 2)) hN2
  have hy3 : p (some (3,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 3)) hN3
  have h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) =
        jN σ p 0 * jd τ p ^ 2 := by rw [hD0, hn]; ring
    rw [h]
    exact mul_ne_zero hN0 (pow_ne_zero 2 hd)
  have h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) =
        jN σ p 0 * jd τ p ^ 2 := by rw [hD0, hn]; ring
    rw [h]
    exact mul_ne_zero hN0 (pow_ne_zero 2 hd)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (1,false)) = 0 ∧ (p (some (1,true)) ≠ 0 ∨ v (some (1,true)) = 0) := by
    by_cases hy1 : p (some (1,true)) = 0
    · exact ⟨some (1,true), fun v hv h ↦ ⟨tangent_branch hp hv 1 hy1, .inr h⟩⟩
    · exact ⟨some (1,false), fun v hv h ↦ ⟨h, .inl hy1⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (1,false)) = 0 →
      (p (some (1,true)) ≠ 0 ∨ v (some (1,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx1 hy1 hx0 ht
    have hx23 := rest_second_third hp hv h2 h3 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx23.1, hx23.2]
    · intro i
      fin_cases i
      exacts [.inl hy0, hy1, .inl hy2, .inl hy3]
  by_cases hD1 : jD σ p 1 ≠ 0
  · refine ⟨c₁, some (0,false), .inl rfl, fun v hv h1 hx0 ↦ ?_⟩
    obtain ⟨hx1, hy1⟩ := hc₁ v hv h1
    have d0 := tangent_pencil hv 0
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, hx1, hD0, hn] at d0
    have ht : v none = 0 := by
      have h : (jN σ p 0 * qNS τ * jD σ p 1) * v none = 0 := by linear_combination d0
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hN0 (qNS_ne τ)) hD1)
    exact finish v hv hx1 hy1 hx0 ht
  · have hend := not_not.mp hD1
    have hN1 : jN σ p 1 ≠ 0 := (qPair _ _).resolve_right hD1
    refine ⟨c₁, none, .inr (.inr hend), fun v hv h1 ht ↦ ?_⟩
    obtain ⟨hx1, hy1⟩ := hc₁ v hv h1
    have d0 := tangent_pencil hv 0
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, ht, hx1, hD0, hn] at d0
    have hx0 : v (some (0,false)) = 0 := by
      have h : (qDS (σ 0) * jd τ p * jN σ p 1) * v (some (0,false)) = 0 := by
        linear_combination -d0
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (qDS_ne _) hd) hN1)
    exact finish v hv hx1 hy1 hx0 ht

end QuadraticProjection.Pencils

end
end

section

open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Pencils
variable {E : CommGrp Space} (Q : DoubleCover E) (T : Space) (L : Line → (Base ⟶ T.left))

instance graph_closedImmersion : IsClosedImmersion (graphIdeal Q T L).subschemeι := by
  infer_instance

theorem factor_surface {C : Space} [IsReduced C.left] [LocallyOfFiniteType C.hom]
    (g : C ⟶ ambient E T) (hg : ∀ p : Point ⟶ C, (p ≫ g).left center ∈ points Q T L) :
    ∃ l : C ⟶ surface Q T L, l ≫ inclusion Q T L = g := by
  have : JacobsonSpace C.left := LocallyOfFiniteType.jacobsonSpace C.hom
  have hrange : Set.range g.left ⊆ closure (points Q T L) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ g.left ⁻¹' closure (points Q T L) := by
      refine (closure_inter_closedPoints isClosed_univ).ge.trans
        (closure_minimal ?_ (isClosed_closure.preimage g.left.continuous)) (Set.mem_univ x)
      rintro y ⟨-, hyc⟩
      let a : Point ⟶ C := Over.homMk (pointOfClosedPoint C.hom y hyc)
        (pointOfClosedPoint_comp C.hom y hyc)
      have ha : a.left center = y := pointOfClosedPoint_apply _ _ _ _
      have h := hg a
      rw [← ha]
      exact subset_closure h
    exact hx
  have H : (graphIdeal Q T L).subschemeι.ker ≤ g.left.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot,
      ← Scheme.nilradical_eq_bot (X := C.left),
      ← Scheme.IdealSheafData.vanishingIdeal_top (X := C.left),
      Scheme.IdealSheafData.map_vanishingIdeal, graphIdeal]
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    rw [TopologicalSpace.Closeds.closure_le, TopologicalSpace.Closeds.coe_closure,
      TopologicalSpace.Closeds.coe_top, Set.image_univ]
    exact hrange
  refine ⟨Over.homMk (@IsClosedImmersion.lift _ _ _ (graphIdeal Q T L).subschemeι g.left (graph_closedImmersion Q T L) H) ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ambient E T).hom)
      (@IsClosedImmersion.lift_fac _ _ _ _ _ (graph_closedImmersion Q T L) H)).trans (Over.w g))
  · apply Over.OverMorphism.ext
    exact @IsClosedImmersion.lift_fac _ _ _ _ _ (graph_closedImmersion Q T L) H

end QuadraticProjection.Pencils

namespace QuadraticProjection.Pencils
variable {E : CommGrp Space} (Q : DoubleCover E) (T : Space) (L : Line → (Base ⟶ T.left))

theorem surface_point [LocallyOfFiniteType (ambient E T).hom]
    (hclosed : ∀ p : Point ⟶ ambient E T, p.left center ∈ closure (points Q T L) →
      p.left center ∈ points Q T L)
    (x : Point ⟶ surface Q T L) :
    ∃ z, (x ≫ parameterMap Q T L).left = L z ∧
      incidence (Q.q ∘ components (project Q T L) x) z := by
  have hx : (x ≫ inclusion Q T L).left center ∈ points Q T L := by
    apply hclosed
    rw [← inclusion_range]
    exact ⟨x.left center, rfl⟩
  obtain ⟨p, z, hp, hz, hi⟩ := hx
  have hpx : p = x ≫ inclusion Q T L := point_eq hp
  subst hpx
  have e : components (project Q T L) x = components (fst _ _) (x ≫ inclusion Q T L) := by
    funext i
    simp only [components, project, Category.assoc]
  refine ⟨z, ?_, ?_⟩
  · rw [← hz]
    simp only [parameterMap, Category.assoc]
  · rw [e]
    exact hi

theorem surface_injective (zf : (Point ⟶ surface Q T L) → Line)
    (hzf : ∀ x, (x ≫ parameterMap Q T L).left = L (zf x)) (x y : Point ⟶ surface Q T L)
    (ha : components (project Q T L) x = components (project Q T L) y) (hz : zf x = zf y) :
    x = y := by
  apply coordinates_injective Q T L x y ha
  apply Over.OverMorphism.ext
  rw [hzf, hzf, hz]

def constMap {X Y : Space} (w : Point ⟶ Y) : X ⟶ Y :=
  Over.homMk (X.hom ≫ w.left) (by rw [Category.assoc, Over.w w]; exact Category.comp_id _)

theorem point_constMap {X Y : Space} (p : Point ⟶ X) (w : Point ⟶ Y) : p ≫ constMap w = w := by
  apply Over.OverMorphism.ext
  change p.left ≫ X.hom ≫ w.left = w.left
  rw [← Category.assoc, Over.w p]
  exact Category.id_comp _

theorem surface_lines [IsReduced E.X.left] [LocallyOfFiniteType E.X.hom]
    (hLinj : Function.Injective L) (zf : (Point ⟶ surface Q T L) → Line)
    (hzf : ∀ x, (x ≫ parameterMap Q T L).left = L (zf x))
    (hLT : ∀ z, L z ≫ T.hom = 𝟙 _) (q : E.X ⟶ T)
    (hq : ∀ p : Point ⟶ E.X, (p ≫ q).left = L (Q.q p))
    (v : Fin 4 → EP E) (i : Fin 4) (t : EP E → Line)
    (ht : (∃ z, ∀ p, t p = z) ∨ t = Q.q)
    (hinc : ∀ p, incidence (Q.q ∘ axis v i p) (t p)) :
    ∃ l : E.X ⟶ surface Q T L, ∀ p : EP E,
      components (project Q T L) (p ≫ l) = axis v i p ∧ zf (p ≫ l) = t p := by
  have htm : ∃ tm : E.X ⟶ T, ∀ p : EP E, (p ≫ tm).left = L (t p) := by
    rcases ht with ⟨z, hz⟩ | rfl
    · refine ⟨Over.homMk (E.X.hom ≫ L z) (by rw [Category.assoc, hLT]; exact Category.comp_id _),
        fun p ↦ ?_⟩
      change p.left ≫ E.X.hom ≫ L z = _
      rw [← Category.assoc, Over.w p, hz]
      exact Category.id_comp _
    · exact ⟨q, hq⟩
  obtain ⟨tm, htm⟩ := htm
  let ax : E.X ⟶ (fourthPower E).X :=
    pack E (fun j ↦ if j = i then 𝟙 _ else constMap (v j))
  let g : E.X ⟶ ambient E T := lift ax tm
  have hcomp : ∀ p : EP E, components (fst _ _) (p ≫ g) = axis v i p := by
    intro p
    funext j
    simp only [components, g, ax, Category.assoc, lift_fst_assoc, pack_coord, axis]
    split_ifs
    · exact Category.comp_id _
    · exact point_constMap p (v j)
  have hsnd : ∀ p : EP E, (p ≫ g ≫ snd _ _).left = L (t p) := by
    intro p
    rw [lift_snd]
    exact htm p
  obtain ⟨l, hl⟩ := factor_surface Q T L g
    (fun p ↦ ⟨p ≫ g, t p, rfl, by rw [Category.assoc]; exact hsnd p, by rw [hcomp p]; exact hinc p⟩)
  refine ⟨l, fun p ↦ ⟨?_, ?_⟩⟩
  · rw [← hcomp p]
    funext j
    simp only [components, project, ← hl, Category.assoc]
  · apply hLinj
    rw [← hzf, ← hsnd p, ← hl]
    simp only [parameterMap, Category.assoc]

end QuadraticProjection.Pencils

namespace QuadraticProjection.Pencils
variable {E : CommGrp Space} (Q : DoubleCover E) (T : Space) (L : Line → (Base ⟶ T.left))

theorem factor_ker {C : Space} (g : C ⟶ ambient E T)
    (Z : TopologicalSpace.Closeds (ambient E T).left)
    (hk : g.left.ker = Scheme.IdealSheafData.vanishingIdeal Z)
    (hZ : (Z : Set (ambient E T).left) ⊆ closure (points Q T L)) :
    ∃ l : C ⟶ surface Q T L, l ≫ inclusion Q T L = g := by
  have H : (graphIdeal Q T L).subschemeι.ker ≤ g.left.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hk, graphIdeal]
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    rw [← SetLike.coe_subset_coe, TopologicalSpace.Closeds.coe_closure]
    exact hZ
  refine ⟨Over.homMk (@IsClosedImmersion.lift _ _ _ (graphIdeal Q T L).subschemeι g.left (graph_closedImmersion Q T L) H) ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ambient E T).hom)
      (@IsClosedImmersion.lift_fac _ _ _ _ _ (graph_closedImmersion Q T L) H)).trans (Over.w g))
  · apply Over.OverMorphism.ext
    exact @IsClosedImmersion.lift_fac _ _ _ _ _ (graph_closedImmersion Q T L) H

def sigma (i : Fin 4) : ambient E T ⟶ ambient E T :=
  lift (fst _ _ ≫ pack E (fun j ↦ if j = i then (coord E i)⁻¹ else coord E j)) (snd _ _)

theorem sigma_components (i : Fin 4) (x : Point ⟶ ambient E T) :
    components (fst _ _) (x ≫ sigma T i) =
      axis (components (fst _ _) x) i (components (fst _ _) x i)⁻¹ := by
  funext j
  simp only [components, axis, sigma, Category.assoc, lift_fst_assoc, pack_coord]
  split_ifs with h
  · subst h
    rw [GrpObj.comp_inv, GrpObj.comp_inv]
  · rfl

theorem sigma_q (i : Fin 4) (x : Point ⟶ ambient E T) :
    Q.q ∘ components (fst _ _) (x ≫ sigma T i) = Q.q ∘ components (fst _ _) x := by
  rw [sigma_components]
  funext j
  simp only [Function.comp_apply, axis]
  split_ifs with h
  · subst h
    exact (Q.identifies _ _).mpr (.inr rfl)
  · rfl

theorem surface_flip (hLinj : Function.Injective L) (zf : (Point ⟶ surface Q T L) → Line)
    (hzf : ∀ x, (x ≫ parameterMap Q T L).left = L (zf x)) (i : Fin 4) :
    ∃ f : surface Q T L ⟶ surface Q T L, (∀ x, zf (x ≫ f) = zf x) ∧
      ∀ x, components (project Q T L) (x ≫ f) =
        axis (components (project Q T L) x) i (components (project Q T L) x i)⁻¹ := by
  have hZ : ((TopologicalSpace.Closeds.closure ((sigma (E := E) T i).left ''
      ((TopologicalSpace.Closeds.closure (points Q T L) : TopologicalSpace.Closeds _) : Set _)))
      : Set (ambient E T).left) ⊆ closure (points Q T L) := by
    rw [TopologicalSpace.Closeds.coe_closure]
    refine closure_minimal ?_ isClosed_closure
    rw [TopologicalSpace.Closeds.coe_closure]
    refine (image_closure_subset_closure_image (sigma (E := E) T i).left.continuous).trans
      (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨y, ⟨p, z, rfl, hz, hi⟩, rfl⟩
    refine subset_closure ⟨p ≫ sigma (E := E) T i, z, rfl, ?_, ?_⟩
    · rw [Category.assoc, sigma, lift_snd]
      exact hz
    · rw [sigma_q]
      exact hi
  have hk : (inclusion Q T L ≫ sigma (E := E) T i).left.ker = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure ((sigma (E := E) T i).left ''
      ((TopologicalSpace.Closeds.closure (points Q T L) : TopologicalSpace.Closeds _) : Set _))) := by
    rw [Over.comp_left, Scheme.Hom.ker_comp]
    change ((graphIdeal Q T L).subschemeι.ker).map _ = _
    rw [Scheme.IdealSheafData.ker_subschemeι, graphIdeal, Scheme.IdealSheafData.map_vanishingIdeal]
  obtain ⟨f, hf⟩ := factor_ker Q T L _ _ hk hZ
  have e : ∀ y : Point ⟶ surface Q T L,
      components (project Q T L) y = components (fst _ _) (y ≫ inclusion Q T L) := by
    intro y
    funext j
    simp only [components, project, Category.assoc]
  refine ⟨f, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply hLinj
    rw [← hzf, ← hzf]
    congr 1
    simp only [parameterMap, ← Category.assoc]
    rw [Category.assoc x f, hf, Category.assoc, Category.assoc, sigma, lift_snd]
    simp only [Category.assoc]
  · rw [e, e, Category.assoc, hf, ← Category.assoc, sigma_components]

theorem graphData_exists [LocallyOfFiniteType (ambient E T).hom] (hE : IsAbelianVariety E)
    (hLinj : Function.Injective L)
    (hL : ∀ b : Base ⟶ T.left, b ≫ T.hom = 𝟙 _ → ∃ z, L z = b)
    (hLT : ∀ z, L z ≫ T.hom = 𝟙 _) (q : E.X ⟶ T)
    (hq : ∀ p : Point ⟶ E.X, (p ≫ q).left = L (Q.q p))
    (hclosed : ∀ p : Point ⟶ ambient E T, p.left center ∈ closure (points Q T L) →
      p.left center ∈ points Q T L) :
    ∃ D : GraphData Q (project Q T L), ∀ x, (x ≫ parameterMap Q T L).left = L (D.z x) := by
  obtain ⟨hint, hsm, hpr⟩ := hE
  have : IsReduced E.X.left := inferInstance
  have : LocallyOfFiniteType E.X.hom := inferInstance
  choose zf hzf using fun x : Point ⟶ surface Q T L ↦
    hL (x ≫ parameterMap Q T L).left (Over.w (x ≫ parameterMap Q T L))
  have hzf' : ∀ x, (x ≫ parameterMap Q T L).left = L (zf x) := fun x ↦ (hzf x).symm
  choose fl hfz hfe using surface_flip Q T L hLinj zf hzf'
  refine ⟨⟨zf, fun x ↦ ?_, surface_injective Q T L zf hzf', fl, hfz, hfe,
    fun v i t ht hinc ↦ surface_lines Q T L hLinj zf hzf' hLT q hq v i t ht hinc⟩, hzf'⟩
  obtain ⟨z, hz, hi⟩ := surface_point Q T L hclosed x
  rwa [show zf x = z from hLinj (by rw [← hzf', hz])]

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Pencils

/-- the exact statement from pointwise data on a proper connected surface with étale charts -/
theorem pointwise_conclusion {E : CommGrp Space} {Q : DoubleCover E}
    (hE : IsAbelianVariety E) (hg : GeometricallyIntegral E.X.hom) (hh : HasHalves E)
    {X : Space} (a : X ⟶ (fourthPower E).X) [IsProper X.hom] [ConnectedSpace X.left]
    (H : PlaneCharts X) (D : GraphData Q a)
    (hj : ∀ (x : Point ⟶ X) (v : DualPoint ⟶ X), origin ≫ v.left = x.left →
      v ≫ a = projection ≫ x ≫ a → v = projection ≫ x)
    (hw : Set.Nonempty {x | critical (a ≫ coord E 0) x})
    (hf : Set.Finite {x | critical (a ≫ coord E 0) x})
    (hs : ¬ AlgebraicGeometry.Smooth (a.left.imageι ≫ (fourthPower E).X.hom)) :
    type_of% @OMA.S_mo_431327.main := by
  obtain ⟨S,hS⟩ := D.reflections hE
  have := H.reduced
  have := H.irreducible
  have hi := isIntegral_of_irreducibleSpace_of_isReduced X.left
  have hdim : topologicalKrullDim X.left = 2 :=
    le_antisymm H.dim_le (S.toAxes.dim_ge hE Q.nontrivial)
  have hal := albanese_of_grid hE hg hh S (D.grid hE S hS)
  have hπ := coord_hom E 0
  have hgt := generalType_of_critical a (coord E 0) hw hf
  exact ⟨X,fourthPower E,a,hi,H.smooth,inferInstance,hdim,hal,unramified_of_jets a hj,hgt,hs⟩

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
namespace QuadraticProjection.Elliptic.CubicPoints
open Pencils WeierstrassCurve.Affine

def xcoord : (W ℂ).Point → Line
  | .zero => none
  | .some x _ _ => some x

theorem xcoord_surj : Function.Surjective xcoord := by
  intro t
  cases t with
  | none => exact ⟨0,rfl⟩
  | some x =>
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (by decide : 0 < 2)
    exact ⟨Point.some x y (nonsingular x y hy),rfl⟩

theorem xcoord_fiber (p r : (W ℂ).Point) :
    xcoord p = xcoord r ↔ p = r ∨ p = -r := by
  constructor
  · cases p with
    | zero =>
      cases r
      · exact fun _ ↦ .inl rfl
      · simp [xcoord]
    | some x y h =>
      cases r with
      | zero => simp [xcoord]
      | some a b k =>
        intro he
        have ha := Option.some.inj he
        subst a
        have hsq : y^2 = b^2 := (equation_of h).trans (equation_of k).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hy
        · exact .inl rfl
        · right
          rw [Point.neg_some,Point.some.injEq,negY]
          exact ⟨rfl,hy⟩
  · rintro (rfl|rfl)
    · rfl
    · cases r <;> rfl

theorem xcoord_ramification (p : (W ℂ).Point) :
    -p = p ↔ ∃ b : Level, xcoord p = torsion b := by
  cases p with
  | zero => exact ⟨fun _ ↦ ⟨.inf,rfl⟩,fun _ ↦ rfl⟩
  | some x y h =>
    rw [Point.neg_some,Point.some.injEq,negY]
    have hprod : y^2 = x * (x-1) * (x+1) := by rw [equation_of h]; ring
    constructor
    · intro he
      have hy : y = 0 := by linear_combination -he.2/2
      rw [hy,zero_pow (by decide : 2 ≠ 0),eq_comm,mul_eq_zero,mul_eq_zero,
        sub_eq_zero,add_eq_zero_iff_eq_neg] at hprod
      rcases hprod with (rfl|rfl)|rfl
      · exact ⟨.zero,rfl⟩
      · exact ⟨.pos,rfl⟩
      · exact ⟨.neg,rfl⟩
    · rintro ⟨b,hb⟩
      have hy : y = 0 := by
        apply eq_zero_of_pow_eq_zero (n := 2)
        rw [hprod]
        cases b <;> simp only [xcoord,torsion,Option.some.injEq] at hb
        · contradiction
        all_goals rw [hb]; norm_num
      exact ⟨rfl,by rw [hy,neg_zero]⟩

open OMA.S_mo_431327 in
def doubleCover (E : CommGrp Space) (e : (OMA.S_mo_431327.Point ⟶ E.X) ≃ (W ℂ).Point)
    (hinv : ∀ p, e (p⁻¹) = -e p) : DoubleCover E where
  q p := coordinate (xcoord (e p))
  onto := coordinate_bijective.2.comp (xcoord_surj.comp e.surjective)
  identifies p r := by
    rw [coordinate_bijective.1.eq_iff, xcoord_fiber, ← hinv,
      e.injective.eq_iff,e.injective.eq_iff]
  ramification p := by
    rw [← e.injective.eq_iff,hinv,xcoord_ramification]
    exact exists_congr (fun b ↦ by rw [← coordinate_branch,coordinate_bijective.1.eq_iff])

end QuadraticProjection.Elliptic.CubicPoints
end
end

section
open OMA.S_mo_431327
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace QuadraticProjection

def CubicQuotient {E : CommGrp Space} (Q : Pencils.DoubleCover E) : Prop :=
  ∃ h : E.X = Elliptic.CubicBase.C ℂ, ∀ p,
    Q.q p = Pencils.coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h)))

theorem exists_fourfold :
    ∃ E : CommGrp Space, IsAbelianVariety E ∧ GeometricallyIntegral E.X.hom ∧
      HasHalves E ∧ IsAbelianVariety (fourthPower E) ∧
      ∃ Q : Pencils.DoubleCover E, CubicQuotient Q := by
  obtain ⟨E,h,hE,hh,e,hinv,hc⟩ := Elliptic.exists_cubic
  have hg : GeometricallyIntegral E.X.hom := by
    rw [h]
    exact Elliptic.CubicGeometry.geometricallyIntegral
  refine ⟨E,hE,hg,hh,fourthPower_abelian hE hg,
    Elliptic.CubicPoints.doubleCover E e hinv,h,?_⟩
  intro p
  rw [← hc p,Equiv.symm_apply_apply]
  rfl

end QuadraticProjection
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Elliptic.Projective

abbrev R := Polynomial ℂ
abbrev L := LaurentPolynomial ℂ
abbrev U (_ : ChartIndex.{0}) := Spec (CommRingCat.of R)
abbrev V := Spec (CommRingCat.of L)
abbrev inc := Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := ℂ)))
abbrev rev := (LaurentPolynomial.invert (R := ℂ)).toRingEquiv.toCommRingCatIso

def overlap : ∀ i, V ⟶ U i
  | ⟨false⟩ => inc
  | ⟨true⟩ => Spec.map rev.hom ≫ inc

instance overlap_open (i) : IsOpenImmersion (overlap i) := by
  have : IsOpenImmersion inc := IsOpenImmersion.of_isLocalization (S := L) (Polynomial.X : R)
  obtain ⟨_ | _⟩ := i
  · exact this
  · exact IsOpenImmersion.comp (Spec.map rev.hom) inc

abbrev baseHom (i : ChartIndex.{0}) : U i ⟶ Base :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* R))

theorem base_agree : overlap leftChart ≫ baseHom leftChart =
    overlap rightChart ≫ baseHom rightChart := by
  change inc ≫ baseHom leftChart = (Spec.map rev.hom ≫ inc) ≫ baseHom rightChart
  unfold inc baseHom
  rw [Category.assoc,← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change Polynomial.toLaurent (Polynomial.C c) =
    LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c))
  simp

def line : Space := Over.mk (twoDesc overlap baseHom base_agree)
abbrev incl (i : ChartIndex.{0}) : U i ⟶ line.left := twoι overlap i

instance incl_open (i) : IsOpenImmersion (incl i) :=
  (twoGlue overlap).ι_isOpenImmersion i

theorem charts (x : line.left) :
    x ∈ Set.range (incl leftChart) ∨ x ∈ Set.range (incl rightChart) :=
  twoGlued_cover overlap x

abbrev curve := quarticCurve false (1 : ℂ) one_ne_zero
abbrev edge := quarticInclusion false (1 : ℂ) one_ne_zero
abbrev patch := quarticPatch false (1 : ℂ)
abbrev coordHom (s : ℂ) := Polynomial.aeval (R := ℂ) (quarticVar false (1 : ℂ) s 0)
abbrev chart (i : ChartIndex.{0}) : patch i ⟶ U i :=
  Spec.map (CommRingCat.ofHom (coordHom (quarticSign i)).toRingHom)

abbrev B := quarticAway false (1 : ℂ) 1
def unitZ : Bˣ :=
  ⟨awayVar false (1 : ℂ) 1 0,awayInv false (1 : ℂ) 1,
    away_mul_inv false 1 1,by rw [mul_comm,away_mul_inv]⟩

abbrev ev := LaurentPolynomial.eval₂ (algebraMap ℂ B) unitZ
abbrev onOverlap := Spec.map (CommRingCat.ofHom ev)

theorem left_sq : edge leftChart ≫ chart leftChart = onOverlap ≫ overlap leftChart := by
  change Spec.map (CommRingCat.ofHom (awayMap false (1 : ℂ) 1)) ≫
    Spec.map (CommRingCat.ofHom (coordHom 1).toRingHom) = onOverlap ≫ inc
  unfold onOverlap inc
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change awayMap false (1:ℂ) 1 (coordHom 1 (Polynomial.C c)) =
      ev (Polynomial.toLaurent (Polynomial.C c))
    rw [Polynomial.toLaurent_C,LaurentPolynomial.eval₂_C,Polynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply]
  · change awayMap false (1:ℂ) 1 (coordHom 1 Polynomial.X) =
      ev (Polynomial.toLaurent Polynomial.X)
    rw [Polynomial.aeval_X,Polynomial.toLaurent_X,LaurentPolynomial.eval₂_T,zpow_one]
    rfl

theorem right_sq : edge rightChart ≫ chart rightChart = onOverlap ≫ overlap rightChart := by
  let e := quarticAwayEquiv false (1:ℂ) one_ne_zero 1 (-1) rfl
  change (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (awayMap false (1 : ℂ) (-1)))) ≫
    Spec.map (CommRingCat.ofHom (coordHom (-1)).toRingHom) =
      onOverlap ≫ Spec.map rev.hom ≫ inc
  unfold onOverlap inc
  rw [Category.assoc,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change e (awayMap false (1:ℂ) (-1) (coordHom (-1) (Polynomial.C c))) =
      ev (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c)))
    rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C,LaurentPolynomial.eval₂_C,
      Polynomial.aeval_C,← IsScalarTower.algebraMap_apply,AlgEquiv.commutes]
  · change e (awayMap false (1:ℂ) (-1) (coordHom (-1) Polynomial.X)) =
      ev (LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X))
    rw [Polynomial.aeval_X,Polynomial.toLaurent_X,LaurentPolynomial.invert_T,
      LaurentPolynomial.eval₂_T,zpow_neg,zpow_one]
    change quarticBack false (1:ℂ) one_ne_zero 1 (-1) rfl (awayVar false 1 (-1) 0) =
      awayInv false 1 1
    rw [quarticBack_zero,map_one,one_mul]

abbrev localMap (i : ChartIndex.{0}) := chart i ≫ incl i

theorem map_agree : edge leftChart ≫ localMap leftChart =
    edge rightChart ≫ localMap rightChart := by
  unfold localMap
  rw [← Category.assoc,← Category.assoc,left_sq,right_sq,Category.assoc,Category.assoc]
  exact congrArg (fun f ↦ onOverlap ≫ f) (twoCondition overlap)

theorem chart_base (i : ChartIndex.{0}) :
    chart i ≫ baseHom i = quarticStruct false (1:ℂ) i := by
  unfold chart baseHom quarticStruct
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact Polynomial.aeval_C _ _

theorem local_base (i : ChartIndex.{0}) :
    localMap i ≫ line.hom = quarticStruct false (1:ℂ) i := by
  have hi : incl i ≫ line.hom = baseHom i := twoι_desc overlap baseHom base_agree i
  exact (Category.assoc (chart i) (incl i) line.hom).trans
    ((congrArg (fun g ↦ chart i ≫ g) hi).trans (chart_base i))

theorem xMap_over : twoDesc edge localMap map_agree ≫ line.hom = curve.hom := by
  apply two_hom_ext edge
  intro i
  exact (Category.assoc (twoι edge i) (twoDesc edge localMap map_agree) line.hom).symm.trans
    ((congrArg (fun g ↦ g ≫ line.hom) (twoι_desc edge localMap map_agree i)).trans
      ((local_base i).trans (quarticι_fac false (1:ℂ) one_ne_zero i).symm))

def xMap : curve ⟶ line := Over.homMk (twoDesc edge localMap map_agree) xMap_over

theorem xMap_chart (i) :
    quarticι false (1:ℂ) one_ne_zero i ≫ xMap.left = chart i ≫ incl i :=
  twoι_desc edge localMap map_agree i

end QuadraticProjection.Elliptic.Projective
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Elliptic.Projective

abbrev value (i : ChartIndex.{0}) (x : ℂ) : Base ⟶ line.left :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) x).toRingHom) ≫ incl i

def parameter : Option ℂ → (Base ⟶ line.left)
  | none => value rightChart 0
  | some x => value leftChart x

theorem xMap_value (i : ChartIndex.{0})
    (g : quarticChart false (1:ℂ) (quarticSign i) →ₐ[ℂ] ℂ)
    (x : ℂ) (h : g (quarticVar false (1:ℂ) (quarticSign i) 0) = x) :
    (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ quarticι false (1:ℂ) one_ne_zero i) ≫
      xMap.left = value i x := by
  have he : g.comp (coordHom (quarticSign i)) = Polynomial.aeval x := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X,Polynomial.aeval_X]
    exact h
  rw [Category.assoc,xMap_chart,← Category.assoc]
  unfold chart value
  rw [← Spec.map_comp]
  have H : CommRingCat.ofHom (coordHom (quarticSign i)).toRingHom ≫
      CommRingCat.ofHom g.toRingHom = CommRingCat.ofHom (Polynomial.aeval (R := ℂ) x).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact DFunLike.congr_fun he c
  rw [H]

end QuadraticProjection.Elliptic.Projective
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection
open Elliptic Elliptic.CubicPoints Elliptic.Projective

theorem Elliptic.Projective.xMap_formula (p : (W ℂ).Point) :
    (pointEquiv p).left ≫ xMap.left = parameter (xcoord p) := by
  cases p with
  | zero =>
    exact xMap_value rightChart infinity 0 (affineCoord_x (-1:ℂ) 0 0 (by ring))
  | some x y h =>
    have hp : y^2 = 1 * (x^3-x) := by rw [one_mul,equation_of h]
    exact xMap_value leftChart (affineCoord 1 x y hp) x (affineCoord_x 1 x y hp)

def lineValue (u : Pencils.Line) : Base ⟶ line.left :=
  parameter ((Equiv.ofBijective _ Pencils.coordinate_bijective).symm u)

theorem CubicQuotient.schemeMap {E : CommGrp Space} {Q : Pencils.DoubleCover E}
    (H : CubicQuotient Q) :
    ∃ q : E.X ⟶ line, ∀ p : Point ⟶ E.X, (p ≫ q).left = lineValue (Q.q p) := by
  obtain ⟨h,hq⟩ := H
  refine ⟨eqToHom h ≫ xMap,?_⟩
  intro p
  rw [← Category.assoc,hq]
  let t := (pointEquiv (F := ℂ)).symm (p ≫ eqToHom h)
  have hp : p ≫ eqToHom h = pointEquiv t := ((pointEquiv (F := ℂ)).apply_symm_apply _).symm
  change (p ≫ eqToHom h).left ≫ xMap.left =
    parameter ((Equiv.ofBijective _ Pencils.coordinate_bijective).symm
      ((Equiv.ofBijective _ Pencils.coordinate_bijective) (xcoord t)))
  rw [hp,Equiv.symm_apply_apply,xMap_formula]

end QuadraticProjection
end
end

section
section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.CubicProper Elliptic.CubicPoints Elliptic.Projective

section
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem cubic_sign (r : Bool) (x y : A) (hxy : cubicEq r x y = 0) :
    algebraMap ℂ A (curveScale false (1:ℂ)) * y ^ 2 =
      algebraMap ℂ A (chartSign r) * curveRhs false (algebraMap ℂ A 1) x := by
  rw [cubicEq, sub_eq_zero] at hxy
  simpa [curveScale, curveRhs] using hxy

/-- the algebra map from the chart of the cubic given by a solution -/
def curveHom (r : Bool) (x y : A) (hxy : cubicEq r x y = 0) :
    CubicProper.chart (F := ℂ) ⟨r⟩ →ₐ[ℂ] A :=
  quarticHom false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) x y (cubic_sign r x y hxy)

theorem curveHom_x (r : Bool) (x y : A) (hxy : cubicEq r x y = 0) :
    curveHom r x y hxy (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 0) = x :=
  quarticHom_var_zero _ _ _ _ _ _

theorem curveHom_y (r : Bool) (x y : A) (hxy : cubicEq r x y = 0) :
    curveHom r x y hxy (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 1) = y :=
  quarticHom_var_one _ _ _ _ _ _

theorem map_cubic (f : A →ₐ[ℂ] B) {r : Bool} {x y : A} (hxy : cubicEq r x y = 0) :
    cubicEq r (f x) (f y) = 0 := by
  rw [← map_cubicEq, hxy, map_zero]

theorem curveHom_comp (f : A →ₐ[ℂ] B) (r : Bool) (x y : A) (hxy : cubicEq r x y = 0) :
    f.comp (curveHom r x y hxy) = curveHom r (f x) (f y) (map_cubic f hxy) := by
  apply quarticHom_ext false (1:ℂ)
  · rw [AlgHom.comp_apply, curveHom_x, curveHom_x]
  · rw [AlgHom.comp_apply, curveHom_y, curveHom_y]

theorem curveHom_eq (r : Bool) (g : CubicProper.chart (F := ℂ) ⟨r⟩ →ₐ[ℂ] A) :
    ∃ hxy, curveHom r (g (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 0))
      (g (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 1)) hxy = g := by
  have he := CubicProper.equation (F := ℂ) (chartSign r) g
  have hxy : cubicEq r (g (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 0))
      (g (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 1)) = 0 := by
    rw [cubicEq, sub_eq_zero]
    exact he
  refine ⟨hxy, ?_⟩
  apply quarticHom_ext false (1:ℂ)
  · exact curveHom_x _ _ _ _
  · exact curveHom_y _ _ _ _

/-- the point of the cubic with coordinates `x`, `y` on chart `r` -/
def curvePart {X : Space} (h : X = CubicBase.C ℂ) (r : Bool) (x y : A)
    (hxy : cubicEq r x y = 0) : aff A ⟶ X :=
  Over.homMk (fromChart (F := ℂ) ⟨r⟩ (curveHom r x y hxy)) (fromChart_over _ _) ≫ eqToHom h.symm

/-- the point of the line with native coordinate `t` on chart `r` -/
def linePart (r : Bool) (t : A) : aff A ⟶ line :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) t).toRingHom) ≫ incl ⟨r⟩) (by
    have hi : incl ⟨r⟩ ≫ line.hom = baseHom ⟨r⟩ := twoι_desc overlap baseHom base_agree ⟨r⟩
    rw [Category.assoc, hi, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact Polynomial.aeval_C _ _)

theorem curvePart_comp {X : Space} (h : X = CubicBase.C ℂ) (f : A →ₐ[ℂ] B) (r : Bool) (x y : A)
    (hxy : cubicEq r x y = 0) :
    affMap f ≫ curvePart h r x y hxy = curvePart h r (f x) (f y) (map_cubic f hxy) := by
  subst h
  simp only [curvePart, eqToHom_refl, Category.comp_id]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ fromChart (F := ℂ) ⟨r⟩ (curveHom r x y hxy) =
    fromChart (F := ℂ) ⟨r⟩ (curveHom r (f x) (f y) (map_cubic f hxy))
  rw [fromChart_comp, curveHom_comp]

theorem linePart_comp (f : A →ₐ[ℂ] B) (r : Bool) (t : A) :
    affMap f ≫ linePart r t = linePart r (f t) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) t).toRingHom) ≫ incl ⟨r⟩ =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) (f t)).toRingHom) ≫ incl ⟨r⟩
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change f (Polynomial.aeval t (Polynomial.C c)) = Polynomial.aeval (f t) (Polynomial.C c)
    rw [Polynomial.aeval_C, Polynomial.aeval_C, AlgHom.commutes]
  · change f (Polynomial.aeval t Polynomial.X) = Polynomial.aeval (f t) Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]

theorem curvePart_injective {X : Space} (h : X = CubicBase.C ℂ) {r : Bool} {x y x' y' : A}
    {hxy : cubicEq r x y = 0} {hxy' : cubicEq r x' y' = 0}
    (he : curvePart h r x y hxy = curvePart h r x' y' hxy') : x = x' ∧ y = y' := by
  subst h
  simp only [curvePart, eqToHom_refl, Category.comp_id] at he
  have h1 := fromChart_injective (F := ℂ) _ (congrArg CommaMorphism.left he)
  constructor
  · simpa only [curveHom_x] using DFunLike.congr_fun h1 (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 0)
  · simpa only [curveHom_y] using DFunLike.congr_fun h1 (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨r⟩) 1)

/-- a point of the cubic in some chart over a local ring -/
theorem curve_exists {X : Space} (h : X = CubicBase.C ℂ) [IsLocalRing A] (c : aff A ⟶ X) :
    ∃ r x y hxy, c = curvePart h r x y hxy := by
  subst h
  obtain ⟨⟨r⟩, g, hg⟩ := fromChart_exists (F := ℂ) (A := A) c.left (Over.w c)
  obtain ⟨hxy, hh⟩ := curveHom_eq r g
  refine ⟨r, _, _, hxy, ?_⟩
  simp only [curvePart, eqToHom_refl, Category.comp_id]
  apply Over.OverMorphism.ext
  change c.left = fromChart (F := ℂ) ⟨r⟩ (curveHom r _ _ hxy)
  rw [hh, hg]

/-- a point of the line in some chart over a local ring -/
theorem line_exists [IsLocalRing A] (l : aff A ⟶ line) : ∃ r t, l = linePart r t := by
  let a := l.left (IsLocalRing.closedPoint A)
  obtain ⟨⟨r⟩, q, hq⟩ : ∃ i, a ∈ Set.range (incl i) :=
    (charts a).elim (fun h ↦ ⟨_, h⟩) (fun h ↦ ⟨_, h⟩)
  have hr : Set.range l.left ⊆ Set.range (incl ⟨r⟩) := by
    rintro _ ⟨b, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint b).map l.left.continuous).mem_open
      (incl ⟨r⟩).opensRange.isOpen ⟨q, hq⟩
  let p' := IsOpenImmersion.lift (incl ⟨r⟩) l.left hr
  have hp' : p' ≫ incl ⟨r⟩ = l.left := IsOpenImmersion.lift_fac _ _ _
  let e := Spec.preimage p'
  have he : Spec.map e = p' := Spec.map_preimage p'
  have hb : CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ) ≫ e =
      CommRingCat.ofHom (algebraMap ℂ A) := by
    apply Spec.map_injective
    have hi : incl ⟨r⟩ ≫ line.hom = baseHom ⟨r⟩ := twoι_desc overlap baseHom base_agree ⟨r⟩
    rw [Spec.map_comp, he]
    change p' ≫ baseHom ⟨r⟩ = _
    rw [← hi, ← Category.assoc, hp']
    exact Over.w l
  refine ⟨r, e.hom Polynomial.X, ?_⟩
  apply Over.OverMorphism.ext
  change l.left = Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) (e.hom Polynomial.X)).toRingHom) ≫
    incl ⟨r⟩
  rw [← hp', ← he]
  congr 2
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change e.hom (Polynomial.C c) = Polynomial.aeval (e.hom Polynomial.X) (Polynomial.C c)
    rw [Polynomial.aeval_C]
    exact congrArg (fun g : CommRingCat.of ℂ ⟶ CommRingCat.of A ↦ g.hom c) hb
  · change e.hom Polynomial.X = Polynomial.aeval (e.hom Polynomial.X) Polynomial.X
    rw [Polynomial.aeval_X]

end

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ)
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- the chart of the fourth power -/
def powerAt (σ : Fin 4 → Bool) (w : Fin 4 × Bool → A)
    (hw : ∀ i, cubicEq (σ i) (w (i,false)) (w (i,true)) = 0) : aff A ⟶ (fourthPower E).X :=
  pack E (fun i ↦ curvePart h (σ i) (w (i,false)) (w (i,true)) (hw i))

/-- the chart of the ambient space -/
def chartAt (τ : Bool) (σ : Fin 4 → Bool) (w : Var → A)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    aff A ⟶ ambient E line :=
  lift (powerAt h σ (fun j ↦ w (some j)) hw) (linePart τ (w none))

theorem map_hw (f : A →ₐ[ℂ] B) {σ : Fin 4 → Bool} {w : Var → A}
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    ∀ i, cubicEq (σ i) ((f ∘ w) (some (i,false))) ((f ∘ w) (some (i,true))) = 0 :=
  fun i ↦ map_cubic f (hw i)

theorem chartAt_fst (τ : Bool) (σ : Fin 4 → Bool) (w : Var → A)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) (i : Fin 4) :
    chartAt h τ σ w hw ≫ fst _ _ ≫ coord E i =
      curvePart h (σ i) (w (some (i,false))) (w (some (i,true))) (hw i) := by
  rw [chartAt, lift_fst_assoc, powerAt, pack_coord]

theorem chartAt_snd (τ : Bool) (σ : Fin 4 → Bool) (w : Var → A)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    chartAt h τ σ w hw ≫ snd _ _ = linePart τ (w none) := by
  rw [chartAt, lift_snd]

theorem chartAt_ext {T : Space} (f g : T ⟶ ambient E line)
    (h1 : ∀ i, f ≫ fst _ _ ≫ coord E i = g ≫ fst _ _ ≫ coord E i)
    (h2 : f ≫ snd _ _ = g ≫ snd _ _) : f = g := by
  apply CartesianMonoidalCategory.hom_ext
  · apply pack_ext E
    intro i
    simp only [Category.assoc]
    exact h1 i
  · exact h2

theorem chartAt_comp (f : A →ₐ[ℂ] B) (τ : Bool) (σ : Fin 4 → Bool) (w : Var → A)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    affMap f ≫ chartAt h τ σ w hw = chartAt h τ σ (f ∘ w) (map_hw f hw) := by
  apply chartAt_ext
  · intro i
    rw [Category.assoc, chartAt_fst, chartAt_fst, curvePart_comp]
    rfl
  · rw [Category.assoc, chartAt_snd, chartAt_snd, linePart_comp]
    rfl

/-- the obvious isomorphism from the point to the affine line over `ℂ` -/
abbrev pt : Point ⟶ aff ℂ := affPoint (AlgHom.id ℂ ℂ)

theorem affPoint_eq (f : A →ₐ[ℂ] ℂ) : affPoint f = pt ≫ affMap f := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom f.toRingHom) =
    Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

theorem affPoint_chartAt (f : A →ₐ[ℂ] ℂ) (τ : Bool) (σ : Fin 4 → Bool) (w : Var → A)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    affPoint f ≫ chartAt h τ σ w hw = pt ≫ chartAt h τ σ (f ∘ w) (map_hw f hw) := by
  rw [affPoint_eq, Category.assoc, chartAt_comp]

/-- the inverse of `pt` -/
def ptInv : aff ℂ ⟶ Point := Over.homMk (aff ℂ).hom (Category.comp_id _)

theorem pt_ptInv : pt ≫ ptInv = 𝟙 Point := by
  apply Over.OverMorphism.ext
  change pt.left ≫ (aff ℂ).hom = 𝟙 _
  exact Over.w pt

/-- every map from a local ring to the ambient space lies in a chart -/
theorem chart_exists [IsLocalRing A] (c : aff A ⟶ ambient E line) :
    ∃ τ σ w hw, c = chartAt h τ σ w hw := by
  have hc := fun i ↦ curve_exists h (c ≫ fst _ _ ≫ coord E i)
  choose σ x y hxy hc using hc
  obtain ⟨τ, t, ht⟩ := line_exists (c ≫ snd _ _)
  let w : Var → A := fun v ↦ v.elim t (fun j ↦ if j.2 then y j.1 else x j.1)
  have hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0 := hxy
  refine ⟨τ, σ, w, hw, ?_⟩
  apply chartAt_ext
  · intro i
    rw [chartAt_fst, hc i]
    rfl
  · rw [chartAt_snd, ht]
    rfl

end QuadraticProjection.Pencils
end
end
section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.CubicProper Elliptic.Projective

/-- the value in `Line` of the native coordinate on chart `r` -/
def chartLine : Bool → ℂ → Line
  | false, x => some x
  | true, x => if x = 0 then none else some x⁻¹

theorem coordinate_chart (r : Bool) (x : ℂ) :
    coordinate (chartLine r x) = ratio (qNum r x) (qDen r x) := by
  cases r
  · by_cases hx : x + 2 = 0
    · simp [chartLine, coordinate, shift, invert, ratio, qNum, qDen, hx]
    · simp only [chartLine, coordinate, shift, invert, ratio, qNum, qDen, hx, Option.map_some,
        if_false, Bool.false_eq_true]
      congr 1
      field_simp
      ring
  · by_cases h0 : x = 0
    · simp [chartLine, coordinate, shift, invert, ratio, qNum, qDen, h0]
    · by_cases hx : 1 + 2 * x = 0
      · have h1 : x⁻¹ + 2 = 0 := by
          field_simp
          linear_combination hx
        simp [chartLine, coordinate, shift, invert, ratio, qNum, qDen, h0, hx, h1]
      · have h1 : x⁻¹ + 2 ≠ 0 := by
          intro h1
          apply hx
          field_simp at h1
          linear_combination h1
        have hx' : 1 + x * 2 ≠ 0 := fun h ↦ hx (by linear_combination h)
        simp only [chartLine, coordinate, shift, invert, ratio, qNum, qDen, h0, hx, h1,
          Option.map_some, if_false, if_true]
        congr 1
        field_simp
        ring

theorem pt_left {Y : Space} (g : aff ℂ ⟶ Y) : @Eq (Base ⟶ Y.left) (pt ≫ g).left g.left := by
  have h1 : @Eq (Base ⟶ Base) pt.left (𝟙 Base) :=
    (congrArg Spec.map CommRingCat.ofHom_id).trans (Spec.map_id _)
  exact (congrArg (fun k : Base ⟶ Base ↦
    @CategoryStruct.comp Scheme _ Base Base Y.left k g.left) h1).trans (Category.id_comp _)

theorem curve_value (r : Bool) (x y : ℂ) (hxy : cubicEq r x y = 0) :
    ∃ q : (CubicPoints.W ℂ).Point, CubicPoints.toScheme q = fromChart (F := ℂ) ⟨r⟩ (curveHom r x y hxy) ∧
      CubicPoints.xcoord q = chartLine r x := by
  cases r
  · have h1 : y ^ 2 = x ^ 3 - x := by simpa [cubicEq, chartSign, sub_eq_zero] using hxy
    exact ⟨.some x y (CubicPoints.nonsingular x y h1), rfl, rfl⟩
  · by_cases h0 : x = 0
    · refine ⟨0, (CubicPoints.rightChart_eq_zero _ ((curveHom_x true x y hxy).trans h0)).symm, ?_⟩
      simp [chartLine, h0, CubicPoints.xcoord]
    · have hu : IsUnit (curveHom true x y hxy (quarticVar false (1:ℂ) (quarticSign (F := ℂ) ⟨true⟩) 0)) := by
        rw [curveHom_x]
        exact isUnit_iff_ne_zero.mpr h0
      have hg := invertChart_same (F := ℂ) rightChart (curveHom true x y hxy) hu
      refine ⟨_, (CubicPoints.leftChart_eq _).symm.trans hg, ?_⟩
      have H := invertChart_x (F := ℂ) (L := ℂ) _ _ (sign_opposite (F := ℂ) rightChart)
        (curveHom true x y hxy) hu
      rw [curveHom_x] at H
      simp only [chartLine, h0, if_false]
      exact congrArg some H

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

include hq in
theorem curve_q (r : Bool) (x y : ℂ) (hxy : cubicEq r x y = 0) :
    Q.q (pt ≫ curvePart h r x y hxy) = ratio (qNum r x) (qDen r x) := by
  rw [hq]
  obtain ⟨q, h1, h2⟩ := curve_value r x y hxy
  have he : pt ≫ curvePart h r x y hxy ≫ eqToHom h = Elliptic.CubicPoints.pointEquiv q := by
    rw [curvePart, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    apply Over.OverMorphism.ext
    rw [pt_left]
    exact h1.symm
  rw [Category.assoc, he, Equiv.symm_apply_apply, h2, coordinate_chart]

theorem value_glue (t : ℂ) (h0 : t ≠ 0) : value rightChart t = value leftChart t⁻¹ := by
  let u : ℂˣ := Units.mk0 t⁻¹ (inv_ne_zero h0)
  let φ : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) u
  have h1 : Spec.map (CommRingCat.ofHom φ) ≫ overlap leftChart =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) t⁻¹).toRingHom) := by
    change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom Polynomial.toLaurent) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change φ (Polynomial.toLaurent (Polynomial.C c)) = Polynomial.aeval t⁻¹ (Polynomial.C c)
      rw [Polynomial.toLaurent_C, LaurentPolynomial.eval₂_C, Polynomial.aeval_C]
      rfl
    · change φ (Polynomial.toLaurent Polynomial.X) = Polynomial.aeval t⁻¹ Polynomial.X
      rw [Polynomial.toLaurent_X, LaurentPolynomial.eval₂_T, Polynomial.aeval_X, zpow_one]
      try rfl
  have h2 : Spec.map (CommRingCat.ofHom φ) ≫ overlap rightChart =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) t).toRingHom) := by
    change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map rev.hom ≫
      Spec.map (CommRingCat.ofHom Polynomial.toLaurent) = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change φ (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c))) =
        Polynomial.aeval t (Polynomial.C c)
      rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C, LaurentPolynomial.eval₂_C,
        Polynomial.aeval_C]
      rfl
    · change φ (LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X)) =
        Polynomial.aeval t Polynomial.X
      rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T, LaurentPolynomial.eval₂_T,
        Polynomial.aeval_X, zpow_neg, zpow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
      try rfl
  change Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) t).toRingHom) ≫ incl rightChart =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) t⁻¹).toRingHom) ≫ incl leftChart
  rw [← h1, ← h2, Category.assoc, Category.assoc]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom φ) ≫ f) (twoCondition overlap).symm

theorem line_value (r : Bool) (t : ℂ) :
    (pt ≫ linePart r t).left = lineValue (ratio (qNum r t) (qDen r t)) := by
  rw [← coordinate_chart, pt_left]
  change value ⟨r⟩ t = parameter ((Equiv.ofBijective _ coordinate_bijective).symm
    ((Equiv.ofBijective _ coordinate_bijective) (chartLine r t)))
  rw [Equiv.symm_apply_apply]
  cases r
  · rfl
  · by_cases h0 : t = 0
    · subst h0
      rw [show chartLine true 0 = none from if_pos rfl]
      rfl
    · rw [value_glue t h0]
      simp only [chartLine, h0, if_false]
      rfl

include hq in
theorem chart_q (τ : Bool) (σ : Fin 4 → Bool) (w : Var → ℂ)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) (i : Fin 4) :
    Q.q (components (fst (fourthPower E).X line) (pt ≫ chartAt h τ σ w hw) i) =
      ratio (qNum (σ i) (w (some (i,false)))) (qDen (σ i) (w (some (i,false)))) := by
  change Q.q ((pt ≫ chartAt h τ σ w hw) ≫ fst _ _ ≫ coord E i) = _
  rw [Category.assoc, chartAt_fst]
  exact curve_q h Q hq _ _ _ _

theorem chart_line (τ : Bool) (σ : Fin 4 → Bool) (w : Var → ℂ)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    ((pt ≫ chartAt h τ σ w hw) ≫ snd _ _).left = lineValue (ratio (qNum τ (w none)) (qDen τ (w none))) := by
  rw [Category.assoc, chartAt_snd]
  exact line_value τ (w none)

end QuadraticProjection.Pencils
end
end
end

section
section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.CubicProper Elliptic.CubicPoints Elliptic.Projective
open scoped TensorProduct

/-- the product of two affine open charts is an affine open chart, on the tensor product -/
theorem pair_chart {X Y : Space} {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : aff A ⟶ X) (g : aff B ⟶ Y) (hf : IsOpenImmersion f.left) (hg : IsOpenImmersion g.left) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (u : A →ₐ[ℂ] T) (v : B →ₐ[ℂ] T),
      IsOpenImmersion (lift (affMap u ≫ f) (affMap v ≫ g)).left ∧
      ∀ (D : Type) [CommRing D] [Algebra ℂ D] (u' : A →ₐ[ℂ] D) (v' : B →ₐ[ℂ] D),
        ∃ φ : T →ₐ[ℂ] D, (∀ a, φ (u a) = u' a) ∧ ∀ b, φ (v b) = v' b := by
  refine ⟨A ⊗[ℂ] B, inferInstance, inferInstance, Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight, ?_, ?_⟩
  · let m := pullback.map (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) X.hom Y.hom f.left g.left (𝟙 Base)
      ((Category.comp_id _).trans (Over.w f).symm) ((Category.comp_id _).trans (Over.w g).symm)
    have hm : IsOpenImmersion m := Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
    have hi : IsOpenImmersion (pullbackSpecIso ℂ A B).inv := IsOpenImmersion.of_isIso _
    have he : (lift (affMap (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B) ≫ f)
        (affMap (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B) ≫ g)).left =
        (pullbackSpecIso ℂ A B).inv ≫ m := by
      apply pullback.hom_ext
      · refine (congrArg CommaMorphism.left (lift_fst
          (affMap (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B) ≫ f)
          (affMap (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B) ≫ g))).trans ?_
        have h1 : m ≫ pullback.fst X.hom Y.hom = pullback.fst _ _ ≫ f.left := pullback.lift_fst _ _ _
        rw [Category.assoc, h1, ← Category.assoc, pullbackSpecIso_inv_fst]
        rfl
      · refine (congrArg CommaMorphism.left (lift_snd
          (affMap (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B) ≫ f)
          (affMap (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B) ≫ g))).trans ?_
        have h1 : m ≫ pullback.snd X.hom Y.hom = pullback.snd _ _ ≫ g.left := pullback.lift_snd _ _ _
        rw [Category.assoc, h1, ← Category.assoc, pullbackSpecIso_inv_snd]
        rfl
    rw [he]
    exact IsOpenImmersion.comp _ _
  · intro D _ _ u' v'
    refine ⟨Algebra.TensorProduct.lift u' v' (fun _ _ ↦ Commute.all _ _), ?_, ?_⟩
    · intro a
      simp
    · intro b
      simp

/-- the universal solution on a chart of the cubic is an open chart -/
theorem curve_chart {X : Space} (h : X = CubicBase.C ℂ) (r : Bool) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (x y : T) (hxy : cubicEq r x y = 0),
      IsOpenImmersion (curvePart h r x y hxy).left ∧
      ∀ (D : Type) [CommRing D] [Algebra ℂ D] (x' y' : D), cubicEq r x' y' = 0 →
        ∃ φ : T →ₐ[ℂ] D, φ x = x' ∧ φ y = y' := by
  subst h
  obtain ⟨hxy, he⟩ := curveHom_eq r (AlgHom.id ℂ (CubicProper.chart (F := ℂ) ⟨r⟩))
  refine ⟨CubicProper.chart (F := ℂ) ⟨r⟩, inferInstance, inferInstance, _, _, hxy, ?_, ?_⟩
  · simp only [curvePart, eqToHom_refl, Category.comp_id]
    change IsOpenImmersion (fromChart (F := ℂ) ⟨r⟩ (curveHom r _ _ hxy))
    rw [he]
    have h1 : fromChart (F := ℂ) ⟨r⟩ (AlgHom.id ℂ (CubicProper.chart (F := ℂ) ⟨r⟩)) =
        quarticι false (1:ℂ) one_ne_zero ⟨r⟩ := by
      change Spec.map (𝟙 _) ≫ _ = _
      rw [Spec.map_id, Category.id_comp]
    rw [h1]
    exact quarticι_open false (1:ℂ) one_ne_zero ⟨r⟩
  · intro D _ _ x' y' h'
    exact ⟨curveHom r x' y' h', curveHom_x r x' y' h', curveHom_y r x' y' h'⟩

/-- the coordinate on a chart of the line is an open chart -/
theorem line_chart (r : Bool) : IsOpenImmersion (linePart r (Polynomial.X : Polynomial ℂ)).left := by
  have h1 : (linePart r (Polynomial.X : Polynomial ℂ)).left = incl ⟨r⟩ := by
    change Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (R := ℂ) (Polynomial.X : Polynomial ℂ)).toRingHom) ≫ incl ⟨r⟩ = _
    rw [Polynomial.aeval_X_left]
    change Spec.map (𝟙 _) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]
  rw [h1]
  exact incl_open ⟨r⟩

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ)

/-- there is a universal affine open chart of the ambient space -/
theorem universal_chart (τ : Bool) (σ : Fin 4 → Bool) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (w : Var → T)
      (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0),
      IsOpenImmersion (chartAt h τ σ w hw).left ∧
      ∀ (D : Type) [CommRing D] [Algebra ℂ D] (w' : Var → D),
        (∀ i, cubicEq (σ i) (w' (some (i,false))) (w' (some (i,true))) = 0) →
        ∃ φ : T →ₐ[ℂ] D, φ ∘ w = w' := by
  obtain ⟨T0, _, _, x0, y0, h0, o0, u0⟩ := curve_chart h (σ 0)
  obtain ⟨T1, _, _, x1, y1, h1, o1, u1⟩ := curve_chart h (σ 1)
  obtain ⟨T2, _, _, x2, y2, h2, o2, u2⟩ := curve_chart h (σ 2)
  obtain ⟨T3, _, _, x3, y3, h3, o3, u3⟩ := curve_chart h (σ 3)
  obtain ⟨S1, _, _, a1, b1, p1, q1⟩ := pair_chart _ _ o2 o3
  obtain ⟨S2, _, _, a2, b2, p2, q2⟩ := pair_chart _ _ o1 p1
  obtain ⟨S3, _, _, a3, b3, p3, q3⟩ := pair_chart _ _ o0 p2
  obtain ⟨S4, _, _, a4, b4, p4, q4⟩ := pair_chart _ _ p3 (line_chart τ)
  let x : Fin 4 → S4 := ![a4 (a3 x0), a4 (b3 (a2 x1)), a4 (b3 (b2 (a1 x2))), a4 (b3 (b2 (b1 x3)))]
  let y : Fin 4 → S4 := ![a4 (a3 y0), a4 (b3 (a2 y1)), a4 (b3 (b2 (a1 y2))), a4 (b3 (b2 (b1 y3)))]
  let w : Var → S4 := fun v ↦ v.elim (b4 Polynomial.X) (fun j ↦ if j.2 then y j.1 else x j.1)
  have hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0 := by
    intro i
    fin_cases i
    · exact map_cubic a4 (map_cubic a3 h0)
    · exact map_cubic a4 (map_cubic b3 (map_cubic a2 h1))
    · exact map_cubic a4 (map_cubic b3 (map_cubic b2 (map_cubic a1 h2)))
    · exact map_cubic a4 (map_cubic b3 (map_cubic b2 (map_cubic b1 h3)))
  refine ⟨S4, inferInstance, inferInstance, w, hw, ?_, ?_⟩
  · simp only [comp_lift, curvePart_comp, linePart_comp] at p4
    exact p4
  · intro D _ _ w' hw'
    obtain ⟨c0, c0x, c0y⟩ := u0 D _ _ (hw' 0)
    obtain ⟨c1, c1x, c1y⟩ := u1 D _ _ (hw' 1)
    obtain ⟨c2, c2x, c2y⟩ := u2 D _ _ (hw' 2)
    obtain ⟨c3, c3x, c3y⟩ := u3 D _ _ (hw' 3)
    obtain ⟨d1, d1a, d1b⟩ := q1 D c2 c3
    obtain ⟨d2, d2a, d2b⟩ := q2 D c1 d1
    obtain ⟨d3, d3a, d3b⟩ := q3 D c0 d2
    obtain ⟨d4, d4a, d4b⟩ := q4 D d3 (Polynomial.aeval (w' none))
    refine ⟨d4, ?_⟩
    funext v
    rcases v with _ | ⟨i, _ | _⟩
    · exact (d4b _).trans (Polynomial.aeval_X _)
    · fin_cases i
      · change d4 (a4 (a3 x0)) = _
        rw [d4a, d3a, c0x]
        rfl
      · change d4 (a4 (b3 (a2 x1))) = _
        rw [d4a, d3b, d2a, c1x]
        rfl
      · change d4 (a4 (b3 (b2 (a1 x2)))) = _
        rw [d4a, d3b, d2b, d1a, c2x]
        rfl
      · change d4 (a4 (b3 (b2 (b1 x3)))) = _
        rw [d4a, d3b, d2b, d1b, c3x]
        rfl
    · fin_cases i
      · change d4 (a4 (a3 y0)) = _
        rw [d4a, d3a, c0y]
        rfl
      · change d4 (a4 (b3 (a2 y1))) = _
        rw [d4a, d3b, d2a, c1y]
        rfl
      · change d4 (a4 (b3 (b2 (a1 y2)))) = _
        rw [d4a, d3b, d2b, d1a, c2y]
        rfl
      · change d4 (a4 (b3 (b2 (b1 y3)))) = _
        rw [d4a, d3b, d2b, d1b, c3y]
        rfl

/-- the coordinates in the ring of the ambient chart -/
abbrev ambientVar (σ : Fin 4 → Bool) : Var → AmbientRing σ :=
  fun v ↦ Ideal.Quotient.mk _ (MvPolynomial.X v)

theorem ambientVar_eq (σ : Fin 4 → Bool) (i : Fin 4) :
    cubicEq (σ i) (ambientVar σ (some (i,false))) (ambientVar σ (some (i,true))) = 0 := by
  refine (map_cubicEq (Ideal.Quotient.mkₐ ℂ _) (σ i) (MvPolynomial.X (some (i,false)))
    (MvPolynomial.X (some (i,true)))).symm.trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem ambient_lift {A : Type} [CommRing A] [Algebra ℂ A] (σ : Fin 4 → Bool) (w : Var → A)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    ∃ φ : AmbientRing σ →ₐ[ℂ] A, φ ∘ ambientVar σ = w := by
  have hk : Ideal.span (Set.range (fun i : Fin 4 ↦
      cubicEq (σ i) (MvPolynomial.X (R := ℂ) (some (i,false) : Var)) (MvPolynomial.X (some (i,true))))) ≤
      RingHom.ker (MvPolynomial.aeval (R := ℂ) w) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.aeval (R := ℂ) w (cubicEq _ _ _) = 0
    rw [map_cubicEq, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hw i
  refine ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (R := ℂ) w) (fun a ha ↦ hk ha), ?_⟩
  funext v
  exact MvPolynomial.aeval_X w v

theorem ambient_hom_ext {A : Type} [CommRing A] [Algebra ℂ A] {σ : Fin 4 → Bool}
    {f g : AmbientRing σ →ₐ[ℂ] A} (he : ∀ v, f (ambientVar σ v) = g (ambientVar σ v)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext he)

theorem chartAt_lift {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (τ : Bool) (σ : Fin 4 → Bool) {w : Var → A} {w' : Var → B}
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0)
    (hw' : ∀ i, cubicEq (σ i) (w' (some (i,false))) (w' (some (i,true))) = 0)
    (φ : A →ₐ[ℂ] B) (he : φ ∘ w = w') :
    affMap φ ≫ chartAt h τ σ w hw = chartAt h τ σ w' hw' := by
  subst he
  exact chartAt_comp h φ τ σ w hw

/-- the ambient chart is an open immersion -/
theorem ambientChart_open (τ : Bool) (σ : Fin 4 → Bool) :
    IsOpenImmersion (chartAt h τ σ (ambientVar σ) (ambientVar_eq σ)).left := by
  obtain ⟨T, _, _, w, hw, ho, hu⟩ := universal_chart h τ σ
  obtain ⟨φ, hφ⟩ := hu (AmbientRing σ) (ambientVar σ) (ambientVar_eq σ)
  obtain ⟨ψ, hψ⟩ := ambient_lift σ w hw
  have e1 := chartAt_lift h τ σ hw (ambientVar_eq σ) φ hφ
  have e2 := chartAt_lift h τ σ (ambientVar_eq σ) hw ψ hψ
  have hid : φ.comp ψ = AlgHom.id ℂ _ := by
    apply ambient_hom_ext
    intro v
    change φ ((ψ ∘ ambientVar σ) v) = ambientVar σ v
    rw [hψ]
    exact congrFun hφ v
  have i1 : (affMap φ).left ≫ (affMap ψ).left = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) = 𝟙 _
    have hc : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom φ.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext (fun a ↦ DFunLike.congr_fun hid a))
    rw [← Spec.map_comp, hc, Spec.map_id]
  have i2 : (affMap ψ).left ≫ (affMap φ).left = 𝟙 _ := by
    have : Mono (chartAt h τ σ w hw).left := inferInstance
    apply (cancel_mono (chartAt h τ σ w hw).left).mp
    have e3 : affMap ψ ≫ affMap φ ≫ chartAt h τ σ w hw = chartAt h τ σ w hw := by rw [e1, e2]
    rw [Category.id_comp, Category.assoc]
    exact congrArg CommaMorphism.left e3
  have hiso : IsIso (affMap φ).left := ⟨(affMap ψ).left, i1, i2⟩
  rw [← e1]
  change IsOpenImmersion ((affMap φ).left ≫ (chartAt h τ σ w hw).left)
  have ha : IsOpenImmersion (affMap φ).left := IsOpenImmersion.of_isIso _
  exact IsOpenImmersion.comp _ _

/-- a point of the ambient space with values in a local ring factors through one of the charts -/
theorem ambientChart_factor (K : CommRingCat.{0}) [IsLocalRing K] (p : Spec K ⟶ (ambient E line).left) :
    ∃ (τ : Bool) (σ : Fin 4 → Bool) (q : Spec K ⟶ (aff (AmbientRing σ)).left),
      q ≫ (chartAt h τ σ (ambientVar σ) (ambientVar_eq σ)).left = p := by
  let e : CommRingCat.of ℂ ⟶ K := Spec.preimage (p ≫ (ambient E line).hom)
  letI : Algebra ℂ K := e.hom.toAlgebra
  let c : aff K ⟶ ambient E line := Over.homMk p (Spec.map_preimage (p ≫ (ambient E line).hom)).symm
  obtain ⟨τ, σ, w, hw, hc⟩ := chart_exists h c
  obtain ⟨φ, hφ⟩ := ambient_lift σ w hw
  refine ⟨τ, σ, (affMap φ).left, ?_⟩
  exact congrArg CommaMorphism.left ((chartAt_lift h τ σ (ambientVar_eq σ) hw φ hφ).trans hc.symm)

/-- the charts cover the ambient space -/
theorem ambientChart_cover (x : (ambient E line).left) :
    ∃ (τ : Bool) (σ : Fin 4 → Bool),
      x ∈ Set.range (chartAt h τ σ (ambientVar σ) (ambientVar_eq σ)).left := by
  obtain ⟨τ, σ, q, hq⟩ := ambientChart_factor h ((ambient E line).left.residueField x)
    ((ambient E line).left.fromSpecResidueField x)
  let s : Spec ((ambient E line).left.residueField x) := IsLocalRing.closedPoint ((ambient E line).left.residueField x)
  refine ⟨τ, σ, q s, ?_⟩
  exact (Scheme.Hom.comp_apply q (chartAt h τ σ (ambientVar σ) (ambientVar_eq σ)).left s).symm.trans
    ((congrArg (fun k : Spec ((ambient E line).left.residueField x) ⟶ (ambient E line).left ↦ k s)
      hq).trans (Scheme.fromSpecResidueField_apply x s))

end QuadraticProjection.Pencils
end
end
end

section
section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.CubicProper Elliptic.CubicPoints Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ)

theorem powerAt_comp {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (σ : Fin 4 → Bool) (w : Fin 4 × Bool → A)
    (hw : ∀ i, cubicEq (σ i) (w (i,false)) (w (i,true)) = 0) :
    affMap f ≫ powerAt h σ w hw = powerAt h σ (f ∘ w) (fun i ↦ map_cubic f (hw i)) := by
  rw [powerAt, powerAt, pack_precomp]
  congr 1
  funext i
  exact curvePart_comp h f _ _ _ _

/-- there is a universal affine open chart of the fourth power -/
theorem universal_power_chart (σ : Fin 4 → Bool) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra ℂ T) (w : Fin 4 × Bool → T)
      (hw : ∀ i, cubicEq (σ i) (w (i,false)) (w (i,true)) = 0),
      IsOpenImmersion (powerAt h σ w hw).left ∧
      ∀ (D : Type) [CommRing D] [Algebra ℂ D] (w' : Fin 4 × Bool → D),
        (∀ i, cubicEq (σ i) (w' (i,false)) (w' (i,true)) = 0) →
        ∃ φ : T →ₐ[ℂ] D, φ ∘ w = w' := by
  obtain ⟨T0, _, _, x0, y0, h0, o0, u0⟩ := curve_chart h (σ 0)
  obtain ⟨T1, _, _, x1, y1, h1, o1, u1⟩ := curve_chart h (σ 1)
  obtain ⟨T2, _, _, x2, y2, h2, o2, u2⟩ := curve_chart h (σ 2)
  obtain ⟨T3, _, _, x3, y3, h3, o3, u3⟩ := curve_chart h (σ 3)
  obtain ⟨S1, _, _, a1, b1, p1, q1⟩ := pair_chart _ _ o2 o3
  obtain ⟨S2, _, _, a2, b2, p2, q2⟩ := pair_chart _ _ o1 p1
  obtain ⟨S3, _, _, a3, b3, p3, q3⟩ := pair_chart _ _ o0 p2
  let x : Fin 4 → S3 := ![a3 x0, b3 (a2 x1), b3 (b2 (a1 x2)), b3 (b2 (b1 x3))]
  let y : Fin 4 → S3 := ![a3 y0, b3 (a2 y1), b3 (b2 (a1 y2)), b3 (b2 (b1 y3))]
  let w : Fin 4 × Bool → S3 := fun j ↦ if j.2 then y j.1 else x j.1
  have hw : ∀ i, cubicEq (σ i) (w (i,false)) (w (i,true)) = 0 := by
    intro i
    fin_cases i
    · exact map_cubic a3 h0
    · exact map_cubic b3 (map_cubic a2 h1)
    · exact map_cubic b3 (map_cubic b2 (map_cubic a1 h2))
    · exact map_cubic b3 (map_cubic b2 (map_cubic b1 h3))
  refine ⟨S3, inferInstance, inferInstance, w, hw, ?_, ?_⟩
  · simp only [comp_lift, curvePart_comp] at p3
    exact p3
  · intro D _ _ w' hw'
    obtain ⟨c0, c0x, c0y⟩ := u0 D _ _ (hw' 0)
    obtain ⟨c1, c1x, c1y⟩ := u1 D _ _ (hw' 1)
    obtain ⟨c2, c2x, c2y⟩ := u2 D _ _ (hw' 2)
    obtain ⟨c3, c3x, c3y⟩ := u3 D _ _ (hw' 3)
    obtain ⟨d1, d1a, d1b⟩ := q1 D c2 c3
    obtain ⟨d2, d2a, d2b⟩ := q2 D c1 d1
    obtain ⟨d3, d3a, d3b⟩ := q3 D c0 d2
    refine ⟨d3, ?_⟩
    funext v
    rcases v with ⟨i, _ | _⟩
    · fin_cases i
      · change d3 (a3 x0) = _
        rw [d3a, c0x]
        rfl
      · change d3 (b3 (a2 x1)) = _
        rw [d3b, d2a, c1x]
        rfl
      · change d3 (b3 (b2 (a1 x2))) = _
        rw [d3b, d2b, d1a, c2x]
        rfl
      · change d3 (b3 (b2 (b1 x3))) = _
        rw [d3b, d2b, d1b, c3x]
        rfl
    · fin_cases i
      · change d3 (a3 y0) = _
        rw [d3a, c0y]
        rfl
      · change d3 (b3 (a2 y1)) = _
        rw [d3b, d2a, c1y]
        rfl
      · change d3 (b3 (b2 (a1 y2))) = _
        rw [d3b, d2b, d1a, c2y]
        rfl
      · change d3 (b3 (b2 (b1 y3))) = _
        rw [d3b, d2b, d1b, c3y]
        rfl

/-- the coordinates in the ring of the chart of the fourth power -/
abbrev powerVar (σ : Fin 4 → Bool) : Fin 4 × Bool → PowerRing σ :=
  fun v ↦ Ideal.Quotient.mk _ (MvPolynomial.X v)

theorem powerVar_eq (σ : Fin 4 → Bool) (i : Fin 4) :
    cubicEq (σ i) (powerVar σ (i,false)) (powerVar σ (i,true)) = 0 := by
  refine (map_cubicEq (Ideal.Quotient.mkₐ ℂ _) (σ i) (MvPolynomial.X (i,false))
    (MvPolynomial.X (i,true))).symm.trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem power_lift {A : Type} [CommRing A] [Algebra ℂ A] (σ : Fin 4 → Bool) (w : Fin 4 × Bool → A)
    (hw : ∀ i, cubicEq (σ i) (w (i,false)) (w (i,true)) = 0) :
    ∃ φ : PowerRing σ →ₐ[ℂ] A, φ ∘ powerVar σ = w := by
  have hk : Ideal.span (Set.range (fun i : Fin 4 ↦
      cubicEq (σ i) (MvPolynomial.X (R := ℂ) (i,false)) (MvPolynomial.X (i,true)))) ≤
      RingHom.ker (MvPolynomial.aeval (R := ℂ) w) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.aeval (R := ℂ) w (cubicEq _ _ _) = 0
    rw [map_cubicEq, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hw i
  refine ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (R := ℂ) w) (fun a ha ↦ hk ha), ?_⟩
  funext v
  exact MvPolynomial.aeval_X w v

theorem power_hom_ext {A : Type} [CommRing A] [Algebra ℂ A] {σ : Fin 4 → Bool}
    {f g : PowerRing σ →ₐ[ℂ] A} (he : ∀ v, f (powerVar σ v) = g (powerVar σ v)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext he)

theorem powerAt_lift {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (σ : Fin 4 → Bool) {w : Fin 4 × Bool → A} {w' : Fin 4 × Bool → B}
    (hw : ∀ i, cubicEq (σ i) (w (i,false)) (w (i,true)) = 0)
    (hw' : ∀ i, cubicEq (σ i) (w' (i,false)) (w' (i,true)) = 0)
    (φ : A →ₐ[ℂ] B) (he : φ ∘ w = w') :
    affMap φ ≫ powerAt h σ w hw = powerAt h σ w' hw' := by
  subst he
  exact powerAt_comp h φ σ w hw

/-- the chart of the fourth power is an open immersion -/
theorem powerChart_open (σ : Fin 4 → Bool) :
    IsOpenImmersion (powerAt h σ (powerVar σ) (powerVar_eq σ)).left := by
  obtain ⟨T, _, _, w, hw, ho, hu⟩ := universal_power_chart h σ
  obtain ⟨φ, hφ⟩ := hu (PowerRing σ) (powerVar σ) (powerVar_eq σ)
  obtain ⟨ψ, hψ⟩ := power_lift σ w hw
  have e1 := powerAt_lift h σ hw (powerVar_eq σ) φ hφ
  have e2 := powerAt_lift h σ (powerVar_eq σ) hw ψ hψ
  have hid : φ.comp ψ = AlgHom.id ℂ _ := by
    apply power_hom_ext
    intro v
    change φ ((ψ ∘ powerVar σ) v) = powerVar σ v
    rw [hψ]
    exact congrFun hφ v
  have i1 : (affMap φ).left ≫ (affMap ψ).left = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) = 𝟙 _
    have hc : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom φ.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext (fun a ↦ DFunLike.congr_fun hid a))
    rw [← Spec.map_comp, hc, Spec.map_id]
  have i2 : (affMap ψ).left ≫ (affMap φ).left = 𝟙 _ := by
    have : Mono (powerAt h σ w hw).left := inferInstance
    apply (cancel_mono (powerAt h σ w hw).left).mp
    have e3 : affMap ψ ≫ affMap φ ≫ powerAt h σ w hw = powerAt h σ w hw := by rw [e1, e2]
    rw [Category.id_comp, Category.assoc]
    exact congrArg CommaMorphism.left e3
  have hiso : IsIso (affMap φ).left := ⟨(affMap ψ).left, i1, i2⟩
  rw [← e1]
  change IsOpenImmersion ((affMap φ).left ≫ (powerAt h σ w hw).left)
  have ha : IsOpenImmersion (affMap φ).left := IsOpenImmersion.of_isIso _
  exact IsOpenImmersion.comp _ _

end QuadraticProjection.Pencils
end
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Pencils

/-- the coordinate pencils of the fourth power, in the chart where every factor uses sign false -/
def pN (i : Fin 4) : PowerRing (fun _ ↦ false) := qNum false (powerVar (fun _ ↦ false) (i,false))
def pD (i : Fin 4) : PowerRing (fun _ ↦ false) := qDen false (powerVar (fun _ ↦ false) (i,false))

/-- the relation a*b = c*d of the image (from `relation`) -/
def relA : PowerRing (fun _ ↦ false) := pN 1
def relB : PowerRing (fun _ ↦ false) :=
  pD 0 * (pN 0 - pD 0) * (2 * (pN 3 * (pN 0 - 3 * pD 0)) * pD 2 - (pN 2 * (pN 0 - 2 * pD 0)) * pD 3)
def relC : PowerRing (fun _ ↦ false) := pN 0
def relD : PowerRing (fun _ ↦ false) := pD 1 * ((pN 2 * (pN 0 - 2 * pD 0)) * (pN 3 * (pN 0 - 3 * pD 0)))

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Pencils

/-- on an open affine chart with Jacobson ring, the closure of a set of points is a zero locus,
if the set contains all closed points of the zero locus and no point outside it -/
theorem chart_closure {M : Scheme.{0}} {R : Type} [CommRing R] [IsJacobsonRing R]
    (k : Spec (CommRingCat.of R) ⟶ M) [IsOpenImmersion k] (P : Set M) (I : Ideal R)
    (h1 : ∀ n : Spec (CommRingCat.of R), k n ∈ P → I ≤ n.asIdeal)
    (h2 : ∀ n : Spec (CommRingCat.of R), n.asIdeal.IsMaximal → I ≤ n.asIdeal → k n ∈ P)
    (n : Spec (CommRingCat.of R)) : k n ∈ closure P ↔ I ≤ n.asIdeal := by
  have hopen : IsOpenMap k := k.isOpenEmbedding.isOpenMap
  have hpre := hopen.preimage_closure_eq_closure_preimage k.continuous P
  constructor
  · intro hn
    have hn' : n ∈ closure (k ⁻¹' P) := by
      rw [← hpre]
      exact hn
    have hsub : k ⁻¹' P ⊆ PrimeSpectrum.zeroLocus (I : Set R) := fun m hm ↦ h1 m hm
    exact closure_minimal hsub (PrimeSpectrum.isClosed_zeroLocus _) hn'
  · intro hI
    let T : Set (PrimeSpectrum R) := {m | m.asIdeal.IsMaximal ∧ n.asIdeal ≤ m.asIdeal}
    have hT : T ⊆ k ⁻¹' P := fun m hm ↦ h2 m hm.1 (hI.trans hm.2)
    have hv : PrimeSpectrum.vanishingIdeal T ≤ n.asIdeal := by
      have hj : n.asIdeal.jacobson = n.asIdeal :=
        IsJacobsonRing.out ‹_› (Ideal.IsPrime.isRadical n.isPrime)
      rw [← hj]
      intro x hx
      refine Ideal.mem_sInf.mpr ?_
      rintro J ⟨hnJ, hJ⟩
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hx ⟨J, hJ.isPrime⟩ ⟨hJ, hnJ⟩
    have hc : n ∈ closure T := by
      rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      exact hv
    have hk : n ∈ closure (k ⁻¹' P) := closure_mono hT hc
    rw [← hpre] at hk
    exact hk

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

theorem cubic_le (τ : Bool) (σ : Fin 4 → Bool) :
    Ideal.span (Set.range (fun i : Fin 4 ↦ cubicEq (σ i) (MvPolynomial.X (R := ℂ) (some (i,false) : Var))
      (MvPolynomial.X (some (i,true))))) ≤ Ideal.span (Set.range (polys τ σ)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span ⟨Sum.inl i, rfl⟩

/-- the quotient map from the ambient chart to the surface chart -/
abbrev chartMap (τ : Bool) (σ : Fin 4 → Bool) : AmbientRing σ →+* ChartRing τ σ :=
  Ideal.Quotient.factor (cubic_le τ σ)

theorem aeval_polys' {B : Type} [CommRing B] [Algebra ℂ B] (τ : Bool) (σ : Fin 4 → Bool)
    (w : Var → B) (k : Eqn) : MvPolynomial.aeval w (polys τ σ k) = eqs τ σ w k := by
  rw [polys, map_eqs]
  congr 1
  funext i
  exact MvPolynomial.aeval_X w i

theorem ambient_aeval {σ : Fin 4 → Bool} {B : Type} [CommRing B] [Algebra ℂ B]
    (f : AmbientRing σ →ₐ[ℂ] B) (y : MvPolynomial Var ℂ) :
    f (Ideal.Quotient.mk _ y) = MvPolynomial.aeval (f ∘ ambientVar σ) y := by
  have : f.comp (Ideal.Quotient.mkₐ ℂ _) = MvPolynomial.aeval (f ∘ ambientVar σ) :=
    MvPolynomial.algHom_ext fun v ↦ by simp [ambientVar]
  exact DFunLike.congr_fun this y

theorem ker_le_of_eqs (τ : Bool) (σ : Fin 4 → Bool) (f : AmbientRing σ →ₐ[ℂ] ℂ)
    (hf : ∀ k, eqs τ σ (f ∘ ambientVar σ) k = 0) : RingHom.ker (chartMap τ σ) ≤ RingHom.ker f := by
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : y ∈ Ideal.span (Set.range (polys τ σ)) := by
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact hx
  rw [RingHom.mem_ker, ambient_aeval]
  have hle : Ideal.span (Set.range (polys τ σ)) ≤
      RingHom.ker (MvPolynomial.aeval (R := ℂ) (f ∘ ambientVar σ)) := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, aeval_polys']
    exact hf k
  exact hle hy

theorem eqs_of_ker_le (τ : Bool) (σ : Fin 4 → Bool) (f : AmbientRing σ →ₐ[ℂ] ℂ)
    (hf : RingHom.ker (chartMap τ σ) ≤ RingHom.ker f) (k : Eqn) :
    eqs τ σ (f ∘ ambientVar σ) k = 0 := by
  have h1 : Ideal.Quotient.mk _ (polys τ σ k) ∈ RingHom.ker (chartMap τ σ) := by
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨k, rfl⟩
  have h2 := hf h1
  rw [RingHom.mem_ker, ambient_aeval, aeval_polys'] at h2
  exact h2

theorem affPoint_center {R : Type} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] ℂ) :
    ((affPoint f).left center).asIdeal = RingHom.ker f := by
  change Ideal.comap f.toRingHom (IsLocalRing.maximalIdeal ℂ) = _
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
  rfl

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ)

/-- the ambient chart -/
abbrev chartU (τ : Bool) (σ : Fin 4 → Bool) : aff (AmbientRing σ) ⟶ ambient E line :=
  chartAt h τ σ (ambientVar σ) (ambientVar_eq σ)

theorem chart_lift {A : Type} [CommRing A] [Algebra ℂ A] (τ : Bool) (σ : Fin 4 → Bool)
    (c : aff A ⟶ ambient E line) (hr : Set.range c.left ⊆ Set.range (chartU h τ σ).left) :
    ∃ f : AmbientRing σ →ₐ[ℂ] A, c = affMap f ≫ chartU h τ σ := by
  have := ambientChart_open h τ σ
  let p' := IsOpenImmersion.lift (chartU h τ σ).left c.left hr
  have hp' : p' ≫ (chartU h τ σ).left = c.left := IsOpenImmersion.lift_fac _ _ _
  let e := Spec.preimage p'
  have he : Spec.map e = p' := Spec.map_preimage p'
  have hb : CommRingCat.ofHom (algebraMap ℂ (AmbientRing σ)) ≫ e =
      CommRingCat.ofHom (algebraMap ℂ A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, he]
    change p' ≫ (aff (AmbientRing σ)).hom = (aff A).hom
    rw [← Over.w (chartU h τ σ), ← Category.assoc, hp']
    exact Over.w c
  let f : AmbientRing σ →ₐ[ℂ] A :=
    { e.hom with
      commutes' := fun z ↦ congrArg (fun g : CommRingCat.of ℂ ⟶ CommRingCat.of A ↦ g.hom z) hb }
  refine ⟨f, ?_⟩
  apply Over.OverMorphism.ext
  change c.left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (chartU h τ σ).left
  rw [← hp', ← he]
  rfl

variable (Q : DoubleCover E) (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

include hq in
theorem incidence_chart (τ : Bool) (σ : Fin 4 → Bool) (w : Var → ℂ)
    (hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0) :
    incidence (Q.q ∘ components (fst _ _) (pt ≫ chartAt h τ σ w hw))
      (ratio (qNum τ (w none)) (qDen τ (w none))) ↔ ∀ k, eqs τ σ w k = 0 := by
  have hq' : (Q.q ∘ components (fst _ _) (pt ≫ chartAt h τ σ w hw)) =
      fun i ↦ ratio (qNum (σ i) (w (some (i,false)))) (qDen (σ i) (w (some (i,false)))) := by
    funext i
    exact chart_q h Q hq τ σ w hw i
  rw [hq', incidence_iff (fun i ↦ qNum (σ i) (w (some (i,false))))
    (fun i ↦ qDen (σ i) (w (some (i,false)))) (qNum τ (w none)) (qDen τ (w none))
    (fun i ↦ qPair _ _) (qPair _ _)]
  constructor
  · rintro H (i | k)
    · exact hw i
    · exact H k
  · exact fun H k ↦ H (Sum.inr k)

include hq in
/-- in each ambient chart, the closure of the incidence points is the zero locus of the chart equations -/
theorem chart_closure_points (hLinj : Function.Injective lineValue) (τ : Bool) (σ : Fin 4 → Bool)
    (n : Spec (CommRingCat.of (AmbientRing σ))) :
    (chartU h τ σ).left n ∈ closure (points Q line lineValue) ↔
      RingHom.ker (chartMap τ σ) ≤ n.asIdeal := by
  have := ambientChart_open h τ σ
  refine chart_closure (chartU h τ σ).left _ _ ?_ ?_ n
  · rintro n ⟨p, z, hpn, hz, hinc⟩
    have hr : Set.range (ptInv ≫ p).left ⊆ Set.range (chartU h τ σ).left := by
      rintro _ ⟨x, rfl⟩
      have hx : (ptInv ≫ p).left x = p.left center := by
        change p.left (ptInv.left x) = _
        congr 1
        exact Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
      rw [hx, hpn]
      exact ⟨n, rfl⟩
    obtain ⟨f, hf⟩ := chart_lift h τ σ (ptInv ≫ p) hr
    have hp : p = affPoint f ≫ chartU h τ σ := by
      rw [affPoint_eq, Category.assoc, ← hf, ← Category.assoc, pt_ptInv, Category.id_comp]
    have hp2 : p = pt ≫ chartAt h τ σ (f ∘ ambientVar σ) (map_hw f (ambientVar_eq σ)) :=
      hp.trans (affPoint_chartAt h f τ σ (ambientVar σ) (ambientVar_eq σ))
    have hzl : z = ratio (qNum τ ((f ∘ ambientVar σ) none)) (qDen τ ((f ∘ ambientVar σ) none)) := by
      apply hLinj
      rw [← hz, hp2]
      exact chart_line h τ σ _ _
    rw [hp2, hzl] at hinc
    have heqs := (incidence_chart h Q hq τ σ _ _).mp hinc
    have hn : n = (affPoint f).left center := by
      apply (chartU h τ σ).left.isOpenEmbedding.injective
      have h3 : p.left center = (chartU h τ σ).left ((affPoint f).left center) := by
        rw [hp]
        rfl
      exact hpn.symm.trans h3
    rw [hn, affPoint_center]
    exact ker_le_of_eqs τ σ f heqs
  · intro n hm hle
    have : n.asIdeal.IsMaximal := hm
    letI : Field (AmbientRing σ ⧸ n.asIdeal) := Ideal.Quotient.field n.asIdeal
    have : Module.Finite ℂ (AmbientRing σ ⧸ n.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing ℂ _
    have hb : Function.Bijective (algebraMap ℂ (AmbientRing σ ⧸ n.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let r : ℂ ≃ₐ[ℂ] AmbientRing σ ⧸ n.asIdeal := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hb
    let f : AmbientRing σ →ₐ[ℂ] ℂ := r.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ n.asIdeal)
    have hker : RingHom.ker f = n.asIdeal := by
      ext x
      rw [RingHom.mem_ker]
      change r.symm (Ideal.Quotient.mk n.asIdeal x) = 0 ↔ _
      rw [map_eq_zero_iff _ r.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
    have hfe := eqs_of_ker_le τ σ f (by rw [hker]; exact hle)
    have hn : n = (affPoint f).left center := PrimeSpectrum.ext (by rw [affPoint_center, hker])
    refine ⟨pt ≫ chartAt h τ σ (f ∘ ambientVar σ) (map_hw f (ambientVar_eq σ)),
      ratio (qNum τ ((f ∘ ambientVar σ) none)) (qDen τ ((f ∘ ambientVar σ) none)), ?_,
      chart_line h τ σ _ _, (incidence_chart h Q hq τ σ _ _).mpr hfe⟩
    rw [← affPoint_chartAt h f τ σ (ambientVar σ) (ambientVar_eq σ), hn]
    rfl

end QuadraticProjection.Pencils
end
end

section
open CategoryTheory AlgebraicGeometry
namespace QuadraticProjection.Pencils

theorem vanishing_reduced {M : Scheme.{0}} (Z : TopologicalSpace.Closeds M) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have h (U : M.affineOpens) : AlgebraicGeometry.IsReduced
      ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeCover.openCover.X U) := by
    have hr : _root_.IsReduced
        (Γ(M,U) ⧸ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of
      (Γ(M,U) ⧸ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U)))
    infer_instance
  exact @AlgebraicGeometry.IsReduced.of_openCover _
    (Scheme.IdealSheafData.vanishingIdeal Z).subschemeCover.openCover (fun U ↦ h U)

end QuadraticProjection.Pencils
end

section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
noncomputable section
namespace QuadraticProjection.Pencils

/-- the kernel of a localized surjection is generated by the kernel -/
theorem away_ker_le {R S : Type} [CommRing R] [CommRing S] (π : R →+* S) (s : R)
    (φ : Localization.Away s →+* Localization.Away (π s))
    (hφ : ∀ r, φ (algebraMap R (Localization.Away s) r) = algebraMap S _ (π r))
    (P : Ideal (Localization.Away s)) [P.IsPrime]
    (hP : RingHom.ker π ≤ P.comap (algebraMap R (Localization.Away s))) :
    RingHom.ker φ ≤ P := by
  intro x hx
  obtain ⟨⟨r,t⟩,rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  have hu : IsUnit (algebraMap R (Localization.Away s) (t : R)) := IsLocalization.map_units _ t
  have he : IsLocalization.mk' (Localization.Away s) r t *
      algebraMap R (Localization.Away s) (t : R) = algebraMap R _ r :=
    IsLocalization.mk'_spec _ _ _
  have h0 : algebraMap S (Localization.Away (π s)) (π r) = 0 := by
    rw [← hφ, ← he, map_mul, RingHom.mem_ker.mp hx, zero_mul]
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (π s)) _ _).mp h0
  have hk : s^m * r ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_mul, map_pow]
    exact hm
  have hP' := hP hk
  rw [Ideal.mem_comap, map_mul] at hP'
  have hs : algebraMap R (Localization.Away s) (s^m) ∉ P := fun h ↦
    Ideal.IsPrime.ne_top inferInstance
      (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.map_units (Localization.Away s) (⟨s^m, m, rfl⟩ : Submonoid.powers s)))
  have hr := (Ideal.IsPrime.mem_or_mem inferInstance hP').resolve_left hs
  rw [← he] at hr
  exact (Ideal.IsPrime.mem_or_mem inferInstance hr).resolve_right fun h ↦
    Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h hu)

/-- a basic open of a closed affine chart is an open piece of the reduced closed subscheme -/
theorem chart_open {M : Scheme.{0}} (Z : TopologicalSpace.Closeds M) {R S : Type} [CommRing R]
    [CommRing S] (π : R →+* S) (hπ : Function.Surjective π)
    (k : Spec (CommRingCat.of R) ⟶ M) [IsOpenImmersion k] [QuasiCompact k]
    (hZ : ∀ n : Spec (CommRingCat.of R), k n ∈ Z ↔ RingHom.ker π ≤ n.asIdeal) (s : R)
    [_root_.IsReduced (Localization.Away (π s))] :
    ∃ j : Spec (CommRingCat.of (Localization.Away (π s))) ⟶
        (Scheme.IdealSheafData.vanishingIdeal Z).subscheme,
      IsOpenImmersion j ∧ j ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι =
        Spec.map (CommRingCat.ofHom ((algebraMap S _).comp π)) ≫ k := by
  let Rs := Localization.Away s
  let Ss := Localization.Away (π s)
  let φ : Rs →+* Ss := IsLocalization.Away.map Rs Ss π s
  have hφ (r : R) : φ (algebraMap R Rs r) = algebraMap S Ss (π r) :=
    IsLocalization.map_eq _ r
  have hφs : Function.Surjective φ := by
    have : IsLocalization ((Submonoid.powers s).map π) Ss := by
      rw [Submonoid.map_powers]
      infer_instance
    exact IsLocalization.map_surjective_of_surjective (Submonoid.powers s) Rs Ss hπ
  let a : Spec (CommRingCat.of Rs) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R Rs))
  have : IsOpenImmersion a := IsOpenImmersion.of_isLocalization (S := Rs) s
  let m : Spec (CommRingCat.of Ss) ⟶ Spec (CommRingCat.of Rs) := Spec.map (CommRingCat.ofHom φ)
  have : IsClosedImmersion m := IsClosedImmersion.spec_of_surjective _ hφs
  have hcomp : (algebraMap S Ss).comp π = φ.comp (algebraMap R Rs) := by
    ext r
    exact (hφ r).symm
  have hg : Spec.map (CommRingCat.ofHom ((algebraMap S Ss).comp π)) ≫ k = m ≫ a ≫ k := by
    rw [hcomp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  have : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of Ss)) := inferInstance
  have hrange : Set.range (m ≫ a ≫ k) ⊆ Z := by
    rintro _ ⟨w,rfl⟩
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    apply (hZ _).mpr
    intro x hx
    change (algebraMap R Rs x) ∈ (PrimeSpectrum.comap φ w).asIdeal
    change φ (algebraMap R Rs x) ∈ w.asIdeal
    rw [hφ, RingHom.mem_ker.mp hx, map_zero]
    exact zero_mem _
  obtain ⟨l,hl⟩ := factor_reduced (m ≫ a ≫ k) Z hrange
  refine ⟨l,?_,hl.trans hg.symm⟩
  have : AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    vanishing_reduced Z
  refine closed_local_model (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι (a ≫ k) m l
    hl (fun n hn ↦ ?_)
  have hnZ : k (a n) ∈ Z := by
    obtain ⟨x,hx⟩ := hn
    have hx' : (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι x = k (a n) := by
      rw [hx, Scheme.Hom.comp_apply]
    have h1 : (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι x ∈
        Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := ⟨x,rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, hx'] at h1
    exact h1
  have hker := (hZ (a n)).mp hnZ
  have := n.isPrime
  have hle := away_ker_le π s φ hφ n.asIdeal hker
  have hr := _root_.range_comap_of_surjective _ φ hφs
  have hn' : n ∈ Set.range (PrimeSpectrum.comap φ) := by
    rw [hr]
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hle
  exact hn'

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Elliptic.Projective

theorem incl_hom (i : ChartIndex.{0}) : incl i ≫ line.hom = baseHom i :=
  twoι_desc overlap baseHom base_agree i

section
variable {A : Type} [CommRing A] [Algebra ℂ A]

abbrev lineCoord (a : A) : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) a).toRingHom)

def linePt (i : ChartIndex.{0}) (a : A) : Spec (CommRingCat.of A) ⟶ line.left :=
  lineCoord a ≫ incl i

theorem coord_injective : Function.Injective (lineCoord (A := A)) := by
  intro a b h
  have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hx : Polynomial.aeval (R := ℂ) a Polynomial.X = Polynomial.aeval (R := ℂ) b Polynomial.X :=
    DFunLike.congr_fun h' Polynomial.X
  simpa only [Polynomial.aeval_X] using hx

theorem coord_base (i : ChartIndex.{0}) (a : A) :
    lineCoord a ≫ baseHom i = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
  unfold lineCoord baseHom
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact Polynomial.aeval_C _ _

theorem pt_hom (i : ChartIndex.{0}) (a : A) :
    linePt i a ≫ line.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
  (Category.assoc (lineCoord a) (incl i) line.hom).trans
    ((congrArg (fun g ↦ lineCoord a ≫ g) (incl_hom i)).trans (coord_base i a))

theorem pt_injective (i : ChartIndex.{0}) : Function.Injective (linePt (A := A) i) := by
  intro a b h
  exact coord_injective ((cancel_mono (incl i)).mp h)

theorem pt_comp {B : Type} [CommRing B] [Algebra ℂ B] (r : A →ₐ[ℂ] B)
    (i : ChartIndex.{0}) (a : A) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ linePt i a = linePt i (r a) := by
  have h : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ lineCoord a = lineCoord (r a) := by
    unfold lineCoord
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact DFunLike.congr_fun (Polynomial.algHom_ext
      (f := r.comp (Polynomial.aeval (R := ℂ) a)) (g := Polynomial.aeval (R := ℂ) (r a))
      (by rw [AlgHom.comp_apply,Polynomial.aeval_X,Polynomial.aeval_X])) c
  exact (Category.assoc _ (lineCoord a) (incl i)).symm.trans (congrArg (fun g ↦ g ≫ incl i) h)

theorem pt_exists [IsLocalRing A] (p : Spec (CommRingCat.of A) ⟶ line.left)
    (hp : p ≫ line.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) :
    ∃ (i : ChartIndex.{0}) (a : A), linePt i a = p := by
  obtain ⟨i,q,hq⟩ := (twoGlue overlap).ι_jointly_surjective (p (IsLocalRing.closedPoint A))
  change ChartIndex.{0} at i
  have hr : Set.range p ⊆ Set.range (incl i) := by
    rintro _ ⟨b,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint b).map p.continuous).mem_open
      (incl i).opensRange.isOpen ⟨q,hq⟩
  let p' : Spec (CommRingCat.of A) ⟶ U i := IsOpenImmersion.lift (incl i) p hr
  have hp' : p' ≫ incl i = p := IsOpenImmersion.lift_fac _ _ _
  let e : CommRingCat.of R ⟶ CommRingCat.of A := Spec.preimage p'
  have he : Spec.map e = p' := Spec.map_preimage p'
  have h : CommRingCat.ofHom (Polynomial.C : ℂ →+* R) ≫ e =
      CommRingCat.ofHom (algebraMap ℂ A) := by
    apply Spec.map_injective
    rw [Spec.map_comp,he]
    exact (congrArg (fun g ↦ p' ≫ g) (incl_hom i)).symm.trans
      ((Category.assoc p' (incl i) line.hom).symm.trans
        ((congrArg (fun g ↦ g ≫ line.hom) hp').trans hp))
  refine ⟨i,e.hom Polynomial.X,?_⟩
  have hc : lineCoord (e.hom Polynomial.X) = p' := by
    rw [← he]
    unfold lineCoord
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      exact (Polynomial.aeval_C _ _).trans (DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom h) c).symm
    · exact Polynomial.aeval_X _
  exact (congrArg (fun g ↦ g ≫ incl i) hc).trans hp'

abbrev unitMap (u : Aˣ) : Spec (CommRingCat.of A) ⟶ V :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℂ A) u))

theorem unitMap_left (u : Aˣ) : unitMap u ≫ overlap leftChart = lineCoord (u : A) := by
  change unitMap u ≫ inc = _
  unfold unitMap inc lineCoord
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change LaurentPolynomial.eval₂ (algebraMap ℂ A) u (Polynomial.toLaurent (Polynomial.C c)) =
      Polynomial.aeval (R := ℂ) (u : A) (Polynomial.C c)
    rw [Polynomial.toLaurent_C,LaurentPolynomial.eval₂_C,Polynomial.aeval_C]
  · change LaurentPolynomial.eval₂ (algebraMap ℂ A) u (Polynomial.toLaurent Polynomial.X) =
      Polynomial.aeval (R := ℂ) (u : A) Polynomial.X
    rw [Polynomial.aeval_X,Polynomial.toLaurent_X,LaurentPolynomial.eval₂_T,zpow_one]

theorem unitMap_right (u : Aˣ) : unitMap u ≫ overlap rightChart = lineCoord ((u⁻¹ : Aˣ) : A) := by
  change unitMap u ≫ Spec.map rev.hom ≫ inc = _
  unfold unitMap inc lineCoord
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change LaurentPolynomial.eval₂ (algebraMap ℂ A) u
      (LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C c))) =
      Polynomial.aeval (R := ℂ) ((u⁻¹ : Aˣ) : A) (Polynomial.C c)
    rw [Polynomial.toLaurent_C,LaurentPolynomial.invert_C,LaurentPolynomial.eval₂_C,
      Polynomial.aeval_C]
  · change LaurentPolynomial.eval₂ (algebraMap ℂ A) u
      (LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X)) =
      Polynomial.aeval (R := ℂ) ((u⁻¹ : Aˣ) : A) Polynomial.X
    rw [Polynomial.aeval_X,Polynomial.toLaurent_X,LaurentPolynomial.invert_T,
      LaurentPolynomial.eval₂_T,zpow_neg,zpow_one]

theorem pt_glue {a b : A} (h : a * b = 1) : linePt leftChart a = linePt rightChart b := by
  let u : Aˣ := ⟨a,b,h,by rw [mul_comm,h]⟩
  have hl : unitMap u ≫ overlap leftChart = lineCoord a := unitMap_left u
  have hr : unitMap u ≫ overlap rightChart = lineCoord b := unitMap_right u
  unfold linePt
  rw [← hl,← hr]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f ↦ unitMap u ≫ f) (twoCondition overlap)).trans (Category.assoc _ _ _).symm)

theorem pt_meet {a b : A} (h : linePt leftChart a = linePt rightChart b) : a * b = 1 := by
  have hp := two_isPullback overlap
  let m : Spec (CommRingCat.of A) ⟶ V := hp.lift (lineCoord a) (lineCoord b) h
  have hl : m ≫ inc = lineCoord a := hp.lift_fst (lineCoord a) (lineCoord b) h
  have hr : m ≫ Spec.map rev.hom ≫ inc = lineCoord b := hp.lift_snd (lineCoord a) (lineCoord b) h
  let e : CommRingCat.of L ⟶ CommRingCat.of A := Spec.preimage m
  have he : Spec.map e = m := Spec.map_preimage m
  rw [← he] at hl hr
  unfold inc lineCoord at hl hr
  rw [← Spec.map_comp] at hl
  rw [← Spec.map_comp,← Spec.map_comp] at hr
  have h1 : e.hom (Polynomial.toLaurent Polynomial.X) =
      Polynomial.aeval (R := ℂ) a Polynomial.X :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hl)) Polynomial.X
  have h2 : e.hom (LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X)) =
      Polynomial.aeval (R := ℂ) b Polynomial.X :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hr)) Polynomial.X
  rw [Polynomial.aeval_X,Polynomial.toLaurent_X] at h1
  rw [Polynomial.aeval_X,Polynomial.toLaurent_X,LaurentPolynomial.invert_T] at h2
  rw [← h1,← h2,← map_mul,← LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero,
    map_one]

theorem pt_flip {i j : ChartIndex.{0}} (hij : i ≠ j) {a b : A} (h : a * b = 1) :
    linePt i a = linePt j b := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
  · exact (hij rfl).elim
  · exact pt_glue h
  · exact (pt_glue ((mul_comm b a).trans h)).symm
  · exact (hij rfl).elim

theorem pt_cross {i j : ChartIndex.{0}} (hij : i ≠ j) {a b : A} (h : linePt i a = linePt j b) :
    a * b = 1 := by
  obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j
  · exact (hij rfl).elim
  · exact pt_meet h
  · exact (mul_comm a b).trans (pt_meet h.symm)
  · exact (hij rfl).elim

end

theorem line_exists_valuative : ValuativeCriterion.Existence line.hom := by
  intro S
  obtain ⟨r,hr⟩ := Spec.map_surjective S.i₂
  let _ : Algebra ℂ S.R := r.hom.toAlgebra
  let _ : Algebra ℂ S.K := Algebra.compHom S.K (algebraMap ℂ S.R)
  let _ : IsScalarTower ℂ S.R S.K :=
    IsScalarTower.of_algebraMap_eq' (R := ℂ) (S := S.R) (A := S.K) rfl
  let t := IsScalarTower.toAlgHom ℂ S.R S.K
  have hs : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap ℂ S.R)) := hr.symm
  have hS : S.i₁ ≫ line.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ S.K)) := by
    rw [S.commSq.w,hs,← Spec.map_comp]
    rfl
  obtain ⟨i,z,hz⟩ := pt_exists S.i₁ hS
  have lift (i : ChartIndex.{0}) (a : S.R) (h : linePt i (t a) = S.i₁) : S.commSq.HasLift :=
    ⟨⟨linePt i a,(pt_comp t i a).trans h,(pt_hom i a).trans hs.symm⟩⟩
  have hv : (∃ a, algebraMap S.R S.K a = z) ∨ (∃ a, algebraMap S.R S.K a = z⁻¹) := by
    let v := ValuationRing.valuation S.R S.K
    simp only [← ValuationRing.mem_integer_iff S.R S.K,Valuation.mem_integer_iff]
    rcases le_total (v z) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
  rcases hv with ⟨a,ha⟩ | ⟨a,ha⟩
  · exact lift i a ((congrArg (linePt i) ha).trans hz)
  · by_cases h0 : z = 0
    · exact lift i 0 ((congrArg (linePt i) ((map_zero t).trans h0.symm)).trans hz)
    · have hm : t a * z = 1 := by
        change algebraMap S.R S.K a * z = 1
        rw [ha,inv_mul_cancel₀ h0]
      obtain ⟨j,hj⟩ : ∃ j : ChartIndex.{0}, j ≠ i := by
        obtain ⟨_ | _⟩ := i
        · exact ⟨rightChart,by decide⟩
        · exact ⟨leftChart,by decide⟩
      exact lift j a ((pt_flip hj hm).trans hz)

theorem line_unique_valuative : ValuativeCriterion.Uniqueness line.hom := by
  intro S
  obtain ⟨r,hr⟩ := Spec.map_surjective S.i₂
  let _ : Algebra ℂ S.R := r.hom.toAlgebra
  let _ : Algebra ℂ S.K := Algebra.compHom S.K (algebraMap ℂ S.R)
  let _ : IsScalarTower ℂ S.R S.K :=
    IsScalarTower.of_algebraMap_eq' (R := ℂ) (S := S.R) (A := S.K) rfl
  let t := IsScalarTower.toAlgHom ℂ S.R S.K
  have ht : Function.Injective t := IsFractionRing.injective S.R S.K
  have hs : S.i₂ = Spec.map (CommRingCat.ofHom (algebraMap ℂ S.R)) := hr.symm
  constructor
  intro l₁ l₂
  ext : 1
  obtain ⟨i,a,ha⟩ := pt_exists l₁.l (l₁.fac_right.trans hs)
  obtain ⟨j,b,hb⟩ := pt_exists l₂.l (l₂.fac_right.trans hs)
  have he : linePt i (t a) = linePt j (t b) := by
    rw [← pt_comp,← pt_comp,ha,hb]
    exact l₁.fac_left.trans l₂.fac_left.symm
  rw [← ha,← hb]
  by_cases hij : i = j
  · subst j
    exact congrArg (linePt i) (ht (pt_injective i he))
  · exact pt_flip hij (ht (by rw [map_mul,map_one]; exact pt_cross hij he))

instance line_compact : CompactSpace line.left := by
  have h : Set.range (incl leftChart) ∪ Set.range (incl rightChart) = Set.univ :=
    Set.eq_univ_of_forall charts
  exact ⟨h ▸ (isCompact_range (incl leftChart).continuous).union
    (isCompact_range (incl rightChart).continuous)⟩

instance line_finiteType : LocallyOfFiniteType line.hom := by
  have hq : HasRingHomProperty @LocallyOfFiniteType.{0} RingHom.FiniteType := inferInstance
  have hz := @HasRingHomProperty.instIsZariskiLocalAtSource.{0} @LocallyOfFiniteType _ hq
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (twoGlue overlap).openCover
  intro i
  change ChartIndex.{0} at i
  change LocallyOfFiniteType (incl i ≫ line.hom)
  rw [incl_hom]
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (Polynomial.C : ℂ →+* R))).mpr
  change (algebraMap ℂ R).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

instance line_proper : IsProper line.hom := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian line.hom
  exact IsProper.of_valuativeCriterion line.hom
    (ValuativeCriterion.iff.mpr ⟨line_exists_valuative,line_unique_valuative⟩)

instance line_separated : IsSeparated line.hom := line_proper.toIsSeparated

theorem base_id : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 Base := by
  rw [Algebra.algebraMap_self,CommRingCat.ofHom_id]
  exact Spec.map_id _

theorem value_hom (i : ChartIndex.{0}) (x : ℂ) : value i x ≫ line.hom = 𝟙 _ :=
  (pt_hom i x).trans base_id

theorem parameter_hom (t : Option ℂ) : parameter t ≫ line.hom = 𝟙 _ := by
  cases t with
  | none => exact value_hom rightChart 0
  | some x => exact value_hom leftChart x

theorem infinity_ne_value (x : ℂ) : value leftChart x ≠ value rightChart 0 := by
  intro h
  have h' : x * 0 = 1 := pt_meet h
  rw [mul_zero] at h'
  exact zero_ne_one h'

theorem parameter_injective : Function.Injective parameter := by
  intro s t h
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some y => exact (infinity_ne_value y h.symm).elim
  | some x =>
    cases t with
    | none => exact (infinity_ne_value x h).elim
    | some y => exact congrArg some (pt_injective leftChart h)

theorem parameter_surjective (b : Base ⟶ line.left) (hb : b ≫ line.hom = 𝟙 _) :
    ∃ t, parameter t = b := by
  obtain ⟨i,x,hx⟩ := pt_exists b (hb.trans base_id.symm)
  obtain ⟨_ | _⟩ := i
  · exact ⟨some x,hx⟩
  · by_cases h : x = 0
    · subst x
      exact ⟨none,hx⟩
    · exact ⟨some x⁻¹,(pt_glue (inv_mul_cancel₀ h)).trans hx⟩

end QuadraticProjection.Elliptic.Projective

namespace QuadraticProjection
open Elliptic.Projective

theorem lineValue_injective : Function.Injective lineValue :=
  parameter_injective.comp (Equiv.injective _)

theorem lineValue_surjective (b : Base ⟶ line.left) (hb : b ≫ line.hom = 𝟙 _) :
    ∃ z, lineValue z = b := by
  obtain ⟨t,ht⟩ := parameter_surjective b hb
  refine ⟨(Equiv.ofBijective _ Pencils.coordinate_bijective) t,?_⟩
  unfold lineValue
  rw [Equiv.symm_apply_apply]
  exact ht

theorem lineValue_hom (z : Pencils.Line) : lineValue z ≫ line.hom = 𝟙 _ :=
  parameter_hom _

end QuadraticProjection
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

theorem lineValue_coordinate (t : Line) : lineValue (coordinate t) = parameter t :=
  congrArg parameter ((Equiv.ofBijective _ coordinate_bijective).symm_apply_apply t)

theorem affine_finite {Z : Set line.left} (hZ : IsClosed Z)
    (ha : (value leftChart (-9/4)) center ∉ Z) :
    {z : ℂ | (value leftChart z) center ∈ Z}.Finite := by
  let W : Set (PrimeSpectrum (Polynomial ℂ)) := (incl leftChart) ⁻¹' Z
  have hW : IsClosed W := hZ.preimage (incl leftChart).continuous
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus W).mp hW
  have mem (z : ℂ) : (value leftChart z) center ∈ Z ↔
      s ⊆ (RingHom.ker (Polynomial.aeval (R := ℂ) z) : Set (Polynomial ℂ)) := by
    change (affPoint (Polynomial.aeval (R := ℂ) z)).left center ∈ W ↔ _
    erw [hs, PrimeSpectrum.mem_zeroLocus, affPoint_center]
  obtain ⟨f, hf, hfa⟩ := Set.not_subset.mp (mt (mem _).mpr ha)
  have hne : f ≠ 0 := fun e ↦ hfa (e.symm ▸ (RingHom.ker _).zero_mem)
  apply f.roots.toFinset.finite_toSet.subset
  intro z hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  have he := (mem z).mp hz hf
  change f ∈ RingHom.ker (Polynomial.aeval (R := ℂ) z) at he
  rw [RingHom.mem_ker] at he
  exact he

theorem line_closed_finite {Z : Set line.left} (hZ : IsClosed Z)
    (ha : (lineValue (some 1)) center ∉ Z) :
    {u : Line | (lineValue u) center ∈ Z}.Finite := by
  have he : coordinate (some (-9/4)) = some 1 := by norm_num [coordinate, shift, invert]
  rw [← he, lineValue_coordinate] at ha
  apply (((affine_finite hZ ha).image (fun z ↦ coordinate (some z))).insert
    (coordinate none)).subset
  intro u hu
  obtain ⟨t, rfl⟩ := coordinate_bijective.surjective u
  cases t with
  | none => exact .inl rfl
  | some z =>
    change (lineValue (coordinate (some z))) center ∈ Z at hu
    rw [lineValue_coordinate] at hu
    exact .inr ⟨z,hu,rfl⟩

variable {E : CommGrp Space} {Q : DoubleCover E} {X : Space} {a : X ⟶ (fourthPower E).X}
theorem point_of_image {Y : Space} (f : X ⟶ Y) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] {U : Set X.left} (hU : IsOpen U) (y : Y.left)
    (hy : IsClosed {y}) (h : y ∈ f.left '' U) :
    ∃ p : Point ⟶ X, p.left center ∈ U ∧ (p ≫ f).left center = y := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x,hx,hf⟩ := h
  obtain ⟨z,⟨hz,hz'⟩,hc⟩ := nonempty_inter_closedPoints
    (Z := U ∩ f.left ⁻¹' {y}) ⟨x,hx,hf⟩
    (hU.isLocallyClosed.inter (hy.preimage f.left.continuous).isLocallyClosed)
  let p : Point ⟶ X := Over.homMk (pointOfClosedPoint X.hom z hc)
    (pointOfClosedPoint_comp X.hom z hc)
  have hp : p.left center = z := pointOfClosedPoint_apply _ _ _ _
  exact ⟨p,by rwa [hp], by change f.left (p.left center) = y; rw [hp]; exact hz'⟩


theorem finite_off_fiber [IsProper X.hom] (Q : DoubleCover E) (q : E.X ⟶ line)
    (hq : ∀ p : EP E, (p ≫ q).left = lineValue (Q.q p))
    (p : X ⟶ E.X) {U : Set X.left} (hU : IsClopen U)
    (h : ∀ x : Point ⟶ X, x.left center ∈ U → Q.q (x ≫ p) ≠ some 1) :
    Set.Finite ((fun x : Point ⟶ X ↦ x ≫ p) '' {x | x.left center ∈ U}) := by
  let Z := (p ≫ q).left '' U
  have := proper_map (p ≫ q)
  have hc : IsClosed Z := (p ≫ q).left.isClosedMap U hU.isClosed
  have ha : (lineValue (some 1)) center ∉ Z := by
    intro hy
    let y : Point ⟶ line := Over.homMk (lineValue (some 1)) (lineValue_hom _)
    obtain ⟨x,hx,he⟩ := point_of_image (p ≫ q) hU.isOpen _ (closed_point y) hy
    have e : x ≫ p ≫ q = y := point_eq he
    rw [← Category.assoc] at e
    exact h x hx (lineValue_injective ((hq (x ≫ p)).symm.trans (congrArg CommaMorphism.left e)))
  apply Set.Finite.of_finite_fibers Q.q
  · apply (line_closed_finite hc ha).subset
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change (lineValue (Q.q (x ≫ p))) center ∈ Z
    rw [← hq, Category.assoc]
    exact ⟨x.left center, hx, rfl⟩
  · intro t _
    exact (Q.sheets t).subset fun _ h ↦ h.2

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

theorem plane_no_open_point (y : Plane.left) (hy : IsOpen {y}) : False := by
  have := plane_smooth
  have : JacobsonSpace Plane.left := LocallyOfFiniteType.jacobsonSpace Plane.hom
  have : IrreducibleSpace Plane.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum PlaneRing))
  have hc : IsClopen {y} :=
    ⟨isClosed_singleton_of_isLocallyClosed_singleton hy.isLocallyClosed,hy⟩
  have he := hc.eq_univ (Set.singleton_nonempty _)
  have hall (x : Plane.left) : x = y := by
    change x ∈ ({y} : Set Plane.left)
    rw [he]
    trivial
  have : Subsingleton Plane.left := ⟨fun x z ↦ (hall x).trans (hall z).symm⟩
  have hd := topologicalKrullDim_zero_of_discreteTopology Plane.left
  rw [plane_dimension] at hd
  norm_num at hd

variable {X Y : Space}

theorem surface_no_open_point (H : PlaneCharts X) (x : X.left) (hx : IsOpen {x}) : False := by
  obtain ⟨W, hw, p, hp, -⟩ := H x
  let y : (W : Scheme) := ⟨x,hw⟩
  have hy : IsOpen {y} := by
    have he : {y} = W.ι ⁻¹' ({x} : Set X.left) := by
      ext z
      exact ⟨fun h ↦ congrArg W.ι (show z = y from h), fun h ↦ W.ι.isOpenEmbedding.injective
        (show W.ι z = W.ι y from h)⟩
    rw [he]
    exact hx.preimage W.ι.continuous
  apply plane_no_open_point (p y)
  rw [← Set.image_singleton]
  exact p.isOpenMap _ hy

theorem isolate_value [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) {U : Set X.left}
    (hu : IsOpen U) (x : Point ⟶ X) (hx : x.left center ∈ U) {S : Set (Point ⟶ Y)} (hs : S.Finite) :
    ∃ W : X.left.Opens, x.left center ∈ W ∧ (W : Set X.left) ⊆ U ∧
      ∀ p : Point ⟶ X, p.left center ∈ W → p ≫ f ∈ S → p ≫ f = x ≫ f := by
  let T := S \ {x ≫ f}
  let F := ⋃ y ∈ T, {y.left center}
  have hF : IsClosed F := (hs.diff).isClosed_biUnion (fun y _ ↦ closed_point y)
  refine ⟨⟨U \ f.left ⁻¹' F,hu.sdiff (hF.preimage f.left.continuous)⟩, ⟨hx,?_⟩,
    Set.diff_subset,?_⟩
  · intro h
    obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp h
    exact hy.2 (point_eq (show (x ≫ f).left center = y.left center from he)).symm
  · intro p hp hs'
    by_contra ne
    exact hp.2 (Set.mem_iUnion₂.mpr ⟨p ≫ f,⟨hs',ne⟩,rfl⟩)

theorem noncritical_open [LocallyOfFiniteType X.hom] (H : PlaneCharts X)
    (f : X ⟶ Y) (hf : Set.Finite {x | critical f x}) {U : Set X.left}
    (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ x : Point ⟶ X, x.left center ∈ U ∧ ¬ critical f x := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints hne hu.isLocallyClosed
  let x : Point ⟶ X := Over.homMk (pointOfClosedPoint X.hom z hc)
    (pointOfClosedPoint_comp X.hom z hc)
  have he : x.left center = z := pointOfClosedPoint_apply _ _ _ _
  obtain ⟨W,hx,hW,hp⟩ := isolate_value (𝟙 X) hu x (by rwa [he]) hf
  by_contra! h
  have hsub : (W : Set X.left) ∩ closedPoints X.left ⊆ {x.left center} := by
    rintro y ⟨hy,hcy⟩
    let a : Point ⟶ X := Over.homMk (pointOfClosedPoint X.hom y hcy)
      (pointOfClosedPoint_comp X.hom y hcy)
    have ha : a.left center = y := pointOfClosedPoint_apply _ _ _ _
    have hy' : a.left center ∈ W := by rwa [ha]
    have hax := hp a hy' (by rw [Category.comp_id]; exact h a (hW hy'))
    rw [Category.comp_id, Category.comp_id] at hax
    exact ha.symm.trans (congrArg (fun b : Point ⟶ X ↦ b.left center) hax)
  apply surface_no_open_point H (x.left center)
  have hw : (W : Set X.left) = {x.left center} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hx)
    have hcl := closure_minimal hsub (closed_point x)
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure W.isOpen.isLocallyClosed] at hcl
    exact subset_closure.trans hcl
  exact hw ▸ W.isOpen

theorem origin_center : origin center = IsLocalRing.closedPoint (DualNumber ℂ) := by
  have : IsLocalHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom :=
    ⟨fun a ha ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ha⟩
  exact IsLocalRing.comap_closedPoint (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

theorem open_constant_critical [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) (x : Point ⟶ X) (W : X.left.Opens) (hx : x.left center ∈ W)
    (hc : ∀ p : Point ⟶ X, p.left center ∈ W → p ≫ f = x ≫ f) : critical f x := by
  let T : Space := Over.mk (W.ι ≫ X.hom)
  let i : T ⟶ X := Over.homMk W.ι rfl
  have : IsReduced T.left := isReduced_of_isOpenImmersion W.ι
  have : LocallyOfFiniteType T.hom := inferInstanceAs (LocallyOfFiniteType (W.ι ≫ X.hom))
  have he : i ≫ f = constant T (x ≫ f) := by
    apply pointwise
    intro p
    rw [eval_constant, ← Category.assoc]
    exact hc _ (p.left center).2
  intro V hV
  have hr : Set.range V.left ⊆ Set.range W.ι := by
    rintro _ ⟨b,rfl⟩
    rw [W.range_ι]
    apply ((IsLocalRing.specializes_closedPoint b).map V.left.continuous).mem_open W.isOpen
    rw [← origin_center, ← Scheme.Hom.comp_apply, hV]
    exact hx
  let g := IsOpenImmersion.lift W.ι V.left hr
  have hg : g ≫ W.ι = V.left := IsOpenImmersion.lift_fac _ _ _
  let v : DualPoint ⟶ T := Over.homMk g (by
    change g ≫ W.ι ≫ X.hom = _
    rw [← Category.assoc,hg,V.w])
  have hv : v ≫ i = V := Over.OverMorphism.ext hg
  rw [← hv, Category.assoc, he, pre_constant]
  exact congrArg (fun k : DualPoint ⟶ Point ↦ k ≫ x ≫ f) (toUnit_unique _ _)

theorem no_finite_on_open [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [IsSeparated Y.hom] (H : PlaneCharts X) (f : X ⟶ Y) (hf : Set.Finite {x | critical f x})
    {U : Set X.left} (hu : IsOpen U)
    (hfin : Set.Finite ((fun x : Point ⟶ X ↦ x ≫ f) '' {x | x.left center ∈ U})) : U = ∅ := by
  have := H.reduced
  by_contra ne
  obtain ⟨x,hx,hc⟩ := noncritical_open H f hf hu (Set.nonempty_iff_ne_empty.mpr ne)
  obtain ⟨W,hw,hsub,h⟩ := isolate_value f hu x hx hfin
  exact hc (open_constant_critical f x W hw (fun p hp ↦ h p hp ⟨p,hsub hp,rfl⟩))

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

theorem ambient_separated (hE : IsAbelianVariety E) : IsSeparated (ambient E line).hom := by
  have : IsProper E.X.hom := hE.2.2
  first
  | infer_instance
  | (dsimp [ambient, fourthPower, product]; infer_instance)

theorem chartU_quasiCompact (hE : IsAbelianVariety E) (τ : Bool) (σ : Fin 4 → Bool) :
    QuasiCompact (chartU h τ σ).left := by
  have := ambient_separated hE
  have : QuasiCompact ((chartU h τ σ).left ≫ (ambient E line).hom) := by
    rw [Over.w (chartU h τ σ)]
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℂ (AmbientRing σ))))
    infer_instance
  exact QuasiCompact.of_comp _ (ambient E line).hom

include hq in
/-- near each chart point the surface is the spectrum of a localized chart ring -/
theorem local_model (hE : IsAbelianVariety E) (τ : Bool) (σ : Fin 4 → Bool)
    (s : MvPolynomial Var ℂ) (hred : _root_.IsReduced (Loc (polys τ σ) s)) :
    ∃ j : Spec (CommRingCat.of (Loc (polys τ σ) s)) ⟶ (surface Q line lineValue).left,
      IsOpenImmersion j ∧ j ≫ (inclusion Q line lineValue).left =
        Spec.map (CommRingCat.ofHom ((algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)).comp
          (chartMap τ σ))) ≫ (chartU h τ σ).left := by
  have := ambientChart_open h τ σ
  have := chartU_quasiCompact h hE τ σ
  have hred' : _root_.IsReduced (Localization.Away (chartMap τ σ (Ideal.Quotient.mk _ s))) := hred
  exact chart_open (TopologicalSpace.Closeds.closure (points Q line lineValue)) (chartMap τ σ)
    (Ideal.Quotient.factor_surjective _) (chartU h τ σ).left
    (fun n ↦ chart_closure_points h Q hq lineValue_injective τ σ n) (Ideal.Quotient.mk _ s)

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

include hq in
/-- the closure of the incidence points adds no complex point -/
theorem surface_hclosed (p : Point ⟶ ambient E line)
    (hp : p.left center ∈ closure (points Q line lineValue)) :
    p.left center ∈ points Q line lineValue := by
  obtain ⟨τ, σ, n, hn⟩ := ambientChart_cover h (p.left center)
  have hr : Set.range (ptInv ≫ p).left ⊆ Set.range (chartU h τ σ).left := by
    rintro _ ⟨x, rfl⟩
    have hx : (ptInv ≫ p).left x = p.left center := by
      change p.left (ptInv.left x) = _
      congr 1
      exact Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [hx, ← hn]
    exact ⟨n, rfl⟩
  obtain ⟨f, hf⟩ := chart_lift h τ σ (ptInv ≫ p) hr
  have hp1 : p = affPoint f ≫ chartU h τ σ := by
    rw [affPoint_eq, Category.assoc, ← hf, ← Category.assoc, pt_ptInv, Category.id_comp]
  have hc : p.left center = (chartU h τ σ).left ((affPoint f).left center) := by
    rw [hp1]
    rfl
  rw [hc] at hp ⊢
  have hker := (chart_closure_points h Q hq lineValue_injective τ σ _).mp hp
  rw [affPoint_center] at hker
  have hfe := eqs_of_ker_le τ σ f hker
  refine ⟨pt ≫ chartAt h τ σ (f ∘ ambientVar σ) (map_hw f (ambientVar_eq σ)), _, ?_,
    chart_line h τ σ _ _, (incidence_chart h Q hq τ σ _ _).mpr hfe⟩
  rw [← affPoint_chartAt h f τ σ (ambientVar σ) (ambientVar_eq σ)]
  rfl

theorem ambient_proper (hE : IsAbelianVariety E) : IsProper (ambient E line).hom := by
  have : IsProper E.X.hom := hE.2.2
  first
  | infer_instance
  | (dsimp [ambient, fourthPower, product]; infer_instance)

theorem surface_proper (hE : IsAbelianVariety E) : IsProper (surface Q line lineValue).hom := by
  have := ambient_proper hE
  change IsProper ((graphIdeal Q line lineValue).subschemeι ≫ (ambient E line).hom)
  infer_instance

include hq in
theorem surface_graphData (hE : IsAbelianVariety E) (q : E.X ⟶ line)
    (hq' : ∀ p : Point ⟶ E.X, (p ≫ q).left = lineValue (Q.q p)) :
    ∃ D : GraphData Q (project Q line lineValue),
      ∀ x, (x ≫ parameterMap Q line lineValue).left = lineValue (D.z x) := by
  have := ambient_proper hE
  exact graphData_exists Q line lineValue hE lineValue_injective lineValue_surjective
    lineValue_hom q hq' (surface_hclosed h Q hq)

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ)

/-- a complex point of the ambient space whose power part lies in the chart `σ` lies in an ambient chart with that `σ` -/
theorem point_in_chart (σ : Fin 4 → Bool) (y : Point ⟶ ambient E line)
    (r : PowerRing σ →ₐ[ℂ] ℂ)
    (hy : y ≫ fst _ _ = affPoint r ≫ powerAt h σ (powerVar σ) (powerVar_eq σ)) :
    ∃ (τ : Bool) (f : AmbientRing σ →ₐ[ℂ] ℂ), y = affPoint f ≫ chartU h τ σ ∧
      ∀ j, f (ambientVar σ (some j)) = r (powerVar σ j) := by
  obtain ⟨τ, t, ht⟩ := line_exists (ptInv ≫ y ≫ snd _ _)
  let w : Var → ℂ := fun v ↦ v.elim t (fun j ↦ r (powerVar σ j))
  have hw : ∀ i, cubicEq (σ i) (w (some (i,false))) (w (some (i,true))) = 0 :=
    fun i ↦ map_cubic r (powerVar_eq σ i)
  obtain ⟨f, hf⟩ := ambient_lift σ w hw
  refine ⟨τ, f, ?_, fun j ↦ congrFun hf (some j)⟩
  have e1 : affPoint f ≫ chartU h τ σ = pt ≫ chartAt h τ σ w hw := by
    rw [affPoint_eq, Category.assoc]
    exact congrArg (fun k ↦ pt ≫ k) (chartAt_lift h τ σ (ambientVar_eq σ) hw f hf)
  rw [e1]
  apply CartesianMonoidalCategory.hom_ext
  · rw [hy, Category.assoc, chartAt, lift_fst, affPoint_eq r, Category.assoc, powerAt_comp]
    rfl
  · have e2 : y ≫ snd _ _ = pt ≫ linePart τ t := by
      rw [← ht, ← Category.assoc, pt_ptInv, Category.id_comp]
    rw [e2, Category.assoc, chartAt, lift_snd]
    rfl

variable (Q : DoubleCover E) (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

include hq in
/-- a complex point of the surface over the chart `fun _ ↦ false` of the fourth power solves the chart equations -/
theorem surface_eqs (x : Point ⟶ surface Q line lineValue)
    (r : PowerRing (fun _ ↦ false) →ₐ[ℂ] ℂ)
    (hx : x ≫ project Q line lineValue =
      affPoint r ≫ powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)) :
    ∃ (τ : Bool) (p : Var → ℂ), (∀ k, eqs τ (fun _ ↦ false) p k = 0) ∧
      ∀ j, p (some j) = r (powerVar _ j) := by
  have hy : (x ≫ inclusion Q line lineValue) ≫ fst _ _ =
      affPoint r ≫ powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _) := by
    rw [Category.assoc]
    exact hx
  obtain ⟨τ, f, hf, hfr⟩ := point_in_chart h _ _ r hy
  refine ⟨τ, f ∘ ambientVar _, ?_, hfr⟩
  have hc : (chartU h τ (fun _ ↦ false)).left ((affPoint f).left center) =
      (inclusion Q line lineValue).left (x.left center) := by
    have e : (x ≫ inclusion Q line lineValue).left center =
        (inclusion Q line lineValue).left (x.left center) := rfl
    rw [← e, hf]
    rfl
  have hmem : (chartU h τ (fun _ ↦ false)).left ((affPoint f).left center) ∈
      closure (points Q line lineValue) := by
    rw [hc, ← inclusion_range]
    exact ⟨_, rfl⟩
  have hker := (chart_closure_points h Q hq lineValue_injective τ _ _).mp hmem
  rw [affPoint_center] at hker
  exact eqs_of_ker_le τ _ f hker

include hq in
/-- the relation a*b = c*d holds at every complex point of the surface over the chart -/
theorem surface_relation (hE : IsAbelianVariety E) (x : Point ⟶ surface Q line lineValue)
    (r : PowerRing (fun _ ↦ false) →ₐ[ℂ] ℂ)
    (hx : x ≫ project Q line lineValue =
      affPoint r ≫ powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)) :
    r relA * r relB = r relC * r relD := by
  obtain ⟨τ, p, hp, hpr⟩ := surface_eqs h Q hq x r hx
  have key := relation τ _ p hp
  have hN : ∀ i, r (pN i) = jN (fun _ ↦ false) p i := fun i ↦ by
    rw [pN, map_qNum, jN, hpr]
  have hD : ∀ i, r (pD i) = jD (fun _ ↦ false) p i := fun i ↦ by
    rw [pD, map_qDen, jD, hpr]
  simp only [relA, relB, relC, relD, map_mul, map_sub, map_ofNat, hN, hD]
  linear_combination key

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

include hq in
/-- the image of the surface in the fourth power is singular -/
theorem surface_not_smooth (hE : IsAbelianVariety E)
    (hdual : ∃ (δ ε : PowerRing (fun _ ↦ false) →ₐ[ℂ] DualNumber ℂ)
      (vδ vε : DualPoint ⟶ surface Q line lineValue),
      vδ.left ≫ (project Q line lineValue).left = Spec.map (CommRingCat.ofHom δ.toRingHom) ≫
        (powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)).left ∧
      vε.left ≫ (project Q line lineValue).left = Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
        (powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)).left ∧
      (∀ s, (δ s).fst = (ε s).fst) ∧ (δ relA).fst = 0 ∧ (δ relB).fst = 0 ∧ (δ relC).fst = 0 ∧
      (δ relD).fst = 0 ∧
      (δ relB).snd * (ε relA).snd + (δ relA).snd * (ε relB).snd ≠
        (δ relD).snd * (ε relC).snd + (δ relC).snd * (ε relD).snd) :
    ¬ AlgebraicGeometry.Smooth ((project Q line lineValue).left.imageι ≫ (fourthPower E).X.hom) := by
  obtain ⟨δ, ε, vδ, vε, hδ, hε, same, ha, hb, hc, hd, hne⟩ := hdual
  have := surface_proper Q hE
  have : AlgebraicGeometry.IsReduced (surface Q line lineValue).left :=
    vanishing_reduced (.closure (points Q line lineValue))
  have : IsProper E.X.hom := hE.2.2
  have : IsSeparated (fourthPower E).X.hom := by
    first
    | infer_instance
    | (dsimp [fourthPower, product]; infer_instance)
  have : QuasiCompact (project Q line lineValue).left := by
    have : QuasiCompact ((project Q line lineValue).left ≫ (fourthPower E).X.hom) := by
      rw [Over.w (project Q line lineValue)]
      infer_instance
    exact QuasiCompact.of_comp _ (fourthPower E).X.hom
  have := powerChart_open h (fun _ ↦ false)
  exact image_not_smooth (project Q line lineValue)
    (powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)) relA relB relC relD
    (fun x r hx ↦ surface_relation h Q hq hE x r hx) δ ε vδ vε hδ hε same ha hb hc hd hne

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

/-- the complex point of a maximal ideal of the ambient chart -/
theorem maximal_point (σ : Fin 4 → Bool) (m : Ideal (AmbientRing σ)) [m.IsMaximal] :
    ∃ f : AmbientRing σ →ₐ[ℂ] ℂ, RingHom.ker f = m := by
  letI : Field (AmbientRing σ ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite ℂ (AmbientRing σ ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  have hb : Function.Bijective (algebraMap ℂ (AmbientRing σ ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let r : ℂ ≃ₐ[ℂ] AmbientRing σ ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hb
  refine ⟨r.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m), ?_⟩
  ext x
  rw [RingHom.mem_ker]
  change r.symm (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [map_eq_zero_iff _ r.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

include hq in
/-- every point of the surface has a local model étale over the plane -/
theorem surface_neighborhood (hE : IsAbelianVariety E)
    (htwo : ∀ (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ), (∀ k, eqs τ σ p k = 0) →
      ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0)
    (x : (surface Q line lineValue).left) :
    ∃ (τ : Bool) (σ : Fin 4 → Bool) (s : MvPolynomial Var ℂ)
      (φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Loc (polys τ σ) s)
      (j : Spec (CommRingCat.of (Loc (polys τ σ) s)) ⟶ (surface Q line lineValue).left),
      φ.toRingHom.Etale ∧ IsOpenImmersion j ∧ x ∈ Set.range j ∧
      j ≫ (inclusion Q line lineValue).left =
        Spec.map (CommRingCat.ofHom ((algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)).comp
          (chartMap τ σ))) ≫ (chartU h τ σ).left := by
  obtain ⟨τ, σ, n, hn⟩ := ambientChart_cover h ((inclusion Q line lineValue).left x)
  have hxZ : (chartU h τ σ).left n ∈ closure (points Q line lineValue) := by
    rw [← inclusion_range]
    exact ⟨x, hn.symm⟩
  have hker := (chart_closure_points h Q hq lineValue_injective τ σ n).mp hxZ
  obtain ⟨m, hm, hnm⟩ := Ideal.exists_le_maximal n.asIdeal n.isPrime.ne_top
  obtain ⟨f, hf⟩ := maximal_point σ m
  have hfe := eqs_of_ker_le τ σ f (by rw [hf]; exact hker.trans hnm)
  obtain ⟨s, hs, φ, hφ⟩ := chart_etale τ σ (f ∘ ambientVar σ) hfe (htwo τ σ _ hfe)
  letI := φ.toRingHom.toAlgebra
  have : Algebra.Etale PlaneRing (Loc (polys τ σ) s) := hφ
  obtain ⟨hred, -⟩ := etale_idempotents (A := PlaneRing) (T := Loc (polys τ σ) s)
  obtain ⟨j, hj, hjeq⟩ := local_model h Q hq hE τ σ s hred
  have hns : Ideal.Quotient.mk _ s ∉ n.asIdeal := by
    intro hsn
    have h1 : Ideal.Quotient.mk _ s ∈ RingHom.ker f := hf ▸ hnm hsn
    rw [RingHom.mem_ker, ambient_aeval] at h1
    apply hs
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact h1
  have hP : n ∈ Set.range (PrimeSpectrum.comap (chartMap τ σ)) := by
    rw [_root_.range_comap_of_surjective _ (chartMap τ σ) (Ideal.Quotient.factor_surjective _)]
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hker
  obtain ⟨P, hPn⟩ := hP
  have hPs : P ∈ Set.range
      (PrimeSpectrum.comap (algebraMap (ChartRing τ σ) (Loc (polys τ σ) s))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Loc (polys τ σ) s)
      (Ideal.Quotient.mk _ s), SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro hmem
    apply hns
    rw [← hPn]
    exact hmem
  obtain ⟨w₀, hw⟩ := hPs
  let w : Spec (CommRingCat.of (Loc (polys τ σ) s)) := w₀
  have : IsClosedImmersion (inclusion Q line lineValue).left :=
    inferInstanceAs (IsClosedImmersion (graphIdeal Q line lineValue).subschemeι)
  have hjx : j w = x := by
    apply (inclusion Q line lineValue).left.isClosedEmbedding.injective
    have e : (j ≫ (inclusion Q line lineValue).left) w = (inclusion Q line lineValue).left x := by
      rw [hjeq, Scheme.Hom.comp_apply, ← hn]
      congr 1
      change PrimeSpectrum.comap ((algebraMap _ _).comp (chartMap τ σ)) w = n
      rw [PrimeSpectrum.comap_comp_apply, hw, hPn]
    rwa [Scheme.Hom.comp_apply] at e
  exact ⟨τ, σ, s, φ, j, hφ, hj, ⟨w, hjx⟩, hjeq⟩

include hq in
/-- the surface is covered by open sets étale over the plane -/
theorem surface_planeCharts (hE : IsAbelianVariety E)
    (htwo : ∀ (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ), (∀ k, eqs τ σ p k = 0) →
      ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0) :
    PlaneCharts (surface Q line lineValue) := by
  intro x
  obtain ⟨τ, σ, s, φ, j, hφ, hj, ⟨w, hjx⟩, hjeq⟩ := surface_neighborhood h Q hq hE htwo x
  refine ⟨j.opensRange, ⟨w, hjx⟩,
    j.isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom φ.toRingHom), ?_, ?_⟩
  · have : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
      (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr hφ
    infer_instance
  · have e1 : j.isoOpensRange.inv ≫ j = j.opensRange.ι := Scheme.Hom.isoOpensRange_inv_comp j
    have e2 : (chartU h τ σ).left ≫ (ambient E line).hom = (aff (AmbientRing σ)).hom := Over.w _
    change _ = j.opensRange.ι ≫ (inclusion Q line lineValue).left ≫ (ambient E line).hom
    rw [← e1]
    simp only [Category.assoc]
    rw [← Category.assoc j, hjeq]
    simp only [Category.assoc]
    rw [e2]
    congr 1
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ PlaneRing)) =
      Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AmbientRing σ)))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change φ (algebraMap ℂ PlaneRing c) = algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)
      (chartMap τ σ (algebraMap ℂ (AmbientRing σ) c))
    rw [φ.commutes, IsScalarTower.algebraMap_apply ℂ (ChartRing τ σ) (Loc (polys τ σ) s)]
    congr 1

include hq in
/-- a dual-number point of the surface lies in an ambient chart and solves the chart equations -/
theorem dual_chart (hE : IsAbelianVariety E)
    (htwo : ∀ (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ), (∀ k, eqs τ σ p k = 0) →
      ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0)
    (V : DualPoint ⟶ surface Q line lineValue) :
    ∃ (τ : Bool) (σ : Fin 4 → Bool) (g : AmbientRing σ →ₐ[ℂ] DualNumber ℂ),
      V ≫ inclusion Q line lineValue = affMap g ≫ chartU h τ σ ∧
      ∀ k, eqs τ σ (g ∘ ambientVar σ) k = 0 := by
  obtain ⟨τ, σ, s, φ, j, -, hj, hx, hjeq⟩ := surface_neighborhood h Q hq hE htwo
    (V.left (IsLocalRing.closedPoint (DualNumber ℂ)))
  have hr : Set.range V.left ⊆ Set.range j := by
    rintro _ ⟨b, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint b).map V.left.continuous).mem_open
      j.opensRange.isOpen hx
  let V' := IsOpenImmersion.lift j V.left hr
  have hV' : V' ≫ j = V.left := IsOpenImmersion.lift_fac _ _ _
  let ψ := Spec.preimage V'
  have hψ : Spec.map ψ = V' := Spec.map_preimage V'
  have hc : (V ≫ inclusion Q line lineValue).left = Spec.map (CommRingCat.ofHom
      ((algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)).comp (chartMap τ σ)) ≫ ψ) ≫
        (chartU h τ σ).left := by
    rw [Spec.map_comp, Category.assoc, hψ, ← hjeq]
    change V.left ≫ (inclusion Q line lineValue).left = V' ≫ j ≫ (inclusion Q line lineValue).left
    rw [← hV', Category.assoc]
  have hrk : Set.range (V ≫ inclusion Q line lineValue).left ⊆ Set.range (chartU h τ σ).left := by
    rintro _ ⟨b, rfl⟩
    have e : (V ≫ inclusion Q line lineValue).left b = (chartU h τ σ).left
        ((Spec.map (CommRingCat.ofHom ((algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)).comp
          (chartMap τ σ)) ≫ ψ)) b) := by
      rw [hc]
      rfl
    rw [e]
    exact Set.mem_range_self _
  obtain ⟨g, hg⟩ := chart_lift h (A := DualNumber ℂ) τ σ (V ≫ inclusion Q line lineValue) hrk
  have hge : CommRingCat.ofHom g.toRingHom = CommRingCat.ofHom
      ((algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)).comp (chartMap τ σ)) ≫ ψ := by
    apply Spec.map_injective
    have := ambientChart_open h τ σ
    apply (cancel_mono (chartU h τ σ).left).mp
    rw [← hc]
    exact (congrArg CommaMorphism.left hg).symm
  refine ⟨τ, σ, g, hg, fun k ↦ ?_⟩
  have h1 : g (Ideal.Quotient.mk _ (polys τ σ k)) = 0 := by
    have e := congrArg (fun u : CommRingCat.of (AmbientRing σ) ⟶ CommRingCat.of (DualNumber ℂ) ↦
      u.hom (Ideal.Quotient.mk _ (polys τ σ k))) hge
    refine e.trans ?_
    change ψ.hom (algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)
      (chartMap τ σ (Ideal.Quotient.mk _ (polys τ σ k)))) = 0
    have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (polys τ σ))) (polys τ σ k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
    rw [Ideal.Quotient.factor_mk, h0, map_zero, map_zero]
  rw [ambient_aeval, aeval_polys'] at h1
  exact h1

include hq in
/-- the projection to the fourth power is injective on dual-number points over each point -/
theorem surface_jets (hE : IsAbelianVariety E)
    (htwo : ∀ (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ), (∀ k, eqs τ σ p k = 0) →
      ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0)
    (x : Point ⟶ surface Q line lineValue) (v : DualPoint ⟶ surface Q line lineValue)
    (hx : origin ≫ v.left = x.left)
    (hva : v ≫ project Q line lineValue = projection ≫ x ≫ project Q line lineValue) :
    v = projection ≫ x := by
  obtain ⟨τ, σ, g, hg, heqs⟩ := dual_chart h Q hq hE htwo v
  let g0 : AmbientRing σ →ₐ[ℂ] DualNumber ℂ :=
    (Algebra.ofId ℂ (DualNumber ℂ)).comp ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp g)
  have hx' : projection ≫ x ≫ inclusion Q line lineValue = affMap g0 ≫ chartU h τ σ := by
    apply Over.OverMorphism.ext
    have e1 : x.left ≫ (inclusion Q line lineValue).left =
        origin ≫ Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (chartU h τ σ).left := by
      rw [← hx, Category.assoc]
      congr 1
      exact congrArg CommaMorphism.left hg
    change DualPoint.hom ≫ x.left ≫ (inclusion Q line lineValue).left =
      Spec.map (CommRingCat.ofHom g0.toRingHom) ≫ (chartU h τ σ).left
    rw [e1]
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (chartU h τ σ).left = _
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hc (i : Fin 4) : (affMap g ≫ chartU h τ σ) ≫ fst _ _ ≫ coord E i =
      (affMap g0 ≫ chartU h τ σ) ≫ fst _ _ ≫ coord E i := by
    rw [← hg, ← hx']
    simp only [Category.assoc]
    have e := congrArg (· ≫ coord E i) hva
    simp only [project, Category.assoc] at e
    exact e
  have hw (q : Fin 4 × Bool) : g (ambientVar σ (some q)) = g0 (ambientVar σ (some q)) := by
    obtain ⟨i, b⟩ := q
    have e := hc i
    rw [chartAt_comp, chartAt_comp, chartAt_fst, chartAt_fst] at e
    have e' := curvePart_injective h e
    cases b
    · exact e'.1
    · exact e'.2
  let p : Var → ℂ := fun u ↦ (g (ambientVar σ u)).fst
  let t : Var → ℂ := fun u ↦ (g (ambientVar σ u)).snd
  have hjet : jet p t = g ∘ ambientVar σ := by
    funext u
    apply TrivSqZeroExt.ext
    · exact jet_fst p t u
    · exact jet_snd p t u
  have hT : IsTangent τ σ p t := fun k ↦ by rw [hjet]; exact heqs k
  have hp : ∀ k, eqs τ σ p k = 0 := fun k ↦ by
    have e := fst_eqs τ σ p t k
    rw [hT k, TrivSqZeroExt.fst_zero] at e
    exact e.symm
  have ht0 : t = 0 := tangent_unramified τ σ p hp t hT (fun q ↦ by
    change (g (ambientVar σ (some q))).snd = 0
    rw [hw q]
    show (algebraMap ℂ (DualNumber ℂ) ((g (ambientVar σ (some q))).fst)).snd = 0
    rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl])
  have hgg : g = g0 := ambient_hom_ext (fun u ↦ by
    apply TrivSqZeroExt.ext
    · rfl
    · show (g (ambientVar σ u)).snd = (algebraMap ℂ (DualNumber ℂ) ((g (ambientVar σ u)).fst)).snd
      rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl]
      exact congrFun ht0 u)
  have heq : v ≫ inclusion Q line lineValue = (projection ≫ x) ≫ inclusion Q line lineValue := by
    rw [hg, hgg, ← hx', Category.assoc]
  apply Over.OverMorphism.ext
  apply (cancel_mono (graphIdeal Q line lineValue).subschemeι).mp
  exact congrArg CommaMorphism.left heq

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
noncomputable section
namespace QuadraticProjection.Pencils

/-- first-order version of `onGraph`: a tangent direction to a graph curve -/
def onTangent (g : Graph) (u v z du dv dz : ℂ) : Prop :=
  g.n.slope z * dz * v + g.n.value z * dv = g.d.slope z * dz * u + g.d.value z * du

/-- two transverse graph curves through one point force the parameter direction to vanish -/
theorem cross_tangent (A B C D A' B' C' D' u v du dv dz : ℂ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hi : A * v = B * u) (hj : C * v = D * u) (hcross : A * D - C * B = 0)
    (ti : A' * dz * v + A * dv = B' * dz * u + B * du)
    (tj : C' * dz * v + C * dv = D' * dz * u + D * du)
    (hT : A' * D + A * D' ≠ C' * B + C * B') : dz = 0 := by
  have hT0 : A' * D + A * D' - (C' * B + C * B') ≠ 0 := sub_ne_zero.mpr hT
  rcases hne with hu | hv
  · have key : dz * (u * (A' * D + A * D' - (C' * B + C * B'))) = 0 := by
      linear_combination C * ti - A * tj - du * hcross - dz * A' * hj + dz * C' * hi
    exact (mul_eq_zero.mp key).resolve_right (mul_ne_zero hu hT0)
  · have key : dz * (v * (A' * D + A * D' - (C' * B + C * B'))) = 0 := by
      linear_combination D * ti - B * tj - dv * hcross + dz * D' * hi - dz * B' * hj
    exact (mul_eq_zero.mp key).resolve_right (mul_ne_zero hv hT0)

/-- a tangent direction with no parameter part is proportional to the point -/
theorem tangent_proportional (A B u v du dv : ℂ) (hne : A ≠ 0 ∨ B ≠ 0)
    (hi : A * v = B * u) (ht : A * dv = B * du) : dv * u = du * v := by
  rcases hne with hA | hB
  · have key : A * (dv * u - du * v) = 0 := by linear_combination u * ht - du * hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hA)
  · have key : B * (dv * u - du * v) = 0 := by linear_combination v * ht - dv * hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hB)

/-- the derivative of the first pencil equation at a ramification point of its factor -/
theorem tangent_first_alg (bn bd u v du dv z e dz dt N1 D1 qn qd cS : ℂ)
    (he : e ≠ 0) (hD1 : D1 ≠ 0) (hb : N1 * bd = D1 * bn) (hi : bn * v = bd * z * u)
    (hW : z * e * qd - e * qn = cS) (hdz : e ^ 2 * dz = -cS * dt)
    (hd0 : du * (z * e) * D1 + u * (qn * dt) * D1 - dv * e * N1 - v * (qd * dt) * N1 = 0) :
    bn * dv = bd * dz * u + bd * z * du := by
  have key : (bn * dv - (bd * dz * u + bd * z * du)) * (e ^ 2 * D1) = 0 := by
    linear_combination (-(bd * e)) * hd0 - (e ^ 2 * dv + e * v * qd * dt) * hb -
      (D1 * e * dt * qd) * hi - (D1 * bd * u) * hdz - (D1 * bd * u * dt) * hW
  have h := (mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero 2 he) hD1)
  linear_combination h

/-- the derivative of the second pencil equation at a ramification point of its factor -/
theorem tangent_second_alg (bn bd u v du dv z e dz dt N2 D2 qn qd cS : ℂ)
    (he : e ≠ 0) (hD2 : D2 ≠ 0) (hb : N2 * bd = D2 * bn)
    (hi : (2 * bn - bd * z + 2 * bn * z ^ 2) * v = (bn - bd * z + bn * z ^ 2) * u)
    (hW : z * e * qd - e * qn = cS) (hdz : e ^ 2 * dz = -cS * dt)
    (hd1 : (du - dv) * (z * e) * e * D2 + (u - v) * ((qn * dt) * e + (z * e) * (qd * dt)) * D2 -
      (du - 2 * dv) * (e ^ 2 + (z * e) ^ 2) * N2 -
      (u - 2 * v) * (2 * e * (qd * dt) + 2 * (z * e) * (qn * dt)) * N2 = 0) :
    (-bd + 4 * bn * z) * dz * v + (2 * bn - bd * z + 2 * bn * z ^ 2) * dv =
      (-bd + 2 * bn * z) * dz * u + (bn - bd * z + bn * z ^ 2) * du := by
  have key : ((-bd + 4 * bn * z) * dz * v + (2 * bn - bd * z + 2 * bn * z ^ 2) * dv -
      ((-bd + 2 * bn * z) * dz * u + (bn - bd * z + bn * z ^ 2) * du)) * (e ^ 3 * D2) = 0 := by
    linear_combination (bd * e) * hd1 +
      (e ^ 2 * ((du - 2 * dv) * e * (1 + z ^ 2) + 2 * (u - 2 * v) * (qd * dt + z * (qn * dt)))) * hb -
      (2 * D2 * e ^ 2 * dt * qd) * hi +
      (D2 * e * ((-bd + 4 * bn * z) * v - (-bd + 2 * bn * z) * u)) * hdz +
      (D2 * e * dt * ((-bd + 4 * bn * z) * v - (-bd + 2 * bn * z) * u)) * hW
  have h := (mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero 3 he) hD2)
  linear_combination h

/-- the derivative of the third pencil equation at a ramification point of its factor -/
theorem tangent_third_alg (bn bd u v du dv z e dz dt N3 D3 qn qd cS : ℂ)
    (he : e ≠ 0) (hD3 : D3 ≠ 0) (hb : N3 * bd = D3 * bn)
    (hi : (3 * bn - bd * z + 6 * bn * z ^ 2) * v = (bn - bd * z + 2 * bn * z ^ 2) * u)
    (hW : z * e * qd - e * qn = cS) (hdz : e ^ 2 * dz = -cS * dt)
    (hd2 : (du - dv) * (z * e) * e * D3 + (u - v) * ((qn * dt) * e + (z * e) * (qd * dt)) * D3 -
      (du - 3 * dv) * (e ^ 2 + 2 * (z * e) ^ 2) * N3 -
      (u - 3 * v) * (2 * e * (qd * dt) + 4 * (z * e) * (qn * dt)) * N3 = 0) :
    (-bd + 12 * bn * z) * dz * v + (3 * bn - bd * z + 6 * bn * z ^ 2) * dv =
      (-bd + 4 * bn * z) * dz * u + (bn - bd * z + 2 * bn * z ^ 2) * du := by
  have key : ((-bd + 12 * bn * z) * dz * v + (3 * bn - bd * z + 6 * bn * z ^ 2) * dv -
      ((-bd + 4 * bn * z) * dz * u + (bn - bd * z + 2 * bn * z ^ 2) * du)) * (e ^ 3 * D3) = 0 := by
    linear_combination (bd * e) * hd2 +
      (e ^ 2 * ((du - 3 * dv) * e * (1 + 2 * z ^ 2) +
        (u - 3 * v) * (2 * (qd * dt) + 4 * z * (qn * dt)))) * hb -
      (2 * D3 * e ^ 2 * dt * qd) * hi +
      (D3 * e * ((-bd + 12 * bn * z) * v - (-bd + 4 * bn * z) * u)) * hdz +
      (D3 * e * dt * ((-bd + 12 * bn * z) * v - (-bd + 4 * bn * z) * u)) * hW
  have h := (mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero 3 he) hD3)
  linear_combination h

section
variable {τ : Bool} {σ : Fin 4 → Bool} {p w : Var → ℂ} {z dz : ℂ}

theorem jet_wronskian (hz : jn τ p = z * jd τ p) :
    z * jd τ p * qDS τ - jd τ p * qNS τ = chartSign τ := by
  have h : jn τ p * qDS τ - jd τ p * qNS τ = chartSign τ := qWronskian τ (p none)
  rw [hz] at h
  linear_combination h

/-- at a ramification point of the base factor the point lies on a base graph, tangentially -/
theorem ram_graph_base (hp : ∀ k, eqs τ σ p k = 0) (hw : IsTangent τ σ p w)
    (hy : p (some (0,true)) = 0) :
    ∃ b : Level, onGraph Pencil.base b (jN σ p 0) (jD σ p 0) z ∧
      onTangent (graph Pencil.base b) (jN σ p 0) (jD σ p 0) z
        (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) dz := by
  obtain ⟨b, hb⟩ := branch (σ 0) _ _ (hp (Sum.inl 0)) hy
  have hx0 : w (some (0,false)) = 0 := tangent_branch hp hw 0 hy
  refine ⟨b, graph_base b _ _ z hb, ?_⟩
  simp only [onTangent, graph, Binary.value, Binary.slope]
  rw [hx0]
  push_cast
  ring

/-- at a ramification point of the first factor the point lies on a first graph, tangentially -/
theorem ram_graph_first (hp : ∀ k, eqs τ σ p k = 0) (hw : IsTangent τ σ p w)
    (he : jd τ p ≠ 0) (hz : jn τ p = z * jd τ p)
    (hdz : jd τ p ^ 2 * dz = -chartSign τ * w none) (hy : p (some (1,true)) = 0) :
    ∃ b : Level, onGraph Pencil.first b (jN σ p 0) (jD σ p 0) z ∧
      onTangent (graph Pencil.first b) (jN σ p 0) (jD σ p 0) z
        (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) dz := by
  obtain ⟨b, hb⟩ := branch (σ 1) _ _ (hp (Sum.inl 1)) hy
  have hND := level_factor b (jN σ p 1) (jD σ p 1) (qPair _ _) hb
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have hx1 : w (some (1,false)) = 0 := tangent_branch hp hw 1 hy
  have hg : onGraph Pencil.first b (jN σ p 0) (jD σ p 0) z :=
    graph_first b _ _ _ _ _ _ z (qPair _ _) hb e0 he hz
  refine ⟨b, hg, ?_⟩
  have hgg : (b.num : ℂ) * jD σ p 0 = (b.den : ℂ) * z * jN σ p 0 := by
    have h := hg
    simp only [onGraph, graph, Binary.value] at h
    push_cast at h
    linear_combination h
  have d0 := tangent_pencil hw 0
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx1] at d0
  rw [hz] at d0
  simp only [onTangent, graph, Binary.value, Binary.slope]
  push_cast
  linear_combination tangent_first_alg (b.num : ℂ) (b.den : ℂ) (jN σ p 0) (jD σ p 0)
    (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) z (jd τ p) dz (w none)
    (jN σ p 1) (jD σ p 1) (qNS τ) (qDS τ) (chartSign τ) he hND.2 hb hgg (jet_wronskian hz) hdz
    (by linear_combination d0)

/-- at a ramification point of the second factor the point lies on a second graph, tangentially -/
theorem ram_graph_second (hp : ∀ k, eqs τ σ p k = 0) (hw : IsTangent τ σ p w)
    (he : jd τ p ≠ 0) (hz : jn τ p = z * jd τ p)
    (hdz : jd τ p ^ 2 * dz = -chartSign τ * w none) (hy : p (some (2,true)) = 0) :
    ∃ b : Level, onGraph Pencil.second b (jN σ p 0) (jD σ p 0) z ∧
      onTangent (graph Pencil.second b) (jN σ p 0) (jD σ p 0) z
        (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) dz := by
  obtain ⟨b, hb⟩ := branch (σ 2) _ _ (hp (Sum.inl 2)) hy
  have hND := level_factor b (jN σ p 2) (jD σ p 2) (qPair _ _) hb
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have hx2 : w (some (2,false)) = 0 := tangent_branch hp hw 2 hy
  have hg : onGraph Pencil.second b (jN σ p 0) (jD σ p 0) z :=
    graph_second b _ _ _ _ _ _ z (qPair _ _) hb e1 he hz
  refine ⟨b, hg, ?_⟩
  have hgg : (2 * (b.num : ℂ) - (b.den : ℂ) * z + 2 * (b.num : ℂ) * z ^ 2) * jD σ p 0 =
      ((b.num : ℂ) - (b.den : ℂ) * z + (b.num : ℂ) * z ^ 2) * jN σ p 0 := by
    have h := hg
    simp only [onGraph, graph, Binary.value] at h
    push_cast at h
    linear_combination h
  have d1 := tangent_pencil hw 1
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx2] at d1
  rw [hz] at d1
  simp only [onTangent, graph, Binary.value, Binary.slope]
  push_cast
  linear_combination tangent_second_alg (b.num : ℂ) (b.den : ℂ) (jN σ p 0) (jD σ p 0)
    (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) z (jd τ p) dz (w none)
    (jN σ p 2) (jD σ p 2) (qNS τ) (qDS τ) (chartSign τ) he hND.2 hb hgg (jet_wronskian hz) hdz
    (by linear_combination d1)

/-- at a ramification point of the third factor the point lies on a third graph, tangentially -/
theorem ram_graph_third (hp : ∀ k, eqs τ σ p k = 0) (hw : IsTangent τ σ p w)
    (he : jd τ p ≠ 0) (hz : jn τ p = z * jd τ p)
    (hdz : jd τ p ^ 2 * dz = -chartSign τ * w none) (hy : p (some (3,true)) = 0) :
    ∃ b : Level, onGraph Pencil.third b (jN σ p 0) (jD σ p 0) z ∧
      onTangent (graph Pencil.third b) (jN σ p 0) (jD σ p 0) z
        (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) dz := by
  obtain ⟨b, hb⟩ := branch (σ 3) _ _ (hp (Sum.inl 3)) hy
  have hND := level_factor b (jN σ p 3) (jD σ p 3) (qPair _ _) hb
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 := hp (Sum.inr 2)
  have hx3 : w (some (3,false)) = 0 := tangent_branch hp hw 3 hy
  have hg : onGraph Pencil.third b (jN σ p 0) (jD σ p 0) z :=
    graph_third b _ _ _ _ _ _ z (qPair _ _) hb e2 he hz
  refine ⟨b, hg, ?_⟩
  have hgg : (3 * (b.num : ℂ) - (b.den : ℂ) * z + 6 * (b.num : ℂ) * z ^ 2) * jD σ p 0 =
      ((b.num : ℂ) - (b.den : ℂ) * z + 2 * (b.num : ℂ) * z ^ 2) * jN σ p 0 := by
    have h := hg
    simp only [onGraph, graph, Binary.value] at h
    push_cast at h
    linear_combination h
  have d2 := tangent_pencil hw 2
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx3] at d2
  rw [hz] at d2
  simp only [onTangent, graph, Binary.value, Binary.slope]
  push_cast
  linear_combination tangent_third_alg (b.num : ℂ) (b.den : ℂ) (jN σ p 0) (jD σ p 0)
    (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) z (jd τ p) dz (w none)
    (jN σ p 3) (jD σ p 3) (qNS τ) (qDS τ) (chartSign τ) he hND.2 hb hgg (jet_wronskian hz) hdz
    (by linear_combination d2)

/-- two ramified factors: their branch curves are transverse, so dx_0 and dt vanish -/
theorem ram_pair_zero {i j : Pencil} {b c : Level} (hij : Earlier i j)
    (gi : onGraph i b (jN σ p 0) (jD σ p 0) z) (gj : onGraph j c (jN σ p 0) (jD σ p 0) z)
    (ti : onTangent (graph i b) (jN σ p 0) (jD σ p 0) z
      (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) dz)
    (tj : onTangent (graph j c) (jN σ p 0) (jD σ p 0) z
      (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) dz)
    (hdz : jd τ p ^ 2 * dz = -chartSign τ * w none) :
    w (some (0,false)) = 0 ∧ w none = 0 := by
  have hne : jN σ p 0 ≠ 0 ∨ jD σ p 0 ≠ 0 := qPair _ _
  have gi' : (graph i b).n.value z * jD σ p 0 = (graph i b).d.value z * jN σ p 0 := gi
  have gj' : (graph j c).n.value z * jD σ p 0 = (graph j c).d.value z * jN σ p 0 := gj
  have ti' : (graph i b).n.slope z * dz * jD σ p 0 +
      (graph i b).n.value z * (qDS (σ 0) * w (some (0,false))) =
    (graph i b).d.slope z * dz * jN σ p 0 +
      (graph i b).d.value z * (qNS (σ 0) * w (some (0,false))) := ti
  have tj' : (graph j c).n.slope z * dz * jD σ p 0 +
      (graph j c).n.value z * (qDS (σ 0) * w (some (0,false))) =
    (graph j c).d.slope z * dz * jN σ p 0 +
      (graph j c).d.value z * (qNS (σ 0) * w (some (0,false))) := tj
  have hcross : (graph i b).n.value z * (graph j c).d.value z -
      (graph j c).n.value z * (graph i b).d.value z = 0 := by
    have h := det_onGraph hne gi gj
    rw [cross, determinant_value] at h
    exact h
  have hdz0 : dz = 0 :=
    cross_tangent _ _ _ _ _ _ _ _ _ _ _ _ _ hne gi' gj' hcross ti' tj' (transverse hij hne gi gj)
  rw [hdz0] at ti' hdz
  have hprop := tangent_proportional ((graph i b).n.value z) ((graph i b).d.value z)
    (jN σ p 0) (jD σ p 0) (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false)))
    (graph_regular i b z) gi' (by linear_combination ti')
  have hW : jN σ p 0 * qDS (σ 0) - jD σ p 0 * qNS (σ 0) = chartSign (σ 0) := qWronskian _ _
  have hx0 : w (some (0,false)) = 0 := by
    have key : w (some (0,false)) * chartSign (σ 0) = 0 := by
      linear_combination hprop - w (some (0,false)) * hW
    exact (mul_eq_zero.mp key).resolve_right (chartSign_ne _)
  refine ⟨hx0, ?_⟩
  have key : chartSign τ * w none = 0 := by linear_combination hdz
  exact (mul_eq_zero.mp key).resolve_left (chartSign_ne τ)

/-- with dx_0 and dt gone, the non-degenerate equations kill the rest of the direction -/
theorem ram_finish (hp : ∀ k, eqs τ σ p k = 0) (hw : IsTangent τ σ p w)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0)
    (hx0 : w (some (0,false)) = 0) (ht : w none = 0)
    (hy : ∀ i : Fin 4, p (some (i,true)) ≠ 0 ∨ w (some (i,true)) = 0) : w = 0 := by
  have hx1 := rest_first hp hw h1 hx0 ht
  have hx23 := rest_second_third hp hw h2 h3 hx0 ht
  refine tangent_of_x hw ?_ ht hy
  intro i
  fin_cases i
  exacts [hx0, hx1, hx23.1, hx23.2]

end

/-- the pencil attached to a factor of the cover -/
def pen : Fin 4 → Pencil := ![Pencil.base, Pencil.first, Pencil.second, Pencil.third]

theorem pen_earlier {i j : Fin 4} (h : i < j) : Earlier (pen i) (pen j) := by
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd h (by decide)
      | exact Earlier.p01
      | exact Earlier.p02
      | exact Earlier.p03
      | exact Earlier.p12
      | exact Earlier.p13
      | exact Earlier.p23

section
variable {τ : Bool} {σ : Fin 4 → Bool} {p w : Var → ℂ} {z dz : ℂ}

/-- a ramified factor puts the base point on one of its graph curves -/
theorem ram_on_graph_of (hp : ∀ k, eqs τ σ p k = 0) (he : jd τ p ≠ 0)
    (hz : jn τ p = z * jd τ p) (i : Fin 4) (hy : p (some (i,true)) = 0) :
    ∃ b : Level, onGraph (pen i) b (jN σ p 0) (jD σ p 0) z := by
  fin_cases i
  · obtain ⟨b, hb⟩ := branch (σ 0) _ _ (hp (Sum.inl 0)) hy
    exact ⟨b, graph_base b _ _ z hb⟩
  · obtain ⟨b, hb⟩ := branch (σ 1) _ _ (hp (Sum.inl 1)) hy
    have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
    exact ⟨b, graph_first b _ _ _ _ _ _ z (qPair _ _) hb e0 he hz⟩
  · obtain ⟨b, hb⟩ := branch (σ 2) _ _ (hp (Sum.inl 2)) hy
    have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
        (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
    exact ⟨b, graph_second b _ _ _ _ _ _ z (qPair _ _) hb e1 he hz⟩
  · obtain ⟨b, hb⟩ := branch (σ 3) _ _ (hp (Sum.inl 3)) hy
    have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
        (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 := hp (Sum.inr 2)
    exact ⟨b, graph_third b _ _ _ _ _ _ z (qPair _ _) hb e2 he hz⟩

/-- the same, with the first-order information carried along -/
theorem ram_graph_of (hp : ∀ k, eqs τ σ p k = 0) (hw : IsTangent τ σ p w) (he : jd τ p ≠ 0)
    (hz : jn τ p = z * jd τ p) (hdz : jd τ p ^ 2 * dz = -chartSign τ * w none)
    (i : Fin 4) (hy : p (some (i,true)) = 0) :
    ∃ b : Level, onGraph (pen i) b (jN σ p 0) (jD σ p 0) z ∧
      onTangent (graph (pen i) b) (jN σ p 0) (jD σ p 0) z
        (qNS (σ 0) * w (some (0,false))) (qDS (σ 0) * w (some (0,false))) dz := by
  fin_cases i
  exacts [ram_graph_base hp hw hy, ram_graph_first hp hw he hz hdz hy,
    ram_graph_second hp hw he hz hdz hy, ram_graph_third hp hw he hz hdz hy]

/-- at the parameter value infinity a ramified factor pins the base coordinate -/
theorem ram_infinity_of (hp : ∀ k, eqs τ σ p k = 0) (hd0 : jd τ p = 0) (i : Fin 4)
    (hy : p (some (i,true)) = 0) :
    ∃ b : Level, jN σ p 0 = infinity (pen i) b * jD σ p 0 := by
  have hn : jn τ p ≠ 0 := (qPair τ (p none)).resolve_right (not_not.mpr hd0)
  fin_cases i
  · obtain ⟨b, hb⟩ := branch (σ 0) _ _ (hp (Sum.inl 0)) hy
    exact ⟨b, infinity_base b _ _ hb⟩
  · obtain ⟨b, hb⟩ := branch (σ 1) _ _ (hp (Sum.inl 1)) hy
    have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
    exact ⟨b, infinity_first b (jN σ p 0) (jD σ p 0) (jN σ p 1) (jD σ p 1) (jn τ p) (qPair _ _) hb
      (by linear_combination e0 + jD σ p 0 * jN σ p 1 * hd0) hn⟩
  · obtain ⟨b, hb⟩ := branch (σ 2) _ _ (hp (Sum.inl 2)) hy
    have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
        (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
    exact ⟨b, infinity_second b (jN σ p 0) (jD σ p 0) (jN σ p 2) (jD σ p 2) (jn τ p) (qPair _ _) hb
      (by linear_combination e1 + (-(jN σ p 0 - jD σ p 0) * jn τ p * jD σ p 2 +
        (jN σ p 0 - 2 * jD σ p 0) * jd τ p * jN σ p 2) * hd0) hn⟩
  · obtain ⟨b, hb⟩ := branch (σ 3) _ _ (hp (Sum.inl 3)) hy
    have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
        (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 := hp (Sum.inr 2)
    exact ⟨b, infinity_third b (jN σ p 0) (jD σ p 0) (jN σ p 3) (jD σ p 3) (jn τ p) (qPair _ _) hb
      (by linear_combination e2 + (-(jN σ p 0 - jD σ p 0) * jn τ p * jD σ p 3 +
        (jN σ p 0 - 3 * jD σ p 0) * jd τ p * jN σ p 3) * hd0) hn⟩

/-- two factors never ramify together at the parameter value infinity -/
theorem ram_pair_infinity (hp : ∀ k, eqs τ σ p k = 0) (hd0 : jd τ p = 0) {i j : Fin 4}
    (hlt : i < j) (hyi : p (some (i,true)) = 0) (hyj : p (some (j,true)) = 0) : False := by
  obtain ⟨b, hbi⟩ := ram_infinity_of hp hd0 i hyi
  obtain ⟨c, hcj⟩ := ram_infinity_of hp hd0 j hyj
  have hD0 : jD σ p 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hbi
    exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hbi)) h
  exact disjoint_at_infinity (pen_earlier hlt) b c (mul_right_cancel₀ hD0 (hbi.symm.trans hcj))

/-- three factors never ramify at the same point -/
theorem no_three_ramified (hp : ∀ k, eqs τ σ p k = 0) (he : jd τ p ≠ 0)
    (hz : jn τ p = z * jd τ p) {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (hyi : p (some (i,true)) = 0) (hyj : p (some (j,true)) = 0)
    (hyk : p (some (k,true)) = 0) : False := by
  obtain ⟨b, gi⟩ := ram_on_graph_of hp he hz i hyi
  obtain ⟨c, gj⟩ := ram_on_graph_of hp he hz j hyj
  obtain ⟨d, gk⟩ := ram_on_graph_of hp he hz k hyk
  exact no_triple (pen_earlier hij) (pen_earlier hjk) (qPair _ _) gi gj gk

theorem no_three_ram (hp : ∀ k, eqs τ σ p k = 0) (he : jd τ p ≠ 0)
    (hz : jn τ p = z * jd τ p) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hyi : p (some (i,true)) = 0) (hyj : p (some (j,true)) = 0)
    (hyk : p (some (k,true)) = 0) : False := by
  rcases lt_trichotomy i j with a | a | a
  · rcases lt_trichotomy j k with b | b | b
    · exact no_three_ramified hp he hz a b hyi hyj hyk
    · exact hjk b
    · rcases lt_trichotomy i k with c | c | c
      · exact no_three_ramified hp he hz c b hyi hyk hyj
      · exact hik c
      · exact no_three_ramified hp he hz c a hyk hyi hyj
  · exact hij a
  · rcases lt_trichotomy i k with c | c | c
    · exact no_three_ramified hp he hz a c hyj hyi hyk
    · exact hik c
    · rcases lt_trichotomy j k with b | b | b
      · exact no_three_ramified hp he hz b c hyj hyk hyi
      · exact hjk b
      · exact no_three_ramified hp he hz b a hyk hyj hyi

end

section
variable {τ : Bool} {σ : Fin 4 → Bool} {p : Var → ℂ}

/-- (L1, two ramified factors) the two ramified coordinates control the tangent space -/
theorem two_ramified (hp : ∀ k, eqs τ σ p k = 0) (he : jd τ p ≠ 0)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0)
    (i j : Fin 4) (hlt : i < j) (hyi : p (some (i,true)) = 0) (hyj : p (some (j,true)) = 0)
    (hrest : ∀ k : Fin 4, k ≠ i → k ≠ j → p (some (k,true)) ≠ 0) :
    ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0 := by
  refine ⟨some (i,true), some (j,true), fun w hw hci hcj ↦ ?_⟩
  have hz : jn τ p = jn τ p / jd τ p * jd τ p := by field_simp
  have hdz : jd τ p ^ 2 * (-chartSign τ * w none / jd τ p ^ 2) = -chartSign τ * w none := by
    field_simp
  obtain ⟨b, gi, ti⟩ := ram_graph_of hp hw he hz hdz i hyi
  obtain ⟨c, gj, tj⟩ := ram_graph_of hp hw he hz hdz j hyj
  obtain ⟨hx0, ht⟩ := ram_pair_zero (pen_earlier hlt) gi gj ti tj hdz
  refine ram_finish hp hw h1 h2 h3 hx0 ht (fun k ↦ ?_)
  by_cases hki : k = i
  · subst hki
    exact .inr hci
  by_cases hkj : k = j
  · subst hkj
    exact .inr hcj
  exact .inl (hrest k hki hkj)

/-- (L1 with no node) two coordinates control the tangent space away from the nodes -/
theorem two_coordinates_no_node (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0) :
    ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0 := by
  by_cases hy : ∀ i : Fin 4, p (some (i,true)) ≠ 0
  · exact two_coordinates_unramified τ σ p hp hy h1 h2 h3
  · push Not at hy
    obtain ⟨i, hyi⟩ := hy
    by_cases hr : ∀ k : Fin 4, k ≠ i → p (some (k,true)) ≠ 0
    · fin_cases i
      · exact ⟨some (0,true), none,
          fun v hv hc ht ↦ ramified_base τ σ p hp hyi hr h1 h2 h3 v hv hc ht⟩
      · exact ⟨some (1,true), none,
          fun v hv hc ht ↦ ramified_first τ σ p hp hyi hr h2 h3 v hv hc ht⟩
      · exact ⟨some (2,true), none,
          fun v hv hc ht ↦ ramified_second τ σ p hp hyi hr h1 h3 v hv hc ht⟩
      · exact ⟨some (3,true), none,
          fun v hv hc ht ↦ ramified_third τ σ p hp hyi hr h1 h2 v hv hc ht⟩
    · push Not at hr
      obtain ⟨j, hji, hyj⟩ := hr
      have hji' : i ≠ j := fun h ↦ hji h.symm
      have he : jd τ p ≠ 0 := by
        intro hd0
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact ram_pair_infinity hp hd0 hlt hyi hyj
        · exact hji' heq
        · exact ram_pair_infinity hp hd0 hgt hyj hyi
      have hz : jn τ p = jn τ p / jd τ p * jd τ p := by field_simp
      have hrest : ∀ k : Fin 4, k ≠ i → k ≠ j → p (some (k,true)) ≠ 0 := by
        intro k hki hkj hyk
        exact no_three_ram hp he hz i j k (fun h ↦ hji h.symm) (fun h ↦ hki h.symm)
          (fun h ↦ hkj h.symm) hyi hyj hyk
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact two_ramified hp he h1 h2 h3 i j hlt hyi hyj hrest
      · exact absurd heq.symm hji
      · exact two_ramified hp he h1 h2 h3 j i hgt hyj hyi (fun k a b ↦ hrest k b a)


/-- with dx_0 = dt = 0, a non-degenerate second equation fixes dx_2 -/
theorem rest_second {τ : Bool} {σ : Fin 4 → Bool} {p v : Var → ℂ}
    (hp : ∀ k, eqs τ σ p k = 0) (hv : IsTangent τ σ p v)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (hx0 : v (some (0,false)) = 0) (ht : v none = 0) : v (some (2,false)) = 0 := by
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have d1 := tangent_pencil hv 1
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, ht] at d1
  exact determined _ _ (jN σ p 2) (jD σ p 2) (qNS (σ 2)) (qDS (σ 2)) _ _
    (qWronskian (σ 2) _) (chartSign_ne _) h2 (by linear_combination e1) (by linear_combination d1)

/-- with dx_0 = dt = 0, a non-degenerate third equation fixes dx_3 -/
theorem rest_third {τ : Bool} {σ : Fin 4 → Bool} {p v : Var → ℂ}
    (hp : ∀ k, eqs τ σ p k = 0) (hv : IsTangent τ σ p v)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0)
    (hx0 : v (some (0,false)) = 0) (ht : v none = 0) : v (some (3,false)) = 0 := by
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 := hp (Sum.inr 2)
  have d2 := tangent_pencil hv 2
  simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd, hx0, ht] at d2
  exact determined _ _ (jN σ p 3) (jD σ p 3) (qNS (σ 3)) (qDS (σ 3)) _ _
    (qWronskian (σ 3) _) (chartSign_ne _) h3 (by linear_combination e2) (by linear_combination d2)

/-- a factor whose value is the level 1 is unramified -/
theorem y_ne_of_one (r : Bool) (x y : ℂ) (hc : cubicEq r x y = 0) (h : qNum r x = qDen r x) :
    y ≠ 0 := by
  intro hy
  rw [hy] at hc
  cases r
  · have h' : 5 * x + 11 = x + 2 := h
    have hx : x = -9/4 := by linear_combination h'/4
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc
  · have h' : 5 + 11 * x = 1 + 2 * x := h
    have hx : x = -4/9 := by linear_combination h'/9
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc

/-- a factor whose value is the level 2 is unramified -/
theorem y_ne_of_two (r : Bool) (x y : ℂ) (hc : cubicEq r x y = 0)
    (h : qNum r x = 2 * qDen r x) : y ≠ 0 := by
  intro hy
  rw [hy] at hc
  cases r
  · have h' : 5 * x + 11 = 2 * (x + 2) := h
    have hx : x = -7/3 := by linear_combination h'/3
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc
  · have h' : 5 + 11 * x = 2 * (1 + 2 * x) := h
    have hx : x = -3/7 := by linear_combination h'/7
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc

/-- a factor whose value is the level 3 is unramified -/
theorem y_ne_of_three (r : Bool) (x y : ℂ) (hc : cubicEq r x y = 0)
    (h : qNum r x = 3 * qDen r x) : y ≠ 0 := by
  intro hy
  rw [hy] at hc
  cases r
  · have h' : 5 * x + 11 = 3 * (x + 2) := h
    have hx : x = -5/2 := by linear_combination h'/2
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc
  · have h' : 5 + 11 * x = 3 * (1 + 2 * x) := h
    have hx : x = -2/5 := by linear_combination h'/5
    rw [hx] at hc
    norm_num [cubicEq, chartSign] at hc

theorem qNS_sub_two (r : Bool) : qNS r - 2 * qDS r ≠ 0 := by cases r <;> norm_num [qNS, qDS]

/-- (4, node of the second equation at z = infinity) x_2 (or y_2) with t or x_0 -/
theorem node_second_infinity (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hu : jN σ p 0 = 2 * jD σ p 0) (hd : jd τ p = 0) :
    NodeChart τ σ p 2 := by
  have hn : jn τ p ≠ 0 := (qPair τ (p none)).resolve_right (not_not.mpr hd)
  have hv0 : jD σ p 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
  have hu2 : jN σ p 0 - 2 * jD σ p 0 = 0 := by linear_combination hu
  have huv : jN σ p 0 - jD σ p 0 ≠ 0 := by
    intro h
    exact hv0 (by linear_combination h - hu2)
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 := hp (Sum.inr 2)
  rw [hd] at e0 e2
  have hD1 : jD σ p 1 = 0 := by
    have h : (2 * jD σ p 0 * jn τ p) * jD σ p 1 = 0 := by linear_combination e0 - jn τ p * jD σ p 1 * hu2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hv0) hn)
  have hN3 : jN σ p 3 = 0 := by
    have h : (2 * jD σ p 0 * jn τ p ^ 2) * jN σ p 3 = 0 := by
      linear_combination e2 + 2 * jn τ p ^ 2 * jN σ p 3 * hu2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hv0)
      (pow_ne_zero 2 hn))
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_two _ _ _ (hp (Sum.inl 0)) hu
  have hy1 : p (some (1,true)) ≠ 0 := y_ne_of_den _ _ _ (hp (Sum.inl 1)) hD1
  have hy3 : p (some (3,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 3)) hN3
  have h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0 := by
    refine .inl (mul_ne_zero ?_ hn)
    rw [hu]
    exact mul_ne_zero two_ne_zero hv0
  have h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) =
        (-2 * jD σ p 0) * jn τ p ^ 2 := by rw [hu, hd]; ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) (pow_ne_zero 2 hn)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (2,false)) = 0 ∧ (p (some (2,true)) ≠ 0 ∨ v (some (2,true)) = 0) := by
    by_cases hy2 : p (some (2,true)) = 0
    · exact ⟨some (2,true), fun v hv h ↦ ⟨tangent_branch hp hv 2 hy2, .inr h⟩⟩
    · exact ⟨some (2,false), fun v hv h ↦ ⟨h, .inl hy2⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (2,false)) = 0 →
      (p (some (2,true)) ≠ 0 ∨ v (some (2,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx2 hy2 hx0 ht
    have hx1 := rest_first hp hv h1 hx0 ht
    have hx3 := rest_third hp hv h3 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx2, hx3]
    · intro i
      fin_cases i
      exacts [.inl hy0, .inl hy1, hy2, .inl hy3]
  have key : ∀ v : Var → ℂ, IsTangent τ σ p v →
      (jN σ p 0 - jD σ p 0) * jn τ p * (qDS τ * v none) * jD σ p 2 -
        (qNS (σ 0) * v (some (0,false)) - 2 * (qDS (σ 0) * v (some (0,false)))) *
          jn τ p ^ 2 * jN σ p 2 = 0 := by
    intro v hv
    have d1 := tangent_pencil hv 1
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd] at d1
    rw [hd] at d1
    linear_combination d1 + (2 * jn τ p * (qNS τ * v none) * jN σ p 2 +
      jn τ p ^ 2 * (qNS (σ 2) * v (some (2,false)))) * hu2
  by_cases hD2 : jD σ p 2 ≠ 0
  · refine ⟨c₁, some (0,false), .inl rfl, fun v hv h hx0 ↦ ?_⟩
    obtain ⟨hx2, hy2⟩ := hc₁ v hv h
    have ht : v none = 0 := by
      have h0 : ((jN σ p 0 - jD σ p 0) * jn τ p * qDS τ * jD σ p 2) * v none = 0 := by
        have hk := key v hv
        rw [hx0] at hk
        linear_combination hk
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero huv hn) (qDS_ne τ)) hD2)
    exact finish v hv hx2 hy2 hx0 ht
  · have hend := not_not.mp hD2
    have hN2 : jN σ p 2 ≠ 0 := (qPair _ _).resolve_right hD2
    refine ⟨c₁, none, .inr (.inr hend), fun v hv h ht ↦ ?_⟩
    obtain ⟨hx2, hy2⟩ := hc₁ v hv h
    have hx0 : v (some (0,false)) = 0 := by
      have h0 : ((qNS (σ 0) - 2 * qDS (σ 0)) * jn τ p ^ 2 * jN σ p 2) * v (some (0,false)) = 0 := by
        linear_combination -key v hv + (jN σ p 0 - jD σ p 0) * jn τ p * qDS τ * jD σ p 2 * ht
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (qNS_sub_two (σ 0)) (pow_ne_zero 2 hn)) hN2)
    exact finish v hv hx2 hy2 hx0 ht

/-- (4, node of the second equation at z = 0) x_2 (or y_2) with t or x_0 -/
theorem node_second_zero (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hu : jN σ p 0 = 2 * jD σ p 0) (hm : jn τ p = 0) :
    NodeChart τ σ p 2 := by
  have he : jd τ p ≠ 0 := (qPair τ (p none)).resolve_left (not_not.mpr hm)
  have hv0 : jD σ p 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
  have hu2 : jN σ p 0 - 2 * jD σ p 0 = 0 := by linear_combination hu
  have huv : jN σ p 0 - jD σ p 0 ≠ 0 := by
    intro h
    exact hv0 (by linear_combination h - hu2)
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 := hp (Sum.inr 2)
  rw [hm] at e0 e2
  have hN1 : jN σ p 1 = 0 := by
    have h : (jD σ p 0 * jd τ p) * jN σ p 1 = 0 := by linear_combination -e0
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hv0 he)
  have hN3 : jN σ p 3 = 0 := by
    have h : (jD σ p 0 * jd τ p ^ 2) * jN σ p 3 = 0 := by
      linear_combination e2 + jd τ p ^ 2 * jN σ p 3 * hu2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hv0 (pow_ne_zero 2 he))
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_two _ _ _ (hp (Sum.inl 0)) hu
  have hy1 : p (some (1,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 1)) hN1
  have hy3 : p (some (3,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 3)) hN3
  have h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0 := .inr (mul_ne_zero hv0 he)
  have h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) =
        (-jD σ p 0) * jd τ p ^ 2 := by rw [hu, hm]; ring
    rw [h]
    exact mul_ne_zero (neg_ne_zero.mpr hv0) (pow_ne_zero 2 he)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (2,false)) = 0 ∧ (p (some (2,true)) ≠ 0 ∨ v (some (2,true)) = 0) := by
    by_cases hy2 : p (some (2,true)) = 0
    · exact ⟨some (2,true), fun v hv h ↦ ⟨tangent_branch hp hv 2 hy2, .inr h⟩⟩
    · exact ⟨some (2,false), fun v hv h ↦ ⟨h, .inl hy2⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (2,false)) = 0 →
      (p (some (2,true)) ≠ 0 ∨ v (some (2,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx2 hy2 hx0 ht
    have hx1 := rest_first hp hv h1 hx0 ht
    have hx3 := rest_third hp hv h3 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx2, hx3]
    · intro i
      fin_cases i
      exacts [.inl hy0, .inl hy1, hy2, .inl hy3]
  have key : ∀ v : Var → ℂ, IsTangent τ σ p v →
      (jN σ p 0 - jD σ p 0) * (qNS τ * v none) * jd τ p * jD σ p 2 -
        (qNS (σ 0) * v (some (0,false)) - 2 * (qDS (σ 0) * v (some (0,false)))) *
          jd τ p ^ 2 * jN σ p 2 = 0 := by
    intro v hv
    have d1 := tangent_pencil hv 1
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd] at d1
    rw [hm] at d1
    linear_combination d1 + (2 * jd τ p * (qDS τ * v none) * jN σ p 2 +
      jd τ p ^ 2 * (qNS (σ 2) * v (some (2,false)))) * hu2
  by_cases hD2 : jD σ p 2 ≠ 0
  · refine ⟨c₁, some (0,false), .inl rfl, fun v hv h hx0 ↦ ?_⟩
    obtain ⟨hx2, hy2⟩ := hc₁ v hv h
    have ht : v none = 0 := by
      have h0 : ((jN σ p 0 - jD σ p 0) * qNS τ * jd τ p * jD σ p 2) * v none = 0 := by
        have hk := key v hv
        rw [hx0] at hk
        linear_combination hk
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero huv (qNS_ne τ)) he) hD2)
    exact finish v hv hx2 hy2 hx0 ht
  · have hend := not_not.mp hD2
    have hN2 : jN σ p 2 ≠ 0 := (qPair _ _).resolve_right hD2
    refine ⟨c₁, none, .inr (.inr hend), fun v hv h ht ↦ ?_⟩
    obtain ⟨hx2, hy2⟩ := hc₁ v hv h
    have hx0 : v (some (0,false)) = 0 := by
      have h0 : ((qNS (σ 0) - 2 * qDS (σ 0)) * jd τ p ^ 2 * jN σ p 2) * v (some (0,false)) = 0 := by
        linear_combination -key v hv + (jN σ p 0 - jD σ p 0) * qNS τ * jd τ p * jD σ p 2 * ht
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (qNS_sub_two (σ 0)) (pow_ne_zero 2 he)) hN2)
    exact finish v hv hx2 hy2 hx0 ht

theorem qNS_sub_three (r : Bool) : qNS r - 3 * qDS r ≠ 0 := by cases r <;> norm_num [qNS, qDS]

/-- (4, node of the third equation at z = infinity) x_3 (or y_3) with t or x_0 -/
theorem node_third_infinity (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hu : jN σ p 0 = 3 * jD σ p 0) (hd : jd τ p = 0) :
    NodeChart τ σ p 3 := by
  have hn : jn τ p ≠ 0 := (qPair τ (p none)).resolve_right (not_not.mpr hd)
  have hv0 : jD σ p 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
  have hu3 : jN σ p 0 - 3 * jD σ p 0 = 0 := by linear_combination hu
  have huv : jN σ p 0 - jD σ p 0 ≠ 0 := by
    intro h
    exact hv0 (by linear_combination h/2 - hu3/2)
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  rw [hd] at e0 e1
  have hD1 : jD σ p 1 = 0 := by
    have h : (3 * jD σ p 0 * jn τ p) * jD σ p 1 = 0 := by
      linear_combination e0 - jn τ p * jD σ p 1 * hu3
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hv0) hn)
  have hN2 : jN σ p 2 = 0 := by
    have h : (jD σ p 0 * jn τ p ^ 2) * jN σ p 2 = 0 := by
      linear_combination -e1 - jn τ p ^ 2 * jN σ p 2 * hu3
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hv0 (pow_ne_zero 2 hn))
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_three _ _ _ (hp (Sum.inl 0)) hu
  have hy1 : p (some (1,true)) ≠ 0 := y_ne_of_den _ _ _ (hp (Sum.inl 1)) hD1
  have hy2 : p (some (2,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 2)) hN2
  have h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0 := by
    refine .inl (mul_ne_zero ?_ hn)
    rw [hu]
    exact mul_ne_zero (by norm_num) hv0
  have h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) =
        jD σ p 0 * jn τ p ^ 2 := by rw [hu, hd]; ring
    rw [h]
    exact mul_ne_zero hv0 (pow_ne_zero 2 hn)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (3,false)) = 0 ∧ (p (some (3,true)) ≠ 0 ∨ v (some (3,true)) = 0) := by
    by_cases hy3 : p (some (3,true)) = 0
    · exact ⟨some (3,true), fun v hv h ↦ ⟨tangent_branch hp hv 3 hy3, .inr h⟩⟩
    · exact ⟨some (3,false), fun v hv h ↦ ⟨h, .inl hy3⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (3,false)) = 0 →
      (p (some (3,true)) ≠ 0 ∨ v (some (3,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx3 hy3 hx0 ht
    have hx1 := rest_first hp hv h1 hx0 ht
    have hx2 := rest_second hp hv h2 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx2, hx3]
    · intro i
      fin_cases i
      exacts [.inl hy0, .inl hy1, .inl hy2, hy3]
  have key : ∀ v : Var → ℂ, IsTangent τ σ p v →
      (jN σ p 0 - jD σ p 0) * jn τ p * (qDS τ * v none) * jD σ p 3 -
        (qNS (σ 0) * v (some (0,false)) - 3 * (qDS (σ 0) * v (some (0,false)))) *
          (2 * jn τ p ^ 2) * jN σ p 3 = 0 := by
    intro v hv
    have d2 := tangent_pencil hv 2
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd] at d2
    rw [hd] at d2
    linear_combination d2 + (4 * jn τ p * (qNS τ * v none) * jN σ p 3 +
      2 * jn τ p ^ 2 * (qNS (σ 3) * v (some (3,false)))) * hu3
  by_cases hD3 : jD σ p 3 ≠ 0
  · refine ⟨c₁, some (0,false), .inl rfl, fun v hv h hx0 ↦ ?_⟩
    obtain ⟨hx3, hy3⟩ := hc₁ v hv h
    have ht : v none = 0 := by
      have h0 : ((jN σ p 0 - jD σ p 0) * jn τ p * qDS τ * jD σ p 3) * v none = 0 := by
        have hk := key v hv
        rw [hx0] at hk
        linear_combination hk
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero huv hn) (qDS_ne τ)) hD3)
    exact finish v hv hx3 hy3 hx0 ht
  · have hend := not_not.mp hD3
    have hN3 : jN σ p 3 ≠ 0 := (qPair _ _).resolve_right hD3
    refine ⟨c₁, none, .inr (.inr hend), fun v hv h ht ↦ ?_⟩
    obtain ⟨hx3, hy3⟩ := hc₁ v hv h
    have hx0 : v (some (0,false)) = 0 := by
      have h0 : (2 * ((qNS (σ 0) - 3 * qDS (σ 0)) * jn τ p ^ 2 * jN σ p 3)) *
          v (some (0,false)) = 0 := by
        linear_combination -key v hv + (jN σ p 0 - jD σ p 0) * jn τ p * qDS τ * jD σ p 3 * ht
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero
        (mul_ne_zero (mul_ne_zero (qNS_sub_three (σ 0)) (pow_ne_zero 2 hn)) hN3))
    exact finish v hv hx3 hy3 hx0 ht

/-- (4, node of the third equation at z = 0) x_3 (or y_3) with t or x_0 -/
theorem node_third_zero (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hu : jN σ p 0 = 3 * jD σ p 0) (hm : jn τ p = 0) :
    NodeChart τ σ p 3 := by
  have he : jd τ p ≠ 0 := (qPair τ (p none)).resolve_left (not_not.mpr hm)
  have hv0 : jD σ p 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
  have hu3 : jN σ p 0 - 3 * jD σ p 0 = 0 := by linear_combination hu
  have huv : jN σ p 0 - jD σ p 0 ≠ 0 := by
    intro h
    exact hv0 (by linear_combination h/2 - hu3/2)
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  rw [hm] at e0 e1
  have hN1 : jN σ p 1 = 0 := by
    have h : (jD σ p 0 * jd τ p) * jN σ p 1 = 0 := by linear_combination -e0
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hv0 he)
  have hN2 : jN σ p 2 = 0 := by
    have h : (jD σ p 0 * jd τ p ^ 2) * jN σ p 2 = 0 := by
      linear_combination -e1 - jd τ p ^ 2 * jN σ p 2 * hu3
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hv0 (pow_ne_zero 2 he))
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_three _ _ _ (hp (Sum.inl 0)) hu
  have hy1 : p (some (1,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 1)) hN1
  have hy2 : p (some (2,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 2)) hN2
  have h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0 := .inr (mul_ne_zero hv0 he)
  have h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) =
        jD σ p 0 * jd τ p ^ 2 := by rw [hu, hm]; ring
    rw [h]
    exact mul_ne_zero hv0 (pow_ne_zero 2 he)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (3,false)) = 0 ∧ (p (some (3,true)) ≠ 0 ∨ v (some (3,true)) = 0) := by
    by_cases hy3 : p (some (3,true)) = 0
    · exact ⟨some (3,true), fun v hv h ↦ ⟨tangent_branch hp hv 3 hy3, .inr h⟩⟩
    · exact ⟨some (3,false), fun v hv h ↦ ⟨h, .inl hy3⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (3,false)) = 0 →
      (p (some (3,true)) ≠ 0 ∨ v (some (3,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx3 hy3 hx0 ht
    have hx1 := rest_first hp hv h1 hx0 ht
    have hx2 := rest_second hp hv h2 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx2, hx3]
    · intro i
      fin_cases i
      exacts [.inl hy0, .inl hy1, .inl hy2, hy3]
  have key : ∀ v : Var → ℂ, IsTangent τ σ p v →
      (jN σ p 0 - jD σ p 0) * (qNS τ * v none) * jd τ p * jD σ p 3 -
        (qNS (σ 0) * v (some (0,false)) - 3 * (qDS (σ 0) * v (some (0,false)))) *
          jd τ p ^ 2 * jN σ p 3 = 0 := by
    intro v hv
    have d2 := tangent_pencil hv 2
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd] at d2
    rw [hm] at d2
    linear_combination d2 + (2 * jd τ p * (qDS τ * v none) * jN σ p 3 +
      jd τ p ^ 2 * (qNS (σ 3) * v (some (3,false)))) * hu3
  by_cases hD3 : jD σ p 3 ≠ 0
  · refine ⟨c₁, some (0,false), .inl rfl, fun v hv h hx0 ↦ ?_⟩
    obtain ⟨hx3, hy3⟩ := hc₁ v hv h
    have ht : v none = 0 := by
      have h0 : ((jN σ p 0 - jD σ p 0) * qNS τ * jd τ p * jD σ p 3) * v none = 0 := by
        have hk := key v hv
        rw [hx0] at hk
        linear_combination hk
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero huv (qNS_ne τ)) he) hD3)
    exact finish v hv hx3 hy3 hx0 ht
  · have hend := not_not.mp hD3
    have hN3 : jN σ p 3 ≠ 0 := (qPair _ _).resolve_right hD3
    refine ⟨c₁, none, .inr (.inr hend), fun v hv h ht ↦ ?_⟩
    obtain ⟨hx3, hy3⟩ := hc₁ v hv h
    have hx0 : v (some (0,false)) = 0 := by
      have h0 : ((qNS (σ 0) - 3 * qDS (σ 0)) * jd τ p ^ 2 * jN σ p 3) * v (some (0,false)) = 0 := by
        linear_combination -key v hv + (jN σ p 0 - jD σ p 0) * qNS τ * jd τ p * jD σ p 3 * ht
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (qNS_sub_three (σ 0)) (pow_ne_zero 2 he)) hN3)
    exact finish v hv hx3 hy3 hx0 ht

theorem qNS_sub_one (r : Bool) : qNS r - qDS r ≠ 0 := by cases r <;> norm_num [qNS, qDS]

theorem qNS_sq_add (r : Bool) : qNS r ^ 2 + qDS r ^ 2 ≠ 0 := by cases r <;> norm_num [qNS, qDS]

theorem level_sq_add (b : Level) : ((b.num : ℂ)) ^ 2 + ((b.den : ℂ)) ^ 2 ≠ 0 := by
  cases b <;> norm_num [Level.num, Level.den]

/-- (4, node of the second equation at z^2 = -1) x_2 (or y_2) with t or x_0 -/
theorem node_second_collision (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hu : jN σ p 0 = jD σ p 0)
    (hs : jd τ p ^ 2 + jn τ p ^ 2 = 0) :
    NodeChart τ σ p 2 := by
  have hu1 : jN σ p 0 - jD σ p 0 = 0 := by linear_combination hu
  have hv0 : jD σ p 0 ≠ 0 := by
    intro h
    rw [h] at hu
    exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
  have he : jd τ p ≠ 0 := by
    intro h
    rw [h] at hs
    have hm : jn τ p = 0 := by
      have h2 : jn τ p ^ 2 = 0 := by linear_combination hs
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    exact ((qPair τ (p none)).resolve_left (not_not.mpr hm)) h
  have hn : jn τ p ≠ 0 := by
    intro h
    rw [h] at hs
    have h2 : jd τ p ^ 2 = 0 := by linear_combination hs
    exact he (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 3 -
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 = 0 := hp (Sum.inr 2)
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_one _ _ _ (hp (Sum.inl 0)) hu
  have hy1 : p (some (1,true)) ≠ 0 := by
    intro hy
    obtain ⟨b, hb⟩ := branch (σ 1) _ _ (hp (Sum.inl 1)) hy
    have hND := level_factor b (jN σ p 1) (jD σ p 1) (qPair _ _) hb
    have hb' : jN σ p 1 * (b.den : ℂ) = jD σ p 1 * (b.num : ℂ) := hb
    have hmd : jn τ p * jD σ p 1 - jd τ p * jN σ p 1 = 0 := by
      have h : jD σ p 0 * (jn τ p * jD σ p 1 - jd τ p * jN σ p 1) = 0 := by
        linear_combination e0 - jn τ p * jD σ p 1 * hu1
      exact (mul_eq_zero.mp h).resolve_left hv0
    have hlev : jn τ p * (b.den : ℂ) - jd τ p * (b.num : ℂ) = 0 := by
      have h : jD σ p 1 * (jn τ p * (b.den : ℂ) - jd τ p * (b.num : ℂ)) = 0 := by
        linear_combination (b.den : ℂ) * hmd + jd τ p * hb'
      exact (mul_eq_zero.mp h).resolve_left hND.2
    have hz : jd τ p ^ 2 * (((b.num : ℂ)) ^ 2 + ((b.den : ℂ)) ^ 2) = 0 := by
      linear_combination ((b.den : ℂ)) ^ 2 * hs -
        (jn τ p * (b.den : ℂ) + jd τ p * (b.num : ℂ)) * hlev
    exact level_sq_add b ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 he))
  have hN3 : jN σ p 3 = 0 := by
    have h : (2 * jD σ p 0 * jn τ p ^ 2) * jN σ p 3 = 0 := by
      linear_combination e2 + ((jd τ p ^ 2 + 2 * jn τ p ^ 2) * jN σ p 3 -
        jn τ p * jd τ p * jD σ p 3) * hu1 - 2 * jD σ p 0 * jN σ p 3 * hs
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hv0) (pow_ne_zero 2 hn))
  have hy3 : p (some (3,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 3)) hN3
  have h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0 := by
    refine .inl (mul_ne_zero ?_ hn)
    rw [hu]
    exact hv0
  have h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) =
        (-2 * jD σ p 0) * jn τ p ^ 2 := by
      linear_combination (jd τ p ^ 2 + 2 * jn τ p ^ 2) * hu1 - 2 * jD σ p 0 * hs
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) (pow_ne_zero 2 hn)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (2,false)) = 0 ∧ (p (some (2,true)) ≠ 0 ∨ v (some (2,true)) = 0) := by
    by_cases hy2 : p (some (2,true)) = 0
    · exact ⟨some (2,true), fun v hv h ↦ ⟨tangent_branch hp hv 2 hy2, .inr h⟩⟩
    · exact ⟨some (2,false), fun v hv h ↦ ⟨h, .inl hy2⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (2,false)) = 0 →
      (p (some (2,true)) ≠ 0 ∨ v (some (2,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx2 hy2 hx0 ht
    have hx1 := rest_first hp hv h1 hx0 ht
    have hx3 := rest_third hp hv h3 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx2, hx3]
    · intro i
      fin_cases i
      exacts [.inl hy0, .inl hy1, hy2, .inl hy3]
  have key : ∀ v : Var → ℂ, IsTangent τ σ p v →
      (qNS (σ 0) * v (some (0,false)) - qDS (σ 0) * v (some (0,false))) *
          (jn τ p * jd τ p) * jD σ p 2 +
        jD σ p 0 * (2 * (jd τ p * (qDS τ * v none) + jn τ p * (qNS τ * v none))) * jN σ p 2 = 0 := by
    intro v hv
    have d1 := tangent_pencil hv 1
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd] at d1
    linear_combination d1 + (-((qNS τ * v none) * jd τ p * jD σ p 2 +
      jn τ p * (qDS τ * v none) * jD σ p 2 + jn τ p * jd τ p * (qDS (σ 2) * v (some (2,false)))) +
      (2 * jd τ p * (qDS τ * v none) + 2 * jn τ p * (qNS τ * v none)) * jN σ p 2) * hu1 +
      ((qNS (σ 0) * v (some (0,false)) - 2 * (qDS (σ 0) * v (some (0,false)))) * jN σ p 2 +
      (jN σ p 0 - 2 * jD σ p 0) * (qNS (σ 2) * v (some (2,false)))) * hs
  by_cases hN2 : jN σ p 2 ≠ 0
  · have hslope : jd τ p * qDS τ + jn τ p * qNS τ ≠ 0 := by
      intro hz0
      have h : jd τ p ^ 2 * (qNS τ ^ 2 + qDS τ ^ 2) = 0 := by
        linear_combination (qNS τ ^ 2) * hs + (jd τ p * qDS τ - jn τ p * qNS τ) * hz0
      exact qNS_sq_add τ ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 he))
    refine ⟨c₁, some (0,false), .inl rfl, fun v hv h hx0 ↦ ?_⟩
    obtain ⟨hx2, hy2⟩ := hc₁ v hv h
    have ht : v none = 0 := by
      have h0 : (2 * (jD σ p 0 * ((jd τ p * qDS τ + jn τ p * qNS τ) * jN σ p 2))) * v none = 0 := by
        have hk := key v hv
        rw [hx0] at hk
        linear_combination hk
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero
        (mul_ne_zero hv0 (mul_ne_zero hslope hN2)))
    exact finish v hv hx2 hy2 hx0 ht
  · have hend := not_not.mp hN2
    have hD2 : jD σ p 2 ≠ 0 := (qPair _ _).resolve_left hN2
    refine ⟨c₁, none, .inr (.inl hend), fun v hv h ht ↦ ?_⟩
    obtain ⟨hx2, hy2⟩ := hc₁ v hv h
    have hx0 : v (some (0,false)) = 0 := by
      have h0 : ((qNS (σ 0) - qDS (σ 0)) * (jn τ p * jd τ p) * jD σ p 2) *
          v (some (0,false)) = 0 := by
        linear_combination key v hv - jD σ p 0 * 2 * (jd τ p * qDS τ + jn τ p * qNS τ) *
          jN σ p 2 * ht
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (qNS_sub_one (σ 0)) (mul_ne_zero hn he)) hD2)
    exact finish v hv hx2 hy2 hx0 ht

theorem qNS_sq_add_two (r : Bool) : 2 * qNS r ^ 2 + qDS r ^ 2 ≠ 0 := by
  cases r <;> norm_num [qNS, qDS]

theorem level_sq_add_two (b : Level) : ((b.den : ℂ)) ^ 2 + 2 * ((b.num : ℂ)) ^ 2 ≠ 0 := by
  cases b <;> norm_num [Level.num, Level.den]

/-- (4, node of the third equation at 2z^2 = -1) x_3 (or y_3) with t or x_0 -/
theorem node_third_collision (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) (hu : jN σ p 0 = jD σ p 0)
    (hs : jd τ p ^ 2 + 2 * jn τ p ^ 2 = 0) :
    NodeChart τ σ p 3 := by
  have hu1 : jN σ p 0 - jD σ p 0 = 0 := by linear_combination hu
  have hv0 : jD σ p 0 ≠ 0 := by
    intro h
    rw [h] at hu
    exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
  have he : jd τ p ≠ 0 := by
    intro h
    rw [h] at hs
    have hm : jn τ p = 0 := by
      have h2 : jn τ p ^ 2 = 0 := by linear_combination hs/2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    exact ((qPair τ (p none)).resolve_left (not_not.mpr hm)) h
  have hn : jn τ p ≠ 0 := by
    intro h
    rw [h] at hs
    have h2 : jd τ p ^ 2 = 0 := by linear_combination hs
    exact he (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
  have e0 : jN σ p 0 * jn τ p * jD σ p 1 - jD σ p 0 * jd τ p * jN σ p 1 = 0 := hp (Sum.inr 0)
  have e1 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p * jD σ p 2 -
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2 = 0 := hp (Sum.inr 1)
  have hy0 : p (some (0,true)) ≠ 0 := y_ne_of_one _ _ _ (hp (Sum.inl 0)) hu
  have hy1 : p (some (1,true)) ≠ 0 := by
    intro hy
    obtain ⟨b, hb⟩ := branch (σ 1) _ _ (hp (Sum.inl 1)) hy
    have hND := level_factor b (jN σ p 1) (jD σ p 1) (qPair _ _) hb
    have hb' : jN σ p 1 * (b.den : ℂ) = jD σ p 1 * (b.num : ℂ) := hb
    have hmd : jn τ p * jD σ p 1 - jd τ p * jN σ p 1 = 0 := by
      have h : jD σ p 0 * (jn τ p * jD σ p 1 - jd τ p * jN σ p 1) = 0 := by
        linear_combination e0 - jn τ p * jD σ p 1 * hu1
      exact (mul_eq_zero.mp h).resolve_left hv0
    have hlev : jn τ p * (b.den : ℂ) - jd τ p * (b.num : ℂ) = 0 := by
      have h : jD σ p 1 * (jn τ p * (b.den : ℂ) - jd τ p * (b.num : ℂ)) = 0 := by
        linear_combination (b.den : ℂ) * hmd + jd τ p * hb'
      exact (mul_eq_zero.mp h).resolve_left hND.2
    have hz : jn τ p ^ 2 * (((b.den : ℂ)) ^ 2 + 2 * ((b.num : ℂ)) ^ 2) = 0 := by
      linear_combination ((b.num : ℂ)) ^ 2 * hs +
        (jn τ p * (b.den : ℂ) + jd τ p * (b.num : ℂ)) * hlev
    exact level_sq_add_two b ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hn))
  have hN2 : jN σ p 2 = 0 := by
    have h : (jD σ p 0 * jn τ p ^ 2) * jN σ p 2 = 0 := by
      linear_combination -e1 + (jn τ p * jd τ p * jD σ p 2 -
        (jd τ p ^ 2 + jn τ p ^ 2) * jN σ p 2) * hu1 + jD σ p 0 * jN σ p 2 * hs
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hv0 (pow_ne_zero 2 hn))
  have hy2 : p (some (2,true)) ≠ 0 := y_ne_of_num _ _ _ (hp (Sum.inl 2)) hN2
  have h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0 := by
    refine .inl (mul_ne_zero ?_ hn)
    rw [hu]
    exact hv0
  have h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0 := by
    right
    have h : (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) =
        jD σ p 0 * jn τ p ^ 2 := by
      linear_combination (jd τ p ^ 2 + jn τ p ^ 2) * hu1 - jD σ p 0 * hs
    rw [h]
    exact mul_ne_zero hv0 (pow_ne_zero 2 hn)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 →
      v (some (3,false)) = 0 ∧ (p (some (3,true)) ≠ 0 ∨ v (some (3,true)) = 0) := by
    by_cases hy3 : p (some (3,true)) = 0
    · exact ⟨some (3,true), fun v hv h ↦ ⟨tangent_branch hp hv 3 hy3, .inr h⟩⟩
    · exact ⟨some (3,false), fun v hv h ↦ ⟨h, .inl hy3⟩⟩
  have finish : ∀ v : Var → ℂ, IsTangent τ σ p v → v (some (3,false)) = 0 →
      (p (some (3,true)) ≠ 0 ∨ v (some (3,true)) = 0) → v (some (0,false)) = 0 →
      v none = 0 → v = 0 := by
    intro v hv hx3 hy3 hx0 ht
    have hx1 := rest_first hp hv h1 hx0 ht
    have hx2 := rest_second hp hv h2 hx0 ht
    refine tangent_of_x hv ?_ ht ?_
    · intro i
      fin_cases i
      exacts [hx0, hx1, hx2, hx3]
    · intro i
      fin_cases i
      exacts [.inl hy0, .inl hy1, .inl hy2, hy3]
  have key : ∀ v : Var → ℂ, IsTangent τ σ p v →
      (qNS (σ 0) * v (some (0,false)) - qDS (σ 0) * v (some (0,false))) *
          (jn τ p * jd τ p) * jD σ p 3 +
        jD σ p 0 * (4 * (jd τ p * (qDS τ * v none) + 2 * jn τ p * (qNS τ * v none))) *
          jN σ p 3 = 0 := by
    intro v hv
    have d2 := tangent_pencil hv 2
    simp only [dpencil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, jdN, jdD, jdn, jdd] at d2
    linear_combination d2 + (-((qNS τ * v none) * jd τ p * jD σ p 3 +
      jn τ p * (qDS τ * v none) * jD σ p 3 + jn τ p * jd τ p * (qDS (σ 3) * v (some (3,false)))) +
      (2 * jd τ p * (qDS τ * v none) + 4 * jn τ p * (qNS τ * v none)) * jN σ p 3) * hu1 +
      ((qNS (σ 0) * v (some (0,false)) - 3 * (qDS (σ 0) * v (some (0,false)))) * jN σ p 3 +
      (jN σ p 0 - 3 * jD σ p 0) * (qNS (σ 3) * v (some (3,false)))) * hs
  by_cases hN3 : jN σ p 3 ≠ 0
  · have hslope : jd τ p * qDS τ + 2 * jn τ p * qNS τ ≠ 0 := by
      intro hz0
      have h : jn τ p ^ 2 * (2 * qNS τ ^ 2 + qDS τ ^ 2) = 0 := by
        linear_combination (qDS τ ^ 2/2) * hs -
          ((jd τ p * qDS τ - 2 * jn τ p * qNS τ)/2) * hz0
      exact qNS_sq_add_two τ ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hn))
    refine ⟨c₁, some (0,false), .inl rfl, fun v hv h hx0 ↦ ?_⟩
    obtain ⟨hx3, hy3⟩ := hc₁ v hv h
    have ht : v none = 0 := by
      have h0 : (4 * (jD σ p 0 * ((jd τ p * qDS τ + 2 * jn τ p * qNS τ) * jN σ p 3))) *
          v none = 0 := by
        have hk := key v hv
        rw [hx0] at hk
        linear_combination hk
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num)
        (mul_ne_zero hv0 (mul_ne_zero hslope hN3)))
    exact finish v hv hx3 hy3 hx0 ht
  · have hend := not_not.mp hN3
    have hD3 : jD σ p 3 ≠ 0 := (qPair _ _).resolve_left hN3
    refine ⟨c₁, none, .inr (.inl hend), fun v hv h ht ↦ ?_⟩
    obtain ⟨hx3, hy3⟩ := hc₁ v hv h
    have hx0 : v (some (0,false)) = 0 := by
      have h0 : ((qNS (σ 0) - qDS (σ 0)) * (jn τ p * jd τ p) * jD σ p 3) *
          v (some (0,false)) = 0 := by
        linear_combination key v hv - jD σ p 0 * 4 * (jd τ p * qDS τ +
          2 * jn τ p * qNS τ) * jN σ p 3 * ht
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (qNS_sub_one (σ 0)) (mul_ne_zero hn he)) hD3)
    exact finish v hv hx3 hy3 hx0 ht

/-- the full statement, modulo a node of the second or of the third pencil equation -/
theorem two_coordinates_mod_nodes (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0)
    (hn2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p = 0 →
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) = 0 →
      ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0)
    (hn3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p = 0 →
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) = 0 →
      ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0) :
    ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0 := by
  by_cases h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0
  · by_cases h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
        (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0
    · by_cases h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
          (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0
      · exact two_coordinates_no_node τ σ p hp h1 h2 h3
      · push Not at h3
        exact hn3 h3.1 h3.2
    · push Not at h2
      exact hn2 h2.1 h2.2
  · push Not at h1
    rcases node_first (jN σ p 0) (jD σ p 0) (jn τ p) (jd τ p) (qPair _ _) (qPair _ _)
      h1.1 h1.2 with ⟨hN0, hd⟩ | ⟨hD0, hn⟩
    · exact (node_first_infinity τ σ p hp hN0 hd).pair
    · exact (node_first_zero τ σ p hp hD0 hn).pair


/-- a node of the second pencil equation: the three cases -/
theorem node_second_case (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0)
    (hA : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p = 0)
    (hB : (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) = 0) :
    NodeChart τ σ p 2 := by
  rcases node_second (jN σ p 0) (jD σ p 0) (jn τ p) (jd τ p) (qPair _ _) hA hB with hu | hu
  · have hu1 : jN σ p 0 - jD σ p 0 = 0 := by linear_combination hu
    have hv0 : jD σ p 0 ≠ 0 := by
      intro h
      rw [h] at hu
      exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
    have h : jD σ p 0 * (jd τ p ^ 2 + jn τ p ^ 2) = 0 := by
      linear_combination -hB + (jd τ p ^ 2 + jn τ p ^ 2) * hu1
    exact node_second_collision τ σ p hp hu ((mul_eq_zero.mp h).resolve_left hv0)
  · have hu2 : jN σ p 0 - 2 * jD σ p 0 = 0 := by linear_combination hu
    have hv0 : jD σ p 0 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hu
      exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
    have h : jD σ p 0 * (jn τ p * jd τ p) = 0 := by
      linear_combination hA - jn τ p * jd τ p * hu2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hv0) with hm | hd
    · exact node_second_zero τ σ p hp hu hm
    · exact node_second_infinity τ σ p hp hu hd

/-- a node of the third pencil equation: the three cases -/
theorem node_third_case (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0)
    (hA : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p = 0)
    (hB : (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) = 0) :
    NodeChart τ σ p 3 := by
  rcases node_third (jN σ p 0) (jD σ p 0) (jn τ p) (jd τ p) (qPair _ _) hA hB with hu | hu
  · have hu1 : jN σ p 0 - jD σ p 0 = 0 := by linear_combination hu
    have hv0 : jD σ p 0 ≠ 0 := by
      intro h
      rw [h] at hu
      exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
    have h : (2 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) = 0 := by
      linear_combination -hB + (jd τ p ^ 2 + 2 * jn τ p ^ 2) * hu1
    exact node_third_collision τ σ p hp hu
      ((mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hv0))
  · have hu3 : jN σ p 0 - 3 * jD σ p 0 = 0 := by linear_combination hu
    have hv0 : jD σ p 0 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hu
      exact ((qPair (σ 0) (p (some (0,false)))).resolve_left (not_not.mpr hu)) h
    have h : (2 * jD σ p 0) * (jn τ p * jd τ p) = 0 := by
      linear_combination hA - jn τ p * jd τ p * hu3
    rcases mul_eq_zero.mp
      ((mul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero hv0)) with hm | hd
    · exact node_third_zero τ σ p hp hu hm
    · exact node_third_infinity τ σ p hp hu hd

/-- (L1) two of the chart coordinates always control the tangent space -/
theorem two_coordinates (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0) :
    ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0 :=
  two_coordinates_mod_nodes τ σ p hp (fun a b ↦ (node_second_case τ σ p hp a b).pair)
    (fun a b ↦ (node_third_case τ σ p hp a b).pair)

end
end QuadraticProjection.Pencils
end
end

section
noncomputable section
namespace QuadraticProjection.Pencils

def IsCritical (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ) : Prop :=
  ∀ v, IsTangent τ σ p v → v (some (0,false)) = 0 ∧ v (some (0,true)) = 0

variable {τ : Bool} {σ : Fin 4 → Bool} {p : Var → ℂ}

/-- Seven equations in nine variables leave a nonzero direction even after
one further coordinate has been prescribed to vanish. -/
theorem tangent_with_zero (hp : ∀ k, eqs τ σ p k = 0) (c : Var) :
    ∃ v, IsTangent τ σ p v ∧ v c = 0 ∧ v ≠ 0 := by
  by_contra! h
  let r : Eqn ⊕ Fin 2 ≃ Var := Fintype.equivOfCardEq (by simp [Fintype.card_option])
  have hn := jacobian_ne_zero (polys τ σ) p (fun k ↦ by
    rw [← MvPolynomial.coe_aeval_eq_eval, ← hp k]
    exact aeval_polys τ σ p k) (fun _ ↦ c) r (fun v hv hc ↦ h v (fun k ↦ by
      rw [← aeval_polys]
      exact hv k) (hc 0))
  apply hn
  rw [Matrix.det_zero_of_row_eq (i := Sum.inr 0) (j := Sum.inr 1) (by simp) (by
    funext j
    rfl), map_zero]

theorem node_endpoint (hp : ∀ k, eqs τ σ p k = 0) (hc : IsCritical τ σ p)
    {i : Fin 4} (hn : NodeChart τ σ p i) :
    ratio (jN σ p i) (jD σ p i) = some 0 ∨ ratio (jN σ p i) (jD σ p i) = none := by
  obtain ⟨a,b,hb,H⟩ := hn
  rcases hb with rfl | he | he
  · obtain ⟨w,hw,hwa,hw0⟩ := tangent_with_zero hp a
    exact (hw0 (H _ hw hwa (hc w hw).1)).elim
  · have hD : jD σ p i ≠ 0 := (qPair _ _).resolve_left (not_not.mpr he)
    exact .inl (by simp [ratio,he,hD])
  · exact .inr (by simp [ratio,he])

theorem ratio_on_graph {i : Pencil} {b : Level} {u v z : ℂ} (hne : u ≠ 0 ∨ v ≠ 0)
    (hg : onGraph i b u v z) : ratio u v = (branchPoint i b z).1 := by
  have hn := graph_regular i b z
  unfold onGraph at hg
  change ratio u v = ratio _ _
  by_cases hv : v = 0
  · have hu := hne.resolve_right (not_not.mpr hv)
    rw [hv, mul_zero] at hg
    have hd := (mul_eq_zero.mp hg.symm).resolve_right hu
    simp [ratio,hd,hv]
  · have hd : (graph i b).d.value z ≠ 0 := by
      intro hd
      rw [hd, zero_mul] at hg
      exact hn.resolve_right (not_not.mpr hd) ((mul_eq_zero.mp hg).resolve_right hv)
    simp only [ratio, hv, hd, if_false, Option.some.injEq]
    exact (div_eq_div_iff hv hd).mpr (by rw [mul_comm u, hg])

theorem wronskian_zero (g : Graph) (z u v dz : ℂ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hdz : dz ≠ 0) (hg : g.n.value z * v = g.d.value z * u)
    (ht : onTangent g u v z 0 0 dz) : (wronskian g).value z = 0 := by
  rw [wronskian_value]
  simp only [onTangent,mul_zero,add_zero] at ht
  have h : g.n.slope z * v = g.d.slope z * u := by
    apply mul_left_cancel₀ hdz
    linear_combination ht
  rcases hne with hu | hv
  · apply (mul_eq_zero.mp _).resolve_left hu
    linear_combination -(g.n.slope z)*hg + (g.n.value z)*h
  · apply (mul_eq_zero.mp _).resolve_left hv
    linear_combination -(g.d.slope z)*hg + (g.d.value z)*h

def params (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ) : Quadric :=
  (ratio (jN σ p 0) (jD σ p 0),ratio (jn τ p) (jd τ p))

theorem two_branch_exceptional (hp : ∀ k, eqs τ σ p k = 0) (he : jd τ p ≠ 0)
    {i j : Fin 4} (hij : i < j) (hi : p (some (i,true)) = 0)
    (hj : p (some (j,true)) = 0) : params τ σ p ∈ exceptional := by
  have hz : jn τ p = jn τ p / jd τ p * jd τ p := (div_mul_cancel₀ _ he).symm
  obtain ⟨b,hb⟩ := ram_on_graph_of hp he hz i hi
  obtain ⟨c,hc⟩ := ram_on_graph_of hp he hz j hj
  right
  simp only [Set.mem_iUnion]
  exact ⟨pen i,pen j,pen_earlier hij,b,c,_,det_onGraph (qPair _ _) hb hc,
    Prod.ext (ratio_on_graph (qPair _ _) hb).symm (by simp [params,ratio,he,branchPoint])⟩

theorem branch_infinite_exceptional (hp : ∀ k, eqs τ σ p k = 0) (hd : jd τ p = 0)
    (i : Fin 4) (hi : p (some (i,true)) = 0) : params τ σ p ∈ exceptional := by
  obtain ⟨b,hb⟩ := ram_infinity_of hp hd i hi
  have he : jD σ p 0 ≠ 0 := by
    intro e
    rw [e,mul_zero] at hb
    exact (qPair _ _).resolve_left (not_not.mpr hb) e
  left; left; right
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨pen i,b,by simp [params,ratio,hd,he,hb]⟩

theorem pen_ne_base {i : Fin 4} (hi : i ≠ 0) : pen i ≠ .base := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals decide

theorem critical_ordinary (hp : ∀ k, eqs τ σ p k = 0) (hc : IsCritical τ σ p)
    (h1 : jN σ p 0 * jn τ p ≠ 0 ∨ jD σ p 0 * jd τ p ≠ 0)
    (h2 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 2 * jD σ p 0) * (jd τ p ^ 2 + jn τ p ^ 2) ≠ 0)
    (h3 : (jN σ p 0 - jD σ p 0) * jn τ p * jd τ p ≠ 0 ∨
      (jN σ p 0 - 3 * jD σ p 0) * (jd τ p ^ 2 + 2 * jn τ p ^ 2) ≠ 0) :
    params τ σ p ∈ exceptional := by
  obtain ⟨v,hv,hvt,hvn⟩ := tangent_with_zero hp none
  obtain ⟨vx,vy⟩ := hc _ hv
  have hi : ∃ i : Fin 4, i ≠ 0 ∧ p (some (i,true)) = 0 := by
    by_contra! hn
    refine hvn (ram_finish hp hv h1 h2 h3 vx hvt (fun i ↦ ?_))
    by_cases h : i = 0
    · exact .inr (h.symm ▸ vy)
    · exact .inl (hn _ h)
  obtain ⟨i,hi,hyi⟩ := hi
  by_cases he : jd τ p = 0
  · exact branch_infinite_exceptional hp he i hyi
  by_cases hj : ∃ j : Fin 4, j ≠ i ∧ p (some (j,true)) = 0
  · obtain ⟨j,hj,hyj⟩ := hj
    rcases lt_or_gt_of_ne hj with h|h
    · exact two_branch_exceptional hp he h hyj hyi
    · exact two_branch_exceptional hp he h hyi hyj
  push Not at hj
  obtain ⟨w,hw,hwy,hwn⟩ := tangent_with_zero hp (some (i,true))
  have hx := (hc _ hw).1
  have ht : w none ≠ 0 := by
    intro ht
    refine hwn (ram_finish hp hw h1 h2 h3 hx ht (fun j ↦ ?_))
    by_cases h : j = i
    · exact .inr (h.symm ▸ hwy)
    · exact .inl (hj _ h)
  have hz : jn τ p = jn τ p / jd τ p * jd τ p := (div_mul_cancel₀ _ he).symm
  have hdz : jd τ p ^ 2 * (-chartSign τ * w none / jd τ p ^ 2) = -chartSign τ * w none :=
    mul_div_cancel₀ _ (pow_ne_zero 2 he)
  obtain ⟨b,hb,tb⟩ := ram_graph_of hp hw he hz hdz i hyi
  rw [hx,mul_zero,mul_zero] at tb
  have hdz' := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (chartSign_ne τ)) ht) (pow_ne_zero 2 he)
  have hw0 := wronskian_zero _ _ _ _ _ (qPair _ _) hdz' hb tb
  left; right
  simp only [Set.mem_iUnion]
  exact ⟨pen i,pen_ne_base hi,b,_,hw0,
    Prod.ext (ratio_on_graph (qPair _ _) hb).symm (by simp [params,ratio,he,branchPoint])⟩

end QuadraticProjection.Pencils
end
end

section
noncomputable section
namespace QuadraticProjection.Pencils

/-- The homogeneous equations for a pencil to have a base point. -/
def raw (u v n d : ℂ) : Fin 4 → ℂ × ℂ :=
  ![(u,v),(u*n,v*d),((u-v)*n*d,(u-2*v)*(d^2+n^2)),((u-v)*n*d,(u-3*v)*(d^2+2*n^2))]

theorem raw_zero {u v n d : ℂ} (hu : u ≠ 0 ∨ v ≠ 0) (hn : n ≠ 0 ∨ d ≠ 0) (i : Fin 4) :
    raw u v n d i = (0,0) ↔ formula (ratio u v) (ratio n d) i = (0,0) := by
  obtain ⟨a,ha,hu,hv⟩ := ratio_scale hu
  obtain ⟨b,hb,hn,hd⟩ := ratio_scale hn
  generalize ratio u v = x at hu hv ⊢
  generalize ratio n d = z at hn hd ⊢
  let k := if i = 0 then a else if i = 1 then a*b else a*b^2
  have hk : k ≠ 0 := by unfold k; split_ifs <;> simp [ha,hb]
  have he : raw u v n d i = (k * (formula x z i).1, k * (formula x z i).2) := by
    rw [hu,hv,hn,hd]
    fin_cases i <;> norm_num [k,formula,raw] <;> constructor <;> ring
  rw [he]
  simp [Prod.ext_iff,hk]

theorem node_of_formula {u z : Line} {i : Fin 4} (h : formula u z i = (0,0)) :
    (u,z) ∈ nodes := by
  fin_cases i <;> cases u <;> cases z <;> simp [formula,num,den,nodes] at h ⊢
  all_goals grind

variable {τ : Bool} {σ : Fin 4 → Bool} {p : Var → ℂ}

theorem raw_node (hp : ∀ k, eqs τ σ p k = 0) (i : Fin 4)
    (h : raw (jN σ p 0) (jD σ p 0) (jn τ p) (jd τ p) i = (0,0)) :
    NodeChart τ σ p i := by
  fin_cases i
  · have h' : jN σ p 0 = 0 ∧ jD σ p 0 = 0 := Prod.mk.inj h
    exact ((qPair _ _).elim (fun e ↦ e h'.1) (fun e ↦ e h'.2)).elim
  · obtain ⟨a,b⟩ := Prod.mk.inj h
    rcases node_first (jN σ p 0) (jD σ p 0) (jn τ p) (jd τ p) (qPair _ _) (qPair _ _)
      a b with ⟨hN0,hd⟩ | ⟨hD0,hn⟩
    · exact node_first_infinity τ σ p hp hN0 hd
    · exact node_first_zero τ σ p hp hD0 hn
  · exact node_second_case τ σ p hp (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · exact node_third_case τ σ p hp (Prod.mk.inj h).1 (Prod.mk.inj h).2

theorem critical_marked (hp : ∀ k, eqs τ σ p k = 0) (hc : IsCritical τ σ p) :
    (∀ i, formula (params τ σ p).1 (params τ σ p).2 i = (0,0) →
      ratio (jN σ p i) (jD σ p i) = some 0 ∨ ratio (jN σ p i) (jD σ p i) = none) ∧
      params τ σ p ∈ exceptional := by
  constructor
  · intro i hi
    exact node_endpoint hp hc (raw_node hp i ((raw_zero (qPair _ _) (qPair _ _) i).mpr hi))
  by_cases h : ∃ i, raw (jN σ p 0) (jD σ p 0) (jn τ p) (jd τ p) i = (0,0)
  · obtain ⟨i,hi⟩ := h
    exact .inl (.inl (.inl (node_of_formula ((raw_zero (qPair _ _) (qPair _ _) i).mp hi))))
  push Not at h
  have aux (x y : ℂ) (H : (x,y) ≠ (0,0)) : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! he
    exact H (Prod.ext he.1 he.2)
  exact critical_ordinary hp hc (aux _ _ (h 1)) (aux _ _ (h 2)) (aux _ _ (h 3))

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

include hq in
/-- a tangent vector at a chart point of the surface is a dual-number point of the surface -/
theorem tangent_dual (hE : IsAbelianVariety E) (τ : Bool) (σ : Fin 4 → Bool) (p : Var → ℂ)
    (hp : ∀ k, eqs τ σ p k = 0)
    (hc : ∃ c₁ c₂ : Var, ∀ v : Var → ℂ, IsTangent τ σ p v → v c₁ = 0 → v c₂ = 0 → v = 0)
    (t : Var → ℂ) (ht : IsTangent τ σ p t) (g : AmbientRing σ →ₐ[ℂ] DualNumber ℂ)
    (hg : g ∘ ambientVar σ = jet p t) :
    ∃ V : DualPoint ⟶ surface Q line lineValue,
      V ≫ inclusion Q line lineValue = affMap g ≫ chartU h τ σ := by
  obtain ⟨s, hs, φ, hφ⟩ := chart_etale τ σ p hp hc
  letI := φ.toRingHom.toAlgebra
  have : Algebra.Etale PlaneRing (Loc (polys τ σ) s) := hφ
  obtain ⟨hred, -⟩ := etale_idempotents (A := PlaneRing) (T := Loc (polys τ σ) s)
  obtain ⟨j, hj, hjeq⟩ := local_model h Q hq hE τ σ s hred
  have hu : IsUnit (MvPolynomial.aeval (jet p t) s) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, aeval_jet, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    exact Ne.isUnit hs
  obtain ⟨ψ, hψ⟩ := loc_desc (g := polys τ σ) (h := s) (jet p t)
    (fun k ↦ by rw [aeval_polys']; exact ht k) hu
  let e : AmbientRing σ →+* DualNumber ℂ :=
    ψ.comp ((algebraMap (ChartRing τ σ) (Loc (polys τ σ) s)).comp (chartMap τ σ))
  have he : e = g.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro y
    change ψ (toLoc (polys τ σ) s y) = g (Ideal.Quotient.mk _ y)
    rw [hψ, ambient_aeval, hg]
  have hl : Spec.map (CommRingCat.ofHom ψ) ≫ j ≫ (inclusion Q line lineValue).left =
      (affMap g ≫ chartU h τ σ).left := by
    rw [hjeq, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom e) ≫ (chartU h τ σ).left =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (chartU h τ σ).left
    rw [he]
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom ψ) ≫ j) ?_, ?_⟩
  · change (Spec.map (CommRingCat.ofHom ψ) ≫ j) ≫ (inclusion Q line lineValue).left ≫
      (ambient E line).hom = DualPoint.hom
    simp only [Category.assoc]
    rw [← Category.assoc j, ← Category.assoc (Spec.map (CommRingCat.ofHom ψ)), hl]
    exact Over.w (affMap g ≫ chartU h τ σ)
  · apply Over.OverMorphism.ext
    exact (Category.assoc _ _ _).trans hl

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

abbrev reduceJet : Point ⟶ DualPoint :=
  affPoint (TrivSqZeroExt.fstHom ℂ ℂ ℂ)

theorem reduceJet_projection : reduceJet ≫ projection = 𝟙 Point := by
  apply Over.OverMorphism.ext
  exact Over.w reduceJet

theorem projection_pt : projection ≫ pt = affMap (Algebra.ofId ℂ (DualNumber ℂ)) := by
  apply Over.OverMorphism.ext
  change DualPoint.hom ≫ Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = _
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  rfl

variable {τ : Bool} {σ : Fin 4 → Bool} {p t : Var → ℂ}

def InChart (hp : ∀ k, eqs τ σ p k = 0) (x : Point ⟶ surface Q line lineValue) : Prop :=
  x ≫ inclusion Q line lineValue = pt ≫ chartAt h τ σ p (fun i ↦ hp (Sum.inl i))

def OnJet (ht : IsTangent τ σ p t) (V : DualPoint ⟶ surface Q line lineValue) : Prop :=
  V ≫ inclusion Q line lineValue = chartAt h τ σ (jet p t) (fun i ↦ ht (Sum.inl i))

include hq in
theorem read_jet (hE : IsAbelianVariety E) (V : DualPoint ⟶ surface Q line lineValue) :
    ∃ (τ : Bool) (σ : Fin 4 → Bool) (p t : Var → ℂ) (_ : ∀ k, eqs τ σ p k = 0)
      (ht : IsTangent τ σ p t), OnJet h Q ht V := by
  obtain ⟨τ, σ, g, hg, heqs⟩ := dual_chart h Q hq hE two_coordinates V
  let p : Var → ℂ := fun u ↦ (g (ambientVar σ u)).fst
  let t : Var → ℂ := fun u ↦ (g (ambientVar σ u)).snd
  have hjet : jet p t = g ∘ ambientVar σ := by
    funext u
    apply TrivSqZeroExt.ext
    · exact jet_fst p t u
    · exact jet_snd p t u
  have hT : IsTangent τ σ p t := fun k ↦ by rw [hjet]; exact heqs k
  have hp : ∀ k, eqs τ σ p k = 0 := fun k ↦ by
    have e := fst_eqs τ σ p t k
    rw [hT k, TrivSqZeroExt.fst_zero] at e
    exact e.symm
  exact ⟨τ, σ, p, t, hp, hT, hg.trans (chartAt_lift h τ σ (ambientVar_eq σ) _ g hjet.symm)⟩

include hq in
theorem realize_jet (hE : IsAbelianVariety E) (hp : ∀ k, eqs τ σ p k = 0)
    (ht : IsTangent τ σ p t) : ∃ V, OnJet h Q ht V := by
  obtain ⟨g, hg⟩ := ambient_lift σ (jet p t) (fun i ↦ ht (Sum.inl i))
  obtain ⟨V, hV⟩ := tangent_dual h Q hq hE τ σ p hp (two_coordinates τ σ p hp) t ht g hg
  exact ⟨V, hV.trans (chartAt_lift h τ σ (ambientVar_eq σ) _ g hg)⟩

variable {V : DualPoint ⟶ surface Q line lineValue} {x : Point ⟶ surface Q line lineValue}
  {hp : ∀ k, eqs τ σ p k = 0} {ht : IsTangent τ σ p t}

theorem jet_base (hp : ∀ k, eqs τ σ p k = 0) (hV : OnJet h Q ht V) :
    InChart h Q hp (reduceJet ≫ V) := by
  unfold InChart
  unfold OnJet at hV
  erw [Category.assoc, hV, reduceJet, affPoint_eq, Category.assoc]
  exact congrArg (fun g ↦ pt ≫ g) (chartAt_lift h τ σ _ _ (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
    (funext (jet_fst p t)))

theorem same_point (hx : InChart h Q hp x) (hV : OnJet h Q ht V) :
    reduceJet ≫ V = x := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (graphIdeal Q line lineValue).subschemeι).mp
  have e : (reduceJet ≫ V) ≫ inclusion Q line lineValue = x ≫ inclusion Q line lineValue :=
    Eq.trans (jet_base h Q hp hV) (Eq.symm hx)
  exact congrArg CommaMorphism.left e

theorem jet_constant (p t : Var → ℂ) (c : Var) :
    jet p t c = (Algebra.ofId ℂ (DualNumber ℂ)) (p c) ↔ t c = 0 := by
  change jet p t c = algebraMap ℂ (DualNumber ℂ) (p c) ↔ _
  rw [TrivSqZeroExt.algebraMap_eq_inl]
  constructor
  · intro e
    rw [← jet_snd p t c, e, TrivSqZeroExt.snd_inl]
  · intro e
    rw [jet, e, TrivSqZeroExt.inr_zero, add_zero]

theorem jet_stationary (hx : InChart h Q hp x) (hV : OnJet h Q ht V) (i : Fin 4) :
    V ≫ project Q line lineValue ≫ coord E i = projection ≫ x ≫ project Q line lineValue ≫ coord E i ↔
      t (some (i,false)) = 0 ∧ t (some (i,true)) = 0 := by
  unfold InChart at hx
  unfold OnJet at hV
  let f := Algebra.ofId ℂ (DualNumber ℂ)
  have he : projection ≫ x ≫ inclusion Q line lineValue =
      chartAt h τ σ (f ∘ p) (map_hw f (fun i ↦ hp (Sum.inl i))) := by
    rw [hx, ← Category.assoc, projection_pt]
    exact chartAt_comp h f τ σ p _
  have hpv : V ≫ project Q line lineValue ≫ coord E i =
      curvePart h (σ i) (jet p t (some (i,false))) (jet p t (some (i,true))) (ht (Sum.inl i)) := by
    rw [project, Category.assoc, ← Category.assoc, hV]
    exact chartAt_fst h τ σ (jet p t) _ i
  have hpx : projection ≫ x ≫ project Q line lineValue ≫ coord E i =
      curvePart h (σ i) (f (p (some (i,false)))) (f (p (some (i,true))))
        (map_cubic f (hp (Sum.inl i))) := by
    rw [project, Category.assoc, ← Category.assoc x, ← Category.assoc projection, he]
    exact chartAt_fst h τ σ (f ∘ p) _ i
  rw [hpv,hpx]
  rw [← jet_constant p, ← jet_constant p]
  constructor
  · exact curvePart_injective h
  · rintro ⟨e₁, e₂⟩
    congr 1 <;> assumption

variable (D : GraphData Q (project Q line lineValue))
  (hD : ∀ x, (x ≫ parameterMap Q line lineValue).left = lineValue (D.z x))

include hq hD in
theorem chart_values (hx : InChart h Q hp x) :
    (∀ i, Q.q (components (project Q line lineValue) x i) = ratio (jN σ p i) (jD σ p i)) ∧
    D.z x = ratio (jn τ p) (jd τ p) := by
  unfold InChart at hx
  constructor
  · intro i
    have e := chart_q h Q hq τ σ p (fun i ↦ hp (Sum.inl i)) i
    rw [← hx] at e
    simpa only [components, project, Category.assoc, jN, jD] using e
  · apply lineValue_injective
    rw [← hD x, parameterMap, ← Category.assoc, hx]
    exact chart_line h τ σ p _

include hq hD in
theorem surface_critical_finite (hE : IsAbelianVariety E) :
    Set.Finite {x | critical (project Q line lineValue ≫ coord E 0) x} := by
  apply (finite_marked D).subset
  intro x hcrit
  obtain ⟨τ, σ, p, t, hp, ht, hV⟩ := read_jet h Q hq hE (projection ≫ x)
  have hx := jet_base h Q hp hV
  rw [← Category.assoc, reduceJet_projection, Category.id_comp] at hx
  have hc : IsCritical τ σ p := by
    intro u hu
    obtain ⟨W, hW⟩ := realize_jet h Q hq hE hp hu
    apply (jet_stationary h Q hx hW 0).mp
    exact hcrit W (congrArg CommaMorphism.left (same_point h Q hx hW))
  obtain ⟨he, hm⟩ := critical_marked hp hc
  obtain ⟨hi, hz⟩ := chart_values h Q hq D hD hx
  have e : D.param x = params τ σ p := Prod.ext (hi 0) hz
  refine ⟨?_, e.symm ▸ hm⟩
  intro i h
  rw [e] at h
  rw [hi i]
  exact he i h

theorem numerator_zero {a b : ℂ} (h : ratio a b = some 0) : a = 0 := by
  unfold ratio at h
  split at h
  · contradiction
  · rename_i hb
    exact (div_eq_zero_iff.mp (Option.some.inj h)).resolve_right hb

include hq hD in
theorem surface_critical_nonempty (hE : IsAbelianVariety E) :
    Set.Nonempty {x | critical (project Q line lineValue ≫ coord E 0) x} := by
  let b := Q.pick (some 0)
  let v : Fin 4 → EP E := fun _ ↦ b
  have hh (p : EP E) : incidence (Q.q ∘ axis v 1 p) none := by
    intro i
    fin_cases i <;> norm_num [formula,axis,v,b,pick_spec,matchesLine,num,den]
  obtain ⟨l,hl⟩ := D.lines v 1 (fun _ ↦ none) (.inl ⟨_,fun _ ↦ rfl⟩) hh
  refine ⟨b ≫ l, ?_⟩
  intro V hV
  obtain ⟨τ, σ, p, t, hp, ht, hjet⟩ := read_jet h Q hq hE V
  have hx := jet_base h Q hp hjet
  rw [show reduceJet ≫ V = b ≫ l from Over.OverMorphism.ext hV] at hx
  obtain ⟨hi, hz⟩ := chart_values h Q hq D hD hx
  rw [(hl b).2] at hz
  have hd : jd τ p = 0 := by simpa [ratio] using hz.symm
  have hn (i : Fin 4) : jN σ p i = 0 := by
    apply numerator_zero (b := jD σ p i)
    rw [← hi, (hl b).1]
    by_cases he : i = 1 <;> simp [axis, v, b, pick_spec, he]
  exact (jet_stationary h Q hx hjet 0).mpr (critical_origin τ σ p hp (hn 0) hd (hn 1) t ht)

theorem surface_critical (hE : IsAbelianVariety E) (hQ : CubicQuotient Q) :
    Set.Nonempty {x | critical (project Q line lineValue ≫ coord E 0) x} ∧
    Set.Finite {x | critical (project Q line lineValue ≫ coord E 0) x} := by
  obtain ⟨q, hq'⟩ := hQ.schemeMap
  obtain ⟨h, hq⟩ := hQ
  obtain ⟨D, hD⟩ := surface_graphData h Q hq hE q hq'
  exact ⟨surface_critical_nonempty h Q hq D hD hE, surface_critical_finite h Q hq D hD hE⟩

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

theorem surface_connected {E : CommGrp Space} (Q : DoubleCover E)
    (hE : IsAbelianVariety E) (hQ : CubicQuotient Q)
    (hf : Set.Finite {x | critical (project Q line lineValue ≫ coord E 0) x}) :
    ConnectedSpace (surface Q line lineValue).left := by
  obtain ⟨q,hq'⟩ := hQ.schemeMap
  obtain ⟨h,hq⟩ := hQ
  have := surface_proper Q hE
  have := hE.2.2
  obtain ⟨D,-⟩ := surface_graphData h Q hq hE q hq'
  have H := surface_planeCharts h Q hq hE two_coordinates
  obtain ⟨w,hw⟩ := D.fiber_component hE
  have empty (U : Set (surface Q line lineValue).left) (hc : IsClopen U) (hn : w ∉ U) : U = ∅ := by
    apply no_finite_on_open H _ hf hc.isOpen
    apply finite_off_fiber Q q hq' _ hc
    intro x hx he
    exact (hc.compl.connectedComponent_subset hn (hw x he)) hx
  apply connectedSpace_iff_clopen.mpr
  refine ⟨⟨w⟩,fun U hc ↦ ?_⟩
  by_cases hw : w ∈ U
  · right
    have he := empty Uᶜ hc.compl (fun h ↦ h hw)
    apply Set.eq_univ_iff_forall.mpr
    intro y
    by_contra ne
    exact Set.notMem_empty y (he ▸ (show y ∈ Uᶜ from ne))
  · exact .inl (empty U hc hw)

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

section

variable {p t : Var → ℂ} (δ : PowerRing (fun _ ↦ false) →ₐ[ℂ] DualNumber ℂ)
  (hδ : ∀ v, δ (powerVar (fun _ ↦ false) v) = jet p t (some v))

include hδ

theorem pN_fst (i : Fin 4) : (δ (pN i)).fst = qNum false (p (some (i,false))) := by
  rw [pN, map_qNum, hδ, qNum_fst, jet_fst]

theorem pN_snd (i : Fin 4) : (δ (pN i)).snd = 5 * t (some (i,false)) := by
  rw [pN, map_qNum, hδ, qNum_snd, jet_snd]
  norm_num [qNS]

theorem pD_fst (i : Fin 4) : (δ (pD i)).fst = qDen false (p (some (i,false))) := by
  rw [pD, map_qDen, hδ, qDen_fst, jet_fst]

theorem pD_snd (i : Fin 4) : (δ (pD i)).snd = t (some (i,false)) := by
  rw [pD, map_qDen, hδ, qDen_snd, jet_snd]
  norm_num [qDS]

end

theorem slopeZero_zero : slopeZero 0 = 0 := by
  have a : (0 : Fin 4) ≠ 2 := by decide
  have b : (0 : Fin 4) ≠ 3 := by decide
  simp [slopeZero, a, b]

theorem slopeZero_one : slopeZero 1 = 0 := by
  have a : (1 : Fin 4) ≠ 2 := by decide
  have b : (1 : Fin 4) ≠ 3 := by decide
  simp [slopeZero, a, b]

theorem slopeZero_two : slopeZero 2 = 1/2 := by simp [slopeZero]

theorem slopeZero_three : slopeZero 3 = 1/3 := by
  have a : (3 : Fin 4) ≠ 2 := by decide
  simp [slopeZero, a]

theorem slopeInfinity_zero : slopeInfinity 0 = 0 := by
  have a : (0 : Fin 4) ≠ 1 := by decide
  simp [slopeInfinity, a]

theorem slopeInfinity_one : slopeInfinity 1 = 1 := by simp [slopeInfinity]

theorem slopeInfinity_two : slopeInfinity 2 = 0 := by
  have a : (2 : Fin 4) ≠ 1 := by decide
  simp [slopeInfinity, a]

theorem slopeInfinity_three : slopeInfinity 3 = 0 := by
  have a : (3 : Fin 4) ≠ 1 := by decide
  simp [slopeInfinity, a]

section

variable (r : ℂ) (δ : PowerRing (fun _ ↦ false) →ₐ[ℂ] DualNumber ℂ)

/-- the values of the four relation elements on the tangent vector at t = -11/5 -/
theorem duals_zero
    (hδ : ∀ v, δ (powerVar (fun _ ↦ false) v) =
      jet (explicitPoint r (-11/5)) (explicitTangent r 1 slopeZero) (some v)) :
    (δ relA).fst = 0 ∧ (δ relA).snd = 0 ∧ (δ relB).fst = 0 ∧ (δ relB).snd = 1/125 ∧
      (δ relC).fst = 0 ∧ (δ relC).snd = 0 ∧ (δ relD).fst = 0 ∧ (δ relD).snd = 0 := by
  have hNf : ∀ i, (δ (pN i)).fst = 0 := by
    intro i
    rw [pN_fst δ hδ i]
    show qNum false (-11/5 : ℂ) = 0
    norm_num [qNum]
  have hNs : ∀ i, (δ (pN i)).snd = 5 * slopeZero i := by
    intro i
    exact pN_snd δ hδ i
  have hDf : ∀ i, (δ (pD i)).fst = -1/5 := by
    intro i
    rw [pD_fst δ hδ i]
    show qDen false (-11/5 : ℂ) = -1/5
    norm_num [qDen]
  have hDs : ∀ i, (δ (pD i)).snd = slopeZero i := by
    intro i
    exact pD_snd δ hδ i
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [relA, relB, relC, relD, map_mul, map_sub, map_ofNat, TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, dfst2, dfst3, dsnd2,
      dsnd3, hNf, hNs, hDf, hDs, slopeZero_zero, slopeZero_one, slopeZero_two, slopeZero_three]
  all_goals norm_num

/-- the values of the four relation elements on the tangent vector at t = -2 -/
theorem duals_infinity
    (hδ : ∀ v, δ (powerVar (fun _ ↦ false) v) =
      jet (explicitPoint r (-2)) (explicitTangent r 0 slopeInfinity) (some v)) :
    (δ relA).snd = 5 ∧ (δ relB).snd = 0 ∧ (δ relC).snd = 0 ∧ (δ relD).snd = 0 := by
  have hNf : ∀ i, (δ (pN i)).fst = 0 := by
    intro i
    rw [pN_fst δ hδ i]
    show qNum false (-11/5 : ℂ) = 0
    norm_num [qNum]
  have hNs : ∀ i, (δ (pN i)).snd = 5 * slopeInfinity i := by
    intro i
    exact pN_snd δ hδ i
  have hDf : ∀ i, (δ (pD i)).fst = -1/5 := by
    intro i
    rw [pD_fst δ hδ i]
    show qDen false (-11/5 : ℂ) = -1/5
    norm_num [qDen]
  have hDs : ∀ i, (δ (pD i)).snd = slopeInfinity i := by
    intro i
    exact pD_snd δ hδ i
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [relA, relB, relC, relD, map_mul, map_sub, map_ofNat, TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, dfst2, dfst3, dsnd2,
      dsnd3, hNf, hNs, hDf, hDs, slopeInfinity_zero, slopeInfinity_one, slopeInfinity_two,
      slopeInfinity_three]
  all_goals norm_num

end

/-- two dual-number points of the chart of the fourth power with the same base point -/
theorem fst_hom_eq {p p' t t' : Var → ℂ} (δ ε : PowerRing (fun _ ↦ false) →ₐ[ℂ] DualNumber ℂ)
    (hδ : ∀ v, δ (powerVar (fun _ ↦ false) v) = jet p t (some v))
    (hε : ∀ v, ε (powerVar (fun _ ↦ false) v) = jet p' t' (some v))
    (hpp : ∀ v, p (some v) = p' (some v)) : ∀ s, (δ s).fst = (ε s).fst := by
  have he : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp δ = (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp ε := by
    apply power_hom_ext
    intro v
    change (δ (powerVar (fun _ ↦ false) v)).fst = (ε (powerVar (fun _ ↦ false) v)).fst
    rw [hδ v, hε v, jet_fst, jet_fst]
    exact hpp v
  intro s
  exact DFunLike.congr_fun he s

variable {E : CommGrp Space} (h : E.X = CubicBase.C ℂ) (Q : DoubleCover E)
  (hq : ∀ p, Q.q p = coordinate (Elliptic.CubicPoints.xcoord
      (Elliptic.CubicPoints.pointEquiv.symm (p ≫ eqToHom h))))

/-- a point of the surface inside an ambient chart, projected to the chart of the fourth power -/
theorem project_of_chart {A : Type} [CommRing A] [Algebra ℂ A] (τ : Bool) (σ : Fin 4 → Bool)
    (V : aff A ⟶ surface Q line lineValue) (g : AmbientRing σ →ₐ[ℂ] A) (w : Fin 4 × Bool → A)
    (hw : ∀ i, cubicEq (σ i) (w (i,false)) (w (i,true)) = 0)
    (φ : PowerRing σ →ₐ[ℂ] A) (hφ : φ ∘ powerVar σ = w)
    (hgw : ∀ j, g (ambientVar σ (some j)) = w j)
    (hV : V ≫ inclusion Q line lineValue = affMap g ≫ chartAt h τ σ (ambientVar σ) (ambientVar_eq σ)) :
    V ≫ project Q line lineValue = affMap φ ≫ powerAt h σ (powerVar σ) (powerVar_eq σ) := by
  have hcf : chartAt h τ σ (ambientVar σ) (ambientVar_eq σ) ≫ fst _ _ =
      powerAt h σ (fun j ↦ ambientVar σ (some j)) (ambientVar_eq σ) := by
    rw [chartAt, lift_fst]
  show V ≫ (inclusion Q line lineValue ≫ fst _ _) = _
  rw [← Category.assoc, hV, Category.assoc, hcf]
  exact (powerAt_lift h σ (ambientVar_eq σ) hw g (funext hgw)).trans
    (powerAt_lift h σ (powerVar_eq σ) hw φ hφ).symm

/-- the conclusion of item E from the two dual points of the surface -/
theorem explicit_duals_of_duals (r : ℂ) (hr : r^2 = (-11/5)^3 - (-11/5)) (hr0 : r ≠ 0)
    (V0 V1 : DualPoint ⟶ surface Q line lineValue)
    (g0 g1 : AmbientRing (fun _ ↦ false) →ₐ[ℂ] DualNumber ℂ)
    (hg0 : g0 ∘ ambientVar (fun _ ↦ false) =
      jet (explicitPoint r (-11/5)) (explicitTangent r 1 slopeZero))
    (hg1 : g1 ∘ ambientVar (fun _ ↦ false) =
      jet (explicitPoint r (-2)) (explicitTangent r 0 slopeInfinity))
    (ht0 : IsTangent false (fun _ ↦ false) (explicitPoint r (-11/5))
      (explicitTangent r 1 slopeZero))
    (ht1 : IsTangent false (fun _ ↦ false) (explicitPoint r (-2))
      (explicitTangent r 0 slopeInfinity))
    (hV0 : V0 ≫ inclusion Q line lineValue =
      affMap g0 ≫ chartAt h false (fun _ ↦ false) (ambientVar _) (ambientVar_eq _))
    (hV1 : V1 ≫ inclusion Q line lineValue =
      affMap g1 ≫ chartAt h false (fun _ ↦ false) (ambientVar _) (ambientVar_eq _)) :
    ∃ (δ ε : PowerRing (fun _ ↦ false) →ₐ[ℂ] DualNumber ℂ)
      (vδ vε : DualPoint ⟶ surface Q line lineValue),
      vδ.left ≫ (project Q line lineValue).left =
        Spec.map (CommRingCat.ofHom δ.toRingHom) ≫
          (powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)).left ∧
      vε.left ≫ (project Q line lineValue).left =
        Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
          (powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)).left ∧
      (∀ s, (δ s).fst = (ε s).fst) ∧ (δ relA).fst = 0 ∧ (δ relB).fst = 0 ∧ (δ relC).fst = 0 ∧
      (δ relD).fst = 0 ∧
      (δ relB).snd * (ε relA).snd + (δ relA).snd * (ε relB).snd ≠
        (δ relD).snd * (ε relC).snd + (δ relC).snd * (ε relD).snd := by
  obtain ⟨δ, hδ⟩ := power_lift (fun _ ↦ false)
    (fun j ↦ jet (explicitPoint r (-11/5)) (explicitTangent r 1 slopeZero) (some j))
    (fun i ↦ ht0 (Sum.inl i))
  obtain ⟨ε, hε⟩ := power_lift (fun _ ↦ false)
    (fun j ↦ jet (explicitPoint r (-2)) (explicitTangent r 0 slopeInfinity) (some j))
    (fun i ↦ ht1 (Sum.inl i))
  have hδv : ∀ v, δ (powerVar (fun _ ↦ false) v) =
      jet (explicitPoint r (-11/5)) (explicitTangent r 1 slopeZero) (some v) :=
    fun v ↦ congrFun hδ v
  have hεv : ∀ v, ε (powerVar (fun _ ↦ false) v) =
      jet (explicitPoint r (-2)) (explicitTangent r 0 slopeInfinity) (some v) :=
    fun v ↦ congrFun hε v
  have key0 : V0 ≫ project Q line lineValue =
      affMap δ ≫ powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _) :=
    project_of_chart (A := DualNumber ℂ) h Q false (fun _ ↦ false) V0 g0
      (fun j ↦ jet (explicitPoint r (-11/5)) (explicitTangent r 1 slopeZero) (some j))
      (fun i ↦ ht0 (Sum.inl i)) δ hδ (fun j ↦ congrFun hg0 (some j)) hV0
  have key1 : V1 ≫ project Q line lineValue =
      affMap ε ≫ powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _) :=
    project_of_chart (A := DualNumber ℂ) h Q false (fun _ ↦ false) V1 g1
      (fun j ↦ jet (explicitPoint r (-2)) (explicitTangent r 0 slopeInfinity) (some j))
      (fun i ↦ ht1 (Sum.inl i)) ε hε (fun j ↦ congrFun hg1 (some j)) hV1
  have same : ∀ s, (δ s).fst = (ε s).fst :=
    fst_hom_eq δ ε hδv hεv (fun v ↦ rfl)
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2⟩ := duals_zero r δ hδv
  obtain ⟨e1, e2, e3, e4⟩ := duals_infinity r ε hεv
  refine ⟨δ, ε, V0, V1, congrArg CommaMorphism.left key0, congrArg CommaMorphism.left key1,
    same, a1, b1, c1, d1, ?_⟩
  rw [a2, b2, c2, d2, e1, e2, e3, e4]
  norm_num


include hq in
/-- the two dual points of the surface over the crossing of the projection to E^4 -/
theorem explicit_duals (hE : IsAbelianVariety E) :
    ∃ (δ ε : PowerRing (fun _ ↦ false) →ₐ[ℂ] DualNumber ℂ)
      (vδ vε : DualPoint ⟶ surface Q line lineValue),
      vδ.left ≫ (project Q line lineValue).left =
        Spec.map (CommRingCat.ofHom δ.toRingHom) ≫
          (powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)).left ∧
      vε.left ≫ (project Q line lineValue).left =
        Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
          (powerAt h (fun _ ↦ false) (powerVar _) (powerVar_eq _)).left ∧
      (∀ s, (δ s).fst = (ε s).fst) ∧ (δ relA).fst = 0 ∧ (δ relB).fst = 0 ∧ (δ relC).fst = 0 ∧
      (δ relD).fst = 0 ∧
      (δ relB).snd * (ε relA).snd + (δ relA).snd * (ε relB).snd ≠
        (δ relD).snd * (ε relC).snd + (δ relC).snd * (ε relD).snd := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((-11/5 : ℂ)^3 - (-11/5)) (n := 2) (by norm_num)
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hr
    norm_num at hr
  have ht0 : IsTangent false (fun _ ↦ false) (explicitPoint r (-11/5))
    (explicitTangent r 1 slopeZero) := tangent_at_zero r hr hr0
  have ht1 : IsTangent false (fun _ ↦ false) (explicitPoint r (-2))
    (explicitTangent r 0 slopeInfinity) := tangent_at_infinity r hr hr0
  obtain ⟨g0, hg0⟩ := ambient_lift (fun _ ↦ false)
    (jet (explicitPoint r (-11/5)) (explicitTangent r 1 slopeZero)) (fun i ↦ ht0 (Sum.inl i))
  obtain ⟨g1, hg1⟩ := ambient_lift (fun _ ↦ false)
    (jet (explicitPoint r (-2)) (explicitTangent r 0 slopeInfinity)) (fun i ↦ ht1 (Sum.inl i))
  obtain ⟨V0, hV0⟩ := tangent_dual h Q hq hE false (fun _ ↦ false) _
    (explicit_solution r _ hr (.inl rfl))
    (two_coordinates _ _ _ (explicit_solution r _ hr (.inl rfl))) _ ht0 g0 hg0
  obtain ⟨V1, hV1⟩ := tangent_dual h Q hq hE false (fun _ ↦ false) _
    (explicit_solution r _ hr (.inr rfl))
    (two_coordinates _ _ _ (explicit_solution r _ hr (.inr rfl))) _ ht1 g1 hg1
  exact explicit_duals_of_duals h Q r hr hr0 V0 V1 g0 g1 hg0 hg1 ht0 ht1 hV0 hV1
end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327 CategoryTheory AlgebraicGeometry
noncomputable section
namespace QuadraticProjection.Pencils
open Elliptic Elliptic.Projective

/-- Combine connectedness and the critical locus with the construction. -/
theorem final_main
    (hconn : ∀ {E : CommGrp Space} (Q : DoubleCover E), IsAbelianVariety E → CubicQuotient Q →
      ConnectedSpace (surface Q line lineValue).left)
    (hcrit : ∀ {E : CommGrp Space} (Q : DoubleCover E), IsAbelianVariety E → CubicQuotient Q →
      Set.Nonempty {x | critical (project Q line lineValue ≫ coord E 0) x} ∧
      Set.Finite {x | critical (project Q line lineValue ≫ coord E 0) x}) :
    type_of% @OMA.S_mo_431327.main := by
  obtain ⟨E, hE, hg, hh, -, Q, hQ⟩ := exists_fourfold
  obtain ⟨q, hq'⟩ := hQ.schemeMap
  have := hconn Q hE hQ
  obtain ⟨hw, hf⟩ := hcrit Q hE hQ
  obtain ⟨h, hq⟩ := hQ
  have hs := surface_not_smooth h Q hq hE (explicit_duals h Q hq hE)
  have := surface_proper Q hE
  obtain ⟨D, -⟩ := surface_graphData h Q hq hE q hq'
  exact pointwise_conclusion hE hg hh (project Q line lineValue)
    (surface_planeCharts h Q hq hE two_coordinates) D
    (fun x v hx hva ↦ surface_jets h Q hq hE two_coordinates x v hx hva) hw hf hs

end QuadraticProjection.Pencils
end
end

section
open OMA.S_mo_431327
open QuadraticProjection QuadraticProjection.Pencils
open Elliptic.Projective AlgebraicGeometry CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_431327.main := by
  have hcrit : ∀ {E : CommGrp Space} (Q : DoubleCover E), IsAbelianVariety E → CubicQuotient Q →
      Set.Nonempty {x | critical (project Q line lineValue ≫ coord E 0) x} ∧
      Set.Finite {x | critical (project Q line lineValue ≫ coord E 0) x} := by
    intro E Q hE hQ
    exact surface_critical Q hE hQ
  have hconn : ∀ {E : CommGrp Space} (Q : DoubleCover E), IsAbelianVariety E → CubicQuotient Q →
      ConnectedSpace (surface Q line lineValue).left := by
    intro E Q hE hQ
    exact surface_connected Q hE hQ (hcrit Q hE hQ).2
  exact final_main hconn hcrit
end
