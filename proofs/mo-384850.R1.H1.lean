import OMAReductions.R_mo_384850_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Projectivity of proper geometrically integral group schemes

The construction works over any field. We use an affine family of translates
to produce homogeneous coordinates over the ground field. The proof of
`Moving.projective` at the end assembles the following steps.

* Choose an affine open T of X and a finite surjection T → 𝔸ⁿ by Noether
  normalization. Write f for its base change T × X → 𝔸ⁿ_X. In T × X the open
  W defined by a⁻¹x ∈ T is affine by a change of coordinates. Each fiber
  over X has its generic point in W. Every open that meets the complement
  of W also meets it over the generic point of X. For this last assertion
  use the open immersion (a, x) ↦ (a⁻¹x, x) into X × X and fix the first
  coordinate. These are the two moving arguments in `Moving.family`.

* Let D be the complement of the image under f of the complement of W.
  It is open since f is finite. It meets every fiber over X since points
  in a fiber of f cannot specialize to one another. Over the function
  field K of X, the open D is cut out by the nonvanishing of a single
  polynomial g. The key to `Denominators.cut_scheme` is that the elements
  whose powers clear all denominators up to integrality are closed under
  gcd. Here we use the polynomial ring over K and the affine open W_K.

* At any x, choose a principal open inside D over the local ring at x
  meeting its closed fiber. Its polynomial has a unit coefficient and
  is divisible by g over K. Normality and the valuation argument in
  `Content.ratios` give a coefficient of g by which we can divide all
  coefficients locally. The loci U where a specified coefficient works
  are open and carry the corresponding normalized polynomial p.

* Each U is quasi-affine. Over Spec Γ(U) the nonvanishing of p pulls
  back to an affine open in T × Spec Γ(U), faithfully flat over Spec Γ(U)
  since p has a coefficient equal to one. Its pullback to T × U lies in W
  by the generic calculation and the second moving argument. It is thus
  quasi-affine. Flat base change for global sections and descent of open
  immersions show that U → Spec Γ(U) is an open immersion.

* `Embedding.of_quasi_affine` refines this finite cover by affine opens.
  Clearing denominators of their algebra generators with a common power
  gives enough coordinates for a closed immersion into the required Proj.
-/

namespace OMA.WeilProjectivity

open CategoryTheory Limits AlgebraicGeometry
open OMA.S_mo_384850
open OMA.R_mo_384850_R1.Curves
open HomogeneousLocalization
noncomputable section

namespace Coordinates

section
open MvPolynomial
variable {k R L σ : Type} [Field k] [CommRing R] [Field L]

lemma eval_scaled (g : k →+* L) (v : σ → L) (c : L)
    {a : MvPolynomial σ k} {n : ℕ} (ha : a.IsHomogeneous n) :
    eval₂Hom g (fun j => v j * c) a = eval₂Hom g v a * c ^ n := by
  change eval₂ g _ _ = eval₂ g _ _ * _
  rw [eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he : ∑ i ∈ d.support, d i = n := by
    rw [← ha (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp [Finsupp.sum]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he, mul_assoc]

lemma eval_trans (g : k →+* R) (v : σ → R) (p : R →+* L) (a : MvPolynomial σ k) :
    p (eval₂Hom g v a) = eval₂Hom (p.comp g) (fun i => p (v i)) a := by
  change p (eval₂ _ _ _) = eval₂ _ _ _
  simp only [eval₂_eq, map_sum, map_prod, map_pow, map_mul, RingHom.comp_apply]

end

section
variable {A B : Type} [CommRing A] [CommRing B] {σ : Type}
  [SetLike σ A] [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G]
  {t u : A} {d e : ℕ}

lemma lift_frac (f : A →+* B) (c : B) (hc : f t * c = 1) (ht : t ∈ G d)
    (n : ℕ) (a : A) (ha : a ∈ G (n • d)) :
    ((Localization.awayLift f t (isUnit_iff_exists_inv.mpr ⟨c, hc⟩)).comp
      (algebraMap (Away G t) (Localization.Away t))) (Away.mk G ht n a ha) =
        f a * c ^ n := by
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  exact Localization.awayLift_mk f t a c hc n

lemma lift_zero (f : A →+* B) (h : IsUnit (f t)) (r : G 0) :
    ((Localization.awayLift f t h).comp (algebraMap (Away G t) (Localization.Away t)))
      (fromZeroRingHom G _ r) = f r.val := by
  change Localization.awayLift f t h (algebraMap A (Localization.Away t) r.val) = _
  exact IsLocalization.Away.lift_eq t h _

lemma lift_away_map (f : A →+* B) (ht : IsUnit (f t)) (hu : u ∈ G e)
    {x : A} (hx : x = t * u) (h : IsUnit (f x)) :
    (((Localization.awayLift f x h).comp (algebraMap (Away G x) (Localization.Away x))).comp
      (awayMap G hu hx)) =
    (Localization.awayLift f t ht).comp (algebraMap (Away G t) (Localization.Away t)) := by
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_awayMap]
  rw [← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
  ext b
  simp only [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq]

/-- A graded ring map sending two homogeneous denominators to units gives
the same morphism to Proj through either of the two standard charts. -/
lemma agree (f : A →+* B) (ht : t ∈ G d) (hd : 0 < d) (hu : u ∈ G e)
    (he : 0 < e) (h : IsUnit (f t)) (h' : IsUnit (f u)) :
    Spec.map (CommRingCat.ofHom ((Localization.awayLift f t h).comp
      (algebraMap (Away G t) (Localization.Away t)))) ≫ Proj.awayι G t ht hd =
    Spec.map (CommRingCat.ofHom ((Localization.awayLift f u h').comp
      (algebraMap (Away G u) (Localization.Away u)))) ≫ Proj.awayι G u hu he := by
  have htu : IsUnit (f (t * u)) := by rw [map_mul]; exact h.mul h'
  rw [← lift_away_map G f h hu rfl htu, ← lift_away_map G f h' ht (mul_comm t u) htu]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]
  congr 3
  exact add_comm d e

end

section
open MvPolynomial
variable {k R L : Type} [Field k] [CommRing R] [Field L] {N : ℕ}

lemma X_mem (k : Type) [Field k] {N : ℕ} (i : Fin (N+1)) :
    X i ∈ projectiveGrading k N 1 := isHomogeneous_X k i

lemma evaluate (g : k →+* R) (v : Fin (N+1) → R) (i : Fin (N+1))
    (hi : v i = 1) (hs : Function.Surjective (eval₂Hom g v)) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
    ∃ e : Away (projectiveGrading k N) (X i) →+* R,
      Function.Surjective e ∧
      (∀ a, e (fromZeroRingHom (projectiveGrading k N) _ (constantPolynomial k N a)) = g a) ∧
      (∀ j, e (Away.isLocalizationElem (X_mem k i) (X_mem k j)) = v j) ∧
      ∀ n a (ha : a ∈ projectiveGrading k N (n • (1 : ℕ))),
        e (Away.mk (projectiveGrading k N) (X_mem k i) n a ha) = eval₂Hom g v a := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  let G := projectiveGrading k N
  let f := eval₂Hom g v
  have h : f (X i) * 1 = 1 := by simp [f, hi]
  let e := (Localization.awayLift f (X i) (isUnit_iff_exists_inv.mpr ⟨1, h⟩)).comp
    (algebraMap (Away (projectiveGrading k N) (X i)) (Localization.Away (X i)))
  have he (n : ℕ) (a : MvPolynomial (Fin (N+1)) k) (ha : a ∈ G (n • (1 : ℕ))) :
      e (Away.mk (projectiveGrading k N) (X_mem k i) n a ha) = f a := by
    rw [show e _ = _ from lift_frac _ f 1 h (X_mem k i) n a ha, one_pow, mul_one]
  let r := (fromZeroRingHom (projectiveGrading k N) (Submonoid.powers (X i))).comp
    (constantPolynomial k N)
  let w := fun j => Away.isLocalizationElem (𝒜 := projectiveGrading k N)
    (X_mem k i) (X_mem k j)
  have hr (a) : e (r a) = g a := by
    change e (fromZeroRingHom (projectiveGrading k N) _ (constantPolynomial k N a)) = _
    rw [lift_zero]
    exact eval₂Hom_C _ _ _
  have hw (j) : e (w j) = v j := by
    dsimp only [w, Away.isLocalizationElem]
    rw [he, pow_one]
    exact eval₂Hom_X' _ _ _
  refine ⟨e, ?_, hr, hw, he⟩
  have hcomp : e.comp (eval₂Hom r w) = f := by
    ext a
    · simp only [RingHom.comp_apply, eval₂Hom_C, f, hr]
    · simp only [RingHom.comp_apply, eval₂Hom_X', f, hw]
  intro x
  obtain ⟨a, rfl⟩ := hs x
  exact ⟨eval₂Hom r w a, DFunLike.congr_fun hcomp a⟩

lemma generic_eval (g : k →+* R) (v : Fin (N+1) → R) (i : Fin (N+1))
    (p : R →+* L) (b : k →+* L) (w : Fin (N+1) → L)
    (hb : p.comp g = b) (hw : ∀ j, p (v j) = w j / w i) (hn : w i ≠ 0) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
    ∀ (e : Away (projectiveGrading k N) (X i) →+* R),
      (∀ n a (ha : a ∈ projectiveGrading k N (n • (1 : ℕ))),
        e (Away.mk (projectiveGrading k N) (X_mem k i) n a ha) = eval₂Hom g v a) →
      p.comp e =
        (Localization.awayLift (eval₂Hom b w) (X i) (by simp [hn])).comp
          (algebraMap (Away (projectiveGrading k N) (X i)) (Localization.Away (X i))) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  intro e he
  apply RingHom.ext
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (projectiveGrading k N)
    (X_mem k i) z
  have hh : a.IsHomogeneous n := by
    rw [smul_eq_mul, mul_one] at ha
    exact ha
  have hi : eval₂Hom b w (X i) * (w i)⁻¹ = 1 := by simp [hn]
  rw [lift_frac (projectiveGrading k N) (eval₂Hom b w) _ hi (X_mem k i) n a ha,
    RingHom.comp_apply, he, eval_trans, hb]
  simp_rw [hw, div_eq_mul_inv]
  exact eval_scaled _ _ _ hh

/-- Evaluate on the affine chart with distinguished coordinate equal to one.
Surjectivity on its coordinate ring gives a closed immersion into the chart.
The last equality records its value after passage to a field. -/
lemma local_map (g : k →+* R) (v : Fin (N+1) → R) (i : Fin (N+1))
    (hi : v i = 1) (hs : Function.Surjective (eval₂Hom g v))
    (p : R →+* L) (b : k →+* L) (w : Fin (N+1) → L)
    (hb : p.comp g = b) (hw : ∀ j, p (v j) = w j / w i) (hn : w i ≠ 0) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
    ∃ F : Spec (.of R) ⟶ projectiveSpace k N, IsPreimmersion F ∧
      F ≫ projectiveSpaceMap k N = Spec.map (CommRingCat.ofHom g) ∧
      (∀ j, F ⁻¹ᵁ Proj.basicOpen (projectiveGrading k N) (X j) =
        PrimeSpectrum.basicOpen (v j)) ∧
      Spec.map (CommRingCat.ofHom p) ≫ F =
        Spec.map (CommRingCat.ofHom ((Localization.awayLift (eval₂Hom b w) (X i)
          (by simp [hn])).comp (algebraMap (Away (projectiveGrading k N) (X i))
            (Localization.Away (X i))))) ≫
          Proj.awayι (projectiveGrading k N) (X i) (X_mem k i) zero_lt_one := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  unfold projectiveSpaceMap projectiveSpace
  obtain ⟨e, hes, hec, hex, he⟩ := evaluate g v i hi hs
  let E := CommRingCat.ofHom e
  let I := Proj.awayι (projectiveGrading k N) (X i) (X_mem k i) zero_lt_one
  have : IsClosedImmersion (Spec.map E) := IsClosedImmersion.spec_of_surjective _ hes
  refine ⟨Spec.map E ≫ I, inferInstanceAs (IsPreimmersion (Spec.map E ≫ I)), ?_, ?_, ?_⟩
  · dsimp only [I, E]
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact hec a
  · intro j
    dsimp only [I]
    rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (projectiveGrading k N)
      (X_mem k i) zero_lt_one (X_mem k j) zero_lt_one]
    change PrimeSpectrum.basicOpen (e (Away.isLocalizationElem
      (X_mem k i) (X_mem k j))) = _
    rw [hex]
  · rw [← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (p.comp e)) ≫ I = _
    rw [generic_eval g v i p b w hb hw hn e he]

end

end Coordinates

namespace Embedding

section

variable {B S X Y : Scheme.{0}} {ι : Type}

/-- Morphisms into a separated scheme agree on overlaps if they agree
after restriction along the same dominant morphism. -/
lemma on_overlap [IsReduced X] (s : Y ⟶ S) [IsSeparated s] (g : B ⟶ X)
    [IsDominant g] {U V : Scheme.{0}} (u : U ⟶ X) (v : V ⟶ X)
    [IsOpenImmersion u] [IsOpenImmersion v] (a : B ⟶ U) (b : B ⟶ V)
    (ha : a ≫ u = g) (hb : b ≫ v = g) (t : X ⟶ S)
    (p : U ⟶ Y) (q : V ⟶ Y) (hp : p ≫ s = u ≫ t) (hq : q ≫ s = v ≫ t)
    (h : a ≫ p = b ≫ q) : pullback.fst u v ≫ p = pullback.snd u v ≫ q := by
  let l := pullback.lift a b (ha.trans hb.symm)
  let w := pullback.fst u v ≫ u
  have : IsDominant (l ≫ w) := by
    rw [show l ≫ w = g by unfold l w; rw [← Category.assoc, pullback.lift_fst, ha]]
    infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion l w
  have := isReduced_of_isOpenImmersion w
  exact ext_of_isDominant_of_isSeparated s (by
    rw [Category.assoc, Category.assoc, hp, hq, pullback.condition_assoc]) l (by
      unfold l
      rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd, h])

/-- Glue compatible chart embeddings. The opens on the target need only
cover the image. Properness closes up the resulting immersion. -/
lemma assemble [IsReduced X] (s : Y ⟶ S) [IsSeparated s] (t : X ⟶ S) [IsProper t]
    (g : B ⟶ X) [IsDominant g] (V : ι → Scheme.{0})
    (u : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (u i)]
    (hc : ∀ x, ∃ i z, u i z = x)
    (a : ∀ i, B ⟶ V i) (ha : ∀ i, a i ≫ u i = g)
    (D : ι → Y.Opens) (f : ∀ i, V i ⟶ Y) (hf : ∀ i, IsPreimmersion (f i))
    (hs : ∀ i, f i ≫ s = u i ≫ t)
    (hd : ∀ i j x, f i x ∈ D j ↔ u i x ∈ Set.range (u j))
    (he : ∀ i j, a i ≫ f i = a j ≫ f j) :
    ∃ j : X ⟶ Y, IsClosedImmersion j ∧ j ≫ s = t := by
  let C : X.OpenCover := .mkOfCovers ι V u hc (fun i => inferInstanceAs (IsOpenImmersion (u i)))
  have h (i j : ι) : pullback.fst (u i) (u j) ≫ f i = pullback.snd _ _ ≫ f j :=
    on_overlap s g _ _ _ _ (ha i) (ha j) t _ _ (hs i) (hs j) (he i j)
  let j := C.glueMorphisms f h
  have hj (i : ι) : u i ≫ j = f i := C.ι_glueMorphisms f h i
  have hjs : j ≫ s = t := by
    apply C.hom_ext
    change ∀ i : ι, u i ≫ j ≫ s = u i ≫ t
    intro i
    rw [← Category.assoc, hj, hs]
  have hproper : IsProper (j ≫ s) := hjs.symm ▸ ‹IsProper t›
  have := IsProper.of_comp j s
  have hsurj : SurjectiveOnStalks j := by
    apply (IsZariskiLocalAtSource.iff_of_openCover C).mpr
    change ∀ i : ι, SurjectiveOnStalks (u i ≫ j)
    intro i
    rw [hj]
    exact (hf i).toSurjectiveOnStalks
  refine ⟨j, ⟨?_⟩, hjs⟩
  apply Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨j.continuous, ?_, j.isClosedMap⟩
  intro x y hxy
  obtain ⟨i, z, rfl⟩ := hc x
  obtain ⟨l, w, rfl⟩ := hc y
  have heq : f i z = f l w := by
    rw [← hj, ← hj]
    exact hxy
  have hw : u l w ∈ Set.range (u i) := (hd l i w).mp
    (heq ▸ (hd i i z).mpr (Set.mem_range_self _))
  obtain ⟨z', hz'⟩ := hw
  rw [← hz'] at hxy ⊢
  have hh : f i z = f i z' := by rw [← hj]; exact hxy
  have := hf i
  exact congrArg (u i) ((f i).isEmbedding.injective hh)

end
end Embedding

namespace Embedding

variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} {k : Type} [Field k]

lemma dominant_generic (X : Scheme.{0}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨fun x => closure_mono ?_ (specializes_iff_mem_closure.mp
    (genericPoint_specializes x))⟩
  exact Set.singleton_subset_iff.mpr ⟨_, X.fromSpecStalk_closedPoint⟩

lemma generic_chart {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    Spec.map (X.germToFunctionField U) ≫ hU.fromSpec = X.fromSpecStalk (genericPoint X) :=
  hU.fromSpecStalk_eq_fromSpecStalk _

lemma compatible_scalars (t : X ⟶ Spec (.of k)) {U : X.Opens}
    [Nonempty U] (hU : IsAffineOpen U) :
    (X.germToFunctionField U).hom.comp (Spec.preimage (hU.fromSpec ≫ t)).hom =
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ t)).hom := by
  suffices Spec.preimage (hU.fromSpec ≫ t) ≫ X.germToFunctionField U =
      Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ t) from
    congrArg CommRingCat.Hom.hom this
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, generic_chart]

open MvPolynomial hiding X in
/-- Build the projective embedding from rational homogeneous coordinates.
On each chart their ratios must generate the ring of regular functions. -/
lemma of_coordinates {N : ℕ} (t : X ⟶ Spec (.of k)) [IsProper t] (U : ι → X.Opens)
    [∀ i, Nonempty (U i)] (hU : ∀ i, IsAffineOpen (U i)) (hc : ∀ x : X, ∃ i, x ∈ U i)
    (d : ι → Fin (N+1)) (w : Fin (N+1) → X.functionField) (hn : ∀ i, w (d i) ≠ 0)
    (v : ∀ i, Fin (N+1) → Γ(X, U i))
    (hv : ∀ i j, X.germToFunctionField (U i) (v i j) = w j / w (d i))
    (ho : ∀ i j, X.basicOpen (v i (d j)) = U i ⊓ U j)
    (hs : ∀ i, Function.Surjective (eval₂Hom
      (Spec.preimage ((hU i).fromSpec ≫ t)).hom (v i))) :
    ProjectiveOver (Over.mk t) := by
  let b := (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ t)).hom
  let g := fun i => (Spec.preimage ((hU i).fromSpec ≫ t)).hom
  have hi (i) : v i (d i) = 1 := by
    apply X.germToFunctionField_injective (U i)
    rw [hv, div_self (hn i), map_one]
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  choose F hf hbase hD hgen using fun i => Coordinates.local_map (g i) (v i) (d i)
    (hi i) (hs i) (X.germToFunctionField (U i)).hom b w (compatible_scalars t (hU i))
    (hv i) (hn i)
  have hb (i) : F i ≫ projectiveSpaceMap k N = (hU i).fromSpec ≫ t :=
    (hbase i).trans (Spec.map_preimage _)
  have hagree (i j) :
      Spec.map (X.germToFunctionField (U i)) ≫ F i =
      Spec.map (X.germToFunctionField (U j)) ≫ F j := by
    refine (hgen i).trans (Eq.trans ?_ (hgen j).symm)
    exact Coordinates.agree (projectiveGrading k N) (eval₂Hom b w)
      (Coordinates.X_mem k (d i)) zero_lt_one (Coordinates.X_mem k (d j)) zero_lt_one
      (by simp [hn]) (by simp [hn])
  let D : ι → (projectiveSpace k N).Opens := fun i =>
    Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X (d i))
  have hd (i j) (x : Spec Γ(X, U i)) :
      F i x ∈ D j ↔ (hU i).fromSpec x ∈ Set.range (hU j).fromSpec := by
    change x ∈ F i ⁻¹ᵁ D j ↔ _
    rw [show F i ⁻¹ᵁ D j = _ from hD i (d j), ← (hU i).fromSpec_preimage_basicOpen,
      ho, (hU j).range_fromSpec]
    have hx : (hU i).fromSpec x ∈ U i :=
      (hU i).range_fromSpec.le (Set.mem_range_self _)
    exact and_iff_right hx
  have cov (x : X) : ∃ i z, (hU i).fromSpec z = x := by
    obtain ⟨i, hi⟩ := hc x
    exact ⟨i, (hU i).range_fromSpec.ge hi⟩
  have := dominant_generic X
  have := proper_proj (K := k) N
  exact ⟨N, assemble (projectiveSpaceMap k N) t (X.fromSpecStalk (genericPoint X))
    (fun i => Spec Γ(X, U i)) (fun i => (hU i).fromSpec) cov
    (fun i => Spec.map (X.germToFunctionField (U i))) (fun i => generic_chart (hU i))
    D F hf hb hd hagree⟩

end Embedding

namespace Embedding

variable {X : Scheme.{0}} [IsIntegral X] {U V : X.Opens} [Nonempty U] [Nonempty V]

lemma germ_res (h : U ≤ V) (f : Γ(X, V)) :
    X.germToFunctionField U (X.presheaf.map (homOfLE h).op f) =
      X.germToFunctionField V f :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ _

lemma germ_ne_zero {f : Γ(X, U)} {x : X} (hx : x ∈ X.basicOpen f) :
    X.germToFunctionField U f ≠ 0 := by
  intro e
  have h : f = 0 := X.germToFunctionField_injective U (e.trans (map_zero _).symm)
  rw [h, X.basicOpen_zero] at hx
  exact hx

variable [TopologicalSpace.NoetherianSpace X]

/-- Extending by a sufficiently large power, with one extra factor
to keep track of the exact nonvanishing open. -/
lemma extend_section (f : Γ(X, U)) (g : Γ(X, V)) (h : X.basicOpen f ≤ V)
    [Nonempty (X.basicOpen f)] :
    ∃ n : ℕ, ∀ m ≥ n, ∃ c : Γ(X, U),
      X.germToFunctionField U c =
        X.germToFunctionField U f ^ m * X.germToFunctionField V g ∧
      X.basicOpen c = X.basicOpen f ⊓ X.basicOpen g := by
  let a := X.presheaf.map (homOfLE (X.basicOpen_le f)).op
  let b := X.presheaf.map (homOfLE h).op
  have hq : IsQuasiSeparated (U : Set X) := by
    intro _ _ _ _ _ _ _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated
    X U (TopologicalSpace.NoetherianSpace.isCompact _) hq f (b g)
  change a y = (a f) ^ n * b g at hy
  have eg : X.germToFunctionField U y =
      X.germToFunctionField U f ^ n * X.germToFunctionField V g := by
    rw [← germ_res (X.basicOpen_le f) y, hy, map_mul, map_pow, germ_res, germ_res]
  have eb : X.basicOpen f ⊓ X.basicOpen y = X.basicOpen f ⊓ X.basicOpen g := by
    rw [← X.basicOpen_res y (homOfLE (X.basicOpen_le f)).op, hy, X.basicOpen_mul]
    have hf : IsUnit (a f) := X.toRingedSpace.isUnit_res_basicOpen f
    rw [X.basicOpen_of_isUnit (hf.pow n), X.basicOpen_res, ← inf_assoc, inf_idem]
  refine ⟨n+1, fun m hm => ⟨f ^ (m-n) * y, ?_, ?_⟩⟩
  · rw [map_mul, map_pow, eg, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : n ≤ m)]
  · rw [X.basicOpen_mul, X.basicOpen_pow f (by omega), eb]

variable {ι J : Type} [Finite ι] [Finite J]

lemma common_power (U : ι → X.Opens) [∀ i, Nonempty (U i)]
    (v : ∀ i, ι → Γ(X, U i))
    (ho : ∀ i j, X.basicOpen (v i j) = U i ⊓ U j)
    (d : J → ι) (b : ∀ j, Γ(X, U (d j))) :
    ∃ (m : ℕ) (c : ∀ i, J → Γ(X, U i)), ∀ i j,
      X.germToFunctionField (U i) (c i j) =
        X.germToFunctionField (U i) (v i (d j)) ^ m *
          X.germToFunctionField (U (d j)) (b j) ∧
      X.basicOpen (c i j) = U i ⊓ X.basicOpen (b j) := by
  have hn (i j : ι) : Nonempty (X.basicOpen (v i j)) := by
    rw [ho]
    have ht (a : ι) : genericPoint X ∈ U a := by
      obtain ⟨x⟩ : Nonempty (U a) := inferInstance
      exact (genericPoint_specializes x.val).mem_open (U a).2 x.property
    exact ⟨⟨genericPoint X, ht i, ht j⟩⟩
  choose n h using fun i j => extend_section (v i (d j)) (b j)
    (by rw [ho]; exact inf_le_right)
  obtain ⟨m, hm⟩ := (Set.finite_range (fun ij : ι × J => n ij.1 ij.2)).bddAbove
  choose c hc he using fun i j => h i j m (hm (Set.mem_range_self (i, j)))
  refine ⟨m, c, fun i j => ⟨hc i j, ?_⟩⟩
  rw [he, ho, inf_assoc, inf_eq_right.mpr (X.basicOpen_le _)]

end Embedding

namespace Embedding
open MvPolynomial hiding X
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
    {ι J : Type}

lemma generators {R : Type} [CommRing R] (g : k →+* R) (h : g.FiniteType) :
    ∃ s : Finset R, ∀ (I : Type) (v : I → R), ↑s ⊆ Set.range v →
      Function.Surjective (eval₂Hom g v) := by
  let := g.toAlgebra
  obtain ⟨s, hs⟩ : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp h
  refine ⟨s, ?_⟩
  intro I v hv x
  have had : Algebra.adjoin k (Set.range v) = ⊤ := by
    apply top_unique
    rw [← hs]
    exact Algebra.adjoin_mono hv
  rw [Algebra.adjoin_range_eq_range_aeval] at had
  exact show x ∈ (MvPolynomial.aeval v).range from had.symm ▸ Algebra.mem_top

omit [IsIntegral X] in
lemma gen_chart (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    {U : X.Opens} (hu : IsAffineOpen U) :
    ∃ s : Finset Γ(X, U), ∀ (I : Type) (v : I → Γ(X, U)), ↑s ⊆ Set.range v →
      Function.Surjective (eval₂Hom (Spec.preimage (hu.fromSpec ≫ t)).hom v) := by
  apply generators
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  rw [Spec.map_preimage]
  infer_instance

lemma reindex (J : Type) [Finite J] [Nonempty J] :
    ∃ N : ℕ, Nonempty (Fin (N+1) ≃ J) := by
  let := Fintype.ofFinite J
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := J))
  exact ⟨N, ⟨(Fintype.equivFinOfCardEq hN).symm⟩⟩

end Embedding

namespace Embedding
open MvPolynomial hiding X
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] {ι : Type} [Finite ι]
  [TopologicalSpace.NoetherianSpace X]

/-- A finite cover by affine nonvanishing opens of a single system of ratios
suffices. Clear all denominators of the affine generators simultaneously. -/
lemma of_affine (t : X ⟶ Spec (.of k)) [IsProper t] (U : ι → X.Opens)
    [∀ i, Nonempty (U i)] (hU : ∀ i, IsAffineOpen (U i)) (hc : ∀ x : X, ∃ i, x ∈ U i)
    (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0)
    (v : ∀ i, ι → Γ(X, U i))
    (hv : ∀ i j, X.germToFunctionField (U i) (v i j) = r j / r i)
    (ho : ∀ i j, X.basicOpen (v i j) = U i ⊓ U j) :
    ProjectiveOver (Over.mk t) := by
  choose s hs using fun i => gen_chart t (hU i)
  let J := Σ i, Option ↥(s i)
  let d : J → ι := Sigma.fst
  let b : ∀ j : J, Γ(X, U (d j)) := fun j => (j.2.map Subtype.val).getD 1
  let z : ι → J := fun i => ⟨i, none⟩
  obtain ⟨i₀, _⟩ := hc (genericPoint X)
  have : Nonempty J := ⟨z i₀⟩
  obtain ⟨N, ⟨e⟩⟩ := reindex J
  obtain ⟨m, c, hc'⟩ := common_power U v ho d b
  let w : J → X.functionField :=
    fun j => r (d j) ^ m * X.germToFunctionField (U (d j)) (b j)
  have hz (i) : w (z i) = r i ^ m := by
    change r i ^ m * X.germToFunctionField (U i) 1 = _
    rw [map_one, mul_one]
  refine of_coordinates t U hU hc (fun i => e.symm (z i)) (w ∘ e) ?_
    (fun i => c i ∘ e) ?_ ?_ ?_
  · intro i
    rw [Function.comp_apply, Equiv.apply_symm_apply, hz]
    exact pow_ne_zero _ (hn i)
  · intro i j
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hz, (hc' i (e j)).1,
      hv, div_pow]
    dsimp only [w]
    ring
  · intro i j
    rw [Function.comp_apply, Equiv.apply_symm_apply, (hc' i (z j)).2]
    change U i ⊓ X.basicOpen (1 : Γ(X, U j)) = _
    rw [X.basicOpen_one]
  · intro i
    apply hs
    intro a ha
    let j : J := ⟨i, some ⟨a, ha⟩⟩
    refine ⟨e.symm j, ?_⟩
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    apply X.germToFunctionField_injective (U i)
    rw [(hc' i j).1, hv]
    change (r i / r i) ^ m * X.germToFunctionField (U i) a = _
    rw [div_self (hn i), one_pow, one_mul]

end Embedding

namespace Embedding

variable {X : Scheme.{0}} {U : X.Opens}

lemma affine_piece [U.toScheme.IsQuasiAffine] (x : X) (hx : x ∈ U) :
    ∃ f : Γ(X, U), IsAffineOpen (X.basicOpen f) ∧ x ∈ X.basicOpen f := by
  let y : U := ⟨x, hx⟩
  obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hyr, -⟩ :=
    (Scheme.IsQuasiAffine.isBasis_basicOpen U.toScheme).exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
  refine ⟨X.presheaf.map (eqToHom U.ι_image_top.symm).op r, ?_⟩
  rw [← U.ι_image_basicOpen', U.ι.isAffineOpen_iff_of_isOpenImmersion]
  exact ⟨hr, y, hyr, rfl⟩

variable [IsIntegral X]

lemma divide [Nonempty U] (b c : Γ(X, U)) [Nonempty (X.basicOpen b)] :
    ∃ d : Γ(X, X.basicOpen b), X.germToFunctionField (X.basicOpen b) d =
        X.germToFunctionField U c / X.germToFunctionField U b ∧
      X.basicOpen d = X.basicOpen b ⊓ X.basicOpen c := by
  let V := X.basicOpen b
  let a := X.presheaf.map (homOfLE (X.basicOpen_le b)).op
  have h : IsUnit (a b) := X.toRingedSpace.isUnit_res_basicOpen b
  let d := a c * ↑h.unit⁻¹
  have hmul : d * a b = a c := by
    change a c * ↑h.unit⁻¹ * ↑h.unit = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨x⟩ : Nonempty V := inferInstance
    apply (eq_div_iff (germ_ne_zero x.2)).mpr
    rw [← germ_res (X.basicOpen_le b) b, ← map_mul, hmul, germ_res]
  · dsimp only [d]
    rw [X.basicOpen_mul, X.basicOpen_of_isUnit (Units.isUnit _), X.basicOpen_res]
    exact inf_eq_left.mpr inf_le_left

end Embedding

namespace Embedding
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] {ι : Type} [Finite ι]
  [TopologicalSpace.NoetherianSpace X]

/-- On each quasi-affine chart, principal affine opens form a basis.
Use finitely many of them and absorb their defining functions into the
coordinates after raising all the old coordinates to a common power. -/
lemma of_quasi_affine (t : X ⟶ Spec (.of k)) [IsProper t] (U : ι → X.Opens)
    [∀ i, Nonempty (U i)] (hU : ∀ i, (U i).toScheme.IsQuasiAffine)
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0)
    (v : ∀ i, ι → Γ(X, U i))
    (hv : ∀ i j, X.germToFunctionField (U i) (v i j) = r j / r i)
    (ho : ∀ i j, X.basicOpen (v i j) = U i ⊓ U j) :
    ProjectiveOver (Over.mk t) := by
  choose i hi using hc
  choose a ha hx using fun x => affine_piece x (hi x)
  let W := fun x => X.basicOpen (a x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let d : ↥s → ι := fun x => i x.val
  let b : ∀ x : ↥s, Γ(X, U (d x)) := fun x => a x.val
  let V : ↥s → X.Opens := fun x => X.basicOpen (b x)
  have hV (x) : Nonempty (V x) := ⟨⟨x.val, hx x.val⟩⟩
  have cov (x : X) : ∃ j, x ∈ V j := by
    obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hyx⟩
  obtain ⟨m, c, hc'⟩ := common_power U v ho d b
  let w (j : ↥s) := r (d j) ^ m * X.germToFunctionField (U (d j)) (b j)
  have hw (j : ↥s) : w j ≠ 0 := mul_ne_zero (pow_ne_zero _ (hn _)) (germ_ne_zero (hx j.val))
  choose z hz hz' using fun (i j : ↥s) => divide (b i) (c (d i) j)
  refine of_affine t V (fun j => ha j.val) cov w hw z ?_ ?_
  · intro l j
    rw [hz, (hc' (d l) j).1, hv, div_pow]
    dsimp only [w]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro l j
    rw [hz', (hc' (d l) j).2, ← inf_assoc, inf_eq_left.mpr (X.basicOpen_le _)]
end Embedding

namespace Normality

open scoped nonZeroDivisors TensorProduct

lemma generic_fraction (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] [Algebra.QuasiFinite R S] :
    IsFractionRing S (S ⊗[R] FractionRing R) := by
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hle : M ≤ S⁰ := map_le_nonZeroDivisors_of_injective _
    (FaithfulSMul.algebraMap_injective R S) le_rfl
  refine IsLocalization.of_le_of_exists_dvd M _ hle fun x hx => ?_
  by_contra hn
  have hd : Disjoint (Ideal.span {x} : Set S) M := by
    refine Set.disjoint_left.mpr fun y hy hy' => hn ⟨y, hy', Ideal.mem_span_singleton.mp hy⟩
  obtain ⟨p, hp, hxp, hdp⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  have he : p.under R = ⊥ := by
    refine eq_bot_iff.mpr fun a ha => ?_
    by_contra he
    have ha' : a ∈ R⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr he
    exact Set.disjoint_left.mp hdp ha ⟨a, ha', rfl⟩
  have h0 : p = ⊥ := (Algebra.QuasiFinite.eq_of_le_of_under_eq (⊥ : Ideal S) p bot_le
    ((Ideal.under_bot R S).trans he.symm)).symm
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hx) (h0.le (hxp (Ideal.mem_span_singleton_self _)))

/-- For an étale extension of domains the generic fiber is the fraction field
of the larger domain. Integral closure commutes with this smooth base change. -/
lemma normal_etale (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [IsIntegrallyClosed R] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  have : FaithfulSMul R S := inferInstance
  have := generic_fraction R S
  apply (isIntegrallyClosed_iff (S ⊗[R] FractionRing R)).mpr
  intro x hx
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := S) (B := FractionRing R)).2 ⟨x, hx⟩
  suffices ∀ z : S ⊗[R] integralClosure R (FractionRing R),
      ∃ y : S, algebraMap S (S ⊗[R] FractionRing R) y =
        (TensorProduct.toIntegralClosure R S (FractionRing R) z).val by
    obtain ⟨y, hy⟩ := this z
    exact ⟨y, hy.trans (congrArg Subtype.val hz)⟩
  intro t
  induction t with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u+v, by rw [map_add, hu, hv, map_add]; rfl⟩
  | tmul a b =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp b.property
    refine ⟨r • a, ?_⟩
    change (r • a) ⊗ₜ[R] (1 : FractionRing R) = _
    rw [TensorProduct.smul_tmul]
    simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Subalgebra.val_apply,
      Algebra.smul_def, mul_one, hr]

lemma normal_smooth (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.Smooth k R] : IsIntegrallyClosed R := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  obtain ⟨f, hf, n, a, _, he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let S := Localization.Away f
  let T := Localization.AtPrime p
  have hl : Submonoid.powers f ≤ p.primeCompl := (Submonoid.powers_le.mpr hf)
  have hle := hl.trans p.primeCompl_le_nonZeroDivisors
  have : IsDomain S := Localization.Away.isDomain (fun h => hf (h.symm ▸ p.zero_mem))
  have : IsIntegrallyClosed S := normal_etale (MvPolynomial (Fin n) k) S
  let := IsLocalization.localizationAlgebraOfSubmonoidLe S T _ _ hl
  have := IsLocalization.localization_isScalarTower_of_submonoid_le S T _ _ hl
  have := IsLocalization.isLocalization_of_submonoid_le S T _ _ hl
  exact isIntegrallyClosed_of_isLocalization T _
    (map_le_nonZeroDivisors_of_injective _ (IsLocalization.injective S hle)
      p.primeCompl_le_nonZeroDivisors)

lemma normal_stalk {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of k)) [Smooth t] (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let u := (Scheme.ΓSpecIso (.of k)).inv
  let g := (t.appLE ⊤ U (by simp)).hom.comp u.hom
  let := g.toAlgebra
  have hu : u.hom.Smooth := RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso u)
  have hg : g.Smooth := hu.comp (t.smooth_appLE (isAffineOpen_top _) hU _)
  have : Algebra.Smooth k Γ(X, U) := hg
  have := normal_smooth k Γ(X, U)
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact isIntegrallyClosed_of_isLocalization (X.presheaf.stalk (⟨x, hx⟩ : U).val) _
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl_le_nonZeroDivisors

end Normality

namespace Content

open MvPolynomial

variable {K σ R : Type} [Field K] [CommRing R]

lemma primitive (A : ValuationSubring K) (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ (c : K) (q : MvPolynomial σ A), p = C c * MvPolynomial.map A.subtype q ∧
      ∃ i, coeff i q = 1 := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image p.support
    (fun i => A.valuation (coeff i p)) (support_nonempty.mpr hp)
  let c := coeff i p
  have hc : c ≠ 0 := mem_support_iff.mp hi
  have h : C c⁻¹ * p ∈ Set.range (MvPolynomial.map A.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    rw [coeff_C_mul]
    have hle : A.valuation (coeff d p) ≤ A.valuation c := by
      by_cases hd : d ∈ p.support
      · exact hmax d hd
      rw [notMem_support_iff.mp hd, map_zero]
      exact zero_le
    obtain ⟨b, hb⟩ := (A.valuation_le_iff _ _).mp hle
    exact ⟨b, by rw [← hb, mul_comm, mul_assoc, mul_inv_cancel₀ hc, mul_one]; rfl⟩
  obtain ⟨q, hq⟩ := h
  refine ⟨c, q, ?_, i, ?_⟩
  · rw [hq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  · apply Subtype.ext
    change A.subtype (coeff i q) = (1 : K)
    rw [← coeff_map, hq, coeff_C_mul]
    exact inv_mul_cancel₀ hc

lemma primitive_mul [IsLocalRing R] (p q : MvPolynomial σ R)
    (hp : ∃ i, coeff i p = 1) (hq : ∃ i, coeff i q = 1) :
    ∃ i, IsUnit (coeff i (p*q)) := by
  let f := IsLocalRing.residue R
  have aux (r : MvPolynomial σ R) (hr : ∃ i, coeff i r = 1) : MvPolynomial.map f r ≠ 0 := by
    obtain ⟨i, hi⟩ := hr
    intro e
    have h := congrArg (coeff i) e
    rw [coeff_map, hi, map_one, coeff_zero] at h
    exact one_ne_zero h
  have hn : MvPolynomial.map f (p*q) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (aux _ hp) (aux _ hq)
  obtain ⟨i, hi⟩ := support_nonempty.mpr hn
  rw [mem_support_iff, coeff_map] at hi
  exact ⟨i, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi⟩

lemma val_mul (A : ValuationSubring K) (p q : MvPolynomial σ K)
    (h : ∀ i, coeff i (p*q) ∈ A) (i j : σ →₀ ℕ) :
    coeff i p * coeff j q ∈ A := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨a, u, rfl, hu⟩ := primitive A p hp
  obtain ⟨b, v, rfl, hv⟩ := primitive A q hq
  obtain ⟨l, hl⟩ := primitive_mul u v hu hv
  specialize h l
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul, coeff_C_mul, coeff_map] at h
  have hm : a*b ∈ A := by
    have ht := A.mul_mem _ _ h ((↑hl.unit⁻¹ : A).property)
    rw [mul_assoc] at ht
    have he : A.subtype (coeff l (u*v)) * (↑hl.unit⁻¹ : A).val = 1 :=
      congrArg Subtype.val hl.unit.mul_inv
    rwa [he, mul_one] at ht
  rw [coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, mul_mul_mul_comm]
  exact A.mul_mem _ _ hm (A.mul_mem _ _ (coeff i u).property (coeff j v).property)

/-- If the product has integral coefficients, each product of two
coefficients, one from each factor, is integral. Test this in every
valuation overring by scaling both polynomials to be primitive. -/
lemma integral_mul [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (p q : MvPolynomial σ K)
    (h : ∀ i, coeff i (p*q) ∈ (algebraMap R K).range) (i j : σ →₀ ℕ) :
    coeff i p * coeff j q ∈ (algebraMap R K).range := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  change _ ∈ (integralClosure R K).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure R K).toSubring),
    Subring.mem_iInf]
  intro A
  apply val_mul A.val p q _ i j
  intro l
  obtain ⟨a, ha⟩ := h l
  rw [← ha]
  exact A.property ((integralClosure R K).algebraMap_mem a)

end Content

namespace Content
open MvPolynomial
variable {K σ R : Type} [Field K] [CommRing R]

/-- A factor over the fraction field of a polynomial having a unit
coefficient has a local normalization by one of its own coefficients. -/
lemma ratios [IsLocalRing R] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (p : MvPolynomial σ K) (r : MvPolynomial σ R)
    (h : p ∣ MvPolynomial.map (algebraMap R K) r) (hu : ∃ l, IsUnit (coeff l r)) :
    ∃ i ∈ p.support, ∀ j, coeff j p / coeff i p ∈ (algebraMap R K).range := by
  classical
  obtain ⟨q, hq⟩ := h
  have hr (i) : coeff i (p*q) ∈ (algebraMap R K).range := by
    rw [← hq, coeff_map]
    exact ⟨_, rfl⟩
  have ht (i j) : ∃ x : R, algebraMap R K x = coeff i p * coeff j q :=
    integral_mul p q hr i j
  choose a ha using ht
  obtain ⟨l, hl⟩ := hu
  have he : coeff l r = ∑ d ∈ Finset.HasAntidiagonal.antidiagonal l, a d.1 d.2 := by
    apply IsFractionRing.injective R K
    rw [← coeff_map, hq, coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun d _ => (ha d.1 d.2).symm
  rw [he] at hl
  obtain ⟨⟨i, j⟩, _, hij⟩ := IsLocalRing.exists_of_isUnit_sum hl
  have hne := (hij.map (algebraMap R K)).ne_zero
  rw [ha] at hne
  refine ⟨i, mem_support_iff.mpr (left_ne_zero_of_mul hne), fun d =>
    ⟨a d j * ↑hij.unit⁻¹, ?_⟩⟩
  have hinv : algebraMap R K (↑hij.unit⁻¹ : R) = (coeff i p * coeff j q)⁻¹ := by
    rw [← ha]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    exact (congrArg (algebraMap R K) hij.unit.inv_mul).trans (map_one _)
  rw [map_mul, ha, hinv, ← div_eq_mul_inv, mul_div_mul_right _ _ (right_ne_zero_of_mul hne)]

end Content

namespace Denominators

open Polynomial

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]

lemma unscale {p : R[X]} (hp : p.Monic) {a : R} (ha : a ≠ 0)
    (h : ∀ i, a ^ (p.natDegree-i) ∣ p.coeff i) :
    ∃ q : R[X], q.Monic ∧ q.scaleRoots a = p := by
  choose b hb using h
  have hzero (i) (hi : b i ≠ 0) : i ∈ p.support :=
    mem_support_iff.mpr (by rw [hb]; exact mul_ne_zero (pow_ne_zero _ ha) hi)
  let q : R[X] := Polynomial.ofFinsupp (.ofCoeff <| Finsupp.onFinset p.support b hzero)
  have hc (i) : q.coeff i = b i := rfl
  have hd : q.coeff p.natDegree = 1 := by
    rw [hc]
    simpa [hp.coeff_natDegree] using (hb p.natDegree).symm
  have he : q.natDegree = p.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (hd.trans_ne one_ne_zero)
    intro i hi
    rw [hc]
    exact of_not_not fun hn => hi.not_ge (le_natDegree_of_mem_supp _ (hzero i hn))
  refine ⟨q, by rw [Monic, leadingCoeff, he, hd], ?_⟩
  ext i
  rw [coeff_scaleRoots, he, hc, mul_comm, hb]

variable [Algebra R S] [IsDomain S] [Module.IsTorsionFree R S] [GCDMonoid R]

/-- Compare the two minimal polynomials after scaling their roots to the
same element. Relative primality lets us divide out the scale coefficient
by coefficient while preserving monicity. -/
lemma cancel_coprime {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsRelPrime a b)
    {z : S} (ha' : _root_.IsIntegral R (a • z)) (hb' : _root_.IsIntegral R (b • z)) :
    _root_.IsIntegral R z := by
  let p := minpoly R (a • z)
  let q := minpoly R (b • z)
  have he : p.scaleRoots b = q.scaleRoots a := by
    rw [← IsIntegrallyClosed.minpoly_smul hb ha', ← IsIntegrallyClosed.minpoly_smul ha hb',
      smul_comm b a z]
  have hd : p.natDegree = q.natDegree :=
    (natDegree_scaleRoots p b).symm.trans
      ((congrArg natDegree he).trans (natDegree_scaleRoots q a))
  have hv (i : ℕ) : a ^ (p.natDegree-i) ∣ p.coeff i := by
    apply (h.pow (n := p.natDegree-i)).dvd_of_dvd_mul_right
    have hi := congrArg (fun t : R[X] => t.coeff i) he
    rw [coeff_scaleRoots, coeff_scaleRoots, ← hd] at hi
    rw [hi]
    exact dvd_mul_left _ _
  obtain ⟨r, hr, hrp⟩ := unscale (minpoly.monic ha') ha hv
  refine ⟨r, hr, ?_⟩
  have h0 : aeval (a • z) (r.scaleRoots a) = 0 := by rw [hrp]; exact minpoly.aeval _ _
  rw [Algebra.smul_def, aeval_def, scaleRoots_eval₂_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _
    ((FaithfulSMul.algebraMap_eq_zero_iff R S).not.mpr ha))

lemma gcd_power {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    {z : S} {m n : ℕ} (ha' : _root_.IsIntegral R (a^m • z))
    (hb' : _root_.IsIntegral R (b^n • z)) :
    _root_.IsIntegral R (gcd a b ^ (m+n) • z) := by
  obtain ⟨u, v, hu, hv, h⟩ := extract_gcd a b
  have un : u ≠ 0 := fun e => ha (by rw [hu, e, mul_zero])
  have vn : v ≠ 0 := fun e => hb (by rw [hv, e, mul_zero])
  refine cancel_coprime (pow_ne_zero m un) (pow_ne_zero n vn)
    (gcd_isUnit_iff_isRelPrime.mp h).pow ?_ ?_
  · rw [← mul_smul, pow_add, mul_comm, mul_right_comm, ← mul_pow, ← hu, mul_comm, mul_smul]
    exact ha'.smul _
  · rw [← mul_smul, pow_add, mul_comm, mul_assoc, ← mul_pow, ← hv, mul_smul]
    exact hb'.smul _

end Denominators

namespace Denominators

lemma lift_prime {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (p : Ideal R) [p.IsPrime]
    (a : R) (ha : a ∉ p)
    (h : ∀ y : S, ∃ n : ℕ, ∃ z : R, f z = f a ^ n * y) :
    ∃ q : Ideal S, q.IsPrime ∧ q.comap f = p := by
  apply (Ideal.comap_map_eq_self_iff_of_isPrime p).mp
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  have aux (y : S) (hy : y ∈ p.map f) : ∃ n : ℕ, ∃ z ∈ p, f z = f a ^ n * y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨0, z, hz, by simp⟩
    | zero => exact ⟨0, 0, p.zero_mem, by simp⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨m, u, hu, eu⟩ := h₁
      obtain ⟨n, v, hv, ev⟩ := h₂
      refine ⟨m+n, a^n*u + a^m*v, p.add_mem (p.mul_mem_left _ hu) (p.mul_mem_left _ hv), ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, eu, ev, pow_add]
      ring
    | smul c y _ hy =>
      obtain ⟨m, u, hu⟩ := h c
      obtain ⟨n, v, hv, ev⟩ := hy
      refine ⟨m+n, u*v, p.mul_mem_left _ hv, ?_⟩
      rw [map_mul, hu, ev, pow_add, smul_eq_mul]
      ring
  obtain ⟨n, z, hz, he⟩ := aux (f x) hx
  rw [show z = a^n * x from hf (by rw [map_mul, map_pow, he])] at hz
  exact (‹p.IsPrime›.mem_or_mem hz).resolve_left fun h' => ha (‹p.IsPrime›.mem_of_pow_mem _ h')

end Denominators

namespace Denominators

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Lift a prime avoiding a through the integral closure and then through
an extension in which every denominator is a power of a. -/
lemma over_prime [Algebra B C] [FaithfulSMul B C] (a : B) (p : PrimeSpectrum B)
    (ha : a ∉ p.asIdeal) (h : ∀ y : C, ∃ n : ℕ, _root_.IsIntegral B (a^n • y)) :
    p ∈ Set.range (PrimeSpectrum.comap (algebraMap B C)) := by
  let D := integralClosure B C
  obtain ⟨P, _, hP, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal D)
    (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
        (show Function.Injective (algebraMap B D) from
          fun _ _ h => (FaithfulSMul.algebraMap_injective B C) (congrArg Subtype.val h))]
      exact bot_le)
  have hP' : algebraMap B D a ∉ P := fun hh => ha (he.le hh)
  let i : D →+* C := D.val.toRingHom
  have hi (y : C) : ∃ n : ℕ, ∃ z : D, i z = i (algebraMap B D a) ^ n * y := by
    obtain ⟨n, hn⟩ := h y
    refine ⟨n, ⟨a^n • y, hn⟩, ?_⟩
    change a^n • y = algebraMap B C a ^ n * y
    rw [Algebra.smul_def, map_pow]
  obtain ⟨q, hq, eq⟩ := lift_prime i Subtype.val_injective P _ hP' hi
  refine ⟨⟨q, hq⟩, PrimeSpectrum.ext ?_⟩
  change (q.comap i).comap (algebraMap B D) = _
  rw [eq, he]

/-- Choose a minimal nonzero denominator under strict divisibility.
Closure under taking gcd makes it divide every denominator. -/
lemma least [IsDomain A] [IsDomain C] [GCDMonoid A] [WfDvdMonoid A]
    [Algebra A C] [Module.IsTorsionFree A C]
    (h : ∃ a : A, a ≠ 0 ∧ ∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (a^m • z)) :
    ∃ g : A, g ≠ 0 ∧ (∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (g^m • z)) ∧
      ∀ a : A, (∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (a^m • z)) → g ∣ a := by
  let T : Set A := {a | a ≠ 0 ∧ ∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (a^m • z)}
  obtain ⟨g, ⟨hg, hg'⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min T h
  refine ⟨g, hg, hg', fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0]; exact dvd_zero _
  have hm : gcd g a ∈ T := by
    refine ⟨fun e => hg ((gcd_eq_zero_iff _ _).mp e).1, fun z => ?_⟩
    obtain ⟨m, hz⟩ := hg' z
    obtain ⟨n, hz'⟩ := ha z
    exact ⟨m+n, gcd_power hg ha0 hz hz'⟩
  have hgd : g ∣ gcd g a := by
    by_contra h'
    exact hmin _ hm (dvdNotUnit_of_dvd_of_not_dvd (gcd_dvd_left _ _) h')
  exact hgd.trans (gcd_dvd_right _ _)

end Denominators

namespace Denominators
open PrimeSpectrum

/-- On a principal open contained in W, clear denominators of sections
of W using powers of its defining element. -/
lemma affine_ring (B : CommRingCat.{0}) [IsDomain B] (W : (Spec B).Opens)
    [Nonempty W] (hW : IsAffineOpen W) :
    ∃ u : B →+* Γ(Spec B, W), Function.Injective u ∧
      Set.range (PrimeSpectrum.comap u) = W.carrier ∧
      ∀ b : B, b ≠ 0 → PrimeSpectrum.basicOpen b ≤ W →
        ∀ y : Γ(Spec B, W), ∃ (n : ℕ) (z : B), u z = u b ^ n * y := by
  let Y := Spec B
  let u := (Scheme.ΓSpecIso B).inv ≫ Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
  have : IsIntegral Y := (affine_isIntegral_iff B).mpr inferInstance
  refine ⟨u.hom, ?_, ?_, ?_⟩
  · exact (map_injective_of_isIntegral Y (homOfLE (le_top : W ≤ ⊤))).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).1
  · change Set.range (Spec.map u) = _
    have he : Spec.map u = hW.fromSpec := by
      rw [Spec.map_comp, ← hW.fromSpec_toSpecΓ, ← Scheme.isoSpec_Spec_inv, Category.assoc]
      simp
    rw [he, hW.range_fromSpec]
    rfl
  intro b hb h y
  let d := (Scheme.ΓSpecIso B).inv b
  have hd : Y.basicOpen d = PrimeSpectrum.basicOpen b := basicOpen_eq_of_affine b
  have hle : Y.basicOpen d ≤ W := hd.le.trans h
  have : Nonempty (Y.basicOpen d) := by
    rw [hd]
    exact ⟨⟨(⊥ : PrimeSpectrum B), hb⟩⟩
  obtain ⟨n, z, hz⟩ := exists_eq_pow_mul_of_isAffineOpen Y ⊤ (isAffineOpen_top _) d
    (Y.presheaf.map (homOfLE hle).op y)
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).2 z
  refine ⟨n, w, ?_⟩
  apply map_injective_of_isIntegral Y (homOfLE hle)
  change Y.presheaf.map _ (Y.presheaf.map _ ((Scheme.ΓSpecIso B).inv w)) =
    Y.presheaf.map _ ((Y.presheaf.map _ d)^n * y)
  rw [hw, map_mul, map_pow]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  exact hz

/-- A principal open of the base whose preimage lies in W gives a
denominator for every section on W. Conversely, lifting primes shows
that such a denominator cuts out an open whose preimage lies in W. -/
lemma cut {A : Type} [CommRing A] [IsDomain A] [GCDMonoid A] [WfDvdMonoid A]
    (B : CommRingCat.{0}) [IsDomain B]
    (f : A →+* B) (hf : f.Finite) (hi : Function.Injective f)
    (W : (Spec B).Opens) [Nonempty W] (hW : IsAffineOpen W)
    (h : ∃ a : A, a ≠ 0 ∧ PrimeSpectrum.basicOpen (f a) ≤ W) :
    ∃ g : A, g ≠ 0 ∧ PrimeSpectrum.basicOpen (f g) ≤ W ∧
      ∀ a : A, PrimeSpectrum.basicOpen (f a) ≤ W → g ∣ a := by
  obtain ⟨u, hu, he, hc⟩ := affine_ring B W hW
  let C := Γ(Spec B, W)
  let := f.toAlgebra
  let := u.toAlgebra
  let := (u.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegral (Spec B) := (affine_isIntegral_iff B).mpr inferInstance
  have : IsDomain C := inferInstanceAs (IsDomain Γ(Spec B, W))
  have : Module.IsTorsionFree A C := Module.isTorsionFree_iff_algebraMap_injective.mpr (hu.comp hi)
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective _ _).mpr hu
  have ha (a : A) (hna : a ≠ 0) (hle : PrimeSpectrum.basicOpen (f a) ≤ W)
      (z : C) : ∃ m : ℕ, _root_.IsIntegral A (a^m • z) := by
    obtain ⟨m, b, hb⟩ := hc _ (fun e => hna (hi (e.trans (map_zero f).symm))) hle z
    refine ⟨m, ?_⟩
    rw [Algebra.smul_def, map_pow]
    change _root_.IsIntegral A (u (f a) ^ m * z)
    rw [← hb]
    have hbi : _root_.IsIntegral A b := hf.to_isIntegral b
    exact hbi.map (IsScalarTower.toAlgHom A B C)
  obtain ⟨a, hn, hw⟩ := h
  obtain ⟨g, hg, hgc, hgd⟩ := least ⟨a, hn, ha a hn hw⟩
  refine ⟨g, hg, ?_, ?_⟩
  · intro p hp
    apply he.le
    apply over_prime (C := C) (f g) p hp
    intro z
    obtain ⟨m, hm⟩ := hgc z
    refine ⟨m, ?_⟩
    rw [← map_pow]
    exact hm.tower_top
  · intro r hr
    by_cases h0 : r = 0
    · rw [h0]; exact dvd_zero _
    exact hgd _ (ha _ h0 hr)

end Denominators

namespace Denominators

lemma basic_piece {R : Type} [CommRing R] (U : (Spec (.of R)).Opens)
    {x : Spec (.of R)} (hx : x ∈ U) :
    ∃ a : R, x ∈ PrimeSpectrum.basicOpen a ∧ PrimeSpectrum.basicOpen a ≤ U := by
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, h⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  exact ⟨a, ha, h⟩

/-- Let V be the largest open whose inverse image lies in W. For this finite
surjection onto a factorial affine scheme we find g with D(g) ⊆ V such
that g divides every a with D(a) ⊆ V. In particular V = D(g). -/
lemma cut_scheme {A : Type} [CommRing A] [IsDomain A] [GCDMonoid A] [WfDvdMonoid A]
    {Y : Scheme.{0}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [IsFinite p] [Surjective p]
    (W : Y.Opens) (hW : IsAffineOpen W) (V : (Spec (.of A)).Opens) [Nonempty V]
    (h : ∀ a : A, PrimeSpectrum.basicOpen a ≤ V ↔ p ⁻¹ᵁ PrimeSpectrum.basicOpen a ≤ W) :
    ∃ g : A, g ≠ 0 ∧ PrimeSpectrum.basicOpen g ≤ V ∧
      ∀ a : A, PrimeSpectrum.basicOpen a ≤ V → g ∣ a := by
  have : IsAffine Y := isAffine_of_isAffineHom p
  let B := Γ(Y, ⊤)
  let e := Y.isoSpec.inv
  let f := Spec.preimage (e ≫ p)
  have he : Spec.map f = e ≫ p := Spec.map_preimage _
  have hf : f.hom.Finite := (IsFinite.SpecMap_iff _).mp (he.symm ▸
    (inferInstanceAs (IsFinite (e ≫ p))))
  have hs : Surjective (Spec.map f) := by rw [he]; infer_instance
  obtain ⟨q, hq⟩ := (Spec.map f).surjective (⊥ : PrimeSpectrum A)
  have hi : Function.Injective f.hom := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← show
      (PrimeSpectrum.comap f.hom q).asIdeal = ⊥ from congrArg PrimeSpectrum.asIdeal hq]
    exact Ideal.comap_mono bot_le
  have hh (a : A) : PrimeSpectrum.basicOpen a ≤ V ↔
      PrimeSpectrum.basicOpen (f.hom a) ≤ e ⁻¹ᵁ W := by
    rw [h]
    have ee : PrimeSpectrum.basicOpen (f.hom a) = (Spec.map f) ⁻¹ᵁ PrimeSpectrum.basicOpen a := rfl
    rw [ee, he]
    change _ ↔ e ⁻¹ᵁ (p ⁻¹ᵁ PrimeSpectrum.basicOpen a) ≤ e ⁻¹ᵁ W
    exact ⟨fun h _ hx => h hx, fun h y hy => by
      obtain ⟨z, rfl⟩ := e.surjective y
      exact h (show z ∈ e ⁻¹ᵁ (p ⁻¹ᵁ PrimeSpectrum.basicOpen a) from hy)⟩
  obtain ⟨x, hx⟩ := ‹Nonempty V›.some
  obtain ⟨a, ha, ha'⟩ := basic_piece V hx
  have hn : a ≠ 0 := fun h0 => ha (h0.symm ▸ (PrimeSpectrum.asIdeal x).zero_mem)
  have : Nonempty (e ⁻¹ᵁ W) := ⟨⟨(⊥ : PrimeSpectrum B),
    (hh a).mp ha' (show (⊥ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen (f.hom a)
      from fun hz => hn (hi (hz.trans (map_zero _).symm)))⟩⟩
  obtain ⟨g, hg, h1, h2⟩ := cut B f.hom hf hi _ (hW.preimage e) ⟨a, hn, (hh a).mp ha'⟩
  exact ⟨g, hg, (hh _).mpr h1, fun b hb => h2 b ((hh _).mp hb)⟩

end Denominators

namespace Parameter
open MvPolynomial

variable {σ : Type} {X Y : Scheme.{0}}

lemma poly_natural {R S : CommRingCat.{0}} (f : R ⟶ S) (j : Spec R ⟶ X) :
    (AffineSpace.SpecIso σ S).inv ≫ AffineSpace.map σ (Spec.map f ≫ j) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := σ) f.hom)) ≫
      (AffineSpace.SpecIso σ R).inv ≫ AffineSpace.map σ j := by
  rw [AffineSpace.map_comp, AffineSpace.map_SpecMap]
  simp

lemma above {R : CommRingCat.{0}} (j : Spec R ⟶ X) (D : 𝔸(σ; X).Opens)
    (x : Spec R) (hx : ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = j x) :
    ∃ a : Spec (.of (MvPolynomial σ R)),
      a ∈ ((AffineSpace.SpecIso σ R).inv ≫ AffineSpace.map σ j) ⁻¹ᵁ D ∧
      PrimeSpectrum.comap C a = x := by
  obtain ⟨b, hb, h⟩ := hx
  obtain ⟨a, ha, ha'⟩ := Scheme.exists_preimage_of_isPullback
    (AffineSpace.isPullback_map (n := σ) j) b x h
  obtain ⟨z, rfl⟩ := (AffineSpace.SpecIso σ R).inv.surjective a
  refine ⟨z, show AffineSpace.map σ j ((AffineSpace.SpecIso σ R).inv z) ∈ D from ha.symm ▸ hb, ?_⟩
  rw [← Scheme.Hom.comp_apply, AffineSpace.SpecIso_inv_over] at ha'
  exact ha'

variable [IsIntegral X]

/-- Pick a principal open in D after base change to the stalk, meeting
the closed fiber. Its polynomial has a unit coefficient, so a generic
divisor of this polynomial can be normalized at the given point. -/
lemma local_content (D : 𝔸(σ; X).Opens)
    (hd : ∀ x : X, ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = x)
    (g : MvPolynomial σ X.functionField)
    (hg : ∀ a : MvPolynomial σ X.functionField, PrimeSpectrum.basicOpen a ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D → g ∣ a)
    (x : X) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ i ∈ g.support, ∀ j, g.coeff j / g.coeff i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  let R := X.presheaf.stalk x
  let c := IsLocalRing.closedPoint R
  obtain ⟨a, ha, he⟩ := above (X.fromSpecStalk x) D c (hd _)
  obtain ⟨r, hr, h⟩ := Denominators.basic_piece (R := MvPolynomial σ R) _ ha
  have hm : c ∈ PrimeSpectrum.comap C '' PrimeSpectrum.basicOpen r := ⟨a, hr, he⟩
  obtain ⟨l, hl⟩ := (MvPolynomial.mem_image_comap_C_basicOpen r c).mp hm
  refine Content.ratios g r (hg _ ?_) ⟨l, not_not.mp hl⟩
  let f : R ⟶ X.functionField := CommRingCat.ofHom (algebraMap R X.functionField)
  have hf : Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
  rw [← hf, poly_natural]
  exact fun _ hx => h hx

end Parameter

namespace Parameter
open MvPolynomial
variable {σ : Type} {X Y S : Scheme.{0}} [IsIntegral X]

lemma pullback_test {A B : Scheme.{0}} (f : Y ⟶ A) (j : B ⟶ A)
    (W : Y.Opens) (D : A.Opens) (hD : ∀ a : A, a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W)
    (V : B.Opens) :
    V ≤ j ⁻¹ᵁ D ↔ pullback.snd f j ⁻¹ᵁ V ≤ pullback.fst f j ⁻¹ᵁ W := by
  constructor
  · intro h z hz
    apply (hD _).mp (h hz)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  · intro h b hb
    apply (hD _).mpr
    intro y hy
    obtain ⟨z, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback f j) _ _ hy
    exact h (show z ∈ pullback.snd f j ⁻¹ᵁ V from hb)

lemma generic_cut (t : X ⟶ S) [IsSeparated t] [IsAffine S]
    (f : Y ⟶ 𝔸(σ; X)) [IsFinite f] [Surjective f]
    (W : Y.Opens) (hw : IsAffineOpen W) (D : 𝔸(σ; X).Opens)
    (hD : ∀ a, a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W)
    (hd : ∀ x : X, ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = x)
    (hF : ∀ {Z : Scheme.{0}} (m : Z ⟶ Y) (u : Z ⟶ Spec X.functionField),
      IsPullback m u (f ≫ 𝔸(σ; X) ↘ X) (X.fromSpecStalk (genericPoint X)) → IsIntegral Z) :
    ∃ g : MvPolynomial σ X.functionField, PrimeSpectrum.basicOpen g ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D ∧
      ∀ a : MvPolynomial σ X.functionField, PrimeSpectrum.basicOpen a ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D → g ∣ a := by
  let δ := X.fromSpecStalk (genericPoint X)
  let k := X.functionField
  let e := (AffineSpace.SpecIso σ k).inv
  let j := e ≫ AffineSpace.map σ δ
  have : IsAffineHom δ := IsAffineHom.of_comp δ t
  have : IsAffineHom (AffineSpace.map σ δ) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (AffineSpace.isPullback_map _).flip inferInstance
  have hi : IsPullback e (e ≫ 𝔸(σ; Spec k) ↘ Spec k) (𝔸(σ; Spec k) ↘ Spec k) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  have hj : IsPullback j (e ≫ 𝔸(σ; Spec k) ↘ Spec k) (𝔸(σ; X) ↘ X) δ := by
    simpa only [Category.id_comp] using hi.paste_horiz (AffineSpace.isPullback_map δ)
  have := hF _ _ ((IsPullback.of_hasPullback f j).paste_vert hj)
  obtain ⟨a, ha, _⟩ := above δ D (IsLocalRing.closedPoint k) (hd _)
  let V := j ⁻¹ᵁ D
  have hv : Nonempty V := ⟨⟨a, ha⟩⟩
  have : IsAffineHom j := by unfold j e; infer_instance
  have : IsAffineHom (pullback.fst f j) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback f j).flip inferInstance
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ X.functionField)
  obtain ⟨g, _, hg, hg'⟩ := Denominators.cut_scheme (A := MvPolynomial σ X.functionField)
    (pullback.snd f j) _ (hw.preimage (pullback.fst f j)) V
    (fun a => pullback_test f j W D hD (PrimeSpectrum.basicOpen a))
  exact ⟨g, hg, hg'⟩

end Parameter

namespace LinearSystem

open MvPolynomial

variable {X : Scheme.{0}} [IsIntegral X]

lemma represent {x : X} {r : X.functionField}
    (hr : r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ (_h : Nonempty V) (s : Γ(X, V)),
      X.germToFunctionField V s = r := by
  obtain ⟨b, rfl⟩ := hr
  obtain ⟨V, hx, s, rfl⟩ := X.presheaf.exists_germ_eq b
  have hV : Nonempty V := ⟨⟨x, hx⟩⟩
  exact ⟨V, hx, hV, s, (X.algebraMap_germ_eq_germToFunctionField hx s).symm⟩

lemma regular_open (r : X.functionField) :
    IsOpen {x : X | r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, hxV, hV, s, rfl⟩ := represent (x := x) (r := r) hx
  exact ⟨V, fun y hy => ⟨_, X.algebraMap_germ_eq_germToFunctionField hy s⟩, V.isOpen, hxV⟩

lemma section_of_regular (U : X.Opens) [Nonempty U] (r : X.functionField)
    (hr : ∀ x ∈ U, r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ s : Γ(X, U), X.germToFunctionField U s = r := by
  choose V hx hV t ht using fun x : U => represent (hr x.val x.property)
  let W (x : U) := V x ⊓ U
  have hw (x : U) : Nonempty (W x) := ⟨⟨x.val, hx x, x.property⟩⟩
  let s (x : U) := X.presheaf.map (homOfLE (inf_le_left : W x ≤ V x)).op (t x)
  have hs (x : U) : X.germToFunctionField (W x) (s x) = r :=
    (Embedding.germ_res _ _).trans (ht x)
  have hc : U ≤ iSup W := fun x h => (le_iSup W ⟨x, h⟩) (show x ∈ W ⟨x, h⟩ from ⟨hx _, h⟩)
  have ha : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro x y
    have hne (z : U) : genericPoint X ∈ W z :=
      ((genericPoint_spec X).mem_open_set_iff (W z).isOpen).mpr ⟨_, trivial, (hw z).some.property⟩
    let L : X.Opens := W x ⊓ W y
    have : Nonempty L := ⟨⟨_, hne x, hne y⟩⟩
    apply X.germToFunctionField_injective L
    exact (Embedding.germ_res (show L ≤ W x from inf_le_left) (s x)).trans
      ((hs x).trans ((hs y).symm.trans
        (Embedding.germ_res (show L ≤ W y from inf_le_right) (s y)).symm))
  obtain ⟨a, hg, _⟩ := X.sheaf.existsUnique_gluing' W U
    (fun x => homOfLE inf_le_right) hc s ha
  let x := (‹Nonempty U›).some
  have := hw x
  refine ⟨a, (Embedding.germ_res (show W x ≤ U from inf_le_right) a).symm.trans ?_⟩
  exact (congrArg (X.germToFunctionField (W x)) (hg x)).trans (hs x)

end LinearSystem

namespace LinearSystem
open MvPolynomial
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}

lemma regular_generic (r : X.functionField) (x : X) (hx : x = genericPoint X) :
    r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  subst x
  obtain ⟨U, h, s, hs⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) r
  have : Nonempty U := ⟨⟨_, h⟩⟩
  exact ⟨_, (X.algebraMap_germ_eq_germToFunctionField (x := genericPoint X) h s).trans hs⟩

/-- Where all the ratios with denominator rᵢ are regular, rⱼ / rᵢ is
a unit exactly where the ratios with denominator rⱼ are regular too. -/
lemma overlap (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0) (U : ι → X.Opens)
    [∀ i, Nonempty (U i)]
    (hu : ∀ (i : ι) (x : X), x ∈ U i ↔
      ∀ j, r j / r i ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (i j : ι) (v : Γ(X, U i)) (hv : X.germToFunctionField (U i) v = r j / r i) :
    X.basicOpen v = U i ⊓ U j := by
  ext x
  by_cases hx : x ∈ U i
  · let f := algebraMap (X.presheaf.stalk x) X.functionField
    let b := X.presheaf.germ (U i) x hx v
    have hb : f b = r j / r i := (X.algebraMap_germ_eq_germToFunctionField hx v).trans hv
    change x ∈ X.basicOpen v ↔ x ∈ U i ∧ x ∈ U j
    rw [Scheme.mem_basicOpen _ _ _ hx]
    change IsUnit b ↔ x ∈ U i ∧ x ∈ U j
    rw [and_iff_right hx, hu, isUnit_iff_exists_inv]
    constructor
    · rintro ⟨c, hc⟩ l
      obtain ⟨d, hd⟩ := (hu i x).mp hx l
      refine ⟨d*c, ?_⟩
      have hbc := congrArg f hc
      rw [map_mul, hb, map_one] at hbc
      change f (d*c) = _
      rw [map_mul, show f d = _ from hd]
      calc
        _ = r l / r j * (r j / r i * f c) := by rw [← mul_assoc, div_mul_div_cancel₀ (hn _)]
        _ = r l / r j := by rw [hbc, mul_one]
    · intro h
      obtain ⟨c, hc⟩ := h i
      refine ⟨c, IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_⟩
      change f (b*c) = f 1
      rw [map_mul, hb, show f c = _ from hc, map_one, div_mul_div_cancel₀ (hn _), div_self (hn _)]
  · exact iff_of_false (fun h => hx (X.basicOpen_le v h)) (fun h => hx h.1)

end LinearSystem

namespace LinearSystem
open MvPolynomial

variable {X : Scheme.{0}} [IsIntegral X] {σ k : Type} [Field k]

lemma normalized (g : MvPolynomial σ X.functionField) (i : ↥g.support)
    (U : X.Opens) [Nonempty U] (v : ↥g.support → Γ(X, U))
    (hv : ∀ j : ↥g.support, X.germToFunctionField U (v j) = g.coeff j / g.coeff i) :
    ∃ p : MvPolynomial σ Γ(X, U), p.coeff i = 1 ∧
      MvPolynomial.map (X.germToFunctionField U).hom p = C (g.coeff i)⁻¹ * g := by
  classical
  have h : C (g.coeff i)⁻¹ * g ∈ Set.range (MvPolynomial.map (X.germToFunctionField U).hom) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_coeffs_iff.mp ha
    rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    have hs : j ∈ g.support := by
      rw [mem_support_iff, coeff_C_mul] at hj
      exact mem_support_iff.mpr (right_ne_zero_of_mul hj)
    exact ⟨v ⟨j, hs⟩, hv ⟨j, hs⟩⟩
  obtain ⟨p, hp⟩ := h
  refine ⟨p, X.germToFunctionField_injective U ?_, hp⟩
  change (X.germToFunctionField U).hom _ = (X.germToFunctionField U).hom 1
  rw [map_one, ← coeff_map, hp, coeff_C_mul, inv_mul_cancel₀ (mem_support_iff.mp i.property)]

lemma charts {ι : Type} [Finite ι] (r : ι → X.functionField) (i : ι) :
    ∃ U : X.Opens, ∀ x : X, x ∈ U ↔ ∀ j, r j / r i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  let V (j : ι) := {x : X | r j / r i ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range}
  exact ⟨⟨⋂ j, V j, isOpen_iInter_of_finite fun j => regular_open (X := X) (r j / r i)⟩,
    fun x => Set.mem_iInter (s := V) (x := x)⟩

lemma of_dominating [TopologicalSpace.NoetherianSpace X] (t : X ⟶ Spec (.of k)) [IsProper t]
    {ι : Type} [Finite ι] (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0)
    (hc : ∀ x : X, ∃ i, ∀ j, r j / r i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (hq : ∀ (i : ι) (U : X.Opens) [Nonempty U] (v : ι → Γ(X, U)),
      (∀ j, X.germToFunctionField U (v j) = r j / r i) → U.toScheme.IsQuasiAffine) :
    ProjectiveOver (Over.mk t) := by
  choose U hu using charts (X := X) r
  have hne (i) : Nonempty (U i) :=
    ⟨⟨genericPoint X, (hu _ _).mpr fun _ => regular_generic (X := X) _ _ rfl⟩⟩
  choose v hv using fun i j => section_of_regular (U i) (r j / r i)
    (fun x hx => (hu i x).mp hx j)
  exact Embedding.of_quasi_affine t U (fun i => hq i (U i) (v i) (hv i))
    (fun x => (hc x).imp fun i hi => (hu i x).mpr hi) r hn v hv
    (fun i j => overlap (X := X) r hn U hu i j (v i j) (hv i j))

lemma embed [TopologicalSpace.NoetherianSpace X] (t : X ⟶ Spec (.of k)) [IsProper t]
    (g : MvPolynomial σ X.functionField)
    (hc : ∀ x : X, ∃ i ∈ g.support, ∀ j, g.coeff j / g.coeff i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (hq : ∀ (U : X.Opens) [Nonempty U] (p : MvPolynomial σ Γ(X, U)),
      (∃ i, p.coeff i = 1) → (∃ b, MvPolynomial.map (X.germToFunctionField U).hom p =
        C b * g) → U.toScheme.IsQuasiAffine) :
    ProjectiveOver (Over.mk t) := by
  let r (i : ↥g.support) := g.coeff i
  have hn (i : ↥g.support) : r i ≠ 0 := mem_support_iff.mp i.property
  refine of_dominating t r hn ?_ ?_
  · intro x
    obtain ⟨i, hi, h⟩ := hc x
    exact ⟨⟨i, hi⟩, fun j => h j.val⟩
  · intro i U hU v hv
    obtain ⟨p, hp, he⟩ := normalized g i U v hv
    exact hq _ _ ⟨_, hp⟩ ⟨_, he⟩

end LinearSystem

namespace Descent

variable {Z Y X S : Scheme.{0}}

/-- Flat base change preserves an isomorphism on global sections when the
source is quasi-compact and quasi-separated and the two bases are affine. -/
lemma base_change [CompactSpace X] [QuasiSeparatedSpace X] [IsAffine Y] [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [Flat g] [IsIso f.appTop]
    {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p q f g) :
    IsIso q.appTop := by
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top (by simp)
    (isAffineOpen_top _) (isAffineOpen_top _) isCompact_univ isQuasiSeparated_univ
  have h' := (isIso_pushoutSection_iff ..).mp h
  have eq (A B : Scheme.{0}) (a : A ⟶ B) :
      a.appLE ⊤ ⊤ le_top = a.appTop := a.appLE_eq_app
  rw [eq, eq, eq, eq] at h'
  exact h'.isIso_inr_of_isIso

/-- Descend the open immersion into the affine base. After the flat cover
it is the canonical map to the spectrum of global sections up to isomorphism. -/
lemma quasi_affine [CompactSpace X] [QuasiSeparatedSpace X] [IsAffine Y] [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [Flat g] [Surjective g] [IsIso f.appTop]
    {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p q f g) [Z.IsQuasiAffine] :
    X.IsQuasiAffine := by
  have : IsIso q.appTop := base_change H
  have hq : IsOpenImmersion q := by
    have h : IsOpenImmersion (q ≫ Y.toSpecΓ) := by
      rw [Scheme.toSpecΓ_naturality]
      infer_instance
    exact IsOpenImmersion.of_comp q Y.toSpecΓ
  have hf : IsOpenImmersion f := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsOpenImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    H.flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hq
  exact Scheme.IsQuasiAffine.of_isImmersion f

end Descent

namespace Descent

variable {V B O A X S R Y T Z : Scheme.{0}} {σ : Type}

/-- Flatness of the parameter space over S suffices. The projection from
the restricted family factors through an open of its base change to R. -/
lemma flat_parameter (p : T ⟶ 𝔸(σ; S)) (r : R ⟶ S)
    [Flat (p ≫ 𝔸(σ; S) ↘ S)] (j : O ⟶ 𝔸(σ; R)) [IsOpenImmersion j] :
    Flat (pullback.snd p (j ≫ AffineSpace.map σ r) ≫ j ≫ 𝔸(σ; R) ↘ R) := by
  let m := AffineSpace.map σ r
  have h := IsPullback.of_hasPullback p m
  have ht : Flat (pullback.snd p m ≫ 𝔸(σ; R) ↘ R) :=
    MorphismProperty.of_isPullback (P := @Flat)
      (h.paste_vert (AffineSpace.isPullback_map r)) inferInstance
  have hp := IsPullback.of_right' (IsPullback.of_hasPullback p (j ≫ m)) h
  have ho := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip inferInstance
  rw [← Category.assoc, ← hp.w, Category.assoc]
  infer_instance

lemma restrict_quasi {f : Y ⟶ A} {m : A ⟶ S} {a : Y ⟶ T} {p : T ⟶ S}
    (H : IsPullback a f p m) (j : B ⟶ A) [IsOpenImmersion j]
    {b : B ⟶ O} {v : B ⟶ V} {r : O ⟶ R} {θ : V ⟶ R} (h : IsPullback b v r θ)
    (l : O ⟶ S) (he : j ≫ m = b ≫ l)
    [CompactSpace V] [QuasiSeparatedSpace V] [IsAffine R] [IsIso θ.appTop]
    [IsAffine O] [IsFinite p] [Surjective p] [Surjective r] [Flat (pullback.snd p l ≫ r)]
    (W : Y.Opens) (hw : IsAffineOpen W) (hs : Set.range (pullback.fst f j) ⊆ W) :
    V.IsQuasiAffine := by
  have hc := (IsPullback.of_hasPullback f j).paste_horiz H
  rw [he] at hc
  have ht := (hc.of_right' (IsPullback.of_hasPullback p l)).paste_vert h
  have : IsAffine (pullback p l) := isAffine_of_isAffineHom (pullback.snd p l)
  have : QuasiCompact (pullback.snd f j ≫ v) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) ht inferInstance
  have : CompactSpace ↥(pullback f j : Scheme.{0}) :=
    (quasiCompact_iff_compactSpace (pullback.snd f j ≫ v)).mp inferInstance
  have : IsAffine W := hw
  have hl : Set.range (pullback.fst f j) ⊆ Set.range W.ι := by
    rw [W.range_ι]
    exact hs
  have : (pullback f j).IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion
    (IsOpenImmersion.lift W.ι (pullback.fst f j) hl)
  exact quasi_affine ht.flip

end Descent

namespace Parameter

open MvPolynomial

variable {σ : Type} {X Y : Scheme.{0}} [IsIntegral X]

/-- Test the chosen principal open over the generic point by restricting
the coefficients of p to the function field. -/
lemma generic_test (U : X.Opens) [Nonempty U] (D : 𝔸(σ; X).Opens)
    (p : MvPolynomial σ Γ(X, U))
    (hg : PrimeSpectrum.basicOpen (MvPolynomial.map (X.germToFunctionField U).hom p) ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D)
    (u : 𝔸(σ; U.toScheme))
    (hu : U.ι ((𝔸(σ; U.toScheme) ↘ U.toScheme) u) = genericPoint X)
    (hp : (AffineSpace.SpecIso σ Γ(X, U)).hom (AffineSpace.map σ U.toSpecΓ u) ∈
      PrimeSpectrum.basicOpen p) :
    AffineSpace.map σ U.ι u ∈ D := by
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  let δ := U.fromSpecStalkOfMem _ hη
  let c : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  have he : (𝔸(σ; U.toScheme) ↘ U.toScheme) u = δ c := by
    apply U.ι.injective
    rw [hu, ← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact X.fromSpecStalk_closedPoint.symm
  obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback
    (AffineSpace.isPullback_map (n := σ) δ) u c he
  obtain ⟨z, rfl⟩ := (AffineSpace.SpecIso σ X.functionField).inv.surjective v
  let f := X.germToFunctionField U
  have ht : δ ≫ U.toSpecΓ = Spec.map f := U.fromSpecStalkOfMem_toSpecΓ _ hη
  have hc : (AffineSpace.SpecIso σ Γ(X, U)).hom (AffineSpace.map σ U.toSpecΓ u) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := σ) f.hom)) z := by
    rw [← hv, ← Scheme.Hom.comp_apply (AffineSpace.map σ δ) (AffineSpace.map σ U.toSpecΓ),
      ← AffineSpace.map_comp, ht, AffineSpace.map_SpecMap]
    simp only [← Scheme.Hom.comp_apply, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hc] at hp
  have hz := hg (show z ∈ PrimeSpectrum.basicOpen (MvPolynomial.map f.hom p) from hp)
  rw [← hv, ← Scheme.Hom.comp_apply, ← AffineSpace.map_comp, Scheme.Opens.fromSpecStalkOfMem_ι]
  exact hz

end Parameter

namespace Parameter
open MvPolynomial
variable {σ : Type} {X Y S : Scheme.{0}}

lemma slice (R : CommRingCat.{0}) (p : MvPolynomial σ R) (hp : ∃ i, p.coeff i = 1) :
    ∃ (O : Scheme.{0}) (_ : IsAffine O) (j : O ⟶ 𝔸(σ; Spec R)),
      IsOpenImmersion j ∧ Surjective (j ≫ 𝔸(σ; Spec R) ↘ Spec R) ∧
      ∀ o : O, (AffineSpace.SpecIso σ R).hom (j o) ∈ PrimeSpectrum.basicOpen p := by
  let W : (Spec (.of (MvPolynomial σ R))).Opens := PrimeSpectrum.basicOpen p
  have hw : IsAffineOpen W := IsAffineOpen.Spec_basicOpen (R := .of (MvPolynomial σ R)) p
  refine ⟨W, hw, W.ι ≫ (AffineSpace.SpecIso σ R).inv, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, AffineSpace.SpecIso_inv_over]
    refine ⟨fun x => ?_⟩
    obtain ⟨i, hi⟩ := hp
    have hx :=
      (MvPolynomial.mem_image_comap_C_basicOpen p x).mpr
        ⟨i, by
          rw [hi]
          exact fun h => (PrimeSpectrum.isPrime x).ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
    obtain ⟨a, ha, e⟩ := hx
    exact ⟨⟨a, ha⟩, e⟩
  · intro o
    rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact o.property

lemma factor (U : X.Opens) (t : X ⟶ S) [IsAffine S] :
    ∃ r : Spec Γ(X, U) ⟶ S, U.toSpecΓ ≫ r = U.ι ≫ t := by
  refine ⟨Spec.map ((U.ι ≫ t).appTop ≫ U.topIso.hom) ≫ S.isoSpec.inv, ?_⟩
  rw [Scheme.Opens.toSpecΓ, Spec.map_comp]
  simp only [Category.assoc, ← Spec.map_comp_assoc, Iso.hom_inv_id,
    ← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

lemma restrict_range [IsIntegral X] (f : Y ⟶ 𝔸(σ; X)) (W : Y.Opens)
    (D : 𝔸(σ; X).Opens) (hD : f ⁻¹ᵁ D ≤ W)
    (hdense : ∀ L : Set Y, IsOpen L → (∀ y ∈ L, (f ≫ 𝔸(σ; X) ↘ X) y =
      genericPoint X → y ∈ W) → L ⊆ W)
    (U : X.Opens) [Nonempty U] (p : MvPolynomial σ Γ(X, U))
    (hg : PrimeSpectrum.basicOpen (MvPolynomial.map (X.germToFunctionField U).hom p) ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D)
    {B : Scheme.{0}} (e : B ⟶ 𝔸(σ; U.toScheme)) [IsOpenImmersion e]
    (he : ∀ b : B, (AffineSpace.SpecIso σ Γ(X, U)).hom
      (AffineSpace.map σ U.toSpecΓ (e b)) ∈ PrimeSpectrum.basicOpen p) :
    Set.range (pullback.fst f (e ≫ AffineSpace.map σ U.ι)) ⊆ W := by
  have : IsOpenImmersion (AffineSpace.map σ U.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (AffineSpace.isPullback_map _).flip inferInstance
  let j := e ≫ AffineSpace.map σ U.ι
  apply hdense _ (pullback.fst f j).isOpenEmbedding.isOpen_range
  rintro _ ⟨z, rfl⟩ hz
  rw [← Scheme.Hom.comp_apply, pullback.condition_assoc] at hz
  apply hD
  change f (pullback.fst f j z) ∈ D
  rw [← Scheme.Hom.comp_apply, pullback.condition]
  dsimp only [j] at hz ⊢
  rw [Category.assoc, AffineSpace.map_over] at hz
  exact generic_test U D p hg (e (pullback.snd f j z)) hz (he _)

end Parameter

namespace Parameter

open MvPolynomial
variable {σ : Type} {X S T Y : Scheme.{0}} [IsIntegral X] [TopologicalSpace.NoetherianSpace X]

lemma quasi_affine [IsAffine S] (t : X ⟶ S)
    {f : Y ⟶ 𝔸(σ; X)} {a : Y ⟶ T} {π : T ⟶ 𝔸(σ; S)}
    [IsFinite π] [Surjective π] [Flat (π ≫ 𝔸(σ; S) ↘ S)]
    (H : IsPullback a f π (AffineSpace.map σ t))
    (W : Y.Opens) (hw : IsAffineOpen W) (D : 𝔸(σ; X).Opens) (hD : f ⁻¹ᵁ D ≤ W)
    (hdense : ∀ L : Set Y, IsOpen L → (∀ y ∈ L, (f ≫ 𝔸(σ; X) ↘ X) y =
      genericPoint X → y ∈ W) → L ⊆ W)
    (U : X.Opens) [Nonempty U] (p : MvPolynomial σ Γ(X, U)) (hp : ∃ i, p.coeff i = 1)
    (hg : PrimeSpectrum.basicOpen (MvPolynomial.map (X.germToFunctionField U).hom p) ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D) :
    U.toScheme.IsQuasiAffine := by
  obtain ⟨O, hO, j, hj, hs, ho⟩ := slice Γ(X, U) p hp
  obtain ⟨r, hr⟩ := factor U t
  let m := AffineSpace.map σ U.toSpecΓ
  let v := pullback.fst m j
  let b := pullback.snd m j
  let c := 𝔸(σ; U.toScheme) ↘ U.toScheme
  let d := 𝔸(σ; Spec Γ(X, U)) ↘ Spec Γ(X, U)
  have h : IsPullback b (v ≫ c) (j ≫ d) U.toSpecΓ :=
    (IsPullback.of_hasPullback m j).flip.paste_vert (AffineSpace.isPullback_map U.toSpecΓ)
  have he : (v ≫ AffineSpace.map σ U.ι) ≫ AffineSpace.map σ t =
      b ≫ j ≫ AffineSpace.map σ r := by
    rw [Category.assoc, ← AffineSpace.map_comp, ← hr, AffineSpace.map_comp]
    exact pullback.condition_assoc _
  have : IsIso U.toSpecΓ.appTop := by rw [U.toSpecΓ_appTop]; infer_instance
  have : IsOpenImmersion (AffineSpace.map σ U.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (AffineSpace.isPullback_map _).flip inferInstance
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiSeparatedSpace U.toScheme :=
    ⟨fun _ _ _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have := Descent.flat_parameter π r j
  refine Descent.restrict_quasi H _ h (j ≫ AffineSpace.map σ r) he W hw
    (restrict_range f W D hD hdense U p hg v ?_)
  intro z
  change (AffineSpace.SpecIso σ Γ(X, U)).hom (m (pullback.fst m j z)) ∈ _
  rw [← Scheme.Hom.comp_apply (pullback.fst m j) m, pullback.condition]
  exact ho _

end Parameter

namespace Parameter

open MvPolynomial
variable {σ k : Type} [Field k] {X Y T : Scheme.{0}}

lemma good_open (f : Y ⟶ 𝔸(σ; X)) [IsFinite f] (W : Y.Opens)
    (h : ∀ x : X, ∃ y ∈ W, (f ≫ 𝔸(σ; X) ↘ X) y = x ∧
      ∀ z : Y, (f ≫ 𝔸(σ; X) ↘ X) z = x → y ⤳ z) :
    ∃ D : 𝔸(σ; X).Opens, (∀ a, a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W) ∧
      ∀ x : X, ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = x := by
  let D : 𝔸(σ; X).Opens := ⟨(f '' (W : Set Y)ᶜ)ᶜ,
    (f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hd (a) : a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W := by
    exact ⟨fun h y e => Classical.byContradiction fun hw => h ⟨y, hw, e⟩,
      fun h ⟨y, hw, e⟩ => hw (h y e)⟩
  refine ⟨D, hd, fun x => ?_⟩
  obtain ⟨y, hy, he, hs⟩ := h x
  refine ⟨f y, (hd _).mpr ?_, he⟩
  intro z hz
  have hs' : y ⤳ z := hs z (by rw [Scheme.Hom.comp_apply, hz]; exact he)
  have : y = z := (f.isDiscrete_preimage_singleton (f y)).eq_of_specializes hs' rfl hz
  exact this ▸ hy

/-- Projectivity criterion for an affine open in a family with a finite map
to relative affine space. It suffices to control the generic points of the
fibers and the closure of the part of the complement over the generic point. -/
lemma apply_family [IsIntegral X] (t : X ⟶ Spec (.of k)) [IsProper t] [Smooth t]
    {π : T ⟶ 𝔸(σ; Spec (.of k))} [IsFinite π] [Surjective π]
    {a : Y ⟶ T} {q : Y ⟶ X}
    (H : IsPullback a q (π ≫ 𝔸(σ; Spec (.of k)) ↘ Spec (.of k)) t)
    (W : Y.Opens) (hw : IsAffineOpen W)
    (h : ∀ x : X, ∃ y ∈ W, q y = x ∧ ∀ z : Y, q z = x → y ⤳ z)
    (hdense : ∀ L : Set Y, IsOpen L → (∀ y ∈ L, q y = genericPoint X → y ∈ W) → L ⊆ W)
    (hF : ∀ {Z : Scheme.{0}} (m : Z ⟶ Y) (u : Z ⟶ Spec X.functionField),
      IsPullback m u q (X.fromSpecStalk (genericPoint X)) → IsIntegral Z) :
    ProjectiveOver (Over.mk t) := by
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  have hX' : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace t
  have : IsNoetherian X := ⟨⟩
  have H' := IsPullback.of_bot' H (AffineSpace.isPullback_map t)
  let f := (AffineSpace.isPullback_map (n := σ) t).lift (a ≫ π) q
    (by rw [Category.assoc, H.w])
  have hf : IsPullback a f π (AffineSpace.map σ t) := H'
  have eq : f ≫ 𝔸(σ; X) ↘ X = q := IsPullback.lift_snd _ _ _ _
  have : IsFinite f := MorphismProperty.of_isPullback (P := @IsFinite) hf inferInstance
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) hf inferInstance
  rw [← eq] at h hdense hF
  obtain ⟨D, hD, hd⟩ := good_open f W h
  obtain ⟨g, hg, hg'⟩ := generic_cut t f W hw D hD hd hF
  refine LinearSystem.embed t g (fun x => ?_) ?_
  · have := Normality.normal_stalk t x
    exact local_content D hd g hg' x
  · intro U hU p hp he
    obtain ⟨b, hb⟩ := he
    have hle : f ⁻¹ᵁ D ≤ W := fun y hy => (hD _).mp hy y rfl
    apply quasi_affine t hf W hw D hle hdense U p hp
    rw [hb, PrimeSpectrum.basicOpen_mul]
    exact inf_le_of_right_le hg

end Parameter

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj

variable {Y A X : Scheme.{0}}

/-- In a geometrically integral fiber the image of its generic point
specializes to every point over the base point. -/
lemma fiber_point (q : A ⟶ X) [GeometricallyIntegral q] (x : X) :
    ∃ a : A, q a = x ∧ ∀ b : A, q b = x → a ⤳ b := by
  let a := genericPoint (q.fiber x)
  refine ⟨q.fiberι x a, ?_, ?_⟩
  · exact (q.range_fiberι x).le ⟨a, rfl⟩
  intro b hb
  obtain ⟨b, rfl⟩ := (q.range_fiberι x).ge hb
  exact (genericPoint_specializes b).map (q.fiberι x).continuous

lemma good_point (q : A ⟶ X) [GeometricallyIntegral q] (l : Y ⟶ A)
    [IsOpenImmersion l] (U : A.Opens)
    (h : ∀ x : X, ∃ a ∈ U, q a = x) (hs : Function.Surjective (l ≫ q)) (x : X) :
    ∃ y ∈ l ⁻¹ᵁ U, (l ≫ q) y = x ∧ ∀ z : Y, (l ≫ q) z = x → y ⤳ z := by
  obtain ⟨a, ha, he⟩ := fiber_point q x
  obtain ⟨u, hu, hux⟩ := h x
  obtain ⟨b, hb⟩ := hs x
  obtain ⟨y, hy⟩ := (he _ hb).mem_open l.isOpenEmbedding.isOpen_range (Set.mem_range_self b)
  subst a
  refine ⟨y, (he _ hux).mem_open U.isOpen hu, ha, fun z hz => ?_⟩
  exact l.isOpenEmbedding.isInducing.specializes_iff.mp (he _ hz)

lemma integral_lift (q : A ⟶ X) [GeometricallyIntegral q] (l : Y ⟶ A)
    [IsOpenImmersion l] (hs : Function.Surjective (l ≫ q))
    {K : Type} [Field K] (δ : Spec (.of K) ⟶ X)
    {Z : Scheme.{0}} (m : Z ⟶ Y) (u : Z ⟶ Spec (.of K)) (H : IsPullback m u (l ≫ q) δ) :
    IsIntegral Z := by
  have : IsIntegral (pullback q δ) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd q δ)
  obtain ⟨c⟩ : Nonempty (Spec (.of K)) := inferInstance
  obtain ⟨y, hy⟩ := hs (δ c)
  obtain ⟨z, _⟩ := Scheme.exists_preimage_of_isPullback H y c hy
  have : Nonempty Z := ⟨z⟩
  have hd := IsPullback.of_bot' H (IsPullback.of_hasPullback q δ)
  have ho := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hd inferInstance
  exact isIntegral_of_isOpenImmersion ((IsPullback.of_hasPullback q δ).lift (m ≫ l) u
    ((Category.assoc m l q).trans H.w))

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {k : Type} [Field k] (X : Over (Spec (.of k)))

/-- The argument of `Curves.open_sample` also works over nonclosed points. -/
lemma open_section (W : Set (X ⊗ X).left) (hW : IsOpen W)
    (v : X.left) :
    IsOpen ((snd X X).left '' (W ∩ (fst X X).left ⁻¹' {v})) := by
  let g := X.left.fromSpecResidueField v
  let V := Over.mk (g ≫ X.hom)
  let i : V ⟶ X := Over.homMk g rfl
  have hi : Set.range i.left = {v} := Scheme.range_fromSpecResidueField ..
  have hu : UniversallyOpen (snd V X).left := by
    change UniversallyOpen (pullback.snd (g ≫ X.hom) X.hom)
    infer_instance
  have hr : Set.range (i ▷ X).left = (fst X X).left ⁻¹' {v} := by
    rw [← hi]
    refine Set.Subset.antisymm ?_ (fun p hp => range_right i X p hp)
    rintro _ ⟨p, rfl⟩
    refine ⟨(fst V X).left p, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Over.fst_left,
      Over.fst_left, Over.whiskerRight_left_fst]
  rw [← hr, ← Set.image_preimage_eq_inter_range, ← Set.image_comp]
  have he : (i ▷ X).left ≫ (snd X X).left = (snd V X).left :=
    Over.whiskerRight_left_snd _
  change IsOpen (((i ▷ X).left ≫ (snd X X).left) '' _)
  rw [he]
  exact (snd V X).left.isOpenMap _ (hW.preimage (i ▷ X).left.continuous)

lemma dense [IsIntegral X.left] {Y : Scheme.{0}} (l : Y ⟶ (X ⊗ X).left)
    [IsOpenImmersion l] (U : X.left.Opens)
    (L : Set Y) (hL : IsOpen L)
    (h : ∀ y ∈ L, (l ≫ (snd X X).left) y = genericPoint X.left →
        y ∈ l ⁻¹ᵁ ((fst X X).left ⁻¹ᵁ U)) :
    L ⊆ l ⁻¹ᵁ ((fst X X).left ⁻¹ᵁ U) := by
  intro y hy
  let v := (fst X X).left (l y)
  have ho := open_section X (l '' L) (l.isOpenMap L hL) v
  have hh := ((genericPoint_spec X.left).mem_open_set_iff ho).mpr
    ⟨(snd X X).left (l y), trivial, l y, ⟨⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨_, ⟨⟨z, hz, rfl⟩, hv⟩, he⟩ := hh
  change (fst X X).left (l z) = v at hv
  change v ∈ U
  rw [← hv]
  exact h z hz he

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S : Scheme.{0}} {T X : Over S} [GrpObj X]

lemma twist (X : Over S) [GrpObj X] :
    ∃ e : X ⊗ X ≅ X ⊗ X,
      e.hom ≫ fst _ _ = (fst _ _)⁻¹ * snd _ _ ∧ e.hom ≫ snd _ _ = snd _ _ := by
  let l := lift ((fst X X)⁻¹ * snd X X) (snd X X)
  let r := lift (snd X X * (fst X X)⁻¹) (snd X X)
  have hl : l ≫ r = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l, r, MonObj.comp_mul, GrpObj.comp_inv]
    · simp [l, r]
  have hr : r ≫ l = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l, r, MonObj.comp_mul, GrpObj.comp_inv]
    · simp [l, r]
  exact ⟨⟨l, r, hl, hr⟩, lift_fst _ _, lift_snd _ _⟩

/-- The map (a, x) ↦ (a⁻¹x, x) is an open immersion. Its first component
is affine by the shear isomorphism on T × X. -/
lemma moving_chart (i : T ⟶ X) [IsOpenImmersion i.left] [IsAffineHom T.hom] :
    ∃ l : (T ⊗ X).left ⟶ (X ⊗ X).left, IsOpenImmersion l ∧
      l ≫ (snd X X).left = (snd T X).left ∧ IsAffineHom (l ≫ (fst X X).left) := by
  obtain ⟨e, he, he'⟩ := twist X
  obtain ⟨d, _, hd⟩ := shear i
  let l := (i ▷ X) ≫ e.hom
  have h1 : l ≫ fst X X = d.inv ≫ snd T X := by
    simp only [l, Category.assoc, he, hd, MonObj.comp_mul, GrpObj.comp_inv]
    simp
  have h2 : l ≫ snd X X = snd T X := by simp [l, he']
  have : IsOpenImmersion (i ▷ X).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (pb_right i X) inferInstance
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsIso d.inv.left := inferInstanceAs (IsIso ((Over.forget _).map d.inv))
  have : IsAffineHom (snd T X).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback T.hom X.hom) inferInstance
  refine ⟨l.left, ?_, congrArg (fun f => f.left) h2, ?_⟩
  · change IsOpenImmersion ((i ▷ X).left ≫ e.hom.left)
    infer_instance
  · change IsAffineHom (l ≫ fst X X).left
    rw [h1]
    change IsAffineHom (d.inv.left ≫ (snd T X).left)
    infer_instance

end Moving

namespace Moving

variable (k : Type) [Field k]

lemma finite_parameters (A : CommRingCat.{0}) [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (π : Spec A ⟶ 𝔸(Fin n; Spec (.of k))),
      IsFinite π ∧ Surjective π ∧
      π ≫ 𝔸(Fin n; Spec (.of k)) ↘ Spec (.of k) =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let φ : CommRingCat.of P ⟶ A := CommRingCat.ofHom f.toRingHom
  have eq : φ.hom.comp (MvPolynomial.C (σ := Fin n)) = algebraMap k A :=
    RingHom.ext fun x => f.commutes x
  have hft : φ.hom.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C)
    (by rw [eq]; exact RingHom.finiteType_algebraMap.mpr inferInstance)
  have hint : φ.hom.IsIntegral := fun a => hi a
  have : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).mpr
    (RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨hint, hft⟩)
  have : Surjective (Spec.map φ) := ⟨hint.comap_surjective hf⟩
  refine ⟨n, Spec.map φ ≫ (AffineSpace.SpecIso (Fin n) (.of k)).inv,
    inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext eq)

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {k : Type} [Field k] {T X : Over (Spec (.of k))}

/-- The same affine open T supplies both the parameter space and the open
to be translated. The inverse image of T under (a, x) ↦ a⁻¹x has the
two fiber properties needed for the projectivity criterion. -/
lemma family [GrpObj X] [IsIntegral X.left] [GeometricallyIntegral X.hom]
    [IsAffine T.left] [Nonempty T.left] (i : T ⟶ X) [IsOpenImmersion i.left] :
    ∃ W : (T ⊗ X).left.Opens, IsAffineOpen W ∧
      (∀ x : X.left, ∃ y ∈ W, (snd T X).left y = x ∧
        ∀ z : (T ⊗ X).left, (snd T X).left z = x → y ⤳ z) ∧
      (∀ L : Set (T ⊗ X).left, IsOpen L →
        (∀ y ∈ L, (snd T X).left y = genericPoint X.left → y ∈ W) → L ⊆ W) ∧
      (∀ {Z : Scheme.{0}} (m : Z ⟶ (T ⊗ X).left) (u : Z ⟶ Spec X.left.functionField),
        IsPullback m u (snd T X).left (X.left.fromSpecStalk (genericPoint X.left)) →
        IsIntegral Z) := by
  have : IsAffineHom T.hom := isAffineHom_of_isAffine _
  obtain ⟨l, hl, he, ha⟩ := moving_chart i
  let U := i.left.opensRange
  let q := (snd X X).left
  have : GeometricallyIntegral q :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom X.hom))
  let V := (fst X X).left ⁻¹ᵁ U
  have hu : IsAffineOpen (l ⁻¹ᵁ V) := (isAffineOpen_opensRange i.left).preimage (l ≫ (fst X X).left)
  obtain ⟨b⟩ : Nonempty T.left := inferInstance
  have hs : Function.Surjective (l ≫ q) := by
    rw [show l ≫ q = _ from he]
    intro x
    obtain ⟨y, _, hy⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := T.hom) (g := X.hom) b x (Subsingleton.elim _ _)
    exact ⟨y, hy⟩
  have hv (x : X.left) : ∃ a ∈ V, q a = x := by
    obtain ⟨a, ha, ha'⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := X.hom) (g := X.hom) (i.left b) x (Subsingleton.elim _ _)
    exact ⟨a, ⟨b, ha.symm⟩, ha'⟩
  rw [← he]
  refine ⟨_, hu, good_point q l V hv hs, dense X l U, ?_⟩
  intro Z m u h
  exact integral_lift q l hs (K := X.left.functionField) _ m u h

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj

/-- Projectivity over the ground field, with no restriction on its cardinality. -/
lemma projective {k : Type} [Field k] (X : Over (Spec (.of k)))
    [IsProper X.hom] [GeometricallyIntegral X.hom] [GrpObj X] :
    ProjectiveOver X := by
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : Smooth X.hom := smooth X
  obtain ⟨A, hA, ak, hft, i, hi, he, _⟩ := chart X
  obtain ⟨n, π, hπ, hs, hπk⟩ := finite_parameters k A
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  let j : T ⟶ X := Over.homMk i he.symm
  have : IsOpenImmersion j.left := hi
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec A))
  have : Nonempty T.left := inferInstanceAs (Nonempty (Spec A))
  obtain ⟨W, hw, h, hd, hF⟩ := family j
  have H : IsPullback (fst T X).left (snd T X).left
      (π ≫ 𝔸(Fin n; Spec (.of k)) ↘ Spec (.of k)) X.hom := by
    rw [hπk]
    exact IsPullback.of_hasPullback T.hom X.hom
  exact Parameter.apply_family X.hom H W hw h hd hF

end Moving

end
end OMA.WeilProjectivity

theorem OMA.solution : OMA.R_mo_384850_R1.H1 := by
  intro k _ _ X _ _ _
  exact OMA.WeilProjectivity.Moving.projective X
