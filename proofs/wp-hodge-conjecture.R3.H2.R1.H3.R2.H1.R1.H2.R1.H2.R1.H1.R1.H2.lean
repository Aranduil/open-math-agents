import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @drdedge
/-!
# Uniqueness of the rational top reading

Given a cycle on which one reading is nonzero, its germ at any point
is nonzero. Local homology is cyclic, so subtract a multiple of this
cycle to kill the second germ. Global detection then gives the filling.
This argument does not choose an orientation or postulate a top generator.

The subdivision, prism, full projective charts and local homology lemmas
below are adapted from @William7743, including the W863 constructions of
@tharunekam and projector identities by @AnilAlapati and @matthewalbert-tech.
Source https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H2.lean
Original statement by @Hennyrick.
Earlier reductions by @zxcipo753 and @Falcury. The source also credits @vavo
and includes work adapted from the following earlier proof.
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
end PairCompact

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q
end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]
end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c

/-- The objects and consecutive differentials are the original definitions. -/
noncomputable abbrev registeredComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (Chain n E)) (fun n => registeredD n E)
    (fun n => boundary_square (E := E) n)

theorem registeredComplex_d (n : ℕ) :
    (registeredComplex E).d (n + 1) n = registeredD n E :=
  ChainComplex.of_d (fun j => ModuleCat.of ℚ (Chain j E)) (fun j => registeredD j E) n

/-- A genuine isomorphism of chain complexes, not only a family of object isomorphisms. -/
noncomputable def chainIso (E : Type) [TopologicalSpace E] :
    rationalComplex E ≅ registeredComplex E :=
  HomologicalComplex.Hom.isoOfComponents (fun n => degreeIso n E) (by
    intro i j h
    change j + 1 = i at h
    subst i
    rw [registeredComplex_d]
    exact (differential_commutes (E := E) j).symm)
end W863SingularHomology

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker
end W863SupportClasses

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi
end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single
end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam
end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))
end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c
end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])
end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)
end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)
end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c
end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)
end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r
end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel
end W863RegisteredSubdivision


end VerifiedStokes

namespace Route04
open VerifiedStokes.PairCompact OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Moving
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
end Moving

namespace Segre
/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))


variable {n d : ℕ} {X : Set (HSpace n)}
lemma hol_differentiable {U : Set (HChartSpace d)} {g : HChartSpace d → Moving.Vec n}
    (h : HolLiftInto X U g) {x : HChartSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) x :=
  ((contDiffAt_projPt (h.2.2 x hx).1 1).differentiableAt one_ne_zero).comp x
    ((h.2.1.differentiableAt (h.1.mem_nhds hx)).restrictScalars ℝ)


end Segre
end Route04
open VerifiedStokes.PairCompact
noncomputable section
namespace Route04.Tube
open OMA.S_wp_hodge_conjecture Set Moving Metric
open scoped Classical BigOperators Topology
variable {n d : ℕ} {X : Set (HSpace n)}

lemma continuous_projective (n : ℕ) :
    ContinuousOn (projPt (n:=n)) {z : Vec n | z ≠ 0} := by
  apply continuousOn_pi.mpr
  intro a
  apply ContinuousOn.div
  · fun_prop
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_apply j).star).continuousOn
  exact fun z nz => normSum_ne_zero' nz


lemma compact (alg : ProjAlg n X) : IsCompact X := projective_compact alg
end Route04.Tube
end

noncomputable section
namespace Route04.Flags
open OMA.S_wp_hodge_conjecture Moving
open scoped Classical BigOperators
variable {n m N k : ℕ}
/- H3Skeleton -/
/-!
## The projective k-skeleton and k+1 separating linear forms

Inside a Segre power, cut out all entries whose sum of indices exceeds
k. The k+1 forms are the sums along the remaining levels. For a nonzero
pure tensor the first nonvanishing entry of each vector determines a
unique lowest entry of the tensor, so its level sum cannot vanish.
-/
def ambient (n : ℕ) : Set (HSpace n) := {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x}

theorem alg_ambient (n : ℕ) : ProjAlg n (ambient n) := by
  refine ⟨∅,by simp,?_⟩
  simp [ambient]

lemma diag_zero {z : Vec n} (nz : z ≠ 0) (j : Fin (n+1)) :
    projPt z (j,j) = 0 ↔ z j = 0 := by
  constructor
  · intro h
    by_contra ne
    exact (div_ne_zero (mul_ne_zero ne (star_ne_zero.mpr ne)) (normSum_ne_zero' nz)) h
  intro eq
  simp [projPt,eq]
end Route04.Flags
end

noncomputable section
namespace Route04.Full
open OMA.S_wp_hodge_conjecture Set Moving Flags
open scoped Classical BigOperators
variable {n : ℕ}
/- H3Ambient -/
/-! The concrete full projective space satisfies all of SmoothProj. -/
def lift (j : Fin (n+1)) (u : HChartSpace n) : Vec n :=
  j.insertNth (α := fun _ => ℂ) 1 u

def coord (j : Fin (n+1)) (y : HSpace n) : HChartSpace n :=
  fun i => y (j.succAbove i,j) / y (j,j)

def patch (j : Fin (n+1)) := {y : HSpace n | y (j,j) ≠ 0}

lemma lift_ne (j : Fin (n+1)) (u : HChartSpace n) : lift j u ≠ 0 := by
  intro h
  simpa [lift] using congrFun h j

lemma hol (j : Fin (n+1)) : HolLiftInto (ambient n) univ (lift j) := by
  refine ⟨isOpen_univ,?_,fun u _ => ⟨lift_ne _ _,_,lift_ne _ _,rfl⟩⟩
  apply Differentiable.differentiableOn
  apply differentiable_pi.mpr
  rw [Fin.forall_iff_succAbove j]
  constructor
  · simp only [lift,Fin.insertNth_apply_same]
    exact differentiable_const _
  intro t
  simp only [lift,Fin.insertNth_apply_succAbove]
  fun_prop

lemma coord_proj (j : Fin (n+1)) {z : Vec n} (nz : z ≠ 0) (hj : z j ≠ 0) (i : Fin n) :
    coord j (projPt z) i = z (j.succAbove i) / z j := by
  unfold coord projPt
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' nz),
    mul_div_mul_right _ _ (star_ne_zero.mpr hj)]

lemma coord_left (j : Fin (n+1)) (u : HChartSpace n) :
    coord j (projPt (lift j u)) = u := by
  funext i
  have hj : lift j u j ≠ 0 := by simp [lift]
  rw [coord_proj _ (lift_ne j u) hj]
  simp [lift]

lemma chart_image (j : Fin (n+1)) :
    (fun u => projPt (lift j u)) '' univ = ambient n ∩ patch j := by
  ext y
  constructor
  · rintro ⟨u,_,rfl⟩
    refine ⟨⟨_,lift_ne j u,rfl⟩,?_⟩
    exact mt (diag_zero (lift_ne j u) j).mp (by simp [lift])
  rintro ⟨⟨z,nz,rfl⟩,h⟩
  have hj : z j ≠ 0 := mt (diag_zero nz j).mpr h
  refine ⟨coord j (projPt z),mem_univ _,?_⟩
  have eq : lift j (coord j (projPt z)) = (z j)⁻¹ • z := by
    apply funext
    rw [Fin.forall_iff_succAbove j]
    constructor
    · simp [lift,hj]
    intro t
    rw [Pi.smul_apply,smul_eq_mul,lift,Fin.insertNth_apply_succAbove,coord_proj _ nz hj]
    rw [div_eq_mul_inv,mul_comm]
  change projPt (lift j (coord j (projPt z))) = _
  rw [eq,projPt_smul _ (inv_ne_zero hj)]

lemma contains (n : ℕ) : projPt (1 : Vec n) ∈ ambient n :=
  ⟨1,one_ne_zero,rfl⟩

lemma first {x : HSpace n} (hx : x ∈ ambient n) : ∃ j, x ∈ patch j := by
  obtain ⟨z,nz,rfl⟩ := hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  exact ⟨j,mt (diag_zero nz j).mp hj⟩

lemma connected (n : ℕ) : IsConnected (ambient n) := by
  refine ⟨⟨_,contains n⟩,?_⟩
  have all : ambient n = ⋃ j : Fin (n+1), ambient n ∩ patch j := by
    ext y
    exact ⟨fun h => (first h).elim (fun j hj => mem_iUnion.mpr ⟨j,h,hj⟩),
      fun h => (mem_iUnion.mp h).elim (fun _ hj => hj.1)⟩
  rw [all]
  apply isPreconnected_iUnion
  · exact ⟨_,mem_iInter.mpr fun j =>
      ⟨contains n,mt (diag_zero (show (1 : Vec n) ≠ 0 from one_ne_zero) j).mp (by simp)⟩⟩
  intro j
  rw [← chart_image]
  exact (isConnected_univ.image _ (fun u hu =>
    (Segre.hol_differentiable (hol j) hu).continuousAt.continuousWithinAt)).isPreconnected

lemma coord_diff {j : Fin (n+1)} {y : HSpace n} (h : y ∈ patch j) :
    DifferentiableAt ℝ (coord j) y := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [coord,div_eq_mul_inv]
  have d : DifferentiableAt ℝ (fun w : HSpace n => w (j,j)) y := by fun_prop
  exact DifferentiableAt.fun_mul (by fun_prop) (d.inv h)

lemma inject (j : Fin (n+1)) (u : HChartSpace n) :
    Function.Injective (fderiv ℝ (fun v => projPt (lift j v)) u) := by
  let g := fun v => projPt (lift j v)
  have img : g u ∈ patch j :=
    (show g u ∈ ambient n ∩ patch j by rw [← chart_image]; exact ⟨u,mem_univ _,rfl⟩).2
  have eq : coord j ∘ g = id := funext (coord_left j)
  have diff : DifferentiableAt ℝ g u := Segre.hol_differentiable (hol j) (mem_univ u)
  have h := congrArg (fun f => fderiv ℝ f u) eq
  rw [fderiv_comp u (coord_diff img) diff,fderiv_id] at h
  intro v w he
  have same := congrArg (fderiv ℝ (coord j) (g u)) he
  exact (DFunLike.congr_fun h v).symm.trans (same.trans (DFunLike.congr_fun h w))

theorem smooth_ambient (n : ℕ) : SmoothProj n n (ambient n) := by
  refine ⟨alg_ambient n,connected n,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := first hx
  refine ⟨univ,patch j,lift j,coord j,hol j,?_,hj,chart_image j,?_,
    fun u _ => coord_left j u,fun u _ => inject j u⟩
  · exact isOpen_ne_fun (continuous_apply _) continuous_const
  exact fun y hy => (coord_diff hy.2).continuousAt.continuousWithinAt
end Route04.Full
end

noncomputable section
namespace Route04.Prism
section
open scoped BigOperators
variable {j : ℕ}
/- H3PrismIndices -/
/-!
## An elementary signed prism

On the ith simplex duplicate vertex i. Its two middle faces differ by
the time switch at that vertex. Every other face corresponds to one
simplex of one side prism. The side permutation is an involution.
-/
def time (i : Fin (j+1)) (a : Fin (j+2)) : Fin 2 := if a.val ≤ i.val then 0 else 1
def cutTime (i : Fin (j+2)) (a : Fin (j+1)) : Fin 2 := if a.val < i.val then 0 else 1
def side (i : Fin (j+1)) (l : Fin j) : Fin (j+2) := i.castSucc.succAbove (i.succAbove l)

lemma succ_val (p : Fin (j+1)) (i : Fin j) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i h,if_pos h,Fin.val_castSucc]
  · have nh : ¬ i.castSucc < p := h
    rw [Fin.succAbove,if_neg nh,if_neg h,Fin.val_succ]

lemma pred_val (p : Fin j) (i : Fin (j+1)) :
    (p.predAbove i).val = if p.val < i.val then i.val-1 else i.val := by
  by_cases h : p.val < i.val
  · rw [Fin.predAbove_of_castSucc_lt p i h,if_pos h,Fin.val_pred]
  · have le : i ≤ p.castSucc := le_of_not_gt h
    rw [Fin.predAbove_of_le_castSucc p i le,if_neg h]
    rfl

lemma mid_left (i : Fin (j+1)) : i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

lemma mid_right (i : Fin (j+1)) : i.predAbove ∘ i.succ.succAbove = id := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,id_eq,pred_val,succ_val,Fin.val_succ]
  split_ifs <;> omega

lemma time_left (i : Fin (j+1)) : time i ∘ i.castSucc.succAbove = cutTime i.castSucc := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

lemma time_right (i : Fin (j+1)) : time i ∘ i.succ.succAbove = cutTime i.succ := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma side_val (i : Fin (j+1)) (l : Fin j) :
    (side i l).val = if l.val < i.val then l.val else l.val + 2 := by
  simp only [side,succ_val,Fin.val_castSucc]
  split_ifs <;> omega

lemma side_sign (i : Fin (j+1)) (l : Fin j) :
    i.val + (side i l).val = (i.succAbove l).val + (l.predAbove i).val + 1 := by
  simp only [side_val,succ_val,pred_val]
  split_ifs <;> omega

lemma side_space (i : Fin (j+2)) (l : Fin (j+1)) :
    i.predAbove ∘ (side i l).succAbove =
      (i.succAbove l).succAbove ∘ (l.predAbove i).predAbove := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,pred_val,succ_val,side_val]
  split_ifs <;> omega

lemma side_time (i : Fin (j+2)) (l : Fin (j+1)) :
    time i ∘ (side i l).succAbove = time (l.predAbove i) := by
  funext a
  simp only [Function.comp_apply,time,pred_val,succ_val,side_val]
  split_ifs <;> first | rfl | omega

def swapSide (p : Fin (j+1) × Fin j) : Fin (j+1) × Fin j :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

lemma involution : Function.Involutive (swapSide (j := j)) := by
  rintro ⟨i,l⟩
  exact Prod.ext (Fin.succAbove_succAbove_predAbove i l) (Fin.predAbove_predAbove_succAbove i l)

lemma sign_mid (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.val) = 1 := by
  rw [← two_mul,pow_mul,neg_one_sq,one_pow]

lemma sign_next (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.succ.val) = -1 := by
  rw [Fin.val_succ,← add_assoc,pow_succ,sign_mid,one_mul]

lemma signed_side (i : Fin (j+1)) (l : Fin j) :
    (-1:ℚ)^(i.val+(side i l).val) =
      -((-1:ℚ)^((i.succAbove l).val+(l.predAbove i).val)) := by
  rw [side_sign,pow_succ,mul_neg_one]

variable {A : Type} [AddCommGroup A]

theorem sum_middle (P : Fin (j+2) → A) :
    (∑ i : Fin (j+1), (P i.castSucc - P i.succ)) = P 0 - P (Fin.last (j+1)) := by
  have e : P 0 + ∑ i : Fin (j+1), P i.succ =
      (∑ i : Fin (j+1), P i.castSucc) + P (Fin.last (j+1)) :=
    (Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using e.symm

theorem sum_prism (F : Fin (j+1) → Fin (j+2) → A)
    (P : Fin (j+2) → A) (G : Fin (j+1) → Fin j → A)
    (left : ∀ i, F i i.castSucc = P i.castSucc)
    (right : ∀ i, F i i.succ = -P i.succ)
    (sides : ∀ i l, F i (side i l) = - G (i.succAbove l) (l.predAbove i)) :
    (∑ i, ∑ a, F i a) = P 0 - P (Fin.last (j+1)) - ∑ k, ∑ l, G k l := by
  have each (i : Fin (j+1)) :
      (∑ a, F i a) = (P i.castSucc - P i.succ) - ∑ l, G (i.succAbove l) (l.predAbove i) := by
    rw [Fin.sum_univ_succAbove _ i.castSucc,left,
      Fin.sum_univ_succAbove _ i,Fin.succAbove_castSucc_of_le i i le_rfl,right]
    have h (l : Fin j) : F i (i.castSucc.succAbove (i.succAbove l)) =
        - G (i.succAbove l) (l.predAbove i) := sides i l
    simp only [h,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc]
  have reindex : (∑ i : Fin (j+1), ∑ l : Fin j, G (i.succAbove l) (l.predAbove i)) = ∑ k, ∑ l, G k l := by
    let f := fun p : Fin (j+1) × Fin j => G p.1 p.2
    have h := Equiv.sum_comp (involution (j := j)).toPerm f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    exact h
  simp_rw [each]
  rw [Finset.sum_sub_distrib,sum_middle,reindex]
end
section
open OMA.S_wp_hodge_conjecture
section
open scoped Classical BigOperators Topology
variable {E : Type} [TopologicalSpace E] {j q : ℕ}
/- H3PrismPath -/
/-!
## A prism on the actual set of allowed simplices

We require continuity only along the permitted range. This covers a
rational projective contraction with a base locus disjoint from the chain.
-/
structure Motion (E : Type) [TopologicalSpace E] where
  domain : Set E
  move : ℝ × E → E
  continuous : ∀ r, ∀ x ∈ domain, ContinuousAt move (r,x)
  start : ∀ x ∈ domain, move (0,x) = x

variable (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)

def target (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain) : Simplex j E :=
  ⟨fun v => H.move (1,s v),continuous_iff_continuousAt.mpr fun t =>
    (H.continuous 1 _ (hs t)).comp (f := fun x => ((1:ℝ),s x)) (x := t)
      (continuousAt_const.prodMk s.continuous.continuousAt)⟩

def walk (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (π : Fin (q+1) → Fin (j+1)) (τ : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => H.move (((_root_.stdSimplex.map τ t).val 1),s (_root_.stdSimplex.map π t)), by
    have a : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map τ t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) τ))
    have b := s.continuous.comp (_root_.stdSimplex.continuous_map (S := ℝ) π)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (H.continuous _ _ (hs _)).comp
      (f := fun x => ((_root_.stdSimplex.map τ x).val 1,s (_root_.stdSimplex.map π x)))
      (x := t) (a.prodMk b).continuousAt⟩

def piece (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+1)) : Simplex (j+1) E :=
  walk H s hs i.predAbove (time i)

def middle (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) : Simplex j E := walk H s hs id (cutTime i)

lemma face_piece (i : Fin (j+1)) (a : Fin (j+2)) :
    simplexFace (piece H s hs i) a =
      walk H s hs (i.predAbove ∘ a.succAbove) (time i ∘ a.succAbove) := by
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

lemma face_left (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.castSucc = middle H s hs i.castSucc := by
  rw [face_piece,mid_left,time_left]
  rfl

lemma face_right (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.succ = middle H s hs i.succ := by
  rw [face_piece,mid_right,time_right]
  rfl

lemma inside_face {s : Simplex (j+1) E} {D : Set E} (inside : ∀ t, s t ∈ D)
    (i : Fin (j+2)) : ∀ t, simplexFace s i t ∈ D :=
  fun _ => inside _

lemma face_side (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) (l : Fin (j+1)) :
    simplexFace (piece H s hs i) (side i l) =
      piece H (simplexFace s (i.succAbove l)) (inside_face hs _) (l.predAbove i) := by
  rw [face_piece,side_space,side_time]
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

/-- The endpoint mass computation is also used by @William7743 in the
H2 candidate, W863NaturalCylinder.constant_mass, lines 2133–2137. -/
private lemma mass (a : Fin 2) (v : BarySimplex j) :
    (_root_.stdSimplex.map (fun _ : Fin (j+1) => a) v).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => a) v.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases eq : a = 1 <;> simp [eq,v.property.2]

lemma first : middle H s hs 0 = target H s hs := by
  have eq : cutTime (0 : Fin (j+2)) = fun _ => 1 := by funext i; simp [cutTime]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,target,ContinuousMap.coe_mk,eq,mass,if_true,_root_.stdSimplex.map_id_apply]

lemma last : middle H s hs (Fin.last (j+1)) = s := by
  have eq : cutTime (Fin.last (j+1)) = fun _ => 0 := by
    funext i
    simp only [cutTime,Fin.val_last,if_pos i.isLt]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,ContinuousMap.coe_mk,eq,mass,if_neg (by decide : (0:Fin 2) ≠ 1),
    _root_.stdSimplex.map_id_apply,H.start _ (hs t)]

lemma target_face (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain) (i : Fin (j+2)) :
    simplexFace (target H s hs) i = target H (simplexFace s i) (inside_face hs i) := rfl
end
section
open scoped BigOperators Classical
variable {E : Type} [TopologicalSpace E] {j : ℕ} (H : Motion E)
/- H3PrismChain -/
/-!
## A supported singular homotopy formula

Simplices outside the domain receive arbitrary zero images. Faces of
each allowed simplex stay in the domain, so the formula on chains in the
domain is unaffected by that choice.
-/
def point (s : Simplex j E) : Chain j E := Finsupp.single s 1

def send (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then point (target H s h) else 0

def prism (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then
      ∑ i : Fin (j+1), (-1:ℚ)^i.val • point (piece H s h i)
    else 0

lemma send_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    send H j (point s) = point (target H s hs) := by
  rw [send,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma prism_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    prism H j (point s) = ∑ i, (-1:ℚ)^i.val • point (piece H s hs i) := by
  rw [prism,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma boundary_point (s : Simplex (j+1) E) :
    boundary j (point s) = ∑ i, (-1:ℚ)^i.val • point (simplexFace s i) := by
  simp only [point,boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

lemma send_boundary_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary j (send H (j+1) (point s)) = send H j (boundary j (point s)) := by
  rw [send_point H hs,boundary_point,boundary_point,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,send_point H (inside_face hs i),target_face]

lemma boundary_point_formula (s : Simplex j E) (hs : ∀ x, s x ∈ H.domain)
    (G : Fin (j+1) → Fin j → Chain j E)
    (sides : ∀ i l, (-1:ℚ)^(i.val+(side i l).val) •
       point (simplexFace (piece H s hs i) (side i l)) = - G (i.succAbove l) (l.predAbove i)) :
    boundary j (prism H j (point s)) =
      send H j (point s) - point s - ∑ k, ∑ l, G k l := by
  let F := fun (i : Fin (j+1)) (a : Fin (j+2)) => (-1:ℚ)^(i.val+a.val) •
    point (simplexFace (piece H s hs i) a)
  let P := fun k => point (middle H s hs k)
  have left (i) : F i i.castSucc = P i.castSucc := by
    dsimp only [F,P]
    rw [Fin.val_castSucc,sign_mid,one_smul,face_left]
  have right (i) : F i i.succ = -P i.succ := by
    dsimp only [F,P]
    rw [sign_next,neg_one_smul,face_right]
  have h := sum_prism F P G left right sides
  have hp : P 0 = point (target H s hs) := congrArg point (first H s hs)
  have he : P (Fin.last (j+1)) = point s := congrArg point (last H s hs)
  rw [hp,he] at h
  rw [prism_point H hs,map_sum,send_point H hs]
  simp only [map_smul,boundary_point,Finset.smul_sum,smul_smul,← pow_add]
  exact h

lemma prism_zero_point (s : Simplex 0 E) (hs : ∀ x, s x ∈ H.domain) :
    boundary 0 (prism H 0 (point s)) = send H 0 (point s) - point s := by
  simpa using boundary_point_formula H s hs (fun _ _ => 0)
    (fun _ l => Fin.elim0 l)

lemma prism_succ_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary (j+1) (prism H (j+1) (point s)) =
      send H (j+1) (point s) - point s - prism H j (boundary j (point s)) := by
  let G := fun (k : Fin (j+2)) (l : Fin (j+1)) =>
    (-1:ℚ)^(k.val+l.val) • point (piece H (simplexFace s k) (inside_face hs k) l)
  have sides (i : Fin (j+2)) (l : Fin (j+1)) :
      (-1:ℚ)^(i.val+(side i l).val) • point (simplexFace (piece H s hs i) (side i l)) =
        - G (i.succAbove l) (l.predAbove i) := by
    dsimp only [G]
    rw [signed_side,neg_smul,face_side]
  rw [boundary_point_formula H s hs G sides,boundary_point,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,prism_point H (inside_face hs k),Finset.smul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [smul_smul,← pow_add])

lemma expand (c : Chain j E) :
    (∑ s ∈ c.support, c s • point s) = c := by
  simp only [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single c

lemma on_chain {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ H.domain) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn H.domain c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma send_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    IsCycle (send H j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    have h : boundary j (send H (j+1) c) = send H j (boundary j c) :=
      on_chain H ((boundary j).comp (send H (j+1))) ((send H j).comp (boundary j))
        (send_boundary_point H) hc
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [h,zc,map_zero]

lemma boundary_prism {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    boundary j (prism H j c) = send H j c - c := by
  cases j with
  | zero =>
    exact on_chain H ((boundary 0).comp (prism H 0)) (send H 0 - LinearMap.id)
      (prism_zero_point H) hc
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) = send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) hc
    change boundary j c = 0 at zc
    rwa [zc,map_zero,sub_zero] at h
end
section
open scoped Classical BigOperators
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E} (H : Motion E)
/- H3PrismSupport -/
/-! The projected cycle and the signed filling stay in their respective supports. -/
def allowed (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ x, s x ∈ X}

lemma allowed_iff {c : Chain j E} : c ∈ allowed j X ↔ ChainIn X c := by
  rw [allowed,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h _ hs => h _ (Finsupp.mem_support_iff.mp hs)⟩

lemma point_allowed {s : Simplex j E} (inside : ∀ x, s x ∈ X) : point s ∈ allowed j X :=
  Finsupp.single_mem_supported ℚ 1 inside

lemma send_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) : ChainIn Y (send H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,send_point H h]
  exact Submodule.smul_mem _ _ (point_allowed fun x => toY _ (h x))

lemma prism_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X) : ChainIn X (-prism H j c) := by
  apply allowed_iff.mp
  apply Submodule.neg_mem
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun x => toX _ _ (h _))

theorem move_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) :
    ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - a :=
  ⟨send H j c,send_inside H hc toY,send_cycle H hc zc,-prism H j c,
    prism_inside H hc toX,by rw [map_neg,boundary_prism H hc zc,neg_sub]⟩
end
end
end Route04.Prism
end

noncomputable section
namespace Route04.Prism
open OMA.S_wp_hodge_conjecture Function Set
open scoped Classical BigOperators Topology
variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {X : Set E} {Y : Set F} {j : ℕ}
/- H3GraphPrism -/
/-!
## A homotopy with different source and target

Use the graph of the first map in the product. Only values on the
allowed set need agree with the global maps, and the motion only
needs to be continuous at points above that set.
-/
def act (j : ℕ) (f : C(E,F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j E => f.comp v)

lemma act_point (f : C(E,F)) (v : Simplex j E) : act j f (point v) = point (f.comp v) := by
  rw [act,point,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

lemma act_eq {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ X) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn X c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma act_boundary (f : C(E,F)) (b : Chain (j+1) E) :
    boundary j (act (j+1) f b) = act j f (boundary j b) := by
  refine act_eq ((boundary j).comp (act (j+1) f)) ((act j f).comp (boundary j))
    ?_ (show ChainIn univ b from fun _ _ _ => mem_univ _)
  intro s _
  simp only [LinearMap.comp_apply,act_point,boundary_point,map_sum,map_smul]
  rfl

lemma act_in {f : C(E,F)} (h : MapsTo f X Y) {c : Chain j E} (hc : ChainIn X c) :
    ChainIn Y (act j f c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,act_point]
  exact Submodule.smul_mem _ _ (point_allowed fun x => h (hc s (Finsupp.mem_support_iff.mp hs) x))

lemma act_cycle (f : C(E,F)) {c : Chain j E} (zc : IsCycle c) : IsCycle (act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [act_boundary,zc,map_zero]

lemma act_comp (f : C(E,F)) (g : C(F,G)) (a : C(E,G)) (e : ∀ x ∈ X, g (f x) = a x)
    {c : Chain j E} (hc : ChainIn X c) : act j g (act j f c) = act j a c := by
  refine act_eq ((act j g).comp (act j f)) (act j a) ?_ hc
  intro s h
  simp only [LinearMap.comp_apply,act_point]
  exact congrArg point (ContinuousMap.ext fun x => e _ (h x))

theorem graph_prism (f g : C(E,F)) (H : ℝ × E → F)
    (cont : ∀ t, ∀ x ∈ X, ContinuousAt H (t,x))
    (start : ∀ x ∈ X, H (0,x) = f x) (stop : ∀ x ∈ X, H (1,x) = g x)
    (sendY : ∀ t, ∀ x ∈ X, H (t,x) ∈ Y)
    {c : Chain j E} (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ b : Chain (j+1) F, ChainIn Y b ∧ boundary j b = act j f c - act j g c := by
  let h : C(E,E × F) := ⟨fun x => (x,f x),continuous_id.prodMk f.continuous⟩
  let π : C(E × F,F) := ⟨Prod.snd, continuous_snd⟩
  let K : Motion (E × F) := {
    domain := h '' X
    move := fun p => (p.2.1,H (p.1,p.2.1))
    continuous := by
      rintro t _ ⟨x,hx,rfl⟩
      exact continuous_snd.fst.continuousAt.prodMk
        ((cont t _ hx).comp (f:=fun p : ℝ × E × F => (p.1,p.2.1))
          (x:=(t,h x)) (continuous_fst.prodMk continuous_snd.fst).continuousAt)
    start := by
      rintro _ ⟨x,hx,rfl⟩
      exact Prod.ext rfl (start x hx) }
  have into : ChainIn K.domain (act j h c) := act_in (mapsTo_image h X) hc
  have mov (t) (z) (hz : z ∈ K.domain) : K.move (t,z) ∈ π ⁻¹' Y := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact sendY t x hx
  have end_eq : act j π (send K j (act j h c)) = act j g c := by
    refine act_eq ((act j π).comp ((send K j).comp (act j h))) (act j g) ?_ hc
    intro s hs
    have im (x) : (h.comp s) x ∈ K.domain := ⟨_,hs x,rfl⟩
    simp only [LinearMap.comp_apply,act_point,send_point K im]
    exact congrArg point (ContinuousMap.ext fun x => stop _ (hs x))
  refine ⟨act (j+1) π (-prism K j (act j h c)),act_in (mapsTo_preimage π Y)
    (prism_inside K into mov),?_⟩
  rw [act_boundary,map_neg,boundary_prism K into (act_cycle _ zc),neg_sub,map_sub,
    end_eq,act_comp h π f (fun _ _ => rfl) hc]
end Route04.Prism
end

noncomputable section
namespace Route04.Weighted

section
open OMA.S_wp_hodge_conjecture Prism Set
open scoped Classical
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {j n k : ℕ} {a b c : Chain j E}
/- H3Fill -/
/-!
## Literal fillings and their elementary operations
-/
def Fills (X : Set E) (c : Chain j E) := ∃ b, ChainIn X b ∧ boundary j b = c

lemma Fills.zero (X : Set E) (j : ℕ) : Fills X (0 : Chain j E) :=
  ⟨0,allowed_iff.mp (Submodule.zero_mem _),map_zero _⟩

lemma Fills.add (ha : Fills X a) (hb : Fills X b) : Fills X (a+b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u+v,allowed_iff.mp (Submodule.add_mem _ (allowed_iff.mpr hu) (allowed_iff.mpr hv)),
    map_add _ _ _⟩

lemma Fills.neg (ha : Fills X a) : Fills X (-a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨-u,allowed_iff.mp (Submodule.neg_mem _ (allowed_iff.mpr hu)),map_neg _ _⟩

lemma Fills.scale (ha : Fills X a) (t : ℚ) : Fills X (t • a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨t • u,allowed_iff.mp (Submodule.smul_mem _ _ (allowed_iff.mpr hu)),map_smul _ _ _⟩

lemma Fills.act {f : C(E,F)} (ha : Fills X a) (map : MapsTo f X Y) :
    Fills Y (Prism.act j f a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨_,act_in map hu,act_boundary f _⟩

lemma Fills.symm (ha : Fills X (a-b)) : Fills X (b-a) := by
  simpa only [neg_sub] using ha.neg

lemma Fills.trans (ha : Fills X (a-b)) (hb : Fills X (b-c)) : Fills X (a-c) := by
  rw [show a-c = (a-b) + (b-c) by abel]
  exact ha.add hb

lemma Fills.of_diff (ha : Fills X (a-b)) (hb : Fills X b) : Fills X a := by
  simpa only [sub_add_cancel] using ha.add hb

end
end Route04.Weighted
end

noncomputable section
namespace Route04.MV
open OMA.S_wp_hodge_conjecture Set Prism Weighted
open VerifiedStokes.W863RegisteredSubdivision VerifiedStokes.W863SmallChains
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators
section
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y Z U V : Set E}
    {a b : Chain j E}
/- H3MVSplit -/
/-!
## Two-set subdivision preserving an additional carrier

A chain on Z is split into chains on Z ∩ U and Z ∩ V. Only the
simplices of the input chain need to be covered.
-/
lemma enlarge (h : ChainIn X a) (sub : X ⊆ Y) : ChainIn Y a :=
  fun s hs t => sub (h s hs t)

lemma overlap (h : ChainIn X a) (g : ChainIn Y a) : ChainIn (X ∩ Y) a :=
  fun s hs t => ⟨h s hs t,g s hs t⟩

lemma plus (h : ChainIn X a) (g : ChainIn X b) : ChainIn X (a+b) :=
  allowed_iff.mp (Submodule.add_mem _ (allowed_iff.mpr h) (allowed_iff.mpr g))

lemma minus (h : ChainIn X a) (g : ChainIn X b) : ChainIn X (a-b) :=
  allowed_iff.mp (Submodule.sub_mem _ (allowed_iff.mpr h) (allowed_iff.mpr g))

lemma negative (h : ChainIn X a) : ChainIn X (-a) :=
  allowed_iff.mp (Submodule.neg_mem _ (allowed_iff.mpr h))

lemma edge {u : Chain (j+1) E} (hu : ChainIn X u) : ChainIn X (boundary j u) := by
  apply allowed_iff.mp
  rw [← expand u,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,boundary_point]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun _ => hu s (Finsupp.mem_support_iff.mp hs) _)

lemma split (h : ∀ s ∈ a.support, (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ c d, ChainIn U c ∧ ChainIn V d ∧ a = c+d := by
  have h' : a ∈ allowed j U ⊔ allowed j V := by
    unfold allowed
    rw [← Finsupp.supported_union, Finsupp.mem_supported]
    exact fun _ hs => h _ hs
  obtain ⟨c,hc,d,hd,e⟩ := Submodule.mem_sup.mp h'
  exact ⟨c,d,allowed_iff.mp hc,allowed_iff.mp hd,e.symm⟩

lemma eventually_split (ha : ChainIn Z a) (hu : IsOpen U) (hv : IsOpen V)
    (cov : Z ⊆ U ∪ V) :
    ∃ m : ℕ, ∀ q ≥ m, ∃ c d, ChainIn (Z ∩ U) c ∧ ChainIn (Z ∩ V) d ∧
      ((subdivision j)^[q]) a = c+d := by
  let O : Bool → Set E := fun b => if b then U else V
  have opened : ∀ i, IsOpen (O i) := by rintro (_|_); exact hv; exact hu
  have cover : ∀ s ∈ a.support, ∀ t, ∃ i, s t ∈ O i := by
    intro s hs t
    rcases cov (ha s (Finsupp.mem_support_iff.mp hs) t) with u|v
    · exact ⟨true,u⟩
    exact ⟨false,v⟩
  obtain ⟨m,h⟩ := eventually_subordinate a O opened cover
  refine ⟨m,fun q mq => split ?_⟩
  intro s hs
  have inz := iterate_inside q a ha s (Finsupp.mem_support_iff.mp hs)
  obtain ⟨i,hi⟩ := (mem_small O _).mp (h q mq) s hs
  cases i with
  | false => exact Or.inr fun t => ⟨inz t,hi t⟩
  | true => exact Or.inl fun t => ⟨inz t,hi t⟩
end
section
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Z U V : Set E}
/- H3MVConnect -/
/-!
## The connecting homomorphism with a prescribed representative

If a+b is a cycle and homologous to a cycle on Z, then the boundary
of a has a homologous representative on Z ∩ U ∩ V. The comparison
itself lives in X ∩ U ∩ V. This allows a second connecting step.
-/
lemma sub_boundary (q : ℕ) (c : Chain (j+1) E) :
    boundary j (((subdivision (j+1))^[q]) c) =
      ((subdivision j)^[q]) (boundary j c) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',boundary_subdivision,ih,Function.iterate_succ_apply']
end
end Route04.MV
end

noncomputable section
namespace Route04.PD
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section
/- H3PDRel -/
def Border (U : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  match j, c with
  | 0, _ => True
  | j+1, a => ChainIn U (boundary j a)

structure Rel (X U : Set E) (c : Chain j E) : Prop where
  inside : ChainIn X c
  edge : Border U c

def Bounds (X U : Set E) (c : Chain j E) : Prop :=
  ∃ d, ChainIn X d ∧ ChainIn U (c - boundary j d)

def Vanishes (j : ℕ) (X U : Set E) : Prop :=
  ∀ c : Chain j E, Rel X U c → Bounds X U c

def Elementary (m : ℕ) (X U : Set E) : Prop :=
  (∀ j, j ≠ m → Vanishes j X U) ∧
  ∃ a : Chain m E, Rel X U a ∧ ¬ Bounds X U a ∧
    ∀ b : Chain m E, Rel X U b → ∃ r : ℚ, Bounds X U (b - r • a)

lemma scale (r : ℚ) (h : ChainIn X c) : ChainIn X (r • c) :=
  allowed_iff.mp (Submodule.smul_mem _ r (allowed_iff.mpr h))

lemma nil (X : Set E) (j : ℕ) : ChainIn X (0 : Chain j E) :=
  allowed_iff.mp (Submodule.zero_mem _)

lemma every (c : Chain j E) : ChainIn univ c := fun _ _ _ => mem_univ _

lemma inside_empty : ChainIn ∅ c ↔ c = 0 := by
  constructor
  · intro h
    ext s
    change c s = 0
    by_contra ne
    exact h s ne (_root_.stdSimplex.vertex 0)
  · rintro rfl; exact nil _ _

lemma zero_border (h : IsCycle c) : Border U c := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j c)
    change boundary j c = 0 at h
    rw [h]; exact nil _ _

lemma supported (h : ChainIn U c) : Border U c := by
  cases j with
  | zero => trivial
  | succ j => exact MV.edge h

lemma Border.enlarge (h : Border U c) (e : U ⊆ V) : Border V c := by
  cases j with
  | zero => trivial
  | succ j => exact MV.enlarge (show ChainIn U (boundary j c) from h) e

lemma Border.sub (h : Border U a) (g : Border U b) : Border U (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j (a-b))
    rw [map_sub]
    exact minus h g

lemma Border.scale (r : ℚ) (h : Border U a) : Border U (r • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j (r • a))
    rw [map_smul]
    exact PD.scale _ h

lemma Rel.enlarge (h : Rel X U c) (e : X ⊆ Y) (f : U ⊆ V) : Rel Y V c :=
  ⟨MV.enlarge h.inside e,h.edge.enlarge f⟩

lemma Rel.sub (h : Rel X U a) (g : Rel X U b) : Rel X U (a-b) :=
  ⟨minus h.inside g.inside,h.edge.sub g.edge⟩

lemma Rel.scale (r : ℚ) (h : Rel X U a) : Rel X U (r • a) :=
  ⟨PD.scale r h.inside,h.edge.scale r⟩

lemma Rel.iff_empty : Rel X ∅ c ↔ ChainIn X c ∧ IsCycle c := by
  constructor
  · intro z
    refine ⟨z.inside,?_⟩
    cases j with
    | zero => trivial
    | succ j => exact inside_empty.mp (show ChainIn ∅ (boundary j c) from z.edge)
  · exact fun h => ⟨h.1,zero_border h.2⟩

lemma Rel.at_univ (h : Border U a) : Rel univ U a := ⟨every _,h⟩
end
section
/- H3PDBounds -/
namespace Bounds

lemma mono (h : Bounds X U c) (e : X ⊆ Y) (f : U ⊆ V) : Bounds Y V c := by
  obtain ⟨d,i,z⟩ := h
  exact ⟨_,enlarge i e,enlarge z f⟩

lemma of_chain (h : ChainIn U c) : Bounds X U c :=
  ⟨0,nil _ _,by simpa using h⟩

lemma of_fills (h : Fills X c) : Bounds X U c := by
  obtain ⟨d,i,rfl⟩ := h
  exact ⟨d,i,by rw [sub_self]; exact nil _ _⟩

lemma iff_empty : Bounds X ∅ c ↔ Fills X c := by
  refine ⟨?_,of_fills⟩
  rintro ⟨d,i,z⟩
  exact ⟨d,i,(sub_eq_zero.mp (inside_empty.mp z)).symm⟩

lemma add (h : Bounds X U a) (g : Bounds X U b) : Bounds X U (a+b) := by
  obtain ⟨d,i,y⟩ := h
  obtain ⟨e,l,z⟩ := g
  refine ⟨_,plus i l,?_⟩
  rw [map_add,show a+b-(boundary j d+boundary j e)=a-boundary j d+(b-boundary j e) by abel]
  exact plus y z

lemma sub (h : Bounds X U a) (g : Bounds X U b) : Bounds X U (a-b) := by
  obtain ⟨d,i,y⟩ := h
  obtain ⟨e,l,z⟩ := g
  refine ⟨_,minus i l,?_⟩
  rw [map_sub,show a-b-(boundary j d-boundary j e)=a-boundary j d-(b-boundary j e) by abel]
  exact minus y z

lemma scale (r : ℚ) (h : Bounds X U c) : Bounds X U (r • c) := by
  obtain ⟨d,i,y⟩ := h
  refine ⟨_,PD.scale r i,?_⟩
  rw [map_smul,← smul_sub]
  exact PD.scale r y

lemma neg (h : Bounds X U c) : Bounds X U (-c) := by simpa using h.scale (-1)

lemma symm (h : Bounds X U (a-b)) : Bounds X U (b-a) := by simpa using h.neg

lemma trans (h : Bounds X U (a-b)) (g : Bounds X U (b-c)) : Bounds X U (a-c) := by
  rw [show a-c=(a-b)+(b-c) by abel]
  exact h.add g

lemma of_diff (h : Bounds X U (a-b)) (g : Bounds X U b) : Bounds X U a := by
  simpa using h.add g

lemma rel (h : Bounds X U c) (sub : U ⊆ X) : Rel X U c := by
  obtain ⟨d,i,y⟩ := h
  have z := (supported y).sub (zero_border (U:=U) (isCycle_boundary j d) |>.scale (-1))
  have t : ChainIn X ((c-boundary j d) + boundary j d) := plus (enlarge y sub) (MV.edge i)
  exact ⟨by simpa using t,by simpa using z⟩

lemma act {f : C(E,F)} {B D : Set F} (h : Bounds X U c)
    (e : MapsTo f X B) (l : MapsTo f U D) : Bounds B D (Prism.act j f c) := by
  obtain ⟨d,i,y⟩ := h
  refine ⟨_,act_in e i,?_⟩
  rw [act_boundary,← map_sub]
  exact act_in l y
end Bounds

lemma Rel.act {f : C(E,F)} {B D : Set F} (h : Rel X U c)
    (e : MapsTo f X B) (l : MapsTo f U D) : Rel B D (Prism.act j f c) := by
  refine ⟨act_in e h.inside,?_⟩
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn D (boundary j _)
    rw [act_boundary]
    exact act_in l h.edge
end
section
/- H3PDBridge -/
abbrev Core (m : ℕ) (X U : Set E) :=
  ∃ a : Chain m E, Rel X U a ∧ ¬ Bounds X U a ∧
    ∀ b : Chain m E, Rel X U b → ∃ r : ℚ, Bounds X U (b - r • a)

lemma Core.any (t : Core j X U) (z : Rel X U c) (nz : ¬ Bounds X U c)
    (h : Rel X U a) : ∃ r : ℚ, Bounds X U (a-r • c) := by
  obtain ⟨v,_,_,sp⟩ := t
  obtain ⟨r,p⟩ := sp c z
  obtain ⟨s,q⟩ := sp a h
  have nr : r ≠ 0 := by
    rintro rfl
    exact nz (by simpa using p)
  have w := p.symm.scale (s / r)
  rw [smul_sub,smul_smul,div_mul_cancel₀ _ nr] at w
  exact ⟨_,q.trans w⟩

structure Bridge (X U : Set E) (j : ℕ) (Y V : Set F) (k : ℕ) where
  R : Chain j E → Chain k F → Prop
  forward : ∀ a, Rel X U a → ∃ b, Rel Y V b ∧ R a b
  back : ∀ b, Rel Y V b → ∃ a, Rel X U a ∧ R a b
  test : ∀ {a b}, R a b → (Bounds X U a ↔ Bounds Y V b)
  linear : ∀ {a b a' b'}, R a b → R a' b' → ∀ r : ℚ, R (a - r • a') (b - r • b')

namespace Bridge
variable {B D : Set F} (t : Bridge X U j B D k)

def flip : Bridge B D k X U j :=
  ⟨fun b a => t.R a b,t.back,t.forward,fun h => (t.test h).symm,fun h g => t.linear h g⟩

include t
theorem core (h : Core j X U) : Core k B D := by
  obtain ⟨a,ha,ne,s⟩ := h
  obtain ⟨b,hb,e⟩ := t.forward _ ha
  refine ⟨b,hb,ne ∘ (t.test e).mpr,?_⟩
  intro b' z
  obtain ⟨a',z',e'⟩ := t.back _ z
  obtain ⟨r,rh⟩ := s _ z'
  exact ⟨r,(t.test (t.linear e' e r)).mp rh⟩

theorem vanish (h : Vanishes j X U) : Vanishes k B D := by
  intro b z
  obtain ⟨a,ha,e⟩ := t.back _ z
  exact (t.test e).mp (h _ ha)
end Bridge

theorem transport {B D : Set F} (t : ∀ j, Bridge X U j B D j)
    (h : Elementary m X U) : Elementary m B D :=
  ⟨fun j r => (t j).vanish (h.1 j r),(t m).core h.2⟩
end
section
open VerifiedStokes.W863RegisteredSubdivision
section
/- H3PDCut -/
def Opened (X U : Set E) : Prop := ∃ O, IsOpen O ∧ U = X ∩ O

lemma Opened.sub (h : Opened X U) : U ⊆ X := by
  obtain ⟨O,_,rfl⟩ := h
  exact inter_subset_left

lemma Opened.abs (h : IsOpen U) : Opened univ U := ⟨U,h,(univ_inter _).symm⟩

lemma Opened.diff (h : IsClosed U) (X : Set E) : Opened X (X \ U) :=
  ⟨Uᶜ,h.isOpen_compl,rfl⟩

def track (l j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  ∑ i ∈ Finset.range l, (correction j).comp (subdivision j ^ i)

lemma track_next (l : ℕ) (c : Chain j E) :
    track (l+1) j c = track l j c + correction j (((subdivision j)^[l]) c) := by
  rw [track,Finset.sum_range_succ,LinearMap.add_apply,LinearMap.comp_apply,Module.End.pow_apply]
  rfl

lemma track_in (l : ℕ) (hc : ChainIn X c) : ChainIn X (track l j c) := by
  induction l with
  | zero => simpa [track] using nil X (j+1)
  | succ l ih =>
    rw [track_next]
    exact plus ih (correction_inside _ (iterate_inside l _ hc))

lemma track_boundary (l : ℕ) (d : Chain (j+1) E) :
    boundary (j+1) (track l (j+1) d) =
      d - ((subdivision (j+1))^[l]) d - track l j (boundary j d) := by
  induction l with
  | zero => simp [track]
  | succ l ih =>
    rw [track_next,map_add,ih,boundary_correction_succ,sub_boundary,track_next,
      Function.iterate_succ_apply']
    abel

lemma subdiv_rel (l : ℕ) (hc : Rel X U c) :
    Bounds X U (c - ((subdivision j)^[l]) c) := by
  refine ⟨_,track_in l hc.inside,?_⟩
  cases j with
  | zero =>
    have h : boundary 0 (track l 0 c) = c - ((subdivision 0)^[l]) c := by
      induction l with
      | zero => simp [track]
      | succ l ih =>
        rw [track_next,map_add,ih,boundary_correction_zero,Function.iterate_succ_apply']
        abel
    rw [h,sub_self]
    exact nil _ _
  | succ j =>
    rw [track_boundary,sub_sub_cancel]
    exact track_in l hc.edge
end
section
/- H3PDExcision -/
lemma cut (hu : Opened X U) (hv : Opened X V) (h : ChainIn (U ∪ V) c) :
    ∃ l : ℕ, ∃ u v, ChainIn U u ∧ ChainIn V v ∧ ((subdivision j)^[l]) c = u + v := by
  obtain ⟨O,p,rfl⟩ := hu
  obtain ⟨P,q,rfl⟩ := hv
  have cover : X ∩ O ∪ X ∩ P ⊆ O ∪ P := union_subset_union inter_subset_right inter_subset_right
  obtain ⟨l,b⟩ := eventually_split h p q cover
  obtain ⟨u,v,iu,iv,e⟩ := b l le_rfl
  have t : X ∩ O ∪ X ∩ P ⊆ X := union_subset inter_subset_left inter_subset_left
  exact ⟨l,u,v,enlarge iu (inter_subset_inter_left _ t),
    enlarge iv (inter_subset_inter_left _ t),e⟩

lemma cut_edge (hu : Opened X U) (hv : Opened X V)
    {d : Chain (j+1) E} (h : ChainIn (U ∪ V) d)
    (ia : ChainIn U a) (ib : ChainIn V b) (e : boundary j d = a - b) :
    ∃ u v, ChainIn U u ∧ ChainIn V v ∧ boundary j d = boundary j u - boundary j v := by
  obtain ⟨l,u,v,iu,iv,r⟩ := cut hu hv h
  refine ⟨_,_,plus iu (track_in l ia),minus (track_in l ib) iv,?_⟩
  have z := boundary_boundary j (track l (j+1) d)
  rw [track_boundary,r,e,map_sub,map_sub,map_sub,map_add,map_sub] at z
  rw [map_add,map_sub]
  linear_combination (norm := abel) z

lemma excise_bounds (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V)
    (ic : ChainIn V c) (h : Bounds X U c) : Bounds V (U ∩ V) c := by
  obtain ⟨d,i,e⟩ := h
  have t : ChainIn (V ∪ U) d := enlarge i (cov.trans (union_comm _ _).subset)
  obtain ⟨v,u,iv,iu,p⟩ := cut_edge hv hu t ic e (by abel)
  refine ⟨v,iv,overlap ?_ (minus ic (MV.edge iv))⟩
  rw [p] at e
  simpa only [show c-(boundary j v-boundary j u)-boundary j u=c-boundary j v by abel]
    using minus e (MV.edge iu)

lemma Rel.small (h : Rel X U c) (i : ChainIn V c) : Rel V (U ∩ V) c := by
  refine ⟨i,?_⟩
  cases j with
  | zero => trivial
  | succ j => exact overlap h.edge (MV.edge i)

lemma excise_rep (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V)
    (h : Rel X U c) :
    ∃ v, Rel V (U ∩ V) v ∧ Bounds X U (c-v) := by
  obtain ⟨l,u,v,iu,iv,e⟩ := cut hu hv (enlarge h.inside cov)
  have z := subdiv_rel l h
  rw [e] at z
  have y : Bounds X U (c-v) := by
    rw [show c-v=c-(u+v)+u by abel]
    exact z.add (Bounds.of_chain iu)
  have s := h.sub (y.rel hu.sub)
  rw [sub_sub_cancel] at s
  exact ⟨v,s.small iv,y⟩
end
end
section
variable {B D : Set F}
/- H3PDMap -/
lemma act_id (c : Chain j E) : act j (ContinuousMap.id E) c = c := by
  refine act_eq (act j (ContinuousMap.id E)) (LinearMap.id) ?_ (every c)
  intro s _
  rw [act_point,LinearMap.id_apply]
  rfl

lemma act_back (f : C(E,F)) (g : C(F,E)) (e : ∀ x ∈ X, g (f x) = x)
    (i : ChainIn X c) : act j g (act j f c) = c :=
  (act_comp f g (ContinuousMap.id E) e i).trans (act_id c)

def mapBridge (f : C(E,F)) (ix : MapsTo f X B) (iu : MapsTo f U D)
    (left : ∀ a : Chain j E, Rel X U a → Bounds B D (act j f a) → Bounds X U a)
    (right : ∀ b : Chain j F, Rel B D b →
      ∃ a, Rel X U a ∧ Bounds B D (b - act j f a)) :
    Bridge X U j B D j where
  R a b := Rel X U a ∧ Bounds B D (b - act j f a)
  forward a z := ⟨_,z.act ix iu,z,Bounds.of_chain (by rw [sub_self]; exact nil _ _)⟩
  back b h := by
    obtain ⟨a,z,x⟩ := right b h
    exact ⟨a,z,z,x⟩
  test := fun h => ⟨fun w => h.2.of_diff (w.act ix iu),fun w => left _ h.1 (h.2.symm.of_diff w)⟩
  linear := by
    rintro a b a' b' ⟨ha,z⟩ ⟨ha',z'⟩ r
    refine ⟨ha.sub (ha'.scale r),?_⟩
    rw [map_sub,map_smul,show b-r • b'-(act j f a-r • act j f a') =
      b-act j f a-r • (b'-act j f a') by rw [smul_sub]; abel]
    exact z.sub (z'.scale r)

def pairBridge (f : C(E,F)) (g : C(F,E))
    (ix : MapsTo f X B) (iu : MapsTo f U D) (ib : MapsTo g B X) (id' : MapsTo g D U)
    (lf : ∀ c : Chain j E, Rel X U c → Bounds X U (c-act j g (act j f c)))
    (rt : ∀ d : Chain j F, Rel B D d → Bounds B D (d-act j f (act j g d))) :
    Bridge X U j B D j :=
  mapBridge f ix iu (fun c z h => (lf c z).of_diff (h.act ib id'))
    (fun d z => ⟨_,z.act ib id',rt d z⟩)

def equivBridge (f : C(E,F)) (g : C(F,E))
    (ix : MapsTo f X B) (iu : MapsTo f U D) (ib : MapsTo g B X) (id' : MapsTo g D U)
    (lf : ∀ x ∈ X, g (f x) = x) (rt : ∀ y ∈ B, f (g y) = y) (j : ℕ) :
    Bridge X U j B D j :=
  pairBridge f g ix iu ib id' (fun c z => Bounds.of_chain
    (by rw [act_back f g lf z.inside,sub_self]; exact nil _ _)) (fun d z => Bounds.of_chain
    (by rw [act_back g f rt z.inside,sub_self]; exact nil _ _))

def excision (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V) (j : ℕ) :
    Bridge V (U ∩ V) j X U j := by
  refine mapBridge (ContinuousMap.id E) hv.sub inter_subset_left ?_ ?_
  · intro a z hx
    rw [act_id] at hx
    exact excise_bounds hu hv cov z.inside hx
  · intro b h
    obtain ⟨a,z,e⟩ := excise_rep hu hv cov h
    exact ⟨a,z,by rwa [act_id]⟩
end
section
/- H3PDNice -/
/-- A compact piece will be chosen inside a chart. All degrees and the
restriction of its unique top class to *any* point are recorded. -/
def Nice (m : ℕ) (X K : Set E) :=
  Elementary m X (X \ K) ∧ ∀ x ∈ K, ∀ c : Chain m E,
    Rel X (X \ K) c → Bounds X (X \ {x}) c → Bounds X (X \ K) c

lemma diff_inter (X Y K : Set E) (sub : Y ⊆ X) : (X \ K) ∩ Y = Y \ K :=
  Set.ext fun z => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩

lemma diff_cov (X : Set E) (s : Z ⊆ Y) : X ⊆ X \ Z ∪ Y := by
  intro x hx
  by_cases hz : x ∈ Z
  · exact Or.inr (s hz)
  exact Or.inl ⟨hx,hz⟩

lemma diff_bounds (hy : Opened X Y) (cl : IsClosed Z) (s : Z ⊆ Y)
    (ic : ChainIn Y c) (h : Bounds X (X \ Z) c) : Bounds Y (Y \ Z) c := by
  have t := excise_bounds (Opened.diff cl X) hy (diff_cov X s) ic h
  rwa [diff_inter X Y Z hy.sub] at t

theorem nice_iff [T1Space E] (hy : Opened X Y) (cl : IsClosed Z) (s : Z ⊆ Y) :
    Nice m X Z ↔ Nice m Y Z := by
  have w : ∀ j, Bridge Y (Y \ Z) j X (X \ Z) j := by
    rw [← diff_inter X Y Z hy.sub]
    exact excision (Opened.diff cl X) hy (diff_cov X s)
  constructor
  · rintro ⟨h,u⟩
    refine ⟨transport (fun j => (w j).flip) h,?_⟩
    intro x hx c z b
    apply diff_bounds hy cl s z.inside
    exact u x hx c (z.enlarge hy.sub (diff_subset_diff_left hy.sub))
      (b.mono hy.sub (diff_subset_diff_left hy.sub))
  · rintro ⟨h,u⟩
    refine ⟨transport w h,?_⟩
    intro x hx c z b
    obtain ⟨a,i,e⟩ := excise_rep (Opened.diff cl X) hy (diff_cov X s) z
    rw [diff_inter X Y Z hy.sub] at i
    have p := e.symm.mono Subset.rfl (diff_subset_diff_right (singleton_subset_iff.mpr hx))
    have t := diff_bounds hy isClosed_singleton (singleton_subset_iff.mpr (s hx))
      i.inside (p.of_diff b)
    exact e.of_diff ((u x hx _ i t).mono hy.sub (diff_subset_diff_left hy.sub))
end
section
/- H3PDMotion -/
lemma prism_in (H : Motion E) (sub : U ⊆ H.domain) (ic : ChainIn U c)
    (into : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ V) : ChainIn V (prism H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have p := ic s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H (fun t => sub (p t))]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun t => into _ _ (p _))

lemma move_relative (H : Motion E) (i : U ⊆ X) (d : X ⊆ H.domain) (z : Rel X U c)
    (ix : ∀ t, ∀ x ∈ X, H.move (t,x) ∈ X)
    (iu : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ U) :
    Bounds X U (send H j c-c) := by
  have inc := enlarge z.inside d
  refine ⟨_,prism_in H d z.inside ix,?_⟩
  cases j with
  | zero =>
    rw [boundary_prism H inc trivial,sub_self]
    exact nil _ _
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) =
        send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) inc
    rw [h,sub_sub_cancel]
    exact prism_in H (i.trans d) z.edge iu

lemma move_map (H : Motion E) {f : C(E,E)}
    (i : U ⊆ X) (d : X ⊆ H.domain) (z : Rel X U c)
    (ix : ∀ t, ∀ x ∈ X, H.move (t,x) ∈ X)
    (iu : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ U)
    (e : ∀ x ∈ X, H.move (1,x) = f x) :
    Bounds X U (c-act j f c) := by
  have cp : send H j c = act j f c := by
    refine act_eq (send H j) (act j f) ?_ z.inside
    intro s hs
    rw [send_point H (fun t => d (hs t)),act_point]
    exact congrArg point (ContinuousMap.ext fun t => e _ (hs t))
  rw [← cp]
  exact (move_relative H i d z ix iu).symm
end
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
/- H3PDSlide -/
def clip01 (t : ℝ) := max 0 (min t 1)

lemma in01 (t : ℝ) : clip01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma straight (f : C(E,E)) (i : U ⊆ X) (z : Rel X U c)
    (ix : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ X, (1-t) • x + t • f x ∈ X)
    (iu : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ U, (1-t) • x + t • f x ∈ U) :
    Bounds X U (c-act j f c) := by
  let H : Motion E := {
    domain := X
    move := fun p => (1-clip01 p.1) • p.2 + clip01 p.1 • f p.2
    continuous := by
      intro t x _
      have h : Continuous clip01 := by unfold clip01; fun_prop
      exact (((continuous_const.sub (h.comp continuous_fst)).smul continuous_snd).add
        ((h.comp continuous_fst).smul (f.continuous.comp continuous_snd))).continuousAt
    start := by intro x _; simp [clip01] }
  apply move_map H i Subset.rfl z (fun t => ix _ (in01 t)) (fun t => iu _ (in01 t))
  intro x _
  simp [H,clip01]

def Ray (U : Set E) (x : E) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U, (1-t) • y + t • x ∈ U

lemma star_kills {x : E} (i : U ⊆ X) (hx : x ∈ U)
    (ix : Ray X x) (iu : Ray U x) (j : ℕ) : Vanishes j X U := by
  intro c z
  apply (straight (ContinuousMap.const E x) i z ix iu).of_diff
  exact Bounds.of_chain (act_in (f:=ContinuousMap.const E x) (fun _ _ => hx) z.inside)

lemma all_star {x : E} (hx : x ∈ U) (iu : Ray U x) (j : ℕ) : Vanishes j univ U :=
  star_kills (subset_univ U) hx (fun _ _ _ _ => mem_univ _) iu j
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
/- H3PDFoot -/
def foot (c : Chain j E) : Set E := ⋃ s ∈ c.support, range s

lemma foot_compact (c : Chain j E) : IsCompact (foot c) :=
  c.support.finite_toSet.isCompact_biUnion (fun s _ => isCompact_range s.continuous)

lemma foot_in (c : Chain j E) : ChainIn (foot c) c :=
  fun s hs t => mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,t,rfl⟩

lemma foot_subset (h : ChainIn X c) : foot c ⊆ X := by
  intro x hx
  obtain ⟨s,hs,t,rfl⟩ := mem_iUnion₂.mp hx
  exact h _ (Finsupp.mem_support_iff.mp hs) t

def rim {j : ℕ} (c : Chain j E) : Set E :=
  match j,c with
  | 0,_ => ∅
  | j+1,d => foot (boundary j d)

lemma rim_compact (c : Chain j E) : IsCompact (rim c) := by
  cases j with
  | zero => exact isCompact_empty
  | succ j => exact foot_compact _

lemma rim_subset (h : Border X c) : rim c ⊆ X := by
  cases j with
  | zero => exact empty_subset _
  | succ j => exact foot_subset (show ChainIn X (boundary j c) from h)

lemma rim_in (c : Chain j E) : Border (rim c) c := by
  cases j with
  | zero => trivial
  | succ j => exact foot_in (boundary j c)

lemma rim_act {f : C(E,F)} {V : Set F} (h : MapsTo f (rim c) V) :
    Border V (act j f c) :=
  ((Rel.at_univ (rim_in c)).act (mapsTo_univ f _) h).edge
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric
variable {x : E} {K : Set E} {r : ℝ}
/- H3PDDilate -/
def stretch (x : E) (r : ℝ) : C(E,E) :=
  ⟨fun y => x + r • (y-x),continuous_const.add
    (continuous_const.smul (continuous_id.sub continuous_const))⟩

lemma outward (h : Convex ℝ K) (hx : x ∈ K) (hr : 1 ≤ r) :
    MapsTo (stretch x r) Kᶜ Kᶜ := by
  intro y hy he
  have pr : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have e : (1-r⁻¹) • x + r⁻¹ • stretch x r y = y := by
    change (1-r⁻¹) • x + r⁻¹ • (x + r • (y-x)) = y
    rw [sub_smul,one_smul,smul_add,inv_smul_smul₀ pr.ne']
    abel
  apply hy
  rw [← e]
  exact h hx he (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) (by positivity) (by ring)

lemma outside_homotopy (h : Convex ℝ K) (hx : x ∈ K) (hr : 1 ≤ r)
    (z : Rel univ Kᶜ c) : Bounds univ Kᶜ (c - act j (stretch x r) c) := by
  refine straight _ (subset_univ _) z (fun _ _ _ _ => mem_univ _) ?_
  intro t ht y hy
  have e : (1-t) • y + t • stretch x r y = stretch x (1+t*(r-1)) y := by
    change (1-t) • y + t • (x + r • (y-x)) = x + (1+t*(r-1)) • (y-x)
    rw [add_smul,one_smul,mul_smul,sub_smul r,one_smul,smul_add,smul_sub t,sub_smul,one_smul,smul_sub t y x]
    abel
  rw [e]
  exact outward h hx (le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hr))) hy

lemma far (cp : IsCompact K) (hc : IsCompact X) (ex : x ∉ X) :
    ∃ r : ℝ, 1 ≤ r ∧ MapsTo (stretch x r) X Kᶜ := by
  obtain ⟨ε,pe,hε⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl x (mem_compl ex)
  obtain ⟨M,m⟩ := cp.isBounded.subset_ball x
  let r := max 1 (M/ε)
  have hr : 1 ≤ r := le_max_left _ _
  have p : 0 < r := zero_lt_one.trans_le hr
  refine ⟨r,hr,?_⟩
  intro y hy hz
  have le : ε ≤ ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact not_lt.mp (fun e => hε (mem_ball.mpr e) hy)
  have g := mem_ball.mp (m hz)
  change dist (x+r • (y-x)) x < M at g
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p] at g
  exact (not_lt_of_ge (((div_le_iff₀ pe).mp (le_max_right 1 (M/ε))).trans
    (mul_le_mul_of_nonneg_left le p.le))) g
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section
/- H3PDLink -/
def Link (X U V : Set E) (d : Chain (j+1) E) (a : Chain j E) : Prop :=
  ∃ u v, ChainIn X u ∧ ChainIn X v ∧
    ChainIn U (a-boundary j u) ∧ ChainIn V (a-boundary j v) ∧ d=u-v

variable {d e : Chain (j+1) E}

lemma Link.upper (h : Link X U V d a) : Rel X (U ∪ V) d := by
  obtain ⟨u,v,i,l,r,t,rfl⟩ := h
  refine ⟨minus i l,?_⟩
  change ChainIn (U ∪ V) (boundary j (u-v))
  rw [map_sub,show boundary j u-boundary j v=(a-boundary j v)-(a-boundary j u) by abel]
  exact minus (enlarge t subset_union_right) (enlarge r subset_union_left)

lemma Link.lower (h : Link X U V d a) (s : U ⊆ X) : Rel X (U ∩ V) a := by
  obtain ⟨u,v,i,l,r,t,rfl⟩ := h
  have z := (Bounds.rel (c:=a) ⟨u,i,r⟩ s)
  refine ⟨z.inside,?_⟩
  cases j with
  | zero => trivial
  | succ j =>
    have b := MV.edge t
    rw [map_sub,boundary_boundary,sub_zero] at b
    exact overlap z.edge b

lemma Link.linear (h : Link X U V d a) (g : Link X U V e b) (r : ℚ) :
    Link X U V (d-r • e) (a-r • b) := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨u',v',i',l',y',z',rfl⟩ := g
  refine ⟨_,_,minus i (scale r i'),minus l (scale r l'),?_,?_,by rw [smul_sub]; abel⟩
  · rw [map_sub,map_smul,show a-r • b-(boundary j u-r • boundary j u') =
      a-boundary j u-r • (b-boundary j u') by rw [smul_sub]; abel]
    exact minus y (scale r y')
  · rw [map_sub,map_smul,show a-r • b-(boundary j v-r • boundary j v') =
      a-boundary j v-r • (b-boundary j v') by rw [smul_sub]; abel]
    exact minus z (scale r z')

lemma Link.down (h : Link X U V d a) (hu : Opened X U) (hv : Opened X V)
    (n : Bounds X (U ∪ V) d) : Bounds X (U ∩ V) a := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨w,_,q⟩ := n
  have ed : boundary j (u-v-boundary (j+1) w) = (a-boundary j v)-(a-boundary j u) := by
    rw [map_sub,map_sub,boundary_boundary]; abel
  rw [union_comm] at q
  obtain ⟨r,s,ir,is,ef⟩ := cut_edge hv hu q z y ed
  rw [ed] at ef
  refine ⟨_,plus i (enlarge is hu.sub),overlap ?_ ?_⟩
  · rw [map_add,show a-(boundary j u+boundary j s)=a-boundary j u-boundary j s by abel]
    exact minus y (MV.edge is)
  · rw [map_add,show a-(boundary j u+boundary j s)=a-boundary j v-boundary j r by
      linear_combination (norm := abel) -ef]
    exact minus z (MV.edge ir)

lemma local_inject (hu : Opened X U) (hv : Opened X V)
    (van : Vanishes (j+1) X (U ∪ V)) (x : Bounds X U a) (y : Bounds X V a) :
    Bounds X (U ∩ V) a := by
  obtain ⟨u,i,b⟩ := x
  obtain ⟨v,l,c⟩ := y
  have h : Link X U V (u-v) a := ⟨u,v,i,l,b,c,rfl⟩
  exact h.down hu hv (van _ h.upper)
end
section
open VerifiedStokes.W863RegisteredSubdivision
variable {d : Chain (j+1) E}
/- H3PDSuspend -/
lemma Link.up (h : Link X U V d a) (hu : Vanishes (j+1) X U) (hv : Vanishes (j+1) X V)
    (n : Bounds X (U ∩ V) a) : Bounds X (U ∪ V) d := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨w,o,q⟩ := n
  have h₁ : Rel X U (u-w) := by
    refine ⟨minus i o,?_⟩
    change ChainIn U (boundary j _)
    rw [map_sub,show boundary j u-boundary j w=(a-boundary j w)-(a-boundary j u) by abel]
    exact minus (enlarge q inter_subset_left) y
  have h₂ : Rel X V (v-w) := by
    refine ⟨minus l o,?_⟩
    change ChainIn V (boundary j _)
    rw [map_sub,show boundary j v-boundary j w=(a-boundary j w)-(a-boundary j v) by abel]
    exact minus (enlarge q inter_subset_right) z
  exact ((hu _ h₁).mono Subset.rfl subset_union_left).trans
    ((hv _ h₂).symm.mono Subset.rfl subset_union_right)

lemma make_link (hu : Opened X U) (hv : Opened X V) (z : Rel X (U ∪ V) d) :
    ∃ e a, Link X U V e a ∧ Bounds X (U ∪ V) (d-e) := by
  obtain ⟨l,u,v,i,o,h⟩ := cut hu hv (show ChainIn (U ∪ V) (boundary j d) from z.edge)
  let e := ((subdivision (j+1))^[l]) d
  have m : boundary j e = u+v := (sub_boundary l d).trans h
  have t : Link X U V e v := by
    refine ⟨e,0,iterate_inside l _ z.inside,nil _ _,?_,by simpa using o,(sub_zero _).symm⟩
    rw [m,show v-(u+v) = -u by abel]
    exact negative i
  exact ⟨_,_,t,subdiv_rel l z⟩

lemma Link.from_lower (hu : Vanishes j X U) (hv : Vanishes j X V)
    (z : Rel X (U ∩ V) a) : ∃ d, Link X U V d a := by
  obtain ⟨u,i,y⟩ := hu _ (z.enlarge Subset.rfl inter_subset_left)
  obtain ⟨v,l,t⟩ := hv _ (z.enlarge Subset.rfl inter_subset_right)
  exact ⟨_,u,v,i,l,y,t,rfl⟩

def linkBridge (hu : Opened X U) (hv : Opened X V)
    (vu : ∀ j, Vanishes j X U) (vv : ∀ j, Vanishes j X V) (j : ℕ) :
    Bridge X (U ∩ V) j X (U ∪ V) (j+1) where
  R a d := ∃ e, Link X U V e a ∧ Bounds X (U ∪ V) (d-e)
  forward a z := by
    obtain ⟨d,l⟩ := Link.from_lower (vu _) (vv _) z
    exact ⟨_,l.upper,d,l,Bounds.of_chain (by rw [sub_self]; exact nil _ _)⟩
  back d z := by
    obtain ⟨e,a,l,h⟩ := make_link hu hv z
    exact ⟨_,l.lower hu.sub,e,l,h⟩
  test := by
    rintro a d ⟨e,l,h⟩
    exact ⟨fun n => h.of_diff (l.up (vu _) (vv _) n),fun n => l.down hu hv (h.symm.of_diff n)⟩
  linear := by
    rintro a d a' d' ⟨e,l,h⟩ ⟨e',l',h'⟩ r
    refine ⟨_,l.linear l' r,?_⟩
    rw [show d-r • d'-(e-r • e')=d-e-r • (d'-e') by rw [smul_sub]; abel]
    exact h.sub (h'.scale _)

theorem suspension (hu : Opened X U) (hv : Opened X V)
    (vu : ∀ j, Vanishes j X U) (vv : ∀ j, Vanishes j X V)
    (h : Elementary m X (U ∩ V)) : Elementary (m+1) X (U ∪ V) := by
  refine ⟨?_,(linkBridge hu hv vu vv m).core h.2⟩
  rintro (_|j) ne
  · intro c z
    exact (vu 0 c ⟨z.inside,trivial⟩).mono Subset.rfl subset_union_left
  exact (linkBridge hu hv vu vv j).vanish (h.1 j (fun e => ne (congrArg Nat.succ e)))
end
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
/- H3PDLine -/
def half (r : ℝ) : Set (ℝ × E) := {p | 0 < r*p.1 ∨ p.2 ≠ 0}

omit [NormedSpace ℝ E] in
lemma open_half (r : ℝ) : Opened univ (half (E:=E) r) :=
  Opened.abs ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
    (isOpen_ne_fun continuous_snd continuous_const))

lemma vanish_half {r : ℝ} (hr : r ≠ 0) (j : ℕ) : Vanishes j univ (half (E:=E) r) := by
  apply all_star (x:=(r,(0:E))) (Or.inl (mul_self_pos.mpr hr))
  intro t ht p hp
  rcases ht.2.eq_or_lt with ht|lt
  · subst t
    simp only [sub_self,zero_smul,one_smul,zero_add]
    exact Or.inl (mul_self_pos.mpr hr)
  rcases hp with e|e
  · left
    change 0 < r*((1-t)*p.1+t*r)
    rw [show r*((1-t)*p.1+t*r)=(1-t)*(r*p.1)+t*(r*r) by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) e) (mul_nonneg ht.1 (mul_self_nonneg r))
  · right
    change (1-t) • p.2 + t • (0:E) ≠ 0
    rw [smul_zero,add_zero]
    exact smul_ne_zero (sub_pos.mpr lt).ne' e

def punct (x : E) : Set E := {y | y ≠ x}

lemma halves : half 1 ∪ half (-1) = punct (0 : ℝ × E) := by
  ext ⟨t,x⟩
  change (0 < 1*t ∨ x ≠ 0) ∨ (0 < -1*t ∨ x ≠ 0) ↔ (t,x) ≠ ((0:ℝ),(0:E))
  simp only [ne_eq,Prod.mk.injEq,one_mul,neg_one_mul,neg_pos]
  by_cases hx : x = 0
  · simp only [hx,not_true_eq_false,or_false,and_true]
    exact ⟨fun h => h.elim (fun t => t.ne') (fun t => t.ne),fun h => (lt_or_gt_of_ne h).symm⟩
  · simp [hx]

lemma waist : half 1 ∩ half (-1) = {p : ℝ × E | p.2 ≠ 0} := by
  ext ⟨t,x⟩
  change (0 < 1*t ∨ x ≠ 0) ∧ (0 < -1*t ∨ x ≠ 0) ↔ x ≠ 0
  rw [one_mul,neg_one_mul,neg_pos]
  exact ⟨fun h => (h.1.elim (fun a => h.2.resolve_left (not_lt_of_ge a.le)) id),
    fun h => ⟨Or.inr h,Or.inr h⟩⟩

theorem waist_equiv (h : Elementary m univ (punct (0:E))) :
    Elementary m univ {p : ℝ × E | p.2 ≠ 0} := by
  let f : C(E,ℝ × E) := ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let g : C(ℝ × E,E) := ⟨Prod.snd,continuous_snd⟩
  refine transport (fun j => ?_) h
  refine pairBridge f g (fun _ _ => mem_univ _) (fun _ h => h)
    (fun _ _ => mem_univ _) (fun _ h => h) ?_ ?_
  · intro c z
    rw [act_back f g (fun _ _ => rfl) z.inside,sub_self]
    exact Bounds.of_chain (nil _ _)
  · intro c z
    rw [act_comp g f (f.comp g) (fun _ _ => rfl) z.inside]
    apply straight _ (subset_univ _) z (fun _ _ _ _ => mem_univ _)
    intro t _ p hp
    change (1-t) • p.2 + t • p.2 ≠ 0
    rwa [← add_smul,sub_add_cancel,one_smul]

theorem punct_next (h : Elementary m univ (punct (0:E))) :
    Elementary (m+1) univ (punct (0 : ℝ × E)) := by
  rw [← halves]
  apply suspension (open_half _) (open_half _) (vanish_half one_ne_zero)
    (vanish_half (neg_ne_zero.mpr one_ne_zero))
  rw [waist]
  exact waist_equiv h
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
/- H3PDPoint -/
def mass (j : ℕ) : Chain j E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => 1

def mark (j : ℕ) (x : E) := point (j:=j) (ContinuousMap.const _ x)

lemma mass_one (s : Simplex j E) : mass j (point s) = 1 := by
  rw [mass,point,Finsupp.linearCombination_single,one_smul]

lemma mass_mark (j : ℕ) (x : E) : mass j (mark j x) = 1 := mass_one _

lemma mark_in (j : ℕ) {x : E} (h : x ∈ X) : ChainIn X (mark j x) :=
  allowed_iff.mp (point_allowed fun _ => h)

def signs (j : ℕ) : ℚ := ∑ i : Fin (j+1), (-1:ℚ)^i.val

lemma signs_succ (j : ℕ) : signs (j+1) = 1-signs j := by
  rw [signs,signs,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,
    Finset.sum_neg_distrib,sub_eq_add_neg]

lemma mass_boundary (d : Chain (j+1) E) :
    mass j (boundary j d) = signs (j+1) * mass (j+1) d := by
  rw [← expand d,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,map_smul,boundary_point,map_sum,mass_one]
  simp only [map_smul,mass_one,smul_eq_mul,mul_one,signs]
  exact mul_comm _ _

lemma mark_boundary (j : ℕ) (x : E) :
    boundary j (mark (j+1) x) = signs (j+1) • mark j x := by
  rw [mark,boundary_point,signs,Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma mass_zero_edge (d : Chain 1 E) : mass 0 (boundary 0 d) = 0 := by
  rw [mass_boundary,signs_succ]
  simp [signs]

lemma const_act (c : Chain j E) (y : F) :
    act j (ContinuousMap.const E y) c = mass j c • mark j y := by
  rw [← expand c,map_sum,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,act_point,mass_one,smul_eq_mul,mul_one]
  rfl

lemma at_one {x : E} (i : ChainIn {x} c) : c = mass j c • mark j x := by
  rw [← const_act]
  refine Eq.symm (act_eq _ (LinearMap.id) ?_ i)
  intro s hs
  rw [act_point,LinearMap.id_apply]
  exact congrArg point (ContinuousMap.ext fun t => (show s t = x from hs t).symm)

theorem point_fill {x : E} (hx : x ∈ X) (i : ChainIn {x} c) (z : IsCycle c)
    (pos : 0 < j) : Fills X c := by
  cases j with
  | zero => omega
  | succ j =>
    have m := mass_boundary c
    change boundary j c = 0 at z
    rw [z,map_zero] at m
    refine ⟨_,scale (mass _ c) (mark_in (j+2) hx),?_⟩
    rw [map_smul,mark_boundary,smul_smul,signs_succ (j+1),mul_sub,mul_one,
      mul_comm (mass _ c),← m,sub_zero]
    exact (at_one i).symm

theorem singleton (x : E) : Elementary 0 {x} ∅ := by
  constructor
  · intro j ne c hz
    obtain ⟨i,z⟩ := Rel.iff_empty.mp hz
    exact Bounds.iff_empty.mpr (point_fill (mem_singleton x) i z (Nat.pos_of_ne_zero ne))
  refine ⟨mark 0 x,⟨mark_in _ (mem_singleton x),trivial⟩,?_,?_⟩
  · intro h
    obtain ⟨b,_,e⟩ := Bounds.iff_empty.mp h
    have t := mass_zero_edge b
    rw [e,mass_mark] at t
    exact one_ne_zero t
  intro c hc
  exact ⟨_,Bounds.of_chain (inside_empty.mpr (sub_eq_zero.mpr (at_one hc.inside)))⟩
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section
open Module
/- H3PDVector -/
lemma transport_punct (L : E ≃L[ℝ] F) (h : Elementary m univ (punct (0:E))) :
    Elementary m univ (punct (0:F)) := by
  let f : C(E,F) := ⟨L,L.continuous⟩
  let g : C(F,E) := ⟨L.symm,L.symm.continuous⟩
  refine transport (equivBridge f g (fun _ _ => mem_univ _) ?_
    (fun _ _ => mem_univ _) ?_ (fun _ _ => L.symm_apply_apply _)
    (fun _ _ => L.apply_symm_apply _)) h
  · intro x hx
    exact fun hz => hx (L.injective ((show L x = 0 from hz).trans (map_zero L).symm))
  · intro y hy
    exact fun hz => hy (L.symm.injective ((show L.symm y = 0 from hz).trans (map_zero _).symm))

lemma punct_fin (m : ℕ) : Elementary m univ (punct (0 : Fin m → ℝ)) := by
  induction m with
  | zero =>
    rw [show punct (0 : Fin 0 → ℝ) = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun x h => h (Subsingleton.elim x 0))]
    rw [show (univ : Set (Fin 0 → ℝ)) = {0} from Set.ext fun z => ⟨fun _ => Subsingleton.elim z 0,fun _=>mem_univ _⟩]
    exact singleton _
  | succ m ih =>
    exact transport_punct (ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,add_comm])) (punct_next ih)

lemma punct_zero [FiniteDimensional ℝ E] (m : ℕ) (d : finrank ℝ E = m) :
    Elementary m univ (punct (0:E)) :=
  transport_punct (ContinuousLinearEquiv.ofFinrankEq (by simp [d])) (punct_fin m)

theorem local_vector [FiniteDimensional ℝ E] (m : ℕ) (d : finrank ℝ E = m) (x : E) :
    Elementary m univ (punct x) := by
  let f : C(E,E) := ⟨fun z => z+x,continuous_id.add continuous_const⟩
  let g : C(E,E) := ⟨fun z => z-x,continuous_id.sub continuous_const⟩
  refine transport (equivBridge f g (fun _ _ => mem_univ _) ?_
    (fun _ _ => mem_univ _) ?_ (fun _ _ => add_sub_cancel_right _ _)
    (fun _ _ => sub_add_cancel _ _)) (punct_zero m d)
  · intro z hz
    exact fun h => hz (add_right_cancel (show z+x=0+x by rw [zero_add]; exact h))
  · exact fun _ hz h => hz (sub_eq_zero.mp h)
end
section
variable {K : Set E} {x : E}
/- H3PDCompact -/
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma larger (hx : x ∈ K) : Kᶜ ⊆ punct x :=
  fun _ hy e => hy (e.symm ▸ hx)

theorem compact_bound (cp : IsCompact K) (cv : Convex ℝ K) (hx : x ∈ K)
    (z : Rel univ Kᶜ c) (b : Bounds univ (punct x) c) : Bounds univ Kᶜ c := by
  obtain ⟨d,i,t⟩ := b
  have ex : x ∉ foot (c - boundary j d) := fun h => foot_subset t h rfl
  obtain ⟨r,hr,o⟩ := far cp (foot_compact _) ex
  apply (outside_homotopy cv hx hr z).of_diff
  refine ⟨act _ (stretch x r) d,every _,?_⟩
  rw [act_boundary,← map_sub]
  exact act_in o (foot_in _)

def compact_bridge (cp : IsCompact K) (cv : Convex ℝ K) (hx : x ∈ K) (j : ℕ) :
    Bridge univ Kᶜ j univ (punct x) j := by
  refine mapBridge (ContinuousMap.id E) (subset_univ _) (larger hx) ?_ ?_
  · intro a z b
    rw [act_id] at b
    exact compact_bound cp cv hx z b
  · intro b z
    have ex : x ∉ rim b := fun h => rim_subset z.edge h rfl
    obtain ⟨r,hr,o⟩ := far cp (rim_compact _) ex
    refine ⟨_,Rel.at_univ (rim_act o),?_⟩
    rw [act_id]
    exact outside_homotopy (convex_singleton x) (mem_singleton _) hr z

theorem nice_compact [FiniteDimensional ℝ E] (d : Module.finrank ℝ E = m)
    (cp : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty) : Nice m univ K := by
  obtain ⟨y,hy⟩ := ne
  refine ⟨?_,?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact transport (fun j => (compact_bridge cp cv hy j).flip) (local_vector m d y)
  intro x hx c z b
  rw [← compl_eq_univ_sdiff] at z b ⊢
  exact compact_bound cp cv hx z b
end
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
/- H3PDEmbed -/
structure Patch (X : Set E) (Y : Set F) where
  f : C(E,F)
  g : C(F,E)
  forward : MapsTo f X Y
  back : MapsTo g Y X
  left : ∀ x ∈ X, g (f x) = x
  right : ∀ y ∈ Y, f (g y) = y

namespace Patch
variable {B : Set F} (t : Patch X B) {K : Set E}

lemma away (s : K ⊆ X) : MapsTo t.f (X \ K) (B \ t.f '' K) := by
  intro x hx
  refine ⟨t.forward hx.1,?_⟩
  rintro ⟨y,hy,e⟩
  apply hx.2
  rw [← t.left x hx.1,← e,t.left y (s hy)]
  exact hy

lemma undo : MapsTo t.g (B \ t.f '' K) (X \ K) := by
  intro y hy
  exact ⟨t.back hy.1,fun h => hy.2 ⟨_,h,t.right _ hy.1⟩⟩

lemma nice (s : K ⊆ X) (h : Nice m X K) : Nice m B (t.f '' K) := by
  refine ⟨transport (equivBridge t.f t.g t.forward (t.away s) t.back t.undo t.left t.right) h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ c z w
  have a := z.act t.back t.undo
  have i : MapsTo t.g (B \ {t.f x}) (X \ {x}) := by
    rw [← image_singleton]
    exact t.undo
  have p := (h.2 x hx _ a (w.act t.back i)).act t.forward (t.away s)
  rwa [act_back _ _ t.right z.inside] at p
end Patch

def Around (X : Set E) (x : E) (K : Set E) : Prop :=
  ∃ O, IsOpen O ∧ x ∈ O ∧ X ∩ O ⊆ K

structure Local (m : ℕ) (X : Set E) : Prop where
  point : ∀ x ∈ X, Elementary m X (X \ {x})
  basis : ∀ x ∈ X, ∀ O, IsOpen O → x ∈ O → ∃ K, K ⊆ X ∩ O ∧
    IsCompact K ∧ Around X x K ∧ Nice m X K
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric
variable {D : Set F} {x : E}
/- H3PDAtlas -/
omit [NormedSpace ℝ E] in
theorem patch_nice [FiniteDimensional ℝ F] (d : Module.finrank ℝ F = m)
    (t : Patch D U) (od : IsOpen D) (ou : Opened X U)
    {V : Set F} (cp : IsCompact V) (cv : Convex ℝ V) (ne : V.Nonempty) (s : V ⊆ D) :
    Nice m X (t.f '' V) := by
  have a := (nice_iff (Opened.abs od) cp.isClosed s).mp (nice_compact d cp cv ne)
  exact (nice_iff ou (cp.image t.f.continuous).isClosed
    (image_subset_iff.mpr (t.forward.mono_left s))).mpr (t.nice s a)

def HasAtlas (X : Set E) (F : Type) [TopologicalSpace F] : Prop :=
  ∀ x ∈ X, ∃ (D : Set F) (U : Set E), IsOpen D ∧ Opened X U ∧ x ∈ U ∧ Nonempty (Patch D U)

omit [NormedSpace ℝ E] in
theorem atlas_local [FiniteDimensional ℝ F] (d : Module.finrank ℝ F = m)
    (p : HasAtlas X F) : Local m X := by
  have := FiniteDimensional.proper ℝ F
  constructor
  · intro x hx
    obtain ⟨D,U,od,ou,xu,⟨t⟩⟩ := p x hx
    have w := patch_nice d t od ou (isCompact_singleton (x:=t.g x))
      (convex_singleton _) (singleton_nonempty _) (singleton_subset_iff.mpr (t.back xu))
    rw [image_singleton,t.right x xu] at w
    exact w.1
  intro x hx O op xo
  obtain ⟨D,U,od,ou,xu,⟨t⟩⟩ := p x hx
  let y := t.g x
  have a : y ∈ D ∩ t.f ⁻¹' O := ⟨t.back xu,by
    change t.f (t.g x) ∈ O
    rwa [t.right x xu]⟩
  obtain ⟨r,pr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((od.inter (op.preimage t.f.continuous)).mem_nhds a)
  have sub : closedBall y r ⊆ D := s.trans inter_subset_left
  have cp := isCompact_closedBall y r
  refine ⟨_,?_,cp.image t.f.continuous,?_,
    patch_nice d t od ou cp (convex_closedBall y r) ⟨y,mem_closedBall_self pr.le⟩ sub⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨ou.sub (t.forward (sub hz)),(s hz).2⟩
  obtain ⟨B,hB,e⟩ := ou
  rw [e] at xu
  refine ⟨B ∩ t.g ⁻¹' ball y r,hB.inter (isOpen_ball.preimage t.g.continuous),
    ⟨xu.2,mem_ball_self pr⟩,?_⟩
  intro z hz
  have zu : z ∈ U := e.symm ▸ (show z ∈ X ∩ B from ⟨hz.1,hz.2.1⟩)
  exact ⟨t.g z,ball_subset_closedBall hz.2.2,t.right z zu⟩
end
section
variable {E F : Type} [MetricSpace E] [MetricSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric
/- H3PDChart -/
lemma extend_map [TietzeExtension.{0,0} F] {f : E → F}
    (h : IsClosed X) (c : ContinuousOn f X) : ∃ g : C(E,F), EqOn g f X := by
  let g : C(X,F) := ⟨_,continuousOn_iff_continuous_domRestrict.mp c⟩
  obtain ⟨G,hG⟩ := g.exists_restrict_eq h
  exact ⟨G,fun x hx => DFunLike.congr_fun hG ⟨x,hx⟩⟩

theorem chart [TietzeExtension.{0,0} E] [TietzeExtension.{0,0} F]
    {D : Set F} {x : E} {f : F → E} {g : E → F}
    (cl : IsClosed X) (ox : x ∈ X) (ov : IsOpen V) (xv : x ∈ V)
    (od : IsOpen D) (cf : ContinuousOn f D) (cg : ContinuousOn g (X ∩ V))
    (s : f '' D = X ∩ V) (l : ∀ y ∈ D, g (f y) = y) :
    ∃ (W : Set F) (U : Set E), IsOpen W ∧ Opened X U ∧ x ∈ U ∧ Nonempty (Patch W U) := by
  have back : ∀ y ∈ X ∩ V, g y ∈ D ∧ f (g y) = y := by
    rw [← s]
    rintro _ ⟨u,hu,rfl⟩
    rw [l _ hu]
    exact ⟨hu,rfl⟩
  obtain ⟨d,r⟩ := back x ⟨ox,xv⟩
  obtain ⟨ε,pe,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ov.mem_nhds xv)
  let A := X ∩ closedBall x ε
  obtain ⟨G,hG⟩ := extend_map (cl.inter isClosed_closedBall)
    (cg.mono (inter_subset_inter_right X b))
  have cf' : ContinuousAt f (g x) := (cf _ d).continuousAt (od.mem_nhds d)
  have i : ball x ε ∈ 𝓝 (f (g x)) := by rw [r]; exact ball_mem_nhds _ pe
  obtain ⟨δ,pδ,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (od.mem_nhds d) (cf'.preimage_mem_nhds i))
  obtain ⟨P,hP⟩ := extend_map isClosed_closedBall (cf.mono (q.trans inter_subset_left))
  let W := ball (g x) δ
  let O := ball x ε ∩ G ⁻¹' W
  have inside : X ∩ O ⊆ A := fun _ h => ⟨h.1,ball_subset_closedBall h.2.1⟩
  have a : A ⊆ X ∩ V := fun _ h => ⟨h.1,b h.2⟩
  have points (u) (hu : u ∈ W) : P u ∈ X ∩ O ∧ G (P u) = u := by
    have t := ball_subset_closedBall hu
    have e : f u ∈ X ∩ V := s ▸ mem_image_of_mem f (q t).1
    have m : f u ∈ ball x ε := (q t).2
    rw [hP t]
    have h := (hG (show f u ∈ X ∩ closedBall x ε from ⟨e.1,ball_subset_closedBall m⟩)).trans
      (l _ (q t).1)
    exact ⟨⟨e.1,m,by change G (f u) ∈ W; rwa [h]⟩,h⟩
  refine ⟨W,X ∩ O,isOpen_ball,⟨O,isOpen_ball.inter (isOpen_ball.preimage G.continuous),rfl⟩,
    ⟨ox,mem_ball_self pe,?_⟩,⟨P,G,fun _ hu => (points _ hu).1,
      fun _ hy => hy.2.2,fun _ hu => (points _ hu).2,?_⟩⟩
  · change G x ∈ W
    rw [hG (show x ∈ A from ⟨ox,mem_closedBall_self pe.le⟩)]
    exact mem_ball_self pδ
  · intro y hy
    rw [hP (ball_subset_closedBall (show G y ∈ W from hy.2.2)),hG (inside hy)]
    exact (back _ (a (inside hy))).2
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section
open Module
variable {d : ℕ} {A : Set (HSpace n)}
/- H3PDProjective -/
theorem projective_atlas (h : SmoothProj n d A) : HasAtlas A (HChartSpace d) := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  intro x hx
  obtain ⟨D,V,g,f,hol,o,i,e,c,b,_⟩ := h.2.2 x hx
  exact chart (Tube.compact h.1).isClosed hx o i hol.1
    ((Tube.continuous_projective n).comp hol.2.1.continuousOn (fun _ hu => (hol.2.2 _ hu).1))
    c e b

theorem projective (h : SmoothProj n d A) : Local (2*d) A := by
  apply atlas_local _ (projective_atlas h)
  simp [HChartSpace,finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
end
section
variable {K : Set E} {f : E → ℝ} {t u : ℝ}
/- H3PDStrip -/
lemma merge (hu : IsClosed U) (hv : IsClosed V)
    (van : Vanishes (j+1) X (X \ (U ∩ V)))
    (y : Bounds X (X \ U) c) (z : Bounds X (X \ V) c) :
    Bounds X (X \ (U ∪ V)) c := by
  rw [show X \ (U ∩ V) = X \ U ∪ X \ V by ext; simp; tauto] at van
  rw [show X \ (U ∪ V) = (X \ U) ∩ (X \ V) by ext; simp; tauto]
  exact local_inject (Opened.diff hu _) (Opened.diff hv _) van y z

def level (K : Set E) (f : E → ℝ) (t : ℝ) := K ∩ f ⁻¹' {t}
def below (K : Set E) (f : E → ℝ) (t : ℝ) := K ∩ f ⁻¹' Iic t

lemma strip [T2Space E] (p : IsCompact K) (q : Continuous f)
    (h : Bounds X (X \ level K f t) c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A ⊆ K, (∀ x ∈ A, dist (f x) t < ε) → Bounds X (X \ A) c := by
  obtain ⟨b,ib,e⟩ := h
  let d := c-boundary j b
  have v : t ∉ f '' (K ∩ foot d) := by
    rintro ⟨x,⟨hx,i⟩,eq⟩
    exact (foot_subset e i).2 ⟨hx,eq⟩
  obtain ⟨ε,pe,m⟩ := Metric.isOpen_iff.mp
    (((p.inter_right (foot_compact d).isClosed).image q).isClosed.isOpen_compl) t v
  refine ⟨ε,pe,?_⟩
  intro A sub l
  refine ⟨b,ib,?_⟩
  intro s hs u
  exact ⟨(e _ hs u).1,fun r => m (Metric.mem_ball.mpr (l _ r))
    ⟨_,⟨sub r,foot_in d s hs u⟩,rfl⟩⟩

lemma enlarge_level [T2Space E] (p : IsCompact K) (q : Continuous f)
    (van : Vanishes (j+1) X (X \ level K f t))
    (h : Bounds X (X \ below K f t) c)
    (g : Bounds X (X \ (K ∩ f ⁻¹' Icc t u)) c) (le : t ≤ u) :
    Bounds X (X \ below K f u) c := by
  let A := K ∩ f ⁻¹' Icc t u
  have m : below K f t ∩ A = level K f t := by
    ext x
    exact ⟨fun e => ⟨e.1.1,le_antisymm e.1.2 e.2.2.1⟩,fun e =>
      ⟨⟨e.1,(show f x = t from e.2).le⟩,e.1,(show f x = t from e.2).ge,
        (show f x = t from e.2).le.trans le⟩⟩
  have w : below K f t ∪ A = below K f u := by
    ext x
    exact ⟨fun e => e.elim (fun a => ⟨a.1,le_trans a.2 le⟩) (fun a => ⟨a.1,a.2.2⟩),
      fun e => (le_total (f x) t).elim (fun a => Or.inl ⟨e.1,a⟩)
        (fun a => Or.inr ⟨e.1,a,e.2⟩)⟩
  rw [← w]
  apply merge (p.isClosed.inter (isClosed_Iic.preimage q))
    (p.isClosed.inter (isClosed_Icc.preimage q)) _ h g
  change Vanishes (j+1) X (X \ (below K f t ∩ A))
  rwa [m]
end
section
variable [T2Space E] {K : Set E} {f : E → ℝ}
/- H3PDAcross -/
lemma across (p : IsCompact K) (q : Continuous f) (i : ChainIn X c)
    (h : ∀ t, Bounds X (X \ level K f t) c)
    (v : ∀ t, Vanishes (j+1) X (X \ level K f t)) : Bounds X (X \ K) c := by
  let D := {t | Bounds X (X \ below K f t) c}
  have mono : ∀ {u t}, u ≤ t → t ∈ D → u ∈ D := by
    intro u t le b
    have sub : below K f u ⊆ below K f t := fun x hx => ⟨hx.1,le_trans hx.2 le⟩
    exact Bounds.mono b Subset.rfl (sdiff_subset_sdiff_right sub)
  have near (t) : ∃ ε : ℝ, 0 < ε ∧ ∀ u, dist u t < ε → (u ∈ D ↔ t ∈ D) := by
    obtain ⟨ε,pe,w⟩ := strip p q (h t)
    refine ⟨ε,pe,?_⟩
    intro u du
    rw [Real.dist_eq,abs_lt] at du
    rcases le_total u t with e|e
    · refine ⟨fun b => enlarge_level p q (v u) b (w _ inter_subset_left ?_) e,mono e⟩
      intro x hx
      have a : u ≤ f x ∧ f x ≤ t := hx.2
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    · refine ⟨mono e,fun b => enlarge_level p q (v t) b (w _ inter_subset_left ?_) e⟩
      intro x hx
      have a : t ≤ f x ∧ f x ≤ u := hx.2
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
  have cl : IsClopen D := by
    constructor
    · rw [← isOpen_compl_iff,Metric.isOpen_iff]
      intro t ht
      obtain ⟨ε,pe,n⟩ := near t
      exact ⟨ε,pe,fun u hu => fun h' => ht ((n u hu).mp h')⟩
    · rw [Metric.isOpen_iff]
      intro t ht
      obtain ⟨ε,pe,n⟩ := near t
      exact ⟨ε,pe,fun u hu => (n u hu).mpr ht⟩
  have ne : D.Nonempty := by
    obtain ⟨r,l⟩ := p.bddBelow_image q.continuousOn
    refine ⟨r-1,Bounds.of_chain (enlarge i ?_)⟩
    intro x hx
    refine ⟨hx,?_⟩
    intro b
    have a : r ≤ f x := l (mem_image_of_mem f b.1)
    have z : f x ≤ r-1 := b.2
    linarith
  obtain ⟨r,l⟩ := p.bddAbove_image q.continuousOn
  have b : r ∈ D := (cl.eq_univ ne).symm ▸ mem_univ r
  exact Bounds.mono b Subset.rfl (sdiff_subset_sdiff_right (fun x hx =>
    show x ∈ below K f r from ⟨hx,l (mem_image_of_mem f hx)⟩))
end
section
variable [T2Space E] {K : Set E}
/- H3PDDetect -/
theorem detect_aux {ι : Type} (f : ι → E → ℝ) (cf : ∀ i, Continuous (f i))
    (h : Local m X) (I : Finset ι) (p : IsCompact K) (s : K ⊆ X)
    (sep : ∀ x ∈ K, ∀ y ∈ K, (∀ i ∈ I, f i x = f i y) → x = y)
    (le : m ≤ j) (z : Rel X (X \ K) c) (b : ∀ x ∈ K, Bounds X (X \ {x}) c) :
    Bounds X (X \ K) c := by
  induction I using Finset.induction_on generalizing K j with
  | empty =>
    by_cases t : K.Nonempty
    · obtain ⟨x,hx⟩ := t
      have sub : K ⊆ {x} := fun y hy => sep y hy x hx (by simp)
      exact (b x hx).mono Subset.rfl (sdiff_subset_sdiff_right sub)
    · rw [not_nonempty_iff_eq_empty.mp t,sdiff_empty]
      exact Bounds.of_chain z.inside
  | @insert i S hi ih =>
    have u (t : ℝ) : level K (f i) t ⊆ K := inter_subset_left
    have cp (t : ℝ) : IsCompact (level K (f i) t) :=
      p.inter_right (isClosed_singleton.preimage (cf i))
    have se (t : ℝ) : ∀ x ∈ level K (f i) t, ∀ y ∈ level K (f i) t,
        (∀ l ∈ S, f l x = f l y) → x = y := by
      intro x hx y hy a
      refine sep x hx.1 y hy.1 ?_
      intro l hl
      rcases Finset.mem_insert.mp hl with e|r
      · subst l
        exact (show f i x = t from hx.2).trans (show f i y = t from hy.2).symm
      exact a _ r
    apply across p (cf i) z.inside
    · intro t
      exact ih (cp t) ((u t).trans s) (se t) le
        (z.enlarge Subset.rfl (sdiff_subset_sdiff_right (u t))) (fun x hx => b x hx.1)
    intro t d hz
    refine ih (cp t) ((u t).trans s) (se t) (le.trans (Nat.le_succ j)) hz ?_
    intro x hx
    exact (h.point x (s hx.1)).1 _ (by omega) d
      (hz.enlarge Subset.rfl (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hx)))

theorem detect {ι : Type} [Fintype ι] (f : ι → E → ℝ) (cf : ∀ i, Continuous (f i))
    (inj : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (h : Local m X) (p : IsCompact K) (s : K ⊆ X) (le : m ≤ j) (z : Rel X (X \ K) c)
    (b : ∀ x ∈ K, Bounds X (X \ {x}) c) : Bounds X (X \ K) c :=
  detect_aux f cf h Finset.univ p s (fun x _ y _ a => inj x y fun i => a i (Finset.mem_univ i))
    le z b
end
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
variable [FiniteDimensional ℝ E]
/- H3PDTop -/
theorem Local.global (h : Local m X) (p : IsCompact X) (le : m ≤ j)
    (i : ChainIn X c) (z : IsCycle c) (b : ∀ x ∈ X, Bounds X (X \ {x}) c) : Fills X c := by
  let d := Module.finrank ℝ E
  let L : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  have sep : ∀ x y : E, (∀ i, L x i = L y i) → x = y := fun _ _ e => L.injective (funext e)
  have a := detect (fun i x => L x i) (fun i => (continuous_apply i).comp L.continuous)
    sep h p Subset.rfl le ⟨i,zero_border z⟩ b
  rw [sdiff_self,Bounds.iff_empty] at a
  exact a

theorem Local.above (h : Local m X) (p : IsCompact X) (lt : m < j)
    (i : ChainIn X c) (z : IsCycle c) : Fills X c :=
  h.global p lt.le i z (fun x hx =>
    (h.point x hx).1 j lt.ne' c ⟨i,zero_border z⟩)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma no_jump (h : Local j X) (i : ChainIn X c) (z : IsCycle c) :
    IsClopen {x : X | Bounds X (X \ {x.val}) c} := by
  have near (x : X) : ∀ᶠ y : X in 𝓝 x,
      Bounds X (X \ {y.val}) c ↔ Bounds X (X \ {x.val}) c := by
    obtain ⟨K,_,_,⟨O,op,xo,w⟩,_,t⟩ := h.basis x x.property univ isOpen_univ (mem_univ _)
    have e (y : X) (hy : y.val ∈ O) :
        Bounds X (X \ {y.val}) c ↔ Bounds X (X \ K) c :=
      ⟨t _ (w ⟨y.property,hy⟩) _ ⟨i,zero_border z⟩,
        fun g => g.mono Subset.rfl (sdiff_subset_sdiff_right
          (singleton_subset_iff.mpr (w ⟨y.property,hy⟩)))⟩
    have v : Continuous (fun y : ↥X => (y.val : E)) := continuous_subtype_val
    filter_upwards [(op.preimage v).mem_nhds (show x ∈ (fun y : ↥X => y.val) ⁻¹' O from xo)] with y hy
    exact (e y hy).trans (e x xo).symm
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_iff_mem_nhds.mpr ?_⟩
  · intro x hx
    filter_upwards [near x] with y hy
    exact fun b => hx (hy.mp b)
  · intro x hx
    filter_upwards [near x] with y hy
    exact hy.mpr hx

theorem Local.all_points (h : Local j X) (p : IsCompact X) (con : IsPreconnected X)
    (i : ChainIn X c) (z : IsCycle c) (b : ¬ Fills X c) :
    ∀ x ∈ X, ¬ Bounds X (X \ {x}) c := by
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp con
  intro x hx a
  have e := (no_jump h i z).eq_univ ⟨⟨x,hx⟩,a⟩
  apply b
  refine h.global p le_rfl i z ?_
  intro y hy
  exact (show (⟨y,hy⟩ : X) ∈ {x : X | Bounds X (X \ {x.val}) c} from e.symm ▸ mem_univ _)
end


end Route04.PD
end
open OMA.S_wp_hodge_conjecture Route04 Route04.PD Route04.Weighted

/-- Every nonzero top homology class spans. This version needs no
orientation data. Existence is supplied by the nonzero reading. -/
private theorem spans_top {n d : ℕ} {P : Set (HSpace n)}
    (s : SmoothProj n d P) {a b : Chain (2*d) (HSpace n)}
    (ha : ChainIn P a) (za : IsCycle a) (na : ¬ Fills P a)
    (hb : ChainIn P b) (zb : IsCycle b) : ∃ t : ℚ, Fills P (b - t • a) := by
  obtain ⟨x,hx⟩ := s.2.1.1
  have loc := PD.projective s
  have local_a := loc.all_points (Tube.compact s.1) s.2.1.2 ha za na x hx
  obtain ⟨t,h⟩ := Core.any (loc.point x hx).2 ⟨ha,zero_border za⟩ local_a ⟨hb,zero_border zb⟩
  refine ⟨t,?_⟩
  have rel := (show Rel P ∅ b from ⟨hb,zero_border zb⟩).sub
    ((show Rel P ∅ a from ⟨ha,zero_border za⟩).scale t)
  by_contra bad
  exact loc.all_points (Tube.compact s.1) s.2.1.2 rel.inside
    (Rel.iff_empty.mp rel).2 bad x hx h

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n P top q r hq hr
  obtain ⟨cq,nq⟩ := hq
  obtain ⟨cr,nr⟩ := hr
  push Not at nr nq
  obtain ⟨a,ha,za,ra⟩ := nr
  have s : SmoothProj n n P := Route04.Full.smooth_ambient n
  have na : ¬ Fills P a := by
    rintro ⟨u,hu,eu⟩
    exact ra (eu ▸ cr u hu)
  have values (b : Chain (2*n) (HSpace n)) (hb : ChainIn P b) (zb : IsCycle b) :
      ∃ t : ℚ, q b = t * q a ∧ r b = t * r a := by
    obtain ⟨t,u,hu,eu⟩ := spans_top s ha za na hb zb
    have e := cq u hu
    have f := cr u hu
    rw [eu,map_sub,map_smul,sub_eq_zero] at e f
    exact ⟨t,e,f⟩
  have qa : q a ≠ 0 := by
    obtain ⟨b,hb,zb,qb⟩ := nq
    obtain ⟨t,e,_⟩ := values b hb zb
    exact fun bad => qb (by rw [e,bad,mul_zero])
  refine ⟨q a / r a,div_ne_zero qa ra,?_⟩
  intro c hc zc
  obtain ⟨t,eq,er⟩ := values c hc zc
  rw [eq,er,mul_left_comm,div_mul_cancel₀ _ ra]
