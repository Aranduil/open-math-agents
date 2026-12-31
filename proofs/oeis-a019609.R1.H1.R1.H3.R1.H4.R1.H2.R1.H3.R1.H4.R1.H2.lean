import OMAReductions.R_oeis_a019609_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
-- Source: https://github.com/openai/math/tree/0a7d702/lean/OAI/NumberTheory/Transcendence
-- Credit: OpenAI (openai/math, commit 0a7d702, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (<= 4 levels below H1).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix MvPolynomial
variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]
public def glEntries (g : GL n R) : Bool × n × n → R
  | (false, i, j) => g.val i j
  | (true, i, j) => (g⁻¹).val i j
@[simp] lemma glEntries_false (g : GL n R) (i j : n) : glEntries g (false,i,j) = g.val i j := rfl
@[simp] lemma glEntries_true (g : GL n R) (i j : n) :
    glEntries g (true,i,j) = (g⁻¹).val i j := rfl
lemma glEntries_map (φ : R →+* S) (g : GL n R) :
    glEntries (GeneralLinearGroup.map φ g) = φ ∘ glEntries g := by
  funext ⟨b, i, j⟩
  cases b <;> rfl
lemma aeval_glEntries_map {K : Type*} [CommRing K] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (g : GL n R) (p : MvPolynomial (Bool × n × n) K) :
    aeval (glEntries (GeneralLinearGroup.map φ.toRingHom g)) p = φ (aeval (glEntries g) p) := by
  rw [glEntries_map, comp_aeval_apply]
  rfl
lemma aeval_glEntries_map_int (φ : R →+* S) (g : GL n R)
    (p : MvPolynomial (Bool × n × n) ℤ) :
    aeval (glEntries (GeneralLinearGroup.map φ g)) p = φ (aeval (glEntries g) p) :=
  aeval_glEntries_map φ.toIntAlgHom g p
public def GLRelations (K : Type*) [CommRing K] [Algebra K ℂ] (s : Set (GL n ℂ)) :
    Ideal (MvPolynomial (Bool × n × n) K) where
  carrier := {p | ∀ g ∈ s, aeval (glEntries g) p = 0}
  add_mem' ha hb g hg := by rw [_root_.map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := _root_.map_zero _
  smul_mem' p _ h g hg := by rw [smul_eq_mul, _root_.map_mul, h g hg, mul_zero]
lemma mem_GLRelations {K : Type*} [CommRing K] [Algebra K ℂ] {s : Set (GL n ℂ)}
    {p : MvPolynomial (Bool × n × n) K} :
    p ∈ GLRelations K s ↔ ∀ g ∈ s, aeval (glEntries g) p = 0 := .rfl
lemma comap_GLRelations (K L : Type*) [CommRing K] [CommRing L]
    [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (s : Set (GL n ℂ)) :
    (GLRelations L s).comap (MvPolynomial.map (algebraMap K L)) = GLRelations K s := by
  ext p
  simp only [Ideal.mem_comap, mem_GLRelations, aeval_def, eval₂_map,
    IsScalarTower.algebraMap_eq K L ℂ]
public def IsModelPoint (s : Set (GL n ℂ)) (x : GL n R) : Prop :=
  ∀ p ∈ GLRelations ℤ s, aeval (glEntries x) p = 0
lemma isModelPoint_of_mem {s : Set (GL n ℂ)} {x : GL n ℂ} (hx : x ∈ s) :
    IsModelPoint s x :=
  fun _ hp => mem_GLRelations.mp hp x hx
lemma IsModelPoint.map {s : Set (GL n ℂ)} {x : GL n R} (hx : IsModelPoint s x) (f : R →+* S) :
    IsModelPoint s (GeneralLinearGroup.map f x) := by
  intro p hp
  rw [aeval_glEntries_map_int, hx p hp, _root_.map_zero]
lemma IsModelPoint.of_map {s : Set (GL n ℂ)} {x : GL n R} (f : R →+* S) (hf : Function.Injective f)
    (hx : IsModelPoint s (GeneralLinearGroup.map f x)) : IsModelPoint s x := by
  intro p hp
  apply hf
  rw [← aeval_glEntries_map_int, hx p hp, _root_.map_zero]
section
variable (n R)
public def glVars (b : Bool) : Matrix n n (MvPolynomial (Bool × n × n) R) :=
  of fun i j => X (b,i,j)
variable {n} [Algebra R ℂ]
lemma glVars_mul_mem_GLRelations (s : Set (GL n ℂ)) (b : Bool) (i j : n) :
    (glVars n R b * glVars n R (!b) - 1) i j ∈ GLRelations R s := by
  intro g _
  cases b
  · have h := congrArg (fun x : Matrix n n ℂ => x i j) g.mul_inv
    simpa [mul_apply, glVars, one_apply, sub_eq_zero] using h
  · have h := congrArg (fun x : Matrix n n ℂ => x i j) g.inv_mul
    simpa [mul_apply, glVars, one_apply, sub_eq_zero] using h
end
lemma isRadical_GLRelations [Algebra R ℂ] (s : Set (GL n ℂ)) :
    (GLRelations R s).IsRadical := by
  rintro p ⟨k, h⟩ g hg
  specialize h g hg
  rw [_root_.map_pow] at h
  by_contra h'
  exact pow_ne_zero _ h' h
end OAI.NumberTheory.Transcendence.Groups
end
end
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
public def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
public def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
public def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix Groups MatrixApprox
open scoped Kronecker MvPolynomialNorm
section Tensor
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I J K I' J' K' : Type*}
public def onLast (H : Type*) [DecidableEq H] (M : Matrix (J × K) (J' × K') R) :
    Matrix ((H × J) × K) ((H × J') × K') R :=
  reindex (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm
    ((1 : Matrix H H R) ⊗ₖ M)
public def onSides (B : Type*) [DecidableEq B] (M : Matrix (I × K) (I' × K') R) :
    Matrix ((I × B) × K) ((I' × B) × K') R :=
  reindex (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (Equiv.prodCongr (Equiv.prodComm ..) (.refl _))
    (onLast B M)
variable {J'' K'' : Type*}
lemma onLast_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (I × J) × K) (j : (I × J') × K') :
    onLast I M i j =
      if i.1.1 = j.1.1 then M (i.1.2,i.2) (j.1.2,j.2) else 0 := by
  simp [onLast, one_apply]
lemma onLast_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M : Matrix (J × K) (J' × K') R)
    (N : Matrix (J' × K') (J'' × K'') R) :
    onLast I (M * N) = onLast I M * onLast I N := by
  simp [onLast, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul]
lemma map_onLast [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onLast I M).map f = onLast I (M.map f) := by
  ext
  simp [onLast_apply, apply_ite f]
lemma onLast_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onLast I (1 : Matrix (J × K) (J × K) R) = 1 := by
  simp [onLast]
lemma onSides_apply [DecidableEq I] (M : Matrix (J × K) (J' × K') R)
    (i : (J × I) × K) (j : (J' × I) × K') :
    onSides I M i j =
      if i.1.2 = j.1.2 then M (i.1.1,i.2) (j.1.1,j.2) else 0 := by
  simp [onSides, onLast_apply]
lemma onSides_mul [DecidableEq I] [Fintype I] [Fintype J'] [Fintype K']
    (M : Matrix (J × K) (J' × K') R)
    (N : Matrix (J' × K') (J'' × K'') R) :
    onSides I (M * N) = onSides I M * onSides I N := by
  simp only [onSides, reindex_apply, submatrix_mul_equiv, onLast_mul]
lemma map_onSides [DecidableEq I] (f : R →+* S)
    (M : Matrix (J × K) (J' × K') R) :
    (onSides I M).map f = onSides I (M.map f) := by
  ext
  simp [onSides_apply, apply_ite f]
lemma onSides_one [DecidableEq I] [DecidableEq J] [DecidableEq K] :
    onSides I (1 : Matrix (J × K) (J × K) R) = 1 := by
  rw [onSides, onLast_one, reindex_apply, submatrix_one_equiv]
end Tensor
variable {ι : Type} [DecidableEq ι] [Fintype ι]
public structure Endpoint (ι : Type) [DecidableEq ι] [Fintype ι] where
  period : GQ → GL ι ℂ
  orient : GQ → (n : ℕ) → [NeZero n] → GL ι (ZMod n)
public structure Transition (ι : Type) [DecidableEq ι] [Fintype ι] where
  K : IntermediateField ℚ ℂ
  valid : GQ → Prop
  grade : ι → ℕ
  src : Endpoint ι
  dst : Endpoint ι
  delta : qbar
  target : GL ι ℤ
  moves : GQ → Set (GL ι ℤ)
public def Transition.dR (t : Transition ι) (σ : GQ) (g : GL ι ℤ) : GL ι ℂ :=
  t.dst.period σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g *
    (t.src.period σ)⁻¹
public def Transition.step (t : Transition ι) (σ : GQ) (n : ℕ) [NeZero n] (g : GL ι ℤ) :
    GL ι (ZMod n) :=
  (t.dst.orient σ n)⁻¹ * GeneralLinearGroup.map (Int.castRingHom _) g *
    t.src.orient σ n
variable {J : Type} [Fintype J] [DecidableEq J]
public abbrev Poly (ι J : Type) := Matrix J J (MvPolynomial (Bool × ι × ι) ℤ)
public def run {R : Type} [CommRing R] (p : Poly ι J) (g : GL ι R) : Matrix J J R :=
  p.map (MvPolynomial.aeval (glEntries g))
omit [Fintype J] [DecidableEq J] in
lemma map_run {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Poly ι J) (g : GL ι R) :
    (run p g).map f = run p (GeneralLinearGroup.map f g) := by
  ext i j
  exact (aeval_glEntries_map_int f g _).symm
public structure Test (grade : ι → ℕ) (d : ℕ) (p : Poly ι J) : Prop where
  degree (i j) : (p i j).totalDegree ≤ d
  norm (i j) : ‖p i j‖ ≤ Real.exp d
  card : (Fintype.card J : ℝ) ≤ Real.exp d
  one : run p (1 : GL ι ℂ) = 1
  mul (g h : GL ι ℂ) :
    g.val.BlockUnitriangular grade → h.val.BlockUnitriangular grade →
    run p (g * h) = run p g * run p h
public abbrev Hol (ι : Type) [DecidableEq ι] [Fintype ι] := GL ι (PowerSeries qbar)
public structure Light (t : Transition ι) (c : ℕ) (h : Hol ι) : Prop where
  upper : h.val.BlockUnitriangular t.grade
  constant : GeneralLinearGroup.map PowerSeries.constantCoeff h = 1
  inField (v) (j : ℕ) :
    qbar.val (PowerSeries.coeff j (glEntries h v)) ∈ t.K
  height (N : ℕ) :
    Arith.affineHeight (fun i : (Bool × ι × ι) × Fin N =>
      PowerSeries.coeff i.2 (glEntries h i.1)) ≤ (c : ℝ) * N
public abbrev Sheet (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) :=
  GL ι (ZMod n)
public def simultaneous (t : Transition ι) (σ : GQ) (n : ℕ) [NeZero n]
    (p : Poly ι J) (g : GL ι ℤ) :
    Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  Matrix.of fun (u', i') (u, i) =>
    if u' = t.step σ n g * u then run p (t.dR σ g) i' i else 0
public def IsSmall (b : ℕ) (g : GL ι ℤ) : Prop := ∀ v, (glEntries g v).natAbs ≤ b
variable {n m l : ℕ} [NeZero n]
public def sandwich (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    Matrix ((Sheet ι n × J) × Fin m) ((Sheet ι n × J) × Fin l) qbar :=
  onLast (Sheet ι n) (jetMat m (run p h')) *
    onSides J F *
    onLast (Sheet ι n) (jetMat l (run p h))
lemma map_sandwich {S : Type} [CommRing S] (f : qbar →+* S)
    (p : Poly ι J) (h h' : Hol ι)
    (F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar) :
    (sandwich p h h' F).map f =
      onLast (Sheet ι n) (jetMat m
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h'))) *
      onSides J (F.map f) *
      onLast (Sheet ι n) (jetMat l
        (run p (GeneralLinearGroup.map (PowerSeries.map f) h))) := by
  simp only [sandwich, Matrix.map_mul, map_onLast, map_onSides, ← map_run, jetMat_map]
public def emb (σ : GQ) : qbar →+* ℂ := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
@[simp] lemma emb_apply (σ : GQ) (x : qbar) : emb σ x = (σ x : ℂ) := rfl
public structure Realization (t : Transition ι) (h h' : Hol ι)
    (k c n a m : ℕ) [NeZero n] where
  l : ℕ
  le : l ≤ c * m
  ge : m ≤ l
  F : Matrix (Sheet ι n × Fin m) (Sheet ι n × Fin l) qbar
  height :
    Arith.affineHeight (fun i : (Sheet ι n × Fin m) × (Sheet ι n × Fin l) =>
      F i.1 i.2) ≤ c * m * Real.log n
  invariant (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (F (u', b') (u, b)) =
      F (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b)
  model {J : Type} [Fintype J] [DecidableEq J] {p : Poly ι J} {d b : ℕ} (σ : GQ) :
    1 ≤ d → (n * a)^c * d ≤ m → Test t.grade d p → t.valid σ → 2 ≤ b → b ≤ a →
      ∃ T, (σ = 1 → T = simultaneous t σ n p t.target) ∧
        Curves.Continuation.HasModel (c*m) (-(b*m))
          (Fintype.card (Sheet ι n × J) * (m : ℝ) / b) (-(k*m))
          (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g})
          (emb σ t.delta) T ((sandwich p h h' F).map (emb σ))
public def Available (t : Transition ι) (Q : Prop) : Prop :=
  ∀ k : ℕ, ∃ (c : ℕ) (h h' : Hol ι),
    2 ≤ c ∧ Light t c h ∧ Light t c h' ∧
      ∀ {n a : ℕ} [NeZero n], 2 ≤ n → 2 ≤ a →
        ∃ b : ℕ, (Q → b = 0) ∧ ∀ {m}, (n * a)^c ≤ m → b ≤ m →
          Nonempty (Realization t h h' k c n a m)
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Function
variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}
public def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl
theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl
theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl
theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl
theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]
theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]
theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl
theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl
theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl
theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
public def piKVecMulti : MultilinearMap R (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc]
theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl
public def piKroneckerMulti : MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]
theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
public def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul
theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl
theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i, Finite (μ i)]
public def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]
variable {E : Type*} [AddCommMonoid E] [Module R E]
public def piKVecLift : MultilinearMap R (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f : MultilinearMap R (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]
theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)
theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  apply Matrix.ext; intro i k
  change ∑ j : {j // P j}, A.submatrix id Subtype.val i j * V j k = A i k
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
namespace Matrix
variable {K L : Type*} [Field K] [Field L]
variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
theorem det_submatrix_ne_zero_iff [DecidableEq q] (M : Matrix m n K)
    (hq : M.rank = Fintype.card q) (rows : q → m) (cols : q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ m, LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι, s, hs, hs', hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h : Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s, hs⟩, hi.comp _ e.injective⟩
lemma exists_independent_cols (M : Matrix m n K) (h : Fintype.card q ≤ M.rank) :
    ∃ f : q ↪ n, LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M : Matrix m n K)
    (h : Fintype.card q ≤ M.rank) :
    ∃ (f : q ↪ m) (g : q ↪ n), (M.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN : N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g, hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f, g, (N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf, hg⟩⟩
omit [Fintype m] in
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M : Matrix m n K}
    {f : q → m} {g : q → n} (h : (M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
theorem le_rank_iff_minor (M : Matrix m n K) (r : ℕ) :
    r ≤ M.rank ↔ ∃ (f : Fin r → m) (g : Fin r → n), (M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, g, h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_, _, h⟩
  · rintro ⟨f, g, h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
theorem rank_map (M : Matrix m n K) (j : K →+* L) :
    (M.map j).rank = M.rank := by
  have eqv (r : ℕ) : r ≤ (M.map j).rank ↔ r ≤ M.rank := by
    rw [le_rank_iff_minor, le_rank_iff_minor]
    apply exists_congr
    intro f
    apply exists_congr
    intro g
    rw [← j.injective.ne_iff, map_zero, j.map_det]
    rfl
  exact le_antisymm ((eqv _).mp le_rfl) ((eqv _).mpr le_rfl)
variable [Fintype p]
omit [Fintype m] in
lemma range_fromCols {R : Type*} [CommSemiring R] (M : Matrix m n R) (N : Matrix m p R) :
    (M.fromCols N).mulVecLin.range = M.mulVecLin.range ⊔ N.mulVecLin.range := by
  rw [range_mulVecLin, range_mulVecLin, range_mulVecLin, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Sum.exists, Set.mem_union]
  rfl
omit [Fintype m] in
lemma range_le_iff_rank (M : Matrix m n K) (N : Matrix m p K) :
    M.mulVecLin.range ≤ N.mulVecLin.range ↔ (M.fromCols N).rank ≤ N.rank := by
  rw [rank, rank, range_fromCols]
  constructor
  · intro h
    exact Submodule.finrank_mono (sup_le h le_rfl)
  · intro h
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right h).symm
lemma range_map_le_iff (M : Matrix m n K) (N : Matrix m p K) (j : K →+* L) :
    (M.map j).mulVecLin.range ≤ (N.map j).mulVecLin.range ↔ M.mulVecLin.range ≤ N.mulVecLin.range := by
  rw [range_le_iff_rank, range_le_iff_rank, ← fromCols_map, rank_map, rank_map]
lemma mem_range_map_iff (M : Matrix m n K) (j : K →+* L) (x : m → K) :
    j ∘ x ∈ (M.map j).mulVecLin.range ↔ x ∈ M.mulVecLin.range := by
  have := range_map_le_iff (replicateCol Unit x) M j
  simpa only [range_mulVecLin, Submodule.span_le, Set.range_subset_iff, Unique.forall_iff] using! this
omit [Fintype m] in
lemma injective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Injective M.mulVec ↔ M.rank = Fintype.card n := by
  change Function.Injective M.mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, rank]
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega
lemma surjective_mulVec_iff_rank (M : Matrix m n K) :
    Function.Surjective M.mulVec ↔ M.rank = Fintype.card m := by
  change Function.Surjective M.mulVecLin ↔ _
  rw [← LinearMap.range_eq_top, rank, ← Module.finrank_pi K]
  constructor
  · intro h; rw [h]; simp
  · exact Submodule.eq_top_of_finrank_eq
lemma injective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Injective (M.map j).mulVec ↔ Function.Injective M.mulVec := by
  rw [injective_mulVec_iff_rank, injective_mulVec_iff_rank, rank_map]
lemma surjective_mulVec_map_iff (M : Matrix m n K) (j : K →+* L) :
    Function.Surjective (M.map j).mulVec ↔ Function.Surjective M.mulVec := by
  rw [surjective_mulVec_iff_rank, surjective_mulVec_iff_rank, rank_map]
end Matrix
open Module in
lemma LinearMap.finrank_map_add_finrank_inf_ker {L : Type*} [Field L] {V W : Type*}
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (U : Submodule L V) [FiniteDimensional L U] :
    finrank L (U.map f) + finrank L ↥(U ⊓ f.ker) = finrank L U := by
  have hr : (f.domRestrict U).range = U.map f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hk : ((f.domRestrict U).ker).map U.subtype = U ⊓ f.ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, hf⟩; exact ⟨⟨x, hx⟩, hf, rfl⟩
  have hd := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [hr, ← Submodule.finrank_map_subtype_eq U, hk] at hd
  exact hd
namespace Matrix
lemma rank_add_rank_le_rank_mul_add_card {m n p K : Type*} [Field K] [Fintype n] [Fintype p]
    (M : Matrix m n K) (N : Matrix n p K) :
    M.rank + N.rank ≤ (M * N).rank + Fintype.card n := by
  rw [rank, rank, rank, mulVecLin_mul, LinearMap.range_comp]
  have hp := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hp
  have hn := M.mulVecLin.finrank_map_add_finrank_inf_ker N.mulVecLin.range
  have hk := Submodule.finrank_mono (inf_le_right (a := N.mulVecLin.range) (b := M.mulVecLin.ker))
  omega
end Matrix
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
public def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
public structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker
variable {K L X Y : Type}
public def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i
public def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)
public def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x
public def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0
public structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K
namespace Tape
variable (t : Tape K)
public def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩
public abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)
@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl
variable [Ring K]
public def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)
public def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F
public def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages
end Tape
public def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
public abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K
public def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)
variable [Ring K] [Ring L] (f : K →+* L)
theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]
theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _
theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f
theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]
theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]
namespace Tape
variable (t : Tape K)
theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl
theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl
theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]
theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
theorem msteps_zero : msteps A 0 = 1 := rfl
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
public def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
public def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp
@[simp] theorem perm_mat (e : n ≃ m) : (perm K e).mat = basisMap K e := rfl
@[simp] theorem perm_inv (e : n ≃ m) : (perm K e).inv = basisMap K e.symm := rfl
variable (K m) in
public def refl : Coord m m K := perm K (.refl _)
@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl
@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]
@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
public def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
@[simp] theorem map_mat (σ : F) : (G.map σ).mat = G.mat.map σ := rfl
@[simp] theorem map_inv (σ : F) : (G.map σ).inv = G.inv.map σ := rfl
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
public def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
public def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
public def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
@[simp] theorem kronecker_mat (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).mat = G.mat ⊗ₖ H.mat := rfl
@[simp] theorem kronecker_inv (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).inv = G.inv ⊗ₖ H.inv := rfl
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
public def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
@[simp] theorem transpose_mat (G : Coord m n K) : G.transpose.mat = G.matᵀ := rfl
@[simp] theorem transpose_inv (G : Coord m n K) : G.transpose.inv = G.invᵀ := rfl
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
public def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem ofUnits_mat [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).mat = U := rfl
@[simp] theorem ofUnits_inv [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).inv = (↑U⁻¹) := rfl
public def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
public def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal_mat (G : ι → Coord m n K) : (blockDiagonal G).mat = Matrix.blockDiagonal (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal_inv (G : ι → Coord m n K) : (blockDiagonal G).inv = Matrix.blockDiagonal (fun i => (G i).inv) := rfl
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
public def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal'_mat (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).mat = Matrix.blockDiagonal' (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal'_inv (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).inv = Matrix.blockDiagonal' (fun i => (G i).inv) := rfl
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
public def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
public def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem diagonal_mat [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).mat = Matrix.diagonal f := rfl
@[simp] theorem diagonal_inv [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).inv = Matrix.diagonal fun i => (f i)⁻¹ := rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
public def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
@[simp] theorem reindex_mat (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).mat = Matrix.reindex e f G.mat := rfl
@[simp] theorem reindex_inv (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).inv = Matrix.reindex f e G.inv := rfl
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap K M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, if_pos rfl]; exact h i
  · rw [if_neg hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
public def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem piKronecker_mat (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).mat = MatrixApprox.piKronecker (fun i => (G i).mat) := rfl
@[simp] theorem piKronecker_inv (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).inv = MatrixApprox.piKronecker (fun i => (G i).inv) := rfl
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Fintype
open scoped Kronecker
variable {m n p q K ι : Type*} [Fintype n]
public def RankErr [Field K] (e : ℝ) (A B : Matrix m n K) : Prop :=
  LowRank (e * card n) (A - B)
namespace RankErr
section
variable [Field K] {e f : ℝ} {A B B' : Matrix m n K}
theorem low (h : RankErr e A B) : LowRank (e * card n) (A - B) := h
theorem mono (h : RankErr e A B) (hle : e ≤ f) : RankErr f A B :=
  h.low.mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
theorem trans (h : RankErr e A B) (h' : RankErr f B B') : RankErr (e + f) A B' := by
  rw [RankErr, add_mul]
  simpa only [sub_add_sub_cancel] using h.low.add h'.low
theorem symm (h : RankErr e A B) : RankErr e B A := by
  rw [RankErr, ← neg_sub]
  exact h.low.neg
theorem refl (A : Matrix m n K) : RankErr 0 A A := by
  rw [RankErr, sub_self, zero_mul]
  exact LowRank.zero
theorem one (A B : Matrix m n K) : RankErr 1 A B := by
  rw [RankErr, one_mul]
  exact LowRank.width _
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = B i j)
    (hle : card {j // P j} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_cols P fun i j hj => sub_eq_zero.mpr (h i j hj)).mono hle
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = B i j)
    (hle : card {i // P i} ≤ e * (card n : ℝ)) : RankErr e A B :=
  (LowRank.of_rows P fun i j hi => sub_eq_zero.mpr (h i j hi)).mono hle
theorem mul_left [Fintype m] (h : RankErr e A B) (C : Matrix p m K) :
    RankErr e (C * A) (C * B) := by
  rw [RankErr, ← Matrix.mul_sub]
  exact h.low.mul_left C
theorem mul_right_of_card [Fintype p] (h : RankErr e A B) (C : Matrix n p K)
    (hc : card p = card n) :
    RankErr e (A * C) (B * C) := by
  rw [RankErr, ← Matrix.sub_mul, hc]
  exact h.low.mul_right C
theorem mul_right (h : RankErr e A B) (C : Matrix n n K) :
    RankErr e (A * C) (B * C) := h.mul_right_of_card C rfl
theorem mul (h : RankErr e A B) {C D : Matrix n n K} (h' : RankErr f C D) :
    RankErr (e + f) (A * C) (B * D) :=
  (h.mul_right C).trans (h'.mul_left B)
theorem smul (h : RankErr e A B) (c : K) : RankErr e (c • A) (c • B) := by
  rw [RankErr, ← smul_sub]
  exact h.low.smul c
theorem list_prod [DecidableEq n] {l : List ι} {r : ι → ℝ} {A B : ι → Matrix n n K}
    (h : ∀ i ∈ l, RankErr (r i) (A i) (B i)) :
    RankErr (l.map r).sum (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => exact RankErr.refl 1
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
theorem reindex [Fintype q] (h : RankErr e A B) (u : m ≃ p) (v : n ≃ q) :
    RankErr e (Matrix.reindex u v A) (Matrix.reindex u v B) := by
  rw [RankErr, ← card_congr v]
  exact h.low.reindex u v
theorem change [Fintype m] [Fintype p] [Fintype q] (h : RankErr e A B)
    (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) := by
  rw [RankErr, H.card, ← Coord.change_sub]
  exact h.low.change _ _
theorem change_iff [Fintype m] [Fintype p] [Fintype q] (G : Coord p m K) (H : Coord q n K) :
    RankErr e (G.change H A) (G.change H B) ↔ RankErr e A B :=
  ⟨fun h => by simpa using h.change G.symm H.symm, fun h => h.change G H⟩
section
variable [Fintype m] [Fintype p] [Fintype q] {C D : Matrix p q K}
theorem kronecker (h : RankErr e A B) (h' : RankErr f C D) :
    RankErr (e + f) (A ⊗ₖ C) (B ⊗ₖ D) := by
  rw [RankErr, card_prod, Nat.cast_mul,
    show (e+f) * ((card n : ℝ) * card q) =
      e * card n * card q + card n * (f * card q) from by ring]
  exact h.low.kronecker_sub_kronecker h'.low
theorem kronecker_left (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (C ⊗ₖ A) (C ⊗ₖ B) := by simpa using (refl C).kronecker h
theorem kronecker_right (h : RankErr e A B) (C : Matrix p q K) :
    RankErr e (A ⊗ₖ C) (B ⊗ₖ C) := by simpa using h.kronecker (refl C)
end
theorem piKronecker [Fintype ι] [DecidableEq ι] {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {A B : ∀ i, Matrix (μ i) (ν i) K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) :
    RankErr (∑ i, r i) (piKronecker A) (piKronecker B) :=
  piKronecker_lowRank_rel h
theorem blockDiagonal_avg [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * card ι) :
    RankErr e (blockDiagonal A) (blockDiagonal B) := by
  rw [RankErr, card_prod, Nat.cast_mul, ← Matrix.blockDiagonal_sub]
  apply (LowRank.blockDiagonal (fun i => (h i).low)).mono
  rw [← Finset.sum_mul, mul_comm (card n : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
theorem blockDiagonal [Fintype m] [Fintype ι] [DecidableEq ι]
    {A B : ι → Matrix m n K} (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (blockDiagonal A) (blockDiagonal B) :=
  blockDiagonal_avg h (by simp [mul_comm])
end
theorem near [NormedField K] {e : ℝ} {A B : Matrix m n K} (h : RankErr e A B) (a : ℝ) :
    Near (e * card n) a A B :=
  h.low.near a
end RankErr
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
variable {m n p q ι κ τ R S : Type*}
public def blockAt (A : Matrix (m × κ) (n × ι) R) (j : κ) (i : ι) : Matrix m n R :=
  A.submatrix (fun x => (x, j)) fun y => (y, i)
@[simp] theorem blockAt_apply (A : Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i) := rfl
theorem block_ext {A B : Matrix (m × κ) (n × ι) R}
    (h : ∀ j i, blockAt A j i = blockAt B j i) : A = B := by
  ext ⟨x, j⟩ ⟨y, i⟩
  exact congrFun (congrFun (h j i) x) y
theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × κ) (n × ι) R) (B : Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i, blockAt A j i * blockAt B i l := by
  ext x y
  simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]
section Def
variable [Zero R] [DecidableEq κ] (f : ι → κ) (A : ι → Matrix m n R)
public def route : Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0
theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0 := rfl
theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0 := by
  ext
  rw [blockAt_apply, route_apply]
  split_ifs <;> rfl
theorem route_id (B : κ → Matrix m n R) : route id B = blockDiagonal B := by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl
theorem blockAt_blockDiagonal (B : κ → Matrix m n R) (j i) :
    blockAt (blockDiagonal B) j i = if j = i then B i else 0 := by
  rw [← route_id]
  exact blockAt_route ..
theorem route_one [One R] [DecidableEq m] :
    route id (fun _ : κ => (1 : Matrix m m R)) = 1 := by
  rw [route_id]
  exact blockDiagonal_one
theorem map_route [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S] (φ : F) :
    (route f A).map φ = route f (fun i => (A i).map φ) := by
  ext
  simp [route_apply, apply_ite ⇑φ]
end Def
section Mul
variable [NonUnitalNonAssocSemiring R] [Fintype κ] [Fintype m] [DecidableEq κ]
variable (f : ι → κ) (A : ι → Matrix m n R)
theorem blockAt_mul_route (B : Matrix (p × τ) (m × κ) R) (l i) :
    blockAt (B * route f A) l i = blockAt B l (f i) * A i := by
  rw [blockAt_mul, Finset.sum_eq_single (f i)]
  · rw [blockAt_route, if_pos rfl]
  · intro j _ hj
    rw [blockAt_route, if_neg hj, Matrix.mul_zero]
  · simp
theorem route_mul [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R) :
    route g B * route f A = route (g ∘ f) (fun i => B (f i) * A i) := by
  refine block_ext fun l i => ?_
  rw [blockAt_mul_route, blockAt_route, blockAt_route, Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.zero_mul _
theorem blockAt_mul_blockDiagonal (B : Matrix (p × τ) (m × κ) R) (A : κ → Matrix m n R) (l j) :
    blockAt (B * blockDiagonal A) l j = blockAt B l j * A j := by
  rw [← route_id]
  exact blockAt_mul_route ..
theorem blockAt_blockDiagonal_mul (A : κ → Matrix p m R) (B : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt (blockDiagonal A * B) j i = A j * blockAt B j i := by
  rw [blockAt_mul, Finset.sum_eq_single j]
  · rw [blockAt_blockDiagonal, if_pos rfl]
  · intro k _ hk
    rw [blockAt_blockDiagonal, if_neg (Ne.symm hk), Matrix.zero_mul]
  · simp
theorem blockDiagonal_mul_route (B : κ → Matrix p m R) :
    blockDiagonal B * route f A = route f (fun i => B (f i) * A i) := by
  rw [← route_id, route_mul, Function.id_comp]
theorem route_mul_blockDiagonal [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R)
    (A : κ → Matrix m n R) :
    route g B * blockDiagonal A = route g (fun j => B j * A j) := by
  rw [← route_id, route_mul, Function.comp_id]
  rfl
end Mul
section BlockCoord
variable [Semiring R] [DecidableEq κ] [DecidableEq ι]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype κ] [Fintype ι]
  (G : κ → Coord p m R) (H : ι → Coord q n R)
theorem blockAt_blockDiagonal_change (A : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt ((Coord.blockDiagonal G).change (Coord.blockDiagonal H) A) j i =
      (G j).change (H i) (blockAt A j i) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv]
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul]
  rfl
theorem blockDiagonal_change_route (f : ι → κ) (A : ι → Matrix m n R) :
    (Coord.blockDiagonal G).change (Coord.blockDiagonal H) (route f A) =
      route f (fun i => (G (f i)).change (H i) (A i)) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv,
    blockDiagonal_mul_route, route_mul_blockDiagonal]
  rfl
theorem blockDiagonal_symm :
    (Coord.blockDiagonal G).symm = Coord.blockDiagonal (fun j => (G j).symm) := rfl
end BlockCoord
section Error
variable [Field R] [Fintype m] [Fintype n] [Fintype ι] [DecidableEq κ]
    {A B : ι → Matrix m n R} {e : ℝ}
theorem RankErr.route_avg (f : ι → κ) {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * Fintype.card ι) :
    RankErr e (route f A) (route f B) := by
  classical
  have hm := (RankErr.blockDiagonal_avg h hle).mul_left
    (route f (fun _ => (1 : Matrix m m R)))
  simpa only [route_mul_blockDiagonal, Matrix.one_mul] using hm
theorem RankErr.route (f : ι → κ) (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (route f A) (route f B) :=
  RankErr.route_avg f h (by simp [mul_comm])
theorem route_good (f : ι → κ) {d : ℝ}
    (good : ι → Prop) [DecidablePred good]
    (hle : Fintype.card {i // ¬ good i} ≤ d * (Fintype.card ι : ℝ))
    (he : 0 ≤ e) (h : ∀ i, good i → RankErr e (A i) (B i)) :
    RankErr (d + e) (route f A) (route f B) := by
  refine RankErr.route_avg f (r := fun i => (if ¬ good i then (1 : ℝ) else 0) + e) ?_ ?_
  · intro i
    by_cases hi : good i
    · simpa [hi] using h i hi
    · rw [if_pos hi]
      exact (RankErr.one _ _).mono (le_add_of_nonneg_right he)
  · rw [Finset.sum_add_distrib, ← Finset.sum_filter, add_mul]
    apply add_le_add _ (by simp [mul_comm])
    simpa [Fintype.card_subtype] using hle
end Error
theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a : ℝ} {A : ι → Matrix m n R}
    (h : ∀ i, MatSmall a (A i)) (f : ι → κ) :
    MatSmall a (route f A) := by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence
open Matrix
variable {m n p 𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}
    [Fintype n]
lemma analyticAt_matrix_mul (A : E → Matrix m n 𝕜) (B : E → Matrix n p 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
    (hB : ∀ i j, AnalyticAt 𝕜 (fun z => B z i j) x) (i : m) (j : p) :
    AnalyticAt 𝕜 (fun z => (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)
variable [DecidableEq n]
section
variable (A : E → Matrix n n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
include hA
lemma analyticAt_det : AnalyticAt 𝕜 (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)
lemma analyticAt_adjugate (i j) :
    AnalyticAt 𝕜 (fun z => (A z).adjugate i j) x := by
  simp only [adjugate_apply]
  apply analyticAt_det
  intro i' j'
  by_cases h : i' = j
  · subst i'
    simp only [updateRow_self]
    exact analyticAt_const
  · simp only [updateRow_ne h]
    exact hA i' j'
lemma analyticAt_matrix_inv (hne : (A x).det ≠ 0) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((analyticAt_det A hA).inv hne).mul (analyticAt_adjugate A hA i j)
end
lemma analyticAt_GL_inv (A : E → GL n 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => (A z).val i j) x) (i j) :
    AnalyticAt 𝕜 (fun z => (A z)⁻¹.val i j) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact analyticAt_matrix_inv _ hA (Matrix.isUnits_det_units (A x)).ne_zero i j
end OAI.NumberTheory.Transcendence
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Matrix MatrixApprox
open scoped Kronecker
variable {A : Finset ℂ}
public structure Display (ι : U A → Type*) (S : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  move {x y : U A} : πpath x y → Matrix (ι y) (ι x) ℂ
namespace Display
variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)
public abbrev write (x) := (D.chart x).mat
public abbrev read (x) := (D.chart x).inv
public def paint {x y : U A} (p : πpath x y) : Matrix S S ℂ :=
  (D.chart y).change (D.chart x) (D.move p)
lemma paint_write {x y : U A} (p : πpath x y) :
    D.paint p * D.write x = D.write y * D.move p :=
  Coord.change_mul_mat ..
lemma read_paint {x y : U A} (p : πpath x y) :
    D.read y * D.paint p = D.move p * D.read x := by
  classical
  rw [paint, Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [read]
variable {H H' : Type*} {x y : U A}
public def ins (r : H → ι x) : Matrix S H ℂ := (D.write x).submatrix id r
public def out (r : H → ι x) : Matrix H S ℂ := (D.read x).submatrix r id
lemma out_paint_ins (r : H → ι x) (r' : H' → ι y) (p : πpath x y) :
    D.out r' * D.paint p * D.ins r = (D.move p).submatrix r' r := by
  classical
  change (D.read y * D.paint p * D.write x).submatrix r' r = _
  rw [Matrix.mul_assoc, D.paint_write, ← Matrix.mul_assoc]
  simp [read, write]
public def page (r : H → ι x) : Matrix S H (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i (r j)
public def scan (r : H → ι x) : Matrix H S (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.move (direct (toU _ z) x) * D.read (toU _ z)) (r i) j
variable [∀ x, DecidableEq (ι x)]
public structure Sound : Prop where
  refl (x : U A) : D.move (.refl x) = 1
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    D.move (p.trans q) = D.move q * D.move p
  analytic (x : U A) (i j) : AnalyticAt ℂ (fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i j) (x : ℂ)
namespace Sound
variable {D} (h : D.Sound)
include h
lemma paint_trans {z} (p : πpath x y) (q : πpath y z) :
    D.paint (p.trans q) = D.paint q * D.paint p := by
  rw [paint, h.trans]
  exact Coord.change_mul ..
lemma paint_analytic (i j) :
    AnalyticAt ℂ (fun z => D.paint (direct x (toU _ z)) i j) (x : ℂ) :=
  analyticAt_matrix_mul _ (fun _ => D.read x)
    (h.analytic x) (fun _ _ => analyticAt_const) i j
variable [DecidableEq S]
lemma paint_refl (x : U A) : D.paint (.refl x) = 1 := by
  rw [paint, h.refl, Coord.change_one]
public def iso (p : πpath x y) : GL S ℂ where
  val := D.paint p
  inv := D.paint p.symm
  val_inv := by rw [← h.paint_trans, Path.Homotopic.Quotient.symm_trans, h.paint_refl]
  inv_val := by rw [← h.paint_trans, Path.Homotopic.Quotient.trans_symm, h.paint_refl]
public def system : System A S where
  T := D.paint
  refl := h.paint_refl
  trans := h.paint_trans
  analytic _ := h.paint_analytic
  analytic_rev x i j := by
    simp_rw [← direct_symm x]
    exact analyticAt_GL_inv (fun z => h.iso (direct x (toU _ z))) h.paint_analytic i j
lemma H_mul (r : H → ι x) :
    h.system.H x * (D.ins r).map PowerSeries.C = D.page r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [page, of_apply]
  simp_rw [← D.paint_write]
  simp only [Matrix.mul_apply, System.H, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (h.paint_analytic _ _) analyticAt_const, taylorSeries_const]
    rfl
  exact fun _ _ => (h.paint_analytic _ _).mul analyticAt_const
lemma mul_I (r : H → ι x) :
    (D.out r).map PowerSeries.C * h.system.I x = D.scan r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [scan, of_apply]
  simp_rw [← D.read_paint]
  simp only [Matrix.mul_apply, System.I, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_const_mul]
    rfl
  exact fun _ _ => analyticAt_const.mul (h.system.analytic_rev _ _ _)
lemma fullG (r : H → ι x) (r' : H' → ι y)
    (m t : ℕ) (z : ℕ → U A) (hx : z 0 = x) (hy : z t = y) :
    h.system.fullG m t z (D.ins r) (D.out r') =
      jetMat m (D.scan r') *
        ((1 : Matrix S S ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
      jetMat (len m t) (D.page r) := by
  simp only [← h.H_mul, ← h.mul_I, jetMat_mul, jetMat_C, System.fullG,
    System.full, Matrix.mul_assoc, hx, hy]
lemma out_transfer_ins (r : H → ι x) (r' : H' → ι y)
    {x' y'} (p : πpath x' y') (hx : x' = x) (hy : y' = y) :
    D.out r' * h.system.T p * D.ins r =
      (D.move (p.cast hx.symm hy.symm)).submatrix r' r := by
  subst x' y'
  simpa [system] using D.out_paint_ins r r' p
end Sound
end Display
public structure Wreath (ι : U A → Type*) (S J : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  act {x y : U A} : πpath x y → (ι x ≃ ι y)
  block {x y : U A} : πpath x y → ι x → Matrix J J ℂ
namespace Wreath
variable {ι : U A → Type*} {S J : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (W : Wreath ι S J) {x y : U A} [Fintype J] [DecidableEq J]
public structure Sound : Prop where
  refl (x : U A) : W.act (.refl x) = .refl _
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    W.act (p.trans q) = (W.act p).trans (W.act q)
  refl_block (x : U A) (i) : W.block (.refl x) i = 1
  trans_block {x y z : U A} (p : πpath x y) (q : πpath y z) (i) :
    W.block (p.trans q) i = W.block q (W.act p i) * W.block p i
  analytic_chart (x : U A) (s i) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) i)) (x : ℂ)
  analytic_block (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    W.block (direct x (toU _ z)) i a b) (x : ℂ)
  analytic_chart_rev (x : U A) (i s) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) i) s) (x : ℂ)
  analytic_block_rev (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    let p := direct x (toU _ z)
    W.block p.symm (W.act p i) a b) (x : ℂ)
lemma Sound.symm {W : Wreath ι S J} (h : W.Sound) (p : πpath x y) :
    W.act p.symm = (W.act p).symm := by
  ext i
  apply (W.act p).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← h.trans,
      Path.Homotopic.Quotient.symm_trans, h.refl]
  rfl
variable [∀ x, DecidableEq (ι x)]
public def display : Display (fun x => ι x × J) (S × J) where
  chart x := (W.chart x).kronecker (.refl ℂ J)
  move p := (route (W.act p) (W.block p)).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)
omit [DecidableEq J] in
lemma move_apply (p : πpath x y) (i j) :
    W.display.move p i j =
      if i.1 = W.act p j.1 then W.block p j.1 i.2 j.2 else 0 :=
  rfl
lemma write_def (x : U A) : W.display.write x = (W.chart x).mat ⊗ₖ 1 := by
  simp [Display.write, display]
lemma read_def (x : U A) : W.display.read x = (W.chart x).inv ⊗ₖ 1 := by
  simp [Display.read, display]
lemma write_move_apply (p : πpath x y) (i j) :
    (W.display.write y * W.display.move p) i j =
      (W.chart y).mat i.1 (W.act p j.1) * W.block p j.1 i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, write_def]
  simp [W.move_apply, one_apply]
lemma move_read_apply (p : πpath x y) (i j) :
    (W.display.move p * W.display.read x) i j =
      W.block p ((W.act p).symm i.1) i.2 j.2 * (W.chart x).inv ((W.act p).symm i.1) j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, read_def]
  simp [W.move_apply, one_apply, ← Equiv.symm_apply_eq]
namespace Sound
variable {W} (h : W.Sound)
include h
lemma display : W.display.Sound where
  refl x := by
    simp only [Wreath.display, h.refl, Equiv.coe_refl]
    rw [show W.block (.refl x) = _ from funext (h.refl_block x)]
    rw [route_one, submatrix_one_equiv]
  trans p q := by
    simp only [Wreath.display]
    rw [submatrix_mul_equiv, route_mul, h.trans,
      show W.block (p.trans q) = _ from funext (h.trans_block p q)]
    rfl
  analytic x i j := by
    simp_rw [W.write_move_apply]
    exact (h.analytic_chart x _ _).mul (h.analytic_block x _ _ _)
variable {H : Type*} (r : H → ι x)
lemma page_eq (F : Matrix S H (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ s i, taylorSeries x (fun z =>
      (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) (r i))) = F s i)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      W.block (direct x (toU _ z)) (r i) a b) = M a b) :
    W.display.page (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.page, of_apply, W.write_move_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [taylorSeries_fun_mul (h.analytic_chart _ _ _) (h.analytic_block _ _ _ _), hf, hm]
  rfl
lemma scan_eq (F : Matrix H S (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ i s, taylorSeries x (fun z =>
      (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) (r i)) s) = F i s)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      let p := direct x (toU _ z)
      W.block p.symm (W.act p (r i)) a b) = M a b) :
    W.display.scan (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.scan, of_apply, W.move_read_apply, Prod.map_fst, Prod.map_snd, id_eq]
  simp_rw [← direct_symm x, h.symm, Equiv.symm_symm]
  rw [taylorSeries_fun_mul (h.analytic_block_rev _ _ _ _) (h.analytic_chart_rev _ _ _), hf,
      hm, mul_comm]
  rfl
end Sound
variable {a b : ℝ} {p : πpath x y}
omit [DecidableEq J]
lemma move_small (hb : ∀ i, MatSmall a (W.block p i)) :
    MatSmall a (W.display.move p) :=
  (MatSmall.route hb (W.act p)).submatrix _ _
lemma chart_small (h : (W.chart x).Small b) :
    (W.display.chart x).Small b := by
  change ((W.chart x).kronecker _).Small _
  rw [← add_zero b]
  exact h.kronecker (Coord.refl_small ..)
lemma paint_small (hb : ∀ i, MatSmall a (W.block p i))
    (hx : (W.chart x).Small b) (hy : (W.chart y).Small b) :
    MatSmall (b + a + Real.log (Fintype.card (ι y × J)) + b +
      Real.log (Fintype.card (ι x × J))) (W.display.paint p) :=
  (W.move_small hb).change (W.chart_small hy) (W.chart_small hx)
end Wreath
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end
section
section
noncomputable section
open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset
namespace Matrix
variable {m n p q r s R S : Type*}
section Block
public def prodBlock (A : Matrix (m × p) (n × q) R) : Matrix m n (Matrix p q R) :=
  (comp ..).symm A
variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)
theorem prodBlock_injective :
    Function.Injective (prodBlock (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  (comp ..).symm.injective
theorem prodBlock_ext {A B : Matrix (m × p) (n × q) R}
    (h : ∀ i j, A.prodBlock i j = B.prodBlock i j) : A = B :=
  prodBlock_injective (Matrix.ext h)
@[simp]
theorem prodBlock_apply (k l) : A.prodBlock i j k l = A (i, k) (j, l) := rfl
theorem prodBlock_zero [Zero R] : (0 : Matrix (m × p) (n × q) R).prodBlock i j = 0 := rfl
theorem prodBlock_add [Add R] :
    (A + B).prodBlock i j = A.prodBlock i j + B.prodBlock i j := rfl
theorem prodBlock_sub [Sub R] :
    (A - B).prodBlock i j = A.prodBlock i j - B.prodBlock i j := rfl
theorem prodBlock_smul [SMul S R] (a : S) :
    (a • A).prodBlock i j = a • A.prodBlock i j := rfl
theorem prodBlock_sum {ι : Type*} [AddCommMonoid R]
    (t : Finset ι) (F : ι → Matrix (m × p) (n × q) R) (i : m) (j : n) :
    (∑ k ∈ t, F k).prodBlock i j = ∑ k ∈ t, (F k).prodBlock i j := by
  ext; simp only [prodBlock_apply, Matrix.sum_apply]
theorem prodBlock_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] (i' : m) :
    (1 : Matrix (m × p) (m × p) R).prodBlock i i' = if i = i' then 1 else 0 := by
  ext
  by_cases h : i = i' <;> simp [h, Matrix.one_apply]
theorem prodBlock_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (B : Matrix (n × q) (r × s) R) (i : m) (j : r) :
    (A * B).prodBlock i j = ∑ k, A.prodBlock i k * B.prodBlock k j := by
  ext; simp only [prodBlock_apply, Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
theorem prodBlock_kronecker [Semiring R]
    (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    (A ⊗ₖ B).prodBlock i j = A i j • B := rfl
end Block
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}
section Basic
variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]
theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'
theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i
theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)
theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)
theorem opNorm_mono {A : Matrix m n R} {B : Matrix m n S}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)
theorem opNorm_map_le (A : Matrix m n R) (f : R → S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ :=
  opNorm_mono fun _ _ => hf _
theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1 : Matrix m m R)‖ ≤ 1 := by
  change ‖diagonal (fun _ : m => (1 : R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
theorem opNorm_transpose_le (A : Matrix m n R) :
    ‖Aᵀ‖ ≤ Fintype.card m * ‖A‖ :=
  opNorm_le_card (norm_nonneg _) fun _ _ => A.entry_le_opNorm _ _
theorem opNorm_submatrix_le (A : Matrix m n R) (u : p → m) {v : q → n} (hv : Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl
theorem opNorm_submatrix_equiv (A : Matrix m n R) (u : p ≃ m) (v : q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖ := by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective
theorem opNorm_reindex (A : Matrix m n R) (u : m ≃ p) (v : n ≃ q) :
    ‖reindex u v A‖ = ‖A‖ :=
  A.opNorm_submatrix_equiv u.symm v.symm
theorem opNorm_comp_le (A : Matrix m n (Matrix p q R)) :
    ‖comp _ _ _ _ _ A‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm i.1)
  rw [Fintype.sum_prod_type]
  exact sum_le_sum (fun j _ => (A i.1 j).row_le_opNorm i.2)
theorem opNorm_le_prodBlock (A : Matrix (m × p) (n × q) R) :
    ‖A‖ ≤ ‖A.prodBlock‖ :=
  A.prodBlock.opNorm_comp_le
theorem opNorm_le_card_block {A : Matrix (m × p) (n × q) R} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A.prodBlock i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c :=
  A.opNorm_le_prodBlock.trans (opNorm_le_card hc h)
theorem opNorm_block_le (A : Matrix (m × p) (n × q) R) (i j) :
    ‖A.prodBlock i j‖ ≤ ‖A‖ :=
  A.opNorm_submatrix_le (Prod.mk i) (v := Prod.mk j) (fun _ _ => congrArg Prod.snd)
theorem opNorm_fromRows_le (A : Matrix m n R) (B : Matrix p n R) :
    ‖fromRows A B‖ ≤ max ‖A‖ ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  rintro (i | i)
  · exact (A.row_le_opNorm i).trans (le_max_left _ _)
  · exact (B.row_le_opNorm i).trans (le_max_right _ _)
theorem opNorm_fromCols_le (A : Matrix m n R) (B : Matrix m q R) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  rw [opNorm_le_iff (by positivity)]
  intro i
  rw [Fintype.sum_sum_type]
  exact add_le_add (A.row_le_opNorm i) (B.row_le_opNorm i)
theorem opNorm_fromBlocks_le (A : Matrix m n R) (B : Matrix m q R)
    (C : Matrix p n R) (D : Matrix p q R) :
    ‖fromBlocks A B C D‖ ≤ max (‖A‖ + ‖B‖) (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (opNorm_fromRows_le ..).trans
    (max_le_max (opNorm_fromCols_le A B) (opNorm_fromCols_le C D))
theorem opNorm_blockDiagonal_le [DecidableEq p] {A : p → Matrix m n R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply, apply_ite (‖·‖)]
theorem opNorm_blockDiagonal'_le [DecidableEq p] {ι κ : p → Type*}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {A : ∀ i, Matrix (ι i) (κ i) R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal' A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨k, i⟩
  rw [Fintype.sum_sigma, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [blockDiagonal'_apply_eq]
    exact ((A k).row_le_opNorm i).trans (h k)
  intro k' _ hk
  simp only [blockDiagonal'_apply_ne _ _ _ hk.symm, norm_zero, sum_const_zero]
end Basic
theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _
namespace Norms.Operator
scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance : CompleteSpace (m → n → R))
end Norms.Operator
section Analytic
variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x : E}
theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f : E → Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j, AnalyticAt K (fun z => f z i j) x := by
  have ha : AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x := by
    let e : Matrix m n R ≃L[K] (m → n → R) := ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f := fun z i j => f z i j) h
  rw [ha, analyticAt_pi_iff (f := fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f := fun j z => f z i j)
theorem _root_.AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f : E → Matrix m n R} (h : AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j
theorem _root_.AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f : E → Matrix m n R} {g : E → Matrix n p R}
    (h : AnalyticAt K f x) (k : AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (h.op_apply i t).fun_mul (k.op_apply t j)
theorem _root_.AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f : E → Matrix m m R} (h : AnalyticAt K f x) (k : IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f := f) (x := x) h
end Analytic
end Matrix
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
  {A : Matrix m n R} {c : ℝ}
theorem MatSmall.of_op (h : ‖A‖ ≤ Real.exp c) : MatSmall c A :=
  fun i j => (A.entry_le_opNorm i j).trans h
theorem MatSmall.op (h : MatSmall c A) :
    ‖A‖ ≤ Fintype.card n * Real.exp c :=
  Matrix.opNorm_le_card (Real.exp_pos c).le h
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
variable {A : Finset ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace System
open Path.Homotopic.Quotient
variable (s : System A ι) {x y z : U A} {R : ℝ}
theorem mul_symm (p : πpath x y) : s.T p * s.T p.symm = 1 := by
  rw [← s.trans, symm_trans, s.refl]
theorem symm_mul (p : πpath x y) : s.T p.symm * s.T p = 1 := by
  rw [← s.trans, trans_symm, s.refl]
theorem symm (p : πpath x y) : s.T p.symm = (s.T p)⁻¹ :=
  (inv_eq_right_inv (s.mul_symm p)).symm
public def iso (p : πpath x y) : (Matrix ι ι ℂ)ˣ :=
  ⟨s.T p, s.T p.symm, s.mul_symm p, s.symm_mul p⟩
public def forward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct x (toU A w))
public def backward (x : U A) (w : ℂ) : Matrix ι ι ℂ :=
  s.T (direct (toU A w) x)
theorem forward_mul_backward (x : U A) (w : ℂ) :
    s.forward x w * s.backward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.mul_symm (direct x (toU A w))
theorem backward_mul_forward (x : U A) (w : ℂ) :
    s.backward x w * s.forward x w = 1 := by
  simpa [forward, backward, direct_symm] using s.symm_mul (direct x (toU A w))
@[simp] theorem forward_coe (x y : U A) : s.forward x y = s.T (direct x y) := by
  rw [forward, toU_coe]
@[simp] theorem backward_coe (x y : U A) : s.backward x y = s.T (direct y x) := by
  rw [backward, toU_coe]
theorem forward_center (x : U A) : AnalyticAt ℂ (s.forward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic x)
theorem backward_center (x : U A) : AnalyticAt ℂ (s.backward x) (x : ℂ) :=
  analyticAt_op_iff.mpr (s.analytic_rev x)
theorem analytic_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => s.T (direct (toU A p.1) (toU A p.2))) (x,y) := by
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      s.forward y p.2 * s.T (direct x y) * s.backward x p.1) (x,y) :=
    (((s.forward_center y).comp_of_eq analyticAt_snd rfl).op_mul analyticAt_const).op_mul
      ((s.backward_center x).comp_of_eq analyticAt_fst rfl)
  refine ha.congr ?_
  have ht : Tendsto (fun p : ℂ × ℂ => (toU A p.1, toU A p.2)) (𝓝 (x,y)) (𝓝 (x,y)) :=
    ((tendsto_toU x).comp (continuous_fst.continuousAt (x := ((x:ℂ),(y:ℂ))))).prodMk_nhds
      ((tendsto_toU y).comp (continuous_snd.continuousAt (x := ((x:ℂ),(y:ℂ)))))
  filter_upwards [ht.eventually (eventually_direct_square h)] with p hp
  rw [forward, ← s.trans, hp, s.trans, Matrix.mul_assoc,
    show s.T (direct x (toU A p.1)) * _ = 1 from s.forward_mul_backward x p.1, Matrix.mul_one]
theorem continuous_direct (h : segment ℝ (x : ℂ) y ⊆ U A) :
    ContinuousAt (fun p : U A × U A => s.T (direct p.1 p.2)) (x,y) := by
  have ht : ContinuousAt (fun p : U A × U A => ((p.1 : ℂ), (p.2 : ℂ))) (x,y) :=
    (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).continuousAt
  refine ((s.analytic_direct h).continuousAt.comp_of_eq ht rfl).congr ?_
  exact .of_forall fun p => by simp only [Function.comp_apply]; rw [toU_coe, toU_coe]
theorem forward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.forward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.forward y w * s.T (direct x y)) := by
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans h)] with w hw
  rw [forward, forward, ← s.trans, hw]
theorem backward_germ (h : segment ℝ (x : ℂ) y ⊆ U A) :
    s.backward x =ᶠ[𝓝 (y : ℂ)] (fun w => s.T (direct y x) * s.backward y w) := by
  rw [segment_symm] at h
  filter_upwards [(tendsto_toU y).eventually (eventually_direct_trans_left h)] with w hw
  rw [backward, backward, ← s.trans, hw]
theorem analytic_forward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.forward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact ((s.forward_center y).op_mul analyticAt_const).congr (s.forward_germ (y := y) h).symm
theorem analytic_backward {w : ℂ} (h : segment ℝ (x : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.backward x) w := by
  let y : U A := ⟨w, h (right_mem_segment ..)⟩
  exact (analyticAt_const.op_mul (s.backward_center y)).congr (s.backward_germ (y := y) h).symm
public def Control (R b : ℝ) : Prop :=
  ∀ ⦃x y : U A⦄, Edge R x y → ‖s.T (direct x y)‖ ≤ exp b
theorem exists_control (hR : 0 < R) : ∃ b : ℝ, 1 ≤ b ∧ s.Control R b := by
  have hc : ContinuousOn (fun p : U A × U A => s.T (direct p.1 p.2))
      {p | Edge R p.1 p.2} := by
    rintro ⟨x,y⟩ hp
    exact (s.continuous_direct (Edge.segment_subset hp)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_edges A hR).bddAbove_image hc.norm
  refine ⟨max C 1, le_max_right .., fun x y h => ?_⟩
  exact (hC ⟨(x,y),h,rfl⟩).trans
    ((le_max_left ..).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
variable {s} {b : ℝ}
theorem Control.short (h : s.Control R b) {p : πpath x y} {n : ℕ}
    (hp : Short R n p) : ‖s.T p‖ ≤ exp (n * b) := by
  induction hp with
  | refl => simpa [s.refl] using opNorm_one_le
  | step _ he ih =>
    rw [s.trans, Nat.cast_add, add_mul, Nat.cast_one, one_mul,
      add_comm, Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h he) ih (norm_nonneg _) (Real.exp_nonneg _))
theorem Control.weaken (h : s.Control R b) {b' : ℝ} (hb : b ≤ b') :
    s.Control R b' :=
  fun _ _ he => (h he).trans (Real.exp_le_exp.mpr hb)
theorem Control.restrict (h : s.Control R b) {S : ℝ} (hS : 0 < S) (hle : S ≤ R) :
    s.Control S b :=
  fun _ _ he => h (he.mono hS hle)
end System
variable {z : ℕ → U A} {R δ : ℝ} {t i : ℕ}
open Path.Homotopic.Quotient
theorem path_step (z : ℕ → U A) (i : ℕ) :
    path (i+1) z = (path i z).trans (direct (z i) (z (i+1))) := by
  induction i generalizing z with
  | zero => simp [path]
  | succ i ih =>
    rw [path, ih, ← trans_assoc]
    rfl
theorem Chain.edge (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    Edge R (z i) (z (i+1)) :=
  .of_dist (hz.inCore hi.le) (hz.inCore hi) ((hz.dist_le hi).trans hδ)
theorem Chain.short (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i ≤ t) :
    Short R i (path i z) := by
  induction i with
  | zero => exact Short.refl (hz.inCore hi)
  | succ i ih =>
    rw [path_step]
    exact (ih (Nat.le_of_succ_le hi)).step (hz.edge hδ hi)
namespace System
variable (s : System A ι)
public def along (z : ℕ → U A) (i : ℕ) (w : ℂ) : Matrix ι ι ℂ :=
  s.forward (z i) w * s.T (path i z)
theorem along_zero : s.along z 0 = s.forward (z 0) := by
  ext w
  simp [along, path, s.refl]
theorem along_germ (hz : Chain R δ t z) (hδ : δ ≤ 1 / R / 2) (hi : i < t) :
    s.along z i =ᶠ[𝓝 (z (i+1) : ℂ)] s.along z (i+1) := by
  filter_upwards [s.forward_germ (hz.edge hδ hi).segment_subset] with w hw
  rw [along, along, hw, path_step, s.trans, Matrix.mul_assoc]
theorem analytic_along {w : ℂ} (h : segment ℝ (z i : ℂ) w ⊆ U A) :
    AnalyticAt ℂ (s.along z i) w :=
  (s.analytic_forward h).op_mul analyticAt_const
end System
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Path.Homotopic.Quotient Kernel Filter Set
open scoped unitInterval
variable {A : Finset ℂ} {x y : U A} {t : ℕ}
public def Traces (p : πpath x y) (t : ℕ) (z : ℕ → U A) : Prop :=
  ∃ (hx : z 0 = x) (hy : z t = y), path t z = p.cast hx hy
variable {p : πpath x y} {z : ℕ → U A}
lemma Traces.source (h : Traces p t z) : z 0 = x :=
  h.choose
lemma Traces.target (h : Traces p t z) : z t = y :=
  h.choose_spec.choose
lemma Traces.path_eq (h : Traces p t z) : path t z = p.cast h.source h.target :=
  h.choose_spec.choose_spec
private lemma uniform_partition (ht : 0 < t) :
    ∃ s : ℕ → I, s 0 = 0 ∧ s t = 1 ∧ ∀ i, dist (s i) (s (i+1)) ≤ 1 / (t : ℝ) := by
  have ht' := Nat.cast_pos (α := ℝ) |>.mpr ht
  refine ⟨fun i => projIcc 0 1 zero_le_one ((i:ℝ) / t), ?_, ?_, fun i => ?_⟩
  · simp
  · simp [ht'.ne']
  refine ((LipschitzWith.projIcc _).dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq, ← sub_div]
  simp [abs_of_pos ht']
private lemma sample {R : ℝ} (γ : Path x y) (s : ℕ → I)
    (hs : s 0 = 0) (ht : s t = 1)
    (h : ∀ i r, r ∈ uIcc (s i) (s (i+1)) → Edge R (γ (s i)) (γ r)) :
    Traces (mk γ) t (fun i => γ (s i)) := by
  have key (i : ℕ) : path i (fun i => γ (s i)) = mk (γ.subpath (s 0) (s i)) := by
    induction i with
    | zero => rw [path, γ.subpath_self, mk_refl]
    | succ i ih =>
      have E : mk (γ.subpath (s i) (s (i+1))) = direct (γ (s i)) (γ (s (i+1))) := by
        refine eq_direct (convex_bubble (γ (s i))) (bubble_subset _) fun b => ?_
        obtain ⟨r,hr,hr'⟩ := (γ.range_subpath (s i) (s (i+1))).le (mem_range_self b)
        rw [← hr']
        exact (h i r hr).mem_bubble
      rw [path_step, ih, ← E, ← mk_trans]
      exact eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩
  unfold Traces
  rw [key]
  change ∃ (hx : γ (s 0) = x) (hy : γ (s t) = y),
    mk (γ.subpath (s 0) (s t)) = (mk γ).cast hx hy
  rw [hs, ht]
  exact ⟨γ.source, γ.target, by rw [γ.subpath_zero_one, mk_cast]⟩
lemma eventually_sample (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ z, (∀ i, InCore R (z i)) ∧ (∀ i, dist (z i) (z (i+1)) ≤ δ) ∧ Traces p t z := by
  induction p using πpath.ind with | mk γ =>
  filter_upwards [eventually_gt_atTop 0,
      eventually_subset_core (isCompact_range γ.continuous)] with R hR hc δ hδ
  obtain ⟨ε, hε, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous)
    (min δ (1 / R / 2)) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop |>.eventually (gt_mem_nhds hε)]
    with t ht (het : 1 / (t : ℝ) < ε)
  obtain ⟨s,h₀,h₁,hs⟩ := uniform_partition ht
  have core r := hc (mem_range_self r)
  refine ⟨_, fun i => core (s i),
    fun i => (hcont ((hs i).trans_lt het)).le.trans (min_le_left ..),
    sample (R := R) γ s h₀ h₁ ?_⟩
  intro i r hr
  have hd : dist (s i) r ≤ dist (s i) (s (i+1)) := by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact Real.dist_le_of_mem_uIcc left_mem_uIcc hr
  exact .of_dist (core _) (core _)
    ((hcont ((hd.trans (hs i)).trans_lt het)).le.trans (min_le_right ..))
lemma path_square {z' : ℕ → U A} {R S : ℝ}
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) :
    (path t z).trans (direct (z t) (z' t)) = (direct (z 0) (z' 0)).trans (path t z') := by
  induction t with
  | zero => rw [path, path, refl_trans, trans_refl]
  | succ i ih =>
    specialize ih (fun j hj => he j (by omega)) (fun j hj => he' j (by omega))
      (fun j hj => h j (by omega))
    rw [path_step, path_step, ← trans_assoc _ (path i z'), ← ih, trans_assoc, trans_assoc,
      (he i (by omega)).direct_trans (h _ le_rfl),
      (h i (by omega)).direct_trans (he' i (by omega))]
lemma Traces.congr {z' : ℕ → U A} {R S : ℝ} (hz : Traces p t z)
    (hx : z' 0 = x) (hy : z' t = y)
    (he : ∀ i < t, Edge R (z i) (z (i+1))) (he' : ∀ i < t, Edge S (z' i) (z' (i+1)))
    (h : ∀ i ≤ t, Edge S (z i) (z' i)) : Traces p t z' := by
  have aux {a b c d : U A} (h₁ : a = x) (h₂ : b = y) (h₃ : c = x) (h₄ : d = y)
      {q : πpath c d} (e : (p.cast h₁ h₂).trans (direct b d) = (direct a c).trans q) :
      q = p.cast h₃ h₄ := by
    subst a b c d
    simpa using e.symm
  have e := path_square he he' h
  rw [hz.path_eq] at e
  exact ⟨hx, hy, aux _ _ hx hy e⟩
private lemma perturb {R δ ε : ℝ} (hR : 1 ≤ R) (hδ : 3 * ε ≤ δ) (hε : 3 * ε ≤ 1 / (2 * R) / 2)
    (hc : ∀ i, InCore R (z i)) (hd : ∀ i, dist (z i) (z (i+1)) ≤ ε)
    (hz : Traces p t z)
    {w : ℕ → ℂ} (hx : w 0 = x) (hy : w t = y) (hw : ∀ i, dist (z i : ℂ) (w i) ≤ ε) :
    ∃ z', (∀ i, w i = (z' i : ℂ)) ∧ Chain (2 * R) δ t z' ∧ Traces p t z' := by
  have hε0 := dist_nonneg.trans (hd 0)
  have hr := one_pos.trans_le hR
  have hε' : ε ≤ 1 / R / 2 := by rw [mul_comm 2, ← div_div] at hε; linarith
  let z' (i) : U A :=
    ⟨w i, (hc i).ball_subset (Metric.mem_ball'.mpr <|
      ((hw i).trans hε').trans_lt (half_lt_self (by positivity)))⟩
  have hw : ∀ i, dist (z i) (z' i) ≤ ε := hw
  have hc' i := (hc i).of_close hR ((hw i).trans hε')
  have hd' i : dist (z' i) (z' (i+1)) ≤ 3 * ε := by
    linarith [hd i, hw i, hw (i+1), dist_triangle4 (z' i) (z i) (z (i+1)) (z' (i+1)),
      dist_comm (z i) (z' i)]
  exact ⟨z', fun _ => rfl, ⟨fun _ => hc' _, fun _ => (hd' _).trans hδ⟩,
    hz.congr (Subtype.ext hx) (Subtype.ext hy)
      (fun i _ => .of_dist (hc i) (hc _) ((hd i).trans hε'))
      (fun i _ => .of_dist (hc' i) (hc' _) ((hd' i).trans hε))
      (fun i _ => .of_dist ((hc i).mono hr (by linarith)) (hc' _) (by linarith [hw i]))⟩
variable {K : Type*}
lemma eventually_tracing_pi {ι : Type*} [Finite ι] {A : ι → Finset ℂ}
    {x y : ∀ v, U (A v)} {f : K → ι → ℂ} (hf : DenseRange f)
    {a b : K} (ha : ∀ v, f a v = x v) (hb : ∀ v, f b v = y v)
    (p : ∀ v, πpath (x v) (y v)) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∀ v, ∃ z : ℕ → U (A v), (∀ i, f (w i) v = z i) ∧ Chain R δ t z ∧ Traces (p v) t z := by
  cases nonempty_fintype ι
  have h : Tendsto (fun R : ℝ => R / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_all.mpr fun v => eventually_sample (p v))]
    with R hR hs δ hδ
  rw [show R = 2 * (R / 2) by ring]
  generalize R / 2 = S at hR hs ⊢
  let ε := min δ (1 / (2*S) / 2) / 3
  have hs' := one_pos.trans_le hR
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun v => hs v ε hε]
    with t ht h
  choose z hc hd hz using h
  choose u hu using fun i => Metric.denseRange_iff.mp hf (fun v => (z v i : ℂ)) ε hε
  let w i := if i = 0 then a else if i = t then b else u i
  have hw : w 0 = a := if_pos rfl
  have hw' : w t = b := by simp [w, ht.ne']
  refine ⟨w, hw, hw', fun v => perturb hR ?_ ?_ (hc v) (hd v) (hz v) ?_ ?_ ?_⟩
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_left ..
  · rw [show 3 * ε = _ from mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact min_le_right ..
  · rw [hw, ha]
  · rw [hw', hb]
  · intro i
    by_cases hi : i = 0
    · rw [hi, hw, ha, (hz v).source, dist_self]
      exact hε.le
    by_cases hi' : i = t
    · rw [hi', hw', hb, (hz v).target, dist_self]
      exact hε.le
    rw [show w i = u i by simp [w, hi, hi']]
    exact (dist_le_pi_dist (fun v => (z v i : ℂ)) _ v).trans (hu i).le
lemma eventually_tracing {f : K → ℂ} (hf : DenseRange f)
    {a b : K} (ha : f a = x) (hb : f b = y) (p : πpath x y) :
    ∀ᶠ R in atTop, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in atTop,
      ∃ w : ℕ → K, w 0 = a ∧ w t = b ∧
        ∃ z : ℕ → U A, (∀ i, f (w i) = z i) ∧ Chain R δ t z ∧ Traces p t z := by
  have hd : DenseRange (fun k (_ : Unit) => f k) :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp hf
      (Homeomorph.funUnique Unit ℂ).symm.continuous
  simpa only [forall_const] using
    eventually_tracing_pi hd (fun _ => ha) (fun _ => hb) (fun _ => p)
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
namespace Budget
variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}
lemma mean_le (h : Budget f a) : mean K f ≤ a := h.cost
lemma cost_nonneg (h : Budget f a) : 0 ≤ a :=
  (mean_nonneg h.light h.nonneg).trans h.mean_le
lemma of_le (h : Budget f a) (hn : ∀ v, 0 ≤ g v) (hle : ∀ v, g v ≤ f v) :
    Budget g a :=
  let hl := h.light.of_nonneg_of_le hn hle
  ⟨hl, hn, (mean_mono hl h.light hle).trans h.mean_le⟩
lemma zero : Budget (fun _ : Emb K => 0) 0 :=
  ⟨light_zero, fun _ => le_rfl, (map_zero (mean K)).le⟩
lemma arch (ha : 0 ≤ a) : Budget (fun v : Emb K => v.arch a) a :=
  budget_arch ha
lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb
lemma sub_log (h : Budget f a) {y : K} (hy : ∀ v : Emb K, v.abv y ≤ exp (f v)) :
    Budget (fun v => f v - log (v.abv y)) a := by
  refine ⟨h.light.sub (light_log y), fun v => sub_nonneg.mpr ?_, ?_⟩
  · by_cases hz : y = 0
    · simpa [hz] using h.nonneg v
    · exact (log_le_iff_le_exp (v.abv.pos hz)).mpr (hy v)
  · rw [mean_sub, product_formula, sub_zero]
    exact h.mean_le
lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx
lemma affineHeight_le (h : Budget f a) {x : ι → K}
    (hx : ∀ v : Emb K, ∀ i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx
lemma height_le (h : Budget f a) {x : K} (hx : ∀ v : Emb K, v.abv x ≤ exp (f v)) :
    height x ≤ a :=
  h.affineHeight_le fun v _ => hx v
end Budget
end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp log)
open Matrix Arith Emb
open scoped Kronecker
variable {K X Y m n p q ι : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
public def MatHeight (a : ℝ) (A : X → Matrix m n K) : Prop :=
  ∃ f : Emb K → ℝ, Budget f a ∧ ∀ v x i j, v.abv (A x i j) ≤ exp (f v)
public def SmallHeight (a : ℝ) (A : Matrix m n K) : Prop :=
  MatHeight a (fun _ : Unit => A)
variable {a b : ℝ}
theorem MatHeight.affineHeight_le {A : X → Matrix m n K} (h : MatHeight a A) :
    affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v z.1 z.2.1 z.2.2)
theorem SmallHeight.affineHeight_le {A : Matrix m n K} (h : SmallHeight a A) :
    affineHeight (fun z : m × n => A z.1 z.2) ≤ a :=
  let ⟨_, hf, h⟩ := h
  hf.affineHeight_le (fun v z => h v () z.1 z.2)
theorem matHeight_iff [Finite X] [Finite m] [Finite n] {A : X → Matrix m n K} :
    MatHeight a A ↔ affineHeight (fun z : X × m × n => A z.1 z.2.1 z.2.2) ≤ a := by
  refine ⟨MatHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v x i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff
    (Set.finite_range (fun z : X × m × n => A z.1 z.2.1 z.2.2)) (x, i, j)
theorem smallHeight_iff [Finite m] [Finite n] {A : Matrix m n K} :
    SmallHeight a A ↔ affineHeight (fun z : m × n => A z.1 z.2) ≤ a := by
  refine ⟨SmallHeight.affineHeight_le, fun h =>
    ⟨_, (Budget.logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩⟩
  exact v.abv_le_exp_logsAff (Set.finite_range (fun z : m × n => A z.1 z.2)) (i, j)
namespace MatHeight
variable {A B : X → Matrix m n K}
theorem mono (h : MatHeight a A) (hab : a ≤ b) : MatHeight b A :=
  let ⟨_, hf, h⟩ := h
  ⟨_, hf.mono hab, h⟩
theorem nonneg (h : MatHeight a A) : 0 ≤ a :=
  let ⟨_, hf, _⟩ := h
  hf.cost_nonneg
theorem restrict {B : Y → Matrix p q K} (h : MatHeight a A)
    (h' : ∀ y i j, B y i j ≠ 0 → ∃ x k l, B y i j = A x k l) :
    MatHeight a B := by
  obtain ⟨_, hf, h⟩ := h
  refine ⟨_, hf, fun v y i j => ?_⟩
  by_cases hz : B y i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨x, k, l, he⟩ := h' y i j hz
    rw [he]
    exact h v x k l
theorem precomp (h : MatHeight a A) (f : Y → X) : MatHeight a (fun y => A (f y)) :=
  h.restrict (fun y i j _ => ⟨f y, i, j, rfl⟩)
theorem eval (h : MatHeight a A) (x : X) : SmallHeight a (A x) :=
  h.precomp (fun _ => x)
theorem transpose (h : MatHeight a A) : MatHeight a (fun x => (A x)ᵀ) :=
  h.restrict (fun x i j _ => ⟨x, j, i, rfl⟩)
theorem submatrix (h : MatHeight a A) (f : p → m) (g : q → n) :
    MatHeight a (fun x => (A x).submatrix f g) :=
  h.restrict (fun x i j _ => ⟨x, f i, g j, rfl⟩)
theorem reindex (h : MatHeight a A) (f : m ≃ p) (g : n ≃ q) :
    MatHeight a (fun x => reindex f g (A x)) := h.submatrix _ _
theorem zero : MatHeight 0 (fun _ : X => (0 : Matrix m n K)) :=
  ⟨_, Budget.zero, by simp⟩
theorem one [DecidableEq m] : MatHeight 0 (fun _ : X => (1 : Matrix m m K)) := by
  refine ⟨_, Budget.zero, fun v _ i j => ?_⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem neg (h : MatHeight a A) : MatHeight a (fun x => -A x) := by
  obtain ⟨_, hf, h⟩ := h
  exact ⟨_, hf, fun v x i j => by simpa using h v x i j⟩
theorem mul [Fintype n] {B : X → Matrix n p K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log (Fintype.card n)) (fun x => A x * B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add (hf.add hg), fun v x i j => ?_⟩
  exact v.abv_sum_le (fun k _ => v.abv_mul_le (h v x i k) (h' v x k j))
theorem add (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x + B x) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, h'⟩ := h'
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_nonneg (by norm_num))).add (hf.add hg),
    fun v x i j => v.abv_add_le ?_ ?_⟩
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))
theorem sub (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b + log 2) (fun x => A x - B x) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem kronecker {B : X → Matrix p q K}
    (h : MatHeight a A) (h' : MatHeight b B) :
    MatHeight (a + b) (fun x => (A x) ⊗ₖ (B x)) :=
  let ⟨_, hf, h⟩ := h
  let ⟨_, hg, h'⟩ := h'
  ⟨_, hf.add hg, fun v x i j =>
    v.abv_mul_le (h v x i.1 j.1) (h' v x i.2 j.2)⟩
section
variable {X' m' n' : ι → Type*} {s : Finset ι}
  {F : ∀ k, X' k → Matrix (m' k) (n' k) K}
  {b : ι → ℝ}
theorem pool (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    ∃ f : Emb K → ℝ, Budget f (∑ k ∈ s, b k) ∧
      ∀ v k, k ∈ s → ∀ x i j, v.abv (F k x i j) ≤ exp (f v) := by
  choose! f hf h using h
  refine ⟨_, Budget.sum hf, fun v k hk x i j =>
    (h k hk v x i j).trans (Real.exp_le_exp.mpr ?_)⟩
  exact Finset.single_le_sum (f := fun l => f l v) (fun l hl => (hf l hl).nonneg v) hk
theorem collect [Fintype ι] (h : ∀ k, MatHeight (b k) (F k))
    (h' : ∀ x i j, A x i j ≠ 0 → ∃ k y l r, A x i j = F k y l r) :
    MatHeight (∑ k, b k) A := by
  obtain ⟨_, hf, h⟩ := pool (s := Finset.univ) (fun k _ => h k)
  refine ⟨_, hf, fun v x i j => ?_⟩
  by_cases hz : A x i j = 0
  · rw [hz, map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨k, y, l, r, he⟩ := h' x i j hz
  rw [he]
  exact h v k (Finset.mem_univ _) y l r
theorem finset_sum {F : ι → X → Matrix m n K}
    (h : ∀ k ∈ s, MatHeight (b k) (F k)) :
    MatHeight ((∑ k ∈ s, b k) + log s.card) (fun x => ∑ k ∈ s, F k x) := by
  obtain ⟨_, hf, h⟩ := pool h
  rw [add_comm]
  refine ⟨_, (Budget.arch (Real.log_natCast_nonneg _)).add hf, fun v x i j => ?_⟩
  simp only [Matrix.sum_apply]
  exact v.abv_sum_le (fun k hk => h v k hk x i j)
variable [Fintype ι]
theorem blockDiagonal [DecidableEq ι] {F : ι → X → Matrix m n K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal (fun k => F k x)) := by
  apply collect h
  simp only [blockDiagonal_apply]
  intro x i j
  split_ifs
  · exact fun _ => ⟨i.2, x, i.1, j.1, rfl⟩
  · simp
theorem blockDiagonal' [DecidableEq ι] {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => blockDiagonal' (fun k => F k x)) := by
  apply collect h
  rintro x ⟨k, i⟩ ⟨l, j⟩
  by_cases he : k = l
  · subst l
    rw [blockDiagonal'_apply_eq]
    exact fun _ => ⟨k, x, i, j, rfl⟩
  · rw [blockDiagonal'_apply_ne _ _ _ he]
    simp
theorem piKronecker {F : ∀ k, X → Matrix (m' k) (n' k) K}
    (h : ∀ k, MatHeight (b k) (F k)) :
    MatHeight (∑ k, b k) (fun x => piKronecker (fun k => F k x)) := by
  choose f hf h using h
  exact ⟨_, Budget.sum (fun k _ => hf k), fun v x i j =>
    v.abv_prod_le (fun k _ => h k v x (i k) (j k))⟩
end
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → X → Matrix m m K} (h : ∀ i ∈ l, MatHeight a (F i)) :
    MatHeight (l.length * (a + log (Fintype.card m)))
      (fun x => (l.map (fun i => F i x)).prod) := by
  induction l with
  | nil => simp [MatHeight.one]
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
end MatHeight
namespace SmallHeight
variable {A B : Matrix m n K}
theorem const (h : SmallHeight a A) : MatHeight a (fun _ : X => A) :=
  MatHeight.precomp h (fun _ => ())
theorem mono (h : SmallHeight a A) (hab : a ≤ b) : SmallHeight b A :=
  MatHeight.mono h hab
theorem nonneg (h : SmallHeight a A) : 0 ≤ a := MatHeight.nonneg h
theorem restrict {B : Matrix p q K} (h : SmallHeight a A)
    (h' : ∀ i j, B i j ≠ 0 → ∃ k l, B i j = A k l) : SmallHeight a B :=
  MatHeight.restrict h (fun _ i j hz => ⟨(), h' i j hz⟩)
theorem transpose (h : SmallHeight a A) : SmallHeight a Aᵀ :=
  MatHeight.transpose h
theorem submatrix (h : SmallHeight a A) (f : p → m) (g : q → n) :
    SmallHeight a (A.submatrix f g) := MatHeight.submatrix h f g
theorem reindex (h : SmallHeight a A) (f : m ≃ p) (g : n ≃ q) :
    SmallHeight a (reindex f g A) := h.submatrix _ _
theorem zero : SmallHeight 0 (0 : Matrix m n K) := MatHeight.zero
theorem one [DecidableEq m] : SmallHeight 0 (1 : Matrix m m K) := MatHeight.one
theorem neg (h : SmallHeight a A) : SmallHeight a (-A) := MatHeight.neg h
theorem mul [Fintype n] {B : Matrix n p K}
    (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log (Fintype.card n)) (A * B) :=
  MatHeight.mul h h'
theorem add (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A + B) := MatHeight.add h h'
theorem sub (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b + log 2) (A - B) := MatHeight.sub h h'
theorem kronecker {B : Matrix p q K} (h : SmallHeight a A) (h' : SmallHeight b B) :
    SmallHeight (a + b) (A ⊗ₖ B) := MatHeight.kronecker h h'
theorem finset_sum {s : Finset ι} {F : ι → Matrix m n K} {b : ι → ℝ}
    (h : ∀ k ∈ s, SmallHeight (b k) (F k)) :
    SmallHeight ((∑ k ∈ s, b k) + log s.card) (∑ k ∈ s, F k) :=
  MatHeight.finset_sum h
theorem list_prod [Fintype m] [DecidableEq m] {l : List ι}
    {F : ι → Matrix m m K} (h : ∀ i ∈ l, SmallHeight a (F i)) :
    SmallHeight (l.length * (a + log (Fintype.card m))) (l.map F).prod :=
  MatHeight.list_prod h
variable [Fintype ι] {b : ι → ℝ} {m' n' : ι → Type*}
theorem blockDiagonal [DecidableEq ι] {F : ι → Matrix m n K}
    (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal F) :=
  MatHeight.blockDiagonal h
variable {F : ∀ k, Matrix (m' k) (n' k) K}
theorem blockDiagonal' [DecidableEq ι] (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (blockDiagonal' F) :=
  MatHeight.blockDiagonal' h
theorem piKronecker (h : ∀ k, SmallHeight (b k) (F k)) :
    SmallHeight (∑ k, b k) (piKronecker F) :=
  MatHeight.piKronecker h
end SmallHeight
variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
  {M : ℕ → Type} [∀ i, Fintype (M i)] [DecidableEq (M 0)] {c : ℕ → ℝ} {k : ℕ}
theorem MatHeight.msteps {A : ∀ i, X → Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, MatHeight (c i) (A i)) :
    MatHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i))))
      (fun x => msteps (fun i => A i x) k) := by
  induction k with
  | zero => simp [msteps_zero, MatHeight.one]
  | succ k ih =>
    simp only [msteps_succ, Finset.sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (c k), add_assoc]
theorem SmallHeight.msteps {A : ∀ i, Matrix (M (i + 1)) (M i) L}
    (h : ∀ i < k, SmallHeight (c i) (A i)) :
    SmallHeight (∑ i ∈ Finset.range k, (c i + log (Fintype.card (M i)))) (msteps A k) :=
  MatHeight.msteps h
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (log exp)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ}
public structure Terrain (ι : Type) [DecidableEq ι] [Fintype ι]
    (S : Type) [Fintype S] (A : Finset ℂ) where
  F : U A → Type
  [fin : ∀ x, Fintype (F x)]
  chart (x) : Coord S (F x) ℂ
  act {x y : U A} : πpath x y → F x ≃ F y
  tr {x y : U A} : πpath x y → F x → GL ι ℂ
public instance _mtInst_1 : {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {S : Type} → [inst_2 : Fintype.{0} S] → {A : Finset.{0} ℂ} → (self : OAI.NumberTheory.Transcendence.Arc.Terrain ι S A) → (x : ↑(OAI.NumberTheory.Transcendence.Curves.U A)) → Fintype.{0} (self.F x) := @_root_.OAI.NumberTheory.Transcendence.Arc.Terrain.fin
namespace Terrain
variable {S : Type} [Fintype S] {A : Finset ℂ} (T : Terrain ι S A)
public def localMat (x) (u : T.F x) (z : ℂ) : GL ι ℂ :=
  T.tr (direct x (toU _ z)) u
public def localWrite (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).mat s (T.act (direct x (toU _ z)) u)
public def localRead (x) (u : T.F x) (s : S) (z : ℂ) : ℂ :=
  (T.chart (toU _ z)).inv (T.act (direct x (toU _ z)) u) s
public structure Moderate (grade : ι → ℕ) (C H : ℝ) : Prop where
  refl (x) : T.act (.refl x) = .refl _
  trans {x y z} (p : πpath x y) (q : πpath y z) :
    T.act (p.trans q) = (T.act p).trans (T.act q)
  refl_tr (x) (u) : T.tr (.refl x) u = 1
  trans_tr {x y z} (p : πpath x y) (q : πpath y z) (u) :
    T.tr (p.trans q) u = T.tr q (T.act p u) * T.tr p u
  upper {x y} (p : πpath x y) (u) : (T.tr p u).val.BlockUnitriangular grade
  analytic_write (x u s) : AnalyticAt ℂ (T.localWrite x u s) x
  analytic_read (x u s) : AnalyticAt ℂ (T.localRead x u s) x
  analytic (x u i j) : AnalyticAt ℂ (fun z => (T.localMat x u z).val i j) (x : ℂ)
  chart_small {x r} : 1 ≤ r → InCore (exp r) x → (T.chart x).Small (H + C * r)
  tr_small {x y r} (u) : 1 ≤ r → Edge (exp r) x y →
    MatSmall (C * r) (T.tr (direct x y) u).val
variable [NeZero n] {x y : U A}
public structure Match (a : Sheet ι n → T.F x) (b : Sheet ι n → T.F y)
    (t : Transition ι) (σ : GQ) (p : πpath x y) (g : GL ι ℤ) : Prop where
  matrix (u) : T.tr p (a u) = t.dR σ g
  update (u' u) : b u' = T.act p (a u) ↔ u' = t.step σ n g * u
end Terrain
public structure Slot (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) where
  S : Type
  [fin : Fintype S]
  write : Matrix S (Sheet ι n) (PowerSeries qbar)
  read : Matrix (Sheet ι n) S (PowerSeries qbar)
public instance _mtInst_2 : {ι : Type} → [inst : DecidableEq.{1} ι] → [inst_1 : Fintype.{0} ι] → {n : ℕ} → (self : OAI.NumberTheory.Transcendence.Arc.Slot ι n) → Fintype.{0} self.S := @_root_.OAI.NumberTheory.Transcendence.Arc.Slot.fin
namespace Slot
variable [NeZero n]
public structure Controlled (s : Slot ι n) (t : Transition ι) (C H : ℝ) : Prop where
  card : (Fintype.card s.S : ℝ) ≤ C * Fintype.card (Sheet ι n)
  height_write (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.write)
  height_read (m : ℕ) : SmallHeight (H + C * m * log n) (jetMat m s.read)
  invariant (σ : GK t.K) : ∃ e : Equiv.Perm s.S,
    (∀ i u, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.write i u) =
      s.write (e i) (t.src.orient σ n * u)) ∧
    (∀ u i, PowerSeries.map (σ : GQ).toAlgHom.toRingHom (s.read u i) =
      s.read (t.dst.orient σ n * u) (e i))
public structure Scene (s : Slot ι n) (t : Transition ι) (h h' : Hol ι) (σ : GQ)
    (R δ : ℝ) (l : ℕ) (w : ℕ → qbar) (C H : ℝ) where
  A : Finset ℂ
  geom : Geometry A R
  T : Terrain ι s.S A
  moderate : T.Moderate t.grade C H
  x : U A
  y : U A
  a : Sheet ι n → T.F x
  b : Sheet ι n → T.F y
  z : ℕ → U A
  chain : Chain R δ l z
  base (i) : emb σ (w i) = z i
  path : πpath x y
  traces : Traces path l z
  target : σ = 1 → T.Match a b t σ path t.target
  moves (p : πpath x y) :
    (∀ u' u, b u' ≠ T.act p (a u)) ∨
      (∃ g ∈ t.moves σ, T.Match a b t σ p g)
  write (i u) :
    taylorSeries x (T.localWrite x (a u) i) =
      PowerSeries.map (emb σ) (s.write i u)
  read (u i) :
    taylorSeries y (T.localRead y (b u) i) =
      PowerSeries.map (emb σ) (s.read u i)
  hol (u v) :
    taylorSeries x (fun z => glEntries (T.localMat x (a u) z) v) =
      PowerSeries.map (emb σ) (glEntries h v)
  hol' (u v) :
    taylorSeries y (fun z => glEntries (T.localMat y (b u) z)⁻¹ v) =
      PowerSeries.map (emb σ) (glEntries h' v)
end Slot
public def Prepared (t : Transition ι) (Q : Prop) : Prop :=
  {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite ∧
  ∃ R : ℝ, 100 ≤ R ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (l : ℕ) (w : ℕ → qbar) (C : ℕ) (h h' : Hol ι),
      (∀ i, (w i : ℂ) ∈ t.K) ∧ t.delta = w 0 - w l ∧
      1 ≤ C ∧ Light t C h ∧ Light t C h' ∧
      ∀ n : ℕ, [NeZero n] → 2 ≤ n →
        ∃ (s : Slot ι n) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧
          s.Controlled t C H ∧
          ∀ σ, t.valid σ → Nonempty (s.Scene t h h' σ R δ l w C H)
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Curves Matrix KaehlerDifferential
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L} {n : ℕ}
public def revLen (w : Word α n) : ℕ := n - w.val.length
public structure Family (A : Cover L) (α V : Type) where
  H : Type
  [field : Field H]
  f : k →+* H
  σ : V → (H →+* ℂ)
  ι : V → (k →+* ℂ)
  restrict (v) (e : k) : σ v (f e) = ι v e
  dense : DenseRange (fun e v => σ v e)
  ω : α → Ω[A⁄k]
  basis : IsFormBasis ω
  b : ∀ v, PathBasis (A.Pt (ι v)) α
  a : Sol (RingHom.id k) A
public instance _mtInst_3 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → {A : OAI.NumberTheory.Transcendence.Curves.Cover L} → {α V : Type} → (self : OAI.NumberTheory.Transcendence.Arc.Family A α V) → Field.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Arc.Family.field
namespace Family
variable (F : Family A α V) [Finite α] [DecidableEq α]
public def p (n : ℕ) (v : V) (z : Sol (RingHom.id k) A) :=
  (F.b v).compGL F.ω n (F.a.extend (F.ι v)) (z.extend _)
public def transport (n : ℕ) (v : V) {x y : A.Pt (F.ι v)} (q : πpath x y) :=
  (F.b v).transportGL ℤ n (F.b v) (F.a.extend (F.ι v)) q
public def o (n : ℕ) (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A) (m : ℕ) [NeZero m] :=
  GeneralLinearGroup.map (ZHat.mod m)
    ((F.b v).galMatrix n (F.b v') (F.a.extend (F.ι v)) (z.extend _)
      (F.a.extend (F.ι v')) (z.extend _) (liftGQ τ))
public structure Reads (v v' : V) (τ : GQ) (z : Sol (RingHom.id k) A)
    (e : Endpoint (Word α n)) : Prop where
  period : e.period τ = F.p n v' z
  orient (m : ℕ) [NeZero m] : e.orient τ m = F.o n v v' τ z m
public structure Route (t : Transition (Word α n)) where
  x : Sol (RingHom.id k) A
  y : Sol (RingHom.id k) A
  γ : ∀ v, πpath (x.extend (F.ι v)) (y.extend _)
  r : F.H →+* qbar
  mem (e) : (r e : ℂ) ∈ t.K
  delta : t.delta = r (F.f (A.z x)) - r (F.f (A.z y))
  grade : t.grade = revLen
  low : GQ → V
  commute {τ} : t.valid τ → ∀ e, emb τ (r e) = F.σ (low τ) e
  high : V
  valid (g : GK t.K) : t.valid g
  low_gk (g : GK t.K) : low g = high
  src {τ} : t.valid τ → F.Reads high (low τ) τ x t.src
  dst {τ} : t.valid τ → F.Reads high (low τ) τ y t.dst
  target : t.target = F.transport n high (γ high)
  moves {τ} : t.valid τ →
    ∀ q : πpath (x.extend (F.ι (low τ))) (y.extend _),
      F.transport n (low τ) q ∈ t.moves τ
variable {F} {t : Transition (Word α n)} (R : F.Route t)
namespace Route
public def ρ : k →+* qbar := R.r.comp F.f
theorem ρ_mem (e) : (R.ρ e : ℂ) ∈ t.K := R.mem _
@[simp] theorem low_one : R.low 1 = R.high := R.low_gk 1
theorem commute_low {τ} (h : t.valid τ) (e : k) :
    emb τ (R.ρ e) = F.ι (R.low τ) e :=
  (R.commute h _).trans (F.restrict ..)
theorem commute_high (e : k) : (R.ρ e : ℂ) = F.ι R.high e := by
  rw [← R.low_one]
  exact R.commute_low (R.valid 1) e
include R in
theorem finite_periods [Finite V] :
    {g | ∃ τ, t.valid τ ∧ (g = t.src.period τ ∨ g = t.dst.period τ)}.Finite := by
  apply ((Set.finite_range (fun v => F.p n v R.x)).union
    (Set.finite_range (fun v => F.p n v R.y))).subset
  rintro _ ⟨τ, h, rfl | rfl⟩
  · exact .inl ⟨_, (R.src h).period.symm⟩
  · exact .inr ⟨_, (R.dst h).period.symm⟩
end Route
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Real (exp log)
open MatrixApprox
theorem norm_natCast_choose_le {R : Type*} [NormedField R] (j i : ℕ) :
    ‖(j.choose i : R)‖ ≤ exp j := by
  calc
    _ ≤ (j.choose i : ℝ) := by simpa using (norm_nsmul_le (a := (1 : R)) (n := j.choose i))
    _ ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j := by
      rw [← mul_one (j : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
theorem translateMat_small {R : Type*} [NormedField R] {a : R} {h : ℝ}
    (m n : ℕ) (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    MatSmall ((1 + h) * n) (translateMat m n a) := by
  intro i j
  rw [translateMat_apply, norm_mul, norm_pow]
  have hj := j.isLt.le
  refine (mul_le_mul (norm_natCast_choose_le ..) (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, add_mul, one_mul, mul_comm h]
  exact add_le_add (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans hj)) hh)
namespace Curves.Continuation
theorem le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
theorem tau_zero {R : Type*} [CommRing R] (m : ℕ) (z : ℕ → R) :
    tau m 0 z = (1 : Matrix (Fin m) (Fin m) R) := rfl
theorem tau_succ {R : Type*} [CommRing R] (m t : ℕ) (z : ℕ → R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0) := rfl
theorem map_tau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m t : ℕ) (z : ℕ → R) :
    (tau m t z).map f = tau m t (fun i => f (z i)) := by
  induction t generalizing z with
  | zero => rw [tau_zero, tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ, tau_succ, Matrix.map_mul, ih, ← translateMat_map, map_sub]
theorem tau_small {R : Type*} [NormedField R] (m t : ℕ) (z : ℕ → R)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    MatSmall ((4 + 2*h) * len m t) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    rw [tau_zero]
    exact MatSmall.one.mono (by positivity)
  | succ t ih =>
    rw [tau_succ]
    refine ((ih (fun i => z (i+1)) (fun i hi => hz _ (Nat.succ_lt_succ hi))).mul
      (translateMat_small _ _ hh (hz 0 (Nat.zero_lt_succ _)))).mono ?_
    rw [Fintype.card_fin, len, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [Real.log_le_self (Nat.cast_nonneg (len m t))]
end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox
open scoped Kronecker
variable {m n : ℕ}
section Arithmetic
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
open Arith Emb
lemma translateMat_family_height (m n : ℕ) {X : Type*} (z : X → K)
    (hz : (Set.range z).Finite) :
    MatHeight ((1 + affineHeight z) * n) (fun x => translateMat m n (z x)) := by
  rw [add_mul, one_mul, mul_comm (affineHeight z)]
  refine ⟨_, (Budget.arch (Nat.cast_nonneg n)).add
    ((Budget.logsAff hz).const_mul (Nat.cast_nonneg n)), ?_⟩
  intro v x i j
  simp only [translateMat_apply]
  apply v.abv_mul_le
  · rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, ← Real.norm_eq_abs]
    exact (norm_natCast_choose_le ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  · refine (v.abv_pow_le (v.abv_le_exp_logsAff hz x) _).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le ..).trans j.isLt.le)) (v.logsAff_nonneg hz))
lemma translateMat_height (m n : ℕ) (z : K) :
    SmallHeight ((1 + height z) * n) (translateMat m n z) :=
  translateMat_family_height m n (fun _ : Unit => z) (Set.finite_range _)
namespace Curves.Continuation
lemma tau_height (t : ℕ) (z : ℕ → K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m : ℕ, SmallHeight (c * m) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    exact ⟨0, le_rfl, fun m => by rw [tau_zero, zero_mul]; exact SmallHeight.one⟩
  | succ t ih =>
    obtain ⟨c, hc, h⟩ := ih (fun i => z (i+1))
    have hz := height_nonneg (z 1 - z 0)
    refine ⟨c + (1 + height (z 1 - z 0)) * 2^(t+1) + 2^t, by positivity, fun m => ?_⟩
    rw [tau_succ]
    refine ((h m).mul (translateMat_height ..)).mono ?_
    rw [add_mul (c+_), Fintype.card_fin, len_eq, len_eq]
    push_cast
    apply add_le_add
    · rw [add_mul c, mul_assoc]
    · exact Real.log_le_self (by positivity)
end Curves.Continuation
end Arithmetic
namespace Curves.Continuation
variable {R S I J : Type*} [Fintype J] [DecidableEq J] {a r : ℝ}
lemma cut_map [CommSemiring R] [CommSemiring S]
    (d : R) (M : Matrix (I × Fin m) (J × Fin n) R) (f : R →+* S) :
    (cut d M).map f = cut (f d) (M.map f) := by
  rw [cut, cut, Matrix.map_mul, map_kronecker, translateMat_map,
    Matrix.map_one _ (map_zero _) (map_one _)]
lemma cut_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {M : Matrix (I × Fin m) (J × Fin n) R} (h : SmallHeight a M) (d : R) :
    SmallHeight (a + (1 + Arith.height d) * m + Real.log (Fintype.card (J × Fin n))) (cut d M) := by
  apply h.mul
  exact (SmallHeight.one.kronecker (translateMat_height ..)).mono (zero_add _).le
lemma cut_near [NormedField R]
    {M N : Matrix (I × Fin m) (J × Fin n) R} (h : Near r a M N)
    {d : R} {b : ℝ} (hb : 0 ≤ b) (hd : ‖d‖ ≤ Real.exp b) :
    Near r (a + (1+b)*m + Real.log (Fintype.card (J × Fin n))) (cut d M) (cut d N) := by
  apply h.mul_right
  exact (MatSmall.one.kronecker (translateMat_small _ _ hb hd)).mono (zero_add _).le
lemma cut_kronecker [CommSemiring R] (d : R)
    (M : Matrix I J R) (N : Matrix (Fin m) (Fin n) R) :
    cut d (M ⊗ₖ N) = M ⊗ₖ (N * translateMat n m d) := by
  rw [cut, ← mul_kronecker_mul, Matrix.mul_one]
lemma allowed_right {l : ℕ} {s : Set (Matrix I J ℂ)}
    {M : Matrix (I × Fin m) (J × Fin n) ℂ} (h : M ∈ allowed m n s)
    (A : Matrix (Fin n) (Fin l) ℂ) :
    M * ((1 : Matrix J J ℂ) ⊗ₖ A) ∈ allowed m l s := by
  induction h using Submodule.span_induction with
  | mem M h =>
    obtain ⟨L, hL, N, rfl⟩ := h
    rw [← mul_kronecker_mul, Matrix.mul_one]
    exact Submodule.subset_span ⟨L, hL, _, rfl⟩
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact Submodule.add_mem _ h h'
  | smul _ _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h
lemma cut_allowed {s : Set (Matrix I J ℂ)}
    {M : Matrix (I × Fin m) (J × Fin n) ℂ} (h : M ∈ allowed m n s)
    (d : ℂ) : cut d M ∈ allowed m m s :=
  allowed_right h _
end Curves.Continuation
end OAI.NumberTheory.Transcendence
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox Arith Emb
variable {K I J X : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma jetMat_height {n : ℕ} {f : Matrix I J (PowerSeries K)} {x : X → K}
    (hx : (Set.range x).Finite)
    (h : ∀ i j m, m < n → PowerSeries.coeff m (f i j) ∈ Set.range x) :
    SmallHeight (affineHeight x) (jetMat n f) := by
  refine ⟨_, Budget.logsAff hx, ?_⟩
  intro v _ i j
  simp only [jetMat_apply]
  split
  · obtain ⟨a, ha⟩ := h i.1 j.1 (i.2 - j.2 : ℕ) (lt_of_le_of_lt (Nat.sub_le ..) i.2.isLt)
    rw [← ha]
    exact v.abv_le_exp_logsAff hx a
  · rw [map_zero]
    positivity
end OAI.NumberTheory.Transcendence
end
end
section
section
noncomputable section
open Finset
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open scoped MvPolynomialNorm
variable {ι κ K : Type*}
lemma exists_sorted_orders [Fintype ι] {n : ℕ} (f : ι → ℕ) (h : ∑ i, f i ≤ n) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i, f (e i) ≤ n / (i.val + 1) := by
  let a := (Fintype.equivFin ι).symm
  let g := OrderDual.toDual ∘ f ∘ a
  let e := (Tuple.sort g).trans a
  have he : Antitone (f ∘ e) := Tuple.monotone_sort g
  refine ⟨e, fun i => (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ = ∑ _j ∈ Iic i, f (e i) := by simp [mul_comm]
    _ ≤ ∑ j ∈ Iic i, f (e j) := sum_le_sum fun _ hj => he (mem_Iic.mp hj)
    _ ≤ ∑ j, f (e j) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ n := (e.sum_comp f).trans_le h
namespace Emb
variable [Field K] (v : Emb K)
lemma abv_sum_intCast_mul_le {s : Finset ι} {c : ι → ℤ} {x : ι → K} {a b : ℝ}
    (hb : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (h : ∀ i ∈ s, v.abv (x i) ≤ exp a) :
    v.abv (∑ i ∈ s, (c i : K) * x i) ≤ exp (v.arch b + a) := by
  by_cases hv : v.base = none
  · rw [arch, if_pos hv, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_nonneg _))
    rw [sum_mul]
    refine (v.abv.sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [map_mul, v.abv_intCast_of_base hv]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · have ha : v.arch b = v.arch (log s.card) := by simp [arch, hv]
    rw [ha]
    refine v.abv_sum_le fun i hi => ?_
    rw [map_mul]
    have hint : v.abv (c i : K) ≤ 1 :=
      (v.isNonarchimedean hv).apply_intCast_le_one
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hint).trans (h i hi)
variable {d n : ℕ} {b : ℕ → ℝ} {B : ℝ}
lemma abv_gradedProd_le [Fintype ι] {x : ι → K} (f : ι → ℕ)
    (hd : Fintype.card ι ≤ d) (hf : ∑ i, f i ≤ n)
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i, f i ≤ n / (k+1) → v.abv (x i) ≤ exp (b k + B * f i)) :
    v.abv (∏ i, x i) ≤ exp ((∑ k ∈ range d, b k) + B * (∑ i, f i : ℕ)) := by
  obtain ⟨e, he⟩ := exists_sorted_orders f hf
  rw [← e.prod_comp x]
  calc
    _ ≤ exp (∑ k : Fin (Fintype.card ι), (b k.val + B * f (e k))) :=
      v.abv_prod_le fun k _ => hx _ (k.isLt.trans_le hd) _ (he k)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, e.sum_comp, Fin.sum_univ_eq_sum_range]
      exact exp_le_exp.mpr (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hd)
        fun k hk _ => hb k (mem_range.mp hk)) le_rfl)
lemma abv_coeff_prod_le [Fintype ι] {x : ι → PowerSeries K}
    (hd : Fintype.card ι ≤ d) (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (∏ i, x i)) ≤
      exp (v.arch (d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  classical
  rw [PowerSeries.coeff_prod]
  apply v.abv_sum_le_of_card
  · rw [card_finsuppAntidiag_nat_eq_choose, card_univ]
    calc
      _ ≤ ((2^(d+n) : ℕ) : ℝ) := Nat.cast_le.mpr ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _ := by
        rw [Nat.cast_pow, ← Nat.cast_add, ← mul_one (↑(d+n) : ℝ), exp_nat_mul]
        have : ((2:ℕ):ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
        exact pow_le_pow_left₀ (by positivity) this _
  · intro f hf
    have he := (mem_finsuppAntidiag.mp hf).1
    have h := v.abv_gradedProd_le f hd (he.trans_le hm) hb
      fun k hk i => hx k hk i (f i)
    rwa [he] at h
lemma abv_coeff_aeval_le {x : ι → PowerSeries K}
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h)
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum,
    add_assoc h, arch_add, add_assoc]
  have hk (z : ℤ) (q : PowerSeries K) :
      PowerSeries.coeff m (algebraMap ℤ (PowerSeries K) z * q) =
        (z:K) * PowerSeries.coeff m q := by rw [eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simp only [hk]
  apply v.abv_sum_intCast_mul_le
  · rwa [← MvPolynomial.norm_eq_sum]
  · intro f hf
    let y (i : Σ j : f.support, Fin (f j)) := x i.fst
    have he : ∏ j ∈ f.support, x j ^ f j = ∏ i, y i := by
      simpa [Fintype.prod_sigma, y] using (prod_attach f.support (fun j => x j ^ f j)).symm
    rw [he]
    apply v.abv_coeff_prod_le _ hb (fun k hk i => hx k hk i.fst) hm
    simpa [Fintype.card_sigma] using ((sum_attach f.support f).trans_le
      ((MvPolynomial.le_totalDegree hf).trans hd))
lemma abv_coeff_aeval_le_linear {x : ι → PowerSeries K} {A : ℝ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → v.abv (PowerSeries.coeff j (x i)) ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    v.abv (PowerSeries.coeff n (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + (d * A + B * n)) := by
  simpa using (v.abv_coeff_aeval_le (b := fun _ => A) (B := B) (fun _ _ => hA)
    (fun _ _ i j hj => hx i j (hj.trans (Nat.div_le_self ..))) hd hp le_rfl)
end Emb
open Emb
variable [Field K]
def jetCoeffs (n : ℕ) (x : ι → PowerSeries K) : ι × Fin (n+1) → K :=
  fun t => PowerSeries.coeff t.2 (x t.1)
lemma norm_map_coeff_aeval_le (σ : K →+* ℂ) {x : ι → PowerSeries K} {A B : ℝ} {d n : ℕ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → ‖σ (PowerSeries.coeff j (x i))‖ ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    ‖σ (PowerSeries.coeff n (MvPolynomial.aeval x p))‖ ≤
      exp (h + d + n + (d * A + B * n)) :=
  abv_coeff_aeval_le_linear ⟨none, σ⟩ hA hx hd hp
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {d n : ℕ} {h : ℝ}
theorem affineHeight_jetCoeffs_aeval [Finite ι] (n : ℕ) (x : ι → PowerSeries K)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + ∑ k ∈ range d, affineHeight (jetCoeffs (n / (k+1)) x) := by
  let b (k : ℕ) (v : Emb K) := v.logsAff (jetCoeffs (n / (k+1)) x)
  let a (v : Emb K) := v.arch (h + d + n)
  have hb (k : ℕ) (v : Emb K) : 0 ≤ b k v := v.logsAff_nonneg (Set.finite_range _)
  suffices affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      mean K (fun v => a v + ∑ k ∈ range d, b k v) by
    rwa [mean_add a, mean_sum _ b, mean_arch, sum_congr rfl
      (fun k _ => mean_logsAff (Set.finite_range _))] at this
  apply affineHeight_le'
  · exact (light_arch _).add (light_sum (fun k _ => light_logsAff (Set.finite_range _)))
  · intro v
    exact add_nonneg (v.arch_nonneg (by positivity)) (sum_nonneg fun k _ => hb k v)
  · rintro v ⟨i,m⟩
    rw [← add_zero (∑ k ∈ range d, b k v), ← zero_mul (m.val : ℝ)]
    refine v.abv_coeff_aeval_le (fun k _ => hb k v) ?_ (hd i) (hp i) (Nat.lt_succ_iff.mp m.2)
    intro k _ i j hj
    rw [zero_mul, add_zero]
    exact v.abv_le_exp_logsAff (Set.finite_range (jetCoeffs (n / (k+1)) x))
      (i, ⟨j, Nat.lt_succ_iff.mpr hj⟩)
theorem affineHeight_jetCoeffs_aeval_linear [Finite ι] (n : ℕ)
    {x : ι → PowerSeries K} {A B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ m ≤ n, affineHeight (jetCoeffs m x) ≤ A + B * m)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + (d * A + B * n * (1 + log d)) := by
  apply (affineHeight_jetCoeffs_aeval n x hd hh hp).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ range d, (A + B * n * ((k+1 : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun k _ => (hx _ (Nat.div_le_self ..)).trans (add_le_add le_rfl ?_)
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le hB
    _ = d * A + B * n * harmonic d := by
      simp [sum_add_distrib, ← mul_sum, harmonic]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))
end OAI.NumberTheory.Transcendence.Arith
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix Groups MatrixApprox Arith Curves.Continuation
open scoped Kronecker MvPolynomialNorm
variable {ι J : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq J] [Fintype J]
    {k c n a m d : ℕ} [NeZero n]
    {t : Transition ι} {h h' : Hol ι} {p : Poly ι J}
abbrev Index (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) (J : Type) (m : ℕ) :=
  (Sheet ι n × J) × Fin m
variable (R : Realization t h h' k c n a m)
def Realization.square (p : Poly ι J) : Matrix (Index ι n J m) (Index ι n J m) qbar :=
  cut t.delta (sandwich p h h' R.F)
lemma Light.map (hh : Light t c h) (σ : GK t.K) :
    GeneralLinearGroup.map (PowerSeries.map ((σ : GQ).toAlgHom.toRingHom)) h = h := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro l
  change PowerSeries.coeff l (PowerSeries.map (σ : GQ).toAlgHom.toRingHom (h.val i j)) = _
  rw [PowerSeries.coeff_map]
  exact (mem_GK _).mp σ.property _ (hh.inField (false,i,j) l)
section
variable {S I I' J₀ J' H : Type*} [CommSemiring S]
lemma onLast_perm [DecidableEq H] (e : Equiv.Perm H) (M : Matrix (I × J₀) (I' × J') S) :
    (onLast H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _)) = onLast H M := by
  ext
  simp [onLast_apply]
lemma onSides_perm [DecidableEq H] (e : Equiv.Perm I) (f : Equiv.Perm I')
    (M : Matrix (I × J₀) (I' × J') S) :
    (onSides H M).submatrix (Equiv.prodCongr (Equiv.prodCongr e (.refl _)) (.refl _))
      (Equiv.prodCongr (Equiv.prodCongr f (.refl _)) (.refl _)) =
        onSides H (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  ext
  rw [submatrix_apply, onSides_apply, onSides_apply]
  rfl
lemma cut_perm [DecidableEq I'] [Fintype I'] {l : ℕ} (z : S)
    (M : Matrix (I × Fin m) (I' × Fin l) S) (e : Equiv.Perm I) (f : Equiv.Perm I') :
    (cut z M).submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _)) =
      cut z (M.submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr f (.refl _))) := by
  rw [cut, cut, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr f (.refl _))]
  congr 1
  ext
  simp [one_apply]
end
def Endpoint.perm (x : Endpoint ι) (σ : GQ) : Equiv.Perm (Index ι n J m) :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.mulLeft (x.orient σ n)) (.refl _)) (.refl _)
lemma Realization.sandwich_invariant (hh : Light t c h) (hh' : Light t c h')
    (σ : GK t.K) :
    (sandwich p h h' R.F).map (σ : GQ).toAlgHom.toRingHom =
      (sandwich p h h' R.F).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  rw [map_sandwich, hh.map, hh'.map, sandwich,
    ← submatrix_mul_equiv _ _ _ (t.src.perm σ),
    ← submatrix_mul_equiv _ _ _ (t.dst.perm σ)]
  unfold Endpoint.perm
  rw [onLast_perm, onLast_perm, onSides_perm]
  congr 3
  exact Matrix.ext fun _ _ => R.invariant σ _ _ _ _
lemma Realization.square_invariant (hh : Light t c h) (hh' : Light t c h')
    (hd : (t.delta : ℂ) ∈ t.K) (σ : GK t.K) :
    (R.square p).map (σ : GQ) =
      (R.square p).submatrix (t.dst.perm σ) (t.src.perm σ) := by
  have hz : (σ : GQ).toAlgHom.toRingHom t.delta = t.delta :=
    (mem_GK _).mp σ.property _ hd
  change (R.square p).map (σ : GQ).toAlgHom.toRingHom = _
  rw [square, cut_map, sandwich_invariant R hh hh', hz]
  exact (cut_perm ..).symm
section
variable {S I I' J₀ J' : Type*} [Field S] [CharZero S] [Algebra.IsAlgebraic ℚ S]
    (H : Type*) [DecidableEq H]
    {M : Matrix (I × J₀) (I' × J') S} {c : ℝ}
lemma height_onLast (h : SmallHeight c M) : SmallHeight c (onLast H M) := by
  apply h.restrict
  intro i j
  rw [onLast_apply]
  split
  · exact fun _ => ⟨_, _, rfl⟩
  · simp
lemma height_onSides (h : SmallHeight c M) : SmallHeight c (onSides H M) := by
  exact (height_onLast H h).reindex ..
end
def jetCost (c d m : ℕ) : ℝ :=
  (d : ℝ) + d + m + ((d : ℝ)*c + c * m * (1 + Real.log d))
private lemma jetMat_coeffs_height {S I I' : Type*} [Field S] [CharZero S]
    [Algebra.IsAlgebraic ℚ S] [Finite I] [Finite I']
    (f : Matrix I I' (PowerSeries S)) (m : ℕ) :
    SmallHeight (affineHeight (jetCoeffs m (fun ij : I × I' => f ij.1 ij.2))) (jetMat m f) := by
  apply jetMat_height (Set.finite_range _)
  exact fun i j l hl => ⟨((i,j), ⟨l, by omega⟩), rfl⟩
omit [DecidableEq J] [Fintype J] in
lemma run_apply {S : Type} [CommRing S] [alg : Algebra ℤ S] (p : Poly ι J) (g : GL ι S) (i j) :
    run p g i j = MvPolynomial.aeval (glEntries g) (p i j) := by
  have h : alg = Ring.toIntAlgebra S := Subsingleton.elim _ _
  subst alg
  rfl
lemma Light.jet_height (hh : Light t c h) (hp : Test t.grade d p) (m : ℕ) :
    SmallHeight (jetCost c d m) (jetMat m (run p h)) := by
  let x := glEntries h
  have hx (l : ℕ) (_ : l ≤ m) : affineHeight (jetCoeffs l x) ≤ c + (c : ℝ) * l := by
    exact (hh.height (l+1)).trans (by push_cast; exact le_of_eq (by ring))
  have he := affineHeight_jetCoeffs_aeval_linear m (by positivity) hx
    (p := fun ij : J × J => p ij.1 ij.2)
    (fun _ => hp.degree _ _) (by positivity) (fun _ => hp.norm _ _)
  apply (jetMat_coeffs_height _ _).mono
  simp_rw [run_apply p h]
  exact he
def logIndex (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n]
    (J : Type) [Fintype J] (m : ℕ) : ℝ :=
  Real.log (Fintype.card (Index ι n J m))
lemma Realization.sandwich_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l) (sandwich p h h' R.F) :=
  ((height_onLast _ (hh'.jet_height hp m)).mul
    (height_onSides _ (smallHeight_iff.mpr R.height))).mul
    (height_onLast _ (hh.jet_height hp R.l))
lemma Realization.square_height (hh : Light t c h) (hh' : Light t c h')
    (hp : Test t.grade d p) :
    SmallHeight (jetCost c d m + c * m * Real.log n + logIndex ι n J m +
      jetCost c d R.l + logIndex ι n J R.l +
      (1 + Arith.height t.delta) * m + logIndex ι n J R.l) (R.square p) :=
  cut_height (R.sandwich_height hh hh' hp) _
lemma Realization.square_ref (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (ht : t.valid 1) (ha : 2 ≤ a) :
    MatSmall (-((k : ℝ)*m))
      ((R.square p).map qbar.val -
        (simultaneous t 1 n p t.target ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
  obtain ⟨T, he, h⟩ := R.model 1 hd hm hp ht ha le_rfl
  change MatSmall _ ((R.square p).map (emb 1) - _)
  rw [square, cut_map, ← he rfl]
  exact h.2.1
lemma Realization.square_loc (hp : Test t.grade d p)
    (hd : 1 ≤ d) (hm : (n*a)^c * d ≤ m) (σ : GQ) (ht : t.valid σ)
    {b : ℕ} (hb : 2 ≤ b) (hba : b ≤ a)
    {u : ℝ} (hu : 0 ≤ u) (hu' : ‖emb σ t.delta‖ ≤ Real.exp u) :
    ∃ L ∈ allowed m m
        (simultaneous t σ n p '' {g | g ∈ t.moves σ ∧ IsSmall (b^c) g}),
      Near ((Fintype.card (Index ι n J m) : ℝ) / b)
        (-((b : ℝ)*m) + (1+u)*m + logIndex ι n J R.l)
        ((R.square p).map (emb σ)) L := by
  obtain ⟨_, _, _, _, M, hs, _, _, h⟩ := R.model σ hd hm hp ht hb hba
  rw [square, cut_map]
  refine ⟨_, cut_allowed hs (emb σ t.delta), ?_⟩
  have hn := cut_near h hu hu'
  simpa only [logIndex, Index, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hn
omit [DecidableEq J] [Fintype J] in
lemma allowed_register {σ : GQ} {s : Set (GL ι ℤ)} {l : ℕ}
    {M : Matrix (Index ι n J m) (Index ι n J l) ℂ}
    (h : M ∈ allowed m l (simultaneous t σ n p '' s))
    (u' u : Sheet ι n) (b' : Fin m) (b : Fin l) :
    M.submatrix (fun j => ((u', j), b')) (fun j => ((u, j), b)) ∈
      Submodule.span ℂ
        ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, ⟨g, hg, rfl⟩, L, rfl⟩ := h
    by_cases hu : u' = t.step σ n g * u
    · have hm : run p (t.dR σ g) ∈ Submodule.span ℂ
          ((fun g => run p (t.dR σ g)) '' {g | g ∈ s ∧ u' = t.step σ n g * u}) :=
        Submodule.subset_span ⟨g, ⟨hg, hu⟩, rfl⟩
      convert Submodule.smul_mem _ (L b' b) hm using 1
      ext
      simp [simultaneous, hu, mul_comm]
    · convert (Submodule.zero_mem _) using 1
      ext
      simp [simultaneous, hu]
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
  | smul _ _ _ h => exact Submodule.smul_mem _ _ h
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
noncomputable section
open Filter
open scoped Topology
namespace PowerSeries
variable (K : Type*) [NormedField K] [IsUltrametricDist K]
def restrictedSubalgebra (r : ℝ) : Subalgebra K (PowerSeries K) where
  carrier := {f | IsRestricted r f}
  add_mem' := PowerSeries.isRestricted.add r
  mul_mem' := PowerSeries.isRestricted.mul r
  algebraMap_mem' := PowerSeries.isRestricted_C r
def Tate (r : ℝ) : Type _ := restrictedSubalgebra K r
deriving CommRing, Algebra K
namespace Tate
variable {K} {r : ℝ}
def forget : Tate K r →ₐ[K] PowerSeries K := (restrictedSubalgebra K r).val
instance : CoeOut (Tate K r) (PowerSeries K) := ⟨forget⟩
lemma forget_injective : Function.Injective (forget (K := K) (r := r)) :=
  Subtype.val_injective
lemma ext {f g : Tate K r}
    (h : ∀ i : ℕ, coeff i (forget f) = coeff i (forget g)) : f = g :=
  forget_injective (PowerSeries.ext h)
lemma restricted (f : Tate K r) : IsRestricted r (forget f) := f.2
@[simp]
lemma forget_algebraMap (a : K) : forget (algebraMap K (Tate K r) a) = C a := rfl
def var : Tate K r :=
  ⟨X, by
    rw [show (X : K⟦X⟧) = monomial 1 1 by ext; rw [coeff_monomial, coeff_X]]
    exact PowerSeries.isRestricted_monomial r 1 1⟩
@[simp] lemma forget_var : forget (var : Tate K r) = X := rfl
instance : Norm (Tate K r) where
  norm f := gaussNorm norm r (forget f)
lemma norm_eq (f : Tate K r) :
    ‖f‖ = ⨆ i : ℕ, ‖coeff i (forget f)‖ * r ^ i :=
  gaussNorm_eq norm r _
lemma hasGaussNorm (f : Tate K r) : HasGaussNorm norm r (forget f) :=
  ((PowerSeries.isRestricted_iff' r _).mp f.restricted).bddAbove_range
lemma coeff_le (f : Tate K r) (i : ℕ) :
    ‖coeff i (forget f)‖ * r ^ i ≤ ‖f‖ :=
  le_gaussNorm norm r _ f.hasGaussNorm i
lemma norm_le_iff {f : Tate K r} {a : ℝ} :
    ‖f‖ ≤ a ↔ ∀ i : ℕ, ‖coeff i (forget f)‖ * r ^ i ≤ a :=
  norm_eq f ▸ ciSup_le_iff f.hasGaussNorm
variable [hr : Fact (0 < r)]
lemma norm_add_le_max (f g : Tate K r) :
    ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  gaussNorm_add_le_max norm r (forget f) (forget g) hr.out.le norm_nonneg
    IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm
lemma normedSpaceCore : NormedSpace.Core K (Tate K r) where
  norm_nonneg f := gaussNorm_nonneg norm r (forget f) norm_nonneg
  norm_smul c f := by
    rw [norm_eq, norm_eq, Real.mul_iSup_of_nonneg (norm_nonneg _)]
    simp only [map_smul, norm_smul, mul_assoc]
  norm_triangle f g := by
    have h (f : Tate K r) : 0 ≤ ‖f‖ := gaussNorm_nonneg norm r (forget f) norm_nonneg
    exact (norm_add_le_max f g).trans <|
      max_le (le_add_of_nonneg_right (h g)) (le_add_of_nonneg_left (h f))
  norm_eq_zero_iff f :=
    (gaussNorm_eq_zero_iff norm r (forget f) norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) hr.out f.hasGaussNorm).trans (map_eq_zero_iff _ forget_injective)
instance : NormedAddCommGroup (Tate K r) := .ofCore normedSpaceCore
instance : IsUltrametricDist (Tate K r) :=
  .isUltrametricDist_of_isNonarchimedean_norm norm_add_le_max
instance : NormedCommRing (Tate K r) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le f g := by
    refine norm_le_iff.mpr fun i => ?_
    rw [map_mul, coeff_mul]
    obtain ⟨⟨a,b⟩,h,hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.HasAntidiagonal.antidiagonal i)
      (fun x => coeff x.1 (forget f) * coeff x.2 (forget g))
    obtain rfl : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.mp (h ⟨(i,0), by simp⟩)
    exact (mul_le_mul_of_nonneg_right hmax (pow_nonneg hr.out.le _)).trans <| by
      rw [pow_add, norm_mul, mul_mul_mul_comm]
      exact mul_le_mul (f.coeff_le _) (g.coeff_le _) (by have := hr.out; positivity) (norm_nonneg _)
instance : NormedAlgebra K (Tate K r) where
  norm_smul_le c f := (normedSpaceCore.norm_smul c f).le
@[simp] lemma norm_var : ‖(var : Tate K r)‖ = r := by
  refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
  · rw [forget_var, coeff_X]
    split
    · subst i; simp
    · simpa using hr.out.le
  · simpa [coeff_X] using (var : Tate K r).coeff_le 1
instance : NormOneClass (Tate K r) where
  norm_one := by
    refine le_antisymm (norm_le_iff.mpr fun i => ?_) ?_
    · rw [map_one, coeff_one]
      split
      · subst i; simp
      · simp
    · simpa using (1 : Tate K r).coeff_le 0
lemma lipschitzWith_coeff (i : ℕ) :
    LipschitzWith ((r ^ i)⁻¹).toNNReal (fun f : Tate K r => coeff i (forget f)) := by
  have hr' : 0 < r ^ i := pow_pos hr.out _
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr'.le), ← div_eq_inv_mul,
    le_div_iff₀ hr', dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  exact coeff_le _ _
lemma continuous_coeff (i : ℕ) :
    Continuous (fun f : Tate K r => coeff i (forget f)) :=
  (lipschitzWith_coeff i).continuous
instance [CompleteSpace K] : CompleteSpace (Tate K r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose a ha using fun i => cauchySeq_tendsto_of_complete
    ((lipschitzWith_coeff i).uniformContinuous.comp_cauchySeq hu)
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ i, ‖coeff i (forget (u n)) - a i‖ * r ^ i ≤ ε := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu ε he
    refine ⟨N, fun n hn i => le_of_tendsto
      (((ha i).const_sub _).norm.mul_const _) ?_⟩
    refine (eventually_ge_atTop N).mono fun m hm => ?_
    simpa using (norm_le_iff (f := u n - u m) (a := ε)).mp (by rw [← dist_eq_norm]; exact (hN n hn m hm).le) i
  have hf : IsRestricted r (mk a) := by
    rw [PowerSeries.isRestricted_iff']
    refine Metric.tendsto_atTop.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := h (ε/3) (by positivity)
    obtain ⟨I,hI⟩ := Metric.tendsto_atTop.mp
      ((PowerSeries.isRestricted_iff' r _).mp (restricted (u N))) (ε / 3) (by positivity)
    refine ⟨I, fun i hi => ?_⟩
    have hb := (le_abs_self _).trans_lt (by simpa only [dist_zero_right, Real.norm_eq_abs] using hI i hi)
    rw [coeff_mk, dist_zero_right, Real.norm_of_nonneg (by have := hr.out; positivity)]
    have h₁ := mul_le_mul_of_nonneg_right
      (norm_sub_le (coeff i (forget (u N))) (coeff i (forget (u N)) - a i))
      (pow_nonneg hr.out.le i)
    rw [sub_sub_cancel, add_mul] at h₁
    linarith [hN N le_rfl i]
  refine ⟨⟨_,hf⟩, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h _ (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  erw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  erw [map_sub]
  change ‖coeff i (forget (u n)) - coeff i (mk a)‖ * r ^ i ≤ ε / 2
  rw [coeff_mk]
  exact hN n hn i
lemma hasSum_power (f : Tate K r) :
    HasSum (fun i => coeff i (forget f) • var ^ i) f := by
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
    ((PowerSeries.isRestricted_iff' r _).mp f.restricted) _ (half_pos he)
  refine ⟨Finset.range N, fun s hs => ?_⟩
  rw [dist_eq_norm']
  refine lt_of_le_of_lt (norm_le_iff.mpr fun i => ?_) (half_lt_self he)
  simp [coeff_X_pow]
  split
  next => simp [(half_pos he).le]
  next hi =>
    rw [sub_zero]
    have h := hN i (not_lt.mp fun h => hi (hs (Finset.mem_range.mpr h)))
    exact (le_abs_self _).trans (by simpa only [dist_zero_right, Real.norm_eq_abs] using h.le)
lemma induction {p : Tate K r → Prop}
    (closed : IsClosed {f | p f})
    (power : ∀ (a : K) (n : ℕ), p (a • var ^ n))
    (add : ∀ f g, p f → p g → p (f + g))
    (f : Tate K r) : p f := by
  refine closed.mem_of_tendsto f.hasSum_power (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ _ add (by simpa using power 0 0) (fun i _ => power _ i)
section evaluation
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A] {x : A} (hx : ‖x‖ ≤ r)
include hx
omit hr in
lemma summable (f : Tate K r) : Summable fun i => coeff i (forget f) • x ^ i := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun i => ?_) ((PowerSeries.isRestricted_iff' r _).mp f.restricted)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
def evalLin : Tate K r →ₗ[K] A where
  toFun f := ∑' i, coeff i (forget f) • x ^ i
  map_add' f g := by
    simp only [map_add, add_smul]
    exact (summable hx f).tsum_add (summable hx g)
  map_smul' c f := by
    simp only [map_smul, smul_assoc, RingHom.id_apply]
    exact ((summable hx f).hasSum.const_smul c).tsum_eq
lemma evalLin_le (f : Tate K r) : ‖evalLin hx f‖ ≤ ‖f‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => le_trans ?_ (f.coeff_le i)
  rw [norm_smul]
  gcongr
  exact (norm_pow_le x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
lemma evalLin_continuous : Continuous (evalLin hx : Tate K r → A) := by
  refine ((evalLin hx).mkContinuous 1 ?_).continuous
  simpa using evalLin_le hx (K := K)
lemma evalLin_pow (i : ℕ) : evalLin (K := K) hx (var ^ i) = x ^ i := by
  simp [evalLin, coeff_X_pow]
def eval : Tate K r →ₐ[K] A :=
  .ofLinearMap (evalLin hx)
    (by simpa using evalLin_pow (K := K) hx 0)
    (by
      intro f g
      have := evalLin_continuous (K := K) hx
      induction f using induction with
      | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | power a i =>
        induction g using induction with
        | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | power b j =>
          rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul,
            smul_mul_smul_comm, evalLin_pow, evalLin_pow, evalLin_pow, pow_add])
@[simp]
lemma eval_var : eval (K := K) hx var = x := by
  simpa [eval] using evalLin_pow (K := K) hx 1
lemma norm_eval_le (f : Tate K r) : ‖eval hx f‖ ≤ ‖f‖ := evalLin_le hx f
lemma continuous_eval : Continuous (eval (K := K) hx) := evalLin_continuous hx
lemma hasSum_eval (f : Tate K r) :
    HasSum (fun i => coeff i (forget f) • x ^ i) (eval hx f) :=
  (summable hx f).hasSum
end evaluation
lemma hom_ext {A : Type*} [NormedRing A] [NormedAlgebra K A]
    (f g : Tate K r →ₐ[K] A) (hf : Continuous f) (hg : Continuous g)
    (h : f var = g var) :
    f = g := by
  refine AlgHom.ext fun p => ?_
  induction p using induction with
  | closed => exact isClosed_eq hf hg
  | power _ _ => simp [h]
  | add _ _ i j => rw [map_add, map_add, i, j]
section translate
variable [CompleteSpace K]
def translate {a : K} (ha : ‖a‖ ≤ r) : Tate K r →ₐ[K] Tate K r :=
  eval (x := var + algebraMap K _ a) ((norm_add_le_max ..).trans (by simp [ha]))
@[simp] lemma translate_var {a : K} (ha : ‖a‖ ≤ r) :
    translate ha var = var + algebraMap K _ a := eval_var _
lemma norm_translate_le {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    ‖translate ha f‖ ≤ ‖f‖ := norm_eval_le _ _
lemma continuous_translate {a : K} (ha : ‖a‖ ≤ r) : Continuous (translate ha) :=
  continuous_eval _
@[simp]
lemma MvPolynomial.translate_zero (f : Tate K r) :
    translate (a := 0) (by simpa using hr.out.le) f = f := by
  have h0 : ‖(0:K)‖ ≤ r := by simpa using hr.out.le
  exact DFunLike.congr_fun (hom_ext (translate h0) (AlgHom.id K _) (continuous_translate h0)
    continuous_id (by simp)) f
lemma MvPolynomial.translate_translate {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (f : Tate K r) :
    translate hb (translate ha f) = translate (a := a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f := by
  have hab : ‖a+b‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((translate hb).comp (translate ha)) (translate hab)
    ((continuous_translate hb).comp (continuous_translate ha)) (continuous_translate hab) ?_) f
  simp [add_comm, add_left_comm]
lemma eval_translate {a b : K} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (f : Tate K r) :
    eval hb (translate ha f) = eval (x := a+b)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)) f := by
  have hab : ‖a+b‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  refine DFunLike.congr_fun (hom_ext ((eval hb).comp (translate ha)) (eval hab)
    ((continuous_eval hb).comp (continuous_translate ha)) (continuous_eval hab) ?_) f
  simp [add_comm]
@[simp]
lemma eval_zero_arg (f : Tate K r) :
    eval (x := (0:K)) (by simpa using hr.out.le) f = constantCoeff (forget f) := by
  rw [← (hasSum_eval _ _).tsum_eq, tsum_eq_single 0]
  · simp
  intro b hb
  simp [hb]
@[simp]
lemma constantCoeff_translate {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    constantCoeff (forget (translate ha f)) = eval ha f := by
  rw [← eval_zero_arg, eval_translate]
  simp
end translate
section restrict
variable {s : ℝ} [hs : Fact (0 < s)]
def restrict (h : s ≤ r) : Tate K r →ₐ[K] Tate K s where
  toFun f := ⟨forget f, (PowerSeries.isRestricted_iff' s _).mpr
    (squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.out.le _))
      (fun _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _))
      ((PowerSeries.isRestricted_iff' r _).mp f.restricted))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
omit hr in
@[simp]
lemma forget_restrict (h : s ≤ r) (f : Tate K r) : forget (restrict h f) = forget f := rfl
omit hr in
lemma norm_restrict_le (h : s ≤ r) (f : Tate K r) : ‖restrict h f‖ ≤ ‖f‖ := by
  rw [norm_le_iff]
  intro i
  rw [forget_restrict]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.out.le h _) (norm_nonneg _)).trans
    (coeff_le f i)
lemma continuous_restrict (h : s ≤ r) : Continuous (restrict h : Tate K r → _) := by
  refine ((restrict h (K := K)).toLinearMap.mkContinuous 1 ?_).continuous
  intro f
  simpa using norm_restrict_le h f
lemma eval_restrict [CompleteSpace K] (h : s ≤ r) {a : K} (ha : ‖a‖ ≤ s)
    (f : Tate K r) : eval ha (restrict h f) = eval (ha.trans h) f :=
  (hasSum_eval ha (restrict h f)).unique (hasSum_eval (ha.trans h) f)
end restrict
lemma coeff_derivative_le (f : Tate K r) (i : ℕ) :
    ‖coeff i ((PowerSeries.derivative (R := K)) (forget f))‖ * r ^ i ≤
      r⁻¹ * (‖coeff (i+1) (forget f)‖ * r ^ (i+1)) := by
  rw [coeff_derivative, ← Nat.cast_add_one, norm_mul, ← div_eq_inv_mul,
    pow_succ, ← mul_assoc _ _ r, mul_div_cancel_right₀ _ hr.out.ne']
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))
    (pow_nonneg hr.out.le _)
def derivation : Derivation K (Tate K r) (Tate K r) where
  toFun f := ⟨PowerSeries.derivative (R := K) (forget f), by
    apply (PowerSeries.isRestricted_iff' r _).mpr
    refine squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.out.le _))
      f.coeff_derivative_le ?_
    simpa using (((PowerSeries.isRestricted_iff' r _).mp f.restricted).comp
      (tendsto_add_atTop_nat 1)).const_mul r⁻¹⟩
  map_add' f g := forget_injective (map_add (PowerSeries.derivative (R := K)) (forget f) (forget g))
  map_smul' c f := forget_injective (map_smul (PowerSeries.derivative (R := K)).toLinearMap c (forget f))
  map_one_eq_zero' := forget_injective ((PowerSeries.derivative (R := K)).map_one_eq_zero)
  leibniz' f g := forget_injective ((PowerSeries.derivative (R := K)).leibniz (forget f) (forget g))
@[simp] lemma forget_derivation (f : Tate K r) :
    forget (derivation f) = PowerSeries.derivative (R := K) (forget f) := rfl
lemma continuous_derivation : Continuous (derivation : Tate K r → _) := by
  refine ((derivation (K := K) (r := r)).toLinearMap.mkContinuous r⁻¹ ?_).continuous
  intro f
  exact norm_le_iff.mpr fun i => (f.coeff_derivative_le i).trans
    (mul_le_mul_of_nonneg_left (f.coeff_le _) (inv_nonneg.mpr hr.out.le))
@[simp] lemma derivation_var : derivation (var : Tate K r) = 1 :=
  forget_injective derivative_X
lemma derivation_translate [CompleteSpace K] {a : K} (ha : ‖a‖ ≤ r) (f : Tate K r) :
    derivation (translate ha f) = translate ha (derivation f) := by
  induction f using induction with
  | closed =>
    exact isClosed_eq (continuous_derivation.comp (continuous_translate ha))
      ((continuous_translate ha).comp continuous_derivation)
  | add _ _ i j => rw [map_add, map_add, map_add, map_add, i, j]
  | power _ _ =>
    simp [Derivation.map_smul, Derivation.leibniz_pow]
end Tate
end PowerSeries
theorem _root_.PowerSeries.Tate.ext_iff.{_w0} : ∀ {K : Type _w0} [inst : NormedField.{_w0} K] [inst_1 : IsUltrametricDist.{_w0} K] {r : ℝ} {f g : PowerSeries.Tate.{_w0} K r}, Eq.{_w0 + 1} f g ↔ ∀ (i : ℕ), Eq.{_w0 + 1} ((PowerSeries.coeff.{_w0} i) (PowerSeries.Tate.forget.{_w0} f)) ((PowerSeries.coeff.{_w0} i) (PowerSeries.Tate.forget.{_w0} g)) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.PowerSeries.Tate.ext; exact _h⟩
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open PowerSeries MatrixApprox
open Real (exp)
open scoped Kronecker
namespace TateJet
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {r : ℝ} [hr : Fact (0 < r)]
omit hr in
lemma coeff_le {a s : ℝ} (hs : exp (-s) ≤ r)
    {f : Tate K r} (h : ‖f‖ ≤ exp a) (k : ℕ) :
    ‖coeff k (Tate.forget f)‖ ≤ exp (a + k*s) := by
  rw [← sub_neg_eq_add, Real.exp_sub, le_div_iff₀ (Real.exp_pos _), ← mul_neg,
    Real.exp_nat_mul]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_nonneg _) hs k) (norm_nonneg _)) ((f.coeff_le k).trans h)
variable [CompleteSpace K]
variable {x : K}
lemma translateMat_eq (hx : ‖x‖ ≤ r) {m n : ℕ} (i : Fin m) (j : Fin n) :
    translateMat m n x i j = coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j.val))) := by
  rw [translateMat, Matrix.of_apply, ← Polynomial.coeff_coe]
  simp [Polynomial.taylor_pow]
lemma coeff_translate_var_pow (hx : ‖x‖ ≤ r) (i j : ℕ) :
    coeff i (Tate.forget (Tate.translate hx (Tate.var ^ j))) =
      (j.choose i : K) * x ^ (j - i) :=
  (translateMat_eq hx (Fin.last i) (Fin.last j)).symm.trans (translateMat_apply ..)
lemma hasSum_translate (hx : ‖x‖ ≤ r) (f : Tate K r) (i : ℕ) :
    HasSum (fun j : ℕ => (j.choose i : K) * x ^ (j-i) * coeff j (Tate.forget f))
      (coeff i (Tate.forget (Tate.translate hx f))) := by
  have h := f.hasSum_power.map (Tate.translate hx) (Tate.continuous_translate hx)
  refine (h.map ((coeff i).comp Tate.forget.toLinearMap)
    (Tate.continuous_coeff i)).congr_fun (fun j => ?_)
  simp only [Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_smul]
  rw [coeff_translate_var_pow, smul_eq_mul, mul_comm]
variable {s t a : ℝ}
lemma error (hr' : exp (-s) ≤ r) (ht : 0 ≤ t) (hst : s ≤ t)
    (hx : ‖x‖ ≤ r) (hxt : ‖x‖ ≤ exp (-t))
    {f : Tate K r} (hf : ‖f‖ ≤ exp a)
    {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    ‖(∑ j : Fin n, translateMat m n x i j * coeff j (Tate.forget f)) -
      coeff i (Tate.forget (Tate.translate hx f))‖ ≤ exp (a + s*n - t*(n-m)) := by
  simp only [translateMat_apply]
  rw [norm_sub_rev, Fin.sum_univ_eq_sum_range (fun j => (j.choose i.val : K) *
    x^(j-i.val) * coeff j (Tate.forget f))]
  rw [← ((hasSum_nat_add_iff' n).mpr (hasSum_translate hx f i)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun j => ?_)
  rw [norm_mul, norm_mul, norm_pow]
  apply le_trans (mul_le_mul
    ((mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hxt _)) (coeff_le hr' hf _)
        (norm_nonneg _) (by positivity))
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub (by omega), Nat.cast_add]
  have : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
  nlinarith
variable {α β : Type*} {F : Matrix α β (Tate K r)}
omit hr [CompleteSpace K] in
lemma small (hr' : exp (-s) ≤ r) (hs : 0 ≤ s) (hF : MatSmall a F) (m : ℕ) :
    MatSmall (a + m*s) (jetMat m (F.map Tate.forget)) := by
  intro i j
  rw [jetMat_apply]
  split
  · refine (coeff_le hr' (hF _ _) _).trans ?_
    apply Real.exp_le_exp.mpr
    gcongr
    omega
  · rw [norm_zero]
    exact Real.exp_nonneg _
lemma move [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hr' : exp (-s) ≤ r) (hr₁ : r ≤ 1) (hst : s ≤ t)
    (hx : ‖x‖ ≤ r) (hxt : ‖x‖ ≤ exp (-t)) (hF : MatSmall a F)
    {m n : ℕ} (hmn : m ≤ n) :
    MatSmall (a + s*n - t*(n-m))
      (((1 : Matrix α α K) ⊗ₖ translateMat m n x) * jetMat n (F.map Tate.forget) -
        jetMat m ((F.map (Tate.translate hx)).map Tate.forget) *
          ((1 : Matrix β β K) ⊗ₖ translateMat m n x)) := by
  rintro ⟨u,i⟩ ⟨v,j⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_irrel, jetMat_apply']
  have ht : 0 ≤ t := by
    simpa using (Real.exp_le_exp.mpr (neg_le_neg hst)).trans (hr'.trans hr₁)
  have hf : ‖F u v * Tate.var ^ j.val‖ ≤ exp a := (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le ..).trans
      (by rw [Tate.norm_var]; exact pow_le_one₀ hr.out.le hr₁))).trans (hF u v))
  have h := error hr' ht hst hx hxt hf hmn i
  rw [map_mul (Tate.translate hx), map_mul, map_mul, coeff_mul_jet m] at h
  simpa only [translateMat_eq hx, map_pow, Tate.forget_var] using h
end TateJet
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open scoped Kronecker
variable {α β γ Y : Type*} {m n k : ℕ} {R R' : Type*}
abbrev Wire (α Y : Type*) (m : ℕ) := (α × Y) × Fin m
def swap : Wire α Y m ≃ (α × Fin m) × Y where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
section
variable [CommRing R]
def acts (α : Type*) [DecidableEq α] (m : ℕ) (C : Matrix Y Y R) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  ((1 : Matrix α α R) ⊗ₖ C) ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)
section
variable [DecidableEq α]
lemma acts_swap (C : Matrix Y Y R) :
    acts α m C = ((1 : Matrix (α × Fin m) (α × Fin m) R) ⊗ₖ C).submatrix swap swap := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i = j <;> by_cases g : k = l <;>
    simp [acts, swap, h, g]
lemma acts_mul [Fintype α] [Fintype Y] (C D : Matrix Y Y R) :
    acts α m (C * D) = acts α m C * acts α m D := by
  unfold acts
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp
lemma acts_one [DecidableEq Y] :
    acts α m (1 : Matrix Y Y R) = 1 := by
  simp [acts]
lemma map_acts [CommRing R'] (φ : R →+* R') (C : Matrix Y Y R) :
    (acts α m C).map φ = acts α m (C.map φ) := by
  simp [acts, map_kronecker]
end
open scoped PowerSeries
def widen (Y : Type*) [DecidableEq Y]
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y m) (Wire α Y n) R :=
  (S ⊗ₖ (1 : Matrix Y Y R)).submatrix swap swap
section
variable [DecidableEq Y]
lemma widen_sub (S S' : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S-S') = widen Y S - widen Y S' := by
  unfold widen
  rw [sub_kronecker]
  rfl
lemma widen_mul [Fintype β] [Fintype Y]
    (S : Matrix (γ × Fin k) (β × Fin m) R) (T : Matrix (β × Fin m) (α × Fin n) R) :
    widen Y (S * T) = widen Y S * widen Y T := by
  unfold widen
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
lemma widen_kron (P : Matrix β α R) (T : Matrix (Fin m) (Fin n) R) :
    widen Y (P ⊗ₖ T) = (P ⊗ₖ (1 : Matrix Y Y R)) ⊗ₖ T := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  exact mul_right_comm ..
lemma widen_jet (A : Matrix β α R⟦X⟧) :
    widen Y (jetMat m A) = jetMat m (A ⊗ₖ (1 : Matrix Y Y R⟦X⟧)) := by
  ext ⟨⟨i,i'⟩,k⟩ ⟨⟨j,j'⟩,l⟩
  by_cases h : i' = j' <;>
    simp [widen, swap, jetMat_apply', h]
lemma map_widen [CommRing R'] (φ : R →+* R')
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    (widen Y S).map φ = widen Y (S.map φ) := by
  simp [widen, ← Matrix.submatrix_map, map_kronecker]
lemma acts_widen [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] [Fintype Y]
    (S : Matrix (β × Fin m) (α × Fin n) R) (C : Matrix Y Y R) :
    acts β m C * widen Y S = widen Y S * acts α n C := by
  rw [acts_swap, acts_swap, widen, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp
end
def band (α : Type*) [DecidableEq α] (m : ℕ) (H : Matrix Y Y R⟦X⟧) :
    Matrix (Wire α Y m) (Wire α Y m) R :=
  jetMat m ((1 : Matrix α α _) ⊗ₖ H)
section
variable [DecidableEq α]
lemma map_band [CommRing R'] (φ : R →+* R') (H : Matrix Y Y R⟦X⟧) :
    (band α m H).map φ = band α m (H.map (PowerSeries.map φ)) := by
  simp [band, ← jetMat_map, map_kronecker]
lemma band_const (C : Matrix Y Y R) :
    band α m (C.map PowerSeries.C) = acts α m C := by
  rw [acts, ← jetMat_C]
  simp [band, map_kronecker]
lemma band_mul [Fintype α] [Fintype Y] (H K : Matrix Y Y R⟦X⟧) :
    band α m (H * K) = band α m H * band α m K := by
  simp [band, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
end
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq Y]
omit [Fintype α] in
lemma band_mul_jet [DecidableEq β]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (jetMat m J) = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
omit [Fintype β] in
lemma jet_mul_band [DecidableEq α]
    (J : Matrix β α R⟦X⟧) (H : Matrix Y Y R⟦X⟧) :
    widen Y (jetMat m J) * band α m H = jetMat m (J ⊗ₖ H) := by
  simp [band, widen_jet, ← jetMat_mul, ← Matrix.mul_kronecker_mul]
lemma band_mul_sheet [DecidableEq α] [DecidableEq β]
    (P : Matrix β α R) (H : Matrix Y Y R⟦X⟧) :
    band β m H * widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) =
    widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) * band α m H := by
  rw [← jetMat_C, band_mul_jet, jet_mul_band]
variable [DecidableEq α] [DecidableEq β]
def enrich (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :=
  band β m K * widen Y S * band α n H
lemma map_enrich [CommRing R'] (φ : R →+* R')
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    (enrich H K S).map φ =
      enrich (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ) := by
  simp [enrich, Matrix.map_mul, map_band, map_widen]
omit [DecidableEq Y] in
lemma acts_band {C : Matrix Y Y R} {H : Matrix Y Y R⟦X⟧}
    (h : Commute (C.map PowerSeries.C) H) :
    acts α m C * band α m H = band α m H * acts α m C := by
  rw [← band_const, ← band_mul, h.eq, band_mul]
lemma acts_enrich {H K : Matrix Y Y R⟦X⟧} {C : Matrix Y Y R}
    (h : Commute (C.map PowerSeries.C) H)
    (g : Commute (C.map PowerSeries.C) K)
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    acts β m C * enrich H K S = enrich H K S * acts α n C := by
  rw [enrich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, acts_band g,
    Matrix.mul_assoc (band β m K), acts_widen,
    ← Matrix.mul_assoc (band β m K), Matrix.mul_assoc, acts_band h, ← Matrix.mul_assoc]
end
section crop
def crop (h : k ≤ m) (A : Matrix (β × Fin m) (α × Fin m) R) :
    Matrix (β × Fin k) (α × Fin k) R :=
  A.submatrix (Prod.map id (Fin.castLE h)) (Prod.map id (Fin.castLE h))
lemma crop_kron [CommRing R] (h : k ≤ m)
    (P : Matrix β α R) (T : Matrix (Fin m) (Fin m) R) :
    crop h (P ⊗ₖ T) = P ⊗ₖ (T.submatrix (Fin.castLE h) (Fin.castLE h)) :=
  rfl
lemma crop_wire [CommRing R] (h : k ≤ m) (P : Matrix β α R) :
    crop h (P ⊗ₖ 1) = P ⊗ₖ 1 := by
  rw [crop_kron, Matrix.submatrix_one _ (Fin.castLE_injective h)]
lemma through_crop [CommRing R] [Fintype α] [Fintype β]
    (h : k ≤ m) {A : Matrix (β × Fin m) (α × Fin m) R}
    {P : Matrix β β R} {Q : Matrix α α R}
    (hc : (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) * A = A * (Q ⊗ₖ (1 : Matrix (Fin m) (Fin m) R))) :
    (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)) * crop h A = crop h A * (Q ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  simpa [crop, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]
    using congrFun (congrFun hc (u, Fin.castLE h i)) (v, Fin.castLE h j)
end crop
section
open scoped PowerSeries
variable [CommRing R]
variable [Fintype α] [Fintype β] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq Y]
def run (h : k ≤ m) (d : R)
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    Matrix (Wire β Y k) (Wire α Y k) R :=
  crop h (cut d (enrich H K S))
lemma map_run [CommRing R'] (φ : R →+* R') (h : k ≤ m) (d : R)
    (H K : Matrix Y Y R⟦X⟧) (S : Matrix (β × Fin m) (α × Fin n) R) :
    (run h d H K S).map φ =
      run h (φ d) (H.map (PowerSeries.map φ)) (K.map (PowerSeries.map φ)) (S.map φ) := by
  simp [run, crop, ← Matrix.submatrix_map, cut_map, map_enrich]
lemma acts_run (h : k ≤ m) (d : R)
    {H K : Matrix Y Y R⟦X⟧} {C : Matrix Y Y R}
    (h₁ : Commute (C.map PowerSeries.C) H)
    (h₂ : Commute (C.map PowerSeries.C) K)
    (S : Matrix (β × Fin m) (α × Fin n) R) :
    acts β k C * run h d H K S = run h d H K S * acts α k C := by
  apply through_crop
  rw [← acts]
  rw [cut, ← Matrix.mul_assoc, acts_enrich h₁ h₂, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [acts, ← Matrix.mul_kronecker_mul]
end
section
variable [Fintype α] [Fintype β] [Fintype γ] [Fintype Y]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq Y]
variable {A : Finset ℂ} (s : System A γ) (t : System A Y)
def tensorSystem : System A (γ × Y) where
  T p := s.T p ⊗ₖ t.T p
  refl x := by simp [s.refl, t.refl]
  trans p q := by rw [s.trans, t.trans, Matrix.mul_kronecker_mul]
  analytic x i j := (s.analytic x _ _).mul (t.analytic x _ _)
  analytic_rev x i j := (s.analytic_rev x _ _).mul (t.analytic_rev x _ _)
lemma H_tensorSystem (x) :
    (tensorSystem s t).H x = s.H x ⊗ₖ t.H x := by
  ext i j : 1
  exact taylorSeries_fun_mul (s.analytic x i.1 j.1) (t.analytic x i.2 j.2)
lemma I_tensorSystem (x) :
    (tensorSystem s t).I x = s.I x ⊗ₖ t.I x := by
  ext i j : 1
  exact taylorSeries_fun_mul (s.analytic_rev x i.1 j.1) (t.analytic_rev x i.2 j.2)
lemma enrich_full (m r : ℕ) (z : ℕ → U A) :
    enrich (t.H (z 0)) (t.I (z r)) (s.full m r z) = (tensorSystem s t).full m r z := by
  rw [enrich, System.full, System.full, H_tensorSystem, I_tensorSystem, widen_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (widen Y (jetMat _ _)), jet_mul_band]
  rw [widen_mul, ← Matrix.mul_assoc, band_mul_jet, widen_kron, Matrix.one_kronecker_one]
lemma enrich_fullG (m r : ℕ) (z : ℕ → U A)
    (a : Matrix γ α ℂ) (b : Matrix β γ ℂ) :
    enrich (t.H (z 0)) (t.I (z r)) (s.fullG m r z a b) =
      (tensorSystem s t).fullG m r z (a ⊗ₖ 1) (b ⊗ₖ 1) := by
  rw [System.fullG, System.fullG, ← enrich_full]
  unfold enrich
  rw [widen_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (widen Y (a ⊗ₖ 1)), ← band_mul_sheet,
    widen_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, band_mul_sheet, widen_kron, widen_kron]
  simp only [Matrix.mul_assoc]
end
lemma lowRank_enrich
    [Field R] [Fintype α] [Fintype β] [Fintype Y]
    [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (H K : Matrix Y Y (PowerSeries R))
    {S S' : Matrix (β × Fin m) (α × Fin n) R}
    {w : ℝ} (h : LowRank w (S - S')) :
    LowRank (w * Fintype.card Y) (enrich H K S - enrich H K S') := by
  rw [enrich, enrich, ← Matrix.sub_mul, ← Matrix.mul_sub, ← widen_sub]
  apply LowRank.mul_right
  apply LowRank.mul_left
  exact (h.kronecker (LowRank.width (1 : Matrix Y Y R))).submatrix _ _
section span
lemma kron_mem {D : Set (Matrix β α ℂ)} {P : Matrix β α ℂ}
    (h : P ∈ D) (B : Matrix (Fin m) (Fin n) ℂ) :
    P ⊗ₖ B ∈ allowed m n D :=
  Submodule.subset_span ⟨P,h,B,rfl⟩
lemma allowed_mono {D D' : Set (Matrix β α ℂ)} (h : D ⊆ D') :
    allowed m n D ≤ allowed m n D' :=
  Submodule.span_mono (by rintro _ ⟨_,h₁,_,rfl⟩; exact ⟨_,h h₁,_,rfl⟩)
lemma allowed_mul [Fintype β]
    {D : Set (Matrix β α ℂ)} {D' : Set (Matrix γ β ℂ)} {D'' : Set (Matrix γ α ℂ)}
    (h : ∀ P ∈ D', ∀ Q ∈ D, P * Q ∈ D'')
    {A : Matrix (γ × Fin k) (β × Fin m) ℂ} {B : Matrix (β × Fin m) (α × Fin n) ℂ}
    (hA : A ∈ allowed k m D') (hB : B ∈ allowed m n D) :
    A * B ∈ allowed k n D'' := by
  induction hA using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih jh => rw [Matrix.add_mul]; exact add_mem ih jh
  | smul _ _ _ ih => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ih
  | mem _ hp =>
    induction hB using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih jh => rw [Matrix.mul_add]; exact add_mem ih jh
    | smul _ _ _ ih => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ih
    | mem _ hq =>
      obtain ⟨_,hp,_,rfl⟩ := hp
      obtain ⟨_,hq,_,rfl⟩ := hq
      rw [← Matrix.mul_kronecker_mul]
      exact kron_mem (h _ hp _ hq) _
lemma crop_allowed {D : Set (Matrix β α ℂ)} {A : Matrix (β × Fin m) (α × Fin m) ℂ}
    (hA : A ∈ allowed m m D) (h : k ≤ m) : crop h A ∈ allowed k k D := by
  induction hA using Submodule.span_induction with
  | zero => exact (allowed k k D).zero_mem
  | add _ _ _ _ ih jh => exact (allowed k k D).add_mem ih jh
  | smul c _ _ ih => exact (allowed k k D).smul_mem c ih
  | mem _ hp =>
    obtain ⟨_,hp,_,rfl⟩ := hp
    rw [crop_kron]
    exact kron_mem hp _
end span
section
lemma low_model [Fintype α] [DecidableEq α] (hk : k ≤ m)
    {F G : Matrix (β × Fin m) (α × Fin n) ℂ}
    {a e w w' j : ℝ} {D : Set (Matrix β α ℂ)} {P : Matrix β α ℂ} {d : ℂ}
    (h : HasModel a e w j D d P F) (hG : LowRank w' (G-F))
    {b : ℝ} (hb : 0 ≤ b) (hd : ‖d‖ ≤ Real.exp b) :
    ∃ M ∈ allowed k k D, MatSmall j (M - P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
      Near (w+w') (e + (1+b)*m + Real.log (Fintype.card (α × Fin n))) (crop hk (cut d G)) M := by
  obtain ⟨_,_,M,hM,_,hJ,hF⟩ := h
  refine ⟨_, crop_allowed (cut_allowed hM d) hk, ?_, ?_⟩
  · rw [← crop_wire hk]; exact hJ.submatrix _ _
  have hN := (hF.symm.trans_lowRank (by simpa using hG.neg)).symm
  exact (cut_near hN hb hd).submatrix _ _
end
section padic
open PowerSeries
open Real (exp)
variable [NormedField R] [IsUltrametricDist R]
lemma disk_translateMat {d : R} (hd : ‖d‖ ≤ 1) : MatSmall 0 (translateMat m n d) := by
  intro i j
  rw [translateMat_apply, Real.exp_zero, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans (pow_le_one₀ (norm_nonneg _) hd)
variable {r : ℝ} [Fact (0 < r)]
private lemma small_copies (α : Type*) [DecidableEq α]
    {a : ℝ} {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) :
    MatSmall a ((1 : Matrix α α _) ⊗ₖ H) := by
  intro i j
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split
  · rw [one_mul]; exact h _ _
  rw [zero_mul, norm_zero]; exact Real.exp_nonneg _
private lemma small_band (α : Type*) [DecidableEq α]
    {a t : ℝ} (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r)
    {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) (m : ℕ) :
    MatSmall (a + m * (t/10)) (band α m (H.map Tate.forget)) := by
  simpa [band, map_kronecker] using TateJet.small hr (by positivity) (small_copies α h) m
variable [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
variable {a t : ℝ} {P : Matrix β α R} {d : R}
variable [CompleteSpace R]
private lemma shift_sheet
    (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r) (hr₁ : r ≤ 1)
    (hd : ‖d‖ ≤ r) (hdt : ‖d‖ ≤ exp (-t)) (hP : MatSmall 0 P)
    {H : Matrix Y Y (Tate R r)} (h : MatSmall a H) (hn : n = 2*m) :
    Near 0 (a + (t/10)*n - t*(n-m))
      (widen Y (P ⊗ₖ translateMat m n d) * band α n (H.map Tate.forget))
      (band β m ((H.map (Tate.translate hd)).map Tate.forget) *
       widen Y (P ⊗ₖ translateMat m n d)) := by
  have hw : widen Y (P ⊗ₖ translateMat m n d) =
      widen Y (P ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) *
      ((1 : Matrix (α × Y) (α × Y) R) ⊗ₖ translateMat m n d) := by
    simp [widen_kron, ← Matrix.mul_kronecker_mul]
  rw [hw, Matrix.mul_assoc, ← Matrix.mul_assoc (band β m _), band_mul_sheet,
    Matrix.mul_assoc, ← zero_add (a + _ - _)]
  refine Near.mul_left_ultra ?_ ?_
  · simpa [band, map_kronecker] using
      (TateJet.move hr hr₁ (by linarith) hd hdt (small_copies α h) (show m ≤ n by omega)).near
  · rw [widen_kron]
    exact ((hP.kronecker MatSmall.one).kronecker MatSmall.one).mono (by simp)
omit [Fact (0 < r)] [DecidableEq Y] [CompleteSpace R] in
private lemma compose_frame
    (K H : Matrix Y Y (Tate R r)) (D : Matrix Y Y R)
    (h : K * H = D.map (algebraMap R _)) :
    band β m (K.map Tate.forget) * band β m (H.map Tate.forget) =
      acts β m D := by
  rw [← band_mul, ← Matrix.map_mul, h, ← band_const]
  congr 1
omit [IsUltrametricDist R] [CompleteSpace R] in
private lemma exact_cut (P : Matrix β α R) (D : Matrix Y Y R) (d : R) (hmn : m ≤ n) :
    cut (-d) (acts β m D * widen Y (P ⊗ₖ translateMat m n d)) =
      (P ⊗ₖ D) ⊗ₖ 1 := by
  simp [cut, acts, widen_kron, ← Matrix.mul_kronecker_mul, translateMat_mul hmn]
lemma disk_run
    (ht : 0 ≤ t) (hr : Real.exp (-(t/10)) ≤ r) (hr₁ : r ≤ 1)
    (hd : ‖d‖ ≤ r) (hdt : ‖d‖ ≤ exp (-t))
    (hn : n = 2*m) (hk : k ≤ m)
    (hP : MatSmall 0 P)
    {H K : Matrix Y Y (Tate R r)} (hH : MatSmall a H) (hK : MatSmall a K)
    {D : Matrix Y Y R} (hD : K * H.map (Tate.translate hd) = D.map (algebraMap R _))
    {w : ℝ} {S : Matrix (β × Fin m) (α × Fin n) R}
    (hS : Near w (-t*m) S (P ⊗ₖ translateMat m n d)) :
    Near (w * Fintype.card Y) (2*a - t/2*m)
      (run hk (-d) (H.map Tate.forget) (K.map Tate.forget) S)
      ((P ⊗ₖ D) ⊗ₖ 1) := by
  have hw : Near (w * Fintype.card Y) (-t*m)
      (widen Y S) (widen Y (P ⊗ₖ translateMat m n d)) := by
    rw [← add_zero (-t * _)]
    exact (hS.kronecker_right MatSmall.one).submatrix _ _
  have hw := hw.mul_right_ultra (small_band α ht hr hH n)
  have hm := shift_sheet ht hr hr₁ hd hdt hP hH hn
  rw [show a + t/10*n - t*(n-m) = -t*m + (a+n*(t/10))
      by rw [hn, Nat.cast_mul, Nat.cast_ofNat]; ring] at hm
  have he := (hw.trans_ultra hm).mul_left_ultra (small_band β ht hr hK m)
  rw [add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, compose_frame _ _ _ hD] at he
  rw [run, ← crop_wire hk, ← exact_cut P D d (show m ≤ n by omega)]
  have hb : ‖-d‖ ≤ 1 := by rw [norm_neg]; exact hd.trans hr₁
  unfold crop
  apply Near.submatrix
  refine (he.mul_right_ultra (MatSmall.one.kronecker (disk_translateMat hb))).mono le_rfl ?_
  rw [hn, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith
end padic
section height
open Arith
open Real (log)
open scoped PowerSeries
variable [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
lemma height_widen (Y : Type*) [DecidableEq Y] {S : Matrix (β × Fin m) (α × Fin n) R}
    {a : ℝ} (h : SmallHeight a S) : SmallHeight a (widen Y S) := by
  rw [← add_zero a]
  exact (h.kronecker SmallHeight.one).submatrix _ _
lemma height_band (α : Type*) [DecidableEq α] [Finite Y] {H : Matrix Y Y R⟦X⟧} {a : ℝ}
    (h : affineHeight (fun t : (Y × Y) × Fin (m+1) =>
      PowerSeries.coeff t.2 (H t.1.1 t.1.2)) ≤ a) :
    SmallHeight a (band α m H) := by
  refine ⟨_, (Emb.budget_logsAff (Set.finite_range _)).mono h, fun v _ i j => ?_⟩
  simp only [band, jetMat_apply]
  split
  · rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split
    · rw [one_mul]
      exact v.abv_le_exp_logsAff (Set.finite_range (fun t : (Y × Y) × Fin (m+1) =>
        PowerSeries.coeff t.2 (H t.1.1 t.1.2)))
        ((i.1.2,j.1.2),⟨i.2.val-j.2.val,by omega⟩)
    · rw [zero_mul, map_zero, map_zero]; exact Real.exp_nonneg _
  rw [map_zero]; exact Real.exp_nonneg _
lemma height_run
    [Fintype α] [Fintype β] [Fintype Y] [DecidableEq α] [DecidableEq β] [DecidableEq Y]
    (hk : k ≤ m)
    {d : R} {H K : Matrix Y Y R⟦X⟧}
    {S : Matrix (β × Fin m) (α × Fin n) R} {a : ℝ}
    (hd : (1 + height d)*m ≤ a)
    (hH : SmallHeight a (band α n H))
    (hK : SmallHeight a (band β m K))
    (hS : SmallHeight a S)
    (ha : log (Fintype.card (Wire α Y n)) ≤ a)
    (hb : log (Fintype.card (Wire β Y m)) ≤ a) :
    SmallHeight (7*a) (run hk d H K S) := by
  refine SmallHeight.submatrix
    ((cut_height ((hK.mul (height_widen Y hS)).mul hH) d).mono ?_) _ _
  unfold Wire at *
  linarith
end height
end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves.Continuation
open scoped Classical Kronecker
section
variable {S H R : Type*} [Fintype S] [CommRing R] {m l : ℕ}
def wrap (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R) : Matrix (H × Fin m) (H × Fin l) R :=
  jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w
lemma wrap_def [DecidableEq S] (w : Matrix S H (PowerSeries R))
    (r : Matrix H S (PowerSeries R)) (t : Matrix (Fin m) (Fin l) R) :
    wrap w r t = jetMat m r * ((1 : Matrix S S R) ⊗ₖ t) * jetMat l w := by
  have he : ‹DecidableEq S› = Classical.typeDecidableEq S := Subsingleton.elim _ _
  rw [he]
  rfl
variable (w : Matrix S H (PowerSeries R)) (r : Matrix H S (PowerSeries R))
    (t : Matrix (Fin m) (Fin l) R)
lemma map_wrap {R' : Type*} [CommRing R'] (f : R →+* R') :
    (wrap w r t).map f =
      wrap (w.map (PowerSeries.map f)) (r.map (PowerSeries.map f)) (t.map f) := by
  simp [wrap, Matrix.map_mul, jetMat_map, MatrixApprox.map_kronecker]
lemma wrap_relabel {H' S' : Type*} [Fintype S'] (e : S' ≃ S) (i j : H' → H) :
    wrap (w.submatrix e i) (r.submatrix j e) t =
      (wrap w r t).submatrix (Prod.map j id) (Prod.map i id) := by
  rw [wrap, wrap, ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _)),
    ← submatrix_mul_equiv _ _ _ (Equiv.prodCongr e (.refl _))]
  have he :
      ((1 : Matrix S S R) ⊗ₖ t).submatrix
        (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
        (1 : Matrix S' S' R) ⊗ₖ t := by
    ext; simp [one_apply]
  rw [he]
  rfl
variable {J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
open Exponential.Transport.Loop in
lemma wrap_tensor (M M' : Matrix J J (PowerSeries R)) :
    onLast H (jetMat m M') * onSides J (wrap w r t) * onLast H (jetMat l M) =
      wrap (w ⊗ₖ M) (r ⊗ₖ M') t := by
  have hl (m) (M : Matrix J J (PowerSeries R)) : onLast H (jetMat m M) = band H m M := by
    ext ⟨⟨i,_⟩,_⟩ ⟨⟨j,_⟩,_⟩
    by_cases h : i = j <;> simp [band, onLast_apply, jetMat_apply', h]
  have hs : onSides J (wrap w r t) = widen J (wrap w r t) := by
    ext
    simp [onSides_apply, widen, Exponential.Transport.Loop.swap, one_apply]
  rw [hl, hl, hs, wrap_def, wrap_def, widen_mul, widen_mul, widen_kron,
      one_kronecker_one, ← band_mul_jet, ← jet_mul_band]
  simp only [Matrix.mul_assoc]
end
variable {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]
namespace Slot
def gate (s : Slot ι n) (m l : ℕ) (w : ℕ → qbar) :=
  wrap s.write s.read (tau m l w)
variable {s : Slot ι n} {t : Transition ι} {w : ℕ → qbar} {C H : ℝ}
lemma Controlled.gate_invariant (h : s.Controlled t C H) (hw : ∀ i, (w i : ℂ) ∈ t.K)
    (m l : ℕ) (σ : GK t.K) (u' b' u b) :
    (σ : GQ) (s.gate m l w (u', b') (u, b)) =
      s.gate m l w (t.dst.orient σ n * u', b') (t.src.orient σ n * u, b) := by
  obtain ⟨e, ha, hb⟩ := h.invariant σ
  let f := (σ : GQ).toAlgHom.toRingHom
  have he : (fun i => f (w i)) = w :=
    funext fun i => (mem_GK _).mp σ.property _ (hw i)
  have hl : s.write.map (PowerSeries.map f) = s.write.submatrix e (t.src.orient σ n * ·) :=
    Matrix.ext ha
  have hr : s.read.map (PowerSeries.map f) = s.read.submatrix (t.dst.orient σ n * ·) e :=
    Matrix.ext hb
  change (s.gate m l w).map f (u', b') (u, b) = _
  rw [gate, map_wrap, hl, hr, map_tau, he, wrap_relabel]
  rfl
def lifted (σ : GQ) (h : Hol ι) : GL ι (PowerSeries ℂ) :=
  GeneralLinearGroup.map (PowerSeries.map (emb σ)) h
lemma map_sandwich_gate {J : Type} [DecidableEq J] [Fintype J] (p : Poly ι J)
    (σ : GQ) (h h' : Hol ι) (m l : ℕ) :
    (sandwich p h h' (s.gate m l w)).map (emb σ) =
      wrap (s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h))
        (s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h'))
        (tau m l (fun i => emb σ (w i))) := by
  rw [map_sandwich, gate, map_wrap, map_tau, wrap_tensor]
  rfl
open Real (log exp)
lemma gate_height (t : Transition ι) (l : ℕ) (w : ℕ → qbar) (C : ℝ) :
    ∃ B : ℝ, ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      ∀ (s : Slot ι n) (H : ℝ), s.Controlled t C H →
      ∀ m : ℕ, (Fintype.card s.S : ℝ) ≤ m → H ≤ m →
        SmallHeight (B * m * log n) (s.gate m l w) := by
  obtain ⟨c, hc, hτ⟩ := tau_height l w
  refine ⟨C * (1 + 2 ^ l) + (5 + c + 2 ^ l) / log 2,
      fun n _ hn s H h m hs hH => ?_⟩
  unfold gate wrap
  refine (((h.height_read m).mul (SmallHeight.one.kronecker (hτ m))).mul
    (h.height_write _)).mono ?_
  have hlog (k : ℕ) : log (Fintype.card (s.S × Fin k)) ≤ (m : ℝ) + k := by
    by_cases hz : Fintype.card (s.S × Fin k) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hexp (x : ℝ) : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
    exact mul_le_mul (hs.trans (hexp _))
      (hexp _) (by positivity) (Real.exp_pos _).le
  have hd : 0 < log 2 := Real.log_pos (by norm_num)
  have hq : (1 : ℝ) ≤ log n / log 2 :=
    (one_le_div hd).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he := hlog (len m l)
  have eq : (len m l : ℝ) = 2 ^ l * m := by rw [len_eq]; push_cast; rfl
  rw [eq] at he ⊢
  rw [div_eq_mul_inv] at hq ⊢
  linarith only [hH, hlog m, he,
    mul_le_mul_of_nonneg_left hq
      (show 0 ≤ (5 + c + 2 ^ l) * (m : ℝ) by positivity)]
end Slot
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation Groups
open Real (exp log)
open scoped Classical Kronecker MvPolynomialNorm
variable {ι J : Type} [DecidableEq ι] [Fintype ι]
variable {gr : ι → ℕ} {C H : ℝ}
lemma analytic_entries {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (v) : AnalyticAt ℂ (fun z => glEntries (f z) v) x := by
  rcases v with ⟨_|_,i,j⟩
  · exact hf i j
  · exact analyticAt_GL_inv f hf i j
lemma analytic_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    (p : Poly ι J) (i j) :
    AnalyticAt ℂ (fun z => run p (f z) i j) x := by
  simp_rw [run_apply]
  exact .aeval_mvPolynomial (analytic_entries hf) _
lemma taylorSeries_run {f : ℂ → GL ι ℂ} {x : ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => (f z).val i j) x)
    {F : GL ι (PowerSeries ℂ)}
    (he : ∀ v, taylorSeries x (fun z => glEntries (f z) v) = glEntries F v)
    (p : Poly ι J) (i j) :
    taylorSeries x (fun z => run p (f z) i j) = run p F i j := by
  simp_rw [run_apply]
  rw [taylorSeries_aeval_mvPolynomial (analytic_entries hf), funext he]
variable {d : ℕ} [Fintype J] [DecidableEq J] {p : Poly ι J}
lemma Test.small_run (hp : Test gr d p)
    {g : GL ι ℂ} {u : ℝ} (hu : 0 ≤ u) (hg : MatSmall u g.val) (hg' : MatSmall u g⁻¹.val) :
    MatSmall (d + d * u) (run p g) := by
  have he : ∀ v, ‖glEntries g v‖ ≤ exp u := by
    rintro ⟨_|_,i,j⟩
    · exact hg i j
    · exact hg' i j
  have hb := Real.one_le_exp hu
  intro i j
  rw [run_apply, MvPolynomial.aeval_def, Real.exp_add, Real.exp_nat_mul]
  refine (MvPolynomial.norm_eval₂Hom_le_pow ?_ hb he _).trans
    (mul_le_mul (hp.norm i j) (pow_le_pow_right₀ hb (hp.degree i j))
      (by positivity) (Real.exp_pos _).le)
  intro a; simp [Int.norm_eq_abs]
namespace Terrain
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A}
def test (T : Terrain ι S A) (p : Poly ι J) : Wreath T.F S J where
  chart := T.chart
  act := T.act
  block q i := run p (T.tr q i)
namespace Moderate
variable (h : T.Moderate gr C H)
include h
lemma tr_inv (q : πpath x y) (i) :
    T.tr q.symm (T.act q i) = (T.tr q i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.trans_tr, Path.Homotopic.Quotient.trans_symm, h.refl_tr]
lemma analytic_inv (x u i j) :
    AnalyticAt ℂ (fun z => (T.localMat x u z)⁻¹.val i j) (x : ℂ) :=
  analyticAt_GL_inv _ (h.analytic x u) i j
lemma test_sound (hp : Test gr d p) : (T.test p).Sound where
  refl := h.refl
  trans := h.trans
  refl_block x i := by simp [test, h.refl_tr, hp.one]
  trans_block q q' i := by
    simp only [test]
    rw [h.trans_tr, hp.mul _ _ (h.upper _ _) (h.upper _ _)]
  analytic_chart x s i := h.analytic_write x i s
  analytic_block x i := analytic_run (h.analytic x i) p
  analytic_chart_rev := h.analytic_read
  analytic_block_rev x i a b := by
    simp only [test, h.tr_inv]
    exact analytic_run (h.analytic_inv x i) p a b
lemma block_small (hp : Test gr d p) {r : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (he : Edge (exp r) x y) (i) :
    MatSmall (d + d * (C * r)) ((T.test p).block (direct x y) i) := by
  apply hp.small_run (by positivity) (h.tr_small i hr he)
  rw [← h.tr_inv, direct_symm]
  exact h.tr_small _ hr he.symm
end Moderate
end Terrain
namespace Slot.Scene
variable {n : ℕ} [NeZero n] {t : Transition ι} {s : Slot ι n} {h h' : Hol ι}
    {σ : GQ} {R δ : ℝ} {l : ℕ} {w : ℕ → qbar}
variable (P : s.Scene t h h' σ R δ l w C H)
def D (p : Poly ι J) := (P.T.test p).display
lemma sound (hp : Test t.grade d p) : (P.D p).Sound :=
  (P.moderate.test_sound hp).display
def ins (p : Poly ι J) : Matrix (s.S × J) (Sheet ι n × J) ℂ :=
  (P.D p).ins (Prod.map P.a id)
def out (p : Poly ι J) : Matrix (Sheet ι n × J) (s.S × J) ℂ :=
  (P.D p).out (Prod.map P.b id)
lemma page (hp : Test t.grade d p) :
    (P.D p).page (Prod.map P.a id) =
      s.write.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h) := by
  refine (P.moderate.test_sound hp).page_eq _ _ _ P.write ?_
  intro u
  exact taylorSeries_run (P.moderate.analytic P.x (P.a u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol u v) p
lemma scan (hp : Test t.grade d p) :
    (P.D p).scan (Prod.map P.b id) =
      s.read.map (PowerSeries.map (emb σ)) ⊗ₖ run p (lifted σ h') := by
  refine (P.moderate.test_sound hp).scan_eq _ _ _ P.read ?_
  intro u
  simp only [Terrain.test, P.moderate.tr_inv]
  exact taylorSeries_run (P.moderate.analytic_inv P.y (P.b u))
    (fun v => by rw [lifted, glEntries_map]; exact P.hol' u v) p
lemma full_gate (hp : Test t.grade d p) (m : ℕ) :
    (P.sound hp).system.fullG m l P.z (P.ins p) (P.out p) =
      (sandwich p h h' (s.gate m l w)).map (emb σ) := by
  rw [ins, out, (P.sound hp).fullG _ _ _ _ _ P.traces.source P.traces.target,
    P.scan hp, P.page hp, map_sandwich_gate, wrap_def, funext P.base]
def thru (p : Poly ι J) (q : πpath P.x P.y) : Matrix (Sheet ι n × J) (Sheet ι n × J) ℂ :=
  ((P.D p).move q).submatrix (Prod.map P.b id) (Prod.map P.a id)
lemma out_transfer_ins (hp : Test t.grade d p) (q : πpath (P.z 0) (P.z l)) :
    P.out p * (P.sound hp).system.T q * P.ins p =
      P.thru p (q.cast P.traces.source.symm P.traces.target.symm) :=
  (P.sound hp).out_transfer_ins _ _ _ P.traces.source P.traces.target
section
omit [DecidableEq J]
variable (p) in
lemma thru_apply (q : πpath P.x P.y) (i j) :
    P.thru p q i j = if P.b i.1 = P.T.act q (P.a j.1)
      then run p (P.T.tr q (P.a j.1)) i.2 j.2 else 0 :=
  rfl
lemma thru_of_match (p : Poly ι J) {q : πpath P.x P.y} {g : GL ι ℤ}
    (hm : P.T.Match P.a P.b t σ q g) :
    P.thru p q = simultaneous t σ n p g := by
  ext i j
  simp only [thru_apply, hm.update, hm.matrix]
  rfl
lemma thru_moves (p : Poly ι J) (q : πpath P.x P.y) :
    P.thru p q = 0 ∨
      ∃ g ∈ t.moves σ, P.T.Match P.a P.b t σ q g ∧ P.thru p q = simultaneous t σ n p g := by
  rcases P.moves q with e | ⟨g,hg,hm⟩
  · left
    ext i j
    rw [thru_apply, if_neg (e _ _)]
    rfl
  · exact Or.inr ⟨_, hg, hm, P.thru_of_match p hm⟩
end
lemma thru_target (hp : Test t.grade d p) (hσ : σ = 1) :
    P.out p * (P.sound hp).system.T (Continuation.path l P.z) * P.ins p =
      simultaneous t σ n p t.target := by
  rw [P.out_transfer_ins hp, P.traces.path_eq]
  simpa using P.thru_of_match p (P.target hσ)
section
omit [DecidableEq J]
lemma ins_small (p : Poly ι J) : MatSmall (H + C * R) (P.ins p) := by
  have hx : InCore R P.x := P.traces.source ▸ P.chain.inCore (Nat.zero_le _)
  have hx' := hx.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hx')).1.submatrix _ _
lemma out_small (p : Poly ι J) : MatSmall (H + C * R) (P.out p) := by
  have hy : InCore R P.y := P.traces.target ▸ P.chain.inCore le_rfl
  have hy' := hy.mono P.geom.pos (show R ≤ exp R by linarith only [Real.add_one_le_exp R])
  exact ((P.T.test p).chart_small (P.moderate.chart_small P.geom.one_le hy')).2.submatrix _ _
end
lemma growth (hp : Test t.grade d p) {r b : ℝ}
    (hr : R ≤ r) (hC : 1 ≤ C) (hH : 0 ≤ H) (hd : 1 ≤ (d : ℝ))
    (hb : 8 * (H + Fintype.card s.S + d * (C * r)) ≤ b) :
    (Fintype.card (s.S × J) : ℝ) ≤ exp b ∧
    (∀ {x y}, Edge (exp r) x y → MatSmall b ((P.sound hp).system.T (direct x y))) ∧
    MatSmall b (P.ins p) ∧ MatSmall b (P.out p) := by
  have hs := Nat.cast_nonneg (α := ℝ) (Fintype.card s.S)
  have hr' := P.geom.one_le.trans hr
  have hcr := one_le_mul_of_one_le_of_one_le hC hr'
  have h₁ := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ d) hcr
  have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ C * r) hd
  have hcard : (Fintype.card (s.S × J) : ℝ) ≤ exp (Fintype.card s.S + d) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    exact mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _)) hp.card (by positivity) (Real.exp_pos _).le
  have hlog : log (Fintype.card (s.S × J)) ≤ Fintype.card s.S + d := by
    by_cases hz : Fintype.card (s.S × J) = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]; positivity
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hcard
  have hio : H + C * R ≤ b := by
    linarith only [hb, hs, hH, hcr, h₂, mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ C)]
  refine ⟨hcard.trans (Real.exp_le_exp.mpr (by linarith only [hb, hs, hH, hd, h₁])), ?_,
    (P.ins_small p).mono hio, (P.out_small p).mono hio⟩
  intro x y he
  refine ((P.T.test p).paint_small (P.moderate.block_small hp hr' (by positivity) he)
    (P.moderate.chart_small hr' he.source) (P.moderate.chart_small hr' he.target)).mono ?_
  rw [← ((P.D p).chart y).card, ← ((P.D p).chart x).card]
  linarith only [hlog, hb, hH, hs, hd, h₁, h₂]
end Slot.Scene
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
namespace Matrix
variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]
theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp; positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x]; positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)
end Matrix
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Groups Filter
open Real (exp)
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
namespace Terrain.Moderate
variable {gr : ι → ℕ} {C H R : ℝ}
variable {A : Finset ℂ} {S : Type} [Fintype S] {T : Terrain ι S A}
variable {x y : U A} {q : πpath x y} {N : ℕ}
private lemma tr_list (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ∃ l : List (Matrix ι ι ℂ), l.length = N ∧
      l.prod = (T.tr q u).val ∧
      ∀ M ∈ l, M.BlockUnitriangular gr ∧ MatSmall (C * R) M := by
  induction hq with
  | refl =>
    exact ⟨[], rfl, by rw [h.refl_tr]; rfl, by simp⟩
  | @step _ y z q _ he ih =>
    rw [h.trans_tr]
    obtain ⟨l, hl, hq, hb⟩ := ih
    refine ⟨(T.tr (direct y z) (T.act q u)).val :: l, by simp [hl], by simp [hq], ?_⟩
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨h.upper .., h.tr_small _ hR (he.mono (by positivity)
        (by linarith only [Real.add_one_le_exp R]))⟩
    · exact hb M hM
private def trBound (ι : Type) [Fintype ι] (C R : ℝ) (N : ℕ) : ℝ :=
  Fintype.card ι * (1 + N * (Fintype.card ι * exp (C * R))) ^ Fintype.card ι
private lemma tr_le (h : T.Moderate gr C H) (hR : 1 ≤ R)
    (hq : Short R N q) (u : T.F x) :
    ‖(T.tr q u).val‖ ≤ trBound ι C R N := by
  obtain ⟨l, hl, e, hb⟩ := h.tr_list hR hq u
  rw [← e, trBound]
  apply opNorm_le_card (by positivity)
  simpa [hl] using entry_norm_prod_le l (Real.exp_pos _).le (fun _ h => (hb _ h).1)
    (fun _ h => (hb _ h).2)
end Terrain.Moderate
open Terrain.Moderate
private lemma isSmall_of_le {g : GL ι ℤ} {b : ℕ}
    (h : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g).val‖ ≤ b)
    (h' : ‖(GeneralLinearGroup.map (Int.castRingHom ℂ) g)⁻¹.val‖ ≤ b) :
    IsSmall b g := by
  intro v
  have e : ‖glEntries (GeneralLinearGroup.map (Int.castRingHom ℂ) g) v‖ ≤ b := by
    rcases v with ⟨_|_,i,j⟩
    · exact (entry_le_opNorm _ i j).trans h
    · exact (entry_le_opNorm _ i j).trans h'
  rw [← Nat.cast_le (α := ℝ)]
  simpa [glEntries_map] using e
private lemma norm_three {B M : ℝ} {L R T : GL ι ℂ}
    (hL : ‖L.val‖ ≤ B) (hR : ‖R.val‖ ≤ B) (hT : ‖T.val‖ ≤ M) :
    ‖(L * T * R).val‖ ≤ B * M * B := by
  have hB := (norm_nonneg _).trans hL
  have hM := (norm_nonneg _).trans hT
  rw [Units.val_mul, Units.val_mul]
  exact (norm_mul_le ..).trans <| mul_le_mul
    ((norm_mul_le ..).trans <| mul_le_mul hL hT (norm_nonneg _) hB)
    hR (norm_nonneg _) (by positivity)
lemma eventually_matches_small {t : Transition ι}
    (ht : {g | ∃ σ, t.valid σ ∧ (g = t.src.period σ ∨ g = t.dst.period σ)}.Finite)
    (C R D : ℝ) (hR : 1 ≤ R) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 2 ≤ b →
      ∀ {S : Type} [Fintype S] {A H} {T : Terrain ι S A} (_ : T.Moderate t.grade C H)
        {x y} {n : ℕ} [NeZero n] {a : Sheet ι n → T.F x} {a' : Sheet ι n → T.F y}
        {p : πpath x y} {σ} (_ : t.valid σ) {g},
          Short R ⌈(D*b)^20⌉₊ p → T.Match a a' t σ p g → IsSmall (b^c) g := by
  obtain ⟨B,hB⟩ := (ht.image (fun g => max ‖g.val‖ ‖g⁻¹.val‖)).bddAbove
  have hpow : PowBound (fun x => B * trBound ι C R ⌈(D*x)^20⌉₊ * B) (fun x => x) := by
    unfold trBound
    exact ((PowBound.const B).mul ((PowBound.const (Fintype.card ι : ℝ)).mul (((PowBound.const 1).add ((((PowBound.const D).mul PowBound.arg).pow 20).ceil.mul (PowBound.const ((Fintype.card ι : ℝ) * Real.exp (C * R))))).pow (Fintype.card ι)))).mul (PowBound.const B)
  filter_upwards [hpow.bound] with c hc b hb
  intro S _ A H T h x y n _ a a' p σ hσ g hp hm
  obtain ⟨hs, hs'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inl rfl⟩, rfl⟩)
  obtain ⟨hd, hd'⟩ := max_le_iff.mp (hB ⟨_, ⟨σ,hσ,.inr rfl⟩, rfl⟩)
  specialize hc (b : ℝ) (by exact_mod_cast hb)
  rw [← Nat.cast_pow] at hc
  have eq : GeneralLinearGroup.map (Int.castRingHom ℂ) g =
      (t.dst.period σ)⁻¹ * T.tr p (a 1) * t.src.period σ := by
    rw [hm.matrix, Transition.dR]
    simp [mul_assoc]
  apply isSmall_of_le
  · rw [eq]
    exact (norm_three hd' hs (h.tr_le hR hp _)).trans hc
  · rw [eq, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← h.tr_inv, ← _root_.mul_assoc]
    exact (norm_three hs' hd (h.tr_le hR hp.symm _)).trans hc
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix
lemma card_sheet_le (ι : Type) [DecidableEq ι] [Fintype ι] (n : ℕ) [NeZero n] :
    Fintype.card (Sheet ι n) ≤ n ^ (Fintype.card ι * Fintype.card ι) := by
  calc
    _ ≤ Fintype.card (Matrix ι ι (ZMod n)) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    _ = _ := by rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_mul]
end OAI.NumberTheory.Transcendence.Arc
end
end
section
section
open scoped Kronecker
variable {m n k p q r R : Type*}
namespace Matrix
public def prodSwap (A : Matrix (m × p) (n × q) R) :
    Matrix (p × m) (q × n) R :=
  A.submatrix Prod.swap Prod.swap
variable (A B : Matrix (m × p) (n × q) R)
@[simp] theorem prodSwap_apply (i j) :
    A.prodSwap i j = A i.swap j.swap := rfl
@[simp] theorem prodSwap_prodSwap : A.prodSwap.prodSwap = A := rfl
theorem prodSwap_injective :
    Function.Injective (prodSwap (m := m) (n := n) (p := p) (q := q) (R := R)) :=
  Function.LeftInverse.injective (g := prodSwap) prodSwap_prodSwap
theorem prodSwap_zero [Zero R] :
    (0 : Matrix (m × p) (n × q) R).prodSwap = 0 := rfl
theorem prodSwap_add [Add R] :
    (A + B).prodSwap = A.prodSwap + B.prodSwap := rfl
theorem prodSwap_sub [Sub R] :
    (A - B).prodSwap = A.prodSwap - B.prodSwap := rfl
theorem prodSwap_smul {S : Type*} [SMul S R] (x : S) :
    (x • A).prodSwap = x • A.prodSwap := rfl
theorem prodSwap_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (m × p) (n × q) R) :
    (∑ i ∈ s, f i).prodSwap = ∑ i ∈ s, (f i).prodSwap := by
  ext
  simp only [prodSwap_apply, Matrix.sum_apply]
theorem prodSwap_mul [Fintype n] [Fintype q] [AddCommMonoid R] [Mul R]
    (C : Matrix (n × q) (k × r) R) :
    (A * C).prodSwap = A.prodSwap * C.prodSwap :=
  (submatrix_mul_equiv A C _ (Equiv.prodComm ..) _).symm
theorem prodSwap_one [DecidableEq m] [DecidableEq p] [Zero R] [One R] :
    (1 : Matrix (m × p) (m × p) R).prodSwap = 1 := by
  ext
  simp [Matrix.one_apply]
theorem prodSwap_kron [CommMonoid R] (a : Matrix m n R) (b : Matrix p q R) :
    (a ⊗ₖ b).prodSwap = b ⊗ₖ a :=
  Matrix.ext fun _ _ => mul_comm _ _
variable [Semiring R]
theorem prodBlock_one_kron [DecidableEq m] (b : Matrix p q R) (i j : m) :
    ((1 : Matrix m m R) ⊗ₖ b).prodBlock i j = if i = j then b else 0 := by
  rw [prodBlock_kronecker, one_apply]
  split <;> simp
theorem prodBlock_mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    (b : Matrix q r R) (i : m) (j : n) :
    (A * ((1 : Matrix n n R) ⊗ₖ b)).prodBlock i j = A.prodBlock i j * b := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h, Matrix.mul_zero]
theorem prodBlock_one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    (b : Matrix r p R) (i : m) (j : n) :
    (((1 : Matrix m m R) ⊗ₖ b) * A).prodBlock i j = b * A.prodBlock i j := by
  rw [prodBlock_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [prodBlock_one_kron]
  · intro _ _ h
    rw [prodBlock_one_kron, if_neg h.symm, Matrix.zero_mul]
theorem sum_kron_prodBlock [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    ∑ i, ∑ j, single i j 1 ⊗ₖ A.prodBlock i j = A := by
  ext
  simp [Matrix.sum_apply, single_apply, ite_mul, ite_and, Finset.sum_ite_irrel]
end Matrix
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (log)
variable [NormedField R] {A B : Matrix (m × p) (n × q) R} {a b : ℝ}
theorem Near.prodSwap [Fintype n] [Fintype q] (h : Near a b A B) :
    Near a b A.prodSwap B.prodSwap :=
  h.submatrix _ _
namespace MatSmall
theorem prodSwap (h : MatSmall a A) : MatSmall a A.prodSwap :=
  h.submatrix _ _
theorem prodSwap_iff : MatSmall a A.prodSwap ↔ MatSmall a A :=
  ⟨fun h => h.prodSwap, prodSwap⟩
theorem prodBlock (h : MatSmall a A) (i j) : MatSmall a (A.prodBlock i j) :=
  h.submatrix _ _
theorem prodBlock_iff : MatSmall a A ↔ ∀ i j, MatSmall a (A.prodBlock i j) :=
  ⟨prodBlock, fun h i j => h i.1 j.1 i.2 j.2⟩
theorem mul_one_kron [Fintype n] [Fintype q] [DecidableEq n]
    {c : Matrix q r R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card q)) (A * ((1 : Matrix n n R) ⊗ₖ c)) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_mul_one_kron]
  exact (h.prodBlock i j).mul hc
theorem one_kron_mul [Fintype m] [Fintype p] [DecidableEq m]
    {c : Matrix r p R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card p)) (((1 : Matrix m m R) ⊗ₖ c) * A) := by
  refine prodBlock_iff.mpr fun i j => ?_
  rw [prodBlock_one_kron_mul]
  exact hc.mul (h.prodBlock i j)
theorem mul_kron_one [Fintype n] [Fintype q] [DecidableEq q]
    {c : Matrix n k R} (h : MatSmall a A) (hc : MatSmall b c) :
    MatSmall (a+b + log (Fintype.card n)) (A * (c ⊗ₖ (1 : Matrix q q R))) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact h.prodSwap.mul_one_kron hc
theorem kron_one_mul [Fintype m] [Fintype p] [DecidableEq p]
    {c : Matrix k m R} (hc : MatSmall b c) (h : MatSmall a A) :
    MatSmall (b+a + log (Fintype.card m)) ((c ⊗ₖ (1 : Matrix p p R)) * A) := by
  rw [← prodSwap_iff, prodSwap_mul, prodSwap_kron]
  exact hc.one_kron_mul h.prodSwap
end MatSmall
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Matrix MatrixApprox
open Real (log)
open scoped Kronecker
variable {X Y X' Y' : Type*} {m n : ℕ}
  {S : Set (Matrix X Y ℂ)} {F M : Matrix (X × Fin m) (Y × Fin n) ℂ}
  {h p r j : ℝ} {d : ℂ} {g : Matrix X Y ℂ}
theorem kron_mem_allowed {a : Matrix X Y ℂ} (ha : a ∈ S)
    (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S :=
  Submodule.subset_span ⟨a, ha, c, rfl⟩
theorem kron_mem_allowed_of_mem_span {a : Matrix X Y ℂ}
    (ha : a ∈ Submodule.span ℂ S) (c : Matrix (Fin m) (Fin n) ℂ) :
    a ⊗ₖ c ∈ allowed m n S := by
  induction ha using Submodule.span_induction with
  | mem _ ha => exact kron_mem_allowed ha _
  | zero => rw [zero_kronecker]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [add_kronecker]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [smul_kronecker]; exact Submodule.smul_mem _ _ hx
theorem mem_allowed_iff :
    F ∈ allowed m n S ↔ ∀ i k, F.prodSwap.prodBlock i k ∈ Submodule.span ℂ S := by
  constructor
  · intro hf i k
    unfold allowed at hf
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, c, rfl⟩ := hx
      rw [prodSwap_kron, prodBlock_kronecker]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => exact Submodule.smul_mem _ _ hx
  · intro hf
    rw [← prodSwap_prodSwap F, ← sum_kron_prodBlock F.prodSwap]
    simp only [prodSwap_sum, prodSwap_kron]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
      kron_mem_allowed_of_mem_span (hf i k) _
theorem allowed_mono {S' : Set (Matrix X Y ℂ)} (h : S ⊆ S') :
    allowed m n S ≤ allowed m n S' :=
  fun _ hf => mem_allowed_iff.mpr fun i k =>
    Submodule.span_mono h (mem_allowed_iff.mp hf i k)
theorem HasModel.mono [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {h' p' r' j' : ℝ} (hh : h ≤ h') (hp : p ≤ p') (hr : r ≤ r') (hj : j ≤ j') :
    HasModel h' p' r' j' S d g F := by
  obtain ⟨h1, h2, M, h3, h4, h5, h6⟩ := hf
  exact ⟨h1.mono hh, h2.mono hj, M, h3, h4.mono hh, h5.mono hj, h6.mono hr hp⟩
theorem HasModel.widen [Fintype Y] [DecidableEq Y] (hf : HasModel h p r j S d g F)
    {S' : Set (Matrix X Y ℂ)} (hs : S ⊆ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1, h2, M, allowed_mono hs h3, h4⟩
variable [Fintype X] [Fintype Y] (a : Matrix Y Y' ℂ) (b : Matrix X' X ℂ)
  {S' : Set (Matrix X' Y' ℂ)} {u v c : ℝ}
public def gauge :
    Matrix (X × Fin m) (Y × Fin n) ℂ →ₗ[ℂ] Matrix (X' × Fin m) (Y' × Fin n) ℂ where
  toFun F :=
    (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * F *
      (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem gauge_kron (g : Matrix X Y ℂ) (D : Matrix (Fin m) (Fin n) ℂ) :
    gauge a b (g ⊗ₖ D) = (b * g * a) ⊗ₖ D := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
theorem gauge_allowed (hf : F ∈ allowed m n S) (hs : ∀ g ∈ S, b * g * a ∈ S') :
    gauge a b F ∈ allowed m n S' := by
  suffices allowed m n S ≤ (allowed m n S').comap (gauge a b) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, D, rfl⟩
  change gauge a b _ ∈ allowed m n S'
  rw [gauge_kron]
  exact kron_mem_allowed (hs x hx) D
theorem cut_gauge [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (d : ℂ)
    (F : Matrix (X × Fin m) (Y × Fin n) ℂ) :
    cut d (gauge a b F) = gauge a b (cut d F) := by
  simp only [gauge, LinearMap.coe_mk, AddHom.coe_mk, cut, Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
variable {a b}
theorem small_gauge (hf : MatSmall h F) (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c) :
    MatSmall (h+c) (gauge a b F) :=
  ((hb.kron_one_mul hf).mul_kron_one ha).mono (by linarith only [hc])
variable [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
theorem HasModel.transform (hf : HasModel h p r j S d g F)
    (ha : MatSmall u a) (hb : MatSmall v b)
    (hc : u + v + log (Fintype.card X) + log (Fintype.card Y) ≤ c)
    (hs : ∀ x ∈ S, b * x * a ∈ S') :
    HasModel (h+c) (p+c) r (j+c) S' d (b * g * a) (gauge a b F) := by
  obtain ⟨h1, h2, M, h3, h4, h5, L, hl, he⟩ := hf
  refine ⟨small_gauge h1 ha hb hc, ?_, _, gauge_allowed a b h3 hs,
    small_gauge h4 ha hb hc, ?_, gauge a b L, ?_, ?_⟩
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h2 ha hb hc
  · rw [cut_gauge, ← gauge_kron, ← map_sub]
    exact small_gauge h5 ha hb hc
  · exact (hl.mul_left _).mul_right _
  · rw [← map_sub, ← map_sub]
    exact small_gauge he ha hb hc
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end
section
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
lemma HasModel.widen_span {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {m n : ℕ} {h p r j : ℝ} {S S' : Set (Matrix X Y ℂ)} {d : ℂ} {g : Matrix X Y ℂ}
    {F : Matrix (X × Fin m) (Y × Fin n) ℂ}
    (hf : HasModel h p r j S d g F) (hs : S ⊆ Submodule.span ℂ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1,h2,M,mem_allowed_iff.mpr fun i k =>
    (Submodule.span_le.mpr hs) (mem_allowed_iff.mp h3 i k),h4⟩
end OAI.NumberTheory.Transcendence.Curves.Continuation
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {t : Transition ι}
lemma Light.mono {h : Hol ι} {c c' : ℕ} (hh : Light t c h) (hle : c ≤ c') :
    Light t c' h where
  upper := hh.upper
  constant := hh.constant
  inField := hh.inField
  height N := (hh.height N).trans (by gcongr)
private lemma scale (Q : Prop) {D : ℝ} (hD : 1 ≤ D) {C : ℕ} (hC : 1 ≤ (C : ℝ))
    (t : Transition ι) :
    ∀ᶠ c : ℕ in atTop, ∀ (n a : ℕ) [NeZero n] (_ : 2 ≤ n) (_ : 2 ≤ a)
      (s : Slot ι n) (H : ℝ) (_ : 1 ≤ H) (_ : Q → H ≤ (n : ℝ)^C)
      (_ : s.Controlled t C H),
      ∃ e : ℕ, (Q → e = 0) ∧ ∀ m : ℕ, e ≤ m →
        ∀ b d : ℕ, 2 ≤ b → b ≤ a → 1 ≤ d → (n*a)^c * d ≤ m →
        let r := (D * b)^20
        (Fintype.card s.S : ℝ) ≤ m ∧ H ≤ m ∧ r ≤ m ∧
        8 * (H + Fintype.card s.S + d * (C * r)) ≤ m / r := by
  let f := Fintype.card ι * Fintype.card ι
  let r (x : ℝ) := (D*x)^20
  have h₁ : PowBound (fun x => (24 * x^C) * r x) (fun x => x) := ((PowBound.const 24).mul (PowBound.arg.pow C)).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₂ : PowBound (fun x => (24 * (C * x^f)) * r x) (fun x => x) := ((PowBound.const 24).mul ((PowBound.const (C : ℝ)).mul (PowBound.arg.pow f))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₃ : PowBound (fun x => (24 * (C * r x)) * r x) (fun x => x) := ((PowBound.const 24).mul ((PowBound.const (C : ℝ)).mul (((PowBound.const D).mul PowBound.arg).pow 20))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  filter_upwards [h₁.bound, h₂.bound, h₃.bound] with c hc₁ hc₂ hc₃
  intro n a _ hn ha s H hH hQ hs
  let y : ℝ := ((n*a : ℕ) : ℝ)
  have hnya : n ≤ n*a := Nat.le_mul_of_pos_right _ (by omega)
  have haya : a ≤ n*a := Nat.le_mul_of_pos_left _ (by omega)
  have hny : (n : ℝ) ≤ y := Nat.cast_le.mpr hnya
  have hy : 2 ≤ y := le_trans (by exact_mod_cast hn) hny
  refine ⟨if Q then 0 else ⌈24 * H * r y⌉₊, fun h => if_pos h,
    fun m he b d hb hba hd hm' => ?_⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : y^c * d ≤ m := by unfold y; exact_mod_cast hm'
  have hm₀ : y^c ≤ (m : ℝ) := (le_mul_of_one_le_right (by positivity) hd').trans hm
  have hr : 1 ≤ r b :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast (by omega : 1 ≤ b)))
  have hr' : r b ≤ r y := by unfold r; gcongr; exact Nat.cast_le.mpr (hba.trans haya)
  have hh : 24 * H * r b ≤ m := by
    by_cases h : Q
    · refine le_trans ?_ ((hc₁ y hy).trans hm₀)
      have hu := (hQ h).trans (pow_le_pow_left₀ (by positivity) hny C)
      gcongr
    · rw [if_neg h] at he
      exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans (Nat.ceil_le.mp he)
  have hs' : 24 * Fintype.card s.S * r b ≤ m := by
    have hsheet : (Fintype.card (Sheet ι n) : ℝ) ≤ (n : ℝ)^f := by
      exact_mod_cast card_sheet_le ι n
    have hs'' : (Fintype.card s.S : ℝ) ≤ C * y^f :=
      hs.card.trans (mul_le_mul_of_nonneg_left
        (hsheet.trans (pow_le_pow_left₀ (by positivity) hny _)) (by positivity))
    refine le_trans ?_ ((hc₂ y hy).trans hm₀)
    gcongr
  have hc : (24 * (C * r b)) * r b * d ≤ m := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hc₃ y hy) (by positivity)).trans hm)
    have hry := hr.trans hr'
    gcongr
  have aux {x : ℝ} (hx : 0 ≤ x) : x ≤ 24 * x * r b :=
    (le_mul_of_one_le_left hx (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hr)
  refine ⟨(aux (by positivity)).trans hs', (aux (by positivity)).trans hh,
    (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_mul_of_one_le_of_one_le
      (by norm_num) hH)).trans hh, ?_⟩
  change 8 * (H + Fintype.card s.S + d * (C * r b)) ≤ m / r b
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh, hs', hc]
private lemma rank_budget {n : ℕ} [NeZero n] {s : Slot ι n} {C D H : ℝ}
    (hs : s.Controlled t C H) (hD : 0 < D) (hCD : C ≤ D)
    (J : Type) [Fintype J] (m b : ℕ) :
    Fintype.card (s.S × J) * (m : ℝ) / (D * b) ≤
      Fintype.card (Sheet ι n × J) * (m : ℝ) / b := by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' hD).mpr ?_) (by positivity)
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc D, ← mul_assoc D]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (hs.card.trans (mul_le_mul_of_nonneg_right hCD (by positivity))) (by positivity)
lemma Prepared.available (hc : ContinuationClaim) {Q : Prop}
    (hp : Prepared t Q) : Available t Q := by
  intro k
  obtain ⟨hf, R, hR₀, prep⟩ := hp
  have hR : 1 ≤ R := by linarith only [hR₀]
  obtain ⟨δ, hδ, cont⟩ := hc R (k+1) hR₀ (by simp)
  obtain ⟨l, w, C, h, h', hw, hdelta, hC, hh, hh', prep⟩ := prep δ hδ
  obtain ⟨U, _, hcont⟩ := cont l
  obtain ⟨X₀, kont⟩ := eventually_atTop.1 hcont
  obtain ⟨D, hDC, hDR, hDX⟩ :=
    ((eventually_ge_atTop (C : ℝ)).and
      ((eventually_ge_atTop R).and (eventually_ge_atTop X₀))).exists
  have hD := hR.trans hDR
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨B,hB⟩ := Slot.gate_height t l w C
  obtain ⟨c, hc2, hcl, hcC, hcB, hcU, scl, short⟩ :=
    ((eventually_ge_atTop 2).and <|
     (eventually_ge_atTop (2^l)).and <|
     (eventually_ge_atTop C).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)).and <|
     (scale Q hD hC' t).and
       (eventually_matches_small hf C (4*R) D (by linarith only [hR]))).exists
  refine ⟨c,h,h',hc2,hh.mono hcC,hh'.mono hcC,?_⟩
  intro n a _ hn ha
  obtain ⟨s,H,hH,hQ,hs,scenes⟩ := prep n hn
  obtain ⟨e,he,scl⟩ := scl n a hn ha s H hH hQ hs
  refine ⟨e, he, ?_⟩
  intro m hm he
  refine ⟨{
    l := len m l
    le := by rw [len_eq]; exact Nat.mul_le_mul_right m hcl
    ge := le_len _ _
    F := s.gate m l w
    height := ?_
    invariant := hs.gate_invariant hw _ _
    model := ?_ }⟩
  · obtain ⟨hs',hh',-⟩ := scl m he a 1 ha le_rfl le_rfl (by rwa [mul_one])
    exact smallHeight_iff.mp ((hB n hn s H hs m hs' hh').mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (by positivity))
      (Real.log_natCast_nonneg n)))
  · intro J _ _ p d b σ hd hmd hp hσ hb hba
    obtain ⟨_,_,hmr,hbudget⟩ := scl m he b d hb hba hd hmd
    obtain ⟨P⟩ := scenes σ hσ
    have hDb : D ≤ D * b :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
    obtain ⟨u,v,y,z⟩ := P.growth hp
      (hDR.trans (hDb.trans (le_self_pow₀ (hD.trans hDb) (by norm_num))))
      hC' (by positivity) (by exact_mod_cast hd) hbudget
    have M := kont _ (hDX.trans hDb) m hmr P.geom (P.sound hp).system P.z P.chain
      (P.ins p) (P.out p) u v y z
    refine ⟨_, P.thru_target hp, ?_⟩
    rw [← P.full_gate hp, hdelta, map_sub, P.base, P.base]
    refine (M.mono (mul_le_mul_of_nonneg_right hcU (by positivity)) ?_
      (rank_budget hs (by positivity) hDC J m b) ?_).widen_span ?_
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hD) (by positivity)
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
    · rintro _ ⟨q,hq,rfl⟩
      rw [P.out_transfer_ins hp]
      rcases P.thru_moves p (q.cast P.traces.source.symm P.traces.target.symm)
        with e|⟨g,hg,hm,e⟩
      · rw [e]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨g,⟨hg,short b hb P.moderate hσ (hq.cast ..) hm⟩, e.symm⟩
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.FormalHol
open PowerSeries
variable {K L α : Type*} [Field K] [Field L]
def prim (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n+1 => coeff n f / (n+1)
lemma constantCoeff_prim (f : K⟦X⟧) : constantCoeff (prim f) = 0 := by
  simp [prim]
lemma coeff_succ_prim (f : K⟦X⟧) (n : ℕ) : coeff (n+1) (prim f) = coeff n f / (n+1) :=
  coeff_mk ..
lemma derivative_prim [CharZero K] (f : K⟦X⟧) : PowerSeries.derivative K (prim f) = f := by
  ext n; rw [coeff_derivative, coeff_succ_prim, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]
lemma map_prim (φ : K →+* L) (f : K⟦X⟧) : map φ (prim f) = prim (map φ f) := by
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim, coeff_map]
def word (ω : α → K⟦X⟧) : List α → K⟦X⟧
  | [] => 1
  | a :: l => prim (ω a * word ω l)
def frame (n : ℕ) (ω : α → K⟦X⟧) : TWords K⟦X⟧ α n := Series.of (word ω)
variable (n : ℕ) (ω : α → K⟦X⟧)
lemma map_word (φ : K →+* L) (l) :
    map φ (word ω l) = word (map φ ∘ ω) l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word, map_prim, ih]
lemma map_frame (φ : K →+* L) :
    Series.map (map φ) (frame n ω) = frame n (map φ ∘ ω) := by
  apply Series.ext; intro l hl
  simp [frame, Series.of_apply _ hl, map_word]
lemma frame_apply {l : List α} (h : l.length ≤ n) : frame n ω l = word ω l :=
  Series.of_apply _ h
lemma frame_nil : frame n ω [] = 1 := by
  simp [frame, word]
lemma aug_frame : Series.aug (frame n ω) = 1 := frame_nil n ω
lemma frame_cons (a) {l : List α} (h : l.length < n) :
    frame n ω (a::l) = prim (ω a * frame n ω l) := by
  rw [frame_apply _ _ h, frame_apply _ _ h.le, word]
lemma constantCoeff_frame :
    Series.map constantCoeff (frame n ω) = 1 := by
  apply Series.ext; intro l hl
  rw [Series.map_apply, Series.one_apply, frame_apply _ _ hl]
  cases l <;> simp [word, constantCoeff_prim]
variable {n}
structure Flat (H : TWords K⟦X⟧ α n) : Prop where
  deriv_nil : PowerSeries.derivative K (H []) = 0
  deriv_cons (a) (l : List α) (hl : l.length < n) :
    PowerSeries.derivative K (H (a :: l)) = ω a * H l
lemma flat_frame [CharZero K] : Flat ω (frame n ω) where
  deriv_nil := by simp [frame_nil]
  deriv_cons _ _ hl := by rw [frame_cons _ _ _ hl, derivative_prim]
variable {ω} {H H' : TWords K⟦X⟧ α n}
lemma Flat.mul_right (h : Flat ω H) (v : TWords K α n) :
    Flat ω (H * Series.map C v) where
  deriv_nil := by simp [Derivation.leibniz, h.deriv_nil]
  deriv_cons a l hl := by
    rw [Series.mul_apply H _ (l := a :: l) hl, Series.sum_splits_cons,
      Series.mul_apply H _ hl.le, Finset.mul_sum]
    simp only [Series.map_apply, map_add, map_sum, Derivation.leibniz, h.deriv_nil,
      derivative_C, smul_eq_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have := Series.split_lengths hp
    rw [h.deriv_cons _ _ (by omega), mul_comm, mul_assoc]
variable [CharZero K]
lemma Flat.unique (h : Flat ω H) (h' : Flat ω H')
    (h₀ : Series.map constantCoeff H = Series.map constantCoeff H') :
    H = H' := by
  have hc l : constantCoeff (H l) = constantCoeff (H' l) := by
    simpa using congrArg (fun f => Series.get f l) h₀
  apply Series.ext
  intro l hl
  induction l with
  | nil => exact derivative.ext (h.deriv_nil.trans h'.deriv_nil.symm) (hc _)
  | cons a l ih =>
    change l.length < n at hl
    refine derivative.ext ?_ (hc _)
    rw [h.deriv_cons _ _ hl, h'.deriv_cons _ _ hl, ih hl.le]
lemma Flat.eq_frame (h : Flat ω H)
    (h₀ : Series.map constantCoeff H = 1) : H = frame n ω :=
  h.unique (flat_frame _) (h₀.trans (constantCoeff_frame ..).symm)
lemma Flat.factor (h : Flat ω H) :
    H = frame n ω * Series.map C (Series.map constantCoeff H) := by
  refine h.unique ((flat_frame _).mul_right _) ?_
  rw [map_mul, constantCoeff_frame, one_mul]
  apply Series.ext; intro l hl
  simp
end OAI.NumberTheory.Transcendence.Curves.FormalHol
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)
public def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))
namespace denom
variable {m k n l : ℕ}
theorem pos (m k : ℕ) : 0 < denom m k := prod_pos fun _ _ => lcmUpto_pos _
@[simp] theorem ne_zero (m k : ℕ) : denom m k ≠ 0 := (pos m k).ne'
@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]
theorem succ (m k : ℕ) : denom m (k+1) = denom m k * lcmUpto (m / (k+1)) :=
  prod_range_succ _ _
theorem log_bound (m k : ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k) := by
  rw [denom, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto, Rat.cast_inv, Rat.cast_natCast, mul_assoc, ← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
private theorem layerSum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i = ∑ b ∈ range M, #{i ∈ s | b < f i} := by
  trans ∑ b ∈ range M, ∑ i ∈ s, if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have : {b ∈ range M | b < f i} = range (f i) := by
    ext; simp; specialize h i hi; omega
  simp [sum_boole, this]
theorem factorization (k : ℕ) {M p : ℕ} (h : m ≤ M) (hp : p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M, min k (m / p^(b+1)) := by
  rw [denom, Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'), Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M := M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x : ℕ) : b < Nat.log p x ↔ p^(b+1) ≤ x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have : {i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))) := by
    have hz := hp.pos
    ext i
    simp only [mem_filter, mem_range, hs, lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this, card_range]
theorem dvd_mono (hm : m ≤ n) (hk : k ≤ l) : denom m k ∣ denom n l := by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp, factorization _ le_rfl hp]
  gcongr
theorem mul_dvd_add (m k n l : ℕ) :
    denom m k * denom n l ∣ denom (m+n) (k+l) := by
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (ne_zero _ _) (ne_zero _ _))
    (ne_zero _ _)).mp fun p hp => ?_
  rw [Nat.factorization_mul (ne_zero _ _) (ne_zero _ _), Finsupp.add_apply,
    factorization _ (Nat.le_add_right m n) hp, factorization _ (Nat.le_add_left n m) hp,
    factorization _ le_rfl hp, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have : m / p^(b+1) + n / p^(b+1) ≤ (m + n) / p^(b+1) := Nat.div_add_div_le_add_div
  omega
theorem dvd_self (hm : 0 < m) : m ∣ denom m 1 := by
  rw [one, Nat.lcmUpto]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,le_rfl⟩)
theorem prod_dvd {ι : Type*} {s : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ s, 0 < f i)
    (hm : ∑ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  classical
  refine dvd_trans ?_ (dvd_mono hm hk)
  clear hm hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, add_comm #s]
    exact (mul_dvd_mul (dvd_self h.1) (ih h.2)).trans (mul_dvd_add _ _ _ _)
theorem prod_dvd_of_injOn {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hinj : Set.InjOn f s)
    (h : ∀ i ∈ s, 0 < f i) (hm : ∀ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  have hz := fun i hi => (h i hi).ne'
  refine (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hz) (ne_zero _ _)).mp
    fun p hp => ?_
  rw [Nat.factorization_prod hz, Finsupp.finsetSum_apply, factorization _ le_rfl hp,
    layerSum (fun i hi => (Nat.factorization_lt p (hz i hi)).le.trans (hm i hi))]
  refine sum_le_sum fun b _ => le_min ((card_filter_le _ _).trans hk) ?_
  refine le_trans (b := #(Icc 1 (m/p^(b+1)))) ?_ (by simp)
  refine card_le_card_of_injOn (fun i => f i / p^(b+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    replace hd := (hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h i hi) hd) (pow_pos hp.pos _),
      Nat.div_le_div_right (hm i hi)⟩
  · intro i hi j hj eq
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    apply hinj hi hj
    simpa only [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd),
      Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz j hj)).mpr he)] using
      congrArg (· * p^(b+1)) eq
end denom
end OAI.NumberTheory.Transcendence.Arith
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open PowerSeries Real Emb
variable {K : Type*} [Field K] [CharZero K]
def LinearJetHeight (f : K⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, affineHeight (fun i : Fin (n+1) => coeff i f) ≤ C * (n+1)
namespace LinearJetHeight
variable {f g : K⟦X⟧}
lemma map_iff {L : Type*} [Field L] [CharZero L] (φ : K →+* L) :
    LinearJetHeight (map φ f) ↔ LinearJetHeight f := by
  simp_rw [LinearJetHeight, coeff_map, affineHeight_map φ (fun i : Fin (_+1) => coeff i f)]
variable [Algebra.IsAlgebraic ℚ K]
lemma family {ι : Type*} [Finite ι] {F : ι → K⟦X⟧} (h : ∀ i, LinearJetHeight (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, affineHeight (jetCoeffs n F) ≤ C * (n + 1) := by
  let := Fintype.ofFinite ι
  choose c hc hc' using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => hc _, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun _ _ => hc' _ n)
  exact affineHeight_le_sum_of_cover (fun _ _ => Set.finite_range _)
    (fun i => ⟨i.1, Finset.mem_univ _, i.2, rfl⟩)
lemma add (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f + g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+a+b, by positivity, fun n => ?_⟩
  simp_rw [map_add]
  refine (affineHeight_add_le (Set.finite_range _) (Set.finite_range _)).trans ?_
  linarith [hf n, hg n, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
lemma mul (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f * g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+(a+b), by positivity, fun n => ?_⟩
  have ba := (budget_logsAff (Set.finite_range _)).mono (hf n)
  have bb := (budget_logsAff (Set.finite_range _)).mono (hg n)
  rw [add_mul, add_mul, one_mul]
  refine ((budget_arch (by positivity)).add (ba.add bb)).aff ?_
  intro v i
  rw [coeff_mul]
  apply v.abv_sum_le_of_card
  · refine le_trans ?_ (add_one_le_exp _)
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast (by omega : i.val + 1 ≤ n + 1 + 1)
  intro u hu
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  rw [map_mul, exp_add]
  refine mul_le_mul ?_ ?_ (v.abv.nonneg _) (exp_nonneg _)
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i f)) ⟨u.1,by omega⟩
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i g)) ⟨u.2,by omega⟩
lemma of_finite_range (h : (Set.range (fun i => coeff i f)).Finite) : LinearJetHeight f :=
  ⟨_, affineHeight_nonneg (fun i => coeff i f), fun n =>
    (affineHeight_comp_le h Fin.val).trans (le_mul_of_one_le_right
      (affineHeight_nonneg _) (by simp))⟩
lemma const (x : K) : LinearJetHeight (C x) := by
  refine of_finite_range (((Set.finite_singleton x).insert (0 : K)).subset ?_)
  rintro _ ⟨i,rfl⟩; by_cases h : i = 0 <;> simp [coeff_C,h]
end LinearJetHeight
variable [Algebra.IsAlgebraic ℚ K]
def linearJetAlgebra (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    Subalgebra K K⟦X⟧ where
  carrier := {f | LinearJetHeight f}
  add_mem' := LinearJetHeight.add
  mul_mem' := LinearJetHeight.mul
  algebraMap_mem' x := by rw [PowerSeries.algebraMap_apply]; exact LinearJetHeight.const _
lemma mem_linearJetAlgebra (f : K⟦X⟧) : f ∈ linearJetAlgebra K ↔ LinearJetHeight f := Iff.rfl
lemma affineHeight_reciprocals (n : ℕ) :
    affineHeight (fun i : Fin (n+1) => (i.val : K)⁻¹) ≤ 7 * n := by
  have hd : (denom n 1 : ℝ) ≤ Real.exp (7*n) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (denom.pos ..))]
    simpa only [Nat.cast_one, Real.log_one, add_zero, mul_one] using denom.log_bound n 1
  have hdσ (σ : K →+* ℂ) : ‖σ (denom n 1)‖ ≤ Real.exp (7*n) := by simpa using hd
  refine affineHeight_le_of_denom (Set.finite_range _) (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero n 1)) (isIntegral_natCast _) hdσ ?_ ?_
  · rintro ⟨i,hi⟩
    change IsIntegral ℤ (_ * (i : K)⁻¹)
    rcases Nat.eq_zero_or_pos i with rfl | hl
    · simp; exact isIntegral_zero
    obtain ⟨k,hk⟩ := (denom.dvd_self hl).trans (denom.dvd_mono (show i ≤ n by omega) le_rfl)
    rw [hk, Nat.cast_mul, mul_comm _ (k:K), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'), mul_one]
    exact isIntegral_natCast _
  intro σ i
  rw [map_mul, norm_mul, map_inv₀, map_natCast σ i.val, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hdσ σ)
  rcases Nat.eq_zero_or_pos i.val with h|h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
lemma LinearJetHeight.integrate {f : K⟦X⟧} (hf : LinearJetHeight f) :
    LinearJetHeight (Curves.FormalHol.prim f) := by
  obtain ⟨c, hc, hh⟩ := hf
  refine ⟨c + 7, by positivity, fun n => ?_⟩
  have hc' (i : ℕ) :
      coeff i (Curves.FormalHol.prim f) = coeff i.pred f * (i : K)⁻¹ := by
    cases i with
    | zero => simp [Curves.FormalHol.constantCoeff_prim]
    | succ => simp [Curves.FormalHol.coeff_succ_prim, div_eq_mul_inv]
  simp_rw [hc']
  rw [add_mul]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ?_ ((affineHeight_reciprocals n).trans (by linarith)))
  exact (affineHeight_comp_le (Set.finite_range (fun i : Fin (n+1) => coeff i f))
    (fun i : Fin (n+1) => ⟨i.val.pred, (Nat.pred_le _).trans_lt i.isLt⟩)).trans (hh n)
end OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Transcendence.Curves
open Arith PowerSeries
lemma Series.inverse_mem {R S α : Type*} [CommRing R] [SetLike S R] [SubringClass S R]
    {b : Bound} (B : S) {f : Series R α b} (h : ∀ l, f l ∈ B) (ha : Series.aug f = 1) (l) :
    Ring.inverse f l ∈ B := by
  let φ : B →+* R := SubringClass.subtype B
  let g : Series B α b := Series.of fun l => ⟨_, h l⟩
  have hg : Series.map φ g = f := by apply Series.ext; intro l hl; simp only [Series.map_apply, g, Series.of_apply _ hl]; rfl
  have hu : Series.aug g = 1 := by
    rw [← hg, Series.aug_map] at ha
    ext
    exact ha
  rw [← hg, ← Series.map_ring_inverse _ (Series.isUnit_of_aug_one hu), Series.map_apply]
  exact (Ring.inverse g l).property
namespace FormalHol
variable {K α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {ω : α → K⟦X⟧}
lemma frame_height (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (frame n ω l) := by
  by_cases hl : l.length ≤ n
  · rw [frame_apply n _ hl]
    clear hl
    induction l with
    | nil => rw [word]; exact (linearJetAlgebra K).one_mem
    | cons a l ih =>
      rw [word]
      exact ((h a).mul ih).integrate
  rw [Series.apply_long (frame n ω) hl]
  exact (linearJetAlgebra K).zero_mem
lemma frame_height_inv (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (Ring.inverse (frame n ω) l) :=
  Series.inverse_mem (linearJetAlgebra K) (frame_height h n) (aug_frame ..) l
end FormalHol
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover.Change
variable {k k' : Type} [Field k] [Field k'] {L : Line k} {L' : Line k'}
  {A : Cover L} {B : Cover L'} {σ : k →+* k'} (e : Change σ A B)
@[simp] theorem hasse_map (i : ℕ) (a : A) :
    B.hasse i (e a) = e (A.hasse i a) :=
  A.hasse_naturality B σ e.toRingHom e.map_base e.map_t i a
@[simp] theorem δ_map (a : A) :
    B.δ (e a) = e (A.δ a) := by
  simpa only [hasse_one] using e.hasse_map 1 a
section
variable {R : Type*} [CommRing R] {ι : k →+* R} {ι' : k' →+* R}
theorem taylor_of_pt {q : B.Pt ι'} {p : A.Pt ι} (h : ∀ a, q (e a) = p a) (a : A) :
    B.taylor q (e a) = A.taylor p a := by
  ext
  rw [coeff_taylor, coeff_taylor, hasse_map, h]
end
variable {R : Type} [CommRing R] {ι' : k' →+* R}
@[simp] theorem taylor_map (q : B.Pt ι') (a : A) :
    B.taylor q (e a) = A.taylor (e.pt _ q) a :=
  e.taylor_of_pt (fun _ => rfl) _
theorem taylor_pt_symm (p : A.Pt (ι'.comp σ)) (a : A) :
    B.taylor ((e.pt ι').symm p) (e a) = A.taylor p a := by
  simp
end OAI.NumberTheory.Transcendence.Curves.Cover.Change
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Arith PowerSeries Real
theorem Window.series_le {L : Line qbar} {A : Cover L} {a c : qbar}
    {v : Emb qbar} {l : ℝ} (ha : A.Window a v l) (hc : A.Window c v l)
    {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
    {b : ℝ} (h : ∀ j, v.abv (A.jets a (n+1) (L.d ^ r • x) j) ≤ exp b)
    (p : A.Fiber (.id _) c) {i m : ℕ} (him : i ≤ m) :
    v.abv (coeff i (A.taylor p.val x)) ≤ exp ((2 * n + r + 2 + m) * l + b) := by
  refine (hc.clearing hx p i).trans
    ((mul_le_mul_of_nonneg_left (ha.bound hx (exp_nonneg _) h) (exp_nonneg _)).trans ?_)
  rw [← mul_assoc, ← exp_add, ← add_mul, ← exp_add]
  exact exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right (by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith) ha.nonneg) _)
variable [WindowKit]
private theorem jetHeight_id {L : Line qbar} (A : Cover L) (p : A.Pt (.id qbar)) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  obtain ⟨r,hx⟩ := exists_d_pow_smul_reg x
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hx
  let a := A.z p
  let J := A.jets a (n+1) (L.d ^ r • x)
  let g := A.deg.factorial
  have ha : L.d.eval a ≠ 0 := (A.eval_isUnit p).ne_zero
  obtain ⟨C,hC,h⟩ := WindowKit.bound L a ha
  obtain ⟨l,b,_,h⟩ := h g
  specialize h (A := A) (.inr rfl)
  have hC' : 0 ≤ C * log (g + 2) :=
    mul_nonneg (by linarith) (log_nonneg (by linarith))
  have hJ := affineHeight_nonneg J
  refine ⟨(2 * n + r + 2) * (C * log (g + 2)) + affineHeight J,
    add_nonneg (mul_nonneg (by positivity) hC') hJ, fun m => ?_⟩
  have b1 := b.mul (by positivity : 0 ≤ 2 * (n : ℝ) + r + 2 + m)
  have b2 := Emb.budget_logsAff (Set.finite_range J)
  apply le_trans ((b1.add b2).aff fun v i => (h v).series_le (h v) hn
    (v.abv_le_exp_logsAff (Set.finite_range J)) ⟨p,rfl⟩ (Nat.le_of_lt_succ i.isLt))
  rw [add_mul _ (affineHeight J), mul_right_comm _ (C * _) ((m : ℝ) + 1)]
  gcongr
  · rw [mul_add, mul_one, add_comm]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · exact le_mul_of_one_le_right hJ (by simp)
theorem taylor_height {k : Type} [Field k] {L : Line k} (A : Cover L)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {ι : k →+* K} (p : A.Pt ι) (x : A) :
    LinearJetHeight (A.taylor p x) := by
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] qbar).toRingHom
  let e := A.change (σ.comp ι)
  rw [← LinearJetHeight.map_iff σ, ← taylor_map,
    ← e.taylor_pt_symm (ι' := .id _) (p.map σ)]
  exact jetHeight_id _ _ _
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace DiskEstimates
open Polynomial Filter
open scoped Topology
section
variable (K : Type*) [NontriviallyNormedField K] [IsAlgClosed K]
theorem lt_norm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a : K, x < ‖a‖ ∧ ‖a‖ < y := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    exact NormedField.exists_norm_lt K hxy
  have hy := hx.trans hxy
  obtain ⟨b,hb⟩ := NormedField.exists_one_lt_norm K
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖b‖ ((one_lt_div hx).mpr hxy)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hb.le) hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos hx n) hb
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (b^(m+1)) (Nat.pos_of_ne_zero hn0)
  refine ⟨a, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn0).mp ?_,
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hy.le hn0).mp ?_⟩
  · rwa [← norm_pow, ha, norm_zpow]
  · rw [← norm_pow, ha, norm_zpow, zpow_add_one₀ (by linarith)]
    calc
      _ ≤ x ^ n * ‖b‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ < y ^ n := by rwa [← lt_div_iff₀' (pow_pos hx n), ← div_pow]
theorem frequently_norm {r : ℝ} (hr : 0 < r) :
    ∃ᶠ x in 𝓝 r, 0 < x ∧ x < r ∧ ∃ a : K, ‖a‖ = x := by
  refine Frequently.filter_mono ((nhdsLT_basis r).frequently_iff.mpr fun y hy => ?_)
    nhdsWithin_le_nhds
  obtain ⟨a,h,h'⟩ := lt_norm_lt K (le_max_left ..) (max_lt hr hy)
  obtain ⟨h,h''⟩ := max_lt_iff.mp h
  exact ⟨_,⟨h'',h'⟩,h,h',a,rfl⟩
end
theorem fourier_coeff {K : Type*} [Field K] (p : K[X])
    {n : ℕ} (hn : p.natDegree < n) {z : K} (hz : IsPrimitiveRoot z n)
    {i : ℕ} (hi : i < n) (a : K) :
    p.coeff i * a^i * n =
      ∑ j ∈ Finset.range n, p.eval (a * z^j) / (z^i)^j := by
  have hz0 := hz.ne_zero (by omega)
  simp_rw [eval_eq_sum_range' hn, Finset.sum_div, mul_pow, ← mul_assoc, mul_div_assoc]
  rw [Finset.sum_comm]
  have term (j k : ℕ) :
      (z ^ j) ^ k / (z ^ i) ^ j = (z ^ k / z ^ i)^j := by rw [div_pow, pow_right_comm z]
  simp_rw [term, ← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp [div_self (pow_ne_zero i hz0)]
  · intro k hk h
    have hne : z ^ k / z ^ i ≠ 1 :=
      fun hc ↦ h (hz.pow_inj (Finset.mem_range.mp hk) hi
        ((div_eq_one_iff_eq (pow_ne_zero i hz0)).mp hc))
    rw [geom_sum_eq hne, div_pow, pow_right_comm z k, pow_right_comm z i, hz.pow_eq_one]
    simp
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim
public def Averaging (K : Type*) [NormedField K] : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, m < n ∧ 0 < ‖(n : K)‖ ∧
    ∀ (M : ℝ) (f : ℕ → K), (∀ j, ‖f j‖ ≤ M) →
      ‖∑ j ∈ Finset.range n, f j‖ ≤ M * ‖(n : K)‖
theorem complex_averaging : Averaging ℂ := by
  intro m
  refine ⟨m+1, m.lt_succ_self, by rw [Complex.norm_natCast]; positivity, ?_⟩
  intro M f h
  rw [Complex.norm_natCast, mul_comm M]
  simpa using norm_sum_le_of_le (Finset.range (m+1)) (fun j _ => h j)
theorem ultra_averaging (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Averaging K := by
  intro m
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, m < n ∧ 1 ≤ ‖(n : K)‖ := by
    have h := IsUltrametricDist.norm_add_le_max ((m+1+1 : ℕ) : K) (-((m+1 : ℕ) : K))
    rw [norm_neg, ← sub_eq_add_neg] at h
    rw [Nat.cast_succ, add_sub_cancel_left, norm_one, ← Nat.cast_succ, le_max_iff] at h
    rcases h with h|h <;> exact ⟨_, by omega, h⟩
  refine ⟨n,hn,zero_lt_one.trans_le hn', fun M f h => ?_⟩
  have hM := (norm_nonneg _).trans (h 0)
  exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
    (fun j _ => h j)).trans (le_mul_of_one_le_right hM hn')
theorem norm_coeff_mul_norm_pow_le {K : Type*} [NormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) (a : K) {M : ℝ}
    (h : ∀ t : K, ‖t‖ = ‖a‖ → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * ‖a‖^i ≤ M := by
  obtain ⟨n, hn, hn0, hav⟩ := hK (max i p.natDegree)
  have : NeZero (n : K) := ⟨norm_pos_iff.mp hn0⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hz1 : ‖z‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (show n ≠ 0 by omega), ← norm_pow,
        hz.pow_eq_one, norm_one]
  rw [← mul_le_mul_iff_left₀ hn0, ← norm_pow, ← norm_mul, ← norm_mul,
      fourier_coeff p (by omega) hz (by omega)]
  refine hav _ _ fun j => ?_
  rw [norm_div, norm_pow, norm_pow, hz1, one_pow, one_pow, div_one]
  exact h _ (by rw [norm_mul, norm_pow, hz1, one_pow, mul_one])
theorem norm_coeff_mul_pow_le {K : Type*} [NontriviallyNormedField K] [IsAlgClosed K]
    (hK : Averaging K) (p : K[X]) {r M : ℝ} (hr : 0 < r)
    (h : ∀ t : K, ‖t‖ < r → ‖p.eval t‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ * r^i ≤ M := by
  refine le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (tendsto_id.pow i)) tendsto_const_nhds ?_
  apply (frequently_norm K hr).mono
  rintro _ ⟨-,h',a,rfl⟩
  exact norm_coeff_mul_norm_pow_le hK p a (fun t ht => h t (ht ▸ h')) i
theorem norm_eval_le_of_exclusions {K : Type*} [NontriviallyNormedField K]
    {U : Set K} (hU : IsOpen U) (p : K[X]) {M : ℝ} {S : Set K} (hS : S.Finite)
    (h : ∀ t ∈ U, t ∉ S → ‖p.eval t‖ ≤ M)
    {t : K} (ht : t ∈ U) : ‖p.eval t‖ ≤ M := by
  apply le_of_tendsto (p.continuous.norm.continuousWithinAt (s := {t}ᶜ))
  have : ∀ᶠ s in 𝓝[≠] t, s ∉ S := nhdsNE_le_cofinite _ (show Sᶜ ∈ cofinite by simpa)
  filter_upwards [this, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with s hs hs' using h s hs' hs
section
variable {K : Type*} [NormedField K] [CharZero K] {I : Type*} [Fintype I]
theorem ne_one_of_power_sums_tendsto {x : I → K}
    (h : Tendsto (fun n : ℕ => ∑ i, x i ^ n) atTop (𝓝 0)) (i : I) :
    x i ≠ 1 := by
  classical
  have recstep (s : Finset I) : Tendsto
      (fun n : ℕ => ∑ j, x j ^ n * ∏ k ∈ s, (x j - x k)) atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert k s hk ih =>
      have h1 := ih.comp (tendsto_add_atTop_nat 1)
      have h2 := h1.sub (ih.mul_const (x k))
      rw [zero_mul, sub_zero] at h2
      apply h2.congr
      intro n
      rw [Function.comp_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_insert hk, pow_succ]
      ring
  intro hi
  let s := Finset.univ.filter fun j => x j ≠ 1
  let t := Finset.univ.filter fun j => x j = 1
  let c := ∏ k ∈ s, (1 - x k)
  have ht : 0 < t.card := Finset.card_pos.mpr ⟨i, by simp [t,hi]⟩
  have hc : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr
      (Ne.symm (Finset.mem_filter.mp hk).2)
  have hc' : t.card • c ≠ 0 := by
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast ht.ne') hc
  apply hc'
  refine tendsto_nhds_unique tendsto_const_nhds ((recstep s).congr fun n => ?_)
  rw [← Finset.sum_filter_of_ne (p := fun j => x j = 1)]
  · exact Finset.sum_eq_card_nsmul fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
  · intro j hj hne
    by_contra he
    exact right_ne_zero_of_mul hne <| Finset.prod_eq_zero
      (show j ∈ s from Finset.mem_filter.mpr ⟨hj,he⟩) (sub_self _)
theorem le_of_norm_power_sums_affine {x : I → K} {M a b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ (a*n+b)*M^n) (i : I) :
    ‖x i‖ ≤ M := by
  by_contra! hx
  have hxi : 0 < ‖x i‖ := hM.trans_lt hx
  apply ne_one_of_power_sums_tendsto (x := fun j => x j / x i) _ i
  · exact div_self (norm_pos_iff.mp hxi)
  have h0 : 0 ≤ M / ‖x i‖ := by positivity
  have h1 := (div_lt_one hxi).mpr hx
  have ht : Tendsto (fun n : ℕ => (a*n+b)*(M / ‖x i‖)^n) atTop (𝓝 0) := by
    simpa only [add_mul, mul_assoc, pow_one, mul_zero, add_zero] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 h1).const_mul a).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul b)
  refine squeeze_zero_norm (fun n => ?_) ht
  simp_rw [div_pow]
  rw [← Finset.sum_div, norm_div, norm_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)
theorem le_of_norm_power_sums {x : I → K} {M b : ℝ} (hM : 0 ≤ M)
    (h : ∀ n : ℕ, ‖∑ i, x i ^ n‖ ≤ b*M^n) (i : I) :
    ‖x i‖ ≤ M :=
  le_of_norm_power_sums_affine (a := 0) (b := b) hM (by simpa) i
end
section
variable {K : Type*} [NormedField K]
theorem norm_eval_le {p : K[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    {r M : ℝ} (hr : 0 < r) (h : ∀ i, ‖p.coeff i‖ * r ^ i ≤ M)
    (t : K) {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) :
    ‖p.eval t‖ ≤ (n+1 : ℝ) * (M * s^n) := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖p.coeff 0‖ * r ^ 0).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have hs0 : 0 ≤ s := by linarith
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖p.coeff i * t ^ i‖ ≤ M * s^n := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖p.coeff i‖ * (r*s)^i := by gcongr
      _ ≤ M * s^n := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul (h _) (pow_le_pow_right₀ hs (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi))) (by positivity) hM
  simpa using norm_sum_le_of_le _ hbound
theorem norm_le_of_power_sum_polynomials [CharZero K] {I : Type*} [Fintype I]
    {x : I → K} {t : K} (p : ℕ → K[X])
    {n : ℕ} (hn : ∀ m, (p m).natDegree ≤ n*m)
    (hp : ∀ m, (p m).eval t = ∑ i, x i ^ m)
    {r M C : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : ∀ m i, ‖(p m).coeff i‖ * r ^ i ≤ C * M^m)
    {s : ℝ} (hs : 1 ≤ s) (ht : ‖t‖ ≤ r * s) (i : I) :
    ‖x i‖ ≤ M * s^n := by
  have hs0 : 0 ≤ s := by linarith
  refine le_of_norm_power_sums_affine (a := n*C) (b := C)
    (by positivity) (fun m => ?_) i
  rw [← hp m]
  refine (norm_eval_le (hn m) hr (h m) t hs ht).trans (le_of_eq ?_)
  rw [mul_pow M, pow_mul, Nat.cast_mul]
  ring
theorem norm_eval_ge {p : K[X]} (hp : p.Splits)
    {t : K} {r : ℝ} (hr : 0 ≤ r) (ht : ∀ a ∈ p.roots, r ≤ dist t a) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree ≤ ‖p.eval t‖ := by
  rw [hp.eval_eq_prod_roots, norm_mul, hp.natDegree_eq_card_roots]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul,
        ← dist_eq_norm]
    exact mul_le_mul (ht _ (Multiset.mem_cons_self ..))
      (ih (fun _ ha => ht _ (Multiset.mem_cons_of_mem ha))) (by positivity) dist_nonneg
theorem norm_eval_eq [IsUltrametricDist K] {p : K[X]} (hp : p.Splits)
    {c : K} {r : ℝ} (h : ∀ t, ‖t - c‖ < r → p.eval t ≠ 0)
    {t : K} (ht : ‖t - c‖ < r) :
    ‖p.eval t‖ = ‖p.eval c‖ := by
  have hr (a) (ha : a ∈ p.roots) : r ≤ ‖c - a‖ := by
    rw [norm_sub_rev]
    exact le_of_not_gt fun hc => h a hc (mem_roots'.mp ha).2
  rw [hp.eval_eq_prod_roots, hp.eval_eq_prod_roots, norm_mul, norm_mul]
  congr 1
  generalize p.roots = m at *
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    have ha := ht.trans_le (hr a (Multiset.mem_cons_self ..))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        norm_mul, norm_mul, ih (fun _ hb => hr _ (Multiset.mem_cons_of_mem hb)),
        IsUltrametricDist.norm_sub_eq_max_of_norm_sub_ne_norm_sub t c a ha.ne,
        max_eq_right ha.le]
end
end DiskEstimates
namespace Line
open DiskEstimates Polynomial
variable {k : Type} [Field k] (L : Line k) (ι : k →+* ℂ)
theorem inv_norm_eval_d_le {R : ℝ} (hR : 0 < R) (t : ℂ)
    (h : ∀ a ∈ L.poles ι, 1/R ≤ dist t a) :
    ‖L.d.eval₂ ι t‖⁻¹ ≤ ‖ι L.d.leadingCoeff‖⁻¹ * R^L.d.natDegree := by
  have hb := norm_eval_ge (IsAlgClosed.splits (L.d.map ι))
    (show 0 ≤ 1/R by positivity) (fun a ha => h a (Multiset.mem_toFinset.mpr ha))
  rw [eval_map, leadingCoeff_map, natDegree_map] at hb
  have hl : 0 < ‖ι L.d.leadingCoeff‖ :=
    norm_pos_iff.mpr (ι.injective.ne (leadingCoeff_ne_zero.mpr L.ne) |>.trans_eq (map_zero _))
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le (by positivity) hb
theorem exists_growth_bound (x : L.R) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : Sol ι L.R,
      ‖p L.t‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (p L.t) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨m,f,hf⟩ := IsLocalization.Away.surj L.d x
  let g := f.map ι
  obtain ⟨M,hM⟩ := (g.finite_range_coeff.image norm).bddAbove
  have hc (i) : ‖g.coeff i‖ ≤ M := hM ⟨_,⟨i,rfl⟩,rfl⟩
  have hM0 := (norm_nonneg _).trans (hc 0)
  refine ⟨(g.natDegree+1 : ℝ)*M * (‖ι L.d.leadingCoeff‖⁻¹)^m,
    g.natDegree + L.d.natDegree * m, by positivity, fun R hR p hp h => ?_⟩
  have hx := congrArg p hf
  rw [_root_.map_mul, _root_.map_pow, L.sol_poly, L.sol_poly, ← eval_map (p := f)] at hx
  have hd := (L.eval_isUnit p).ne_zero
  calc
    ‖p x‖ = ‖g.eval (p L.t)‖ * (‖L.d.eval₂ ι (p L.t)‖⁻¹) ^ m := by
      rw [show g = f.map ι from rfl, ← hx, norm_mul, norm_pow, inv_pow,
          mul_inv_cancel_right₀ (pow_ne_zero m (norm_ne_zero_iff.mpr hd))]
    _ ≤ ((g.natDegree+1 : ℝ)*(M*R^g.natDegree)) *
        (‖ι L.d.leadingCoeff‖⁻¹ * R ^ L.d.natDegree) ^ m := by
      have hr0 : 0 < R := by linarith
      exact mul_le_mul
        (norm_eval_le le_rfl zero_lt_one (by simpa) (p L.t) hR (by simpa))
        (pow_le_pow_left₀ (by positivity) (L.inv_norm_eval_d_le ι hr0 _ h) _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring
end Line
open Polynomial
theorem DiskEstimates.norm_le_of_monic_root {K : Type*} [NormedField K]
    {p : K[X]} (hp : p.Monic) {z : K} (hz : p.IsRoot z)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ M) :
    ‖z‖ ≤ M + 1 := by
  let m : NNReal := ⟨M,hM⟩
  exact NNReal.coe_le_coe.mpr ((hz.norm_lt_cauchyBound hp.ne_zero).le.trans
    (show p.cauchyBound ≤ m + 1 by
      rw [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
      exact add_le_add (Finset.sup_le fun _ hi => h _ (Finset.mem_range.mp hi)) le_rfl))
namespace Cover
variable {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
theorem exists_growth_bound (x : A) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R → ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ C * R^n := by
  obtain ⟨f,hf,hx⟩ := Algebra.IsIntegral.isIntegral (R := L.R) x
  choose c n hc h using L.exists_growth_bound ι
  obtain ⟨C,hC⟩ := (f.finite_range_coeff.image c).bddAbove
  obtain ⟨N,hN⟩ := (f.finite_range_coeff.image n).bddAbove
  have hC0 : 0 ≤ C := (hc _).trans (hC ⟨_,⟨0,rfl⟩,rfl⟩)
  refine ⟨C+1,N, by positivity, fun R hR p hp hd => ?_⟩
  let g := p.toRingHom.comp (algebraMap L.R A)
  have hz : (f.map g).IsRoot (p.toRingHom x) := by
    rw [IsRoot, eval_map, ← hom_eval₂, hx, map_zero]
  rw [add_mul,one_mul]
  have hr0 : 0 ≤ R := by linarith
  refine (DiskEstimates.norm_le_of_monic_root (M := C*R^N) (hf.map g)
    hz (by positivity) ?_).trans (add_le_add le_rfl (one_le_pow₀ hR))
  intro i _
  rw [coeff_map]
  exact (h _ R hR (A.res p) hp hd).trans (mul_le_mul (hC ⟨_,⟨i,rfl⟩,rfl⟩)
    (pow_le_pow_right₀ hR (hN ⟨_,⟨i,rfl⟩,rfl⟩)) (by positivity) hC0)
open Filter
theorem exists_growth (x : A) :
    ∃ n : ℕ, ∀ᶠ (R : ℝ) in atTop, ∀ p : A.Pt ι,
      ‖A.z p‖ ≤ R → (∀ a ∈ L.poles ι, 1/R ≤ dist (A.z p) a) → ‖p x‖ ≤ R^n := by
  obtain ⟨C,n,hC,h⟩ := A.exists_growth_bound ι x
  refine ⟨n+1, ?_⟩
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 1] with R hr hR p hp hd
  rw [pow_succ']
  exact (h R hR p hp hd).trans (mul_le_mul_of_nonneg_right hr (pow_nonneg (hC.trans hr) n))
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Matrix KaehlerDifferential Filter Set
open scoped Topology
variable {k : Type} [Field k] {α : Type*}
section
variable {A : Type} [CommRing A] [Algebra k A] {ι : k →+* ℂ}
  {x y z x' y' : Sol ι A}
theorem regularHolonomy_cast (w : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y)
    (hx : x' = x) (hy : y' = y) :
    regularHolonomy w b (γ.cast hx hy) = regularHolonomy w b γ := by
  subst x' y'; simp
variable [IsAnalyticCurve (Sol ι A)] [Finite α] [DecidableEq α]
  (w : α → Ω[A⁄k]) (n : ℕ)
def holMat (γ : πpath x y) : GL (Word α n) ℂ :=
  ((holonomy_isUnit (.fin n) (oneForm ι ∘ w) γ).map Series.leftMatrix).unit
theorem holMat_val (γ : πpath x y) :
    (holMat w n γ).val = Series.leftMatrix (regularHolonomy w (.fin n) γ) := rfl
@[simp] theorem holMat_cast (γ : πpath x y) (hx : x' = x) (hy : y' = y) :
    holMat w n (γ.cast hx hy) = holMat w n γ := by
  subst x' y'; simp
@[simp] theorem holMat_refl (x : Sol ι A) : holMat w n (.refl x) = 1 :=
  Units.ext (by rw [holMat_val, Units.val_one, regularHolonomy, holonomy_refl, map_one])
theorem holMat_trans (γ : πpath x y) (δ : πpath y z) :
    holMat w n (γ.trans δ) = holMat w n δ * holMat w n γ :=
  Units.ext (by simp [holMat_val, regularHolonomy, holonomy_trans])
@[simp] theorem holMat_symm (γ : πpath x y) :
    holMat w n γ.symm = (holMat w n γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simp [← holMat_trans])
end
namespace Series
variable {R : Type*} [CommRing R] {n : ℕ} [Finite α] [DecidableEq α]
  (F : TWords R α n)
theorem leftMatrix_eq_of_append {v w : Word α n} {l : List α} (h : l ++ w.val = v.val) :
    leftMatrix F v w = F l := by
  rw [leftMatrix_apply, mul_apply _ _ v.2]
  rw [Finset.sum_eq_single_of_mem (l, w.val) (by simpa)]
  · rw [W_apply, if_pos ⟨rfl, w.2⟩, mul_one]
  · rintro ⟨u, j⟩ hj hne
    rw [W_apply, if_neg, mul_zero]
    rintro ⟨rfl, _⟩
    exact hne (Prod.ext (List.append_cancel_right ((mem_splits.mp hj).trans h.symm)) rfl)
theorem leftMatrix_eq_of_non_suffix {v w : Word α n}
    (h : ¬ w.val <:+ v.val) : leftMatrix F v w = 0 := by
  rw [leftMatrix_apply, mul_apply _ _ v.2]
  refine Finset.sum_eq_zero ?_
  rintro ⟨u, j⟩ hj
  rw [W_apply, if_neg, mul_zero]
  rintro ⟨rfl, _⟩
  exact h ⟨u, mem_splits.mp hj⟩
end Series
namespace Cover
variable {L : Line k} (A : Cover L) {ι : k →+* ℂ}
instance instIsAnalyticCurve : IsAnalyticCurve (A.Pt ι) :=
  ⟨fun x => ⟨A.chart ι x, A.mem_chart_source ι x⟩⟩
open Analytic
lemma oneForm_eval {p : ℂ → A.Pt ι} {t : ℂ} (hp : HolAt p t) (w : Ω[A⁄k]) :
    (oneForm ι w).eval p t = p t (A.ω.symm w) * deriv (A.z ∘ p) t := by
  obtain ⟨a, rfl⟩ := A.ω.surjective w
  rw [LinearEquiv.symm_apply_apply, A.ω_apply, oneForm_eval_smul, oneForm_eval_D _ hp]
  rfl
variable (w : α → Ω[A⁄k]) (n : ℕ) (x : U (L.poles ι)) (a : A.Fiber ι x)
def directHol (t : ℂ) : TWords ℂ α n :=
  regularHolonomy w (.fin n) (A.lift (direct x (toU _ t)) a)
theorem directHol_nil (t) : A.directHol w n x a t [] = 1 :=
  holonomy_nil ..
theorem directHol_self : A.directHol w n x a x = 1 := by
  rw [directHol, toU_coe, direct_refl, A.lift_refl, regularHolonomy_cast, regularHolonomy]
  exact holonomy_refl ..
theorem directHol_deriv {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι))
    (i : α) {l : List α} (hl : l.length < n) :
    HasDerivAt (fun u => A.directHol w n x a u (i::l))
      (A.directSection x a t (A.ω.symm (w i)) * A.directHol w n x a t l) t := by
  have hp := A.holAt_directSection a h
  have hq : BranchAt (A.directSection x a) (fun u => A.lift (direct x (toU _ u)) a) t :=
    A.branch_directSection a h
  have hh := (holonomy_deriv_cons (b := .fin n) (oneForm ι ∘ w) _ i l hl).branch hp hq
  have hd : deriv (A.z ∘ A.directSection x a) t = 1 := by
    refine ((hasDerivAt_id t).congr_of_eventuallyEq ?_).deriv
    exact ((isOpen_U _).eventually_mem (h (right_mem_segment ..))).mono
      fun _ hu => A.z_directSection a hu
  rw [Function.comp_apply, A.oneForm_eval hp, hd, mul_one] at hh
  exact hh
theorem analytic_directHol {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι))
    (l : List α) : AnalyticAt ℂ (fun u => A.directHol w n x a u l) t := by
  by_cases hl : (Bound.fin n).Allows l.length
  · cases l with
    | nil => simp_rw [directHol_nil]; exact analyticAt_const
    | cons i l =>
      refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
      filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
      exact (A.directHol_deriv w n x a ht i hl).differentiableAt
  · simp_rw [Series.apply_long _ hl]
    exact analyticAt_const
open PowerSeries FormalHol
variable {K K' : Type*} [Field K] [Field K'] {σ : k →+* K}
def holSeries (p : A.Pt σ) : TWords K⟦X⟧ α n :=
  FormalHol.frame n (fun i => A.taylor p (A.ω.symm (w i)))
theorem map_holSeries (p : A.Pt σ) (τ : K →+* K') :
    Series.map (PowerSeries.map τ) (A.holSeries w n p) = A.holSeries w n (p.map τ) := by
  unfold holSeries
  rw [map_frame]
  congr 1; ext1 i
  exact (A.taylor_map ..).symm
theorem taylor_directHol (l : List α) :
    taylorSeries x (fun u => A.directHol w n x a u l) = A.holSeries w n a.val l := by
  let F (l) := taylorSeries x (fun u => A.directHol w n x a u l)
  let H : TWords ℂ⟦X⟧ α n := Series.of F
  have he (l) : H l = F l := by
    by_cases h : (Bound.fin n).Allows l.length
    · exact Series.of_apply _ h
    · simp [Series.apply_long _ h, F]
  change F l = _
  suffices H = A.holSeries w n a.val by rw [←this, he]
  apply Flat.eq_frame
  · have h : segment ℝ (x : ℂ) x ⊆ U (L.poles ι) := by simp
    constructor
    · rw [he]; simp [F, directHol_nil]
    intro i l hl
    rw [he, he]
    dsimp only [F]
    have ht := (A.taylorSeries_eq_taylor ((isOpen_U _).eventually_mem x.property |>.mono
      fun _ hz => A.z_directSection a hz) (A.analytic_directSection a h) (A.ω.symm (w i)))
    simp only [directSection_coe, direct_refl, monodromy_refl, Equiv.refl_apply] at ht
    rw [←ht, ← taylorSeries_deriv, ← taylorSeries_fun_mul
      (A.analytic_directSection a h _) (A.analytic_directHol w n x a h _)]
    apply taylorSeries_congr
    filter_upwards [eventually_segment_subset (isOpen_U _) h] with t ht
    exact (A.directHol_deriv w n x a ht i hl).deriv
  · apply Series.ext; intro l _
    simp [he, F, directHol_self]
theorem isUnit_holSeries (p : A.Pt σ) : IsUnit (A.holSeries w n p) :=
  Series.isUnit_iff.mpr (by rw [holSeries, aug_frame]; exact isUnit_one)
section
variable [Finite α] [DecidableEq α]
def forward (t : ℂ) : GL (Word α n) ℂ :=
  holMat w n (A.lift (direct x (toU _ t)) a)
theorem forward_coe (y : U (L.poles ι)) :
    A.forward w n x a y = holMat w n (A.lift (direct x y) a) := by
  rw [forward, toU_coe]
theorem forward_val (t) :
    (A.forward w n x a t).val = Series.leftMatrix (A.directHol w n x a t) := rfl
theorem forward_self : A.forward w n x a x = 1 := by
  rw [forward_coe, direct_refl, lift_refl, holMat_cast, holMat_refl]
theorem analytic_forward {t : ℂ} (h : segment ℝ (x : ℂ) t ⊆ U (L.poles ι)) (i j) :
    AnalyticAt ℂ (fun u => (A.forward w n x a u).val i j) t := by
  simp_rw [forward_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    simp_rw [Series.leftMatrix_eq_of_append _ he]
    exact A.analytic_directHol w n x a h _
  · simp_rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact analyticAt_const
def holMatSeries (p : A.Pt σ) : GL (Word α n) K⟦X⟧ :=
  ((A.isUnit_holSeries w n p).map Series.leftMatrix).unit
theorem holMatSeries_val (p : A.Pt σ) :
    (A.holMatSeries w n p).val = Series.leftMatrix (A.holSeries w n p) := rfl
theorem map_holMatSeries (p : A.Pt σ) (τ : K →+* K') :
    GeneralLinearGroup.map (PowerSeries.map τ) (A.holMatSeries w n p) =
      A.holMatSeries w n (p.map τ) := by
  apply Units.ext
  change (A.holMatSeries w n p).val.map (PowerSeries.map τ) = _
  rw [holMatSeries_val, Series.map_leftMatrix, map_holSeries, holMatSeries_val]
theorem constant_holMatSeries (p : A.Pt σ) :
    GeneralLinearGroup.map (constantCoeff (R := K)) (A.holMatSeries w n p) = 1 := by
  apply Units.ext
  change (A.holMatSeries w n p).val.map constantCoeff = 1
  rw [holMatSeries_val, Series.map_leftMatrix, holSeries, constantCoeff_frame, map_one]
theorem taylor_forward (i j) :
    taylorSeries x (fun u => (A.forward w n x a u).val i j) =
      (A.holMatSeries w n a.val).val i j := by
  simp_rw [forward_val, holMatSeries_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    simp_rw [Series.leftMatrix_eq_of_append _ he, taylor_directHol]
  · simp [Series.leftMatrix_eq_of_non_suffix _ he]
theorem holMatSeries_inv_val (p : A.Pt σ) :
    ((A.holMatSeries w n p)⁻¹).val =
      Series.leftMatrix (Ring.inverse (A.holSeries w n p)) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [holMatSeries_val, ← map_mul, Ring.mul_inverse_cancel _ (isUnit_holSeries ..), map_one]
open Arith
variable [WindowKit] [CharZero K] [Algebra.IsAlgebraic ℚ K]
theorem holMatSeries_height (p : A.Pt σ) (i j) :
    LinearJetHeight ((A.holMatSeries w n p).val i j) := by
  rw [holMatSeries_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem
theorem holMatSeries_inv_height (p : A.Pt σ) (i j) :
    LinearJetHeight (((A.holMatSeries w n p)⁻¹).val i j) := by
  rw [holMatSeries_inv_val, holSeries]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    exact frame_height_inv (fun _ => A.taylor_height ..) ..
  · rw [Series.leftMatrix_eq_of_non_suffix _ he]
    exact (linearJetAlgebra K).zero_mem
end
open Kernel
theorem exists_core_growth (ι : k →+* ℂ) (v : A) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ p : A.Pt ι, InCore (2*R) (A.proj ι p) → ‖p v‖ ≤ R^N := by
  obtain ⟨C, n, hC, h⟩ := A.exists_growth_bound ι v
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨m+2*n, fun R hR p hp => (h (2*R) (by linarith) p hp.norm_le
    (fun _ => hp.le_dist)).trans ?_⟩
  rw [pow_add, pow_mul]
  gcongr
  · exact hm.le.trans (pow_le_pow_left₀ (by norm_num) hR m)
  · nlinarith
theorem directHol_growth (ι : k →+* ℂ) (l : List α) (hl : l.length ≤ n) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ a : A.Fiber ι x, ∀ t ∈ segment ℝ (x : ℂ) y,
        ‖A.directHol w n x a t l‖ ≤ R^N := by
  induction l with
  | nil =>
    exact ⟨0, fun _ _ _ _ _ _ _ _ => by simp [directHol_nil]⟩
  | cons i l ih =>
    obtain ⟨m, hm⟩ := A.exists_core_growth ι (A.ω.symm (w i))
    obtain ⟨k, hk⟩ := ih (le_of_lt hl)
    refine ⟨m+k+3, fun R hR x y e a t ht => ?_⟩
    have hR0 : 0 ≤ R := by linarith
    have c := convex_segment (𝕜 := ℝ) (x : ℂ) y
    have hx := left_mem_segment ℝ (x : ℂ) y
    have core (s : ℂ) (hs : s ∈ segment ℝ (x : ℂ) y) :
        InCore (2*R) (A.proj ι (A.directSection x a s)) := by
      apply e.segment_core
      change A.z _ ∈ _
      rwa [A.z_directSection a (e.segment_subset hs)]
    have ht' : ‖t‖ ≤ 2*R := by
      simpa only [show (A.proj ι (A.directSection x a t) : ℂ) = t from
        A.z_directSection a (e.segment_subset ht)] using (core t ht).norm_le
    have ht'' : ‖t - x.val‖ ≤ R^3 :=
      (norm_sub_le ..).trans (by
        have : 2^2 ≤ R^2 := by gcongr
        nlinarith [e.source.norm_le])
    rw [pow_add, pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht'' (by positivity))
    rw [← sub_zero (A.directHol w n x a t (i::l)),
      ← show A.directHol w n x a x (i::l) = 0 by simp [directHol_self]]
    refine c.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => A.directHol w n x a s (i::l))
      (fun s hs => (A.directHol_deriv w n x a
        ((c.segment_subset hx hs).trans e.segment_subset) i hl).hasDerivWithinAt) ?_ hx ht
    intro s hs
    rw [norm_mul]
    exact mul_le_mul (hm R hR _ (core s hs)) (hk R hR x y e a s hs)
      (norm_nonneg _) (by positivity)
theorem holMat_growth [Finite α] [DecidableEq α] (ι : k →+* ℂ) :
    ∃ N : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x y : U (L.poles ι), Edge R x y →
      ∀ (a : A.Fiber ι x) i j,
        ‖(holMat w n (A.lift (direct x y) a)).val i j‖ ≤ R^N := by
  choose N h using fun l : Word α n => A.directHol_growth w n ι l.val l.2
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, fun R hR x y e a i j => ?_⟩
  rw [← forward_coe, forward_val]
  by_cases he : j.val <:+ i.val
  · obtain ⟨l, he⟩ := he
    rw [Series.leftMatrix_eq_of_append _ he]
    have hl : l.length ≤ n := le_trans (by rw [←he, List.length_append]; omega)
      (show i.val.length ≤ n from i.2)
    exact (h ⟨l, hl⟩ R hR x y e a y (right_mem_segment ..)).trans
      (pow_le_pow_right₀ (by linarith) (hM (mem_range_self _)))
  · rw [Series.leftMatrix_eq_of_non_suffix _ he, norm_zero]
    positivity
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Curves Matrix Arith Groups
lemma Groups.glEntries_inv {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (g : GL ι R) (v) :
    glEntries g⁻¹ v = glEntries g (!v.1, v.2) := by
  rcases v with ⟨_ | _, _⟩ <;> rfl
namespace Arc
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma Light.inv {t : Transition ι} {c : ℕ} {h : Hol ι}
    (hh : Light t c h) : Light t c h⁻¹ where
  upper := hh.upper.left_inverse (Units.inv_mul h)
  constant := by rw [map_inv, hh.constant, inv_one]
  inField v j := by rw [glEntries_inv]; exact hh.inField ..
  height N := by
    refine le_trans (affineHeight_mono (Set.finite_range _) ?_) (hh.height N)
    rintro _ ⟨⟨v,i⟩, rfl⟩
    simp only [glEntries_inv]
    exact ⟨(_, i), rfl⟩
lemma taylorSeries_glEntries {x : ℂ} {g : ℂ → GL ι ℂ}
    {G : GL ι (PowerSeries ℂ)}
    (ha : ∀ i j, AnalyticAt ℂ (fun z => (g z).val i j) x)
    (ht : ∀ i j, taylorSeries x (fun z => (g z).val i j) = G.val i j)
    (v) : taylorSeries x (fun z => glEntries (g z) v) = glEntries G v := by
  rcases v with ⟨_ | _, i, j⟩
  · exact ht i j
  let M := Matrix.of fun i j => taylorSeries x (fun z => ((g z)⁻¹).val i j)
  change M i j = _
  suffices G.val * M = 1 by
    rw [← Units.inv_eq_of_mul_eq_one_right this]
    rfl
  have hb := analyticAt_GL_inv g ha
  ext a b : 1
  simp only [mul_apply, ← ht, M, of_apply]
  simp_rw [← taylorSeries_fun_mul (ha _ _) (hb _ _)]
  rw [← taylorSeries_fun_sum (fun _ _ => (ha _ _).fun_mul (hb _ _))]
  simp only [← mul_apply, Units.mul_inv, taylorSeries_const]
  simp [one_apply, apply_ite PowerSeries.C]
end
variable {k α V : Type} [Field k] [Finite α] [DecidableEq α] {L : Line k}
variable {A : Cover L} {n : ℕ}
open Curves.Series
omit [Finite α] [DecidableEq α] in
lemma revLen_lt {u v : Word α n} : revLen u < revLen v ↔ v.val.length < u.val.length := by
  have := u.length_le
  have := v.length_le
  unfold revLen
  omega
lemma tri_leftMatrix {R : Type} [CommRing R] (f : TWords R α n) (h : aug f = 1) :
    (leftMatrix f).BlockUnitriangular revLen :=
  (blockUnitriangular_leftMatrix f h).mono (fun _ _ hv => revLen_lt.mpr hv)
namespace Family
variable (F : Family A α V)
lemma p_tri [Curves.Perfect] [CurveTopo] (n) (v) (z) : (F.p n v z).val.BlockTriangular revLen := by
  intro i j h
  exact (F.b v).compGL_triangular F.basis n _ _ i j (revLen_lt.mp h)
variable {v : V} {x y : A.Pt (F.ι v)} (q : πpath x y)
lemma transport_tri (n) : (F.transport n v q).val.BlockUnitriangular revLen := by
  rw [transport, PathBasis.transportGL_same]
  exact tri_leftMatrix _ (by simp)
lemma holMat_tri (n) : (holMat F.ω n q).val.BlockUnitriangular revLen := by
  rw [holMat_val]
  exact tri_leftMatrix _ (by simp [regularHolonomy])
@[simp] lemma transport_symm (n) : F.transport n v q.symm = (F.transport n v q)⁻¹ :=
  PathBasis.transportGL_symm ..
namespace Route
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}
lemma dR_transport [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _)) :
    t.dR τ (F.transport n _ q) = holMat F.ω n q := by
  rw [Transition.dR, (R.dst h).period, (R.src h).period, transport, PathBasis.map_transportGL,
    mul_inv_eq_iff_eq_mul]
  apply Units.ext
  exact (F.b _).compGL_transport _ F.basis n _ q
variable (z : Sol (RingHom.id k) A)
def hol : Hol (Word α n) := A.holMatSeries F.ω n (z.extend R.ρ)
lemma map_hol {B : Type} [Field B] (g : qbar →+* B) {j : k →+* B}
    (hj : ∀ e, g (R.ρ e) = j e) :
    GeneralLinearGroup.map (PowerSeries.map g) (R.hol z) =
      A.holMatSeries F.ω n (z.extend j) := by
  obtain rfl : g.comp R.ρ = j := RingHom.ext hj
  exact A.map_holMatSeries ..
lemma hol_inField (v) (l : ℕ) :
    qbar.val (PowerSeries.coeff l (glEntries (R.hol z) v)) ∈ t.K := by
  have : R.hol z =
      GeneralLinearGroup.map (PowerSeries.map R.ρ) (A.holMatSeries F.ω n z) :=
    (A.map_holMatSeries ..).symm
  rw [this, glEntries_map, Function.comp_apply, PowerSeries.coeff_map]
  exact R.ρ_mem _
lemma eventually_light [Cover.WindowKit] :
    ∀ᶠ c : ℕ in Filter.atTop, Light t c (R.hol z) := by
  obtain ⟨C,hC,h⟩ := LinearJetHeight.family (F := glEntries (R.hol z)) (by
    rintro ⟨_ | _, i, j⟩
    · exact A.holMatSeries_height ..
    · exact A.holMatSeries_inv_height ..)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop C)]
    with c (hc : C ≤ (c : ℝ))
  refine ⟨?_, A.constant_holMatSeries .., R.hol_inField z, ?_⟩
  · rw [R.grade, hol, A.holMatSeries_val]
    exact tri_leftMatrix _ (by rw [Cover.holSeries, FormalHol.aug_frame])
  · rintro (_ | N)
    · refine le_trans (congrArg affineHeight (Subsingleton.elim _ 0)).le ?_
      simp
    · push_cast
      exact (h N).trans (mul_le_mul_of_nonneg_right hc (by positivity))
end Route
def mark (v : V) (z : Sol (RingHom.id k) A) : U (L.poles (F.ι v)) :=
  A.proj (F.ι v) (z.extend _)
def pin (v : V) (z : Sol (RingHom.id k) A) : A.Fiber (F.ι v) (F.mark v z) :=
  ⟨z.extend _, rfl⟩
variable {F} {t : Transition (Word α n)} (R : F.Route t) {τ : GQ}
lemma Route.taylor_forward (h : t.valid τ) (z : Sol (RingHom.id k) A) (u) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries (A.forward F.ω n _ (F.pin (R.low τ) z) w) u) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) u) := by
  have hm := R.map_hol z (emb τ) (R.commute_low h)
  rw [taylorSeries_glEntries (A.analytic_forward _ _ _ _ (by simp)) (A.taylor_forward _ _ _ _)]
  rw [pin, ← hm, glEntries_map]
  rfl
end Family
end Arc
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc.Family
open Curves Matrix Cover
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
section
variable (F : Family A α V) (s : A.FrameSheet F.a α n m)
def label (v : V) (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    s.E.Fiber (F.ι v) (F.mark v z) :=
  (s.label (F.b v) _).symm (F.pin v z, u)
@[simp] lemma pullFiber_label (v z u) :
    pullFiber s.proj (F.label s v z u) = F.pin v z :=
  s.pullFiber_label_symm ..
@[simp] lemma tag_label (v z u) :
    s.tag (F.b v) (F.label s v z u).val = u :=
  s.tag_label_symm ..
lemma pull_label (v z u) :
    pull s.proj (F.label s v z u).val = z.extend (F.ι v) :=
  congrArg Subtype.val (F.pullFiber_label ..)
end
namespace Route
variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}
abbrev Spot (z : Sol (RingHom.id k) A) :=
  s.E.Fiber R.ρ (R.ρ (A.z z))
def view (h : t.valid τ) (z : Sol (RingHom.id k) A) :
    R.Spot s z ≃ s.E.Fiber (F.ι (R.low τ)) (F.mark (R.low τ) z) :=
  s.E.mapFiberOf (emb τ) (RingHom.ext (R.commute_low h)) (R.commute_low h _)
lemma view_apply (h : t.valid τ) (z q b) :
    (R.view s h z q).val b = emb τ (q.val b) :=
  s.E.mapFiberOf_apply ..
def tag (z : Sol (RingHom.id k) A) (u : Sheet (Word α n) m) :
    R.Spot s z :=
  (s.E.mapFiberOf qbar.val.toRingHom (RingHom.ext R.commute_high) (R.commute_high _)).symm
    (F.label s R.high z u)
lemma tag_high (z u b) :
    ((R.tag s z u).val b : ℂ) = (F.label s R.high z u).val b :=
  s.E.mapFiberOf_symm_apply qbar.val.toRingHom
    (RingHom.ext R.commute_high) (R.commute_high (A.z z)) (F.label s R.high z u) b
lemma pull_tag (z u) : pull s.proj (R.tag s z u).val = z.extend R.ρ := by
  apply Sol.ext; intro a; apply Subtype.ext
  rw [pull_apply, tag_high, ← pull_apply, pull_label]
  exact (R.commute_high _).symm
lemma view_tag (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e)
    (u : Sheet (Word α n) m) :
    R.view s h z (R.tag s z u) =
      F.label s (R.low τ) z (e.orient τ m * u) := by
  have hc : Sol.Conj (liftGQ τ) (F.label s R.high z u).val
      (R.view s h z (R.tag s z u)).val := by
    intro b
    rw [← R.tag_high, ← coe_galRes, galRes_liftGQ, R.view_apply, emb_apply]
  have hp : pull s.proj (R.view s h z (R.tag s z u)).val = z.extend _ := by
    apply Sol.ext; intro a
    rw [pull_apply, view_apply, ← pull_apply, pull_tag]
    exact R.commute_low h _
  apply Subtype.ext
  apply (s.bijective (F.b (R.low τ))).injective
  dsimp only
  rw [s.tag_conj (F.b R.high) _ hc, hp, pull_label, pull_label, tag_label, tag_label, he.orient]
  rfl
lemma tag_low (h : t.valid τ) {z e} (he : F.Reads R.high (R.low τ) τ z e) (u b) :
    emb τ ((R.tag s z u).val b) =
      (F.label s (R.low τ) z (e.orient τ m * u)).val b := by
  rw [← R.view_tag s h he, view_apply]
variable (g : GK t.K)
lemma ρ_fixed (a) : (g : GQ) (R.ρ a) = R.ρ a :=
  g.property ⟨_, R.ρ_mem a⟩
def spotsPerm (z) : Equiv.Perm (R.Spot s z) :=
  s.E.mapFiberOf (g : GQ).toAlgHom.toRingHom (RingHom.ext (R.ρ_fixed g)) (R.ρ_fixed g _)
lemma spotsPerm_apply (z q b) : (R.spotsPerm s g z q).val b = (g : GQ) (q.val b) :=
  s.E.mapFiberOf_apply ..
lemma tag_gk {z e} (he : F.Reads R.high (R.low g) g z e) (u b) :
    (g : GQ) ((R.tag s z u).val b) = (R.tag s z (e.orient g m * u)).val b := by
  apply Subtype.val_injective
  rw [tag_high]
  rw [← R.low_gk g]
  exact R.tag_low s (R.valid g) he u b
end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Matrix MatrixApprox Kernel Filter Arith
open Real (log exp)
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
namespace Transfer
variable (T : A.Transfer)
section
variable {ι : k →+* ℂ} {S : Type} [Fintype S]
def chart {w : U (L.poles ι)} (e : S ≃ A.Fiber ι w) (x : U (L.poles ι)) :
    Coord S (A.Fiber ι x) ℂ where
  mat := Matrix.of fun s p => T.K true p.val (e s).val
  inv := Matrix.of fun p s => T.K false p.val (e s).val
  mat_inv := by
    intro d
    ext i j
    rw [one_apply, mul_apply]
    simpa using T.sum_sheet true (L.eval_isUnit_coe ι x).ne_zero (e i) (e j)
  inv_mat := by
    intro d
    ext i j
    rw [one_apply, mul_apply, ← Equiv.sum_comp e.symm]
    by_cases h : i = j <;> simpa [h] using T.sum_slot false (L.eval_isUnit_coe ι w).ne_zero i j
lemma analytic_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    AnalyticAt ℂ (fun z => T.K b (A.directSection x p z) q) (x : ℂ) :=
  T.analyticAt_K (A.analytic_directSection p (by simp)) b q
lemma taylor_K_direct (b) (x : U (L.poles ι)) (p : A.Fiber ι x) (q : A.Pt ι) :
    taylorSeries x (fun z => T.K b (A.directSection x p z) q) = T.series b p.val q := by
  rw [T.taylorSeries_K _ (A.analytic_directSection p (by simp))]
  · rw [directSection_coe, direct_refl, monodromy_refl]; rfl
  · filter_upwards [(isOpen_U _).eventually_mem x.property] with z hz
    exact A.z_directSection p hz
end
structure Bound (ρ : k →+* qbar) (a : k) (Z : Finset qbar) (n : ℕ) (C H : ℝ) : Prop where
  height (m : ℕ) : affineHeight (T.coeffs ρ a Z m) ≤ H + C * m * log n
  core {ι : k →+* ℂ} {x : U (L.poles ι)} (b)
    (p : A.Fiber ι x) (q : A.Fiber ι (ι a)) {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    ‖T.K b p.val q.val‖ ≤ exp (H + C * r)
lemma Bound.chart_small {ρ a Z n C H} {T : A.Transfer} (h : T.Bound ρ a Z n C H)
    {ι : k →+* ℂ} {S : Type} [Fintype S] {w : U (L.poles ι)} (hw : (w : ℂ) = ι a)
    (e : S ≃ A.Fiber ι w) {x : U (L.poles ι)} {r : ℝ}
    (hr : 0 ≤ r) (hx : InCore (exp r) x) :
    (T.chart e x).Small (H + C * r) :=
  let q (s) : A.Fiber ι (ι a) := ⟨(e s).val, (e s).property.trans hw⟩
  ⟨fun s p => h.core true p (q s) hr hx, fun p s => h.core false p (q s) hr hx⟩
end Transfer
lemma HasTransfer.eventually_bound [NumberField k] {Q : Prop} (h : HasTransfer Q)
    (L : Line k) (ρ : k →+* qbar) (a : k) (ha : L.d.eval a ≠ 0)
    (Z : Finset qbar) (d : ℕ) :
    ∀ᶠ C : ℕ in atTop, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {A B : Cover L}, A.SplitBy B → B.Regular → A.deg + B.deg + 2 ≤ n^d →
        ∃ (T : A.Transfer) (H : ℝ), 1 ≤ H ∧ (Q → H ≤ (n : ℝ)^C) ∧ T.Bound ρ a Z n C H := by
  obtain ⟨c, _, h'⟩ := h L ρ a ha Z
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (d * c)]
    with C hc hd n hn A B hs hr hg
  obtain ⟨H,hH,hQ,T,ht⟩ := h' hs hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg' : (A.deg : ℝ) + B.deg + 2 ≤ (n : ℝ)^d := by exact_mod_cast hg
  refine ⟨T, H, hH, fun q => (hQ q).trans ?_, ⟨fun m => (ht.height m).trans ?_, ?_⟩⟩
  · refine le_trans ?_ (pow_le_pow_right₀ hn' hd)
    rw [pow_mul]; gcongr
  · apply add_le_add le_rfl
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hg')
      (by positivity)) ?_
    rw [Real.log_pow, ← mul_assoc, mul_comm _ (d:ℝ), ← mul_assoc]
    have := Real.log_nonneg hn'
    gcongr
    exact_mod_cast hd
  · intro ι x b p q r hr hx
    refine (ht.arch _ _ _ q hr ?_ ?_).trans ?_
    · rw [p.property]; exact hx.norm_le
    · intro z hz
      rw [p.property, ← dist_eq_norm, Real.exp_neg, ← one_div]
      exact hx.le_dist hz
    · gcongr
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc.Family
open Curves Matrix Cover
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]
open Filter MatrixApprox Kernel Continuation Groups
open Real (exp)
def EdgeBound (F : Family A α V) (n : ℕ) (v : V) (C : ℝ) : Prop :=
  ∀ {x y : U (L.poles (F.ι v))} {r} (u : A.Fiber (F.ι v) x),
    1 ≤ r → Edge (exp r) x y →
      MatSmall (C * r) (holMat F.ω n (A.lift (direct x y) u)).val
lemma eventually_edgeBound (F : Family A α V) (n) (v) :
    ∀ᶠ C : ℕ in atTop, F.EdgeBound n v C := by
  obtain ⟨c,hc⟩ := A.holMat_growth F.ω n (F.ι v)
  filter_upwards [eventually_ge_atTop c] with C hC x y r u hr e i j
  have h : 2 ≤ exp r := by linarith [Real.add_one_le_exp r]
  rw [Real.exp_nat_mul]
  exact (hc _ h _ _ e u i j).trans (pow_le_pow_right₀ (by linarith) hC)
namespace Route
variable {F : Family A α V} {t : Transition (Word α n)}
variable (R : F.Route t) (s : A.FrameSheet F.a α n m) {τ : GQ}
def centers : Finset qbar := {R.ρ (A.z R.x), R.ρ (A.z R.y)}
lemma source_ne : L.d.eval (A.z R.x) ≠ 0 := (A.eval_isUnit R.x).ne_zero
variable (T : s.E.Transfer) {C H : ℝ}
abbrev Tame (C H : ℝ) :=
  T.Bound R.ρ (A.z R.x) R.centers m C H
def slot : Slot (Word α n) m where
  S := R.Spot s R.x
  write := Matrix.of fun i u => T.series true (R.tag s R.x u).val i.val
  read := Matrix.of fun u i => T.series false (R.tag s R.y u).val i.val
lemma slot_card : Fintype.card (R.slot s T).S = A.deg * Fintype.card (Sheet (Word α n) m) := by
  have hs := s.E.card_fiber
    (show L.d.eval₂ R.ρ (R.ρ (A.z R.x)) ≠ 0 from
      (A.eval_isUnit (R.x.extend R.ρ)).ne_zero)
  rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card] at hs
  exact hs
lemma slot_controlled (hc : (A.deg : ℝ) ≤ C) (ht : R.Tame s T C H) :
    (R.slot s T).Controlled t C H where
  card := by rw [slot_card, Nat.cast_mul]; gcongr
  height_write l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro i u j hj
    exact T.coeff_mem _ _ _ _ true (R.tag s R.x u).val
      (by rw [(R.tag s R.x u).property]; simp [centers]) i _ hj.le
  height_read l := by
    refine (jetMat_height (Set.finite_range _) ?_).mono (ht.height l)
    intro u i j hj
    exact T.coeff_mem _ _ _ _ false (R.tag s R.y u).val
      (by rw [(R.tag s R.y u).property]; simp [centers]) i _ hj.le
  invariant g :=
    ⟨R.spotsPerm s g _, fun i u => T.map_series_of _ _ _ _ _ _
      (R.tag_gk s g (R.src (R.valid g)) u)
      (fun b => (R.spotsPerm_apply s g _ i b).symm),
      fun u i => T.map_series_of _ _ _ _ _ _
        (R.tag_gk s g (R.dst (R.valid g)) u)
        (fun b => (R.spotsPerm_apply s g _ i b).symm)⟩
variable (h : t.valid τ)
def terrain (h : t.valid τ) :
    Terrain (Word α n) (R.slot s T).S (L.poles (F.ι (R.low τ))) where
  F x := s.E.Fiber (F.ι (R.low τ)) x
  chart := T.chart (R.view s h R.x)
  act p := s.E.monodromy p
  tr p u := holMat F.ω n (A.lift p (pullFiber s.proj u))
lemma moderate (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C) :
    (R.terrain s T h).Moderate t.grade C H where
  refl := s.E.monodromy_refl
  trans p q := Equiv.ext (s.E.monodromy_trans p q)
  refl_tr x u := by
    simp only [terrain, lift_refl, holMat_cast, holMat_refl]
  trans_tr p q u := by
    change holMat F.ω n (A.lift _ (pullFiber s.proj u)) =
      holMat F.ω n (A.lift q (pullFiber s.proj (s.E.monodromy p u))) * holMat F.ω n (A.lift p _)
    erw [lift_trans, holMat_cast, holMat_trans, ← monodromy_pull]
  upper p u := by rw [R.grade]; exact F.holMat_tri _ _
  analytic_write x u i := T.analytic_K_direct true x u (R.view s h _ i).val
  analytic_read x u i := T.analytic_K_direct false x u (R.view s h _ i).val
  analytic x u := A.analytic_forward F.ω n x (pullFiber s.proj u) (by simp)
  chart_small hr hx := ht.chart_small rfl (R.view s h _) (zero_le_one.trans hr) hx
  tr_small u := he (pullFiber s.proj u)
omit [NeZero m] in
lemma transportGL_cast {v : V} {x y x' y' : A.Pt (F.ι v)}
    (p : πpath x y) (hx : x' = x) (hy : y' = y) (a) :
    (F.b v).transportGL (ZMod m) n (F.b v) a (p.cast hx hy) =
    (F.b v).transportGL (ZMod m) n (F.b v) a p := by
  subst x' y'; simp
def entrance (τ : GQ) (z : Sol (RingHom.id k) A) (e : Endpoint (Word α n))
    (u : Sheet (Word α n) m) :=
  F.label s (R.low τ) z (e.orient τ m * u)
variable (p : πpath (F.mark (R.low τ) R.x) (F.mark (R.low τ) R.y))
section
variable [Curves.Perfect] [CurveTopo]
lemma matches_projection
    (q : πpath (R.x.extend (F.ι (R.low τ))) (R.y.extend _))
    (hq : q.map (A.projC _) = p) :
    (R.terrain s T h).Match (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p
      (F.transport n _ q) := by
  have hs : q.map (A.projC _) = p.cast rfl rfl := by simpa using hq
  have hl := A.lift_unique p (F.pin _ _) (F.pin _ _) q hs
  have hm := A.monodromy_eq p (F.pin _ _) (F.pin _ _) q hs
  constructor
  · intro u
    change holMat F.ω n (A.lift p (pullFiber s.proj (F.label s _ R.x _))) = _
    erw [pullFiber_label, hl, holMat_cast]
    exact (R.dR_transport h q).symm
  · intro u' u
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) ↔ _
    rw [← (s.label (F.b (R.low τ)) _).injective.eq_iff,
      FrameSheet.label_apply, FrameSheet.label_apply,
      ← monodromy_pull, FrameSheet.tag_monodromy_same, pullFiber_label, pullFiber_label,
      tag_label, tag_label, hl, Prod.mk.injEq, and_iff_right hm.symm]
    erw [transportGL_cast (F := F) (n := n) (m := m) q _ _ _]
    rw [Transition.step, transport, PathBasis.map_transportGL, mul_assoc, mul_assoc,
      eq_inv_mul_iff_mul_eq]
lemma matches_or :
     (∀ u' u, R.entrance s τ R.y t.dst u' ≠
        (R.terrain s T h).act p (R.entrance s τ R.x t.src u)) ∨
      ∃ g ∈ t.moves τ, (R.terrain s T h).Match
        (R.entrance s τ R.x t.src) (R.entrance s τ R.y t.dst) t τ p g := by
  by_cases he : A.monodromy p (F.pin _ R.x) = F.pin _ R.y
  · let q := (A.lift p (F.pin _ R.x)).cast rfl (congrArg Subtype.val he.symm)
    right
    refine ⟨_, R.moves h q, R.matches_projection s T h p q ?_⟩
    change q.map _ = _
    dsimp only [q]
    rw [Path.Homotopic.Quotient.map_cast, proj_lift, Path.Homotopic.Quotient.cast_cast]
    change p.cast rfl rfl = p
    simp
  · left
    intro u' u e
    change F.label s _ R.y _ = s.E.monodromy p (F.label s _ R.x _) at e
    have := congrArg (pullFiber s.proj) e.symm
    rw [← monodromy_pull, pullFiber_label, pullFiber_label] at this
    exact he this
end
lemma taylor_local (z e u v) :
    taylorSeries (F.mark (R.low τ) z)
      (fun w => glEntries ((R.terrain s T h).localMat _ (R.entrance s τ z e u) w) v) =
      PowerSeries.map (emb τ) (glEntries (R.hol z) v) := by
  change taylorSeries _
    (fun w => glEntries (A.forward F.ω n _ (pullFiber s.proj (F.label s _ z _)) w) v) = _
  rw [pullFiber_label]
  exact R.taylor_forward h z v
lemma taylor_write (i u) :
    taylorSeries (F.mark (R.low τ) R.x)
      ((R.terrain s T h).localWrite _ (R.entrance s τ R.x t.src u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).write i u) :=
  (T.taylor_K_direct true _ _ _).trans (T.map_series_of (emb τ) true _ _ _ _
    (R.tag_low s h (R.src h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
lemma taylor_read (u i) :
    taylorSeries (F.mark (R.low τ) R.y)
      ((R.terrain s T h).localRead _ (R.entrance s τ R.y t.dst u) i) =
      PowerSeries.map (emb τ) ((R.slot s T).read u i) :=
  (T.taylor_K_direct false _ _ _).trans (T.map_series_of (emb τ) false _ _ _ _
    (R.tag_low s h (R.dst h) u) (fun b => (R.view_apply s h _ i b).symm)).symm
def linePath (v) : πpath (F.mark v R.x) (F.mark v R.y) :=
  (R.γ v).map (A.projC _)
def scene [Curves.Perfect] [CurveTopo] (h : t.valid τ)
    (ht : R.Tame s T C H) (he : F.EdgeBound n (R.low τ) C)
    {B δ : ℝ} (hg : Geometry (L.poles (F.ι (R.low τ))) B)
    {l : ℕ} {w : ℕ → qbar} {z : ℕ → U (L.poles (F.ι (R.low τ)))}
    (hw : ∀ i, emb τ (w i) = z i) (hc : Chain B δ l z)
    (hz : Traces (R.linePath (R.low τ)) l z) :
    (R.slot s T).Scene t (R.hol R.x) (R.hol R.y)⁻¹ τ B δ l w C H where
  A := _
  geom := hg
  T := R.terrain s T h
  moderate := R.moderate s T h ht he
  x := _
  y := _
  a := R.entrance s τ R.x t.src
  b := R.entrance s τ R.y t.dst
  z := z
  chain := hc
  base := hw
  path := _
  traces := hz
  target e := by
    have hg' : t.target = F.transport n (R.low τ) (R.γ _) := by rw [R.target, e, low_one]
    rw [hg']
    exact R.matches_projection s T h _ _ rfl
  moves p := R.matches_or s T h p
  write := R.taylor_write s T h
  read := R.taylor_read s T h
  hol := R.taylor_local s T h R.x t.src
  hol' u v := by
    simp only [glEntries_inv]
    exact R.taylor_local s T h R.y t.dst u _
end Route
end OAI.NumberTheory.Transcendence.Arc.Family
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence.Arc.Family.Route
open Curves Cover Continuation Kernel Filter
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n : ℕ}
variable {F : Family A α V} {t : Transition (Word α n)} (R : F.Route t) {Q : Prop}
include R in
private lemma split_bound :
    ∃ d : ℕ, ∀ m : ℕ, [NeZero m] → 2 ≤ m → ∀ s : A.FrameSheet F.a α n m,
      ∃ B : Cover L, s.E.SplitBy B ∧ B.Regular ∧ s.E.deg + B.deg + 2 ≤ m^d := by
  let l := Fintype.card (Word α n)
  let e := Nat.card (Word α n) ^ 2 * A.deg
  have h : PowBound (fun x => (A.deg : ℝ) * x^(l*l) +
    A.deg.factorial * x^e + 2) (fun x => x) := (((PowBound.const (A.deg : ℝ)).mul (PowBound.arg.pow (l * l))).add ((PowBound.const (A.deg.factorial : ℝ)).mul (PowBound.arg.pow e))).add (PowBound.const 2)
  obtain ⟨d, hd⟩ := h.bound.exists
  refine ⟨d, fun m _ hm s => ?_⟩
  obtain ⟨B, hr, hs, hB⟩ := s.split
  have hE : s.E.deg ≤ A.deg * m ^ (l*l) := by
    rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (card_sheet_le _ _)
  refine ⟨B, hs, hr, le_trans (Nat.add_le_add_right (Nat.add_le_add hE hB) _) ?_⟩
  exact_mod_cast hd m (by exact_mod_cast hm)
variable [NumberField k] [Finite V] [FrameSheets] [Curves.Perfect] [CurveTopo] [WindowKit]
include R
theorem prepared (hT : HasTransfer Q) : Prepared t Q := by
  have ha (z v) : F.σ v (F.f (A.z z)) = (F.mark v z : ℂ) := F.restrict ..
  obtain ⟨B, hB, hg, trace⟩ := ((eventually_ge_atTop (100 : ℝ)).and <|
    (eventually_all.mpr (fun v => eventually_geometry (L.poles (F.ι v)))).and <|
    eventually_tracing_pi F.dense (ha R.x) (ha R.y) R.linePath).exists
  obtain ⟨d,hd⟩ := R.split_bound
  obtain ⟨C,hC,hA,hx,hy,he,hT'⟩ := ((eventually_ge_atTop 1).and <|
    (eventually_ge_atTop A.deg).and <|
    (R.eventually_light R.x).and <|
    (R.eventually_light R.y).and <|
    (eventually_all.mpr (F.eventually_edgeBound n)).and <|
    hT.eventually_bound L R.ρ (A.z R.x) R.source_ne R.centers d).exists
  refine ⟨R.finite_periods, B, hB, fun δ hδ => ?_⟩
  obtain ⟨l,w,w₀,w₁,hw⟩ := (trace δ hδ).exists
  refine ⟨l, fun i => R.r (w i), C, _, _, fun i => R.mem _, ?_, hC, hx, hy.inv, ?_⟩
  · simp only [w₀, w₁, R.delta]
  intro m _ hm
  obtain ⟨s⟩ := FrameSheets.nonempty (F.b R.high) F.a n m
  obtain ⟨_, hs, hr, hb⟩ := hd m hm s
  obtain ⟨T,H,hH,hQ,ht⟩ := hT' (by omega : 1 ≤ m) hs hr hb
  refine ⟨_, H, hH, hQ, R.slot_controlled s T (Nat.cast_le.mpr hA) ht, fun τ h => ?_⟩
  obtain ⟨z,heq,hc,hz⟩ := hw (R.low τ)
  exact ⟨R.scene s T h ht (he _) (hg _)
    (fun i => (R.commute h _).trans (heq i)) hc hz⟩
theorem available (hT : HasTransfer Q) (hc : ContinuationClaim) : Available t Q :=
  Prepared.available hc (R.prepared hT)
end OAI.NumberTheory.Transcendence.Arc.Family.Route
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arc
open Curves Matrix Curves.Series
variable (α : Type) [Finite α] [DecidableEq α]
def nilVec (n : ℕ) : Word α n → ℤ :=
  (1 : TWords ℤ α n).coeff
omit [Finite α] [DecidableEq α] in
lemma nilVec_cast (n : ℕ) (R : Type) [CommRing R] :
    (fun i => (nilVec α n i : R)) = (1 : TWords R α n).coeff := by
  ext i
  simp [nilVec]
namespace Family
variable {α} {k V : Type} [Field k] {L : Line k} {A : Cover L}
variable (F : Family A α V) (n : ℕ) (v : V)
lemma span (x y : A.Pt (F.ι v)) :
    Submodule.span ℤ (Set.range fun q : πpath x y =>
      (F.transport n v q).val *ᵥ nilVec α n) = ⊤ := by
  simp only [transport, PathBasis.transportGL_same, nilVec, leftMatrix_mulVec, mul_one]
  exact (F.b v).span_betti_coeff ..
lemma o_fixed [ProGalois] (v' : V) (τ : GQ)
    (h : ∀ r, liftGQ τ (F.ι v r) = F.ι v' r) (m : ℕ) [NeZero m] :
    (F.o n v v' τ F.a m).val *ᵥ (fun i => (nilVec α n i : ZMod m)) =
      fun i => (nilVec α n i : ZMod m) := by
  rw [nilVec_cast, o]
  simpa using (F.b v).mod_galMatrix_proBetti n (F.b v') m (.refl (F.a.conj_extend h))
lemma p_fixed [Curves.Perfect] [CurveTopo] :
    (F.p n v F.a).val *ᵥ (fun i => (nilVec α n i : ℂ)) =
      fun i => (nilVec α n i : ℂ) := by
  rw [nilVec_cast, p]
  let : IsAnalyticCurve (A.Pt (F.ι v)) := analyticCurve
  simpa [regularHolonomy] using (F.b v).compGL_betti F.basis n (.refl (F.a.extend (F.ι v)))
end Family
end OAI.NumberTheory.Transcendence.Arc
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix Groups
open scoped MvPolynomialNorm
namespace AGL
variable {ι J : Type*} {d : J → Type*}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (e : (Σ j, d j) ≃ ι)
def vecBlock : (∀ j, d j → R) →+ (ι → R) where
  toFun x i := x (e.symm i).1 (e.symm i).2
  map_zero' := rfl
  map_add' _ _ := rfl
omit [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
    [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
lemma vecBlock_apply (x : ∀ j, d j → R) (j : J) (i : d j) :
    vecBlock e x (e ⟨j,i⟩) = x j i :=
  congrArg (fun p : Σ j, d j => x p.1 p.2) (e.symm_apply_apply _)
lemma block_mulVec (g : ∀ j, GL (d j) R) (x : ∀ j, d j → R) :
    (glReindex e (glBlock g)).val *ᵥ vecBlock e x =
      vecBlock e (fun j => (g j).val *ᵥ x j) := by
  funext i
  obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective i
  rw [vecBlock_apply, glReindex_val, glBlock_val, reindex_apply, submatrix_mulVec_equiv,
    Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm,
    mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j _]
  · simp [vecBlock_apply, mulVec, dotProduct]
  · intro k hk
    simp [blockDiagonal'_apply_ne _ _ _ hk.symm]
def block : (∀ j, AGL (d j) R) →* AGL ι R where
  toFun g := ⟨glReindex e (glBlock fun j => (g j).lin), vecBlock e fun j => (g j).offset⟩
  map_one' := by
    apply AGL.ext
    · change glReindex e (glBlock 1) = 1
      rw [map_one, map_one]
    · rfl
  map_mul' g h := by
    apply AGL.ext
    · exact map_mul ((glReindex e).toMonoidHom.comp glBlock)
        (fun j => (g j).lin) (fun j => (h j).lin)
    · simp only [offset_mul, act, block_mulVec]
      rfl
lemma block_linear (g : ∀ j, GL (d j) R) :
    block e (fun j => linear (g j)) = linear (glReindex e (glBlock g)) := rfl
lemma block_shift (x : ∀ j, d j → R) :
    block e (fun j => shift (x j)) = shift (vecBlock e x) :=
  AGL.ext (map_one ((glReindex e).toMonoidHom.comp glBlock)) rfl
lemma shift_eq_block (x : ι → R) :
    shift x = block e (fun j => shift (fun i => x (e ⟨j,i⟩))) := by
  rw [block_shift]
  exact congrArg shift (funext fun i => congrArg x (e.apply_symm_apply i).symm)
lemma map_block (f : R →+* S) (g : ∀ j, AGL (d j) R) :
    map f (block e g) = block e (fun j => map f (g j)) := by
  apply AGL.ext
  · change GeneralLinearGroup.map f (glReindex e (glBlock fun j => (g j).lin)) = _
    rw [map_glReindex, map_glBlock]
    rfl
  · rfl
lemma coord_block (z : Coord ι) :
    (∀ g : ∀ j, AGL (d j) R, (block e g).coord z = 0) ∨
    ∃ j z', ∀ g : ∀ j, AGL (d j) R, (block e g).coord z = (g j).coord z' := by
  cases z with
  | lin i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · exact .inr ⟨j, .lin i i', by simp [block]⟩
    · exact .inl (by simp [block, blockDiagonal'_apply_ne _ _ _ h])
  | linInv i i' =>
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨k,i'⟩,rfl⟩ := e.surjective i'
    rcases eq_or_ne j k with rfl|h
    · refine .inr ⟨j, .linInv i i', fun g => ?_⟩
      rw [coord, ← lin_inv, ← map_inv]
      simp [block]
    · refine .inl fun g => ?_
      rw [coord, ← lin_inv, ← map_inv]
      simp [block, blockDiagonal'_apply_ne _ _ _ h]
  | offset i =>
    exact .inr ⟨_, .offset (e.symm i).2, fun _ => rfl⟩
  | offsetInv i =>
    refine .inr ⟨_, .offsetInv (e.symm i).2, fun g => ?_⟩
    rw [coord, ← map_inv]
    rfl
def onBlock (j : J) : AGL (d j) R →* AGL ι R :=
  (block e).comp (MonoidHom.mulSingle (fun i => AGL (d i) R) j)
lemma onBlock_eq (j : J) (g : AGL (d j) R) :
    onBlock e j g = block e (Pi.mulSingle j g) := rfl
lemma coord_one (z : Coord ι) :
    (1 : AGL ι R).coord z = 0 ∨ (1 : AGL ι R).coord z = 1 := by
  cases z <;> simp [one_apply] <;> tauto
lemma coord_onBlock (j : J) (z : Coord ι) :
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 0) ∨
    (∀ g : AGL (d j) R, (onBlock e j g).coord z = 1) ∨
    ∃ z', ∀ g : AGL (d j) R, (onBlock e j g).coord z = g.coord z' := by
  simp only [onBlock_eq]
  obtain h | ⟨i, z', h⟩ := coord_block (R := R) e z
  · exact .inl fun _ => h _
  · simp only [h]
    rcases eq_or_ne i j with rfl|hne
    · exact .inr (.inr ⟨z', by simp⟩)
    · simpa [hne] using (coord_one (R := R) z').imp_right Or.inl
end AGL
namespace Drive
section
variable {α β σ τ : Type*} {d : ℕ}
open MvPolynomial
def Representable (coord : α → σ → ℂ) (d : ℕ) (f : α → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℤ, p.totalDegree ≤ d ∧ ‖p‖ ≤ Real.exp d ∧
    ∀ x, aeval (coord x) p = f x
variable {coord : α → σ → ℂ} {coord' : β → τ → ℂ} {f : α → ℂ}
lemma Representable.restrict (hf : Representable coord d f) (g : β → α)
    (hg : ∀ i, (∀ y, coord (g y) i = 0) ∨ (∀ y, coord (g y) i = 1) ∨
      ∃ j, ∀ y, coord (g y) i = coord' y j) :
    Representable coord' d (f ∘ g) := by
  have H (i) : ∃ p : MvPolynomial τ ℤ, p.totalDegree ≤ 1 ∧ ‖p‖ ≤ 1 ∧
      ∀ y, aeval (coord' y) p = coord (g y) i := by
    rcases hg i with h|h|⟨j,h⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨X j, by simp [h]⟩
  choose p hd hn hp using H
  obtain ⟨q,dq,nq,hq⟩ := hf
  exact ⟨bind₁ p q, le_trans (by simpa using totalDegree_bind₁_le hd q) dq,
    (norm_bind₁_le hn q).trans nq, fun y => by simp [aeval_bind₁, hp, hq]⟩
lemma Representable.bound (hf : Representable coord d f) {x : α} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖coord x i‖ ≤ Real.exp b) :
    ‖f x‖ ≤ Real.exp (d * (1 + b)) := by
  obtain ⟨p,hd,hn,hp⟩ := hf
  have hb' := Real.one_le_exp hb
  have hi (z : ℤ) : ‖algebraMap ℤ ℂ z‖ ≤ ‖z‖ := by simp [Int.norm_eq_abs]
  rw [← hp, mul_add, mul_one, Real.exp_add, Real.exp_nat_mul]
  exact (norm_eval₂Hom_le_pow hi hb' hx p).trans (mul_le_mul hn
    (pow_le_pow_right₀ hb' hd) (by positivity) (by positivity))
lemma Representable.integral (hf : Representable coord d f) {x : α} (z : σ → ℤ)
    (hx : ∀ i, (z i : ℂ) = coord x i) :
    ∃ w : ℤ, (w:ℂ) = f x := by
  obtain ⟨p,_,_,hp⟩ := hf
  refine ⟨aeval z p, ?_⟩
  rw [← hp]
  change (algebraMap ℤ ℂ) ((aeval z) p) = _
  rw [map_aeval, show (fun i => algebraMap ℤ ℂ (z i)) = coord x from funext hx]
  rfl
end
variable {K : IntermediateField ℚ ℂ}
variable {ι J W : Type} {d : J → Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J] [DecidableEq W] [Fintype W]
variable [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
variable (e : (Σ j, d j) ≃ ι)
section
variable {ρ : AGL ι ℂ →* Matrix W W ℂ} {D : ℕ}
lemma smallRep_iff :
    SmallRep D ρ ↔
      (Fintype.card W : ℝ) ≤ Real.exp D ∧
      ∀ i j, Representable AGL.coord D (fun g => ρ g i j) := by
  simp only [Representable, MvPolynomial.norm_eq_sum]
  exact ⟨fun h => ⟨h.card, h.polynomial⟩, fun ⟨h,h'⟩ => ⟨h,h'⟩⟩
lemma SmallRep.onBlock (h : SmallRep D ρ) (j : J) :
    SmallRep D (ρ.comp (AGL.onBlock e j)) :=
  smallRep_iff.mpr ⟨h.card, fun i k =>
    ((smallRep_iff.mp h).2 i k).restrict _ (AGL.coord_onBlock e j)⟩
lemma SmallRep.bound (h : SmallRep D ρ) {g : AGL ι ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hg : ∀ z, ‖g.coord z‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ g) := fun i j =>
  ((smallRep_iff.mp h).2 i j).bound hb hg
lemma SmallRep.bound_shift (h : SmallRep D ρ) {x : ι → ℂ} {b : ℝ}
    (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ Real.exp b) :
    MatrixApprox.MatSmall (D * (1+b)) (ρ (AGL.shift x)) := by
  apply h.bound hb
  intro z
  cases z with
  | offset i => exact hx i
  | offsetInv i => simpa [AGL.offset_inv] using hx i
  | lin i j | linInv i j =>
    by_cases h : i = j
    · simpa [h] using Real.one_le_exp hb
    · simpa [one_apply, h] using Real.exp_nonneg b
lemma SmallRep.integral (h : SmallRep D ρ) (g : AGL ι ℤ) :
    ∃ M : Matrix W W ℤ,
      M.map (Int.castRingHom ℂ) = ρ (AGL.map (Int.castRingHom _) g) := by
  have H (i j) : ∃ z : ℤ, (z:ℂ) = ρ (AGL.map (Int.castRingHom _) g) i j :=
    ((smallRep_iff.mp h).2 i j).integral g.coord
      (fun z => (congrFun (AGL.coord_map (Int.castRingHom ℂ) g) z).symm)
  choose M hM using H
  exact ⟨Matrix.of M, Matrix.ext hM⟩
end
lemma Vertex.bound_shift (V : Vertex K ι) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {W : Type} [DecidableEq W] [Fintype W] {ρ : AGL ι ℂ →* Matrix W W ℂ}
        {D A : ℕ}, SmallRep D ρ → ∀ a : Cube ι A,
          MatrixApprox.MatSmall (D * (1 + c * A)) (ρ (V.dR (AGL.shift a.1))) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun i => ∑ j, ‖V.P.val i j‖)).bddAbove
  have c0 : 0 ≤ max 1 c := zero_le_one.trans (le_max_left ..)
  refine ⟨_, le_max_left 1 c, ?_⟩
  intro W _ _ ρ D A h a
  rw [Vertex.dR_shift]
  apply h.bound_shift (by positivity)
  intro i
  rw [mulVec, dotProduct]
  calc
    _ ≤ ∑ j, ‖V.P.val i j‖ * A := (norm_sum_le ..).trans
      (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.2 j)) (norm_nonneg _))
    _ ≤ max 1 c * A := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((hc (Set.mem_range_self i)).trans
        (le_max_right ..)) (by positivity)
    _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
namespace Vertex
def block (V : ∀ j, Vertex K (d j)) : Vertex K ι :=
  (sigma V).reindex e
variable (V : ∀ j, Vertex K (d j))
lemma block_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (block e V).galMod n σ = glReindex e (glBlock fun j => (V j).galMod n σ) := by
  simp [block]
lemma block_dR (g : ∀ j, AGL (d j) ℤ) :
    (block e V).dR (AGL.block e g) =
      AGL.block e (fun j => (V j).dR (g j)) := by
  let p := fun j => AGL.linear (V j).P
  have hp : AGL.linear (block e V).P = AGL.block e p :=
    (AGL.block_linear e _).symm
  change AGL.linear _ * AGL.map _ _ * (AGL.linear _)⁻¹ = _
  rw [hp, AGL.map_block, ← map_inv, ← map_mul, ← map_mul]
  rfl
lemma onBlock_dR (j : J) (g : AGL (d j) ℤ) :
    (block e V).dR (AGL.onBlock e j g) = AGL.onBlock e j ((V j).dR g) := by
  rw [AGL.onBlock_eq, block_dR, AGL.onBlock_eq]
  congr 1
  funext k
  rcases eq_or_ne k j with rfl|h
  · simp
  · simp [h]
end Vertex
omit [DecidableEq ι] [Fintype ι] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)] in
section
variable {A : ℕ}
def Cube.project (a : Cube ι A) (j : J) : Cube (d j) A :=
  ⟨fun i => a.1 (e ⟨j,i⟩), fun _ => a.2 _⟩
def Cube.part (a : Cube ι A) (j : J) : ι → ℤ :=
  AGL.vecBlock e (Pi.single j (a.project e j).1)
lemma Cube.sum_part (a : Cube ι A) :
    ∑ j, a.part e j = a.1 := by
  unfold part
  rw [← map_sum, Finset.univ_sum_single (fun j => (a.project e j).1)]
  funext i
  obtain ⟨⟨j,i⟩, rfl⟩ := e.surjective i
  rw [AGL.vecBlock_apply]
  rfl
end
lemma Cube.shift_part {A : ℕ} (a : Cube ι A) (j : J) :
    AGL.shift (a.part e j) = AGL.onBlock e j (AGL.shift (a.project e j).1) := by
  rw [part, AGL.onBlock_eq, ← AGL.block_shift]
  congr 1
  funext i
  rcases eq_or_ne i j with rfl|h
  · simp
  · simp [h]
lemma closure_of_block
    (h : ∀ {Q : Prop} {K : IntermediateField ℚ ℂ}
      {ι J : Type} {d : J → Type} [DecidableEq ι] [Fintype ι]
      [DecidableEq J] [Fintype J] [∀ j, DecidableEq (d j)] [∀ j, Fintype (d j)]
      (e : (Σ j, d j) ≃ ι) (V : ∀ j, Vertex K (d j)),
        (∀ j, (V j).Ready Q) → (Vertex.block e V).Ready Q) : Closure := by
  constructor
  · intro Q K ι _ _ _ V
    let f : (Σ _ : Empty, ι) ≃ ι := Equiv.equivOfIsEmpty _ _
    rw [Subsingleton.elim V (Vertex.block f (fun _ => V))]
    exact h _ _ (fun j => j.elim)
  · intro Q K ι J dι fι dJ fJ V W hv hw
    let d (b : Bool) := bif b then J else ι
    let _ : ∀ b, DecidableEq (d b) := Bool.rec dι dJ
    let _ : ∀ b, Fintype (d b) := Bool.rec fι fJ
    let f : (Σ b, d b) ≃ ι ⊕ J := (Equiv.sumEquivSigmaBool ..).symm
    let X : ∀ b, Vertex K (d b) := Bool.rec V W
    have he : V.sum W = Vertex.block f X := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        rintro (i|i) (j|j) <;> rfl
    rw [he]
    exact h f X (by rintro (_|_); exact hv; exact hw)
  · intro Q K ι J _ _ _ _ V hv e
    let f : (Σ _ : Unit, ι) ≃ J :=
      (Equiv.sigmaEquivProd Unit ι).trans ((Equiv.uniqueProd ι Unit).trans e)
    have he : V.reindex e = Vertex.block f (fun _ => V) := by
      apply Vertex.ext
      · apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
      · apply MonoidHom.ext
        intro σ
        apply Units.ext
        apply Matrix.ext
        intro i j
        rfl
    rw [he]
    exact h f _ (fun _ => hv)
end Drive
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox
public structure Config where
  s : ℕ
  k : ℕ
  n : ℕ
  ℓ : ℝ
namespace Config
variable (c : Config)
public structure Valid (B : Type) [Fintype B] : Prop where
  b_pos : 0 < Fintype.card B
  b_le : Fintype.card B ≤ c.s
  k_ge : exp ((c.s:ℝ)^1000) ≤ c.k
  n_ge : exp ((c.s:ℝ)^250) ≤ c.n
  n_le : (c.n:ℝ) ≤ exp c.ℓ
  ell_ge : (c.k:ℝ) ^ (Fintype.card B + 10) ≤ c.ℓ
public def D (B : Type) [Fintype B] : ℕ :=
  200 * Fintype.card B * c.k
public def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ
public def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H
public def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))
public def mass : ℝ := exp (- ((c.s:ℝ)^2))
public def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)
public def frameBound : ℝ := (c.s:ℝ)^200
public def tiny : ℝ := exp (- ((c.s:ℝ)^250))
public def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)
end Config
public abbrev Joint (B : Type) [Fintype B] (c : Config) :=
  Mon (B ⊕ B ⊕ B) (c.D B)
public abbrev Sample (B : Type) [Fintype B] (c : Config) :=
  B → Fin (c.D B)
public structure World (B : Type) [Fintype B] [DecidableEq B] (c : Config) (J : Type) where
  P : Bool → GL B ℂ
  r : B
  handle : Bool → J → GL B (ZMod c.n)
  Param : Type
  move : Bool → B → Matrix (J × Joint B c) (J × Joint B c) (MvPolynomial Param qbar)
  H : ℝ
public structure Samples (B : Type) [Fintype B] (c : Config) where
  label : Sample B c → B → ZMod c.n
  Param : Type
  η : Sample B c → B → MvPolynomial Param qbar
variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}
public def World.atPlace (w : World B c J) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : w.Param → K) (v : Bool) (a : B) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  (w.move v a).map (MvPolynomial.eval₂Hom σ u)
public def Samples.atPlace (z : Samples B c) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : z.Param → K) (s : Sample B c) (i : B) : K :=
  MvPolynomial.eval₂Hom σ u (z.η s i)
public def UnitBound {ι K : Type} [Norm K] (u : ι → K) : Prop :=
  ∀ i, ‖u i‖ ≤ 1
public abbrev refHom : qbar →+* ℂ := qbar.val.toRingHom
public def conjHom (g : GQ) : qbar →+* ℂ :=
  refHom.comp g.toRingEquiv.toRingHom
public def GLBound {K : Type} [CommRing K] [Norm K] (r : ℝ) (g : GL B K) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ exp r) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ exp r)
public abbrev glCast (K : Type) [CommRing K] : GL B ℤ →* GL B K :=
  GeneralLinearGroup.map (Int.castRingHom K)
public def reduce (n : ℕ) (v : B → ℤ) : B → ZMod n :=
  fun i => (v i : ZMod n)
public def frac (n : ℕ) (v : B → ℤ) : B → ℂ :=
  fun i => (v i : ℂ) / n
public def registerMat (c : Config) {K : Type} [CommRing K] (T : Matrix B B K) :
    Matrix (Joint B c) (Joint B c) K :=
  affMat (c.D B) (Matrix.fromBlocks T 0 0 1) 0
public def World.action (w : World B c J) (v : Bool) (T : GL B ℤ) : GL B ℂ :=
  w.P (!v) * glCast ℂ T * (w.P v)⁻¹
public def Config.moveRank (c : Config) (B : Type) [Fintype B] [DecidableEq B]
    (J : Type) [Fintype J] : ℝ :=
  c.rankRatio * Fintype.card (J × Joint B c)
public def World.ideal [DecidableEq J] (w : World B c J) (v : Bool) (T : GL B ℤ) (p : Equiv.Perm J) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j => if i.1 = p j.1 then
    registerMat c (w.action v T).val i.2 j.2 else 0
public def reads (r : B) (T : B → GL B ℤ) : Matrix B B ℂ :=
  .of fun a i => ((T a).val r i : ℂ)
public def World.Good [DecidableEq J] [Fintype J] (w : World B c J) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J) (u : w.Param → ℂ),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))
public def SumPoint (P : GL B ℂ) (n : ℕ) (η : B → ℂ) (x : B → ℤ) : B → ℂ :=
  (P⁻¹).val *ᵥ η + frac n x
public def Samples.Good (z : Samples B c) (P : GL B ℂ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : Matrix B B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.s) ∧
    MatSmall c.ℓ M ∧
    (∀ s i, (M *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-c.ℓ) ≤ ‖grid i j - grid i j'‖)
public def World.fromFrames (w : World B c J) (v : Bool)
    (F : Bool → J → GL B ℤ) (U : Matrix J J ℂ) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j =>
    U i.1 j.1 * registerMat c (w.action v (F (!v) i.1 * (F v j.1)⁻¹)).val i.2 j.2
public def World.Localizes [Fintype J] (w : World B c J) : Prop :=
  ∀ u, UnitBound u → ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound c.frameBound (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-c.stepPrec w.H) (w.atPlace refHom u v a)
        (w.fromFrames v F U)
public def HandleMatch (w w' : World B c J) (g : GL B (ZMod c.n))
    (p : Bool → Equiv.Perm J) : Prop :=
  ∃ g' h : GL B (ZMod c.n),
    (∀ i, w'.handle false (p false i) * h = g * w.handle false i) ∧
    (∀ i, w'.handle true (p true i) * h = g' * w.handle true i) ∧
    ∀ x : B → ZMod c.n, (g'.val *ᵥ x) w'.r = x w.r
public def reindexed {K : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (A : Matrix (J × Joint B c) (J × Joint B c) K) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  Matrix.of fun i j => A (p (!v) i.1, i.2) (p v j.1, j.2)
public def World.Remarks (w : World B c J) (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∃ p : Bool → Equiv.Perm J,
    HandleMatch w w g p ∧
    ∀ u, UnitBound u → ∃ u', UnitBound u' ∧
      ∀ v a, w.atPlace (conjHom σ) u v a =
        reindexed p v (w.atPlace refHom u' v a)
public def Terminal (z : Samples B c) (P : GL B ℂ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u →
    ∃ (x : Sample B c → B → ℤ) (f : B → ℂ) (values : Finset ℂ),
      (∀ s, reduce c.n (x s) = g.val *ᵥ z.label s) ∧
      (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.frameBound) ∧
      f ≠ 0 ∧ (values.card : ℝ) ≤ c.planeCount ∧
      ∀ s, f ⬝ᵥ SumPoint P c.n (z.atPlace (conjHom σ) u s) (x s) ∈ values
public def Tiny (z z' : Samples B c) (P : GL B ℂ) (H : ℝ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u → ∃ (u' : z'.Param → ℂ) (d : Sample B c → B → ℤ),
    (∀ s, g.val *ᵥ z.label s + reduce c.n (d s) = z'.label s) ∧
    (∀ s i, ‖frac c.n (d s) i‖ ≤ c.tiny) ∧
    ∀ s i,
      ‖z'.atPlace refHom u' s i -
        (z.atPlace (conjHom σ) u s i - (P.val *ᵥ frac c.n (d s)) i)‖ ≤
        exp (-c.stepPrec H)
section
variable {K : Type} [NormedField K]
open scoped Kronecker
public def MoveBridge [DecidableEq J] [Fintype J] (w w' : World B c J) (σ τ : qbar →+* K)
    (D : Bool → GL B K) (g : GL B (ZMod c.n)) : Prop :=
  (∀ v, GLBound c.ℓ (D v)) ∧
  (∀ x : B → K, ((D true).val *ᵥ x) w'.r = x w.r) ∧
  ∃ p : Bool → Equiv.Perm J, HandleMatch w w' g p ∧
    ∀ u, UnitBound u → ∃ u', ∀ v a,
      MatSmall (-c.stepPrec w.H)
        (((1 : Matrix J J K) ⊗ₖ registerMat c (D (!v)).val) *
            w.atPlace σ u v a -
          reindexed p v (w'.atPlace τ u' v a) *
            ((1 : Matrix J J K) ⊗ₖ registerMat c (D v).val))
public def SampleBridge (z z' : Samples B c) (σ τ : qbar →+* K)
    (D : GL B K) (g : GL B (ZMod c.n)) (H : ℝ) : Prop :=
  (∀ s, z'.label s = g.val *ᵥ z.label s) ∧
  ∀ u, UnitBound u → ∃ u', ∀ s i,
    ‖z'.atPlace τ u' s i - (D.val *ᵥ z.atPlace σ u s) i‖ ≤
      exp (-c.stepPrec H)
public def Bridge [DecidableEq J] [Fintype J] (w w' : World B c J) (z z' : Samples B c)
    (σ : qbar →+* K) : Prop :=
  ∃ (τ : qbar →+* K) (D : Bool → GL B K) (g : GL B (ZMod c.n)),
    MoveBridge w w' σ τ D g ∧ SampleBridge z z' σ τ (D false) g w.H
end
end OAI.NumberTheory.Transcendence.Mobile
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Matrix
open Real (exp)
open PolyAction
public structure Layout extends Config where
  B : Type
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ
namespace Layout
public instance _mtInst_118 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.finB
public instance _mtInst_119 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → Fintype.{0} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.finJ
public instance _mtInst_120 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → DecidableEq.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.decB
public instance _mtInst_121 : (self : OAI.NumberTheory.Transcendence.Mobile.Layout) → DecidableEq.{1} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.decJ
public instance _mtInst_122 : ∀ (self : OAI.NumberTheory.Transcendence.Mobile.Layout), Nonempty.{1} self.J := @_root_.OAI.NumberTheory.Transcendence.Mobile.Layout.nonemptyJ
variable (e : Layout)
public instance : Nonempty e.B := Fintype.card_pos_iff.mp e.valid.b_pos
public instance : NeZero e.n := by
  have hn : 0 < (e.n : ℝ) := (Real.exp_pos _).trans_le e.valid.n_ge
  exact ⟨by exact_mod_cast hn.ne'⟩
public instance : Coe Layout Config := ⟨Layout.toConfig⟩
public abbrev Z := ZMod e.n
public abbrev SampleIdx := Sample e.B e
public abbrev Memory := e.B ⊕ e.B
public abbrev JointIdx := e.B ⊕ e.Memory
public abbrev deg := e.D e.B
public abbrev MonIdx := Mon e.JointIdx e.deg
public def carryRadius : ℤ := ⌈exp (5 * e.s : ℝ)⌉
public abbrev Carry := ↥(Finset.Icc (-e.carryRadius) e.carryRadius)
public abbrev Clock := Matrix e.B e.B e.Z
public structure Slot where
  tag : e.SampleIdx
  u : e.B → e.Z
  S : e.Clock
  guess : Bool → e.B → e.Carry
deriving DecidableEq
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {x y : e.Slot}, Eq.{1} x.tag y.tag → Eq.{1} x.u y.u → Eq.{1} x.S y.S → Eq.{1} x.guess y.guess → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2 _h3 _h4; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {x y : e.Slot}, Eq.{1} x y ↔ Eq.{1} x.tag y.tag ∧ Eq.{1} x.u y.u ∧ Eq.{1} x.S y.S ∧ Eq.{1} x.guess y.guess := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1, _h2, _h3⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Slot.ext _h0 _h1 _h2 _h3⟩
public abbrev Guess := Bool → e.B → e.Carry
public def slotEquiv :
    e.Slot ≃ e.SampleIdx × (e.B → e.Z) × e.Clock × e.Guess where
  toFun s := (s.tag, s.u, s.S, s.guess)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
public instance : Fintype e.Slot := Fintype.ofEquiv _ e.slotEquiv.symm
public abbrev Sector := e.Slot × e.J
public abbrev Full := e.Sector × e.MonIdx
public structure Control (R : Type) where
  speed : Bool → e.B → e.Memory → R
  pen : Matrix e.B e.B R
public structure Machine (R : Type) where
  tagLabel : e.SampleIdx → e.B → e.Z
  handle : Bool → e.J → GL e.B e.Z
  r : e.B
  η : e.SampleIdx → e.B → R
  move : Bool → e.B → Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
  ctl : e.Control R
public inductive Inst
  | step (src : Bool) (a : e.B)
  | scan (phase : Bool) (a : e.B)
  | pulse (reverse : Bool)
  | write
variable {e} {R : Type}
@[simp]
public def Inst.src : e.Inst → Bool
  | .step v _ => v
  | .scan .. => true
  | .pulse .. => false
  | .write => false
@[simp]
public def Inst.dst : e.Inst → Bool
  | .step v _ => !v
  | .scan .. => true
  | .pulse .. => false
  | .write => false
public def scanList (phase : Bool) (a : e.B) : List e.Inst :=
  [.step true a, .scan phase a, .step false a]
variable (e)
public def sweepList (phase : Bool) : List e.Inst :=
  (Finset.univ : Finset e.B).toList.flatMap (scanList phase)
public def recipe : List e.Inst :=
  [.write, .pulse true] ++ e.sweepList true ++
  [.pulse false] ++ e.sweepList false ++ [.write]
variable {e}
public def signed {X : Type*} [Neg X] (b : Bool) (x : X) : X :=
  if b then -x else x
namespace Machine
variable (m : e.Machine R)
public def position (v : Bool) (i : e.Sector) : e.B → e.Z :=
  (m.handle v i.2).val *ᵥ i.1.u
public def pulseFn (b : Bool) (i : e.Sector) : e.Sector :=
  let g := (m.handle false i.2)⁻¹.val
  let x := m.tagLabel i.1.tag
  ({ i.1 with
     u := i.1.u + signed b (g *ᵥ x)
     S := i.1.S + signed b g }, i.2)
public def pulsePerm (b : Bool) : Equiv.Perm e.Sector where
  toFun := m.pulseFn b
  invFun := m.pulseFn (!b)
  left_inv i := by cases b <;> simp [pulseFn, signed]
  right_inv i := by cases b <;> simp [pulseFn, signed]
end Machine
public def routed {S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0
public def copied {S I V U : Type} [DecidableEq S] [Zero R]
    (A : Matrix (I × V) (I × U) R) : Matrix ((S × I) × V) ((S × I) × U) R :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then A (i.1.2, i.2) (j.1.2, j.2) else 0
variable [CommRing R]
public def shiftMat (b : e.B → R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg 1 (Sum.elim b 0)
public def readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 0 M 1) (Sum.elim 0 b)
public def writeMat (P : Matrix e.B e.B R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 (Matrix.fromCols 0 P) 0 1) 0
namespace Machine
variable (m : e.Machine R)
public def scanM (b : Bool) (a : e.B) : Matrix e.Memory e.B R :=
  Matrix.of fun i j => if j = m.r then m.ctl.speed b a i * e.n else 0
public def scanCarry (b : Bool) (a : e.B) (s : e.Sector) : R :=
  (m.position true s m.r).val - (e.n : R) * (s.1.guess b a).val
public def scanMat (b : Bool) (a : e.B) (s : e.Sector) : Matrix e.MonIdx e.MonIdx R :=
  readMat (m.scanM b a) (m.scanCarry b a s • m.ctl.speed b a)
public def op : e.Inst → Matrix e.Full e.Full R
  | .step v a => copied (m.move v a)
  | .scan b a => routed 1 (m.scanMat b a)
  | .pulse b => routed (m.pulsePerm b) fun s => shiftMat (signed b (m.η s.1.tag))
  | .write => routed 1 fun _ => writeMat m.ctl.pen
public def run (li : List e.Inst) : Matrix e.Full e.Full R :=
  (li.map m.op).prod
public def full : Matrix e.Full e.Full R := m.run e.recipe
end Machine
variable (e)
public abbrev WorldData := World e.B e e.J
public abbrev SampleData := Samples e.B e
variable {e}
public def load (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* R)
    (u : w.Param → R) (v : z.Param → R) (ctl : e.Control R) : e.Machine R where
  tagLabel := z.label
  handle := w.handle
  r := w.r
  η := z.atPlace σ v
  move := w.atPlace σ u
  ctl := ctl
section
variable (w : e.WorldData) (z : e.SampleData)
public inductive Param where
  | move (a : w.Param)
  | sample (a : z.Param)
  | speed (b : Bool) (a : e.B) (i : e.Memory)
  | pen (i j : e.B)
public def family (σ : qbar →+* R) (t : Param w z → R) : e.Machine R :=
  load w z σ (fun a => t (.move a)) (fun a => t (.sample a))
    ⟨fun b a i => t (.speed b a i), Matrix.of fun i j => t (.pen i j)⟩
public def polyMachine : e.Machine (MvPolynomial (Param w z) qbar) :=
  family w z MvPolynomial.C MvPolynomial.X
end
@[simp] lemma signed_false {X : Type*} [Neg X] (x : X) : signed false x = x := rfl
@[simp] lemma signed_true {X : Type*} [Neg X] (x : X) : signed true x = -x := rfl
lemma signed_add {X : Type*} [AddCommGroup X] (b) (x y : X) :
    signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [add_comm]
lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]
namespace Machine
section
omit [CommRing R]
variable (m : e.Machine R) (b : Bool) (i : e.Sector)
@[simp] lemma pulsePerm_tag : (m.pulsePerm b i).1.tag = i.1.tag := rfl
@[simp] lemma pulsePerm_guess : (m.pulsePerm b i).1.guess = i.1.guess := rfl
@[simp] lemma pulsePerm_j : (m.pulsePerm b i).2 = i.2 := rfl
lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl
@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]
lemma pulsePerm_symm : (m.pulsePerm b).symm = m.pulsePerm (!b) := by
  ext j : 1
  rfl
lemma pulsePerm_cancel : m.pulsePerm true (m.pulsePerm false i) = i :=
  (m.pulsePerm false).symm_apply_apply i
end
variable (m : e.Machine R)
@[simp] lemma run_nil : m.run [] = 1 := rfl
lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl
lemma run_append (l l' : List e.Inst) : m.run (l ++ l') = m.run l * m.run l' := by
  simp [run]
end Machine
public inductive Walk : Bool → Bool → List e.Inst → Prop
  | nil (v : Bool) : Walk v v []
  | cons {v : Bool} {l : List e.Inst} (a : e.Inst) (h : Walk v a.src l) :
      Walk v a.dst (a :: l)
lemma Walk.append {v w z : Bool} {l l' : List e.Inst}
    (h : Walk w z l) (h' : Walk v w l') : Walk v z (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact Walk.cons a ih
lemma walk_scanList (b : Bool) (i : e.B) : Walk false false (scanList b i) :=
  Walk.cons (.step true i) (Walk.cons (.scan b i) (Walk.cons (.step false i) (Walk.nil false)))
lemma walk_sweepList (b : Bool) : Walk false false (e.sweepList b) := by
  suffices ∀ l : List e.B, Walk false false (l.flatMap (scanList b)) from this _
  intro l
  induction l with
  | nil => exact Walk.nil _
  | cons i _ ih => exact (walk_scanList b i).append ih
lemma walk_recipe : Walk false false e.recipe := by
  unfold recipe
  refine Walk.append ?_ (Walk.cons .write (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList false)
  refine Walk.append ?_ (Walk.cons (.pulse false) (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList true)
  exact Walk.cons .write (Walk.cons (.pulse true) (Walk.nil false))
lemma sweepList_length (b : Bool) :
    (e.sweepList b).length = Fintype.card e.B * 3 := by
  have h (l : List e.B) : (l.flatMap (scanList b)).length = l.length * 3 := by
    induction l with
    | nil => rfl
    | cons a _ ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp [scanList, Nat.add_mul, Nat.add_comm]
  simp only [sweepList, h, Finset.length_toList, Finset.card_univ]
lemma recipe_length : e.recipe.length = 6 * Fintype.card e.B + 4 := by
  simp only [recipe, List.length_append, List.length_cons, List.length_nil, sweepList_length]
  omega
end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial
variable {K : Type*} [Field K]
lemma span_evalVec_of_test {σ : Type*} [Finite σ] (s : Set (σ → K)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ K, p.totalDegree ≤ d → (∀ x ∈ s, eval x p = 0) → p = 0) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hmf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hn) inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv K (Mon σ d)).surjective f
  have hp := h (fromCoeffs v) (totalDegree_fromCoeffs v) (by
    intro x hx
    rw [eval_fromCoeffs, ← Submodule.mem_bot K, ← hmf]
    exact ⟨evalVec d x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩)
  have hv : v = 0 := by
    rw [← coeffVec_fromCoeffs v, hp, map_zero]
  exact hf (by rw [hv, map_zero])
variable {σ : Type*} [Finite σ] {d : ℕ}
lemma span_evalVec_grid (s : Set (σ → K)) (grid : σ → Finset K)
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : ∀ i, degreeOf i p + d < (grid i).card)
    (hs : ∀ x, (∀ i, x i ∈ grid i) → eval x p ≠ 0 → x ∈ s) :
    Submodule.span K (evalVec d '' s) = ⊤ := by
  apply span_evalVec_of_test
  intro q hq hv
  have h : p * q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ grid
    · intro i
      apply lt_of_le_of_lt _ (hd i)
      exact (degreeOf_mul_le _ _ _).trans
        (Nat.add_le_add_left ((degreeOf_le_totalDegree q i).trans hq) _)
    · intro x hx
      rw [map_mul]
      by_cases hz : eval x p = 0
      · rw [hz, zero_mul]
      rw [hv x (hs x hx hz), mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hp
lemma span_evalVec_open (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hd : Infinite K ∨ p.totalDegree + d < Nat.card K) :
    Submodule.span K (evalVec d '' {x : σ → K | eval x p ≠ 0}) = ⊤ := by
  have hgrid : ∃ grid : Finset K, p.totalDegree + d < grid.card := by
    rcases finite_or_infinite K with h | h
    · let _ := Fintype.ofFinite K
      exact ⟨Finset.univ, by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card]
          using hd.resolve_left (not_infinite_iff_finite.mpr h)⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq K (p.totalDegree + d + 1)
      exact ⟨s, by rw [hs]; exact Nat.lt_succ_self _⟩
  obtain ⟨grid, hgrid⟩ := hgrid
  exact span_evalVec_grid _ (fun _ => grid) p hp
    (fun i => lt_of_le_of_lt (Nat.add_le_add_right (degreeOf_le_totalDegree p i) _) hgrid)
    (fun _ _ hx => hx)
lemma span_evalVec [Infinite K] (d : ℕ) :
    Submodule.span K (Set.range (fun x : σ → K => evalVec d x)) = ⊤ := by
  simpa using span_evalVec_open (d := d) (1 : MvPolynomial σ K) one_ne_zero
    (Or.inl inferInstance)
lemma exists_basis_evalVec {s : Set (σ → K)}
    (hs : Submodule.span K (evalVec d '' s) = ⊤) :
    ∃ x : Mon σ d → σ → K, (∀ i, x i ∈ s) ∧
      ∃ b : Module.Basis (Mon σ d) K (Mon σ d → K), ∀ i, b i = evalVec d (x i) := by
  classical
  let b := Module.Basis.ofSpan hs.ge
  let b' := b.reindex (b.indexEquiv (Pi.basisFun K (Mon σ d)))
  have h : ∀ i, ∃ x ∈ s, evalVec d x = b' i := by
    intro i
    have hr : Set.range b' ⊆ evalVec d '' s := by
      unfold b'
      rw [Module.Basis.range_reindex]
      exact Module.Basis.ofSpan_subset hs.ge
    exact hr ⟨i, rfl⟩
  choose x hx he using h
  exact ⟨x, hx, b', fun i => (he i).symm⟩
private lemma choose_sample {ι α : Type*} [Nonempty α] [Fintype ι]
    (v : α → ι → K) :
    ∃ t : ι → α, Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range (v ∘ t)) := by
  obtain ⟨f, hf, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose t ht using hf
  have hsiz : Fintype.card (Fin (Module.finrank K (Submodule.span K (Set.range v)))) ≤
      Fintype.card ι := by
    rw [Fintype.card_fin, ← Module.finrank_fintype_fun_eq_card K]
    exact Submodule.finrank_le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hsiz
  refine ⟨Function.extend e t (fun _ => Classical.ofNonempty), ?_⟩
  apply hs.ge.trans
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, by rw [Function.comp_apply, e.injective.extend_apply, ht]⟩
lemma exists_eval_sample {α : Type*} [Nonempty α] (x : α → σ → K) (d : ℕ) :
    ∃ t : Mon σ d → α, ∀ p : MvPolynomial σ K, p.totalDegree ≤ d →
      (∀ i, eval (x (t i)) p = 0) → (∀ a, eval (x a) p = 0) := by
  obtain ⟨t, ht⟩ := choose_sample (fun a => evalVec d (x a))
  use t
  intro p hp hv a
  let f := dotProductBilin K K (coeffVec d p)
  rw [← coeffVec_dotProduct _ hp]
  change evalVec d (x a) ∈ LinearMap.ker f
  refine ((ht.trans (Submodule.span_le.mpr ?_)) (Submodule.subset_span ⟨a, rfl⟩))
  rintro _ ⟨i, rfl⟩
  change coeffVec d p ⬝ᵥ evalVec d (x (t i)) = 0
  rw [coeffVec_dotProduct _ hp, hv]
lemma mem_of_sum_evalVec_mem [Infinite K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) (c : Mon σ d → V)
    (h : ∀ x : σ → K, (∑ m, evalVec d x m • c m) ∈ S)
    (m : Mon σ d) : c m ∈ S := by
  classical
  have H (u : Mon σ d → K) : (∑ i, u i • c i) ∈ S := by
    have hu : u ∈ Submodule.span K (Set.range (evalVec d)) := by
      rw [span_evalVec]
      exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact h x
    | zero => simp
    | add x y _ _ hx hy =>
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using S.add_mem hx hy
    | smul a u _ hu =>
      simpa only [Pi.smul_apply, smul_assoc, Finset.smul_sum] using S.smul_mem a hu
  simpa [Pi.single_apply] using H (Pi.single m 1)
lemma coeff_mem_of_eval_mem [Infinite K]
    {R : Type*} [CommRing R] [Algebra K R]
    (S : Submodule K R) (p : MvPolynomial σ R)
    (h : ∀ x : σ → K, eval (fun i => algebraMap K R (x i)) p ∈ S)
    (m : σ →₀ ℕ) : coeff m p ∈ S := by
  let d := max m.degree p.totalDegree
  refine mem_of_sum_evalVec_mem S (coeffVec d p) ?_ ⟨m, le_max_left ..⟩
  intro x
  specialize h x
  rw [← coeffVec_dotProduct (d := d) _ (le_max_right ..), dotProduct_comm] at h
  simp only [Algebra.smul_def, map_evalVec]
  exact h
end OAI.NumberTheory.Transcendence.PolyAction
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Matrix
open scoped Kronecker
open PolyAction
variable {R K : Type}
lemma ite_hMul {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a a' : A) (b : B) :
    (if p then a else a') * b = if p then a * b else a' * b := by split <;> rfl
lemma hMul_ite {A B C : Type*} [HMul A B C] (p : Prop) [Decidable p] (a : A) (b b' : B) :
    a * (if p then b else b') = if p then a * b else a * b' := by split <;> rfl
section Blocks
variable {I J L S U V W : Type}
public def blk (A : Matrix (I × V) (J × U) R) (i : I) (j : J) : Matrix V U R :=
  A.submatrix (Prod.mk i) (Prod.mk j)
lemma blk_apply (A : Matrix (I × V) (J × U) R) (i j v u) :
    blk A i j v u = A (i,v) (j,u) := rfl
lemma blk_ext {A B : Matrix (I × V) (J × U) R}
    (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i,v⟩ ⟨j,u⟩
  exact congrFun (congrFun (h i j) v) u
section
variable [Semiring R]
lemma blk_mul [Fintype J] [Fintype V]
    (A : Matrix (I × W) (J × V) R) (B : Matrix (J × V) (L × U) R) (i k) :
    blk (A * B) i k = ∑ j, blk A i j * blk B j k := by
  ext w u
  rw [blk_apply, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl
lemma blk_one [DecidableEq I] [DecidableEq U] (i j : I) :
    blk (1 : Matrix (I × U) (I × U) R) i j = if i = j then 1 else 0 := by
  ext
  by_cases h : i = j <;> simp [blk_apply, Matrix.one_apply, h]
lemma blk_kronecker (A : Matrix I J R) (B : Matrix V U R) (i j) :
    blk (A ⊗ₖ B) i j = A i j • B := rfl
lemma blk_routed [DecidableEq S] (p : Equiv.Perm S)
    (A : S → Matrix V U R) (i j) :
    blk (routed p A) i j = if i = p j then A j else 0 := by
  ext
  by_cases h : i = p j <;> simp [blk_apply, routed, h]
lemma blk_copied [DecidableEq S] (A : Matrix (I × V) (I × U) R) (i j : S × I) :
    blk (copied A) i j = if i.1 = j.1 then blk A i.2 j.2 else 0 := by
  ext
  by_cases h : i.1 = j.1 <;> simp [blk_apply, copied, h]
variable [DecidableEq S]
lemma kron_as_routed (A : Matrix V U R) :
    (1 : Matrix S S R) ⊗ₖ A = routed 1 (fun _ => A) := by
  apply blk_ext; intro i j
  rw [blk_kronecker, blk_routed]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma routed_one [DecidableEq U] :
    routed (1 : Equiv.Perm S) (fun _ => (1 : Matrix U U R)) = 1 := by
  apply blk_ext; intro i j
  rw [blk_routed, blk_one]
  rfl
variable [Fintype S] [Fintype V]
lemma blk_mul_routed
    (A : Matrix (I × W) (S × V) R)
    (p : Equiv.Perm S) (B : S → Matrix V U R) (i j) :
    blk (A * routed p B) i j = blk A i (p j) * B j := by
  simp [blk_mul, blk_routed, hMul_ite]
lemma blk_routed_mul
    (p : Equiv.Perm S) (A : S → Matrix W V R)
    (B : Matrix (S × V) (J × U) R) (i j) :
    blk (routed p A * B) (p i) j = A i * blk B i j := by
  simp [blk_mul, blk_routed, ite_hMul]
lemma routed_mul_routed (p q : Equiv.Perm S)
    (A : S → Matrix W V R) (B : S → Matrix V U R) :
    routed p A * routed q B = routed (p*q) (fun i => A (q i) * B i) := by
  apply blk_ext; intro i j
  simp [blk_mul_routed, blk_routed, ite_hMul]; rfl
end
end Blocks
variable {e : Layout} [CommRing R]
public def point (z : e.B → R) (μ : e.Memory → R) : e.MonIdx → R :=
  evalVec e.deg (Sum.elim z μ)
lemma evalVec_ext {σ I : Type} [Fintype σ] {d : ℕ} [Field K] [Infinite K]
    {A B : Matrix I (Mon σ d) K}
    (h : ∀ x, A *ᵥ evalVec d x = B *ᵥ evalVec d x) : A = B := by
  classical
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on (span_evalVec d)
  rintro _ ⟨x, rfl⟩
  exact h x
lemma point_ext {I : Type} [Field K] [Infinite K] {A B : Matrix I e.MonIdx K}
    (h : ∀ z μ, A *ᵥ point z μ = B *ᵥ point z μ) : A = B := by
  apply evalVec_ext; intro x
  rw [← Sum.elim_comp_inl_inr x]
  exact h _ _
lemma read_point (M : Matrix e.Memory e.B R) (b : e.Memory → R) (z μ) :
    readMat M b *ᵥ point z μ = point z (μ + (M *ᵥ z + b)) := by
  rw [readMat, point, point, affMat_mulVec_evalVec]
  simp [fromBlocks_mulVec, ← Sum.elim_add_add, add_comm, add_left_comm]
lemma write_point (P : Matrix e.B e.B R) (z μ) :
    writeMat P *ᵥ point z μ = point (z + P *ᵥ (μ ∘ Sum.inr)) μ := by
  simp [writeMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec, fromCols_mulVec]
lemma shift_point (b : e.B → R) (z μ) :
    shiftMat b *ᵥ point z μ = point (z + b) μ := by
  simp [shiftMat, point, affMat_mulVec_evalVec, ← Sum.elim_add_add]
lemma regPoint_eq (T : Matrix e.B e.B R) (z μ) :
    registerMat e T *ᵥ point z μ = point (T *ᵥ z) μ := by
  simp [registerMat, point, affMat_mulVec_evalVec, fromBlocks_mulVec]
lemma Machine.scanM_mulVec (m : e.Machine R) (b a) (z : e.B → R) :
    m.scanM b a *ᵥ z = (e.n * z m.r) • m.ctl.speed b a := by
  funext i
  simp [scanM, mulVec, dotProduct, ite_mul]
  ring
lemma Machine.scan_point (m : e.Machine R) (b a s z μ) :
    m.scanMat b a s *ᵥ point z μ =
      point z (μ + (e.n * z m.r + m.scanCarry b a s) • m.ctl.speed b a) := by
  rw [scanMat, read_point, scanM_mulVec, add_smul]
section Map
variable [CommRing K] (φ : R →+* K)
public def Control.map (ctl : e.Control R) : e.Control K where
  speed b a := φ ∘ ctl.speed b a
  pen := ctl.pen.map φ
public def Machine.map (m : e.Machine R) : e.Machine K :=
  { m with η := fun i => φ ∘ m.η i
           move := fun v a => (m.move v a).map φ
           ctl := m.ctl.map φ }
lemma map_routed {S U V : Type} [DecidableEq S] (p) (A : S → Matrix V U R) :
    (routed p A).map φ = routed p (fun s => (A s).map φ) := by
  ext; simp [routed, apply_ite φ]
lemma map_copied {S I U V : Type} [DecidableEq S] (A : Matrix (I × V) (I × U) R) :
    (copied (S := S) A).map φ = copied (A.map φ) := by
  ext; simp [copied, apply_ite φ]
lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp
lemma map_readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    (readMat M b).map φ = readMat (M.map φ) (φ ∘ b) := by
  simp only [readMat, map_affMat, fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ)]
  congr 1
  ext (i|i) <;> simp
lemma map_writeMat (P : Matrix e.B e.B R) :
    (writeMat P).map φ = writeMat (P.map φ) := by
  simp only [writeMat, map_affMat_linear, fromBlocks_map, fromCols_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)]
namespace Machine
variable (m : e.Machine R)
lemma map_scanMat (b a s) :
    (m.scanMat b a s).map φ = (m.map φ).scanMat b a s := by
  rw [scanMat, scanMat, map_readMat]
  congr 1
  · ext; simp [scanM, Machine.map, Control.map, apply_ite φ]; rfl
  · ext
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, scanCarry, map_mul, map_sub,
      map_natCast, map_intCast]
    rfl
lemma map_op (a) : (m.op a).map φ = (m.map φ).op a := by
  cases a with
  | step => rw [op, op, map_copied]; rfl
  | scan => simp_rw [op, map_routed, map_scanMat]
  | write => simp_rw [op, map_routed, map_writeMat]; rfl
  | pulse b =>
    simp_rw [op, map_routed, map_shiftMat]
    congr 1; funext s; congr 1
    cases b <;> (ext; simp [Machine.map])
lemma map_run (li) : (m.run li).map φ = (m.map φ).run li := by
  induction li with
  | nil => exact Matrix.map_one _ (map_zero φ) (map_one φ)
  | cons a li ih => rw [run_cons, run_cons, Matrix.map_mul, map_op, ih]
lemma map_full : m.full.map φ = (m.map φ).full :=
  map_run φ m _
end Machine
variable (w : e.WorldData) (z : e.SampleData)
lemma map_family (σ : qbar →+* R) (t : Param w z → R) :
    (family w z σ t).map φ = family w z (φ.comp σ) (φ ∘ t) := by
  unfold family load Machine.map
  congr 1
  · funext i j; exact MvPolynomial.map_eval₂Hom ..
  · funext v a; ext i j; exact MvPolynomial.map_eval₂Hom ..
lemma eval_polyMachine (σ : qbar →+* K) (t : Param w z → K) :
    (polyMachine w z).map (MvPolynomial.eval₂Hom σ t) = family w z σ t := by
  rw [polyMachine, map_family]
  congr 1 <;> ext <;> simp
public def pack (u : w.Param → K) (v : z.Param → K) (ctl : e.Control K) :
    Param w z → K
  | .move a => u a
  | .sample a => v a
  | .speed b a i => ctl.speed b a i
  | .pen i j => ctl.pen i j
lemma family_pack (σ : qbar →+* K) (u v ctl) :
    family w z σ (pack w z u v ctl) = load w z σ u v ctl := rfl
end Map
public structure Gauge (e : Layout) (R : Type) [CommRing R] where
  perm : Equiv.Perm e.Sector
  aff : e.Sector → AGL e.B R
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {R : Type} {inst : CommRing.{0} R} {x y : e.Gauge R}, Eq.{1} x.perm y.perm → Eq.{1} x.aff y.aff → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext_iff : ∀ {e : OAI.NumberTheory.Transcendence.Mobile.Layout} {R : Type} {inst : CommRing.{0} R} {x y : e.Gauge R}, Eq.{1} x y ↔ Eq.{1} x.perm y.perm ∧ Eq.{1} x.aff y.aff := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.ext _h0 _h1⟩
public def reg : AGL e.B R →* Matrix e.MonIdx e.MonIdx R where
  toFun f := affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0)
  map_one' := by simp
  map_mul' f g := by
    simp [affMat_mul, AGL.act, fromBlocks_multiply, fromBlocks_mulVec, ← Sum.elim_add_add]
private lemma reg_apply (f : AGL e.B R) :
    reg f = affMat e.deg (fromBlocks f.lin.val 0 0 1) (Sum.elim f.offset 0) := rfl
lemma reg_point (f : AGL e.B R) (z μ) :
    reg f *ᵥ point z μ = point (f.act z) μ := by
  simp [reg_apply, point, affMat_mulVec_evalVec, fromBlocks_mulVec, ← Sum.elim_add_add, AGL.act]
lemma reg_linear (g : GL e.B R) :
    reg (AGL.linear g) = registerMat e g.val := by
  simp [reg_apply, registerMat]
lemma reg_shift (d : e.B → R) :
    reg (AGL.shift d) = shiftMat d := by
  simp [reg_apply, shiftMat]
namespace Gauge
variable (g h : e.Gauge R)
public instance : One (e.Gauge R) := ⟨⟨1, fun _ => 1⟩⟩
public instance : Mul (e.Gauge R) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun s => g.aff (h.perm s) * h.aff s⟩⟩
public instance : Inv (e.Gauge R) :=
  ⟨fun g => ⟨g.perm⁻¹, fun s => (g.aff (g.perm⁻¹ s))⁻¹⟩⟩
@[simp] lemma perm_one : (1 : e.Gauge R).perm = 1 := rfl
@[simp] lemma aff_one (s) : (1 : e.Gauge R).aff s = 1 := rfl
@[simp] lemma perm_mul : (g * h).perm = g.perm * h.perm := rfl
@[simp] lemma aff_mul (s) : (g * h).aff s = g.aff (h.perm s) * h.aff s := rfl
@[simp] lemma perm_inv : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] lemma aff_inv (s) : g⁻¹.aff s = (g.aff (g.perm⁻¹ s))⁻¹ := rfl
public instance : Group (e.Gauge R) where
  mul_assoc g h k := Gauge.ext (mul_assoc ..) (by funext s; simp [mul_assoc])
  one_mul g := Gauge.ext (by simp) (by funext s; simp)
  mul_one g := Gauge.ext (by simp) (by funext s; simp)
  inv_mul_cancel g := Gauge.ext (by simp) (by funext s; simp)
section Representation
variable {V : Type} [Fintype V] [DecidableEq V] (ρ : AGL e.B R →* Matrix V V R)
public def repr : e.Gauge R →* Matrix (e.Sector × V) (e.Sector × V) R where
  toFun g := routed g.perm (fun s => ρ (g.aff s))
  map_one' := by simp [routed_one]
  map_mul' g h := by simp [routed_mul_routed]
lemma repr_def : repr ρ g = routed g.perm (fun s => ρ (g.aff s)) := rfl
end Representation
public def mat (g : e.Gauge R) : Matrix e.Full e.Full R := repr reg g
lemma mat_def : g.mat = routed g.perm (fun s => reg (g.aff s)) := rfl
@[simp] lemma mat_one : (1 : e.Gauge R).mat = 1 := _root_.map_one _
lemma mat_mul : (g * h).mat = g.mat * h.mat := _root_.map_mul _ _ _
@[simp] lemma mat_inv_mul : g⁻¹.mat * g.mat = 1 := by rw [← mat_mul]; simp
@[simp] lemma mat_mul_inv : g.mat * g⁻¹.mat = 1 := by rw [← mat_mul]; simp
end Gauge
public abbrev FullMat (e : Layout) (R : Type) := Matrix e.Full e.Full R
section Twist
variable (g h : e.Gauge R) (A : e.FullMat R)
public def twist : e.FullMat R := g.mat * A * h⁻¹.mat
lemma twist_twist (g' h') :
    twist g h (twist g' h' A) = twist (g * g') (h * h') A := by
  simp [twist, Gauge.mat_mul, mul_assoc]
@[simp] lemma twist_id : twist 1 1 A = A := by simp [twist]
@[simp] lemma twist_cancel : twist g⁻¹ h⁻¹ (twist g h A) = A := by simp [twist_twist]
@[simp] lemma twist_one : twist g g 1 = 1 := by simp [twist]
lemma twist_mul (B : e.FullMat R) (k) :
    twist g h (A * B) = twist g k A * twist k h B := by
  simp only [twist, ← mul_assoc]
  rw [mul_assoc _ k⁻¹.mat k.mat, Gauge.mat_inv_mul, mul_one]
lemma blk_twist (s t) :
    blk (twist g h A) (g.perm s) (h.perm t) =
      reg (g.aff s) * blk A s t * reg (h.aff t)⁻¹ := by
  simp [twist, Gauge.mat_def, blk_mul_routed, blk_routed_mul]
public def MatchAt (B : e.FullMat R) (t : e.Sector) : Prop :=
  ∀ s, reg (g.aff s) * blk A s t =
    blk B (g.perm s) (h.perm t) * reg (h.aff t)
variable {g h A} {B : e.FullMat R} {t : e.Sector}
lemma MatchAt.twist_eq (hm : MatchAt g h A B t) (s) :
    blk (twist g h A) s (h.perm t) = blk B s (h.perm t) := by
  obtain ⟨s, rfl⟩ := g.perm.surjective s
  rw [blk_twist, hm, mul_assoc, ← _root_.map_mul]
  simp
lemma twist_eq_of_match (hm : ∀ t, MatchAt g h A B t) : twist g h A = B := by
  apply blk_ext; intro s t
  obtain ⟨t, rfl⟩ := h.perm.surjective t
  exact (hm t).twist_eq s
lemma match_routed {P Q : e.Sector → Matrix e.MonIdx e.MonIdx R}
    {p q : Equiv.Perm e.Sector}
    (hp : g.perm (p t) = q (h.perm t))
    (hm : reg (g.aff (p t)) * P t = Q (h.perm t) * reg (h.aff t)) :
    MatchAt g h (routed p P) (routed q Q) t := by
  intro s
  rw [blk_routed, blk_routed, ← hp]
  by_cases hst : s = p t
  · subst s; simpa using hm
  · simp [hst]
end Twist
public abbrev Dress (e : Layout) (R : Type) [CommRing R] := Bool → e.Gauge R
public def worn (g : e.Dress R) (ops : e.Inst → e.FullMat R) (a : e.Inst) : e.FullMat R :=
  twist (g a.dst) (g a.src) (ops a)
lemma worn_worn (g h : e.Dress R) (ops) :
    worn g (worn h ops) = worn (g * h) ops :=
  funext fun _ => twist_twist ..
@[simp] lemma worn_id (ops : e.Inst → e.FullMat R) : worn 1 ops = ops :=
  funext fun _ => twist_id _
lemma Walk.twist_prod {v w} {li : List e.Inst} (h : Walk v w li)
    (g : e.Dress R) (ops) :
    twist (g w) (g v) (li.map ops).prod = (li.map (worn g ops)).prod := by
  induction h with
  | nil => exact twist_one _
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [twist_mul _ _ _ _ (g a.src), ih]
    rfl
lemma twist_full (g : e.Dress R) (m : e.Machine R) :
    twist (g false) (g false) m.full = (e.recipe.map (worn g m.op)).prod :=
  walk_recipe.twist_prod ..
public abbrev MoveMat (e : Layout) (R : Type) := Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
public def moveGauge (D : GL e.B R) : e.MoveMat R :=
  (1 : Matrix e.J e.J R) ⊗ₖ registerMat e D.val
lemma moveGauge_def (D : GL e.B R) :
    moveGauge D = routed 1 (fun _ => reg (AGL.linear D)) := by
  rw [moveGauge, kron_as_routed, reg_linear]
lemma moveGauge_mul (D E : GL e.B R) :
    moveGauge (D * E) = moveGauge D * moveGauge E := by
  simp [moveGauge_def, routed_mul_routed]
@[simp] lemma moveGauge_one : moveGauge (1 : GL e.B R) = 1 := by
  simp [moveGauge_def, routed_one]
public def pushMove (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (v : Bool)
    (A : e.MoveMat R) : e.MoveMat R :=
  reindexed p⁻¹ v (moveGauge (D (!v)) * A * moveGauge (D v)⁻¹)
omit [CommRing R] in
lemma reindexed_round (p : Bool → Equiv.Perm e.J) (v) (A : e.MoveMat R) :
    reindexed p v (reindexed p⁻¹ v A) = A := by
  ext; simp [reindexed]
lemma pushMove_comm (p D v) (A : e.MoveMat R) :
    moveGauge (D (!v)) * A = reindexed p v (pushMove p D v A) * moveGauge (D v) := by
  rw [pushMove, reindexed_round, mul_assoc, ← moveGauge_mul]
  simp
public def Control.push (ctl : e.Control R) (D : GL e.B R) : e.Control R :=
  { ctl with pen := D.val * ctl.pen }
@[simp] lemma Control.push_one (ctl : e.Control R) : ctl.push 1 = ctl := by
  simp [push]
public structure Alignment (m m' : e.Machine R) (p : Bool → Equiv.Perm e.J)
    (D : Bool → GL e.B R) (g g' h : GL e.B e.Z) : Prop where
  base i : m'.handle false (p false i) * h = g * m.handle false i
  probe i : m'.handle true (p true i) * h = g' * m.handle true i
  finite_obs (x) : (g'.val *ᵥ x) m'.r = x m.r
  obs (x) : ((D true).val *ᵥ x) m'.r = x m.r
  label s : m'.tagLabel s = g.val *ᵥ m.tagLabel s
  eta s : m'.η s = (D false).val *ᵥ m.η s
  ctl : m'.ctl = m.ctl.push (D false)
  step v a : moveGauge (D (!v)) * m.move v a =
    reindexed p v (m'.move v a) * moveGauge (D v)
namespace Alignment
variable (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R)
  (g h : GL e.B e.Z)
public def rename (i : e.Slot) : e.Slot :=
  { i with u := h.val *ᵥ i.u
           S := h.val * i.S * g⁻¹.val }
lemma rename_cancel (i) : rename g⁻¹ h⁻¹ (rename g h i) = i := by
  simp [rename, ← Matrix.mul_assoc]
public def slotPerm : Equiv.Perm e.Slot where
  toFun := rename g h
  invFun := rename g⁻¹ h⁻¹
  left_inv := rename_cancel g h
  right_inv i := by simpa using rename_cancel g⁻¹ h⁻¹ i
public def change (v : Bool) : Equiv.Perm e.Sector :=
  (slotPerm g h).prodCongr (p v)
public def dress : e.Dress R :=
  fun v => ⟨change p g h v, fun _ => AGL.linear (D v)⟩
@[simp] lemma change_fst (v s) : (change p g h v s).1 = slotPerm g h s.1 := rfl
@[simp] lemma change_snd (v s) : (change p g h v s).2 = p v s.2 := rfl
@[simp] lemma perm_dress (v) : (dress p D g h v).perm = change p g h v := rfl
@[simp] lemma aff_dress (v s) : (dress p D g h v).aff s = AGL.linear (D v) := rfl
section
variable {p D g h} {g' : GL e.B e.Z} {m m' : e.Machine R}
    (a : Alignment m m' p D g g' h)
include a
lemma carry (b i s) : m'.scanCarry b i (change p g h true s) = m.scanCarry b i s := by
  have hs : m'.position true (change p g h true s) = g'.val *ᵥ m.position true s := by
    change (m'.handle true (p true s.2)).val *ᵥ (h.val *ᵥ _) = g'.val *ᵥ (_ *ᵥ _)
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun x : GL e.B e.Z => x.val *ᵥ _) (a.probe s.2)
  rw [Machine.scanCarry, hs, a.finite_obs]
  rfl
lemma pulse (b s) :
    change p g h false (m.pulsePerm b s) = m'.pulsePerm b (change p g h false s) := by
  let f := (m.handle false s.2)⁻¹
  let q := (m'.handle false (p false s.2))⁻¹
  have h1 : h * f = q * g := by
    unfold f
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]
    exact (inv_mul_eq_iff_eq_mul.mpr (a.base s.2).symm).symm
  have h1' : h.val * f.val = q.val * g.val := congrArg Units.val h1
  refine Prod.ext (Slot.ext rfl ?_ ?_ rfl) rfl
  · rw [Machine.pulsePerm_u]
    change h.val *ᵥ (s.1.u + signed b (f.val *ᵥ m.tagLabel s.1.tag)) =
      h.val *ᵥ s.1.u + signed b (q.val *ᵥ m'.tagLabel s.1.tag)
    rw [a.label, signed_mulVec, signed_mulVec, signed_mulVec,
      mulVec_add, mulVec_mulVec, h1', mulVec_mulVec]
  · rw [Machine.pulsePerm_S]
    change h.val * (s.1.S + signed b f.val) * g⁻¹.val =
      h.val * s.1.S * g⁻¹.val + signed b q.val
    cases b <;> simp [mul_add, add_mul, h1']
lemma step_match (v i t) :
    MatchAt (dress p D g h (!v)) (dress p D g h v)
      (m.op (.step v i)) (m'.op (.step v i)) t := by
  intro s
  have h' := congrArg (fun A => blk A s.2 t.2) (a.step v i)
  simp only [Machine.op, blk_copied, aff_dress, perm_dress, change_fst, change_snd,
    EmbeddingLike.apply_eq_iff_eq]
  split
  · rw [moveGauge_def, moveGauge_def] at h'
    rw [show s.2 = (1 : Equiv.Perm e.J) s.2 from rfl, blk_routed_mul, blk_mul_routed] at h'
    exact h'
  · simp
end
lemma exact_op [Field K] [Infinite K]
    {m m' : e.Machine K} {p} {D} {g g' h} (a : Alignment m m' p D g g' h) :
    worn (dress p D g h) m.op = m'.op := by
  funext opcode
  apply twist_eq_of_match; intro t
  cases opcode with
  | step => exact a.step_match _ _ t
  | scan =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec, reg_point,
      Machine.scan_point, a.carry, a.ctl, AGL.act_linear, a.obs]
    rfl
  | pulse b =>
    rw [Machine.op, Machine.op]
    refine match_routed (a.pulse b t) ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, perm_dress, ← mulVec_mulVec,
      reg_point, shift_point, a.eta, signed_mulVec, AGL.act_linear, mulVec_add]
    rfl
  | write =>
    rw [Machine.op, Machine.op]
    refine match_routed rfl ?_
    apply point_ext; intro z μ
    simp only [Inst.dst, Inst.src, aff_dress, ← mulVec_mulVec, reg_point,
      write_point, a.ctl, Control.push, AGL.act_linear, mulVec_add]
end Alignment
public def remarked (w : e.WorldData) (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z)
    (u : w.Param → ℂ) (v : z.Param → ℂ) (ctl : e.Control ℂ) : e.Machine ℂ :=
  { load w z (conjHom σ) u v ctl with
    tagLabel := fun s => g.val *ᵥ z.label s
    move := w.atPlace refHom u }
lemma remark_op {w : e.WorldData} {σ g} (hr : w.Remarks σ g)
    (z : e.SampleData) {u} (hu : UnitBound u) (v ctl) :
    ∃ (u' : w.Param → ℂ) (G : e.Dress ℂ), UnitBound u' ∧ (∀ b s, (G b).aff s = 1) ∧
      worn G (load w z (conjHom σ) u v ctl).op = (remarked w z σ g u' v ctl).op := by
  obtain ⟨p, ⟨g', h, hb, hp, ho⟩, hr⟩ := hr
  obtain ⟨u', hu', hr⟩ := hr u hu
  refine ⟨u', Alignment.dress p 1 g h, hu', by simp, Alignment.exact_op (g' := g') ?_⟩
  refine ⟨hb, hp, ho, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load]
  · simp [remarked, load, hr]
public def Machine.cross (m : e.Machine R) (w' : e.WorldData)
    (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (g : GL e.B e.Z) : e.Machine R where
  tagLabel s := g.val *ᵥ m.tagLabel s
  handle := w'.handle
  r := w'.r
  η s := (D false).val *ᵥ m.η s
  move v i := pushMove p D v (m.move v i)
  ctl := m.ctl.push (D false)
lemma cross_op [Field K] [Infinite K] {w w' : e.WorldData} {p g}
    (hm : HandleMatch w w' g p) {D : Bool → GL e.B K}
    (ho : ∀ x, ((D true).val *ᵥ x) w'.r = x w.r)
    (z : e.SampleData) (σ u v ctl) :
    let m := load w z σ u v ctl
    ∃ G : e.Dress K, (∀ b s, (G b).aff s = AGL.linear (D b)) ∧
      worn G m.op = (m.cross w' p D g).op := by
  obtain ⟨g', h, hb, hp, hr⟩ := hm
  exact ⟨Alignment.dress p D g h, fun _ _ => rfl,
    Alignment.exact_op (g' := g') ⟨hb, hp, hr, ho, fun _ => rfl, fun _ => rfl, rfl,
      fun _ _ => pushMove_comm ..⟩⟩
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox Mobile.Layout
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n m p A : ℕ} {J : Type} [DecidableEq J] [Fintype J]
    (D : Deck K ι n)
structure Station where
  P : GL ι ℂ
  gal : GK K → Equiv.Perm D.H
def Deck.terminal (V : Vertex K ι) : Station D := ⟨V.P, D.gal⟩
abbrev Cmd := AGL ι ℤ × Equiv.Perm D.H
def Deck.shift (v : ι → ℤ) : Cmd D := (AGL.shift v, D.move v)
variable {D}
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (z y x : Station D) (V : Vertex K ι)
def relative (g : AGL ι ℤ) : AGL ι ℂ :=
  AGL.linear y.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear x.P)⁻¹
lemma relative_mul (g f : AGL ι ℤ) :
    relative z y g * relative y x f = relative z x (g * f) := by
  simp [relative, mul_assoc]
lemma relative_one : relative x x 1 = 1 := by simp [relative]
lemma relative_terminal (g : AGL ι ℤ) :
    relative (D.terminal V) (D.terminal V) g = V.dR g := rfl
def aimed (m : ℕ) (w : Cmd D) : Matrix (D.State m J) (D.State m J) ℂ :=
  routed (Equiv.prodCongr w.2 1) fun _ => ρ (relative y x w.1)
lemma aimed_mul (w v : Cmd D) :
    aimed ρ z y m w * aimed ρ y x m v = aimed ρ z x m (w * v) := by
  rw [aimed, aimed, routed_mul_routed, ← map_mul, relative_mul]
  rfl
lemma aimed_one : aimed ρ x x m 1 = 1 := by
  rw [aimed, Prod.fst_one, relative_one, map_one]
  exact routed_one
lemma aimed_apply (w : Cmd D) (h' b' j' h b j) :
    aimed ρ y x m w ((h', b'), j') ((h, b), j) =
      if h' = w.2 h ∧ b' = b then ρ (relative y x w.1) j' j else 0 := by
  simp [aimed, routed]
lemma aimed_shift (v : ι → ℤ) :
    aimed ρ (D.terminal V) (D.terminal V) m (D.shift v) = D.ideal V ρ m v := by
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rw [aimed_apply]
  rfl
def Station.galIndex (σ : GK K) : Equiv.Perm (D.State m J) :=
  Equiv.prodCongr (Equiv.prodCongr (x.gal σ) 1) 1
def Covariant (M : Matrix (D.State m J) (D.State m J) qbar) : Prop :=
  ∀ (σ : GK K) i j, (σ : GQ) (M i j) =
    M (y.galIndex σ i) (x.galIndex σ j)
def Localized (B : ℕ) (M : Matrix (D.State m J) (D.State m J) ℂ) : Prop :=
  ∀ a b, ∃ t : ℂ, (t ≠ 0 → D.center B a.1 = D.center B b.1) ∧
    blk M a b = t • ρ (relative y x (D.tile B a.1 * (D.tile B b.1)⁻¹))
omit [Fintype J] in
lemma Covariant.one :
    Covariant x x (1 : Matrix (D.State m J) (D.State m J) qbar) := by
  intro σ i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma Localized.one (B : ℕ) :
    Localized ρ x x B (1 : Matrix (D.State m J) (D.State m J) ℂ) := by
  intro a b
  rw [blk_one]
  split
  · subst b
    exact ⟨1, fun _ => rfl, by simp [relative_one]⟩
  · exact ⟨0, by simp⟩
variable {ρ z y x V} {B : ℕ}
omit [DecidableEq J] in
lemma Covariant.mul {M N : Matrix (D.State m J) (D.State m J) qbar}
    (hM : Covariant z y M) (hN : Covariant y x N) :
    Covariant z x (M * N) := by
  intro σ i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  exact Fintype.sum_equiv (y.galIndex σ) _ _ fun k => by rw [map_mul, hM, hN]
lemma Localized.mul {M N : Matrix (D.State m J) (D.State m J) ℂ}
    (hM : Localized ρ z y B M) (hN : Localized ρ y x B N) :
    Localized ρ z x B (M * N) := by
  intro a b
  choose t ht ht' using hM a
  choose u hu hu' using fun c => hN c b
  refine ⟨∑ c, t c * u c, fun h => ?_, ?_⟩
  · obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ht c (left_ne_zero_of_mul hc)).trans (hu c (right_ne_zero_of_mul hc))
  · rw [blk_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ht', hu', smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul, relative_mul]
    simp [mul_assoc]
omit [DecidableEq J] [Fintype J] in
lemma Covariant.invariant {M : Matrix (D.State m J) (D.State m J) qbar}
    (h : Covariant (D.terminal V) (D.terminal V) M) : D.Invariant M :=
  fun σ h' b' j' k b j => h σ ((h', b'), j') ((k, b), j)
lemma Localized.localizes {M : Matrix (D.State m J) (D.State m J) ℂ}
    (h : Localized ρ (D.terminal V) (D.terminal V) B M) :
    D.Localizes V ρ B M := by
  intro h' b' k b
  obtain ⟨t, ht, h⟩ := h (h', b') (k, b)
  exact ⟨t, ht, fun j' j => congrFun (congrFun h j') j⟩
structure Engine (V : Vertex K ι) (D : Deck K ι n)
    (ρ : AGL ι ℂ →* Matrix J J ℂ) (p A m : ℕ) (H : ℝ) : Prop where
  p_one : 1 ≤ p
  m_one : 1 ≤ m
  cost : m ≤ H
  dim : Real.log (Fintype.card (D.State m J)) + 2 ≤ m
  move_add : ∀ u v, D.move (u + v) = D.move u * D.move v
namespace Engine
variable {H : ℝ} (e : Engine V D ρ p A m H)
def Run (_e : Engine V D ρ p A m H) (l : ℕ) (y x : Station D) (w : Cube ι A → Cmd D) : Prop :=
  ∃ M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar,
    (∀ a, Covariant y x (M a)) ∧
    MatHeight (l * H) M ∧
    (∀ a, MatSmall ((l : ℝ) * m) ((M a).map qbar.val)) ∧
    (∀ a, Near 0 ((l : ℝ) * m - (p : ℝ) * m)
      ((M a).map qbar.val) (aimed ρ y x m (w a))) ∧
    ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((l : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B))
          ((l : ℝ) * m - (p : ℝ) * B * m) ((M a).map qbar.val) L
lemma atom {w : Cube ι A → Cmd D}
    (M : Cube ι A → Matrix (D.State m J) (D.State m J) qbar)
    (cov : ∀ a, Covariant y x (M a))
    (ht : MatHeight H M)
    (size : ∀ a, MatSmall ((m : ℝ) - 1) (ρ (relative y x (w a).1)))
    (ref : ∀ a, MatSmall (-((p : ℝ) * m))
      ((M a).map qbar.val - aimed ρ y x m (w a)))
    (loc : ∀ a {B : ℕ}, 2 ≤ B → B ≤ A → (∀ i, (a.1 i).natAbs ≤ B) →
      ∃ L, Localized ρ y x B L ∧
        Near ((Fintype.card (D.State m J) : ℝ) / ((p : ℝ) * B))
          (-((p : ℝ) * B * m)) ((M a).map qbar.val) L) :
    e.Run 1 y x w := by
  refine ⟨M, cov, by simpa, ?_, ?_, ?_⟩
  · intro a
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    have h : MatSmall ((m : ℝ) - 1) (aimed ρ y x m (w a)) := by
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
      rw [aimed_apply]
      split
      · exact size _ _ _
      · rw [norm_zero]; positivity
    have hh := (ref a).add h
    rw [sub_add_cancel, max_eq_right] at hh
    · simpa using hh
    · exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr hm)
  · intro a
    exact (ref a).near.mono le_rfl (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))
  · intro a B hb hba ha
    obtain ⟨L, h, h'⟩ := loc a hb hba ha
    exact ⟨L, h, h'.mono (by simp)
      (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (by positivity))⟩
lemma idle (x : Station D) : e.Run 0 x x (fun _ => 1) := by
  refine ⟨fun _ => 1, fun _ => .one _, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Nat.cast_zero, zero_mul]
  · exact MatHeight.one
  all_goals intro a; rw [Matrix.map_one _ (map_zero _) (map_one _)]
  · exact MatSmall.one
  · rw [aimed_one]
    exact Near.refl _ _
  · intro B _ _ _
    rw [zero_div]
    exact ⟨_, .one _ _ _, Near.refl _ _⟩
variable {e} {l r : ℕ}
lemma Run.mul {w v : Cube ι A → Cmd D}
    (h : e.Run l z y w) (h' : e.Run r y x v) :
    e.Run (l + r + 1) z x (fun a => w a * v a) := by
  obtain ⟨M, cm, hm, sm, rm, lm⟩ := h
  obtain ⟨N, cn, hn, sn, rn, ln⟩ := h'
  refine ⟨fun a => M a * N a, fun a => (cm a).mul (cn a), ?_, ?_, ?_, ?_⟩
  · exact (hm.mul hn).mono (by push_cast; linarith only [e.cost, e.dim])
  all_goals intro a; rw [Matrix.map_mul]
  · exact ((sm a).mul (sn a)).mono (by push_cast; linarith only [e.dim])
  · rw [← aimed_mul ρ z y x]
    exact ((rm a).mul_precision (rn a) (sm a) (sn a) (by positivity)).mono
      (by simp) (by push_cast; linarith only [e.dim])
  · intro B hb hba ha
    obtain ⟨L, hL, hL'⟩ := lm a hb hba ha
    obtain ⟨R, hR, hR'⟩ := ln a hb hba ha
    refine ⟨_, hL.mul hR, (hL'.mul_precision hR' (sm a) (sn a) (by positivity)).mono ?_ ?_⟩
    · rw [← add_div, ← add_mul]
      push_cast
      gcongr 2
      exact le_add_of_nonneg_right zero_le_one
    · push_cast
      linarith only [e.dim]
def Shifts (e : Engine V D ρ p A m H) (l : ℕ) (u : Cube ι A → ι → ℤ) : Prop :=
  e.Run l (D.terminal V) (D.terminal V) (fun a => D.shift (u a))
lemma Shifts.zero : e.Shifts 0 (fun _ => 0) := by
  unfold Shifts
  have h : D.move 0 = 1 := by simpa using (e.move_add 0 0).symm
  have h' : D.shift 0 = 1 := Prod.ext (by simp [Deck.shift]) h
  simpa only [h'] using e.idle (D.terminal V)
lemma Shifts.add {u v : Cube ι A → ι → ℤ}
    (hu : e.Shifts l u) (hv : e.Shifts r v) :
    e.Shifts (l + r + 1) (fun a => u a + v a) := by
  have h (a b) : D.shift (a + b) = D.shift a * D.shift b :=
    Prod.ext (AGL.shift_add _ _) (e.move_add _ _)
  unfold Shifts
  simp_rw [h]
  exact Run.mul hu hv
lemma shifts_sum {I : Type*} [Fintype I] {u : I → Cube ι A → ι → ℤ}
    (hu : ∀ i, e.Shifts l (u i)) :
    e.Shifts ((l + 1) * Fintype.card I) (fun a => ∑ i, u i a) := by
  classical
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using (Shifts.zero (e := e))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    convert (hu i).add ih using 1
    ring
lemma gate {k c d : ℕ} (shift : e.Shifts l (fun a => a.1))
    (hp : l + k + 1 ≤ p) (hc : l * H ≤ c * m * Real.log ((n : ℝ) * d * A)) :
    Nonempty (Gate V D ρ k c A d m) := by
  obtain ⟨M, cov, ht, -, ref, loc⟩ := shift
  refine ⟨⟨M, fun a => (cov a).invariant, ht.affineHeight_le.trans hc, ?_, ?_⟩⟩
  · intro a
    rw [← aimed_shift]
    refine (ref a).small.mono ?_
    rw [← neg_mul, ← sub_mul]
    gcongr
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
    exact_mod_cast show l + k ≤ p by omega
  · intro a B hb hba ha
    obtain ⟨L, hL, hL'⟩ := loc a hb hba ha
    have hp0 : (0 : ℝ) < p := by exact_mod_cast e.p_one
    refine ⟨L, hL.localizes, hL'.mono ?_ ?_⟩
    · calc
        _ ≤ (p : ℝ) * Fintype.card (D.State m J) / ((p : ℝ) * B) := by
          gcongr
          omega
        _ = _ := mul_div_mul_left _ _ hp0.ne'
    · rw [← neg_mul, ← sub_mul]
      gcongr
      rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
      norm_cast
      calc
        l + B ≤ (l + 1) * B := by
          rw [add_mul, one_mul]
          gcongr
          exact Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ p * B := by gcongr; omega
end Engine
end OAI.NumberTheory.Transcendence.Drive
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
variable {n d A c m : ℕ}
structure Scale (n d A c m : ℕ) : Prop where
  n_ge : 2 ≤ n
  d_ge : 2 ≤ d
  a_ge : 2 ≤ A
  c_ge : 2 ≤ c
  m_ge : (n * d * A)^c ≤ m
def budget (n d A c m : ℕ) : ℝ := c * m * Real.log ((n : ℝ) * d * A)
lemma two_pow_expand (p : ℕ) {x : ℕ} (hx : 2 ≤ x) : p * x ≤ x^(p+1) := by
  rw [pow_succ]
  gcongr
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hx _)
lemma exp_expand {x y p c C : ℕ} (hx : 1 ≤ x) (hy : y ≤ x^p) (hc : p * c ≤ C) :
    y^c ≤ x^C := calc
  _ ≤ (x^p)^c := Nat.pow_le_pow_left hy _
  _ = x^(p*c) := (pow_mul ..).symm
  _ ≤ x^C := Nat.pow_le_pow_right hx hc
namespace Scale
variable (s : Scale n d A c m)
include s
lemma base : 8 ≤ n * d * A :=
  Nat.mul_le_mul (Nat.mul_le_mul s.n_ge s.d_ge) s.a_ge
lemma two : 2 ≤ n * d * A := le_trans (by decide) s.base
lemma one : 1 ≤ n * d * A := le_trans (by decide) s.two
lemma log : 1 ≤ Real.log ((n : ℝ) * d * A) := by
  have h : (8 : ℝ) ≤ n * d * A := by exact_mod_cast s.base
  exact (Real.le_log_iff_exp_le (by positivity)).2 ((le_of_lt Real.exp_one_lt_three).trans
    (le_trans (by norm_num) h))
lemma cost : m ≤ budget n d A c m := by
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.c_ge)
  simpa [budget] using mul_le_mul (mul_le_mul_of_nonneg_right hc (show 0 ≤ (m : ℝ) by positivity))
    s.log zero_le_one (by positivity)
lemma sixtyfour : 64 ≤ m := by
  rw [show 64 = 8^2 by rfl]
  refine le_trans ?_ s.m_ge
  exact (Nat.pow_le_pow_left s.base _).trans (Nat.pow_le_pow_right s.one s.c_ge)
lemma room {t : ℕ} (ht : t + 1 ≤ c) : t * (n * d * A) ≤ m :=
  ((two_pow_expand t s.two).trans (Nat.pow_le_pow_right s.one ht)).trans s.m_ge
lemma shift_room {f : ℝ} {t : ℕ} (hf : f ≤ t) (ht : t + 2 ≤ c) :
    (d : ℝ) * (1 + f * A) ≤ m - 1 := by
  rw [le_sub_iff_add_le]
  calc
    _ ≤ (d : ℝ) * (1 + (t:ℝ) * A) + 1 := by gcongr
    _ ≤ _ := by
      norm_cast
      refine le_trans ?_ (s.room (t := t+1) ht)
      have h₁ : 1 ≤ d := le_trans (by decide) s.d_ge
      have h₂ : 1 ≤ n := le_trans (by decide) s.n_ge
      calc
        _ = d + 1 + t * (d*A) := by ring
        _ ≤ d * A + t * (d*A) := by
          gcongr 1
          exact (show d + 1 ≤ d * 2 by omega).trans (Nat.mul_le_mul_left _ s.a_ge)
        _ = (t+1) * (1*d*A) := by ring
        _ ≤ _ := by gcongr
lemma degree : 4 * d ≤ m := calc
  _ = 1 * (2*d*2) := by ring
  _ ≤ 1 * (n*d*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ s.n_ge) s.a_ge)
  _ ≤ m := s.room s.c_ge
lemma expand {y p C : ℕ} (hy : y ≤ (n*d*A)^p) (hc : p*C ≤ c) : y^C ≤ m :=
  (exp_expand s.one hy hc).trans s.m_ge
lemma pay {y : ℝ} {p C : ℕ} (hy0 : 0 < y)
    (hy : y ≤ ((n:ℝ)*d*A)^p) (hc : p*C ≤ c) :
    C * m * Real.log y ≤ budget n d A c m := calc
  _ ≤ C * m * (p * Real.log ((n:ℝ)*d*A)) :=
    mul_le_mul_of_nonneg_left (by simpa [Real.log_pow] using Real.log_le_log hy0 hy) (by positivity)
  _ = ((p:ℝ)*C) * m * Real.log ((n:ℝ)*d*A) := by ring
  _ ≤ _ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
      (zero_le_one.trans s.log)
lemma dim {h j : ℕ} (hh : h ≤ (n*A)^c) (hj : (j : ℝ) ≤ Real.exp d) :
    Real.log (↑(h*m*j : ℕ)) + 2 ≤ m := by
  have hm : (64 : ℝ) ≤ m := by exact_mod_cast s.sixtyfour
  have he : (m : ℝ) ≤ Real.exp ((m:ℝ)/4) := by
    rw [show (m:ℝ)/4 = m/8 + m/8 by ring, Real.exp_add]
    have h : (m:ℝ)/8 ≤ Real.exp ((m:ℝ)/8) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact le_trans (by nlinarith only [hm]) (mul_self_le_mul_self (by positivity) h)
  have hd : (d : ℝ) ≤ (m:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
    exact_mod_cast s.degree
  have hh' : h ≤ m :=
    hh.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge))) _).trans s.m_ge)
  rcases Nat.eq_zero_or_pos (h*m*j) with hz|hz
  · rw [hz, Nat.cast_zero, Real.log_zero]
    linarith only [hm]
  rw [← le_sub_iff_add_le, Real.log_le_iff_le_exp (by positivity)]
  push_cast
  calc
    _ ≤ Real.exp ((m:ℝ)/4) * Real.exp ((m:ℝ)/4) * Real.exp d :=
      mul_le_mul (mul_le_mul ((Nat.cast_le.mpr hh').trans he) he (by positivity) (by positivity))
        hj (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hd, hm]
end Scale
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {V : Vertex K ι} {D : Deck K ι n}
lemma Deck.Good.mono_cost [NeZero n] (h : D.Good V c A)
    (hA : 2 ≤ A) {c' : ℕ} (h' : c ≤ c') : D.Good V c' A := by
  have hn := NeZero.pos n
  exact { h with
    card := h.card.trans (Nat.pow_le_pow_right (by positivity) h')
    small := fun hB hBA i z => (h.small hB hBA i z).trans (Nat.pow_le_pow_right (by omega) h') }
lemma ready_of_runs {Q : Prop} (l : ℕ)
    (h : ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
     ∀ {n A : ℕ} [NeZero n], 2 ≤ n → 2 ≤ A → ∃ D : Deck K ι n,
       D.Good V c A ∧ (Q → D.threshold = 0) ∧
       ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
         {d m : ℕ}, Scale n d A c m → D.threshold ≤ m → SmallRep d ρ →
         ∀ e : Engine V D ρ p A m (budget n d A c m),
           e.Shifts l (fun a => a.1)) :
    V.Ready Q := by
  intro k
  let p := l + k + 1
  have hp : 1 ≤ p := Nat.zero_lt_succ _
  obtain ⟨c, hc, h⟩ := h p hp
  have hc' : c ≤ (l+1) * c := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨_, hc.trans hc', ?_⟩
  intro n A _ hn hA
  obtain ⟨D, hg, ht, hr⟩ := h hn hA
  refine ⟨D, hg.mono_cost hA hc', ht, ?_⟩
  intro J _ _ d m ρ hd hm ht' hρ
  have s : Scale n d A c m :=
    ⟨hn, hd, hA, hc, (Nat.pow_le_pow_right (by positivity) hc').trans hm⟩
  have e : Engine V D ρ p A m (budget n d A c m) := by
    refine ⟨hp, le_trans (by decide) s.sixtyfour, s.cost, ?_, hg.move_add⟩
    simpa only [Deck.State, Fintype.card_prod, Fintype.card_fin] using s.dim hg.card hρ.card
  refine Engine.gate (hr s ht' hρ e) le_rfl ?_
  push_cast
  rw [mul_assoc ((l:ℝ)+1), mul_assoc ((l:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ((Nat.cast_nonneg' m).trans s.cost)
end OAI.NumberTheory.Transcendence.Drive
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Function
section Orbit
variable {G X : Type*} [Group G] [MulAction G X]
def freeOrbitEquiv (h : ∀ x : X, Injective fun g : G => g • x) :
    X ≃ (MulAction.orbitRel.Quotient G X) × G :=
  (Equiv.ofBijective (fun p : (MulAction.orbitRel.Quotient G X) × G => p.2 • p.1.out) (by
    let q := Quotient.mk (MulAction.orbitRel G X)
    have hq (ω : (MulAction.orbitRel.Quotient G X)) (g : G) : q (g • ω.out) = ω :=
      (Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩).trans ω.out_eq
    constructor
    · rintro ⟨ω, g⟩ ⟨ω', g'⟩ he
      change g • ω.out = g' • ω'.out at he
      have : ω = ω' := by simpa only [hq] using congrArg q he
      subst ω'
      exact Prod.ext rfl (h ω.out he)
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (q x).out_eq.symm
      exact ⟨(q x, g), hg⟩)).symm
variable (h : ∀ x : X, Injective fun g : G => g • x)
theorem freeOrbitEquiv_symm_apply (p : (MulAction.orbitRel.Quotient G X) × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out := rfl
theorem freeOrbitEquiv_smul (g : G) (x : X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1, g * (freeOrbitEquiv h x).2) := by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply, freeOrbitEquiv_symm_apply, mul_smul, ← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]
end Orbit
namespace AGL
open Matrix
variable {ι α R S : Type*}
section Slot
variable [Preorder α]
def isSlot (b : ι → α) (i : ι) : Option ι → Prop
  | some j => b i < b j
  | none => True
structure Slot (b : ι → α) where
  i : ι
  j : Option ι
  h : isSlot b i j
theorem _root_.OAI.NumberTheory.Transcendence.AGL.Slot.ext.{_w0,_w1} : ∀ {ι : Type _w0} {α : Type _w1} {inst : Preorder.{_w1} α} {b : ι → α} {x y : OAI.NumberTheory.Transcendence.AGL.Slot.{_w0, _w1} b}, Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_w0, _w1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_w0, _w1} y) → Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_w0, _w1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_w0, _w1} y) → Eq.{_w0 + 1} x y := by intros; rename_i _x _y _h1 _h2; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.AGL.Slot.ext_iff.{_w0,_w1} : ∀ {ι : Type _w0} {α : Type _w1} {inst : Preorder.{_w1} α} {b : ι → α} {x y : OAI.NumberTheory.Transcendence.AGL.Slot.{_w0, _w1} b}, Eq.{_w0 + 1} x y ↔ Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_w0, _w1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.i.{_w0, _w1} y) ∧ Eq.{_w0 + 1} (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_w0, _w1} x) (OAI.NumberTheory.Transcendence.AGL.Slot.j.{_w0, _w1} y) := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1⟩; exact _root_.OAI.NumberTheory.Transcendence.AGL.Slot.ext _h0 _h1⟩
variable {b : ι → α}
theorem Slot.injective : Injective fun r : Slot b => (r.i, r.j) :=
  fun _ _ e => Slot.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
instance [Finite ι] : Finite (Slot b) := .of_injective _ Slot.injective
instance [Finite ι] : Fintype (Slot b) := .ofFinite _
theorem Slot.card_le [Fintype ι] (b : ι → α) :
    Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1) := by
  simpa using Fintype.card_le_of_injective _ (Slot.injective (b := b))
end Slot
variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]
def entry (g : AGL ι R) (i : ι) : Option ι → R
  | some j => g.lin.val i j
  | none => g.offset i
@[simp] theorem entry_some (g : AGL ι R) (i j : ι) : g.entry i (some j) = g.lin.val i j := rfl
@[simp] theorem entry_none (g : AGL ι R) (i : ι) : g.entry i none = g.offset i := rfl
theorem ext_entry {f g : AGL ι R} (h : ∀ i j, f.entry i j = g.entry i j) : f = g :=
  AGL.ext (Units.ext (Matrix.ext fun i j => h i j)) (funext fun i => h i none)
theorem entry_map (f : R →+* S) (g : AGL ι R) (i : ι) (j : Option ι) :
    (map f g).entry i j = f (g.entry i j) := by cases j <;> rfl
theorem entry_mul (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j = (∑ k, f.lin.val i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  cases j with
  | none => rw [if_pos rfl]; rfl
  | some _ => rw [if_neg (by simp), add_zero]; exact mul_apply ..
theorem entry_mul_sub (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j - g.entry i j = (∑ k, (f.lin.val - 1) i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  simp [sub_mul, Matrix.one_apply, Finset.sum_sub_distrib, entry_mul, add_sub_right_comm]
variable {b : ι → α}
def upper (b : ι → α) (R : Type*) [CommRing R] : Subgroup (AGL ι R) where
  carrier := {g | g.lin.val.BlockUnitriangular b}
  one_mem' := blockUnitriangular_one
  mul_mem' := BlockUnitriangular.mul
  inv_mem' := fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul
theorem mem_upper {g : AGL ι R} : g ∈ upper b R ↔ g.lin.val.BlockUnitriangular b := Iff.rfl
theorem shift_mem_upper (b : ι → α) (x : ι → R) : shift x ∈ upper b R := blockUnitriangular_one
theorem map_mem_upper {g : AGL ι R} (f : R →+* S) (hg : g ∈ upper b R) :
    map f g ∈ upper b S := (mem_upper.mp hg).map f
def mapUpper (b : ι → α) (f : R →+* S) : upper b R →* upper b S :=
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2
@[simp] theorem coe_mapUpper (f : R →+* S) (g : upper b R) :
    (mapUpper b f g : AGL ι S) = map f g := rfl
theorem entry_of_not_isSlot {g : AGL ι R} (hg : g ∈ upper b R) {i : ι} {j : Option ι}
    (h : ¬ isSlot b i j) : g.entry i j = (1 : AGL ι R).entry i j := by
  cases j with
  | some _ => exact mem_upper.mp hg h
  | none => exact (h trivial).elim
theorem bijective_slots :
    Bijective fun g : upper b R => fun s : Slot b => g.val.entry s.i s.j := by
  classical
  constructor
  · intro f g e
    refine Subtype.ext (ext_entry fun i j => ?_)
    by_cases h : isSlot b i j
    · exact congrFun e ⟨i, j, h⟩
    · rw [entry_of_not_isSlot f.2 h, entry_of_not_isSlot g.2 h]
  · intro v
    let M := Matrix.of fun i j : ι =>
      if h : b i < b j then v ⟨i, some j, h⟩ else (1 : Matrix ι ι R) i j
    have hM : M.BlockUnitriangular b := fun _ _ h => dif_neg h
    refine ⟨⟨⟨hM.isUnit.unit, fun i => v ⟨i, none, trivial⟩⟩, hM⟩, funext ?_⟩
    rintro ⟨i, _ | j, h⟩
    · rfl
    · exact dif_pos h
def upperEquiv (b : ι → α) (R : Type*) [CommRing R] :
    upper b R ≃ (Slot b → R) :=
  Equiv.ofBijective _ bijective_slots
theorem upperEquiv_symm_entry (v : Slot b → R) {i : ι} {j : Option ι} (h : isSlot b i j) :
    ((upperEquiv b R).symm v).val.entry i j = v ⟨i, j, h⟩ :=
  congrFun ((upperEquiv b R).apply_symm_apply v) ⟨i, j, h⟩
structure Tiling (b : ι → α) (V : ℕ) where
  w : ι → ℕ
  dvd (i : ι) : w i ∣ V
namespace Tiling
variable {V : ℕ} (T : Tiling b V)
omit [Fintype ι] [DecidableEq ι] [Preorder α] in
theorem pos [NeZero V] (i : ι) : 0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)
def Box (m : ι → ℕ) (g : AGL ι ℤ) : Prop :=
  ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j →
    m i ≤ g.entry i j ∧ g.entry i j + m i < T.w i
theorem box_zero {g : AGL ι ℤ} : T.Box 0 g ↔
    ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j → 0 ≤ g.entry i j ∧ g.entry i j < T.w i := by
  simp [Box]
theorem box_mono {g : AGL ι ℤ} {m m' : ι → ℕ} (h : m ≤ m') (hg : T.Box m' g) :
    T.Box m g := by
  intro i j hij
  have := hg hij
  have hm : m i ≤ m' i := h i
  omega
abbrev Fine := (s : Slot b) → Fin (T.w s.i)
abbrev Coarse := (s : Slot b) → Fin (V / T.w s.i)
def fine (x : T.Fine) : upper b ℤ :=
  (upperEquiv b ℤ).symm fun s => (x s).val
theorem fine_entry (x : T.Fine) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.fine x).val.entry i j = (x ⟨i, j, h⟩).val :=
  upperEquiv_symm_entry _ h
theorem fine_box (x : T.Fine) : T.Box 0 (T.fine x) := by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x ⟨i, j, h⟩).isLt⟩
theorem exists_fine (g : upper b ℤ) (hg : T.Box 0 g) : ∃ x, T.fine x = g := by
  rw [T.box_zero] at hg
  let x : T.Fine := fun s => ⟨(g.val.entry s.i s.j).toNat, by have := hg s.h; omega⟩
  refine ⟨x, bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)
def coarse (y : T.Coarse) : upper b (ZMod V) :=
  (upperEquiv b _).symm fun s => (y s).val * (T.w s.i : ZMod V)
theorem coarse_entry (y : T.Coarse) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.coarse y).val.entry i j = (y ⟨i, j, h⟩).val * (T.w i : ZMod V) :=
  upperEquiv_symm_entry _ h
def combine (p : T.Fine × T.Coarse) : upper b (ZMod V) :=
  mapUpper b (Int.castRingHom _) (T.fine p.1) * (T.coarse p.2)⁻¹
theorem combine_mul_coarse (p : T.Fine × T.Coarse) :
    (T.combine p).val * (T.coarse p.2).val =
      map (Int.castRingHom _) (T.fine p.1) := by
  simp [combine]
theorem digits_unique {w : ℕ} (hw : w ∣ V) {x x' : Fin w} {y y' : Fin (V/w)}
    (h : (x.val : ZMod V) - y.val * w = x'.val - y'.val * w) :
    x = x' ∧ y = y' := by
  have hx : (x.val : ZMod w) = x'.val := by
    simpa only [map_sub, map_mul, map_natCast, ZMod.natCast_self, mul_zero, sub_zero] using
      congrArg (ZMod.castHom hw (ZMod w)) h
  have he : x = x' := Fin.ext (by
    simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt x'.isLt] using
      congrArg ZMod.val hx)
  subst x'
  rw [sub_right_inj, ← Nat.cast_mul, ← Nat.cast_mul] at h
  have hw0 := x.pos
  have hy (y : Fin (V/w)) : y.val * w < V :=
    ((Nat.mul_lt_mul_right hw0).mpr y.isLt).trans_eq (Nat.div_mul_cancel hw)
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hy _), ZMod.val_natCast_of_lt (hy _)] at e
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_right hw0 e)⟩
theorem combine_inj_slot (p p' : T.Fine × T.Coarse)
    (hl : (T.combine p).val.lin = (T.combine p').val.lin)
    (j : Option ι)
    (ho : j = none → (T.combine p).val.offset = (T.combine p').val.offset)
    {i : ι} (hs : isSlot b i j) :
    p.1 ⟨i, j, hs⟩ = p'.1 ⟨i, j, hs⟩ ∧ p.2 ⟨i, j, hs⟩ = p'.2 ⟨i, j, hs⟩ := by
  have wf : WellFounded fun i j => b j < b i := by
    let := Preorder.lift b
    exact wellFounded_gt (α := ι)
  induction i using wf.induction with
  | h i ih =>
    have he : ((T.combine p).val * (T.coarse p.2).val).entry i j - (T.coarse p.2).val.entry i j =
        ((T.combine p').val * (T.coarse p'.2).val).entry i j - (T.coarse p'.2).val.entry i j := by
      rw [entry_mul_sub, entry_mul_sub, hl]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · by_cases hk : b i < b k
        · by_cases hkj : isSlot b k j
          · rw [coarse_entry _ _ hkj, coarse_entry _ _ hkj, (ih k hk hkj).2]
          · rw [entry_of_not_isSlot (T.coarse p.2).2 hkj,
              entry_of_not_isSlot (T.coarse p'.2).2 hkj]
        · rw [(mem_upper.mp (T.combine p').2).sub_one hk, zero_mul, zero_mul]
      · split_ifs with hj
        · rw [ho hj]
        · rfl
    apply digits_unique (T.dvd i)
    simpa only [combine_mul_coarse, entry_map, fine_entry _ _ hs,
      coarse_entry _ _ hs, map_natCast] using he
variable [NeZero V]
theorem bijective_combine : Bijective T.combine := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p p' e
    have h (s : Slot b) : p.1 s = p'.1 s ∧ p.2 s = p'.2 s :=
      T.combine_inj_slot p p' (by rw [e]) s.j (fun _ => by rw [e]) s.h
    exact Prod.ext (funext fun s => (h s).1) (funext fun s => (h s).2)
  · rw [Fintype.card_congr (upperEquiv b (ZMod V)), Fintype.card_prod]
    simp only [Fine, Coarse, Fintype.card_pi, Fintype.card_fin, ← Finset.prod_mul_distrib, ZMod.card]
    exact Finset.prod_congr rfl fun s _ => Nat.mul_div_cancel' (T.dvd _)
def pairEquiv : upper b (ZMod V) ≃ T.Fine × T.Coarse :=
  (Equiv.ofBijective _ T.bijective_combine).symm
def parts : AGL ι (ZMod V) ≃ (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse :=
  (freeOrbitEquiv fun _ _ _ h => Subtype.ext (mul_right_cancel h)).trans
    (Equiv.prodCongr (Equiv.refl _) T.pairEquiv)
theorem parts_symm (t : (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse) :
    T.parts.symm t = (T.combine t.2).val * t.1.out := rfl
theorem combine_parts_mul {u : AGL ι (ZMod V)} (hu : u ∈ upper b (ZMod V))
    (a : AGL ι (ZMod V)) :
    (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val := by
  let g : upper b (ZMod V) := ⟨u, hu⟩
  change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
  simp only [parts, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.symm_apply_apply]
  exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)
def tile (a : AGL ι (ZMod V)) : AGL ι ℤ :=
  T.fine (T.parts a).2.1
theorem tile_mem_upper (a : AGL ι (ZMod V)) : T.tile a ∈ upper b ℤ :=
  (T.fine _).2
theorem tile_box (a : AGL ι (ZMod V)) : T.Box 0 (T.tile a) :=
  T.fine_box _
theorem tile_entry (a : AGL ι (ZMod V)) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i, j, h⟩).val := T.fine_entry _ h
theorem lin_tile_eq {a a' : AGL ι (ZMod V)} (h : a.lin = a'.lin) :
    (T.tile a).lin = (T.tile a').lin := by
  have hl : (T.combine (T.parts a).2).val.lin = (T.combine (T.parts a').2).val.lin := by
    have he : a = shift (a.offset - a'.offset) * a' := AGL.ext (by simp [h]) (by simp)
    rw [he, T.combine_parts_mul (shift_mem_upper ..)]
    simp
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (T.tile a).entry i (some j) = (T.tile a').entry i (some j)
  by_cases hij : isSlot b i (some j)
  · rw [tile_entry _ _ hij, tile_entry _ _ hij, (T.combine_inj_slot _ _ hl _ (by simp) hij).1]
  · rw [entry_of_not_isSlot (T.tile_mem_upper a) hij,
      entry_of_not_isSlot (T.tile_mem_upper a') hij]
theorem tile_mul {a : AGL ι (ZMod V)} {g : AGL ι ℤ}
    (hg : g ∈ upper b ℤ) (hm : T.Box 0 (g * T.tile a)) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a := by
  let p := (T.parts a).2
  let g' : upper b ℤ := ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_fine (g' * T.fine p.1) hm
  have he : (T.parts (map (Int.castRingHom _) g * a)).2 = (x, p.2) := by
    apply T.bijective_combine.1
    apply Subtype.ext
    rw [T.combine_parts_mul (map_mem_upper _ hg)]
    simp only [combine, hx, map_mul, Subgroup.coe_mul, mul_assoc]
    rfl
  simp only [tile, he, hx]
  rfl
theorem entry_natAbs_tile (a : AGL ι (ZMod V)) (i : ι) (j : Option ι) :
    ((T.tile a).entry i j).natAbs ≤ T.w i := by
  by_cases h : isSlot b i j
  · have := T.box_zero.mp (T.tile_box a) h
    omega
  rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
  apply le_trans (b := 1) _ (T.pos i)
  cases j <;> simp [Matrix.one_apply]
  split <;> simp
def cost (g : AGL ι ℤ) (i : ι) : ℕ :=
  (∑ k, ((g.lin.val - 1) i k).natAbs * T.w k) + (g.offset i).natAbs
theorem entry_sub_natAbs_le (a : AGL ι (ZMod V)) (g : AGL ι ℤ) (i : ι) (j : Option ι) :
    ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i := by
  rw [entry_mul_sub]
  refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
  · split <;> simp
def Interior (m : ι → ℕ) (t : ℕ) (a : AGL ι (ZMod V)) : Prop :=
  T.Box (fun i => t * m i) (T.tile a)
theorem interior_mono {m : ι → ℕ} {t t' : ℕ} (ht : t ≤ t') {a : AGL ι (ZMod V)}
    (ha : T.Interior m t' a) : T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha
theorem interior_zero (m : ι → ℕ) (a : AGL ι (ZMod V)) : T.Interior m 0 a := by
  simpa only [Interior, zero_mul] using! T.tile_box a
theorem step {g : AGL ι ℤ} {m : ι → ℕ} (hg : g ∈ upper b ℤ) (hm : T.cost g ≤ m)
    {t : ℕ} {a : AGL ι (ZMod V)} (ha : T.Interior m (t+1) a) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a) := by
  have h : T.Box (fun i => t * m i) (g * T.tile a) := by
    intro i j hij
    have hbound := (T.entry_sub_natAbs_le a g i j).trans (hm i)
    have := ha hij
    simp only [add_mul, one_mul] at this ⊢
    omega
  have he := T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
  exact ⟨he, by simpa only [Interior, he]⟩
end Tiling
end AGL
def Rare {X : Type*} (A : ℕ) (p : X → Prop) : Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X
namespace Rare
variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}
theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h
theorem weaken (h : Rare A p) (hB : B ≤ A) : Rare B p :=
  (Nat.mul_le_mul_right _ hB).trans h
protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h
theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
theorem snd (h : Rare A p) (Y : Type*) : Rare A (fun z : Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)
theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)
protected theorem «exists» [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)
protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)
theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa
theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)
end Rare
namespace AGL.Tiling
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b : ι → α} {V : ℕ} [NeZero V] (T : Tiling b V)
theorem rare_not_interior {m : ι → ℕ} {t A : ℕ}
    (hm : ∀ i, A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
    Rare A (fun a => ¬ T.Interior m t a) := by
  have h : Rare A (fun f : T.Fine => ∃ s : Slot b,
      (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
    Rare.exists fun s => Rare.eval (Z := fun s : Slot b => Fin (T.w s.i))
      (y := s) (Rare.fin_boundary (hm s.i))
  refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
  unfold Interior Box at ha
  push Not at ha
  obtain ⟨i, j, hij, hbad⟩ := ha
  refine ⟨⟨i, j, hij⟩, ?_⟩
  rw [T.tile_entry _ hij] at hbad
  dsimp at *
  omega
open Matrix
structure Adequate (U H : ℕ) (m : ι → ℕ) : Prop where
  rare : Rare H (fun a => ¬ T.Interior m H a)
  cost_le : ∀ g : AGL ι ℤ, g ∈ upper b ℤ →
    (∀ i j, (g.lin.val i j).natAbs ≤ H) → (∀ i, (g.offset i).natAbs ≤ U * H) → T.cost g ≤ m
def stride (d C : ℕ) : ℕ :=
  C + C + C + d * (d+1) * 2 * (d+1)
def exponent (d C : ℕ) : ℕ :=
  stride d C * d
theorem exists_adequate (b : ι → α) (C U : ℕ) {A : ℕ} (hA : 2 ≤ A)
    (hV : U * A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate U (A ^ C) m ∧
      (∀ i, T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i, (∀ j, ¬ b j < b i) → T.w i = U * A ^ exponent (Fintype.card ι) C) := by
  let d := Fintype.card ι
  let H := A ^ C
  let B := A ^ stride d C
  have hB : 0 < B := Nat.pow_pos (by omega)
  have he : A ^ exponent (Fintype.card ι) C = B ^ d := pow_mul ..
  rw [he] at hV ⊢
  let k i := d - blockDepth b i
  have hk i : k i ≤ d := Nat.sub_le ..
  let T : Tiling b V := {
    w := fun i => U * B ^ k i
    dvd := fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
  let v i := U * B ^ (k i - 1)
  have hw i : T.w i = v i * B := by
    have hk1 : 1 ≤ k i := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
    simp only [T, v, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
  let m i := (d+1) * (H * v i)
  refine ⟨T, m, ⟨?_, ?_⟩, fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)), ?_⟩
  · apply T.rare_not_interior
    intro i
    rw [hw]
    calc
      _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))) := by
        unfold m H
        ac_rfl
      _ ≤ v i * B := by
        simp only [B, stride, pow_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
  · intro g hg hl ho i
    change T.cost g i ≤ (d+1) * (H * v i)
    rw [add_mul, one_mul]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
      by_cases hij : b i < b j
      · rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hij.ne), sub_zero]
        have hkij : k j ≤ k i - 1 := by
          have := blockDepth_lt hij
          unfold k
          omega
        exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
      · rw [(mem_upper.mp hg).sub_one hij]
        simp
    · rw [mul_comm H]
      have hvi : U ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
      exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
  · intro i hi
    have he' : blockDepth b i = 0 := by simp [blockDepth, hi]
    simp [T, k, he']
theorem shift_tile (z : ι → ZMod V) (hw : ∀ i, z i ≠ 0 → T.w i = V)
    (a : AGL ι (ZMod V)) :
    ∃ y : ι → ℤ, (∀ i, z i = 0 → y i = 0) ∧ (∀ i, (y i).natAbs ≤ V) ∧
      T.tile (shift z * a) = shift y * T.tile a := by
  let o := (T.tile a).offset
  let y i := if z i = 0 then 0 else ((z i + (o i : ZMod V)).val : ℤ) - o i
  have hm : map (Int.castRingHom _) (shift y) = shift z := by
    rw [map_shift]; congr 1; funext i
    by_cases h : z i = 0 <;> simp [y, h]
  have ho (i : ι) : 0 ≤ o i ∧ o i < T.w i :=
    T.box_zero.mp (T.tile_box a) (j := none) trivial
  have hy (i : ι) : 0 ≤ o i + y i ∧ o i + y i < T.w i := by
    by_cases h : z i = 0
    · simpa [y, h] using ho i
    have := (z i + (o i : ZMod V)).val_lt
    simp only [y, if_neg h, hw i h]
    omega
  refine ⟨y, fun _ h => if_pos h, fun i => ?_, ?_⟩
  · have := Nat.le_of_dvd (NeZero.pos V) (T.dvd i)
    have := ho i; have := hy i; omega
  · rw [← hm]
    apply T.tile_mul (shift_mem_upper ..)
    rw [T.box_zero]
    rintro i (_ | j) hij
    · simpa using hy i
    · simpa using T.box_zero.mp (T.tile_box a) hij
end AGL.Tiling
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ}
theorem int_natAbs_det_bound (M : Matrix ι ι ℤ) (h : ∀ i j, (M i j).natAbs ≤ W) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  rw [det_apply', ← Fintype.card_perm]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  change f _ ≤ _
  rw [map_prod]
  exact Finset.prod_le_pow_card _ _ _ fun _ _ => h _ _
theorem int_natAbs_inv_mulVec_bound (g : GL ι ℤ) (hg : ∀ i j, (g.val i j).natAbs ≤ W)
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ W) (i : ι) :
    ((g⁻¹.val *ᵥ b) i).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have he : g.val.adjugate = g.val.det • g⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
  have hd : g.val.det.natAbs = 1 := Int.units_natAbs (GeneralLinearGroup.det g)
  have h : ∀ j k, ((g.val.updateCol i b) j k).natAbs ≤ W := by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact hg _ _
  have := int_natAbs_det_bound _ h
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, he, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Int.natAbs_mul, hd, one_mul] at this
  exact this
theorem AGL.coord_natAbs_le (hW : 1 ≤ W) (g : AGL ι ℤ)
    (hg : ∀ i j, (g.entry i j).natAbs ≤ W) (r : Coord ι) :
    (g.coord r).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have hd : 0 < Fintype.card ι := by
    cases r <;> exact Fintype.card_pos_iff.mpr ⟨by assumption⟩
  have h : W ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  cases r with
  | lin i j => exact (hg i (some j)).trans h
  | offset i => exact (hg i none).trans h
  | linInv i j =>
    simpa [mulVec_single_one] using int_natAbs_inv_mulVec_bound g.lin
      (fun i j => hg i (some j)) (Pi.single j 1) (by
        intro k; by_cases h : k = j <;> simp [h, hW]) i
  | offsetInv i =>
    rw [coord, offset_inv, Pi.neg_apply, Int.natAbs_neg]
    exact int_natAbs_inv_mulVec_bound _ (fun i j => hg i (some j)) _ (fun i => hg i none) i
namespace AGL.Tiling
def coordExponent (d C : ℕ) : ℕ :=
  d.factorial + exponent d C * d
theorem turnkey {α : Type*} [Preorder α] (b : ι → α) (C : ℕ) {A V : ℕ} [NeZero V]
    (hA : 2 ≤ A) (hV : A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate 1 (A ^ C) m ∧
      ∀ a r, ((T.tile a).coord r).natAbs ≤ A ^ coordExponent (Fintype.card ι) C := by
  obtain ⟨T, m, hm, hw, _⟩ := exists_adequate b C 1 (V := V) hA (by simpa)
  simp only [one_mul] at hw
  refine ⟨T, m, hm, fun a r =>
    (coord_natAbs_le ?_ (T.tile a) (fun i j => (T.entry_natAbs_tile a i j).trans (hw i)) r).trans ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [coordExponent, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
end AGL.Tiling
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
namespace Affine
open Matrix
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c d m : ℕ}
structure Short (b : ι → ℕ) (L : ℕ) (g : AGL ι ℤ) : Prop where
  upper : g ∈ AGL.upper b ℤ
  lin (i j) : (g.lin.val i j).natAbs ≤ L
  offset (i) : (g.offset i).natAbs ≤ L
lemma Short.mono {b : ι → ℕ} {g : AGL ι ℤ} {L L' : ℕ}
    (h : Short b L g) (hle : L ≤ L') : Short b L' g :=
  ⟨h.upper, fun i j => (h.lin i j).trans hle, fun i => (h.offset i).trans hle⟩
abbrev Tiles (ι : Type) [DecidableEq ι] [Fintype ι] (N : ℕ) :=
  ℕ → AGL ι (ZMod N) → AGL ι ℤ
def step (N : ℕ) : AGL ι ℤ →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.map (Int.castRingHom (ZMod N)))
def gal (N : ℕ) [NeZero N] (x : Vertex K ι) :
    GK K →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.linear.comp (x.galMod N))
def StableTile (b : ι → ℕ) (L : ℕ) (t : AGL ι (ZMod N) → AGL ι ℤ)
    (h : AGL ι (ZMod N)) : Prop :=
  ∀ g, Short b L g → t (step N g h) = g * t h
def Stable (b : ι → ℕ) (p A c : ℕ) (t : Tiles ι N) : Prop :=
  ∀ {B : ℕ}, 2 ≤ B → B ≤ A →
    Rare (2*p*B) fun h => ¬StableTile b (B^c) (t B) h
lemma Stable.mono [NeZero N] {b : ι → ℕ} {t : Tiles ι N} {c' : ℕ}
    (ht : Stable b p A c t) (hle : c' ≤ c) : Stable b p A c' t := by
  intro B hB hBA
  exact (ht hB hBA).mono fun _ hn hs => hn fun g hg =>
    hs g (hg.mono (Nat.pow_le_pow_right (by omega) hle))
open AGL.Tiling in
lemma stable_exists (b : ι → ℕ) (p c : ℕ) :
    ∃ r : ℕ, ∀ {n A : ℕ}, 2 ≤ n → 2 ≤ A →
      ∃ N : ℕ, 2 ≤ N ∧ n ∣ N ∧ N ≤ n * A^r ∧
      ∃ t : Tiles ι N, Stable b p A c t ∧
        ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((t B h).coord z).natAbs ≤ B^r := by
  let C := max c (2*p+1)
  let e := exponent (Fintype.card ι) C
  let f := coordExponent (Fintype.card ι) C
  let r := max (2*e) (2*f)
  let power (Z : ℕ) := 2 ^ (Nat.log 2 Z + 1)
  have bound {Z : ℕ} (hZ : 2 ≤ Z) : power Z ≤ Z^2 := by
    unfold power
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) hZ
  refine ⟨r, ?_⟩
  intro n A hn hA
  let N := n * (power A)^e
  have hN : 2 ≤ N := hn.trans (Nat.le_mul_of_pos_right _ (by unfold power; positivity))
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, hN, dvd_mul_right .., Nat.mul_le_mul_left _
    (exp_expand (by omega) (bound hA) (le_max_left ..)), ?_⟩
  have build (B : ℕ) (hB : 2 ≤ B) (hBA : B ≤ A) :
      ∃ t : AGL ι (ZMod N) → AGL ι ℤ,
        Rare (2*p*B) (fun h => ¬StableTile b (B^c) t h) ∧
        ∀ h z, ((t h).coord z).natAbs ≤ B^r := by
    have hp : B ≤ power B := (Nat.lt_pow_succ_log_self (by decide) B).le
    have hd : (power B)^e ∣ N := by
      have he : power B ∣ power A := pow_dvd_pow _ (Nat.succ_le_succ (Nat.log_mono_right hBA))
      exact (pow_dvd_pow_of_dvd he e).trans (dvd_mul_left ..)
    obtain ⟨T, m, hm, ht⟩ := turnkey b C (hB.trans hp) hd
    refine ⟨T.tile, ?_, fun h z => (ht h z).trans
      (exp_expand (by omega) (bound hB) (le_max_right ..))⟩
    have hw (a : ℕ) (ha : a ≤ C) : B^a ≤ power B ^ C :=
      (Nat.pow_le_pow_right (by omega : 0 < B) ha).trans (Nat.pow_le_pow_left hp _)
    refine (hm.rare.weaken ((two_pow_expand (2*p) hB).trans (hw _ (le_max_right ..)))).mono ?_
    intro h hn hi
    refine hn fun g hg => ?_
    have hg' := hg.mono (hw _ (le_max_left ..))
    exact (T.step hg.upper (hm.cost_le g hg.upper hg'.lin (by simpa using hg'.offset))
      (T.interior_mono (Nat.one_le_pow _ _ (by omega)) hi)).1
  choose! t ht ht' using build
  exact ⟨t, fun {_} => ht _, fun {_} => ht' _⟩
structure Plan (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι]
    (n N : ℕ) where
  base : Vertex K ι
  dvd : n ∣ N
  tiles : Tiles ι N
  threshold : ℕ
namespace Plan
variable [NeZero N] (F : Plan K ι n N)
abbrev deck : Deck K ι n where
  H := AGL ι (ZMod N)
  decEq := Classical.typeDecidableEq _
  frame := AGL.map (ZMod.castHom F.dvd (ZMod n))
  gal := gal N F.base
  move u := step N (AGL.shift u)
  threshold := F.threshold
  tile := F.tiles
def station (x : Vertex K ι) : Station F.deck where
  P := x.P
  gal := gal N x
def cmd : AGL ι ℤ →* Cmd F.deck :=
  (MonoidHom.id _).prod (step N)
lemma frame_step (g : AGL ι ℤ) (h : AGL ι (ZMod N)) :
    F.deck.frame (step N g h) = AGL.map (Int.castRingHom _) g * F.deck.frame h := by
  let φ := ZMod.castHom F.dvd (ZMod n)
  change AGL.map φ (AGL.map (Int.castRingHom (ZMod N)) g * h) = _
  rw [map_mul, AGL.map_map,
    show φ.comp _ = Int.castRingHom (ZMod n) from Subsingleton.elim _ _]
lemma good [NeZero n] (hcard : N ^ Fintype.card (AGL.Coord ι) ≤ (n*A)^c)
    (ht : ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((F.tiles B h).coord z).natAbs ≤ B^c) :
    F.deck.Good F.base c A where
  card := AGL.card_le.trans (by rwa [ZMod.card])
  small := ht
  frame_gal := by
    intro σ h
    let φ := ZMod.castHom F.dvd (ZMod n)
    have hm : GeneralLinearGroup.map φ (F.base.galMod N σ) = F.base.galMod n σ := by
      change GeneralLinearGroup.map (φ.comp (ZHat.mod N)) (F.base.gal σ) = _
      rw [ZHat.eq_mod _ (φ.comp (ZHat.mod N))]
      rfl
    change AGL.map φ (AGL.linear (F.base.galMod N σ) * (show AGL ι (ZMod N) from h)) = _
    rw [map_mul, AGL.map_linear, hm]
  frame_move := by
    intro u h
    change F.deck.frame (step N (AGL.shift u) h) = _
    rw [frame_step, AGL.map_shift]
    rfl
  move_add := by
    intro u v
    change step N (AGL.shift (u + v)) = _
    rw [AGL.shift_add, map_mul]
end Plan
abbrev Move (ι : Type) [DecidableEq ι] [Fintype ι] := (ι → ℤ) → AGL ι ℤ
def Deploy (b : ι → ℕ) (Q : Prop) (y x : Vertex K ι) (w : Move ι) : Prop :=
  ∃ l : ℕ, ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
   ∀ {N A : ℕ} [NeZero N], 2 ≤ N → 2 ≤ A → ∃ t : ℕ, (Q → t = 0) ∧
    ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
        {d m : ℕ} {H : ℝ},
      Scale N d A c m → t ≤ m → SmallRep d ρ → budget N d A c m ≤ H →
      ∀ {n : ℕ} (F : Plan K ι n N), Stable b p A c F.tiles →
      ∀ e : Engine F.base F.deck ρ p A m H,
        e.Run l (F.station y) (F.station x) (fun a => F.cmd (w a.1))
variable {b : ι → ℕ} {Q : Prop} {x y z : Vertex K ι}
lemma scale_mono (s : Scale N d A c m) {r : ℕ} (hr : 2 ≤ r) (hle : r ≤ c) :
    Scale N d A r m :=
  ⟨s.n_ge, s.d_ge, s.a_ge, hr, (Nat.pow_le_pow_right s.one hle).trans s.m_ge⟩
lemma budget_mono (s : Scale N d A c m) {r : ℕ} (hle : r ≤ c) :
    budget N d A r m ≤ budget N d A c m := by
  have := s.log
  unfold budget
  gcongr
lemma Deploy.one : Deploy b Q x x (fun _ => 1) := by
  refine ⟨0, fun p _ => ⟨2, le_rfl, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H _ _ _ _ n F _ e
  simpa only [map_one] using e.idle (F.station x)
lemma Deploy.mul {w v : Move ι}
    (hw : Deploy b Q z y w) (hv : Deploy b Q y x v) :
    Deploy b Q z x (fun a => w a * v a) := by
  obtain ⟨l, hl⟩ := hw
  obtain ⟨r, hr⟩ := hv
  refine ⟨l+r+1, fun p hp => ?_⟩
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨c', hc', h'⟩ := hr p hp
  have he := le_max_left c c'
  have he' := le_max_right c c'
  refine ⟨_, hc.trans he, ?_⟩
  intro N A _ hN hA
  obtain ⟨t, ht, hw⟩ := h hN hA
  obtain ⟨t', ht', hv⟩ := h' hN hA
  refine ⟨max t t', (fun hQ => by rw [ht hQ, ht' hQ, max_self]), ?_⟩
  intro J _ _ ρ d m H s hm hρ hH n F hs e
  simp_rw [map_mul]
  exact Engine.Run.mul
    (hw (scale_mono s hc he) ((le_max_left ..).trans hm) hρ
      ((budget_mono s he).trans hH) F (hs.mono he) e)
    (hv (scale_mono s hc' he') ((le_max_right ..).trans hm) hρ
      ((budget_mono s he').trans hH) F (hs.mono he') e)
lemma Deploy.ready (h : Deploy b Q x x (fun a => AGL.shift a)) :
    x.Ready Q := by
  obtain ⟨l, hl⟩ := h
  apply ready_of_runs l
  intro p hp
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨r, hr⟩ := stable_exists b p c
  let C := max ((r+1)*c) ((r+1)*Fintype.card (AGL.Coord ι))
  have hc' : (r+1)*c ≤ C := le_max_left ..
  have h2 : 2 ≤ C :=
    hc.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans hc')
  have hr' : r ≤ C :=
    (Nat.le_succ r).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < c)).trans hc')
  refine ⟨C, h2, ?_⟩
  intro n A _ hn hA
  obtain ⟨N, hN, hd, hle, T, hT, htile⟩ := hr hn hA
  have : NeZero N := ⟨by omega⟩
  obtain ⟨t, ht, hw⟩ := h hN hA
  let F : Plan K ι n N := ⟨x, hd, T, t⟩
  have hb : A ≤ n*A := Nat.le_mul_of_pos_left _ (by omega)
  have hpow (d : ℕ) (hd : 1 ≤ d) : N*d*A ≤ (n*d*A)^(r+1) := calc
    _ ≤ n*A^r*d*A := by gcongr 2
    _ = n*d*A*A^r := by ring
    _ ≤ _ := by
      rw [pow_succ']
      gcongr
      exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨F.deck, F.good ?_ ?_, ht, ?_⟩
  · have h1 : N ≤ (n*A)^(r+1) := by
      have h' := hpow 1 le_rfl
      rw [mul_one, mul_one] at h'
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < A)).trans h'
    exact exp_expand (by omega) h1 (le_max_right ..)
  · intro B hB hBA h z
    exact (htile hB hBA h z).trans (Nat.pow_le_pow_right (by omega) hr')
  · intro J _ _ ρ d m s hm hρ e
    have hd := s.d_ge
    have hy := hpow d (by omega)
    have s' : Scale N d A c m :=
      ⟨hN, hd, hA, hc, s.expand hy hc'⟩
    exact hw s' hm hρ (s.pay (by positivity) (by exact_mod_cast hy) hc') F hT e
end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Affine
open Matrix MatrixApprox Mobile.Layout
section
variable {I J : Type*} {den : ℕ}
lemma lowRank_rare_cols {k : Type*} [Field k] [Fintype J]
    (hd : 0 < den) {P : J → Prop} (h : Rare den P) {M : Matrix I J k}
    (hm : ∀ i j, ¬P j → M i j = 0) :
    LowRank ((Fintype.card J : ℝ) / den) M := by
  classical
  refine (LowRank.of_cols P hm).mono ?_
  rw [le_div_iff₀ (by positivity : (0:ℝ)<den), mul_comm,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact_mod_cast h
end
namespace Plan
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    (F : Plan K ι n N)
def Supported (ρ : AGL ι ℂ →* Matrix J J ℂ) (b : ι → ℕ)
    (y x : Vertex K ι) (L : ℕ)
    (M : Matrix (F.deck.State m J) (F.deck.State m J) ℂ) : Prop :=
  ∀ a' a, blk M a' a ∈ Submodule.span ℂ
    ((fun g => ρ (relative (F.station y) (F.station x) g)) ''
      {g | Short b L g ∧ a'.1 = step N g a.1})
variable {F} {ρ : AGL ι ℂ →* Matrix J J ℂ} {b : ι → ℕ} {y x : Vertex K ι}
    {L B : ℕ} {M M₀ : Matrix (F.deck.State m J) (F.deck.State m J) ℂ}
lemma Supported.localizedBlock (h : F.Supported ρ b y x L M)
    (a' a : F.deck.H × Fin m)
    (hs : StableTile b L (F.tiles B) a.1) :
    ∃ t : ℂ, (t ≠ 0 → F.deck.center B a'.1 = F.deck.center B a.1) ∧
      blk M a' a = t • ρ (relative (F.station y) (F.station x)
        (F.tiles B a'.1 * (F.tiles B a.1)⁻¹)) := by
  let s := {g | Short b L g ∧ a'.1 = step N g a.1}
  have hm := h a' a
  rcases s.eq_empty_or_nonempty with hem|hne
  · unfold s at hem
    rw [hem, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hm
    exact ⟨0, by simp [hm]⟩
  have ht (g) (hg : g ∈ s) : F.tiles B a'.1 = g * F.tiles B a.1 :=
    hg.2.symm ▸ hs g hg.1
  have hcenter : F.deck.center B a'.1 = F.deck.center B a.1 := by
    obtain ⟨g, hg⟩ := hne
    let r := AGL.map (ι := ι) (Int.castRingHom (ZMod n))
    change (r (F.tiles B a'.1))⁻¹ * F.deck.frame a'.1 =
      (r (F.tiles B a.1))⁻¹ * F.deck.frame a.1
    rw [ht g hg, hg.2, frame_step, map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let T := F.tiles B a'.1 * (F.tiles B a.1)⁻¹
  have hz : blk M a' a ∈ ℂ ∙ ρ (relative (F.station y) (F.station x) T) := by
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨g, hg, rfl⟩
    have hg' : T = g := by unfold T; rw [ht g hg, mul_inv_cancel_right]
    exact Set.mem_singleton_iff.mpr (by rw [hg'])
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨t, fun _ => hcenter, ht.symm⟩
lemma Supported.erase (h : F.Supported ρ b y x (B^c) M)
    (hp : 1 ≤ p) (hB : 2 ≤ B) (hBA : B ≤ A) (hs : Stable b p A c F.tiles)
    {z : ℝ}
    (hn : Near ((Fintype.card (F.deck.State m J) : ℝ) / (2*p*B)) z M₀ M) :
    ∃ N, Localized ρ (F.station y) (F.station x) B N ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / ((p:ℝ)*B)) z M₀ N := by
  classical
  let good := StableTile b (B^c) (F.tiles B)
  let L := Matrix.of fun i j => if good j.1.1 then M i j else 0
  refine ⟨L, ?_, ?_⟩
  · intro a' a
    by_cases hg : good a.1
    · rw [show blk L a' a = blk M a' a by ext; simp [blk_apply, L, hg]]
      exact h.localizedBlock _ _ hg
    · refine ⟨0, by simp, ?_⟩
      ext
      simp [blk_apply, L, hg]
  · have hl : LowRank ((Fintype.card (F.deck.State m J) : ℝ) / ↑(2*p*B)) (M - L) := by
      apply lowRank_rare_cols (by positivity) (((hs hB hBA).fst (Fin m)).fst J)
      intro i j hj
      have : good j.1.1 := not_not.mp hj
      simp [L, this]
    push_cast at hl
    refine (hn.trans_lowRank hl).mono ?_ le_rfl
    rw [mul_assoc, ← add_div, ← two_mul,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
lemma supported_aimed {g : AGL ι ℤ} (hg : Short b L g) :
    F.Supported ρ b y x L (aimed ρ (F.station y) (F.station x) m (F.cmd g)) := by
  classical
  intro a' a
  rw [aimed, blk_routed]
  split
  · subst a'
    exact Submodule.subset_span ⟨g, ⟨hg, rfl⟩, rfl⟩
  · exact Submodule.zero_mem _
end Plan
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Affine
open Matrix MatrixApprox
variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c m : ℕ} [NeZero N] {J : Type} [DecidableEq J] [Fintype J]
    {b : ι → ℕ} {Q : Prop} {x y : Vertex K ι}
structure Fixed (x : Vertex K ι) (v : ι → ℤ) : Prop where
  dR : x.P.val *ᵥ (fun i => (v i : ℂ)) = fun i => (v i : ℂ)
  gal (N : ℕ) [NeZero N] (σ : GK K) :
    (x.galMod N σ).val *ᵥ (fun i => (v i : ZMod N)) = fun i => (v i : ZMod N)
variable {v : ι → ℤ}
lemma Fixed.smul (h : Fixed x v) (z : ℤ) : Fixed x (z • v) := by
  have e (R : Type) [CommRing R] : (fun i => ((z • v) i : R)) = z • (fun i => (v i : R)) := by
    ext
    simp
  exact ⟨by rw [e, mulVec_smul, h.dR], fun N _ σ => by rw [e, mulVec_smul, h.gal]⟩
lemma Fixed.shift_dR (h : Fixed x v) :
    x.dR (AGL.shift v) = AGL.map (Int.castRingHom _) (AGL.shift v) := by
  rw [Vertex.dR_shift, h.dR, AGL.map_shift]
  rfl
lemma Fixed.shift_step (h : Fixed x v) (σ : GK K) (u : AGL ι (ZMod N)) :
    step N (AGL.shift v) (Affine.gal N x σ u) = Affine.gal N x σ (step N (AGL.shift v) u) := by
  let g := AGL.linear (x.galMod N σ)
  let f := AGL.map (Int.castRingHom (ZMod N)) (AGL.shift v)
  change f * (g * u) = g * (f * u)
  have he : g * f * g⁻¹ = f := by
    unfold f g
    rw [AGL.map_shift, AGL.conj_shift, AGL.lin_linear]
    exact congrArg AGL.shift (h.gal N σ)
  rw [← mul_assoc, ← mul_assoc, (mul_inv_eq_iff_eq_mul.mp he)]
variable {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}
lemma Fixed.exact_gate (h : Fixed x v)
    (F : Plan K ι n N)
    (hρ : SmallRep d ρ) {H : ℝ}
    (hs : MatSmall H (ρ (x.dR (AGL.shift v)))) :
    ∃ M : Matrix (F.deck.State m J) (F.deck.State m J) qbar,
      M.map qbar.val = aimed ρ (F.station x) (F.station x) m (F.cmd (AGL.shift v)) ∧
      Covariant (F.station x) (F.station x) M ∧
      ∀ (w : Arith.Emb qbar) i j, w.abv (M i j) ≤ Real.exp (w.arch H) := by
  classical
  let g := AGL.shift v
  obtain ⟨r, hr⟩ := hρ.integral g
  rw [← h.shift_dR] at hr
  let M : Matrix (F.deck.State m J) (F.deck.State m J) qbar :=
    Matrix.of fun ((h', b'), j') ((h, b), j) =>
      if h' = (F.cmd g).2 h ∧ b' = b then (r j' j : qbar) else 0
  refine ⟨M, ?_, ?_, ?_⟩
  · apply Matrix.ext
    rintro ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    rw [aimed_apply]
    simp only [M, of_apply, map_apply]
    split
    · rw [map_intCast]
      exact congrFun (congrFun hr j') j
    · exact map_zero _
  · rintro σ ⟨⟨u', b'⟩, j'⟩ ⟨⟨u, b⟩, j⟩
    let G : Equiv.Perm F.deck.H := Affine.gal N x σ
    change _ = M ((G u', b'), j') ((G u, b), j)
    simp only [M, of_apply, apply_ite (σ : GQ), map_intCast, map_zero]
    refine if_congr (and_congr ?_ Iff.rfl) rfl rfl
    have he : (F.cmd g).2 (G u) = G ((F.cmd g).2 u) := h.shift_step σ u
    rw [he]
    exact G.injective.eq_iff.symm
  · rintro w ⟨⟨_, _⟩, j'⟩ ⟨⟨_, _⟩, j⟩
    simp only [M, of_apply]
    split
    · apply w.abv_intCast_le
      rw [← Complex.norm_intCast]
      rw [← hr] at hs
      exact hs j' j
    · rw [map_zero]; positivity
lemma short_shift (b : ι → ℕ) {L : ℕ} (hL : 1 ≤ L) (hv : ∀ i, (v i).natAbs ≤ L) :
    Short b L (AGL.shift v) := by
  refine ⟨AGL.shift_mem_upper .., ?_, hv⟩
  intro i j
  by_cases h : i = j <;> simp [one_apply, h, hL]
lemma Fixed.deploy (hv : Fixed x v) (i : ι) :
    Deploy b Q x x (fun a => AGL.shift (a i • v)) := by
  obtain ⟨t, ht⟩ := (Set.finite_range (fun i => (v i).natAbs)).bddAbove
  have bound {B : ℕ} {z : ℤ} (hz : z.natAbs ≤ B) (j : ι) :
      ((z • v) j).natAbs ≤ t * B := by
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (ht (Set.mem_range_self j)) hz
  refine ⟨1, fun p hp => ⟨t+2, by omega, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H s _ hρ _ n F stable e
  have size (a : Cube ι A) : MatSmall ((m:ℝ)-1) (ρ (x.dR (AGL.shift (a.1 i • v)))) := by
    rw [(hv.smul _).shift_dR, AGL.map_shift]
    refine (hρ.bound_shift (by positivity) ?_).mono (s.shift_room le_rfl le_rfl)
    intro j
    rw [Function.comp_apply, Int.coe_castRingHom, Complex.norm_intCast,
      ← Int.cast_abs, ← Nat.cast_natAbs]
    apply le_trans _ (Real.add_one_le_exp _)
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    exact_mod_cast bound (a.2 i) j
  choose M mapM cov htM using (fun a => (hv.smul _).exact_gate (m := m) F hρ (size a))
  refine e.atom M cov ?_ size ?_ ?_
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast e.m_one
    exact ⟨_, (Arith.Emb.Budget.arch (sub_nonneg.mpr hm)).mono
      ((sub_le_self _ zero_le_one).trans e.cost), fun w a => htM a w⟩
  · intro a
    rw [mapM, sub_self]
    exact MatSmall.zero
  · intro a B hB hBA ha
    rw [mapM]
    have hs : Short b (B^(t+2)) (AGL.shift (a.1 i • v)) := by
      refine short_shift _ (Nat.one_le_pow _ _ (by omega)) fun j => ?_
      exact (bound (ha i) j).trans ((two_pow_expand t hB).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact (Plan.supported_aimed hs).erase hp hB hBA stable
      ((Near.refl _ _).mono (by positivity) le_rfl)
lemma Deploy.shift_add {w u : (ι → ℤ) → ι → ℤ}
    (hw : Deploy b Q x x (fun a => AGL.shift (w a)))
    (hu : Deploy b Q x x (fun a => AGL.shift (u a))) :
    Deploy b Q x x (fun a => AGL.shift (w a + u a)) := by
  simp_rw [AGL.shift_add]
  exact hw.mul hu
def directions (b : ι → ℕ) (Q : Prop) (x : Vertex K ι) : Submodule ℤ (ι → ℤ) where
  carrier := {v | ∀ (i : ι) (z : ℤ), Deploy b Q x x (fun a => AGL.shift (a i • z • v))}
  zero_mem' := by
    intro i z
    simp only [smul_zero, AGL.shift_zero]
    exact Deploy.one
  add_mem' := by
    intro v w hv hw i z
    simp_rw [smul_add]
    exact Deploy.shift_add (hv i z) (hw i z)
  smul_mem' := by
    intro c v hv i z
    simpa only [mul_smul] using hv i (z*c)
lemma Fixed.direction (hv : Fixed x v) :
    v ∈ directions b Q x :=
  fun i z => (hv.smul z).deploy i
lemma direction_transport {g : GL ι ℤ}
    (hf : Deploy b Q y x (fun _ => AGL.linear g))
    (hr : Deploy b Q x y (fun _ => AGL.linear g⁻¹))
    (hv : v ∈ directions b Q x) :
    g.val *ᵥ v ∈ directions b Q y := by
  intro i z
  simpa only [map_inv, AGL.conj_shift, AGL.lin_linear, mulVec_smul] using
    (hf.mul (hv i z)).mul hr
lemma ready_of_directions (h : directions b Q x = ⊤) : x.Ready Q := by
  apply Deploy.ready (b := b)
  have aux (s : Finset ι) :
      Deploy b Q x x (fun a => AGL.shift (∑ i ∈ s, Pi.single i (a i))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp_rw [Finset.sum_empty, AGL.shift_zero]
      exact Deploy.one
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine Deploy.shift_add (w := fun a => Pi.single i (a i)) ?_ ih
      have he : Pi.single i 1 ∈ directions b Q x := by rw [h]; trivial
      simpa only [one_smul, ← Pi.single_smul, smul_eq_mul, mul_one] using he i 1
  simpa only [Finset.univ_sum_single] using aux Finset.univ
end OAI.NumberTheory.Transcendence.Drive.Affine
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox
variable {R X S T : Type*} [DecidableEq S] (e : T ≃ X × S)
def withSpectator [Zero R] (M : Matrix X X R) : Matrix T T R :=
  (blockDiagonal (fun _ => M)).submatrix e e
lemma withSpectator_apply [Zero R] (M : Matrix X X R) (i j) :
    withSpectator e M i j = if (e i).2 = (e j).2 then M (e i).1 (e j).1 else 0 :=
  blockDiagonal_apply (fun _ => M) (e i) (e j)
lemma withSpectator_map [Zero R] {R' : Type*} [Zero R']
    (M : Matrix X X R) (f : R → R') (hf : f 0 = 0) :
    (withSpectator e M).map f = withSpectator e (M.map f) := by
  ext
  simp only [Matrix.map_apply, withSpectator_apply, apply_ite f, hf]
lemma withSpectator_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {A : Type*} {M : A → Matrix X X R} {H : ℝ} (h : MatHeight H M) :
    MatHeight H (fun a => withSpectator e (M a)) := by
  apply h.restrict
  intro a i j
  rw [withSpectator_apply]
  split
  · exact fun _ => ⟨_, _, _, rfl⟩
  · simp
variable [NormedField R] {M N : Matrix X X R} {b p : ℝ}
lemma withSpectator_ref (h : MatSmall p (M - N)) :
    MatSmall p (withSpectator e M - withSpectator e N) := by
  intro i j
  rw [Matrix.sub_apply, withSpectator_apply, withSpectator_apply]
  split
  · exact h _ _
  · simp only [sub_self, norm_zero]
    positivity
lemma withSpectator_loc [Fintype X] [Fintype S] [Fintype T]
    (h : Near (Fintype.card X / b) p M N) :
    Near (Fintype.card T / b) p (withSpectator e M) (withSpectator e N) := by
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_div_assoc]
  simpa only [withSpectator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Near.blockDiagonal (fun _ : S => h)).submatrix e e
end OAI.NumberTheory.Transcendence.Drive
end
end
end
section
section
namespace OAI.NumberTheory.Transcendence
variable (A B C : Type*)
def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)
lemma prodRightComm_symm : (prodRightComm A B C).symm = prodRightComm A C B := rfl
lemma prodRightComm_apply (x : (A × B) × C) :
    prodRightComm A B C x = ((x.1.1, x.2), x.1.2) := rfl
end OAI.NumberTheory.Transcendence
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix Groups MatrixApprox Arc Curves.Continuation
open scoped Kronecker
variable {ι : Type} [DecidableEq ι] [Fintype ι]
namespace AGL
variable {S : Type} [CommRing S]
def spectator (g : AGL ι S) : ι → S := g⁻¹.offset
lemma spectator_left (f : GL ι S) (g : AGL ι S) :
    (linear f * g).spectator = g.spectator := by
  simp [spectator, ← map_inv]
def splitLeft : AGL ι S ≃ GL ι S × (ι → S) where
  toFun g := (g.lin, g.spectator)
  invFun p := (⟨p.1⁻¹, p.2⟩ : AGL ι S)⁻¹
  left_inv g := by
    apply inv_injective
    simp only [inv_inv]
    rfl
  right_inv p := by simp [spectator]
lemma eq_left_mul (f : GL ι S) (h g : AGL ι S) :
    h = linear f * g ↔ h.lin = f * g.lin ∧ h.spectator = g.spectator := by
  rw [← splitLeft.injective.eq_iff, Prod.ext_iff]
  simp [splitLeft, spectator_left]
end AGL
namespace Drive
variable {K : IntermediateField ℚ ℂ} {J : Type} [DecidableEq J] [Fintype J]
    {d : ℕ} {ρ : AGL ι ℂ →* Matrix J J ℂ}
lemma SmallRep.exists_test (h : SmallRep d ρ) (grade : ι → ℕ) :
    ∃ p, Test grade d p ∧ ∀ g, run p g = ρ (AGL.linear g) := by
  have hp (i j) : Representable glEntries d (fun g => ρ (AGL.linear g) i j) := by
    apply ((smallRep_iff.mp h).2 i j).restrict AGL.linear
    rintro (x|x|x|x)
    · exact .inr (.inr ⟨(false, _, _), fun _ => rfl⟩)
    · exact .inr (.inr ⟨(true, _, _), fun _ => rfl⟩)
    · exact .inl fun _ => rfl
    · exact .inl (fun _ => by rw [AGL.coord, ← map_inv]; rfl)
  choose P hdeg hnorm hP using hp
  let p := Matrix.of P
  have hr (g) : run p g = ρ (AGL.linear g) := by
    ext i j
    rw [run_apply]
    exact hP i j g
  exact ⟨p, ⟨hdeg, hnorm, h.card, by simp [hr], fun _ _ _ _ => by simp [hr]⟩, hr⟩
namespace Affine
structure EndpointMatch (x : Vertex K ι) (src : Arc.Endpoint ι) : Prop where
  period : src.period 1 = x.P
  orient (σ : GK K) (N : ℕ) [NeZero N] : src.orient σ N = x.galMod N σ
structure Fits (b : ι → ℕ) (y x : Vertex K ι) (t : Transition ι) : Prop where
  field : t.K ≤ K
  valid : t.valid 1
  src : EndpointMatch x t.src
  dst : EndpointMatch y t.dst
  delta : (t.delta : ℂ) ∈ t.K
  upper : ∀ g ∈ t.moves 1, g.val.BlockUnitriangular b
variable {n N m : ℕ} [NeZero N]
    {x y : Vertex K ι} {t : Transition ι} {b : ι → ℕ}
    (F : Plan K ι n N)
lemma EndpointMatch.orient_one {src : Arc.Endpoint ι} (h : EndpointMatch x src) :
    src.orient 1 N = 1 := by simpa using h.orient 1 N
lemma Fits.step_iff (ht : Fits b y x t) (g : GL ι ℤ) (u' u : AGL ι (ZMod N)) :
    u' = step N (AGL.linear g) u ↔
      u'.lin = t.step 1 N g * u.lin ∧ u'.spectator = u.spectator := by
  change u' = AGL.map (Int.castRingHom _) (AGL.linear g) * u ↔ _
  rw [AGL.map_linear, AGL.eq_left_mul]
  simp [Transition.step, ht.src.orient_one, ht.dst.orient_one]
lemma Fits.relative_eq (ht : Fits b y x t) (g : GL ι ℤ) :
    relative (F.station y) (F.station x) (AGL.linear g) = AGL.linear (t.dR 1 g) := by
  rw [relative, AGL.map_linear, Transition.dR, ht.src.period, ht.dst.period,
    map_mul, map_mul, map_inv]
  rfl
def Plan.split :
    F.deck.State m J ≃ Index ι N J m × (ι → ZMod N) :=
  (prodRightComm ..).trans <|
  (Equiv.prodCongr
    ((Equiv.prodCongr AGL.splitLeft (.refl _)).trans (prodRightComm ..))
    (.refl _)).trans (prodRightComm ..)
def Plan.lift {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S) :
    Matrix (F.deck.State m J) (F.deck.State m J) S :=
  withSpectator F.split M
omit [DecidableEq J] [Fintype J] in
lemma Plan.lift_apply {S : Type} [Zero S] (M : Matrix (Index ι N J m) (Index ι N J m) S)
    (u' : AGL ι (ZMod N)) (b' j') (u : AGL ι (ZMod N)) (b j) :
    F.lift M ((u', b'), j') ((u, b), j) =
      if u'.spectator = u.spectator then M ((u'.lin, j'), b') ((u.lin, j), b) else 0 :=
  withSpectator_apply ..
namespace Fits
variable {p : Poly ι J}
lemma lift_simultaneous (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    (g : GL ι ℤ) :
    F.lift (simultaneous t 1 N p g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      aimed ρ (F.station y) (F.station x) m (F.cmd (AGL.linear g)) := by
  classical
  apply Matrix.ext
  rintro ⟨⟨u', r'⟩, j'⟩ ⟨⟨u, r⟩, j⟩
  rw [Plan.lift_apply, aimed_apply]
  change _ = if u' = step N (AGL.linear g) u ∧ r' = r then
    ρ (relative (F.station y) (F.station x) (AGL.linear g)) j' j else 0
  rw [ht.relative_eq]
  simp only [kroneckerMap_apply, simultaneous, of_apply, one_apply, ht.step_iff, hp]
  split_ifs <;> simp_all
lemma lift_support (ht : Fits b y x t) (hp : ∀ g, run p g = ρ (AGL.linear g))
    {s S : ℕ} (hs : s ≤ S) {M : Matrix (Index ι N J m) (Index ι N J m) ℂ}
    (h : M ∈ allowed m m
      (simultaneous t 1 N p '' {g | g ∈ t.moves 1 ∧ IsSmall s g})) :
    F.Supported ρ b y x S (F.lift M) := by
  rintro ⟨(u' : AGL ι _), r'⟩ ⟨(u : AGL ι _), r⟩
  by_cases hu : u'.spectator = u.spectator
  · have he : Mobile.Layout.blk (F.lift M) (u', r') (u, r) =
        M.submatrix (fun j => ((u'.lin, j), r')) (fun j => ((u.lin, j), r)) := by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, if_pos hu]
      rfl
    rw [he]
    refine Submodule.span_mono ?_ (allowed_register h _ _ _ _)
    rintro _ ⟨g, ⟨⟨hg, hg'⟩, he⟩, rfl⟩
    refine ⟨AGL.linear g, ⟨⟨?_, ?_, ?_⟩, (ht.step_iff ..).mpr ⟨he, hu⟩⟩, ?_⟩
    · exact ht.upper g hg
    · exact fun i j => (hg' (false,i,j)).trans hs
    · simp
    · simp only [hp, ht.relative_eq]
  · rw [show Mobile.Layout.blk (F.lift M) (u', r') (u, r) = 0 by
      ext
      rw [Mobile.Layout.blk_apply, Plan.lift_apply, if_neg hu]
      rfl]
    exact Submodule.zero_mem _
variable {k c a : ℕ} {h h' : Hol ι}
lemma lift_square_covariant (ht : Fits b y x t)
    (R : Realization t h h' k c N a m) (hh : Light t c h) (hh' : Light t c h') :
    Covariant (F.station y) (F.station x) (F.lift (R.square p)) := by
  rintro σ ⟨⟨(u' : AGL ι _), r'⟩, j'⟩ ⟨⟨(u : AGL ι _), r⟩, j⟩
  change _ = F.lift (R.square p) ((AGL.linear (y.galMod N σ) * u', r'), j')
    ((AGL.linear (x.galMod N σ) * u, r), j)
  rw [Plan.lift_apply, Plan.lift_apply, AGL.spectator_left, AGL.spectator_left]
  split
  · rw [AGL.lin_mul, AGL.lin_mul, AGL.lin_linear, AGL.lin_linear,
      ← ht.src.orient, ← ht.dst.orient]
    exact congrFun (congrFun
      (R.square_invariant (p := p) hh hh' ht.delta ⟨σ, GK_antitone ht.field σ.property⟩)
      ((u'.lin, j'), r')) ((u.lin, j), r)
  · exact map_zero _
end Fits
end Affine
end Drive
end OAI.NumberTheory.Transcendence
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox Arc
variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {J : Type} [DecidableEq J] [Fintype J]
    {N A d m c C : ℕ} {t : Transition ι}
namespace Scale
variable (s : Scale N d A C m)
include s
lemma d_base : d ≤ N*d*A :=
  (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) s.n_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))
lemma n_base : N ≤ N*d*A :=
  (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))
lemma arc_size {q : ℕ} (hc : (q+1)*c + 1 ≤ C) : (N*(q*A))^c * d ≤ m := by
  have hy : N*(q*A) ≤ (N*d*A)^(q+1) := by
    rw [mul_left_comm]
    refine le_trans ?_ (two_pow_expand q s.two)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)))
  refine le_trans ?_ ((Nat.pow_le_pow_right s.one hc).trans s.m_ge)
  rw [pow_succ, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hy _) s.d_base
omit [DecidableEq J] in
lemma arc_dim [NeZero N] (hj : (Fintype.card J : ℝ) ≤ Real.exp d)
    (hc : Fintype.card ι * Fintype.card ι + c ≤ C)
    {l : ℕ} (hl : l ≤ c * m) :
    logIndex ι N J l ≤ m := by
  let h := Fintype.card (Sheet ι N)
  have hN : N ≤ N*A :=
    Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge)
  have hb := s.n_ge.trans hN
  have hh : h * c ≤ (N*A)^C := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < N*A) hc)
    rw [pow_add]
    exact Nat.mul_le_mul ((card_sheet_le ..).trans (Nat.pow_le_pow_left hN _))
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))
  have hd := s.dim hh hj
  simp only [logIndex, Index, Fintype.card_prod, Fintype.card_fin]
  change Real.log (↑(h * Fintype.card J * l : ℕ)) ≤ _
  rcases Nat.eq_zero_or_pos (h * Fintype.card J * l) with h0 | h0
  · simp [h0]
  refine le_trans (Real.log_le_log (by positivity) ?_)
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hd)
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ hl).trans_eq (by ring))
omit s in
def jetFee (c : ℕ) : ℝ := (1+1+c) + (c + c*c*2)
lemma arc_jet {l : ℕ} (hl : l ≤ c*m) :
    jetCost c d l ≤ jetFee c * m * Real.log ((N:ℝ)*d*A) := by
  let L := Real.log ((N:ℝ)*d*A)
  have hd := s.d_ge
  have hlog : 1 + Real.log d ≤ 2*L := by
    rw [two_mul]
    exact add_le_add s.log (Real.log_le_log (by positivity) (by exact_mod_cast s.d_base))
  have hm := s.degree
  have hd' : (d:ℝ) ≤ m*L :=
    (Nat.cast_le.mpr (by omega : d ≤ m)).trans (le_mul_of_one_le_right (by positivity) s.log)
  have hl' : (l:ℝ) ≤ c*m := by exact_mod_cast hl
  have := Real.log_natCast_nonneg d
  unfold jetCost jetFee
  calc
    _ ≤ (m*L + m*L + c*m*L) + ((m*L)*c + c*(c*m)*(2*L)) := by
      have := hl'.trans (le_mul_of_one_le_right (by positivity) s.log)
      have : 1 ≤ L := s.log
      gcongr
    _ = _ := by unfold L; ring
omit s in
def arcFee (c : ℕ) (t : Transition ι) : ℝ :=
  2 * jetFee c + c + 3 + (1 + Arith.height t.delta)
lemma arc_height [NeZero N] (hc : 2 ≤ c)
    (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    (hfee : arcFee c t ≤ C) {p : Poly ι J} {h h' : Hol ι} {k a : ℕ}
    (R : Realization t h h' k c N a m)
    (hh : Light t c h) (hh' : Light t c h') (hp : Test t.grade d p) :
    SmallHeight (budget N d A C m) (R.square p) := by
  refine (R.square_height hh hh' hp).mono ?_
  let L := Real.log ((N:ℝ)*d*A)
  have hn := s.n_ge
  have hm : m ≤ c*m := Nat.le_mul_of_pos_left _ (by omega)
  have hlog : Real.log N ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast s.n_base)
  let w := 1 + Arith.height t.delta
  have hw : 0 ≤ w := add_nonneg zero_le_one (Arith.height_nonneg _)
  have hml : (m:ℝ) ≤ m*L := le_mul_of_one_le_right (by positivity) s.log
  calc
    _ ≤ jetFee c * m * L + c * m * L + m*L + jetFee c * m * L + m*L +
        w * (m*L) + m*L :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (s.arc_jet hm) (mul_le_mul_of_nonneg_left hlog (by positivity)))
        ((s.arc_dim hp.card hdim hm).trans hml)) (s.arc_jet R.le))
        ((s.arc_dim hp.card hdim R.le).trans hml))
        (mul_le_mul_of_nonneg_left hml hw))
        ((s.arc_dim hp.card hdim R.le).trans hml)
    _ = arcFee c t * m * L := by unfold arcFee w; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfee (by positivity))
      (zero_le_one.trans s.log)
end Scale
namespace Affine
variable {K : IntermediateField ℚ ℂ} {x y : Vertex K ι}
    {b : ι → ℕ} {n k q : ℕ}
section
variable [NeZero N]
omit [DecidableEq J] [Fintype J] in
lemma Plan.map_lift (F : Plan K ι n N)
    (M : Matrix (Index ι N J m) (Index ι N J m) qbar) :
    (F.lift M).map qbar.val = F.lift (M.map qbar.val) :=
  withSpectator_map _ _ _ (map_zero _)
lemma Fits.localized (ht : Fits b y x t)
    (s : Scale N d A C m) (hk : 1 ≤ k)
    (hq : 2*k ≤ q) (hu : k + (2 + ‖emb 1 t.delta‖) ≤ q)
    (hc : (q+1)*c + 1 ≤ C) (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    {h h' : Hol ι} (R : Realization t h h' k c N (q*A) m)
    {p : Poly ι J} (hp : Test t.grade d p)
    {ρ : AGL ι ℂ →* Matrix J J ℂ}
    (hr : ∀ g, run p g = ρ (AGL.linear g))
    {F : Plan K ι n N} (hs : Stable b k A C F.tiles)
    {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) :
    ∃ L, Localized ρ (F.station y) (F.station x) B L ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / (k*B))
        (-((k:ℝ)*B*m)) ((F.lift (R.square p)).map qbar.val) L := by
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hb : 2 ≤ q*B := hB.trans (Nat.le_mul_of_pos_left _ (by omega))
  let u := ‖emb 1 t.delta‖
  have hu0 : 0 ≤ u := norm_nonneg _
  obtain ⟨L, hL, hn⟩ := R.square_loc hp hd (s.arc_size hc) 1 ht.valid hb
    (Nat.mul_le_mul_left q hBA) hu0
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he : (q*B)^c ≤ B^C :=
    exp_expand (by omega) (two_pow_expand q hB) (by omega)
  rw [Plan.map_lift]
  refine (ht.lift_support F hr he hL).erase hk hB hBA hs ?_
  apply withSpectator_loc
  refine hn.mono ?_ ?_
  · push_cast
    gcongr
    exact_mod_cast hq
  · push_cast
    have hL' := s.arc_dim hp.card hdim R.le
    have hw : 2 + u ≤ (q:ℝ)*B - k*B := by
      rw [← sub_mul]
      exact (le_mul_of_one_le_right (show 0 ≤ 2+u by positivity)
        (show (1:ℝ) ≤ B by exact_mod_cast show 1 ≤ B by omega)).trans
        (mul_le_mul_of_nonneg_right (le_sub_comm.mpr (by linarith only [hu])) (by positivity))
    linarith only [hL', mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg m)]
end
variable {Q : Prop}
open Filter in
theorem Fits.deploy (ht : Fits b y x t) (hav : Available t Q) :
    Deploy b Q y x (fun _ => AGL.linear t.target) := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨c, h, h', hc, hh, hh', hR⟩ := hav k
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((k:ℝ) + (2 + ‖emb 1 t.delta‖))
  let q := max (2*k) q₀
  have hq : 2*k ≤ q := le_max_left ..
  have hu := hq₀.le.trans (Nat.cast_le.mpr (le_max_right (2*k) q₀))
  have hq1 : 1 ≤ q := by omega
  let g := AGL.linear (t.dR 1 t.target)
  obtain ⟨r, hr⟩ := (Set.finite_range fun z => ‖g.coord z‖).bddAbove
  obtain ⟨f, hf⟩ := exists_nat_gt r
  have hgb (z) : ‖g.coord z‖ ≤ Real.exp f :=
    ((hr (Set.mem_range_self z)).trans hf.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  obtain ⟨fee, hfee⟩ := exists_nat_gt (Scale.arcFee c t)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((q+1)*c + 1),
    eventually_ge_atTop (Fintype.card ι * Fintype.card ι + c),
    eventually_ge_atTop (f+2), eventually_ge_atTop fee]
    with C h2 hC hdC hfC hfeeC
  refine ⟨h2, ?_⟩
  intro N A _ hN hA
  have ha : 2 ≤ q*A := hA.trans (Nat.le_mul_of_pos_left _ hq1)
  obtain ⟨t₀, ht₀, hR'⟩ := hR hN ha
  refine ⟨t₀, ht₀, ?_⟩
  intro J _ _ ρ d m H s hm₀ hρ hH n F hs e
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hm := s.arc_size hC
  obtain ⟨R⟩ := hR' ((Nat.le_mul_of_pos_right _ hd).trans hm) hm₀
  obtain ⟨p, hp, hp'⟩ := hρ.exists_test t.grade
  refine e.atom (fun _ => F.lift (R.square p)) (fun _ => ht.lift_square_covariant F R hh hh')
    ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((s.arc_height hc hdC (hfee.le.trans (Nat.cast_le.mpr hfeeC)) R hh hh' hp).mono hH).const
  · intro
    change MatSmall _ (ρ (relative _ _ (AGL.linear t.target)))
    rw [ht.relative_eq]
    refine (hρ.bound (by positivity) hgb).mono (le_trans ?_ (s.shift_room le_rfl hfC))
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast show 1 ≤ A by omega)
  · intro
    rw [Plan.map_lift, ← ht.lift_simultaneous F hp']
    exact withSpectator_ref _ (R.square_ref hp hd hm ht.valid ha)
  · exact fun _ _ hB hBA _ => ht.localized s hk hq hu hC hdC R hp hp' hs hB hBA
theorem ready_of_arcs {I : Type*} (f r : I → Transition ι)
    (hf : ∀ i, Fits b y x (f i) ∧ Available (f i) Q)
    (hr : ∀ i, Fits b x y (r i) ∧ Available (r i) Q)
    (hinv : ∀ i, (r i).target = (f i).target⁻¹)
    {v : ι → ℤ} (hv : Fixed x v)
    (span : Submodule.span ℤ (Set.range fun i => (f i).target.val *ᵥ v) = ⊤) :
    y.Ready Q := by
  apply ready_of_directions (b := b)
  apply top_unique
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact direction_transport ((hf i).1.deploy (hf i).2)
    (by rw [← hinv]; exact (hr i).1.deploy (hr i).2) hv.direction
end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Path
open Curves Arc Matrix
variable {K : IntermediateField ℚ ℂ} {L : Line K} {A : Cover L}
variable {α : Type} (F : PathFrame K A α)
variable (h : Dense (K : Set ℂ))
def family (h : Dense (K : Set ℂ)) : Family A α Unit where
  H := K
  f := RingHom.id _
  σ _ := algebraMap K ℂ
  ι _ := algebraMap K ℂ
  restrict _ _ := rfl
  dense :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp
      h.denseRange_val (Homeomorph.funUnique Unit ℂ).symm.continuous
  ω := F.ω
  basis := F.basis
  b _ := F.b
  a := F.x
variable [Finite α] [DecidableEq α] (n : ℕ)
def vertex (z : Sol (RingHom.id K) A) := ({ F with y := z }).vertex n
def endpoint (z : Sol (RingHom.id K) A) : Endpoint (Word α n) where
  period _ := (family F h).p n () z
  orient τ := (family F h).o n () () τ z
variable [NumberField K]
lemma endpointMatch [ProGalois] (z) :
    Affine.EndpointMatch (vertex F n z) (endpoint F h n z) where
  period := rfl
  orient τ m _ :=
    congrArg (GeneralLinearGroup.map (ZHat.mod m)) (F.b.gal_apply n F.x z τ (galRes_liftGQ _)).symm
variable (x y : Sol (RingHom.id K) A)
variable (p : πpath (x.extend (algebraMap K ℂ)) (y.extend _))
def transition : Transition (Word α n) where
  K := K
  valid τ := τ ∈ GK K
  grade := revLen
  src := endpoint F h n x
  dst := endpoint F h n y
  delta := inclQbar K (A.z x) - inclQbar K (A.z y)
  target := (family F h).transport n () p
  moves _ := {g | g.val.BlockUnitriangular revLen}
lemma fits [ProGalois] :
    Affine.Fits revLen (vertex F n y) (vertex F n x) (transition F h n x y p) where
  field := le_rfl
  valid := (GK K).one_mem
  src := endpointMatch F h n x
  dst := endpointMatch F h n y
  delta := K.sub_mem (A.z x).property (A.z y).property
  upper _ := id
def route : (family F h).Route (transition F h n x y p) where
  x := x
  y := y
  γ _ := p
  r := (inclQbar K).toRingHom
  mem e := (e : K).property
  delta := rfl
  grade := rfl
  low _ := ()
  commute hv e := congrArg Subtype.val ((mem_GK_iff_incl K).mp hv e)
  high := ()
  valid g := g.property
  low_gk _ := rfl
  src _ := ⟨rfl, fun _ _ => rfl⟩
  dst _ := ⟨rfl, fun _ _ => rfl⟩
  target := rfl
  moves _ q := (family F h).transport_tri q n
open Cover Continuation
variable [ProGalois] [Curves.Perfect] [CurveTopo]
include h
lemma fixed : Affine.Fixed (vertex F n F.x) (nilVec α n) where
  dR := (family F h).p_fixed n ()
  gal m _ τ := by
    rw [← (endpointMatch F h n F.x).orient τ m]
    have hg : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
    exact (family F h).o_fixed n () () τ
      (fun e => (galRes_mem_GK K).mp hg _ e.property) m
variable [FrameSheets] [WindowKit]
theorem ready {Q : Prop} (hT : HasTransfer Q) (hc : ContinuationClaim) :
    (F.vertex n).Ready Q :=
  Affine.ready_of_arcs (b := revLen)
    (transition F h n F.x F.y)
    (fun q => transition F h n F.y F.x q.symm)
    (fun q => ⟨fits .., (route F h n F.x F.y q).available hT hc⟩)
    (fun q => ⟨fits .., (route F h n F.y F.x q.symm).available hT hc⟩)
    (fun q => (family F h).transport_symm q n)
    (fixed F h n)
    ((family F h).span n () F.xc F.yc)
omit h
theorem assemblyStepReadyQual (hT : HasTransferQual) (hc : ContinuationClaim) :
    CoverReadyQual where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc
theorem assemblyStepReadyQuant (hT : HasTransferQuant) (hc : ContinuationClaim) :
    CoverReadyQuant where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc
end OAI.NumberTheory.Transcendence.Drive.Path
end
end
end

section
namespace OMAFold
theorem fold_H1 : ∀ {k α V : Type} [Field k] [NumberField k] [Finite V]
    {L : OAI.NumberTheory.Transcendence.Curves.Line k}
    {A : OAI.NumberTheory.Transcendence.Curves.Cover L} [Finite α] [DecidableEq α] {n : ℕ}
    [OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets]
    [OAI.NumberTheory.Transcendence.Curves.Perfect]
    [OAI.NumberTheory.Transcendence.Curves.CurveTopo]
    [OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit]
    {F : OAI.NumberTheory.Transcendence.Arc.Family A α V}
    {t : OAI.NumberTheory.Transcendence.Arc.Transition (OAI.NumberTheory.Transcendence.Curves.Word α n)}
    (R : F.Route t) {Q : Prop},
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransfer Q →
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
    OAI.NumberTheory.Transcendence.Arc.Available t Q :=
  by
    intro k α V _ _ _ L A _ _ n _ _ _ _ F t R Q hT hc
    exact R.available hT hc
theorem fold_H2 : (∀ {k α V : Type} [Field k] [NumberField k] [Finite V]
    {L : OAI.NumberTheory.Transcendence.Curves.Line k}
    {A : OAI.NumberTheory.Transcendence.Curves.Cover L} [Finite α] [DecidableEq α] {n : ℕ}
    [OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets]
    [OAI.NumberTheory.Transcendence.Curves.Perfect]
    [OAI.NumberTheory.Transcendence.Curves.CurveTopo]
    [OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit]
    {F : OAI.NumberTheory.Transcendence.Arc.Family A α V}
    {t : OAI.NumberTheory.Transcendence.Arc.Transition (OAI.NumberTheory.Transcendence.Curves.Word α n)}
    (R : F.Route t) {Q : Prop},
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransfer Q →
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
    OAI.NumberTheory.Transcendence.Arc.Available t Q) →
  (OAI.NumberTheory.Transcendence.Curves.ProGalois →
   OAI.NumberTheory.Transcendence.Curves.Perfect →
   OAI.NumberTheory.Transcendence.Curves.CurveTopo →
   OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets →
   OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit →
   OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual →
   OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
   OAI.NumberTheory.Transcendence.Curves.CoverReadyQual) :=
  by
    intro _ hPG hPf hCT hFS hWK hTr hCn
    let := hPG; let := hPf; let := hCT; let := hFS; let := hWK
    exact OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual hTr hCn
theorem step_fold : (∀ {k α V : Type} [Field k] [NumberField k] [Finite V]
    {L : OAI.NumberTheory.Transcendence.Curves.Line k}
    {A : OAI.NumberTheory.Transcendence.Curves.Cover L} [Finite α] [DecidableEq α] {n : ℕ}
    [OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets]
    [OAI.NumberTheory.Transcendence.Curves.Perfect]
    [OAI.NumberTheory.Transcendence.Curves.CurveTopo]
    [OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit]
    {F : OAI.NumberTheory.Transcendence.Arc.Family A α V}
    {t : OAI.NumberTheory.Transcendence.Arc.Transition (OAI.NumberTheory.Transcendence.Curves.Word α n)}
    (R : F.Route t) {Q : Prop},
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransfer Q →
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
    OAI.NumberTheory.Transcendence.Arc.Available t Q) → ((∀ {k α V : Type} [Field k] [NumberField k] [Finite V]
    {L : OAI.NumberTheory.Transcendence.Curves.Line k}
    {A : OAI.NumberTheory.Transcendence.Curves.Cover L} [Finite α] [DecidableEq α] {n : ℕ}
    [OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets]
    [OAI.NumberTheory.Transcendence.Curves.Perfect]
    [OAI.NumberTheory.Transcendence.Curves.CurveTopo]
    [OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit]
    {F : OAI.NumberTheory.Transcendence.Arc.Family A α V}
    {t : OAI.NumberTheory.Transcendence.Arc.Transition (OAI.NumberTheory.Transcendence.Curves.Word α n)}
    (R : F.Route t) {Q : Prop},
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransfer Q →
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
    OAI.NumberTheory.Transcendence.Arc.Available t Q) →
  (OAI.NumberTheory.Transcendence.Curves.ProGalois →
   OAI.NumberTheory.Transcendence.Curves.Perfect →
   OAI.NumberTheory.Transcendence.Curves.CurveTopo →
   OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets →
   OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit →
   OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual →
   OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
   OAI.NumberTheory.Transcendence.Curves.CoverReadyQual)) → OMA.R_oeis_a019609_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := fun h1 h2 => h2 h1
end OMAFold
end

theorem OMA.solution : OMA.R_oeis_a019609_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 :=
  (OMAFold.step_fold OMAFold.fold_H1 OMAFold.fold_H2)
