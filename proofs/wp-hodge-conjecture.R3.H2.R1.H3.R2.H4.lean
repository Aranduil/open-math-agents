import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2

-- Credit: @jangsa. Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H4.
-- Statement by @Hennyrick. Reduction by @William7743.
/-!
# Rational rank for all off-diagonal periods at once

The period map on smooth cycles factors through their image in the
quotient by continuous boundaries. Its rational rank is bounded by
the rank of this image, in turn at most N^(2*k+1) for a single N
depending on X. No restriction on k is needed for this estimate.

The last section proves the rank comparison and the required result.
The smooth tube used for Stokes also suffices for a uniform Betti
bound. Apply Tietze to a smaller closed neighborhood, so the maps on
chains are defined on the full ambient complex. Straighten inside
the tube with vertices in one finite net. The retraction and Stokes
arguments work with the same prism. For Stokes the subdivided cycle
is smooth, while its filling need only be continuous.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407098
-- Credit: @jangsa. Period descent with its geometric inputs below.
namespace HodgePair.Facts
open OMA.S_wp_hodge_conjecture Set

-- Credit: @AnilAlapati, OMA reductions/wp-hodge-conjecture.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/reductions/wp-hodge-conjecture.R1.lean
lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

-- Credit: @William7743. Source: https://github.com/lefttosolve2/open-math-agents/pull/326724
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L851-L862 (via LTS Wiki)
/-- Evaluation of a homogeneous form is equivariant for scalar multiplication,
also at the zero scalar and in degree zero. -/
lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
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
      have hnz : a • z ≠ 0 := smul_ne_zero ha hz
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact ((projPt_eq_iff hnz hz).mpr ⟨a, ha, fun _ => rfl⟩).trans hproj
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
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (sum_mul_star_ne_zero nz)

variable {E : Type} [TopologicalSpace E] {n j : ℕ}

-- My chain lemmas in #326411 and #325942, reproduced locally.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326411
theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

end HodgePair.Facts

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372227
-- Credit: @jangsa
/-
Fine subdivision preserving all smooth periods

The chain homotopy is thin. Each (q+1)-simplex that it uses factors
through the original q-simplex by an affine reparametrization. Its
period against any (q+1)-form is zero by the dimension bound, and
Stokes gives simultaneous preservation of the q-periods. Neither the
Hodge type nor closedness of the test form is needed in positive degree.
Uniform continuity on the finitely many source simplices controls the
mesh.

This file adapts the following merged sources under Apache 2.0.
* @scipher888, PR 366223, wp-hodge-conjecture.R3.H2.R1.H1
  The affine subdivision, chain homotopy and contraction estimates.
* @longvvy, PR 363294, wp-hodge-conjecture.R3.H2.R2.H1
  The simplex calculus and Stokes theorem.
Both sources are taken at 0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91.
See the credited compactness and chain lemmas above.
-/

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
noncomputable section

/-! ### Subdivision on chains -/

def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

lemma pushChain_comp {k : ℕ} {A B C_ : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C_]
    (f : C(B, C_)) (g : C(A, B)) (c : Chain k A) :
    pushChain f (pushChain g c) = pushChain (f.comp g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, pushChain_single, pushChain_single]
    rfl

lemma pushChain_id {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    pushChain (ContinuousMap.id A) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single]
    rfl

lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain (k + 1) A) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs t
  have : c₁ s ≠ 0 ∨ c₂ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [h.1, h.2])
  rcases this with h | h
  · exact h₁ s h t
  · exact h₂ s h t

lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Set A} {Y : Set B} {f : C(A, B)} (hf : ∀ x ∈ X, f x ∈ Y)
    {c : Chain k A} (hc : ChainIn X c) :
    ChainIn Y (pushChain f c) := by
  have hsum : pushChain f c = ∑ s ∈ c.support, Finsupp.single (f.comp s) (c s) := by
    rw [pushChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_single (f.comp s) (c s) fun t => hf (s t) (hc s hs0 t)

lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/-! ### Affine simplices and affine chains inside `BarySimplex m` -/

def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) where
  toFun t :=
    ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
      refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
      calc (∑ r : Fin (m + 1), ∑ i : Fin (k + 1), t.val i * (v i).val r)
          = ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r := Finset.sum_comm
        _ = ∑ i : Fin (k + 1), t.val i * ∑ r : Fin (m + 1), (v i).val r :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (k + 1), t.val i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(v i).property.2, mul_one]
        _ = 1 := t.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

lemma affSimplex_comp {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    (affSimplex v).comp (affSimplex w) = affSimplex (fun i => affSimplex v (w i)) := by
  ext t r
  change (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r) =
    ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r
  calc (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), t.val i * (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), t.val i * ((w i).val j * (v j).val r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
    (⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ :
      Simplex k (BarySimplex (k + 1))) =
    affSimplex (stdVert (k + 1) ∘ i.succAbove) := by
  ext t r
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm t.val)) r =
    ∑ a : Fin (k + 1), t.val a * if r = i.succAbove a then (1 : ℝ) else 0
  by_cases hr : ∃ a : Fin (k + 1), i.succAbove a = r
  · rcases hr with ⟨a₀, rfl⟩
    rw [Finsupp.mapDomain_apply (Fin.succAbove_right_injective)]
    change t.val a₀ = ∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0
    have hsum : (∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0) =
        ∑ a : Fin (k + 1), if a = a₀ then t.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h; simp
      · have hne : i.succAbove a₀ ≠ i.succAbove a := fun heq =>
          h (Fin.succAbove_right_injective heq).symm
        simp [h, hne]
    rw [hsum]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : r ≠ i.succAbove a := fun h => hr ⟨a, h.symm⟩
    simp [hne]

lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun r => (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨fun r => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).property.1 r), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r) = (k : ℝ) + 1 := by
      calc (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r)
          = ∑ _i : Fin (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ => (v i).property.2
        _ = (k : ℝ) + 1 := by simp
    rw [hsum]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp⟩

lemma affSimplex_bary {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    affSimplex v (bary w) = bary (fun i => affSimplex v (w i)) := by
  ext r
  simp only [affSimplex_apply, bary]
  calc (∑ j : Fin (l + 1), ((1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j * (v j).val r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / ((k : ℝ) + 1)) * ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), (w i).val j * (v j).val r :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), (w i).val j * (v j).val r := by
        rw [Finset.sum_comm]

/-! ### Affine chains, cone operator, and `∂² = 0` -/

abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
    affBoundary 0 m (affCone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, affCone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : (Fin (k + 1) → α) → M) (v : Fin (k + 3) → α) :
    (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) = 0 := by
  classical
  have hprod : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hprod]
  let P := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)
  let Q_ := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)]
  change (∑ p ∈ P, _) + (∑ p ∈ Q_, _) = 0
  suffices hneg : (∑ p ∈ Q_, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ P, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) by
    rw [hneg, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun p hp => (p.2.succ, (⟨p.1.val, by
    have hle := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.val) heq
    dsimp at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.succ_inj.mp h1)
  · intro q hq
    simp only [Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hgt : q.2.val < q.1.val := not_le.mp hq
    let p : Fin (k + 3) × Fin (k + 2) :=
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp [p]; omega
      · apply Fin.ext; dsimp [p]
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    have hcomp : p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        p.1.succAbove ∘ p.2.succAbove := succAbove_comp_swap hle
    have hfun : v ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        v ∘ p.1.succAbove ∘ p.2.succAbove := by
      funext x; exact congrArg v (congrFun hcomp x)
    rw [hfun]
    have hpow : (-1 : ℚ) ^ (p.2.succ.val + p.1.val) = -((-1 : ℚ) ^ (p.1.val + p.2.val)) := by
      rw [Fin.val_succ, show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega,
        pow_succ, mul_neg_one]
    change -((-1 : ℚ) ^ (p.1.val + p.2.val) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      ((-1 : ℚ) ^ (p.2.succ.val + p.1.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)
    rw [hpow, neg_smul]

def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (p : BarySimplex m) (c : AffChain k m) :
    affMap f (affCone p c) = affCone (f p) (affMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

/-! ### Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (homotop k w) = homotop k (affSimplex f ∘ w)
  | 0, w => by simp [homotop]
  | k + 1, w => by
    rw [homotop, homotop, affMap_affCone, affSimplex_bary]
    congr 1
    rw [map_sub, map_sub, affMap_single, affMap_subdiv, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_homotop f k (w ∘ i.succAbove)]
    rfl

lemma affBoundary_subdiv :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary k m (subdiv (k + 1) v) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [subdiv, affBoundary_affCone_zero]
    have haug : aug (∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove)) = 0 := by
      simp only [subdiv]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug_single, aug_single]
      norm_num
    rw [haug, zero_smul, sub_zero]
  | k + 1, m, v => by
    rw [subdiv, affBoundary_affCone_succ]
    have hzero : affBoundary k m
        (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary k m (((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • subdiv k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_subdiv k m (v ∘ i.succAbove)]
        rfl
      simp_rw [hterm]
      exact double_face_cancel (fun w => subdiv k w) v
    rw [hzero, map_zero, sub_zero]

lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

lemma affBoundary_homotop_succ :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary (k + 1) m (homotop (k + 1) v) =
        Finsupp.single v 1 - subdiv (k + 1) v -
          ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have h0 : affBoundary 0 m (Finsupp.single v 1 - subdiv 1 v -
        ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • homotop 0 (v ∘ i.succAbove)) = 0 := by
      simp only [homotop, smul_zero, Finset.sum_const_zero, sub_zero, map_sub,
        affBoundary_single, affBoundary_subdiv, one_smul]
      have heq : (∑ i : Fin 2, Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
          ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [subdiv]
      rw [heq, sub_self]
    rw [h0, map_zero, sub_zero]
  | k + 1, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have hzero : affBoundary (k + 1) m (Finsupp.single v 1 - subdiv (k + 2) v -
        ∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sub, map_sub, affBoundary_single, one_smul, affBoundary_subdiv, map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary (k + 1) m (((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 -
          ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove) -
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • homotop k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_homotop_succ k m (v ∘ i.succAbove), smul_sub, smul_sub]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        double_face_cancel (fun w => homotop k w) v, sub_zero]
      have h1 : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℚ)) =
          ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [h1, sub_sub_sub_cancel_right, sub_self]
    rw [hzero, map_zero, sub_zero]

/-! ### Subdivision and homotopy operators on singular chains `Chain k E` -/

def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary k (subdivChain (k + 1) c) = subdivChain k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [subdivChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_subdiv, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subdivChain_single, map_smul, map_smul]
    congr 1
    unfold simplexFace
    rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
        stdVert (k + 1) ∘ i.succAbove := by
      funext a; exact affSimplex_stdVert_apply _ a
    rw [hcomp]

lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
    boundary 0 (homotopChain 0 c) = c - subdivChain 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s q =>
    rw [homotopChain_single, subdivChain_single, map_smul, boundary_pushChain,
      ← evalAff_affBoundary, affBoundary_homotop_zero, map_sub, map_sub,
      evalAff_single, pushChain_single, affSimplex_stdVert, ContinuousMap.comp_id,
      smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary (k + 1) (homotopChain (k + 1) c) + homotopChain k (boundary k c) =
      c - subdivChain (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have h := congrArg₂ (· + ·) hx hy
    have hlhs : boundary (k + 1) (homotopChain (k + 1) x) +
        boundary (k + 1) (homotopChain (k + 1) y) +
        (homotopChain k (boundary k x) + homotopChain k (boundary k y)) =
        (boundary (k + 1) (homotopChain (k + 1) x) + homotopChain k (boundary k x)) +
        (boundary (k + 1) (homotopChain (k + 1) y) + homotopChain k (boundary k y)) := by abel
    rw [hlhs, h]
    abel
  | single s q =>
    rw [homotopChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_homotop_succ,
      map_sub, map_sub, map_sub, map_sub, evalAff_single, pushChain_single,
      affSimplex_stdVert, ContinuousMap.comp_id, map_sum, map_sum, subdivChain_single,
      smul_sub, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : (∑ i : Fin (k + 2), homotopChain k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
        ∑ i : Fin (k + 2), pushChain s (evalAff (((-1 : ℚ) ^ i.val) • homotop k (stdVert (k + 1) ∘ i.succAbove))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homotopChain_single, map_smul, map_smul]
      congr 1
      unfold simplexFace
      rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_homotop]
      have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
          stdVert (k + 1) ∘ i.succAbove := by
        funext a; exact affSimplex_stdVert_apply _ a
      rw [hcomp]
    rw [hsum]
    abel

lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

/-! ### Iterated subdivision and mesh-diameter contraction -/

lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hY : ChainIn Y c) (hc : IsCycle c) :
    ∃ b : Chain (k + 1) E, ChainIn Y b ∧ boundary k b = c - (subdivChain k)^[r] c := by
  refine ⟨∑ t ∈ Finset.range r, homotopChain k ((subdivChain k)^[t] c), ?_, ?_⟩
  · refine chainIn_sum (Finset.range r) _ fun t _ => ?_
    exact chainIn_homotopChain (chainIn_subdivIter t hY)
  · rw [map_sum]
    have hterm : ∀ t ∈ Finset.range r,
        boundary k (homotopChain k ((subdivChain k)^[t] c)) =
          (subdivChain k)^[t] c - (subdivChain k)^[t + 1] c := by
      intro t _
      rw [boundary_homotopChain_of_isCycle (isCycle_subdivIter t hc), Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm]
    clear hterm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Affine-level iterated subdivision operator `AffChain k m →ₗ[ℚ] AffChain k m`. -/
def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
    subdivChain k (evalAff c) = evalAff (subdivAff k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, subdivChain_single, subdivAff_single, map_smul,
      ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex v ∘ stdVert k = v := by
      funext a; exact affSimplex_stdVert_apply v a
    rw [hcomp]

lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

/-! ### Metric diameter contraction in `BarySimplex m` -/

lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
    dist x y ≤ 1 := by
  rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
  intro r
  rw [Real.dist_eq]
  have hx0 : 0 ≤ x.val r := x.property.1 r
  have hy0 : 0 ≤ y.val r := y.property.1 r
  have hx1 : x.val r ≤ 1 := by
    calc x.val r ≤ ∑ i : Fin (m + 1), x.val i :=
          Finset.single_le_sum (fun i _ => x.property.1 i) (Finset.mem_univ r)
      _ = 1 := x.property.2
  have hy1 : y.val r ≤ 1 := by
    calc y.val r ≤ ∑ i : Fin (m + 1), y.val i :=
          Finset.single_le_sum (fun i _ => y.property.1 i) (Finset.mem_univ r)
      _ = 1 := y.property.2
  rw [abs_le]
  constructor <;> linarith

lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (x y : BarySimplex k) :
    dist (affSimplex v x) (affSimplex v y) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq, affSimplex_apply, affSimplex_apply]
  have hdiff : (∑ i : Fin (k + 1), x.val i * (v i).val r) -
      (∑ j : Fin (k + 1), y.val j * (v j).val r) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r) := by
    have h1 : (∑ i : Fin (k + 1), x.val i * (v i).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc x.val i * (v i).val r = x.val i * (∑ j : Fin (k + 1), y.val j) * (v i).val r := by
            rw [y.property.2, mul_one]
        _ = (∑ j : Fin (k + 1), x.val i * y.val j) * (v i).val r := by rw [Finset.mul_sum]
        _ = ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin (k + 1), y.val j * (v j).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v j).val r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc y.val j * (v j).val r = (∑ i : Fin (k + 1), x.val i) * y.val j * (v j).val r := by
            rw [x.property.2, one_mul]
        _ = (∑ i : Fin (k + 1), x.val i * y.val j) * (v j).val r := by rw [Finset.sum_mul]
        _ = ∑ i : Fin (k + 1), x.val i * y.val j * (v j).val r := Finset.sum_mul _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)|
      ≤ ∑ i : Fin (k + 1), |∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (x.property.1 i) (y.property.1 j))]
        have hcoord : |(v i).val r - (v j).val r| ≤ D := by
          have := dist_le_pi_dist (v i).val (v j).val r
          rw [Real.dist_eq] at this
          exact this.trans (hv i j)
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg (x.property.1 i) (y.property.1 j))
    _ = D := by
        have : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D) =
            (∑ i : Fin (k + 1), x.val i) * (∑ j : Fin (k + 1), y.val j) * D := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [this, x.property.2, y.property.2, one_mul, one_mul]

lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (a : Fin (k + 1)) :
    dist (bary v) (v a) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq]
  change |(1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r| ≤ _
  have hdiff : (1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r =
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsum_va : (∑ i : Fin (k + 1), (v a).val r) = ((k : ℝ) + 1) * (v a).val r := by
      simp
    have herase : (∑ i : Fin (k + 1), ((v i).val r - (v a).val r)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← herase, Finset.sum_sub_distrib, hsum_va]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
  have hcard : (Finset.univ.erase a).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  calc (1 / ((k : ℝ) + 1)) * |∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r)|
      ≤ (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, |(v i).val r - (v a).val r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((k : ℝ) + 1)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have := dist_le_pi_dist (v i).val (v a).val r
        rw [Real.dist_eq] at this
        exact this.trans (hv i a)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring

lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (t : BarySimplex k) :
    dist (bary v) (affSimplex v t) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq, affSimplex_apply]
  have hdiff : (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r =
      ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
    calc (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r
        = (∑ i : Fin (k + 1), t.val i) * (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [t.property.2, one_mul]
      _ = (∑ i : Fin (k + 1), t.val i * (bary v).val r) - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r)|
      ≤ ∑ i : Fin (k + 1), |t.val i * ((bary v).val r - (v i).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), t.val i * (((k : ℝ) / ((k : ℝ) + 1)) * D) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
        have hcoord : |(bary v).val r - (v i).val r| ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
          have := dist_le_pi_dist (bary v).val (v i).val r
          rw [Real.dist_eq] at this
          exact this.trans (dist_bary_vertex_le hD v hv i)
        exact mul_le_mul_of_nonneg_left hcoord (t.property.1 i)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [← Finset.sum_mul, t.property.2, one_mul]

lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
    {w : Fin (k + 2) → BarySimplex m} (hw : affCone p c w ≠ 0) :
    ∃ w' : Fin (k + 1) → BarySimplex m, c w' ≠ 0 ∧ w = Fin.cons p w' := by
  have hsum : affCone p c = ∑ w' ∈ c.support, Finsupp.single (Fin.cons p w') (c w') := by
    rw [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun w' _ => by simp
  rw [hsum, Finsupp.finsetSum_apply] at hw
  obtain ⟨w', hw'mem, hw'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨w', Finsupp.mem_support_iff.mp hw'mem, ?_⟩
  by_contra hne
  exact hw'ne (Finsupp.single_eq_of_ne hne)

lemma subdiv_support_diam :
    ∀ (k m : ℕ) {D : ℝ}, 0 ≤ D →
      ∀ (v : Fin (k + 1) → BarySimplex m),
        (∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D) →
        ∀ w : Fin (k + 1) → BarySimplex m, subdiv k v w ≠ 0 →
          (∀ c : Fin (k + 1), ∃ t : BarySimplex k, w c = affSimplex v t) ∧
          (∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D)
  | 0, m, D, hD, v, _, w, hw => by
    have heq : w = v := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨fun c => ⟨stdVert 0 c, (affSimplex_stdVert_apply w c).symm⟩, fun a b => ?_⟩
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | k + 1, m, D, hD, v, hv, w, hw => by
    simp only [subdiv] at hw
    obtain ⟨w', hw'ne, rfl⟩ := support_affCone_mem (bary v) _ hw
    rw [Finsupp.finsetSum_apply] at hw'ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'ne
    have hsub_ne : subdiv k (v ∘ i.succAbove) w' ≠ 0 := by
      intro h0; exact hi (by simp [h0])
    have hv_i : ∀ a b : Fin (k + 1), dist ((v ∘ i.succAbove) a) ((v ∘ i.succAbove) b) ≤ D :=
      fun a b => hv (i.succAbove a) (i.succAbove b)
    obtain ⟨hconv', hdiam'⟩ := subdiv_support_diam k m hD (v ∘ i.succAbove) hv_i w' hsub_ne
    have hconv_v : ∀ c : Fin (k + 1), ∃ t : BarySimplex (k + 1), w' c = affSimplex v t := by
      intro c
      obtain ⟨t', ht'⟩ := hconv' c
      refine ⟨affSimplex (stdVert (k + 1) ∘ i.succAbove) t', ?_⟩
      rw [ht']
      have hface := simplexFace_affSimplex v i
      unfold simplexFace at hface
      rw [stdSimplex_map_eq_affSimplex] at hface
      exact (congrArg (fun (f : Simplex k (BarySimplex m)) => f t') hface).symm
    have hratio : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨fun c => ?_, fun a b => ?_⟩
    · cases c using Fin.cases with
      | zero =>
        refine ⟨bary (stdVert (k + 1)), ?_⟩
        rw [Fin.cons_zero, affSimplex_bary]
        congr 1
        funext j; exact (affSimplex_stdVert_apply v j).symm
      | succ c' =>
        rw [Fin.cons_succ]
        exact hconv_v c'
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp; positivity
        | succ b' =>
          rw [Fin.cons_zero, Fin.cons_succ]
          obtain ⟨t, ht⟩ := hconv_v b'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          rw [Fin.cons_succ, Fin.cons_zero, dist_comm]
          obtain ⟨t, ht⟩ := hconv_v a'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
        | succ b' =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact (hdiam' a' b').trans (mul_le_mul_of_nonneg_right hratio hD)

lemma subdivAffIter_diam (k : ℕ) :
    ∀ r : ℕ, ∀ w : Fin (k + 1) → BarySimplex k,
      ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))) w ≠ 0 →
        ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro w hw a b
    have heq : w = stdVert k := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    simpa using dist_le_one_barySimplex (stdVert k a) (stdVert k b)
  | succ r ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))
    have hsum : subdivAff k k c = ∑ v ∈ c.support, c v • subdiv k v := by
      rw [subdivAff, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hsum, Finsupp.finsetSum_apply] at hw
    obtain ⟨v, hvmem, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsub_ne : subdiv k v w ≠ 0 := by
      intro h0; exact hvne (by simp [h0])
    have hv_diam := ih v (Finsupp.mem_support_iff.mp hvmem)
    have hD0 : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by positivity
    have hstep := (subdiv_support_diam k k hD0 v hv_diam w hsub_ne).2 a b
    simpa [pow_succ'] using hstep

/-! ### Compactness of `BarySimplex j` -/

lemma isCompact_barySimplex (j : ℕ) :
    IsCompact (Set.univ : Set (BarySimplex j)) := by
  have hsub : _root_.stdSimplex ℝ (Fin (j + 1)) ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ r : Fin (j + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (j + 1))) := by
    have heq : _root_.stdSimplex ℝ (Fin (j + 1)) =
        (⋂ i : Fin (j + 1), {x : Fin (j + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (j + 1) → ℝ | ∑ i : Fin (j + 1), x i = 1} := by
      ext x; simp [_root_.stdSimplex]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have hcomp_box : IsCompact (Set.pi Set.univ (fun _ : Fin (j + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (hcomp_box.of_isClosed_subset hclosed hsub)
  exact isCompact_univ

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
noncomputable section

open Filter MeasureTheory Set Topology
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! ### Simplex calculus and Stokes -/

lemma not_offDiagonalTest_zero {n d : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) (2 * 0)} : ¬ OffDiagonalTest X d 0 ω := by
  rintro ⟨_, a, b, hab, hne, _⟩
  omega

/-- Pullback of an ambient `m`-form `ω` along a map `r`. -/
noncomputable def pullbackForm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (r : E → F) (ω : AmbientForm F m) : AmbientForm E m :=
  fun x => (ω (r x)).compContinuousLinearMap (fderiv ℝ r x)

lemma contDiff_compContinuousLinearMap_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (m : ℕ) :
    ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) := by
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  let IdxE := Fin m → Fin (Module.finrank ℝ E)
  let evE : (E [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ] (IdxE → ℂ) :=
    { toFun := fun A idx => A (fun i => bE (idx i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevE_inj : Function.Injective evE := by
    intro A₁ A₂ h
    apply ContinuousAlternatingMap.ext
    intro v
    have h1 : A₁.toMultilinearMap = A₂.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => bE) fun idx => congrFun h idx
    exact congrArg (fun M => M v) h1
  obtain ⟨L_lin, hL_lin⟩ := evE.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hevE_inj)
  let L : (IdxE → ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) := L_lin.toContinuousLinearMap
  have hL_left : ∀ A : E [⋀^Fin m]→L[ℝ] ℂ, L (evE A) = A := fun A =>
    LinearMap.congr_fun hL_lin A
  have hev_eq : ∀ (p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F)) (idx : IdxE),
      evE (p.1.compContinuousLinearMap p.2) idx =
        ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) := by
    intro p idx
    change p.1 (fun i => p.2 (bE (idx i))) = _
    have hexp : (fun i : Fin m => p.2 (bE (idx i))) =
        fun i => ∑ j : Fin (Module.finrank ℝ F), bF.repr (p.2 (bE (idx i))) j • bF j := by
      ext i
      exact (bF.sum_repr (p.2 (bE (idx i)))).symm
    rw [hexp]
    have hml := p.1.toMultilinearMap.map_sum_finset
      (fun i j => bF.repr (p.2 (bE (idx i))) j • bF j)
      (fun _ => (Finset.univ : Finset (Fin (Module.finrank ℝ F))))
    change p.1.toMultilinearMap (fun i => ∑ j ∈ Finset.univ, bF.repr (p.2 (bE (idx i))) j • bF j) = _
    rw [hml]
    have hpi_univ : (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin (Module.finrank ℝ F)))) = Finset.univ := by
      ext k; simp
    rw [hpi_univ]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact p.1.toMultilinearMap.map_smul_univ (fun i => bF.repr (p.2 (bE (idx i))) (k i)) (fun i => bF (k i))
  have hcomp_smooth : ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => evE (p.1.compContinuousLinearMap p.2)) := by
    rw [contDiff_pi]
    intro idx
    have heq_idx : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        evE (p.1.compContinuousLinearMap p.2) idx) =
        fun p => ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) :=
      funext fun p => hev_eq p idx
    rw [heq_idx]
    refine ContDiff.sum fun k _ => ?_
    have hprod : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        ∏ i ∈ (Finset.univ : Finset (Fin m)), bF.repr (p.2 (bE (idx i))) (k i)) := by
      classical
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
        have hstep : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
            ∏ i ∈ insert a s, bF.repr (p.2 (bE (idx i))) (k i)) =
            fun p => bF.repr (p.2 (bE (idx a))) (k a) *
              ∏ i ∈ s, bF.repr (p.2 (bE (idx i))) (k i) := by
          ext p; exact Finset.prod_insert ha
        rw [hstep]
        let coord : F →L[ℝ] ℝ := (bF.coord (k a)).toContinuousLinearMap
        let ev_g : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (bE (idx a))
        exact ((coord.comp ev_g).contDiff.comp contDiff_snd).mul ih
    have hval : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        p.1 (fun i => bF (k i))) :=
      (ContinuousAlternatingMap.apply ℝ F ℂ (fun i => bF (k i))).contDiff.comp contDiff_fst
    exact hprod.smul hval
  have heq : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) =
      fun p => L (evE (p.1.compContinuousLinearMap p.2)) := by
    ext p v; rw [hL_left]
  rw [heq]
  exact L.contDiff.comp hcomp_smooth

lemma contDiffOn_fderiv_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) :
    ContDiffOn ℝ CInf (fderiv ℝ f) U := by
  refine contDiffOn_infty.mpr fun r => ?_
  have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
  have hr : ContDiffOn ℝ ((r : ℕ∞) + 1) f U := by
    simpa using hf.of_le hle
  exact (hr.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu =>
    (fderivWithin_of_isOpen hU hu).symm

lemma contDiffOn_pullbackForm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {U : Set E} {V : Set F} {r : E → F} {ω : AmbientForm F m}
    (hU : IsOpen U) (hr : ContDiffOn ℝ CInf r U)
    (hmaps : Set.MapsTo r U V) (hω : ContDiffOn ℝ CInf ω V) :
    ContDiffOn ℝ CInf (pullbackForm r ω) U := by
  have h1 : ContDiffOn ℝ CInf (fun x => ω (r x)) U := hω.comp hr hmaps
  have h2 : ContDiffOn ℝ CInf (fderiv ℝ r) U := contDiffOn_fderiv_of_contDiffOn hU hr
  exact (contDiff_compContinuousLinearMap_pair (E := E) (F := F) m).comp_contDiffOn (h1.prodMk h2)

lemma minSmoothness_two_le_CInf : minSmoothness ℝ 2 ≤ CInf := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

/-- The open standard `m`-simplex in `Param m = Fin m → ℝ`. -/
def openSimplex (m : ℕ) : Set (Param m) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

lemma openSimplex_isOpen (m : ℕ) : IsOpen (openSimplex m) := by
  have h1 : IsOpen {u : Param m | ∀ i, 0 < u i} := by
    have : {u : Param m | ∀ i, 0 < u i} = ⋂ i : Fin m, {u : Param m | 0 < u i} := by
      ext u; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen {u : Param m | ∑ i, u i < 1} :=
    isOpen_lt (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma openSimplex_subset_stdSimplex (m : ℕ) : openSimplex m ⊆ stdSimplex m := fun _ hu =>
  ⟨fun i => (hu.1 i).le, hu.2.le⟩

lemma volume_hyperplane_coord_eq_zero (m : ℕ) (i : Fin m) :
    volume {u : Param m | u i = 0} = 0 := by
  let S : Submodule ℝ (Param m) := LinearMap.ker (LinearMap.proj i)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ S := by rw [htop]; trivial
    simp [S] at hmem
  exact Measure.addHaar_submodule volume S hS_ne

lemma volume_hyperplane_sum_eq_one {m : ℕ} (hm : 1 ≤ m) :
    volume {u : Param m | ∑ i, u i = 1} = 0 := by
  let S : Submodule ℝ (Param m) :=
    LinearMap.ker (∑ i : Fin m, LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    let e0 : Param m := Pi.single ⟨0, hm⟩ (1 : ℝ)
    have hmem : e0 ∈ S := by rw [htop]; trivial
    have hsum : ∑ i : Fin m, e0 i = 0 := by
      simpa [S, LinearMap.sum_apply] using hmem
    have h1 : ∑ i : Fin m, e0 i = 1 := by simp [e0]
    linarith
  let e0 : Param m := Pi.single ⟨0, hm⟩ (1 : ℝ)
  have heq : {u : Param m | ∑ i, u i = 1} = (fun u => u + (-e0)) ⁻¹' (S : Set (Param m)) := by
    ext u
    simp only [Set.mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker, LinearMap.sum_apply,
      LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Set.mem_ofPred_eq]
    have h1 : ∑ i : Fin m, e0 i = 1 := by simp [e0]
    rw [h1]
    constructor <;> intro h <;> linarith
  rw [heq, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume S hS_ne

lemma stdSimplex_ae_eq_openSimplex {m : ℕ} (hm : 1 ≤ m) :
    (stdSimplex m : Set (Param m)) =ᵐ[volume] openSimplex m := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : stdSimplex m \ openSimplex m ⊆
        (⋃ i : Fin m, {u : Param m | u i = 0}) ∪ {u : Param m | ∑ i, u i = 1} := by
      intro u ⟨hu_std, hu_not⟩
      by_cases hsum : ∑ i, u i = 1
      · exact Or.inr hsum
      · left
        have hlt : ∑ i, u i < 1 := lt_of_le_of_ne hu_std.2 hsum
        have hnotall : ¬ ∀ i, 0 < u i := fun hall => hu_not ⟨hall, hlt⟩
        push Not at hnotall
        obtain ⟨i, hi⟩ := hnotall
        exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hu_std.1 i)⟩
    refine measure_mono_null hsub (measure_union_null ?_ (volume_hyperplane_sum_eq_one hm))
    exact measure_iUnion_null fun i => volume_hyperplane_coord_eq_zero m i
  · rw [Set.sdiff_eq_empty.mpr (openSimplex_subset_stdSimplex m), measure_empty]

/-- Map an affine point `u ∈ stdSimplex m` to the barycentric simplex `BarySimplex m`. -/
def affineToBary {m : ℕ} (u : Param m) (hu : u ∈ stdSimplex m) : BarySimplex m :=
  ⟨Fin.cons (1 - ∑ i, u i) u, by
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using sub_nonneg.mpr hu.2
      · simpa using hu.1 i
    · rw [Fin.sum_univ_succ]
      simp⟩

lemma simplexExtension_mem_of_chainIn {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {s : Simplex m E} (hsX : ∀ t, s t ∈ X) (hsm : IsSmoothSimplex s)
    {u : Param m} (hu : u ∈ stdSimplex m) :
    simplexExtension s u ∈ X := by
  have hspec := Classical.choose_spec hsm
  have hEq : simplexExtension s = Classical.choose hsm := by
    simp [simplexExtension, hsm]
  rw [hEq]
  have hb := hspec.2 (affineToBary u hu)
  have harg : (fun i : Fin m => (affineToBary u hu).val i.succ) = u := by
    ext i; simp [affineToBary]
  rw [harg] at hb
  rw [hb]
  exact hsX (affineToBary u hu)

lemma simplexExtension_contDiff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex m E} (hsm : IsSmoothSimplex s) :
    ContDiff ℝ CInf (simplexExtension s) := by
  have hspec := Classical.choose_spec hsm
  have hEq : simplexExtension s = Classical.choose hsm := by
    simp [simplexExtension, hsm]
  rw [hEq]
  exact contDiff_infty.mpr fun r => hspec.1 r

/-- Compactness of `stdSimplex m ⊆ Param m`. -/
lemma isCompact_stdSimplex (m : ℕ) : IsCompact (stdSimplex m) := by
  have hclosed : IsClosed (stdSimplex m) := by
    have h1 : IsClosed {u : Param m | ∀ i, 0 ≤ u i} := by
      have : {u : Param m | ∀ i, 0 ≤ u i} = ⋂ i : Fin m, {u : Param m | 0 ≤ u i} := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : Param m | ∑ i, u i ≤ 1} :=
      isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : stdSimplex m ⊆ Metric.closedBall (0 : Param m) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hu.1 i)]
    exact (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2
  exact (isCompact_closedBall (0 : Param m) 1).of_isClosed_subset hclosed hsub

lemma measurableSet_stdSimplex (m : ℕ) : MeasurableSet (stdSimplex m) :=
  (isCompact_stdSimplex m).measurableSet

/-- Affine face map `faceMap a : Param q → Param (q + 1)` corresponding to `stdSimplex.map a.succAbove`. -/
def faceMap {q : ℕ} (a : Fin (q + 2)) (u : Param q) : Param (q + 1) :=
  Fin.cases (Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u)
    (fun r => r.insertNth (α := fun _ => ℝ) 0 u) a

lemma faceMap_zero {q : ℕ} (u : Param q) :
    faceMap (0 : Fin (q + 2)) u = Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u := rfl

lemma faceMap_succ {q : ℕ} (r : Fin (q + 1)) (u : Param q) :
    faceMap r.succ u = r.insertNth (α := fun _ => ℝ) 0 u := rfl

lemma faceMap_bary {q : ℕ} (a : Fin (q + 2)) (t : BarySimplex q) :
    faceMap a (fun j => t.val j.succ) = fun i => (_root_.stdSimplex.map a.succAbove t).val i.succ := by
  have hsum : 1 - ∑ j : Fin q, t.val j.succ = t.val 0 := by
    have ht1 : ∑ k : Fin (q + 1), t.val k = 1 := t.property.2
    rw [Fin.sum_univ_succ] at ht1
    linarith
  have hmap_apply : ∀ (b : Fin (q + 2)) (k : Fin (q + 2)),
      (_root_.stdSimplex.map b.succAbove t).val k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => b.succAbove j = k), t.val j := fun b k => by
    change FunOnFinite.linearMap ℝ ℝ b.succAbove t.val k = _
    rw [FunOnFinite.linearMap_apply_apply]
  refine Fin.cases ?_ (fun r => ?_) a
  · ext i
    rw [faceMap_zero, hmap_apply 0]
    have hfilt : Finset.univ.filter (fun j : Fin (q + 1) => (0 : Fin (q + 2)).succAbove j = i.succ) = {i} := by
      ext j
      simp
    rw [hfilt, Finset.sum_singleton]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hsum]
    · simp
  · ext i
    rw [faceMap_succ, hmap_apply r.succ]
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · have hfilt : Finset.univ.filter (fun k : Fin (q + 1) => r.succ.succAbove k = r.succ) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact r.succ.succAbove_ne k
      rw [hfilt, Finset.sum_empty, Fin.insertNth_apply_same]
    · have hfilt : Finset.univ.filter (fun k : Fin (q + 1) => r.succ.succAbove k = (r.succAbove j).succ) = {j.succ} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [← Fin.succ_succAbove_succ r j]
        exact (Fin.succAbove_right_injective (p := r.succ)).eq_iff
      rw [hfilt, Finset.sum_singleton, Fin.insertNth_apply_succAbove]

lemma faceMap_mapsTo {q : ℕ} (a : Fin (q + 2)) {u : Param q} (hu : u ∈ S_wp_hodge_conjecture.stdSimplex q) :
    faceMap a u ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · rw [faceMap_zero]
    refine ⟨fun i => Fin.cases (by simpa using sub_nonneg.mpr hu.2) (fun j => by simpa using hu.1 j) i, ?_⟩
    rw [Fin.sum_univ_succ]
    simp
  · rw [faceMap_succ]
    refine ⟨fun i => Fin.succAboveCases r (by simp) (fun j => by simpa using hu.1 j) i, ?_⟩
    rw [Fin.sum_univ_succAbove _ r]
    simpa using hu.2

lemma faceMap_contDiff {q : ℕ} (a : Fin (q + 2)) : ContDiff ℝ CInf (faceMap a) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have heq : (fun u : Param q => faceMap (0 : Fin (q + 2)) u 0) = fun u => 1 - ∑ j : Fin q, u j := by
        ext u; simp [faceMap_zero]
      rw [heq]
      exact contDiff_const.sub (ContDiff.sum fun j _ =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff)
    · have heq : (fun u : Param q => faceMap (0 : Fin (q + 2)) u j.succ) = fun u => u j := by
        ext u; simp [faceMap_zero]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff
  · rw [contDiff_pi]
    intro i
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · have heq : (fun u : Param q => faceMap r.succ u r) = fun _ => 0 := by
        ext u; simp [faceMap_succ]
      rw [heq]; exact contDiff_const
    · have heq : (fun u : Param q => faceMap r.succ u (r.succAbove j)) = fun u => u j := by
        ext u; simp [faceMap_succ]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff

lemma faceMap_succ_fderiv {q : ℕ} (r : Fin (q + 1)) (u : Param q) (j : Fin q) :
    fderiv ℝ (faceMap r.succ) u (Pi.single j (1 : ℝ)) = Pi.single (r.succAbove j) (1 : ℝ) := by
  let L : Param q →L[ℝ] Param (q + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => r.insertNth (α := fun _ => ℝ) 0 v
        map_add' := fun v₁ v₂ => by
          ext i; refine Fin.succAboveCases r (by simp) (fun k => by simp) i
        map_smul' := fun c v => by
          ext i; refine Fin.succAboveCases r (by simp) (fun k => by simp) i }
  have hEq : faceMap r.succ = L := by ext v i; rfl
  rw [hEq, L.hasFDerivAt.fderiv]
  ext i
  refine Fin.succAboveCases r ?_ (fun k => ?_) i
  · simp [L, (r.succAbove_ne j).symm]
  · simp [L, Pi.single_apply, (Fin.succAbove_right_injective (p := r)).eq_iff]

lemma faceMap_zero_fderiv {q : ℕ} (u : Param q) (j : Fin q) :
    fderiv ℝ (faceMap (0 : Fin (q + 2))) u (Pi.single j (1 : ℝ)) =
      Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ) := by
  let L : Param q →L[ℝ] Param (q + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => Fin.cons (α := fun _ => ℝ) (- ∑ k : Fin q, v k) v
        map_add' := fun v₁ v₂ => by
          ext i; refine Fin.cases (by simp [Finset.sum_add_distrib]; ring) (fun k => by simp) i
        map_smul' := fun c v => by
          ext i; refine Fin.cases (by simp [← Finset.mul_sum, smul_eq_mul]) (fun k => by simp) i }
  let c0 : Param (q + 1) := Pi.single (0 : Fin (q + 1)) (1 : ℝ)
  have hEq : faceMap (0 : Fin (q + 2)) = fun v => c0 + L v := by
    ext v i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [faceMap_zero, c0, L, sub_eq_add_neg]
    · simp [faceMap_zero, c0, L]
  have hfd : HasFDerivAt (faceMap (0 : Fin (q + 2))) L u := by
    rw [hEq]
    exact L.hasFDerivAt.const_add c0
  rw [hfd.fderiv]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [L, Pi.single_apply]
  · simp [L, Pi.single_apply]

/-- Smoothness and period evaluation on a face of a smooth simplex. -/
lemma isSmoothSimplex_simplexFace {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex (q + 1) E} (hsm : IsSmoothSimplex s) (a : Fin (q + 2)) :
    IsSmoothSimplex (simplexFace s a) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  refine ⟨g ∘ faceMap a, fun r => (hg_sm.comp (faceMap_contDiff a)).of_le (WithTop.coe_le_coe.mpr le_top),
    fun t => ?_⟩
  change g (faceMap a (fun j => t.val j.succ)) = s (_root_.stdSimplex.map a.succAbove t)
  rw [faceMap_bary a t]
  have hspec := Classical.choose_spec hsm
  have hEq : g = Classical.choose hsm := by simp [g, simplexExtension, hsm]
  rw [hEq]
  exact hspec.2 (_root_.stdSimplex.map a.succAbove t)

lemma simplexPeriod_simplexFace {n q : ℕ} (hq : 1 ≤ q)
    (α : AmbientForm (HSpace n) q) {s : Simplex (q + 1) (HSpace n)}
    (hsm : IsSmoothSimplex s) (a : Fin (q + 2)) :
    simplexPeriod α (simplexFace s a) =
      ∫ u in S_wp_hodge_conjecture.stdSimplex q,
        (pullbackForm (simplexExtension s) α) (faceMap a u)
          (fun j => fderiv ℝ (faceMap a) u (Pi.single j (1 : ℝ))) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  have hface_sm : IsSmoothSimplex (simplexFace s a) := isSmoothSimplex_simplexFace hsm a
  let g_a := simplexExtension (simplexFace s a)
  have hga_sm : ContDiff ℝ CInf g_a := simplexExtension_contDiff hface_sm
  have hga_eq : ∀ u ∈ S_wp_hodge_conjecture.stdSimplex q, g_a u = g (faceMap a u) := by
    intro u hu
    have hspec_a := Classical.choose_spec hface_sm
    have hEq_a : g_a = Classical.choose hface_sm := by simp [g_a, simplexExtension, hface_sm]
    have hspec_s := Classical.choose_spec hsm
    have hEq_s : g = Classical.choose hsm := by simp [g, simplexExtension, hsm]
    have hb := hspec_a.2 (affineToBary u hu)
    have harg : (fun j : Fin q => (affineToBary u hu).val j.succ) = u := by
      ext j; simp [affineToBary]
    rw [harg] at hb
    rw [hEq_a, hb]
    change s (_root_.stdSimplex.map a.succAbove (affineToBary u hu)) = g (faceMap a u)
    rw [hEq_s, ← hspec_s.2 (_root_.stdSimplex.map a.succAbove (affineToBary u hu)), ← faceMap_bary a, harg]
  dsimp only [simplexPeriod]
  change (∫ u in S_wp_hodge_conjecture.stdSimplex q, α (g_a u) (fun j => fderiv ℝ g_a u (Pi.single j (1 : ℝ)))) = _
  rw [setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hq),
    setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hq)]
  refine setIntegral_congr_fun (openSimplex_isOpen q).measurableSet fun u hu => ?_
  have hev : g_a =ᶠ[𝓝 u] g ∘ faceMap a := by
    filter_upwards [(openSimplex_isOpen q).mem_nhds hu] with v hv
    exact hga_eq v (openSimplex_subset_stdSimplex q hv)
  have hg_diff : DifferentiableAt ℝ g (faceMap a u) :=
    hg_sm.contDiffAt.differentiableAt (by simp [CInf])
  have hf_diff : DifferentiableAt ℝ (faceMap a) u :=
    (faceMap_contDiff a).contDiffAt.differentiableAt (by simp [CInf])
  have hfd : fderiv ℝ g_a u = (fderiv ℝ g (faceMap a u)).comp (fderiv ℝ (faceMap a) u) := by
    rw [hev.fderiv_eq]
    exact (hg_diff.hasFDerivAt.comp u hf_diff.hasFDerivAt).fderiv
  rw [hga_eq u (openSimplex_subset_stdSimplex q hu), hfd]
  rfl

/-- Fubini + 1D FTC on `stdSimplex (q + 1)` for a smooth function `F : Param (q + 1) → ℂ`. -/
lemma integral_stdSimplex_partial_deriv {q : ℕ} {W : Set (Param (q + 1))} {F : Param (q + 1) → ℂ}
    (hW : IsOpen W) (hSW : S_wp_hodge_conjecture.stdSimplex (q + 1) ⊆ W) (hF : ContDiffOn ℝ CInf F W)
    (r : Fin (q + 1)) :
    (∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), fderiv ℝ F t (Pi.single r (1 : ℝ))) =
      ∫ u in S_wp_hodge_conjecture.stdSimplex q,
        (F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
         F (r.insertNth (α := fun _ => ℝ) 0 u)) := by
  let e : Param (q + 1) ≃ᵐ ℝ × Param q :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) r
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) r
  have he_symm : MeasurePreserving e.symm volume volume := he.symm
  let f : Param (q + 1) → ℂ := fun t => fderiv ℝ F t (Pi.single r (1 : ℝ))
  have hf_cont : ContinuousOn f (S_wp_hodge_conjecture.stdSimplex (q + 1)) := by
    have hfd : ContinuousOn (fderiv ℝ F) W := (contDiffOn_fderiv_of_contDiffOn hW hF).continuousOn
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single r (1 : ℝ))).continuous.comp_continuousOn (hfd.mono hSW)
  have hf_intOn : IntegrableOn f (S_wp_hodge_conjecture.stdSimplex (q + 1)) volume :=
    hf_cont.integrableOn_compact (isCompact_stdSimplex (q + 1))
  have hpre_eq : ∀ (s : ℝ) (u : Param q),
      e.symm (s, u) ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) ↔
        u ∈ S_wp_hodge_conjecture.stdSimplex q ∧ s ∈ Set.Icc (0 : ℝ) (1 - ∑ j : Fin q, u j) := by
    intro s u
    have hsymm : e.symm (s, u) = r.insertNth (α := fun _ => ℝ) s u := rfl
    rw [hsymm]
    simp only [S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hnn, hsum⟩
      rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same] at hsum
      have hsum' : s + ∑ j : Fin q, u j ≤ 1 := by simpa using hsum
      have hs0 : 0 ≤ s := by simpa using hnn r
      have hu0 : ∀ j : Fin q, 0 ≤ u j := fun j => by simpa using hnn (r.succAbove j)
      exact ⟨⟨hu0, by linarith⟩, hs0, by linarith⟩
    · rintro ⟨⟨hu0, husum⟩, hs0, hsle⟩
      refine ⟨fun i => Fin.succAboveCases r (by simpa using hs0) (fun j => by simpa using hu0 j) i, ?_⟩
      rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same]
      have : (∑ j : Fin q, r.insertNth (α := fun _ => ℝ) s u (r.succAbove j)) = ∑ j : Fin q, u j := by
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [this]
      linarith
  have h_emb := he_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f (S_wp_hodge_conjecture.stdSimplex (q + 1))
  rw [← h_emb, ← integral_indicator (e.symm.measurable (measurableSet_stdSimplex (q + 1)))]
  have hint_prod : Integrable ((e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm)) volume := by
    rw [integrable_indicator_iff (e.symm.measurable (measurableSet_stdSimplex (q + 1)))]
    exact (he_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hf_intOn
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ u : Param q,
      (∫ s : ℝ, (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
        (S_wp_hodge_conjecture.stdSimplex q).indicator
          (fun u => F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
                    F (r.insertNth (α := fun _ => ℝ) 0 u)) u := by
    intro u
    by_cases hu : u ∈ S_wp_hodge_conjecture.stdSimplex q
    · rw [Set.indicator_of_mem hu]
      let b : ℝ := 1 - ∑ j : Fin q, u j
      have hb : 0 ≤ b := sub_nonneg.mpr hu.2
      have hind_eq : (fun s : ℝ => (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
          (Set.Icc (0 : ℝ) b).indicator (fun s => f (r.insertNth (α := fun _ => ℝ) s u)) := by
        ext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) b
        · have hm : (s, u) ∈ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := (hpre_eq s u).mpr ⟨hu, hs⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hs]; rfl
        · have hnm : (s, u) ∉ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := fun h => hs ((hpre_eq s u).mp h).2
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hs]
      rw [hind_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb]
      -- Apply 1D FTC to s ↦ F (r.insertNth s u) on [0, b]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b,
          HasDerivAt (fun τ : ℝ => F (r.insertNth (α := fun _ => ℝ) τ u))
            (f (r.insertNth (α := fun _ => ℝ) s u)) s := by
        intro s hs
        rw [Set.uIcc_of_le hb] at hs
        have hmem_S : r.insertNth (α := fun _ => ℝ) s u ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) :=
          (hpre_eq s u).mpr ⟨hu, hs⟩
        have hF_at : HasFDerivAt F (fderiv ℝ F (r.insertNth (α := fun _ => ℝ) s u))
            (r.insertNth (α := fun _ => ℝ) s u) :=
          ((hF.contDiffAt (hW.mem_nhds (hSW hmem_S))).differentiableAt (by simp [CInf])).hasFDerivAt
        have hline : HasDerivAt (fun τ : ℝ => r.insertNth (α := fun _ => ℝ) τ u)
            (Pi.single r (1 : ℝ)) s := by
          have hlin_eq : (fun τ : ℝ => r.insertNth (α := fun _ => ℝ) τ u) =
              fun τ => r.insertNth (α := fun _ => ℝ) 0 u + τ • Pi.single r (1 : ℝ) := by
            ext τ i
            refine Fin.succAboveCases r ?_ (fun j => ?_) i
            · simp
            · simp
          rw [hlin_eq]
          simpa using ((hasDerivAt_id s).smul_const (Pi.single r (1 : ℝ))).const_add
            (r.insertNth (α := fun _ => ℝ) 0 u)
        exact hF_at.comp_hasDerivAt s hline
      have hcont_seg : ContinuousOn (fun s : ℝ => f (r.insertNth (α := fun _ => ℝ) s u)) (Set.Icc 0 b) := by
        have hline_c : Continuous (fun s : ℝ => r.insertNth (α := fun _ => ℝ) s u) := by
          rw [continuous_pi_iff]
          intro i
          refine Fin.succAboveCases r ?_ (fun j => ?_) i
          · simp only [Fin.insertNth_apply_same]; exact continuous_id
          · simpa using continuous_const
        exact hf_cont.comp hline_c.continuousOn fun s hs => (hpre_eq s u).mpr ⟨hu, hs⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_seg.intervalIntegrable_of_Icc hb)
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun s : ℝ => (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
          fun _ => 0 := by
        ext s
        have hnm : (s, u) ∉ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := fun h => hu ((hpre_eq s u).mp h).1
        rw [Set.indicator_of_notMem hnm]
      rw [hzero, integral_zero]
  trans (∫ u : Param q, (S_wp_hodge_conjecture.stdSimplex q).indicator
    (fun u => F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
              F (r.insertNth (α := fun _ => ℝ) 0 u)) u)
  · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)
  · rw [integral_indicator (measurableSet_stdSimplex q)]

/-- Coordinate rotation equivalence `rotPerm l : Fin q ≃ Fin q` sending `l ↦ 0`,
`j < l ↦ j + 1`, and `j > l ↦ j`. -/
def rotPerm {q : ℕ} (hq : 1 ≤ q) (l : Fin q) : Fin q ≃ Fin q where
  toFun j :=
    if hlt : j.val < l.val then ⟨j.val + 1, by omega⟩
    else if heq : j.val = l.val then ⟨0, hq⟩
    else j
  invFun k :=
    if h0 : k.val = 0 then l
    else if hle : k.val ≤ l.val then ⟨k.val - 1, by omega⟩
    else k
  left_inv j := by
    ext
    dsimp only
    by_cases hlt : j.val < l.val
    · have h1 : ¬ (j.val + 1 = 0) := by omega
      have h2 : j.val + 1 ≤ l.val := by omega
      simp only [dif_pos hlt, dif_neg h1, dif_pos h2]
      omega
    · by_cases heq : j.val = l.val
      · simp only [dif_neg hlt, dif_pos heq, dite_true]
        omega
      · have h1 : ¬ (j.val = 0) := by omega
        have h2 : ¬ (j.val ≤ l.val) := by omega
        simp only [dif_neg hlt, dif_neg heq, dif_neg h1, dif_neg h2]
  right_inv k := by
    ext
    dsimp only
    by_cases h0 : k.val = 0
    · have h1 : ¬ (l.val < l.val) := by omega
      simp only [dif_pos h0, dif_neg h1, dite_true]
      omega
    · by_cases hle : k.val ≤ l.val
      · have h1 : k.val - 1 < l.val := by omega
        simp only [dif_neg h0, dif_pos hle, dif_pos h1]
        omega
      · have h1 : ¬ (k.val < l.val) := by omega
        have h2 : ¬ (k.val = l.val) := by omega
        simp only [dif_neg h0, dif_neg hle, dif_neg h1, dif_neg h2]

/-- Measure-preserving affine bijection `stdSimplex q → stdSimplex q` relating the slanted face
`r.insertNth (1 - ∑ u) u` to `faceMap 0 v`. -/
lemma integral_stdSimplex_slanted_face {q : ℕ} (hq : 1 ≤ q)
    (F : Param (q + 1) → ℂ) (r : Fin (q + 1)) :
    (∫ u in S_wp_hodge_conjecture.stdSimplex q, F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u)) =
      ∫ v in S_wp_hodge_conjecture.stdSimplex q, F (faceMap (0 : Fin (q + 2)) v) := by
  refine Fin.cases ?_ (fun l => ?_) r
  · refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
    congr 1
    ext i
    refine Fin.cases (by simp [faceMap_zero]) (fun j => by simp [faceMap_zero]) i
  · let z0 : Fin q := ⟨0, hq⟩
    let L0 : Param q →ₗ[ℝ] Param q :=
      { toFun := fun u => Function.update u z0 (- ∑ i : Fin q, u i)
        map_add' := fun u v => by
          ext j
          by_cases hj : j = z0
          · subst hj; simp [Finset.sum_add_distrib]; ring
          · simp [hj]
        map_smul' := fun c u => by
          ext j
          by_cases hj : j = z0
          · subst hj; simp [← Finset.mul_sum, smul_eq_mul]
          · simp [hj] }
    have hL0_inv : L0.comp L0 = LinearMap.id := by
      apply LinearMap.ext
      intro u
      ext j
      by_cases hj : j = z0
      · subst hj
        simp only [LinearMap.comp_apply, LinearMap.id_apply, L0, LinearMap.coe_mk, AddHom.coe_mk,
          Function.update_self]
        have hsum : (∑ i : Fin q, Function.update u z0 (-∑ k : Fin q, u k) i) = - u z0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Function.update_self]
          have herase : (∑ i ∈ Finset.univ.erase z0, Function.update u z0 (-∑ k : Fin q, u k) i) =
              ∑ i ∈ Finset.univ.erase z0, u i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [herase]
          have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ z0)
          linarith
        rw [hsum, neg_neg]
      · simp [L0, hj]
    have hdet_sq : (LinearMap.det L0) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hL0_inv, LinearMap.det_id]
    have hdet_abs : |LinearMap.det L0| = 1 := by
      rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
      · simp [h1]
      · simp [hm1]
    let eL0 : Param q ≃L[ℝ] Param q :=
      (LinearEquiv.ofLinearMap L0 L0 hL0_inv hL0_inv).toContinuousLinearEquiv
    have heL0_mp : MeasurePreserving eL0 volume volume := by
      have h1 : Measure.map eL0 volume = volume := by
        ext s hs
        rw [Measure.map_apply eL0.continuous.measurable hs]
        have hpre := MeasureTheory.Measure.addHaar_preimage_linearMap volume
          (f := L0) (by rw [← abs_pos, hdet_abs]; norm_num) s
        simpa [eL0, hdet_abs] using hpre
      exact ⟨eL0.continuous.measurable, h1⟩
    let c0 : Param q := Pi.single z0 (1 : ℝ)
    let invZero : Param q ≃ᵐ Param q :=
      eL0.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight c0)
    have hinvZero_mp : MeasurePreserving invZero volume volume :=
      (MeasureTheory.measurePreserving_add_right volume c0).comp heL0_mp
    let σ := rotPerm hq l
    let permEq : Param q ≃ᵐ Param q :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin q => ℝ) σ.symm
    have hperm_mp : MeasurePreserving permEq volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin q => ℝ) σ.symm
    let τ : Param q ≃ᵐ Param q := invZero.trans permEq
    have hτ_mp : MeasurePreserving τ volume volume := hperm_mp.comp hinvZero_mp
    have hinvZero_apply : ∀ (u : Param q) (k : Fin q),
        invZero u k = if k = z0 then 1 - ∑ i : Fin q, u i else u k := by
      intro u k
      change (L0 u + c0) k = _
      by_cases hk : k = z0
      · subst hk; simp [L0, c0, sub_eq_add_neg, add_comm]
      · simp [L0, c0, hk]
    have hτ_apply : ∀ (u : Param q) (j : Fin q), τ u j = invZero u (σ j) := by
      intro u j
      change (Equiv.piCongrLeft (fun _ : Fin q => ℝ) σ.symm (invZero u)) j = _
      simp [Equiv.piCongrLeft_apply, σ]
    have hinvZero_sum : ∀ u : Param q, ∑ k : Fin q, invZero u k = 1 - u z0 := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hinvZero_apply, if_pos rfl]
      have herase : (∑ k ∈ Finset.univ.erase z0, invZero u k) = ∑ k ∈ Finset.univ.erase z0, u k :=
        Finset.sum_congr rfl fun k hk => by rw [hinvZero_apply, if_neg (Finset.ne_of_mem_erase hk)]
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ z0)
      linarith
    have hτ_sum : ∀ u : Param q, ∑ j : Fin q, τ u j = 1 - u z0 := by
      intro u
      simp_rw [hτ_apply]
      rw [Equiv.sum_comp σ (invZero u), hinvZero_sum]
    have hτ_pre : τ ⁻¹' S_wp_hodge_conjecture.stdSimplex q = S_wp_hodge_conjecture.stdSimplex q := by
      ext u
      simp only [Set.mem_preimage, S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, hτ_sum]
      constructor
      · rintro ⟨hnn, hsum⟩
        have huz0 : 0 ≤ u z0 := by linarith
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k = z0
          · subst hk; exact huz0
          · have h1 := hnn (σ.symm k)
            rw [hτ_apply, Equiv.apply_symm_apply, hinvZero_apply, if_neg hk] at h1
            exact h1
        · have h1 := hnn (σ.symm z0)
          rw [hτ_apply, Equiv.apply_symm_apply, hinvZero_apply, if_pos rfl] at h1
          linarith
      · rintro ⟨hnn, hsum⟩
        refine ⟨fun j => ?_, by linarith [hnn z0]⟩
        rw [hτ_apply, hinvZero_apply]
        split_ifs
        · linarith
        · exact hnn _
    have hτ_face : ∀ u : Param q,
        faceMap (0 : Fin (q + 2)) (τ u) = l.succ.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u := by
      intro u
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [faceMap_zero, Fin.cons_zero, hτ_sum]
        have h0eq : (0 : Fin (q + 1)) = l.succ.succAbove z0 := by
          ext; simp [z0, Fin.succAbove]
        rw [h0eq, Fin.insertNth_apply_succAbove]
        ring
      · rw [faceMap_zero, Fin.cons_succ, hτ_apply, hinvZero_apply]
        by_cases hlt : j.val < l.val
        · have hσ : σ j = ⟨j.val + 1, by omega⟩ := by
            dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_pos hlt]
          have hne : σ j ≠ z0 := by rw [hσ]; intro h; have := congrArg Fin.val h; simp [z0] at this
          rw [if_neg hne, hσ]
          have hjs : j.succ = l.succ.succAbove ⟨j.val + 1, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt]
            · ext; rfl
            · exact Fin.lt_def.mpr (by dsimp; omega)
          rw [hjs, Fin.insertNth_apply_succAbove]
        · by_cases heq : j.val = l.val
          · have hjl : j = l := Fin.ext heq
            subst hjl
            have hσ : σ j = z0 := by
              dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_neg hlt, dif_pos rfl]
            rw [if_pos hσ, Fin.insertNth_apply_same]
          · have hσ : σ j = j := by
              dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_neg hlt, dif_neg heq]
            have hne : σ j ≠ z0 := by
              rw [hσ]; intro h; have := congrArg Fin.val h; simp [z0] at this; omega
            rw [if_neg hne, hσ]
            have hjs : j.succ = l.succ.succAbove j := by
              rw [Fin.succAbove_of_le_castSucc]
              exact Fin.le_def.mpr (by dsimp; omega)
            rw [hjs, Fin.insertNth_apply_succAbove]
    have hcomp := hτ_mp.setIntegral_preimage_emb τ.measurableEmbedding
      (fun v => F (faceMap (0 : Fin (q + 2)) v)) (S_wp_hodge_conjecture.stdSimplex q)
    rw [hτ_pre] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
    rw [hτ_face u]

/-- Moving an inserted argument from position `l` to position `0` multiplies an alternating map by `(-1)^l`. -/
lemma alternating_insertNth_eq_cons {q' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin (q' + 1)]→L[ℝ] ℂ) (l : Fin (q' + 1)) (x : E) (w : Fin q' → E) :
    A (l.insertNth (α := fun _ => E) x w) = ((-1 : ℤ) ^ l.val) • A (Fin.cons (α := fun _ => E) x w) := by
  classical
  induction hl : l.val generalizing l with
  | zero =>
    have hl0 : l = 0 := Fin.ext hl
    subst hl0
    simp only [pow_zero, one_smul]
    congr 1; funext i; refine Fin.cases (by simp) (fun j => by simp) i
  | succ k ih =>
    let l' : Fin (q' + 1) := ⟨k, by omega⟩
    let j0 : Fin q' := ⟨k, by omega⟩
    have hl_ne : l' ≠ l := by intro h; have := congrArg Fin.val h; dsimp [l'] at this; omega
    have hcomp : (l.insertNth (α := fun _ => E) x w) ∘ Equiv.swap l' l =
        l'.insertNth (α := fun _ => E) x w := by
      funext i
      simp only [Function.comp_apply]
      by_cases hi1 : i = l'
      · rw [hi1, Equiv.swap_apply_left, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · by_cases hi2 : i = l
        · rw [hi2, Equiv.swap_apply_right]
          have h1 : l' = l.succAbove j0 := by
            rw [Fin.succAbove_of_castSucc_lt]
            · ext; rfl
            · exact Fin.lt_def.mpr (by dsimp [l', j0]; omega)
          have h2 : l = l'.succAbove j0 := by
            rw [Fin.succAbove_of_le_castSucc]
            · ext; dsimp [j0]; omega
            · exact Fin.le_def.mpr (by dsimp [l', j0]; omega)
          conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
          conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          by_cases hlt : i.val < k
          · let m : Fin q' := ⟨i.val, by omega⟩
            have h1 : i = l.succAbove m := by
              rw [Fin.succAbove_of_castSucc_lt]
              · ext; rfl
              · exact Fin.lt_def.mpr (by dsimp [m]; omega)
            have h2 : i = l'.succAbove m := by
              rw [Fin.succAbove_of_castSucc_lt]
              · ext; rfl
              · exact Fin.lt_def.mpr (by dsimp [l', m]; omega)
            conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
          · have hgt : k + 1 < i.val := by
              have hne1 : i.val ≠ k := fun h => hi1 (Fin.ext h)
              have hne2 : i.val ≠ k + 1 := fun h => hi2 (Fin.ext (by omega))
              omega
            let m : Fin q' := ⟨i.val - 1, by omega⟩
            have h1 : i = l.succAbove m := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; dsimp [m]; omega
              · exact Fin.le_def.mpr (by dsimp [m]; omega)
            have h2 : i = l'.succAbove m := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; dsimp [m]; omega
              · exact Fin.le_def.mpr (by dsimp [l', m]; omega)
            conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
    have hsw := A.toAlternatingMap.map_swap (l.insertNth (α := fun _ => E) x w) hl_ne
    rw [hcomp] at hsw
    have hneg : A (l.insertNth (α := fun _ => E) x w) = - A (l'.insertNth (α := fun _ => E) x w) := by
      have := congrArg Neg.neg hsw
      simpa using this.symm
    rw [hneg, ih l' rfl, pow_succ, mul_neg_one, neg_smul]

/-- Alternating expansion for the slanted face `0`:
`A (e_1 - e_0, ..., e_q - e_0) = ∑ r : Fin (q + 1), (-1)^r • A (r.removeNth e)`. -/
lemma alternating_face0_expand {q : ℕ} (A : Param (q + 1) [⋀^Fin q]→L[ℝ] ℂ) :
    A (fun j : Fin q => Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ)) =
      ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) •
        A (r.removeNth (fun i : Fin (q + 1) => (Pi.single i (1 : ℝ) : Param (q + 1)))) := by
  classical
  cases q with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1; funext j; exact Fin.elim0 j
  | succ q' =>
    let e : Fin (q' + 2) → Param (q' + 2) := fun i => Pi.single i (1 : ℝ)
    have hsub : (fun j : Fin (q' + 1) => e j.succ - e 0) =
        (fun _ : Fin (q' + 1) => - e 0) + (fun j : Fin (q' + 1) => e j.succ) := by
      ext j k; simp [sub_eq_add_neg, add_comm]
    change A.toMultilinearMap (fun j : Fin (q' + 1) => e j.succ - e 0) = _
    rw [hsub]
    have hexp := A.toMultilinearMap.map_add_univ (fun _ : Fin (q' + 1) => - e 0) (fun j : Fin (q' + 1) => e j.succ)
    rw [hexp]
    have hzero_ge2 : ∀ S : Finset (Fin (q' + 1)), 2 ≤ S.card →
        A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ) = 0 := by
      intro S hS
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      exact A.map_eq_zero_of_eq _ (by simp [hj₁, hj₂]) hne
    let T : Finset (Finset (Fin (q' + 1))) :=
      insert ∅ (Finset.univ.image fun l : Fin (q' + 1) => ({l} : Finset (Fin (q' + 1))))
    have hsum_T : (∑ S : Finset (Fin (q' + 1)), A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ)) =
        ∑ S ∈ T, A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun S _ hSnot => ?_
      apply hzero_ge2 S
      by_contra hlt
      have hle1 : S.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0] at hSnot
        exact hSnot (Finset.mem_insert_self ∅ _)
      · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
        exact hSnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
    change (∑ S : Finset (Fin (q' + 1)), A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ)) = _
    rw [hsum_T]
    have hnot_mem : (∅ : Finset (Fin (q' + 1))) ∉
        Finset.univ.image (fun l : Fin (q' + 1) => ({l} : Finset (Fin (q' + 1)))) := by
      simp
    rw [Finset.sum_insert hnot_mem, Finset.sum_image (by
      intro l₁ _ l₂ _ h; exact Finset.singleton_injective h)]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp; rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hupd : (fun j : Fin (q' + 1) => if j ∈ ({l} : Finset (Fin (q' + 1))) then - e 0 else e j.succ) =
          Function.update (fun j : Fin (q' + 1) => e j.succ) l (- e 0) := by
        ext j k; by_cases hj : j = l <;> simp [hj]
      rw [hupd]
      change A.toAlternatingMap (Function.update (fun j : Fin (q' + 1) => e j.succ) l (- e 0)) = _
      rw [A.toAlternatingMap.map_update_neg]
      have hins : Function.update (fun j : Fin (q' + 1) => e j.succ) l (e 0) =
          l.insertNth (α := fun _ => Param (q' + 2)) (e 0) (l.removeNth (fun j : Fin (q' + 1) => e j.succ)) := by
        ext j k
        refine Fin.succAboveCases l ?_ (fun m => ?_) j
        · simp
        · simp [Fin.removeNth]
      rw [hins]
      have hmap := alternating_insertNth_eq_cons A l (e 0) (l.removeNth (fun j : Fin (q' + 1) => e j.succ))
      have hrem : Fin.cons (α := fun _ => Param (q' + 2)) (e 0)
          (l.removeNth (fun j : Fin (q' + 1) => e j.succ)) = l.succ.removeNth e := by
        funext j
        refine Fin.cases ?_ (fun m => ?_) j
        · change e 0 = e (l.succ.succAbove 0)
          rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.castSucc_zero]; exact Fin.succ_pos l)]; rfl
        · simp [Fin.removeNth, Fin.succ_succAbove_succ]
      change -(A (l.insertNth (α := fun _ => Param (q' + 2)) (e 0) (l.removeNth fun j => e j.succ))) = _
      rw [hmap, hrem, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- Stokes' Theorem on a smooth `(q + 1)`-simplex (`q ≥ 1`) inside an open set `U₀`. -/
lemma stokes_simplex {n q : ℕ} (hq : 1 ≤ q) {U₀ : TopologicalSpace.Opens (HSpace n)}
    {α : AmbientForm (HSpace n) q} (hα : ContDiffOn ℝ CInf α U₀)
    {s : Simplex (q + 1) (HSpace n)} (hsU : ∀ t, s t ∈ (U₀ : Set (HSpace n)))
    (hsm : IsSmoothSimplex s) :
    simplexPeriod (extDeriv α) s =
      ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  let W : Set (Param (q + 1)) := g ⁻¹' U₀
  have hW_open : IsOpen W := U₀.isOpen.preimage hg_sm.continuous
  have hSW : S_wp_hodge_conjecture.stdSimplex (q + 1) ⊆ W := fun u hu =>
    simplexExtension_mem_of_chainIn hsU hsm hu
  let β : AmbientForm (Param (q + 1)) q := pullbackForm g α
  have hβ_sm : ContDiffOn ℝ CInf β W :=
    contDiffOn_pullbackForm hW_open hg_sm.contDiffOn (fun _ hu => hu) hα
  let e : Fin (q + 1) → Param (q + 1) := fun i => Pi.single i (1 : ℝ)
  -- On W, (extDeriv α) (g t) (Dg t ∘ e) = extDeriv β t e
  have hpb_ext : ∀ t ∈ W,
      (extDeriv α) (g t) (fun i => fderiv ℝ g t (e i)) = extDeriv β t e := by
    intro t ht
    have hα_diff : DifferentiableAt ℝ α (g t) :=
      (hα.contDiffAt (U₀.isOpen.mem_nhds ht)).differentiableAt (by simp [CInf])
    have hpb := extDeriv_pullback (r := CInf) hα_diff hg_sm.contDiffAt minSmoothness_two_le_CInf
    change ((extDeriv α (g t)).compContinuousLinearMap (fderiv ℝ g t)) e =
      (extDeriv (fun x => (α (g x)).compContinuousLinearMap (fderiv ℝ g x)) t) e
    rw [hpb]
  let F : Fin (q + 1) → Param (q + 1) → ℂ := fun r t => β t (r.removeNth e)
  have hF_sm : ∀ r : Fin (q + 1), ContDiffOn ℝ CInf (F r) W := fun r =>
    (ContinuousAlternatingMap.apply ℝ (Param (q + 1)) ℂ (r.removeNth e)).contDiff.comp_contDiffOn hβ_sm
  have hF_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun t => ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) (S_wp_hodge_conjecture.stdSimplex (q + 1)) volume := by
    intro r
    have hfd_c : ContinuousOn (fderiv ℝ (F r)) W := (contDiffOn_fderiv_of_contDiffOn hW_open (hF_sm r)).continuousOn
    have hc : ContinuousOn (fun t => ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) (S_wp_hodge_conjecture.stdSimplex (q + 1)) :=
      ((ContinuousLinearMap.apply ℝ ℂ (e r)).continuous.comp_continuousOn (hfd_c.mono hSW)).const_smul _
    exact hc.integrableOn_compact (isCompact_stdSimplex (q + 1))
  have hFace_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (faceMap (0 : Fin (q + 2)) u)) (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hc : ContinuousOn (fun u => F r (faceMap (0 : Fin (q + 2)) u)) (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp (faceMap_contDiff 0).continuous.continuousOn
        fun u hu => hSW (faceMap_mapsTo 0 hu)
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  have hFace_int' : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u))
        (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hmap_c : Continuous (fun u : Param q => r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.succAboveCases r ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_apply_same]
        exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)
      · simpa using continuous_apply j
    have hc : ContinuousOn (fun u => F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u))
        (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp hmap_c.continuousOn fun u hu => by
        apply hSW
        refine ⟨fun i => Fin.succAboveCases r (by simpa using sub_nonneg.mpr hu.2)
          (fun j => by simpa using hu.1 j) i, ?_⟩
        rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same]
        have : (∑ j : Fin q, r.insertNth (α := fun _ => ℝ) (1 - ∑ j, u j) u (r.succAbove j)) =
            ∑ j : Fin q, u j := Finset.sum_congr rfl fun j _ => by simp
        rw [this]; linarith
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  have hFace0_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (r.insertNth (α := fun _ => ℝ) 0 u)) (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hc : ContinuousOn (fun u => F r (faceMap r.succ u)) (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp (faceMap_contDiff r.succ).continuous.continuousOn
        fun u hu => hSW (faceMap_mapsTo r.succ hu)
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  -- Main calculation
  calc
    simplexPeriod (extDeriv α) s
      = ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), extDeriv β t e := by
          dsimp only [simplexPeriod]
          refine setIntegral_congr_fun (measurableSet_stdSimplex (q + 1)) fun t ht => ?_
          exact hpb_ext t (hSW ht)
    _ = ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r) := by
          refine setIntegral_congr_fun (measurableSet_stdSimplex (q + 1)) fun t ht => ?_
          have hβ_diff : DifferentiableAt ℝ β t :=
            (hβ_sm.contDiffAt (hW_open.mem_nhds (hSW ht))).differentiableAt (by simp [CInf])
          exact extDeriv_apply hβ_diff e
    _ = ∑ r : Fin (q + 1), ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r) := by
          exact integral_finsetSum Finset.univ fun r _ => hF_int r
    _ = ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q,
            (F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
             F r (r.insertNth (α := fun _ => ℝ) 0 u)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsm : (∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) =
              ((-1 : ℂ) ^ r.val) * ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), fderiv ℝ (F r) t (e r) := by
            simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            exact integral_const_mul _ _
          rw [hsm, integral_stdSimplex_partial_deriv hW_open hSW (hF_sm r) r]
    _ = (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q, F r (faceMap (0 : Fin (q + 2)) u)) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ (r.val + 1)) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q, F r (faceMap r.succ u)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [integral_sub (hFace_int' r) (hFace0_int r), integral_stdSimplex_slanted_face hq (F r) r]
          simp_rw [← faceMap_succ]
          rw [pow_succ]
          ring
    _ = (∫ u in S_wp_hodge_conjecture.stdSimplex q, ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) • F r (faceMap (0 : Fin (q + 2)) u)) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.succ.val) * simplexPeriod α (simplexFace s r.succ)) := by
          congr 1
          · rw [integral_finsetSum Finset.univ fun r _ => by
              have h1 := (hFace_int r).const_mul ((-1 : ℂ) ^ r.val)
              simpa [zsmul_eq_mul] using h1]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            exact (integral_const_mul _ _).symm
          · refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            rw [simplexPeriod_simplexFace hq α hsm r.succ]
            refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
            dsimp only [F, β]
            congr 1
            funext j
            rw [faceMap_succ_fderiv r u j]
            rfl
    _ = ((-1 : ℂ) ^ (0 : Fin (q + 2)).val) * simplexPeriod α (simplexFace s 0) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.succ.val) * simplexPeriod α (simplexFace s r.succ)) := by
          congr 1
          rw [Fin.val_zero, pow_zero, one_mul, simplexPeriod_simplexFace hq α hsm 0]
          refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
          have harg : (fun j : Fin q => fderiv ℝ (faceMap (0 : Fin (q + 2))) u (Pi.single j (1 : ℝ))) =
              fun j : Fin q => Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ) := by
            funext j; exact faceMap_zero_fderiv u j
          rw [harg]
          exact (alternating_face0_expand (β (faceMap 0 u))).symm
    _ = ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a) := by
          exact (Fin.sum_univ_succ (fun a : Fin (q + 2) => ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a))).symm

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open Filter
open scoped BigOperators
noncomputable section

/-- Trace any simplex surviving cancellation to one input simplex and a
tuple of vertices of the subdivided parameter simplex. -/
lemma trace_simplex {E : Type} [TopologicalSpace E] {j : ℕ} (r : ℕ) (a : Chain j E)
    (σ : Simplex j E) (hσ : (subdivChain j)^[r] a σ ≠ 0) :
    ∃ s ∈ a.support, ∃ w : Fin (j+1) → BarySimplex j,
      σ = s.comp (affSimplex w) ∧
      ∀ p q : Fin (j+1), dist (w p) (w q) ≤ ((j : ℝ) / (j+1)) ^ r := by
  classical
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    clear hσ
    induction r with
    | zero => exact (HodgePair.Facts.atom_decomp a).symm
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun s _ => by
        rw [map_smul, Function.iterate_succ_apply']
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0
    exact hsne (by simp [h0])
  rw [subdivIter_single] at hiter_ne
  set c := (subdivAff j j)^[r] (Finsupp.single (stdVert j) (1 : ℚ))
  have hpush_eq : pushChain s (evalAff c) =
      ∑ w ∈ c.support, Finsupp.single (s.comp (affSimplex w)) (c w) := by
    have heval : evalAff c = ∑ w ∈ c.support, Finsupp.single (affSimplex w) (c w) := by
      rw [evalAff, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun w _ => pushChain_single s (affSimplex w) (c w)
  rw [hpush_eq, Finsupp.finsetSum_apply] at hiter_ne
  obtain ⟨w, hwmem, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hiter_ne
  refine ⟨s,hs,w,?_,subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem)⟩
  by_contra hne
  exact hwne (Finsupp.single_eq_of_ne hne)

lemma mesh {E : Type} [MetricSpace E] {j : ℕ} (a : Chain j E) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, ∀ σ, (subdivChain j)^[r] a σ ≠ 0 →
      ∀ x y, dist (σ x) (σ y) < δ := by
  have : CompactSpace (BarySimplex j) := isCompact_univ_iff.mp (isCompact_barySimplex j)
  let c := (j : ℝ) / (j+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c < 1 := by
    unfold c
    rw [div_lt_one (by positivity)]
    linarith
  have hall : ∀ᶠ r : ℕ in atTop, ∀ s ∈ a.support, ∀ u v : BarySimplex j,
      dist u v ≤ c ^ r → dist (s u) (s v) < δ := by
    rw [Filter.eventually_all_finset]
    intro s _
    obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous s.continuous) δ hδ
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').eventually
      (gt_mem_nhds hε)] with r hr u v huv
    exact he (lt_of_le_of_lt huv hr)
  filter_upwards [hall] with r hr σ hσ x y
  obtain ⟨s,hs,w,rfl,hw⟩ := trace_simplex r a σ hσ
  exact hr s hs _ _ (dist_affSimplex_le (pow_nonneg hc r) w hw x y)

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators
noncomputable section

/-! An affine parametrization factors through a Euclidean space of the
dimension of the original simplex. This also applies to the one-higher
dimensional simplices in the chain homotopy. -/

def reparam {p q : ℕ} (v : Fin (p+1) → BarySimplex q) (t : Param p) : Param q :=
  fun j => (1 - ∑ i, t i) * (v 0).val j.succ + ∑ i, t i * (v i.succ).val j.succ

lemma reparam_smooth {p q : ℕ} (v : Fin (p+1) → BarySimplex q) :
    ContDiff ℝ CInf (reparam v) := by
  rw [contDiff_pi]
  intro j
  have h (i : Fin p) : ContDiff ℝ CInf (fun t : Param p => t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => h i)).mul contDiff_const).add
    (ContDiff.sum fun i _ => (h i).mul contDiff_const)

lemma reparam_bary {p q : ℕ} (v : Fin (p+1) → BarySimplex q) (x : BarySimplex p) :
    reparam v (fun i => x.val i.succ) = fun j => (affSimplex v x).val j.succ := by
  have hx := x.property.2
  rw [Fin.sum_univ_succ] at hx
  funext j
  rw [affSimplex_apply,Fin.sum_univ_succ]
  simp only [reparam,← hx,add_sub_cancel_right]

lemma affine_smooth {p q n : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (p+1) → BarySimplex q) : IsSmoothSimplex (s.comp (affSimplex v)) := by
  obtain ⟨g,hg,he⟩ := hs
  refine ⟨g ∘ reparam v,fun r => (hg r).comp (contDiff_infty.mp (reparam_smooth v) r),?_⟩
  intro t
  rw [Function.comp_apply,reparam_bary]
  exact he _

/-- A simplex in the homotopy has zero period against every form of its
dimension. Only the interior of the standard simplex affects the integral. -/
lemma thin {q n : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (q+2) → BarySimplex q) (β : AmbientForm (HSpace n) (q+1)) :
    simplexPeriod β (s.comp (affSimplex v)) = 0 := by
  let σ := s.comp (affSimplex v)
  have hσ : IsSmoothSimplex σ := affine_smooth hs v
  obtain ⟨g,hg,he⟩ := hs
  have agree : ∀ u ∈ S_wp_hodge_conjecture.stdSimplex (q+1),
      simplexExtension σ u = (g ∘ reparam v) u := by
    intro u hu
    let t := affineToBary u hu
    have hc := (Classical.choose_spec hσ).2 t
    have hu' : (fun j : Fin (q+1) => t.val j.succ) = u := by
      ext j
      simp [t,affineToBary]
    have ha : (g ∘ reparam v) (fun j => t.val j.succ) = σ t := by
      rw [Function.comp_apply,reparam_bary]
      exact he _
    rw [hu'] at hc ha
    rw [show simplexExtension σ = Classical.choose hσ by simp [simplexExtension,hσ],hc,ha]
  unfold simplexPeriod
  rw [setIntegral_congr_set (stdSimplex_ae_eq_openSimplex (Nat.succ_pos q))]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  have hev : simplexExtension σ =ᶠ[𝓝 u] g ∘ reparam v := by
    filter_upwards [(openSimplex_isOpen _).mem_nhds hu] with t ht
    exact agree t (openSimplex_subset_stdSimplex _ ht)
  have hdg : DifferentiableAt ℝ g (reparam v u) :=
    (hg 1).contDiffAt.differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (reparam v) u :=
    (reparam_smooth v).contDiffAt.differentiableAt (by simp [CInf])
  have hder : fderiv ℝ (simplexExtension σ) u =
      (fderiv ℝ g (reparam v u)).comp (fderiv ℝ (reparam v) u) := by
    rw [hev.fderiv_eq]
    exact (hdg.hasFDerivAt.comp u hdr.hasFDerivAt).fderiv
  let A := (β (simplexExtension σ u)).compContinuousLinearMap (fderiv ℝ g (reparam v u))
  let w : Fin (q+1) → Param q := fun j => fderiv ℝ (reparam v) u (Pi.single j (1 : ℝ))
  have hd : ¬ LinearIndependent ℝ w := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp [Param] at hle
  change β (simplexExtension σ u)
    (fun j => fderiv ℝ (simplexExtension σ) u (Pi.single j (1 : ℝ))) = 0
  rw [hder]
  exact A.toAlternatingMap.map_linearDependent w hd

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open HodgePair.Facts (on_eq projective_compact)
open scoped BigOperators
noncomputable section

lemma smooth_iter {n q : ℕ} {c : Chain q (HSpace n)} (hc : IsSmoothChain c) (r : ℕ) :
    IsSmoothChain ((subdivChain q)^[r] c) := by
  intro σ hσ
  obtain ⟨s,hs,w,rfl,_⟩ := trace_simplex r c σ hσ
  exact affine_smooth (hc s (Finsupp.mem_support_iff.mp hs)) w

/-- Stokes on a simplex factored through a lower-dimensional simplex.
Closedness is unnecessary. -/
lemma thin_boundary {q n : ℕ} (hq : 1 ≤ q) {s : Simplex q (HSpace n)}
    (hs : IsSmoothSimplex s) (v : Fin (q+2) → BarySimplex q)
    {ω : AmbientForm (HSpace n) q} (hω : ∀ r : ℕ, ContDiff ℝ r ω) :
    Finsupp.linearCombination ℚ (simplexPeriod ω)
      (boundary q (Finsupp.single (s.comp (affSimplex v)) 1)) = 0 := by
  have he := stokes_simplex (n := n) (q := q) hq
    (U₀ := ⊤) (α := ω) (contDiff_infty.mpr hω).contDiffOn
    (fun _ => Set.mem_univ _) (affine_smooth hs v)
  rw [thin hs v] at he
  rw [boundary_single,one_smul,map_sum]
  simpa only [Finsupp.linearCombination_single,Rat.smul_def,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_one] using he.symm

lemma period_step {q n : ℕ} (hq : 1 ≤ q) {c : Chain q (HSpace n)}
    (hc : IsSmoothChain c) (hz : IsCycle c) {ω : AmbientForm (HSpace n) q}
    (hω : ∀ r : ℕ, ContDiff ℝ r ω) :
    period ω (subdivChain q c) = period ω c := by
  let P := Finsupp.linearCombination ℚ (simplexPeriod ω)
  have hP (u : Chain q (HSpace n)) : P u = period ω u := by
    simp only [P,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have h : ((P.comp (boundary q)).comp (homotopChain q)) c = 0 := by
    apply on_eq _ (0 : Chain q (HSpace n) →ₗ[ℚ] ℂ) c
    intro s hs
    change P (boundary q (homotopChain q (Finsupp.single s 1))) = 0
    rw [homotopChain_single,one_smul]
    suffices ∀ a : AffChain (q+1) q, P (boundary q (pushChain s (evalAff a))) = 0 from
      this _
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,zero_add]
    | single v b =>
      rw [evalAff_single,pushChain_single]
      have he : Finsupp.single (s.comp (affSimplex v)) b =
          b • Finsupp.single (s.comp (affSimplex v)) (1 : ℚ) := by simp
      rw [he,map_smul,map_smul,show P (boundary q
        (Finsupp.single (s.comp (affSimplex v)) 1)) = 0 from
        thin_boundary hq (hc s hs) v hω,smul_zero]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,boundary_homotopChain_of_isCycle hz,
    map_sub,hP,hP,sub_eq_zero] at h
  exact h.symm

lemma period_iter {q n : ℕ} (hq : 1 ≤ q) {c : Chain q (HSpace n)}
    (hc : IsSmoothChain c) (hz : IsCycle c) (r : ℕ) {ω : AmbientForm (HSpace n) q}
    (hω : ∀ i : ℕ, ContDiff ℝ i ω) :
    period ω ((subdivChain q)^[r] c) = period ω c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',period_step hq (smooth_iter hc r)
      (isCycle_subdivIter r hz) hω,ih]

end
end OMA.FineHodge

/-!
# Prisms on ordered tuples

The cone and augmentation here generalize the cone calculation in
@scipher888's subdivision proof (Apache 2.0, PR 366223). The two ends of
a prism are distinguished by a Boolean label. The recursive filling of
the two ends and the prisms on the faces uses formal tuples throughout.
-/
noncomputable section
namespace Hodge.Prism
open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {A B : Type*}

abbrev TupleChain (k : ℕ) (A : Type*) := (Fin (k + 1) → A) →₀ ℚ

def bd (k : ℕ) (A : Type*) : TupleChain (k + 1) A →ₗ[ℚ] TupleChain k A :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

lemma bd_single {k : ℕ} (v : Fin (k + 2) → A) (q : ℚ) :
    bd k A (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [bd]

def cone {k : ℕ} (p : A) : TupleChain k A →ₗ[ℚ] TupleChain (k + 1) A :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

lemma cone_single {k : ℕ} (p : A)
    (v : Fin (k + 1) → A) (q : ℚ) :
    cone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [cone]

def aug : TupleChain 0 A →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

lemma aug_single (v : Fin 1 → A) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

lemma bd_cone_zero (p : A) (c : TupleChain 0 A) :
    bd 0 A (cone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [cone_single, bd_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

lemma bd_cone_succ {k : ℕ} (p : A) (c : TupleChain (k + 1) A) :
    bd (k + 1) A (cone p c) = c - cone p (bd k A c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [cone_single, bd_single, bd_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, cone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

def send {k : ℕ} (f : A → B) :
    TupleChain k A →ₗ[ℚ] TupleChain k B :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

lemma send_single {k : ℕ} (f : A → B)
    (v : Fin (k + 1) → A) (q : ℚ) :
    send f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [send]

lemma send_cone {k : ℕ} (f : A → B)
    (p : A) (c : TupleChain k A) :
    send f (cone p c) = cone (f p) (send f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [cone_single, send_single, send_single, cone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp


def cap {k : ℕ} (v : Fin (k+1) → A) (b : Bool) : TupleChain k (A × Bool) :=
  Finsupp.single (fun i => (v i,b)) 1

lemma bd_cap {k : ℕ} (v : Fin (k+2) → A) (b : Bool) :
    bd k (A × Bool) (cap v b) =
      ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • cap (v ∘ i.succAbove) b := by
  simp [cap, bd_single, Function.comp_def]

def prism : (k : ℕ) → (Fin (k+1) → A) → TupleChain (k+1) (A × Bool)
  | 0, v => cone (v 0,false) (cap v false - cap v true)
  | k+1, v => cone (v 0,false) (cap v false - cap v true -
      ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • prism k (v ∘ i.succAbove))

lemma send_cap {k : ℕ} (f : A → B) (v : Fin (k+1) → A) (b : Bool) :
    send (Prod.map f id) (cap v b) = cap (f ∘ v) b := by
  rw [cap,send_single]
  rfl

lemma send_prism (f : A → B) :
    ∀ (k : ℕ) (v : Fin (k+1) → A),
      send (Prod.map f id) (prism k v) = prism k (f ∘ v)
  | 0, v => by
    rw [prism,prism,send_cone,map_sub,send_cap,send_cap]
    rfl
  | k+1, v => by
    rw [prism,prism,send_cone,map_sub,map_sub (send _),send_cap,send_cap,map_sum]
    simp_rw [map_smul, send_prism f k]
    rfl

lemma bd_prism_zero (v : Fin 1 → A) :
    bd 0 _ (prism 0 v) = cap v false - cap v true := by
  rw [prism,bd_cone_zero]
  simp [map_sub,cap,aug_single]

lemma bd_prism :
    ∀ (k : ℕ) (v : Fin (k+2) → A), bd (k+1) _ (prism (k+1) v) =
      cap v false - cap v true -
        ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • prism k (v ∘ i.succAbove)
  | 0, v => by
    rw [prism,bd_cone_succ,map_sub,map_sub (bd _ _),bd_cap,bd_cap,map_sum]
    simp_rw [map_smul,bd_prism_zero,smul_sub]
    rw [Finset.sum_sub_distrib,sub_self,map_zero,sub_zero]
  | k+1,v => by
    rw [prism,bd_cone_succ,map_sub,map_sub (bd _ _),bd_cap,bd_cap,map_sum]
    simp_rw [map_smul,bd_prism k, smul_sub,Function.comp_assoc]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      OMA.FineHodge.double_face_cancel (prism k) v,sub_zero,sub_self,map_zero,sub_zero]

end Hodge.Prism
end

/-! Affine interpolation and the geometric prism. An arbitrary assignment
of new vertices is allowed. No continuity of that assignment is used. -/
noncomputable section
namespace Hodge.Prism
open OMA.S_wp_hodge_conjecture OMA.FineHodge
open scoped BigOperators

variable {p q n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def blend (v : Fin (q+1) → E) : Simplex q E where
  toFun t := ∑ i, t.val i • v i
  continuous_toFun := by
    exact continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

lemma blend_vertex (v : Fin (q+1) → E) (j : Fin (q+1)) :
    blend v (stdVert q j) = v j := by
  change (∑ i : Fin (q+1), (if i = j then (1:ℝ) else 0) • v i) = v j
  simp

lemma blend_smooth (v : Fin (q+1) → E) : IsSmoothSimplex (blend v) := by
  refine ⟨fun t => ((1:ℝ) - ∑ i, t i) • v 0 + ∑ i, t i • v i.succ,?_,?_⟩
  · intro r
    have h (i : Fin q) : ContDiff ℝ r (fun t : Param q => t i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i).contDiff
    exact ((contDiff_const.sub (ContDiff.sum fun i _ => h i)).smul contDiff_const).add
      (ContDiff.sum fun i _ => (h i).smul contDiff_const)
  · intro t
    have ht := t.property.2
    rw [Fin.sum_univ_succ] at ht
    change _ = ∑ i, t.val i • v i
    dsimp only
    rw [Fin.sum_univ_succ,← ht,add_sub_cancel_right]

lemma blend_mem {U : Set E} (hU : Convex ℝ U) {v : Fin (q+1) → E}
    (hv : ∀ i, v i ∈ U) (t : BarySimplex q) :
    blend v t ∈ U :=
  hU.sum_mem (fun i _ => t.property.1 i) t.property.2 (fun i _ => hv i)

lemma blend_comp (v : Fin (q+1) → E) (w : Fin (p+1) → BarySimplex q) :
    (blend v).comp (affSimplex w) = blend (fun i => blend v (w i)) := by
  apply ContinuousMap.ext
  intro t
  change (∑ j, (∑ i, t.val i * (w i).val j) • v j) =
    ∑ i, t.val i • ∑ j, (w i).val j • v j
  simp_rw [Finset.sum_smul,Finset.smul_sum,mul_smul]
  exact Finset.sum_comm

lemma blend_face (v : Fin (q+2) → E) (i : Fin (q+2)) :
    simplexFace (blend v) i = blend (v ∘ i.succAbove) := by
  rw [simplexFace, stdSimplex_map_eq_affSimplex,blend_comp]
  simp only [Function.comp_apply,blend_vertex,Function.comp_def]

def vertices (s : Simplex q E) (j : Fin (q+1)) := s (stdVert q j)

omit [NormedSpace ℝ E] in
lemma vertices_face (s : Simplex (q+1) E) (i : Fin (q+2)) :
    vertices (simplexFace s i) = vertices s ∘ i.succAbove := by
  funext j
  rw [vertices,simplexFace,stdSimplex_map_eq_affSimplex,ContinuousMap.comp_apply,
    affSimplex_stdVert_apply]
  rfl

def straight (a : E → E) (s : Simplex q E) := blend (a ∘ vertices s)

lemma straight_face (a : E → E) (s : Simplex (q+1) E) (i : Fin (q+2)) :
    simplexFace (straight a s) i = straight a (simplexFace s i) := by
  rw [straight,straight,blend_face,vertices_face]
  rfl

lemma straight_smooth (a : E → E) (s : Simplex q E) : IsSmoothSimplex (straight a s) :=
  blend_smooth _

abbrev Color (q : ℕ) := Fin (q+1) × Bool

def floorMap (v : Fin (p+1) → Color q) :=
  affSimplex (fun i => stdVert q (v i).1)

def height (v : Fin (p+1) → Color q) :=
  blend (fun i => if (v i).2 then (1:ℝ) else 0)

lemma height_bounds (v : Fin (p+1) → Color q) (x : BarySimplex p) :
    height v x ∈ Set.Icc (0:ℝ) 1 := by
  apply blend_mem (convex_Icc (0:ℝ) 1) _ x
  intro i
  split <;> simp

def interpolate (s u : Simplex q E) (v : Fin (p+1) → Color q) :
    Simplex p E where
  toFun x := (1 - height v x) • s (floorMap v x) + height v x • u (floorMap v x)
  continuous_toFun := by
    exact ((continuous_const.sub (height v).continuous).smul
      (s.continuous.comp (floorMap v).continuous)).add
      ((height v).continuous.smul (u.continuous.comp (floorMap v).continuous))

lemma interpolate_mem {U : Set E} (hU : Convex ℝ U) {s u : Simplex q E}
    (hs : ∀ x, s x ∈ U) (hu : ∀ x, u x ∈ U) (v : Fin (p+1) → Color q)
    (x : BarySimplex p) : interpolate s u v x ∈ U := by
  have hh := height_bounds v x
  exact hU (hs _) (hu _) (sub_nonneg.mpr hh.2) hh.1 (sub_add_cancel _ _)

lemma interpolate_smooth {s u : Simplex q (HSpace n)}
    (hs : IsSmoothSimplex s) (hu : IsSmoothSimplex u) (v : Fin (p+1) → Color q) :
    IsSmoothSimplex (interpolate s u v) := by
  obtain ⟨f,hf,ef⟩ := affine_smooth hs (fun i => stdVert q (v i).1)
  obtain ⟨g,hg,eg⟩ := affine_smooth hu (fun i => stdVert q (v i).1)
  obtain ⟨h,hh,eh⟩ := blend_smooth (fun i => if (v i).2 then (1:ℝ) else 0)
  refine ⟨fun t => (1 - h t) • f t + h t • g t,fun r =>
    ((contDiff_const.sub (hh r)).smul (hf r)).add ((hh r).smul (hg r)),?_⟩
  intro t
  dsimp only
  rw [ef,eg,eh]
  rfl

lemma interpolate_face (s u : Simplex q E) (v : Fin (p+2) → Color q)
    (i : Fin (p+2)) :
    simplexFace (interpolate s u v) i = interpolate s u (v ∘ i.succAbove) := by
  have ht : simplexFace (height v) i = height (v ∘ i.succAbove) := blend_face _ _
  have hb : simplexFace (floorMap v) i = floorMap (v ∘ i.succAbove) :=
    simplexFace_affSimplex _ _
  apply ContinuousMap.ext
  intro x
  change (1 - simplexFace (height v) i x) • s (simplexFace (floorMap v) i x) +
      simplexFace (height v) i x • u (simplexFace (floorMap v) i x) = _
  rw [ht,hb]
  rfl

lemma interpolate_send (s u : Simplex (q+1) E) (v : Fin (p+1) → Color q)
    (i : Fin (q+2)) :
    interpolate s u (Prod.map i.succAbove id ∘ v) =
      interpolate (simplexFace s i) (simplexFace u i) v := by
  have hb : (affSimplex (stdVert (q+1) ∘ i.succAbove)).comp (floorMap v) =
      floorMap (Prod.map i.succAbove id ∘ v) := by
    rw [floorMap,affSimplex_comp]
    simp only [affSimplex_stdVert_apply]
    rfl
  apply ContinuousMap.ext
  intro x
  rw [simplexFace,simplexFace,stdSimplex_map_eq_affSimplex]
  change (1 - height v x) • s (floorMap (Prod.map i.succAbove id ∘ v) x) +
    height v x • u (floorMap (Prod.map i.succAbove id ∘ v) x) = _
  rw [← hb]
  rfl

lemma interpolate_end (s u : Simplex q E) (b : Bool) :
    interpolate s u (fun i => (i,b)) = if b then u else s := by
  apply ContinuousMap.ext
  intro x
  have hf : floorMap (fun i : Fin (q+1) => (i,b)) x = x :=
    DFunLike.congr_fun (affSimplex_stdVert q) x
  have hh : height (fun i : Fin (q+1) => (i,b)) x = if b then (1:ℝ) else 0 := by
    change (∑ i, x.val i • (if b then (1:ℝ) else 0)) = _
    rw [← Finset.sum_smul,x.property.2,one_smul]
  change (1 - height (fun i : Fin (q+1) => (i,b)) x) •
    s (floorMap (fun i : Fin (q+1) => (i,b)) x) +
    height (fun i : Fin (q+1) => (i,b)) x • u (floorMap (fun i : Fin (q+1) => (i,b)) x) = _
  rw [hh,hf]
  cases b <;> simp

end Hodge.Prism
end

/-! The geometric interpolation defines a chain homotopy from the identity
to straightening with any assignment of new vertices. -/
noncomputable section
namespace Hodge.Prism
open OMA.S_wp_hodge_conjecture OMA.FineHodge
open scoped BigOperators

variable {p q n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lin (a : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain q E :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (straight a s) 1)

lemma lin_single (a : E → E) (s : Simplex q E) (x : ℚ) :
    lin a q (Finsupp.single s x) = Finsupp.single (straight a s) x := by
  simp [lin]

lemma boundary_lin (a : E → E) (c : Chain (q+1) E) :
    boundary q (lin a (q+1) c) = lin a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single s r => simp only [lin_single,boundary_single,map_smul,map_sum,straight_face]

def realize (s u : Simplex q E) (p : ℕ) :
    TupleChain p (Color q) →ₗ[ℚ] Chain p E :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (interpolate s u v) 1)

lemma realize_single (s u : Simplex q E) (v : Fin (p+1) → Color q) (x : ℚ) :
    realize s u p (Finsupp.single v x) = Finsupp.single (interpolate s u v) x := by
  simp [realize]

lemma realize_boundary (s u : Simplex q E) (c : TupleChain (p+1) (Color q)) :
    boundary p (realize s u (p+1) c) = realize s u p (bd p _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single v r =>
    simp only [realize_single,boundary_single,bd_single,map_smul,map_sum,interpolate_face]

lemma realize_send (s u : Simplex (q+1) E) (c : TupleChain p (Color q)) (i : Fin (q+2)) :
    realize s u p (send (Prod.map i.succAbove id) c) =
      realize (simplexFace s i) (simplexFace u i) p c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single v r =>
    rw [send_single,realize_single,realize_single,interpolate_send]

lemma realize_cap (s u : Simplex q E) (b : Bool) :
    realize s u q (cap id b) = Finsupp.single (if b then u else s) 1 := by
  rw [cap,realize_single]
  exact congrArg (fun y => Finsupp.single y 1) (interpolate_end s u b)

lemma realize_prism_face (s u : Simplex (q+1) E) (i : Fin (q+2)) :
    realize s u (q+1) (prism q (id ∘ i.succAbove)) =
      realize (simplexFace s i) (simplexFace u i) (q+1) (prism q id) := by
  rw [← realize_send]
  exact congrArg (realize s u (q+1)) (send_prism i.succAbove q id).symm

def track (a : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q+1) E :=
  Finsupp.linearCombination ℚ (fun s => realize s (straight a s) (q+1) (prism q id))

lemma track_single (a : E → E) (s : Simplex q E) (x : ℚ) :
    track a q (Finsupp.single s x) = x • realize s (straight a s) (q+1) (prism q id) :=
  Finsupp.linearCombination_single _ _ _

lemma boundary_track_zero (a : E → E) (c : Chain 0 E) :
    boundary 0 (track a 0 c) = c - lin a 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [track_single, map_smul, realize_boundary, bd_prism_zero, map_sub,
      realize_cap,realize_cap,lin_single]
    simp [smul_sub]

lemma boundary_track_succ (a : E → E) (c : Chain (q+1) E) :
    boundary (q+1) (track a (q+1) c) = c - lin a (q+1) c - track a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [track_single,map_smul,realize_boundary,bd_prism,map_sub,map_sub,
      realize_cap,realize_cap,map_sum,boundary_single,lin_single,map_smul,map_sum,
      smul_sub,smul_sub]
    simp only [Bool.false_eq_true,↓reduceIte,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp_rw [map_smul,realize_prism_face,straight_face,track_single]

lemma boundary_track (a : E → E) {c : Chain q E} (hz : IsCycle c) :
    boundary q (track a q c) = c - lin a q c := by
  cases q with
  | zero => exact boundary_track_zero a c
  | succ j =>
    change boundary j c = 0 at hz
    rw [boundary_track_succ,hz,map_zero,sub_zero]

lemma lin_cycle (a : E → E) {c : Chain q E} (hz : IsCycle c) :
    IsCycle (lin a q c) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hz
    change boundary j _ = 0
    rw [boundary_lin,hz,map_zero]

end Hodge.Prism
end

/-! Tubular retraction and closed pullback.

Adapted from @longvvy, PR 363294, Apache 2.0.
<https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/proofs/wp-hodge-conjecture.R3.H2.R2.H1.lean>.
Shared simplex and pullback lemmas are imported with subdivision.
-/
namespace Hodge.Tube
open OMA.S_wp_hodge_conjecture OMA.FineHodge
open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-! ### Section 1B: Real Euclidean models for `HSpace n` and `HChartSpace d` -/

abbrev EuclIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Bool

abbrev EuclSpace (n : ℕ) := EuclideanSpace ℝ (EuclIdx n)

noncomputable def toEuclLinearEquiv (n : ℕ) : HSpace n ≃ₗ[ℝ] EuclSpace n where
  toFun x := (WithLp.equiv 2 (EuclIdx n → ℝ)).symm fun idx =>
    match idx with
    | (i, j, false) => (x (i, j)).re
    | (i, j, true) => (x (i, j)).im
  invFun y ij := ⟨y.ofLp (ij.1, ij.2, false), y.ofLp (ij.1, ij.2, true)⟩
  map_add' x₁ x₂ := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  left_inv x := by
    ext ij
    simp
  right_inv y := by
    ext ⟨i, j, b⟩
    cases b <;> simp

noncomputable def toEucl (n : ℕ) : HSpace n ≃L[ℝ] EuclSpace n :=
  (toEuclLinearEquiv n).toContinuousLinearEquiv

abbrev ChartEucl (d : ℕ) := EuclideanSpace ℝ (Fin d × Bool)

noncomputable def toChartEuclLinearEquiv (d : ℕ) : HChartSpace d ≃ₗ[ℝ] ChartEucl d where
  toFun z := (WithLp.equiv 2 (Fin d × Bool → ℝ)).symm fun idx =>
    match idx with
    | (i, false) => (z i).re
    | (i, true) => (z i).im
  invFun y i := ⟨y.ofLp (i, false), y.ofLp (i, true)⟩
  map_add' z₁ z₂ := by
    ext ⟨i, b⟩
    cases b <;> simp
  map_smul' c z := by
    ext ⟨i, b⟩
    cases b <;> simp
  left_inv z := by
    ext i
    simp
  right_inv y := by
    ext ⟨i, b⟩
    cases b <;> simp

noncomputable def toChartEucl (d : ℕ) : HChartSpace d ≃L[ℝ] ChartEucl d :=
  (toChartEuclLinearEquiv d).toContinuousLinearEquiv

/-! ### Section 1C: Properties of `projPt` and compactness of `ProjAlg` -/

lemma projPt_denom_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

lemma projPt_denom_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [projPt_denom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (projPt_denom_pos hz))

lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * (∑ j : Fin (n + 1), z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

lemma contDiffOn_projPt (n : ℕ) :
    ContDiffOn ℝ CInf (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [contDiffOn_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff
  have hnum : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2)) :=
    (hproj ij.1).mul (Complex.conjCLE.contDiff.comp (hproj ij.2))
  have hden : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), z j * star (z j)) :=
    ContDiff.sum fun j _ => (hproj j).mul (Complex.conjCLE.contDiff.comp (hproj j))
  have hdiv : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      fun z => (z ij.1 * star (z ij.2)) * (∑ j : Fin (n + 1), z j * star (z j))⁻¹ := by
    ext z; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun z hz => projPt_denom_ne_zero hz)

lemma mvPolynomial_eval_smul_of_isHomogeneous {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : (∏ i : Fin (n + 1), (c * z i) ^ d i) = c ^ e * ∏ i : Fin (n + 1), (z i) ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  let Z0 : Set (Fin (n + 1) → ℂ) := S ∩ ⋂ f ∈ eqs, {w | MvPolynomial.eval w f = 0}
  have hZ0_closed : IsClosed Z0 :=
    Metric.isClosed_sphere.inter (isClosed_biInter fun f _ =>
      isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
  have hZ0_compact : IsCompact Z0 := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset
    hZ0_closed Set.inter_subset_left
  have hZ0_ne : ∀ w ∈ Z0, w ≠ 0 := by
    intro w hw h0
    have h1 : ‖w‖ = 1 := by simpa [S, Z0] using hw.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have himg : projPt '' Z0 = X := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hZ0_ne w hw, rfl, fun f hf => ?_⟩
      have hwf := hw.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hwf
      exact hwf f hf
    · rintro ⟨z, hz, rfl, heval⟩
      let c : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, c, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [mvPolynomial_eval_smul_of_isHomogeneous he c z, heval f hf, mul_zero]
  rw [← himg]
  exact hZ0_compact.image_of_continuousOn
    ((contDiffOn_projPt n).continuousOn.mono fun w hw => hZ0_ne w hw)

/-! ### Section 1D: Multivariable holomorphic smoothness (`DifferentiableOn ℂ → ContDiffOn ℝ CInf`) -/

lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]

lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt

lemma differentiableOn_complex_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro F _ _ _ U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro F _ _ _ U g hU hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg, ?_, ?_⟩
    · simp
    · have hf : ContDiffOn ℂ r (fderiv ℂ g) U :=
        ih hU (differentiableOn_complex_fderiv hU hg)
      refine hf.congr fun x hx => ?_
      exact fderivWithin_of_isOpen hU hx

lemma differentiableOn_complex_contDiffOn_real {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    ContDiffOn ℝ CInf g U := by
  have hC : ContDiffOn ℂ CInf g U :=
    contDiffOn_infty.mpr fun r => differentiableOn_complex_contDiffOn_nat r hU hg
  exact hC.restrict_scalars ℝ

lemma contDiffOn_of_holLiftInto {n d : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n + 1) → ℂ)}
    (hg : HolLiftInto X U g) :
    ContDiffOn ℝ CInf (fun u => projPt (g u)) U := by
  have hg_smooth : ContDiffOn ℝ CInf g U :=
    differentiableOn_complex_contDiffOn_real hg.1 hg.2.1
  exact (contDiffOn_projPt n).comp hg_smooth fun u hu => (hg.2.2 u hu).1

/-! ### Section 2: Smooth Tubular Neighborhood Retraction -/

section TubularNeighborhood

variable {T E : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gram operator `L† ∘ L` for a linear map between finite-dimensional Euclidean spaces. -/
noncomputable def gramOp (L : T →L[ℝ] E) : T →L[ℝ] T :=
  (ContinuousLinearMap.adjoint L).comp L

/-- Smooth orthogonal projection onto the image of an injective linear map `L`. -/
noncomputable def orthoProj (L : T →L[ℝ] E) : E →L[ℝ] E :=
  L.comp ((ContinuousLinearMap.inverse (gramOp L)).comp (ContinuousLinearMap.adjoint L))

lemma gramOp_injective {L : T →L[ℝ] E} (hL : Function.Injective L) :
    Function.Injective (gramOp L) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ⟪gramOp L v, v⟫ = 0 := by rw [hv, inner_zero_left]
  rw [gramOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at h0
  have hLv : L v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact hL (by simpa using hLv)

lemma gramOp_exists_equiv {L : T →L[ℝ] E} (hL : Function.Injective L) :
    ∃ e : T ≃L[ℝ] T, (e : T →L[ℝ] T) = gramOp L := by
  have hinj : Function.Injective (gramOp L).toLinearMap := gramOp_injective hL
  have hbij : Function.Bijective (gramOp L).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : T ≃L[ℝ] T := (LinearEquiv.ofBijective (gramOp L).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

lemma orthoProj_apply_range {L : T →L[ℝ] E} (hL : Function.Injective L) (v : T) :
    orthoProj L (L v) = L v := by
  obtain ⟨e, he⟩ := gramOp_exists_equiv hL
  have hinv : ContinuousLinearMap.inverse (gramOp L) = (e.symm : T →L[ℝ] T) := by
    rw [← he]; exact ContinuousLinearMap.inverse_equiv e
  simp only [orthoProj, ContinuousLinearMap.comp_apply, hinv]
  have h1 : (ContinuousLinearMap.adjoint L) (L v) = e v := by
    change gramOp L v = e v
    rw [← he]; rfl
  rw [h1, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]

lemma orthoProj_sub_inner_eq_zero {L : T →L[ℝ] E} (hL : Function.Injective L) (w : E) (v : T) :
    ⟪w - orthoProj L w, L v⟫ = 0 := by
  obtain ⟨e, he⟩ := gramOp_exists_equiv hL
  have hinv : ContinuousLinearMap.inverse (gramOp L) = (e.symm : T →L[ℝ] T) := by
    rw [← he]; exact ContinuousLinearMap.inverse_equiv e
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left]
  simp only [orthoProj, ContinuousLinearMap.comp_apply, hinv]
  have h2 : (ContinuousLinearMap.adjoint L) (L (e.symm ((ContinuousLinearMap.adjoint L) w))) =
      (ContinuousLinearMap.adjoint L) w := by
    change gramOp L (e.symm ((ContinuousLinearMap.adjoint L) w)) = _
    rw [← he]
    exact e.apply_symm_apply _
  rw [ContinuousLinearEquiv.coe_coe, h2, sub_self]

lemma orthoProj_eq_zero_of_ortho {L : T →L[ℝ] E} {w : E}
    (hw : ∀ v : T, ⟪w, L v⟫ = 0) : orthoProj L w = 0 := by
  have hadj : (ContinuousLinearMap.adjoint L) w = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, hw v]
  simp [orthoProj, hadj]

lemma contDiffAt_orthoProj {L : T →L[ℝ] E} (hL : Function.Injective L) :
    ContDiffAt ℝ CInf (orthoProj (T := T) (E := E)) L := by
  obtain ⟨e, he⟩ := gramOp_exists_equiv hL
  have hadj : ContDiff ℝ CInf (fun A : T →L[ℝ] E => ContinuousLinearMap.adjoint A) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := T) (F := E)).toContinuousLinearEquiv.contDiff
  have hgram : ContDiff ℝ CInf (gramOp (T := T) (E := E)) := hadj.clm_comp contDiff_id
  have hinv : ContDiffAt ℝ CInf (fun A : T →L[ℝ] E => ContinuousLinearMap.inverse (gramOp A)) L := by
    have h0 : ContDiffAt ℝ CInf ContinuousLinearMap.inverse (gramOp L) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact h0.comp L hgram.contDiffAt
  exact contDiffAt_id.clm_comp (hinv.clm_comp hadj.contDiffAt)

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] in
/-- First-order optimality: if `p = f u` minimizes `‖y - q‖` over `X'` and `f '' U ⊆ X'`,
then `y - p` is orthogonal to the tangent space `range (fderiv ℝ f u)`. -/
lemma inner_sub_nearest_eq_zero {X' : Set E} {U : Set T} {f : T → E} {y : E} {u : T}
    (hU : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (hmaps : ∀ t ∈ U, f t ∈ X')
    (hmin : ∀ q ∈ X', ‖y - f u‖ ≤ ‖y - q‖) (v : T) :
    ⟪y - f u, fderiv ℝ f u v⟫ = 0 := by
  let φ : ℝ → ℝ := fun s => ‖y - f (u + s • v)‖ ^ 2
  have hloc : IsLocalMin φ 0 := by
    have hcont : Continuous (fun s : ℝ => u + s • v) := by fun_prop
    have hmem : (fun s : ℝ => u + s • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
    filter_upwards [hmem] with s hs
    have hle : ‖y - f u‖ ≤ ‖y - f (u + s • v)‖ := hmin _ (hmaps _ hs)
    dsimp [φ]
    simpa [zero_smul, add_zero] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hline : HasDerivAt (fun s : ℝ => y - f (u + s • v)) (-(fderiv ℝ f u v)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => u + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have h2 : HasFDerivAt f (fderiv ℝ f u) ((fun s : ℝ => u + s • v) 0) := by
      simpa using hf.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).const_sub y
  have hφ_deriv : HasDerivAt φ (2 * ⟪y - f u, -(fderiv ℝ f u v)⟫) 0 := by
    have hsq := hline.norm_sq
    simpa [φ, zero_smul, add_zero, real_inner_comm] using hsq
  have h0 : 2 * ⟪y - f u, -(fderiv ℝ f u v)⟫ = 0 := by
    rw [← hφ_deriv.deriv]
    exact hloc.deriv_eq_zero
  rw [inner_neg_right] at h0
  linarith

/-- Local tubular chart: around any point `f u₀` of an embedded smooth submanifold `X'`,
there is an open ball `B(f u₀, η)` and a smooth map `ψ : E → T` into `U` such that EVERY
global nearest point `p ∈ X'` to `y ∈ B(f u₀, η)` equals `f (ψ y)`. -/
lemma local_tubular_chart {X' : Set E} {U : Set T} {V : Set E} {f : T → E} {h : E → T} {u₀ : T}
    (hU : IsOpen U) (hV : IsOpen V) (hu₀ : u₀ ∈ U)
    (hf_smooth : ContDiffOn ℝ CInf f U)
    (himg : f '' U = X' ∩ V)
    (hh_cont : ContinuousOn h (X' ∩ V))
    (hh_inv : ∀ u ∈ U, h (f u) = u)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)) :
    ∃ (η : ℝ) (ψ : E → T), 0 < η ∧
      ContDiffOn ℝ CInf ψ (Metric.ball (f u₀) η) ∧
      (∀ y ∈ Metric.ball (f u₀) η, ψ y ∈ U) ∧
      (∀ y ∈ Metric.ball (f u₀) η, ∀ p ∈ X', (∀ q ∈ X', ‖y - p‖ ≤ ‖y - q‖) → p = f (ψ y)) := by
  let L₀ : T →L[ℝ] E := fderiv ℝ f u₀
  let N : Submodule ℝ E := (LinearMap.range L₀.toLinearMap)ᗮ
  let P : T → E →L[ℝ] E := fun u => orthoProj (fderiv ℝ f u)
  have hf_fderiv_smooth : ContDiffOn ℝ CInf (fderiv ℝ f) U := by
    refine contDiffOn_infty.mpr fun r => ?_
    have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
    have hr : ContDiffOn ℝ ((r : ℕ∞) + 1) f U := by
      simpa using hf_smooth.of_le hle
    exact (hr.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu =>
      (fderivWithin_of_isOpen hU hu).symm
  have hP_smooth : ContDiffOn ℝ CInf P U := fun u hu =>
    ((contDiffAt_orthoProj (hinj u hu)).comp u
      (hf_fderiv_smooth.contDiffAt (hU.mem_nhds hu))).contDiffWithinAt
  -- Define normal bundle map Φ : T × N → E
  let Φ : T × N → E := fun z => f z.1 + (z.2.val - P z.1 z.2.val)
  have hΦ_smooth : ContDiffOn ℝ CInf Φ (U ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ CInf (fun z : T × N => f z.1) (U ×ˢ Set.univ) :=
      hf_smooth.comp contDiffOn_fst fun z hz => hz.1
    have h2 : ContDiffOn ℝ CInf (fun z : T × N => (z.2 : E)) (U ×ˢ Set.univ) :=
      (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)).contDiff.contDiffOn
    have h3 : ContDiffOn ℝ CInf (fun z : T × N => P z.1 (z.2 : E)) (U ×ˢ Set.univ) :=
      (hP_smooth.comp contDiffOn_fst fun z hz => hz.1).clm_apply h2
    exact h1.add (h2.sub h3)
  have hUuniv_open : IsOpen (U ×ˢ (Set.univ : Set N)) := hU.prod isOpen_univ
  have hmem0 : (u₀, (0 : N)) ∈ U ×ˢ (Set.univ : Set N) := ⟨hu₀, Set.mem_univ _⟩
  -- Differential of Φ at (u₀, 0)
  let D₀ : T × N →L[ℝ] E :=
    L₀.comp (ContinuousLinearMap.fst ℝ T N) + N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)
  have hD₀_bij : Function.Bijective D₀.toLinearMap := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨t, w⟩ htw
      have htw' : L₀ t + (w : E) = 0 := by simpa [D₀] using htw
      have heq : L₀ t = -(w : E) := eq_neg_of_add_eq_zero_left htw'
      have hinner : ⟪L₀ t, (w : E)⟫ = 0 := w.property (L₀ t) ⟨t, rfl⟩
      have hnorm0 : ⟪L₀ t, L₀ t⟫ = 0 := by
        rw [heq, inner_neg_right, ← heq, hinner, neg_zero]
      have hLt0 : L₀ t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rwa [← real_inner_self_eq_norm_sq]))
      have ht0 : t = 0 := hinj u₀ hu₀ (by simpa [L₀] using hLt0)
      have hw0 : (w : E) = 0 := by simpa [hLt0] using htw'
      exact Prod.ext ht0 (Subtype.ext hw0)
    · intro y
      let v : T := (ContinuousLinearMap.inverse (gramOp L₀)) ((ContinuousLinearMap.adjoint L₀) y)
      have hv_eq : L₀ v = P u₀ y := rfl
      have hmemN : y - P u₀ y ∈ N := by
        intro x hx
        rcases hx with ⟨t, rfl⟩
        rw [real_inner_comm]
        exact orthoProj_sub_inner_eq_zero (hinj u₀ hu₀) y t
      refine ⟨(v, ⟨y - P u₀ y, hmemN⟩), ?_⟩
      simp [D₀, hv_eq]
  let D₀e : (T × N) ≃L[ℝ] E := (LinearEquiv.ofBijective D₀.toLinearMap hD₀_bij).toContinuousLinearEquiv
  have hΦ_deriv : HasFDerivAt Φ (D₀e : (T × N) →L[ℝ] E) (u₀, (0 : N)) := by
    have h1 : HasFDerivAt (fun z : T × N => f z.1) (L₀.comp (ContinuousLinearMap.fst ℝ T N)) (u₀, 0) :=
      ((hf_smooth.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp [CInf])).hasFDerivAt.comp
        (u₀, 0) (ContinuousLinearMap.fst ℝ T N).hasFDerivAt
    have h2 : HasFDerivAt (fun z : T × N => (z.2 : E))
        (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)) (u₀, 0) :=
      (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)).hasFDerivAt
    have h3 : HasFDerivAt (fun z : T × N => P z.1 (z.2 : E)) (0 : (T × N) →L[ℝ] E) (u₀, (0 : N)) := by
      have hP_at : DifferentiableAt ℝ (fun z : T × N => P z.1) (u₀, (0 : N)) := by
        have hP0 : DifferentiableAt ℝ P u₀ :=
          (hP_smooth.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp [CInf])
        exact hP0.comp (u₀, (0 : N)) (ContinuousLinearMap.fst ℝ T N).differentiableAt
      have h3' := hP_at.hasFDerivAt.clm_apply h2
      have h0eq : P (u₀, (0 : N)).1 ∘SL N.subtypeL ∘SL ContinuousLinearMap.snd ℝ T N +
          (fderiv ℝ (fun z : T × N => P z.1) (u₀, (0 : N))).flip ((u₀, (0 : N)).2 : E) = 0 := by
        apply ContinuousLinearMap.ext
        rintro ⟨dt, dw⟩
        simp only [zero_apply, ContinuousLinearMap.comp_apply,
          Submodule.coe_subtypeL, Submodule.coe_subtype,
          ZeroMemClass.coe_zero, map_zero, add_zero]
        exact orthoProj_eq_zero_of_ortho fun t => by
          rw [real_inner_comm]
          exact dw.property (L₀ t) ⟨t, rfl⟩
      rw [h0eq] at h3'
      exact h3'
    have h123 := h1.add (h2.sub h3)
    rw [sub_zero] at h123
    exact h123
  -- Inverse Function Theorem for Φ at (u₀, 0)
  have hΦ_at : ContDiffAt ℝ CInf Φ (u₀, 0) := hΦ_smooth.contDiffAt (hUuniv_open.mem_nhds hmem0)
  let φ := hΦ_at.toOpenPartialHomeomorph Φ hΦ_deriv (by simp [CInf])
  have hmem_src : (u₀, (0 : N)) ∈ φ.source :=
    hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_deriv (by simp [CInf])
  have hmem_tgt : f u₀ ∈ φ.target := by
    have h := hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_deriv (by simp [CInf])
    simpa [Φ] using h
  -- Open neighborhood W₀ ⊆ φ.source ∩ (U × univ) where fderiv Φ is invertible, so φ.symm is C^∞ on φ '' W₀
  let W₀ : Set (T × N) :=
    φ.source ∩ (U ×ˢ Set.univ) ∩
      (fderiv ℝ Φ) ⁻¹' {A : (T × N) →L[ℝ] E | ∃ e : (T × N) ≃L[ℝ] E, (e : (T × N) →L[ℝ] E) = A}
  have hW₀_nhds : W₀ ∈ 𝓝 (u₀, (0 : N)) := by
    refine Filter.inter_mem (Filter.inter_mem (φ.open_source.mem_nhds hmem_src)
      (hUuniv_open.mem_nhds hmem0)) ?_
    have hfderiv_cont : ContinuousAt (fderiv ℝ Φ) (u₀, 0) :=
      ((hΦ_smooth.of_le (WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ CInf)).continuousOn_fderiv_of_isOpen
        hUuniv_open (by norm_num)).continuousAt (hUuniv_open.mem_nhds hmem0)
    have hD₀_nhds := D₀e.nhds
    rw [← hΦ_deriv.fderiv] at hD₀_nhds
    exact hfderiv_cont.preimage_mem_nhds hD₀_nhds
  obtain ⟨W₁, hW₁_sub, hW₁_open, hW₁_mem⟩ := mem_nhds_iff.mp hW₀_nhds
  have hφ_symm_smooth : ContDiffOn ℝ CInf φ.symm (φ '' W₁) := by
    intro y hy
    rcases hy with ⟨z, hzW₁, rfl⟩
    have hz_src : z ∈ φ.source := (hW₁_sub hzW₁).1.1
    have hz_U : z ∈ U ×ˢ (Set.univ : Set N) := (hW₁_sub hzW₁).1.2
    obtain ⟨ez, hez⟩ := (hW₁_sub hzW₁).2
    have hφz_tgt : φ z ∈ φ.target := φ.map_source hz_src
    have hsymm_eq : φ.symm (φ z) = z := φ.left_inv hz_src
    have hΦ_z : ContDiffAt ℝ CInf Φ (φ.symm (φ z)) := by
      rw [hsymm_eq]; exact hΦ_smooth.contDiffAt (hUuniv_open.mem_nhds hz_U)
    have hΦ_dz : HasFDerivAt Φ (ez : (T × N) →L[ℝ] E) (φ.symm (φ z)) := by
      rw [hsymm_eq, hez]
      exact (hΦ_smooth.contDiffAt (hUuniv_open.mem_nhds hz_U)).differentiableAt
        (by simp [CInf]) |>.hasFDerivAt
    exact (φ.contDiffAt_symm hφz_tgt hΦ_dz hΦ_z).contDiffWithinAt
  -- Fiber linear map A u (t, w) = fderiv ℝ f u t + (w - P u w) is invertible near u₀ with bounded inverse
  let A : T → (T × N) →L[ℝ] E := fun u =>
    (fderiv ℝ f u).comp (ContinuousLinearMap.fst ℝ T N) +
      (ContinuousLinearMap.id ℝ E - P u).comp (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N))
  have hA_cont : ContinuousAt A u₀ := by
    have h1 : ContinuousAt (fderiv ℝ f) u₀ :=
      (hf_fderiv_smooth.continuousOn).continuousAt (hU.mem_nhds hu₀)
    have h2 : ContinuousAt P u₀ :=
      (hP_smooth.continuousOn).continuousAt (hU.mem_nhds hu₀)
    have h1' : ContinuousAt (fun u => (fderiv ℝ f u).comp (ContinuousLinearMap.fst ℝ T N)) u₀ :=
      ((ContinuousLinearMap.compL ℝ (T × N) T E).flip (ContinuousLinearMap.fst ℝ T N)).continuous.continuousAt.comp h1
    have h2' : ContinuousAt (fun u => (ContinuousLinearMap.id ℝ E - P u).comp
        (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N))) u₀ :=
      ((ContinuousLinearMap.compL ℝ (T × N) E E).flip
        (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N))).continuous.continuousAt.comp
        (continuousAt_const.sub h2)
    exact h1'.add h2'
  have hAu₀ : A u₀ = (D₀e : (T × N) →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    rintro ⟨dt, dw⟩
    have hP0 : P u₀ (dw : E) = 0 := orthoProj_eq_zero_of_ortho fun t => by
      rw [real_inner_comm]
      exact dw.property (L₀ t) ⟨t, rfl⟩
    change fderiv ℝ f u₀ dt + ((dw : E) - P u₀ (dw : E)) = L₀ dt + (dw : E)
    simp [L₀, hP0]
  have hA_inv_cont : ContinuousAt (fun u => ContinuousLinearMap.inverse (A u)) u₀ := by
    have h0 : ContinuousAt ContinuousLinearMap.inverse (A u₀) := by
      rw [hAu₀]; exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := CInf) D₀e).continuousAt
    exact h0.comp hA_cont
  -- Shrink U₁ ⊆ U around u₀ and δ > 0 so that U₁ × ball 0 δ ⊆ W₁, A u is invertible and ‖(A u)⁻¹‖ ≤ C
  let C : ℝ := ‖ContinuousLinearMap.inverse (A u₀)‖ + 1
  have hC_pos : 0 < C := by positivity
  have hU₁_nhds : {u ∈ U | (∃ e : (T × N) ≃L[ℝ] E, (e : (T × N) →L[ℝ] E) = A u) ∧
      ‖ContinuousLinearMap.inverse (A u)‖ ≤ C} ∈ 𝓝 u₀ := by
    refine Filter.inter_mem (hU.mem_nhds hu₀) (Filter.inter_mem ?_ ?_)
    · have hD₀_nhds := D₀e.nhds
      rw [← hAu₀] at hD₀_nhds
      exact hA_cont.preimage_mem_nhds hD₀_nhds
    · have hlt : ‖ContinuousLinearMap.inverse (A u₀)‖ < C := by dsimp [C]; linarith
      have hnorm : ContinuousAt (fun u : T => ‖ContinuousLinearMap.inverse (A u)‖) u₀ :=
        (continuous_norm (E := E →L[ℝ] T × N)).continuousAt.comp hA_inv_cont
      have hev : ∀ᶠ u : T in 𝓝 u₀, ‖ContinuousLinearMap.inverse (A u)‖ < C :=
        hnorm.eventually (Iio_mem_nhds hlt)
      exact hev.mono fun _ hu => hu.le
  have hprod_nhds : W₁ ∈ 𝓝 (u₀, (0 : N)) := hW₁_open.mem_nhds hW₁_mem
  rw [nhds_prod_eq] at hprod_nhds
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := Filter.mem_prod_iff.mp hprod_nhds
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hS₁)
  obtain ⟨δ, hδ, hball₂⟩ := Metric.mem_nhds_iff.mp hS₂
  -- Choose η > 0 so that:
  -- (1) ball (f u₀) η ⊆ φ '' W₁
  -- (2) ball (f u₀) (2 * η) ⊆ V
  -- (3) ∀ q ∈ X' ∩ ball (f u₀) (2 * η), h q ∈ ball u₀ r₁
  -- (4) C * η < δ
  have hφW₁_open : IsOpen (φ '' W₁) :=
    φ.isOpen_image_of_subset_source hW₁_open (fun z hz => (hW₁_sub hz).1.1)
  have hfu₀_in_φW₁ : f u₀ ∈ φ '' W₁ := ⟨(u₀, 0), hW₁_mem, by simp [φ, Φ]⟩
  obtain ⟨η₁, hη₁, hball_φ⟩ := Metric.isOpen_iff.mp hφW₁_open (f u₀) hfu₀_in_φW₁
  have hfu₀_in_V : f u₀ ∈ X' ∩ V := by
    rw [← himg]; exact ⟨u₀, hu₀, rfl⟩
  obtain ⟨η₂, hη₂, hball_V⟩ := Metric.isOpen_iff.mp hV (f u₀) hfu₀_in_V.2
  have hh_pre : h ⁻¹' Metric.ball u₀ r₁ ∈ 𝓝[X' ∩ V] (f u₀) := by
    have h0 : Tendsto h (𝓝[X' ∩ V] (f u₀)) (𝓝 (h (f u₀))) := hh_cont (f u₀) hfu₀_in_V
    rw [hh_inv u₀ hu₀] at h0
    exact h0 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  rw [Metric.mem_nhdsWithin_iff] at hh_pre
  obtain ⟨η₃, hη₃, hball_h⟩ := hh_pre
  let η : ℝ := min (min η₁ (η₂ / 2)) (min (η₃ / 2) (δ / (2 * C)))
  have hη_pos : 0 < η := by positivity
  let ψ : E → T := fun y => (φ.symm y).1
  refine ⟨η, ψ, hη_pos, ?_, ?_, ?_⟩
  · have hsub : Metric.ball (f u₀) η ⊆ φ '' W₁ :=
      (Metric.ball_subset_ball (by
        have h1 : η ≤ min η₁ (η₂ / 2) := min_le_left _ _
        exact h1.trans (min_le_left _ _))).trans hball_φ
    exact contDiffOn_fst.comp (hφ_symm_smooth.mono hsub) fun y hy => Set.mem_univ _
  · intro y hy
    have hy_φ : y ∈ φ '' W₁ := hball_φ (Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_left _ _)) hy)
    rcases hy_φ with ⟨z, hzW₁, rfl⟩
    have hleft : φ.symm (φ z) = z := φ.left_inv (hW₁_sub hzW₁).1.1
    simpa [ψ, hleft] using (hW₁_sub hzW₁).1.2.1
  · intro y hy p hp hmin
    have hdist_yp : ‖y - p‖ < η := by
      have hle : ‖y - p‖ ≤ ‖y - f u₀‖ := hmin (f u₀) hfu₀_in_V.1
      have hlt : ‖y - f u₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact hle.trans_lt hlt
    have hp_ball2 : p ∈ Metric.ball (f u₀) (2 * η) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hlt : ‖y - f u₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      calc ‖p - f u₀‖ = ‖(p - y) + (y - f u₀)‖ := by congr 1; abel
        _ ≤ ‖p - y‖ + ‖y - f u₀‖ := norm_add_le _ _
        _ = ‖y - p‖ + ‖y - f u₀‖ := by rw [norm_sub_rev]
        _ < η + η := add_lt_add hdist_yp hlt
        _ = 2 * η := by ring
    have hp_V : p ∈ V := hball_V (Metric.ball_subset_ball (by
      have h1 : η ≤ η₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith) hp_ball2)
    have hp_XV : p ∈ X' ∩ V := ⟨hp, hp_V⟩
    have hp_ball3 : p ∈ Metric.ball (f u₀) η₃ := Metric.ball_subset_ball (by
      have h1 : η ≤ η₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith) hp_ball2
    let u : T := h p
    have hu_ball : u ∈ Metric.ball u₀ r₁ := hball_h ⟨hp_ball3, hp_XV⟩
    have hu_prop := hball₁ hu_ball
    have hu_U : u ∈ U := hu_prop.1.1
    obtain ⟨eu, heu⟩ := hu_prop.1.2.1
    have hnorm_inv : ‖ContinuousLinearMap.inverse (A u)‖ ≤ C := hu_prop.1.2.2
    have hfu_eq : f u = p := by
      have hp_img : p ∈ f '' U := by rwa [himg]
      rcases hp_img with ⟨u', hu', rfl⟩
      rw [show u = u' from hh_inv u' hu']
    -- First-order optimality: y - p ⊥ range (fderiv ℝ f u)
    have hortho : ∀ v : T, ⟪y - p, fderiv ℝ f u v⟫ = 0 := by
      rw [← hfu_eq]
      exact inner_sub_nearest_eq_zero hU hu_U
        ((hf_smooth.contDiffAt (hU.mem_nhds hu_U)).differentiableAt (by simp [CInf]))
        (fun t ht => (himg.subset ⟨t, ht, rfl⟩).1) (by simpa [hfu_eq] using hmin)
    have hPyp : P u (y - p) = 0 := orthoProj_eq_zero_of_ortho hortho
    -- Solve A u (t, w) = y - p
    let z : T × N := eu.symm (y - p)
    have hAz : A u z = y - p := by
      rw [← heu]
      exact eu.apply_symm_apply _
    have hAz_expand : fderiv ℝ f u z.1 + ((z.2 : E) - P u (z.2 : E)) = y - p := by
      simpa [A] using hAz
    -- Apply P u to both sides to show z.1 = 0
    have hPz1 : P u (fderiv ℝ f u z.1) = 0 := by
      have h1 : P u (fderiv ℝ f u z.1 + ((z.2 : E) - P u (z.2 : E))) = P u (y - p) :=
        congrArg (P u) hAz_expand
      rw [map_add, hPyp] at h1
      have h2 : P u ((z.2 : E) - P u (z.2 : E)) = 0 :=
        orthoProj_eq_zero_of_ortho fun v => orthoProj_sub_inner_eq_zero (hinj u hu_U) (z.2 : E) v
      rw [h2, add_zero] at h1
      exact h1
    have hfz1 : fderiv ℝ f u z.1 = 0 := by
      rwa [orthoProj_apply_range (hinj u hu_U)] at hPz1
    have hz1 : z.1 = 0 := hinj u hu_U (by simpa using hfz1)
    have hnormal : (z.2 : E) - P u (z.2 : E) = y - p := by
      simpa [hfz1] using hAz_expand
    -- Bound ‖z.2‖ < δ
    have hz2_lt : z.2 ∈ Metric.ball (0 : N) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hinv_eq : ContinuousLinearMap.inverse (A u) = (eu.symm : E →L[ℝ] (T × N)) := by
        rw [← heu]; exact ContinuousLinearMap.inverse_equiv eu
      have hnorm_z : ‖z‖ ≤ C * ‖y - p‖ := by
        have h1 : ‖z‖ = ‖ContinuousLinearMap.inverse (A u) (y - p)‖ := by
          rw [hinv_eq]; rfl
        rw [h1]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _))
      have hnorm_z2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
      have hCη : C * η < δ := by
        have h1 : η ≤ δ / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : C * η ≤ δ / 2 := by
          calc C * η ≤ C * (δ / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
            _ = δ / 2 := by field_simp [hC_pos.ne']
        linarith
      calc ‖z.2‖ ≤ ‖z‖ := hnorm_z2
        _ ≤ C * ‖y - p‖ := hnorm_z
        _ < C * η := mul_lt_mul_of_pos_left hdist_yp hC_pos
        _ < δ := hCη
    -- Therefore (u, z.2) ∈ W₁ ⊆ φ.source and Φ (u, z.2) = y
    have huz_W₁ : (u, z.2) ∈ W₁ := hS₁₂ ⟨hu_prop.2, hball₂ hz2_lt⟩
    have huz_src : (u, z.2) ∈ φ.source := (hW₁_sub huz_W₁).1.1
    have hΦ_eq : φ (u, z.2) = y := by
      change Φ (u, z.2) = y
      simp only [Φ, hfu_eq, hnormal, add_sub_cancel]
    have hsymm : φ.symm y = (u, z.2) := by
      rw [← hΦ_eq, φ.left_inv huz_src]
    have hψy : ψ y = u := by simp [ψ, hsymm]
    rw [hψy, hfu_eq]

end TubularNeighborhood

/-- Global smooth tubular neighborhood retraction onto a smooth projective variety `X`,
defined on a finite union of open convex sets `U₀ = ⋃ i : Fin m, Q i`. -/
lemma exists_smooth_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ (m : ℕ) (Q : Fin m → Set (HSpace n)) (r : HSpace n → HSpace n),
      (∀ i, IsOpen (Q i)) ∧
      (∀ i, Convex ℝ (Q i)) ∧
      X ⊆ ⋃ i, Q i ∧
      ContDiffOn ℝ CInf r (⋃ i, Q i) ∧
      (∀ x ∈ X, r x = x) ∧
      (∀ y ∈ ⋃ i, Q i, r y ∈ X) ∧
      (∀ y ∈ ⋃ i, Q i, ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
        (ψ : HSpace n → HChartSpace d),
        HolLiftInto X U g ∧ ψ y ∈ U ∧ ContDiffAt ℝ CInf ψ y ∧
        r =ᶠ[𝓝 y] fun z => projPt (g (ψ z))) := by
  classical
  let eE := toEucl n
  let eT := toChartEucl d
  let X' : Set (EuclSpace n) := eE '' X
  have hX_compact : IsCompact X := isCompact_of_projAlg hX.1
  have hX'_compact : IsCompact X' := hX_compact.image eE.continuous
  have hX'_nonempty : X'.Nonempty := hX.2.1.nonempty.image eE
  -- For every x' ∈ X', construct a local tubular chart on EuclSpace n
  have hloc : ∀ x' ∈ X',
      ∃ (η : ℝ) (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
        (ψ' : EuclSpace n → ChartEucl d),
        0 < η ∧ HolLiftInto X U g ∧
        ContDiffOn ℝ CInf ψ' (Metric.ball x' η) ∧
        (∀ y ∈ Metric.ball x' η, eT.symm (ψ' y) ∈ U) ∧
        (∀ y ∈ Metric.ball x' η, ∀ p ∈ X', (∀ q ∈ X', ‖y - p‖ ≤ ‖y - q‖) →
          p = eE (projPt (g (eT.symm (ψ' y))))) := by
    intro x' hx'
    rcases hx' with ⟨x, hxX, rfl⟩
    obtain ⟨U, V, g, h, hlift, hV, hxV, himg, hh_cont, hh_inv, hinj⟩ := hX.2.2 x hxX
    have hx_in_img : x ∈ (fun u => projPt (g u)) '' U := by
      rw [himg]; exact ⟨hxX, hxV⟩
    rcases hx_in_img with ⟨u₀, hu₀, hgu₀⟩
    let U' : Set (ChartEucl d) := eT.symm ⁻¹' U
    let V' : Set (EuclSpace n) := eE.symm ⁻¹' V
    let f' : ChartEucl d → EuclSpace n := fun u' => eE (projPt (g (eT.symm u')))
    let h' : EuclSpace n → ChartEucl d := fun y' => eT (h (eE.symm y'))
    have hU' : IsOpen U' := hlift.1.preimage eT.symm.continuous
    have hV' : IsOpen V' := hV.preimage eE.symm.continuous
    have hu₀' : eT u₀ ∈ U' := by simpa [U'] using hu₀
    have hf'_smooth : ContDiffOn ℝ CInf f' U' :=
      eE.contDiff.comp_contDiffOn ((contDiffOn_of_holLiftInto hlift).comp
        eT.symm.contDiff.contDiffOn (fun _ hu => hu))
    have himg' : f' '' U' = X' ∩ V' := by
      ext y'
      constructor
      · rintro ⟨u', hu', rfl⟩
        have hpg : projPt (g (eT.symm u')) ∈ X ∩ V := by
          rw [← himg]; exact ⟨eT.symm u', hu', rfl⟩
        exact ⟨⟨_, hpg.1, rfl⟩, by simpa [V', f'] using hpg.2⟩
      · rintro ⟨⟨z, hzX, rfl⟩, hzV'⟩
        have hzV : z ∈ V := by simpa [V'] using hzV'
        have hz_img : z ∈ (fun u => projPt (g u)) '' U := by
          rw [himg]; exact ⟨hzX, hzV⟩
        rcases hz_img with ⟨u, hu, rfl⟩
        exact ⟨eT u, by simpa [U'] using hu, by simp [f']⟩
    have hh'_cont : ContinuousOn h' (X' ∩ V') := by
      refine eT.continuous.comp_continuousOn (hh_cont.comp eE.symm.continuous.continuousOn ?_)
      rintro y' ⟨⟨z, hzX, rfl⟩, hzV'⟩
      exact ⟨by simpa using hzX, by simpa [V'] using hzV'⟩
    have hh'_inv : ∀ u' ∈ U', h' (f' u') = u' := by
      intro u' hu'
      simp only [h', f', ContinuousLinearEquiv.symm_apply_apply]
      rw [hh_inv (eT.symm u') hu', ContinuousLinearEquiv.apply_symm_apply]
    have hinj' : ∀ u' ∈ U', Function.Injective (fderiv ℝ f' u') := by
      intro u' hu'
      have hf_at : DifferentiableAt ℝ (fun t => projPt (g t)) (eT.symm u') :=
        ((contDiffOn_of_holLiftInto hlift).contDiffAt (hlift.1.mem_nhds hu')).differentiableAt
          (by simp [CInf])
      have hfd : fderiv ℝ f' u' =
          (eE : HSpace n →L[ℝ] EuclSpace n).comp
            ((fderiv ℝ (fun t => projPt (g t)) (eT.symm u')).comp
              (eT.symm : ChartEucl d →L[ℝ] HChartSpace d)) := by
        have h1 := eE.hasFDerivAt.comp (eT.symm u') hf_at.hasFDerivAt
        have h2 := h1.comp u' eT.symm.hasFDerivAt
        exact h2.fderiv
      rw [hfd]
      exact eE.injective.comp ((hinj (eT.symm u') hu').comp eT.symm.injective)
    obtain ⟨η, ψ', hη, hψ'_smooth, hψ'_U', hψ'_min⟩ :=
      local_tubular_chart hU' hV' hu₀' hf'_smooth himg' hh'_cont hh'_inv hinj'
    have hfu₀' : f' (eT u₀) = eE x := by simp [f', hgu₀]
    rw [hfu₀'] at hψ'_smooth hψ'_U' hψ'_min
    exact ⟨η, U, g, ψ', hη, hlift, hψ'_smooth, hψ'_U', hψ'_min⟩
  choose η U g ψ' hη hlift hψ'_smooth hψ'_U' hψ'_min using hloc
  -- Compactness finite subcover of X'
  have hcov : X' ⊆ ⋃ x' : X', Metric.ball x'.val (η x'.val x'.property) := by
    intro x' hx'
    exact Set.mem_iUnion.mpr ⟨⟨x', hx'⟩, Metric.mem_ball_self (hη x' hx')⟩
  obtain ⟨t, ht⟩ := hX'_compact.elim_finite_subcover
    (fun x' : X' => Metric.ball x'.val (η x'.val x'.property))
    (fun _ => Metric.isOpen_ball) hcov
  let eFin : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let c : Fin t.card → EuclSpace n := fun i => (eFin i).val.val
  let hc : ∀ i, c i ∈ X' := fun i => (eFin i).val.property
  let Q : Fin t.card → Set (HSpace n) := fun i => eE ⁻¹' Metric.ball (c i) (η (c i) (hc i))
  -- Global nearest point retraction on EuclSpace n
  have hex_near : ∀ y : EuclSpace n, ∃ p ∈ X', ∀ q ∈ X', ‖y - p‖ ≤ ‖y - q‖ := by
    intro y
    have hcont : ContinuousOn (fun q : EuclSpace n => ‖y - q‖) X' := by fun_prop
    obtain ⟨p, hpX', hpmin⟩ := hX'_compact.exists_isMinOn hX'_nonempty hcont
    exact ⟨p, hpX', fun q hq => hpmin hq⟩
  let r' : EuclSpace n → EuclSpace n := fun y => Classical.choose (hex_near y)
  have hr'_mem : ∀ y, r' y ∈ X' := fun y => (Classical.choose_spec (hex_near y)).1
  have hr'_min : ∀ y, ∀ q ∈ X', ‖y - r' y‖ ≤ ‖y - q‖ := fun y =>
    (Classical.choose_spec (hex_near y)).2
  have hr'_eq_local : ∀ i : Fin t.card, ∀ y ∈ Metric.ball (c i) (η (c i) (hc i)),
      r' y = eE (projPt (g (c i) (hc i) (eT.symm (ψ' (c i) (hc i) y)))) := fun i y hy =>
    hψ'_min (c i) (hc i) y hy (r' y) (hr'_mem y) (hr'_min y)
  let r : HSpace n → HSpace n := fun z => eE.symm (r' (eE z))
  have hr_local : ∀ i : Fin t.card, ∀ z ∈ Q i,
      r z = projPt (g (c i) (hc i) (eT.symm (ψ' (c i) (hc i) (eE z)))) := by
    intro i z hz
    simp only [r]
    rw [hr'_eq_local i (eE z) hz, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨t.card, Q, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Metric.isOpen_ball.preimage eE.continuous
  · intro i
    exact (convex_ball (c i) (η (c i) (hc i))).linear_preimage eE.toLinearMap
  · intro x hx
    have hx' : eE x ∈ ⋃ a ∈ t, Metric.ball a.val (η a.val a.property) := ht ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx' ⊢
    rcases hx' with ⟨a, ha, hball⟩
    refine ⟨eFin.symm ⟨a, ha⟩, ?_⟩
    simpa [Q, c] using hball
  · intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    have hQi : IsOpen (Q i) := Metric.isOpen_ball.preimage eE.continuous
    let ψ_i : HSpace n → HChartSpace d := fun w => eT.symm (ψ' (c i) (hc i) (eE w))
    have hψi_smooth : ContDiffAt ℝ CInf ψ_i z :=
      eT.symm.contDiff.contDiffAt.comp z
        (((hψ'_smooth (c i) (hc i)).contDiffAt (Metric.isOpen_ball.mem_nhds hi)).comp z
          eE.contDiff.contDiffAt)
    have hpg_smooth : ContDiffAt ℝ CInf (fun w => projPt (g (c i) (hc i) (ψ_i w))) z := by
      have h1 : ContDiffAt ℝ CInf (fun u => projPt (g (c i) (hc i) u)) (ψ_i z) :=
        (contDiffOn_of_holLiftInto (hlift (c i) (hc i))).contDiffAt
          ((hlift (c i) (hc i)).1.mem_nhds (hψ'_U' (c i) (hc i) (eE z) hi))
      exact h1.comp z hψi_smooth
    have heq : r =ᶠ[𝓝 z] fun w => projPt (g (c i) (hc i) (ψ_i w)) := by
      filter_upwards [hQi.mem_nhds hi] with w hw
      exact hr_local i w hw
    exact (hpg_smooth.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro x hx
    have h0 : ‖eE x - r' (eE x)‖ ≤ 0 := by
      simpa using hr'_min (eE x) (eE x) ⟨x, hx, rfl⟩
    have hsub0 : eE x - r' (eE x) = 0 := norm_le_zero_iff.mp h0
    have heq : r' (eE x) = eE x := (sub_eq_zero.mp hsub0).symm
    simp [r, heq]
  · intro y _
    rcases hr'_mem (eE y) with ⟨x, hxX, hxe⟩
    have : r y = x := by simp [r, ← hxe]
    rwa [this]
  · intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    have hQi : IsOpen (Q i) := Metric.isOpen_ball.preimage eE.continuous
    let ψ_i : HSpace n → HChartSpace d := fun w => eT.symm (ψ' (c i) (hc i) (eE w))
    refine ⟨U (c i) (hc i), g (c i) (hc i), ψ_i, hlift (c i) (hc i),
      hψ'_U' (c i) (hc i) (eE y) hi, ?_, ?_⟩
    · exact eT.symm.contDiff.contDiffAt.comp y
        (((hψ'_smooth (c i) (hc i)).contDiffAt (Metric.isOpen_ball.mem_nhds hi)).comp y
          eE.contDiff.contDiffAt)
    · filter_upwards [hQi.mem_nhds hi] with w hw
      exact hr_local i w hw

/-! ### Section 3: Pullback of Forms, Closedness, and Period Preservation -/

lemma extDeriv_pullbackForm_eq_zero {n d k : ℕ} {X : Set (HSpace n)} {U₀ : Set (HSpace n)}
    {r : HSpace n → HSpace n} {ω : AmbientForm (HSpace n) (2 * k)}
    (hU₀ : IsOpen U₀) (hr_smooth : ContDiffOn ℝ CInf r U₀)
    (hr_local : ∀ y ∈ U₀, ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
      (ψ : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ ψ y ∈ U ∧ ContDiffAt ℝ CInf ψ y ∧
      r =ᶠ[𝓝 y] fun z => projPt (g (ψ z)))
    (hω : OffDiagonalTest X d k ω) :
    ∀ y ∈ U₀, extDeriv (pullbackForm r ω) y = 0 := by
  intro y hy
  have hω_smooth : ContDiff ℝ CInf ω := contDiff_infty.mpr fun m => hω.1 m
  have hω_diff : DifferentiableAt ℝ ω (r y) :=
    hω_smooth.contDiffAt.differentiableAt (by simp [CInf])
  have hr_at : ContDiffAt ℝ CInf r y := hr_smooth.contDiffAt (hU₀.mem_nhds hy)
  have hpb := extDeriv_pullback (r := CInf) hω_diff hr_at minSmoothness_two_le_CInf
  obtain ⟨U, g, ψ, hlift, hψy, hψ_smooth, hreq⟩ := hr_local y hy
  have hpg_diff : DifferentiableAt ℝ (fun t => projPt (g t)) (ψ y) :=
    ((contDiffOn_of_holLiftInto hlift).contDiffAt (hlift.1.mem_nhds hψy)).differentiableAt
      (by simp [CInf])
  have hψ_diff : DifferentiableAt ℝ ψ y := hψ_smooth.differentiableAt (by simp [CInf])
  have hry : r y = projPt (g (ψ y)) := hreq.self_of_nhds
  have hfderiv_r : fderiv ℝ r y =
      (fderiv ℝ (fun t => projPt (g t)) (ψ y)).comp (fderiv ℝ ψ y) := by
    rw [hreq.fderiv_eq]
    exact (hpg_diff.hasFDerivAt.comp y hψ_diff.hasFDerivAt).fderiv
  obtain ⟨_, a, b, hab, hne, htest⟩ := hω
  ext v
  change (extDeriv (fun x => (ω (r x)).compContinuousLinearMap (fderiv ℝ r x)) y) v = 0
  rw [hpb]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hry, hfderiv_r]
  exact (htest U g hlift (ψ y) hψy).1 (fun j => fderiv ℝ ψ y (v j))


lemma simplexPeriod_pullbackForm_eq {n m : ℕ} (hm : 1 ≤ m) {X U₀ : Set (HSpace n)}
    {r : HSpace n → HSpace n} (hU₀ : IsOpen U₀) (hXU₀ : X ⊆ U₀)
    (hr_smooth : ContDiffOn ℝ CInf r U₀) (hr_id : ∀ x ∈ X, r x = x)
    (ω : AmbientForm (HSpace n) m) {s : Simplex m (HSpace n)}
    (hsX : ∀ t, s t ∈ X) (hsm : IsSmoothSimplex s) :
    simplexPeriod (pullbackForm r ω) s = simplexPeriod ω s := by
  dsimp only [simplexPeriod]
  let g := simplexExtension s
  change (∫ t in stdSimplex m, (pullbackForm r ω) (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))) =
    ∫ t in stdSimplex m, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))
  rw [setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hm),
    setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hm)]
  refine setIntegral_congr_fun (openSimplex_isOpen m).measurableSet fun u hu => ?_
  have hgu_X : g u ∈ X := simplexExtension_mem_of_chainIn hsX hsm (openSimplex_subset_stdSimplex m hu)
  have hrg_eq : (fun v => r (g v)) =ᶠ[𝓝 u] g := by
    filter_upwards [(openSimplex_isOpen m).mem_nhds hu] with v hv
    exact hr_id _ (simplexExtension_mem_of_chainIn hsX hsm (openSimplex_subset_stdSimplex m hv))
  have hr_diff : DifferentiableAt ℝ r (g u) :=
    (hr_smooth.contDiffAt (hU₀.mem_nhds (hXU₀ hgu_X))).differentiableAt (by simp [CInf])
  have hg_diff : DifferentiableAt ℝ g u :=
    (simplexExtension_contDiff hsm).contDiffAt.differentiableAt (by simp [CInf])
  have hcomp_fd : (fderiv ℝ r (g u)).comp (fderiv ℝ g u) = fderiv ℝ g u := by
    rw [← (hr_diff.hasFDerivAt.comp u hg_diff.hasFDerivAt).fderiv]
    exact hrg_eq.fderiv_eq
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, hr_id _ hgu_X]
  congr 1
  funext i
  change ((fderiv ℝ r (g u)).comp (fderiv ℝ g u)) (Pi.single i (1 : ℝ)) = _
  rw [hcomp_fd]

lemma period_pullbackForm_eq {n m : ℕ} (hm : 1 ≤ m) {X U₀ : Set (HSpace n)}
    {r : HSpace n → HSpace n} (hU₀ : IsOpen U₀) (hXU₀ : X ⊆ U₀)
    (hr_smooth : ContDiffOn ℝ CInf r U₀) (hr_id : ∀ x ∈ X, r x = x)
    (ω : AmbientForm (HSpace n) m) {c : Chain m (HSpace n)}
    (hcX : ChainIn X c) (hcsm : IsSmoothChain c) :
    period (pullbackForm r ω) c = period ω c := by
  simp only [period, Finsupp.sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcs : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [simplexPeriod_pullbackForm_eq hm hU₀ hXU₀ hr_smooth hr_id ω (hcX s hcs) (hcsm s hcs)]

end Hodge.Tube

/-!
# Descent of off-diagonal periods to ordinary singular homology

For a smooth cycle bounding a continuous chain, make both chains fine by
the same subdivision. Straighten simplices by affine interpolation on a
tubular neighbourhood. Only the original boundary has to be smooth.
The prism from that boundary to its straightening stays in the tube.
Stokes applies there to a closed pullback of the test form.
-/
noncomputable section
namespace Hodge
open OMA.S_wp_hodge_conjecture OMA.FineHodge
open HodgePair.Facts (on_eq projective_compact)
open Prism Tube MeasureTheory Filter

variable {q n d k : ℕ} {X : Set (HSpace n)}

def P (α : AmbientForm (HSpace n) q) : Chain q (HSpace n) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod α)

lemma P_eq (α : AmbientForm (HSpace n) q) (c : Chain q (HSpace n)) :
    P α c = period α c := by
  simp only [P,Finsupp.linearCombination_apply,period,Rat.smul_def]

lemma P_single (α : AmbientForm (HSpace n) q) (s : Simplex q (HSpace n)) :
    P α (Finsupp.single s 1) = simplexPeriod α s := by simp [P]

variable {U : Set (HSpace n)} {α : AmbientForm (HSpace n) q}

lemma P_bd_single (hq : 1 ≤ q) (ho : IsOpen U)
    (ha : ContDiffOn ℝ CInf α U) (hz : ∀ x ∈ U, extDeriv α x = 0)
    {s : Simplex (q+1) (HSpace n)}
    (hu : ∀ x, s x ∈ U) (hs : IsSmoothSimplex s) :
    P α (boundary q (Finsupp.single s 1)) = 0 := by
  have he := stokes_simplex hq (U₀ := ⟨U,ho⟩) ha hu hs
  have he' : simplexPeriod (extDeriv α) s = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [hz _ (simplexExtension_mem_of_chainIn hu hs ht)]
    rfl
  rw [he'] at he
  rw [boundary_single,one_smul,map_sum]
  simpa only [P,Finsupp.linearCombination_single,Rat.smul_def,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_one] using he.symm

def Local (U : Set (HSpace n)) (a : HSpace n → HSpace n)
    (s : Simplex q (HSpace n)) : Prop :=
  ∃ B ⊆ U, Convex ℝ B ∧ (∀ x, s x ∈ B) ∧ ∀ i, a (vertices s i) ∈ B

def Fine {E : Type} [MetricSpace E] (δ : ℝ) (c : Chain q E) : Prop :=
  ∀ s, c s ≠ 0 → ∀ x y, dist (s x) (s y) < δ

lemma fine_local {δ : ℝ} (ht : Metric.thickening (2*δ) X ⊆ U)
    {a : HSpace n → HSpace n} (ha : ∀ x ∈ X, dist (a x) x < δ)
    {c : Chain q (HSpace n)} (hc : ChainIn X c) (hf : Fine δ c)
    {s : Simplex q (HSpace n)} (hs : c s ≠ 0) : Local U a s := by
  let o := stdVert q 0
  refine ⟨Metric.ball (s o) (2*δ),fun y hy =>
    ht (Metric.mem_thickening_iff.mpr ⟨s o,hc s hs o,hy⟩),convex_ball _ _,?_,?_⟩
  · intro x
    exact Metric.mem_ball.mpr (by linarith [hf s hs x o, dist_nonneg (x:=s x) (y:=s o)])
  · intro i
    exact Metric.mem_ball.mpr (by
      apply lt_of_le_of_lt (dist_triangle _ (vertices s i) _)
      rw [two_mul]
      exact add_lt_add (ha _ (hc s hs _)) (hf s hs _ _))

lemma P_bd_lin (hq : 1 ≤ q) (ho : IsOpen U)
    (ha : ContDiffOn ℝ CInf α U) (hz : ∀ x ∈ U, extDeriv α x = 0)
    {a : HSpace n → HSpace n} {b : Chain (q+1) (HSpace n)}
    (hb : ∀ s, b s ≠ 0 → Local U a s) :
    P α (boundary q (lin a (q+1) b)) = 0 := by
  change (((P α).comp (boundary q)).comp (lin a (q+1))) b = 0
  apply on_eq _ (0 : Chain (q+1) (HSpace n) →ₗ[ℚ] ℂ) b
  intro s hs
  obtain ⟨_,hu,hv,_,hw⟩ := hb s hs
  change P α (boundary q (lin a (q+1) (Finsupp.single s 1))) = 0
  rw [lin_single]
  exact P_bd_single hq ho ha hz (fun x => hu (blend_mem hv hw x)) (straight_smooth a s)

lemma P_eq_lin (hq : 1 ≤ q) (ho : IsOpen U)
    (ha : ContDiffOn ℝ CInf α U) (hz : ∀ x ∈ U, extDeriv α x = 0)
    {a : HSpace n → HSpace n} {c : Chain q (HSpace n)}
    (hc : ∀ s, c s ≠ 0 → Local U a s)
    (hs : IsSmoothChain c) (hcy : IsCycle c) : P α c = P α (lin a q c) := by
  rw [← sub_eq_zero,← map_sub,← boundary_track a hcy]
  change (((P α).comp (boundary q)).comp (track a q)) c = 0
  apply on_eq _ (0 : Chain q (HSpace n) →ₗ[ℚ] ℂ) c
  intro s h
  obtain ⟨_,hu,hv,hb,hw⟩ := hc s h
  change P α (boundary q (track a q (Finsupp.single s 1))) = 0
  rw [track_single,one_smul]
  suffices ∀ z : TupleChain (q+1) (Color q),
      P α (boundary q (realize s (straight a s) (q+1) z)) = 0 from this _
  intro z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | single v r =>
    rw [realize_single,show Finsupp.single (interpolate s (straight a s) v) r =
      r • Finsupp.single (interpolate s (straight a s) v) (1:ℚ) by simp,map_smul,map_smul]
    have he := P_bd_single hq ho ha hz (s := interpolate s (straight a s) v)
      (fun x => hu (interpolate_mem hv hb (blend_mem hv hw) v x))
      (interpolate_smooth (hs s h) (straight_smooth a s) v)
    rw [he,smul_zero]

lemma boundary_iter {E : Type} [TopologicalSpace E] (r : ℕ) (b : Chain (q+1) E) :
    boundary q ((subdivChain (q+1))^[r] b) = (subdivChain q)^[r] (boundary q b) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (subdivChain q),
      boundary_subdivChain,ih]

/-- For a single smooth projective variety, one fixed tube and one retraction
work simultaneously for *all* periods and all degrees. -/
theorem tube (hX : SmoothProj n d X) :
    ∃ (U : Set (HSpace n)) (r : HSpace n → HSpace n), IsOpen U ∧ X ⊆ U ∧
      ContDiffOn ℝ CInf r U ∧ (∀ x ∈ X, r x = x) ∧ (∀ x ∈ U, r x ∈ X) ∧
      ∀ (k : ℕ) (ω : AmbientForm (HSpace n) (2*k)), OffDiagonalTest X d k ω →
        ContDiffOn ℝ CInf (pullbackForm r ω) U ∧
        ∀ x ∈ U, extDeriv (pullbackForm r ω) x = 0 := by
  obtain ⟨m,Q,r,hQ,_,hsub,hr,he,hf,hl⟩ := exists_smooth_retraction hX
  have ho := isOpen_iUnion hQ
  refine ⟨_,r,ho,hsub,hr,he,hf,?_⟩
  intro k ω hω
  exact ⟨contDiffOn_pullbackForm ho hr (Set.mapsTo_univ _ _)
    (contDiff_infty.mpr hω.1).contDiffOn,extDeriv_pullbackForm_eq_zero ho hr hl hω⟩

/-- No smoothness is required of the bounding chain. -/
theorem period_boundary (hX : SmoothProj n d X) {c : Chain (2*k) (HSpace n)}
    (hc : ChainIn X c) (hs : IsSmoothChain c) (hz : IsCycle c)
    {b : Chain (2*k+1) (HSpace n)} (hb : ChainIn X b) (he : boundary (2*k) b = c)
    {ω : AmbientForm (HSpace n) (2*k)} (hω : OffDiagonalTest X d k ω) : period ω c = 0 := by
  have hk : 1 ≤ 2*k := by
    by_cases h : k = 0
    · subst k
      exact (not_offDiagonalTest_zero hω).elim
    · omega
  obtain ⟨V,r,ho,hsub,hr,heq,_,hl⟩ := tube hX
  obtain ⟨ha,hz'⟩ := hl k ω hω
  obtain ⟨ε,hε,hu⟩ := (projective_compact hX.1).exists_thickening_subset_open ho hsub
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : Metric.thickening (2*δ) X ⊆ V := by rw [show 2*δ = ε by unfold δ; ring]; exact hu
  have hid : ∀ x ∈ X, dist (id x) x < δ := fun x _ => by simpa using hδ
  obtain ⟨j,hj,hj'⟩ := ((mesh c hδ).and (mesh b hδ)).exists
  have hc' := chainIn_subdivIter j hc
  have hs' := smooth_iter hs j
  have hm := P_eq_lin hk ho ha hz'
    (fun _ h => fine_local ht hid hc' hj h) hs' (isCycle_subdivIter j hz)
  have hn := P_bd_lin hk ho ha hz'
    (fun _ h => fine_local ht hid (chainIn_subdivIter j hb) hj' h)
  rw [boundary_lin,boundary_iter,he,← hm,P_eq,
    period_pullbackForm_eq hk ho hsub hr heq ω hc' hs',period_iter hk hs hz j hω.1] at hn
  exact hn

end Hodge
end

/-!
# Descending periods through the two spans

Only the specified smooth cycles are used to generate the first span.
The generators of the second span come from continuous simplices.
-/
noncomputable section
namespace Hodge.Descent
open OMA.S_wp_hodge_conjecture OMA.FineHodge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

def smoothCycles (X : Set E) (q : ℕ) : Submodule ℚ (Chain q E) where
  carrier := {c | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  zero_mem' := by
    refine ⟨chainIn_zero _,fun _ h => (h rfl).elim,?_⟩
    cases q with
    | zero => trivial
    | succ j => exact map_zero (boundary j)
  add_mem' := by
    rintro a b ⟨ha,hsa,hza⟩ ⟨hb,hsb,hzb⟩
    refine ⟨chainIn_add ha hb,?_,?_⟩
    · intro s hs
      by_cases h : a s = 0
      · exact hsb s (fun he => hs (by simp [h,he]))
      · exact hsa s h
    cases q with
    | zero => trivial
    | succ j =>
      change boundary j a = 0 at hza
      change boundary j b = 0 at hzb
      change boundary j (a+b) = 0
      rw [map_add,hza,hzb,add_zero]
  smul_mem' := by
    rintro k a ⟨ha,hsa,hza⟩
    refine ⟨chainIn_smul k ha,fun s hs => hsa s (fun he => hs (by simp [he])),?_⟩
    cases q with
    | zero => trivial
    | succ j =>
      change boundary j a = 0 at hza
      change boundary j (k • a) = 0
      rw [map_smul,hza,smul_zero]

def carried (X : Set E) (q : ℕ) : Submodule ℚ (Chain q E) where
  carrier := {c | ChainIn X c}
  zero_mem' := chainIn_zero _
  add_mem' := fun ha hb => chainIn_add ha hb
  smul_mem' := fun r _ ha => chainIn_smul r ha

end Hodge.Descent
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372469
-- Credit: @jangsa. Support lemmas adapted to the prism above.
/-! Comparing singular cycles with their images in a neighborhood. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.FineHodge
open HodgePair.Facts (on_eq atom_decomp)
open Hodge.Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q p : ℕ}

variable {X Y U V : Set E} {r : ℝ} {a : C(E,E)}

lemma realize_inside {s u : Simplex q E} (c : TupleChain p (Color q))
    (h : ∀ x, ∀ t ∈ Set.Icc (0:ℝ) 1, (1-t) • s x + t • u x ∈ U) :
    ChainIn U (realize s u p c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact chainIn_zero _
  | add x y hx hy => rw [map_add]; exact chainIn_add hx hy
  | single v w =>
    rw [realize_single]
    exact chainIn_single _ _ fun t => h (floorMap v t) _ (height_bounds v t)

omit [NormedSpace ℝ E] in
lemma on_atoms {c : Chain q E} (F : Chain q E →ₗ[ℚ] Chain p E)
    (h : ∀ s, c s ≠ 0 → ChainIn U (F (Finsupp.single s 1))) :
    ChainIn U (F c) := by
  rw [← atom_decomp c,map_sum]
  apply chainIn_sum
  intro s hs
  rw [map_smul]
  exact chainIn_smul _ (h _ (Finsupp.mem_support_iff.mp hs))

omit [NormedSpace ℝ E] in
lemma push_fixed (h : ∀ x ∈ X, a x = x) {c : Chain q E} (hc : ChainIn X c) :
    pushChain a c = c := by
  apply on_eq _ LinearMap.id c
  intro s hs
  rw [pushChain_single,show a.comp s = s from ContinuousMap.ext fun x => h _ (hc s hs x)]
  rfl

/-- A global *ambient* map that is a retraction on a neighborhood.
Its values outside that neighborhood need not belong to the set. -/
def HasRetraction {F : Type} [TopologicalSpace F] (X : Set F) : Prop :=
  ∃ (U : Set F) (r : C(F,F)), IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

end HodgePair.Rel
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406994
-- Credit: @jangsa. Uniform estimate using the same smooth tube.
/-!
# Replacing vertices by finitely many points

Only the straightening of each individual simplex has to be continuous.
The vertex selector may be arbitrary, provided it moves points only a
little. Track the original simplex to its straightening by a prism.
-/

noncomputable section
namespace HodgePair.Finite
open OMA.S_wp_hodge_conjecture OMA.FineHodge HodgePair.Rel Hodge.Prism
open OMA.FineHodge (subdivChain chainIn_subdivIter isCycle_subdivIter exists_homotopy_subdivIter mesh)
open HodgePair.Facts (atom_decomp)
open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
variable {X U : Set E} {r : ℝ}

lemma prism_in {a : E → E} (hu : thickening (2*r) X ⊆ U)
    (ha : ∀ x ∈ X, dist (a x) x < r)
    {c : Chain j E} (hc : ChainIn X c)
    (hf : ∀ s, c s ≠ 0 → ∀ x y, dist (s x) (s y) < r) :
    ChainIn U (track a j c) := by
  apply on_atoms
  intro s hs
  rw [track_single,one_smul]
  let o := stdVert j 0
  have hb := convex_ball (s o) (2*r)
  have hr : 0 < r := by simpa using hf s hs o o
  have hm (x) : s x ∈ ball (s o) (2*r) :=
    (hf s hs x o).trans (by linarith)
  have hw : ∀ x, straight a s x ∈ ball (s o) (2*r) := by
    apply blend_mem hb
    intro i
    let x := stdVert j i
    change dist (a (s x)) (s o) < 2*r
    linarith [dist_triangle (a (s x)) (s x) (s o),ha _ (hc s hs x),hf s hs x o]
  apply realize_inside
  intro x t ht
  exact hu (mem_thickening_iff.mpr ⟨s o,hc s hs o,
    hb (hm x) (hw x) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩)

theorem represent {V : Set E} {f : C(E,E)} {a : E → E}
    (hf : ∀ x ∈ X, f x = x) (hU : ∀ x ∈ U, f x ∈ V) (hx : X ⊆ V)
    (hu : thickening (2*r) X ⊆ U) (hr : 0 < r)
    (ha : ∀ x ∈ X, dist (a x) x < r)
    {z : Chain j E} (hz : ChainIn X z) (h : IsCycle z) :
    ∀ᶠ t : ℕ in Filter.atTop, ∃ b, ChainIn V b ∧
      boundary j b = z - pushChain f (lin a j ((subdivChain j)^[t] z)) := by
  filter_upwards [mesh z hr] with t ht
  have hc := chainIn_subdivIter t hz
  obtain ⟨b,hb,eb⟩ := exists_homotopy_subdivIter t hz h
  refine ⟨b + pushChain f (track a j ((subdivChain j)^[t] z)),?_,?_⟩
  · exact chainIn_add (fun s h t => hx (hb s h t))
      (chainIn_pushChain hU (prism_in hu ha hc ht))
  · rw [map_add,eb,boundary_pushChain,boundary_track a (isCycle_subdivIter t h),
      map_sub,push_fixed hf hc]
    abel

omit [NormedSpace ℝ E] in
lemma selector (h : IsCompact X) (hr : 0 < r) :
    ∃ (A : Set E) (_ : Fintype A) (a : E → E),
      (∀ x ∈ X, a x ∈ A) ∧ ∀ x ∈ X, dist (a x) x < r := by
  classical
  obtain ⟨A,_,hA,hc⟩ := finite_cover_balls_of_compact h hr
  have hg (x) (hx : x ∈ X) : ∃ y ∈ A, dist y x < r := by
    obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hc hx)
    exact ⟨y,hy,by rw [dist_comm]; exact he⟩
  let a := fun x => if h : x ∈ X then (hg x h).choose else x
  refine ⟨A,hA.fintype,a,?_,?_⟩
  · intro x hx
    simpa only [a,dif_pos hx] using (hg x hx).choose_spec.1
  · intro x hx
    simpa only [a,dif_pos hx] using (hg x hx).choose_spec.2

variable {G : Type} [AddCommGroup G] [Module ℚ G]

def sample (A : Set E) (f : C(E,E)) (L : Chain j E →ₗ[ℚ] G)
    (w : Fin (j+1) → A) : G :=
  L (Finsupp.single (f.comp (blend (Subtype.val ∘ w))) 1)

theorem samples {A : Set E} {a : E → E} (ha : ∀ x ∈ X, a x ∈ A)
    {c : Chain j E} (hc : ChainIn X c) (f : C(E,E)) (L : Chain j E →ₗ[ℚ] G) :
    L (pushChain f (lin a j c)) ∈ Submodule.span ℚ (range (sample A f L)) := by
  rw [← atom_decomp c,map_sum,map_sum,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,map_smul,map_smul,lin_single,pushChain_single]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  let w (i : Fin (j+1)) : A :=
    ⟨a (vertices s i),ha _ (hc s (Finsupp.mem_support_iff.mp hs) _)⟩
  exact ⟨w,rfl⟩

end HodgePair.Finite
end

/-!
# Uniform rational rank bounds

One net controls all degrees and all linear observations that vanish
on boundaries. In particular it controls the quotient in the Hodge
problem, even with continuous cycles throughout.
-/
noncomputable section
namespace HodgePair.Finite
open OMA.S_wp_hodge_conjecture OMA.FineHodge HodgePair.Rel Hodge.Prism
open OMA.FineHodge (chainIn_subdivIter)
open HodgePair.Facts (atom_decomp projective_compact)
open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
variable {G : Type} [AddCommGroup G] [Module ℚ G]

theorem uniform_rank (h : HasRetraction X) (hc : IsCompact X) :
    ∃ N : ℕ, ∀ (j : ℕ) (S : Set (Chain j E)), (∀ z ∈ S, ChainIn X z ∧ IsCycle z) →
      ∀ (G : Type) [AddCommGroup G] [Module ℚ G] (L : Chain j E →ₗ[ℚ] G),
      (∀ b, ChainIn X b → L (boundary j b) = 0) →
      let W := LinearMap.range (L.comp (Submodule.span ℚ S).subtype)
      Module.Finite ℚ W ∧ Module.finrank ℚ W ≤ N ^ (j+1) := by
  classical
  obtain ⟨U,f,ho,hx,hf,hU⟩ := h
  obtain ⟨ε,hε,he⟩ := hc.exists_thickening_subset_open ho hx
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hu : thickening (2*r) X ⊆ U := by rw [show 2*r = ε by unfold r; ring]; exact he
  obtain ⟨A,hA,a,hmem,hmove⟩ := selector hc hr
  refine ⟨Fintype.card A,?_⟩
  intro j S hS G _ _ L hL
  let V := Submodule.span ℚ (range (sample A f L))
  have hv : FiniteDimensional ℚ V :=
    FiniteDimensional.span_of_finite ℚ (finite_range _)
  have hi : Submodule.span ℚ S ≤ V.comap L := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨hi,hc⟩ := hS z hz
    obtain ⟨t,b,hb,eb⟩ := (represent hf hU (Subset.refl X) hu hr hmove hi hc).exists
    have ee := hL b hb
    rw [eb,map_sub,sub_eq_zero] at ee
    change L z ∈ V
    rw [ee]
    exact samples hmem (chainIn_subdivIter t hi) f L
  have hl : LinearMap.range (L.comp (Submodule.span ℚ S).subtype) ≤ V := by
    rintro _ ⟨z,rfl⟩
    exact hi z.property
  refine ⟨Submodule.finiteDimensional_of_le hl,(Submodule.finrank_mono hl).trans ?_⟩
  have hb := finrank_range_le_card (R := ℚ) (sample A f L)
  rw [Fintype.card_fun,Fintype.card_fin] at hb
  exact hb

end HodgePair.Finite
end

/-!
# Rank of the simultaneous period map

Use the same smooth tube for the Betti bound and Stokes. Only a
continuous extension from a smaller closed tube is needed to act on
the ambient chain complex. The entire period vector factors through
the quotient image, even when the collection of tests is infinite.
-/
noncomputable section
namespace Hodge.Descent
open OMA.S_wp_hodge_conjecture HodgePair.Rel HodgePair.Finite
open HodgePair.Facts (projective_compact)
open Metric Module

theorem tube_extension {n d : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X) :
    HasRetraction X := by
  obtain ⟨U,r,hU,hsub,hr,hfix,him,_⟩ := Hodge.tube hx
  obtain ⟨δ,hδ,hs⟩ := (projective_compact hx.1).exists_cthickening_subset_open hU hsub
  let K := cthickening δ X
  let s : C(K,HSpace n) := ⟨K.domRestrict r,continuousOn_iff_continuous_domRestrict.mp
    (hr.continuousOn.mono hs)⟩
  obtain ⟨f,hf⟩ := s.exists_restrict_eq isClosed_cthickening
  have he (x) (h : x ∈ K) : f x = r x := DFunLike.congr_fun hf ⟨x,h⟩
  have hu := self_subset_thickening hδ X
  have hk : thickening δ X ⊆ K := thickening_subset_cthickening _ _
  exact ⟨_,f,isOpen_thickening,hu,
    fun x h => (he x (hk (hu h))).trans (hfix x h),
    fun x h => (he x (hk h)).symm ▸ him x (hs (hk h))⟩

theorem compare_images {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] B) (g : A →ₗ[ℚ] C) (hf : Module.Finite ℚ f.range)
    (h : ∀ x, f x = 0 → g x = 0) :
    Module.Finite ℚ g.range ∧ finrank ℚ g.range ≤ finrank ℚ f.range := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let t := g.rangeRestrict.comp s
  have ht : Function.Surjective t := by
    rintro ⟨_,x,rfl⟩
    refine ⟨f.rangeRestrict x,Subtype.ext ?_⟩
    have he := LinearMap.ext_iff.mp hs (f.rangeRestrict x)
    have eq : f (s (f.rangeRestrict x)) = f x := congrArg Subtype.val he
    exact sub_eq_zero.mp ((map_sub g _ _).symm.trans
      (h _ (by rw [map_sub,eq,sub_self])))
  exact ⟨Module.Finite.of_surjective t ht, LinearMap.finrank_le_finrank_of_surjective ht⟩

/-- A single N works for all degrees on X. The rightmost inequality
concerns the simultaneous family, over the rational numbers. -/
theorem rank_bounds (n d : ℕ) (X : Set (HSpace n)) (hx : SmoothProj n d X) :
    ∃ N : ℕ, ∀ k : ℕ,
    let C := Chain (2*k) (HSpace n)
    let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
    let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
      (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
    let H := LinearMap.range (B.mkQ.comp Z.subtype)
    let W := LinearMap.range (LinearMap.pi F)
    Module.Finite ℚ H ∧ Module.Finite ℚ W ∧
       finrank ℚ H ≤ N ^ (2*k+1) ∧ finrank ℚ W ≤ finrank ℚ H := by
  obtain ⟨N,hN⟩ := uniform_rank (tube_extension hx) (projective_compact hx.1)
  refine ⟨N,?_⟩
  intro k C Z B F H W
  obtain ⟨hf,hr⟩ := hN (2*k) {c | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    (fun _ h => ⟨h.1,h.2.2⟩) _ B.mkQ
    (fun b hb => (Submodule.Quotient.mk_eq_zero B).mpr (Submodule.subset_span ⟨b,hb,rfl⟩))
  have hZ : Z ≤ smoothCycles X (2*k) := Submodule.span_le.mpr fun _ h => h
  have hB : B ≤ (carried X (2*k+1)).map (boundary (2*k)) :=
    Submodule.span_le.mpr fun _ h => h
  suffices h : ∀ c : Z, B.mkQ c.val = 0 → LinearMap.pi F c = 0 by
    obtain ⟨hw,he⟩ := compare_images (B.mkQ.comp Z.subtype) (LinearMap.pi F) hf h
    exact ⟨hf,hw,hr,he⟩
  intro c hc
  obtain ⟨b,hb,eb⟩ := hB ((Submodule.Quotient.mk_eq_zero B).mp hc)
  have hz : ChainIn X c.val ∧ IsSmoothChain c.val ∧ IsCycle c.val := hZ c.property
  funext ω
  exact (Hodge.P_eq ω.val c.val).trans
    (Hodge.period_boundary hx hz.1 hz.2.1 hz.2.2 hb eb ω.property)

theorem finite_images (n d : ℕ) (X : Set (HSpace n)) (hx : SmoothProj n d X)
    (k : ℕ) (_hk : k ≤ d) :
    let C := Chain (2*k) (HSpace n)
    let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
    let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
      (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) ∧
    Module.Finite ℚ (LinearMap.range (LinearMap.pi F)) := by
  obtain ⟨_,h⟩ := rank_bounds n d X hx
  exact ⟨(h k).1,(h k).2.1⟩

end Hodge.Descent
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2.H4 := by
  exact Hodge.Descent.finite_images
