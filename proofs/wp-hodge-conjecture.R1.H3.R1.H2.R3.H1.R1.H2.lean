import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-
Relative de Rham separation for smooth projective pairs (X, Y)
Target: wp-hodge-conjecture.R1.H3.R1.H2.R3.H1.R1.H2

Author: Xavier Butler (with AI research assistance).

Proof architecture (zero PDEs):
1. Rational functional separation on singular chains produces φ : Chain (2k) E →ₗ[ℚ] ℚ
   vanishing on X-boundaries and Y-cycles with φ c = 1.
2. Projective neighborhood retractions and relative tuple-cocycle comparison (adapted
   under Apache 2.0 from merged upstream proofs/wp-hodge-conjecture.R1.H3.R3.H2.lean by
   @jangsa, and smooth barycentric subdivision + simplex Stokes theorem adapted under
   Apache 2.0 from merged upstream proofs/wp-hodge-conjecture.R1.H3.R3.H1.lean by @jangsa,
   both building on @scipher888 PR 366223, @longvvy PR 363294, and @William7743 PR 326724
   in lefttosolve2/open-math-agents) convert φ into a local tuple cocycle L of scale r > 0.
3. A globally C^∞ partition of unity ρ_i supported in r/4-balls covering compact X
   yields recursive Bott-Tu differential forms ω_q via Mathlib's extDeriv satisfying
   δ ω_{q+1} = extDeriv ω_q on a neighborhood W₁ ⊇ X and vanishing identically on an
   open neighborhood V ⊇ Y.
4. Smooth barycentric subdivision brings c to mesh < r/8 while preserving all smooth
   periods; an exact Alexander-Whitney zig-zag coboundary telescopes the top-form period
   to the snapped Čech cocycle sum, and a tuple prism homotopy equates that sum to
   L(V u) = φ u = φ c = 1.
-/


namespace HodgeRelDeRham.Aux
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical Topology

def RelCompProp : Prop :=
  ∀ (n j : ℕ) (X Y : Set (HSpace n)), ProjAlg n X → Y ⊆ X → ProjAlg n Y →
    ∀ φ : Chain j (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → φ (boundary j b) = 0) →
      (∀ a, ChainIn Y a → IsCycle a → φ a = 0) →
    let V : Chain j (HSpace n) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun s => Finsupp.single
        (fun i : Fin (j+1) => s (_root_.stdSimplex.vertex i)) (1 : ℚ))
    let D : ((Fin (j+2) → HSpace n) →₀ ℚ) →ₗ[ℚ] ((Fin (j+1) → HSpace n) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (j+2),
        ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))
    ∃ r > (0:ℝ), ∃ L : ((Fin (j+1) → HSpace n) →₀ ℚ) →ₗ[ℚ] ℚ,
      (∀ b : Fin (j+2) → HSpace n, (∀ i, b i ∈ X) →
        (∀ i l, dist (b i) (b l) < r) → L (D (Finsupp.single b 1)) = 0) ∧
      (∀ z : Fin (j+1) → HSpace n, (∀ i, z i ∈ X) →
        (∃ y ∈ Y, dist (z 0) y < r) → L (Finsupp.single z 1) = 0) ∧
      ∀ u : Chain j (HSpace n), ChainIn X u → IsCycle u →
        (∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < r) → φ u = L (V u)

lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re =
      ∑ j : Fin (n + 1), Complex.normSq (z j) := by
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

lemma mvpoly_continuous_eval {ι : Type*} (p : MvPolynomial ι ℂ) :
    Continuous (fun z : ι → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun z : ι → ℂ => MvPolynomial.eval z (p + q)) =
        (fun z => MvPolynomial.eval z p + MvPolynomial.eval z q) :=
      funext fun z => map_add _ _ _
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun z : ι → ℂ => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        (fun z => MvPolynomial.eval z p * z i) :=
      funext fun z => by rw [map_mul, MvPolynomial.eval_X]
    rw [this]; exact hp.mul (continuous_apply i)

open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z; simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq (mvpoly_continuous_eval p.val) continuous_const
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

theorem atom_decomp {j : ℕ} {E : Type*} [TopologicalSpace E] (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {j : ℕ} {E : Type*} [TopologicalSpace E]
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c, map_sum, map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul, map_smul, h σ (Finsupp.mem_support_iff.mp hs)]

end HodgeRelDeRham.Aux


-- Step wp-hodge-conjecture.R1.H3.R3.H1
-- Credit: @jangsa
/-
Fine subdivision preserving all smooth periods

The chain homotopy is thin. Each (q+1)-simplex that it uses factors
through the original q-simplex by an affine reparametrization. Its
period against any (q+1)-form is zero by the dimension bound, and
Stokes gives simultaneous preservation of the q-periods. Neither the
Hodge type nor closedness of the test form is needed in positive degree.
Uniform continuity on the finitely many source simplices controls the
mesh. Enlarge a finite net by the vertices of the resulting chain.

This file adapts the following merged sources under Apache 2.0.
* @scipher888, PR 366223, wp-hodge-conjecture.R3.H2.R1.H1
  The affine subdivision, chain homotopy and contraction estimates.
* @longvvy, PR 363294, wp-hodge-conjecture.R3.H2.R2.H1
  The simplex calculus and Stokes theorem.
Both sources are taken at 0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91.
The import supplies @William7743's compactness and chain lemmas.
-/

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
noncomputable section

/- ### Subdivision on chains -/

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

/- ### Affine simplices and affine chains inside `BarySimplex m` -/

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

/- ### Affine chains, cone operator, and `∂² = 0` -/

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

/- ### Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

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

/- ### Subdivision and homotopy operators on singular chains `Chain k E` -/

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

/- ### Iterated subdivision and mesh-diameter contraction -/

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

/- ### Metric diameter contraction in `BarySimplex m` -/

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

/- ### Compactness of `BarySimplex j` -/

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

/- ### Simplex calculus and Stokes -/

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
    | zero => exact (HodgeRelDeRham.Aux.atom_decomp a).symm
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

lemma vertices_net {n j : ℕ} {X : Set (HSpace n)} (hc : IsCompact X)
    {a : Chain j (HSpace n)} (ha : ChainIn X a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (HSpace n), (∀ x ∈ S, x ∈ X) ∧
      (∀ x ∈ X, ∃ y ∈ S, dist x y < δ) ∧
      ∀ s, a s ≠ 0 → ∀ i, s (_root_.stdSimplex.vertex i) ∈ S := by
  classical
  obtain ⟨T,hTX,hT,hcover⟩ := finite_cover_balls_of_compact hc hδ
  let verts : Simplex j (HSpace n) → Finset (HSpace n) :=
    fun s => Finset.univ.image (fun i : Fin (j+1) => s (_root_.stdSimplex.vertex i))
  refine ⟨hT.toFinset ∪ a.support.biUnion verts,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hTX (hT.mem_toFinset.mp hx)
    · obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ha s (Finsupp.mem_support_iff.mp hs) _
  · intro x hx
    obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨y,Finset.mem_union_left _ (hT.mem_toFinset.mpr hy),Metric.mem_ball.mp hd⟩
  · intro s hs i
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s,Finsupp.mem_support_iff.mpr hs,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)

end
end OMA.FineHodge

namespace OMA.FineHodge
open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators
noncomputable section

/- An affine parametrization factors through a Euclidean space of the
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
open HodgeRelDeRham.Aux (on_eq projective_compact)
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



-- Step wp-hodge-conjecture.R1.H3.R3.H2
-- Credit: @jangsa
/-
Relative cochains on projective algebraic pairs

1. The comparison uses a neighborhood retraction of each of X and Y.
   Extend the functional to a neighborhood of X by pushforward. A prism
   shows that the extension vanishes on cycles near Y. Subtract a
   coboundary to make it vanish on chains there. Apply the result to
   affine simplices, and a second prism to compare fine cycles with
   their affine straightenings. The formula forces vanishing on distant
   tuples starting near Y as well. There are no smoothness assumptions.
2. To obtain the retractions even in the presence of singularities,
   prove a one-variable real projection theorem by sign elimination.
   This gives monotone selections of least-gradient points near a
   compact zero set of a nonnegative polynomial.
3. Bound the length of a discrete gradient descent by the variation
   of such a selection. A local secant estimate works even across
   jumps of the selector. This gives continuity of the limiting map.
4. Express the projective set by polynomial equations on complex
   matrix columns and a unit-sphere equation in real coordinates.

The affine simplex and cone calculations adapt @scipher888's PR 366223
(OMA file proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean at
0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91, Apache 2.0).
The parent reduction, @William7743's PR 326724, supplies projective
compactness, equivariance and chain identities. The variation argument
is inspired by K. Kurdyka, On gradients of functions definable in
o-minimal structures, Ann. Inst. Fourier 48 (1998), Thm. 1,
https://doi.org/10.5802/aif.1638.
-/

/- The affine simplex and cone calculation adapt @scipher888's
subdivision source, PR 366223, Apache 2.0. -/
namespace OMA.PairHodge
open OMA.S_wp_hodge_conjecture
noncomputable section

def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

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

/- ### Affine simplices and affine chains inside `BarySimplex m` -/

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

end
end OMA.PairHodge

/-
# Prisms on ordered tuples

The cone and augmentation here generalize the cone calculation in
@scipher888's subdivision proof (Apache 2.0, PR 366223). The two ends of
a prism are distinguished by a Boolean label. The recursive filling of
the two ends and the prisms on the faces uses formal tuples throughout.
-/
noncomputable section
namespace HodgePair.Prism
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
      OMA.PairHodge.double_face_cancel (prism k) v,sub_zero,sub_self,map_zero,sub_zero]

end HodgePair.Prism
end

/- Affine interpolation and the geometric prism. An arbitrary assignment
of new vertices is allowed. No continuity of that assignment is used. -/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture OMA.PairHodge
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

end HodgePair.Prism
end

/- The geometric interpolation defines a chain homotopy from the identity
to straightening with any assignment of new vertices. -/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture OMA.PairHodge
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

end HodgePair.Prism
end

namespace HodgePair
open OMA.S_wp_hodge_conjecture OMA.PairHodge
noncomputable section

theorem factor_on {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (M : Submodule ℚ A)
    (F : A →ₗ[ℚ] B) (L : A →ₗ[ℚ] ℚ)
    (h : ∀ x ∈ M, F x = 0 → L x = 0) :
    ∃ H : B →ₗ[ℚ] ℚ, ∀ x ∈ M, L x = H (F x) := by
  let f := F.comp M.subtype
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let t := (L.comp M.subtype).comp g
  obtain ⟨H,hH⟩ := t.exists_extend
  refine ⟨H,?_⟩
  intro x hx
  let u : M := ⟨x,hx⟩
  let v := f.rangeRestrict u
  have he : f.rangeRestrict (g v) = v := LinearMap.ext_iff.mp hg v
  have hh : F (g v).val = F x := congrArg Subtype.val he
  have ha := h (x - (g v).val) (M.sub_mem hx (g v).property) (by rw [map_sub,hh,sub_self])
  rw [map_sub,sub_eq_zero] at ha
  exact ha.trans (LinearMap.ext_iff.mp hH v).symm

def bdAny {E : Type} [TopologicalSpace E] (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j-1) E :=
  Nat.casesOn (motive := fun a => Chain a E →ₗ[ℚ] Chain (a-1) E) j 0 (fun t => boundary t)

lemma cycle_iff_bd {E : Type} [TopologicalSpace E] {j : ℕ} (c : Chain j E) :
    IsCycle c ↔ bdAny j c = 0 := by
  cases j with
  | zero => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | succ j => rfl

lemma vertex_std {j : ℕ} (i : Fin (j+1)) :
    stdVert j i = _root_.stdSimplex.vertex i := by
  ext l
  simp [stdVert,Pi.single_apply]
  rfl

end
end HodgePair

/- Comparing singular cycles with their images in a neighborhood. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open HodgeRelDeRham.Aux (on_eq atom_decomp)
open HodgePair.Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q p : ℕ}

def sweep (a : C(E,E)) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q+1) E :=
  Finsupp.linearCombination ℚ (fun s => realize s (a.comp s) (q+1) (prism q id))

lemma sweep_single (a : C(E,E)) (s : Simplex q E) (x : ℚ) :
    sweep a q (Finsupp.single s x) = x • realize s (a.comp s) (q+1) (prism q id) :=
  Finsupp.linearCombination_single _ _ _

omit [NormedSpace ℝ E] in
lemma post_face (a : C(E,E)) (s : Simplex (q+1) E) (i : Fin (q+2)) :
    simplexFace (a.comp s) i = a.comp (simplexFace s i) := rfl

lemma boundary_sweep_zero (a : C(E,E)) (c : Chain 0 E) :
    boundary 0 (sweep a 0 c) = c - pushChain a c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [sweep_single,map_smul,realize_boundary,bd_prism_zero,map_sub,
      realize_cap,realize_cap,pushChain_single]
    simp [smul_sub]

lemma boundary_sweep_succ (a : C(E,E)) (c : Chain (q+1) E) :
    boundary (q+1) (sweep a (q+1) c) =
      c - pushChain a c - sweep a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [sweep_single,map_smul,realize_boundary,bd_prism,map_sub,map_sub,
      realize_cap,realize_cap,map_sum,boundary_single,pushChain_single,map_smul,map_sum,
      smul_sub,smul_sub]
    simp only [Bool.false_eq_true,↓reduceIte,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp_rw [map_smul,realize_prism_face,post_face,sweep_single]

lemma boundary_sweep (a : C(E,E)) {c : Chain q E} (hz : IsCycle c) :
    boundary q (sweep a q c) = c - pushChain a c := by
  cases q with
  | zero => exact boundary_sweep_zero a c
  | succ j =>
    change boundary j c = 0 at hz
    rw [boundary_sweep_succ,hz,map_zero,sub_zero]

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

lemma sweep_inside (h : ∀ x ∈ V, ∀ t ∈ Set.Icc (0:ℝ) 1,
    (1-t) • x + t • a x ∈ U) {c : Chain q E} (hc : ChainIn V c) :
    ChainIn U (sweep a q c) := by
  apply on_atoms
  intro s hs
  rw [sweep_single,one_smul]
  exact realize_inside _ fun x => h _ (hc s hs x)

lemma track_inside (ht : Metric.thickening r X ⊆ U)
    {c : Chain q E} (hc : ChainIn X c) (hf : ∀ s, c s ≠ 0 → ∀ x y, dist (s x) (s y) < r) :
    ChainIn U (track id q c) := by
  apply on_atoms
  intro s hs
  rw [track_single,one_smul]
  let o := stdVert q 0
  have hb := convex_ball (s o) r
  have hm : ∀ x, s x ∈ Metric.ball (s o) r := fun x => hf s hs x o
  have hw : ∀ x, straight id s x ∈ Metric.ball (s o) r :=
    blend_mem hb (fun i => hm (stdVert q i))
  apply realize_inside
  intro x t h
  exact ht (Metric.mem_thickening_iff.mpr ⟨s o,hc s hs o,
    hb (hm x) (hw x) (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)⟩)

omit [NormedSpace ℝ E] in
lemma push_fixed (h : ∀ x ∈ X, a x = x) {c : Chain q E} (hc : ChainIn X c) :
    pushChain a c = c := by
  apply on_eq _ LinearMap.id c
  intro s hs
  rw [pushChain_single,show a.comp s = s from ContinuousMap.ext fun x => h _ (hc s hs x)]
  rfl

omit [NormedSpace ℝ E] in
lemma push_cycle (a : C(E,E)) {c : Chain q E} (hz : IsCycle c) :
    IsCycle (pushChain a c) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hz
    change boundary j _ = 0
    rw [boundary_pushChain,hz,map_zero]

end HodgePair.Rel
end

/- Normalization of a cochain vanishing on cycles. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge

variable {E : Type} [TopologicalSpace E] {q : ℕ} {V : Set E}

lemma bd_sq (c : Chain (q+2) E) : boundary q (boundary (q+1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single s r =>
    let f (u : Fin (q+1) → Fin (q+3)) : Simplex q E :=
      s.comp ⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩
    have hf (i : Fin (q+3)) (j : Fin (q+2)) :
        simplexFace (simplexFace s i) j = f (i.succAbove ∘ j.succAbove) := by
      apply ContinuousMap.ext
      intro t
      exact congrArg s (_root_.stdSimplex.map_comp_apply j.succAbove i.succAbove t)
    have hz := double_face_cancel (fun u => Finsupp.single (f u) (1:ℚ)) id
    rw [boundary_single,map_smul,map_sum]
    apply smul_eq_zero_of_right
    simp only [boundary_single,hf]
    simpa only [Function.id_comp,Finsupp.smul_single,smul_eq_mul,mul_one] using hz

lemma bd_cycle (b : Chain (q+1) E) : IsCycle (boundary q b) := by
  cases q with
  | zero => trivial
  | succ j => exact bd_sq _

def chainsOn (V : Set E) (q : ℕ) : Submodule ℚ (Chain q E) where
  carrier := {c | ChainIn V c}
  zero_mem' := chainIn_zero _
  add_mem' := fun hx hy => chainIn_add hx hy
  smul_mem' := fun a _ h => chainIn_smul a h

lemma normalize (φ : Chain q E →ₗ[ℚ] ℚ)
    (h : ∀ c, ChainIn V c → IsCycle c → φ c = 0) :
    ∃ ψ : Chain q E →ₗ[ℚ] ℚ, (∀ c, ChainIn V c → ψ c = 0) ∧
      ∀ c, IsCycle c → ψ c = φ c := by
  obtain ⟨H,hH⟩ := factor_on (chainsOn V q) (bdAny q) φ
    (fun c hc hz => h c hc ((cycle_iff_bd c).mpr hz))
  refine ⟨φ - H.comp (bdAny q),?_,?_⟩
  · exact fun c hc => sub_eq_zero.mpr (hH c hc)
  · intro c hz
    rw [LinearMap.sub_apply,LinearMap.comp_apply,(cycle_iff_bd c).mp hz,map_zero,sub_zero]

end HodgePair.Rel
end

/- Enlarging a pair without changing the cocycle on cycles. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : ℕ} {X Y U V : Set E}

/-- A global *ambient* map that is a retraction on a neighborhood.
Its values outside that neighborhood need not belong to the set. -/
def HasRetraction {F : Type} [TopologicalSpace F] (X : Set F) : Prop :=
  ∃ (U : Set F) (r : C(F,F)), IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

theorem thicken (hX : HasRetraction X) (hY : HasRetraction Y)
    (hyx : Y ⊆ X) (hcx : IsCompact X) (hcy : IsCompact Y)
    (φ : Chain q E →ₗ[ℚ] ℚ)
    (hc : ∀ b, ChainIn X b → φ (boundary q b) = 0)
    (hy : ∀ a, ChainIn Y a → IsCycle a → φ a = 0) :
    ∃ r > (0:ℝ), ∃ ψ : Chain q E →ₗ[ℚ] ℚ,
      (∀ b, ChainIn (Metric.thickening r X) b → ψ (boundary q b) = 0) ∧
      (∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0) ∧
      ∀ c, ChainIn X c → IsCycle c → ψ c = φ c := by
  obtain ⟨U,f,ho,hsub,hfix,hf⟩ := hX
  obtain ⟨W,g,hw,hyw,hgy,hg⟩ := hY
  obtain ⟨ε,hε,hu⟩ := hcx.exists_thickening_subset_open ho hsub
  let V := W ∩ {x | dist x (g x) < ε}
  have hv : IsOpen V :=
    hw.inter (isOpen_lt (continuous_id.dist g.continuous) continuous_const)
  have hyV : Y ⊆ V := fun y h => ⟨hyw h,by simp [hgy y h,hε]⟩
  have hs : ∀ x ∈ V, ∀ t ∈ Set.Icc (0:ℝ) 1, (1-t) • x + t • g x ∈ U := by
    intro x hx t ht
    have h1 : x ∈ Metric.ball (g x) ε := hx.2
    have h2 : g x ∈ Metric.ball (g x) ε := Metric.mem_ball_self hε
    exact hu (Metric.mem_thickening_iff.mpr ⟨g x,hyx (hg _ hx.1),
      convex_ball _ _ h1 h2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩)
  let θ : Chain q E →ₗ[ℚ] ℚ := φ.comp (pushChain f)
  have hc' : ∀ b, ChainIn U b → θ (boundary q b) = 0 := by
    intro b hb
    change φ (pushChain f (boundary q b)) = 0
    rw [← boundary_pushChain]
    exact hc _ (chainIn_pushChain hf hb)
  have hy' : ∀ c, ChainIn V c → IsCycle c → θ c = 0 := by
    intro c hi hz
    have ha := hc' _ (sweep_inside hs hi)
    rw [boundary_sweep g hz,map_sub,sub_eq_zero] at ha
    have hb := chainIn_pushChain (fun x (hx : x ∈ V) => hg x hx.1) hi
    rw [ha,show θ (pushChain g c) = φ (pushChain f (pushChain g c)) from rfl,
      push_fixed hfix (show ChainIn X (pushChain g c) from fun s h t => hyx (hb s h t))]
    exact hy _ hb (push_cycle g hz)
  obtain ⟨ψ,hzero,hψ⟩ := normalize θ hy'
  obtain ⟨δ,hδ,ht⟩ := hcy.exists_thickening_subset_open hv hyV
  let r := min ε (δ/2)
  have h1 : Metric.thickening r X ⊆ U := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp hx
    exact hu (Metric.mem_thickening_iff.mpr ⟨y,hy,hxy.trans_le (min_le_left _ _)⟩)
  have h2 : Metric.thickening (2*r) Y ⊆ V := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp hx
    exact ht (Metric.mem_thickening_iff.mpr ⟨y,hy,hxy.trans_le
      (by unfold r; linarith [min_le_right ε (δ/2)])⟩)
  refine ⟨r,lt_min hε (half_pos hδ),ψ,?_,?_,?_⟩
  · intro b hb
    rw [hψ _ (bd_cycle b)]
    exact hc' _ fun s h t => h1 (hb s h t)
  · exact fun a ha => hzero a fun s h t => h2 (ha s h t)
  · intro c hi hz
    rw [hψ _ hz]
    change φ (pushChain f c) = _
    rw [push_fixed hfix hi]

end HodgePair.Rel
end

/- An Alexander–Spanier cochain at one radius for each relative cocycle. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open HodgeRelDeRham.Aux (on_eq projective_compact)
open Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
variable {X Y : Set E} {r : ℝ} {ψ : Chain q E →ₗ[ℚ] ℚ}

def readTuple (ψ : Chain q E →ₗ[ℚ] ℚ) (r : ℝ) (Y : Set E) :
    TupleChain q E →ₗ[ℚ] ℚ := by
  classical
  exact Finsupp.linearCombination ℚ fun z =>
    if z 0 ∈ Metric.thickening r Y then 0 else ψ (Finsupp.single (blend z) 1)

omit [NormedSpace ℝ E] in
def vertexMap (q : ℕ) (E : Type) [TopologicalSpace E] :
    Chain q E →ₗ[ℚ] TupleChain q E :=
  Finsupp.linearCombination ℚ (fun s =>
    Finsupp.single (fun i : Fin (q+1) => s (_root_.stdSimplex.vertex i)) 1)

def faceMap (q : ℕ) (E : Type) : TupleChain (q+1) E →ₗ[ℚ] TupleChain q E :=
  Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (q+2),
    ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) 1)

lemma readTuple_near (ψ : Chain q E →ₗ[ℚ] ℚ) (z : Fin (q+1) → E)
    (h : ∃ y ∈ Y, dist (z 0) y < r) : readTuple ψ r Y (Finsupp.single z 1) = 0 := by
  classical
  rw [readTuple,Finsupp.linearCombination_single,one_smul,if_pos (Metric.mem_thickening_iff.mpr h)]

lemma readTuple_fine (hp : ∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0)
    (z : Fin (q+1) → E) (hz : ∀ i j, dist (z i) (z j) < r) :
    readTuple ψ r Y (Finsupp.single z 1) = ψ (Finsupp.single (blend z) 1) := by
  classical
  rw [readTuple,Finsupp.linearCombination_single,one_smul]
  split
  · rename_i h
    symm
    apply hp
    apply chainIn_single
    intro x
    obtain ⟨y,hy,hd⟩ := Metric.mem_thickening_iff.mp h
    have hb : blend z x ∈ Metric.ball (z 0) r :=
      blend_mem (convex_ball _ _) (fun i => hz i 0) x
    apply Metric.mem_thickening_iff.mpr
    refine ⟨y,hy,?_⟩
    rw [two_mul]
    exact (dist_triangle _ (z 0) _).trans_lt (add_lt_add (Metric.mem_ball.mp hb) hd)
  · rfl

lemma readTuple_closed
    (hb : ∀ b, ChainIn (Metric.thickening r X) b → ψ (boundary q b) = 0)
    (hp : ∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0)
    (b : Fin (q+2) → E) (hi : ∀ i, b i ∈ X) (hf : ∀ i j, dist (b i) (b j) < r) :
    readTuple ψ r Y (faceMap q E (Finsupp.single b 1)) = 0 := by
  have he : ChainIn (Metric.thickening r X) (Finsupp.single (blend b) 1) := by
    apply chainIn_single
    intro x
    exact Metric.mem_thickening_iff.mpr ⟨b 0,hi 0,
      blend_mem (convex_ball (b 0) r) (fun i => hf i 0) x⟩
  apply Eq.trans _ (hb _ he)
  rw [faceMap,Finsupp.linearCombination_single,one_smul,map_sum,boundary_single,
    one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,readTuple_fine hp (b ∘ i.succAbove) (fun x y => hf _ _),blend_face,
    ← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma readTuple_cycle
    (hb : ∀ b, ChainIn (Metric.thickening r X) b → ψ (boundary q b) = 0)
    (hp : ∀ a, ChainIn (Metric.thickening (2*r) Y) a → ψ a = 0)
    (c : Chain q E) (hi : ChainIn X c) (hz : IsCycle c)
    (hf : ∀ s, c s ≠ 0 → ∀ x y, dist (s x) (s y) < r) :
    ψ c = readTuple ψ r Y (vertexMap q E c) := by
  have e := hb _ (track_inside (Set.Subset.refl _) hi hf)
  rw [boundary_track id hz,map_sub,sub_eq_zero] at e
  rw [e]
  apply on_eq (ψ.comp (lin id q)) ((readTuple ψ r Y).comp (vertexMap q E)) c
  intro s hs
  rw [LinearMap.comp_apply,lin_single,LinearMap.comp_apply,vertexMap,
    Finsupp.linearCombination_single,one_smul,readTuple_fine hp _ (fun i j => hf s hs _ _)]
  have h : straight id s = blend (fun i => s (_root_.stdSimplex.vertex i)) := by
    rw [straight,Function.id_comp]
    exact congrArg blend (funext fun i => congrArg s (vertex_std i))
  rw [h]

abbrev ProjectiveRetractions : Prop :=
  ∀ n : ℕ, ∀ X : Set (HSpace n), ProjAlg n X → HasRetraction X

theorem comparison (h : ProjectiveRetractions) :
    HodgeRelDeRham.Aux.RelCompProp := by
  intro n j X Y hX hYX hY φ hc hy V D
  obtain ⟨r,hr,ψ,hb,hp,he⟩ :=
    thicken (h _ _ hX) (h _ _ hY) hYX (projective_compact hX) (projective_compact hY) φ hc hy
  exact ⟨r,hr,readTuple ψ r Y,readTuple_closed hb hp,
    fun z _ hz => readTuple_near ψ z hz,
    fun c hi hz hf => (he c hi hz).symm.trans (readTuple_cycle hb hp c hi hz hf)⟩

end HodgePair.Rel
end

/-
# Sign cells of real univariate polynomials

We use bounded one-variable projection. In a derivative-closed family
every sign cell is convex. At a regular point (no zeros except zero
polynomials), even the open segment between two compatible weak
signs has the original signs.
-/
namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

def Same (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)
def Weak (a b : ℝ) : Prop := (0 < a → 0 ≤ b) ∧ (a < 0 → b ≤ 0)

variable {a b c d : ℝ}

lemma Same.refl (a : ℝ) : Same a a := ⟨Iff.rfl,Iff.rfl⟩
lemma Same.symm (h : Same a b) : Same b a := ⟨h.1.symm,h.2.symm⟩
lemma Same.trans (h : Same a b) (g : Same b c) : Same a c :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

lemma Same.eq_zero (h : Same a b) : a = 0 ↔ b = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,
    h.1,h.2]

lemma Same.ne_zero (h : Same a b) : a ≠ 0 ↔ b ≠ 0 := h.eq_zero.not

lemma Same.weak (h : Same a b) : Weak a b := ⟨fun ha => (h.1.mp ha).le,fun ha => (h.2.mp ha).le⟩
lemma Weak.refl (a : ℝ) : Weak a a := (Same.refl a).weak
lemma Weak.change (h : Weak a b) (ha : Same a c) (hb : Same b d) : Weak c d :=
  ⟨fun h₁ => le_of_not_gt (fun hd => (h.1 (ha.1.mpr h₁)).not_gt (hb.2.mpr hd)),
   fun h₁ => le_of_not_gt (fun hd => (h.2 (ha.2.mpr h₁)).not_gt (hb.1.mpr hd))⟩

lemma same_pos (ha : 0 < a) (hb : 0 < b) : Same a b :=
  ⟨iff_of_true ha hb,iff_of_false ha.not_gt hb.not_gt⟩
lemma same_neg (ha : a < 0) (hb : b < 0) : Same a b :=
  ⟨iff_of_false ha.not_gt hb.not_gt,iff_of_true ha hb⟩

lemma same_mul_pos (ha : 0 < a) (hb : 0 < b) : Same (a*c) (b*d) ↔ Same c d := by
  simp only [Same,mul_pos_iff_of_pos_left ha,mul_pos_iff_of_pos_left hb,
    mul_neg_iff,ha,hb,ha.not_gt,hb.not_gt,true_and,false_and,or_false]

lemma same_strict (ha : a ≠ 0) (hb : Weak a b) (hd : Weak a d)
    (hbc : b < c) (hcd : c < d) : Same a c := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · exact same_neg hn (hcd.trans_le (hd.2 hn))
  · exact same_pos hp ((hb.1 hp).trans_lt hbc)

variable {I : Type} {Q : I → ℝ[X]} {t : ℝ}

def Stable (Q : I → ℝ[X]) : Prop :=
  ∀ i, (Q i).derivative ≠ 0 → ∃ j, Q j = (Q i).derivative

def Regular (Q : I → ℝ[X]) (t : ℝ) : Prop :=
  ∀ i, (Q i).eval t = 0 → Q i = 0

def Cell (Q : I → ℝ[X]) (t : ℝ) : Set ℝ :=
  {x | ∀ i, Weak ((Q i).eval t) ((Q i).eval x)}

lemma cell_self (Q : I → ℝ[X]) (t : ℝ) : t ∈ Cell Q t := fun _ => Weak.refl _

lemma cell_closed (Q : I → ℝ[X]) (t : ℝ) : IsClosed (Cell Q t) := by
  simp only [Cell,Weak,ofPred_forall,ofPred_and]
  exact isClosed_iInter fun i => IsClosed.inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (Q i).continuous)
    (isClosed_iInter fun _ => isClosed_le (Q i).continuous continuous_const)

lemma cell_nhds [Finite I] {u : ℝ} (hu : u ∈ Cell Q t) (hr : Regular Q u) :
    Cell Q t ∈ 𝓝 u := by
  change ∀ᶠ x in 𝓝 u, ∀ i, Weak ((Q i).eval t) ((Q i).eval x)
  rw [Filter.eventually_all]
  intro i
  rcases lt_trichotomy ((Q i).eval u) 0 with hn|hz|hp
  · filter_upwards [((Q i).continuous.tendsto u).eventually (gt_mem_nhds hn)] with y hy
    exact (hu i).change (Same.refl _) (same_neg hn hy)
  · rw [hr i hz]
    exact Eventually.of_forall (fun y => by simp [Weak])
  · filter_upwards [((Q i).continuous.tendsto u).eventually (lt_mem_nhds hp)] with y hy
    exact (hu i).change (Same.refl _) (same_pos hp hy)

lemma sign_between (hd : Stable Q) (hr : Regular Q t) (ha : a ∈ Cell Q t)
    (hb : b ∈ Cell Q t) (i : I) (x : ℝ) (hx : x ∈ Ioo a b) :
    Same ((Q i).eval t) ((Q i).eval x) := by
  generalize he : (Q i).natDegree = n
  induction n using Nat.strong_induction_on generalizing i x with
  | h n ih =>
    by_cases hz : (Q i).derivative = 0
    · rw [eq_C_of_derivative_eq_zero hz,eval_C,eval_C]
      exact Same.refl _
    obtain ⟨j,hj⟩ := hd i hz
    have hdeg : (Q j).natDegree < n := by
      rw [hj,← he]
      exact natDegree_derivative_lt (derivative_ne_zero.mp hz)
    have hn : (Q i).eval t ≠ 0 := fun h => hz (by rw [hr i h,map_zero])
    have hn' : (Q j).eval t ≠ 0 := fun h => hz (hj.symm.trans (hr j h))
    have he' (z : ℝ) (hz' : z ∈ interior (Icc a b)) :
        Same ((Q j).eval t) (deriv (fun y => (Q i).eval y) z) := by
      rw [Polynomial.deriv,← hj]
      exact ih (Q j).natDegree hdeg j z (by rwa [interior_Icc] at hz') rfl
    have hab := hx.1.trans hx.2
    have ha' := left_mem_Icc.mpr hab.le
    have hb' := right_mem_Icc.mpr hab.le
    have hx' := Ioo_subset_Icc_self hx
    rcases lt_or_gt_of_ne hn' with hneg|hpos
    · have hm := strictAntiOn_of_deriv_neg (convex_Icc a b) (Q i).continuous.continuousOn
        (fun y hy => (he' y hy).2.mp hneg)
      exact same_strict hn (hb i) (ha i) (hm hx' hb' hx.2) (hm ha' hx' hx.1)
    · have hm := strictMonoOn_of_deriv_pos (convex_Icc a b) (Q i).continuous.continuousOn
        (fun y hy => (he' y hy).1.mp hpos)
      exact same_strict hn (ha i) (hb i) (hm ha' hx' hx.1) (hm hx' hb' hx.2)

end HodgePair.RealAlg

/-
# Saving the signs of a polynomial from boundary data

If one additional polynomial has a nonzero derivative in the lower
family, its extrema on a closed cell are attained at interval endpoints
or roots of active lower polynomials. Those are exactly the values that
can be transferred by evaluation and remainders.
-/
namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

abbrev Box := Icc (-1:ℝ) 1
variable {I : Type} {Q R : I → ℝ[X]} {p q : ℝ[X]} {t u a b v : ℝ}

def Fits (Q R : I → ℝ[X]) (t u : ℝ) : Prop :=
  ∀ i, Same ((Q i).eval t) ((R i).eval u)

def Edge (Q : I → ℝ[X]) (t : ℝ) : Prop :=
  t = -1 ∨ t = 1 ∨ ¬ Regular Q t

lemma edge_ext [Finite I] (hd : ∃ i, Q i = p.derivative ∧ Q i ≠ 0)
    (ha : a ∈ Box ∩ Cell Q t)
    (he : IsExtrOn (fun x => p.eval x) (Box ∩ Cell Q t) a) : Edge Q a := by
  by_contra h
  obtain ⟨hl,hr,hreg⟩ : a ≠ -1 ∧ a ≠ 1 ∧ Regular Q a := by
    simpa [Edge,not_or] using h
  have hn : Box ∩ Cell Q t ∈ 𝓝 a := inter_mem
    (Icc_mem_nhds (lt_of_le_of_ne ha.1.1 (Ne.symm hl)) (lt_of_le_of_ne ha.1.2 hr))
    (cell_nhds ha.2 hreg)
  have hz := (he.isLocalExtr hn).deriv_eq_zero
  rw [Polynomial.deriv] at hz
  obtain ⟨i,hi,hi'⟩ := hd
  exact hi' (hreg i (by rw [hi,hz]))

lemma fit_between (hd : Stable R) (hr : Regular R u)
    (h : Fits Q R t u) (ha : a ∈ Box ∩ Cell R u) (hb : b ∈ Box ∩ Cell R u)
    (h₁ : q.eval a < v) (h₂ : v < q.eval b) :
    ∃ w ∈ Box, Fits Q R t w ∧ q.eval w = v := by
  rcases le_total a b with hab|hab
  · obtain ⟨w,hw,he⟩ := intermediate_value_Ioo hab q.continuous.continuousOn
      (show v ∈ Ioo (q.eval a) (q.eval b) from ⟨h₁,h₂⟩)
    exact ⟨w,⟨ha.1.1.trans hw.1.le,hw.2.le.trans hb.1.2⟩,
      fun i => (h i).trans (sign_between hd hr ha.2 hb.2 i w hw),he⟩
  · obtain ⟨w,hw,he⟩ := intermediate_value_Ioo' hab q.continuous.continuousOn
      (show v ∈ Ioo (q.eval a) (q.eval b) from ⟨h₁,h₂⟩)
    exact ⟨w,⟨hb.1.1.trans hw.1.le,hw.2.le.trans ha.1.2⟩,
      fun i => (h i).trans (sign_between hd hr hb.2 ha.2 i w hw),he⟩

theorem add_sign [Finite I] (hd : Stable R) (hp : ∃ i, Q i = p.derivative ∧ Q i ≠ 0)
    (hb : ∀ x ∈ Box, Edge Q x →
      ∃ y ∈ Box, Fits Q R x y ∧ Same (p.eval x) (q.eval y))
    (ht : t ∈ Box) (hu : u ∈ Box) (hr : Regular R u) (h : Fits Q R t u) :
    ∃ w ∈ Box, Fits Q R t w ∧ Same (p.eval t) (q.eval w) := by
  by_cases he : Edge Q t
  · exact hb _ ht he
  let K := Box ∩ Cell Q t
  have hk : IsCompact K := isCompact_Icc.inter_right (cell_closed Q t)
  have hm : t ∈ K := ⟨ht,cell_self _ _⟩
  have hn : u ∈ Box ∩ Cell R u := ⟨hu,cell_self _ _⟩
  have hx : ¬ IsExtrOn (fun x => p.eval x) K t := fun ht' => he (edge_ext hp hm ht')
  have send (x : ℝ) (hx : x ∈ K) (he : Edge Q x) :
      ∃ y ∈ Box ∩ Cell R u, Same (p.eval x) (q.eval y) := by
    obtain ⟨y,hy,hf,hv⟩ := hb _ hx.1 he
    exact ⟨y,⟨hy,fun i => (hx.2 i).change (h i) (hf i)⟩,hv⟩
  obtain ⟨x,hx',hmn⟩ := hk.exists_isMinOn ⟨t,hm⟩ p.continuous.continuousOn
  obtain ⟨y,hy',hmx⟩ := hk.exists_isMaxOn ⟨t,hm⟩ p.continuous.continuousOn
  have hmin : p.eval x < p.eval t := lt_of_not_ge
    (fun hg => hx (Or.inl (fun _ hz => hg.trans (hmn hz))))
  have hmax : p.eval t < p.eval y := lt_of_not_ge
    (fun hg => hx (Or.inr (fun _ hz => (hmx hz).trans hg)))
  obtain ⟨a,ha,sa⟩ := send x hx' (edge_ext hp hx' (Or.inl hmn))
  obtain ⟨b,hb,sb⟩ := send y hy' (edge_ext hp hy' (Or.inr hmx))
  rcases lt_trichotomy (p.eval t) 0 with hneg|hz|hpos
  · by_cases hh : q.eval u < 0
    · exact ⟨u,hu,h,same_neg hneg hh⟩
    have hq := sa.2.mp (hmin.trans hneg)
    obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h ha hn
      (show q.eval a < q.eval a / 2 from by linarith) (by linarith)
    exact ⟨w,hw,hf,same_neg hneg (by linarith)⟩
  · obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h ha hb (sa.2.mp (hmin.trans_eq hz))
      (sb.1.mp (hz.symm.trans_lt hmax))
    exact ⟨w,hw,hf,by rw [hz,hw']; exact Same.refl _⟩
  · by_cases hh : 0 < q.eval u
    · exact ⟨u,hu,h,same_pos hpos hh⟩
    have hq := sb.1.mp (hpos.trans hmax)
    obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h hn hb
      (show q.eval u < q.eval b / 2 from by linarith) (by linarith)
    exact ⟨w,hw,hf,same_pos hpos (by linarith)⟩

end HodgePair.RealAlg

/- Polynomial pseudo-remainders control a sign at a root, without
division in the ring of parameters. Each reduction multiplies the
value by a square of a nonzero leading coefficient. -/
namespace HodgePair.RealAlg
open Polynomial

variable {A : Type} [CommRing A]

def Agree (C₀ : Finset A) (f g : A →+* ℝ) : Prop := ∀ c ∈ C₀, Same (f c) (g c)

def Signs (S : Finset A[X]) (f g : A →+* ℝ) (t u : ℝ) : Prop :=
  ∀ p ∈ S, Same ((p.map f).eval t) ((p.map g).eval u)

variable {C₀ D : Finset A} {S T : Finset A[X]} {f g : A →+* ℝ} {t u : ℝ}

lemma Agree.mono (h : Agree D f g) (hle : C₀ ⊆ D) : Agree C₀ f g :=
  fun c hc => h c (hle hc)
lemma Signs.mono (h : Signs T f g t u) (hle : S ⊆ T) : Signs S f g t u :=
  fun p hp => h p (hle hp)

lemma map_drop (p : A[X]) (h : f p.leadingCoeff = 0) : p.map f = p.eraseLead.map f := by
  have e := congrArg (Polynomial.map f) p.eraseLead_add_C_mul_X_pow
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,h,C_0,zero_mul,add_zero] at e
  exact e.symm

lemma map_active (p : A[X]) (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := by
  intro he
  apply h
  rw [leadingCoeff,← coeff_map,he,coeff_zero]

lemma eval_drop (p : A[X]) (f : A →+* ℝ) (x : ℝ) :
    (p.eraseLead.map f).eval x = (p.map f).eval x - f p.leadingCoeff * x ^ p.natDegree := by
  have e := congrArg (fun a : A[X] => (a.map f).eval x) p.eraseLead_add_C_mul_X_pow
  apply eq_sub_of_add_eq
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,eval_add,eval_mul,eval_C,eval_pow,eval_X] using e

lemma remainder (q : A[X]) (hq : 0 < q.natDegree) (p : A[X]) :
    ∃ r : A[X], r.natDegree < q.natDegree ∧ ∀ f : A →+* ℝ, f q.leadingCoeff ≠ 0 →
      ∀ x, (q.map f).eval x = 0 → Same ((p.map f).eval x) ((r.map f).eval x) := by
  generalize he : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hl : p.natDegree < q.natDegree
    · exact ⟨p,hl,fun _ _ _ _ => Same.refl _⟩
    let j := p.natDegree - q.natDegree
    let r := C q.leadingCoeff *
      (C q.leadingCoeff * p.eraseLead - C p.leadingCoeff * (q.eraseLead * X^j))
    have hdeg : r.natDegree < n := by
      apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      rw [max_lt_iff]
      constructor
      · exact (natDegree_C_mul_le _ _).trans_lt
          (p.eraseLead_natDegree_le.trans_lt (by omega))
      · apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
        apply lt_of_le_of_lt natDegree_mul_le
        apply lt_of_le_of_lt (Nat.add_le_add q.eraseLead_natDegree_le (natDegree_X_pow_le _))
        unfold j
        omega
    obtain ⟨s,hs,eh⟩ := ih r.natDegree hdeg r rfl
    refine ⟨s,hs,?_⟩
    intro f hf x hx
    refine Same.trans ?_ (eh f hf x hx)
    have e : (r.map f).eval x = f q.leadingCoeff ^ 2 * (p.map f).eval x := by
      simp only [r,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_X,eval_mul,eval_sub,eval_C,eval_pow,eval_X,eval_drop,hx]
      have hj : x^p.natDegree = x^q.natDegree * x^j := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_not_gt hl)]
      rw [hj]
      ring
    rw [e]
    simpa only [one_mul] using (same_mul_pos (c := (p.map f).eval x)
      (d := (p.map f).eval x) zero_lt_one (sq_pos_of_ne_zero hf)).mpr (Same.refl _)

/-- A finite control set covers every possible loss of degree on
specializing q. All auxiliary polynomials have strictly smaller degree. -/
theorem root_data (p q : A[X]) :
    ∃ (D : Finset A) (T : Finset A[X]),
      (∀ r ∈ T, r.natDegree < q.natDegree) ∧
      ∀ f g : A →+* ℝ, Agree D f g →
        (q.map f = 0 ↔ q.map g = 0) ∧
        ∀ t u, q.map f ≠ 0 → (q.map f).eval t = 0 → (q.map g).eval u = 0 →
          Signs T f g t u → Same ((p.map f).eval t) ((p.map g).eval u) := by
  classical
  generalize he : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases h0 : q.natDegree = 0
    · refine ⟨{q.coeff 0},∅,by simp,?_⟩
      intro f g hf
      have hv := (hf _ (Finset.mem_singleton_self _)).eq_zero
      rw [eq_C_of_natDegree_eq_zero h0,Polynomial.map_C,Polynomial.map_C]
      constructor
      · simpa only [C_eq_zero] using hv
      · intro t u hn hh
        exact (hn (by simpa only [C_eq_zero,eval_C] using hh)).elim
    have hd : q.eraseLead.natDegree < n := q.eraseLead_natDegree_le.trans_lt (by omega)
    obtain ⟨D,T,hT,hw⟩ := ih q.eraseLead.natDegree hd q.eraseLead rfl
    obtain ⟨r,hr,her⟩ := remainder q (Nat.pos_of_ne_zero h0) p
    refine ⟨insert q.leadingCoeff D,insert r T,?_,?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | h
      · exact hr.trans_eq he
      exact (hT s h).trans hd
    intro f g h
    have hl := (h _ (Finset.mem_insert_self _ _)).eq_zero
    by_cases hq : f q.leadingCoeff = 0
    · rw [map_drop q hq,map_drop q (hl.mp hq)]
      obtain ⟨ha,hb⟩ := hw f g (h.mono (Finset.subset_insert _ _))
      exact ⟨ha,fun t u hn h₁ h₂ hs => hb t u hn h₁ h₂ (hs.mono (Finset.subset_insert _ _))⟩
    have hq' := hl.not.mp hq
    refine ⟨iff_of_false (map_active q hq) (map_active q hq'),?_⟩
    intro t u _ h₁ h₂ hs
    exact (her f hq t h₁).trans ((hs r (Finset.mem_insert_self _ _)).trans (her g hq' u h₂).symm)

end HodgePair.RealAlg

/- Finite controls for closed interval endpoints and specialized roots. -/
namespace HodgePair.RealAlg
open Polynomial

variable {A : Type} [CommRing A] {p : A[X]} {S T : Finset A[X]} {d : ℕ}

/-- Close a finite family under differentiation. Only polynomials of
strictly lower degree than the bound can be added. -/
lemma derivatives (S : Finset A[X]) (hS : ∀ q ∈ S, q.natDegree ≤ d+1) :
    ∃ D : Finset A[X], S ⊆ D ∧ (∀ q ∈ D, q ∈ S ∨ q.natDegree ≤ d) ∧
      ∀ f : A →+* ℝ, Stable (fun i : ↥D => i.1.map f) := by
  classical
  let D := S.biUnion fun q => (Finset.range (d+2)).image fun j => derivative^[j] q
  have hm {q : A[X]} {j : ℕ} (hq : q ∈ S) (hj : j < d+2) : derivative^[j] q ∈ D :=
    Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩⟩
  have de (q : A[X]) (j : ℕ) : (derivative^[j] q).natDegree ≤ q.natDegree - j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (natDegree_derivative_le _).trans (by omega)
  refine ⟨D,fun q hq => hm (j:=0) hq (by omega),?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    by_cases he : j = 0
    · subst j; exact Or.inl hq
    exact Or.inr ((de _ _).trans (by have := hS q hq; omega))
  · intro f i h
    obtain ⟨r,hr⟩ := i
    obtain ⟨q,hq,hq'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq'
    simp only [derivative_map,← Function.iterate_succ_apply'] at h
    have hlt : j+1 < d+2 := by
      by_contra hl
      have hz : q.natDegree < j+1 := by have := hS q hq; omega
      exact h (by rw [iterate_derivative_eq_zero hz,Polynomial.map_zero])
    exact ⟨⟨_,hm hq hlt⟩,by simp only [Function.iterate_succ_apply',derivative_map]⟩

lemma endpoints (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      Signs S f g (-1) (-1) ∧ Signs S f g 1 1 := by
  classical
  refine ⟨S.image (fun q => q.eval (-1)) ∪ S.image (fun q => q.eval 1),?_⟩
  intro f g h
  constructor
  · intro q hq
    have h' := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
      (fun a : A[X] => a.eval (-1)) hq))
    simpa only [map_neg,map_one] using (show Same
      ((q.map f).eval (f (-1))) ((q.map g).eval (g (-1))) by rw [eval_map_apply,eval_map_apply]; exact h')
  · intro q hq
    have h' := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun a : A[X] => a.eval 1) hq))
    simpa only [map_one] using (show Same
      ((q.map f).eval (f 1)) ((q.map g).eval (g 1)) by rw [eval_map_apply,eval_map_apply]; exact h')

lemma roots (p : A[X]) (S : Finset A[X]) (hS : ∀ q ∈ S, q.natDegree ≤ d+1) :
    ∃ (C₀ : Finset A) (T : Finset A[X]), S ⊆ T ∧
      (∀ r ∈ T, r ∈ S ∨ r.natDegree ≤ d) ∧
      ∀ f g : A →+* ℝ, Agree C₀ f g → ∀ t u, Signs T f g t u →
        (Regular (fun i : ↥S => i.1.map f) t → Regular (fun i : ↥S => i.1.map g) u) ∧
        (¬ Regular (fun i : ↥S => i.1.map f) t →
          Same ((p.map f).eval t) ((p.map g).eval u)) := by
  classical
  choose C₀ T ht he using fun q => root_data p q
  refine ⟨S.biUnion C₀,S ∪ S.biUnion T,Finset.subset_union_left,?_,?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · exact Or.inl h
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp h
    exact Or.inr (Nat.lt_succ_iff.mp ((ht q r h).trans_le (hS _ hq)))
  intro f g h t u hs
  have hc (q : A[X]) (hq : q ∈ S) : Agree (C₀ q) f g :=
    h.mono fun c hm => Finset.mem_biUnion.mpr ⟨q,hq,hm⟩
  have hm (q : A[X]) (hq : q ∈ S) : Signs (T q) f g t u :=
    hs.mono fun r hr => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hr⟩)
  have hq (i : ↥S) := (hs _ (Finset.mem_union_left _ i.property)).eq_zero
  constructor
  · intro hr i hi
    exact (he i.1 f g (hc _ i.property)).1.mp (hr i ((hq i).mpr hi))
  · intro hr
    unfold Regular at hr
    push Not at hr
    obtain ⟨i,hi,hn⟩ := hr
    exact (he _ f g (hc _ i.property)).2 t u hn hi ((hq i).mp hi) (hm _ i.property)

end HodgePair.RealAlg

/-
# One real variable of quantifier elimination

A finite family of signs in a bounded variable projects to a test using
only finitely many signs in the coefficient ring. The proof eliminates a
polynomial of maximal degree by examining the extrema on sign cells of
its derivative and the other polynomials. Pseudo-remainders recover the
signs at the endpoints, even after specialization drops the degree.
-/
namespace HodgePair.RealAlg
open Polynomial
open scoped Classical

variable {A : Type} [CommRing A]

def Controlled (S : Finset A[X]) : Prop :=
  ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
    ∀ t ∈ Box, ∃ u ∈ Box, Signs S f g t u

variable {p : A[X]} {S : Finset A[X]} {d : ℕ}

lemma eval_endpoints (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      ∀ v : ℝ, (v = -1 ∨ v = 1) → Signs S f g v v := by
  obtain ⟨D,hD⟩ := endpoints S
  refine ⟨D,?_⟩
  rintro f g h v (rfl|rfl)
  · exact (hD f g h).1
  · exact (hD f g h).2

lemma include_top (hp : p.natDegree = d+1) (hs : ∀ q ∈ S, q.natDegree ≤ d+1)
    (prev : ∀ T : Finset A[X], (∀ q ∈ T, q ∈ S ∨ q.natDegree ≤ d) → Controlled T) :
    Controlled (insert p S) := by
  classical
  have hpd : p.derivative.natDegree ≤ d :=
    (natDegree_derivative_le p).trans (by omega)
  obtain ⟨D,hD,hde,hst⟩ := derivatives (d:=d) (insert p.derivative S) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact hpd.trans (Nat.le_succ _)
    exact hs q h)
  have hNew : ∀ q ∈ D, q ∈ S ∨ q.natDegree ≤ d := by
    intro q hq
    rcases hde _ hq with h|h
    · rcases Finset.mem_insert.mp h with rfl|h
      · exact Or.inr hpd
      exact Or.inl h
    exact Or.inr h
  obtain ⟨Cr,T,hT,ht,hr⟩ := roots (d:=d) p D (by
    intro q hq
    exact (hNew q hq).elim (hs q) (fun h => h.trans (Nat.le_succ _)))
  obtain ⟨Ct,hCt⟩ := prev T fun q hq => (ht q hq).elim (hNew q) Or.inr
  obtain ⟨Cl,hCl⟩ := prev (insert p.eraseLead S) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact Or.inr (p.eraseLead_natDegree_le.trans (by omega))
    exact Or.inl h)
  obtain ⟨Ce,hCe⟩ := eval_endpoints (insert p D)
  refine ⟨insert p.leadingCoeff ((Cr ∪ Ct) ∪ (Cl ∪ Ce)),?_⟩
  intro f g h t hbox
  have h0 := (h _ (Finset.mem_insert_self _ _)).eq_zero
  have h' := h.mono (Finset.subset_insert _ _)
  have hL := h'.mono Finset.subset_union_left
  have hR := h'.mono Finset.subset_union_right
  by_cases hf : f p.leadingCoeff = 0
  · obtain ⟨u,hu,hS⟩ := hCl f g (hR.mono Finset.subset_union_left) t hbox
    refine ⟨u,hu,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hh
    · rw [map_drop q hf,map_drop q (h0.mp hf)]
      exact hS _ (Finset.mem_insert_self _ _)
    exact hS q (Finset.mem_insert_of_mem hh)
  let Q := fun i : ↥D => i.1.map f
  let R := fun i : ↥D => i.1.map g
  have hi : ∃ i, Q i = (p.map f).derivative ∧ Q i ≠ 0 := by
    let i : ↥D := ⟨p.derivative,hD (Finset.mem_insert_self _ _)⟩
    have he : Q i = (p.map f).derivative := (derivative_map p f).symm
    exact ⟨i,he,he.symm ▸ (derivative_ne_zero.mpr
      (by rw [natDegree_map_of_leadingCoeff_ne_zero f hf,hp]; omega))⟩
  have hC := hCt f g (hL.mono Finset.subset_union_right)
  have hroot := hr f g (hL.mono Finset.subset_union_left)
  have hfit {x y} (hs : Signs T f g x y) : Fits Q R x y :=
    fun i => hs _ (hT i.property)
  have hb : ∀ x ∈ Box, Edge Q x → ∃ y ∈ Box,
      Fits Q R x y ∧ Same ((p.map f).eval x) ((p.map g).eval y) := by
    intro x hx he
    rcases or_assoc.symm.mp he with hv | hn
    · have hem := hCe f g (hR.mono Finset.subset_union_right) x hv
      exact ⟨x,hx,fun i => hem _ (Finset.mem_insert_of_mem i.property),
        hem _ (Finset.mem_insert_self _ _)⟩
    obtain ⟨y,hy,hm⟩ := hC x hx
    exact ⟨y,hy,hfit hm,(hroot x y hm).2 hn⟩
  have ex : ∃ u ∈ Box, Fits Q R t u ∧ Same ((p.map f).eval t) ((p.map g).eval u) := by
    by_cases he : Regular Q t
    · obtain ⟨u,hu,hm⟩ := hC t hbox
      exact add_sign (hst g) hi hb hbox hu ((hroot t u hm).1 he) (hfit hm)
    exact hb t hbox (Or.inr (Or.inr he))
  obtain ⟨u,hu,hm,hp'⟩ := ex
  refine ⟨u,hu,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|hh
  · exact hp'
  exact hm ⟨q,hD (Finset.mem_insert_of_mem hh)⟩

lemma projected_degree (d : ℕ) (S : Finset A[X]) (hs : ∀ p ∈ S, p.natDegree ≤ d) :
    Controlled S := by
  classical
  induction d generalizing S with
  | zero =>
    refine ⟨S.image fun p => p.coeff 0,fun f g h t ht => ⟨t,ht,?_⟩⟩
    intro p hp
    have he := h _ (Finset.mem_image_of_mem (fun p : A[X] => p.coeff 0) hp)
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hs p hp)),
      Polynomial.map_C,Polynomial.map_C,eval_C,eval_C]
    exact he
  | succ d ih =>
    suffices block : ∀ H : Finset A[X], ∀ T : Finset A[X],
        (∀ q ∈ T, q.natDegree ≤ d ∨ (q ∈ H ∧ q.natDegree = d+1)) → Controlled T by
      apply block S S
      exact fun p hp => or_iff_not_imp_left.mpr fun hn => ⟨hp,by have := hs p hp; omega⟩
    intro H
    induction H using Finset.induction_on with
    | empty =>
      intro T h
      exact ih T (fun p hp => (h p hp).resolve_right (by simp))
    | @insert p H _ hprev =>
      intro T h
      by_cases hb : p ∈ T ∧ p.natDegree = d+1
      · rw [← Finset.insert_erase hb.1]
        apply include_top hb.2
        · intro q hq
          rcases h q (Finset.mem_of_mem_erase hq) with hd|⟨_,hd⟩
          · omega
          exact hd.le
        intro U hu
        apply hprev
        intro q hq
        rcases hu q hq with hm|hd
        · obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hm
          simpa only [Finset.mem_insert,hne,false_or] using h q ht
        exact Or.inl hd
      apply hprev
      intro q hq
      rcases h q hq with hd|⟨hm,hd⟩
      · exact Or.inl hd
      rcases Finset.mem_insert.mp hm with rfl|hh
      · exact (hb ⟨hq,hd⟩).elim
      exact Or.inr ⟨hh,hd⟩

theorem projection (S : Finset A[X]) : Controlled S :=
  projected_degree (S.sup Polynomial.natDegree) S (fun _ hq => Finset.le_sup hq)

end HodgePair.RealAlg

/- Pass from a bounded coordinate to an arbitrary real coordinate. -/
namespace HodgePair.RealAlg
open Polynomial Set

private lemma parametrize (t : ℝ) :
    ∃ x ∈ Box, 0 < 1-x^2 ∧ x/(1-x^2) = t := by
  let f := fun x : ℝ => x - t*(1-x^2)
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : f (-1) < 0 := by norm_num [f]
  have h2 : 0 < f 1 := by norm_num [f]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 1)
    hf.continuousOn (show 0 ∈ Ioo (f (-1)) (f 1) from ⟨h1,h2⟩)
  have hd : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  exact ⟨x,Ioo_subset_Icc_self hx,hd,(div_eq_iff hd.ne').mpr (sub_eq_zero.mp hz)⟩

variable {A : Type} [CommRing A]

lemma homogenize (p : A[X]) :
    ∃ (n : ℕ) (q : A[X]), ∀ f : A →+* ℝ, ∀ x : ℝ, 0 < 1-x^2 →
      (q.map f).eval x = (1-x^2)^n * (p.map f).eval (x/(1-x^2)) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,C a,fun _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m,u,hu⟩ := hp
    obtain ⟨n,v,hv⟩ := hq
    refine ⟨m+n,(1-X^2)^n * u + (1-X^2)^m * v,?_⟩
    intro f x hx
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_one,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_one,
      hu _ _ hx,hv _ _ hx,pow_add]
    ring
  | monomial k c h =>
    obtain ⟨n,u,hu⟩ := h
    refine ⟨n+1,u*X,?_⟩
    intro f x hx
    have e (p : A[X]) (y : ℝ) : ((p*X).map f).eval y = (p.map f).eval y * y := by
      rw [Polynomial.map_mul,eval_mul,Polynomial.map_X,eval_X]
    rw [pow_succ (X : A[X]) k,← mul_assoc (C c),e,e,hu f x hx,pow_succ (1-x^2) n]
    field_simp

/-- Eliminate one unrestricted real variable. The result is a finite list
of signs in the coefficient ring. The list serves for all specializations. -/
theorem project_all (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      ∀ t : ℝ, ∃ u : ℝ, Signs S f g t u := by
  classical
  choose n q h using (homogenize (A:=A))
  obtain ⟨C₀,hc⟩ := projection (insert (1-X^2) (S.image q))
  refine ⟨C₀,?_⟩
  intro f g ha t
  obtain ⟨x,hx,hp,rfl⟩ := parametrize t
  obtain ⟨y,_,hs⟩ := hc f g ha x hx
  have ht : Same (1-x^2) (1-y^2) := by
    simpa using hs _ (Finset.mem_insert_self _ _)
  have hy := ht.1.mp hp
  refine ⟨y/(1-y^2),?_⟩
  intro p hp'
  have he := hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hp'))
  rw [h p f x hp,h p g y hy] at he
  exact (same_mul_pos (pow_pos hp _) (pow_pos hy _)).mp he

end HodgePair.RealAlg

/-
# Semialgebraic formulas

Parametrize by the real points of a commutative real algebra. A predicate
is definable here if finitely many elements' signs determine its truth.
Closure under quantifying over a real number follows by adjoining an
indeterminate and projecting the signs, with no effective assumptions.
-/
namespace HodgePair.RealAlg
open Polynomial
open scoped Classical

abbrev Point (A : Type) [CommRing A] [Algebra ℝ A] := A →ₐ[ℝ] ℝ

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

def Def (P : Point A → Prop) : Prop :=
  ∃ C₀ : Finset A, ∀ f g : Point A, Agree C₀ f.toRingHom g.toRingHom → (P f ↔ P g)

namespace Def
variable {P Q : Point A → Prop}

lemma congr (h : Def P) (e : ∀ f, P f ↔ Q f) : Def Q := by
  obtain ⟨C₀,h⟩ := h
  exact ⟨C₀,fun f g hs => (e f).symm.trans ((h f g hs).trans (e g))⟩

lemma base (b : Prop) : Def (fun _ : Point A => b) :=
  ⟨∅,fun _ _ _ => Iff.rfl⟩

lemma neg (h : Def P) : Def fun f => ¬ P f := by
  obtain ⟨C₀,h⟩ := h
  exact ⟨C₀,fun f g hs => (h f g hs).not⟩

lemma both (h : Def P) (k : Def Q) : Def fun f => P f ∧ Q f := by
  obtain ⟨C₀,h⟩ := h
  obtain ⟨D,k⟩ := k
  exact ⟨C₀ ∪ D,fun f g hs =>
    and_congr (h f g (hs.mono Finset.subset_union_left)) (k f g (hs.mono Finset.subset_union_right))⟩

lemma either (h : Def P) (k : Def Q) : Def fun f => P f ∨ Q f := by
  obtain ⟨C₀,h⟩ := h
  obtain ⟨D,k⟩ := k
  exact ⟨C₀ ∪ D,fun f g hs =>
    or_congr (h f g (hs.mono Finset.subset_union_left)) (k f g (hs.mono Finset.subset_union_right))⟩

lemma implies (h : Def P) (k : Def Q) : Def fun f => P f → Q f :=
  (h.neg.either k).congr fun _ => or_iff_not_imp_left.trans (by simp)

lemma allFinite {I : Type} [Finite I] {R : Point A → I → Prop}
    (h : ∀ i, Def (fun f => R f i)) : Def fun f => ∀ i, R f i := by
  let _ := Fintype.ofFinite I
  choose C₀ hc using h
  refine ⟨Finset.univ.biUnion C₀,fun f g hs => forall_congr' fun i => hc i f g ?_⟩
  exact hs.mono (fun c hm => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩)

lemma someFinite {I : Type} [Finite I] {R : Point A → I → Prop}
    (h : ∀ i, Def (fun f => R f i)) : Def fun f => ∃ i, R f i :=
  (allFinite (R := fun f i => ¬ R f i) (fun i => (h i).neg)).neg.congr fun _ => by simp

lemma lt (a b : A) : Def fun f : Point A => f a < f b := by
  refine ⟨{b-a},?_⟩
  intro f g hs
  have hh : Same (f (b-a)) (g (b-a)) := hs _ (Finset.mem_singleton_self _)
  simpa only [map_sub,sub_pos] using hh.1

lemma le (a b : A) : Def fun f : Point A => f a ≤ f b :=
  (lt b a).neg.congr fun _ => not_lt

lemma eq (a b : A) : Def fun f : Point A => f a = f b :=
  ((le a b).both (le b a)).congr fun _ => le_antisymm_iff.symm

lemma precomp (h : Def P) (i : A →ₐ[ℝ] B) :
    Def fun f : Point B => P (f.comp i) := by
  obtain ⟨C₀,h⟩ := h
  refine ⟨C₀.image i,fun f g hs => h (f.comp i) (g.comp i) ?_⟩
  exact fun c hc => hs _ (Finset.mem_image_of_mem i hc)

noncomputable def extend (f : Point A) (x : ℝ) : Point A[X] :=
  eval₂AlgHom f x (fun _ => Commute.all _ _)

lemma extend_apply (f : Point A) (x : ℝ) (p : A[X]) :
    extend f x p = (p.map f.toRingHom).eval x := by
  rw [Polynomial.eval_map]
  rfl

@[simp] lemma extend_X (f : Point A) (x : ℝ) : extend f x X = x := by
  rw [extend_apply,Polynomial.map_X,eval_X]

@[simp] lemma extend_C (f : Point A) (x : ℝ) :
    (extend f x).comp CAlgHom = f := by
  apply AlgHom.ext
  intro a
  change extend f x (C a) = f a
  rw [extend_apply,Polynomial.map_C,eval_C]
  rfl

lemma ex {R : Point A → ℝ → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (z : B),
      Def fun f : Point B => R (f.comp i) (f z)) :
    Def fun f => ∃ x, R f x := by
  obtain ⟨S,hs⟩ := h A[X] CAlgHom X
  obtain ⟨C₀,hc⟩ := project_all S
  have hw : ∀ f g : Point A, Agree C₀ f.toRingHom g.toRingHom →
      (∃ x, R f x) → ∃ y, R g y := by
    rintro f g hfg ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hc _ _ hfg x
    have he : Agree S (extend f x).toRingHom (extend g y).toRingHom := by
      intro p hp
      change Same (extend f x p) (extend g y p)
      rw [extend_apply,extend_apply]
      exact hy p hp
    have hi := hs (extend f x) (extend g y) he
    simp only [extend_C,extend_X] at hi
    exact ⟨y,hi.mp hx⟩
  exact ⟨C₀,fun f g hfg => ⟨hw f g hfg,hw g f (fun c hc => (hfg c hc).symm)⟩⟩

lemma all {R : Point A → ℝ → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (z : B),
      Def fun f : Point B => R (f.comp i) (f z)) :
    Def fun f => ∀ x, R f x :=
  (ex (R := fun f x => ¬ R f x) (fun _ _ _ i z => (h _ i z).neg)).neg.congr
    fun _ => by simp

end Def
end HodgePair.RealAlg

/- Real vector quantification and substitution for parameter polynomials. -/
namespace HodgePair.RealAlg
open scoped Classical
variable {A B I : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

namespace Def

private theorem exAux (s : Finset I) :
    ∀ {A : Type} [CommRing A] [Algebra ℝ A] {R : Point A → (I → ℝ) → Prop},
    (∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) →
    Def fun f => ∃ x, (∀ j ∉ s, x j = 0) ∧ R f x := by
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ R h
    refine (h A (AlgHom.id ℝ A) (fun _ => 0)).congr ?_
    intro f
    simp only [map_zero,AlgHom.comp_id,Finset.notMem_empty,not_false_eq_true,forall_const]
    exact ⟨fun hf => ⟨_,fun _ => rfl,hf⟩,fun ⟨x,hx,hf⟩ => (funext hx : x = fun _ => 0) ▸ hf⟩
  | @insert j s hj ih =>
    intro A _ _ R h
    let P (f : Point A) (t : ℝ) := ∃ x : I → ℝ, (∀ i ∉ s, x i = 0) ∧
      R f (Function.update x j t)
    have hp : Def (fun f => ∃ t, P f t) := by
      apply ex
      intro B _ _ i z
      apply ih (R := fun f x => R (f.comp i) (Function.update x j (f z)))
      intro D _ _ l v
      refine (h D (l.comp i) (Function.update v j (l z))).congr ?_
      intro f
      have he : (fun a => f (Function.update v j (l z) a)) =
          Function.update (fun a => f (v a)) j (f (l z)) := by
        funext a
        by_cases ha : a = j
        · subst a; simp
        simp [ha]
      rw [he]
      rfl
    refine hp.congr ?_
    intro f
    constructor
    · rintro ⟨t,x,hx,hr⟩
      refine ⟨_,?_,hr⟩
      intro a ha
      rw [Finset.mem_insert,not_or] at ha
      rw [Function.update_of_ne ha.1,hx a ha.2]
    · rintro ⟨x,hx,hr⟩
      refine ⟨x j,Function.update x j 0,?_,by simpa using hr⟩
      intro a ha
      by_cases h : a = j
      · subst a; simp
      rw [Function.update_of_ne h,hx a (by simp [h,ha])]

theorem exVec [Finite I] {R : Point A → (I → ℝ) → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) :
    Def fun f => ∃ x, R f x := by
  let _ := Fintype.ofFinite I
  exact (exAux (.univ : Finset I) h).congr fun _ => by simp

theorem allVec [Finite I] {R : Point A → (I → ℝ) → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) :
    Def fun f => ∀ x, R f x :=
  (exVec (R := fun f x => ¬ R f x) (fun _ _ _ i z => (h _ i z).neg)).neg.congr
    fun _ => by simp

end Def

def AlgebraicFn (p : (I → ℝ) → ℝ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (a : I → A), ∃ b : A, ∀ f : Point A,
    p (fun i => f (a i)) = f b

namespace AlgebraicFn
variable {p q : (I → ℝ) → ℝ}

lemma const (c : ℝ) : AlgebraicFn (I := I) fun _ => c :=
  fun A _ _ _ => ⟨algebraMap ℝ A c,fun f => (f.commutes c).symm⟩

lemma coord (i : I) : AlgebraicFn (I := I) fun x => x i :=
  fun _ _ _ a => ⟨a i,fun _ => rfl⟩

lemma add (hp : AlgebraicFn p) (hq : AlgebraicFn q) : AlgebraicFn fun x => p x + q x := by
  intro A _ _ a
  obtain ⟨u,hu⟩ := hp A a
  obtain ⟨v,hv⟩ := hq A a
  exact ⟨u+v,fun f => by simp only [hu,hv,map_add]⟩

lemma mul (hp : AlgebraicFn p) (hq : AlgebraicFn q) : AlgebraicFn fun x => p x * q x := by
  intro A _ _ a
  obtain ⟨u,hu⟩ := hp A a
  obtain ⟨v,hv⟩ := hq A a
  exact ⟨u*v,fun f => by simp only [hu,hv,map_mul]⟩

lemma sum {J : Type} [Fintype J] {r : J → (I → ℝ) → ℝ} (h : ∀ j, AlgebraicFn (r j)) :
    AlgebraicFn fun x => ∑ j, r j x := by
  intro A _ _ a
  choose u hu using fun j => h j A a
  exact ⟨∑ j, u j,fun f => by simp only [hu,map_sum]⟩

end AlgebraicFn
end HodgePair.RealAlg

/- One-dimensional finite sign tests stabilize immediately to either
side of every real point. -/
namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

def Tame (P : ℝ → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (z : A), Def (fun f : Point A => P (f z))

def Right (P : ℝ → Prop) (a : ℝ) : Prop :=
  ∃ b, a < b ∧ ∀ x, a < x → x < b → P x

def Left (P : ℝ → Prop) (a : ℝ) : Prop :=
  ∃ b, b < a ∧ ∀ x, b < x → x < a → P x

variable {P Q : ℝ → Prop} {a : ℝ}

theorem Right.and (h : Right P a) (k : Right Q a) : Right (fun x => P x ∧ Q x) a := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  exact ⟨min u v,lt_min hu hv,fun x hx hy => ⟨h _ hx (lt_min_iff.mp hy).1,k _ hx (lt_min_iff.mp hy).2⟩⟩

theorem Right.imp (h : Right P a) (k : ∀ x, P x → Q x) : Right Q a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun x hx hy => k _ (h _ hx hy)⟩

lemma same_connected {s : Set ℝ} (hc : IsPreconnected s)
    (p : ℝ[X]) (h : ∀ x ∈ s, p ≠ 0 → p.eval x ≠ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : Same (p.eval x) (p.eval y) := by
  by_cases he : p = 0
  · subst p; simp only [eval_zero]; exact Same.refl _
  have hn (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) (h₁ : p.eval u < 0) (h₂ : 0 < p.eval v) :
      False := by
    obtain ⟨z,hz,hz'⟩ := hc.intermediate_value hu hv p.continuous.continuousOn
      (show 0 ∈ Icc (p.eval u) (p.eval v) from ⟨h₁.le,h₂.le⟩)
    exact h _ hz he hz'
  rcases lt_or_gt_of_ne (h _ hx he) with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (h _ hy he) with h₂|h₂
  · exact same_neg h₁ h₂
  · exact (hn _ _ hx hy h₁ h₂).elim
  · exact (hn _ _ hy hx h₂ h₁).elim
  · exact same_pos h₁ h₂

lemma finite_signs (h : Tame P) (a : ℝ) :
    ∃ c d, c < a ∧ a < d ∧
      (∀ x ∈ Ioo c a, ∀ y ∈ Ioo c a, P x ↔ P y) ∧
      ∀ x ∈ Ioo a d, ∀ y ∈ Ioo a d, P x ↔ P y := by
  obtain ⟨C₀,hc⟩ := h ℝ[X] X
  let Good := {x : ℝ | ∀ p ∈ C₀, p ≠ 0 → p.eval x ≠ 0}
  have hg : Good ∈ 𝓝[≠] a := by
    apply nhdsNE_le_cofinite
    change ∀ᶠ x in cofinite, ∀ p ∈ C₀, p ≠ 0 → p.eval x ≠ 0
    rw [eventually_all_finset]
    intro p _
    by_cases h : p = 0
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hp : ∀ᶠ x in (cofinite : Filter ℝ), ¬p.IsRoot x :=
      (finite_setOfPred_isRoot h).compl_mem_cofinite
    exact hp.mono fun _ hx _ => hx
  have hconst : ∀ s ⊆ Good, IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s, P x ↔ P y := by
    intro s hs hpre x hx y hy
    have he := hc (aeval x) (aeval y) (by
      intro p hp
      change Same (aeval x p) (aeval y p)
      change Same (p.eval x) (p.eval y)
      exact same_connected hpre p (fun z hz => hs hz p hp) hx hy)
    simpa using he
  have hl : Good ∈ 𝓝[<] a := nhdsWithin_mono a (show Iio a ⊆ {a}ᶜ from fun _ h => h.ne) hg
  have hr : Good ∈ 𝓝[>] a := nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun _ h => h.ne') hg
  obtain ⟨c,hc,h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨d,hd,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  exact ⟨c,d,hc,hd,hconst _ h₁ isPreconnected_Ioo,hconst _ h₂ isPreconnected_Ioo⟩

lemma Tame.right (h : Tame P) (a : ℝ) : Right P a ∨ Right (fun t => ¬ P t) a := by
  obtain ⟨_,d,_,hd,_,he⟩ := finite_signs h a
  obtain ⟨t,h₁,h₂⟩ := exists_between hd
  by_cases ht : P t
  · exact Or.inl ⟨_,hd,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).mp ht⟩
  exact Or.inr ⟨_,hd,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).not.mp ht⟩

lemma Tame.left (h : Tame P) (a : ℝ) : Left P a ∨ Left (fun t => ¬ P t) a := by
  obtain ⟨c,_,hc,_,he,_⟩ := finite_signs h a
  obtain ⟨t,h₁,h₂⟩ := exists_between hc
  by_cases ht : P t
  · exact Or.inl ⟨_,hc,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).mp ht⟩
  exact Or.inr ⟨_,hc,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).not.mp ht⟩

end HodgePair.RealAlg

/- Definable functions of one variable and the two local order tests. -/
namespace HodgePair.RealAlg
open Set
variable {g : ℝ → ℝ}

lemma Left.imp {P Q : ℝ → Prop} {a : ℝ} (h : Left P a) (k : ∀ x, P x → Q x) : Left Q a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun x hx hy => k _ (h _ hx hy)⟩

def RealGraph (g : ℝ → ℝ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x y : A),
    Def (fun f : Point A => g (f x) = f y)

lemma RealGraph.le (h : RealGraph g) {A : Type} [CommRing A] [Algebra ℝ A] (x y : A) :
    Def (fun f : Point A => g (f x) ≤ g (f y)) := by
  have h' : Def (fun f : Point A =>
      ∃ u v : ℝ, g (f x) = u ∧ g (f y) = v ∧ u ≤ v) := by
    apply Def.ex
    intro B _ _ i u
    apply Def.ex
    intro D _ _ j v
    exact (h D (j (i x)) (j u)).both ((h D (j (i y)) v).both (Def.le _ _))
  exact h'.congr fun _ => by simp

lemma RealGraph.right (h : RealGraph g) :
    Tame (fun t => Right (fun u => g t ≤ g u) t) := by
  intro A _ _ t
  unfold Right
  apply Def.ex
  intro B _ _ i v
  refine (Def.lt (i t) v).both ?_
  apply Def.all
  intro D _ _ j u
  exact (Def.lt (j (i t)) u).implies ((Def.lt u (j v)).implies (h.le _ _))

lemma RealGraph.left (h : RealGraph g) :
    Tame (fun t => Left (fun u => g u ≤ g t) t) := by
  intro A _ _ t
  unfold Left
  apply Def.ex
  intro B _ _ i v
  refine (Def.lt v (i t)).both ?_
  apply Def.all
  intro D _ _ j u
  exact (Def.lt (j v) u).implies ((Def.lt u (j (i t))).implies (h.le _ _))

lemma RealGraph.otherRight (h : RealGraph g) (t : ℝ)
    (hn : ¬ Right (fun u => g t ≤ g u) t) : Right (fun u => g u < g t) t := by
  have ht : Tame (fun u => g t ≤ g u) := by
    intro A _ _ u
    exact (h.le (algebraMap ℝ A t) u).congr fun f => by rw [f.commutes]; rfl
  exact ((ht.right t).resolve_left hn).imp fun _ hu => lt_of_not_ge hu

lemma RealGraph.otherLeft (h : RealGraph g) (t : ℝ)
    (hn : ¬ Left (fun u => g u ≤ g t) t) : Left (fun u => g t < g u) t := by
  have ht : Tame (fun u => g u ≤ g t) := by
    intro A _ _ u
    exact (h.le u (algebraMap ℝ A t)).congr fun f => by rw [f.commutes]; rfl
  exact ((ht.left t).resolve_left hn).imp fun _ hu => lt_of_not_ge hu

end HodgePair.RealAlg

/- Local comparisons in ordered real intervals, without continuity. -/
namespace HodgePair.RealAlg
open Set
variable {a b : ℝ}

lemma order_of_germs (g : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, Left (fun x => g x ≤ g t) t ∧ Right (fun x => g t ≤ g x) t) :
    g a ≤ g b := by
  let s := {x ∈ Icc a b | g a ≤ g x}
  have ha : a ∈ s := ⟨⟨le_rfl,hab⟩,le_rfl⟩
  have hb : b ∈ upperBounds s := fun _ hx => hx.1.2
  let r := sSup s
  have hr : r ∈ Icc a b := ⟨le_csSup ⟨_,hb⟩ ha,csSup_le ⟨_,ha⟩ hb⟩
  obtain ⟨⟨l,hl,h₁⟩,⟨u,hu,h₂⟩⟩ := h r hr
  obtain ⟨t,ht,hlt⟩ := exists_lt_of_lt_csSup (s := s) ⟨_,ha⟩ hl
  have htr : t ≤ r := le_csSup ⟨_,hb⟩ ht
  have hgr : g a ≤ g r := ht.2.trans (htr.eq_or_lt.elim (fun he => he ▸ le_rfl) (h₁ _ hlt))
  rcases hr.2.eq_or_lt with he|hlt'
  · exact he ▸ hgr
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hlt' hu)
  have hxs : x ∈ s := ⟨⟨hr.1.trans hx.le,(lt_min_iff.mp hx').1.le⟩,
    hgr.trans (h₂ x hx (lt_min_iff.mp hx').2)⟩
  exact (hx.not_ge (le_csSup ⟨_,hb⟩ hxs)).elim

/-- Two points of an open interval must fall in each other's assigned neighborhoods.
Only countably many rational subintervals can be chosen. -/
lemma overlap {L R : ℝ → ℝ → Prop} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, Left (L t) t ∧ Right (R t) t) :
    ∃ x y, x < y ∧ L y x ∧ R x y := by
  classical
  have aux (t : Ioo a b) : ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < t.val ∧ t.val < (q.2 : ℝ) ∧
      (∀ x, (q.1 : ℝ) < x → x < t.val → L t.val x) ∧
      ∀ x, t.val < x → x < (q.2 : ℝ) → R t.val x := by
    obtain ⟨⟨l,hl,h₁⟩,⟨u,hu,h₂⟩⟩ := h t t.prop
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hl
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    exact ⟨(p,q),hp',hq,fun x hx => h₁ x (hp.trans hx),fun x hx hy => h₂ x hx (hy.trans hq')⟩
  choose f hf using aux
  by_contra hn
  have hh (x y : Ioo a b) (he : f x = f y) (hxy : x.val < y.val) : False := by
    have hy := hf y
    rw [← he] at hy
    exact hn ⟨x,y,hxy,hy.2.2.1 _ (hf x).1 hxy,(hf x).2.2.2 _ hxy hy.2.1⟩
  have hi : Function.Injective f := by
    intro x y he
    rcases lt_trichotomy x.val y.val with hxy|hxy|hxy
    · exact (hh x y he hxy).elim
    · exact Subtype.ext hxy
    exact (hh y x he.symm hxy).elim
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (Set.countable_coe_iff.mp (hi.countable)))

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set

def Ordered (g : ℝ → ℝ) (s : Set ℝ) := MonotoneOn g s ∨ AntitoneOn g s

theorem RealGraph.monotone {g : ℝ → ℝ} (h : RealGraph g) (a : ℝ) :
    ∃ b, a < b ∧ Ordered g (Ioo a b) := by
  rcases h.left.right a with hl|hl <;> rcases h.right.right a with hr|hr
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    refine ⟨b,hb,.inl ?_⟩
    intro x hx y hy hxy
    exact order_of_germs g hxy fun t ht => hg _ (hx.1.trans_le ht.1) (ht.2.trans_lt hy.2)
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    obtain ⟨x,y,_,hy,hx⟩ := overlap (L := fun t u => g u ≤ g t) (R := fun t u => g u < g t)
      hb fun t ht => ⟨(hg t ht.1 ht.2).1,h.otherRight t (hg t ht.1 ht.2).2⟩
    exact (hx.not_ge hy).elim
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    obtain ⟨x,y,_,hy,hx⟩ := overlap (L := fun t u => g t < g u) (R := fun t u => g t ≤ g u)
      hb fun t ht => ⟨h.otherLeft t (hg t ht.1 ht.2).1,(hg t ht.1 ht.2).2⟩
    exact (hy.not_ge hx).elim
  obtain ⟨b,hb,hg⟩ := hl.and hr
  refine ⟨b,hb,.inr ?_⟩
  intro x hx y hy hxy
  refine neg_le_neg_iff.mp (order_of_germs (fun u => -g u) hxy ?_)
  intro t ht
  obtain ⟨h₁,h₂⟩ := hg t (hx.1.trans_le ht.1) (ht.2.trans_lt hy.2)
  exact ⟨(h.otherLeft t h₁).imp fun _ hu => neg_le_neg hu.le,
    (h.otherRight t h₂).imp fun _ hu => neg_le_neg hu.le⟩

lemma Ordered.mono {g : ℝ → ℝ} {s t : Set ℝ} (h : Ordered g s) (hst : t ⊆ s) :
    Ordered g t := h.imp (·.mono hst) (·.mono hst)

lemma restrict_right {I : Type} [Finite I] {P : I → ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ i, ∃ c, a < c ∧ P i c)
    (d : ∀ i x y, x ≤ y → P i y → P i x) :
    ∃ c, a < c ∧ c ≤ b ∧ ∀ i, P i c := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ c, a < c ∧ c ≤ b ∧ ∀ i ∈ s, P i c := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b,hab,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx,hx',hp⟩ := ih
      obtain ⟨y,hy,hi⟩ := h i
      refine ⟨min x y,lt_min hx hy,(min_le_left _ _).trans hx',?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact d _ _ _ (min_le_right _ _) hi
      exact d _ _ _ (min_le_left _ _) (hp j hj)
  obtain ⟨c,hc,h₁,h₂⟩ := aux .univ
  exact ⟨c,hc,h₁,fun i => h₂ i (Finset.mem_univ _)⟩

end HodgePair.RealAlg

/-
# Simultaneous selection of extrema of compact fibers

Subsequent minimizations are over the minimizing set of the preceding
ones. After doing this for each scalar coordinate there is at most one
point in each fiber. No uniqueness of a minimizer is assumed.
-/
namespace HodgePair.RealAlg
open Set
open scoped Classical
variable {I : Type} [Finite I]

structure Family (S : ℝ → Set (I → ℝ)) : Prop where
  compact : ∀ t, IsCompact (S t)
  formula : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (t : A) (x : I → A),
    Def fun f : Point A => (fun i => f (x i)) ∈ S (f t)

namespace Family

variable {S : ℝ → Set (I → ℝ)} {p : (I → ℝ) → ℝ}

def best (S : ℝ → Set (I → ℝ)) (p : (I → ℝ) → ℝ) (t : ℝ) :=
  {x ∈ S t | ∀ y ∈ S t, p x ≤ p y}

lemma improve (h : Family S) (hp : AlgebraicFn p) (hc : Continuous p) :
    Family (best S p) := by
  constructor
  · intro t
    have he : best S p t = S t ∩ ⋂ y ∈ S t, {x | p x ≤ p y} := by
      ext x
      simp [best]
    rw [he]
    exact (h.compact t).inter_right (isClosed_biInter fun y _ => isClosed_le hc continuous_const)
  intro A _ _ t x
  refine (h.formula A t x).both ?_
  apply Def.allVec
  intro B _ _ i y
  refine (h.formula B (i t) y).implies ?_
  obtain ⟨u,hu⟩ := hp B (i ∘ x)
  obtain ⟨v,hv⟩ := hp B y
  exact (Def.le u v).congr fun f => by rw [← hu,← hv]; rfl

omit [Finite I] in
lemma achieve (h : Family S) (hc : Continuous p) (t : ℝ) (ht : (S t).Nonempty) :
    (best S p t).Nonempty := by
  obtain ⟨x,hx,hi⟩ := (h.compact t).exists_isMinOn ht hc.continuousOn
  exact ⟨x,hx,fun y hy => hi hy⟩

lemma narrow (h : Family S) (s : Finset I) :
    ∃ T : ℝ → Set (I → ℝ), Family T ∧ (∀ t, T t ⊆ S t) ∧
      (∀ t, (S t).Nonempty → (T t).Nonempty) ∧
      ∀ t, ∀ x ∈ T t, ∀ y ∈ T t, ∀ i ∈ s, x i = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,h,fun _ => Subset.rfl,fun _ => id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T,k,hsub,hn,he⟩ := ih
    refine ⟨best T (fun x => x i),k.improve (.coord i) (continuous_apply i),
      fun t _ hx => hsub t hx.1,fun t ht => k.achieve (continuous_apply i) t (hn t ht),?_⟩
    intro t x hx y hy j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    exact he t x hx.1 y hy.1 _ hj

lemma unique (h : Family S) :
    ∃ T : ℝ → Set (I → ℝ), Family T ∧ (∀ t, T t ⊆ S t) ∧
      (∀ t, (S t).Nonempty → (T t).Nonempty) ∧ ∀ t, (T t).Subsingleton := by
  let _ := Fintype.ofFinite I
  obtain ⟨T,k,hsub,hn,he⟩ := h.narrow .univ
  exact ⟨T,k,hsub,hn,fun t x hx y hy => funext fun i => he t x hx y hy i (Finset.mem_univ _)⟩

lemma select (h : Family S) :
    ∃ z : ℝ → I → ℝ, (∀ t, (S t).Nonempty → z t ∈ S t) ∧
      ∀ p, AlgebraicFn p → RealGraph (fun t => p (z t)) := by
  obtain ⟨T,k,hsub,hn,he⟩ := h.unique
  let z : ℝ → I → ℝ := fun t => if ht : (T t).Nonempty then ht.choose else 0
  have hz (t) (ht : (T t).Nonempty) : z t ∈ T t := by
    simp only [z,dif_pos ht]
    exact ht.choose_spec
  refine ⟨z,fun t ht => hsub t (hz t (hn t ht)),?_⟩
  intro p hp A _ _ t u
  have hf : Def (fun f : Point A => ∃ x ∈ T (f t), p x = f u) := by
    apply Def.exVec
    intro B _ _ i x
    obtain ⟨v,hv⟩ := hp B x
    exact (k.formula B (i t) x).both ((Def.eq v (i u)).congr fun f => by rw [hv]; rfl)
  have hm : Def (fun f : Point A => (T (f t)).Nonempty) := by
    unfold Set.Nonempty
    apply Def.exVec
    intro B _ _ i x
    exact k.formula B (i t) x
  have h0 : Def (fun f : Point A => p 0 = f u) :=
    (Def.eq (algebraMap ℝ A (p 0)) u).congr fun f => by rw [f.commutes]; rfl
  refine (hf.either (hm.neg.both h0)).congr ?_
  intro f
  constructor
  · rintro (⟨x,hx,hy⟩|⟨hx,hy⟩)
    · change p (z (f t)) = f u
      rw [he _ (hz _ ⟨x,hx⟩) hx]
      exact hy
    simpa only [z,dif_neg hx] using hy
  intro ht
  by_cases hx : (T (f t)).Nonempty
  · exact Or.inl ⟨_,hz _ hx,ht⟩
  exact Or.inr ⟨hx,by simpa only [z,dif_neg hx] using ht⟩

end Family
end HodgePair.RealAlg

/- Select a point on each small positive level, minimizing a given cost.
The coordinates and the value are simultaneously monotone. -/
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I]
variable {F G : (I → ℝ) → ℝ}

structure LevelPath (F G : (I → ℝ) → ℝ) (z : ℝ → I → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  level : ∀ t ∈ Ioo 0 d, F (z t) = t
  least : ∀ t ∈ Ioo 0 d, ∀ x, F x = t → G (z t) ≤ G x
  coords : ∀ i, Ordered (fun t => z t i) (Ioo 0 d)
  cost : MonotoneOn (fun t => G (z t)) (Ioo 0 d)

/-- When the cost is zero on the zero set, it gets uniformly small near level zero. -/
lemma small_values {E : Type} [TopologicalSpace E] {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x)
    (hz : ∀ x, f x = 0 → g x = 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x, f x < δ → g x < r := by
  let K := {x | f x ≤ 1} ∩ {x | r ≤ g x}
  have hc : IsCompact K := hk.inter_right (isClosed_le continuous_const hg)
  rcases K.eq_empty_or_nonempty with he|he
  · refine ⟨1,one_pos,fun x hx => lt_of_not_ge fun h => ?_⟩
    have hy : x ∈ K := ⟨hx.le,h⟩
    exact Set.notMem_empty _ (he ▸ hy)
  obtain ⟨x,hx,hi⟩ := hc.exists_isMinOn he hf.continuousOn
  have hpos : 0 < f x := (hn x).lt_of_ne fun h =>
    hr.not_ge ((show r ≤ g x from hx.2).trans_eq (hz x h.symm))
  exact ⟨f x,hpos,fun y hy => lt_of_not_ge fun h => hy.not_ge (hi ⟨hy.le.trans hx.1,h⟩)⟩

omit [Fintype I] in
lemma levelFamily (hf : Continuous F) (af : AlgebraicFn F) (hk : IsCompact {x | F x ≤ 1}) :
    Family (fun t => {x | F x = t ∧ t ≤ 1}) := by
  constructor
  · intro t
    exact hk.of_isClosed_subset ((isClosed_eq hf continuous_const).inter isClosed_const)
      (fun _ hx => le_trans hx.1.le hx.2)
  intro A _ _ t x
  obtain ⟨u,hu⟩ := af A x
  exact ((Def.eq u t).both (Def.le t 1)).congr fun f => by
    simp only [mem_ofPred_eq,hu,map_one]

theorem level_path (hf : Continuous F) (af : AlgebraicFn F)
    (hg : Continuous G) (ag : AlgebraicFn G)
    (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x) (hn' : ∀ x, 0 ≤ G x)
    (hz : ∀ x, F x = 0 → G x = 0)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ z d, LevelPath F G z d := by
  have H := levelFamily hf af hk
  obtain ⟨z,hz',hdef⟩ := (H.improve ag hg).select
  obtain ⟨b,hb,ho⟩ := (hdef G ag).monotone 0
  obtain ⟨d,hd,hd',hc⟩ := restrict_right
    (P := fun i c => Ordered (fun t => z t i) (Ioo 0 c))
    (lt_min (lt_min hb h₁) one_pos)
    (fun i => (hdef _ (.coord i)).monotone 0)
    (fun _ _ _ h hx => hx.mono (Ioo_subset_Ioo_right h))
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hd₃,hd₄⟩ := le_min_iff.mp hd₁
  have hmin (t) (ht : t ∈ Ioo 0 d) :
      F (z t) = t ∧ ∀ y, F y = t → G (z t) ≤ G y := by
    obtain ⟨x,hx⟩ := intermediate_value_univ x₀ x₁ hf (show t ∈ Icc (F x₀) (F x₁) from
      ⟨h₀.trans_le ht.1.le,ht.2.le.trans hd₄⟩)
    have hm := hz' t (H.achieve hg t ⟨x,hx,ht.2.le.trans hd₂⟩)
    exact ⟨hm.1.1,fun y hy => hm.2 y ⟨hy,ht.2.le.trans hd₂⟩⟩
  refine ⟨z,d,hd,hd₂,fun t ht => (hmin t ht).1,fun t ht => (hmin t ht).2,hc,?_⟩
  rcases ho.mono (Ioo_subset_Ioo_right hd₃) with hm|hm
  · exact hm
  intro x hx y _ _
  refine le_trans (le_of_not_gt fun hp => ?_) (hn' (z y))
  obtain ⟨δ,hδ,hs⟩ := small_values hf hg hk hn hz hp
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hx.1 hδ)
  obtain ⟨htx,htδ⟩ := lt_min_iff.mp hu
  have htt : t ∈ Ioo 0 d := ⟨ht,htx.trans hx.2⟩
  exact (hs (z t) ((hmin t htt).1.trans_lt htδ)).not_ge (hm htt hx htx.le)

end HodgePair.RealAlg

/- An increasing bound for the variation, normalized to tend to zero. -/
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {z : ℝ → I → ℝ} {d : ℝ}

structure Gauge (S : ℝ → ℝ) (d : ℝ) : Prop where
  zero : S 0 = 0
  mono : MonotoneOn S (Ico 0 d)
  small : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Ico 0 δ, S t < ε

lemma variation {K : Set (I → ℝ)} (hk : IsCompact K)
    (hz : ∀ t ∈ Ioo 0 d, z t ∈ K)
    (ho : ∀ i, Ordered (fun t => z t i) (Ioo 0 d)) :
    ∃ R : ℝ → ℝ, BddBelow (R '' Ioo 0 d) ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ R t - R s := by
  classical
  have ha (i : I) : ∃ p : (I → ℝ) → ℝ, Continuous p ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → p (z t) - p (z s) = ‖(z t - z s) i‖ := by
    rcases ho i with h|h
    · refine ⟨fun x => x i,continuous_apply i,fun s hs t ht hst => ?_⟩
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h hs ht hst))]
    refine ⟨fun x => -x i,(continuous_apply i).neg,fun s hs t ht hst => ?_⟩
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (h hs ht hst))]
    ring
  choose p hp he using ha
  let f (x) := ∑ i, p i x
  have hf : Continuous f := continuous_finsetSum _ fun i _ => hp i
  refine ⟨fun t => f (z t),(hk.image hf).bddBelow.mono ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,hz t ht,rfl⟩
  intro s hs t ht hst
  unfold f
  rw [← Finset.sum_sub_distrib]
  simp_rw [fun i => he i s hs t ht hst]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    fun i => Finset.single_le_sum (f := fun j => ‖(z t - z s) j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma normalize_variation (hd : 0 < d) {R : ℝ → ℝ} (hb : BddBelow (R '' Ioo 0 d))
    (h : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ R t - R s) :
    ∃ S, Gauge S d ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ S t - S s := by
  let L := sInf (R '' Ioo 0 d)
  let S (t : ℝ) := if 0 < t then R t - L else 0
  have hs (t) (ht : t ∈ Ioo 0 d) : S t = R t - L := if_pos ht.1
  have hl (t) (ht : t ∈ Ioo 0 d) : L ≤ R t := csInf_le hb (mem_image_of_mem R ht)
  have hh (s) (h₁ : s ∈ Ioo 0 d) (t) (h₂ : t ∈ Ioo 0 d) (hst : s ≤ t) :
      ‖z t - z s‖ ≤ S t - S s := by
    rw [hs _ h₁,hs _ h₂,sub_sub_sub_cancel_right]
    exact h s h₁ t h₂ hst
  have hm : MonotoneOn S (Ico 0 d) := by
    intro s hs' t ht hst
    rcases hs'.1.eq_or_lt with he|he
    · subst s
      simp only [S,lt_self_iff_false,↓reduceIte]
      split
      · exact sub_nonneg.mpr (hl _ ⟨by assumption,ht.2⟩)
      exact le_rfl
    exact sub_nonneg.mp ((norm_nonneg _).trans
      (hh _ ⟨he,hs'.2⟩ _ ⟨he.trans_le hst,ht.2⟩ hst))
  refine ⟨S,⟨by simp [S],hm,?_⟩,hh⟩
  intro ε hε
  obtain ⟨_,⟨v,hv,rfl⟩,hu⟩ := exists_lt_of_csInf_lt
    ((nonempty_Ioo.mpr hd).image R) (show L < ε + L from lt_add_of_pos_left _ hε)
  refine ⟨v,hv.1,fun t ht => ?_⟩
  have hv' : S v < ε := by rw [hs v hv]; exact sub_lt_iff_lt_add.mpr hu
  exact lt_of_le_of_lt (hm ⟨ht.1,ht.2.trans hv.2⟩ ⟨hv.1.le,hv.2⟩ ht.2.le) hv'

end HodgePair.RealAlg

/-
# Variation along a choice of points in level sets

The selector z need not be continuous. For nearby levels s and t,
either z(s) is near z(t) and the derivative estimate at z(t) applies,
or the distance of the chosen points is large compared with |s - t|.
This gives a local comparison that extends across the interval.
-/
namespace HodgePair.RealAlg
open Set Filter Asymptotics
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℝ} {z : ℝ → E} {S : ℝ → ℝ} {d u v K : ℝ}

lemma point_bound {x : E} (hf : DifferentiableAt ℝ F x)
    (hK : ‖fderiv ℝ F x‖ ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ y, ‖y - x‖ < ρ → ‖F y - F x‖ ≤ (K + ε) * ‖y - x‖ := by
  have hl := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf.hasFDerivAt) he
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨ρ,hρ,fun y hy => ?_⟩
  have hm : ‖F y - F x - (fderiv ℝ F x) (y-x)‖ ≤ ε * ‖y-x‖ :=
    hb (show y ∈ Metric.ball x ρ by rwa [Metric.mem_ball,dist_eq_norm])
  have ha := ((fderiv ℝ F x).le_opNorm (y-x)).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  rw [add_mul,add_comm (K * _)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hm ha)

lemma chosen_bound (hf : Differentiable ℝ F)
    (hz : ∀ t ∈ Ioo 0 d, F (z t) = t)
    {t : ℝ} (ht : t ∈ Ioo 0 d) (hK : ‖fderiv ℝ F (z t)‖ ≤ K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 d ∧ |s - t| ≤ (K + ε) * ‖z s - z t‖ := by
  obtain ⟨ρ,hρ,hb⟩ := point_bound (hf _) hK he
  filter_upwards [Ioo_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t (mul_pos he hρ)] with s hs hs'
  refine ⟨hs,?_⟩
  rcases lt_or_ge ‖z s - z t‖ ρ with h|h
  · simpa only [hz s hs,hz t ht,Real.norm_eq_abs] using hb (z s) h
  rw [Metric.mem_ball,Real.dist_eq] at hs'
  exact hs'.le.trans (mul_le_mul (le_add_of_nonneg_left ((norm_nonneg _).trans hK))
    h hρ.le (add_nonneg ((norm_nonneg _).trans hK) he.le))

lemma secant (hf : Differentiable ℝ F)
    (hz : ∀ t ∈ Ioo 0 d, F (z t) = t)
    (hs : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ S t - S s)
    (hu : u ∈ Ioo 0 d) (hv : v ∈ Ioo 0 d) (huv : u ≤ v)
    (hK : ∀ t ∈ Icc u v, ‖fderiv ℝ F (z t)‖ ≤ K) :
    v - u ≤ K * (S v - S u) := by
  have hc : 0 ≤ K := (norm_nonneg _).trans (hK u ⟨le_rfl,huv⟩)
  have haux (ε : ℝ) (he : 0 < ε) : v - u ≤ (K+ε) * (S v - S u) := by
    let g (t : ℝ) := (K+ε)*S t - t
    have hg : g u ≤ g v := by
      apply order_of_germs _ huv
      intro t ht
      have ht' : t ∈ Ioo 0 d := ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
      have hb := chosen_bound hf hz ht' (hK t ht) he
      obtain ⟨l,hl,h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        (show {s | s ∈ Ioo 0 d ∧ |s - t| ≤ (K+ε) * ‖z s - z t‖} ∈ 𝓝[<] t from
          nhdsWithin_le_nhds hb)
      obtain ⟨r,hr,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (show {s | s ∈ Ioo 0 d ∧ |s - t| ≤ (K+ε) * ‖z s - z t‖} ∈ 𝓝[>] t from
          nhdsWithin_le_nhds hb)
      refine ⟨⟨l,hl,?_⟩,⟨r,hr,?_⟩⟩
      · intro s hls hst
        obtain ⟨h₀,h₃⟩ := h₁ (show s ∈ Ioo l t from ⟨hls,hst⟩)
        rw [abs_of_neg (sub_neg.mpr hst),norm_sub_rev] at h₃
        have := h₃.trans (mul_le_mul_of_nonneg_left (hs _ h₀ _ ht' hst.le) (add_nonneg hc he.le))
        unfold g
        linarith only [this]
      intro s hts hsr
      obtain ⟨h₀,h₃⟩ := h₂ (show s ∈ Ioo t r from ⟨hts,hsr⟩)
      rw [abs_of_pos (sub_pos.mpr hts)] at h₃
      have := h₃.trans (mul_le_mul_of_nonneg_left (hs _ ht' _ h₀ hts.le) (add_nonneg hc he.le))
      unfold g
      linarith only [this]
    unfold g at hg
    linarith only [hg]
  have hh : Tendsto (fun ε => (K + ε) * (S v - S u)) (𝓝[>] (0 : ℝ)) (𝓝 (K * (S v - S u))) := by
    simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := K) |>.add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0))).mul
        (tendsto_const_nhds (x := S v - S u))
  exact ge_of_tendsto hh (eventually_mem_nhdsWithin.mono fun ε hε => haux ε hε)

end HodgePair.RealAlg

/-
# Uniform slope control near a compact zero set

Inspired by K. Kurdyka, On gradients of functions definable in o-minimal
structures (1998), Theorem 1. This form for discrete descent only needs
one-sided estimates on increments, with no differentiation of a selected
path and no regularity of the zero set.
-/
namespace HodgePair.RealAlg
open Set

variable {E : Type}
variable {F G : E → ℝ} {d C : ℝ} {S : ℝ → ℝ}

structure Slope (F G : E → ℝ) (C : ℝ) (S : ℝ → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  gauge : Gauge S d
  bound : ∀ x, F x < d → ∀ u, 0 ≤ u → u ≤ F x →
    F x - u ≤ C * Real.sqrt (G x) * (S (F x) - S u)

lemma Slope.positive (h : Slope F G C S d) (x : E) (hx : F x ∈ Ioo 0 d) :
    0 < G x := by
  by_contra! hn
  have h' := h.bound _ hx.2 0 le_rfl hx.1.le
  rw [Real.sqrt_eq_zero_of_nonpos hn,mul_zero,zero_mul,sub_zero] at h'
  exact hx.1.not_ge h'

lemma secant_zero {K v u : ℝ} (hs : Gauge S d) (hv : v ∈ Ioo 0 d)
    (hk : 0 ≤ K) (h : ∀ w, 0 < w → w ≤ v → v - w ≤ K * (S v - S w))
    (hu : 0 ≤ u) (huv : u ≤ v) : v - u ≤ K * (S v - S u) := by
  rcases hu.eq_or_lt with rfl|hu
  · apply le_of_forall_pos_le_add
    intro ε hε
    let t := min ε v
    have ht : 0 < t := lt_min hε hv.1
    have htv : t ≤ v := min_le_right _ _
    have hm := hs.mono (show (0:ℝ) ∈ Ico 0 d from ⟨le_rfl,hv.1.trans hv.2⟩)
      (show t ∈ Ico 0 d from ⟨ht.le,htv.trans_lt hv.2⟩) ht.le
    have ha := (h t ht htv).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hm (S v)) hk)
    linarith only [ha,show t ≤ ε from min_le_left _ _]
  exact h _ hu huv

variable {I : Type} [Fintype I]

theorem slope_control {f g : (I → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (af : AlgebraicFn f)
    (hg : Continuous g) (ag : AlgebraicFn g)
    (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x) (hn' : ∀ x, 0 ≤ g x)
    (hz : ∀ x, f x = 0 → g x = 0)
    (hC : 0 ≤ C) (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ C * Real.sqrt (g x))
    {x₀ x₁} (h₀ : f x₀ = 0) (h₁ : 0 < f x₁) :
    ∃ S d, Slope f g C S d := by
  obtain ⟨z,d,h⟩ := level_path hf.continuous af hg ag hk hn hn' hz h₀ h₁
  have hK (t) (ht : t ∈ Ioo 0 d) : z t ∈ {x | f x ≤ 1} :=
    (h.level t ht).trans_le (ht.2.le.trans h.small)
  obtain ⟨R,hb,hR⟩ := variation hk hK h.coords
  obtain ⟨S,hs,hS⟩ := normalize_variation h.pos hb hR
  refine ⟨S,d,h.pos,h.small,hs,?_⟩
  intro x hx u hu hu'
  rcases (hn x).eq_or_lt with he|he
  · have he' := le_antisymm (hu'.trans he.ge) hu
    rw [he',← he,sub_self,sub_self,mul_zero]
  have hv : f x ∈ Ioo 0 d := ⟨he,hx⟩
  refine secant_zero hs hv (mul_nonneg hC (Real.sqrt_nonneg _)) ?_ hu hu'
  intro w hw hw'
  refine secant hf h.level hS ⟨hw,hw'.trans_lt hx⟩ hv hw' ?_
  intro t ht
  have ht' : t ∈ Ioo 0 d := ⟨hw.trans_le ht.1,ht.2.trans_lt hx⟩
  exact (hbound _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((h.cost ht' hv ht.2).trans (h.least _ hv x rfl))) hC)

end HodgePair.RealAlg

/- Real polynomial expressions together with the calculus facts we need. -/
namespace HodgePair.RealAlg
variable {I : Type} [Fintype I]

structure PolyFn (p : (I → ℝ) → ℝ) : Prop where
  alg : AlgebraicFn p
  smooth : ContDiff ℝ (1+1) p
  linear : ∀ v, AlgebraicFn fun x => fderiv ℝ p x v

namespace PolyFn
variable {p q : (I → ℝ) → ℝ}

lemma diff (hp : PolyFn p) : Differentiable ℝ p :=
  hp.smooth.differentiable (by decide)

lemma deriv (hp : PolyFn p) : ContDiff ℝ 1 (fderiv ℝ p) :=
  (contDiff_succ_iff_fderiv.mp hp.smooth).2.2

lemma const (c : ℝ) : PolyFn (I := I) fun _ => c := by
  refine ⟨.const c,contDiff_const,fun v => ?_⟩
  simpa using (AlgebraicFn.const (I := I) 0)

lemma coord (i : I) : PolyFn (I := I) fun x => x i := by
  refine ⟨.coord i,contDiff_apply ℝ ℝ i,fun v => ?_⟩
  simp_rw [(hasFDerivAt_apply (𝕜 := ℝ) i (F' := fun _ : I => ℝ) _).fderiv]
  exact .const (v i)

lemma add (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x + q x := by
  refine ⟨hp.alg.add hq.alg,hp.smooth.add hq.smooth,fun v => ?_⟩
  simp_rw [fderiv_fun_add (hp.diff _) (hq.diff _),add_apply]
  exact (hp.linear v).add (hq.linear v)

lemma mul (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x * q x := by
  refine ⟨hp.alg.mul hq.alg,hp.smooth.mul hq.smooth,fun v => ?_⟩
  simp_rw [fderiv_fun_mul (hp.diff _) (hq.diff _),add_apply,
    smul_apply,smul_eq_mul]
  exact (hp.alg.mul (hq.linear v)).add (hq.alg.mul (hp.linear v))

lemma neg (hp : PolyFn p) : PolyFn fun x => -p x := by
  simpa only [neg_one_mul] using (const (-1)).mul hp

lemma sub (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x - q x := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma pow (hp : PolyFn p) (k : ℕ) : PolyFn fun x => p x ^ k := by
  induction k with
  | zero => simpa using (const (I := I) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hp

lemma sum {J : Type} {r : J → (I → ℝ) → ℝ} (s : Finset J) (h : ∀ j ∈ s, PolyFn (r j)) :
    PolyFn fun x => ∑ j ∈ s, r j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

end PolyFn
end HodgePair.RealAlg

/-
# The coordinate gradient

Use the sup norm on the product, and the Euclidean squared length as
cost. The two estimates comparing them suffice for the iteration.
-/
noncomputable section
namespace HodgePair.RealAlg
open Set
open scoped Classical
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

def grad (F : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) :=
  fderiv ℝ F x (Pi.single i 1)

def cost (F : (I → ℝ) → ℝ) (x : I → ℝ) := ∑ i, (grad F x i)^2

lemma cost_nonneg (F : (I → ℝ) → ℝ) (x) : 0 ≤ cost F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma PolyFn.grad_continuous (h : PolyFn F) : Continuous (grad F) :=
  continuous_pi fun _ => h.deriv.continuous.clm_apply continuous_const

lemma PolyFn.cost_continuous (h : PolyFn F) : Continuous (cost F) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp h.grad_continuous).pow 2

lemma PolyFn.cost_alg (h : PolyFn F) : AlgebraicFn (cost F) := by
  unfold cost
  apply AlgebraicFn.sum
  intro i
  simp only [sq,grad]
  exact (h.linear _).mul (h.linear _)

lemma min_grad (hn : ∀ x, 0 ≤ F x) (x) (hx : F x = 0) : grad F x = 0 := by
  have hmin : IsLocalMin F x := Filter.Eventually.of_forall fun y => hx.trans_le (hn y)
  funext i
  simp [grad,hmin.fderiv_eq_zero]

lemma min_cost (hn : ∀ x, 0 ≤ F x) (x) (hx : F x = 0) : cost F x = 0 := by
  simp [cost,min_grad hn x hx]

lemma coord_bound (F : (I → ℝ) → ℝ) (x) (i) :
    ‖grad F x i‖ ≤ Real.sqrt (cost F x) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => (grad F x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma grad_bound (F : (I → ℝ) → ℝ) (x) : ‖grad F x‖ ≤ Real.sqrt (cost F x) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (coord_bound F x)

lemma coord_expansion (F : (I → ℝ) → ℝ) (x v) :
    fderiv ℝ F x v = ∑ i, v i * grad F x i := by
  have he : ∑ i, (v i) • (Pi.single i 1 : I → ℝ) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = fderiv ℝ F x (∑ i, v i • (Pi.single i 1 : I → ℝ)) := by rw [he]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,grad]

lemma grad_eval (F : (I → ℝ) → ℝ) (x) :
    fderiv ℝ F x (grad F x) = cost F x := by
  simp only [coord_expansion,cost,sq]

lemma norm_bound (F : (I → ℝ) → ℝ) (x) :
    ‖fderiv ℝ F x‖ ≤ (Fintype.card I : ℝ) * Real.sqrt (cost F x) := by
  refine (fderiv ℝ F x).opNorm_le_bound (by positivity) fun v => ?_
  rw [coord_expansion]
  calc
    _ ≤ ∑ i, ‖v i * grad F x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ‖v‖ * Real.sqrt (cost F x) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (coord_bound F x i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

lemma PolyFn.slope (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ S d, Slope F (cost F) (Fintype.card I : ℝ) S d :=
  slope_control h.diff h.alg h.cost_continuous h.cost_alg hk hn (cost_nonneg F)
    (min_cost hn) (by positivity) (norm_bound F) h₀ h₁

end HodgePair.RealAlg
end

/- A uniform quadratic remainder estimate in a neighborhood of a compact set. -/
namespace HodgePair.RealAlg
open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

lemma compact_taylor {F : E → ℝ} (hf : Differentiable ℝ F)
    (h₂ : ContDiff ℝ 1 (fderiv ℝ F)) {K : Set E} (hk : IsCompact K) :
    ∃ B > (0:ℝ), ∀ x ∈ K, ∀ y, ‖y-x‖ ≤ 1 →
      F y - F x - fderiv ℝ F x (y-x) ≤ B * ‖y-x‖^2 := by
  let D := fderiv ℝ F
  have hc : Continuous (fderiv ℝ D) := h₂.continuous_fderiv one_ne_zero
  obtain ⟨M,hm⟩ := (hk.cthickening (r := 1)).exists_bound_of_continuousOn
    (f := fderiv ℝ D) hc.continuousOn
  let B := max 1 M
  have hb : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨B,hb,?_⟩
  intro x hx y hy
  have hbound (z) (hz : z ∈ closedBall x 1) : ‖fderiv ℝ D z‖ ≤ B :=
    (hm z (closedBall_subset_cthickening hx 1 hz)).trans (le_max_right _ _)
  have hd (z) (hz : z ∈ closedBall x ‖y-x‖) : ‖D z - D x‖ ≤ B * ‖y-x‖ := by
    have hz' := closedBall_subset_closedBall hy hz
    have hi := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z _ => h₂.differentiable_one z) hbound (mem_closedBall_self zero_le_one) hz'
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hi.trans (mul_le_mul_of_nonneg_left hz hb.le)
  have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (fun z _ => hf z) hd (mem_closedBall_self (norm_nonneg _))
    (show y ∈ closedBall x ‖y-x‖ by rw [mem_closedBall,dist_eq_norm])
  rw [Real.norm_eq_abs,mul_assoc,← sq] at he
  exact (le_abs_self _).trans he

lemma step_size {A B : ℝ} (hb : 0 < B) :
    ∃ τ > (0:ℝ), τ * A ≤ 1 ∧ B * τ ≤ 1/2 := by
  let M := max 1 A
  have hm : 0 < M := one_pos.trans_le (le_max_left _ _)
  let τ := min (1/M) ((1/2)/B)
  have ht : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨τ,ht,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (show A ≤ M from le_max_right _ _) ht.le).trans
      ((le_div_iff₀ hm).mp (min_le_left _ _))
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp (min_le_right _ _)

end HodgePair.RealAlg

/- A fixed positive step decreases the polynomial by at least half
the predicted first-order decrease, uniformly on the compact sublevel. -/
noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

def step (F : (I → ℝ) → ℝ) (τ : ℝ) (x : I → ℝ) := x - τ • grad F x

omit [Fintype I] in
lemma step_sub (F : (I → ℝ) → ℝ) (τ : ℝ) (x) : step F τ x - x = -(τ • grad F x) := by
  simp [step]

lemma step_norm (F : (I → ℝ) → ℝ) {τ : ℝ} (ht : 0 < τ) (x) :
    ‖step F τ x - x‖ = τ * ‖grad F x‖ := by
  rw [step_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]

lemma step_dist (F : (I → ℝ) → ℝ) {τ : ℝ} (ht : 0 < τ) (x) :
    dist x (step F τ x) ≤ τ * Real.sqrt (cost F x) := by
  rw [dist_comm,dist_eq_norm,step_norm F ht]
  exact mul_le_mul_of_nonneg_left (grad_bound F x) ht.le

lemma PolyFn.decrease (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) :
    ∃ τ > (0:ℝ), ∀ x, F x ≤ 1 → τ/2 * cost F x ≤ F x - F (step F τ x) := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (f := grad F) h.grad_continuous.continuousOn
  obtain ⟨B,hB,hb⟩ := compact_taylor h.diff h.deriv hk
  obtain ⟨τ,ht,h₁,h₂⟩ := step_size (A := A) hB
  refine ⟨τ,ht,fun x hx => ?_⟩
  have hd : ‖step F τ x - x‖ ≤ 1 := by
    rw [step_norm F ht]
    exact (mul_le_mul_of_nonneg_left (hA x hx) ht.le).trans h₁
  have ha := hb x hx _ hd
  have hlin : fderiv ℝ F x (step F τ x - x) = -(τ * cost F x) := by
    rw [step_sub,map_neg,map_smul,grad_eval,smul_eq_mul]
  rw [hlin,step_norm F ht] at ha
  have hc := cost_nonneg F x
  have hs : ‖grad F x‖^2 ≤ cost F x :=
    (pow_le_pow_left₀ (norm_nonneg _) (grad_bound F x) 2).trans_eq (Real.sq_sqrt hc)
  have hu : B * (τ * ‖grad F x‖)^2 ≤ τ/2 * cost F x := by
    calc
      _ = (B * τ) * τ * ‖grad F x‖^2 := by ring
      _ ≤ (1/2) * τ * cost F x := mul_le_mul (mul_le_mul_of_nonneg_right h₂ ht.le)
        hs (sq_nonneg _) (by positivity)
      _ = _ := by ring
  linarith only [ha,hu]

end HodgePair.RealAlg
end

/-
# Convergence and continuity of a discrete retraction

We allow a discontinuous length bound L. Continuity follows by
performing a fixed finite number of steps and estimating both tails
near a single starting point.
-/
namespace HodgePair.RealAlg
open Filter Set
open scoped Topology
variable {E : Type} [MetricSpace E]

structure Descent (F : E → ℝ) (T : E → E) (L : E → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  valid : Continuous F
  step : Continuous T
  nonneg : ∀ x, 0 ≤ F x
  fix : ∀ x, F x = 0 → T x = x
  dec : ∀ x, F x < d → F (T x) ≤ F x
  strict : ∀ x, F x < d → T x = x → F x = 0
  length : ∀ x, F x < d → 0 ≤ L x
  drop : ∀ x, F x < d → dist x (T x) ≤ L x - L (T x)
  tail : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x, F x < δ → L x < ε

namespace Descent
variable {F L : E → ℝ} {T : E → E} {d : ℝ} {x : E}

lemma energy (h : Descent F T L d) (hx : F x < d) (n : ℕ) : F (T^[n] x) ≤ F x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (h.dec _ (ih.trans_lt hx)).trans ih

lemma length_bound (h : Descent F T L d) (hx : F x < d) (m n : ℕ) (hmn : m ≤ n) :
    dist (T^[m] x) (T^[n] x) ≤ L (T^[m] x) - L (T^[n] x) := by
  induction n,hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    refine (dist_triangle _ (T^[n] x) _).trans ?_
    have hh := h.drop _ ((h.energy hx n).trans_lt hx)
    linarith only [ih,hh]

lemma cauchy (h : Descent F T L d) (hx : F x < d) : CauchySeq (fun n => T^[n] x) := by
  let a (n : ℕ) := L (T^[n] x)
  have hanti : Antitone a := fun m n hmn =>
    sub_nonneg.mp (dist_nonneg.trans (h.length_bound hx m n hmn))
  have hb : BddBelow (range a) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact h.length _ ((h.energy hx n).trans_lt hx)
  refine cauchySeq_of_le_tendsto_0' (fun n => a n - ⨅ i, a i) ?_ ?_
  · intro m n hmn
    exact (h.length_bound hx m n hmn).trans (sub_le_sub_left (ciInf_le hb n) _)
  simpa only [sub_self] using (tendsto_atTop_ciInf hanti hb).sub
    (tendsto_const_nhds (x := ⨅ i, a i))

variable {r : E → E}

lemma target (h : Descent F T L d) (hx : F x < d) {u : E}
    (hr : Tendsto (fun n => T^[n] x) atTop (𝓝 u)) : F u = 0 := by
  have he : F u ≤ F x :=
    le_of_tendsto (h.valid.continuousAt.tendsto.comp hr) (Eventually.of_forall (h.energy hx))
  apply h.strict u (he.trans_lt hx)
  refine tendsto_nhds_unique (h.step.continuousAt.tendsto.comp hr) ?_
  have hs := hr.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,Function.iterate_succ_apply'] using hs

lemma remainder (h : Descent F T L d) (hx : F x < d) {u : E}
    (hr : Tendsto (fun n => T^[n] x) atTop (𝓝 u)) (m : ℕ) :
    dist (T^[m] x) u ≤ L (T^[m] x) := by
  refine le_of_tendsto (tendsto_const_nhds.dist hr) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (h.length_bound hx m n hn).trans
    (sub_le_self _ (h.length _ ((h.energy hx n).trans_lt hx)))

lemma continuous_limit (h : Descent F T L d)
    (hr : ∀ y, F y < d → Tendsto (fun n => T^[n] y) atTop (𝓝 (r y))) (hx : F x < d) :
    ContinuousAt r x := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨δ,hδ,hl⟩ := h.tail (ε/3) he
  have ht := h.valid.continuousAt.tendsto.comp (hr x hx)
  rw [h.target hx (hr x hx)] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have hy := h.step.iterate m
  filter_upwards [h.valid.continuousAt.eventually (gt_mem_nhds hx),
    (h.valid.comp hy).continuousAt.eventually (gt_mem_nhds hm),
    hy.continuousAt.eventually (Metric.ball_mem_nhds (T^[m] x) he)] with y fy fy' dy
  have hy' := (h.remainder fy (hr y fy) m).trans_lt (hl _ fy')
  have hx' := (h.remainder hx (hr x hx) m).trans_lt (hl _ hm)
  rw [dist_comm] at hy'
  exact lt_of_le_of_lt (dist_triangle4 (r y) (T^[m] y) (T^[m] x) (r x))
    (by linarith only [hy',hx',dy])

end Descent
end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

lemma PolyFn.descent (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ T L d, Descent F T L d := by
  obtain ⟨τ,hτ,hstep⟩ := h.decrease hk
  obtain ⟨S,d,hs⟩ := h.slope hk hn h₀ h₁
  let C := (Fintype.card I : ℝ)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  let T := step F τ
  let L := fun x => 2*C*S (F x)
  have hfix (x) (hx : F x = 0) : T x = x := by
    simp [T,step,min_grad hn x hx]
  have hdec (x) (hx : F x < d) : F (T x) ≤ F x := by
    have hm := hstep x (hx.le.trans hs.small)
    exact sub_nonneg.mp ((mul_nonneg (by positivity) (cost_nonneg F x)).trans hm)
  have hl (x) (hx : F x < d) : 0 ≤ S (F x) :=
    hs.gauge.zero.symm.trans_le (hs.gauge.mono ⟨le_rfl,hs.pos⟩ ⟨hn x,hx⟩ (hn x))
  refine ⟨T,L,d,hs.pos,h.smooth.continuous,continuous_id.sub
    ((show Continuous (fun _ : I → ℝ => τ) from continuous_const).smul h.grad_continuous),hn,hfix,hdec,?_,
    fun x hx => mul_nonneg (by positivity) (hl x hx),?_,?_⟩
  · intro x hx he
    rcases (hn x).eq_or_lt with hz|hz
    · exact hz.symm
    have ha : τ/2 * cost F x ≤ F x - F (T x) := hstep _ (hx.le.trans hs.small)
    rw [he,sub_self] at ha
    exact ((mul_pos (show 0 < τ/2 by positivity) (hs.positive x ⟨hz,hx⟩)).not_ge ha).elim
  · intro x hx
    rcases (hn x).eq_or_lt with hz|hz
    · simp [hfix x hz.symm]
    have ha := hstep x (hx.le.trans hs.small)
    have hb := hs.bound x hx (F (T x)) (hn _) (hdec x hx)
    have hp : 0 < Real.sqrt (cost F x) := Real.sqrt_pos.mpr (hs.positive x ⟨hz,hx⟩)
    refine (step_dist F hτ x).trans ?_
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = 2 * (τ/2 * cost F x) := by rw [mul_assoc,← sq,Real.sq_sqrt (cost_nonneg F x)]; ring
      _ ≤ 2 * (C * Real.sqrt (cost F x) * (S (F x) - S (F (T x)))) :=
        mul_le_mul_of_nonneg_left (ha.trans hb) (by norm_num)
      _ = _ := by unfold L; ring
  intro ε hε
  have hcp : 0 < 2*C+1 := by positivity
  obtain ⟨δ,hδ,hm⟩ := hs.gauge.small _ (div_pos hε hcp)
  refine ⟨min d δ,lt_min hs.pos hδ,?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := lt_min_iff.mp hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (hl x hx)) ((lt_div_iff₀' hcp).mp (hm _ ⟨hn x,hx'⟩))

end HodgePair.RealAlg

/- Extension to a globally continuous ambient map, including the cases
of an empty zero set or an identically vanishing polynomial. -/
namespace HodgePair.RealAlg
open Filter Set
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F L : E → ℝ} {T : E → E} {d : ℝ}

def Retracts {A : Type} [TopologicalSpace A] (X : Set A) : Prop :=
  ∃ (U : Set A) (r : A → A), Continuous r ∧ IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

lemma Descent.retracts (h : Descent F T L d) : Retracts {x | F x = 0} := by
  classical
  have hlim (x : E) : ∃ u, F x < d → Tendsto (fun n => T^[n] x) atTop (𝓝 u) := by
    by_cases hx : F x < d
    · obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (h.cauchy hx)
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun hp => (hx hp).elim⟩
  choose r hr using hlim
  let w (x) := max 0 (min 1 (2 - 3 * F x / d))
  have hw : Continuous w := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul h.valid).div_const d)))
  have h₁ (x) (hx : F x < d/3) : w x = 1 := by
    have ht : 3 * F x / d ≤ 1 := (div_le_iff₀ h.pos).mpr (by linarith)
    unfold w
    rw [min_eq_left (by linarith : 1 ≤ 2 - 3 * F x / d),max_eq_right zero_le_one]
  have hc : Continuous (fun x => w x • r x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : F x < d
    · exact hw.continuousAt.smul (h.continuous_limit hr hx)
    have hh : 2*d/3 < F x := by linarith [h.pos]
    refine (continuousAt_const (y := (0:E))).congr ?_
    filter_upwards [h.valid.continuousAt.eventually (lt_mem_nhds hh)] with y hy
    have ht : 2 ≤ 3 * F y / d := (le_div_iff₀ h.pos).mpr (by linarith)
    have hw₀ : w y = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))
    rw [hw₀,zero_smul]
  have hp := h.pos
  refine ⟨{x | F x < d/3},fun x => w x • r x,hc,isOpen_lt h.valid continuous_const,
    fun x hx => (show F x = 0 from hx).trans_lt (by positivity),?_,?_⟩
  · intro x hx
    change F x = 0 at hx
    change w x • r x = x
    rw [h₁ x (by linarith),one_smul]
    have ha := hr x (hx.trans_lt hp)
    simp only [Function.iterate_fixed (h.fix x hx)] at ha
    exact tendsto_nhds_unique ha tendsto_const_nhds
  intro x hx
  change F x < d/3 at hx
  change F (w x • r x) = 0
  rw [h₁ x hx,one_smul]
  exact h.target (by linarith : F x < d) (hr x (by linarith))

variable {I : Type} [Fintype I]

theorem PolyFn.retracts {f : (I → ℝ) → ℝ} (h : PolyFn f)
    (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x) : Retracts {x | f x = 0} := by
  by_cases hx : ∃ x, f x = 0
  · obtain ⟨x,hx⟩ := hx
    by_cases hy : ∃ y, 0 < f y
    · obtain ⟨y,hy⟩ := hy
      obtain ⟨T,L,d,hd⟩ := h.descent hk hn hx hy
      exact hd.retracts
    exact ⟨univ,id,continuous_id,isOpen_univ,subset_univ _,fun _ _ => rfl,
      fun z _ => le_antisymm (le_of_not_gt (fun hz => hy ⟨z,hz⟩)) (hn z)⟩
  exact ⟨∅,id,continuous_id,isOpen_empty,fun z hz => (hx ⟨z,hz⟩).elim,
    fun _ _ => rfl,fun _ hy => hy.elim⟩

end HodgePair.RealAlg

/- Real coordinates and complex polynomial expressions. -/
noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I J : Type}

def pack (v : I × Bool → ℝ) (i : I) : ℂ := ⟨v (i,true),v (i,false)⟩
def unpack (x : I → ℂ) (a : I × Bool) := if a.2 then (x a.1).re else (x a.1).im

lemma continuous_pack : Continuous (pack (I := I)) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun v : I × Bool → ℝ => (v (i,true),v (i,false))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact Complex.equivRealProdCLM.symm.continuous.comp hc

lemma continuous_unpack : Continuous (unpack (I := I)) := by
  apply continuous_pi
  rintro ⟨i,b⟩
  cases b
  · exact Complex.continuous_im.comp (continuous_apply i)
  exact Complex.continuous_re.comp (continuous_apply i)

@[simp] lemma pack_unpack (x : I → ℂ) : pack (unpack x) = x := by
  funext i
  rfl

lemma Retracts.transfer {X : Set (I → ℂ)} (h : Retracts (pack ⁻¹' X)) : Retracts X := by
  obtain ⟨U,r,hc,ho,hs,h₁,h₂⟩ := h
  have ha (x) (hx : x ∈ X) : unpack x ∈ pack ⁻¹' X := by simpa
  refine ⟨unpack ⁻¹' U,fun x => pack (r (unpack x)),
    continuous_pack.comp (hc.comp continuous_unpack),ho.preimage continuous_unpack,
    fun x hx => hs (ha x hx),fun x hx => ?_,fun x hx => h₂ _ hx⟩
  simp only [h₁ _ (ha x hx),pack_unpack]

variable [Fintype I]

def CPoly (p : (I → ℝ) → ℂ) :=
  (PolyFn fun x => (p x).re) ∧ PolyFn fun x => (p x).im

namespace CPoly

variable {p q : (I → ℝ) → ℂ}

lemma const (c : ℂ) : CPoly (I := I) fun _ => c := ⟨.const _,.const _⟩

lemma packed (i : I) : CPoly (fun v : I × Bool → ℝ => pack v i) :=
  ⟨.coord (i,true),.coord (i,false)⟩

lemma conj (hp : CPoly p) : CPoly fun x => star (p x) := ⟨hp.1,hp.2.neg⟩

lemma add (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x + q x :=
  ⟨hp.1.add hq.1,hp.2.add hq.2⟩

lemma sub (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x - q x :=
  ⟨hp.1.sub hq.1,hp.2.sub hq.2⟩

lemma mul (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x * q x :=
  ⟨(hp.1.mul hq.1).sub (hp.2.mul hq.2),(hp.1.mul hq.2).add (hp.2.mul hq.1)⟩

lemma sq (hp : CPoly p) : PolyFn fun x => Complex.normSq (p x) :=
  (hp.1.mul hp.1).add (hp.2.mul hp.2)

lemma sum {r : J → (I → ℝ) → ℂ} (s : Finset J) (h : ∀ j ∈ s, CPoly (r j)) :
    CPoly fun x => ∑ j ∈ s, r j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

lemma eval {z : (I → ℝ) → J → ℂ} (h : ∀ j, CPoly (fun x => z x j))
    (p : MvPolynomial J ℂ) : CPoly fun x => MvPolynomial.eval (z x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (h j)

end CPoly
end HodgePair.RealAlg
end

/- Packaging a finite system of real or complex polynomial equations
as the zero set of a single nonnegative real polynomial. -/
noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {P Q : (I → ℝ) → Prop}

def Penalty (P : (I → ℝ) → Prop) : Prop :=
  ∃ f : (I → ℝ) → ℝ, PolyFn f ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, f x = 0 ↔ P x

lemma CPoly.penalty {p : (I → ℝ) → ℂ} (h : CPoly p) : Penalty (fun x => p x = 0) :=
  ⟨_,h.sq,fun _ => Complex.normSq_nonneg _,fun _ => Complex.normSq_eq_zero⟩

lemma Penalty.both (h : Penalty P) (k : Penalty Q) : Penalty (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,hn,he⟩ := h
  obtain ⟨g,hg,hm,hh⟩ := k
  exact ⟨_,hf.add hg,fun x => add_nonneg (hn x) (hm x),fun x =>
    (add_eq_zero_iff_of_nonneg (hn x) (hm x)).trans (and_congr (he x) (hh x))⟩

lemma Penalty.all {J : Type} [Fintype J] {R : (I → ℝ) → J → Prop}
    (h : ∀ j, Penalty fun x => R x j) : Penalty (fun x => ∀ j, R x j) := by
  choose f hf hn he using h
  refine ⟨fun x => ∑ j, f j x,PolyFn.sum _ fun j _ => hf j,
    fun x => Finset.sum_nonneg fun j _ => hn j x,fun x => ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j x)]
  simp only [Finset.mem_univ,forall_const,he]

lemma Penalty.finite {J : Type} (s : Finset J) {R : (I → ℝ) → J → Prop}
    (h : ∀ j ∈ s, Penalty fun x => R x j) : Penalty (fun x => ∀ j ∈ s, R x j) := by
  classical
  simpa only [Subtype.forall] using
    (Penalty.all (R := fun x (j : s) => R x j.val) (fun j => h j j.prop))

lemma Penalty.sphere (h : Penalty P) :
    Retracts {x : I → ℝ | (∑ i, x i ^ 2) = 1 ∧ P x} := by
  obtain ⟨f,hf,hn,he⟩ := h
  let r (x : I → ℝ) := (∑ i, x i ^ 2) - 1
  have hr : PolyFn r := (PolyFn.sum (r := fun i (x : I → ℝ) => x i ^ 2)
    Finset.univ (fun i _ => (PolyFn.coord i).pow 2)).sub (.const 1)
  let F (x : I → ℝ) := r x ^ 2 + f x
  have hh : PolyFn F := (hr.pow 2).add hf
  have hc : IsCompact {x | F x ≤ 1} := by
    refine (isCompact_closedBall (0 : I → ℝ) 2).of_isClosed_subset
      (isClosed_le hh.smooth.continuous continuous_const) ?_
    intro x hx
    have h₂ : (∑ i, x i ^ 2) ≤ 2 := by
      change ((∑ i, x i ^ 2) - 1)^2 + f x ≤ 1 at hx
      nlinarith [hn x,sq_nonneg ((∑ i, x i ^ 2)-2)]
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have h₃ := Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  have ht : {x : I → ℝ | (∑ i, x i ^ 2) = 1 ∧ P x} = {x | F x = 0} := by
    ext x
    simp only [mem_ofPred_eq,F,add_eq_zero_iff_of_nonneg (sq_nonneg _) (hn x),
      sq_eq_zero_iff,r,sub_eq_zero,he]
  rw [ht]
  exact hh.retracts hc (fun x => add_nonneg (sq_nonneg _) (hn x))

end HodgePair.RealAlg
end

/-
# Equations for a projective algebraic set in projector coordinates

Each nonzero column must represent the matrix itself. Clear the column
norm squared in this condition so it is automatic on zero columns.
Impose the homogeneous equations even on zero columns and a single
unit-sphere equation to exclude the zero matrix.
-/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture
open HodgeRelDeRham.Aux (sum_mul_star_ne_zero projPt_eq_iff)
open HodgeRelDeRham.Aux (eval_smul)
open Set
variable {n : ℕ}

abbrev Coord (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Forms (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

def col (x : HSpace n) (j : Fin (n+1)) := fun i => x (i,j)

def energy {I : Type} [Fintype I] (v : I → ℂ) := ∑ i, v i * star (v i)

def residual (x : HSpace n) (j : Fin (n+1)) (a : Coord n) :=
  x a * energy (col x j) - col x j a.1 * star (col x j a.2)

lemma finitely_many (S : Set (Forms n)) :
    ∃ T : Finset (Forms n), ↑T ⊆ S ∧
      ∀ z, (∀ p ∈ T, MvPolynomial.eval z p = 0) → ∀ p ∈ S, MvPolynomial.eval z p = 0 := by
  have hfg : (Ideal.span S).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨T,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Forms n) S).mp hfg
  refine ⟨T,ht,?_⟩
  intro z hz
  have hh : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval z) := by
    rw [show Ideal.span S = Ideal.span (↑T : Set (Forms n)) from he]
    exact Ideal.span_le.mpr fun p hp => hz p hp
  exact fun _ hp => hh (Ideal.subset_span hp)

lemma energy_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : energy (projPt z) = 1 := by
  let D := ∑ i, z i * star (z i)
  have hd : D ≠ 0 := sum_mul_star_ne_zero hz
  have he (a : Coord n) : projPt z a * star (projPt z a) =
      z a.1 * star (z a.1) * (z a.2 * star (z a.2)) / (D * star D) := by
    change z a.1 * star (z a.2) / D * star (z a.1 * star (z a.2) / D) = _
    rw [star_div₀,star_mul,star_star,div_mul_div_comm]
    ring
  unfold energy
  simp_rw [he]
  rw [← Finset.sum_div,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  have hstar : star D = D := by
    unfold D
    simp only [star_sum,star_mul,star_star]
  change D * D / (D * star D) = _
  rw [hstar,div_self (mul_ne_zero hd hd)]

lemma col_proj (z : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    ∃ c : ℂ, col (projPt z) j = c • z := by
  refine ⟨star (z j) / energy z,?_⟩
  funext i
  simp only [col,projPt,Pi.smul_apply,smul_eq_mul,energy]
  ring

lemma residual_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (j : Fin (n+1)) (a : Coord n) :
    residual (projPt z) j a = 0 := by
  unfold residual
  by_cases hc : col (projPt z) j = 0
  · simp [hc,energy]
  obtain ⟨c,he⟩ := col_proj z j
  have hne : c ≠ 0 := fun h => hc (by rw [he,h,zero_smul])
  have hp := (projPt_eq_iff hc hz).mpr ⟨c,hne,fun i => by rw [he]; rfl⟩
  have hq := congrFun hp a
  change col (projPt z) j a.1 * star (col (projPt z) j a.2) / energy (col (projPt z) j)
    = projPt z a at hq
  exact sub_eq_zero.mpr ((div_eq_iff (sum_mul_star_ne_zero hc)).mp hq).symm

theorem column_test {X : Set (HSpace n)} (h : ProjAlg n X) :
    ∃ T : Finset (Forms n), ∀ x, x ∈ X ↔ energy x = 1 ∧
      (∀ j a, residual x j a = 0) ∧
      ∀ j, ∀ p ∈ T, MvPolynomial.eval (col x j) p = 0 := by
  obtain ⟨S,hom,mem⟩ := h
  obtain ⟨T,ht,he⟩ := finitely_many S
  refine ⟨T,fun x => ?_⟩
  rw [mem]
  constructor
  · rintro ⟨z,hz,rfl,hp⟩
    refine ⟨energy_proj hz,residual_proj hz,fun j p hpt => ?_⟩
    obtain ⟨c,hc⟩ := col_proj z j
    obtain ⟨d,hd⟩ := hom p (ht hpt)
    rw [hc,eval_smul hd,hp p (ht hpt),mul_zero]
  rintro ⟨hs,hr,hp⟩
  have hn : ∃ j, col x j ≠ 0 := by
    by_contra! h₀
    have hx : x = 0 := funext fun a => congrFun (h₀ a.2) a.1
    simp [hx,energy] at hs
  obtain ⟨j,hj⟩ := hn
  refine ⟨col x j,hj,?_,he _ (hp j)⟩
  funext a
  exact (div_eq_iff (sum_mul_star_ne_zero hj)).mpr (sub_eq_zero.mp (hr j a)).symm

end HodgePair.Rel
end

/- Application to all projective algebraic pairs. -/
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture
open HodgePair.RealAlg
open Set
variable {n : ℕ}

lemma unit_coordinate (v : Coord n × Bool → ℝ) :
    energy (pack v) = 1 ↔ (∑ i, v i ^ 2) = 1 := by
  have he : energy (pack v) = ((∑ i, v i ^ 2 : ℝ) : ℂ) := by
    unfold energy
    rw [Fintype.sum_prod_type (fun i : Coord n × Bool => v i ^ 2),Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,Complex.star_def,Complex.mul_conj]
    simp only [Complex.normSq_apply,pack,sq]
  rw [he,Complex.ofReal_eq_one]

lemma residual_poly (j : Fin (n+1)) (a : Coord n) :
    CPoly (fun v : Coord n × Bool → ℝ => residual (pack v) j a) := by
  have hc (i : Fin (n+1)) : CPoly (fun v : Coord n × Bool → ℝ => col (pack v) j i) :=
    CPoly.packed (i,j)
  have he : CPoly (fun v : Coord n × Bool → ℝ => energy (col (pack v) j)) :=
    CPoly.sum _ fun i _ => (hc i).mul (hc i).conj
  exact ((CPoly.packed a).mul he).sub ((hc a.1).mul (hc a.2).conj)

theorem projector_retracts {X : Set (HSpace n)} (h : ProjAlg n X) :
    HasRetraction X := by
  obtain ⟨T,ht⟩ := column_test h
  let P (v : Coord n × Bool → ℝ) :=
    (∀ j a, residual (pack v) j a = 0) ∧
      ∀ j, ∀ p ∈ T, MvPolynomial.eval (col (pack v) j) p = 0
  have hp : Penalty P := by
    apply Penalty.both
    · exact Penalty.all (fun j => Penalty.all (fun a => (residual_poly j a).penalty))
    refine Penalty.all (fun j => Penalty.finite T (fun p _ => ?_))
    exact (CPoly.eval (z := fun v : Coord n × Bool → ℝ => col (pack v) j)
      (fun i => CPoly.packed (i,j)) p).penalty
  have he : pack ⁻¹' X = {v | (∑ i, v i ^ 2) = 1 ∧ P v} := by
    ext v
    rw [mem_preimage,ht,unit_coordinate]
    rfl
  have hx : Retracts (pack ⁻¹' X) := by rw [he]; exact hp.sphere
  obtain ⟨U,r,hc,ho,hs,hf,hr⟩ := hx.transfer
  exact ⟨U,⟨r,hc⟩,ho,hs,hf,hr⟩


theorem relative_comparison : HodgeRelDeRham.Aux.RelCompProp :=
  comparison (fun _ _ => projector_retracts)

end HodgePair.Rel


namespace HodgeRelDeRham.BottTu

open OMA.S_wp_hodge_conjecture OMA.FineHodge HodgeRelDeRham.Aux
open MeasureTheory Set Filter
open scoped BigOperators Classical Topology

noncomputable section

/- =========================================================================
   PART 3: SMOOTH PARTITION OF UNITY ON HSpace n AROUND COMPACT X
   ========================================================================= -/

private def normSqH {n : ℕ} (v : HSpace n) : ℝ :=
  ∑ ij : Fin (n + 1) × Fin (n + 1), Complex.normSq (v ij)

private lemma normSqH_nonneg {n : ℕ} (v : HSpace n) : 0 ≤ normSqH v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma norm_sq_le_normSqH {n : ℕ} (v : HSpace n) : ‖v‖ ^ 2 ≤ normSqH v := by
  have h0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hle : ‖v‖ ≤ Real.sqrt (normSqH v) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro ij
    have h1 : ‖v ij‖ ^ 2 ≤ normSqH v := by
      have hmem : ij ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) := Finset.mem_univ ij
      have hsingle : Complex.normSq (v ij) ≤ normSqH v :=
        Finset.single_le_sum (f := fun p => Complex.normSq (v p))
          (fun p _ => Complex.normSq_nonneg (v p)) hmem
      rwa [Complex.normSq_eq_norm_sq] at hsingle
    exact Real.le_sqrt_of_sq_le h1
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (normSqH v)) ^ 2 :=
        pow_le_pow_left₀ h0 hle 2
    _ = normSqH v := Real.sq_sqrt (normSqH_nonneg v)

private lemma normSqH_le_card_mul_norm_sq {n : ℕ} (v : HSpace n) :
    normSqH v ≤ ((Fintype.card (Fin (n + 1) × Fin (n + 1)) : ℕ) : ℝ) * ‖v‖ ^ 2 := by
  unfold normSqH
  calc ∑ ij : Fin (n + 1) × Fin (n + 1), Complex.normSq (v ij)
      ≤ ∑ _ij : Fin (n + 1) × Fin (n + 1), ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun ij _ => ?_
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v ij) 2
    _ = ((Fintype.card (Fin (n + 1) × Fin (n + 1)) : ℕ) : ℝ) * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma contDiff_normSqH_sub {n : ℕ} (x₀ : HSpace n) :
    ContDiff ℝ CInf (fun y : HSpace n => normSqH (y - x₀)) := by
  have hcoord : ∀ ij : Fin (n + 1) × Fin (n + 1),
      ContDiff ℝ CInf (fun y : HSpace n => Complex.normSq ((y - x₀) ij)) := by
    intro ij
    have hproj : ContDiff ℝ CInf (fun y : HSpace n => (y - x₀) ij) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) × Fin (n + 1) => ℂ) ij).contDiff.comp
        (contDiff_id.sub contDiff_const)
    have hre : ContDiff ℝ CInf (fun y : HSpace n => ((y - x₀) ij).re) :=
      Complex.reCLM.contDiff.comp hproj
    have him : ContDiff ℝ CInf (fun y : HSpace n => ((y - x₀) ij).im) :=
      Complex.imCLM.contDiff.comp hproj
    have heq : (fun y : HSpace n => Complex.normSq ((y - x₀) ij)) =
        fun y => ((y - x₀) ij).re * ((y - x₀) ij).re + ((y - x₀) ij).im * ((y - x₀) ij).im := by
      funext y; simp [Complex.normSq_apply]
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  exact ContDiff.sum fun ij _ => hcoord ij

private def smoothBallBump {n : ℕ} (x₀ : HSpace n) (a b : ℝ) (y : HSpace n) : ℝ :=
  Real.smoothTransition ((b ^ 2 - normSqH (y - x₀)) / (b ^ 2 - a ^ 2))

private lemma smoothBallBump_contDiff {n : ℕ} (x₀ : HSpace n) (a b : ℝ) :
    ContDiff ℝ CInf (smoothBallBump x₀ a b) := by
  unfold smoothBallBump
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_normSqH_sub x₀)).div_const (b ^ 2 - a ^ 2))

private lemma smoothBallBump_nonneg {n : ℕ} (x₀ : HSpace n) (a b : ℝ) (y : HSpace n) :
    0 ≤ smoothBallBump x₀ a b y :=
  Real.smoothTransition.nonneg _

private lemma smoothBallBump_eq_one {n : ℕ} (x₀ : HSpace n) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {y : HSpace n} (hy : normSqH (y - x₀) ≤ a ^ 2) :
    smoothBallBump x₀ a b y = 1 := by
  unfold smoothBallBump
  apply Real.smoothTransition.one_of_one_le
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [le_div_iff₀ hden]
  linarith

private lemma smoothBallBump_ne_zero_imp {n : ℕ} (x₀ : HSpace n) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {y : HSpace n} (hy : smoothBallBump x₀ a b y ≠ 0) :
    dist y x₀ < b := by
  have hpos : 0 < (b ^ 2 - normSqH (y - x₀)) / (b ^ 2 - a ^ 2) := by
    by_contra hle
    exact hy (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hle))
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hnum : 0 < b ^ 2 - normSqH (y - x₀) := (div_pos_iff_of_pos_right hden).mp hpos
  have hsq : ‖y - x₀‖ ^ 2 < b ^ 2 := lt_of_le_of_lt (norm_sq_le_normSqH (y - x₀)) (by linarith)
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (y - x₀)]

private lemma exists_good_pou {n : ℕ} {X : Set (HSpace n)} (hXc : IsCompact X)
    {r : ℝ} (hr : 0 < r) :
    ∃ (M : ℕ) (pts : Fin M → HSpace n) (ρ : Fin M → HSpace n → ℝ) (W₁ : Set (HSpace n)),
      (∀ i, pts i ∈ X) ∧
      IsOpen W₁ ∧ X ⊆ W₁ ∧
      (∀ i, ContDiff ℝ CInf (ρ i)) ∧
      (∀ y ∈ W₁, ∑ i : Fin M, ρ i y = 1) ∧
      (∀ i y, ρ i y ≠ 0 → dist y (pts i) < r / 4) ∧
      (∀ y ∈ X, ∃ i : Fin M, dist y (pts i) < r / 8) := by
  let C : ℝ := ((Fintype.card (Fin (n + 1) × Fin (n + 1)) : ℕ) : ℝ)
  have hCpos : 0 < C := by
    have : 0 < Fintype.card (Fin (n + 1) × Fin (n + 1)) := Fintype.card_pos
    exact Nat.cast_pos.mpr this
  let δ : ℝ := r / (8 * (Real.sqrt C + 1))
  have hδpos : 0 < δ := div_pos hr (mul_pos (by norm_num) (by linarith [Real.sqrt_nonneg C]))
  have hδlt : δ < r / 8 := by
    have h1 : 1 < Real.sqrt C + 1 := by linarith [Real.sqrt_pos.mpr hCpos]
    unfold δ
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) (by linarith [Real.sqrt_nonneg C])) (by norm_num)]
    nlinarith
  have hcov : X ⊆ ⋃ x ∈ X, Metric.ball x δ := fun x hx =>
    Set.mem_biUnion hx (Metric.mem_ball_self hδpos)
  obtain ⟨Fset, hFX, hFfin, hFcov⟩ := hXc.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hcov
  let F : Finset (HSpace n) := hFfin.toFinset
  let e : Fin F.card ≃ F := F.equivFin.symm
  let M : ℕ := F.card
  let pts : Fin M → HSpace n := fun i => (e i).val
  have hptsX : ∀ i, pts i ∈ X := fun i => hFX (hFfin.mem_toFinset.mp (e i).property)
  let a : ℝ := r / 8
  let b : ℝ := r / 4
  have ha0 : 0 ≤ a := by unfold a; linarith
  have hab : a < b := by unfold a b; linarith
  let ψ : Fin M → HSpace n → ℝ := fun i => smoothBallBump (pts i) a b
  let S : HSpace n → ℝ := fun y => ∑ i : Fin M, ψ i y
  have hS_sm : ContDiff ℝ CInf S := ContDiff.sum fun i _ => smoothBallBump_contDiff (pts i) a b
  let χ : HSpace n → ℝ := fun y => Real.smoothTransition (4 * S y - 1)
  have hχ_sm : ContDiff ℝ CInf χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hS_sm).sub contDiff_const)
  let ρ : Fin M → HSpace n → ℝ := fun i y => if S y ≤ 1 / 8 then 0 else χ y * ψ i y / S y
  let W₁ : Set (HSpace n) := {y | (1 : ℝ) / 2 < S y}
  have hW₁_open : IsOpen W₁ := isOpen_lt continuous_const hS_sm.continuous
  have hX_near : ∀ y ∈ X, ∃ i : Fin M, dist y (pts i) < δ := by
    intro y hy
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hFcov hy)
    have hxFin : x ∈ F := hFfin.mem_toFinset.mpr hxF
    refine ⟨e.symm ⟨x, hxFin⟩, ?_⟩
    have hpt : pts (e.symm ⟨x, hxFin⟩) = x := by
      change (e (e.symm ⟨x, hxFin⟩)).val = x
      simp
    rw [hpt]
    exact Metric.mem_ball.mp hyx
  have hXW₁ : X ⊆ W₁ := by
    intro y hy
    obtain ⟨i, hi⟩ := hX_near y hy
    have hnsq : normSqH (y - pts i) ≤ a ^ 2 := by
      have h1 := normSqH_le_card_mul_norm_sq (y - pts i)
      have hnorm : ‖y - pts i‖ ≤ δ := le_of_lt (by simpa [dist_eq_norm] using hi)
      have h2 : C * ‖y - pts i‖ ^ 2 ≤ C * δ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (le_of_lt hCpos)
      have hCδ : Real.sqrt C * δ ≤ a := by
        unfold a δ
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (by linarith [Real.sqrt_nonneg C]))
          (by norm_num)]
        nlinarith [Real.sqrt_nonneg C]
      have h3 : C * δ ^ 2 ≤ a ^ 2 := by
        calc C * δ ^ 2 = (Real.sqrt C * δ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (le_of_lt hCpos)]
          _ ≤ a ^ 2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hδpos)) hCδ 2
      exact le_trans h1 (le_trans h2 h3)
    have hψ1 : ψ i y = 1 := smoothBallBump_eq_one (pts i) ha0 hab hnsq
    have hSge : 1 ≤ S y := by
      have := Finset.single_le_sum (f := fun j => ψ j y)
        (fun j _ => smoothBallBump_nonneg (pts j) a b y) (Finset.mem_univ i)
      linarith
    change (1 : ℝ) / 2 < S y
    linarith
  have hρ_sm : ∀ i, ContDiff ℝ CInf (ρ i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hSy : S y < 1 / 4
    · have hU : IsOpen {z | S z < 1 / 4} := isOpen_lt hS_sm.continuous continuous_const
      have hev : ρ i =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds hSy] with z hz
        unfold ρ
        split_ifs with hle
        · rfl
        · have hχ0 : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          simp [hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hgt : (1 : ℝ) / 8 < S y := by linarith
      have hU : IsOpen {z | (1 : ℝ) / 8 < S z} := isOpen_lt continuous_const hS_sm.continuous
      have hev : ρ i =ᶠ[𝓝 y] (fun z => χ z * ψ i z / S z) := by
        filter_upwards [hU.mem_nhds hgt] with z hz
        unfold ρ
        rw [if_neg (not_le_of_gt hz)]
      have hdiv : ContDiffAt ℝ CInf (fun z => χ z * ψ i z / S z) y :=
        (hχ_sm.contDiffAt.mul (smoothBallBump_contDiff (pts i) a b).contDiffAt).div
          hS_sm.contDiffAt (by linarith)
      exact hdiv.congr_of_eventuallyEq hev
  refine ⟨M, pts, ρ, W₁, hptsX, hW₁_open, hXW₁, hρ_sm, ?_, ?_, ?_⟩
  · intro y hy
    have hSy : (1 : ℝ) / 2 < S y := hy
    have hχ1 : χ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hne : S y ≠ 0 := by linarith
    calc ∑ i : Fin M, ρ i y
        = ∑ i : Fin M, ψ i y / S y := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold ρ
          rw [if_neg (by linarith), hχ1, one_mul]
      _ = (∑ i : Fin M, ψ i y) / S y := (Finset.sum_div _ _ _).symm
      _ = S y / S y := rfl
      _ = 1 := div_self hne
  · intro i y hne
    have hψne : ψ i y ≠ 0 := by
      intro h0
      apply hne
      unfold ρ
      split_ifs <;> simp [h0]
    exact smoothBallBump_ne_zero_imp (pts i) ha0 hab hψne
  · intro y hy
    obtain ⟨i, hi⟩ := hX_near y hy
    exact ⟨i, lt_trans hi hδlt⟩

/- =========================================================================
   PART 4: RECURSIVE BOTT-TU DIFFERENTIAL FORMS VIA extDeriv
   ========================================================================= -/

private lemma contDiff_extDeriv {n q : ℕ} {ω : AmbientForm (HSpace n) q}
    (hω : ContDiff ℝ CInf ω) : ContDiff ℝ CInf (extDeriv ω) := by
  have heq : extDeriv ω = fun x =>
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ (fderiv ℝ ω x) := rfl
  rw [heq]
  have hfd : ContDiff ℝ CInf (fderiv ℝ ω) :=
    hω.fderiv_right (m := CInf) (by simp [CInf])
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ).contDiff.comp hfd

private lemma contDiff_ofReal_smul_form {n q : ℕ} {f : HSpace n → ℝ}
    {ω : AmbientForm (HSpace n) q} (hf : ContDiff ℝ CInf f) (hω : ContDiff ℝ CInf ω) :
    ContDiff ℝ CInf (fun x => (f x : ℂ) • ω x) :=
  (Complex.ofRealCLM.contDiff.comp hf).smul hω

private lemma constOfIsEmpty_zero {n : ℕ} :
    ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (0 : ℂ) = 0 := by
  ext v; simp

private lemma extDeriv_const_zero {n q : ℕ} (x : HSpace n) :
    extDeriv (fun _ : HSpace n => (0 : HSpace n [⋀^Fin q]→L[ℝ] ℂ)) x = 0 := by
  ext v
  rw [extDeriv_apply (differentiableAt_const _)]
  simp

private def btForm {n M d : ℕ} (ρ : Fin M → HSpace n → ℝ)
    (α : (Fin (d + 2) → Fin M) → ℂ) :
    (q m : ℕ) → (m + q = d + 1) → (Fin m → Fin M) → AmbientForm (HSpace n) q
  | 0, m, hm, I => fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0)
        (∑ j : Fin M, (ρ j x : ℂ) * α ((Fin.cons (α := fun _ => Fin M) j I) ∘ Fin.cast (by omega)))
  | q + 1, m, hm, I => fun x =>
      ∑ j : Fin M, (ρ j x : ℂ) •
        extDeriv (btForm ρ α q (m + 1) (by omega) (Fin.cons (α := fun _ => Fin M) j I)) x

private lemma btForm_contDiff {n M d : ℕ} {ρ : Fin M → HSpace n → ℝ}
    (hρ : ∀ j, ContDiff ℝ CInf (ρ j)) (α : (Fin (d + 2) → Fin M) → ℂ) :
    ∀ (q m : ℕ) (hm : m + q = d + 1) (I : Fin m → Fin M),
      ContDiff ℝ CInf (btForm ρ α q m hm I)
  | 0, m, hm, I => by
      have hsc : ContDiff ℝ CInf (fun x : HSpace n =>
          ∑ j : Fin M, (ρ j x : ℂ) * α ((Fin.cons (α := fun _ => Fin M) j I) ∘ Fin.cast (by omega))) :=
        ContDiff.sum fun j _ => (Complex.ofRealCLM.contDiff.comp (hρ j)).mul contDiff_const
      exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (HSpace n) ℂ (Fin 0)).toContinuousLinearMap.contDiff.comp hsc
  | q + 1, m, hm, I => by
      refine ContDiff.sum fun j _ => ?_
      exact contDiff_ofReal_smul_form (hρ j)
        (contDiff_extDeriv (btForm_contDiff hρ α q (m + 1) (by omega)
          (Fin.cons (α := fun _ => Fin M) j I)))

private lemma btForm_eq_zero_on_open {n M d : ℕ} {ρ : Fin M → HSpace n → ℝ}
    {α : (Fin (d + 2) → Fin M) → ℂ} {V : Set (HSpace n)} (hV : IsOpen V)
    (hvan : ∀ y ∈ V, ∀ j : Fin M, ρ j y ≠ 0 → ∀ J : Fin (d + 2) → Fin M, J 0 = j → α J = 0) :
    ∀ (q m : ℕ) (hm : m + q = d + 1) (I : Fin m → Fin M) (y : HSpace n),
      y ∈ V → btForm ρ α q m hm I y = 0
  | 0, m, hm, I, y, hy => by
      unfold btForm
      have hsum : (∑ j : Fin M, (ρ j y : ℂ) *
          α ((Fin.cons (α := fun _ => Fin M) j I) ∘ Fin.cast (by omega))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hρj : ρ j y = 0
        · simp [hρj]
        · have hα0 : α ((Fin.cons (α := fun _ => Fin M) j I) ∘ Fin.cast (by omega)) = 0 :=
            hvan y hy j hρj _ rfl
          simp [hα0]
      rw [hsum, constOfIsEmpty_zero]
  | q + 1, m, hm, I, y, hy => by
      unfold btForm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : btForm ρ α q (m + 1) (by omega)
          (Fin.cons (α := fun _ => Fin M) j I) =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [hV.mem_nhds hy] with z hz
        exact btForm_eq_zero_on_open hV hvan q (m + 1) (by omega)
          (Fin.cons (α := fun _ => Fin M) j I) z hz
      have hde : extDeriv (btForm ρ α q (m + 1) (by omega)
          (Fin.cons (α := fun _ => Fin M) j I)) y = 0 := by
        rw [hev.extDeriv_eq]
        exact extDeriv_const_zero y
      rw [hde, smul_zero]

private lemma extDeriv_csmul {n q : ℕ} (c : ℂ) (ω : AmbientForm (HSpace n) q) {x : HSpace n}
    (hω : DifferentiableAt ℝ ω x) :
    extDeriv (fun y => c • ω y) x = c • extDeriv ω x := by
  ext v
  have hsm : DifferentiableAt ℝ (fun y => c • ω y) x := hω.const_smul c
  rw [extDeriv_apply hsm]
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [extDeriv_apply hω, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fun y => ω y (i.removeNth v)) x :=
    (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ (i.removeNth v)).differentiableAt.comp x hω
  have h2 : fderiv ℝ (fun y => c • ω y (i.removeNth v)) x =
      c • fderiv ℝ (fun y => ω y (i.removeNth v)) x := fderiv_const_smul hd c
  rw [h2, smul_apply]
  simp only [smul_eq_mul, zsmul_eq_mul]
  ring

private lemma extDeriv_finset_sum_csmul {n q : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (ω : ι → AmbientForm (HSpace n) q) {x : HSpace n}
    (hω : ∀ i ∈ s, DifferentiableAt ℝ (ω i) x) :
    extDeriv (fun y => ∑ i ∈ s, c i • ω i y) x = ∑ i ∈ s, c i • extDeriv (ω i) x := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sum_empty] using extDeriv_const_zero (q := q) x
  | cons a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (fun y => c a • ω a y) x :=
      (hω a (Finset.mem_cons_self a s)).const_smul (c a)
    have hs_diff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, c i • ω i y) x := by
      have : (fun y => ∑ i ∈ s, c i • ω i y) = ∑ i ∈ s, (fun y => c i • ω i y) := by
        ext y v; simp
      rw [this]
      exact DifferentiableAt.sum fun i hi =>
        (hω i (Finset.mem_cons_of_mem hi)).const_smul (c i)
    have hfun : (fun y => ∑ i ∈ s.cons a ha, c i • ω i y) =
        fun y => (c a • ω a y) + ∑ i ∈ s, c i • ω i y := by
      funext y; exact Finset.sum_cons ha
    rw [hfun, extDeriv_fun_add ha_diff hs_diff, Finset.sum_cons ha,
      ih (fun i hi => hω i (Finset.mem_cons_of_mem hi)),
      extDeriv_csmul (c a) (ω a) (hω a (Finset.mem_cons_self a s))]

private lemma fin_cons_comp_succAbove {M m : ℕ} (j : Fin M) (J : Fin (m + 1) → Fin M)
    (a : Fin (m + 1)) :
    Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove) =
      (Fin.cons (α := fun _ => Fin M) j J) ∘ a.succ.succAbove := by
  funext t
  refine Fin.cases ?_ (fun r => ?_) t
  · change j = Fin.cons (α := fun _ => Fin M) j J (a.succ.succAbove 0)
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.castSucc_zero]; exact Fin.succ_pos a)]
    rfl
  · change J (a.succAbove r) = Fin.cons (α := fun _ => Fin M) j J (a.succ.succAbove r.succ)
    rw [Fin.succ_succAbove_succ]
    rfl

private lemma btForm_cech_and_closed {n M d : ℕ} {pts : Fin M → HSpace n}
    {ρ : Fin M → HSpace n → ℝ} {W₁ : Set (HSpace n)} {r : ℝ}
    (hW₁ : IsOpen W₁)
    (hρ_sm : ∀ i, ContDiff ℝ CInf (ρ i))
    (hρ_sum : ∀ y ∈ W₁, ∑ i : Fin M, ρ i y = 1)
    (hρ_supp : ∀ i y, ρ i y ≠ 0 → dist y (pts i) < r / 4)
    {α : (Fin (d + 2) → Fin M) → ℂ}
    (hα_cocycle : ∀ J : Fin (d + 3) → Fin M,
      (∀ a b, dist (pts (J a)) (pts (J b)) < r) →
      ∑ a : Fin (d + 3), ((-1 : ℂ) ^ a.val) * α (J ∘ a.succAbove) = 0) :
    ∀ (q m : ℕ) (hm : m + q = d + 1),
      (∀ (J : Fin (m + 1) → Fin M) (y : HSpace n),
        y ∈ W₁ → (∀ a, dist y (pts (J a)) < r / 4) →
        (match q, m, hm, J with
        | 0, m, hm, J =>
            ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
              btForm ρ α 0 m hm (J ∘ a.succAbove) y =
            ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0)
              (α (J ∘ Fin.cast (by omega)))
        | q' + 1, m, hm, J =>
            ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
              btForm ρ α (q' + 1) m hm (J ∘ a.succAbove) y =
            extDeriv (btForm ρ α q' (m + 1) (by omega) J) y)) ∧
      (∀ (J : Fin (m + 1) → Fin M) (y : HSpace n),
        y ∈ W₁ → (∀ a, dist y (pts (J a)) < r / 4) →
        ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
          extDeriv (btForm ρ α q m hm (J ∘ a.succAbove)) y = 0) := by
  intro q
  induction q with
  | zero =>
    intro m hm
    have h1 : ∀ (J : Fin (m + 1) → Fin M) (y : HSpace n),
        y ∈ W₁ → (∀ a, dist y (pts (J a)) < r / 4) →
        ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
          btForm ρ α 0 m hm (J ∘ a.succAbove) y =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0)
          (α (J ∘ Fin.cast (by omega))) := by
      intro J y hyW hyJ
      have hmd : m = d + 1 := by omega
      subst hmd
      ext v
      simp only [btForm, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.constOfIsEmpty_apply, smul_eq_mul]
      calc ∑ a : Fin (d + 2), (-1 : ℂ) ^ a.val *
            ∑ j : Fin M, (ρ j y : ℂ) *
              α ((Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove)) ∘ Fin.cast rfl)
          = ∑ j : Fin M, (ρ j y : ℂ) *
              ∑ a : Fin (d + 2), (-1 : ℂ) ^ a.val *
                α (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            change (-1 : ℂ) ^ a.val *
              ((ρ j y : ℂ) * α (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove))) =
              (ρ j y : ℂ) *
              ((-1 : ℂ) ^ a.val * α (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove)))
            ring
        _ = ∑ j : Fin M, (ρ j y : ℂ) * α J := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hρj : ρ j y = 0
            · simp [hρj]
            · have hyj : dist y (pts j) < r / 4 := hρ_supp j y hρj
              have hdiam : ∀ a b : Fin (d + 3),
                  dist (pts (Fin.cons (α := fun _ => Fin M) j J a))
                    (pts (Fin.cons (α := fun _ => Fin M) j J b)) < r := by
                intro a b
                have ha : dist y (pts (Fin.cons (α := fun _ => Fin M) j J a)) < r / 4 :=
                  Fin.cases hyj (fun a' => hyJ a') a
                have hb : dist y (pts (Fin.cons (α := fun _ => Fin M) j J b)) < r / 4 :=
                  Fin.cases hyj (fun b' => hyJ b') b
                calc dist (pts (Fin.cons (α := fun _ => Fin M) j J a))
                        (pts (Fin.cons (α := fun _ => Fin M) j J b))
                    ≤ dist (pts (Fin.cons (α := fun _ => Fin M) j J a)) y +
                      dist y (pts (Fin.cons (α := fun _ => Fin M) j J b)) := dist_triangle _ _ _
                  _ = dist y (pts (Fin.cons (α := fun _ => Fin M) j J a)) +
                      dist y (pts (Fin.cons (α := fun _ => Fin M) j J b)) := by rw [dist_comm]
                  _ < r / 4 + r / 4 := add_lt_add ha hb
                  _ < r := by linarith [dist_nonneg (x := y) (y := pts j)]
              have hcoc := hα_cocycle (Fin.cons (α := fun _ => Fin M) j J) hdiam
              rw [Fin.sum_univ_succ] at hcoc
              simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at hcoc
              have h0 : (Fin.cons (α := fun _ => Fin M) j J) ∘ (0 : Fin (d + 3)).succAbove = J := by
                funext t; rfl
              rw [h0] at hcoc
              have hsum_eq : ∑ a : Fin (d + 2), (-1 : ℂ) ^ a.val *
                  α (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove)) = α J := by
                have hterm : ∀ a : Fin (d + 2),
                    (-1 : ℂ) ^ a.val * (-1) *
                      α (Fin.cons (α := fun _ => Fin M) j J ∘ a.succ.succAbove) =
                    -((-1 : ℂ) ^ a.val *
                      α (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove))) := by
                  intro a
                  rw [fin_cons_comp_succAbove]
                  ring
                simp_rw [hterm, Finset.sum_neg_distrib] at hcoc
                linear_combination -hcoc
              rw [hsum_eq]
        _ = (∑ j : Fin M, (ρ j y : ℂ)) * α J := (Finset.sum_mul _ _ _).symm
        _ = α (J ∘ Fin.cast rfl) := by
            rw [← Complex.ofReal_sum, hρ_sum y hyW, Complex.ofReal_one, one_mul]
            rfl
    refine ⟨h1, fun J y hyW hyJ => ?_⟩
    let U : Set (HSpace n) := W₁ ∩ ⋂ a : Fin (m + 1), Metric.ball (pts (J a)) (r / 4)
    have hUopen : IsOpen U := hW₁.inter (isOpen_iInter_of_finite fun a => Metric.isOpen_ball)
    have hyU : y ∈ U := ⟨hyW, Set.mem_iInter.mpr fun a => by simpa [Metric.mem_ball] using hyJ a⟩
    have hev : (fun z => ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
        btForm ρ α 0 m hm (J ∘ a.succAbove) z) =ᶠ[𝓝 y]
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0)
          (α (J ∘ Fin.cast (by omega)))) := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      exact h1 J z hz.1 fun a => by simpa [Metric.mem_ball] using Set.mem_iInter.mp hz.2 a
    have hdiff : ∀ a ∈ (Finset.univ : Finset (Fin (m + 1))),
        DifferentiableAt ℝ (btForm ρ α 0 m hm (J ∘ a.succAbove)) y := fun a _ =>
      (btForm_contDiff hρ_sm α 0 m hm (J ∘ a.succAbove)).contDiffAt.differentiableAt (by simp [CInf])
    rw [← extDeriv_finset_sum_csmul Finset.univ _ _ hdiff, hev.extDeriv_eq]
    ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp
  | succ q ih =>
    intro m hm
    have h1 : ∀ (J : Fin (m + 1) → Fin M) (y : HSpace n),
        y ∈ W₁ → (∀ a, dist y (pts (J a)) < r / 4) →
        ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
          btForm ρ α (q + 1) m hm (J ∘ a.succAbove) y =
        extDeriv (btForm ρ α q (m + 1) (by omega) J) y := by
      intro J y hyW hyJ
      have ih_closed := (ih (m + 1) (by omega)).2
      calc ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
            btForm ρ α (q + 1) m hm (J ∘ a.succAbove) y
          = ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
              ∑ j : Fin M, (ρ j y : ℂ) •
                extDeriv (btForm ρ α q (m + 1) (by omega)
                  (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove))) y := rfl
        _ = ∑ j : Fin M, (ρ j y : ℂ) •
              ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
                extDeriv (btForm ρ α q (m + 1) (by omega)
                  (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove))) y := by
            simp_rw [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, mul_comm]
        _ = ∑ j : Fin M, (ρ j y : ℂ) •
              extDeriv (btForm ρ α q (m + 1) (by omega) J) y := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hρj : ρ j y = 0
            · simp [hρj]
            · have hyj : dist y (pts j) < r / 4 := hρ_supp j y hρj
              have hcl := ih_closed (Fin.cons (α := fun _ => Fin M) j J) y hyW
                (fun a => Fin.cases hyj hyJ a)
              rw [Fin.sum_univ_succ] at hcl
              simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ] at hcl
              have h0 : (Fin.cons (α := fun _ => Fin M) j J) ∘ (0 : Fin (m + 2)).succAbove = J := by
                funext t; rfl
              rw [h0] at hcl
              have hsum_eq : ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
                  extDeriv (btForm ρ α q (m + 1) (by omega)
                    (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove))) y =
                  extDeriv (btForm ρ α q (m + 1) (by omega) J) y := by
                have hterm : ∀ a : Fin (m + 1),
                    ((-1 : ℂ) ^ a.val * (-1)) •
                      extDeriv (btForm ρ α q (m + 1) (by omega)
                        (Fin.cons (α := fun _ => Fin M) j J ∘ a.succ.succAbove)) y =
                    - (((-1 : ℂ) ^ a.val) •
                      extDeriv (btForm ρ α q (m + 1) (by omega)
                        (Fin.cons (α := fun _ => Fin M) j (J ∘ a.succAbove))) y) := by
                  intro a
                  rw [fin_cons_comp_succAbove, mul_neg_one, neg_smul]
                simp_rw [hterm, Finset.sum_neg_distrib] at hcl
                exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hcl)).symm
              rw [hsum_eq]
        _ = (∑ j : Fin M, (ρ j y : ℂ)) • extDeriv (btForm ρ α q (m + 1) (by omega) J) y := by
            rw [Finset.sum_smul]
        _ = extDeriv (btForm ρ α q (m + 1) (by omega) J) y := by
            rw [← Complex.ofReal_sum, hρ_sum y hyW, Complex.ofReal_one, one_smul]
    refine ⟨h1, fun J y hyW hyJ => ?_⟩
    let U : Set (HSpace n) := W₁ ∩ ⋂ a : Fin (m + 1), Metric.ball (pts (J a)) (r / 4)
    have hUopen : IsOpen U := hW₁.inter (isOpen_iInter_of_finite fun a => Metric.isOpen_ball)
    have hyU : y ∈ U := ⟨hyW, Set.mem_iInter.mpr fun a => by simpa [Metric.mem_ball] using hyJ a⟩
    have hev : (fun z => ∑ a : Fin (m + 1), ((-1 : ℂ) ^ a.val) •
        btForm ρ α (q + 1) m hm (J ∘ a.succAbove) z) =ᶠ[𝓝 y]
        extDeriv (btForm ρ α q (m + 1) (by omega) J) := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      exact h1 J z hz.1 fun a => by simpa [Metric.mem_ball] using Set.mem_iInter.mp hz.2 a
    have hdiff : ∀ a ∈ (Finset.univ : Finset (Fin (m + 1))),
        DifferentiableAt ℝ (btForm ρ α (q + 1) m hm (J ∘ a.succAbove)) y := fun a _ =>
      (btForm_contDiff hρ_sm α (q + 1) m hm (J ∘ a.succAbove)).contDiffAt.differentiableAt (by simp [CInf])
    rw [← extDeriv_finset_sum_csmul Finset.univ _ _ hdiff, hev.extDeriv_eq]
    exact extDeriv_extDeriv_apply
      (btForm_contDiff hρ_sm α q (m + 1) (by omega) J).contDiffAt minSmoothness_two_le_CInf

/- =========================================================================
   PART 5: 0/1-SIMPLEX STOKES, ALEXANDER-WHITNEY ZIG-ZAG & TUPLE PRISM
   ========================================================================= -/

private lemma simplexPeriod_zero_const {n : ℕ} (f : HSpace n → ℂ)
    {s : Simplex 0 (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (f y)) s =
      f (s (_root_.stdSimplex.vertex (0 : Fin 1))) := by
  unfold simplexPeriod
  dsimp only
  have hS : OMA.S_wp_hodge_conjecture.stdSimplex 0 = Set.univ := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [hS, Measure.restrict_univ]
  have hconst : ∀ t : Param 0,
      ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (f (simplexExtension s t))
        (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))) =
      f (s (_root_.stdSimplex.vertex (0 : Fin 1))) := by
    intro t
    simp only [ContinuousAlternatingMap.constOfIsEmpty_apply]
    congr 1
    have ht : t = (fun i : Fin 0 => (_root_.stdSimplex.vertex (0 : Fin 1)).val i.succ) := by
      funext i; exact i.elim0
    rw [ht]
    have hspec := Classical.choose_spec hs
    unfold simplexExtension
    rw [dif_pos hs]
    exact hspec.2 (_root_.stdSimplex.vertex (0 : Fin 1))
  simp_rw [hconst]
  rw [integral_const]
  have hvol : (volume (Set.univ : Set (Param 0))).toReal = 1 := by
    have : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ : Fin 0 => volume) from rfl]
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp]
      rw [Measure.pi_pi]
      simp
    simp [this]
  change (volume.real (Set.univ : Set (Param 0))) • _ = _
  rw [Measure.real, hvol, one_smul]

private lemma simplexPeriod_congr_on {n q : ℕ} {ω₁ ω₂ : AmbientForm (HSpace n) q}
    {U : Set (HSpace n)} {s : Simplex q (HSpace n)}
    (hsU : ∀ t, s t ∈ U) (hs : IsSmoothSimplex s)
    (heq : ∀ y ∈ U, ω₁ y = ω₂ y) :
    simplexPeriod ω₁ s = simplexPeriod ω₂ s := by
  unfold simplexPeriod
  dsimp only
  refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun t ht => ?_
  rw [heq _ (simplexExtension_mem_of_chainIn hsU hs ht)]

private lemma simplexPeriod_finset_sum_csmul {n q : ℕ} {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (ω : ι → AmbientForm (HSpace n) q)
    (hω : ∀ i ∈ S, ContDiff ℝ CInf (ω i))
    {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (fun y => ∑ i ∈ S, c i • ω i y) s =
      ∑ i ∈ S, c i * simplexPeriod (ω i) s := by
  unfold simplexPeriod
  dsimp only
  have hint : ∀ i ∈ S, IntegrableOn (fun t =>
      c i • ω i (simplexExtension s t)
        (fun j => fderiv ℝ (simplexExtension s) t (Pi.single j (1 : ℝ))))
      (OMA.S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro i hi
    have hcont : Continuous (fun t =>
        c i • ω i (simplexExtension s t)
          (fun j => fderiv ℝ (simplexExtension s) t (Pi.single j (1 : ℝ)))) := by
      have hg : ContDiff ℝ CInf (simplexExtension s) := simplexExtension_contDiff hs
      have h1 : Continuous (fun t => ω i (simplexExtension s t)) :=
        (hω i hi).continuous.comp hg.continuous
      have h2 : Continuous (fun t (j : Fin q) =>
          fderiv ℝ (simplexExtension s) t (Pi.single j (1 : ℝ))) :=
        continuous_pi fun j =>
          ((hg.continuous_fderiv (by simp [CInf])).clm_apply continuous_const)
      have hev : Continuous (fun t => ω i (simplexExtension s t)
          (fun j => fderiv ℝ (simplexExtension s) t (Pi.single j (1 : ℝ)))) :=
        (ContinuousAlternatingMap.continuous_toContinuousMultilinearMap.comp h1).eval h2
      exact hev.const_smul (c i)
    exact hcont.continuousOn.integrableOn_compact (isCompact_stdSimplex q)
  have hfn : (fun t => (∑ i ∈ S, c i • ω i (simplexExtension s t))
      (fun j => fderiv ℝ (simplexExtension s) t (Pi.single j (1 : ℝ)))) =
      fun t => ∑ i ∈ S, c i • ω i (simplexExtension s t)
        (fun j => fderiv ℝ (simplexExtension s) t (Pi.single j (1 : ℝ))) := by
    funext t
    simp [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  rw [hfn, integral_finsetSum S hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul]
  rfl

private lemma stokes_simplex_zero {n : ℕ} {f : HSpace n → ℂ} (hf : ContDiff ℝ CInf f)
    {s : Simplex 1 (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (f y))) s =
      ∑ a : Fin 2, ((-1 : ℂ) ^ a.val) *
        simplexPeriod (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (f y))
          (simplexFace s a) := by
  have hs0 : IsSmoothSimplex (simplexFace s 0) := isSmoothSimplex_simplexFace hs 0
  have hs1 : IsSmoothSimplex (simplexFace s 1) := isSmoothSimplex_simplexFace hs 1
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, one_mul]
  rw [simplexPeriod_zero_const f hs0, simplexPeriod_zero_const f hs1]
  have hv0 : simplexFace s 0 (_root_.stdSimplex.vertex (0 : Fin 1)) =
      s (_root_.stdSimplex.vertex (1 : Fin 2)) := by
    unfold simplexFace
    change s (_root_.stdSimplex.map (0 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
    congr 1
    rw [stdSimplex.map_vertex]
    rfl
  have hv1 : simplexFace s 1 (_root_.stdSimplex.vertex (0 : Fin 1)) =
      s (_root_.stdSimplex.vertex (0 : Fin 2)) := by
    unfold simplexFace
    change s (_root_.stdSimplex.map (1 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
    congr 1
    rw [stdSimplex.map_vertex]
    rfl
  rw [hv0, hv1, ← sub_eq_add_neg]
  let g := simplexExtension s
  have hg : ContDiff ℝ CInf g := simplexExtension_contDiff hs
  have hspec := Classical.choose_spec hs
  have hge : ∀ t : BarySimplex 1, g (fun i => t.val i.succ) = s t := by
    intro t
    change simplexExtension s _ = _
    unfold simplexExtension
    rw [dif_pos hs]
    exact hspec.2 t
  let e : Param 1 ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  let Lconst : ℝ →L[ℝ] Param 1 := ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ
  let φ : ℝ → ℂ := fun u => f (g (Lconst u))
  have hφ_sm : ContDiff ℝ CInf φ := hf.comp (hg.comp Lconst.contDiff)
  have hintegrand : ∀ t : Param 1,
      extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) (f y))
        (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) =
      deriv φ (e t) := by
    intro t
    rw [extDeriv_constOfIsEmpty f (g t)]
    change fderiv ℝ f (g t) (fderiv ℝ g t (Pi.single (0 : Fin 1) (1 : ℝ))) = deriv φ (t 0)
    have ht_eq : Lconst (t 0) = t := by
      funext i; fin_cases i; rfl
    have hL1 : Lconst (1 : ℝ) = Pi.single (0 : Fin 1) (1 : ℝ) := by
      funext i; fin_cases i; simp [Lconst]
    have h1 : HasFDerivAt f (fderiv ℝ f (g t)) (g t) :=
      (hf.differentiable (by simp [CInf]) (g t)).hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ g t) t :=
      (hg.differentiable (by simp [CInf]) t).hasFDerivAt
    have h3 : HasFDerivAt Lconst Lconst (t 0) := Lconst.hasFDerivAt
    have hcomp : HasFDerivAt φ ((fderiv ℝ f (g t)).comp ((fderiv ℝ g t).comp Lconst)) (t 0) := by
      have hfg : HasFDerivAt (fun x => f (g x)) ((fderiv ℝ f (g t)).comp (fderiv ℝ g t)) (Lconst (t 0)) := by
        rw [ht_eq]; exact h1.comp t h2
      exact hfg.comp (t 0) h3
    have hd := hcomp.hasDerivAt.deriv
    rw [hd]
    simp [hL1]
  unfold simplexPeriod
  dsimp only
  simp_rw [show simplexExtension s = g from rfl, hintegrand]
  have hpre : OMA.S_wp_hodge_conjecture.stdSimplex 1 = e ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [OMA.S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, Fin.forall_fin_one,
      Fin.sum_univ_one, Set.mem_preimage, Set.mem_Icc, e, MeasurableEquiv.funUnique_apply]
    rfl
  rw [hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun u _ => hφ_sm.differentiable (by simp [CInf]) u)
    ((hφ_sm.continuous_deriv (by simp [CInf])).intervalIntegrable 0 1)]
  have hφ1 : φ 1 = f (s (_root_.stdSimplex.vertex (1 : Fin 2))) := by
    have h1 := hge (_root_.stdSimplex.vertex (1 : Fin 2))
    have hv : (fun i : Fin 1 => (_root_.stdSimplex.vertex (1 : Fin 2)).val i.succ) = Lconst 1 := by
      funext i; fin_cases i
      change (_root_.stdSimplex.vertex (1 : Fin 2)).val 1 = 1
      simp
    rw [hv] at h1
    exact congrArg f h1
  have hφ0 : φ 0 = f (s (_root_.stdSimplex.vertex (0 : Fin 2))) := by
    have h0 := hge (_root_.stdSimplex.vertex (0 : Fin 2))
    have hv : (fun i : Fin 1 => (_root_.stdSimplex.vertex (0 : Fin 2)).val i.succ) = Lconst 0 := by
      funext i; fin_cases i
      change (_root_.stdSimplex.vertex (0 : Fin 2)).val 1 = 0
      simp
    rw [hv] at h0
    exact congrArg f h0
  rw [hφ1, hφ0]

/- Unified Stokes for all q ≥ 0 on btForm -/
private lemma stokes_btForm {n M d : ℕ} {ρ : Fin M → HSpace n → ℝ}
    (hρ : ∀ i, ContDiff ℝ CInf (ρ i)) (α : (Fin (d + 2) → Fin M) → ℂ)
    (q m : ℕ) (hm : m + q = d + 1) (I : Fin m → Fin M)
    {s : Simplex (q + 1) (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv (btForm ρ α q m hm I)) s =
      ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) *
        simplexPeriod (btForm ρ α q m hm I) (simplexFace s a) := by
  cases q with
  | zero =>
    have hsc : ContDiff ℝ CInf (fun x : HSpace n =>
        ∑ j : Fin M, (ρ j x : ℂ) * α ((Fin.cons (α := fun _ => Fin M) j I) ∘ Fin.cast (by omega))) :=
      ContDiff.sum fun j _ => (Complex.ofRealCLM.contDiff.comp (hρ j)).mul contDiff_const
    exact stokes_simplex_zero hsc hs
  | succ q' =>
    exact stokes_simplex (n := n) (q := q' + 1) (by omega)
      (U₀ := ⊤) (btForm_contDiff hρ α (q' + 1) m hm I).contDiffOn
      (fun _ => Set.mem_univ _) hs

/- Front index tuples and back faces for Alexander-Whitney zig-zag -/
private def frontIdx {n M d : ℕ} (idx : HSpace n → Fin M)
    (p : ℕ) (hp : p ≤ d) (τ : Simplex d (HSpace n)) : Fin (p + 1) → Fin M :=
  fun a => idx (τ (_root_.stdSimplex.vertex ⟨a.val, by omega⟩))

private def backFace {n d : ℕ} (p q : ℕ) (hpq : p + q = d)
    (τ : Simplex d (HSpace n)) : Simplex q (HSpace n) :=
  τ.comp (affSimplex (fun i : Fin (q + 1) => stdVert d ⟨p + i.val, by omega⟩))

private lemma backFace_smooth {n d : ℕ} (p q : ℕ) (hpq : p + q = d)
    {τ : Simplex d (HSpace n)} (hτ : IsSmoothSimplex τ) :
    IsSmoothSimplex (backFace p q hpq τ) :=
  affine_smooth hτ _

private lemma backFace_zero_left {n d : ℕ} (s : Simplex (d + 1) (HSpace n)) :
    backFace 0 (d + 1) (zero_add (d + 1)) s = s := by
  unfold backFace
  have hv : (fun i : Fin (d + 2) => stdVert (d + 1) ⟨0 + i.val, by omega⟩) = stdVert (d + 1) := by
    funext i; congr 1; ext; simp
  rw [hv, affSimplex_stdVert]
  rfl

private lemma simplexFace_vertex_val {d : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (d + 1) E) (j : Fin (d + 2)) (a : Fin (d + 1)) :
    simplexFace s j (_root_.stdSimplex.vertex a) =
      s (_root_.stdSimplex.vertex (j.succAbove a)) := by
  unfold simplexFace
  change s (_root_.stdSimplex.map j.succAbove (_root_.stdSimplex.vertex a)) = _
  rw [stdSimplex.map_vertex]

private lemma frontIdx_face_left {n M d : ℕ} (idx : HSpace n → Fin M)
    (p : ℕ) (hp : p ≤ d) (s : Simplex (d + 1) (HSpace n))
    (j : Fin (d + 2)) (hj : j.val ≤ p) :
    frontIdx idx p hp (simplexFace s j) =
      (frontIdx idx (p + 1) (by omega) s) ∘ (⟨j.val, by omega⟩ : Fin (p + 2)).succAbove := by
  funext a
  unfold frontIdx
  rw [simplexFace_vertex_val]
  have hidx : j.succAbove ⟨a.val, by omega⟩ =
      ⟨((⟨j.val, by omega⟩ : Fin (p + 2)).succAbove a).val, by omega⟩ := by
    apply Fin.ext
    by_cases ha : a.val < j.val
    · have h1 : (⟨a.val, by omega⟩ : Fin (d + 1)).castSucc < j := ha
      have h2 : a.castSucc < (⟨j.val, by omega⟩ : Fin (p + 2)) := ha
      have hv1 : (j.succAbove ⟨a.val, by omega⟩).val = a.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ h1]; rfl
      have hv2 : ((⟨j.val, by omega⟩ : Fin (p + 2)).succAbove a).val = a.val := by
        rw [Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
      exact hv1.trans hv2.symm
    · have h1 : j ≤ (⟨a.val, by omega⟩ : Fin (d + 1)).castSucc := Nat.le_of_not_lt ha
      have h2 : (⟨j.val, by omega⟩ : Fin (p + 2)) ≤ a.castSucc := Nat.le_of_not_lt ha
      have hv1 : (j.succAbove ⟨a.val, by omega⟩).val = a.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ h1]; rfl
      have hv2 : ((⟨j.val, by omega⟩ : Fin (p + 2)).succAbove a).val = a.val + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ h2]; rfl
      exact hv1.trans hv2.symm
  exact congrArg (fun v => idx (s (_root_.stdSimplex.vertex v))) hidx

private lemma frontIdx_face_right {n M d : ℕ} (idx : HSpace n → Fin M)
    (p : ℕ) (hp : p ≤ d) (s : Simplex (d + 1) (HSpace n))
    (j : Fin (d + 2)) (hj : p + 1 ≤ j.val) :
    frontIdx idx p hp (simplexFace s j) = frontIdx idx p (by omega) s := by
  funext a
  unfold frontIdx
  rw [simplexFace_vertex_val]
  congr 2
  ext
  have hlt : (⟨a.val, by omega⟩ : Fin (d + 1)).castSucc < j := by
    change a.val < j.val; omega
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
  rfl

private lemma frontIdx_last {n M d : ℕ} (idx : HSpace n → Fin M)
    (p : ℕ) (hp : p ≤ d) (s : Simplex (d + 1) (HSpace n)) :
    (frontIdx idx (p + 1) (by omega) s) ∘ (Fin.last (p + 1)).succAbove =
      frontIdx idx p (by omega) s := by
  funext a
  unfold frontIdx
  simp only [Function.comp_apply, Fin.succAbove_last]
  rfl

private lemma backFace_face_left {n d : ℕ} (p q : ℕ) (hpq : p + q = d)
    (s : Simplex (d + 1) (HSpace n)) (j : Fin (d + 2)) (hj : j.val ≤ p) :
    backFace p q hpq (simplexFace s j) = backFace (p + 1) q (by omega) s := by
  unfold backFace simplexFace
  rw [ContinuousMap.comp_assoc, stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 2
  funext i
  rw [affSimplex_stdVert_apply]
  change stdVert (d + 1) (j.succAbove ⟨p + i.val, by omega⟩) =
    stdVert (d + 1) ⟨p + 1 + i.val, by omega⟩
  congr 1
  ext
  have hge : j ≤ (⟨p + i.val, by omega⟩ : Fin (d + 1)).castSucc := by
    change j.val ≤ p + i.val; omega
  rw [Fin.succAbove_of_le_castSucc _ _ hge]
  change (p + i.val) + 1 = (p + 1) + i.val
  omega

private lemma backFace_face_right {n d : ℕ} (p q : ℕ) (hpq : p + q = d)
    (s : Simplex (d + 1) (HSpace n)) (j : Fin (d + 2)) (hj : p + 1 ≤ j.val) :
    backFace p q hpq (simplexFace s j) =
      simplexFace (backFace p (q + 1) (by omega) s) ⟨j.val - p, by omega⟩ := by
  unfold backFace simplexFace
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    stdSimplex_map_eq_affSimplex, stdSimplex_map_eq_affSimplex,
    affSimplex_comp, affSimplex_comp]
  congr 2
  funext i
  simp only [Function.comp_apply, affSimplex_stdVert_apply]
  congr 1
  ext
  simp only [Fin.succAbove]
  by_cases hi : p + i.val < j.val
  · have h1 : (⟨p + i.val, by omega⟩ : Fin (d + 1)).castSucc < j := hi
    have h2 : i.castSucc < (⟨j.val - p, by omega⟩ : Fin (q + 2)) := by
      change i.val < j.val - p; omega
    rw [if_pos h1, if_pos h2]
    rfl
  · have h1 : ¬ (⟨p + i.val, by omega⟩ : Fin (d + 1)).castSucc < j := hi
    have h2 : ¬ i.castSucc < (⟨j.val - p, by omega⟩ : Fin (q + 2)) := by
      change ¬ i.val < j.val - p; omega
    rw [if_neg h1, if_neg h2]
    change (p + i.val) + 1 = p + (i.val + 1)
    omega

private lemma backFace_face_zero {n d : ℕ} (p q : ℕ) (hpq : p + q = d)
    (s : Simplex (d + 1) (HSpace n)) :
    simplexFace (backFace p (q + 1) (by omega) s) (0 : Fin (q + 2)) =
      backFace (p + 1) q (by omega) s := by
  unfold backFace simplexFace
  rw [ContinuousMap.comp_assoc, stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 2
  funext i
  simp only [Function.comp_apply, affSimplex_stdVert_apply, Fin.succAbove_zero]
  congr 1
  ext
  change p + (i.val + 1) = (p + 1) + i.val
  omega

private def awSign (d : ℕ) : ℕ → ℂ
  | 0 => 1
  | q + 1 => -((-1 : ℂ) ^ (d - q)) * awSign d q

private def awTerm {n M d : ℕ} (ρ : Fin M → HSpace n → ℝ)
    (α : (Fin (d + 2) → Fin M) → ℂ) (idx : HSpace n → Fin M)
    (s : Simplex (d + 1) (HSpace n)) (k : ℕ) : ℂ :=
  if hk : k ≤ d + 1 then
    match k with
    | 0 => α (frontIdx idx (d + 1) le_rfl s)
    | k' + 1 => simplexPeriod
        (extDeriv (btForm ρ α k' (d - k' + 1) (by omega) (frontIdx idx (d - k') (by omega) s)))
        (backFace (d - k') (k' + 1) (by omega) s)
  else 0

private lemma awTerm_congr {n M d : ℕ} (ρ : Fin M → HSpace n → ℝ)
    (α : (Fin (d + 2) → Fin M) → ℂ) (idx : HSpace n → Fin M)
    (s : Simplex (d + 1) (HSpace n)) {q' p : ℕ} (hpq : p + q' = d) :
    simplexPeriod
      (extDeriv (btForm ρ α q' (p + 1) (by omega) (frontIdx idx p (by omega) s)))
      (backFace p (q' + 1) (by omega) s) =
    awTerm ρ α idx s (q' + 1) := by
  have hp_eq : p = d - q' := by omega
  have hle : q' + 1 ≤ d + 1 := by omega
  simp only [awTerm, dif_pos hle]
  subst hp_eq
  rfl

private lemma aw_step {n M d : ℕ} {pts : Fin M → HSpace n}
    {ρ : Fin M → HSpace n → ℝ} {W₁ : Set (HSpace n)} {r : ℝ}
    (hW₁ : IsOpen W₁)
    (hρ_sm : ∀ i, ContDiff ℝ CInf (ρ i))
    (hρ_sum : ∀ y ∈ W₁, ∑ i : Fin M, ρ i y = 1)
    (hρ_supp : ∀ i y, ρ i y ≠ 0 → dist y (pts i) < r / 4)
    {α : (Fin (d + 2) → Fin M) → ℂ}
    (hα_cocycle : ∀ J : Fin (d + 3) → Fin M,
      (∀ a b, dist (pts (J a)) (pts (J b)) < r) →
      ∑ a : Fin (d + 3), ((-1 : ℂ) ^ a.val) * α (J ∘ a.succAbove) = 0)
    (idx : HSpace n → Fin M)
    {s : Simplex (d + 1) (HSpace n)}
    (hs_sm : IsSmoothSimplex s)
    (hs_W₁ : ∀ t, s t ∈ W₁)
    (hs_near : ∀ t (a : Fin (d + 2)), dist (s t) (pts (idx (s (_root_.stdSimplex.vertex a)))) < r / 4)
    (p q : ℕ) (hpq : p + q = d) :
    let K : Simplex d (HSpace n) → ℂ := fun τ =>
      simplexPeriod (btForm ρ α q (p + 1) (by omega) (frontIdx idx p (by omega) τ))
        (backFace p q (by omega) τ)
    ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * K (simplexFace s j) =
      awTerm ρ α idx s q + ((-1 : ℂ) ^ p) * awTerm ρ α idx s (q + 1) := by
  intro K
  have hcech := btForm_cech_and_closed hW₁ hρ_sm hρ_sum hρ_supp hα_cocycle
  have hsplit : ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * K (simplexFace s j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => j.val ≤ p),
        ((-1 : ℂ) ^ j.val) * K (simplexFace s j)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => ¬ j.val ≤ p),
        ((-1 : ℂ) ^ j.val) * K (simplexFace s j)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  let bridge : ℂ :=
    ((-1 : ℂ) ^ (p + 1)) *
      simplexPeriod (btForm ρ α q (p + 1) (by omega) (frontIdx idx p (by omega) s))
        (backFace (p + 1) q (by omega) s)
  have hLeft :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => j.val ≤ p),
        ((-1 : ℂ) ^ j.val) * K (simplexFace s j)) + bridge = awTerm ρ α idx s q := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => j.val ≤ p),
        ((-1 : ℂ) ^ j.val) * K (simplexFace s j) =
        ∑ j' : Fin (p + 1), ((-1 : ℂ) ^ j'.val) *
          simplexPeriod (btForm ρ α q (p + 1) (by omega)
            (frontIdx idx (p + 1) (by omega) s ∘ j'.castSucc.succAbove))
            (backFace (p + 1) q (by omega) s) := by
      refine Finset.sum_bij (fun j hj => (⟨j.val, by
        have hle := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (p + 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        have hv : j₁.val = j₂.val := congrArg (fun x : Fin (p + 1) => x.val) h
        exact Fin.ext hv
      · intro j' _
        have hj' := j'.isLt
        refine ⟨⟨j'.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          show j'.val ≤ p; omega⟩, ?_⟩
        ext; rfl
      · intro j hj
        have hjle : j.val ≤ p := (Finset.mem_filter.mp hj).2
        show ((-1 : ℂ) ^ j.val) *
          simplexPeriod (btForm ρ α q (p + 1) (by omega) (frontIdx idx p (by omega) (simplexFace s j)))
            (backFace p q (by omega) (simplexFace s j)) = _
        rw [frontIdx_face_left idx p (by omega) s j hjle,
          backFace_face_left p q hpq s j hjle]
        rfl
    rw [hbij]
    have htot : (∑ j' : Fin (p + 1), ((-1 : ℂ) ^ j'.val) *
          simplexPeriod (btForm ρ α q (p + 1) (by omega)
            (frontIdx idx (p + 1) (by omega) s ∘ j'.castSucc.succAbove))
            (backFace (p + 1) q (by omega) s)) + bridge =
        ∑ a : Fin (p + 2), ((-1 : ℂ) ^ a.val) *
          simplexPeriod (btForm ρ α q (p + 1) (by omega)
            (frontIdx idx (p + 1) (by omega) s ∘ a.succAbove))
            (backFace (p + 1) q (by omega) s) := by
      symm
      rw [Fin.sum_univ_castSucc]
      congr 1
      change ((-1 : ℂ) ^ (Fin.last (p + 1)).val) * _ = ((-1 : ℂ) ^ (p + 1)) * _
      rw [Fin.val_last, frontIdx_last idx p (by omega) s]
    rw [htot]
    rw [← simplexPeriod_finset_sum_csmul Finset.univ
      (fun a : Fin (p + 2) => (-1 : ℂ) ^ a.val)
      (fun a => btForm ρ α q (p + 1) (by omega) (frontIdx idx (p + 1) (by omega) s ∘ a.succAbove))
      (fun a _ => btForm_contDiff hρ_sm α q (p + 1) (by omega) _)
      (backFace_smooth (p + 1) q (by omega) hs_sm)]
    let U : Set (HSpace n) := W₁ ∩ ⋂ a : Fin (p + 2),
      Metric.ball (pts (frontIdx idx (p + 1) (by omega) s a)) (r / 4)
    have hbfU : ∀ t, backFace (p + 1) q (by omega) s t ∈ U := by
      intro t
      refine ⟨hs_W₁ _, Set.mem_iInter.mpr fun a => ?_⟩
      exact Metric.mem_ball.mpr (hs_near _ ⟨a.val, by omega⟩)
    cases q with
    | zero =>
      have hcongr := simplexPeriod_congr_on hbfU (backFace_smooth (p + 1) 0 (by omega) hs_sm)
        (fun y hy => (hcech 0 (p + 1) (by omega)).1 (frontIdx idx (p + 1) (by omega) s) y
          hy.1 fun a => Metric.mem_ball.mp (Set.mem_iInter.mp hy.2 a))
      rw [hcongr, simplexPeriod_zero_const _ (backFace_smooth (p + 1) 0 (by omega) hs_sm)]
      simp only [awTerm, Nat.zero_le, ↓reduceDIte]
      congr 1
    | succ q' =>
      have hcongr := simplexPeriod_congr_on hbfU (backFace_smooth (p + 1) (q' + 1) (by omega) hs_sm)
        (fun y hy => (hcech (q' + 1) (p + 1) (by omega)).1 (frontIdx idx (p + 1) (by omega) s) y
          hy.1 fun a => Metric.mem_ball.mp (Set.mem_iInter.mp hy.2 a))
      rw [hcongr]
      exact awTerm_congr ρ α idx s (q' := q') (p := p + 1) (by omega)
  have hRight :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => ¬ j.val ≤ p),
        ((-1 : ℂ) ^ j.val) * K (simplexFace s j)) - bridge =
      ((-1 : ℂ) ^ p) * awTerm ρ α idx s (q + 1) := by
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 2) => ¬ j.val ≤ p),
        ((-1 : ℂ) ^ j.val) * K (simplexFace s j) =
        ∑ a : Fin (q + 1), ((-1 : ℂ) ^ (p + a.succ.val)) *
          simplexPeriod (btForm ρ α q (p + 1) (by omega) (frontIdx idx p (by omega) s))
            (simplexFace (backFace p (q + 1) (by omega) s) a.succ) := by
      refine Finset.sum_bij (fun j hj => (⟨j.val - p - 1, by
        have hgt := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩ : Fin (q + 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv : j₁.val - p - 1 = j₂.val - p - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro a _
        have ha := a.isLt
        refine ⟨⟨p + a.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          show ¬ p + a.val + 1 ≤ p; omega⟩, ?_⟩
        ext; simp; omega
      · intro j hj
        have hjgt : p + 1 ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
        show ((-1 : ℂ) ^ j.val) *
          simplexPeriod (btForm ρ α q (p + 1) (by omega) (frontIdx idx p (by omega) (simplexFace s j)))
            (backFace p q (by omega) (simplexFace s j)) = _
        rw [frontIdx_face_right idx p (by omega) s j hjgt,
          backFace_face_right p q hpq s j hjgt]
        have hidx : (⟨j.val - p, by omega⟩ : Fin (q + 2)) =
            (⟨j.val - p - 1, by omega⟩ : Fin (q + 1)).succ := by
          ext; simp; omega
        have hexp : j.val = p + (⟨j.val - p - 1, by omega⟩ : Fin (q + 1)).succ.val := by
          simp; omega
        rw [hidx, ← hexp]
    rw [hbij, ← awTerm_congr ρ α idx s hpq]
    have hstokes := stokes_btForm hρ_sm α q (p + 1) (by omega) (frontIdx idx p (by omega) s)
      (backFace_smooth p (q + 1) (by omega) hs_sm)
    rw [Fin.sum_univ_succ, backFace_face_zero p q hpq s] at hstokes
    simp only [Fin.val_zero, pow_zero, one_mul] at hstokes
    rw [hstokes, mul_add, Finset.mul_sum]
    have hbr : -bridge = ((-1 : ℂ) ^ p) *
        simplexPeriod (btForm ρ α q (p + 1) (by omega) (frontIdx idx p (by omega) s))
          (backFace (p + 1) q (by omega) s) := by
      unfold bridge; rw [pow_succ]; ring
    rw [sub_eq_add_neg, add_comm, hbr]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_add, mul_assoc]
  linear_combination hLeft + hRight

private lemma aw_telescope {n M d : ℕ} {pts : Fin M → HSpace n}
    {ρ : Fin M → HSpace n → ℝ} {W₁ : Set (HSpace n)} {r : ℝ}
    (hW₁ : IsOpen W₁)
    (hρ_sm : ∀ i, ContDiff ℝ CInf (ρ i))
    (hρ_sum : ∀ y ∈ W₁, ∑ i : Fin M, ρ i y = 1)
    (hρ_supp : ∀ i y, ρ i y ≠ 0 → dist y (pts i) < r / 4)
    {α : (Fin (d + 2) → Fin M) → ℂ}
    (hα_cocycle : ∀ J : Fin (d + 3) → Fin M,
      (∀ a b, dist (pts (J a)) (pts (J b)) < r) →
      ∑ a : Fin (d + 3), ((-1 : ℂ) ^ a.val) * α (J ∘ a.succAbove) = 0)
    (idx : HSpace n → Fin M) :
    let Ktot : Simplex d (HSpace n) → ℂ := fun τ =>
      ∑ q : Fin (d + 1), awSign d q.val *
        simplexPeriod (btForm ρ α q.val (d - q.val + 1) (by omega)
          (frontIdx idx (d - q.val) (by omega) τ))
          (backFace (d - q.val) q.val (by omega) τ)
    ∀ (s : Simplex (d + 1) (HSpace n)),
      IsSmoothSimplex s → (∀ t, s t ∈ W₁) →
      (∀ t (a : Fin (d + 2)), dist (s t) (pts (idx (s (_root_.stdSimplex.vertex a)))) < r / 4) →
      α (frontIdx idx (d + 1) le_rfl s) -
        awSign d (d + 1) * simplexPeriod (btForm ρ α (d + 1) 0 (zero_add (d + 1)) Fin.elim0) s =
      ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * Ktot (simplexFace s j) := by
  intro Ktot s hs_sm hs_W₁ hs_near
  have hcech := btForm_cech_and_closed hW₁ hρ_sm hρ_sum hρ_supp hα_cocycle
  have hT_top : awTerm ρ α idx s (d + 1) =
      simplexPeriod (btForm ρ α (d + 1) 0 (zero_add (d + 1)) Fin.elim0) s := by
    rw [← awTerm_congr ρ α idx s (q' := d) (p := 0) (zero_add d)]
    rw [backFace_zero_left s]
    let U : Set (HSpace n) := W₁ ∩ Metric.ball (pts (frontIdx idx 0 (Nat.zero_le (d + 1)) s 0)) (r / 4)
    have hsU : ∀ t, s t ∈ U := fun t =>
      ⟨hs_W₁ t, Metric.mem_ball.mpr (hs_near t 0)⟩
    symm
    refine simplexPeriod_congr_on hsU hs_sm fun y hy => ?_
    have h1 := (hcech (d + 1) 0 (zero_add (d + 1))).1 (frontIdx idx 0 (Nat.zero_le (d + 1)) s) y
      hy.1 fun a => by fin_cases a; exact Metric.mem_ball.mp hy.2
    change ∑ a : Fin 1, ((-1 : ℂ) ^ a.val) •
      btForm ρ α (d + 1) 0 (zero_add (d + 1)) ((frontIdx idx 0 (Nat.zero_le (d + 1)) s) ∘ a.succAbove) y =
      extDeriv (btForm ρ α d 1 (by omega) (frontIdx idx 0 (Nat.zero_le (d + 1)) s)) y at h1
    rw [Fin.sum_univ_one] at h1
    simp only [Fin.val_zero, pow_zero, one_smul] at h1
    have helim : (frontIdx idx 0 (Nat.zero_le (d + 1)) s) ∘ (0 : Fin 1).succAbove = Fin.elim0 := by
      funext a; exact a.elim0
    rw [helim] at h1
    exact h1
  have hsum_comm : ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * Ktot (simplexFace s j) =
      ∑ q : Fin (d + 1), awSign d q.val *
        ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) *
          simplexPeriod (btForm ρ α q.val (d - q.val + 1) (by omega)
            (frontIdx idx (d - q.val) (by omega) (simplexFace s j)))
            (backFace (d - q.val) q.val (by omega) (simplexFace s j)) := by
    calc ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * Ktot (simplexFace s j)
        = ∑ j : Fin (d + 2), ∑ q : Fin (d + 1),
            ((-1 : ℂ) ^ j.val) * (awSign d q.val *
              simplexPeriod (btForm ρ α q.val (d - q.val + 1) (by omega)
                (frontIdx idx (d - q.val) (by omega) (simplexFace s j)))
                (backFace (d - q.val) q.val (by omega) (simplexFace s j))) :=
          Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ q : Fin (d + 1), ∑ j : Fin (d + 2),
            ((-1 : ℂ) ^ j.val) * (awSign d q.val *
              simplexPeriod (btForm ρ α q.val (d - q.val + 1) (by omega)
                (frontIdx idx (d - q.val) (by omega) (simplexFace s j)))
                (backFace (d - q.val) q.val (by omega) (simplexFace s j))) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_comm]
  have hterm : ∀ q : Fin (d + 1),
      awSign d q.val *
        ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) *
          simplexPeriod (btForm ρ α q.val (d - q.val + 1) (by omega)
            (frontIdx idx (d - q.val) (by omega) (simplexFace s j)))
            (backFace (d - q.val) q.val (by omega) (simplexFace s j)) =
      awSign d q.val * awTerm ρ α idx s q.val -
        awSign d (q.val + 1) * awTerm ρ α idx s (q.val + 1) := by
    intro q
    have hstep := aw_step hW₁ hρ_sm hρ_sum hρ_supp hα_cocycle idx hs_sm hs_W₁ hs_near
      (d - q.val) q.val (by omega)
    rw [hstep]
    simp only [awSign]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => awSign d k * awTerm ρ α idx s k - awSign d (k + 1) * awTerm ρ α idx s (k + 1)) (d + 1)]
  rw [Finset.sum_range_sub' (fun k => awSign d k * awTerm ρ α idx s k) (d + 1)]
  rw [hT_top]
  simp only [awSign, one_mul, awTerm, Nat.zero_le, ↓reduceDIte]

/- Tuple prism homotopy: snapping vertices x ↦ pts (idx x) preserves L on fine cycles -/
private def tupleBoundary (m : ℕ) {E : Type*} :
    ((Fin (m + 2) → E) →₀ ℚ) →ₗ[ℚ] ((Fin (m + 1) → E) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun b => ∑ i : Fin (m + 2),
    ((-1 : ℚ) ^ i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))

private def prismTuple {m : ℕ} {E : Type*} (f : E → E) (z : Fin (m + 1) → E)
    (a : Fin (m + 1)) : Fin (m + 2) → E :=
  fun b => if hb : b.val ≤ a.val then z ⟨b.val, by omega⟩ else f (z ⟨b.val - 1, by omega⟩)

private def tuplePrism (m : ℕ) {E : Type*} (f : E → E) :
    ((Fin (m + 1) → E) →₀ ℚ) →ₗ[ℚ] ((Fin (m + 2) → E) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun z => ∑ a : Fin (m + 1),
    ((-1 : ℚ) ^ a.val) • Finsupp.single (prismTuple f z a) (1 : ℚ))

private def tupleMap (m : ℕ) {E : Type*} (f : E → E) :
    ((Fin (m + 1) → E) →₀ ℚ) →ₗ[ℚ] ((Fin (m + 1) → E) →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun z => Finsupp.single (f ∘ z) (1 : ℚ))

private lemma prismTuple_face_same_zero {m : ℕ} {E : Type*} (f : E → E) (z : Fin (m + 1) → E) :
    prismTuple f z 0 ∘ (0 : Fin (m + 2)).succAbove = f ∘ z := by
  funext b
  unfold prismTuple
  simp only [Function.comp_apply, Fin.succAbove_zero, Fin.val_succ, Fin.val_zero]
  have hneg : ¬ b.val + 1 ≤ 0 := by omega
  simp [hneg]

private lemma prismTuple_face_same_last {m : ℕ} {E : Type*} (f : E → E) (z : Fin (m + 1) → E) :
    prismTuple f z (Fin.last m) ∘ (Fin.last (m + 1)).succAbove = z := by
  funext b
  unfold prismTuple
  simp only [Function.comp_apply, Fin.succAbove_last, Fin.val_castSucc, Fin.val_last]
  have hpos : b.val ≤ m := Nat.le_of_lt_succ b.isLt
  simp [hpos]

private lemma prismTuple_face_diag {m : ℕ} {E : Type*} (f : E → E) (z : Fin (m + 1) → E)
    (a : Fin m) :
    prismTuple f z a.castSucc ∘ a.succ.castSucc.succAbove =
      prismTuple f z a.succ ∘ a.succ.castSucc.succAbove := by
  funext b
  simp only [Function.comp_apply]
  by_cases hb : b.val < a.val + 1
  · have h1 : b.castSucc < a.succ.castSucc := hb
    rw [Fin.succAbove_of_castSucc_lt _ _ h1]
    unfold prismTuple
    have h2 : b.castSucc.val ≤ a.castSucc.val := by simp; omega
    have h3 : b.castSucc.val ≤ a.succ.val := by simp; omega
    rw [dif_pos h2, dif_pos h3]
  · have h1 : a.succ.castSucc ≤ b.castSucc := Nat.le_of_not_lt hb
    rw [Fin.succAbove_of_le_castSucc _ _ h1]
    unfold prismTuple
    have h2 : ¬ b.succ.val ≤ a.castSucc.val := by simp; omega
    have h3 : ¬ b.succ.val ≤ a.succ.val := by simp; omega
    rw [dif_neg h2, dif_neg h3]

private lemma prismTuple_face_lt {m : ℕ} {E : Type*} (f : E → E) (z : Fin (m + 2) → E)
    (i : Fin (m + 2)) (a : Fin (m + 2)) (hia : i.val < a.val) :
    prismTuple f z a ∘ i.castSucc.succAbove =
      prismTuple f (z ∘ i.succAbove) ⟨a.val - 1, by omega⟩ := by
  funext b
  simp only [Function.comp_apply]
  by_cases hbi : b.val < i.val
  · have h1 : b.castSucc < i.castSucc := hbi
    rw [Fin.succAbove_of_castSucc_lt _ _ h1]
    unfold prismTuple
    have h2 : b.castSucc.val ≤ a.val := by simp; omega
    have h3 : b.val ≤ a.val - 1 := by omega
    rw [dif_pos h2, dif_pos h3]
    simp only [Function.comp_apply]
    have h4 : (⟨b.val, by omega⟩ : Fin (m + 1)).castSucc < i := hbi
    rw [Fin.succAbove_of_castSucc_lt _ _ h4]
    rfl
  · have h1 : i.castSucc ≤ b.castSucc := Nat.le_of_not_lt hbi
    rw [Fin.succAbove_of_le_castSucc _ _ h1]
    unfold prismTuple
    by_cases hba : b.val + 1 ≤ a.val
    · have h2 : b.succ.val ≤ a.val := hba
      have h3 : b.val ≤ a.val - 1 := by omega
      rw [dif_pos h2, dif_pos h3]
      simp only [Function.comp_apply]
      have h4 : i ≤ (⟨b.val, by omega⟩ : Fin (m + 1)).castSucc := Nat.le_of_not_lt hbi
      rw [Fin.succAbove_of_le_castSucc _ _ h4]
      rfl
    · have h2 : ¬ b.succ.val ≤ a.val := hba
      have h3 : ¬ b.val ≤ a.val - 1 := by omega
      rw [dif_neg h2, dif_neg h3]
      simp only [Function.comp_apply]
      have h4 : i ≤ (⟨b.val - 1, by omega⟩ : Fin (m + 1)).castSucc := by
        change i.val ≤ b.val - 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h4]
      congr 2; ext; simp; omega

private lemma prismTuple_face_gt {m : ℕ} {E : Type*} (f : E → E) (z : Fin (m + 2) → E)
    (i : Fin (m + 2)) (a : Fin (m + 2)) (hai : a.val < i.val) :
    prismTuple f z a ∘ i.succ.succAbove =
      prismTuple f (z ∘ i.succAbove) ⟨a.val, by omega⟩ := by
  funext b
  simp only [Function.comp_apply]
  by_cases hba : b.val ≤ a.val
  · have h1 : b.castSucc < i.succ := by change b.val < i.val + 1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1]
    unfold prismTuple
    have h2 : b.castSucc.val ≤ a.val := hba
    rw [dif_pos h2, dif_pos hba]
    simp only [Function.comp_apply]
    have h3 : (⟨b.val, by omega⟩ : Fin (m + 1)).castSucc < i := by
      change b.val < i.val; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h3]
    rfl
  · by_cases hbi : b.val < i.val + 1
    · have h1 : b.castSucc < i.succ := hbi
      rw [Fin.succAbove_of_castSucc_lt _ _ h1]
      unfold prismTuple
      have h2 : ¬ b.castSucc.val ≤ a.val := hba
      rw [dif_neg h2, dif_neg hba]
      simp only [Function.comp_apply]
      have h3 : (⟨b.val - 1, by omega⟩ : Fin (m + 1)).castSucc < i := by
        change b.val - 1 < i.val; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ h3]
      rfl
    · have h1 : i.succ ≤ b.castSucc := Nat.le_of_not_lt hbi
      rw [Fin.succAbove_of_le_castSucc _ _ h1]
      unfold prismTuple
      have h2 : ¬ b.succ.val ≤ a.val := by simp; omega
      rw [dif_neg h2, dif_neg hba]
      simp only [Function.comp_apply]
      have h3 : i ≤ (⟨b.val - 1, by omega⟩ : Fin (m + 1)).castSucc := by
        change i.val ≤ b.val - 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ h3]
      congr 2; ext; simp; omega

private lemma tuplePrism_homotopy (m : ℕ) {E : Type*} (f : E → E) (z : Fin (m + 2) → E) :
    tupleBoundary (m + 1) (tuplePrism (m + 1) f (Finsupp.single z 1)) +
      tuplePrism m f (tupleBoundary m (Finsupp.single z 1)) =
    Finsupp.single (f ∘ z) 1 - Finsupp.single z 1 := by
  simp only [tuplePrism, tupleBoundary, Finsupp.linearCombination_single, one_smul,
    map_sum, map_smul]
  let F : Fin (m + 2) → Fin (m + 3) → ((Fin (m + 2) → E) →₀ ℚ) := fun a i =>
    ((-1 : ℚ) ^ (a.val + i.val)) • Finsupp.single (prismTuple f z a ∘ i.succAbove) 1
  have hLHS1 : (∑ a : Fin (m + 2), (-1 : ℚ) ^ a.val •
      ∑ i : Fin (m + 3), (-1 : ℚ) ^ i.val • Finsupp.single (prismTuple f z a ∘ i.succAbove) 1) =
      ∑ a : Fin (m + 2), ∑ i : Fin (m + 3), F a i := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← pow_add]
  let G : Fin (m + 2) → Fin (m + 1) → ((Fin (m + 2) → E) →₀ ℚ) := fun i b =>
    ((-1 : ℚ) ^ (i.val + b.val)) • Finsupp.single (prismTuple f (z ∘ i.succAbove) b) 1
  have hLHS2 : (∑ i : Fin (m + 2), (-1 : ℚ) ^ i.val •
      ∑ b : Fin (m + 1), (-1 : ℚ) ^ b.val • Finsupp.single (prismTuple f (z ∘ i.succAbove) b) 1) =
      ∑ i : Fin (m + 2), ∑ b : Fin (m + 1), G i b := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hLHS1, hLHS2]
  let S_all : Finset (Fin (m + 2) × Fin (m + 3)) := Finset.univ ×ˢ Finset.univ
  rw [← Finset.sum_product']
  let S_lt := S_all.filter (fun p => p.2.val < p.1.val)
  let S_eq := S_all.filter (fun p => p.2.val = p.1.val)
  let S_s1 := S_all.filter (fun p => p.2.val = p.1.val + 1)
  let S_gt := S_all.filter (fun p => p.1.val + 1 < p.2.val)
  have hpart : ∑ p ∈ S_all, F p.1 p.2 =
      (∑ p ∈ S_lt, F p.1 p.2) + (∑ p ∈ S_eq, F p.1 p.2) +
      (∑ p ∈ S_s1, F p.1 p.2) + (∑ p ∈ S_gt, F p.1 p.2) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_all (fun p => p.2.val < p.1.val)
      (fun p => F p.1 p.2)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (S_all.filter (fun p => ¬ p.2.val < p.1.val)) (fun p => p.2.val = p.1.val)
      (fun p => F p.1 p.2)).symm
    have h3 := (Finset.sum_filter_add_sum_filter_not
      ((S_all.filter (fun p => ¬ p.2.val < p.1.val)).filter (fun p => ¬ p.2.val = p.1.val))
      (fun p => p.2.val = p.1.val + 1) (fun p => F p.1 p.2)).symm
    rw [h1, h2, h3]
    have heq1 : (S_all.filter (fun p => ¬ p.2.val < p.1.val)).filter (fun p => p.2.val = p.1.val) = S_eq := by
      ext p; simp [S_eq]; omega
    have heq2 : ((S_all.filter (fun p => ¬ p.2.val < p.1.val)).filter (fun p => ¬ p.2.val = p.1.val)).filter
        (fun p => p.2.val = p.1.val + 1) = S_s1 := by
      ext p
      simp only [Finset.mem_filter, S_s1]
      constructor
      · rintro ⟨⟨⟨hmem, _⟩, _⟩, heq⟩; exact ⟨hmem, heq⟩
      · rintro ⟨hmem, heq⟩; exact ⟨⟨⟨hmem, by omega⟩, by omega⟩, heq⟩
    have heq3 : ((S_all.filter (fun p => ¬ p.2.val < p.1.val)).filter (fun p => ¬ p.2.val = p.1.val)).filter
        (fun p => ¬ p.2.val = p.1.val + 1) = S_gt := by
      ext p
      simp only [Finset.mem_filter, S_gt]
      constructor
      · rintro ⟨⟨⟨hmem, h1⟩, h2⟩, h3⟩; exact ⟨hmem, by omega⟩
      · rintro ⟨hmem, hgt⟩; exact ⟨⟨⟨hmem, by omega⟩, by omega⟩, by omega⟩
    rw [heq1, heq2, heq3]
    abel
  let T_all : Finset (Fin (m + 2) × Fin (m + 1)) := Finset.univ ×ˢ Finset.univ
  rw [← Finset.sum_product']
  let T_lt := T_all.filter (fun p => p.2.val < p.1.val)
  let T_ge := T_all.filter (fun p => ¬ p.2.val < p.1.val)
  have hpart2 : ∑ p ∈ T_all, G p.1 p.2 = (∑ p ∈ T_lt, G p.1 p.2) + (∑ p ∈ T_ge, G p.1 p.2) :=
    (Finset.sum_filter_add_sum_filter_not T_all (fun p => p.2.val < p.1.val)
      (fun p => G p.1 p.2)).symm
  have hcancel1 : ∑ p ∈ S_lt, F p.1 p.2 = -(∑ p ∈ T_ge, G p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp => (⟨p.2.val, by
      have := (Finset.mem_filter.mp hp).2; have := p.1.isLt; omega⟩,
      ⟨p.1.val - 1, by have := (Finset.mem_filter.mp hp).2; have := p.1.isLt; omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      have := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        by simp; omega⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hfst : p₁.2.val = p₂.2.val := congrArg (fun x => x.1.val) h
      have hsnd : p₁.1.val - 1 = p₂.1.val - 1 := congrArg (fun x => x.2.val) h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext hfst)
    · intro q hq
      have hge := (Finset.mem_filter.mp hq).2
      have hq1 := q.1.isLt
      have hq2 := q.2.isLt
      refine ⟨(⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          by simp; omega⟩, ?_⟩
      ext <;> simp
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      have hp1 := p.1.isLt
      have hi_eq : p.2 = (⟨p.2.val, by omega⟩ : Fin (m + 2)).castSucc := by ext; rfl
      have hpt : prismTuple f z p.1 ∘ p.2.succAbove =
          prismTuple f (z ∘ (⟨p.2.val, by omega⟩ : Fin (m + 2)).succAbove) ⟨p.1.val - 1, by omega⟩ := by
        conv_lhs => rw [hi_eq]
        exact prismTuple_face_lt f z ⟨p.2.val, by omega⟩ p.1 hlt
      simp only [F, G]
      rw [hpt]
      have hexp : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
      rw [hexp, pow_succ, mul_neg_one, neg_smul]
  have hcancel2 : ∑ p ∈ S_gt, F p.1 p.2 = -(∑ p ∈ T_lt, G p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp => (⟨p.2.val - 1, by
      have := (Finset.mem_filter.mp hp).2; have := p.2.isLt; omega⟩,
      ⟨p.1.val, by have := (Finset.mem_filter.mp hp).2; have := p.2.isLt; omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      have := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        by simp; omega⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hfst : p₁.2.val - 1 = p₂.2.val - 1 := congrArg (fun x => x.1.val) h
      have hsnd : p₁.1.val = p₂.1.val := congrArg (fun x => x.2.val) h
      exact Prod.ext (Fin.ext hsnd) (Fin.ext (by omega))
    · intro q hq
      have hlt := (Finset.mem_filter.mp hq).2
      have hq1 := q.1.isLt
      have hq2 := q.2.isLt
      refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          by simp; omega⟩, ?_⟩
      ext <;> simp
    · intro p hp
      have hgt : p.1.val + 1 < p.2.val := (Finset.mem_filter.mp hp).2
      have hp2 := p.2.isLt
      have hi_eq : p.2 = (⟨p.2.val - 1, by omega⟩ : Fin (m + 2)).succ := by
        ext; simp; omega
      have hpt : prismTuple f z p.1 ∘ p.2.succAbove =
          prismTuple f (z ∘ (⟨p.2.val - 1, by omega⟩ : Fin (m + 2)).succAbove) ⟨p.1.val, by omega⟩ := by
        conv_lhs => rw [hi_eq]
        exact prismTuple_face_gt f z ⟨p.2.val - 1, by omega⟩ p.1 (by simp; omega)
      simp only [F, G]
      rw [hpt]
      have hexp : p.1.val + p.2.val = ((p.2.val - 1) + p.1.val) + 1 := by omega
      rw [hexp, pow_succ, mul_neg_one, neg_smul]
  have hEq : ∑ p ∈ S_eq, F p.1 p.2 = ∑ a : Fin (m + 2), F a a.castSucc := by
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      ext
      · exact congrArg Fin.val h
      · rw [h1, h2, congrArg Fin.val h]
    · intro a _
      exact ⟨(a, a.castSucc),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      have : p.2 = p.1.castSucc := by ext; exact h1
      rw [this]
  have hS1 : ∑ p ∈ S_s1, F p.1 p.2 = ∑ a : Fin (m + 2), F a a.succ := by
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      ext
      · exact congrArg Fin.val h
      · rw [h1, h2, congrArg Fin.val h]
    · intro a _
      exact ⟨(a, a.succ),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      have : p.2 = p.1.succ := by ext; exact h1
      rw [this]
  have hdiag : (∑ a : Fin (m + 2), F a a.castSucc) + (∑ a : Fin (m + 2), F a a.succ) =
      Finsupp.single (f ∘ z) 1 - Finsupp.single z 1 := by
    rw [Fin.sum_univ_succ (f := fun a : Fin (m + 2) => F a a.castSucc),
      Fin.sum_univ_castSucc (f := fun a : Fin (m + 2) => F a a.succ)]
    have hpair : (∑ a : Fin (m + 1), F a.succ a.succ.castSucc) +
        (∑ a : Fin (m + 1), F a.castSucc a.castSucc.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsc : a.castSucc.succ = a.succ.castSucc := by ext; rfl
      simp only [F, hsc, prismTuple_face_diag f z a]
      have h1 : (-1 : ℚ) ^ (a.succ.val + a.succ.castSucc.val) = 1 := by
        have : a.succ.val + a.succ.castSucc.val = 2 * (a.val + 1) := by simp; omega
        rw [this, pow_mul]; norm_num
      have h2 : (-1 : ℚ) ^ (a.castSucc.val + a.succ.castSucc.val) = -1 := by
        have : a.castSucc.val + a.succ.castSucc.val = 2 * a.val + 1 := by simp; omega
        rw [this, pow_succ, pow_mul]; norm_num
      rw [h1, h2, one_smul, neg_one_smul, add_neg_cancel]
    have hfirst : F 0 (0 : Fin (m + 2)).castSucc = Finsupp.single (f ∘ z) 1 := by
      simp only [F, Fin.castSucc_zero, Fin.val_zero, add_zero, pow_zero, one_smul,
        prismTuple_face_same_zero]
    have hlast : F (Fin.last (m + 1)) (Fin.last (m + 1)).succ = -Finsupp.single z 1 := by
      simp only [F]
      have h1 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := by ext; rfl
      rw [h1, prismTuple_face_same_last]
      have h2 : (Fin.last (m + 1)).val + (Fin.last (m + 2)).val = 2 * (m + 1) + 1 := by
        simp; omega
      rw [h2, pow_succ, pow_mul]
      norm_num
    calc (F 0 (0 : Fin (m + 2)).castSucc + ∑ a : Fin (m + 1), F a.succ a.succ.castSucc) +
          ((∑ a : Fin (m + 1), F a.castSucc a.castSucc.succ) +
            F (Fin.last (m + 1)) (Fin.last (m + 1)).succ)
        = F 0 (0 : Fin (m + 2)).castSucc + F (Fin.last (m + 1)) (Fin.last (m + 1)).succ +
          ((∑ a : Fin (m + 1), F a.succ a.succ.castSucc) +
            ∑ a : Fin (m + 1), F a.castSucc a.castSucc.succ) := by abel
      _ = Finsupp.single (f ∘ z) 1 + (-Finsupp.single z 1) + 0 := by
          rw [hfirst, hlast, hpair]
      _ = Finsupp.single (f ∘ z) 1 - Finsupp.single z 1 := by
          rw [add_zero, sub_eq_add_neg]
  rw [hpart, hpart2, hcancel1, hcancel2, hEq, hS1]
  abel_nf
  rw [hdiag, sub_eq_add_neg, neg_one_smul]

private lemma vertex_boundary_comm {d : ℕ} {E : Type*} [TopologicalSpace E] (u : Chain (d + 1) E) :
    let V1 : Chain (d + 1) E →ₗ[ℚ] ((Fin (d + 2) → E) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun s => Finsupp.single
        (fun i : Fin (d + 2) => s (_root_.stdSimplex.vertex i)) (1 : ℚ))
    let V0 : Chain d E →ₗ[ℚ] ((Fin (d + 1) → E) →₀ ℚ) :=
      Finsupp.linearCombination ℚ (fun s => Finsupp.single
        (fun i : Fin (d + 1) => s (_root_.stdSimplex.vertex i)) (1 : ℚ))
    tupleBoundary d (V1 u) = V0 (boundary d u) := by
  intro V1 V0
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single s q =>
    simp only [V1, V0, boundary, tupleBoundary, Finsupp.linearCombination_single, map_smul, map_sum,
      one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext j
    exact (simplexFace_vertex_val s i j).symm

/- Functional separation over ℚ -/
private lemma exists_separating_functional {n q : ℕ} {X Y : Set (HSpace n)}
    {c : Chain q (HSpace n)}
    (hnot : ¬ ∃ a : Chain q (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (q + 1) (HSpace n), ChainIn X b ∧ boundary q b = c - a) :
    ∃ φ : Chain q (HSpace n) →ₗ[ℚ] ℚ,
      φ c = 1 ∧
      (∀ b : Chain (q + 1) (HSpace n), ChainIn X b → φ (boundary q b) = 0) ∧
      (∀ a : Chain q (HSpace n), ChainIn Y a → IsCycle a → φ a = 0) := by
  let S_Y : Submodule ℚ (Chain q (HSpace n)) :=
    { carrier := {a | ChainIn Y a ∧ IsCycle a}
      add_mem' := fun {a₁ a₂} h₁ h₂ => ⟨by
        intro s hs t
        by_cases h : a₁ s = 0
        · exact h₂.1 s (fun h' => hs (by rw [Finsupp.add_apply, h, h', add_zero])) t
        · exact h₁.1 s h t, by
        cases q with
        | zero => trivial
        | succ j => exact show boundary j (a₁ + a₂) = 0 by rw [map_add, h₁.2, h₂.2, add_zero]⟩
      zero_mem' := ⟨fun _ h => absurd rfl h, by
        cases q with
        | zero => trivial
        | succ j => exact map_zero _⟩
      smul_mem' := fun r {a} h => ⟨fun s hs t => h.1 s (fun h0 => hs (by simp [h0])) t, by
        cases q with
        | zero => trivial
        | succ j => exact show boundary j (r • a) = 0 by rw [map_smul, h.2, smul_zero]⟩ }
  let S_X : Submodule ℚ (Chain (q + 1) (HSpace n)) :=
    { carrier := {b | ChainIn X b}
      add_mem' := fun {b₁ b₂} h₁ h₂ s hs t => by
        by_cases h : b₁ s = 0
        · exact h₂ s (fun h' => hs (by rw [Finsupp.add_apply, h, h', add_zero])) t
        · exact h₁ s h t
      zero_mem' := fun _ h => absurd rfl h
      smul_mem' := fun r {b} h s hs t => h s (fun h0 => hs (by simp [h0])) t }
  let P : Submodule ℚ (Chain q (HSpace n)) := S_Y ⊔ S_X.map (boundary q)
  have hcnot : c ∉ P := by
    intro hcP
    rw [Submodule.mem_sup] at hcP
    obtain ⟨a, ha, u, hu, hau⟩ := hcP
    rw [Submodule.mem_map] at hu
    obtain ⟨b, hb, rfl⟩ := hu
    exact hnot ⟨a, ha.1, ha.2, b, hb, by rw [← hau]; abel⟩
  obtain ⟨f, hfc, hker⟩ := Submodule.exists_le_ker_of_notMem hcnot
  let φ : Chain q (HSpace n) →ₗ[ℚ] ℚ := (f c)⁻¹ • f
  refine ⟨φ, ?_, ?_, ?_⟩
  · simp [φ, inv_mul_cancel₀ hfc]
  · intro b hb
    have hmem : boundary q b ∈ P :=
      Submodule.mem_sup_right (Submodule.mem_map_of_mem hb)
    have hf0 : f (boundary q b) = 0 := LinearMap.mem_ker.mp (hker hmem)
    simp [φ, hf0]
  · intro a ha hcy
    have hmem : a ∈ P := Submodule.mem_sup_left ⟨ha, hcy⟩
    have hf0 : f a = 0 := LinearMap.mem_ker.mp (hker hmem)
    simp [φ, hf0]

private lemma tuple_snap_eval {n d : ℕ} {X : Set (HSpace n)} {r : ℝ} (hr : 0 < r)
    {L : ((Fin (d + 2) → HSpace n) →₀ ℚ) →ₗ[ℚ] ℚ}
    (hL_cocycle : ∀ b : Fin (d + 3) → HSpace n, (∀ i, b i ∈ X) →
      (∀ i l, dist (b i) (b l) < r) → L (tupleBoundary (d + 1) (Finsupp.single b 1)) = 0)
    {f_snap : HSpace n → HSpace n}
    (hfX : ∀ y, f_snap y ∈ X)
    (hf_near : ∀ y ∈ X, dist y (f_snap y) < r / 8)
    {u : Chain (d + 1) (HSpace n)} (huX : ChainIn X u) (hu_cyc : IsCycle u)
    (hmesh : ∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < r / 8) :
    let V_u : (Fin (d + 2) → HSpace n) →₀ ℚ :=
      Finsupp.linearCombination ℚ (fun s : Simplex (d + 1) (HSpace n) =>
        Finsupp.single (fun i : Fin (d + 2) => s (_root_.stdSimplex.vertex i)) (1 : ℚ)) u
    L (tupleMap (d + 1) f_snap V_u) = L V_u := by
  intro V_u
  have hbd0 : tupleBoundary d V_u = 0 := by
    rw [vertex_boundary_comm u]
    have : boundary d u = 0 := hu_cyc
    rw [this, map_zero]
  have hhom : ∀ w : (Fin (d + 2) → HSpace n) →₀ ℚ,
      tupleBoundary (d + 1) (tuplePrism (d + 1) f_snap w) +
        tuplePrism d f_snap (tupleBoundary d w) =
      tupleMap (d + 1) f_snap w - w := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp only [map_zero, add_zero, sub_self]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add]
      calc (tupleBoundary (d + 1) (tuplePrism (d + 1) f_snap x) +
              tupleBoundary (d + 1) (tuplePrism (d + 1) f_snap y)) +
            (tuplePrism d f_snap (tupleBoundary d x) +
              tuplePrism d f_snap (tupleBoundary d y))
          = (tupleBoundary (d + 1) (tuplePrism (d + 1) f_snap x) +
              tuplePrism d f_snap (tupleBoundary d x)) +
            (tupleBoundary (d + 1) (tuplePrism (d + 1) f_snap y) +
              tuplePrism d f_snap (tupleBoundary d y)) := by abel
        _ = (tupleMap (d + 1) f_snap x - x) + (tupleMap (d + 1) f_snap y - y) := by rw [hx, hy]
        _ = tupleMap (d + 1) f_snap x + tupleMap (d + 1) f_snap y - (x + y) := by abel
    | single z q =>
      have h1 := tuplePrism_homotopy d f_snap z
      have hsq : Finsupp.single z q = q • Finsupp.single z (1 : ℚ) := by
        simp [Finsupp.smul_single]
      rw [hsq, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, h1, smul_sub]
      simp only [tupleMap, Finsupp.linearCombination_single, one_smul]
  have hhom_u := hhom V_u
  rw [hbd0, map_zero, add_zero] at hhom_u
  have hVu_sum : V_u = ∑ s ∈ u.support, u s •
      Finsupp.single (fun i : Fin (d + 2) => s (_root_.stdSimplex.vertex i)) (1 : ℚ) := by
    unfold V_u
    conv_lhs => rw [← atom_decomp u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, one_smul]
  have hLbd0 : L (tupleBoundary (d + 1) (tuplePrism (d + 1) f_snap V_u)) = 0 := by
    rw [hVu_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hsne : u s ≠ 0 := Finsupp.mem_support_iff.mp hs
    rw [map_smul, map_smul, map_smul]
    let z : Fin (d + 2) → HSpace n := fun i => s (_root_.stdSimplex.vertex i)
    suffices L (tupleBoundary (d + 1) (tuplePrism (d + 1) f_snap (Finsupp.single z 1))) = 0 by
      rw [this, smul_zero]
    simp only [tuplePrism, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hzX : ∀ i : Fin (d + 2), z i ∈ X := fun i => huX s hsne _
    have hzdiam : ∀ i l : Fin (d + 2), dist (z i) (z l) < r / 8 := fun i l => hmesh s hsne _ _
    have hbX : ∀ i : Fin (d + 3), prismTuple f_snap z a i ∈ X := by
      intro i; unfold prismTuple; split_ifs
      · exact hzX _
      · exact hfX _
    have hbdiam : ∀ i l : Fin (d + 3),
        dist (prismTuple f_snap z a i) (prismTuple f_snap z a l) < r := by
      intro i l
      have hpt : ∀ t : Fin (d + 3), ∃ j : Fin (d + 2),
          dist (prismTuple f_snap z a t) (z j) < r / 8 := by
        intro t; unfold prismTuple; split_ifs
        · exact ⟨⟨t.val, by omega⟩, by rw [dist_self]; linarith⟩
        · exact ⟨⟨t.val - 1, by omega⟩, by
            rw [dist_comm]; exact hf_near _ (hzX _)⟩
      obtain ⟨ji, hji⟩ := hpt i
      obtain ⟨jl, hjl⟩ := hpt l
      calc dist (prismTuple f_snap z a i) (prismTuple f_snap z a l)
          ≤ dist (prismTuple f_snap z a i) (z ji) +
            (dist (z ji) (z jl) + dist (z jl) (prismTuple f_snap z a l)) :=
            le_trans (dist_triangle _ (z ji) _)
              (add_le_add le_rfl (dist_triangle _ (z jl) _))
        _ = dist (prismTuple f_snap z a i) (z ji) +
            (dist (z ji) (z jl) + dist (prismTuple f_snap z a l) (z jl)) := by
            rw [dist_comm (z jl)]
        _ < r / 8 + (r / 8 + r / 8) :=
            add_lt_add hji (add_lt_add (hzdiam ji jl) hjl)
        _ < r := by linarith
    rw [hL_cocycle _ hbX hbdiam, smul_zero]
  have h0 : L (tupleMap (d + 1) f_snap V_u - V_u) = 0 := by
    rw [← hhom_u]; exact hLbd0
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma contDiff_nat_of_CInf {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ CInf f) (i : ℕ) :
    ContDiff ℝ i f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

/- =========================================================================
   CORE SEPARATION THEOREM IN DEGREE d + 1 (ZERO Fin.cast OVERHEAD)
   ========================================================================= -/

private lemma relative_de_rham_separation_succ (n d : ℕ) (X Y : Set (HSpace n))
    (hX : ProjAlg n X) (hYX : Y ⊆ X) (hY : ProjAlg n Y)
    (c : Chain (d + 1) (HSpace n)) (hcX : ChainIn X c)
    (hc_sm : IsSmoothChain c) (hc_cyc : IsCycle c)
    (hnot : ¬ ∃ a : Chain (d + 1) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (d + 2) (HSpace n), ChainIn X b ∧ boundary (d + 1) b = c - a) :
    ∃ β : AmbientForm (HSpace n) (d + 1),
      (period β c = 1 ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
        ∀ x ∈ X, extDeriv β x = 0) ∧
      ∃ V : Set (HSpace n), IsOpen V ∧ Y ⊆ V ∧ ∀ x ∈ V, β x = 0 := by
  -- 1. Functional separation over ℚ
  obtain ⟨φ, hφc, hφ_bdry, hφ_Y⟩ := exists_separating_functional hnot
  -- 2. Relative tuple-cocycle representation
  obtain ⟨r, hr, L, hL_cocycle, hL_nearY, hL_eval⟩ :=
    HodgePair.Rel.relative_comparison n (d + 1) X Y hX hYX hY φ hφ_bdry hφ_Y
  -- 3. Smooth partition of unity around compact X
  obtain ⟨M, pts, ρ, W₁, hptsX, hW₁_open, hXW₁, hρ_sm, hρ_sum, hρ_supp, hX_near⟩ :=
    exists_good_pou (projective_compact hX) hr
  -- Choose snap map idx : HSpace n → Fin M
  let idx : HSpace n → Fin M := fun y =>
    if hy : y ∈ X then Classical.choose (hX_near y hy) else
      if hM : 0 < M then ⟨0, hM⟩ else Fin.elim0 (by
        exfalso
        have hne : c ≠ 0 := by
          intro hc0; rw [hc0, map_zero] at hφc; norm_num at hφc
        obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
        have hyX : s (_root_.stdSimplex.vertex 0) ∈ X := hcX s (Finsupp.mem_support_iff.mp hs) _
        obtain ⟨i, _⟩ := hX_near _ hyX
        exact Nat.not_lt_zero _ (lt_of_lt_of_le i.isLt (Nat.eq_zero_of_not_pos hM).le))
  have hidx_near : ∀ y ∈ X, dist y (pts (idx y)) < r / 8 := by
    intro y hy
    simp only [idx, dif_pos hy]
    exact Classical.choose_spec (hX_near y hy)
  -- Čech cocycle α : (Fin (d + 2) → Fin M) → ℂ
  let α : (Fin (d + 2) → Fin M) → ℂ := fun I =>
    (L (Finsupp.single (fun a : Fin (d + 2) => pts (I a)) 1) : ℂ)
  have hα_cocycle : ∀ J : Fin (d + 3) → Fin M,
      (∀ a b, dist (pts (J a)) (pts (J b)) < r) →
      ∑ a : Fin (d + 3), ((-1 : ℂ) ^ a.val) * α (J ∘ a.succAbove) = 0 := by
    intro J hJdiam
    have hL0 := hL_cocycle (fun a => pts (J a)) (fun a => hptsX _) hJdiam
    simp only [Finsupp.linearCombination_single, one_smul, map_sum, map_smul] at hL0
    have hcast : ((∑ i : Fin (d + 3), (-1 : ℚ) ^ i.val •
        L (Finsupp.single ((fun a => pts (J a)) ∘ i.succAbove) 1) : ℚ) : ℂ) = 0 := by
      rw [hL0, Rat.cast_zero]
    rw [Rat.cast_sum] at hcast
    rw [← hcast]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [α, smul_eq_mul, Function.comp_def]
  -- Open neighborhood V of Y
  let V : Set (HSpace n) := {y | ∃ z ∈ Y, dist y z < r / 2}
  have hV_open : IsOpen V := by
    have : V = ⋃ z ∈ Y, Metric.ball z (r / 2) := by
      ext y; simp [V, Metric.mem_ball]
    rw [this]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hYV : Y ⊆ V := fun y hy => ⟨y, hy, by rw [dist_self]; linarith⟩
  have hvan : ∀ y ∈ V, ∀ j : Fin M, ρ j y ≠ 0 → ∀ J : Fin (d + 2) → Fin M, J 0 = j → α J = 0 := by
    intro y ⟨z, hzY, hyz⟩ j hρj J hJ0
    have hyj : dist y (pts j) < r / 4 := hρ_supp j y hρj
    have hdist : dist (pts j) z < r := by
      calc dist (pts j) z ≤ dist (pts j) y + dist y z := dist_triangle _ _ _
        _ = dist y (pts j) + dist y z := by rw [dist_comm]
        _ < r / 4 + r / 2 := add_lt_add hyj hyz
        _ < r := by linarith
    unfold α
    have hL0 : L (Finsupp.single (fun a : Fin (d + 2) => pts (J a)) 1) = 0 :=
      hL_nearY _ (fun a => hptsX _) ⟨z, hzY, by simpa [hJ0] using hdist⟩
    rw [hL0, Rat.cast_zero]
  -- 4. Bott-Tu top form β₀ and sign-adjusted β := awSign d (d + 1) • β₀
  let β₀ : AmbientForm (HSpace n) (d + 1) :=
    btForm ρ α (d + 1) 0 (zero_add (d + 1)) Fin.elim0
  let β : AmbientForm (HSpace n) (d + 1) := fun y => awSign d (d + 1) • β₀ y
  have hβ₀_sm : ContDiff ℝ CInf β₀ :=
    btForm_contDiff hρ_sm α (d + 1) 0 (zero_add (d + 1)) Fin.elim0
  have hβ_sm : ContDiff ℝ CInf β := hβ₀_sm.const_smul (awSign d (d + 1))
  have hβ_van : ∀ y ∈ V, β y = 0 := by
    intro y hy
    have h0 := btForm_eq_zero_on_open hV_open hvan (d + 1) 0 (zero_add (d + 1)) Fin.elim0 y hy
    change awSign d (d + 1) • β₀ y = 0
    rw [show β₀ y = 0 from h0]
    ext v; simp
  have hβ_closed_W₁ : ∀ y ∈ W₁, extDeriv β y = 0 := by
    intro y hyW
    have hcech := btForm_cech_and_closed hW₁_open hρ_sm hρ_sum hρ_supp hα_cocycle
    have hex : ∃ i₀ : Fin M, ρ i₀ y ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin M, ρ i y = 0 := Finset.sum_eq_zero fun i _ => h i
      linarith [hρ_sum y hyW]
    obtain ⟨i₀, hi₀⟩ := hex
    have hyi₀ : dist y (pts i₀) < r / 4 := hρ_supp i₀ y hi₀
    let U : Set (HSpace n) := W₁ ∩ Metric.ball (pts i₀) (r / 4)
    have hUopen : IsOpen U := hW₁_open.inter Metric.isOpen_ball
    have hyU : y ∈ U := ⟨hyW, Metric.mem_ball.mpr hyi₀⟩
    have hev0 : β₀ =ᶠ[𝓝 y] extDeriv (btForm ρ α d 1 (by omega) (fun _ => i₀)) := by
      filter_upwards [hUopen.mem_nhds hyU] with z hz
      have h1 := (hcech (d + 1) 0 (zero_add (d + 1))).1 (fun _ : Fin 1 => i₀) z
        hz.1 fun a => by fin_cases a; exact Metric.mem_ball.mp hz.2
      change ∑ a : Fin 1, ((-1 : ℂ) ^ a.val) •
        btForm ρ α (d + 1) 0 (zero_add (d + 1)) ((fun _ : Fin 1 => i₀) ∘ a.succAbove) z =
        extDeriv (btForm ρ α d 1 (by omega) (fun _ : Fin 1 => i₀)) z at h1
      rw [Fin.sum_univ_one] at h1
      simp only [Fin.val_zero, pow_zero, one_smul] at h1
      have helim : (fun _ : Fin 1 => i₀) ∘ (0 : Fin 1).succAbove = Fin.elim0 := by
        funext a; exact a.elim0
      rw [helim] at h1
      exact h1
    have hde0 : extDeriv β₀ y = 0 := by
      rw [hev0.extDeriv_eq]
      exact extDeriv_extDeriv_apply
        (btForm_contDiff hρ_sm α d 1 (by omega) (fun _ => i₀)).contDiffAt minSmoothness_two_le_CInf
    rw [show β = fun z => awSign d (d + 1) • β₀ z from rfl,
      extDeriv_csmul (awSign d (d + 1)) β₀ (hβ₀_sm.contDiffAt.differentiableAt (by simp [CInf])),
      hde0, smul_zero]
  -- 5. Compute period β c = 1 via subdivision + AW telescope + tuple prism
  have hperiod : period β c = 1 := by
    have hδ : 0 < r / 8 := by linarith
    obtain ⟨m_sub, hmesh⟩ := (mesh c hδ).exists
    let u : Chain (d + 1) (HSpace n) := (subdivChain (d + 1))^[m_sub] c
    have huX : ChainIn X u := chainIn_subdivIter m_sub hcX
    have hu_sm : IsSmoothChain u := smooth_iter hc_sm m_sub
    have hu_cyc : IsCycle u := isCycle_subdivIter m_sub hc_cyc
    have hβ_nat : ∀ i : ℕ, ContDiff ℝ i β := contDiff_nat_of_CInf hβ_sm
    have hper_eq : period β u = period β c :=
      period_iter (by omega : 1 ≤ d + 1) hc_sm hc_cyc m_sub hβ_nat
    obtain ⟨b_sub, hbX, hb_eq⟩ := exists_homotopy_subdivIter m_sub hcX hc_cyc
    have hφu : φ u = 1 := by
      have h0 := hφ_bdry b_sub hbX
      rw [hb_eq, map_sub, sub_eq_zero] at h0
      rw [← h0, hφc]
    let V_u : (Fin (d + 2) → HSpace n) →₀ ℚ :=
      Finsupp.linearCombination ℚ (fun s : Simplex (d + 1) (HSpace n) =>
        Finsupp.single (fun i : Fin (d + 2) => s (_root_.stdSimplex.vertex i)) (1 : ℚ)) u
    have hLu : L V_u = 1 := by
      have hmesh_r : ∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < r := fun s hs x y =>
        lt_trans (hmesh s hs x y) (by linarith)
      rw [← hL_eval u huX hu_cyc hmesh_r, hφu]
    let f_snap : HSpace n → HSpace n := fun y => pts (idx y)
    have hL_snap : L (tupleMap (d + 1) f_snap V_u) = L V_u :=
      tuple_snap_eval hr hL_cocycle (fun _ => hptsX _) hidx_near huX hu_cyc hmesh
    rw [← hper_eq]
    have htele := aw_telescope hW₁_open hρ_sm hρ_sum hρ_supp hα_cocycle idx
    let Ktot : Simplex d (HSpace n) → ℂ := fun τ =>
      ∑ q : Fin (d + 1), awSign d q.val *
        simplexPeriod (btForm ρ α q.val (d - q.val + 1) (by omega)
          (frontIdx idx (d - q.val) (by omega) τ))
          (backFace (d - q.val) q.val (by omega) τ)
    have hu_tele : ∀ s ∈ u.support,
        α (frontIdx idx (d + 1) le_rfl s) - awSign d (d + 1) * simplexPeriod β₀ s =
        ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * Ktot (simplexFace s j) := by
      intro s hs
      have hsne : u s ≠ 0 := Finsupp.mem_support_iff.mp hs
      refine htele s (hu_sm s hsne) (fun t => hXW₁ (huX s hsne t)) (fun t a => ?_)
      calc dist (s t) (pts (idx (s (_root_.stdSimplex.vertex a))))
          ≤ dist (s t) (s (_root_.stdSimplex.vertex a)) +
            dist (s (_root_.stdSimplex.vertex a)) (pts (idx (s (_root_.stdSimplex.vertex a)))) :=
            dist_triangle _ _ _
        _ < r / 8 + r / 8 := add_lt_add (hmesh s hsne t _) (hidx_near _ (huX s hsne _))
        _ = r / 4 := by ring
    have hsum_rhs : ∑ s ∈ u.support, (u s : ℂ) *
        ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * Ktot (simplexFace s j) = 0 := by
      let P : Chain d (HSpace n) →ₗ[ℚ] ℂ := Finsupp.linearCombination ℚ Ktot
      have hP0 : P (boundary d u) = 0 := by
        have : boundary d u = 0 := hu_cyc
        rw [this, map_zero]
      rw [← atom_decomp u, map_sum, map_sum] at hP0
      rw [← hP0]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_smul, boundary_single, one_smul, map_sum]
      simp only [P, Finsupp.linearCombination_single, Rat.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    have hsum_lhs : (∑ s ∈ u.support, (u s : ℂ) * α (frontIdx idx (d + 1) le_rfl s)) -
        (∑ s ∈ u.support, (u s : ℂ) * (awSign d (d + 1) * simplexPeriod β₀ s)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ s ∈ u.support, ((u s : ℂ) * α (frontIdx idx (d + 1) le_rfl s) -
            (u s : ℂ) * (awSign d (d + 1) * simplexPeriod β₀ s))
          = ∑ s ∈ u.support, (u s : ℂ) *
              (α (frontIdx idx (d + 1) le_rfl s) - awSign d (d + 1) * simplexPeriod β₀ s) :=
            Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s ∈ u.support, (u s : ℂ) *
              ∑ j : Fin (d + 2), ((-1 : ℂ) ^ j.val) * Ktot (simplexFace s j) :=
            Finset.sum_congr rfl fun s hs => congrArg _ (hu_tele s hs)
        _ = 0 := hsum_rhs
    have hfirst_sum : (∑ s ∈ u.support, (u s : ℂ) * α (frontIdx idx (d + 1) le_rfl s)) = 1 := by
      have h1 : (L (tupleMap (d + 1) f_snap V_u) : ℂ) = 1 := by
        rw [hL_snap, hLu, Rat.cast_one]
      rw [← h1]
      have h2 : L (tupleMap (d + 1) f_snap V_u) =
          ∑ s ∈ u.support, u s *
            L (Finsupp.single (fun a : Fin (d + 2) => pts (idx (s (_root_.stdSimplex.vertex a)))) 1) := by
        have hVu : V_u = ∑ s ∈ u.support, u s •
            Finsupp.single (fun i : Fin (d + 2) => s (_root_.stdSimplex.vertex i)) (1 : ℚ) := by
          unfold V_u
          conv_lhs => rw [← atom_decomp u]
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_smul, Finsupp.linearCombination_single, one_smul]
        rw [hVu, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, map_smul, tupleMap, Finsupp.linearCombination_single, one_smul]
        rfl
      rw [h2, Rat.cast_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Rat.cast_mul]
      rfl
    have hsecond_sum : (∑ s ∈ u.support, (u s : ℂ) * (awSign d (d + 1) * simplexPeriod β₀ s)) =
        period β u := by
      unfold period
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsp : simplexPeriod β s = awSign d (d + 1) * simplexPeriod β₀ s := by
        unfold simplexPeriod β
        dsimp only
        simp only [ContinuousAlternatingMap.smul_apply]
        rw [integral_smul]
        rfl
      rw [hsp]
    rw [hfirst_sum, hsecond_sum, sub_eq_zero] at hsum_lhs
    exact hsum_lhs.symm
  refine ⟨β, ⟨hperiod, contDiff_nat_of_CInf hβ_sm,
    fun x hx => hβ_closed_W₁ x (hXW₁ hx)⟩, V, hV_open, hYV, hβ_van⟩

private lemma relative_de_rham_separation_pos (n m : ℕ) (hm : 1 ≤ m) (X Y : Set (HSpace n))
    (hX : ProjAlg n X) (hYX : Y ⊆ X) (hY : ProjAlg n Y)
    (c : Chain m (HSpace n)) (hcX : ChainIn X c)
    (hc_sm : IsSmoothChain c) (hc_cyc : IsCycle c)
    (hnot : ¬ ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c - a) :
    ∃ β : AmbientForm (HSpace n) m,
      (period β c = 1 ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
        ∀ x ∈ X, extDeriv β x = 0) ∧
      ∃ V : Set (HSpace n), IsOpen V ∧ Y ⊆ V ∧ ∀ x ∈ V, β x = 0 := by
  cases m with
  | zero => omega
  | succ d => exact relative_de_rham_separation_succ n d X Y hX hYX hY c hcX hc_sm hc_cyc hnot

theorem relative_de_rham_separation :
    OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1.H2 := by
  intro n k X Y hX hk hYX hY c hcX hc_sm hc_cyc hnot
  obtain ⟨β, ⟨hper, hsm, hcl⟩, V, hV_open, hYV, hvan⟩ :=
    relative_de_rham_separation_pos n (2 * k) (by omega) X Y hX.1 hYX hY.1 c hcX hc_sm hc_cyc hnot
  refine ⟨β, ⟨hper, hsm, ?_⟩, V, hV_open, hYV, hvan⟩
  intro U g hg u hu v
  rw [hcl _ (hg.2.2 u hu).2]
  simp

end

end HodgeRelDeRham.BottTu

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1.H2 :=
  HodgeRelDeRham.BottTu.relative_de_rham_separation
