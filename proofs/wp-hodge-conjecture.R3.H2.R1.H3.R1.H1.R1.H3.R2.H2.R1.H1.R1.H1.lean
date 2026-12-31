import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1
import Mathlib
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R2.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420123
noncomputable section
namespace SupportProjective

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_mono' {k : ℕ} {X Y : Set E} (h : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn Y c := fun s hs t => h (hc s hs t)

theorem isCycle_zero' {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (map_zero (boundary j) : boundary j (0 : Chain (j + 1) E) = 0)

end Basic

section Projective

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

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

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

theorem projAlg_empty' (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

theorem projAlg_finset {n : ℕ} (S : Finset (HSpace n))
    (hS : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y) :
    ProjAlg n (S : Set (HSpace n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using projAlg_empty' n
  | @insert y s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    obtain ⟨w, hw, rfl⟩ := hS y (Finset.mem_insert_self y s)
    exact projAlg_union (projAlg_singleton hw) (ih fun u hu => hS u (Finset.mem_insert_of_mem hu))

/-- One linear form avoiding finitely many nonzero vectors (proper subspaces are Haar-null). -/
theorem exists_dot_ne_zero {n : ℕ} (W : Finset (Fin (n + 1) → ℂ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ v : Fin (n + 1) → ℂ, ∀ w ∈ W, (∑ i, v i * w i) ≠ 0 := by
  classical
  let S : (Fin (n + 1) → ℂ) → Submodule ℝ (Fin (n + 1) → ℂ) := fun w =>
    { carrier := {v | ∑ i, v i * w i = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, Pi.smul_apply, Complex.real_smul, mul_assoc,
          ← Finset.mul_sum] at ha ⊢
        rw [ha, mul_zero] }
  have hS : ∀ w ∈ W, S w ≠ ⊤ := by
    intro w hw htop
    have hmem : (fun i => star (w i)) ∈ S w := by rw [htop]; trivial
    have h0 : ∑ i, star (w i) * w i = 0 := hmem
    apply normSum_ne_zero' (hW w hw)
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hnull : Measure.addHaar (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) = 0 :=
    measure_iUnion_null (fun w => Measure.addHaar_submodule _ _ (hS w.1 w.2))
  have hne : (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) ≠ Set.univ := by
    intro h
    rw [h] at hnull
    exact (NeZero.ne (Measure.addHaar (Set.univ : Set (Fin (n + 1) → ℂ)))) hnull
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne
  exact ⟨v, fun w hw h => hv (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩)⟩

end Projective
end SupportProjective
end

-- Credit: @drdedge. Uniform slice lifting on arbitrary projective supports.
-- Smooth covers and homological descent are from @William7743 (#400606,
-- #402251). Compatible with both TFAE orderings. All prior credits are retained.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402251
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606

/-!
Smooth projective models for the homological image of an algebraic support.
Finite tests for wp-hodge-conjecture.R2.H3.R2.H2.R1.H1.
Credit: @William7743. Statement by @Hennyrick. Parent by @William7743.
The smooth cover, descent, padding and analytic tools below are adapted
from @William7743, PR #400606. We use the lift in arbitrary positive
degree. The new argument in SmallHodge.FiniteSources keeps the entire
map regular on the source while raising dimension, and preselects a
finite list of geometric tests by taking the span in a quotient.
-- Source: https://github.com/William7743/open-math-agents/blob/68116499be04dd5569910ca5bdd781d0716784a8/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean

The analytic argument uses a closed and dᶜ-closed representative of every
functional and a finite part of a tower of smooth covers. Vanishing on
the bottom term propagates through the tower. Rational separation gives
the required equality of homological images inside the ambient variety.

For the geometric input, project to a hypersurface and work over roots
of the discriminant. Separate colliding sections by successive blowups.
Orders along arcs through the boundary control termination. The final
product construction puts every branch in the requested dimension, and
the projection maps preserve the support bound.

Adaptations include the chain and analytic arguments of @scipher888
(#366223), the common-projection argument of @zxcipo753 and @William7743,
and the argument for two generators in Mathlib/FieldTheory/PrimitiveElement.lean
at 0df444a360eaa60ab8c11dca51a86af692955474. Sources are identified below.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Uniform bound for a scalar family, using the directional Cauchy
-- argument of @scipher888, PR #366223. The radius and sup bound
-- here are independent of the chosen cochain.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- The one-dimensional Cauchy bounds below adapt @scipher888, PR #366223.
-- Keep the complex derivative. We need continuity and a local Lipschitz
-- estimate on this derivative itself in the tangent incidence argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H3.R2.lean
-- Credit: @William7743. Git blob e38dc31754be1de08b49089995469873308b2fc8.
-- The concluding witness is retained, with a specified evaluation at the original matrix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean
-- Credit: @William7743 with earlier sources marked below. Only elementary
-- scaling and homogenization facts are duplicated to isolate dependencies.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
-- Adapted from the common-projection argument of @zxcipo753 and
-- @William7743, reductions/wp-hodge-conjecture.R2.H3.R2.lean, lines 254–273.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean#L275-L278
-- Countability argument from @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Modified convexity to star convexity. Extracted and adapted the retraction chain map.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Expose the subdivision operators and their carrier identities.
-- The two-open-sets bound below is strengthened to arbitrary chains,
-- simultaneously with the iteration count. No cycle is assumed.

noncomputable section

-- SchurEstimate
namespace SmallHodge.Spectral
open Filter Finset
open scoped Topology
variable {I J : Type} {w : I → J → ℝ} {c : ℝ}

structure Schur (w : I → J → ℝ) (c : ℝ) : Prop where
  pos : 0 ≤ c
  nn : ∀ i j, 0 ≤ w i j
  row : ∀ i (s : Finset J), ∑ j ∈ s, w i j ≤ c
  col : ∀ j (s : Finset I), ∑ i ∈ s, w i j ≤ c

theorem Schur.transpose (h : Schur w c) : Schur (fun j i => w i j) c :=
  ⟨h.pos,fun i j => h.nn j i,h.col,h.row⟩

theorem Schur.scale (h : Schur w c) {a : ℝ} (p : 0 ≤ a) :
    Schur (fun i j => a * w i j) (a*c) := by
  refine ⟨mul_nonneg p h.pos,fun i j => mul_nonneg p (h.nn i j),?_,?_⟩
  · intro i s
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row i s) p
  · intro j s
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.col j s) p

lemma weighted_row (h : Schur w c) (i : I) (s : Finset J) (x : J → ℝ) :
    (∑ j ∈ s, w i j * x j)^2 ≤ c * ∑ j ∈ s, w i j * x j ^ 2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (w i j))
    (fun j => Real.sqrt (w i j) * x j)
  simp only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (h.nn i _)] at e
  exact e.trans (mul_le_mul_of_nonneg_right (h.row i s)
    (Finset.sum_nonneg fun j _ => mul_nonneg (h.nn i j) (sq_nonneg _)))

lemma schur_finite (h : Schur w c) (t : Finset I) (s : Finset J)
    (x : J → ℝ) (y : I → ℝ) (bound : ∀ i, |y i| ≤ ∑ j ∈ s, w i j * x j) :
    ∑ i ∈ t, y i ^ 2 ≤ c^2 * ∑ j ∈ s, x j ^ 2 := by
  calc
    _ ≤ ∑ i ∈ t, c * ∑ j ∈ s, w i j * x j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (sq_le_sq.mpr ((bound i).trans (le_abs_self _))).trans (weighted_row h i s x)
    _ = c * ∑ j ∈ s, (∑ i ∈ t, w i j) * x j ^ 2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ c * ∑ j ∈ s, c * x j ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ h.pos
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h.col j t) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,sq,mul_assoc]

theorem schur_bound (h : Schur w c) {a b : ℝ} (pa : 0 ≤ a)
    {x : J → ℝ} {y : I → ℝ} (hx : HasSum (fun j => x j ^ 2) (a^2))
    (hy : HasSum (fun i => y i ^ 2) (b^2))
    (dom : ∀ i, ∃ f : Finset J → ℝ, Tendsto f atTop (𝓝 (y i)) ∧
      ∀ s, |f s| ≤ ∑ j ∈ s, w i j * x j) :
    b ≤ c * a := by
  choose f lim bound using dom
  have aux : b^2 ≤ (c*a)^2 := by
    apply hasSum_le_of_sum_le hy
    intro t
    apply le_of_tendsto (tendsto_finsetSum t (f := fun i s => (f i s)^2)
      (fun i _ => (lim i).pow 2))
    refine Eventually.of_forall fun s => ?_
    rw [mul_pow]
    refine (schur_finite h t s x (fun i => f i s) (fun i => bound i s)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (hx.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hx.tsum_eq
  exact le_of_sq_le_sq aux (mul_nonneg h.pos pa)
end SmallHodge.Spectral

-- CoefficientTail
namespace SmallHodge.Spectral
open Finset Set
variable {I E H G : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : I → ℝ} {f : E →ₗ[ℝ] I → ℂ} {A : E →ₗ[ℝ] H} {D : E →ₗ[ℝ] G}

structure Weights (w : I → ℝ) : Prop where
  one : ∀ i, 1 ≤ w i
  finite : ∀ R : ℝ, {i | w i < R}.Finite

def Reads (f : E →ₗ[ℝ] I → ℂ) (w : I → ℝ) (A : E →ₗ[ℝ] H) : Prop :=
  ∀ x, HasSum (fun i => (w i * ‖f x i‖)^2) (‖A x‖^2)

lemma Reads.low (h : Reads f (fun _ => 1) A) (x : E) :
    HasSum (fun i => ‖f x i‖^2) (‖A x‖^2) := by
  simpa only [one_mul] using h x

lemma Reads.dom (h : Reads f (fun _ => 1) A) (h' : Reads f w D)
    (one : ∀ i, 1 ≤ w i) (x : E) : ‖A x‖ ≤ ‖D x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply hasSum_le _ (h.low x) (h' x)
  intro i
  exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (one i)) 2

lemma Reads.le (h : Reads f (fun _ => 1) A) (x : E) (i : I) :
    ‖f x i‖ ≤ ‖A x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have t := h.low x
  simpa only [Finset.sum_singleton] using
    ((t.summable.sum_le_tsum {i} (fun _ _ => sq_nonneg _)).trans_eq t.tsum_eq)

lemma head_le (F s : Finset I) [DecidableEq I] (u : I → ℝ) {ρ : ℝ}
    (nn : ∀ i, 0 ≤ u i) (le : ∀ i ∈ F, u i ≤ ρ) :
    ∑ i ∈ s, (if i ∈ F then (u i)^2 else (0:ℝ)) ≤ (F.card:ℝ) * ρ^2 := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ F, (u i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ _i ∈ F, ρ^2 :=
      Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (nn i) (le i hi) _
    _ = _ := by simp

lemma tail_control (base : Reads f (fun _ => 1) A) (high : Reads f w D)
    {F : Finset I} {α ρ : ℝ} (tail : ∀ i ∉ F, 1 ≤ α*w i)
    (x : E) (hd : ∀ i ∈ F, ‖f x i‖ ≤ ρ) :
    ‖A x‖^2 ≤ (F.card:ℝ) * ρ^2 + (α * ‖D x‖)^2 := by
  classical
  apply hasSum_le_of_sum_le (base.low x)
  intro s
  let r (i : I) := (α*(w i*‖f x i‖))^2
  have hr : HasSum r ((α*‖D x‖)^2) := by
    simpa only [r,mul_pow] using (high x).mul_left (α^2)
  have e (i : I) : ‖f x i‖^2 ≤ (if i ∈ F then ‖f x i‖^2 else (0:ℝ)) + r i := by
    by_cases hi : i ∈ F
    · rw [if_pos hi]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [if_neg hi,zero_add]
      unfold r
      rw [← mul_assoc]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (tail i hi)) _
  refine (Finset.sum_le_sum (s := s) (fun i _ => e i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (head_le F s _ (fun _ => norm_nonneg _) hd)
    ((hr.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hr.tsum_eq)
end SmallHodge.Spectral

-- CoefficientMatrix
namespace SmallHodge.Spectral
open Filter
open scoped Topology
variable {I E : Type} [AddCommGroup E] [Module ℝ E]
    {Z : ℕ → Type} [∀ m, NormedAddCommGroup (Z m)] [∀ m, NormedSpace ℝ (Z m)]
    {f : E →ₗ[ℝ] I → ℂ} {w : I → ℝ} {D : ∀ m, E →ₗ[ℝ] Z m}
    {K : E →ₗ[ℝ] E} {M : I → I → ℂ}

def Layers (f : E →ₗ[ℝ] I → ℂ) (w : I → ℝ) (D : ∀ m, E →ₗ[ℝ] Z m) : Prop :=
  ∀ m, Reads f (fun i => w i ^ m) (D m)

theorem Layers.low (L : Layers f w D) : Reads f (fun _ => 1) (D 0) := by
  simpa only [pow_zero] using L 0

def Action (f : E →ₗ[ℝ] I → ℂ) (K : E →ₗ[ℝ] E) (M : I → I → ℂ) : Prop :=
  ∀ x i, HasSum (fun j => M i j * f x j) (f (K x) i)

def Gains (w : I → ℝ) (M : I → I → ℂ) : Prop :=
  ∀ m : ℕ, ∃ (b : I → I → ℝ) (c : ℝ), Schur b c ∧
    ∀ i j, w i ^ (m+1) * ‖M i j‖ ≤ b i j * w j ^ m

theorem matrix_gain (W : Weights w) (L : Layers f w D) (act : Action f K M)
    (gain : Gains w M) (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖D (m+1) (K x)‖ ≤ c * ‖D m x‖ := by
  obtain ⟨b,c,B,hb⟩ := gain m
  refine ⟨c,B.pos,?_⟩
  intro x
  refine schur_bound B (norm_nonneg _) (L m x) (L (m+1) (K x)) ?_
  intro i
  let s (J : Finset I) := ∑ j ∈ J, M i j * f x j
  have lim : Tendsto s atTop (𝓝 (f (K x) i)) := act x i
  refine ⟨fun J => w i^(m+1) * ‖s J‖,lim.norm.const_mul _,?_⟩
  intro J
  have pos : 0 ≤ w i ^ (m+1) := pow_nonneg (zero_le_one.trans (W.one i)) _
  rw [abs_of_nonneg (mul_nonneg pos (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) pos).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb i j) (norm_nonneg _)

def adjoint (M : I → I → ℂ) (i j : I) : ℂ := star (M j i)

structure Band (w : I → ℝ) (M : I → I → ℂ) (ρ b : I → I → ℝ) : Prop where
  radius : ∀ i j, 1 ≤ ρ i j
  toward : ∀ i j, w i ≤ ρ i j * w j
  away : ∀ i j, w j ≤ ρ i j * w i
  sums : ∃ C : ℝ, Schur b C
  decay : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, ρ i j ^ N * w j * ‖M i j‖ ≤ C * b i j
variable {ρ b : I → I → ℝ}

theorem Band.gains (h : Band w M ρ b) (W : Weights w) : Gains w M := by
  intro m
  obtain ⟨c,B⟩ := h.sums
  obtain ⟨C,p,est⟩ := h.decay (m+1)
  refine ⟨_,_,B.scale p,?_⟩
  intro i j
  have pi := zero_le_one.trans (W.one i)
  have pj := zero_le_one.trans (W.one j)
  calc
    _ ≤ (ρ i j * w j)^(m+1) * ‖M i j‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pi (h.toward i j) _) (norm_nonneg _)
    _ = (ρ i j ^ (m+1) * w j * ‖M i j‖) * w j ^ m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (est i j) (pow_nonneg pj _)

theorem Band.adjoint (h : Band w M ρ b) :
    Band w (Spectral.adjoint M) (fun i j => ρ j i) (fun i j => b j i) := by
  obtain ⟨c,B⟩ := h.sums
  refine ⟨fun i j => h.radius j i,fun i j => h.away j i,
    fun i j => h.toward j i,⟨c,B.transpose⟩,?_⟩
  intro N
  obtain ⟨C,p,est⟩ := h.decay (N+1)
  refine ⟨C,p,?_⟩
  intro i j
  have pos := pow_nonneg (zero_le_one.trans (h.radius j i)) N
  simp only [Spectral.adjoint,norm_star]
  refine le_trans ?_ (est j i)
  rw [pow_succ,mul_assoc (ρ j i ^ N) (ρ j i)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.toward j i) pos)
    (norm_nonneg _)
end SmallHodge.Spectral

-- RapidBase
namespace SmallHodge.Spectral
open Set Filter
open scoped ENNReal Topology
variable {I : Type}

abbrev L2 (I : Type) := lp (fun _ : I => ℂ) 2

def shell (w : I → ℝ) (m : ℕ) : (I → ℂ) →ₗ[ℝ] I → ℂ where
  toFun x i := (w i)^m • x i
  map_add' x y := funext fun i => smul_add (w i ^ m) (x i) (y i)
  map_smul' r x := funext fun i => smul_comm (w i ^ m) r (x i)

def rapid (w : I → ℝ) : Submodule ℝ (I → ℂ) where
  carrier := {x | ∀ m, Memℓp (shell w m x) 2}
  zero_mem' m := by rw [map_zero]; exact zero_memℓp
  add_mem' := by
    intro x y hx hy m
    rw [map_add]
    exact (hx m).add (hy m)
  smul_mem' := by
    intro r x hx m
    rw [map_smul]
    exact (hx m).const_smul r

def read (w : I → ℝ) : rapid w →ₗ[ℝ] I → ℂ := (rapid w).subtype

def level (w : I → ℝ) (m : ℕ) : rapid w →ₗ[ℝ] L2 I where
  toFun x := ⟨shell w m x.val,x.property m⟩
  map_add' x y := lp.ext (map_add (shell w m) x.val y.val)
  map_smul' r x := lp.ext (map_smul (shell w m) r x.val)
variable {w : I → ℝ}

theorem level_apply (m : ℕ) (x : rapid w) (i : I) :
    level w m x i = w i ^ m • x.val i := rfl

theorem zero_apply (x : rapid w) (i : I) : level w 0 x i = x.val i := by
  rw [level_apply,pow_zero,one_smul]

theorem level_injective (w : I → ℝ) : Function.Injective (level w 0) := by
  intro x y eq
  apply Subtype.ext
  funext i
  rw [← zero_apply,← zero_apply,eq]

theorem level_norm (W : Weights w) (m : ℕ) (x : rapid w) (i : I) :
    ‖level w m x i‖ = w i ^ m * ‖x.val i‖ := by
  rw [level_apply,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans (W.one i)) _)]

theorem hasSum_L2 (z : L2 I) : HasSum (fun i => ‖z i‖ ^ 2) (‖z‖^2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) z
  simpa using h

theorem levels (W : Weights w) : Layers (read w) w (level w) := by
  intro m x
  exact (hasSum_L2 (level w m x)).congr_fun fun i => by
    rw [level_norm W]
    rfl

theorem level_dom (W : Weights w) (m : ℕ) (x : rapid w) :
    ‖level w 0 x‖ ≤ ‖level w m x‖ :=
  (levels W).low.dom (levels W m) (fun i => one_le_pow₀ (W.one i)) x

theorem level_point (W : Weights w) (m : ℕ) (x : rapid w) (i : I) :
    w i ^ m * ‖x.val i‖ ≤ ‖level w m x‖ := by
  rw [← level_norm W]
  exact lp.norm_apply_le_norm (by norm_num) _ _

theorem levels_closed (w : I → ℝ) : IsClosed (Set.range fun x m => level w m x) := by
  have eq : (Set.range fun x m => level w m x) =
      ⋂ m : ℕ, ⋂ i : I, {z : ℕ → L2 I | z m i = w i^m • z 0 i} := by
    ext z
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x,rfl⟩ m i
      rw [zero_apply,level_apply]
    intro hz
    have e (m : ℕ) : shell w m (z 0) = (z m : I → ℂ) :=
      funext fun i => (hz m i).symm
    have mem : (z 0 : I → ℂ) ∈ rapid w := by
      intro m
      rw [e]
      exact lp.memℓp (z m)
    exact ⟨⟨z 0,mem⟩,funext fun m => lp.ext (e m)⟩
  rw [eq]
  apply isClosed_iInter
  intro m
  apply isClosed_iInter
  intro i
  have ev (l : ℕ) : Continuous (fun z : ℕ → L2 I => z l i) :=
    (lp.lipschitzWith_one_eval (E := fun _ : I => ℂ) 2 i).continuous.comp (continuous_apply l)
  exact isClosed_eq (ev m) ((ev 0).const_smul (w i ^ m))
end SmallHodge.Spectral

-- SchurLimit
namespace SmallHodge.Spectral
open Filter Finset
open scoped Topology
variable {I J : Type} {w : I → J → ℝ} {c : ℝ}

theorem schur_limit (h : Schur w c) {a : ℝ} {x : J → ℝ} {y : I → ℝ}
    (hx : HasSum (fun j => x j ^ 2) a)
    (dom : ∀ i, ∃ f : Finset J → ℝ, Tendsto f atTop (𝓝 (y i)) ∧
      ∀ s, |f s| ≤ ∑ j ∈ s, w i j * x j) (t : Finset I) :
    ∑ i ∈ t, y i ^ 2 ≤ c^2*a := by
  choose f lim bound using dom
  apply le_of_tendsto (tendsto_finsetSum t (f := fun i s => (f i s)^2)
    (fun i _ => (lim i).pow 2))
  refine Eventually.of_forall fun s => ?_
  refine (schur_finite h t s x (fun i => f i s) (fun i => bound i s)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (hx.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hx.tsum_eq

theorem schur_row_summable (h : Schur w c) {M : I → J → ℂ} (dom : ∀ i j, ‖M i j‖ ≤ w i j)
    {x : J → ℂ} {a : ℝ} (low : ∀ j, ‖x j‖ ≤ a) (ap : 0 ≤ a) (i : I) :
    Summable (fun j => M i j * x j) := by
  apply Summable.of_norm
  apply summable_of_sum_le (c := c*a) (fun _ => norm_nonneg _)
  intro t
  calc
    _ ≤ ∑ j ∈ t, w i j * a := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (dom i j) (low j) (norm_nonneg _) (h.nn i j)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.row i t) ap
end SmallHodge.Spectral

-- SchurAbsolute
namespace SmallHodge.Spectral
open Finset
variable {I J : Type} {c : ℝ} {b : I → J → ℝ}

lemma weighted_columns (h : Schur b c) {x : I → ℝ} {a : ℝ}
    (hx : HasSum (fun i => x i ^ 2) a) (s : Finset I) (t : Finset J) :
    ∑ i ∈ s, ∑ j ∈ t, b i j * x i ^ 2 ≤ c*a := by
  calc
    _ ≤ ∑ i ∈ s, c * x i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h.row i t) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hx.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq hx.tsum_eq) h.pos

theorem schur_absolute (h : Schur b c) {x : I → ℝ} {y : J → ℝ} {u v : ℝ}
    (hx : HasSum (fun i => x i ^ 2) u) (hy : HasSum (fun j => y j ^ 2) v)
    (A : I → J → ℝ) (dom : ∀ i j, |A i j| ≤ b i j * (x i ^ 2 + y j ^ 2)) :
    Summable (Function.uncurry A) := by
  classical
  apply Summable.of_norm
  apply summable_of_sum_le (c := c*u+c*v) (fun _ => norm_nonneg _)
  intro F
  let s := F.image Prod.fst
  let t := F.image Prod.snd
  have sub : F ⊆ s ×ˢ t :=
    fun z hz => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hz,Finset.mem_image_of_mem _ hz⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => norm_nonneg _)).trans ?_
  rw [Finset.sum_product]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => show ‖Function.uncurry A (i,j)‖ ≤ _ from
      (Real.norm_eq_abs (A i j)).trans_le (dom i j)) ?_
  simp only [mul_add,Finset.sum_add_distrib]
  refine add_le_add (weighted_columns h hx _ _) ?_
  rw [Finset.sum_comm]
  exact weighted_columns h.transpose hy t s

theorem complex_absolute (h : Schur b c) {x : I → ℂ} {y : J → ℂ} {u v : ℝ}
    (hx : HasSum (fun i => ‖x i‖ ^ 2) u) (hy : HasSum (fun j => ‖y j‖ ^ 2) v)
    (M : I → J → ℂ) (dom : ∀ i j, ‖M i j‖ ≤ b i j) :
    Summable (Function.uncurry fun i j => (star (x i) * (M i j * y j)).re) := by
  apply schur_absolute h hx hy
  intro i j
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star,norm_mul,mul_left_comm]
  apply mul_le_mul (dom i j) _ (by positivity) (h.nn i j)
  nlinarith [sq_nonneg (‖x i‖ - ‖y j‖),sq_nonneg ‖x i‖,sq_nonneg ‖y j‖]
end SmallHodge.Spectral

-- MatrixTranspose
namespace SmallHodge.Spectral
open Complex
variable {I E H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E →ₗ[ℝ] I → ℂ} {w : I → ℝ} {A : E →ₗ[ℝ] H}
    {K T : E →ₗ[ℝ] E} {M : I → I → ℂ}

def pairing (f : E →ₗ[ℝ] I → ℂ) (x y : E) : ℝ :=
  ∑' i, (star (f x i) * f y i).re

lemma pairing_sym (f : E →ₗ[ℝ] I → ℂ) (x y : E) : pairing f x y = pairing f y x := by
  apply tsum_congr
  intro i
  simp only [Complex.star_def,mul_re,conj_re,conj_im]
  ring

lemma pairing_diag (base : Reads f (fun _ => 1) A) (x : E) :
    pairing f x x = ‖A x‖ ^ 2 := by
  refine (tsum_congr fun i => ?_).trans (base.low x).tsum_eq
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,normSq_eq_norm_sq]

lemma sum_column (dual : Action f T (adjoint M)) (x y : E) (j : I) :
    HasSum (fun i => (star (f x i) * (M i j * f y j)).re)
      ((star (f (T x) j) * f y j).re) := by
  have p := hasSum_re (((dual x j).map conjCLE conjCLE.continuous).mul_right (f y j))
  refine p.congr_fun fun i => ?_
  simp only [Function.comp_apply,adjoint,conjCLE_apply,starRingEnd_apply,
    star_mul,star_star,mul_assoc]

theorem matrix_transpose (W : Weights w) (base : Reads f (fun _ => 1) A)
    (G : Gains w M) (act : Action f K M) (dual : Action f T (adjoint M)) (x y : E) :
    pairing f x (K y) = pairing f (T x) y := by
  obtain ⟨b,C,B,est⟩ := G 0
  have dom (i j : I) : ‖M i j‖ ≤ b i j := by
    have t := est i j
    rw [pow_zero,mul_one,pow_one] at t
    exact (le_mul_of_one_le_left (norm_nonneg _) (W.one i)).trans t
  have abs := complex_absolute B (base.low x) (base.low y) M dom
  let s (i j : I) := (star (f x i) * (M i j * f y j)).re
  calc
    _ = ∑' i, ∑' j, s i j :=
      tsum_congr fun i => (hasSum_re ((act y i).mul_left (star (f x i)))).tsum_eq.symm
    _ = ∑' j, ∑' i, s i j := abs.tsum_comm.symm
    _ = _ := tsum_congr fun j => (sum_column dual x y j).tsum_eq
end SmallHodge.Spectral

-- RapidMatrix
namespace SmallHodge.Spectral
open Filter
open scoped ENNReal Topology
variable {I : Type} {w : I → ℝ} {M : I → I → ℂ}

theorem Gains.summable (G : Gains w M) (W : Weights w) (x : rapid w) (i : I) :
    Summable (fun j => M i j * x.val j) := by
  obtain ⟨b,c,B,h⟩ := G 0
  have dom (a j : I) : ‖M a j‖ ≤ b a j := by
    have e := h a j
    rw [pow_one,pow_zero,mul_one] at e
    exact (le_mul_of_one_le_left (norm_nonneg _) (W.one a)).trans e
  exact schur_row_summable B dom ((levels W).low.le x) (norm_nonneg _) i

def result (M : I → I → ℂ) (x : I → ℂ) : I → ℂ :=
  fun i => ∑' j, M i j * x j

theorem Gains.mem (G : Gains w M) (W : Weights w) (x : rapid w) :
    result M x.val ∈ rapid w := by
  intro m
  obtain ⟨b,c,B,est⟩ := G m
  apply memℓp_gen' (C := c^2 * ‖level w m x‖^2)
  intro t
  have dom (i : I) : ∃ f : Finset I → ℝ,
      Tendsto f atTop (𝓝 ‖shell w m (result M x.val) i‖) ∧
      ∀ s, |f s| ≤ ∑ j ∈ s, b i j * (w j ^ m * ‖x.val j‖) := by
    let p (J : Finset I) := ∑ j ∈ J, M i j * x.val j
    have lim : Tendsto p atTop (𝓝 (result M x.val i)) := (G.summable W x i).hasSum
    have nn := pow_nonneg (zero_le_one.trans (W.one i)) m
    change ∃ f : Finset I → ℝ, Tendsto f atTop (𝓝 ‖w i^m • result M x.val i‖) ∧ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
    refine ⟨fun s => w i^m * ‖p s‖,lim.norm.const_mul _,?_⟩
    intro s
    rw [abs_of_nonneg (mul_nonneg nn (norm_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) nn).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul,← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ (est i j)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right nn (W.one i)) (norm_nonneg _)
  have aux := schur_limit B (levels W m x) dom t
  simpa using aux

def Gains.operator (G : Gains w M) (W : Weights w) : rapid w →ₗ[ℝ] rapid w where
  toFun x := ⟨result M x.val,G.mem W x⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    change (∑' j, M i j * (x.val j + y.val j)) =
      (∑' j, M i j * x.val j) + ∑' j, M i j * y.val j
    simp_rw [mul_add]
    exact (G.summable W x i).tsum_add (G.summable W y i)
  map_smul' r x := by
    apply Subtype.ext
    funext i
    change (∑' j, M i j * (r • x.val j)) = r • ∑' j, M i j * x.val j
    simp_rw [mul_smul_comm]
    exact ((G.summable W x i).hasSum.const_smul r).tsum_eq

theorem Gains.action (G : Gains w M) (W : Weights w) : Action (read w) (G.operator W) M :=
  fun x i => (G.summable W x i).hasSum

theorem Band.dual {ρ b : I → I → ℝ} (H : Band w M ρ b) (W : Weights w)
    (x y : rapid w) :
    pairing (read w) x ((H.gains W).operator W y) =
      pairing (read w) ((H.adjoint.gains W).operator W x) y :=
  matrix_transpose W (levels W).low (H.gains W) ((H.gains W).action W)
    ((H.adjoint.gains W).action W) x y
end SmallHodge.Spectral

-- MetricProjection
namespace SmallHodge
variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure FiniteProjection (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) where
  P : E →ₗ[ℝ] E
  self : ∀ x y, B (P x) y = B x (P y)
  square : ∀ x, P (P x) = P x
  count : ℕ
  l : Fin count → E
  r : Fin count → E
  read : ∀ x, P x = ∑ i, B (l i) x • r i
variable {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

lemma add_projection (Q : FiniteProjection B) (sym : ∀ x y, B x y = B y x)
    (nondeg : ∀ x, B x x = 0 → x = 0) (z : E) :
    ∃ R : FiniteProjection B, R.P z = z ∧ ∀ y, Q.P y = y → R.P y = y := by
  classical
  by_cases fixed : Q.P z = z
  · exact ⟨Q,fixed,fun _ h => h⟩
  let e := z-Q.P z
  have pe : Q.P e = 0 := by unfold e;rw [map_sub,Q.square,sub_self]
  have ne : B e e ≠ 0 := by
    intro h
    exact fixed (sub_eq_zero.mp (nondeg _ h)).symm
  let a := (B e e)⁻¹
  let P := Q.P + (B e).smulRight (a • e)
  have form (x) : P x = Q.P x + B e x • (a • e) := rfl
  have kill (x) : B e (Q.P x) = 0 := by rw [← Q.self,pe,map_zero,LinearMap.zero_apply]
  have old (x) : P (Q.P x) = Q.P x := by rw [form,Q.square,kill,zero_smul,add_zero]
  have keep : P e = e := by
    rw [form,pe,zero_add,smul_smul]
    exact (congrArg (fun t : ℝ => t • e) (mul_inv_cancel₀ ne)).trans (one_smul _ _)
  have sq (x) : P (P x) = P x := by
    rw [form x,map_add,map_smul,map_smul,keep,old]
  let l : Fin (Q.count+1) → E := Fin.cons e Q.l
  let r : Fin (Q.count+1) → E := Fin.cons (a • e) Q.r
  have read (x) : P x = ∑ i, B (l i) x • r i := by
    rw [Fin.sum_univ_succ,form,Q.read,add_comm]
    simp [l,r]
  have self (x y) : B (P x) y = B x (P y) := by
    rw [form,form,map_add,map_add,LinearMap.add_apply,Q.self,map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,sym x e]
    ring
  refine ⟨⟨P,self,sq,_,l,r,read⟩,?_,?_⟩
  · change P z = z
    have h := keep
    unfold e at h
    rw [map_sub,old] at h
    simpa only [sub_add_cancel] using congrArg (· + Q.P z) h
  intro y hy
  exact (congrArg P hy.symm).trans ((old y).trans hy)

theorem finite_projection (sym : ∀ x y, B x y = B y x)
    (nondeg : ∀ x, B x x = 0 → x = 0) (F : Finset E) :
    ∃ Q : FiniteProjection B, ∀ z ∈ F, Q.P z = z := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨⟨0,?_,fun _ => rfl,0,Fin.elim0,Fin.elim0,?_⟩,by simp⟩
    · simp
    · simp
  | @insert a F _ ih =>
    obtain ⟨Q,hQ⟩ := ih
    obtain ⟨R,ra,old⟩ := add_projection Q sym nondeg a
    exact ⟨R,fun y hy => (Finset.mem_insert.mp hy).elim
      (fun h => h ▸ ra) (fun h => old _ (hQ _ h))⟩
end SmallHodge

-- ProjectionBounds
namespace SmallHodge
variable {E H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : E →ₗ[ℝ] H} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

structure RecordsMetric (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop where
  detect : Function.Injective A
  sym : ∀ x y, B x y = B y x
  diag : ∀ x, B x x = ‖A x‖ ^ 2

namespace RecordsMetric
variable (M : RecordsMetric A B)
include M

lemma definite (x) (h : B x x = 0) : x = 0 := by
  rw [M.diag,sq_eq_zero_iff,norm_eq_zero] at h
  exact M.detect (h.trans (map_zero _).symm)

lemma pos {x} (ne : x ≠ 0) : 0 < ‖A x‖ :=
  norm_pos_iff.mpr (fun e => ne (M.detect (e.trans (map_zero _).symm)))

lemma upper (x y : E) : B x y ≤ ‖A x‖ * ‖A y‖ := by
  by_cases zx : x = 0
  · simp [zx]
  by_cases zy : y = 0
  · simp [zy]
  have h := sq_nonneg ‖A (‖A y‖ • x - ‖A x‖ • y)‖
  rw [← M.diag] at h
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    M.diag,M.sym y x] at h
  apply le_of_mul_le_mul_left _ (mul_pos (M.pos zx) (M.pos zy))
  nlinarith

lemma absolute (x y : E) : ‖B x y‖ ≤ ‖A x‖ * ‖A y‖ := by
  rw [Real.norm_eq_abs,abs_le]
  have h := M.upper (-x) y
  rw [map_neg,LinearMap.neg_apply,map_neg,norm_neg] at h
  exact ⟨neg_le.mp h,M.upper x y⟩

lemma best (Q : FiniteProjection B) (x y : E) (fixed : Q.P y = y) :
    ‖A (x-Q.P x)‖ ≤ ‖A (x-y)‖ := by
  let e := x-Q.P x
  have z : Q.P e = 0 := by unfold e; rw [map_sub,Q.square,sub_self]
  have kill (v) : B e (Q.P v) = 0 := by rw [← Q.self,z,map_zero,LinearMap.zero_apply]
  have eq : B e e = B e (x-y) := by
    change B e (x-Q.P x) = _
    rw [map_sub (B e),map_sub (B e),kill,← fixed,kill]
  by_cases ne : e = 0
  · change ‖A e‖ ≤ _
    rw [ne,map_zero,norm_zero]
    exact norm_nonneg _
  have h := M.upper e (x-y)
  rw [← eq,M.diag,pow_two] at h
  exact le_of_mul_le_mul_left h (M.pos ne)

lemma adjoint_bound {S R : E →ₗ[ℝ] E} (adj : ∀ x y, B x (S y) = B (R x) y)
    {θ : ℝ} (b : ∀ x, ‖A (S x)‖ ≤ θ * ‖A x‖) (y : E) : ‖A (R y)‖ ≤ θ * ‖A y‖ := by
  have h := (M.upper y (S (R y))).trans (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
  rw [adj,M.diag,pow_two,← mul_assoc,mul_comm ‖A y‖] at h
  by_cases ne : R y = 0
  · have z := (norm_nonneg _).trans (b y)
    rw [ne,map_zero,norm_zero]
    exact z
  exact le_of_mul_le_mul_right h (M.pos ne)
end RecordsMetric
end SmallHodge

-- FiniteShrink
namespace SmallHodge
open Metric Set
variable {E H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : E →ₗ[ℝ] H} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : E →ₗ[ℝ] E}

def compact_on_unit (A : E →ₗ[ℝ] H) (K : E →ₗ[ℝ] E) : Prop :=
  TotallyBounded ((fun x => A (K x)) '' {x | ‖A x‖ ≤ 1})

theorem shrink_unit (M : RecordsMetric A B) (comp : compact_on_unit A K) :
    ∃ Q : FiniteProjection B, ∀ x, ‖A (K x - Q.P (K x))‖ ≤ 1/2 * ‖A x‖ := by
  classical
  obtain ⟨S,sub,fin,cover⟩ := finite_approx_of_totallyBounded comp (1/2) (by norm_num)
  let _ := fin.fintype
  have lift (s : S) : ∃ y : E, A y = s.val := by
    obtain ⟨x,_,e⟩ := sub s.property
    exact ⟨K x,e⟩
  choose y hy using lift
  let F := Set.finite_range y
  obtain ⟨Q,hQ⟩ := finite_projection M.sym M.definite F.toFinset
  have ub (x : E) (hx : ‖A x‖ ≤ 1) : ‖A (K x - Q.P (K x))‖ ≤ 1/2 := by
    obtain ⟨z,hz,lt⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_image_of_mem _ hx))
    let j : S := ⟨z,hz⟩
    apply (M.best Q _ (y j) (hQ _ (F.mem_toFinset.mpr (Set.mem_range_self _)))).trans
    rw [map_sub,hy,← dist_eq_norm]
    exact (mem_ball.mp lt).le
  refine ⟨Q,fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  have pos := M.pos z
  have e : ‖A (‖A x‖⁻¹ • x)‖ = 1 := by
    rw [map_smul,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']
  have h := ub _ e.le
  rw [map_smul K,map_smul Q.P,← smul_sub,map_smul A,norm_smul,norm_inv,Real.norm_eq_abs,
      abs_of_pos pos,inv_mul_le_iff₀ pos] at h
  exact h.trans_eq (mul_comm _ _)

lemma finite_bound {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (M : RecordsMetric A B) (R : E →ₗ[ℝ] Z) {N : ℕ} (l r : Fin N → E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : E, ‖R (∑ i, B (l i) x • r i)‖ ≤ D * ‖A x‖ := by
  refine ⟨∑ i, ‖A (l i)‖ * ‖R (r i)‖,Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  intro x
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [map_smul,norm_smul,mul_right_comm ‖A (l i)‖]
  exact mul_le_mul_of_nonneg_right (M.absolute _ _) (norm_nonneg _)
end SmallHodge

-- CoefficientCompact
namespace SmallHodge.Spectral
open Metric Set
variable {I E H G : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : I → ℝ} {f : E →ₗ[ℝ] I → ℂ} {A : E →ₗ[ℝ] H} {D : E →ₗ[ℝ] G}

lemma margin {C ε : ℝ} (cp : 0 ≤ C) (ep : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ * (C+1) = ε/2 :=
  ⟨(ε/2)/(C+1),by positivity,div_mul_cancel₀ _ (by positivity)⟩

lemma tuning {C ε α ρ u t N : ℝ}
    (ep : 0 < ε) (ap : 0 < α) (ae : α * (2*C+1) = ε/2)
    (re : ρ * (N+1) = ε/2) (tp : 0 ≤ t) (ht : t ≤ 2*C)
    (h : u^2 ≤ N * ρ^2 + (α*t)^2) : u < ε := by
  have h₁ : N*ρ^2 ≤ (ρ*(N+1))^2 := by
    rw [mul_pow,mul_comm N]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (N+(1:ℝ)/2)]) (sq_nonneg _)
  have h₂ : (α*t)^2 ≤ (α*(2*C+1))^2 := by
    exact pow_le_pow_left₀ (mul_nonneg ap.le tp)
      (mul_le_mul_of_nonneg_left (by linarith) ap.le) 2
  rw [ae] at h₂
  rw [re] at h₁
  by_contra! bad
  have ub := pow_le_pow_left₀ ep.le bad 2
  nlinarith [sq_pos_of_pos ep]

theorem weighted_precompact (W : Weights w) (base : Reads f (fun _ => 1) A)
    (high : Reads f w D) {S : Set E} {C : ℝ} (cp : 0 ≤ C)
    (bound : ∀ x ∈ S, ‖D x‖ ≤ C) : TotallyBounded (A '' S) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε ep
  obtain ⟨α,ap,ae⟩ := margin (by positivity : 0 ≤ 2*C) ep
  let F := (W.finite (1/α)).toFinset
  have cutoff (i) (hi : i ∉ F) : 1 ≤ α*w i := by
    have h : 1/α ≤ w i := le_of_not_gt (fun lt => hi ((W.finite (1/α)).mem_toFinset.mpr lt))
    rw [mul_comm]
    exact (div_le_iff₀ ap).mp h
  obtain ⟨ρ,rp,re⟩ := margin (Nat.cast_nonneg (α := ℝ) F.card) ep
  let p (x : E) (i : ↥F) := f x i.val
  have sub : p '' S ⊆ closedBall 0 C := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg cp).mpr fun i =>
      (base.le x _).trans ((base.dom high W.one x).trans (bound x hx))
  have tb := ((isCompact_closedBall _ _).totallyBounded).subset sub
  obtain ⟨T,st,fin,cover⟩ := finite_approx_of_totallyBounded tb ρ rp
  have lift (z : T) : ∃ y ∈ S, p y = z.val := st z.property
  choose y hy py using lift
  let _ := fin.fintype
  refine ⟨Set.range (fun z => A (y z)),Set.finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,near⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_image_of_mem p hx))
  let z : T := ⟨u,hu⟩
  refine Set.mem_iUnion₂.mpr ⟨A (y z),Set.mem_range_self z,?_⟩
  rw [mem_ball,dist_eq_norm,← map_sub]
  have near' : ‖p x - p (y z)‖ < ρ := by
    rw [py,← dist_eq_norm]
    exact mem_ball.mp near
  have hd (i : I) (hi : i ∈ F) : ‖f (x-y z) i‖ ≤ ρ := by
    rw [map_sub]
    exact (norm_le_pi_norm (p x - p (y z)) (⟨i,hi⟩ : F)).trans near'.le
  have hi : ‖D (x-y z)‖ ≤ 2*C := by
    rw [map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bound x hx) (bound _ (hy z)))
  exact tuning ep ap ae re (norm_nonneg _) hi (tail_control base high cutoff _ hd)

theorem gain_compact (W : Weights w) (base : Reads f (fun _ => 1) A)
    (high : Reads f w D) {K : E →ₗ[ℝ] E}
    (gain : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖D (K x)‖ ≤ C*‖A x‖) : compact_on_unit A K := by
  obtain ⟨C,cp,h⟩ := gain
  unfold compact_on_unit
  change TotallyBounded ((A ∘ K) '' {x | ‖A x‖ ≤ 1})
  rw [Set.image_comp]
  apply weighted_precompact W base high cp
  rintro _ ⟨x,hx,rfl⟩
  exact (h x).trans (mul_le_of_le_one_right cp hx)
end SmallHodge.Spectral

-- GeometricDecay
namespace SmallHodge
open Filter Finset
open scoped Topology

lemma forced_geometric {u v : ℕ → ℝ} {θ : ℝ}
    (nn : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i) (small : θ < 1)
    (bound : ∀ i, u (i+1) ≤ θ * u i + v i) (sum : Summable v) : Summable u := by
  apply summable_of_sum_range_le nn (c := (u 0 + ∑' j, v j)/(1-θ))
  intro n
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  have h := Finset.sum_le_sum (s := Finset.range n) (fun j _ => bound j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have e := Finset.sum_range_succ' u n
  rw [Finset.sum_range_succ] at e
  have p := sum.sum_le_tsum (Finset.range n) (fun i _ => vn i)
  nlinarith [nn n]
variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {Z : ℕ → Type} [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]

structure JetEstimate (A : ∀ m, E →ₗ[ℝ] Z m) (K : E →ₗ[ℝ] E) : Prop where
  base : ∃ θ : ℝ, θ < 1 ∧ ∀ x, ‖A 0 (K x)‖ ≤ θ * ‖A 0 x‖
  step : ∀ j, ∃ θ B : ℝ, θ < 1 ∧ 0 ≤ B ∧
    ∀ x, ‖A (j+1) (K x)‖ ≤ θ * ‖A (j+1) x‖ + B * ‖A j x‖
variable {A : ∀ m, E →ₗ[ℝ] Z m} {K : E →ₗ[ℝ] E}

theorem JetEstimate.series (h : JetEstimate A K) (x : E) (m : ℕ) :
    Summable (fun i : ℕ => ‖A m (K^[i] x)‖) := by
  induction m with
  | zero =>
    obtain ⟨θ,lt,con⟩ := h.base
    apply forced_geometric (v := fun _ => 0) (fun _ => norm_nonneg _)
      (fun _ => le_rfl) lt _ summable_zero
    intro j
    rw [Function.iterate_succ_apply',add_zero]
    exact con _
  | succ m ih =>
    obtain ⟨θ,B,lt,pos,con⟩ := h.step m
    refine forced_geometric (v := fun i => B * ‖A m (K^[i] x)‖) (fun _ => norm_nonneg _)
      (fun _ => mul_nonneg pos (norm_nonneg _)) lt ?_ (ih.mul_left B)
    intro j
    rw [Function.iterate_succ_apply']
    exact con _

theorem JetEstimate.continuous_base (h : JetEstimate A K) {x : E} {v : ℕ → E}
    (lim : Tendsto (fun i => A 0 (v i)) atTop (𝓝 (A 0 x))) :
    Tendsto (fun i => A 0 (K (v i))) atTop (𝓝 (A 0 (K x))) := by
  obtain ⟨θ,_,con⟩ := h.base
  have l := (tendsto_const_nhds (x := θ)).mul (tendsto_iff_norm_sub_tendsto_zero.mp lim)
  rw [mul_zero] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ l
  intro i
  simpa only [map_sub] using con (v i-x)
end SmallHodge

-- ParametrixSplit
namespace SmallHodge
open Module
variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure ApproximateInverse (L : E →ₗ[ℝ] E) where
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  definite : ∀ x, B x x = 0 → x = 0
  symmetry : ∀ x y, B x (L y) = B (L x) y
  G : E →ₗ[ℝ] E
  K : E →ₗ[ℝ] E
  adj : E →ₗ[ℝ] E
  adjoint : ∀ x y, B x (K y) = B (adj x) y
  N : ℕ
  right : Fin N → E
  left : Fin N → E
  correct : ∀ x, x - K x = L (G x) + ∑ i, (B (left i) x) • right i

def Solvable (K : E →ₗ[ℝ] E) : Prop := ∀ y, ∃ x, x - K x = y

namespace ApproximateInverse
variable {L : E →ₗ[ℝ] E} (A : ApproximateInverse L)

theorem annihilator (p : Solvable A.K) (q : Solvable A.adj)
    (φ : E →ₗ[ℝ] ℝ) (kill : ∀ x, φ (L x) = 0) :
    ∃ z, L z = 0 ∧ ∀ x, φ x = A.B z x := by
  let w := ∑ i, φ (A.right i) • A.left i
  have rep (x : E) : φ (x-A.K x) = A.B w x := by
    rw [A.correct,map_add,kill,zero_add,map_sum]
    unfold w
    rw [map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  obtain ⟨z,hz⟩ := q w
  have phi (y : E) : φ y = A.B z y := by
    obtain ⟨x,rfl⟩ := p y
    rw [rep,← hz,map_sub,LinearMap.sub_apply,map_sub,A.adjoint]
  refine ⟨z,A.definite _ ?_,phi⟩
  rw [← A.symmetry,← phi,kill]

theorem split (p : Solvable A.K) (q : Solvable A.adj) (x : E) :
    ∃ h u, L h = 0 ∧ x = h + L u := by
  have mem : x ∈ L.ker ⊔ L.range := by
    by_contra bad
    obtain ⟨φ,ne,van⟩ := Submodule.exists_le_ker_of_notMem bad
    have kill (u : E) : φ (L u) = 0 :=
      van (Submodule.mem_sup_right (show L u ∈ L.range from ⟨u,rfl⟩))
    obtain ⟨z,hz,repr⟩ := A.annihilator p q φ kill
    have h : φ z = 0 := van (Submodule.mem_sup_left (show z ∈ L.ker from hz))
    have e : z = 0 := A.definite _ ((repr _).symm.trans h)
    apply ne
    rw [repr,e,map_zero,LinearMap.zero_apply]
  obtain ⟨h,hh,_,⟨u,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  exact ⟨h,u,hh,e.symm⟩
end ApproximateInverse
end SmallHodge

-- SmoothNeumann
namespace SmallHodge
open Filter Set Finset
open scoped Topology
variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {Z : ℕ → Type} [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
    [∀ j, CompleteSpace (Z j)] {A : ∀ m, E →ₗ[ℝ] Z m} {K L : E →ₗ[ℝ] E}

theorem JetEstimate.solve (h : JetEstimate A K) (detect : Function.Injective (A 0))
    (closed : IsClosed (Set.range fun x m => A m x)) : Solvable K := by
  intro x
  let S : ℕ → E := fun n => ∑ i ∈ Finset.range n, K^[i] x
  let y : ∀ m, Z m := fun m => ∑' i : ℕ, A m (K^[i] x)
  have lim (m) : Tendsto (fun n => A m (S n)) atTop (𝓝 (y m)) := by
    have comp := (h.series x m).of_norm.hasSum.tendsto_sum_nat
    simpa only [S,map_sum,y] using comp
  have lim' : Tendsto (fun n m => A m (S n)) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr lim
  obtain ⟨z,hz⟩ := closed.mem_of_tendsto lim' (Eventually.of_forall fun i => ⟨S i,rfl⟩)
  have base := lim 0
  rw [← hz] at base
  have kl := h.continuous_base base
  have next (n) : S (n+1) = x + K (S n) := by
    unfold S
    rw [Finset.sum_range_succ',map_sum]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,add_comm]
  have t₁ : Tendsto (fun n => A 0 (S (n+1))) atTop (𝓝 (A 0 z)) :=
    base.comp (tendsto_add_atTop_nat 1)
  have t₂ : Tendsto (fun n => A 0 (S (n+1))) atTop (𝓝 (A 0 (x+K z))) := by
    simp only [next,map_add]
    exact tendsto_const_nhds.add kl
  exact ⟨z,sub_eq_iff_eq_add.mpr (detect (tendsto_nhds_unique t₁ t₂))⟩
end SmallHodge

-- CompactParametrix
namespace SmallHodge
variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {Z : ℕ → Type} [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
    {A : ∀ m, E →ₗ[ℝ] Z m} {K L : E →ₗ[ℝ] E} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

def regularizes (A : ∀ m, E →ₗ[ℝ] Z m) (K : E →ₗ[ℝ] E) : Prop :=
  ∀ j, ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖A (j+1) (K x)‖ ≤ c * ‖A j x‖

lemma corrected_estimate (M : RecordsMetric (A 0) B)
    (low : ∀ j x, ‖A 0 x‖ ≤ ‖A j x‖)
    {S : E →ₗ[ℝ] E} (gain : regularizes A S)
    (b : ∀ x, ‖A 0 (K x)‖ ≤ 1 / 2 * ‖A 0 x‖)
    {N : ℕ} (l r : Fin N → E) (eq : ∀ x, K x = S x - ∑ i, B (l i) x • r i) :
    JetEstimate A K := by
  refine ⟨⟨1/2,by norm_num,b⟩,?_⟩
  intro j
  obtain ⟨c,cp,hc⟩ := gain j
  obtain ⟨d,dp,hd⟩ := finite_bound M (A (j+1)) l r
  refine ⟨0,c+d,zero_lt_one,add_nonneg cp dp,?_⟩
  intro x
  rw [zero_mul,zero_add,eq,map_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hc x)
    ((hd x).trans (mul_le_mul_of_nonneg_left (low j x) dp)))

structure CompactParametrix (L : E →ₗ[ℝ] E) where
  jets : ℕ → Type
  [jetSpace : ∀ m, NormedAddCommGroup (jets m)]
  [jetScalar : ∀ m, NormedSpace ℝ (jets m)]
  [jetComplete : ∀ m, CompleteSpace (jets m)]
  record : ∀ m, E →ₗ[ℝ] jets m
  closed : IsClosed (Set.range fun x m => record m x)
  low : ∀ j x, ‖record 0 x‖ ≤ ‖record j x‖
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  metric : RecordsMetric (record 0) B
  symmetry : ∀ x y, B x (L y) = B (L x) y
  G : E →ₗ[ℝ] E
  S : E →ₗ[ℝ] E
  adj : E →ₗ[ℝ] E
  adjoint : ∀ x y, B x (S y) = B (adj x) y
  equation : ∀ x, x - S x = L (G x)
  compact : compact_on_unit (record 0) S
  primal : regularizes record S
  dual : regularizes record adj

instance (R : CompactParametrix L) (j : ℕ) : NormedAddCommGroup (R.jets j) := R.jetSpace j
instance (R : CompactParametrix L) (j : ℕ) : NormedSpace ℝ (R.jets j) := R.jetScalar j
instance (R : CompactParametrix L) (j : ℕ) : CompleteSpace (R.jets j) := R.jetComplete j

namespace CompactParametrix
variable (R : CompactParametrix L)
include R in
theorem split (x : E) : ∃ h u, L h = 0 ∧ x = h + L u := by
  obtain ⟨Q,small⟩ := shrink_unit R.metric R.compact
  let K := R.S - Q.P.comp R.S
  let A := R.adj - R.adj.comp Q.P
  have adj (u v : E) : R.B u (K v) = R.B (A u) v := by
    change R.B u (R.S v-Q.P (R.S v)) = R.B (R.adj u-R.adj (Q.P u)) v
    rw [map_sub,map_sub,LinearMap.sub_apply,← Q.self,R.adjoint,R.adjoint]
  have bound : ∀ v, ‖R.record 0 (K v)‖ ≤ 1/2 * ‖R.record 0 v‖ := small
  have forward (v : E) :
      K v = R.S v - ∑ i, R.B (R.adj (Q.l i)) v • Q.r i := by
    change R.S v - Q.P (R.S v) = _
    rw [Q.read]
    simp only [R.adjoint]
  have backward (v : E) :
      A v = R.adj v - ∑ i, R.B (Q.l i) v • R.adj (Q.r i) := by
    change R.adj v - R.adj (Q.P v) = _
    rw [Q.read,map_sum]
    simp only [map_smul]
  have primal := corrected_estimate R.metric R.low R.primal bound
    (fun i => R.adj (Q.l i)) Q.r forward
  have dual := corrected_estimate R.metric R.low R.dual
    (R.metric.adjoint_bound adj bound) Q.l (fun i => R.adj (Q.r i)) backward
  let U : ApproximateInverse L :=
    ⟨R.B,R.metric.definite,R.symmetry,R.G,K,A,adj,Q.count,Q.r,
      fun i => R.adj (Q.l i),fun v => by
        rw [forward,← R.equation]
        abel⟩
  exact U.split (primal.solve R.metric.detect R.closed) (dual.solve R.metric.detect R.closed) x
end CompactParametrix
end SmallHodge

-- RapidFrame
namespace SmallHodge.Spectral
open Set Filter
open scoped Topology
variable {I E : Type} [AddCommGroup E] [Module ℝ E] {w : I → ℝ}
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

structure Analysis (w : I → ℝ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) where
  W : Weights w
  record : E →ₗ[ℝ] rapid w
  glue : rapid w →ₗ[ℝ] E
  recover : ∀ x, glue (record x) = x
  adj : ∀ x y, B x (glue y) = pairing (read w) (record x) y
  change : ∀ m, ∃ C : ℝ, 0 ≤ C ∧
    ∀ v, ‖level w m (record (glue v))‖ ≤ C * ‖level w m v‖

namespace Analysis
variable (P : Analysis w B)

def R (m : ℕ) : E →ₗ[ℝ] L2 I := (level w m).comp P.record

theorem metric : RecordsMetric (P.R 0) B := by
  refine ⟨fun x y h => ?_,fun x y => ?_,fun x => ?_⟩
  · have eq := level_injective w (show level w 0 (P.record x) = level w 0 (P.record y) from h)
    exact (P.recover x).symm.trans ((congrArg P.glue eq).trans (P.recover y))
  · have e (x y : E) : B x y = pairing (read w) (P.record x) (P.record y) := by
      exact (congrArg (B x) (P.recover y).symm).trans (P.adj x _)
    rw [e,e,pairing_sym]
  · exact (congrArg (B x) (P.recover x).symm).trans
      ((P.adj x _).trans (pairing_diag (levels P.W).low _))

theorem continuous_change {z : rapid w} {x : ℕ → rapid w}
    (lim : Tendsto (fun i => level w 0 (x i)) atTop (𝓝 (level w 0 z))) :
    Tendsto (fun i => P.R 0 (P.glue (x i))) atTop (𝓝 (P.R 0 (P.glue z))) := by
  obtain ⟨C,_,con⟩ := P.change 0
  have l := (tendsto_const_nhds (x := C)).mul (tendsto_iff_norm_sub_tendsto_zero.mp lim)
  rw [mul_zero] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ l
  intro i
  simpa only [R,LinearMap.comp_apply,map_sub] using con (x i-z)

theorem closed : IsClosed (Set.range fun x m => P.R m x) := by
  apply isSeqClosed_iff_isClosed.mp
  intro y p hy lim
  choose x hx using hy
  have mem : p ∈ Set.range (fun z m => level w m z) :=
    (levels_closed w).mem_of_tendsto lim (Eventually.of_forall fun i => ⟨P.record (x i),hx i⟩)
  obtain ⟨z,rfl⟩ := mem
  have low : Tendsto (fun i => level w 0 (P.record (x i))) atTop (𝓝 (level w 0 z)) := by
    have a := tendsto_pi_nhds.mp lim 0
    simpa only [← hx,R,LinearMap.comp_apply] using a
  have q := P.continuous_change low
  simp only [P.recover,R,LinearMap.comp_apply] at q
  have fix := level_injective w (tendsto_nhds_unique q low)
  exact ⟨P.glue z,funext fun m => congrArg (level w m) fix⟩

theorem compact {K : E →ₗ[ℝ] E} (reg : regularizes P.R K) :
    compact_on_unit (P.R 0) K := by
  have base : Reads ((read w).comp P.record) (fun _ => 1) (P.R 0) :=
    fun x => (levels P.W).low (P.record x)
  have high : Reads ((read w).comp P.record) w (P.R 1) := by
    have e := levels P.W 1
    simp only [pow_one] at e
    exact fun x => e (P.record x)
  exact gain_compact P.W base high (reg 0)
end Analysis
end SmallHodge.Spectral

-- DescentLadder
namespace SmallHodge
variable {K : Type} [Field K] {F : ℕ → Type}
    [∀ q, AddCommGroup (F q)] [∀ q, Module K (F q)]

def dcImage (dc : ∀ q, F q →ₗ[K] F (q+1)) : ∀ q, Submodule K (F q)
  | 0 => ⊥
  | q+1 => LinearMap.range (dc q)
variable {A W : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup W] [Module ℚ W] [Algebra ℚ K]
end SmallHodge

-- KahlerOperator
namespace SmallHodge
variable {K : Type} [Field K] {F : ℕ → Type}
    [∀ q, AddCommGroup (F q)] [∀ q, Module K (F q)]

structure HodgeOperator (d : ∀ q, F q →ₗ[K] F (q+1))
    (lap : ∀ q, F (q+1) →ₗ[K] F (q+1)) where
  square : ∀ q u, d (q+1) (d q u) = 0
  adj : ∀ q, F (q+1) →ₗ[K] F q
  laplace : ∀ q u, lap q u = d q (adj q u) + adj (q+1) (d (q+1) u)
  pair : ∀ q, F q →+ F q →+ K
  sym : ∀ q x y, pair q x y = pair q y x
  transpose : ∀ q x y, pair (q+1) (d q x) y = pair q x (adj q y)
  definite : ∀ q r x y, pair q x x + pair r y y = 0 → x = 0 ∧ y = 0

namespace HodgeOperator
variable {d : ∀ q, F q →ₗ[K] F (q+1)} {lap : ∀ q, F (q+1) →ₗ[K] F (q+1)}
variable (H : HodgeOperator d lap)

lemma energy (q) (u v : F (q+1)) :
    H.pair (q+1) (lap q u) v =
      H.pair q (H.adj q u) (H.adj q v) +
      H.pair (q+2) (d (q+1) v) (d (q+1) u) := by
  rw [H.laplace, map_add, AddMonoidHom.add_apply, H.transpose,
    H.sym (q+1) (H.adj (q+1) _), ← H.transpose (q+1) v (d (q+1) u)]

lemma harmonic {q} {h : F (q+1)} (hh : lap q h = 0) :
    H.adj q h = 0 ∧ d (q+1) h = 0 := by
  apply H.definite
  rw [← H.energy q h h,hh,map_zero,AddMonoidHom.zero_apply]

lemma zero_norm (q) (h : F q) (hh : H.pair q h h = 0) : h = 0 :=
  (H.definite q q h h (by rw [hh,zero_add])).1
include H in
lemma exact_harmonic_zero {q} {v : F (q+1)} (ex : v ∈ LinearMap.range (d q))
    (hv : lap q v = 0) : v = 0 := by
  apply H.zero_norm (q+1)
  obtain ⟨x,rfl⟩ := ex
  rw [H.transpose,(H.harmonic hv).1,map_zero]
include H in
lemma exact_laplacian
    (split : ∀ q (v : F (q+1)), ∃ h u, lap q h = 0 ∧ v = h + lap q u)
    {q} {v : F (q+1)} (ex : v ∈ LinearMap.range (d q)) :
    ∃ u, lap q u = v := by
  obtain ⟨h,u,hh,rep⟩ := split q v
  have van : H.pair (q+1) v h = 0 := by
    obtain ⟨x,rfl⟩ := ex
    rw [H.transpose,(H.harmonic hh).1,map_zero]
  have orth : H.pair (q+1) (lap q u) h = 0 := by
    rw [H.energy, (H.harmonic hh).1,(H.harmonic hh).2,map_zero,map_zero,
      AddMonoidHom.zero_apply,zero_add]
  rw [rep,map_add,AddMonoidHom.add_apply,orth,add_zero] at van
  exact ⟨u,by rw [rep,H.zero_norm _ h van,zero_add]⟩
include H in
lemma closed_preimage {q} (u : F (q+1)) (closed : d (q+1) (lap q u) = 0) :
    d (q+1) u = 0 := by
  apply H.exact_harmonic_zero (q := q+1) ⟨u,rfl⟩
  rw [H.laplace, H.square, map_zero, add_zero]
  rw [H.laplace, map_add, H.square,zero_add] at closed
  exact closed
end HodgeOperator

structure KahlerOperator (d dc : ∀ q, F q →ₗ[K] F (q+1)) where
  lap : ∀ q, F (q+1) →ₗ[K] F (q+1)
  D : HodgeOperator d lap
  C : HodgeOperator dc lap
  split : ∀ q (v : F (q+1)), ∃ h u, lap q h = 0 ∧ v = h + lap q u
  Λ : ∀ q, F (q+2) →ₗ[K] F q
  low : ∀ x, D.adj 0 x = Λ 0 (dc 1 x)
  comm : ∀ q x, D.adj (q+1) x = Λ (q+1) (dc (q+2) x) - dc q (Λ q x)

namespace KahlerOperator
variable {d dc : ∀ q, F q →ₗ[K] F (q+1)} (H : KahlerOperator d dc)

lemma adj_exact (q) (u : F (q+1)) (closed : dc (q+1) u = 0) :
    H.D.adj q u ∈ dcImage dc q := by
  cases q with
  | zero =>
    rw [H.low,closed,map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    exact ⟨-H.Λ q u, by rw [map_neg,H.comm,closed,map_zero,zero_sub]⟩
include H in
theorem ddc (q) (v : F (q+1))
    (ex : (v ∈ LinearMap.range (d q) ∧ dc (q+1) v = 0) ∨
      (v ∈ LinearMap.range (dc q) ∧ d (q+1) v = 0)) :
    ∃ w ∈ dcImage dc q, d q w = v := by
  have data : (∃ u, H.lap q u = v) ∧ d (q+1) v = 0 ∧ dc (q+1) v = 0 := by
    rcases ex with ⟨h,hc⟩|⟨h,hc⟩
    · refine ⟨H.D.exact_laplacian H.split h,?_,hc⟩
      obtain ⟨a,rfl⟩ := h
      exact H.D.square _ _
    · refine ⟨H.C.exact_laplacian H.split h,hc,?_⟩
      obtain ⟨a,rfl⟩ := h
      exact H.C.square _ _
  obtain ⟨⟨u,rfl⟩,hd,hc⟩ := data
  have du := H.D.closed_preimage u hd
  have cu := H.C.closed_preimage u hc
  exact ⟨H.D.adj q u,H.adj_exact q u cu,by rw [H.D.laplace,du,map_zero,add_zero]⟩
end KahlerOperator
end SmallHodge

-- KahlerCommutator
namespace SmallHodge

namespace Commutator
variable {F : ℕ → Type} [∀ q, AddCommGroup (F q)] [∀ q, Module ℝ (F q)]

def down (D : ∀ q, F q →ₗ[ℝ] F (q+1))
    (Λ : ∀ q, F (q+2) →ₗ[ℝ] F q) : ∀ q, F (q+1) →ₗ[ℝ] F q
  | 0 => (Λ 0).comp (D 1)
  | q+1 => (Λ (q+1)).comp (D (q+2)) - (D q).comp (Λ q)

def laplacian (D : ∀ q, F q →ₗ[ℝ] F (q+1))
    (T : ∀ q, F (q+1) →ₗ[ℝ] F q) (q : ℕ) : F (q+1) →ₗ[ℝ] F (q+1) :=
  (D q).comp (T q) + (T (q+1)).comp (D (q+1))

theorem shared (d dc : ∀ q, F q →ₗ[ℝ] F (q+1))
    (anti : ∀ q x, d (q+1) (dc q x) = -dc (q+1) (d q x))
    (Λ : ∀ q, F (q+2) →ₗ[ℝ] F q) (q : ℕ) :
    laplacian d (down dc Λ) q = laplacian dc (fun j => -down d Λ j) q := by
  apply LinearMap.ext
  intro x
  cases q with
  | zero =>
    simp only [laplacian,down,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,
      LinearMap.comp_apply,map_neg,anti]
    abel
  | succ q =>
    simp only [laplacian,down,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,
      LinearMap.comp_apply,map_sub,map_neg,anti]
    abel

theorem transfer (d dc : ∀ q, F q →ₗ[ℝ] F (q+1))
    (Λ : ∀ q, F (q+2) →ₗ[ℝ] F q) (J : ∀ q, F q →ₗ[ℝ] F q)
    (rot : ∀ q x, dc q (J q x) = -J (q+1) (d q x))
    (lower : ∀ q x, Λ q (J (q+2) x) = J q (Λ q x))
    (q : ℕ) (y : F (q+1)) :
    down dc Λ q (J (q+1) y) = J q (-down d Λ q y) := by
  cases q with
  | zero =>
    simp only [down,LinearMap.comp_apply,rot,map_neg,lower]
  | succ q =>
    simp only [down,LinearMap.comp_apply,LinearMap.sub_apply,rot,map_neg,map_sub,lower]
    abel

structure MetricData (d dc : ∀ q, F q →ₗ[ℝ] F (q+1)) where
  Λ : ∀ q, F (q+2) →ₗ[ℝ] F q
  B : ∀ q, F q →ₗ[ℝ] F q →ₗ[ℝ] ℝ
  sym : ∀ q x y, B q x y = B q y x
  nonneg : ∀ q x, 0 ≤ B q x x
  definite : ∀ q x, B q x x = 0 → x = 0
  adjoint : ∀ q x y, B (q+1) (d q x) y = B q x (down dc Λ q y)

structure QuarterTurn {d dc : ∀ q, F q →ₗ[ℝ] F (q+1)} (M : MetricData d dc) where
  J : ∀ q, F q →ₗ[ℝ] F q
  preserves : ∀ q x y, M.B q (J q x) (J q y) = M.B q x y
  lower : ∀ q x, M.Λ q (J (q+2) x) = J q (M.Λ q x)
  rot : ∀ q x, dc q (J q x) = -J (q+1) (d q x)
  other : ∀ q x, J (q+1) (dc q x) = d q (J q x)
variable {d dc : ∀ q, F q →ₗ[ℝ] F (q+1)} {M : MetricData d dc}

theorem QuarterTurn.adjoint (T : QuarterTurn M) (q : ℕ) (x : F q) (y : F (q+1)) :
    M.B (q+1) (dc q x) y = M.B q x (-down d M.Λ q y) := by
  rw [← T.preserves (q+1),T.other,M.adjoint,
    transfer d dc M.Λ T.J T.rot T.lower,T.preserves]

theorem QuarterTurn.square (T : QuarterTurn M) (sq : ∀ q x, d (q+1) (d q x) = 0)
    (q : ℕ) (x : F q) : dc (q+1) (dc q x) = 0 := by
  apply M.definite
  rw [← T.preserves,T.other,T.other,sq,map_zero]
end Commutator
end SmallHodge

-- KahlerRegularity
namespace SmallHodge.Commutator
variable {F : ℕ → Type} [∀ q, AddCommGroup (F q)] [∀ q, Module ℝ (F q)]
    {d dc : ∀ q, F q →ₗ[ℝ] F (q+1)} (M : MetricData d dc)

def MetricData.pair (q : ℕ) : F q →+ F q →+ ℝ where
  toFun x := (M.B q x).toAddMonoidHom
  map_zero' := by ext x; simp
  map_add' := by intros; ext x; simp

theorem MetricData.total (q r : ℕ) (x : F q) (y : F r)
    (h : M.pair q x x + M.pair r y y = 0) : x = 0 ∧ y = 0 := by
  change M.B q x x + M.B r y y = 0 at h
  have a := M.nonneg q x
  have b := M.nonneg r y
  exact ⟨M.definite _ _ (by linarith),M.definite _ _ (by linarith)⟩

def MetricData.L := laplacian d (down dc M.Λ)

def MetricData.D (sq : ∀ q x, d (q+1) (d q x) = 0) :
    HodgeOperator d M.L :=
  ⟨sq,down dc M.Λ,fun _ _ => rfl,M.pair,M.sym,M.adjoint,M.total⟩

theorem MetricData.self (q : ℕ) (x y : F (q+1)) :
    M.B (q+1) x (M.L q y) = M.B (q+1) (M.L q x) y := by
  have E (u v : F (q+1)) : M.B (q+1) (M.L q u) v =
      M.B q (down dc M.Λ q u) (down dc M.Λ q v) +
      M.B (q+2) (d (q+1) v) (d (q+1) u) := by
    change M.B (q+1) (d q (down dc M.Λ q u) +
      down dc M.Λ (q+1) (d (q+1) u)) v = _
    rw [map_add,LinearMap.add_apply,M.adjoint,M.sym (q+1) (down _ _ _ _),
      ← M.adjoint (q+1) v (d (q+1) u)]
  rw [M.sym (q+1) x,E,E,M.sym q,M.sym (q+2)]
variable {M}
def QuarterTurn.C (T : QuarterTurn M)
    (sq : ∀ q x, d (q+1) (d q x) = 0)
    (anti : ∀ q x, d (q+1) (dc q x) = -dc (q+1) (d q x)) :
    HodgeOperator dc M.L :=
  ⟨T.square sq,fun q => -down d M.Λ q,fun q u => by
    rw [MetricData.L,shared d dc anti]; rfl,M.pair,M.sym,T.adjoint,M.total⟩

def QuarterTurn.kahler (T : QuarterTurn M)
    (sq : ∀ q x, d (q+1) (d q x) = 0)
    (anti : ∀ q x, d (q+1) (dc q x) = -dc (q+1) (d q x))
    (reg : ∀ q, CompactParametrix (M.L q)) :
    KahlerOperator d dc :=
  ⟨M.L,M.D sq,T.C sq anti,fun q => (reg q).split,M.Λ,fun _ => rfl,fun _ _ => rfl⟩
end SmallHodge.Commutator

-- DualCutoff
namespace SmallHodge.Spectral
variable {I E : Type} [AddCommGroup E] [Module ℝ E] {w : I → ℝ}
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {P : Analysis w B}

structure Partner (P : Analysis w B) where
  record : E →ₗ[ℝ] rapid w
  glue : rapid w →ₗ[ℝ] E
  adj : ∀ x y, B x (glue y) = pairing (read w) (record x) y
  incoming : ∀ m, ∃ C : ℝ, 0 ≤ C ∧
    ∀ v, ‖level w m (record (P.glue v))‖ ≤ C * ‖level w m v‖
  outgoing : ∀ m, ∃ C : ℝ, 0 ≤ C ∧
    ∀ v, ‖level w m (P.record (glue v))‖ ≤ C * ‖level w m v‖

namespace Partner
variable (Q : Partner P) {M : I → I → ℂ} {ρ b : I → I → ℝ}

def forward (G : Gains w M) : E →ₗ[ℝ] E :=
  Q.glue.comp ((G.operator P.W).comp P.record)

def backward (G : Gains w M) : E →ₗ[ℝ] E :=
  P.glue.comp ((G.operator P.W).comp Q.record)

theorem transpose (H : Band w M ρ b) (x y : E) :
    B x (Q.forward (H.gains P.W) y) = B (Q.backward (H.adjoint.gains P.W) x) y := by
  rw [P.metric.sym _ y]
  simp only [forward,backward,LinearMap.comp_apply,Q.adj,P.adj]
  rw [H.dual,pairing_sym]

theorem primal (G : Gains w M) : regularizes P.R (Q.forward G) := by
  intro m
  obtain ⟨A,ap,ga⟩ := Q.outgoing (m+1)
  obtain ⟨C,cp,gc⟩ := matrix_gain P.W (levels P.W) (G.action P.W) G m
  exact ⟨A*C,mul_nonneg ap cp,fun x => (ga _).trans
    ((mul_le_mul_of_nonneg_left (gc (P.record x)) ap).trans_eq (mul_assoc _ _ _).symm)⟩

theorem dual (G : Gains w M) : regularizes P.R (Q.backward G) := by
  intro m
  obtain ⟨A,ap,ga⟩ := P.change (m+1)
  obtain ⟨C,cp,gc⟩ := matrix_gain P.W (levels P.W) (G.action P.W) G m
  obtain ⟨D,dp,gd⟩ := Q.incoming m
  refine ⟨A*(C*D),mul_nonneg ap (mul_nonneg cp dp),?_⟩
  intro x
  have hx := gd (P.record x)
  rw [P.recover] at hx
  rw [mul_assoc,mul_assoc]
  exact (ga _).trans (mul_le_mul_of_nonneg_left ((gc _).trans
    (mul_le_mul_of_nonneg_left hx cp)) ap)
end Partner
end SmallHodge.Spectral

-- SingleMode
namespace SmallHodge.Spectral
open scoped Classical ENNReal
variable {I : Type} {w : I → ℝ}

def pulse (w : I → ℝ) (i : I) (z : ℂ) : rapid w where
  val j := if j = i then z else 0
  property := by
    intro m
    apply memℓp_gen
    refine (hasSum_ite_eq i (‖w i ^ m • z‖ ^ (2:ℝ≥0∞).toReal)).summable.congr ?_
    intro j
    by_cases h : j = i
    · subst j
      simp [shell]
    · simp [shell,h]

lemma pulse_eval (x : rapid w) (i : I) (z : ℂ) :
    pairing (read w) x (pulse w i z) = (star (x.val i) * z).re := by
  unfold pairing
  refine HasSum.tsum_eq ((hasSum_ite_eq i _).congr_fun ?_)
  intro j
  by_cases h : j = i
  · subst j
    simp [read,pulse]
  · simp [read,pulse,h]

lemma pulse_matrix {M : I → I → ℂ} (G : Gains w M) (W : Weights w)
    (i j : I) (z : ℂ) :
    (G.operator W (pulse w j z)).val i = M i j * z := by
  change (∑' l, M i l * (pulse w j z).val l) = _
  refine HasSum.tsum_eq ((hasSum_ite_eq j _).congr_fun ?_)
  intro l
  by_cases h : l = j
  · subst l
    simp [pulse]
  · simp [pulse,h]

theorem pair_summable (W : Weights w) (x y : rapid w) :
    Summable (fun i => (star (x.val i) * y.val i).re) := by
  have h := ((levels W).low.low x).summable.add ((levels W).low.low y).summable
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h
  intro i
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_star]
  change ‖x.val i‖ * ‖y.val i‖ ≤ ‖x.val i‖^2 + ‖y.val i‖^2
  nlinarith [sq_nonneg (‖x.val i‖ - ‖y.val i‖),sq_nonneg ‖x.val i‖,sq_nonneg ‖y.val i‖]

theorem pair_sub (W : Weights w) (x y z : rapid w) :
    pairing (read w) (x-y) z = pairing (read w) x z - pairing (read w) y z := by
  refine (tsum_congr fun i => ?_).trans
    ((pair_summable W x z).tsum_sub (pair_summable W y z))
  change (star (x.val i - y.val i) * z.val i).re = _
  rw [star_sub,sub_mul,Complex.sub_re]
  rfl

theorem pulse_detect (W : Weights w) {x y u : rapid w}
    (h : ∀ i z, pairing (read w) x (pulse w i z) - pairing (read w) y (pulse w i z) =
      pairing (read w) u (pulse w i z)) (v : rapid w) :
    pairing (read w) x v - pairing (read w) y v = pairing (read w) u v := by
  have z : x-y-u = 0 := by
    apply Subtype.ext
    funext i
    let a := (x-y-u).val i
    have test := h i a
    rw [← pair_sub W,← sub_eq_zero,← pair_sub W,pulse_eval] at test
    change (star a * a).re = 0 at test
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_zero] at test
    exact test
  rw [← pair_sub W,sub_eq_zero.mp z]
end SmallHodge.Spectral

-- PulseEquation
namespace SmallHodge.Spectral
variable {I E : Type} [AddCommGroup E] [Module ℝ E] {w : I → ℝ}
    {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {P : Analysis w B}
    {M N : I → I → ℂ} {ρ b : I → I → ℝ} {L : E →ₗ[ℝ] E}
    (Q : Partner P) (m : Band w M ρ b) (n : Band w N ρ b)

def PulseEquation (L : E →ₗ[ℝ] E) : Prop :=
  ∀ i z, P.glue (pulse w i z) - Q.glue ((m.gains P.W).operator P.W (pulse w i z)) =
    L (Q.glue ((n.gains P.W).operator P.W (pulse w i z)))

theorem extend_pulses (sym : ∀ x y, B x (L y) = B (L x) y)
    (h : PulseEquation Q m n L) (u : rapid w) :
    P.glue u - Q.glue ((m.gains P.W).operator P.W u) =
      L (Q.glue ((n.gains P.W).operator P.W u)) := by
  have weak (x : E) :
      B x (P.glue u - Q.glue ((m.gains P.W).operator P.W u)) =
        B x (L (Q.glue ((n.gains P.W).operator P.W u))) := by
    rw [map_sub,sym,P.adj,Q.adj,Q.adj,m.dual,n.dual]
    apply pulse_detect P.W
    intro i z
    have e := congrArg (B x) (h i z)
    rw [map_sub,sym,P.adj,Q.adj,Q.adj,m.dual,n.dual] at e
    exact e
  apply sub_eq_zero.mp
  apply P.metric.definite
  rw [map_sub (B _),weak,sub_self]

theorem global_equation (sym : ∀ x y, B x (L y) = B (L x) y)
    (h : PulseEquation Q m n L) (x : E) :
    x - Q.forward (m.gains P.W) x = L (Q.forward (n.gains P.W) x) := by
  have e := extend_pulses Q m n sym h (P.record x)
  rw [P.recover] at e
  exact e

def from_modes (sym : ∀ x y, B x (L y) = B (L x) y)
    (h : PulseEquation Q m n L) : CompactParametrix L where
  jets := fun _ => L2 I
  record := P.R
  closed := P.closed
  low := fun j x => level_dom P.W j (P.record x)
  B := B
  metric := P.metric
  symmetry := sym
  G := Q.forward (n.gains P.W)
  S := Q.forward (m.gains P.W)
  adj := Q.backward (m.adjoint.gains P.W)
  adjoint := Q.transpose m
  equation := global_equation Q m n sym h
  compact := P.compact (Q.primal _)
  primal := Q.primal _
  dual := Q.dual _
end SmallHodge.Spectral

-- LatticeWeight
namespace SmallHodge.Spectral

namespace Lattice
open Set Finset
variable {d : ℕ} {J : Type} [Fintype J]

abbrev Z (d : ℕ) := Fin d → ℤ
abbrev Mode (J : Type) (d : ℕ) := J × Z d

def freq (z : Z d) : ℝ := 1 + ‖z‖
def wt (i : Mode J d) : ℝ := freq i.2
def span (i j : Mode J d) : ℝ := freq (i.2-j.2)
def tail (z : Z d) : ℝ := (freq z ^ (2*d))⁻¹
def kernel (i j : Mode J d) : ℝ := tail (i.2-j.2)

lemma freq_one (z : Z d) : 1 ≤ freq z := le_add_of_nonneg_right (norm_nonneg _)
lemma freq_pos (z : Z d) : 0 < freq z := lt_of_lt_of_le zero_lt_one (freq_one z)

lemma freq_triangle (x y : Z d) : freq x ≤ freq (x-y) * freq y := by
  have h : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  unfold freq
  nlinarith [mul_nonneg (norm_nonneg (x-y)) (norm_nonneg y)]

lemma weights (J : Type) [Fintype J] (d : ℕ) : Weights (wt (J := J) (d := d)) := by
  refine ⟨fun i => freq_one _,?_⟩
  intro R
  have f := isCompact_iff_finite.mp (isCompact_closedBall (0:Z d) R)
  refine ((Set.finite_univ (α := J)).prod f).subset ?_
  intro i hi
  refine ⟨Set.mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  change 1+‖i.2‖ < R at hi
  linarith

lemma one_axis : Summable (fun k : ℤ => ((1+‖k‖)^2)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  apply Summable.of_nat_of_neg
  · simpa only [Int.norm_natCast,Nat.cast_add,Nat.cast_one,add_comm] using h
  · simpa only [norm_neg,Int.norm_natCast,Nat.cast_add,Nat.cast_one,add_comm] using h

lemma all_axes (d : ℕ) :
    Summable (fun z : Z d => ∏ i, ((1+‖z i‖)^2)⁻¹) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have h := one_axis.mul_of_nonneg ih (fun _ => by dsimp; positivity)
      (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℤ)).summable_iff.mp
    refine h.congr fun x => ?_
    simp [Function.comp,Fin.prod_univ_succ,mul_comm]

lemma tail_nonneg (z : Z d) : 0 ≤ tail z := inv_nonneg.mpr (pow_nonneg (freq_pos z).le _)

theorem tail_sum (d : ℕ) : Summable (tail (d := d)) := by
  refine Summable.of_nonneg_of_le tail_nonneg ?_ (all_axes d)
  intro z
  have e : tail z = ∏ _i : Fin d, ((freq z)^2)⁻¹ := by
    simp [tail,pow_mul]
  rw [e]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro i _
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_le_pi_norm z i) 1) _
end Lattice
end SmallHodge.Spectral

-- HalfShift
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus
variable {d : ℕ}

abbrev V (d : ℕ) := Fin d → ℝ
abbrev T (d : ℕ) := UnitAddTorus (Fin d)
def torus (x : V d) : T d := fun i => (x i : AddCircle (1:ℝ))

lemma torus_add (x y : V d) : torus (x+y) = torus x + torus y := by
  funext i
  exact AddCircle.coe_add (1:ℝ) (x i) (y i)

lemma torus_surj (d : ℕ) : Function.Surjective (torus (d := d)) := by
  intro x
  have pick (i : Fin d) : ∃ t : ℝ, (t : AddCircle (1:ℝ)) = x i := by
    exact QuotientAddGroup.mk_surjective (x i)
  choose y hy using pick
  exact ⟨y,funext hy⟩

lemma axis_sign (k : Z d) (i : Fin d) (ne : k i ≠ 0) (x : T d) :
    mFourier k (x+torus (Pi.single i (1/2/(k i:ℝ)))) = -mFourier k x := by
  let h : V d := Pi.single i (1/2/(k i:ℝ))
  let F (y : T d) (j : Fin d) := fourier (k j) (y j)
  have at_i : F (x+torus h) i = -F x i := by
    simp only [F,Pi.add_apply,torus,h,Pi.single_eq_same]
    exact fourier_add_half_inv_index ne zero_lt_one _
  have other (j : Fin d) (hj : j ∈ Finset.univ.erase i) :
      F (x+torus h) j = F x j := by
    simp [F,torus,h,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  change ∏ j, F (x+torus h) j = -(∏ j, F x j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (F x) (Finset.mem_univ i),
    at_i,Finset.prod_congr rfl other,neg_mul]

theorem half_period {k : Z d} (nz : k ≠ 0) :
    ∃ h : V d, ‖h‖ * freq k ≤ 1 ∧ ∀ x : T d, mFourier (-k) (x+torus h) = -mFourier (-k) x := by
  have ne : Nonempty (Fin d) := by
    by_contra! h
    exact nz (funext fun i => isEmptyElim i)
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j : Fin d => ‖k j‖)
  have large : ‖k‖ ≤ ‖k i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi
  have nz' : k i ≠ 0 := fun e => nz (norm_eq_zero.mp (le_antisymm
    (by simpa only [e,norm_zero] using large) (norm_nonneg _)))
  refine ⟨Pi.single i (1/2/(k i:ℝ)),?_,?_⟩
  · have low : 1 ≤ ‖k i‖ := by
      rw [Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs nz'
    rw [Pi.norm_single,norm_div,Real.norm_eq_abs (k i:ℝ),← Int.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),div_mul_eq_mul_div]
    apply (div_le_iff₀ (zero_lt_one.trans_le low)).mpr
    unfold freq
    linarith
  · intro x
    rw [mFourier_neg,mFourier_neg,axis_sign k i nz',map_neg]
end SmallHodge.Spectral.Lattice

-- DifferenceEstimate
namespace SmallHodge.Spectral
open Set
open scoped ContDiff

def delta {A : Type} [Add A] (h : A) (f : A → ℂ) : A → ℂ := (fun x => f (x+h)) - f
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma delta_estimate {f : V → ℂ} (smooth : ContDiff ℝ ∞ f) {n : ℕ}
    {C : ℝ} (bound : ∀ x, ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ C) (h x : V) :
    ‖iteratedFDeriv ℝ n (delta h f) x‖ ≤ C * ‖h‖ := by
  have s : ContDiff ℝ ∞ (fun z => f (z+h)) := by fun_prop
  rw [delta,iteratedFDeriv_sub (contDiff_infty.mp s n) (contDiff_infty.mp smooth n),
    Pi.sub_apply,iteratedFDeriv_comp_add_right]
  have d : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    (contDiff_infty.mp smooth (n+1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
  have b (y : V) : ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ C := by
    rw [norm_fderiv_iteratedFDeriv]
    exact bound _
  simpa using (convex_univ : Convex ℝ (Set.univ : Set V)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => d y) (fun y _ => b y) (Set.mem_univ x) (Set.mem_univ (x+h))

theorem iterated_estimate {f : V → ℂ} (smooth : ContDiff ℝ ∞ f) (n : ℕ)
    {C : ℝ} (bound : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (h x : V) :
    ‖((delta h)^[n] f) x‖ ≤ C * ‖h‖^n := by
  induction n generalizing C f with
  | zero =>
    simpa only [Function.iterate_zero_apply,pow_zero,mul_one,norm_iteratedFDeriv_zero] using bound x
  | succ n ih =>
    have s : ContDiff ℝ ∞ (delta h f) := (show ContDiff ℝ ∞ (fun z => f (z+h)) by fun_prop).sub smooth
    rw [Function.iterate_succ_apply,pow_succ',← mul_assoc]
    exact ih s (delta_estimate smooth bound h)
end SmallHodge.Spectral

-- FourierDifference
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus MeasureTheory Filter Set
open scoped ContDiff

scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : ℕ} {k : Z d} {f : T d → ℂ} {a : T d}

theorem torus_bound {C : ℝ} (bd : ∀ x, ‖f x‖ ≤ C) (k : Z d) :
    ‖mFourierCoeff f k‖ ≤ C := by
  have h (x : T d) : ‖mFourier (-k) x • f x‖ ≤ C := by
    rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (bd x)
    exact ((mFourier (-k)).norm_coe_le_norm x).trans_eq mFourier_norm
  have i := norm_integral_le_of_norm_le_const (μ := volume) (Eventually.of_forall h)
  simpa only [mFourierCoeff,probReal_univ,mul_one] using! i

theorem delta_coeff (cf : Continuous f)
    (flip : ∀ x, mFourier (-k) (x+a) = -mFourier (-k) x) :
    mFourierCoeff (delta a f) k = (-2:ℂ) * mFourierCoeff f k := by
  have h := integral_add_right_eq_self (μ := volume)
    (fun x => mFourier (-k) x * f x) a
  simp only [flip,neg_mul,integral_neg] at h
  have t := neg_eq_iff_eq_neg.mp h
  have c₁ : Continuous (fun x => mFourier (-k) x * f (x+a)) := by fun_prop
  have c₂ : Continuous (fun x => mFourier (-k) x * f x) := by fun_prop
  simp only [mFourierCoeff,delta,Pi.sub_apply,smul_eq_mul,mul_sub]
  rw [integral_sub (c₁.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    (c₂.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact),t]
  ring

theorem delta_dom (cf : Continuous f)
    (flip : ∀ x, mFourier (-k) (x+a) = -mFourier (-k) x) (N : ℕ) :
    ‖mFourierCoeff f k‖ ≤ ‖mFourierCoeff ((delta a)^[N] f) k‖ := by
  induction N generalizing f with
  | zero => exact le_rfl
  | succ N ih =>
    have cd : Continuous (delta a f) :=
      (show Continuous (fun x => f (x+a)) by fun_prop).sub cf
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih cd)
    rw [delta_coeff cf flip,norm_mul]
    apply le_mul_of_one_le_left (norm_nonneg _)
    norm_num

lemma lift_differences (f : T d → ℂ) (h : V d) (N : ℕ) (x : V d) :
    (delta (torus h))^[N] f (torus x) = (delta h)^[N] (f ∘ torus) x := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (delta h)]
    simp only [delta,Pi.sub_apply,← torus_add] at *
    rw [ih,ih]

theorem nonzero_decay (cf : Continuous f) (smooth : ContDiff ℝ ∞ (f ∘ torus))
    (N : ℕ) {C : ℝ} (cp : 0 ≤ C)
    (hd : ∀ x, ‖iteratedFDeriv ℝ N (f ∘ torus) x‖ ≤ C) (nz : k ≠ 0) :
    freq k ^ N * ‖mFourierCoeff f k‖ ≤ C := by
  obtain ⟨h,small,flip⟩ := half_period nz
  have dom (y : T d) : ‖(delta (torus h))^[N] f y‖ ≤ C * ‖h‖^N := by
    obtain ⟨x,rfl⟩ := torus_surj _ y
    rw [lift_differences]
    exact iterated_estimate smooth N hd h x
  have b := (delta_dom cf flip N).trans (torus_bound dom k)
  refine (mul_le_mul_of_nonneg_left b (pow_nonneg (freq_pos k).le N)).trans ?_
  rw [mul_left_comm,← mul_pow,mul_comm (freq k)]
  exact mul_le_of_le_one_right cp (pow_le_one₀
    (mul_nonneg (norm_nonneg _) (freq_pos k).le) small)
end SmallHodge.Spectral.Lattice

-- LatticeBand
namespace SmallHodge.Spectral.Lattice
open Set Finset
variable {d : ℕ} {J : Type} [Fintype J]

lemma count_sum (J : Type) [Fintype J] (d : ℕ) :
    Summable (fun i : Mode J d => tail i.2) := by
  have h := ((hasSum_fintype (fun _ : J => (1:ℝ))).summable).mul_of_nonneg
    (tail_sum d) (fun _ => zero_le_one) tail_nonneg
  simpa only [one_mul] using h

lemma translate (u : Mode J d → Mode J d) (inj : Function.Injective u)
    (F : Finset (Mode J d)) :
    ∑ j ∈ F, tail (u j).2 ≤ ∑' i : Mode J d, tail i.2 := by
  classical
  rw [← Finset.sum_image (f := fun i : Mode J d => tail i.2) inj.injOn]
  exact (count_sum J d).sum_le_tsum _ (fun _ _ => tail_nonneg _)

theorem kernel_schur (J : Type) [Fintype J] (d : ℕ) :
    Schur (kernel (J := J) (d := d)) (∑' i : Mode J d, tail i.2) := by
  refine ⟨tsum_nonneg fun _ => tail_nonneg _,fun _ _ => tail_nonneg _,?_,?_⟩
  · intro i F
    apply translate (fun j => (j.1,i.2-j.2)) _ F
    rintro ⟨a,x⟩ ⟨b,y⟩ p
    simpa only [Prod.mk.injEq,sub_right_inj] using p
  · intro j F
    apply translate (fun i => (i.1,i.2-j.2)) _ F
    rintro ⟨a,x⟩ ⟨b,y⟩ p
    simpa only [Prod.mk.injEq,sub_left_inj] using p

def MinusOne (M : Mode J d → Mode J d → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, span i j ^ N * wt j * ‖M i j‖ ≤ C

theorem MinusOne.band {M : Mode J d → Mode J d → ℂ} (h : MinusOne M) :
    Band wt M span kernel := by
  refine ⟨fun _ _ => freq_one _,fun _ _ => freq_triangle _ _,?_,⟨_,kernel_schur J d⟩,?_⟩
  · intro i j
    have e := freq_triangle j.2 i.2
    unfold freq at e
    rw [norm_sub_rev] at e
    exact e
  intro N
  obtain ⟨C,p,est⟩ := h (N+2*d)
  refine ⟨C,p,?_⟩
  intro i j
  have e := est i j
  rw [pow_add] at e
  change _ ≤ C*(span i j ^ (2*d))⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (freq_pos _) _)).mpr
  calc
    _ = span i j ^ N * span i j ^ (2*d) * wt j * ‖M i j‖ := by unfold span; ring
    _ ≤ _ := e
end SmallHodge.Spectral.Lattice

-- Amplitudes
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus MeasureTheory
open scoped ContDiff
variable {d : ℕ} {J : Type}

abbrev Amplitude (J : Type) (d : ℕ) := J → Mode J d → T d → ℂ

structure OrderBound (A : Amplitude J d) : Prop where
  cont : ∀ a j, Continuous (A a j)
  smooth : ∀ a j, ContDiff ℝ ∞ (A a j ∘ torus)
  deriv : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ a j x, wt j * ‖iteratedFDeriv ℝ N (A a j ∘ torus) x‖ ≤ C

def entries (A : Amplitude J d) (i j : Mode J d) : ℂ :=
  mFourierCoeff (A i.1 j) (i.2-j.2)

theorem OrderBound.coeff {A : Amplitude J d} (H : OrderBound A) :
    MinusOne (entries A) := by
  intro N
  obtain ⟨C,p,bd⟩ := H.deriv N
  obtain ⟨D,q,lo⟩ := H.deriv 0
  refine ⟨max C D,p.trans (le_max_left _ _),?_⟩
  intro i j
  have jp : 0 < wt j := freq_pos _
  have ub {n : ℕ} {R : ℝ} (h : ∀ a j x, wt j * ‖iteratedFDeriv ℝ n (A a j ∘ torus) x‖ ≤ R)
      (x : V d) : ‖iteratedFDeriv ℝ n (A i.1 j ∘ torus) x‖ ≤ R / wt j :=
    (le_div_iff₀ jp).mpr ((mul_comm _ _).trans_le (h _ _ _))
  unfold span entries
  by_cases z : i.2-j.2 = 0
  · have b (x : T d) : ‖A i.1 j x‖ ≤ D / wt j := by
      obtain ⟨v,rfl⟩ := torus_surj d x
      simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using ub lo v
    rw [z,show freq (0:Z d) = 1 by simp [freq],one_pow,one_mul,mul_comm]
    exact ((le_div_iff₀ jp).mp (torus_bound b 0)).trans (le_max_right _ _)
  have e := nonzero_decay (H.cont i.1 j) (H.smooth i.1 j) N (div_nonneg p jp.le) (ub bd) z
  rw [mul_right_comm]
  exact ((le_div_iff₀ jp).mp e).trans (le_max_left _ _)

lemma modulation (f : T d → ℂ) (p q : Z d) :
    mFourierCoeff (fun x => mFourier q x * f x) p = mFourierCoeff f (p-q) := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  rw [show -(p-q) = -p+q by abel,mFourier_add]
  simp only [smul_eq_mul,mul_assoc]
end SmallHodge.Spectral.Lattice

-- CompactFrequencies
namespace SmallHodge.Spectral.Lattice
open Metric Finset
open scoped ContDiff
variable {d : ℕ}

abbrev Parameter (d : ℕ) := ℝ × V d
def vec (k : Z d) : V d := fun i => (k i:ℝ)
def normalize (k : Z d) : Parameter d := ((freq k)⁻¹,(freq k)⁻¹ • vec k)

lemma norm_vec (k : Z d) : ‖vec k‖ = ‖k‖ := by
  have e (i : Fin d) : ‖vec k i‖ = ‖k i‖ := by rw [vec,Real.norm_eq_abs,Int.norm_eq_abs]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (e i).trans_le (norm_le_pi_norm k i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (e i).symm.trans_le (norm_le_pi_norm (vec k) i)

lemma size_add (k : Z d) : (normalize k).1 + ‖(normalize k).2‖ = 1 := by
  change (freq k)⁻¹ + ‖(freq k)⁻¹ • vec k‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (freq_pos k)),norm_vec]
  exact (show (freq k)⁻¹ + (freq k)⁻¹ * ‖k‖ = (freq k)⁻¹ * freq k by
    rw [freq,mul_add,mul_one]).trans (inv_mul_cancel₀ (freq_pos _).ne')

lemma normalize_mem (k : Z d) : normalize k ∈ closedBall 0 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
    abs_of_pos (show 0 < (normalize k).1 from inv_pos.mpr (freq_pos k))]
  have h := size_add k
  have a : 0 < (normalize k).1 := inv_pos.mpr (freq_pos k)
  have b := norm_nonneg (normalize k).2
  exact max_le (by linarith) (by linarith)

lemma norm_sq_le_total (v : V d) : ‖v‖^2 ≤ ∑ i, v i ^ 2 := by
  by_cases z : v = 0
  · simp [z]
  have ne : Nonempty (Fin d) := by
    by_contra! e
    exact z (funext fun i => isEmptyElim i)
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => ‖v j‖)
  have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (v i)) (x := v)).mpr hi
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

def correction (p : Parameter d) : ℝ :=
  expNegInvGlue (1/2 - p.1^2 - ∑ i, p.2 i ^ 2)

lemma correction_zero (k : Z d) : correction (normalize k) = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have e := size_add k
  have s := norm_sq_le_total (normalize k).2
  nlinarith [sq_nonneg ((normalize k).1 - ‖(normalize k).2‖),
    congrArg (fun a : ℝ => a^2) e]

lemma correction_origin (d : ℕ) : 0 < correction (0:Parameter d) :=
  expNegInvGlue.pos_of_pos (by simp)

lemma correction_smooth (d : ℕ) : ContDiff ℝ ∞ (correction (d := d)) := by
  exact expNegInvGlue.contDiff.comp
    (show ContDiff ℝ ∞ (fun p : Parameter d => 1/2 - p.1^2 - ∑ i, p.2 i ^ 2) by fun_prop)
end SmallHodge.Spectral.Lattice

-- ParameterBound
namespace SmallHodge.Spectral.Lattice
open Set Metric
open scoped ContDiff
variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma box_rep (x : V d) :
    ∃ y ∈ closedBall (0 : V d) 1, torus y = torus x := by
  let y : V d := fun i => (AddCircle.equivIoc (1:ℝ) 0 (torus x i)).val
  refine ⟨y,?_,funext fun i => ?_⟩
  · rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have b : y i ∈ Ioc (0:ℝ) (0+1) := (AddCircle.equivIoc _ _ _).property
    rw [Real.norm_eq_abs,abs_of_pos b.1]
    simpa using b.2
  · exact AddCircle.coe_equivIoc (a := (0:ℝ)) (y := torus x i)

lemma periodic_norm {x y : V d} (eq : torus x = torus y) (n : ℕ) (f : T d → ℂ) :
    ‖iteratedFDeriv ℝ n (f ∘ torus) x‖ = ‖iteratedFDeriv ℝ n (f ∘ torus) y‖ := by
  have e : (fun z => (f ∘ torus) (z+x)) = (fun z => (f ∘ torus) (z+y)) := by
    funext z
    simp only [Function.comp_apply,torus_add,eq]
  have g := congrArg (fun h : V d → ℂ => ‖iteratedFDeriv ℝ n h (0 : V d)‖) e
  simpa only [iteratedFDeriv_comp_add_right,zero_add] using g

theorem partial_estimate {F : P × V d → ℂ} (h : ContDiff ℝ ∞ F)
    (p : P) (x : V d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => F (p,y)) x‖ ≤
      ‖iteratedFDeriv ℝ n F (p,x)‖ * ‖ContinuousLinearMap.inr ℝ P (V d)‖^n := by
  let L := ContinuousLinearMap.inr ℝ P (V d)
  let H (u : P × V d) := F (u+(p,0))
  have s : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have e : (fun y => F (p,y)) = H ∘ L := by
    ext y
    simp [H,L]
  rw [e,L.iteratedFDeriv_comp_right (contDiff_infty.mp s n) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [H,iteratedFDeriv_comp_add_right,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [L]

theorem parameter_bound {K : Set P} (comp : IsCompact K) {F : P × V d → ℂ}
    (h : ContDiff ℝ ∞ F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ closedBall (0 : V d) 1,
      ‖iteratedFDeriv ℝ n (fun y => F (p,y)) x‖ ≤ C := by
  have c := comp.prod (isCompact_closedBall (0 : V d) 1)
  have cont : Continuous (iteratedFDeriv ℝ n F) :=
    (contDiff_infty.mp h n).continuous_iteratedFDeriv le_rfl
  obtain ⟨C,bd⟩ := c.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨max C 0 * ‖ContinuousLinearMap.inr ℝ P (V d)‖^n,by positivity,?_⟩
  intro p hp x hx
  exact (partial_estimate h p x n).trans (mul_le_mul_of_nonneg_right
    ((bd (p,x) ⟨hp,hx⟩).trans (le_max_left _ _)) (by positivity))
end SmallHodge.Spectral.Lattice

-- ScaledFamily
namespace SmallHodge.Spectral.Lattice
open Set Metric Topology
open scoped ContDiff
variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J : Type}

lemma quotient (d : ℕ) : IsOpenQuotientMap (torus (d := d)) := by
  let f (_i : Fin d) (x : ℝ) := (x : AddCircle (1:ℝ))
  have h (i : Fin d) : IsOpenQuotientMap (f i) := QuotientAddGroup.isOpenQuotientMap_mk
  exact IsOpenQuotientMap.piMap h

lemma lift_cont {f : T d → ℂ} (h : Continuous (f ∘ torus)) : Continuous f :=
  (quotient d).isQuotientMap.continuous_iff.mpr h

theorem scaled_family [Fintype J] {K : Set P} (comp : IsCompact K)
    {F : J → J → P × V d → ℂ} (sm : ∀ a b, ContDiff ℝ ∞ (F a b))
    (p : Z d → P) (mem : ∀ k, p k ∈ K) {A : Amplitude J d}
    (eq : ∀ a j x, wt j • A a j (torus x) = F a j.1 (p j.2,x)) :
    OrderBound A := by
  have smooth (a : J) (j : Mode J d) : ContDiff ℝ ∞ (A a j ∘ torus) := by
    have e : A a j ∘ torus = fun x => (wt j)⁻¹ • F a j.1 (p j.2,x) := by
      funext x
      simp only [Function.comp_apply,← eq,inv_smul_smul₀ (show wt j ≠ 0 from (freq_pos _).ne')]
    rw [e]
    exact ((sm _ _).comp (contDiff_const.prodMk contDiff_id)).const_smul _
  refine ⟨fun a j => lift_cont (smooth a j).continuous,smooth,?_⟩
  intro n
  choose C pos bd using fun a b => parameter_bound comp (sm a b) n
  refine ⟨∑ a, ∑ b, C a b,Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => pos a b,?_⟩
  intro a j x
  obtain ⟨y,hy,per⟩ := box_rep x
  rw [← periodic_norm per]
  have h := bd a j.1 _ (mem j.2) y hy
  have e : (fun v => F a j.1 (p j.2,v)) = wt j • (A a j ∘ torus) :=
    funext fun v => (eq a j v).symm
  rw [e,iteratedFDeriv_const_smul_apply (contDiff_infty.mp (smooth a j) n).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < wt j from freq_pos _)] at h
  apply h.trans
  have l : C a j.1 ≤ ∑ b, C a b :=
    Finset.single_le_sum (fun b _ => pos a b) (Finset.mem_univ _)
  exact l.trans (Finset.single_le_sum
    (fun a _ => Finset.sum_nonneg fun b _ => pos a b) (Finset.mem_univ _))
end SmallHodge.Spectral.Lattice

-- EllipticSymbol
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff
variable {d : ℕ}

abbrev Field (d : ℕ) := Fin d → Fin d → V d → ℝ
abbrev Family (d : ℕ) := Parameter d × V d → ℂ
def quadratic (g : Field d) (x ξ : V d) :=
  ∑ i, ∑ j, g i j x * ξ i * ξ j

structure Principal (d : ℕ) where
  g : Field d
  smooth : ∀ i j, ContDiff ℝ ∞ (g i j)
  periodic : ∀ i j x y, torus x = torus y → g i j x = g i j y
  positive : ∀ x ξ, ξ ≠ 0 → 0 < quadratic g x ξ

namespace Principal
variable (G : Principal d)

lemma nonneg (x ξ : V d) : 0 ≤ quadratic G.g x ξ := by
  by_cases z : ξ = 0
  · simp [z,quadratic]
  exact (G.positive x ξ z).le

def scale (u : Parameter d × V d) : ℝ :=
  u.1.1 ^ 2 + quadratic G.g u.2 u.1.2 + correction u.1

lemma scale_pos (u : Parameter d × V d) : 0 < G.scale u := by
  have a := sq_nonneg u.1.1
  have b := G.nonneg u.2 u.1.2
  have c : 0 ≤ correction u.1 := expNegInvGlue.nonneg _
  by_cases e : u.1.2 = 0
  · by_cases t : u.1.1 = 0
    · have z : u.1 = 0 := Prod.ext t e
      exact add_pos_of_nonneg_of_pos (add_nonneg a b) (z.symm ▸ correction_origin d)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero t) b) c
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos a (G.positive _ _ e)) c

lemma scale_smooth : ContDiff ℝ ∞ G.scale := by
  have s := G.smooth
  have b := correction_smooth d
  unfold scale quadratic
  fun_prop

def amplitude (χ : V d → ℂ) (u : Parameter d × V d) : ℂ := (G.scale u)⁻¹ • χ u.2

theorem amplitude_smooth {χ : V d → ℂ} (sm : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (G.amplitude χ) :=
  (G.scale_smooth.inv fun u => (G.scale_pos u).ne').smul (sm.comp contDiff_snd)

lemma amplitude_periodic {χ : V d → ℂ} (per : ∀ x y, torus x = torus y → χ x = χ y)
    (p : Parameter d) (x y : V d) (e : torus x = torus y) :
    G.amplitude χ (p,x) = G.amplitude χ (p,y) := by
  simp only [amplitude,scale,quadratic,G.periodic _ _ x y e,per _ _ e]

theorem amplitude_exact (χ : V d → ℂ) (k : Z d) (x : V d) :
    ((normalize k).1 ^ 2 + quadratic G.g x (normalize k).2) •
      G.amplitude χ (normalize k,x) = χ x := by
  have eq : G.scale (normalize k,x) =
      (normalize k).1 ^ 2 + quadratic G.g x (normalize k).2 := by
    simp only [scale,correction_zero,add_zero]
  rw [← eq,amplitude,smul_inv_smul₀ (G.scale_pos _).ne']
end Principal
end SmallHodge.Spectral.Lattice

-- OscillatoryDerivative
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus Complex
open scoped ContDiff
variable {d : ℕ}

def unit : ℂ := 2 * Real.pi * Complex.I
lemma unit_ne : unit ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero

def axis (i : Fin d) : V d := Pi.single i 1
def D (i : Fin d) (f : V d → ℂ) (x : V d) : ℂ :=
  unit⁻¹ * fderiv ℝ f x (axis i)
def phase (k : Z d) : V d →L[ℝ] ℂ :=
  ∑ i, (unit * (k i:ℂ)) • (ofRealCLM.comp (ContinuousLinearMap.proj i))
def wave (k : Z d) (x : V d) : ℂ := mFourier k (torus x)

theorem wave_exp (k : Z d) : wave k = fun x => Complex.exp (phase k x) := by
  funext x
  simp only [wave,mFourier,torus,ContinuousMap.coe_mk,phase,sum_apply,
    smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    ofRealCLM_apply,smul_eq_mul,unit,Complex.exp_sum,fourier_coe_apply,ofReal_one,div_one]

theorem wave_smooth (k : Z d) : ContDiff ℝ ∞ (wave k) := by
  rw [wave_exp]
  fun_prop

lemma phase_axis (k : Z d) (i : Fin d) : phase k (axis i) = unit * (k i:ℂ) := by
  simp only [phase,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ofRealCLM_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis,Pi.single_eq_of_ne h]
  · simp

theorem wave_d (k : Z d) (i : Fin d) (x : V d) :
    D i (wave k) x = (k i : ℂ) * wave k x := by
  rw [wave_exp,D,((phase k).hasFDerivAt (x := x)).cexp.fderiv,
      smul_apply,smul_eq_mul,phase_axis]
  field_simp [unit_ne]

lemma d_mul {f g : V d → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (x : V d) : D i (fun y => f y*g y) x = D i f x*g x + f x*D i g x := by
  unfold D
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply,smul_apply,smul_apply]
  simp only [smul_eq_mul]
  ring

lemma d_const_mul {f : V d → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (i : Fin d) (x : V d) :
    D i (fun y => c*f y) x = c*D i f x := by
  rw [d_mul contDiff_const hf]
  simp [D]

lemma d_add {f g : V d → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin d) (x : V d) : D i (fun y => f y+g y) x = D i f x + D i g x := by
  unfold D
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply,mul_add]

lemma d_smooth {f : V d → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (D i f) :=
  contDiff_const.mul ((hf.fderiv_right (by simp)).clm_apply contDiff_const)

lemma d_periodic {f : V d → ℂ} (per : ∀ x y, torus x = torus y → f x = f y)
    (i : Fin d) (x y : V d) (eq : torus x = torus y) : D i f x = D i f y := by
  have e : (fun z => f (z+x)) = (fun z => f (z+y)) := by
    funext z
    apply per
    rw [torus_add,torus_add,eq]
  have h := congrArg (fun g => fderiv ℝ g (0:V d)) e
  simp only [fderiv_comp_add_right,zero_add] at h
  rw [D,D,h]
end SmallHodge.Spectral.Lattice

-- FourierReadout
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus
open scoped Classical
variable {J : Type} {d : ℕ}

abbrev Local (J : Type) (d : ℕ) := rapid (wt (J := J) (d := d))
def value (v : Local J d) (a : J) (x : V d) : ℂ :=
  ∑' k : Z d, v.val (a,k) * wave k x

lemma value_pulse (b a : J) (k : Z d) (z : ℂ) (x : V d) :
    value (pulse wt (b,k) z) a x = if a = b then z * wave k x else 0 := by
  unfold value
  refine HasSum.tsum_eq ((hasSum_ite_eq k _).congr_fun ?_)
  intro l
  by_cases h : l = k
  · subst l
    simp only [pulse,Prod.mk.injEq,and_true,ite_true]
    split <;> simp
  simp [pulse,h]
variable [Fintype J]

theorem coeff_abs (u : Local J d) (a : J) (m : ℕ) :
    Summable (fun k : Z d => freq k ^ m * ‖u.val (a,k)‖) := by
  have h := (tail_sum d).mul_left ‖level wt (m+2*d) u‖
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg
    (pow_nonneg (freq_pos _).le _) (norm_nonneg _)) ?_ h
  intro k
  unfold tail
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (freq_pos k) _)).mpr
  have e := level_point (weights J d) (m+2*d) u (a,k)
  rw [mul_right_comm,← pow_add]
  exact e

theorem coeff_sum (u : Local J d) (a : J) : Summable (fun k : Z d => u.val (a,k)) := by
  apply Summable.of_norm
  simpa only [pow_zero,one_mul] using coeff_abs u a 0

theorem read_column {A : Amplitude J d} (h : OrderBound A) (j : Mode J d) (a : J)
    (z : ℂ) (x : V d) :
    value ((h.coeff.band.gains (weights J d)).operator (weights J d) (pulse wt j z)) a x =
      z * wave j.2 x * A a j (torus x) := by
  let G := h.coeff.band.gains (weights J d)
  let f : C(T d,ℂ) := ⟨fun y => mFourier j.2 y * A a j y,(mFourier j.2).continuous.mul (h.cont _ _)⟩
  have eq (k : Z d) : mFourierCoeff f k = entries A (a,k) j := modulation (A a j) k j.2
  have summable : Summable (mFourierCoeff f) := by
    refine (coeff_sum (G.operator (weights J d) (pulse wt j 1)) a).congr ?_
    intro k
    rw [pulse_matrix,mul_one,eq]
  have hs := hasSum_mFourier_series_apply_of_summable summable (torus x)
  rw [mul_assoc]
  refine HasSum.tsum_eq ((hs.mul_left z).congr_fun ?_)
  intro k
  simp only [pulse_matrix,wave,smul_eq_mul,eq]
  ring
end SmallHodge.Spectral.Lattice

-- WaveNorm
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus Complex
open scoped ContDiff
variable {d : ℕ} {J : Type}

lemma wave_unit (k : Z d) (x : V d) : ‖wave k x‖ ≤ 1 :=
  ((mFourier k).norm_coe_le_norm _).trans_eq mFourier_norm

def rate (d : ℕ) := (d:ℝ) * ‖unit‖

lemma phase_bound (k : Z d) : ‖phase k‖ ≤ rate d * freq k := by
  have pos := freq_pos k
  apply (phase k).opNorm_le_bound (by unfold rate; positivity)
  intro x
  simp only [phase,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,ofRealCLM_apply,smul_eq_mul]
  calc
    _ ≤ ∑ i, ‖unit * (k i:ℂ) * (x i:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖unit‖ * freq k * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,norm_mul,Complex.norm_real]
      have b : ‖(k i:ℂ)‖ ≤ freq k := by
        rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,← Int.norm_eq_abs]
        exact (norm_le_pi_norm k i).trans (le_add_of_nonneg_left zero_le_one)
      exact mul_le_mul (mul_le_mul_of_nonneg_left b (norm_nonneg _)) (norm_le_pi_norm x i)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [rate,mul_assoc]

lemma wave_bound (k : Z d) (n : ℕ) (x : V d) :
    ‖iteratedFDeriv ℝ n (wave k) x‖ ≤ (rate d * freq k)^n := by
  induction n with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero]
    exact wave_unit _ _
  | succ n ih =>
    let L : ℂ →L[ℝ] (V d →L[ℝ] ℂ) :=
      (ContinuousLinearMap.toSpanSingleton ℂ (phase k)).restrictScalars ℝ
    have hL : ‖L‖ ≤ ‖phase k‖ := by
      apply L.opNorm_le_bound (norm_nonneg _)
      intro z
      change ‖z • phase k‖ ≤ ‖phase k‖ * ‖z‖
      rw [norm_smul,mul_comm]
    have e : fderiv ℝ (wave k) = L ∘ wave k := by
      rw [wave_exp]
      funext y
      exact ((phase k).hasFDerivAt (x := y)).cexp.fderiv
    rw [← norm_iteratedFDeriv_fderiv,e,pow_succ']
    refine (L.norm_iteratedFDeriv_comp_left
      (contDiff_infty.mp (wave_smooth k) n).contDiffAt le_rfl).trans ?_
    exact mul_le_mul (hL.trans (phase_bound k)) ih (norm_nonneg _)
      ((norm_nonneg _).trans (phase_bound _))

def majorant (v : Local J d) (a : J) (n : ℕ) (k : Z d) :=
  rate d ^ n * (freq k ^ n * ‖v.val (a,k)‖)

lemma majorant_sum [Fintype J] (v : Local J d) (a : J) (n : ℕ) :
    Summable (majorant v a n) := (coeff_abs v a n).mul_left _

lemma majorant_bound (v : Local J d) (a : J) (n : ℕ) (k : Z d) (x : V d) :
    ‖iteratedFDeriv ℝ n (fun y => v.val (a,k) * wave k y) x‖ ≤ majorant v a n k := by
  change ‖iteratedFDeriv ℝ n (v.val (a,k) • wave k) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp (wave_smooth k) n).contDiffAt,norm_smul]
  refine (mul_le_mul_of_nonneg_left (wave_bound k n x) (norm_nonneg _)).trans_eq ?_
  rw [majorant,mul_pow]
  ring

theorem value_smooth [Fintype J] (v : Local J d) (a : J) : ContDiff ℝ ∞ (value v a) := by
  exact contDiff_tsum (N := ⊤) (v := majorant v a)
    (fun i => contDiff_const.mul (wave_smooth i)) (fun n _ => majorant_sum v a n)
    (fun n i x _ => majorant_bound v a n i x)
end SmallHodge.Spectral.Lattice

-- PartialModes
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus Complex
open scoped ContDiff
variable {d : ℕ} {J : Type}

lemma component_norm (k : Z d) (i : Fin d) : ‖(k i:ℂ)‖ = ‖k i‖ := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,← Int.norm_eq_abs]

lemma partial_dom (i : Fin d) (v : Local J d) (m : ℕ) (j : Mode J d) :
    ‖shell wt m (fun l => (l.2 i:ℂ) * v.val l) j‖ ≤ ‖shell wt (m+1) v.val j‖ := by
  change ‖freq j.2 ^ m • ((j.2 i:ℂ) * v.val j)‖ ≤ ‖freq j.2 ^ (m+1) • v.val j‖
  have h := freq_pos j.2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_pos (by positivity),norm_mul,component_norm,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm j.2 i).trans (le_add_of_nonneg_left zero_le_one)) (by positivity))
      (norm_nonneg _)

def diffMode (i : Fin d) (v : Local J d) : Local J d :=
  ⟨fun j => (j.2 i:ℂ)*v.val j, fun m => (v.property (m+1)).mono' (partial_dom i v m)⟩

theorem diff_bound (i : Fin d) (v : Local J d) (m : ℕ) :
    ‖level wt m (diffMode i v)‖ ≤ ‖level wt (m+1) v‖ :=
  lp.norm_mono (by norm_num) (partial_dom i v m)
variable [Fintype J]

lemma level_mono (v : Local J d) (m n : ℕ) (h : m ≤ n) :
    ‖level wt m v‖ ≤ ‖level wt n v‖ := by
  apply lp.norm_mono (by norm_num)
  intro j
  rw [level_norm (weights J d),level_norm (weights J d)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ((weights J d).one j) h) (norm_nonneg _)

theorem value_sum (v : Local J d) (a : J) (x : V d) :
    HasSum (fun k : Z d => v.val (a,k) * wave k x) (value v a x) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (coeff_sum v a).norm ?_
  intro k
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (wave_unit k x)

theorem value_d (v : Local J d) (a : J) (i : Fin d) :
    D i (value v a) = value (diffMode i v) a := by
  funext x
  let F := fun k : Z d => fun y : V d => v.val (a,k) * wave k y
  have diff (k) : Differentiable ℝ (F k) :=
    (contDiff_const.mul (wave_smooth k)).differentiable (by simp)
  have bound (k) (y : V d) : ‖fderiv ℝ (F k) y‖ ≤ majorant v a 1 k := by
    rw [← norm_iteratedFDeriv_one]
    exact majorant_bound _ _ _ _ _
  have s := (Summable.of_norm_bounded (majorant_sum v a 1) (fun k => bound k x)).hasSum
  have p := (ContinuousLinearMap.apply ℝ ℂ (axis i)).hasSum s
  unfold D value
  rw [fderiv_tsum_apply (majorant_sum v a 1) diff bound (value_sum v a x).summable x]
  symm
  apply HasSum.tsum_eq
  refine (p.mul_left unit⁻¹).congr_fun ?_
  intro k
  symm
  change D i (F k) x = (k i : ℂ)*v.val (a,k)*wave k x
  unfold F
  rw [d_const_mul (wave_smooth k),wave_d]
  ring
end SmallHodge.Spectral.Lattice

-- LocalParseval
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus MeasureTheory Set
open scoped InnerProductSpace
variable {d : ℕ} {J : Type}

def cell (d : ℕ) : Set (V d) := {x | ∀ i, x i ∈ Ioc 0 1}
def energy (f : V d → ℂ) : ℝ := ∫ x in cell d, ‖f x‖ ^ 2

def series (v : Local J d) (a : J) : C(T d,ℂ) :=
  ∑' k : Z d, v.val (a,k) • mFourier k
variable [Fintype J]

theorem series_sum (v : Local J d) (a : J) :
    HasSum (fun k : Z d => v.val (a,k) • mFourier k) (series v a) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul,mFourier_norm,mul_one] using (coeff_sum v a).norm

theorem series_value (v : Local J d) (a : J) (x : V d) :
    series v a (torus x) = value v a x := by
  have s := (ContinuousMap.evalCLM ℂ (torus x)).hasSum (series_sum v a)
  exact s.unique (value_sum v a x)

theorem series_coeff (v : Local J d) (a : J) (k : Z d) :
    mFourierCoeff (series v a) k = v.val (a,k) := by
  have s := (ContinuousMap.toLp 2 volume ℂ).hasSum (series_sum v a)
  have p := (innerSL ℂ (mFourierLp 2 k)).hasSum s
  rw [← mFourierCoeff_toLp,← mFourierBasis_repr,
      HilbertBasis.repr_apply_apply,coe_mFourierBasis]
  apply p.unique
  refine (hasSum_ite_eq k (v.val (a,k))).congr_fun ?_
  intro l
  rw [map_smul, map_smul]
  change v.val (a,l) • ⟪mFourierLp 2 k,mFourierLp 2 l⟫_ℂ = _
  rw [orthonormal_iff_ite.mp orthonormal_mFourier]
  by_cases h : l = k
  · simp [h]
  simp [h,Ne.symm h]

theorem energy_sum (v : Local J d) (a : J) :
    HasSum (fun k : Z d => ‖v.val (a,k)‖^2) (energy (value v a)) := by
  have p := hasSum_sq_mFourierCoeff (ContinuousMap.toLp 2 volume ℂ (series v a))
  have e : ∫ x, ‖ContinuousMap.toLp 2 volume ℂ (series v a) x‖^2 =
      ∫ x, ‖series v a x‖^2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (series v a)] with x hx
    rw [hx]
  simp only [mFourierCoeff_toLp,series_coeff,e] at p
  rw [integral_preimage (fun x => ‖series v a x‖^2) (0 : V d)] at p
  simp only [Pi.zero_apply,zero_add] at p
  unfold energy
  simp_rw [← series_value]
  exact p

theorem local_parseval (v : Local J d) :
    ‖level wt 0 v‖^2 = ∑ a, energy (value v a) := by
  apply HasSum.unique _ (hasSum_fintype _)
  apply (hasSum_L2 (level wt 0 v)).prod_fiberwise
  intro a
  simp only [zero_apply]
  exact energy_sum v a
end SmallHodge.Spectral.Lattice

-- DerivativeScale
namespace SmallHodge.Spectral.Lattice
variable {d : ℕ} {J : Type}

lemma freq_sq (k : Z d) : freq k ^ 2 ≤ 2 * (1 + ∑ i, ‖k i‖ ^ 2) := by
  have h := norm_sq_le_total (vec k)
  rw [norm_vec] at h
  simp only [Int.norm_eq_abs,sq_abs,vec] at h ⊢
  unfold freq
  nlinarith [sq_nonneg (1-‖k‖)]
variable [Fintype J]

lemma diff_level (i : Fin d) (v : Local J d) (m : ℕ) (j : Mode J d) :
    ‖level wt m (diffMode i v) j‖ = ‖level wt m v j‖ * ‖j.2 i‖ := by
  rw [level_norm (weights J d),level_norm (weights J d)]
  change wt j ^ m * ‖(j.2 i:ℂ) * v.val j‖ = _
  rw [norm_mul,component_norm,mul_comm ‖j.2 i‖,mul_assoc]

lemma successor_level (v : Local J d) (m : ℕ) (j : Mode J d) :
    ‖level wt (m+1) v j‖ = ‖level wt m v j‖ * freq j.2 := by
  rw [level_norm (weights J d),level_norm (weights J d),pow_succ,mul_right_comm]
  rfl

theorem derivative_scale (v : Local J d) (m : ℕ) :
    ‖level wt (m+1) v‖ ^ 2 ≤
    2 * (‖level wt m v‖ ^ 2 + ∑ i, ‖level wt m (diffMode i v)‖ ^ 2) := by
  have s := hasSum_sum (s := Finset.univ)
    (fun (i : Fin d) _ => hasSum_L2 (level wt m (diffMode i v)))
  refine hasSum_le ?_ (hasSum_L2 (level wt (m+1) v))
    (((hasSum_L2 (level wt m v)).add s).mul_left 2)
  intro j
  simp only [successor_level,diff_level,mul_pow,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (freq_sq j.2)
    (sq_nonneg ‖level wt m v j‖)).trans_eq ?_
  ring
end SmallHodge.Spectral.Lattice

-- CellEnergy
namespace SmallHodge.Spectral.Lattice
open Set MeasureTheory
open scoped ContDiff
variable {d : ℕ} {J : Type}

theorem cell_measurable (d : ℕ) : MeasurableSet (cell d) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

theorem cell_subset (d : ℕ) : cell d ⊆ Metric.closedBall 0 1 := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    rw [Real.norm_eq_abs,abs_of_pos (hx i).1]
    exact (hx i).2

lemma integrable_cell {F : Type} [NormedAddCommGroup F] {f : V d → F}
    (h : Continuous f) : IntegrableOn f (cell d) :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set (cell_subset _)

lemma energy_pos (f : V d → ℂ) : 0 ≤ energy f := integral_nonneg fun _ => sq_nonneg _

lemma energy_int {f : V d → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) (cell d) := integrable_cell (by fun_prop)

lemma energy_add {f g : V d → ℂ} (hf : Continuous f) (hg : Continuous g) :
    energy (f+g) ≤ 2 * (energy f + energy g) := by
  have a := energy_int hf
  have b := energy_int hg
  unfold energy
  rw [← integral_add a b,← integral_const_mul]
  apply integral_mono (energy_int (hf.add hg)) ((a.add b).const_mul _)
  intro x
  simp only [Pi.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans ?_
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

def Estimate (m : ℕ) (F : Local J d → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v, F v ≤ C * ‖level wt m v‖ ^ 2

namespace Estimate
variable {F G : Local J d → ℝ} {m n : ℕ}

lemma mono (h : Estimate m F) (he : ∀ v, G v ≤ F v) : Estimate m G := by
  obtain ⟨C,p,hC⟩ := h
  exact ⟨C,p,fun v => (he v).trans (hC v)⟩

lemma add (h : Estimate m F) (e : Estimate m G) : Estimate m (fun v => F v + G v) := by
  obtain ⟨C,p,hC⟩ := h
  obtain ⟨A,q,hA⟩ := e
  refine ⟨C+A,add_nonneg p q,fun v => ?_⟩
  rw [add_mul]
  exact add_le_add (hC v) (hA v)

lemma scale (h : Estimate m F) {r : ℝ} (hr : 0 ≤ r) : Estimate m (fun v => r * F v) := by
  obtain ⟨C,p,hC⟩ := h
  refine ⟨r*C,mul_nonneg hr p,fun v => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC v) hr

lemma sum {α : Type} (s : Finset α) (H : α → Local J d → ℝ)
    (h : ∀ i, Estimate m (H i)) : Estimate m (fun v => ∑ i ∈ s, H i v) := by
  unfold Estimate at h
  choose C p hC using h
  refine ⟨∑ i ∈ s, C i,Finset.sum_nonneg fun i _ => p i,fun v => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hC i v

lemma pre (h : Estimate m F) (g : Local J d → Local J d)
    (bd : ∀ v, ‖level wt m (g v)‖ ≤ ‖level wt n v‖) : Estimate n (fun v => F (g v)) := by
  obtain ⟨C,p,hC⟩ := h
  exact ⟨C,p,fun v => (hC _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (bd v) 2) p)⟩

lemma bound (g : Local J d → Local J d) (h : Estimate m (fun v => ‖level wt m (g v)‖^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖level wt m (g v)‖ ≤ C * ‖level wt m v‖ := by
  obtain ⟨C,p,hC⟩ := h
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,fun v => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt p]
  exact hC v
end Estimate

lemma energy_value [Fintype J] (a : J) (v : Local J d) :
    energy (value v a) ≤ ‖level wt 0 v‖ ^ 2 := by
  rw [local_parseval]
  exact Finset.single_le_sum (f := fun a => energy (value v a)) (fun _ _ => energy_pos _)
    (Finset.mem_univ a)
end SmallHodge.Spectral.Lattice

-- PatchEnergy
namespace SmallHodge.Spectral.Lattice
open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {d : ℕ} {J : Type}

structure Patch (d : ℕ) where
  K : Set (V d)
  φ : V d → V d
  compact : IsCompact K
  domain : K ⊆ cell d
  smooth : ContDiff ℝ ∞ φ
  target : MapsTo φ K (cell d)
  inj : InjOn φ K
  regular : ∀ x ∈ K, (fderiv ℝ φ x).det ≠ 0

namespace Patch
variable (P : Patch d) {a f : V d → ℂ}

def Cut (P : Patch d) (a : V d → ℂ) := ContDiff ℝ ∞ a ∧ ∀ x, x ∉ P.K → a x = 0

def density (x : V d) := |(fderiv ℝ P.φ x).det|

lemma density_cont : Continuous P.density :=
  (ContinuousLinearMap.continuous_det.comp (P.smooth.continuous_fderiv (by simp))).abs

lemma distortion (ca : P.Cut a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ P.K, ‖a x‖ ^ 2 ≤ C * P.density x := by
  have h : ContinuousOn (fun x => ‖a x‖^2 / P.density x) P.K :=
    ((ca.1.continuous.norm.pow 2).continuousOn).div P.density_cont.continuousOn
      fun x hx => abs_ne_zero.mpr (P.regular x hx)
  obtain ⟨C,b⟩ := P.compact.bddAbove_image h
  refine ⟨max C 0,le_max_right _ _,fun x hx => ?_⟩
  apply (div_le_iff₀ (show 0 < P.density x from abs_pos.mpr (P.regular x hx))).mp
  exact (b (mem_image_of_mem _ hx)).trans (le_max_left _ _)

theorem pull_energy (ca : P.Cut a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V d → ℂ, Continuous f →
      energy (fun x => a x * f (P.φ x)) ≤ C * energy f := by
  obtain ⟨C,p,bd⟩ := P.distortion ca
  refine ⟨C,p,fun f cf => ?_⟩
  let u := fun x => ‖a x * f (P.φ x)‖^2
  let w := fun x => ‖f x‖^2
  have cu : Continuous u := by
    have ha := ca.1.continuous
    have hp := P.smooth.continuous
    unfold u
    fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have vanish (x) (hx : x ∉ P.K) : u x = 0 := by simp [u,ca.2 x hx]
  have eq : ∫ x in cell d, u x = ∫ x in P.K, u x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell d)
        (fun x hx => vanish x (mt (@P.domain x) hx)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.K) vanish]
  have jac : ∫ x in P.φ '' P.K, w x = ∫ x in P.K, P.density x * w (P.φ x) :=
    integral_image_eq_integral_abs_det_fderiv_smul (f' := fderiv ℝ P.φ)
      volume P.compact.measurableSet
      (fun x _ => (P.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) P.inj w
  change (∫ x in cell d, u x) ≤ C * ∫ x in cell d, w x
  rw [eq]
  calc
    _ ≤ C * ∫ x in P.φ '' P.K, w x := by
      rw [jac,← integral_const_mul]
      have ht : ContinuousOn (fun x => P.density x * w (P.φ x)) P.K :=
        (P.density_cont.mul (cw.comp P.smooth.continuous)).continuousOn
      apply setIntegral_mono_on (cu.continuousOn.integrableOn_compact P.compact)
        ((ht.integrableOn_compact P.compact).const_mul C) P.compact.measurableSet
      intro x hx
      change ‖a x * f (P.φ x)‖ ^ 2 ≤ C * (P.density x * ‖f (P.φ x)‖ ^ 2)
      rw [norm_mul,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bd x hx) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrable_cell cw)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => P.target.image_subset hx))
      p
end Patch
end SmallHodge.Spectral.Lattice

-- GridCoordinates
namespace SmallHodge.Spectral.Lattice
open Set Metric Filter
open scoped ContDiff Topology
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

def mid (d : ℕ) : V d := fun _ => 1 / 2
def room (d : ℕ) := ball (mid d) 2
def core (d : ℕ) := closedBall (mid d) (1/4)
def inner (d : ℕ) := ball (mid d) (1/8)

lemma core_compact (d : ℕ) : IsCompact (core d) := isCompact_closedBall _ _
lemma core_room (d : ℕ) : core d ⊆ room d :=
  closedBall_subset_ball (by norm_num)
lemma inner_core (d : ℕ) : inner d ⊆ core d :=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
lemma inner_mid (d : ℕ) : mid d ∈ inner d := mem_ball_self (by norm_num)
lemma core_cell (d : ℕ) : core d ⊆ cell d := by
  intro x hx i
  have h : ‖x - mid d‖ ≤ 1/4 := by rw [← dist_eq_norm];exact hx
  have hi := (norm_le_pi_norm (x-mid d) i).trans h
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
  unfold mid at hi
  exact ⟨by linarith,by linarith⟩

structure Grid (X : Set E) (d : ℕ) where
  F : V d → E
  G : E → V d
  regF : ContDiff ℝ ∞ F
  regG : ContDiff ℝ ∞ G
  lands : MapsTo F (room d) X
  coord : ∀ x ∈ room d, G (F x) = x
  near : ∀ x ∈ room d, ∀ᶠ z in 𝓝 (F x), z ∈ X → F (G z) = z

namespace Grid
variable (A B : Grid X d)

def region := A.F '' core d

lemma compact : IsCompact A.region := (core_compact _).image A.regF.continuous

lemma region_mem {z : E} (h : z ∈ A.region) : z ∈ X ∧ A.G z ∈ core d ∧ A.F (A.G z) = z := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [A.coord _ (core_room _ hx)]
  exact ⟨A.lands (core_room _ hx),hx,rfl⟩

def overlap := core d ∩ A.F ⁻¹' B.region

lemma overlap_compact : IsCompact (A.overlap B) :=
  (core_compact _).inter_right (B.compact.isClosed.preimage A.regF.continuous)

def change (x : V d) := B.G (A.F x)

lemma change_reg : ContDiff ℝ ∞ (A.change B) := B.regG.comp A.regF

lemma on_overlap {x} (h : x ∈ A.overlap B) :
    A.change B x ∈ core d ∧ B.F (A.change B x) = A.F x := (B.region_mem h.2).2

lemma inverse {x} (h : x ∈ A.overlap B) : B.change A (A.change B x) = x := by
  change A.G (B.F (A.change B x)) = x
  rw [(A.on_overlap B h).2,A.coord _ (core_room _ h.1)]

lemma maps : MapsTo (A.change B) (A.overlap B) (B.overlap A) := by
  intro x hx
  obtain ⟨t,e⟩ := A.on_overlap B hx
  exact ⟨t,x,hx.1,e.symm⟩

lemma onto : A.change B '' A.overlap B = B.overlap A := by
  refine Subset.antisymm (A.maps B).image_subset ?_
  intro x hx
  exact ⟨_,B.maps A hx,B.inverse A hx⟩

lemma inverse_near {x} (h : x ∈ A.overlap B) :
    (B.change A ∘ A.change B) =ᶠ[𝓝 x] id := by
  obtain ⟨t,e⟩ := A.on_overlap B h
  have u := B.near _ (core_room _ t)
  rw [e] at u
  filter_upwards [A.regF.continuous.continuousAt.eventually u,
    isOpen_ball.mem_nhds (core_room _ h.1)] with y hy yroom
  change A.G (B.F (B.G (A.F y))) = y
  rw [hy (A.lands yroom),A.coord y yroom]

lemma jacobian {x} (h : x ∈ A.overlap B) :
    (fderiv ℝ (B.change A) (A.change B x)).det * (fderiv ℝ (A.change B) x).det = 1 := by
  have e := (A.inverse_near B h).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((B.change_reg A).differentiable (by simp) _)
    ((A.change_reg B).differentiable (by simp) _),fderiv_id] at e
  have l : (fderiv ℝ (B.change A) (A.change B x)).toLinearMap *
      (fderiv ℝ (A.change B) x).toLinearMap = (1 : Module.End ℝ (V d)) :=
    congrArg ContinuousLinearMap.toLinearMap e
  exact (map_mul LinearMap.det _ _).symm.trans ((congrArg LinearMap.det l).trans (map_one _))

def patch : Patch d where
  K := A.overlap B
  φ := A.change B
  compact := A.overlap_compact B
  domain := fun _ h => core_cell _ h.1
  smooth := A.change_reg B
  target := fun _ h => core_cell _ (A.on_overlap B h).1
  inj := (show LeftInvOn (B.change A) (A.change B) (A.overlap B)
    from fun _ h => A.inverse B h).injOn
  regular := fun _ h => right_ne_zero_of_mul_eq_one (A.jacobian B h)
end Grid
end SmallHodge.Spectral.Lattice

-- ControlledDerivatives
namespace SmallHodge.Spectral.Lattice
open MeasureTheory Filter
open scoped ContDiff Topology
variable {d : ℕ} {J : Type}

def Controlled (m : ℕ) : ℕ → (Local J d → V d → ℂ) → Prop
  | 0, f => (∀ v, ContDiff ℝ ∞ (f v)) ∧ Estimate m (fun v => energy (f v))
  | r+1, f => Controlled m r f ∧ ∀ i : Fin d, Controlled m r (fun v => D i (f v))

namespace Controlled
variable {m n r : ℕ} {f g : Local J d → V d → ℂ}

lemma smooth (h : Controlled m r f) (v : Local J d) : ContDiff ℝ ∞ (f v) := by
  induction r with
  | zero => exact h.1 v
  | succ r ih => exact ih h.1

lemma congr (h : Controlled m r f) (gs : ∀ v, ContDiff ℝ ∞ (g v))
    (e : ∀ v x, x ∈ cell d → f v =ᶠ[𝓝 x] g v) : Controlled m r g := by
  induction r generalizing f g with
  | zero =>
    refine ⟨gs,h.2.mono fun v => le_of_eq ?_⟩
    apply setIntegral_congr_fun (cell_measurable _)
    intro x hx
    dsimp only
    rw [(e v x hx).eq_of_nhds]
  | succ r ih =>
    refine ⟨ih h.1 gs e,fun i => ih (h.2 i) (fun v => d_smooth (gs v) i) ?_⟩
    intro v x hx
    filter_upwards [(e v x hx).fderiv (𝕜 := ℝ)] with y hy
    rw [D,D,hy]

lemma add (h : Controlled m r f) (t : Controlled m r g) : Controlled m r (f+g) := by
  induction r generalizing f g with
  | zero =>
    refine ⟨fun v => (h.1 v).add (t.1 v),?_⟩
    exact ((h.2.add t.2).scale (by norm_num : (0:ℝ) ≤ 2)).mono fun v =>
      energy_add (h.1 v).continuous (t.1 v).continuous
  | succ r ih =>
    refine ⟨ih h.1 t.1,fun i => ?_⟩
    have e : (fun v => D i ((f+g) v)) = (fun v => D i (f v)) + (fun v => D i (g v)) :=
      funext fun v => funext fun x => d_add (h.smooth v) (t.smooth v) i x
    rw [e]
    exact ih (h.2 i) (t.2 i)

lemma pre (h : Controlled m r f) (u : Local J d → Local J d)
    (bound : ∀ v, ‖level wt m (u v)‖ ≤ ‖level wt n v‖) :
    Controlled n r (fun v => f (u v)) := by
  induction r generalizing f with
  | zero => exact ⟨fun v => h.1 _,h.2.pre u bound⟩
  | succ r ih => exact ⟨ih h.1,fun i => ih (h.2 i)⟩

lemma zero (m r : ℕ) : Controlled (J := J) (d := d) m r 0 := by
  induction r with
  | zero =>
    refine ⟨fun v => contDiff_const,0,le_rfl,fun v => ?_⟩
    simp [energy]
  | succ r ih =>
    refine ⟨ih,fun i => ?_⟩
    have h : D i (0 : V d → ℂ) = 0 := by ext x; simp [D]
    simp only [Pi.zero_apply,h]
    exact ih

lemma sum {α : Type} (s : Finset α) (H : α → Local J d → V d → ℂ)
    (h : ∀ i, Controlled m r (H i)) : Controlled m r (∑ i ∈ s, H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero m r
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih
variable [Fintype J]

lemma bootstrap (u : Local J d → Local J d)
    (h : ∀ a : J, Controlled m r (fun v => value (u v) a)) :
    Estimate m (fun v => ‖level wt r (u v)‖ ^ 2) := by
  induction r generalizing u with
  | zero =>
    simp_rw [local_parseval]
    exact Estimate.sum Finset.univ (fun a v => energy (value (u v) a)) fun a => (h a).2
  | succ r ih =>
    have a := ih u fun i => (h i).1
    have b (i : Fin d) := ih (fun v => diffMode i (u v)) fun j => by
      have t := (h j).2 i
      simp only [value_d] at t
      exact t
    have z := Estimate.sum Finset.univ
      (fun i v => ‖level wt r (diffMode i (u v))‖ ^ 2) b
    exact ((a.add z).scale (by norm_num : (0:ℝ) ≤ 2)).mono fun v =>
      derivative_scale (u v) r

theorem bound (u : Local J d → Local J d)
    (h : ∀ a : J, Controlled m m (fun v => value (u v) a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖level wt m (u v)‖ ≤ C * ‖level wt m v‖ :=
  Estimate.bound u (bootstrap u h)
end Controlled
end SmallHodge.Spectral.Lattice

-- PatchDerivative
namespace SmallHodge.Spectral.Lattice
open MeasureTheory Filter Set
open scoped Topology ContDiff
variable {d : ℕ} {J : Type}

lemma axis_expand (x : V d) : x = ∑ j, x j • axis j := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ h
    simp [axis,Pi.single_eq_of_ne (Ne.symm h)]
  · simp

lemma deriv_expand (f : V d → ℂ) (x y : V d) :
    unit⁻¹ * fderiv ℝ f x y = ∑ j, (y j : ℂ) * D j f x := by
  conv_lhs => rw [axis_expand y]
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Complex.real_smul,D]
  ring

namespace Patch
variable (P : Patch d) {a f : V d → ℂ}

def coef (a : V d → ℂ) (i j : Fin d) (x : V d) : ℂ :=
  a x * ((fderiv ℝ P.φ x (axis i) j):ℂ)

lemma derivative_cut (ca : P.Cut a) (i : Fin d) : P.Cut (D i a) := by
  refine ⟨d_smooth ca.1 i,fun x hx => ?_⟩
  have e : a =ᶠ[𝓝 x] (0 : V d → ℂ) := by
    filter_upwards [P.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact ca.2 _ hy
  rw [D,e.fderiv_eq]
  simp

lemma coef_cut (ca : P.Cut a) (i j : Fin d) : P.Cut (P.coef a i j) := by
  refine ⟨?_,fun x hx => by simp [coef,ca.2 x hx]⟩
  have h : ContDiff ℝ ∞ (fun x => fderiv ℝ P.φ x (axis i)) := ((P.smooth.fderiv_right (by simp)).clm_apply
    (contDiff_const (c := axis i)))
  exact ca.1.mul (Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.proj j : V d →L[ℝ] ℝ).contDiff.comp h))

lemma pull_d (ca : P.Cut a) (cf : ContDiff ℝ ∞ f) (i : Fin d) (x : V d) :
    D i (fun y => a y * f (P.φ y)) x =
      D i a x * f (P.φ x) + ∑ j, P.coef a i j x * D j f (P.φ x) := by
  have t : ContDiff ℝ ∞ (fun y => f (P.φ y)) := cf.comp P.smooth
  rw [d_mul ca.1 t]
  apply congrArg (fun z => D i a x * f (P.φ x) + z)
  change a x * D i (f ∘ P.φ) x = _
  rw [D,fderiv_comp x (cf.differentiable (by simp) _) (P.smooth.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply,deriv_expand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coef,mul_assoc]

def piece (P : Patch d) (a : V d → ℂ) (b : J) (v : Local J d) (x : V d) :=
  a x * value v b (P.φ x)
variable [Fintype J]

lemma piece_smooth (ca : P.Cut a) (b : J) (v : Local J d) :
    ContDiff ℝ ∞ (P.piece a b v) :=
  ca.1.mul ((value_smooth v b).comp P.smooth)

theorem piece_control (ca : P.Cut a) (b : J) (m : ℕ) :
    Controlled m m (P.piece a b) := by
  induction m generalizing a with
  | zero =>
    obtain ⟨C,p,h⟩ := P.pull_energy ca
    exact ⟨P.piece_smooth ca b,C,p,fun v =>
      (h _ (value_smooth v b).continuous).trans (mul_le_mul_of_nonneg_left (energy_value b v) p)⟩
  | succ m ih =>
    have mono (v : Local J d) := level_mono v m (m+1) (Nat.le_succ _)
    refine ⟨(ih ca).pre id mono,fun i => ?_⟩
    let H := fun j => fun v => P.piece (P.coef a i j) b (diffMode j v)
    have h (j) : Controlled (m+1) m (H j) :=
      (ih (P.coef_cut ca i j)).pre (diffMode j) fun v => diff_bound j v m
    have e : (fun v => D i (P.piece a b v)) = P.piece (D i a) b + ∑ j, H j := by
      funext v x
      rw [Pi.add_apply,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
      have t := P.pull_d ca (value_smooth v b) i x
      simp only [value_d] at t
      exact t
    rw [e]
    exact ((ih (P.derivative_cut ca i)).pre id mono).add
      (Controlled.sum Finset.univ H h)
end Patch
end SmallHodge.Spectral.Lattice

-- GridMetric
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology Matrix
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

structure AmbientMetric (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →L[ℝ] E →L[ℝ] ℝ
  sym : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x

namespace Grid
variable (A B : Grid X d)

lemma immersion {x} (h : x ∈ room d) : Function.Injective (fderiv ℝ A.F x) := by
  have e : (A.G ∘ A.F) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ball.mem_nhds h] with y hy
    exact A.coord y hy
  have t := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (A.regG.differentiable (by simp) _) (A.regF.differentiable (by simp) _),
    fderiv_id] at t
  have l : Function.LeftInverse (fderiv ℝ A.G (A.F x)) (fderiv ℝ A.F x) :=
    fun v => congrArg (fun f : V d →L[ℝ] V d => f v) t
  exact l.injective

lemma common {x} (h : x ∈ A.overlap B) :
    (B.F ∘ A.change B) =ᶠ[𝓝 x] A.F := by
  obtain ⟨t,e⟩ := A.on_overlap B h
  have u := B.near _ (core_room _ t)
  rw [e] at u
  filter_upwards [A.regF.continuous.continuousAt.eventually u,
    isOpen_ball.mem_nhds (core_room _ h.1)] with y hy yroom
  exact hy (A.lands yroom)

lemma chain {x} (h : x ∈ A.overlap B) :
    (fderiv ℝ B.F (A.change B x)).comp (fderiv ℝ (A.change B) x) = fderiv ℝ A.F x := by
  rw [← fderiv_comp x (B.regF.differentiable (by simp) _)
    ((A.change_reg B).differentiable (by simp) _)]
  exact (A.common B h).fderiv_eq
variable (g : AmbientMetric E)

def gram (x : V d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => g.B (fderiv ℝ A.F x (axis i)) (fderiv ℝ A.F x (axis j))

lemma tangent_smooth (i : Fin d) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ A.F x (axis i)) :=
  (A.regF.fderiv_right (by simp)).clm_apply contDiff_const

lemma gram_smooth (i j : Fin d) : ContDiff ℝ ∞ (fun x => A.gram g x i j) :=
  (g.B.contDiff.comp (A.tangent_smooth i)).clm_apply (A.tangent_smooth j)

lemma gram_value (x v w : V d) :
    g.B (fderiv ℝ A.F x v) (fderiv ℝ A.F x w) =
    star v ⬝ᵥ (A.gram g x *ᵥ w) := by
  conv_lhs => rw [axis_expand v,axis_expand w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum,Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,
    gram,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma gram_pos {x} (h : x ∈ room d) : (A.gram g x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    rw [Matrix.conjTranspose_apply,star_trivial]
    exact g.sym _ _
  intro v hv
  rw [← A.gram_value]
  exact g.pos _ (fun e => hv (A.immersion h (e.trans (map_zero _).symm)))

lemma gram_det_smooth : ContDiff ℝ ∞ (fun x => (A.gram g x).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  exact fun i _ => A.gram_smooth g (σ i) i
end Grid
end SmallHodge.Spectral.Lattice

-- FrameCoordinates
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}

structure GridFrame (A : Grid X r) (g : AmbientMetric E) where
  w : Fin r → V r → V r
  reg : ∀ i x, x ∈ room r → ContDiffAt ℝ ∞ (w i) x
  orth : ∀ x ∈ room r, ∀ i j,
    g.B (fderiv ℝ A.F x (w i x)) (fderiv ℝ A.F x (w j x)) = if i = j then 1 else 0

namespace GridFrame
variable (P : GridFrame A g)

def tangent (i : Fin r) (x : V r) := fderiv ℝ A.F x (P.w i x)
def dual (i : Fin r) (x : V r) := g.B (P.tangent i x)

lemma smooth_tangent (i) {x} (h : x ∈ room r) : ContDiffAt ℝ ∞ (P.tangent i) x :=
  (A.regF.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply (P.reg i x h)

lemma smooth_dual (i) {x} (h : x ∈ room r) : ContDiffAt ℝ ∞ (P.dual i) x :=
  g.B.contDiff.contDiffAt.comp _ (P.smooth_tangent i h)

lemma coord {x} (hx : x ∈ room r) (i j) :
    P.dual i x (P.tangent j x) = if i = j then 1 else 0 := P.orth x hx i j

lemma independent {x} (hx : x ∈ room r) :
    LinearIndependent ℝ (fun i => P.w i x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c e i
  have h := congrArg (fun v => P.dual i x (fderiv ℝ A.F x v)) e
  change P.dual i x (fderiv ℝ A.F x (∑ j, c j • P.w j x)) =
    P.dual i x (fderiv ℝ A.F x 0) at h
  simp only [map_sum,map_smul,map_zero,GridFrame.dual,GridFrame.tangent,P.orth x hx,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  exact h

def basis {x} (hx : x ∈ room r) : Module.Basis (Fin r) ℝ (V r) :=
  Module.Basis.mk (P.independent hx)
    ((P.independent hx).span_eq_top_of_card_eq_finrank' (Module.finrank_pi ℝ).symm).ge

lemma basis_apply {x} (hx : x ∈ room r) (i) : P.basis hx i = P.w i x :=
  Module.Basis.mk_apply _ _ _

lemma repr {x} (hx : x ∈ room r) (v) (i) :
    (P.basis hx).repr v i = P.dual i x (fderiv ℝ A.F x v) := by
  have h := congrArg (fun t => P.dual i x (fderiv ℝ A.F x t)) ((P.basis hx).sum_repr v)
  simp only [map_sum,map_smul,P.basis_apply,GridFrame.dual,GridFrame.tangent,P.orth x hx,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at h
  exact h

lemma expand {x} (hx : x ∈ room r) (v : V r) :
    ∑ i, P.dual i x (fderiv ℝ A.F x v) • P.w i x = v := by
  simpa only [P.repr hx,P.basis_apply] using (P.basis hx).sum_repr v

lemma expand_ambient {x} (hx : x ∈ room r) (v : V r) :
    ∑ i, P.dual i x (fderiv ℝ A.F x v) • P.tangent i x = fderiv ℝ A.F x v := by
  simpa only [map_sum,map_smul,tangent] using congrArg (fderiv ℝ A.F x) (P.expand hx v)
end GridFrame
end SmallHodge.Spectral.Lattice

-- ExteriorSigns
namespace SmallHodge.Exterior
open Finset
variable {ι : Type} [LinearOrder ι]

abbrev Sector (ι : Type) (q : ℕ) := {s : Finset ι // s.card = q}

def sign (i : ι) (s : Finset ι) : ℂ := (-1) ^ (s.filter (· < i)).card

lemma sign_star (i : ι) (s : Finset ι) : star (sign i s) = sign i s := by
  simp [sign]

lemma sign_sq (i : ι) (s : Finset ι) : sign i s * sign i s = 1 := by
  unfold sign
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

lemma sign_insert {i j : ι} {s : Finset ι} (n : j ∉ s) :
    sign i (insert j s) = if j < i then -sign i s else sign i s := by
  unfold sign
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [n]),pow_succ,mul_neg_one]
  · rfl

lemma sign_same (i : ι) (s : Finset ι) : sign i (insert i s) = sign i s := by
  by_cases h : i ∈ s
  · rw [insert_eq_of_mem h]
  rw [sign_insert h,if_neg (lt_irrefl i)]

lemma sign_erase (i : ι) (s : Finset ι) : sign i (s.erase i) = sign i s := by
  by_cases h : i ∈ s
  · rw [← sign_same i (s.erase i),insert_erase h]
  rw [erase_eq_of_notMem h]

lemma sign_cancel {i j : ι} {s : Finset ι} (ne : i ≠ j) (m : i ∈ s) (n : j ∉ s) :
    sign i s * sign j (s.erase i) + sign j s * sign i (insert j s) = 0 := by
  have e : sign j s = if i < j then -sign j (s.erase i) else sign j (s.erase i) := by
    simpa only [insert_erase m] using (sign_insert (i := j) (notMem_erase i s))
  rw [e,sign_insert n]
  rcases lt_or_gt_of_ne ne with h|h
  · rw [if_pos h,if_neg (not_lt_of_ge h.le)]
    ring
  rw [if_neg (not_lt_of_ge h.le),if_pos h]
  ring

def wedge (i : ι) (s t : Finset ι) : ℂ :=
  if i ∉ t ∧ insert i t = s then sign i t else 0

lemma wedge_star (i : ι) (s t : Finset ι) : star (wedge i s t) = wedge i s t := by
  unfold wedge
  split <;> simp [sign_star]

lemma wedge_row (i : ι) (s t : Finset ι) :
    wedge i s t = if i ∈ s ∧ s.erase i = t then sign i s else 0 := by
  unfold wedge
  split
  · next h =>
    obtain ⟨n,rfl⟩ := h
    rw [if_pos ⟨mem_insert_self _ _,erase_insert n⟩,sign_same]
  · next h =>
    apply Eq.symm
    exact if_neg (by rintro ⟨m,rfl⟩; exact h ⟨notMem_erase _ _,insert_erase m⟩)
end SmallHodge.Exterior

-- OrderedMinors
namespace SmallHodge.Exterior
open exteriorPower
variable {ι : Type} [LinearOrder ι] {q : ℕ}
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def order (s : Sector ι q) : Fin q ↪o ι := s.val.orderEmbOfFin s.property

def minor (B : Module.Basis ι ℝ E) (v : Fin q → E) (s : Sector ι q) :=
  (Matrix.of fun i j => B.coord (order s j) (v i)).det

lemma from_power (B : Module.Basis ι ℝ E) (v : Fin q → E) (s : Sector ι q) :
    (B.exteriorPower q).repr (ιMulti ℝ q v) s = minor B v s := by
  erw [basis_repr_apply,ιMultiDual_apply_ιMulti,Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

lemma evaluate (B : Module.Basis ι ℝ E) (f : E [⋀^Fin q]→ₗ[ℝ] ℂ) (s : Sector ι q) :
    alternatingMapLinearEquiv f (B.exteriorPower q s) = f (B ∘ order s) := by
  erw [basis_apply,ιMulti_family,alternatingMapLinearEquiv_apply_ιMulti,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

theorem components [Fintype ι] (B : Module.Basis ι ℝ E) (f : E [⋀^Fin q]→ₗ[ℝ] ℂ) (v : Fin q → E) :
    (∑ s : Sector ι q, f (B ∘ order s) * (minor B v s : ℂ)) = f v := by
  let _ : Fintype (Set.powersetCard ι q) := inferInstanceAs (Fintype (Sector ι q))
  have h := congrArg (alternatingMapLinearEquiv f) ((B.exteriorPower q).sum_repr (ιMulti ℝ q v))
  rw [map_sum,alternatingMapLinearEquiv_apply_ιMulti] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,Complex.real_smul,evaluate,from_power,mul_comm]

lemma minor_basis (B : Module.Basis ι ℝ E) (s t : Sector ι q) :
    minor B (B ∘ order t) s = if s = t then 1 else 0 := by
  rw [← from_power]
  have u : ιMulti ℝ q (B ∘ order t) = B.exteriorPower q t := by
    erw [basis_apply,ιMulti_family,Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rfl
  erw [u,Module.Basis.repr_self]
  by_cases e : s = t
  · subst t
    rw [if_pos rfl]
    exact Finsupp.single_eq_same
  rw [if_neg e]
  exact Finsupp.single_eq_of_ne e
end SmallHodge.Exterior

-- FrameAlternating
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)

def detAlt (q : ℕ) : (Fin q → ℝ) [⋀^Fin q]→L[ℝ] ℝ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun M : Fin q → Fin q → ℝ => (Matrix.of M).det)
    exact (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det

def omega (s : Sector (Fin r) q) (x : V r) : E [⋀^Fin q]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap <|
    (detAlt q).compContinuousLinearMap (ContinuousLinearMap.pi fun j => P.dual (order s j) x)

def vectors (s : Sector (Fin r) q) (x : V r) : Fin q → E :=
  fun j => P.tangent (order s j) x

lemma formula (s : Sector (Fin r) q) (x : V r) (v : Fin q → E) :
    P.omega s x v =
      ((Matrix.of fun i j => P.dual (order s j) x (v i)).det : ℝ) := rfl

lemma at_vectors (s : Sector (Fin r) q) {x : V r} (hx : x ∈ room r) (v : Fin q → V r) :
    P.omega s x (fderiv ℝ A.F x ∘ v) = (minor (P.basis hx) v s : ℂ) := by
  rw [P.formula,minor]
  simp only [Module.Basis.coord_apply,P.repr hx,Function.comp_apply]

lemma unit (s t : Sector (Fin r) q) {x : V r} (hx : x ∈ room r) :
    P.omega s x (P.vectors t x) = if s = t then 1 else 0 := by
  have e : P.vectors t x = fderiv ℝ A.F x ∘ (P.basis hx ∘ order t) := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,P.basis_apply]
    rfl
  rw [e,P.at_vectors s hx,minor_basis]
  split_ifs <;> simp

theorem resolve {x : V r} (hx : x ∈ room r)
    (f : E [⋀^Fin q]→L[ℝ] ℂ) (v : Fin q → V r) :
    (∑ s : Sector (Fin r) q, f (P.vectors s x) *
      P.omega s x (fderiv ℝ A.F x ∘ v)) = f (fderiv ℝ A.F x ∘ v) := by
  let F := f.compContinuousLinearMap (fderiv ℝ A.F x)
  refine Eq.trans ?_ (components (P.basis hx) F.toAlternatingMap v)
  apply Finset.sum_congr rfl
  intro s _
  rw [P.at_vectors s hx]
  have e : P.vectors s x = fderiv ℝ A.F x ∘ (P.basis hx ∘ order s) := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,P.basis_apply]
    rfl
  rw [e]
  rfl
end GridFrame
end SmallHodge.Spectral.Lattice

-- GridFactor
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace Grid
variable (A : Grid X r)
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma factor {f : D → E} {u : D} (s : DifferentiableAt ℝ f u)
    (h : ∀ᶠ y in 𝓝 u, f y ∈ X) {x : V r} (hx : x ∈ room r) (e : A.F x = f u) :
    fderiv ℝ f u = (fderiv ℝ A.F x).comp (fderiv ℝ (A.G ∘ f) u) := by
  have n := A.near x hx
  rw [e] at n
  have eq : f =ᶠ[𝓝 u] A.F ∘ (A.G ∘ f) := by
    filter_upwards [s.continuousAt.eventually n,h] with y hy m
    exact (hy m).symm
  have t := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (A.regF.differentiable (by simp) _)
    ((A.regG.differentiable (by simp) _).comp _ s),Function.comp_apply,← e,A.coord _ hx] at t
  exact t
end Grid

namespace GridFrame
variable (P : GridFrame A g)
variable {B : Grid X r} (Q : GridFrame B g)

lemma transition (s : Sector (Fin r) q) {x y : V r} (hx : x ∈ room r) (hy : y ∈ room r)
    (e : B.F y = A.F x) (f : E [⋀^Fin q]→L[ℝ] ℂ) :
    (∑ t : Sector (Fin r) q, f (Q.vectors t y) *
      Q.omega t y (P.vectors s x)) = f (P.vectors s x) := by
  let L := fderiv ℝ (B.G ∘ A.F) x
  let v := fun i => L (P.w (order s i) x)
  have rule := B.factor (A.regF.differentiable (by simp) x)
    ((isOpen_ball.eventually_mem hx).mono (fun _ m => A.lands m)) hy e
  have t : P.vectors s x = fderiv ℝ B.F y ∘ v := by
    funext i
    rw [vectors,tangent,rule]
    rfl
  rw [t]
  exact Q.resolve hy f v
end GridFrame
end SmallHodge.Spectral.Lattice

-- CreationMatrices
namespace SmallHodge.Exterior
open Finset
variable {ι : Type} [LinearOrder ι] [Fintype ι] {q : ℕ}

def E (i : ι) (s : Sector ι (q+1)) (t : Sector ι q) := wedge i s.val t.val

lemma row (i : ι) (s : Sector ι (q+1)) (f : Finset ι → ℂ) :
    ∑ t : Sector ι q, E i s t * f t.val =
      if i ∈ s.val then sign i s.val * f (s.val.erase i) else 0 := by
  by_cases m : i ∈ s.val
  · let u : Sector ι q := ⟨s.val.erase i,by rw [card_erase_of_mem m,s.property,Nat.add_sub_cancel]⟩
    rw [if_pos m,sum_eq_single u]
    · rw [E,wedge_row,if_pos ⟨m,rfl⟩]
    · intro t _ h
      have ne : s.val.erase i ≠ t.val := fun e => h (Subtype.ext e.symm)
      rw [E,wedge_row,if_neg (fun z => ne z.2),zero_mul]
    · simp
  simp [E,wedge_row,m]

lemma column (i : ι) (s : Sector ι q) (f : Finset ι → ℂ) :
    ∑ t : Sector ι (q+1), E i t s * f t.val =
      if i ∉ s.val then sign i s.val * f (insert i s.val) else 0 := by
  by_cases m : i ∈ s.val
  · simp [E,wedge,m]
  let u : Sector ι (q+1) := ⟨insert i s.val,by rw [card_insert_of_notMem m,s.property]⟩
  rw [if_pos m,sum_eq_single u]
  · rw [E,wedge,if_pos ⟨m,rfl⟩]
  · intro t _ h
    have ne : insert i s.val ≠ t.val := fun e => h (Subtype.ext e.symm)
    rw [E,wedge,if_neg (fun z => ne z.2),zero_mul]
  · simp

theorem car (i j : ι) (s u : Sector ι (q+1)) :
    (∑ t : Sector ι q, E i s t * E j u t) + (∑ t : Sector ι (q+2), E j t s * E i t u) =
      (if i = j then (1:ℂ) else 0) * (if s = u then (1:ℂ) else 0) := by
  have r := row i s (fun t => wedge j u.val t)
  have c := column j s (fun t => wedge i t u.val)
  unfold E at r c ⊢
  rw [r,c,wedge_row i (insert j s.val) u.val]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,one_mul]
    have rel : s.val = u.val ↔ s = u := Subtype.ext_iff.symm
    by_cases m : i ∈ s.val
    · rw [if_pos m,if_neg (not_not.mpr m),add_zero,wedge]
      simp only [notMem_erase,not_false_eq_true,insert_erase m,true_and,rel,sign_erase]
      split <;> simp [sign_sq]
    rw [if_neg m,if_pos m,zero_add,erase_insert m,sign_same]
    simp only [mem_insert_self,true_and,rel]
    split <;> simp [sign_sq]
  rw [if_neg e,zero_mul]
  by_cases m : i ∈ s.val
  · by_cases n : j ∈ s.val
    · simp [m,n,wedge,mem_erase,Ne.symm e]
    rw [if_pos m,if_pos n,wedge,erase_insert_of_ne (Ne.symm e)]
    simp only [mem_erase,n,not_false_eq_true,and_false,mem_insert,m,or_true,true_and]
    split
    · exact sign_cancel e m n
    simp
  simp [m,mem_insert,e]
end SmallHodge.Exterior

-- ExteriorMatrix
namespace SmallHodge.Exterior
open Matrix Finset
open scoped Matrix
variable {ι : Type} [LinearOrder ι] [Fintype ι]

def create (q : ℕ) (i : ι) : Matrix (Sector ι (q+1)) (Sector ι q) ℂ :=
  Matrix.of (E i)
def contract (q : ℕ) (i : ι) := (create q i)ᴴ
omit [Fintype ι] in
lemma create_entry {q} (i : ι) (s : Sector ι (q+1)) (u : Sector ι q) :
    create q i s u = E i s u := rfl
omit [Fintype ι] in
lemma contract_entry {q} (i : ι) (s : Sector ι q) (u : Sector ι (q+1)) :
    contract q i s u = E i u s := wedge_star i _ _

theorem basis_identity (q : ℕ) (i j : ι) :
    create q i * contract q j + contract (q+1) j * create (q+1) i =
    if i = j then 1 else 0 := by
  ext s u
  simp only [Matrix.add_apply,Matrix.mul_apply,create_entry,contract_entry,car]
  split <;> simp [Matrix.one_apply]

def raise (q : ℕ) (a : ι → ℂ) := ∑ i, a i • create q i
def drop (q : ℕ) (b : ι → ℂ) := ∑ j, b j • contract q j

theorem drop_star (q : ℕ) (a : ι → ℂ) :
    (raise q a)ᴴ = drop q (fun i => star (a i)) := by
  simp only [raise,drop,conjTranspose_sum,conjTranspose_smul,contract]

theorem contract_single (q : ℕ) (a : ι → ℂ) (j : ι) :
    raise q a * contract q j + contract (q+1) j * raise (q+1) a = a j • 1 := by
  simp only [raise,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← Finset.sum_add_distrib,← smul_add,basis_identity]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

theorem symbol_identity (q : ℕ) (a b : ι → ℂ) :
    raise q a * drop q b + drop (q+1) b * raise (q+1) a =
    (∑ i, a i * b i) • (1 : Matrix (Sector ι (q+1)) (Sector ι (q+1)) ℂ) := by
  simp only [drop,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← Finset.sum_add_distrib,← smul_add,contract_single,smul_smul,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem hermitian_identity (q : ℕ) (a b : ι → ℂ) :
    raise q a * (raise q b)ᴴ + (raise (q+1) b)ᴴ * raise (q+1) a =
    (∑ i, a i * star (b i)) • (1 : Matrix (Sector ι (q+1)) (Sector ι (q+1)) ℂ) := by
  rw [drop_star,drop_star,symbol_identity]
end SmallHodge.Exterior

-- SectorIndex
namespace SmallHodge.Exterior
open Finset
variable {ι : Type} [LinearOrder ι] {q : ℕ}

lemma listed (s : Sector ι q) (p : Fin q) : order s p ∈ s.val :=
  orderEmbOfFin_mem _ _ _

lemma occurs {s : Sector ι q} {i} (h : i ∈ s.val) : ∃ p, order s p = i := by
  change i ∈ Set.range (order s)
  rw [order,range_orderEmbOfFin]
  exact h

lemma sign_order (s : Sector ι q) (p : Fin q) :
    sign (order s p) s.val = (-1 : ℂ)^p.val := by
  have e : s.val.filter (· < order s p) = (Iio p).image (order s) := by
    ext i
    simp only [mem_filter,mem_image,mem_Iio]
    constructor
    · rintro ⟨m,l⟩
      obtain ⟨j,rfl⟩ := occurs m
      exact ⟨j,(order s).lt_iff_lt.mp l,rfl⟩
    rintro ⟨j,l,rfl⟩
    exact ⟨listed _ _,(order s).strictMono l⟩
  rw [sign,e,card_image_of_injective _ (order s).injective,Fin.card_Iio]

def omitAt (s : Sector ι (q+1)) (p : Fin (q+1)) : Sector ι q :=
  ⟨s.val.erase (order s p),by rw [card_erase_of_mem (listed s p),s.property,Nat.add_sub_cancel]⟩

lemma order_omit (s : Sector ι (q+1)) (p : Fin (q+1)) :
    (order s) ∘ p.succAbove = ⇑(order (omitAt s p)) := by
  apply Finset.orderEmbOfFin_unique _ _ ((order s).strictMono.comp (Fin.strictMono_succAbove _))
  intro i
  apply mem_erase.mpr
  exact ⟨(order s).injective.ne (Fin.succAbove_ne _ _),listed _ _⟩

lemma create_at (s : Sector ι (q+1)) (p : Fin (q+1)) (t : Sector ι q) :
    create q (order s p) s t = if omitAt s p = t then (-1 : ℂ)^p.val else 0 := by
  rw [create_entry,E,wedge_row,sign_order]
  have e : s.val.erase (order s p) = t.val ↔ omitAt s p = t :=
    ⟨fun k => Subtype.ext k,fun k => congrArg Subtype.val k⟩
  simp only [listed,true_and,e]
end SmallHodge.Exterior

-- PairedContraction
namespace SmallHodge.Exterior
open Matrix
open scoped Matrix
variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma vacuum (i j : ι) : contract 0 j * create 0 i = if i = j then 1 else 0 := by
  ext s u
  have e : s.val = ∅ := Finset.card_eq_zero.mp s.property
  have z : u.val = ∅ := Finset.card_eq_zero.mp u.property
  have su : s = u := Subtype.ext (e.trans z.symm)
  have h := column j s (fun t => wedge i t u.val)
  simp only [Matrix.mul_apply,contract_entry,create_entry,E]
  unfold E at h
  rw [h]
  by_cases eq : i = j
  · rw [if_pos eq,Matrix.one_apply,if_pos su]
    simp [wedge,z,sign,su,eq]
  simp [wedge,z,sign,su,eq]

lemma vacuum_raise (a : ι → ℂ) (j : ι) :
    contract 0 j * raise 0 a = a j • 1 := by
  simp only [raise,Matrix.mul_sum,Matrix.mul_smul,vacuum]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

def plane (q : ℕ) (i j : ι) := contract q j * contract (q+1) i

lemma start (a : ι → ℂ) (i j : ι) :
    plane 0 i j * raise 1 a =
    a i • contract 0 j - a j • contract 0 i := by
  have h := eq_sub_of_add_eq' (contract_single 0 a i)
  rw [plane,Matrix.mul_assoc,h,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      ← Matrix.mul_assoc,vacuum_raise,Matrix.smul_mul,Matrix.one_mul]

lemma next (q : ℕ) (a : ι → ℂ) (i j : ι) :
    plane (q+1) i j * raise (q+2) a - raise q a * plane q i j =
    a i • contract (q+1) j - a j • contract (q+1) i := by
  have h := eq_sub_of_add_eq' (contract_single (q+1) a i)
  have t := eq_sub_of_add_eq' (contract_single q a j)
  rw [plane,plane,Matrix.mul_assoc,h,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      ← Matrix.mul_assoc,t,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc]
  abel
end SmallHodge.Exterior

-- SectorFormula
namespace SmallHodge.Exterior
open Finset Matrix
open scoped Matrix
variable {ι : Type} [LinearOrder ι] {q : ℕ}
  {H : Type} [AddCommGroup H] [Module ℝ H]

def readings (v : ι → H) (f : H [⋀^Fin q]→ₗ[ℝ] ℂ) (s : Sector ι q) :=
  f (v ∘ order s)

lemma prepend (v : ι → H) (f : H [⋀^Fin (q+1)]→ₗ[ℝ] ℂ)
    (s : Sector ι (q+1)) (p : Fin (q+1)) :
    f (vecCons (v (order s p)) (v ∘ order (omitAt s p))) =
      (-1 : ℂ)^p.val * readings v f s := by
  have h := f.neg_one_pow_smul_map_insertNth p ((v ∘ order s) p) (p.removeNth (v ∘ order s))
  rw [Fin.insertNth_removeNth,Function.update_eq_self,← Int.cast_smul_eq_zsmul ℂ,
    Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul] at h
  rw [← order_omit]
  exact h.symm
variable [Fintype ι]

lemma contract_read (v : ι → H) (f : H [⋀^Fin (q+1)]→ₗ[ℝ] ℂ) (i : ι) :
    contract q i *ᵥ readings v f = readings v (f.curryLeft (v i)) := by
  funext t
  change ∑ s, contract q i t s * readings v f s = f (vecCons (v i) (v ∘ order t))
  simp only [contract_entry]
  by_cases m : i ∈ t.val
  · obtain ⟨p,rfl⟩ := occurs m
    have z := f.map_eq_zero_of_eq (vecCons (v (order t p)) (v ∘ order t))
      (i := p.succ) (j := 0) rfl (Fin.succ_ne_zero _)
    simp [z,E,wedge,m]
  let s : Sector ι (q+1) := ⟨insert i t.val,by rw [card_insert_of_notMem m,t.property]⟩
  obtain ⟨p,e⟩ := occurs (s := s) (mem_insert_self _ _)
  have o : omitAt s p = t := Subtype.ext (by
    change s.val.erase (order s p) = t.val
    rw [e]
    exact erase_insert m)
  have w := prepend v f s p
  rw [e,o] at w
  rw [w,sum_eq_single s]
  · have u : E i s t = (-1 : ℂ) ^ p.val := by
      rw [← e,← create_entry,create_at,if_pos o]
    rw [u]
  · intro y _ n
    rw [E,wedge,if_neg (fun h => n (Subtype.ext h.2.symm)),zero_mul]
  · simp

lemma plane_read (v : ι → H) (f : H [⋀^Fin (q+2)]→ₗ[ℝ] ℂ) (i j : ι) :
    plane q i j *ᵥ readings v f =
      readings v ((f.curryLeft (v i)).curryLeft (v j)) := by
  rw [plane,← mulVec_mulVec,contract_read,contract_read]

theorem alternate (s : Sector ι (q+1)) (F : ι → Sector ι q → ℂ) :
    (∑ i, ∑ t, create q i s t * F i t) =
      ∑ p : Fin (q+1), (-1 : ℂ)^p.val * F (order s p) (omitAt s p) := by
  rw [← sum_subset (subset_univ s.val) (by
    intro i _ hi
    simp [create_entry,E,wedge_row,hi])]
  have e : s.val = univ.image (order s) := (image_orderEmbOfFin_univ _ _).symm
  conv_lhs => enter [1]; rw [e]
  rw [sum_image (order s).injective.injOn]
  apply sum_congr rfl
  intro p _
  simp only [create_at,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
end SmallHodge.Exterior

-- ExteriorCoordinates
namespace SmallHodge.Exterior
open Finset Matrix
open scoped Matrix
variable {ι : Type} [LinearOrder ι] {q : ℕ}
  {H : Type} [AddCommGroup H] [Module ℝ H]
variable [Fintype ι]

def dualAlt (B : Module.Basis ι ℝ H) (s : Sector ι q) : H [⋀^Fin q]→ₗ[ℝ] ℂ :=
  Complex.ofRealCLM.toLinearMap.compAlternatingMap
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun j => B.coord (order s j)))
omit [Fintype ι] in
lemma dual_read (B : Module.Basis ι ℝ H) (s t : Sector ι q) :
    readings B (dualAlt B s) t = if s = t then 1 else 0 := by
  change (minor B (B ∘ order t) s : ℂ) = _
  rw [minor_basis]
  split <;> simp

lemma matrix_ext {J : Type} (B : Module.Basis ι ℝ H)
    {A D : Matrix J (Sector ι q) ℂ}
    (h : ∀ f : H [⋀^Fin q]→ₗ[ℝ] ℂ, A *ᵥ readings B f = D *ᵥ readings B f) : A = D := by
  ext i j
  have e := congrFun (h (dualAlt B j)) i
  simpa only [mulVec,dotProduct,dual_read,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,if_true] using e
omit [Fintype ι] in
lemma swap_left (f : H [⋀^Fin (q+2)]→ₗ[ℝ] ℂ) (a b : H) :
    (f.curryLeft a).curryLeft b = -(f.curryLeft b).curryLeft a := by
  have z (v : H) : (f.curryLeft v).curryLeft v = 0 := by
    ext x
    exact f.map_eq_zero_of_eq (vecCons v (vecCons v x)) (i := 0) (j := 1) rfl (Ne.symm (Fin.succ_ne_zero (0 : Fin (q+1))))
  have e := z (a+b)
  rw [map_add f.curryLeft,AlternatingMap.curryLeft_add,LinearMap.add_apply,map_add,map_add,z,z,
    zero_add,add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

lemma plane_swap (q : ℕ) (i j : ι) : plane q i j = -plane q j i := by
  let b := Pi.basisFun ℝ ι
  apply matrix_ext b
  intro f
  rw [neg_mulVec,plane_read,plane_read,swap_left]
  rfl
end SmallHodge.Exterior

-- FrameContraction
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)
variable {B : Grid X r} (Q : GridFrame B g)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma expand_other {x y : V r} (hx : x ∈ room r) (hy : y ∈ room r)
    (e : B.F y = A.F x) (i) :
    (∑ j, Q.dual j y (P.tangent i x) • Q.tangent j y) = P.tangent i x := by
  have rule := B.factor (A.regF.differentiable (by simp) x)
    ((isOpen_ball.eventually_mem hx).mono (fun _ m => A.lands m)) hy e
  simp only [tangent,rule,ContinuousLinearMap.comp_apply]
  exact Q.expand_ambient hy _

theorem trace_move {x y : V r} (hx : x ∈ room r) (hy : y ∈ room r)
    (e : B.F y = A.F x) (F : E →L[ℝ] E →L[ℝ] W) (J : E →L[ℝ] E) :
    (∑ i, F (P.tangent i x) (J (P.tangent i x))) =
      ∑ j, F (Q.tangent j y) (J (Q.tangent j y)) := by
  calc
    _ = ∑ i, ∑ j, Q.dual j y (P.tangent i x) • F (Q.tangent j y) (J (P.tangent i x)) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => arg 1; rw [← P.expand_other Q hx hy e i]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs => arg 2; rw [← Q.expand_other P hy hx e.symm j]
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl fun i _ => congrArg (· • F _ _) (g.sym _ _)

def twice (f : E [⋀^Fin (q+2)]→L[ℝ] ℂ) :
    E →L[ℝ] E →L[ℝ] E [⋀^Fin q]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap.comp f.curryLeft

lemma twist_swap (f : E [⋀^Fin (q+2)]→L[ℝ] ℂ) (a b : E) :
    twice f a b = -twice f b a := by
  apply ContinuousAlternatingMap.ext
  intro w
  exact DFunLike.congr_fun (swap_left f.toAlternatingMap a b) w
end GridFrame
end SmallHodge.Spectral.Lattice

-- UniformCauchy
namespace SmallHodge
open Set Filter Metric
open scoped Topology

theorem bounded_local_derivative {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    (u) (hu : u ∈ Metric.closedBall u₀ (r₀ / 2)) : ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let v₁ : Fin d → ℂ := (‖v‖⁻¹ : ℝ) • v
    have hv₁ : ‖v₁‖ = 1 := by
      simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
    let γ : ℂ → ℂ := fun z => g (u + z • v₁)
    have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
        _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
        _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
        _ ≤ r₀ / 2 + r₀ / 2 := by linarith
        _ = r₀ := by ring
    have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
      hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
        (fun z hz => hr₀sub (hmaps z hz))
    have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
      refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball (0 : ℂ) (by positivity)]
      exact hγ_on.continuousOn
    have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
      have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
        have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
          (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
            (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
        have h0eq : u + (0 : ℂ) • v₁ = u := by simp
        rwa [h0eq]
      have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
      exact hgu.comp_hasDerivAt 0 hline
    have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
      (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
    rw [hderiv_γ.deriv] at hca
    have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
      rw [← map_smul]; congr 1
      rw [Complex.coe_smul]
      simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
    have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
    rw [hle] at hca
    nlinarith

theorem bounded_local_variation {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    {u : Fin d → ℂ} (hu : u ∈ closedBall u₀ (r₀/2)) :
    dist (g u) (g u₀) ≤ (2*M/r₀) * dist u u₀ := by
  have hfd_bound := bounded_local_derivative hr₀pos hpos hU hr₀sub hg hM
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  rw [dist_eq_norm,dist_eq_norm]
  exact hg_lip u hu u₀ (mem_closedBall_self (by positivity))
end SmallHodge

-- UniformAnalytic
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ}
    {F : ℕ → (Fin d → ℂ) → ℂ} {f : (Fin d → ℂ) → ℂ}

theorem cauchy_uniform_differences
    (op : IsOpen U) {r : ℝ} (pos : 0 < r) (sub : closedBall x r ⊆ U)
    (diff : ∀ n, DifferentiableOn ℂ (F n) U) (lim : TendstoUniformlyOn F f atTop U)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (fderiv ℂ (F n) x) (fderiv ℂ (F m) x) < ε ∧
      ∀ y ∈ closedBall x (r/2), dist (F n y - F m y) (F n x - F m x) ≤ ε * dist y x := by
  obtain ⟨N,bound⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 lim (ε*r/8) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  have h : ∀ y ∈ closedBall x r, ‖(F n - F m) y‖ ≤ ε*r/4 := by
    intro y hy
    rw [Pi.sub_apply,← dist_eq_norm]
    linarith [bound n hn y (sub hy),bound m hm y (sub hy),
      dist_triangle_left (F n y) (F m y) (f y)]
  have small : 2 * (ε*r/4) / r < ε := by rw [div_lt_iff₀ pos]; nlinarith
  have hx := op.mem_nhds (sub (mem_closedBall_self pos.le))
  constructor
  · rw [dist_eq_norm,← fderiv_sub ((diff n).differentiableAt hx) ((diff m).differentiableAt hx)]
    exact lt_of_le_of_lt (bounded_local_derivative pos (by positivity) op sub
      ((diff n).sub (diff m)) h _ (mem_closedBall_self (by positivity))) small
  intro y hy
  exact (bounded_local_variation pos (by positivity) op sub
    ((diff n).sub (diff m)) h hy).trans (mul_le_mul_of_nonneg_right small.le dist_nonneg)

theorem uniform_analytic (op : IsOpen U) (diff : ∀ n, DifferentiableOn ℂ (F n) U)
    (lim : TendstoUniformlyOn F f atTop U) (hx : x ∈ U) : DifferentiableAt ℂ f x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (op.mem_nhds hx)
  have estimates := cauchy_uniform_differences op pos sub diff lim
  have c : CauchySeq (fun n => fderiv ℂ (F n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,h⟩ := estimates ε hε
    exact ⟨N,fun n hn m hm => (h n hn m hm).1⟩
  obtain ⟨D,hd⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨D,hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε he
  have part : 0 < ε/3 := by positivity
  obtain ⟨N,bd⟩ := estimates _ part
  obtain ⟨n,hn,near⟩ := ((eventually_ge_atTop N).and (Metric.tendsto_nhds.mp hd _ part)).exists
  have slope := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp
    ((diff n).differentiableAt (op.mem_nhds hx)).hasFDerivAt) part
  filter_upwards [closedBall_mem_nhds x (half_pos pos),slope] with y hy inc
  have limy := lim.tendsto_at (sub (closedBall_subset_closedBall (by linarith : r/2 ≤ r) hy))
  have delta : dist (f y - F n y) (f x - F n x) ≤ ε/3 * dist y x := by
    apply le_of_tendsto ((limy.sub tendsto_const_nhds).dist ((lim.tendsto_at hx).sub tendsto_const_nhds))
    exact (eventually_ge_atTop N).mono (fun m hm => (bd m hm n hn).2 y hy)
  rw [dist_eq_norm,dist_eq_norm] at delta
  rw [dist_eq_norm] at near
  have rest := ContinuousLinearMap.le_of_opNorm_le _ near.le (y - x)
  change ‖f y - f x - D (y - x)‖ ≤ ε * ‖y - x‖
  change ‖F n y - F n x - (fderiv ℂ (F n) x) (y - x)‖ ≤ ε / 3 * ‖y - x‖ at inc
  rw [show f y - f x - D (y - x) =
    (f y - F n y - (f x - F n x)) +
    (F n y - F n x - (fderiv ℂ (F n) x) (y - x)) +
    (fderiv ℂ (F n) x - D) (y - x) by rw [ContinuousLinearMap.sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add delta inc) rest).trans (by linarith)))
end SmallHodge

-- ComplexCharts
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {X : Type} [TopologicalSpace X] {d : ℕ} {x : X} {f g : X → ℂ} {U V : Set X}

structure ComplexCharts (X : Type) [TopologicalSpace X] (d : ℕ) where
  patches : Set (OpenPartialHomeomorph X (Fin d → ℂ))
  cover : ∀ x, ∃ e ∈ patches, x ∈ e.source

def ComplexCharts.HolAt (A : ComplexCharts X d) (f : X → ℂ) (x : X) : Prop :=
  ∀ e ∈ A.patches, x ∈ e.source → DifferentiableAt ℂ (f ∘ e.symm) (e x)

def ComplexCharts.Hol (A : ComplexCharts X d) (U : Set X) (f : X → ℂ) : Prop :=
  ∀ x ∈ U, A.HolAt f x
variable {A : ComplexCharts X d}

theorem ComplexCharts.HolAt.const (A : ComplexCharts X d) (x : X) (c : ℂ) :
    A.HolAt (fun _ => c) x :=
  fun _ _ _ => differentiableAt_const _

theorem ComplexCharts.HolAt.add (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y + g y) x :=
  fun e he hx => (hf e he hx).add (hg e he hx)

theorem ComplexCharts.HolAt.mul (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y * g y) x :=
  fun e he hx => (hf e he hx).mul (hg e he hx)

theorem ComplexCharts.HolAt.congr (hf : A.HolAt f x) (h : f =ᶠ[𝓝 x] g) : A.HolAt g x := by
  intro e he hx
  have hlim : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [ContinuousAt,e.left_inv hx] using e.continuousAt_symm (e.map_source hx)
  exact (hf e he hx).congr_of_eventuallyEq (h.symm.comp_tendsto hlim)

theorem ComplexCharts.Hol.pull (h : A.Hol U f)
    {e : OpenPartialHomeomorph X (Fin d → ℂ)} (he : e ∈ A.patches) :
    DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  intro y hy
  have a := h _ hy.2 e he (e.map_target hy.1)
  rw [e.right_inv hy.1] at a
  exact a.differentiableWithinAt

theorem ComplexCharts.Hol.limit {F : ℕ → X → ℂ} (h : ∀ n, A.Hol U (F n)) (op : IsOpen U)
    (lim : TendstoUniformlyOn F f atTop U) : A.Hol U f := by
  intro x hx e he hs
  have ul : TendstoUniformlyOn (fun n => F n ∘ e.symm) (f ∘ e.symm)
      atTop (e.target ∩ e.symm ⁻¹' U) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε pos] with n hn
    exact fun y hy => hn _ hy.2
  exact uniform_analytic (e.isOpen_inter_preimage_symm op) (fun n => (h n).pull he) ul
    ⟨e.map_source hs,by rwa [mem_preimage,e.left_inv hs]⟩
end SmallHodge

-- AnalyticTables
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology

structure TableEntry (I X : Type) where
  row : I
  pt : X
variable {I X : Type} [TopologicalSpace X] {d : ℕ} {A : ComplexCharts X d}
instance (I X : Type) : TopologicalSpace (TableEntry I X) := ⊥
instance (I X : Type) : DiscreteTopology (TableEntry I X) := ⟨rfl⟩

abbrev Entries (I X : Type) := TableEntry I X →ᵇ ℂ

def table (p : Entries I X) (i : I) (x : X) := p ⟨i,x⟩

structure AnalyticTables (A : ComplexCharts X d) (I : Type) where
  U : I → Set X
  op : ∀ i, IsOpen (U i)
  law : Submodule ℂ (I → X → ℂ)
  closed : IsClosed (law : Set (I → X → ℂ))
  congr : ∀ {f g : I → X → ℂ}, f ∈ law → (∀ i, EqOn (f i) (g i) (U i)) → g ∈ law
variable (R : AnalyticTables A I)

def AnalyticTables.space : Submodule ℂ (Entries I X) where
  carrier := {p | table p ∈ R.law ∧ (∀ i, A.Hol (R.U i) (table p i)) ∧
    ∀ i x, x ∉ R.U i → table p i x = 0}
  zero_mem' := ⟨R.law.zero_mem,fun _ x _ => ComplexCharts.HolAt.const A x 0,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro p q ⟨lp,hp,zp⟩ ⟨lq,hq,zq⟩
    refine ⟨R.law.add_mem lp lq,fun i x h => (hp i x h).add (hq i x h),?_⟩
    intro i x hx
    change table p i x + table q i x = 0
    rw [zp i x hx,zq i x hx,add_zero]
  smul_mem' := by
    rintro c p ⟨l,h,z⟩
    refine ⟨R.law.smul_mem c l,fun i x hx =>
      (ComplexCharts.HolAt.const A x c).mul (h i x hx),?_⟩
    intro i x hx
    change c * table p i x = 0
    rw [z i x hx,mul_zero]

abbrev AnalyticTables.B := ↥R.space

theorem AnalyticTables.space_closed : IsClosed (R.space : Set (Entries I X)) := by
  refine isClosed_of_closure_subset (fun p hp => ?_)
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp hp
  have eq (i : I) : TendstoUniformlyOn (fun n => table (u n) i) (table p i) atTop univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp lim ε he] with n hn
    rw [dist_comm] at hn
    exact fun x _ => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := u n) ⟨i,x⟩) hn
  have pt (i : I) (x : X) := (eq i).tendsto_at (mem_univ x)
  have hlim : Tendsto (fun n => table (u n)) atTop (𝓝 (table p)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (pt i))
  refine ⟨R.closed.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1),
    fun i => ComplexCharts.Hol.limit (fun n => (hu n).2.1 i) (R.op i)
      ((eq i).mono (subset_univ _)),?_⟩
  intro i x hx
  exact tendsto_nhds_unique (pt i x) (tendsto_const_nhds.congr
    (fun n => ((hu n).2.2 i x hx).symm))

instance AnalyticTables.complete : CompleteSpace R.B := R.space_closed.completeSpace_coe
variable {R}

def AnalyticTables.atRow (b : R.B) := table b.val

theorem AnalyticTables.hol_of (b : R.B) (i) : A.Hol (R.U i) (AnalyticTables.atRow b i) :=
  b.property.2.1 i

theorem AnalyticTables.zero_of (b : R.B) (i x) (h : x ∉ R.U i) :
    AnalyticTables.atRow b i x = 0 := b.property.2.2 i x h

theorem AnalyticTables.norm_row (b : R.B) (i x) :
    ‖AnalyticTables.atRow b i x‖ ≤ ‖b‖ := norm_coe_le_norm b.val ⟨i,x⟩

theorem AnalyticTables.dist_rows {b c : R.B} {r : ℝ} (pos : 0 ≤ r)
    (h : ∀ i, ∀ x ∈ R.U i, dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r) :
    dist b c ≤ r := by
  apply (BoundedContinuousFunction.dist_le pos).mpr
  rintro ⟨i,x⟩
  change dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r
  by_cases hx : x ∈ R.U i
  · exact h i x hx
  rwa [AnalyticTables.zero_of b _ _ hx,AnalyticTables.zero_of c _ _ hx,dist_self]
end SmallHodge

-- TableMaps
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology
open AnalyticTables
variable {I J X : Type} [TopologicalSpace X] {d : ℕ}
    {A : ComplexCharts X d} {R : AnalyticTables A I} {S : AnalyticTables A J}

theorem AnalyticTables.pack {f : I → X → ℂ} (law : f ∈ R.law)
    (hol : ∀ i, A.Hol (R.U i) (f i)) {C : ℝ} (pos : 0 ≤ C)
    (bd : ∀ i, ∀ x ∈ R.U i, ‖f i x‖ ≤ C) :
    ∃ b : R.B, ∀ i, EqOn (atRow b i) (f i) (R.U i) := by
  classical
  let g : TableEntry I X → ℂ := fun a => if a.pt ∈ R.U a.row then f a.row a.pt else 0
  have bounded (a : TableEntry I X) : ‖g a‖ ≤ C := by
    unfold g
    split
    · exact bd _ _ ‹_›
    simpa using pos
  let p : Entries I X := ofNormedAddCommGroupDiscrete g C bounded
  have ok (i) : EqOn (table p i) (f i) (R.U i) := fun x hx => if_pos hx
  have hp : p ∈ R.space := by
    refine ⟨R.congr law (fun i => (ok i).symm),?_,fun i x hx => if_neg hx⟩
    intro i x hx
    exact (hol i x hx).congr ((ok i).symm.eventuallyEq_of_mem ((R.op i).mem_nhds hx))
  exact ⟨⟨p,hp⟩,ok⟩
end SmallHodge

-- BallTables
namespace SmallHodge
open Set Filter Metric AnalyticTables
open scoped Topology
variable {d : ℕ}

def modelCharts (d : ℕ) : ComplexCharts (Fin d → ℂ) d where
  patches := {OpenPartialHomeomorph.refl _}
  cover := fun _ => ⟨_,rfl,mem_univ _⟩

theorem model_hol {f : (Fin d → ℂ) → ℂ} {x} :
    (modelCharts d).HolAt f x ↔ DifferentiableAt ℂ f x := by
  constructor
  · exact fun h => h _ rfl (mem_univ _)
  intro h e he _
  change e = OpenPartialHomeomorph.refl _ at he
  subst e
  exact h

def ballTables (x : Fin d → ℂ) (r : ℝ) : AnalyticTables (modelCharts d) Unit where
  U := fun _ => ball x r
  op := fun _ => isOpen_ball
  law := ⊤
  closed := isClosed_univ
  congr := fun _ _ => Submodule.mem_top

def rowEval {I X : Type} [TopologicalSpace X] {A : ComplexCharts X d}
    (R : AnalyticTables A I) (i : I) (x : X) : R.B →L[ℂ] ℂ :=
  let L : R.B →ₗ[ℂ] ℂ := {
    toFun b := atRow b i x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  L.mkContinuous 1 (fun b => by rw [one_mul]; exact norm_row b i x)

theorem ball_family {x : Fin d → ℂ} {r : ℝ} {J : Set ℝ} (compact : IsCompact J)
    (F : ℝ → (Fin d → ℂ) → ℂ)
    (cont : ContinuousOn (Function.uncurry F) (J ×ˢ closedBall x r))
    (hol : ∀ t ∈ J, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    ∃ g : ℝ → (ballTables x r).B, ContinuousOn g J ∧
      ∀ t ∈ J, ∀ y ∈ ball x r, rowEval (ballTables x r) () y (g t) = F t y := by
  have K := compact.prod (isCompact_closedBall x r)
  obtain ⟨C,bd⟩ := K.exists_bound_of_continuousOn cont
  have pack_one (t : ℝ) (ht : t ∈ J) :
      ∃ b : (ballTables x r).B, ∀ y ∈ ball x r, atRow b () y = F t y := by
    obtain ⟨b,eq⟩ := pack (R := ballTables x r) (f := fun _ => F t)
      Submodule.mem_top (fun _ y hy => model_hol.mpr (hol t ht y hy))
      (C := max C 0) (le_max_right _ _)
      (fun _ y hy => (bd (t,y) ⟨ht,ball_subset_closedBall hy⟩).trans (le_max_left _ _))
    exact ⟨b,fun y hy => eq () hy⟩
  choose! g hg using pack_one
  refine ⟨g,?_,hg⟩
  have uc := K.uniformContinuousOn_of_continuous cont
  apply UniformContinuousOn.continuousOn
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,s⟩ := Metric.uniformContinuousOn_iff.mp uc _ (half_pos he)
  refine ⟨δ,hδ,fun u hu v hv near => lt_of_le_of_lt (dist_rows (half_pos he).le ?_) (half_lt_self he)⟩
  rintro ⟨⟩ y hy
  rw [hg u hu y hy,hg v hv y hy]
  have hy' : y ∈ closedBall x r := ball_subset_closedBall hy
  apply le_of_lt
  apply s (u,y) ⟨hu,hy'⟩ (v,y) ⟨hv,hy'⟩
  simpa [Prod.dist_eq] using near
end SmallHodge

-- AnalyticIntegral
namespace SmallHodge
open Set Filter Metric AnalyticTables MeasureTheory
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {a b r : ℝ}

theorem analytic_integral_ball (F : ℝ → (Fin d → ℂ) → ℂ) (pos : 0 < r)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ closedBall x r))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨g,cg,rep⟩ := ball_family isCompact_uIcc F cont hol
  have int : IntervalIntegrable g volume a b := cg.intervalIntegrable
  let G := ∫ t in a..b, g t
  have dg := model_hol.mp (hol_of G () x (mem_ball_self pos))
  apply dg.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x pos] with y hy
  change (∫ t in a..b, F t y) = rowEval (ballTables x r) () y (∫ t in a..b, g t)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ int]
  exact intervalIntegral.integral_congr fun t ht => (rep t ht y hy).symm

theorem analytic_interval (F : ℝ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ U))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ U, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  exact analytic_integral_ball F pos (cont.mono (Set.prod_mono Subset.rfl sub))
    (fun t ht y hy => hol t ht y (sub (ball_subset_closedBall hy)))
end SmallHodge

-- CauchyParameter
namespace SmallHodge
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {c : ℂ} {r : ℝ}

theorem analytic_circle (F : ℂ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (pos : 0 ≤ r)
    (cont : ∀ z ∈ sphere c r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere c r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y) :
    DifferentiableAt ℂ (fun y => ∮ z in C(c,r), F z y) x := by
  let G : ℝ → (Fin d → ℂ) → ℂ := fun t y => deriv (circleMap c r) t • F (circleMap c r t) y
  refine analytic_interval (a := 0) (b := 2*π) G op hx ?_ ?_
  · rintro ⟨t,y⟩ ⟨_,hy⟩
    have h : ContinuousAt (fun p : ℝ × (Fin d → ℂ) => deriv (circleMap c r) p.1) (t,y) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).mul continuousAt_const
    let k : ℝ × (Fin d → ℂ) → ℂ × (Fin d → ℂ) := fun p => (circleMap c r p.1,p.2)
    have hk : ContinuousAt k (t,y) :=
      ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hF : ContinuousAt (Function.uncurry F) (k (t,y)) :=
      cont _ (circleMap_mem_sphere c pos t) _ hy
    exact (h.smul (hF.comp (f := k) hk)).continuousWithinAt
  intro t _ y hy
  exact (differentiableAt_const (deriv (circleMap c r) t)).smul
    (hol _ (circleMap_mem_sphere c pos t) _ hy)

theorem analytic_dslope (F : ℂ → (Fin d → ℂ) → ℂ) (v : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (hx : x ∈ U) (pos : 0 < r)
    (into : ∀ y ∈ U, v y ∈ ball (0 : ℂ) r) (dv : ∀ y ∈ U, DifferentiableAt ℂ v y)
    (cont : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y)
    (base : ∀ y ∈ U, DifferentiableAt ℂ (F 0) y)
    (line : ∀ y ∈ U, DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r)) :
    DifferentiableAt ℂ (fun y => dslope (fun z => F z y) 0 (v y)) x := by
  let G : ℂ → (Fin d → ℂ) → ℂ := fun z y => (z - v y)⁻¹ • dslope (fun w => F w y) 0 z
  have eq (y) (hy : y ∈ U) :
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0,r), G z y) = dslope (fun z => F z y) 0 (v y) := by
    have h₀ := closedBall_mem_nhds (0 : ℂ) pos
    have hc := (continuousOn_dslope h₀).2 ⟨(line y hy).continuousOn,(line y hy).differentiableAt h₀⟩
    apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (countable_singleton 0) (into y hy) hc
    intro z hz
    apply (differentiableAt_dslope_of_ne (show z ≠ 0 from hz.2)).mpr
    exact (line y hy).differentiableAt (closedBall_mem_nhds_of_mem hz.1)
  have nz (z) (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 :=
    sphere_disjoint_ball.ne_of_mem hz (mem_ball_self pos)
  have nd (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : z - v y ≠ 0 :=
    sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz (into y hy))
  have cg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) :
      ContinuousAt (Function.uncurry G) (z,y) := by
    have p : ContinuousAt (fun a : ℂ × (Fin d → ℂ) => a.1 - v a.2) (z,y) :=
      continuousAt_fst.sub ((dv _ hy).continuousAt.comp continuousAt_snd)
    have d : ContinuousAt (fun a : ℂ × (Fin d → ℂ) =>
        a.1⁻¹ • (F a.1 a.2 - F 0 a.2)) (z,y) :=
      (continuousAt_fst.inv₀ (nz _ hz)).smul ((cont _ hz _ hy).sub
        ((base _ hy).continuousAt.comp continuousAt_snd))
    apply ((p.inv₀ (nd _ hz _ hy)).smul d).congr
    filter_upwards [continuousAt_fst.eventually_ne (nz _ hz)] with a ha
    simp only [Function.uncurry,G,dslope_of_ne _ ha,slope,sub_zero,vsub_eq_sub]
    rfl
  have hg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : DifferentiableAt ℂ (G z) y := by
    simp only [G,dslope_of_ne _ (nz _ hz),slope,sub_zero,vsub_eq_sub]
    exact ((differentiableAt_const z |>.sub (dv _ hy)).inv (nd _ hz _ hy)).smul
      (differentiableAt_const z⁻¹ |>.smul ((hol _ hz _ hy).sub (base _ hy)))
  have dg := analytic_circle G op hx pos.le cg hg
  exact ((differentiableAt_const ((2 * π * I : ℂ)⁻¹)).smul dg).congr_of_eventuallyEq
    (eventually_of_mem (op.mem_nhds hx) fun y hy => (eq y hy).symm)
end SmallHodge

-- DirectionalHol
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → ℂ}

theorem directional_hol (op : IsOpen U) (diff : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U := by
  intro x hx
  let k : ℂ × (Fin d → ℂ) → (Fin d → ℂ) := fun p => p.2 + p.1 • v
  let F (z : ℂ) (y) := f (y + z • v)
  have dk : Differentiable ℂ k := by
    unfold k
    fun_prop
  have nb : k ⁻¹' U ∈ 𝓝 ((0 : ℂ),x) :=
    dk.continuous.continuousAt.preimage_mem_nhds
      (op.mem_nhds (show k (0,x) ∈ U by simpa [k] using hx))
  obtain ⟨r,pos,into⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  have joint (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (Function.uncurry F) (z,y) := by
    have inn : (z,y) ∈ closedBall ((0 : ℂ),x) r :=
      mem_closedBall.mpr (max_le (mem_closedBall.mp hz) (mem_ball.mp hy).le)
    exact (diff.differentiableAt (op.mem_nhds (into inn))).comp (z,y) (dk _)
  have param (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (F z) y :=
    (joint z hz y hy).comp y ((differentiableAt_const z).prodMk differentiableAt_id)
  have line (y) (hy : y ∈ ball x r) :
      DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r) :=
    fun z hz => ((joint z hz y hy).comp z (f := fun w => (w,y))
      (differentiableAt_id.prodMk (differentiableAt_const y))).differentiableWithinAt
  have h := analytic_dslope F (fun _ => 0) isOpen_ball (mem_ball_self (x := x) pos) pos
    (fun _ _ => mem_ball_self pos) (fun _ _ => differentiableAt_const _)
    (fun z hz y hy => (joint z (sphere_subset_closedBall hz) y hy).continuousAt)
    (fun z hz => param z (sphere_subset_closedBall hz))
    (param 0 (mem_closedBall_self pos.le)) line
  apply DifferentiableAt.differentiableWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hx] with y hy
  rw [dslope_same]
  have dl : HasDerivAt (fun z : ℂ => y + z • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have der : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (diff.differentiableAt (op.mem_nhds hy)).hasFDerivAt
  exact (der.comp_hasDerivAt 0 dl).deriv.symm
end SmallHodge

-- HolomorphicSmooth
namespace SmallHodge
open Set
open scoped ContDiff Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)}

theorem scalar_smooth (op : IsOpen U) {f : (Fin d → ℂ) → ℂ}
    (diff : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa using diff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op,contDiffOn_clm_apply]
    exact ⟨diff,by simp,fun v => ih (directional_hol op diff v)⟩

theorem finite_hol_smooth {I : Type} [Fintype I] (op : IsOpen U)
    {f : (Fin d → ℂ) → (I → ℂ)} (diff : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U := by
  have h : ContDiffOn ℂ ∞ f U := by
    apply contDiffOn_pi.mpr
    intro i
    exact scalar_smooth op (differentiableOn_pi.mp diff i)
  exact h.restrict_scalars ℝ
end SmallHodge

-- AdaptedCoordinates
namespace SupportDimension
open Module LinearMap
variable {𝕜 E F W : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

def splitProjection (V : Submodule 𝕜 E) : E →L[𝕜] V :=
  V.subtype.leftInverse.toContinuousLinearMap

theorem splitProjection_fix (V : Submodule 𝕜 E) (x : V) : splitProjection V x.val = x :=
  LinearMap.leftInverse_apply_of_inj V.ker_subtype x

theorem splitProjection_zero (V : Submodule 𝕜 E) (x : E) (hx : x ∈ V)
    (hz : splitProjection V x = 0) : x = 0 := by
  let y : V := ⟨x,hx⟩
  have h : y = 0 := (splitProjection_fix V y).symm.trans hz
  exact congrArg Subtype.val h

theorem adapted_equiv (A : E →L[𝕜] F) :
    ∃ e : E ≃L[𝕜] (ker A.toLinearMap × LinearMap.range A.toLinearMap),
      (e : E →L[𝕜] _) = (splitProjection (ker A.toLinearMap)).prod
        ((splitProjection (LinearMap.range A.toLinearMap)).comp A) := by
  let K := ker A.toLinearMap
  let R := LinearMap.range A.toLinearMap
  let T := (splitProjection K).prod ((splitProjection R).comp A)
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (splitProjection K x,splitProjection R (A x)) = (0,0) at hx
    apply splitProjection_zero K x _ (congrArg Prod.fst hx)
    exact splitProjection_zero R (A x) ⟨x,rfl⟩ (congrArg Prod.snd hx)
  have eq : finrank 𝕜 E = finrank 𝕜 (K × R) := by
    rw [finrank_prod,add_comm]
    exact A.toLinearMap.finrank_range_add_finrank_ker.symm
  exact ⟨(LinearMap.linearEquivOfInjective T.toLinearMap inj eq).toContinuousLinearEquiv,rfl⟩
omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem kernel_of_maximal_rank (A : E →L[𝕜] F) (Q : F →L[𝕜] W)
    (rank : finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ finrank 𝕜 W)
    (onto : ∀ w : W, ∃ v, Q (A v) = w) (v : E) (hv : Q (A v) = 0) : A v = 0 := by
  let R := LinearMap.range A.toLinearMap
  let T := Q.toLinearMap.comp R.subtype
  have sur : Function.Surjective T := by
    intro w
    obtain ⟨x,hx⟩ := onto w
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  have eq : finrank 𝕜 R = finrank 𝕜 W :=
    le_antisymm rank (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur
  have hz : (⟨A v,v,rfl⟩ : R) = 0 := inj (hv.trans (map_zero T).symm)
  exact congrArg Subtype.val hz
end SupportDimension

-- InversePatch
namespace SupportDimension
open Set Filter
open scoped Topology
variable {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[𝕜] F}
    (smooth : ContDiffAt 𝕜 1 f x) (diff : HasFDerivAt f (e : E →L[𝕜] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt 𝕜 1 g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have st := smooth.hasStrictFDerivAt' diff one_ne_zero
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]
    exact diff
  · rw [pt]
    exact smooth
end SupportDimension

-- ImmersionInverse
namespace SupportDimension
open Set Filter
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem immersion_inverse {f : E → F} {u : E} (smooth : ContDiffAt ℂ 1 f u)
    (inj : Function.Injective (fderiv ℂ f u)) :
    ∃ g : F → E, DifferentiableAt ℂ g (f u) ∧ (∀ᶠ v in 𝓝 u, g (f v) = v) := by
  let A := fderiv ℂ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℂ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,_,reg,_,ret⟩ := inverse_patch (P.contDiff.contDiffAt.comp u smooth) der
  exact ⟨g ∘ P,(reg.differentiableAt one_ne_zero).comp (f u) P.differentiableAt,ret⟩
end SupportDimension

-- SmoothInverse
namespace SupportDimension
open Set Filter
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem smooth_local_inverse {f : E → E} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (der : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u) :
    ∃ g : E → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have atU := smooth.self_of_nhds
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have st := atU.hasStrictFDerivAt' der nz
  let h := st.toOpenPartialHomeomorph f
  have hit : f u ∈ h.target := st.image_mem_toOpenPartialHomeomorph_target
  have pt : h.symm (f u) = u := st.localInverse_apply_image
  have lim : Tendsto h.symm (𝓝 (f u)) (𝓝 u) := by
    simpa only [ContinuousAt,pt] using h.continuousAt_symm hit
  let G := range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have op : IsOpen G := ContinuousLinearEquiv.isOpen
  have inv : ∀ᶠ x in 𝓝 u, fderiv ℝ f x ∈ G :=
    (atU.continuousAt_fderiv nz).eventually (op.eventually_mem
      (show fderiv ℝ f u ∈ G from ⟨_,der.fderiv.symm⟩))
  refine ⟨h.symm,?_,st.eventually_left_inverse⟩
  filter_upwards [h.open_target.mem_nhds hit,lim.eventually smooth,lim.eventually inv]
    with y hy reg equiv
  obtain ⟨e,he⟩ := equiv
  apply h.contDiffAt_symm (f₀' := e) hy _ reg
  change HasFDerivAt f (e : E →L[ℝ] E) _
  rw [he]
  exact (reg.differentiableAt nz).hasFDerivAt

theorem smooth_left_inverse {f : E → F} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ g : F → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let A := fderiv ℝ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,reg,ret⟩ := smooth_local_inverse
    (smooth.mono (fun x hx => P.contDiff.contDiffAt.comp x hx)) der
  refine ⟨g ∘ P,?_,ret⟩
  exact (P.continuous.continuousAt.eventually reg).mono
    (fun y hy => hy.comp y P.contDiff.contDiffAt)
end SupportDimension

-- HolomorphicC1
namespace SupportDimension
open OMA.S_wp_hodge_conjecture
open scoped Topology NNReal

lemma complex_derivative_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ g) (Metric.closedBall u₀ r) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
      have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
        hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
          (fun z hz => hr₀sub (hmaps z hz))
      have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
        refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hγ_on.continuousOn
      have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
        have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
          have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
            (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
              (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
          have h0eq : u + (0 : ℂ) • v₁ = u := by simp
          rwa [h0eq]
        have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
        exact hgu.comp_hasDerivAt 0 hline
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
        (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
      rw [hderiv_γ.deriv] at hca
      have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]
        simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
      rw [hle] at hca
      nlinarith
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    ⟨8 * M / r₀ ^ 2,by positivity⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hfd_lip u hu v hv

theorem complex_c1 {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u : HChartSpace d} (hu : u ∈ U) : ContDiffAt ℂ 1 g u := by
  obtain ⟨r,hr,sub,K,lip⟩ := complex_derivative_lipschitz hU hg hu
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ g,_,Metric.closedBall_mem_nhds u hr,
    lip.continuousOn,?_⟩
  exact fun v hv => (hg.differentiableAt (hU.mem_nhds (sub hv))).hasFDerivAt
end SupportDimension

-- MaximumSlice
namespace SupportDimension
open Set Filter Module Metric
open scoped Topology
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def derivativeRank (f : E → F) (x : E) : ℕ :=
  finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)

theorem maximum_rank {U : Set E} (ne : U.Nonempty) (f : E → F) :
    ∃ x ∈ U, ∀ y ∈ U, derivativeRank f y ≤ derivativeRank f x := by
  have fin : (derivativeRank f '' U).Finite := by
    apply (finite_le_nat (finrank ℝ E)).subset
    rintro _ ⟨x,_,rfl⟩
    exact (fderiv ℝ f x).toLinearMap.finrank_range_le
  obtain ⟨_,⟨x,hx,rfl⟩,max⟩ := Set.exists_max_image _ id fin (ne.image _)
  exact ⟨x,hx,fun y hy => max _ (mem_image_of_mem _ hy)⟩

theorem derivative_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (df : DifferentiableAt ℝ f (g z)) (dg : DifferentiableAt ℝ g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (rank : derivativeRank f (g z) ≤ finrank ℝ W) :
    HasFDerivAt (fun u => f (g (u,z.2))) (0 : K →L[ℝ] F) z.1 := by
  let A := fderiv ℝ f (g z)
  let B := fderiv ℝ g z
  have chain : HasFDerivAt (fun v => f (g v)) (A.comp B) z :=
    df.hasFDerivAt.comp z dg.hasFDerivAt
  have snd : HasFDerivAt (fun t => Q (f (g t))) (ContinuousLinearMap.snd ℝ K W) z :=
    hasFDerivAt_snd.congr_of_eventuallyEq proj
  have eq := (Q.hasFDerivAt.comp z chain).unique snd
  have eval (v : K × W) : Q (A (B v)) = v.2 := DFunLike.congr_fun eq v
  have onto (w : W) : ∃ x, Q (A x) = w := ⟨B (0,w),eval (0,w)⟩
  have zero : (A.comp B).comp (ContinuousLinearMap.inl ℝ K W) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact kernel_of_maximal_rank A Q rank onto (B (v,0)) (eval (v,0))
  rw [← zero]
  exact chain.comp (f := fun u : K => (u,z.2)) z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)

theorem maximum_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (good : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    ∀ᶠ u in 𝓝 z.1, f (g (u,z.2)) = f (g z) := by
  let G (u : K) := f (g (u,z.2))
  have tend : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuousAt_id.prodMk_nhds continuousAt_const)
  have zero : ∀ᶠ u in 𝓝 z.1, HasFDerivAt G (0 : K →L[ℝ] F) u := by
    filter_upwards [tend.eventually (dg.eventually (by simp)),tend.eventually good,
      tend.eventually proj.eventually_nhds] with u d h p
    exact derivative_slice Q h.1 (d.differentiableAt one_ne_zero) p h.2
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp zero
  filter_upwards [ball_mem_nhds z.1 hr] with u hu
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z.1 r).isPreconnected
    (show DifferentiableOn ℝ G (ball z.1 r) from fun x hx =>
      (b hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (b hx).fderiv) hu (mem_ball_self hr)
end SupportDimension

-- SlicingDimension
namespace SupportDimension
open Set Filter Module
open scoped Topology ENNReal
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma dim_projection_lower {S : Set E} {x : K} (p : E →L[ℝ] K)
    (near : ∀ᶠ y in 𝓝 x, y ∈ p '' S) :
    (finrank ℝ K : ℝ≥0∞) ≤ dimH S := by
  have eq := Real.dimH_of_mem_nhds (show p '' S ∈ 𝓝 x from near)
  exact eq.symm.le.trans (p.lipschitz.dimH_image_le S)

theorem local_slicing {U : Set E} {f : E → F} {g : K × W → E} {z : K × W}
    (P : E →L[ℝ] K) (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (ret : ∀ᶠ t in 𝓝 z, (P (g t),Q (f (g t))) = t)
    (good : ∀ᶠ t in 𝓝 z, g t ∈ U ∧ DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    (finrank ℝ W : ℝ≥0∞) ≤ dimH (f '' U) ∧
    (finrank ℝ K : ℝ≥0∞) ≤ dimH {x ∈ U | f x = f (g z)} := by
  have h₂ : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2 :=
    ret.mono (fun _ ht => congrArg Prod.snd ht)
  have slice := maximum_slice Q dg h₂ (good.mono (fun _ ht => ht.2))
  have left : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have right : Tendsto (fun w => (z.1,w)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  constructor
  · apply dim_projection_lower (x := z.2) Q
    filter_upwards [right.eventually good,right.eventually h₂] with w hw eq
    exact ⟨f (g (z.1,w)),⟨g (z.1,w),hw.1,rfl⟩,eq⟩
  · apply dim_projection_lower (x := z.1) P
    filter_upwards [left.eventually good,left.eventually ret,slice] with u hu eq same
    exact ⟨g (u,z.2),⟨hu.1,same⟩,congrArg Prod.fst eq⟩

theorem slicing_dimension {U : Set E} {f : E → F} (op : IsOpen U) (ne : U.Nonempty)
    (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ x ∈ U, (finrank ℝ E : ℝ≥0∞) ≤ dimH (f '' U) + dimH {u ∈ U | f u = f x} := by
  obtain ⟨x,hx,max⟩ := maximum_rank ne f
  let A := fderiv ℝ f x
  let K := LinearMap.ker A.toLinearMap
  let W := LinearMap.range A.toLinearMap
  let P := splitProjection K
  let Q := splitProjection W
  let T (u : E) := (P u,Q (f u))
  have sm := smooth x hx
  have st : ContDiffAt ℝ 1 T x :=
    P.contDiff.contDiffAt.prodMk (Q.contDiff.contDiffAt.comp x sm)
  obtain ⟨e,eq⟩ := adapted_equiv A
  have der : HasFDerivAt T (e : E →L[ℝ] _) x := by
    rw [eq]
    exact P.hasFDerivAt.prodMk (Q.hasFDerivAt.comp x
      (sm.differentiableAt one_ne_zero).hasFDerivAt)
  obtain ⟨g,pt,dg,ret,_⟩ := inverse_patch st der
  have near : ∀ᶠ t in 𝓝 (T x), g t ∈ U :=
    dg.continuousAt.preimage_mem_nhds (op.mem_nhds (by rw [pt]; exact hx))
  have bounds := local_slicing (f := f) (U := U) P Q dg ret
    (near.mono fun _ hu => ⟨hu,(smooth _ hu).differentiableAt one_ne_zero,max _ hu⟩)
  rw [pt] at bounds
  refine ⟨x,hx,?_⟩
  have rank : finrank ℝ W + finrank ℝ K = finrank ℝ E :=
    A.toLinearMap.finrank_range_add_finrank_ker
  rw [← rank,Nat.cast_add]
  exact add_le_add bounds.1 bounds.2

theorem fibre_bound {U : Set E} {S : Set F} {f : E → F} (op : IsOpen U)
    (ne : U.Nonempty) (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (into : MapsTo f U S) {b : ℝ≥0∞}
    (fibres : ∀ y ∈ S, dimH {x ∈ U | f x = y} ≤ b) :
    (finrank ℝ E : ℝ≥0∞) ≤ dimH S + b := by
  obtain ⟨x,hx,le⟩ := slicing_dimension op ne smooth
  exact le.trans (add_le_add (dimH_mono into.image_subset) (fibres _ (into hx)))
end SupportDimension

-- MetricLower
namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal

lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

theorem chart_dim_le {U : Set E} {s : Set F} (f : E → F) (h : F → E)
    (image : f '' U = s) (continuous : ContinuousOn h s)
    (ret : ∀ x ∈ U, h (f x) = x)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (inj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    dimH U ≤ dimH s := by
  have inv (z) (hz : z ∈ s) : f (h z) = z := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [ret x hx]
  have inc : U ⊆ h '' s := fun x hx => ⟨f x, by rw [← image]; exact mem_image_of_mem _ hx,ret x hx⟩
  refine (dimH_mono inc).trans (pointwise_dim h ?_)
  intro z hz
  have hu : h z ∈ U := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [ret x hx]
  obtain ⟨K,_,hk⟩ :=
    (fderiv ℝ f (h z)).toLinearMap.injective_iff_antilipschitz.mp (inj _ hu)
  have ind : Topology.IsInducing (fderiv ℝ f (h z)) :=
    hk.isInducing (fderiv ℝ f (h z)).continuous
  obtain ⟨C,b⟩ := ((diff _ hu).hasFDerivAt.isTheta_sub ind).isBigO_symm.bound
  refine ⟨C,?_⟩
  filter_upwards [(continuous z hz).eventually b,self_mem_nhdsWithin] with y hy ys
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [inv _ ys,inv _ hz] using hy
end SupportDimension

-- NoAlgInputs
namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]

lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))

lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)

lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩

lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension

-- RowCertificate
namespace SupportDimension
open OMA.S_wp_hodge_conjecture SupportProjective
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}

theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension

-- ColumnCertificate
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective
variable {n k : ℕ}

lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension

-- ProjectiveCoordinates
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective
variable {n k : ℕ}

theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension

-- PolynomialDerivative
namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension

-- ReplaceDerivative
namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension

-- RegularRelation
section
open MvPolynomial

namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h

lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩

lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end

-- LocalChart
section
open Set MvPolynomial Filter
open scoped Topology NNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩

lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end

-- AffineEstimate
section
open Set MvPolynomial Filter
open scoped Topology ENNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))

lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn

lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end

-- ProjectiveEstimate
section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture SupportProjective

namespace SupportDimension

lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩

lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end

-- AnalyticPatch
namespace SupportDimension
open Set Filter MvPolynomial
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma line_identity {U : Set E} {f : E → ℂ} {x : E}
    (op : IsOpen U) (cv : Convex ℝ U) (hd : DifferentiableOn ℂ f U)
    (hx : x ∈ U) (hz : f =ᶠ[𝓝 x] 0) :
    EqOn f 0 U := by
  intro y hy
  let path (t : ℂ) := (1-t) • x + t • y
  have der : Differentiable ℂ path :=
    ((differentiable_const _).sub differentiable_id).smul_const x |>.add
      (differentiable_id.smul_const y)
  have op' : IsOpen (path ⁻¹' U) := op.preimage der.continuous
  have ds : DifferentiableOn ℂ (f ∘ path) (path ⁻¹' U) :=
    hd.comp der.differentiableOn (fun _ h => h)
  have sub : segment ℝ (0 : ℂ) 1 ⊆ path ⁻¹' U := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have e : (1 : ℂ) - b • (1 : ℂ) = a • (1 : ℂ) := by
      rw [sub_eq_iff_eq_add,← add_smul,hab,one_smul]
    simp only [Set.mem_preimage,path,smul_zero,zero_add,e,smul_assoc,one_smul]
    exact cv hx hy ha hb hab
  have ha := (ds.analyticOnNhd op').mono sub
  have start : Tendsto path (𝓝 0) (𝓝 x) := by
    simpa [path] using (der.continuous.tendsto (0 : ℂ))
  have hz' : (f ∘ path) =ᶠ[𝓝 (0 : ℂ)] 0 := hz.comp_tendsto start
  have eq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_segment (0 : ℂ) 1).isPreconnected (left_mem_segment ℝ _ _) hz'
  simpa [path] using eq (right_mem_segment ℝ (0 : ℂ) 1)

lemma differentiable_eval {I : Type} [Fintype I] {U : Set E} {g : E → I → ℂ}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial I ℂ) :
    DifferentiableOn ℂ (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiableOn_const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)
end SupportDimension

-- LocalPropagation
namespace SupportDimension
open Set
variable {E : Type} [TopologicalSpace E]

theorem propagate (S : Set E) (conn : IsPreconnected S) (P : E → Prop)
    (seed : ∃ U, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∀ x ∈ S ∩ U, P x)
    (step : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ U, IsOpen U → (S ∩ (V ∩ U)).Nonempty →
        (∀ z ∈ S ∩ U, P z) → ∀ z ∈ S ∩ V, P z) :
    ∀ x ∈ S, P x := by
  let A := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, P z}
  let B := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, z ∉ A}
  have oa : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have ob : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have cover : S ⊆ A ∪ B := by
    intro x hx
    by_cases a : x ∈ A
    · exact .inl a
    obtain ⟨V,ov,vx,reach⟩ := step x hx
    refine .inr ⟨V,ov,vx,?_⟩
    rintro z ⟨sz,vz⟩ ⟨U,ou,uz,p⟩
    exact a ⟨V,ov,vx,reach U ou ⟨z,sz,vz,uz⟩ p⟩
  obtain ⟨U,ou,⟨y,sy,uy⟩,hy⟩ := seed
  have sa : (S ∩ A).Nonempty := ⟨y,sy,U,ou,uy,hy⟩
  intro x hx
  rcases cover hx with ⟨V,_,vx,p⟩|b
  · exact p x ⟨hx,vx⟩
  obtain ⟨z,sz,az,V,_,vz,p⟩ := conn A B oa ob cover sa ⟨x,hx,b⟩
  exact (p z ⟨sz,vz⟩ az).elim
end SupportDimension

-- RelativeImage
namespace SupportDimension
open Set
variable {E H : Type} [TopologicalSpace E] [TopologicalSpace H]

lemma relative_open_image {S V : Set H} {U B : Set E}
    {f : E → H} {h : H → E} (op : IsOpen V) (ran : f '' U = S ∩ V)
    (cont : ContinuousOn h (S ∩ V)) (ret : ∀ u ∈ U, h (f u) = u)
    (ob : IsOpen B) (sub : B ⊆ U) :
    ∃ W, IsOpen W ∧ f '' B = S ∩ W := by
  obtain ⟨T,ot,eq⟩ := continuousOn_iff'.mp cont B ob
  refine ⟨V ∩ T,op.inter ot,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have mem : f u ∈ S ∩ V := ran ▸ Set.mem_image_of_mem f (sub hu)
    have pre : f u ∈ h ⁻¹' B := by rw [Set.mem_preimage,ret u (sub hu)]; exact hu
    have hT : f u ∈ T ∩ (S ∩ V) := eq ▸ (show f u ∈ h ⁻¹' B ∩ (S ∩ V) from ⟨pre,mem⟩)
    exact ⟨mem.1,mem.2,hT.1⟩
  · rintro ⟨sx,vx,tx⟩
    have mem : x ∈ S ∩ V := ⟨sx,vx⟩
    have pre : x ∈ h ⁻¹' B ∩ (S ∩ V) := by rw [eq]; exact ⟨tx,mem⟩
    obtain ⟨u,hu,rfl⟩ := (show x ∈ f '' U from ran.symm ▸ mem)
    refine ⟨u,?_,rfl⟩
    rw [← ret u hu]
    exact pre.1
end SupportDimension

-- ReciprocalColumn
namespace SupportDimension
open MvPolynomial
variable {K J : Type} [Field K]

def radial : MvPolynomial J K →+* Polynomial (MvPolynomial J K) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) * Polynomial.X)

lemma radial_zero (p : MvPolynomial J K) :
    (radial p).coeff 0 = C (eval (0 : J → K) p) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,eval_X]
    simp [radial]

lemma radial_eval (p : MvPolynomial J K) (t : J → K) (x : K) :
    Polynomial.eval₂ (eval t) x (radial p) = eval (fun j => t j * x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    simp [radial,Polynomial.eval₂_mul]

def reciprocal (p : MvPolynomial J K) : Polynomial (MvPolynomial J K) :=
  Polynomial.X * (radial p).reverse

theorem reciprocal_monic (p : MvPolynomial J K) (h : eval (0 : J → K) p = 1) :
    (reciprocal p).Monic := by
  have hc : (radial p).coeff 0 = 1 := by rw [radial_zero,h,map_one]
  apply Polynomial.monic_X.mul
  rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff_eq_coeff_zero (by rw [hc]; exact one_ne_zero),hc]

theorem reciprocal_root (p : MvPolynomial J K) (t : J → K) (y : K)
    (root : y ≠ 0 → eval (fun j => t j / y) p = 0) :
    Polynomial.eval₂ (eval t) y (reciprocal p) = 0 := by
  rw [reciprocal,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  by_cases hy : y = 0
  · rw [hy,zero_mul]
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have he := (Polynomial.eval₂_reverse_eq_zero_iff (eval t) y⁻¹ (radial p)).mpr
    (by rw [radial_eval]; simpa only [div_eq_mul_inv] using root hy)
  rw [invOf_eq_inv,inv_inv] at he
  rw [he,mul_zero]
end SupportDimension

-- RegularFunctional
namespace SupportDimension
variable {R K U : Type} [CommRing R] [CommRing K]

def RegularOn (e : U → R →+* K) (A : Set U) (p : R) : Prop :=
  ∀ q, (∀ z ∈ A, e z p ≠ 0 → e z q = 0) → ∀ z ∈ A, e z q = 0
end SupportDimension

-- EliminateDivisor
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

def rowValues (g : J → MvPolynomial I K) (x : I → K) (j : J) := eval x (g j)

lemma eval_row_poly (g : J → MvPolynomial I K) (x : I → K)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) :
    eval x (Polynomial.eval₂ (bind₁ g).toRingHom p q) =
      Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q := by
  rw [Polynomial.hom_eval₂]
  have eq : (eval x).comp (bind₁ g).toRingHom = eval (rowValues g x) := by
    apply RingHom.ext
    intro u
    exact eval₂Hom_bind₁ (RingHom.id K) x g u
  rw [eq]

theorem eliminate_divisor (S : Set (I → K)) (g : J → MvPolynomial I K)
    (p : MvPolynomial I K) (reg : RegularOn eval S p)
    (q : Polynomial (MvPolynomial J K)) (hq : q ≠ 0)
    (ann : ∀ x ∈ S, Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q = 0) :
    ∃ b : MvPolynomial J K, b ≠ 0 ∧ ∀ x ∈ S, eval x p = 0 → eval (rowValues g x) b = 0 := by
  obtain ⟨r,hr,nd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  simp only [map_zero,sub_zero] at hr nd
  have hnz : r.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr nd
  let a := Polynomial.eval₂ (bind₁ g).toRingHom p r
  have h : ∀ x ∈ S, eval x a = 0 := by
    apply reg
    intro x hx hp
    have hh := ann x hx
    rw [hr,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow] at hh
    unfold a
    rw [eval_row_poly]
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hp)
  refine ⟨r.coeff 0,hnz,?_⟩
  intro x hx hp
  have hh := h x hx
  unfold a at hh
  rwa [eval_row_poly,hp,Polynomial.eval₂_at_zero] at hh
end SupportDimension

-- TupleIntegral
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

theorem integral_coordinates (S : Set (I → K)) (g : J → MvPolynomial I K)
    (coord : ∀ i, ∃ f : Polynomial (MvPolynomial J K), f.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (z i) f = 0)
    (p : MvPolynomial I K) :
    ∃ q : Polynomial (MvPolynomial J K), q.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0 := by
  let φ : MvPolynomial J K →+* (S → K) :=
    RingHom.pi (fun z : S => eval (rowValues g z.val))
  let : Algebra (MvPolynomial J K) (S → K) := φ.toAlgebra
  let asFun : MvPolynomial I K →+* (S → K) := RingHom.pi (fun z : S => eval z.val)
  have ev (r : S → K) (f : Polynomial (MvPolynomial J K)) (z : S) :
      Polynomial.eval₂ φ r f z = Polynomial.eval₂ (eval (rowValues g z.val)) (r z) f := by
    let π := Pi.evalRingHom (fun _ : S => K) z
    change π (Polynomial.eval₂ φ r f) = _
    rw [Polynomial.hom_eval₂]
    have eq : π.comp φ = eval (rowValues g z.val) := RingHom.ext fun _ => rfl
    rw [eq]
    rfl
  have hi : ∀ a : MvPolynomial I K, IsIntegral (MvPolynomial J K) (asFun a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      have eq : asFun (C c) = algebraMap (MvPolynomial J K) (S → K) (C c) := by
        funext z
        change eval z.val (C c) = eval (rowValues g z.val) (C c)
        rw [eval_C,eval_C]
      rw [eq]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      apply hp.mul
      obtain ⟨f,hf,root⟩ := coord i
      refine ⟨f,hf,?_⟩
      change Polynomial.eval₂ φ (asFun (X i)) f = 0
      funext z
      rw [ev]
      change Polynomial.eval₂ _ (eval z.val (X i)) _ = 0
      rw [eval_X]
      exact root z.val z.property
  obtain ⟨f,hf,root⟩ := hi p
  refine ⟨f,hf,?_⟩
  intro z hz
  have h : Polynomial.eval₂ φ (asFun p) f ⟨z,hz⟩ = 0 := congrFun root ⟨z,hz⟩
  rw [ev] at h
  exact h
end SupportDimension

-- ProjectiveFacts
namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective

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

lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      SupportProjective.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
variable {I J F : Type} [Field F] [Algebra F ℂ]

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp
end SupportDimension.Facts

-- BilinearFibre
namespace SupportDimension
open MvPolynomial
variable {K I L M : Type} [Field K]

def fibreMatrix [DecidableEq M] {R : Type} [CommRing R] (e : L → I → M) (y : I → R)
    (a : (L × I × I) × M) : R :=
  (if a.2 = e a.1.1 a.1.2.1 then y a.1.2.2 else 0) -
  (if a.2 = e a.1.1 a.1.2.2 then y a.1.2.1 else 0)

def fibre (G : Set (M → K)) (e : L → I → M) (y : I → K) : Prop :=
  ∃ z ∈ G, ∀ l i j, y j * z (e l i) - y i * z (e l j) = 0

lemma fibre_smul {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (h : fibre G e y) (c : K) : fibre G e (c • y) := by
  obtain ⟨z,hz,eq⟩ := h
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_assoc,mul_assoc,← mul_sub,eq,mul_zero]

lemma fibre_of_product {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (z : M → K) (hz : z ∈ G) (x : L → K) (eq : ∀ l i, z (e l i) = x l * y i) :
    fibre G e y := by
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [eq,eq]
  ring

lemma factor_fibre {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (cover : ∀ z ∈ G, ∃ l i, z (e l i) ≠ 0)
    (hy : y ≠ 0) (h : fibre G e y) :
    ∃ z ∈ G, ∃ x : L → K, x ≠ 0 ∧ ∀ l i, z (e l i) = x l * y i := by
  obtain ⟨z,hz,eq⟩ := h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  let x := fun l => z (e l b) / y b
  have rep (l i) : z (e l i) = x l * y i := by
    unfold x
    rw [div_mul_eq_mul_div,eq_div_iff nz, mul_comm _ (y b),mul_comm _ (y i)]
    exact sub_eq_zero.mp (eq l i b)
  refine ⟨z,hz,x,?_,rep⟩
  intro hx
  obtain ⟨l,i,hi⟩ := cover z hz
  exact hi (by rw [rep,hx,Pi.zero_apply,zero_mul])

lemma fibre_dot [Fintype M] [DecidableEq M] (e : L → I → M) (y : I → K) (z : M → K) (l : L) (i j : I) :
    (∑ a : M, fibreMatrix e y ((l,i,j),a) * z a) =
      y j * z (e l i) - y i * z (e l j) := by
  simp only [fibreMatrix,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma fibre_pull_eval [DecidableEq M] (e : L → I → M) (p : MvPolynomial ((L × I × I) × M) K)
    (y : I → K) :
    eval y (aeval (fibreMatrix e (X : I → MvPolynomial I K)) p) =
      eval (fibreMatrix e y) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have eq : (fun a => aeval y (fibreMatrix e (X : I → MvPolynomial I K) a)) =
      fibreMatrix e y := by
    funext a
    simp only [fibreMatrix,map_sub]
    split_ifs <;> simp
  rw [eq,aeval_eq_eval]

def RowOpens [Fintype M] (J : Type) (G : Set (M → K)) : Prop :=
  ∀ R : J × M → K, (∀ z ∈ G, ∃ j, (∑ i, R (j,i) * z i) ≠ 0) →
    ∃ p : MvPolynomial (J × M) K, eval R p = 1 ∧
      ∀ T : J × M → K, eval T p ≠ 0 → ∀ z ∈ G, ∃ j, (∑ i, T (j,i) * z i) ≠ 0

theorem separate_fibre [Fintype M] [DecidableEq M] (G : Set (M → K)) (e : L → I → M)
    (cert : RowOpens (L × I × I) G) (y : I → K) (hy : ¬ fibre G e y) :
    ∃ p : MvPolynomial I K, eval y p = 1 ∧ ∀ w, fibre G e w → eval w p = 0 := by
  have good : ∀ z ∈ G, ∃ j, (∑ i, fibreMatrix e y (j,i) * z i) ≠ 0 := by
    intro z hz
    by_contra h
    apply hy
    refine ⟨z,hz,?_⟩
    intro l i j
    rw [← fibre_dot e y z]
    exact not_ne_iff.mp (fun h' => h ⟨(l,i,j),h'⟩)
  obtain ⟨p,hp,ok⟩ := cert _ good
  refine ⟨aeval (fibreMatrix e (X : I → MvPolynomial I K)) p,?_,?_⟩
  · rw [fibre_pull_eval,hp]
  rintro w ⟨z,hz,h⟩
  rw [fibre_pull_eval]
  by_contra ne
  obtain ⟨⟨l,i,j⟩,hn⟩ := ok _ ne z hz
  exact hn ((fibre_dot e w z l i j).trans (h l i j))
end SupportDimension

-- ProjectiveCuts
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}

def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}

def projectRows (G : Set (HSpace m)) (e : L → Fin (n+1) → Fin (m+1)) :
    Set (HSpace n) :=
  {x | ∃ y, y ≠ 0 ∧ projPt y = x ∧ fibre (coneOf G) e y}

lemma cone_row_opens {G : Set (HSpace m)} (alg : ProjAlg m G) (J : Type) :
    RowOpens J (coneOf G) := by
  obtain ⟨A,hom,eq⟩ := alg
  intro R hr
  obtain ⟨p,hp,hgood⟩ := cone_certificate A hom R
    (fun z hz hs => hr z ⟨hz,(eq _).mpr ⟨z,hz,rfl,hs⟩⟩)
  refine ⟨p,hp,?_⟩
  intro T hT z hz
  obtain ⟨w,hw,hwe,hA⟩ := (eq _).mp hz.2
  obtain ⟨i,hi⟩ := hgood T hT w hw hA
  exact ⟨i,fun h => hi (dot_eq_zero_of_projPt_eq hw hwe.symm (fun j => T (i,j)) h)⟩

lemma homogeneous_fibre_cut {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) (y : Fin (n+1) → ℂ)
    (hy : y ≠ 0) (miss : ¬ fibre (coneOf G) e y) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, (∃ d, p.IsHomogeneous d) ∧
      eval y p ≠ 0 ∧ ∀ w, fibre (coneOf G) e w → eval w p = 0 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  have hn : ¬ fibre (coneOf G) e ((y b)⁻¹ • y) := by
    intro h
    exact miss (by simpa only [smul_inv_smul₀ nz] using fibre_smul h (y b))
  obtain ⟨p,one,van⟩ := separate_fibre (coneOf G) e (cone_row_opens alg _) _ hn
  obtain ⟨d,q,hq,eq⟩ := homogeneous_chart p b id
  have formula (w : Fin (n+1) → ℂ) (h : w b ≠ 0) :
      eval w q = w b ^ d * eval ((w b)⁻¹ • w) p := by
    have ee : ((fun i => w i / w b) ∘ id) = (w b)⁻¹ • w := by
      funext i
      simp [div_eq_mul_inv,mul_comm]
    simpa only [aeval_eq_eval,ee] using eq w h
  refine ⟨X b * q, ⟨1+d,(isHomogeneous_X ℂ b).mul hq⟩,?_,?_⟩
  · rw [map_mul,eval_X,formula y nz,one,mul_one]
    exact mul_ne_zero nz (pow_ne_zero _ nz)
  intro w hw
  rw [map_mul,eval_X]
  by_cases h : w b = 0
  · rw [h,zero_mul]
  rw [formula w h,van _ (fibre_smul hw _),mul_zero,mul_zero]

theorem algebraic_projectRows {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) : ProjAlg n (projectRows G e) := by
  let A := {p : MvPolynomial (Fin (n+1)) ℂ | (∃ d, p.IsHomogeneous d) ∧
    ∀ w, fibre (coneOf G) e w → eval w p = 0}
  refine ⟨A,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,ept,hi⟩
    exact ⟨y,hy,ept,fun p hp => hp.2 y hi⟩
  rintro ⟨y,hy,ept,van⟩
  refine ⟨y,hy,ept,?_⟩
  by_contra miss
  obtain ⟨p,hp,ne,eq⟩ := homogeneous_fibre_cut alg e y hy miss
  exact ne (van p ⟨hp,eq⟩)

lemma intersection_alg {Y Z : Set (HSpace n)} (hY : ProjAlg n Y) (hZ : ProjAlg n Z) :
    ProjAlg n (Y ∩ Z) := by
  obtain ⟨A,hA,eA⟩ := hY
  obtain ⟨B,hB,eB⟩ := hZ
  refine ⟨A ∪ B,fun p h => h.elim (hA p) (hB p),?_⟩
  intro x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,hz,ez,hzA⟩ := (eA x).mp a
    obtain ⟨w,hw,ew,hwB⟩ := (eB x).mp b
    obtain ⟨c,_,eq⟩ := exists_smul_of_projPt_eq hz hw (ez.trans ew.symm)
    refine ⟨z,hz,ez,?_⟩
    intro p hp
    rcases hp with hp|hp
    · exact hzA p hp
    obtain ⟨d,hd⟩ := hB p hp
    rw [eq,eval_smul hd,hwB p hp,mul_zero]
  rintro ⟨z,hz,ez,van⟩
  exact ⟨(eA x).mpr ⟨z,hz,ez,fun p hp => van p (.inl hp)⟩,
    (eB x).mpr ⟨z,hz,ez,fun p hp => van p (.inr hp)⟩⟩
end SupportDimension

-- AvoidDirection
namespace SupportDimension
variable {K I : Type} [Field K] [Fintype I]

def rows {J : Type} (L : J → I → K) (x : I → K) (j : J) := ∑ i, L j i * x i

theorem avoid_direction {r : ℕ} (S : Set (I → K))
    (stable : ∀ x ∈ S, ∀ t : K, t ≠ 0 → t • x ∈ S)
    (L : Fin (r+1) → I → K) (avoid : ∀ x ∈ S, ∃ j, rows L x j ≠ 0)
    (a : Fin (r+1) → K) (ha : a 0 ≠ 0) (miss : ∀ x ∈ S, rows L x ≠ a) :
    ∃ M : Fin r → I → K, ∀ x ∈ S, ∃ j, rows M x j ≠ 0 := by
  let M : Fin r → I → K := fun j i => L j.succ i - (a j.succ / a 0) * L 0 i
  refine ⟨M,?_⟩
  intro x hx
  by_contra bad
  let c := rows L x 0 / a 0
  have eq (j : Fin (r+1)) : rows L x j = c * a j := by
    cases j using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ ha).symm
    | succ i =>
      have h : rows M x i = 0 := not_ne_iff.mp (fun ne => bad ⟨i,ne⟩)
      have em : rows L x i.succ - (a i.succ / a 0) * rows L x 0 = 0 := by
        simpa only [rows,M,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using h
      rw [sub_eq_zero.mp em]
      unfold c
      ring
  have hc : c ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := avoid x hx
    exact hj (by rw [eq,zero,zero_mul])
  apply miss (c⁻¹ • x) (stable x hx _ (inv_ne_zero hc))
  funext j
  have e : rows L (c⁻¹ • x) j = c⁻¹ * rows L x j := by
    unfold rows
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [e,eq,inv_mul_cancel_left₀ hc]
end SupportDimension

-- CutSupport
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective
open SupportDimension.Facts
variable {m r : ℕ} {S D : Set (HSpace m)}

lemma direction_ne (R : MvPolynomial (Fin (r+1)) ℂ) (h : R ≠ 0) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ eval a R ≠ 0 := by
  by_contra bad
  have ne : X 0 * R ≠ 0 := mul_ne_zero (X_ne_zero _) h
  apply ne
  apply MvPolynomial.funext
  intro a
  rw [map_mul,eval_X,map_zero]
  by_cases az : a 0 = 0
  · rw [az,zero_mul]
  have v : eval a R = 0 := not_ne_iff.mp (fun hv => bad ⟨a,az,hv⟩)
  rw [v,mul_zero]

def linearRow {I : Type} [Fintype I] (r : I → ℂ) : MvPolynomial I ℂ :=
  ∑ i, C (r i) * X i

lemma eval_linearRow {I : Type} [Fintype I] (r z : I → ℂ) :
    eval z (linearRow r) = ∑ i, r i * z i := by
  simp only [linearRow,map_sum,map_mul,eval_X,eval_C]

def cutSet (S : Set (HSpace m)) (p : MvPolynomial (Fin (m+1)) ℂ) : Set (HSpace m) :=
  {x ∈ S | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma cutSet_alg (alg : ProjAlg m S) {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) : ProjAlg m (cutSet S p) := by
  apply intersection_alg alg
  refine ⟨{p},?_,?_⟩
  · intro q hq
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact ⟨_,hp⟩
  intro x
  simp
  exact Iff.rfl

lemma cutSet_zero {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∀ z ∈ coneOf (cutSet S p), eval z p = 0 := by
  rintro z ⟨hz,_,w,hw,hpt,zero⟩
  obtain ⟨c,_,rep⟩ := exists_smul_of_projPt_eq hz hw hpt.symm
  rw [rep,eval_smul hp,zero,mul_zero]
end SupportDimension

-- SmoothDrop
namespace SupportDimension
open Set Filter MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective
open SupportDimension.Facts
open scoped Topology
variable {m d k : ℕ} {S D : Set (HSpace m)}

def everyLift (q : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z q = 0

lemma lift_continuous {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)} (h : HolLiftInto S U g) :
    ContinuousOn (fun u => projPt (g u)) U := by
  have c := h.2.1.continuousOn
  rw [continuousOn_pi]
  intro ij
  have ci (i : Fin (m+1)) : ContinuousOn (fun u => g u i) U :=
    (continuous_apply i).comp_continuousOn c
  refine ((ci ij.1).mul (ci ij.2).star).div ?_ (fun u hu => normSum_ne_zero' (h.2.2 u hu).1)
  exact continuousOn_finsetSum _ (fun i _ => (ci i).mul (ci i).star)

lemma lift_propagate (sm : SmoothProj m d S) (q : MvPolynomial (Fin (m+1)) ℂ)
    (seed : ∃ W, IsOpen W ∧ (S ∩ W).Nonempty ∧ ∀ x ∈ S ∩ W, everyLift q x) :
    ∀ z ∈ coneOf S, eval z q = 0 := by
  have step (x) (sx : x ∈ S) :
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ W, IsOpen W → (S ∩ (V ∩ W)).Nonempty →
        (∀ z ∈ S ∩ W, everyLift q z) → ∀ z ∈ S ∩ V, everyLift q z := by
    obtain ⟨U,V,g,h,hg,ov,vx,ran,hc,ret,_⟩ := sm.2.2 x sx
    obtain ⟨u,hu,eu⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [ran]; exact ⟨sx,vx⟩)
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hg.1 u hu
    let B := Metric.ball u r
    have op : IsOpen B := Metric.isOpen_ball
    obtain ⟨V',op',img⟩ := relative_open_image ov ran hc ret op sub
    have hx : x ∈ S ∩ V' := by rw [← img]; exact ⟨u,Metric.mem_ball_self hr,eu⟩
    refine ⟨V',op',hx.2,?_⟩
    rintro W ow ⟨y,sy,vy,wy⟩ van t ht z hz ez
    obtain ⟨v,hv,ev⟩ := (show y ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ⟨sy,vy⟩)
    obtain ⟨w,hw,ew⟩ := (show t ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ht)
    obtain ⟨a,ha,rep⟩ := exists_smul_of_projPt_eq hz (hg.2.2 w (sub hw)).1 (ez.trans ew.symm)
    let f (t : HChartSpace d) := eval (a • g t) q
    have df : DifferentiableOn ℂ f B :=
      differentiable_eval ((differentiableOn_const a).smul (hg.2.1.mono sub)) q
    have nh : B ∩ (fun t => projPt (g t)) ⁻¹' W ∈ 𝓝 v :=
      ((lift_continuous hg |>.mono sub).isOpen_inter_preimage op ow).mem_nhds
        ⟨hv,(congrArg (fun t => t ∈ W) ev).mpr wy⟩
    have locally : f =ᶠ[𝓝 v] 0 := by
      filter_upwards [nh] with t ht
      obtain ⟨nt,st⟩ := hg.2.2 t (sub ht.1)
      exact van _ ⟨st,ht.2⟩ (a • g t) (smul_ne_zero ha nt) (projPt_smul _ ha)
    rw [rep]
    exact line_identity op (convex_ball _ _) df hv locally hw
  intro z hz
  exact propagate S sm.2.1.isPreconnected (everyLift q) seed step _ hz.2 z hz.1 rfl
end SupportDimension

-- DivisorPieces
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective
variable {m d k : ℕ} {S D C : Set (HSpace m)}

lemma small_mono_index (h : SmallSupport m d C) (le : d ≤ k) : SmallSupport m k C := by
  obtain ⟨alg,A,avoid⟩ := h
  have pos (j : Fin (k+1)) : j.val % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos _)
  let B (j : Fin (k+1)) := A ⟨j.val % (d+1),pos j⟩
  refine ⟨alg,B,?_⟩
  intro z hz mem
  obtain ⟨i,hi⟩ := avoid z hz mem
  let j := Fin.castLE (Nat.succ_le_succ le) i
  have eq : B j = A i := by
    apply congrArg A
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨j,by rw [eq]; exact hi⟩

lemma small_union (hc : SmallSupport m k C) (hd : SmallSupport m k D) :
    SmallSupport m k (C ∪ D) := by
  obtain ⟨p,L,hL,cp⟩ := row_certificate hc
  obtain ⟨q,M,hM,dq⟩ := row_certificate hd
  have hp : p ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hL; exact hL)
  have hq : q ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hM; exact hM)
  have ex : ∃ R, eval R (p*q) ≠ 0 := by
    by_contra hn
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro R
    rw [map_zero]
    exact not_ne_iff.mp (fun h => hn ⟨R,h⟩)
  obtain ⟨R,hr⟩ := ex
  rw [map_mul] at hr
  refine ⟨projAlg_union hc.1 hd.1,fun j i => R (j,i),?_⟩
  rintro z hz (c | d)
  · exact cp R (left_ne_zero_of_mul hr) z hz c
  · exact dq R (right_ne_zero_of_mul hr) z hz d
end SupportDimension

-- MetricDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportProjective
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}

lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)

theorem smooth_dim_lower (sm : SmoothProj m d C) : ((2*d : ℕ) : ℝ≥0∞) ≤ dimH C := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hg,_,vx,img,hc,ret,inj⟩ := sm.2.2 _ hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [img]; exact ⟨hx,vx⟩)
  have diff (v) (hv : v ∈ U) : DifferentiableAt ℝ (fun t => projPt (g t)) v :=
    ((proj_smooth (hg.2.2 v hv).1).differentiableAt one_ne_zero).comp v
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hv)).restrictScalars ℝ)
  have lower := (chart_dim_le _ h img hc ret diff inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (hg.1.mem_nhds hu),finrank_real_of_complex,
    Module.finrank_pi,Fintype.card_fin] at lower
  exact lower

end SupportDimension

-- RootAdjoin
namespace SupportDimension
open MvPolynomial
variable {I J K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem specialize_monic (S : Set (I → K)) (g : J → MvPolynomial I K)
    (π : MvPolynomial I K →ₐ[K] A)
    (van : ∀ p, (∀ z ∈ S, eval z p = 0) → π p = 0)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) (hq : q.Monic)
    (root : ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0) :
    let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
    ∃ b : Polynomial B, b.Monic ∧ Polynomial.eval₂ (algebraMap B A) (π p) b = 0 := by
  let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
  let t : J → B := fun j => ⟨π (g j),Algebra.subset_adjoin ⟨j,rfl⟩⟩
  let ρ := aeval (R := K) t
  have eq : B.val.comp ρ = π.comp (bind₁ g) := by
    ext j
    simp [ρ,t]
  have e : (algebraMap B A).comp ρ.toRingHom = π.toRingHom.comp (bind₁ g).toRingHom :=
    congrArg AlgHom.toRingHom eq
  refine ⟨q.map ρ.toRingHom, hq.map _, ?_⟩
  change Polynomial.eval₂ (algebraMap B A) (π p) (q.map ρ.toRingHom) = 0
  rw [Polynomial.eval₂_map,e]
  have h := van (Polynomial.eval₂ (bind₁ g).toRingHom p q)
    (fun z hz => (eval_row_poly g z p q).trans (root z hz))
  change π.toRingHom (Polynomial.eval₂ (bind₁ g).toRingHom p q) = 0 at h
  rw [Polynomial.hom_eval₂] at h
  exact h
end SupportDimension

-- MetricAvoidance
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportProjective
open scoped Topology ENNReal

lemma diff_dim_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  apply pointwise_dim
  intro x hx
  obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [b] with y hy
  simpa only [dist_eq_norm] using hy
variable {n r k : ℕ} {Y : Set (HSpace n)}

def onColumn (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : HSpace n) (j : Fin (r+1)) : ℂ := rows L (fun l => x (l,i)) j

lemma column_formula (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (z : Fin (n+1) → ℂ) (j : Fin (r+1)) :
    onColumn L i (projPt z) j =
      rows L z j * (star (z i) / (∑ l, z l * star (z l))) := by
  simp only [onColumn,projPt,rows,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma miss_ratio (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞))
    (L : Fin (r+1) → Fin (n+1) → ℂ) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ ∀ z ∈ coneOf Y, rows L z ≠ a := by
  let U (i : Fin (n+1)) := {x ∈ Y | onColumn L i x 0 ≠ 0}
  let f (i : Fin (n+1)) (x : HSpace n) (j : Fin r) :=
    onColumn L i x j.succ / onColumn L i x 0
  have ub (i : Fin (n+1)) : dimH (f i '' U i) ≤ dimH Y := by
    refine le_trans (diff_dim_le ?_) (dimH_mono (show U i ⊆ Y from fun _ h => h.1))
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    have diff (b : Fin (r+1)) :
        DifferentiableAt ℝ (fun u => onColumn L i u b) x := by
      unfold onColumn rows
      apply DifferentiableAt.fun_sum
      intro l _
      fun_prop
    change DifferentiableAt ℝ (fun u => onColumn L i u j.succ / onColumn L i u 0) x
    simp only [div_eq_mul_inv]
    exact (diff j.succ).fun_mul ((diff 0).inv hx.2)
  obtain ⟨b,hb⟩ : ∃ b, b ∉ ⋃ i, f i '' U i := by
    by_contra! bad
    have le := dimH_mono (show (univ : Set (Fin r → ℂ)) ⊆ ⋃ i, f i '' U i from
      fun x _ => bad x)
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,
      Fintype.card_fin,dimH_iUnion] at le
    exact hY.not_ge (le.trans (iSup_le ub))
  refine ⟨Fin.cons 1 b,by simp,?_⟩
  intro z hz eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  have den : onColumn L i (projPt z) 0 ≠ 0 := by
    rw [column_formula,eq,Fin.cons_zero,one_mul]
    exact div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hz.1)
  apply hb
  refine mem_iUnion.mpr ⟨i,projPt z,⟨hz.2,den⟩,?_⟩
  funext j
  apply (div_eq_iff den).mpr
  rw [column_formula,column_formula,eq,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem avoid_of_dim (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞)) :
    ∃ L : Fin r → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0 := by
  have stable (z) (hz : z ∈ coneOf Y) (a : ℂ) (ha : a ≠ 0) : a • z ∈ coneOf Y :=
    ⟨smul_ne_zero ha hz.1,by rw [projPt_smul z ha]; exact hz.2⟩
  let Good (m : ℕ) := ∃ L : Fin m → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0
  have start : Good (r+(n+1)) := by
    let A : Fin (r+(n+1)) → Fin (n+1) → ℂ := fun j i => if i.val = j.val then 1 else 0
    refine ⟨A,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
    let b : Fin (r+(n+1)) := Fin.castLE (Nat.le_add_left _ _) j
    have e : rows A z b = z j := by
      unfold rows
      rw [Finset.sum_eq_single j]
      · simp [A,b]
      · intro i _ ne
        have h : i.val ≠ j.val := fun hi => ne (Fin.ext hi)
        simp [A,b,h]
      · simp
    exact ⟨b,by rw [e]; exact hj⟩
  have shrink (s : ℕ) : Good (r+s) → Good r := by
    induction s with
    | zero => exact fun h => h
    | succ s ih =>
      rintro ⟨L,avoid⟩
      have lt : dimH Y < ((2*(r+s) : ℕ) : ℝ≥0∞) :=
        hY.trans_le (Nat.cast_le.mpr (by omega))
      obtain ⟨a,ha,miss⟩ := miss_ratio lt L
      exact ih (avoid_direction _ stable L avoid a ha miss)
  exact shrink _ start

theorem small_of_dim_lt (alg : ProjAlg n Y) (hY : dimH Y < ((2*(k+1) : ℕ) : ℝ≥0∞)) :
    SmallSupport n k Y := by
  obtain ⟨L,avoid⟩ := avoid_of_dim hY
  exact ⟨alg,L,fun z hz hy => avoid z ⟨hz,hy⟩⟩

theorem small_iff_dim (alg : ProjAlg n Y) :
    SmallSupport n k Y ↔ dimH Y ≤ ((2*k : ℕ) : ℝ≥0∞) :=
  ⟨dim_of_small,fun h => small_of_dim_lt alg (h.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
end SupportDimension

-- FibrePatch
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportProjective
open scoped Topology ENNReal
variable {m n k d l : ℕ} {Y : Set (HSpace n)} {C D : Set (HSpace m)}

theorem lift_c1 {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)}
    (lift : HolLiftInto C U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 1 (fun v => projPt (g v)) u :=
  (proj_smooth (lift.2.2 u hu).1).comp u
    ((complex_c1 lift.1 lift.2.1 hu).restrict_scalars ℝ)

def FibrePatch (Y : Set (HSpace n)) (C : Set (HSpace m)) (b : ℝ≥0∞) : Prop :=
  ∃ (F : HSpace m → HSpace n) (W : Set (HSpace m)),
    IsOpen W ∧ (C ∩ W).Nonempty ∧ (∀ x ∈ C ∩ W, ContDiffAt ℝ 1 F x) ∧
    MapsTo F (C ∩ W) Y ∧ ∀ y ∈ Y, dimH {x ∈ C ∩ W | F x = y} ≤ b
variable {b : ℝ≥0∞}
end SupportDimension

-- LiftAtlas
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

def HasCharts (C : Set (HSpace n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V

theorem smooth_charts (sm : SmoothProj n d C) : HasCharts C d := by
  intro x hx
  obtain ⟨U,V,g,h,lift,op,vx,img,cont,ret,inj⟩ := sm.2.2 x hx
  exact ⟨⟨U,V,g,h,lift,op,img,cont,ret,inj⟩,vx⟩

theorem LiftChart.coordinate (A : LiftChart C d) {x} (hx : x ∈ C ∩ A.V) :
    A.h x ∈ A.U ∧ projPt (A.g (A.h x)) = x := by
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun u => projPt (A.g u)) '' A.U by rw [A.image]; exact hx)
  rw [A.ret _ hu]
  exact ⟨hu,rfl⟩

theorem LiftChart.relative_open (A : LiftChart C d) {B : Set (HChartSpace d)}
    (op : IsOpen B) (sub : B ⊆ A.U) :
    ∃ W, IsOpen W ∧ (fun u => projPt (A.g u)) '' B = C ∩ W :=
  relative_open_image A.op A.image A.cont A.ret op sub

theorem HasCharts.dim_upper (atlas : HasCharts C d) :
    dimH C ≤ ((2*d : ℕ) : ENNReal) := by
  by_contra! lt
  obtain ⟨x,hx,large⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH lt
  obtain ⟨A,mem⟩ := atlas _ hx
  have high := large (C ∩ A.V)
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds mem)))
  rw [← A.image] at high
  have bound : DifferentiableOn ℝ (fun u => projPt (A.g u)) A.U :=
    fun _ hu => ((lift_c1 A.lift hu).differentiableAt one_ne_zero).differentiableWithinAt
  apply high.not_ge
  refine (diff_dim_le bound).trans ((dimH_mono (subset_univ A.U)).trans ?_)
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin]

theorem HasCharts.small (atlas : HasCharts C d) (alg : ProjAlg n C) :
    SmallSupport n d C :=
  (small_iff_dim alg).mpr atlas.dim_upper

theorem HasCharts.dim_lower (atlas : HasCharts C d) (ne : C.Nonempty) :
    ((2*d : ℕ) : ENNReal) ≤ dimH C := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨A,mem⟩ := atlas _ hx
  have diff (u) (hu : u ∈ A.U) := (lift_c1 A.lift hu).differentiableAt one_ne_zero
  have le := (chart_dim_le _ A.h A.image A.cont A.ret diff A.inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (A.lift.1.mem_nhds (A.coordinate ⟨hx,mem⟩).1),
    finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin] at le
  exact le
end SupportDimension

-- LocalSmooth
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportProjective
open scoped Topology ContDiff

theorem proj_infty {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))
variable {n d : ℕ} {X : Set (HSpace n)}

theorem LiftChart.smooth (A : LiftChart X d) {u} (hu : u ∈ A.U) :
    ContDiffAt ℝ ∞ (fun y => projPt (A.g y)) u :=
  (proj_infty (A.lift.2.2 u hu).1).comp u
    ((SmallHodge.finite_hol_smooth A.lift.1 A.lift.2.1).contDiffAt (A.lift.1.mem_nhds hu))

theorem LiftChart.retract (A : LiftChart X d) {x} (hx : x ∈ X ∩ A.V) :
    ∃ r : HSpace n → HSpace n,
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ (y ∈ X → r y = y) ∧ r y ∈ X := by
  let f := fun u => projPt (A.g u)
  obtain ⟨hu,he⟩ := A.coordinate hx
  have fe : f (A.h x) = x := he
  have sm : ∀ᶠ z in 𝓝 (A.h x), ContDiffAt ℝ ∞ f z :=
    eventually_of_mem (A.lift.1.mem_nhds hu) (fun _ hz => A.smooth hz)
  obtain ⟨g,reg,inv⟩ := smooth_left_inverse sm (A.inj _ hu)
  have eq : g x = A.h x := by
    have h : g (f (A.h x)) = A.h x := inv.self_of_nhds
    rwa [fe] at h
  rw [fe] at reg
  have lim : Tendsto g (𝓝 x) (𝓝 (A.h x)) := by
    simpa only [ContinuousAt,eq] using reg.self_of_nhds.continuousAt
  have near : ∀ᶠ y in 𝓝[X ∩ A.V] x, g (f (A.h y)) = A.h y :=
    (A.cont x hx).eventually inv
  rw [eventually_nhdsWithin_iff] at near
  refine ⟨f ∘ g,?_⟩
  filter_upwards [reg,lim (A.lift.1.mem_nhds hu),near,A.op.mem_nhds hx.2]
    with y hg hy hgy hv
  refine ⟨(A.smooth hy).comp y hg,?_,(A.lift.2.2 _ hy).2⟩
  intro inX
  have e : f (A.h y) = y := (A.coordinate ⟨inX,hv⟩).2
  have ret := hgy ⟨inX,hv⟩
  rw [e] at ret
  exact (congrArg f ret).trans e
end SupportDimension

-- ConeAux
namespace SmallNerve
open OMA.S_wp_hodge_conjecture
open scoped BigOperators
section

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

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

private lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

lemma chainIn_mono {k : ℕ} {E : Type*} [TopologicalSpace E] {X Y : Set E}
    (hXY : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) : ChainIn Y c :=
  fun s hs t => hXY (hc s hs t)

lemma chainIn_boundary {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {b : Chain (k + 1) E} (hb : ChainIn X b) : ChainIn X (boundary k b) := by
  have hsum : boundary k b =
      ∑ s ∈ b.support, b s • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
    rw [boundary, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum b.support _ fun s hs => chainIn_smul _ (chainIn_sum Finset.univ _ fun i _ => ?_)
  exact chainIn_single _ _ fun t => hb s (Finsupp.mem_support_iff.mp hs) _

private lemma bary_coord_le_one {q : ℕ} (t : BarySimplex q) (i : Fin (q + 1)) :
    t.val i ≤ 1 := by
  have hle := Finset.single_le_sum (f := t.val) (fun j _ => t.property.1 j) (Finset.mem_univ i)
  linarith [t.property.2]

private lemma bary_tail_sum {q : ℕ} (t : BarySimplex (q + 1)) :
    ∑ i : Fin (q + 1), t.val i.succ = 1 - t.val 0 := by
  have h := t.property.2
  rw [Fin.sum_univ_succ] at h
  linarith

lemma split_chain_two_sets {q : ℕ} {E : Type*} [TopologicalSpace E] {U V : Set E}
    (u : Chain q E) (hu : ∀ s, u s ≠ 0 → (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ a b : Chain q E, ChainIn U a ∧ ChainIn V b ∧ u = a + b := by
  classical
  let a : Chain q E := u.filter (fun s => ∀ t, s t ∈ U)
  let b : Chain q E := u.filter (fun s => ¬ ∀ t, s t ∈ U)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact hU t
    · exact absurd rfl hs
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact absurd rfl hs
    · exact (hu s hs).resolve_left hU t
  · ext s
    simp only [a, b, Finsupp.add_apply, Finsupp.filter_apply]
    split_ifs <;> simp
end
end SmallNerve

-- BaryCancellation
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
variable {X : Type} [TopologicalSpace X] {q : ℕ}

def side (q : ℕ) (i : Fin (q+2)) : Simplex q (BarySimplex (q+1)) :=
  ⟨_root_.stdSimplex.map i.succAbove,_root_.stdSimplex.continuous_map i.succAbove⟩

theorem side_face (s : Simplex (q+1) X) (i) : simplexFace s i = s.comp (side q i) := rfl

def weight {m : ℕ} (i : Fin m) : ℚ := (-1 : ℚ)^i.val
end SmallHodge

-- CapFaces
namespace SmallCap
variable {S : ℕ → Type}
structure Faces (S : ℕ → Type) where
  cut : ∀ {a b}, (Fin (a+1) → Fin (b+1)) → S b → S a
  comp : ∀ {a b c} (f : Fin (a+1) → Fin (b+1)) (g : Fin (b+1) → Fin (c+1)) (s : S c),
    cut f (cut g s) = cut (g ∘ f) s
variable {p n m : ℕ}

theorem leftStep (h : m = p+n) : m+1 = p+1+n := by omega
theorem rightStep (h : m = p+n) : m+1 = p+(n+1) := by omega

def firstMap (h : m = p+n) (i : Fin (p+1)) : Fin (m+1) := ⟨i.val,by omega⟩
def lastMap (h : m = p+n) (j : Fin (n+1)) : Fin (m+1) := ⟨p+j.val,by omega⟩
def leftIndex (h : m = p+n) (i : Fin (p+1)) : Fin (m+2) := ⟨i.val,by omega⟩
def rightIndex (h : m = p+n) (j : Fin (n+1)) : Fin (m+2) := ⟨p+1+j.val,by omega⟩

lemma split_sum {B : Type} [AddCommMonoid B] (h : m = p+n) (f : Fin (m+2) → B) :
    ∑ j, f j = (∑ i : Fin (p+1), f (leftIndex h i)) +
      ∑ j : Fin (n+1), f (rightIndex h j) := by
  let e := finCongr (show m+2 = p+1+(n+1) by omega)
  have he : (∑ j, f j) = ∑ j, f (e.symm j) :=
    Fintype.sum_equiv e f (fun j => f (e.symm j)) (fun j => by simp)
  rw [he,Fin.sum_univ_add]
  rfl

namespace Faces
variable (D : Faces S)

def face (s : S (m+1)) (i : Fin (m+2)) : S m := D.cut i.succAbove s
def front (h : m = p+n) (s : S m) : S p := D.cut (firstMap h) s
def back (h : m = p+n) (s : S m) : S n := D.cut (lastMap h) s

lemma left_front (h : m = p+n) (s : S (m+1)) (i : Fin (p+1)) :
    D.front h (D.face s (leftIndex h i)) = D.face (D.front (leftStep h) s) i.castSucc := by
  simp only [front,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,firstMap,leftIndex]
  split <;> rfl

lemma left_back (h : m = p+n) (s : S (m+1)) (i : Fin (p+1)) :
    D.back h (D.face s (leftIndex h i)) = D.back (leftStep h) s := by
  simp only [back,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,lastMap,leftIndex]
  split
  · omega
  · simp only [Fin.val_succ]
    omega

lemma right_front (h : m = p+n) (s : S (m+1)) (j : Fin (n+1)) :
    D.front h (D.face s (rightIndex h j)) = D.front (rightStep h) s := by
  simp only [front,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,firstMap,rightIndex]
  split
  · rfl
  · omega

lemma right_back (h : m = p+n) (s : S (m+1)) (j : Fin (n+1)) :
    D.back h (D.face s (rightIndex h j)) = D.face (D.back (rightStep h) s) j.succ := by
  simp only [back,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,
    lastMap,rightIndex]
  split <;> split <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

lemma final_front (h : m = p+n) (s : S (m+1)) :
    D.face (D.front (leftStep h) s) (Fin.last (p+1)) = D.front (rightStep h) s := by
  simp only [front,face,D.comp,Fin.succAbove_last]
  rfl

lemma initial_back (h : m = p+n) (s : S (m+1)) :
    D.face (D.back (rightStep h) s) 0 = D.back (leftStep h) s := by
  simp only [back,face,D.comp,Fin.succAbove_zero]
  apply congrArg (fun f => D.cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,lastMap,Fin.val_succ]
  omega
end Faces
end SmallCap

-- CapBoundary
namespace SmallCap
variable {S : ℕ → Type}
abbrev Ch (S : ℕ → Type) (q : ℕ) := S q →₀ ℚ
def atom {A : Type} (s : A) : A →₀ ℚ := Finsupp.single s 1

namespace Faces
variable (D : Faces S) {m n p : ℕ}

def bd (m : ℕ) : Ch S (m+1) →ₗ[ℚ] Ch S m :=
  Finsupp.linearCombination ℚ (fun s => ∑ i, Finsupp.single (D.face s i) ((-1 : ℚ) ^ i.val))

lemma bd_atom (s : S (m+1)) :
    D.bd m (atom s) = ∑ i, (-1 : ℚ)^i.val • atom (D.face s i) := by
  simp [bd,atom,Finsupp.smul_single]
end Faces
end SmallCap

-- CapOn
namespace SmallCap
open OMA.S_wp_hodge_conjecture
variable {E : Type} [TopologicalSpace E] {p m n : ℕ}

def bary (E : Type) [TopologicalSpace E] : Faces (fun j => Simplex j E) where
  cut f s := s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩
  comp := by
    intro a b c f g s
    ext t
    exact congrArg s (_root_.stdSimplex.map_comp_apply f g t)
end SmallCap

-- TensorTools
namespace SmallHodge
open LinearMap
open scoped TensorProduct
variable {A W : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup W] [Module ℚ W]

lemma pseudoinverse (f : A →ₗ[ℚ] W) :
    ∃ g : W →ₗ[ℚ] A, ∀ a, f (g (f a)) = f a := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  obtain ⟨g,hg⟩ := s.exists_extend
  refine ⟨g,?_⟩
  intro a
  have u : g (f a) = s (f.rangeRestrict a) := LinearMap.ext_iff.mp hg (f.rangeRestrict a)
  rw [u]
  exact congrArg Subtype.val (LinearMap.ext_iff.mp hs (f.rangeRestrict a))
end SmallHodge

-- PeriodCochain
namespace SmallCap
open OMA.S_wp_hodge_conjecture SmallNerve
variable {E : Type} [TopologicalSpace E] {n : ℕ}

def restricted (U : Set E) (j : ℕ) : Submodule ℚ (Chain j E) where
  carrier := {x | ChainIn U x}
  zero_mem' := chainIn_zero U
  add_mem' := fun a b => chainIn_add a b
  smul_mem' := by
    intro q x hx s hs t
    exact hx s (fun h => hs (by simp [h])) t
end SmallCap

-- SingularQuotient
namespace SmallHodge
variable {C D : Type} [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

def homology (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D) :
    Submodule ℚ (C ⧸ allowed.map bdrop) :=
  LinearMap.range ((allowed.map bdrop).mkQ.comp cycles.subtype)

def homologyClass (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D) :
    cycles →ₗ[ℚ] homology bdrop cycles allowed :=
  ((allowed.map bdrop).mkQ.comp cycles.subtype).rangeRestrict

lemma class_eq_iff (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D)
    (x y : cycles) :
    homologyClass bdrop cycles allowed x = homologyClass bdrop cycles allowed y ↔
      ∃ b ∈ allowed, bdrop b = x.val - y.val := by
  rw [← Subtype.val_inj]
  exact Submodule.Quotient.eq (allowed.map bdrop)

lemma class_surjective (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D) :
    Function.Surjective (homologyClass bdrop cycles allowed) :=
  LinearMap.surjective_rangeRestrict _
end SmallHodge

-- ChainHomology
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SmallCap SmallNerve
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E}

private lemma zero_cycle : IsCycle (0 : Chain j E) := by
  cases j with
  | zero => trivial
  | succ i => exact map_zero (boundary i)

private lemma sum_cycles {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases j with
  | zero => trivial
  | succ i =>
    change boundary i a = 0 at ha
    change boundary i b = 0 at hb
    change boundary i (a+b) = 0
    rw [map_add,ha,hb,add_zero]

private lemma smul_cycle (q : ℚ) {a : Chain j E} (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ i =>
    change boundary i a = 0 at ha
    change boundary i (q • a) = 0
    rw [map_smul,ha,smul_zero]

abbrev allowedChains (X : Set E) (j : ℕ) := restricted X j

def supportedCycles (X : Set E) (j : ℕ) : Submodule ℚ (Chain j E) where
  carrier := {a | ChainIn X a ∧ IsCycle a}
  zero_mem' := ⟨chainIn_zero X,zero_cycle⟩
  add_mem' := fun ha hb => ⟨chainIn_add ha.1 hb.1,sum_cycles ha.2 hb.2⟩
  smul_mem' := fun q _ ha => ⟨(restricted X j).smul_mem q ha.1,smul_cycle q ha.2⟩

abbrev XHom (X : Set E) (j : ℕ) :=
  ↥(homology (boundary j) (supportedCycles X j) (allowedChains X (j+1)))

abbrev XClass (X : Set E) (j : ℕ) :
    supportedCycles X j →ₗ[ℚ] XHom X j :=
  homologyClass (boundary j) (supportedCycles X j) (allowedChains X (j+1))

def fromSupport (j : ℕ) (inc : Y ⊆ X) : supportedCycles Y j →ₗ[ℚ] XHom X j :=
  (XClass X j).comp (Submodule.inclusion (show supportedCycles Y j ≤ supportedCycles X j from
    fun _ ha => ⟨chainIn_mono inc ha.1,ha.2⟩))
end SmallHodge

-- SupportedCochain
namespace SmallHodge
open Set OMA.S_wp_hodge_conjecture
variable {X : Type} [TopologicalSpace X] {C D : Set X} {q : ℕ}

def lands (C : Set X) (s : Simplex q X) := ∀ t, s t ∈ C
variable {F : Simplex 2 ↥C → ℚ}
end SmallHodge

-- VertexModel
namespace SmallHodge
open Set OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q r : ℕ}

def vert (q : ℕ) (i : Fin (q+1)) : BarySimplex q :=
  _root_.stdSimplex.vertex i

theorem side_vert (i : Fin (q+2)) (j : Fin (q+1)) :
    side q i (vert q j) = vert (q+1) (i.succAbove j) :=
  _root_.stdSimplex.map_vertex i.succAbove j

def affineModel (v : Fin (q+1) → E) : Simplex q E where
  toFun t := ∑ i, t.val i • v i
  continuous_toFun := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

theorem affineModel_map (v : Fin (q+1) → E) (f : Fin (r+1) → Fin (q+1)) (t : BarySimplex r) :
    affineModel v (_root_.stdSimplex.map f t) = affineModel (v ∘ f) t := by
  change (∑ j, (FunOnFinite.linearMap ℝ ℝ f t.val) j • v j) = ∑ i, t.val i • v (f i)
  simp only [FunOnFinite.linearMap_apply_apply,Finset.sum_smul]
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f (fun i => t.val i • v (f i)))
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem affineModel_face (v : Fin (q+2) → E) (i) :
    simplexFace (affineModel v) i = affineModel (v ∘ i.succAbove) :=
  ContinuousMap.ext (affineModel_map _ _)

theorem affineModel_sub {v : Fin (q+1) → E} {U : Set E} (conv : Convex ℝ U)
    (sub : ∀ i, v i ∈ U) : lands U (affineModel v) := by
  intro t
  exact conv.sum_mem (fun i _ => t.property.1 i) t.property.2 (fun i _ => sub i)

def vertexModel (p : E → E) (s : Simplex q E) :=
  affineModel (fun i => p (s (vert q i)))

theorem vertexModel_face (p : E → E) (s : Simplex (q+1) E) (i) :
    simplexFace (vertexModel p s) i = vertexModel p (simplexFace s i) := by
  unfold vertexModel
  rw [affineModel_face]
  apply congrArg affineModel
  funext j
  change p (s (vert (q+1) (i.succAbove j))) = p (s (side q i (vert q j)))
  rw [side_vert]
end SmallHodge

-- SmoothAffine
namespace SmallHodge
open Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

def affineExtension (v : Fin (q+1) → E) (x : Param q) :=
  (1 - ∑ i,x i) • v 0 + ∑ i,x i • v i.succ

theorem affineExtension_eval (v : Fin (q+1) → E) (t : BarySimplex q) :
    affineExtension v (fun i => t.val i.succ) = affineModel v t := by
  have eq := t.property.2
  rw [Fin.sum_univ_succ] at eq
  change (1 - ∑ i : Fin q,t.val i.succ) • v 0 + ∑ i : Fin q,t.val i.succ • v i.succ =
    ∑ i, t.val i • v i
  rw [Fin.sum_univ_succ,show 1 - ∑ i : Fin q,t.val i.succ = t.val 0 from
    sub_eq_iff_eq_add.mpr eq.symm]

theorem affineExtension_smooth (v : Fin (q+1) → E) :
    ContDiff ℝ ∞ (affineExtension v) := by
  have ev (i : Fin q) : ContDiff ℝ ∞ (fun x : Param q => x i) :=
    (ContinuousLinearMap.proj i : Param q →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => ev i)).smul contDiff_const).add
    (ContDiff.sum fun i _ => (ev i).smul contDiff_const)

def smoothProjection (r : E → E) (reg : ContDiff ℝ ∞ r) (s : Simplex q E) : Simplex q E :=
  ⟨r ∘ s,reg.continuous.comp s.continuous⟩

theorem smoothProjection_affine (r : E → E) (reg : ContDiff ℝ ∞ r)
    (v : Fin (q+1) → E) :
    IsSmoothSimplex (smoothProjection r reg (affineModel v)) := by
  refine ⟨r ∘ affineExtension v,contDiff_infty.mp (reg.comp (affineExtension_smooth v)),?_⟩
  intro t
  exact congrArg r (affineExtension_eval v t)
end SmallHodge

-- ParamSimplex
namespace SmallHodge
open Set Filter OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev pSimplex (q : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex q

theorem param_bary (x : Param q) (h : x ∈ pSimplex q) :
    ∃ t : BarySimplex q, (fun i => t.val i.succ) = x := by
  let u : Fin (q+1) → ℝ := Fin.cases (1-∑ i,x i) x
  have z : ∀ i, 0 ≤ u i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact sub_nonneg.mpr h.2
    · exact h.1
  have one : ∑ i,u i = 1 := by
    rw [Fin.sum_univ_succ]
    exact sub_add_cancel _ _
  exact ⟨⟨u,z,one⟩,rfl⟩

theorem param_convex (q : ℕ) : Convex ℝ (pSimplex q) := by
  intro x hx y hy a b ha hb sum
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact (add_le_add (mul_le_of_le_one_right ha hx.2) (mul_le_of_le_one_right hb hy.2)).trans
      sum.le

theorem param_interior (q : ℕ) : (interior (pSimplex q)).Nonempty := by
  let c : Param q := fun _ => 1/((q:ℝ)+1)
  have pos : 0 < (q:ℝ)+1 := by positivity
  have hs : ∑ i,c i < 1 := by
    simp only [c,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_div_assoc,mul_one,div_lt_iff₀ pos,one_mul]
    linarith
  refine ⟨c,mem_interior_iff_mem_nhds.mpr ?_⟩
  have cs : Continuous (fun u : Param q => ∑ i,u i) := continuous_finsetSum _ (fun i _ =>
    continuous_apply i)
  have pt : ∀ᶠ u : Param q in 𝓝 c, ∀ i, 0 < u i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (isOpen_Ioi.eventually_mem (show c i ∈ Ioi 0 from div_pos one_pos pos))
  filter_upwards [pt,cs.continuousAt.eventually (isOpen_Iio.eventually_mem hs)] with u p s
  exact ⟨fun i => (p i).le,le_of_lt s⟩

theorem param_compact (q : ℕ) : IsCompact (pSimplex q) := by
  have cs : Continuous (fun u : Param q => ∑ i,u i) := continuous_finsetSum _ (fun i _ =>
    continuous_apply i)
  have cl : IsClosed (pSimplex q) := by
    have a : IsClosed {u : Param q | ∀ i, 0 ≤ u i} := by
      rw [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact a.inter (isClosed_le cs continuous_const)
  refine (isCompact_closedBall (0 : Param q) 1).of_isClosed_subset cl ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ i)).trans hx.2

theorem param_extension {s : Simplex q E} {g : Param q → E} (hg : ContDiff ℝ ∞ g)
    (eval : ∀ t : BarySimplex q, g (fun i => t.val i.succ) = s t) :
    EqOn (simplexExtension s) g (pSimplex q) ∧
      EqOn (fderiv ℝ (simplexExtension s)) (fderiv ℝ g) (pSimplex q) := by
  have h : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,eval⟩
  have reg : ContDiff ℝ ∞ (simplexExtension s) := by
    rw [simplexExtension,dif_pos h]
    exact contDiff_infty.mpr h.choose_spec.1
  have eq : EqOn (simplexExtension s) g (pSimplex q) := by
    intro x hx
    obtain ⟨t,rfl⟩ := param_bary x hx
    rw [simplexExtension,dif_pos h,eval t]
    exact h.choose_spec.2 t
  refine ⟨eq,?_⟩
  intro x hx
  have u := uniqueDiffOn_convex (param_convex q) (param_interior q) x hx
  rw [← fderivWithin_eq_fderiv u (reg.differentiable (by simp) x),
    ← fderivWithin_eq_fderiv u (hg.differentiable (by simp) x)]
  exact fderivWithin_congr' eq hx
end SmallHodge

-- StokesOrientation
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
variable {q : ℕ}

def realAxis {m : ℕ} (i : Fin m) : Param m := Pi.single i 1

def slopeAxis (q : ℕ) (i : Fin q) : Param (q+1) := realAxis i.succ - realAxis 0

theorem remove_first_vector {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : E [⋀^Fin (q+1)]→ₗ[ℝ] ℂ) (v : Fin (q+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin q => v i.succ - v 0)) = f v := by
  let w (s : Finset (Fin q)) : Fin (q+1) → E :=
    Fin.cons (v 0) (fun i => if i ∈ s then v i.succ - v 0 else v i.succ)
  have same (s) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have e : w ∅ = v := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp [w]
      rw [e]
    | @insert i s hi ih =>
      have e : w (insert i s) =
          Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          rfl
        · by_cases h : k = i
          · subst k; simp [w,hi]
          · simp [w,h]
      rw [e,f.map_update_sub,Function.update_eq_self,
        f.map_update_self _ (Fin.succ_ne_zero i),sub_zero,ih]
  simpa [w] using same Finset.univ

def coordinateSum (m : ℕ) : Param m →ₗ[ℝ] ℝ :=
  ∑ i : Fin m, LinearMap.proj i

theorem coordinateSum_axis {m : ℕ} (i : Fin m) : coordinateSum m (realAxis i) = 1 := by
  simp [coordinateSum,LinearMap.sum_apply,realAxis,Pi.single_apply]

theorem slope_formula (f : Param (q+1) [⋀^Fin q]→ₗ[ℝ] ℂ) :
    f (slopeAxis q) =
      ∑ i : Fin (q+1), (-1 : ℤ)^i.val • f (i.removeNth realAxis) := by
  let L := (coordinateSum (q+1)).smulRight f
  let V : Fin (q+1) → Param (q+1) := Fin.cons (realAxis 0) (slopeAxis q)
  have first : L (V 0) = f := by
    change coordinateSum (q+1) (realAxis 0) • f = f
    rw [coordinateSum_axis,one_smul]
  have rest (i : Fin q) : L (V i.succ) = 0 := by
    change coordinateSum (q+1) (realAxis i.succ - realAxis 0) • f = 0
    rw [map_sub,coordinateSum_axis,coordinateSum_axis,sub_self,zero_smul]
  have full (i : Fin (q+1)) : L (realAxis i) = f := by
    change coordinateSum (q+1) (realAxis i) • f = f
    rw [coordinateSum_axis,one_smul]
  have eq : AlternatingMap.alternatizeUncurryFin L V =
      AlternatingMap.alternatizeUncurryFin L realAxis :=
    remove_first_vector _ realAxis
  have zero : (0 : Fin (q+1)).removeNth V = slopeAxis q := by
    funext i
    simp [Fin.removeNth,V]
  rw [AlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ,first,zero,
    AlternatingMap.alternatizeUncurryFin_apply] at eq
  simpa [rest,full] using eq
end SmallHodge

-- SimplexSlicing
namespace SmallHodge
open Set MeasureTheory OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {q : ℕ}

def missingMass (x : Param q) : ℝ := 1 - ∑ j,x j

def insertSlot (i : Fin (q+1)) (x : Param q) (t : ℝ) : Param (q+1) :=
  i.insertNth t x

theorem slot_at (i : Fin (q+1)) (x : Param q) (t : ℝ) : insertSlot i x t i = t :=
  Fin.insertNth_apply_same _ _ _

theorem slot_away (i : Fin (q+1)) (x : Param q) (t : ℝ) (j : Fin q) :
    insertSlot i x t (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove _ _ _ _

theorem slot_sum (i : Fin (q+1)) (x : Param q) (t : ℝ) :
    ∑ j, insertSlot i x t j = t + ∑ j,x j := by
  rw [Fin.sum_univ_succAbove _ i,slot_at]
  simp only [slot_away]

theorem slot_smooth (i : Fin (q+1)) :
    ContDiff ℝ ∞ (fun u : ℝ × Param q => insertSlot i u.2 u.1) := by
  apply contDiff_pi.mpr
  rw [i.forall_iff_succAbove]
  refine ⟨?_,fun j => ?_⟩
  · simp only [slot_at]
    exact contDiff_fst
  · simp only [slot_away]
    exact (ContinuousLinearMap.proj j : Param q →L[ℝ] ℝ).contDiff.comp contDiff_snd

theorem missingMass_smooth (q : ℕ) : ContDiff ℝ ∞ (missingMass (q := q)) :=
  contDiff_const.sub (ContDiff.sum fun j _ => (ContinuousLinearMap.proj j : Param q →L[ℝ] ℝ).contDiff)

theorem slot_mem (i : Fin (q+1)) (x : Param q) (t : ℝ) :
    insertSlot i x t ∈ pSimplex (q+1) ↔ x ∈ pSimplex q ∧ t ∈ Icc 0 (missingMass x) := by
  change ((∀ j, 0 ≤ insertSlot i x t j) ∧ ∑ j, insertSlot i x t j ≤ 1) ↔
    ((∀ j, 0 ≤ x j) ∧ ∑ j,x j ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j,x j
  rw [i.forall_iff_succAbove,slot_at,slot_sum]
  simp only [slot_away]
  exact ⟨fun h => ⟨⟨h.1.2,by linarith [h.1.1,h.2]⟩,h.1.1,by linarith [h.2]⟩,
    fun h => ⟨⟨h.2.1,h.1.1⟩,by linarith [h.2.2]⟩⟩

theorem simplex_slicing (i : Fin (q+1)) {f : Param (q+1) → ℂ} (reg : Continuous f) :
    (∫ u in pSimplex (q+1), f u) =
      ∫ x in pSimplex q, ∫ t in (0 : ℝ)..missingMass x, f (insertSlot i x t) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1) => ℝ) i).symm
  have pres : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (q+1) => ℝ) i).symm
  let F := (pSimplex (q+1)).indicator f
  have hm := (param_compact (q+1)).measurableSet
  have hi : Integrable F := (reg.continuousOn.integrableOn_compact (param_compact _)).integrable_indicator hm
  have he : Integrable (fun u => F (e u)) := pres.integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at he
  rw [← integral_indicator hm]
  change (∫ u, F u) = _
  rw [← pres.integral_comp' F,Measure.volume_eq_prod,integral_prod_symm _ he,
    ← integral_indicator (param_compact q).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ t : ℝ, F (insertSlot i x t)) = _
  by_cases hx : x ∈ pSimplex q
  · have le : 0 ≤ missingMass x := sub_nonneg.mpr hx.2
    rw [indicator_of_mem hx,intervalIntegral.integral_of_le le,← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    simp only [F,Set.indicator,slot_mem,hx,true_and]
  · simp only [F,Set.indicator,slot_mem,hx,false_and,if_false,integral_zero]
end SmallHodge

-- AxisCurve
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {q : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affine_curve (x v : E) (t : ℝ) :
    HasDerivAt (fun y : ℝ => x + y • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

theorem affine_vector {f : E → F} (x v : E) (w : F) (df : Differentiable ℝ f)
    (h : ∀ t : ℝ, f (x + t • v) = f x + t • w) : fderiv ℝ f x v = w := by
  have eq : f ∘ (fun t : ℝ => x + t • v) = fun t : ℝ => f x + t • w := funext h
  have d := (df (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (affine_curve x v 0)
  rw [eq,zero_smul,add_zero] at d
  exact d.unique (affine_curve _ _ _)

theorem slot_curve (i : Fin (q+1)) (x : Param q) :
    insertSlot i x = fun t : ℝ => insertSlot i x 0 + t • realAxis i := by
  funext t
  apply funext
  rw [i.forall_iff_succAbove]
  refine ⟨?_,fun j => ?_⟩
  · simp [slot_at,realAxis]
  · simp [slot_away,realAxis,Pi.single_eq_of_ne (i.succAbove_ne j)]

theorem slot_der (i : Fin (q+1)) (x : Param q) (t : ℝ) :
    HasDerivAt (insertSlot i x) (realAxis i) t := by
  rw [slot_curve]
  exact affine_curve _ _ _

theorem slot_ftc (i : Fin (q+1)) {f : Param (q+1) → ℂ} (smooth : ContDiff ℝ ∞ f)
    (x : Param q) :
    (∫ t in (0 : ℝ)..missingMass x, fderiv ℝ f (insertSlot i x t) (realAxis i)) =
      f (insertSlot i x (missingMass x)) - f (insertSlot i x 0) := by
  have hc : Continuous (insertSlot i x) :=
    continuous_iff_continuousAt.mpr fun t => (slot_der i x t).continuousAt
  have hd : Continuous (fun t => fderiv ℝ f (insertSlot i x t) (realAxis i)) :=
    ((smooth.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ insertSlot i x)
    (fun t _ => (smooth.differentiable (by simp) (insertSlot i x t)).hasFDerivAt.comp_hasDerivAt t
      (slot_der i x t)) (hd.intervalIntegrable _ _)
end SmallHodge

-- ProjectorAction
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SupportProjective
variable {n : ℕ}

abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ

def matDot (A B : HSpace n) : HSpace n :=
  fun ij => ∑ k, A (ij.1,k) * B (k,ij.2)

def rightVec (A : HSpace n) (z : HomVec n) : HomVec n :=
  fun i => ∑ k, A (i,k) * z k

def leftVec (z : HomVec n) (A : HSpace n) : HomVec n :=
  fun j => ∑ k, star (z k) * A (k,j)

def normMass (z : HomVec n) := ∑ k, z k * star (z k)

theorem dot_rank_right (A : HSpace n) (z : HomVec n) (i j) :
    matDot A (projPt z) (i,j) = rightVec A z i * star (z j) / normMass z := by
  unfold rightVec matDot projPt normMass
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  ring

theorem dot_rank_left (A : HSpace n) (z : HomVec n) (i j) :
    matDot (projPt z) A (i,j) = z i * leftVec z A j / normMass z := by
  unfold leftVec matDot projPt normMass
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  ring

theorem proj_right {z : HomVec n} (hz : z ≠ 0) : rightVec (projPt z) z = z := by
  funext i
  have h : rightVec (projPt z) z i = z i * normMass z / normMass z := by
    unfold rightVec projPt normMass
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    ring
  exact h.trans (mul_div_cancel_right₀ _ (normSum_ne_zero' hz))

theorem proj_left {z : HomVec n} (hz : z ≠ 0) (j) :
    leftVec z (projPt z) j = star (z j) := by
  have h : leftVec z (projPt z) j = star (z j) * normMass z / normMass z := by
    unfold leftVec projPt normMass
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    ring
  exact h.trans (mul_div_cancel_right₀ _ (normSum_ne_zero' hz))

theorem proj_square {z : HomVec n} (hz : z ≠ 0) :
    matDot (projPt z) (projPt z) = projPt z := by
  funext ⟨i,j⟩
  rw [dot_rank_right,proj_right hz]
  rfl
end SmallHodge

-- DotDerivatives
namespace SmallHodge
open Filter OMA.S_wp_hodge_conjecture SupportDimension
open scoped Topology ContDiff
variable {n : ℕ} {z : HomVec n}

theorem component_curve {ι : Type} [Fintype ι] {f : ℝ → ι → ℂ} {w : ι → ℂ}
    (d : HasDerivAt f w 0) (i : ι) : HasDerivAt (fun t => f t i) (w i) 0 :=
  (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ d

theorem star_curve {f : ℝ → ℂ} {w : ℂ} (d : HasDerivAt f w 0) :
    HasDerivAt (fun t => star (f t)) (star w) 0 :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ d

theorem dot_curve {ι : Type} [Fintype ι] {f g : ℝ → ι → ℂ} {v w : ι → ℂ}
    (df : ∀ i, HasDerivAt (fun t => f t i) (v i) 0)
    (dg : ∀ i, HasDerivAt (fun t => g t i) (w i) 0) :
    HasDerivAt (fun t => ∑ i, f t i * g t i)
      ((∑ i, v i * g 0 i) + ∑ i, f 0 i * w i) 0 := by
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (df i).mul (dg i)

theorem proj_curve (nz : z ≠ 0) (w : HomVec n) :
    HasDerivAt (fun t : ℝ => projPt (z+t • w)) (fderiv ℝ projPt z w) 0 := by
  have d : HasFDerivAt projPt (fderiv ℝ projPt z) (z+(0:ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact ((proj_infty nz).differentiableAt (by simp)).hasFDerivAt
  exact d.comp_hasDerivAt 0 (affine_curve z w 0)

theorem dproj_right (nz : z ≠ 0) (w : HomVec n) (i) :
    rightVec (fderiv ℝ projPt z w) z i + rightVec (projPt z) w i = w i := by
  let a := fun t : ℝ => z+t • w
  have zero : a 0 = z := by simp [a]
  have da : HasDerivAt a w 0 := affine_curve z w 0
  have dp : HasDerivAt (projPt ∘ a) (fderiv ℝ projPt z w) 0 := proj_curve nz w
  have h := dot_curve (f := fun t k => projPt (a t) (i,k))
    (g := a) (v := fun k => fderiv ℝ projPt z w (i,k)) (w := w)
    (fun k => component_curve dp (i,k)) (component_curve da)
  rw [zero] at h
  apply h.unique
  apply (component_curve da i).congr_of_eventuallyEq
  filter_upwards [da.continuousAt.eventually_ne (show a 0 ≠ 0 by rwa [zero])] with t ht
  exact congrFun (proj_right ht) i

theorem dproj_left (nz : z ≠ 0) (w : HomVec n) (j) :
    leftVec w (projPt z) j + leftVec z (fderiv ℝ projPt z w) j = star (w j) := by
  let a := fun t : ℝ => z+t • w
  have zero : a 0 = z := by simp [a]
  have da : HasDerivAt a w 0 := affine_curve z w 0
  have dp : HasDerivAt (projPt ∘ a) (fderiv ℝ projPt z w) 0 := proj_curve nz w
  have h := dot_curve (g := fun t k => projPt (a t) (k,j))
    (f := fun t k => star (a t k)) (w := fun k => fderiv ℝ projPt z w (k,j))
    (v := fun k => star (w k)) (fun k => star_curve (component_curve da k))
    (fun k => component_curve dp (k,j))
  rw [zero] at h
  apply h.unique
  apply (star_curve (component_curve da j)).congr_of_eventuallyEq
  filter_upwards [da.continuousAt.eventually_ne (show a 0 ≠ 0 by rwa [zero])] with t ht
  exact proj_left ht j

theorem dproj_square (nz : z ≠ 0) (w : HomVec n) (i j) :
    matDot (fderiv ℝ projPt z w) (projPt z) (i,j) +
    matDot (projPt z) (fderiv ℝ projPt z w) (i,j) = fderiv ℝ projPt z w (i,j) := by
  let a := fun t : ℝ => z+t • w
  have zero : a 0 = z := by simp [a]
  have da : HasDerivAt a w 0 := affine_curve z w 0
  have dp : HasDerivAt (projPt ∘ a) (fderiv ℝ projPt z w) 0 := proj_curve nz w
  have h := dot_curve (g := fun t k => projPt (a t) (k,j))
    (f := fun t k => projPt (a t) (i,k)) (w := fun k => fderiv ℝ projPt z w (k,j))
    (v := fun k => fderiv ℝ projPt z w (i,k)) (fun k => component_curve dp (i,k))
    (fun k => component_curve dp (k,j))
  rw [zero] at h
  apply h.unique
  apply (component_curve dp (i,j)).congr_of_eventuallyEq
  filter_upwards [da.continuousAt.eventually_ne (show a 0 ≠ 0 by rwa [zero])] with t ht
  exact congrFun (proj_square ht) (i,j)
end SmallHodge

-- AntiLinear
namespace SmallHodge
open Complex
open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem complex_smul_parts (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im z,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
variable {d : ℕ}
end SmallHodge

-- ProjectorComplex
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open scoped ComplexConjugate
variable {n d : ℕ} {z : HomVec n}

theorem action_right_I (A : HSpace n) (w : HomVec n) (i) :
    rightVec A (I • w) i = I * rightVec A w i := by
  unfold rightVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem action_left_I (A : HSpace n) (w : HomVec n) (j) :
    leftVec (I • w) A j = -I * leftVec w A j := by
  unfold leftVec
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.smul_apply,smul_eq_mul,star_def,map_mul,conj_I,mul_assoc]

theorem dproj_I (nz : z ≠ 0) (w : HomVec n) :
    fderiv ℝ projPt z (I • w) = I •
      (matDot (fderiv ℝ projPt z w) (projPt z) - matDot (projPt z) (fderiv ℝ projPt z w)) := by
  funext ⟨i,j⟩
  have hr : rightVec (fderiv ℝ projPt z (I • w)) z i = I * rightVec (fderiv ℝ projPt z w) z i := by
    rw [eq_sub_of_add_eq (dproj_right nz (I • w) i),eq_sub_of_add_eq (dproj_right nz w i),
        action_right_I,Pi.smul_apply,smul_eq_mul,mul_sub]
  have hl : leftVec z (fderiv ℝ projPt z (I • w)) j = -I * leftVec z (fderiv ℝ projPt z w) j := by
    rw [eq_sub_of_add_eq' (dproj_left nz (I • w) j),eq_sub_of_add_eq' (dproj_left nz w j),
      action_left_I,Pi.smul_apply,smul_eq_mul,star_def,map_mul,conj_I,mul_sub]
  rw [← dproj_square nz (I • w) i j,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      dot_rank_right,dot_rank_left,hr,hl,dot_rank_right,dot_rank_left]
  ring

def commutator (P : HSpace n) : HSpace n →ₗ[ℂ] HSpace n where
  toFun A := matDot A P - matDot P A
  map_add' A B := by
    funext ij
    simp only [Pi.add_apply,Pi.sub_apply,matDot,add_mul,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c A := by
    funext ij
    simp only [Pi.smul_apply,Pi.sub_apply,matDot,smul_eq_mul,RingHom.id_apply,mul_sub,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    · exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

def almostJ (P : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (I • (commutator P).toContinuousLinearMap).restrictScalars ℝ

def rotate (a : ℂ) (P : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  a.re • ContinuousLinearMap.id ℝ (HSpace n) + a.im • almostJ P

theorem in_coordinates {g : HChartSpace d → HomVec n} {u : HChartSpace d}
    (nz : g u ≠ 0) (dg : DifferentiableAt ℂ g u) (v : HChartSpace d) (a : ℂ) :
    rotate a (projPt (g u)) (fderiv ℝ (fun y => projPt (g y)) u v) =
      fderiv ℝ (fun y => projPt (g y)) u (a • v) := by
  let A := fderiv ℂ g u
  let B := fderiv ℝ projPt (g u)
  have chain : fderiv ℝ (fun y => projPt (g y)) u = B.comp (A.restrictScalars ℝ) :=
    (((proj_infty nz).differentiableAt (by simp)).hasFDerivAt.comp u
      (dg.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [chain]
  change a.re • B (A v) + a.im • almostJ (projPt (g u)) (B (A v)) = B (A (a • v))
  have h : almostJ (projPt (g u)) (B (A v)) = B (I • A v) := (dproj_I nz (A v)).symm
  rw [h,map_smul A,complex_smul_parts a (A v),map_add,map_smul B a.re,map_smul B a.im]
end SmallHodge

-- FrobeniusGrid
namespace SmallHodge.Spectral.Lattice.Frob
open OMA.S_wp_hodge_conjecture Matrix Complex
open scoped Matrix ComplexOrder
variable {n : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def arr : HSpace n →ₗ[ℂ] Square n where
  toFun A := Matrix.of fun i j => A (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inject : Function.Injective (arr (n := n)) :=
  fun _ _ h => funext fun ⟨i,j⟩ => congrArg (fun m => m i j) h

lemma arr_real (s : ℝ) (A : HSpace n) : arr (s • A) = s • arr A := rfl

lemma arr_J (P A : HSpace n) : arr (almostJ P A) =
    I • (arr A * arr P - arr P * arr A) := rfl

lemma arr_proj (z : HomVec n) : (arr (projPt z))ᴴ = arr (projPt z) := by
  ext i j
  change star (z j * star (z i) / (∑ k, z k * star (z k))) =
    z i * star (z j) / (∑ k, z k * star (z k))
  simp only [star_div₀,star_mul,star_star,star_sum]

def pair (A B : HSpace n) : ℝ := ((arr A)ᴴ * arr B).trace.re

lemma pair_sym (A B : HSpace n) : pair A B = pair B A := by
  have e := congrArg Complex.re (trace_conjTranspose ((arr A)ᴴ * arr B))
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,star_def,conj_re] at e
  exact e.symm

lemma pair_pos (A : HSpace n) (h : A ≠ 0) : 0 < pair A A := by
  have ne : arr A ≠ 0 := fun t => h (inject (t.trans (map_zero arr).symm))
  have pos : 0 < ((arr A)ᴴ * arr A).trace :=
    lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
      (Ne.symm (mt trace_conjTranspose_mul_self_eq_zero_iff.mp ne))
  exact (Complex.pos_iff.mp pos).1

def bil (n : ℕ) : HSpace n →ₗ[ℝ] HSpace n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ pair
    (by intros; simp only [pair,map_add,conjTranspose_add,add_mul,trace_add,add_re])
    (by intros; simp only [pair,arr_real,conjTranspose_smul,star_trivial,
      Matrix.smul_mul,trace_smul,smul_re])
    (by intros; simp only [pair,map_add,mul_add,trace_add,add_re])
    (by intros; simp only [pair,arr_real,Matrix.mul_smul,trace_smul,smul_re])

def metric (n : ℕ) : AmbientMetric (HSpace n) where
  B := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (bil n))
  sym := pair_sym
  pos := pair_pos

theorem metric_eq (A B : HSpace n) : (metric n).B A B = pair A B := rfl

lemma J_skew (z : HomVec n) (A B : HSpace n) :
    pair (almostJ (projPt z) A) B = -pair A (almostJ (projPt z) B) := by
  simp only [pair,arr_J,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,arr_proj,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,star_def,conj_I,neg_smul,neg_mul,trace_neg,neg_re]
  rw [sub_mul,mul_sub,trace_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_cycle (arr A)ᴴ (arr B) (arr (projPt z))]
end SmallHodge.Spectral.Lattice.Frob

-- TangentFactor
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SmallHodge
open scoped Topology ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → HSpace n} {x : E}

def LiftChart.param (A : LiftChart X d) (u : HChartSpace d) := projPt (A.g u)

theorem LiftChart.tangent_factor (A : LiftChart X d) (differ : DifferentiableAt ℝ r x)
    (near : ∀ᶠ y in 𝓝 x, r y ∈ X ∩ A.V) :
    ∃ L : E →L[ℝ] HChartSpace d,
      fderiv ℝ r x = (fderiv ℝ A.param (A.h (r x))).comp L := by
  have hx := near.self_of_nhds
  obtain ⟨hu,he⟩ := A.coordinate hx
  have fe : A.param (A.h (r x)) = r x := he
  have sm : ∀ᶠ z in 𝓝 (A.h (r x)), ContDiffAt ℝ ∞ A.param z :=
    eventually_of_mem (A.lift.1.mem_nhds hu) (fun _ hz => A.smooth hz)
  obtain ⟨g,reg,inv⟩ := smooth_left_inverse sm (A.inj _ hu)
  have eq : g (r x) = A.h (r x) := by
    have h : g (A.param (A.h (r x))) = A.h (r x) := inv.self_of_nhds
    rwa [fe] at h
  rw [fe] at reg
  have next : ∀ᶠ t in 𝓝[X ∩ A.V] (r x), g (A.param (A.h t)) = A.h t :=
    (A.cont _ hx).eventually inv
  have lim : Tendsto r (𝓝 x) (𝓝[X ∩ A.V] (r x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨differ.continuousAt,near⟩
  have agree : A.param ∘ (g ∘ r) =ᶠ[𝓝 x] r := by
    filter_upwards [near,lim.eventually next] with y h hy
    have a : A.param (A.h (r y)) = r y := (A.coordinate h).2
    rw [a] at hy
    exact (congrArg A.param hy).trans a
  have dg := (reg.self_of_nhds.differentiableAt (by simp)).comp x differ
  have da : DifferentiableAt ℝ A.param ((g ∘ r) x) := by
    rw [Function.comp_apply,eq]
    exact (A.smooth hu).differentiableAt (by simp)
  refine ⟨fderiv ℝ (g ∘ r) x,?_⟩
  rw [← agree.fderiv_eq,fderiv_comp x da dg,Function.comp_apply,eq]
end SupportDimension

-- ProjectorParallel
namespace SmallHodge.Spectral.Lattice.Frob
open OMA.S_wp_hodge_conjecture Matrix Complex SupportDimension
open scoped Matrix
variable {n d : ℕ} {X : Set (HSpace n)}

def OddAt (P A : HSpace n) : Prop := arr A * arr P + arr P * arr A = arr A

lemma odd_even {P A B : HSpace n} (a : OddAt P A) (b : OddAt P B) :
    arr A * arr B * arr P = arr P * (arr A * arr B) := by
  rw [mul_assoc,eq_sub_of_add_eq b, mul_sub,← mul_assoc,
    ← mul_assoc,eq_sub_of_add_eq' a,sub_mul]

lemma normal {P A B : HSpace n} (a : OddAt P A) (b : OddAt P B) :
    almostJ P (almostJ A B) = 0 := by
  apply inject
  rw [arr_J,arr_J,map_zero,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,
    odd_even a b,odd_even b a,sub_self,smul_zero]

lemma odd_param (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U) (v : HChartSpace d) :
    OddAt (A.param u) (fderiv ℝ A.param u v) := by
  have nz := (A.lift.2.2 u hu).1
  have dg := (A.lift.2.1 u hu).differentiableAt (A.lift.1.mem_nhds hu)
  have chain : fderiv ℝ A.param u =
      (fderiv ℝ projPt (A.g u)).comp ((fderiv ℂ A.g u).restrictScalars ℝ) :=
    (((proj_infty nz).differentiableAt (by simp)).hasFDerivAt.comp u
      (dg.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [chain]
  apply Matrix.ext
  intro i j
  exact dproj_square nz (fderiv ℂ A.g u v) i j

lemma J_param (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U) (v : HChartSpace d) :
    almostJ (A.param u) (fderiv ℝ A.param u v) = fderiv ℝ A.param u (I • v) := by
  have t := in_coordinates (A.lift.2.2 u hu).1
    ((A.lift.2.1 u hu).differentiableAt (A.lift.1.mem_nhds hu)) v I
  change I.re • fderiv ℝ A.param u v + I.im • almostJ (A.param u) (fderiv ℝ A.param u v) =
    fderiv ℝ A.param u (I • v) at t
  simpa only [I_re,I_im,zero_smul,one_smul,zero_add] using t

lemma J_sq (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U) (v : HChartSpace d) :
    almostJ (A.param u) (almostJ (A.param u) (fderiv ℝ A.param u v)) =
      -fderiv ℝ A.param u v := by
  rw [J_param A hu,J_param A hu,smul_smul,I_mul_I,neg_one_smul,map_neg]

lemma J_metric (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U)
    (v w : HChartSpace d) : pair (fderiv ℝ A.param u (I • v)) (fderiv ℝ A.param u (I • w)) =
      pair (fderiv ℝ A.param u v) (fderiv ℝ A.param u w) := by
  rw [← J_param A hu,← J_param A hu]
  have skew : ∀ a b, pair (almostJ (A.param u) a) b =
      -pair a (almostJ (A.param u) b) := J_skew (A.g u)
  rw [skew,J_sq A hu,← metric_eq,← metric_eq,map_neg,neg_neg]

theorem parallel (A : LiftChart X d) {u : HChartSpace d} (hu : u ∈ A.U)
    (v w t : HChartSpace d) :
    pair (almostJ (fderiv ℝ A.param u v) (fderiv ℝ A.param u w)) (fderiv ℝ A.param u t) = 0 := by
  let N := almostJ (fderiv ℝ A.param u v) (fderiv ℝ A.param u w)
  have e : almostJ (A.param u) N = 0 := normal (odd_param A hu v) (odd_param A hu w)
  have skew : ∀ a b, pair (almostJ (A.param u) a) b =
      -pair a (almostJ (A.param u) b) := J_skew (A.g u)
  have s := skew N (almostJ (A.param u) (fderiv ℝ A.param u t))
  rw [e,J_sq A hu,← metric_eq,← metric_eq,map_zero,
    map_neg,neg_neg] at s
  exact s.symm
end SmallHodge.Spectral.Lattice.Frob

-- SchmidtStep
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff ComplexConjugate
variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {R : Set D}

structure HermitianFamily (R : Set D) (H : Type) [NormedAddCommGroup H]
    [NormedSpace ℂ H] where
  B : D → H → H →ₗ[ℂ] ℂ
  sym : ∀ x ∈ R, ∀ v w, star (B x v w) = B x w v
  pos : ∀ x ∈ R, ∀ v, v ≠ 0 → 0 < (B x v v).re
  reg : ∀ x ∈ R, ∀ v w : D → H, ContDiffAt ℝ ∞ v x → ContDiffAt ℝ ∞ w x →
    ContDiffAt ℝ ∞ (fun y => B y (v y) (w y)) x

namespace HermitianFamily
variable (G : HermitianFamily R H) {x : D} {u v : D → H}

def scale (u : D → H) (x : D) : ℂ := ((Real.sqrt (G.B x (u x) (u x)).re)⁻¹ : ℝ)

def unit (u : D → H) (x : D) := G.scale u x • u x

def coeff (u v : D → H) (x : D) := G.B x (u x) (v x) / G.B x (u x) (u x)

def omitFirst (u v : D → H) (x : D) := v x - G.coeff u v x • u x

lemma diag (hx : x ∈ R) (a : H) : ((G.B x a a).re : ℂ) = G.B x a a := by
  have h := congrArg Complex.im (G.sym x hx a a)
  simp only [Complex.star_def,Complex.conj_im] at h
  apply Complex.ext
  · rfl
  rw [Complex.ofReal_im]
  linarith

lemma star_first (hx : x ∈ R) (a b : H) (t : ℂ) :
    G.B x (t • a) b = star t * G.B x a b := by
  rw [← G.sym x hx b _,map_smul,smul_eq_mul,star_mul,G.sym x hx b a,mul_comm]

lemma nz (hx : x ∈ R) {a : H} (e : a ≠ 0) : G.B x a a ≠ 0 := by
  rw [← G.diag hx]
  exact Complex.ofReal_ne_zero.mpr (G.pos x hx a e).ne'

lemma reg_unit (hx : x ∈ R) (s : ContDiffAt ℝ ∞ u x) (e : u x ≠ 0) :
    ContDiffAt ℝ ∞ (G.unit u) x := by
  have hp := G.pos x hx _ e
  have h := Complex.reCLM.contDiff.contDiffAt.comp x (G.reg _ hx u u s s)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((h.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne')).smul s

lemma normalized (hx : x ∈ R) (e : u x ≠ 0) :
    G.B x (G.unit u x) (G.unit u x) = 1 := by
  have pos := G.pos x hx _ e
  have t : (G.scale u x) ^ 2 * G.B x (u x) (u x) = 1 := by
    rw [scale,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt pos.le,
      Complex.ofReal_inv,G.diag hx,inv_mul_cancel₀ (G.nz hx e)]
  rw [unit,G.star_first hx,map_smul,smul_eq_mul,← mul_assoc,scale,Complex.star_def,
    Complex.conj_ofReal,← pow_two]
  exact t

lemma reg_tail (hx : x ∈ R) (s : ContDiffAt ℝ ∞ u x) (t : ContDiffAt ℝ ∞ v x) (e : u x ≠ 0) :
    ContDiffAt ℝ ∞ (G.omitFirst u v) x :=
  by
    unfold omitFirst coeff
    simp only [div_eq_mul_inv]
    exact t.sub (((G.reg _ hx u v s t).mul ((G.reg _ hx u u s s).inv (G.nz hx e))).smul s)

lemma perp_tail (hx : x ∈ R) (e : u x ≠ 0) :
    G.B x (u x) (G.omitFirst u v x) = 0 := by
  rw [omitFirst,map_sub,map_smul,smul_eq_mul,coeff,div_mul_cancel₀ _ (G.nz hx e),sub_self]

lemma tail_indep {m : ℕ} {p : Fin (m+1) → D → H}
    (h : LinearIndependent ℂ (fun i => p i x)) :
    LinearIndependent ℂ (fun i : Fin m => G.omitFirst (p 0) (p i.succ) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let a := ∑ j, c j * G.coeff (p 0) (p j.succ) x
  let b : Fin (m+1) → ℂ := Fin.cons (-a) c
  have t : ∑ j, b j • p j x = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [b,Fin.cons_zero,Fin.cons_succ,neg_smul,a,Finset.sum_smul]
    simp only [omitFirst,smul_sub,smul_smul,Finset.sum_sub_distrib] at hc
    rwa [add_comm,← sub_eq_add_neg]
  exact (Fintype.linearIndependent_iff.mp h) b t i.succ
end HermitianFamily
end SmallHodge.Spectral.Lattice

-- ChartMetric
namespace SmallHodge.Spectral.Lattice.Frob
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}

def complexify {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (l : H →L[ℝ] ℝ) : H →ₗ[ℂ] ℂ where
  toFun v := ⟨l v,-l (I • v)⟩
  map_add' a b := by apply Complex.ext <;> simp [smul_add,add_comm]
  map_smul' a v := by
    rw [smul_comm I a,complex_smul_parts a v,complex_smul_parts a (I • v),
      ← mul_smul,I_mul_I,neg_one_smul]
    apply Complex.ext <;>
      simp only [RingHom.id_apply,map_add,map_smul,map_neg,smul_eq_mul,mul_re,mul_im] <;> ring
variable (A : LiftChart X d)
def linear (x v : HChartSpace d) :=
  ((metric n).B (fderiv ℝ A.param x v)).comp (fderiv ℝ A.param x)

lemma linear_sym {x} (hx : x ∈ A.U) (v w) :
    linear A x v (I • w) = - linear A x w (I • v) := by
  change pair (fderiv ℝ A.param x v) (fderiv ℝ A.param x (I • w)) =
    -pair (fderiv ℝ A.param x w) (fderiv ℝ A.param x (I • v))
  rw [pair_sym,← J_param A hx,← J_param A hx]
  exact J_skew (A.g x) _ _

lemma linear_reg {x} (hx : x ∈ A.U) {v w : HChartSpace d → HChartSpace d}
    (s : ContDiffAt ℝ ∞ v x) (t : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun y => linear A y (v y) (w y)) x := by
  have D : ContDiffAt ℝ ∞ (fderiv ℝ A.param) x :=
    (show ContDiffAt ℝ ∞ A.param x from A.smooth hx).fderiv_right (by simp)
  exact ((metric n).B.contDiff.contDiffAt.comp x (D.clm_apply s)).clm_apply (D.clm_apply t)

def hermitian : HermitianFamily A.U (HChartSpace d) where
  B x v := complexify (linear A x v)
  sym x hx v w := by
    apply Complex.ext
    · exact pair_sym _ _
    change - -linear A x v (I • w) = -linear A x w (I • v)
    rw [neg_neg,linear_sym A hx]
  pos x hx v h := (metric n).pos _ (fun e => h
    (A.inj _ hx (e.trans (map_zero (fderiv ℝ A.param x)).symm)))
  reg x hx v w s t := by
    have r := linear_reg A hx s t
    have i := linear_reg A hx s ((contDiffAt_const (c := I)).smul t)
    let a := fun y => linear A y (v y) (w y)
    let b := fun y => -linear A y (v y) (I • w y)
    have e : (fun y => complexify (linear A y (v y)) (w y)) =
        (fun y => (a y : ℂ) + (b y : ℂ) * I) := by
      funext y
      exact (Complex.re_add_im _).symm
    rw [e]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x r).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x i.neg).mul contDiffAt_const)
end SmallHodge.Spectral.Lattice.Frob

-- SmoothSchmidt
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff ComplexConjugate
variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {R : Set D}

namespace HermitianFamily
variable (G : HermitianFamily R H)

theorem frame (m : ℕ) (p : Fin m → D → H) (W : D → Submodule ℂ H)
    (s : ∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (p i) x)
    (h : ∀ x ∈ R, LinearIndependent ℂ (fun i => p i x))
    (w : ∀ x ∈ R, ∀ i, p i x ∈ W x) :
    ∃ e : Fin m → D → H,
      (∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (e i) x) ∧
      (∀ x ∈ R, ∀ i, e i x ∈ W x) ∧
      (∀ x ∈ R, ∀ i j, G.B x (e i x) (e j x) = if i = j then 1 else 0) := by
  induction m generalizing W with
  | zero =>
    exact ⟨p,s,w,fun _ _ i => Fin.elim0 i⟩
  | succ m ih =>
    let a := p 0
    let b := fun i : Fin m => G.omitFirst a (p i.succ)
    let U := fun x => W x ⊓ LinearMap.ker (G.B x (a x))
    have nz : ∀ x ∈ R, a x ≠ 0 := fun x hx => (h x hx).ne_zero 0
    have sb : ∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (b i) x :=
      fun x hx i => G.reg_tail hx (s _ hx _) (s _ hx _) (nz x hx)
    have ib : ∀ x ∈ R, LinearIndependent ℂ (fun i => b i x) :=
      fun _ hx => G.tail_indep (h _ hx)
    have wb : ∀ x ∈ R, ∀ i, b i x ∈ U x := by
      intro x hx i
      exact ⟨(W x).sub_mem (w x hx i.succ) ((W x).smul_mem _ (w x hx 0)),
        LinearMap.mem_ker.mpr (G.perp_tail hx (nz x hx))⟩
    obtain ⟨t,st,wt,tt⟩ := ih b U sb ib wb
    have cross : ∀ x ∈ R, ∀ i, G.B x (G.unit a x) (t i x) = 0 := by
      intro x hx i
      have k : G.B x (a x) (t i x) = 0 := (wt _ hx i).2
      rw [unit,G.star_first hx,k,mul_zero]
    refine ⟨Fin.cons (G.unit a) t,?_,?_,?_⟩
    · intro x hx i
      cases i using Fin.cases with
      | zero => exact G.reg_unit hx (s _ hx _) (nz x hx)
      | succ j => exact st x hx j
    · intro x hx i
      cases i using Fin.cases with
      | zero => exact (W x).smul_mem _ (w x hx 0)
      | succ j => exact (wt _ hx j).1
    · intro x hx i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simpa using G.normalized hx (u := a) (nz x hx)
        | succ j => simpa [Ne.symm (Fin.succ_ne_zero j)] using cross x hx j
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [← G.sym x hx]
          simp [cross x hx]
        | succ j => simpa using tt x hx i j

theorem standard (m : ℕ) (F : HermitianFamily R (Fin m → ℂ)) :
    ∃ e : Fin m → D → (Fin m → ℂ),
      (∀ x ∈ R, ∀ i, ContDiffAt ℝ ∞ (e i) x) ∧
      (∀ x ∈ R, ∀ i j, F.B x (e i x) (e j x) = if i = j then 1 else 0) := by
  obtain ⟨e,s,_,h⟩ := F.frame m (fun i _ => Pi.basisFun ℂ (Fin m) i) (fun _ => ⊤)
    (fun _ _ _ => contDiffAt_const) (fun _ _ => (Pi.basisFun ℂ (Fin m)).linearIndependent)
    (fun _ _ _ => Submodule.mem_top)
  exact ⟨e,s,h⟩
end HermitianFamily
end SmallHodge.Spectral.Lattice

-- KahlerSymbols
namespace SmallHodge.Exterior
open Matrix
open scoped Matrix
variable {ι Y : Type} [LinearOrder ι] [Fintype ι] [Fintype Y]

structure Planes (Y ι : Type) where
  indices : Y ⊕ Y ≃ ι

namespace Planes
variable (P : Planes Y ι)
def left (y : Y) := P.indices (Sum.inl y)
def right (y : Y) := P.indices (Sum.inr y)
def lower (q : ℕ) := ∑ y, plane q (P.left y) (P.right y)

def Related (a b : ι → ℂ) : Prop := ∀ y,
  b (P.left y) = star (a (P.right y)) ∧ b (P.right y) = -star (a (P.left y))
variable {P} {a b : ι → ℂ}

theorem pairs (h : P.Related a b) (q : ℕ) :
    (∑ y, (b (P.left y) • contract q (P.right y) -
            b (P.right y) • contract q (P.left y))) = (raise q a)ᴴ := by
  rw [drop_star,drop,← P.indices.sum_comp,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [(h y).1,(h y).2,neg_smul,sub_neg_eq_add]
  exact add_comm _ _

theorem bottom (h : P.Related a b) :
    P.lower 0 * raise 1 b = (raise 0 a)ᴴ := by
  rw [← pairs h,lower,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun y _ => start b (P.left y) (P.right y)

theorem commutator (h : P.Related a b) (q : ℕ) :
    P.lower (q+1) * raise (q+2) b - raise q b * P.lower q = (raise (q+1) a)ᴴ := by
  rw [← pairs h,lower,lower,Matrix.sum_mul,Matrix.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => next q b (P.left y) (P.right y)
end Planes
end SmallHodge.Exterior

-- UnitaryChart
namespace SmallHodge.Spectral.Lattice
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open SmallHodge.Exterior
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}

def paired (d : ℕ) : Planes (Fin d) (Fin (2*d)) :=
  ⟨finSumFinEquiv.trans (finCongr (two_mul d).symm)⟩

structure UnitaryChart (A : LiftChart X d) where
  e : Fin (2*d) → HChartSpace d → HChartSpace d
  reg : ∀ x ∈ A.U, ∀ i, ContDiffAt ℝ ∞ (e i) x
  pair : ∀ i x, e ((paired d).right i) x = I • e ((paired d).left i) x
  orth : ∀ x ∈ A.U, ∀ i j,
    Frob.linear A x (e i x) (e j x) = if i = j then 1 else 0

namespace UnitaryChart

theorem exists_frame (A : LiftChart X d) : Nonempty (UnitaryChart A) := by
  let p := (paired d).indices
  obtain ⟨w,s,g⟩ := HermitianFamily.standard d (Frob.hermitian A)
  let u : Fin d ⊕ Fin d → HChartSpace d → HChartSpace d :=
    Sum.elim w (fun i y => I • w i y)
  have real (x) (hx : x ∈ A.U) (i j) :
      Frob.linear A x (w i x) (w j x) = if i = j then 1 else 0 := by
    have h := congrArg Complex.re (g x hx i j)
    split_ifs at * <;> exact h
  have cross (x) (hx : x ∈ A.U) (i j) :
      Frob.linear A x (w i x) (I • w j x) = 0 := by
    have h := congrArg Complex.im (g x hx i j)
    have h' : -Frob.linear A x (w i x) (I • w j x) = 0 := by
      split_ifs at h <;> exact h
    exact neg_eq_zero.mp h'
  refine ⟨⟨u ∘ p.symm,?_,?_,?_⟩⟩
  · intro x hx i
    obtain ⟨j,rfl⟩ := p.surjective i
    rw [Function.comp_apply,p.symm_apply_apply]
    cases j with
    | inl j => exact s _ hx j
    | inr j => exact (contDiffAt_const (c := I)).smul (s _ hx j)
  · intro i x
    change u (p.symm (p (Sum.inr i))) x = I • u (p.symm (p (Sum.inl i))) x
    rw [p.symm_apply_apply,p.symm_apply_apply]
    rfl
  · intro x hx i j
    obtain ⟨i,rfl⟩ := p.surjective i
    obtain ⟨j,rfl⟩ := p.surjective j
    simp only [Function.comp_apply,p.symm_apply_apply,p.injective.eq_iff]
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [u] using real x hx i j
      | inr j => simpa [u] using cross x hx i j
    | inr i =>
      cases j with
      | inl j =>
        simp only [reduceCtorEq,if_false]
        exact (Frob.pair_sym _ _).trans (cross x hx j i)
      | inr j =>
        simp only [Sum.inr.injEq]
        exact (Frob.J_metric A hx (w i x) (w j x)).trans (real x hx i j)
end UnitaryChart
end SmallHodge.Spectral.Lattice

-- GermSmooth
namespace SmallHodge
open Set Filter
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_extension {x : E} {f : E → F}
    (reg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨d,pos,sub⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp reg
  let c : ContDiffBump (toEuclidean x) :=
    ⟨d/2,d,half_pos pos,half_lt_self pos⟩
  let g := fun y => c (toEuclidean y) • f y
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ Euclidean.closedBall x d
    · have cc : ContDiff ℝ ∞ (fun z => c (toEuclidean z)) :=
        c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
      exact cc.contDiffAt.smul (sub hy)
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [Euclidean.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      have h : d ≤ dist (toEuclidean z) (toEuclidean x) :=
        (lt_of_not_ge (show z ∉ Euclidean.closedBall x d from hz)).le
      simp [g,c.zero_of_le_dist h]
  · filter_upwards [Euclidean.ball_mem_nhds (x := x) (half_pos pos)] with y hy
    have one : c (toEuclidean y) = 1 :=
      c.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [g,one]
end SmallHodge

-- ProjectiveGerm
namespace SmallHodge.Spectral.Lattice
open Set Filter SupportDimension OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}

structure Germ (X : Set (HSpace n)) (d : ℕ) (x : HSpace n) where
  chart : LiftChart X d
  u : HChartSpace d
  F : HChartSpace d → HSpace n
  G : HSpace n → HChartSpace d
  sF : ContDiff ℝ ∞ F
  sG : ContDiff ℝ ∞ G
  at_center : F u = x
  local_model : ∀ᶠ v in 𝓝 u, v ∈ chart.U ∧ F v = chart.param v ∧ G (F v) = v ∧
    ∀ᶠ z in 𝓝 (F v), z ∈ X → F (G z) = z

theorem projective_germ (ch : HasCharts X d) (x : HSpace n) (hx : x ∈ X) :
    Nonempty (Germ X d x) := by
  obtain ⟨A,hA⟩ := ch x hx
  obtain ⟨hu,he⟩ := A.coordinate ⟨hx,hA⟩
  have loc : ∀ᶠ u in 𝓝 (A.h x), ContDiffAt ℝ ∞ A.param u :=
    eventually_of_mem (A.lift.1.mem_nhds hu) fun _ h => A.smooth h
  have e : A.param (A.h x) = x := he
  obtain ⟨g,dg,eg⟩ := smooth_left_inverse loc (A.inj _ hu)
  obtain ⟨F,sF,eF⟩ := smooth_extension loc
  obtain ⟨G,sG,eG⟩ := smooth_extension dg
  have ret : ∀ᶠ v in 𝓝 (A.h x), G (F v) = v := by
    filter_upwards [eF,loc.self_of_nhds.continuousAt.eventually eG,eg] with v h₁ h₂ h₃
    rw [h₁,h₂,h₃]
  have right : ∀ᶠ z in 𝓝 x, z ∈ X → F (G z) = z := by
    have hit := (A.cont x (show x ∈ X ∩ A.V from ⟨hx,hA⟩)).eventually (eF.and ret)
    rw [eventually_nhdsWithin_iff] at hit
    filter_upwards [hit,A.op.mem_nhds hA] with z hz vz
    intro xz
    obtain ⟨eq,inv⟩ := hz ⟨xz,vz⟩
    have h : F (A.h z) = z := eq.trans (A.coordinate ⟨xz,vz⟩).2
    rw [h] at inv
    rw [inv,h]
  have eq : F (A.h x) = x := eF.eq_of_nhds.trans e
  refine ⟨⟨A,A.h x,F,G,sF,sG,eq,?_⟩⟩
  have near : ∀ᶠ z in 𝓝 (F (A.h x)), ∀ᶠ w in 𝓝 z, w ∈ X → F (G w) = w := by
    rw [eq]
    exact eventually_eventually_nhds.mpr right
  exact (A.lift.1.eventually_mem hu).and
    (eF.and (ret.and (sF.continuous.continuousAt.eventually near)))

def realChart (d : ℕ) : V (2*d) ≃L[ℝ] HChartSpace d := by
  apply ContinuousLinearEquiv.ofFinrankEq
  rw [finrank_real_of_complex (HChartSpace d),Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin,Fintype.card_fin]
end SmallHodge.Spectral.Lattice

-- ProjectiveGrid
namespace SmallHodge.Spectral.Lattice
open Set Metric Filter SupportDimension OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}

structure Zoom (d : ℕ) where
  u : HChartSpace d
  r : ℝ
  pos : 0 < r

namespace Zoom
variable (Z : Zoom d)

def toChart (v : V (2*d)) := Z.u + realChart d (Z.r • (v-mid (2*d)))
def realCoord (z : HChartSpace d) := mid (2*d) + Z.r⁻¹ • (realChart d).symm (z-Z.u)

lemma left (v) : Z.realCoord (Z.toChart v) = v := by
  simp [realCoord,toChart,inv_smul_smul₀ Z.pos.ne']
lemma right (z) : Z.toChart (Z.realCoord z) = z := by
  simp [realCoord,toChart,smul_inv_smul₀ Z.pos.ne']
lemma center : Z.toChart (mid (2*d)) = Z.u := by simp [toChart]

lemma smooth : ContDiff ℝ ∞ Z.toChart :=
  by unfold toChart; fun_prop

lemma inv_smooth : ContDiff ℝ ∞ Z.realCoord :=
  by unfold realCoord; fun_prop

theorem small (u : HChartSpace d) (p : HChartSpace d → Prop) (hp : ∀ᶠ z in 𝓝 u, p z) :
    ∃ W : Zoom d, W.u = u ∧ ∀ v ∈ room (2*d), p (W.toChart v) := by
  have near : ∀ᶠ v in 𝓝 (0 : V (2*d)), p (u + realChart d v) := by
    have F : Continuous (fun v => u + realChart d v) := by fun_prop
    exact F.continuousAt.eventually (by simpa)
  obtain ⟨ε,he,h⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨⟨u,ε/3,by positivity⟩,rfl,fun v hv => ?_⟩
  apply h
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have l : ‖v-mid (2*d)‖ < 2 := by rw [← dist_eq_norm];exact hv
  nlinarith
end Zoom

structure ProjectiveGrid (X : Set (HSpace n)) (d : ℕ) where
  grid : Grid X (2*d)
  chart : LiftChart X d
  zoom : Zoom d
  inside : MapsTo zoom.toChart (room (2*d)) chart.U
  model : ∀ v ∈ room (2*d), grid.F v = chart.param (zoom.toChart v)

theorem grid_around (ch : HasCharts X d) (x : HSpace n) (hx : x ∈ X) :
    ∃ A : ProjectiveGrid X d, A.grid.F (mid (2*d)) = x := by
  obtain ⟨g⟩ := projective_germ ch x hx
  obtain ⟨W,e,h⟩ := Zoom.small _ _ g.local_model
  let A : Grid X (2*d) := {
    F := g.F ∘ W.toChart
    G := W.realCoord ∘ g.G
    regF := g.sF.comp W.smooth
    regG := W.inv_smooth.comp g.sG
    lands := by
      intro v hv
      rw [Function.comp_apply,(h v hv).2.1]
      exact (g.chart.lift.2.2 _ (h v hv).1).2
    coord := by
      intro v hv
      rw [Function.comp_apply,Function.comp_apply,(h v hv).2.2.1,W.left]
    near := by
      intro v hv
      filter_upwards [(h v hv).2.2.2] with z hz
      simp only [Function.comp_apply,W.right]
      exact hz }
  refine ⟨⟨A,g.chart,W,fun _ hv => (h _ hv).1,fun v hv => (h v hv).2.1⟩,?_⟩
  change g.F (W.toChart (mid (2*d))) = x
  rw [W.center,e,g.at_center]
end SmallHodge.Spectral.Lattice

-- GridUnitaryFrame
namespace SmallHodge.Spectral.Lattice
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open SmallHodge.Exterior
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
open Filter Metric
open scoped Topology

lemma Zoom.deriv (Z : Zoom d) (v : V (2*d)) (a : HChartSpace d) :
    fderiv ℝ Z.toChart v (fderiv ℝ Z.realCoord (Z.toChart v) a) = a := by
  have t : Z.toChart ∘ Z.realCoord = id := funext Z.right
  have h := congrArg (fun f => fderiv ℝ f (Z.toChart v)) t
  rw [fderiv_comp _
    (Z.smooth.differentiable (by simp) _) (Z.inv_smooth.differentiable (by simp) _),
    Z.left, fderiv_id] at h
  exact congrArg (fun f => f a) h

namespace ProjectiveGrid
variable (A : ProjectiveGrid X d)

lemma model_deriv {x} (hx : x ∈ room (2*d)) (v : V (2*d)) :
    fderiv ℝ A.grid.F x v =
      fderiv ℝ A.chart.param (A.zoom.toChart x) (fderiv ℝ A.zoom.toChart x v) := by
  have e : A.grid.F =ᶠ[𝓝 x] A.chart.param ∘ A.zoom.toChart :=
    (isOpen_ball.eventually_mem hx).mono A.model
  have diff : DifferentiableAt ℝ A.chart.param (A.zoom.toChart x) :=
    (A.chart.smooth (A.inside hx)).differentiableAt (by simp)
  rw [e.fderiv_eq,fderiv_comp _ diff
    (A.zoom.smooth.differentiable (by simp) _)]
  rfl

def chosen : UnitaryChart A.chart := Classical.choice (UnitaryChart.exists_frame _)

def frameVec (i : Fin (2*d)) (x : V (2*d)) :=
  fderiv ℝ A.zoom.realCoord (A.zoom.toChart x) (A.chosen.e i (A.zoom.toChart x))

lemma into_chart {x} (hx : x ∈ room (2*d)) (i) :
    fderiv ℝ A.grid.F x (A.frameVec i x) =
      fderiv ℝ A.chart.param (A.zoom.toChart x) (A.chosen.e i (A.zoom.toChart x)) := by
  rw [A.model_deriv hx,frameVec,A.zoom.deriv]

def frame : GridFrame A.grid (Frob.metric n) where
  w := A.frameVec
  reg i x hx :=
    ((A.zoom.inv_smooth.fderiv_right (m := ∞) (by simp)).comp A.zoom.smooth).contDiffAt.clm_apply
      ((A.chosen.reg _ (A.inside hx) i).comp _ A.zoom.smooth.contDiffAt)
  orth x hx i j := by
    rw [A.into_chart hx,A.into_chart hx]
    exact A.chosen.orth _ (A.inside hx) i j

lemma tangent {x} (hx : x ∈ room (2*d)) (i) :
    A.frame.tangent i x =
      fderiv ℝ A.chart.param (A.zoom.toChart x) (A.chosen.e i (A.zoom.toChart x)) :=
  A.into_chart hx i

lemma J_left {x} (hx : x ∈ room (2*d)) (i) :
    almostJ (A.grid.F x) (A.frame.tangent ((paired d).left i) x) =
      A.frame.tangent ((paired d).right i) x := by
  rw [A.model _ hx,A.tangent hx,A.tangent hx,Frob.J_param _ (A.inside hx),A.chosen.pair]

lemma J_right {x} (hx : x ∈ room (2*d)) (i) :
    almostJ (A.grid.F x) (A.frame.tangent ((paired d).right i) x) =
      -A.frame.tangent ((paired d).left i) x := by
  rw [← A.J_left hx,A.model _ hx,A.tangent hx,Frob.J_sq _ (A.inside hx)]

lemma J_normal {x} (hx : x ∈ room (2*d)) (v : V (2*d)) (i j) :
    (Frob.metric n).B (almostJ (fderiv ℝ A.grid.F x v) (A.frame.tangent i x))
      (A.frame.tangent j x) = 0 := by
  rw [A.model_deriv hx,A.tangent hx,A.tangent hx]
  exact Frob.parallel A.chart (A.inside hx) _ _ _
end ProjectiveGrid
end SmallHodge.Spectral.Lattice

-- GridPairContraction
namespace SmallHodge.Spectral.Lattice
open OMA.S_wp_hodge_conjecture SupportDimension Complex
open SmallHodge.Exterior
open scoped ContDiff
variable {n d : ℕ} {X : Set (HSpace n)}
open Filter Metric
open scoped Topology
variable {q : ℕ}
open GridFrame

namespace ProjectiveGrid
variable (A B : ProjectiveGrid X d) (f : HSpace n [⋀^Fin (q+2)]→L[ℝ] ℂ)

def pairLower (x : V (2*d)) : HSpace n [⋀^Fin q]→L[ℝ] ℂ :=
  ∑ j, twice f (A.frame.tangent ((paired d).left j) x)
    (A.frame.tangent ((paired d).right j) x)

lemma paired_trace {x} (hx : x ∈ room (2*d)) :
    (∑ i, twice f (A.frame.tangent i x) (almostJ (A.grid.F x) (A.frame.tangent i x))) =
      A.pairLower f x + A.pairLower f x := by
  rw [← (paired d).indices.sum_comp,Fintype.sum_sum_type]
  unfold pairLower
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun j _ => congrArg _ (A.J_left hx j)
  apply Finset.sum_congr rfl
  intro j _
  change twice f (A.frame.tangent ((paired d).right j) x)
    (almostJ (A.grid.F x) (A.frame.tangent ((paired d).right j) x)) = _
  rw [A.J_right hx,map_neg,twist_swap,neg_neg]

lemma lower_overlap {x y} (hx : x ∈ room (2*d)) (hy : y ∈ room (2*d))
    (e : B.grid.F y = A.grid.F x) : A.pairLower f x = B.pairLower f y := by
  have h := A.frame.trace_move B.frame hx hy e (twice f) (almostJ (A.grid.F x))
  rw [A.paired_trace f hx,← e,B.paired_trace f hy] at h
  apply ContinuousAlternatingMap.ext
  intro v
  have k := DFunLike.congr_fun h v
  change A.pairLower f x v + A.pairLower f x v = B.pairLower f y v + B.pairLower f y v at k
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (by rw [two_mul,two_mul,k])
end ProjectiveGrid
end SmallHodge.Spectral.Lattice

-- JointFamily
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff
variable {d : ℕ} {F G : Family d}

def slice (F : Family d) (p : Parameter d) (x : V d) := F (p,x)
def dFamily (i : Fin d) (F : Family d) (u : Parameter d × V d) :=
  D i (slice F u.1) u.2
def Periodic {A : Type} (a : V d → A) : Prop := ∀ x y, torus x = torus y → a x = a y

structure Joint (F : Family d) : Prop where
  smooth : ContDiff ℝ ∞ F
  periodic : ∀ p, Periodic (slice F p)

namespace Joint

lemma eval (h : Joint F) (p : Parameter d) : ContDiff ℝ ∞ (slice F p) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma deriv (h : Joint F) (i : Fin d) : Joint (dFamily i F) := by
  refine ⟨?_,fun p => d_periodic (h.periodic p) i⟩
  have sm : ContDiff ℝ ∞ (Function.uncurry (fun u : Parameter d × V d => slice F u.1)) := by
    exact h.smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have e : ContDiff ℝ ∞ (fun u : Parameter d × V d => fderiv ℝ (slice F u.1) u.2) :=
    ContDiff.fderiv (f := fun u : Parameter d × V d => slice F u.1) sm contDiff_snd (by simp)
  exact contDiff_const.mul (e.clm_apply contDiff_const)

lemma add (a : Joint F) (b : Joint G) : Joint (fun u => F u + G u) :=
  ⟨a.smooth.add b.smooth,fun p x y e => congrArg₂ (·+·) (a.periodic p x y e) (b.periodic p x y e)⟩

lemma sub (a : Joint F) (b : Joint G) : Joint (fun u => F u - G u) :=
  ⟨a.smooth.sub b.smooth,fun p x y e => congrArg₂ (·-·) (a.periodic p x y e) (b.periodic p x y e)⟩

lemma mul (a : Joint F) (b : Joint G) : Joint (fun u => F u * G u) :=
  ⟨a.smooth.mul b.smooth,fun p x y e => congrArg₂ (·*·) (a.periodic p x y e) (b.periodic p x y e)⟩

lemma const (z : ℂ) : Joint (d := d) (fun _ => z) :=
  ⟨contDiff_const,fun _ _ _ _ => rfl⟩

lemma variable_only (f : V d → ℂ) (h : ContDiff ℝ ∞ f) (p : Periodic f) :
    Joint (fun u => f u.2) := ⟨h.comp contDiff_snd,fun _ => p⟩

lemma variable_real (f : V d → ℝ) (h : ContDiff ℝ ∞ f) (p : Periodic f) :
    Joint (fun u => (f u.2:ℂ)) :=
  variable_only _ (Complex.ofRealCLM.contDiff.comp h) (fun x y e => congrArg Complex.ofRealCLM (p x y e))

lemma parameter (f : Parameter d → ℂ) (h : ContDiff ℝ ∞ f) :
    Joint (fun u => f u.1) := ⟨h.comp contDiff_fst,fun _ _ _ _ => rfl⟩

lemma sum {I : Type} [Fintype I] {g : I → Family d}
    (h : ∀ i, Joint (g i)) : Joint (fun u => ∑ i, g i u) := by
  refine ⟨ContDiff.sum (fun i _ => (h i).smooth),?_⟩
  exact fun p x y e => Finset.sum_congr rfl fun i _ => (h i).periodic p x y e
end Joint
end SmallHodge.Spectral.Lattice

-- WaveExpansion
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff
variable {d : ℕ} {a : V d → ℂ}

def oscillate (k : Z d) (a : V d → ℂ) (x : V d) := wave k x * a x
def τ (p : Parameter d) : ℂ := (p.1 : ℂ)
def θ (p : Parameter d) (i : Fin d) : ℂ := (p.2 i : ℂ)
def packet (k : Z d) (z : ℂ) (a : V d → ℂ) (x : V d) :=
  z * τ (normalize k)^2 * oscillate k a x

lemma norm_freq (k : Z d) (i : Fin d) :
    θ (normalize k) i = τ (normalize k) * (k i:ℂ) := by
  simp [τ,θ,normalize,vec]

lemma oscillate_smooth (k : Z d) (h : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (oscillate k a) := (wave_smooth k).mul h

lemma oscillate_D (k : Z d) (h : ContDiff ℝ ∞ a) (i : Fin d) :
    D i (oscillate k a) = oscillate k (fun x => (k i:ℂ) * a x + D i a x) := by
  funext x
  unfold oscillate
  rw [d_mul (wave_smooth k) h,wave_d]
  ring

lemma oscillate_DD (k : Z d) (h : ContDiff ℝ ∞ a) (i j : Fin d) (x : V d) :
    D i (D j (oscillate k a)) x =
      wave k x * ((k i:ℂ) * (k j:ℂ) * a x + (k j:ℂ)*D i a x +
        (k i:ℂ)*D j a x + D i (D j a) x) := by
  have s := d_smooth h j
  have b : ContDiff ℝ ∞ (fun y => (k j:ℂ)*a y) := contDiff_const.mul h
  rw [oscillate_D k h,oscillate_D k (b.add s),oscillate,
    d_add b s,d_const_mul h]
  ring

def first (p : Parameter d) (a : V d → ℂ) (i : Fin d) (x : V d) :=
  θ p i * a x + τ p * D i a x

def lower (p : Parameter d) (a : V d → ℂ) (i j : Fin d) (x : V d) :=
  θ p i * D j a x + θ p j * D i a x + τ p * D i (D j a) x

lemma packet_D (k : Z d) (z : ℂ) (h : ContDiff ℝ ∞ a) (i : Fin d) (x : V d) :
    D i (packet k z a) x =
      z * wave k x * (τ (normalize k) * first (normalize k) a i x) := by
  unfold packet
  rw [d_const_mul (oscillate_smooth k h),oscillate_D k h,oscillate,first,norm_freq]
  ring

lemma packet_DD (k : Z d) (z : ℂ) (h : ContDiff ℝ ∞ a) (i j : Fin d) (x : V d) :
    D i (D j (packet k z a)) x =
      z * wave k x * (θ (normalize k) i * θ (normalize k) j * a x +
        τ (normalize k) * lower (normalize k) a i j x) := by
  have e : D j (packet k z a) =
      fun y => z*τ (normalize k)^2 * D j (oscillate k a) y :=
    funext fun y => d_const_mul (oscillate_smooth k h) _ j y
  rw [e,d_const_mul (d_smooth (oscillate_smooth k h) j),oscillate_DD k h,lower]
  simp only [norm_freq]
  ring
end SmallHodge.Spectral.Lattice

-- LocalOperator
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff
variable {d : ℕ}

structure LowerOrder (d : ℕ) where
  b : Fin d → V d → ℂ
  c : V d → ℂ
  sm_b : ∀ i, ContDiff ℝ ∞ (b i)
  sm_c : ContDiff ℝ ∞ c
  per_b : ∀ i, ∀ x y, torus x = torus y → b i x = b i y
  per_c : ∀ x y, torus x = torus y → c x = c y

def second (G : Principal d) (f : V d → ℂ) (x : V d) :=
  ∑ i, ∑ j, (G.g i j x:ℂ) * D i (D j f) x

def entry (G : Principal d) (B : LowerOrder d) (e : ℂ) (f : V d → ℂ) (x : V d) :=
  e * second G f x + (∑ i, B.b i x * D i f x) + B.c x * f x

def remainder₂ (G : Principal d) (p : Parameter d) (a : V d → ℂ) (x : V d) :=
  ∑ i, ∑ j, (G.g i j x:ℂ) * lower p a i j x

def remainder₁ (B : LowerOrder d) (p : Parameter d) (a : V d → ℂ) (x : V d) :=
  ∑ i, B.b i x * first p a i x

def residual (G : Principal d) (B : LowerOrder d) (e : ℂ)
    (p : Parameter d) (a : V d → ℂ) (x : V d) :=
  e * (τ p * a x - remainder₂ G p a x) - remainder₁ B p a x - τ p * B.c x * a x

lemma second_packet (G : Principal d) (k : Z d) (z : ℂ)
    {a : V d → ℂ} (h : ContDiff ℝ ∞ a) (x : V d) :
    second G (packet k z a) x = z * wave k x *
      ((quadratic G.g x (normalize k).2:ℂ) * a x +
        τ (normalize k)*remainder₂ G (normalize k) a x) := by
  unfold second quadratic remainder₂
  simp only [packet_DD k z h,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  unfold θ
  ring

lemma first_packet (B : LowerOrder d) (k : Z d) (z : ℂ)
    {a : V d → ℂ} (h : ContDiff ℝ ∞ a) (x : V d) :
    (∑ i, B.b i x * D i (packet k z a) x) =
      z * wave k x * (τ (normalize k)*remainder₁ B (normalize k) a x) := by
  simp only [remainder₁,packet_D k z h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem entry_packet (G : Principal d) (B : LowerOrder d) (e : ℂ)
    (k : Z d) (z : ℂ) {a : V d → ℂ} (h : ContDiff ℝ ∞ a)
    (χ : V d → ℂ)
    (principal : ∀ x, ((normalize k).1 ^ 2 + quadratic G.g x (normalize k).2) • a x = χ x)
    (x : V d) :
    entry G B e (packet k z a) x =
      z * wave k x * (e * χ x - τ (normalize k) * residual G B e (normalize k) a x) := by
  rw [entry,second_packet G k z h,first_packet B k z h,
    residual,← principal,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_pow,packet,oscillate]
  unfold τ
  ring
end SmallHodge.Spectral.Lattice

-- JointResidual
namespace SmallHodge.Spectral.Lattice
open scoped ContDiff
variable {d : ℕ} {F : Family d}

def residualFamily (G : Principal d) (B : LowerOrder d) (e : ℂ) (F : Family d) : Family d :=
  fun u => residual G B e u.1 (slice F u.1) u.2

lemma joint_tau : Joint (d := d) (fun u => τ u.1) :=
  Joint.parameter τ (Complex.ofRealCLM.contDiff.comp contDiff_fst)

lemma joint_theta (i : Fin d) : Joint (fun u => θ u.1 i) :=
  Joint.parameter (fun p => θ p i) (Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun p : Parameter d => p.2 i) by fun_prop))

lemma Joint.first (h : Joint F) (i : Fin d) :
    Joint (fun u => Lattice.first u.1 (slice F u.1) i u.2) :=
  ((joint_theta i).mul h).add (joint_tau.mul (h.deriv i))

lemma Joint.lower (h : Joint F) (i j : Fin d) :
    Joint (fun u => Lattice.lower u.1 (slice F u.1) i j u.2) :=
  (((joint_theta i).mul (h.deriv j)).add ((joint_theta j).mul (h.deriv i))).add
    (joint_tau.mul ((h.deriv j).deriv i))

lemma Joint.rem₂ (h : Joint F) (G : Principal d) :
    Joint (fun u => remainder₂ G u.1 (slice F u.1) u.2) := by
  unfold remainder₂
  exact Joint.sum fun i => Joint.sum fun j =>
    (Joint.variable_real (G.g i j) (G.smooth i j) (G.periodic i j)).mul (h.lower i j)

lemma Joint.rem₁ (h : Joint F) (B : LowerOrder d) :
    Joint (fun u => remainder₁ B u.1 (slice F u.1) u.2) := by
  unfold remainder₁
  exact Joint.sum fun i => (Joint.variable_only _ (B.sm_b i) (B.per_b i)).mul (h.first i)

theorem Joint.residual (h : Joint F) (G : Principal d) (B : LowerOrder d) (e : ℂ) :
    Joint (residualFamily G B e F) :=
  (((Joint.const e).mul ((joint_tau.mul h).sub (h.rem₂ G))).sub (h.rem₁ B)).sub
    ((joint_tau.mul (Joint.variable_only _ B.sm_c B.per_c)).mul h)

lemma Principal.joint (G : Principal d) {χ : V d → ℂ} (sm : ContDiff ℝ ∞ χ) (per : Periodic χ) :
    Joint (G.amplitude χ) :=
  ⟨G.amplitude_smooth sm,G.amplitude_periodic per⟩
end SmallHodge.Spectral.Lattice

-- ScaledSymbol
namespace SmallHodge.Spectral.Lattice
open Metric
open scoped Classical ContDiff
variable {J : Type} {d : ℕ}

def descend (f : V d → ℂ) (x : T d) := f (Classical.choose (torus_surj d x))

lemma descend_apply {f : V d → ℂ} (per : Periodic f) (x : V d) :
    descend f (torus x) = f x := per _ x (Classical.choose_spec (torus_surj d (torus x)))

def scaled (F : J → J → Family d) : Amplitude J d :=
  fun a j t => (wt j)⁻¹ • descend (slice (F a j.1) (normalize j.2)) t

def sel (a b : J) : ℂ := if a = b then 1 else 0

lemma scaled_read {F : J → J → Family d} (h : ∀ a b, Joint (F a b))
    (a : J) (j : Mode J d) (x : V d) :
    scaled F a j (torus x) = τ (normalize j.2) * F a j.1 (normalize j.2,x) := by
  rw [scaled,descend_apply ((h _ _).periodic _),Complex.real_smul]
  rfl
variable [Fintype J]
theorem scaled_bound {F : J → J → Family d} (h : ∀ a b, Joint (F a b)) : OrderBound (scaled F) := by
  apply scaled_family (isCompact_closedBall (0:Parameter d) 1)
    (fun a b => (h a b).smooth) normalize normalize_mem
  intro a j x
  rw [scaled,descend_apply ((h _ _).periodic _),smul_inv_smul₀ (show wt j ≠ 0 from (freq_pos _).ne')]
  rfl

def op {F : J → J → Family d} (h : ∀ a b, Joint (F a b)) : Local J d →ₗ[ℝ] Local J d :=
  ((scaled_bound h).coeff.band.gains (weights J d)).operator (weights J d)

theorem op_read {F : J → J → Family d} (h : ∀ a b, Joint (F a b))
    (a b : J) (k : Z d) (z : ℂ) (x : V d) :
    value (op h (pulse wt (b,k) z)) a x =
      z * wave k x * (τ (normalize k) * F a b (normalize k,x)) := by
  rw [op,read_column (scaled_bound h),scaled_read h]
end SmallHodge.Spectral.Lattice

-- FourierEquivalence
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus
open scoped ContDiff
variable {d : ℕ} {J : Type}

def Functions (J : Type) (d : ℕ) : Submodule ℝ (J → V d → ℂ) where
  carrier := {f | ∀ a, ContDiff ℝ ∞ (f a) ∧ Periodic (f a)}
  zero_mem' _ := ⟨contDiff_const,fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg a
    refine ⟨(hf a).1.add (hg a).1,fun x y e => ?_⟩
    simp only [Pi.add_apply,(hf a).2 x y e,(hg a).2 x y e]
  smul_mem' := by
    intro c f hf a
    refine ⟨(contDiff_const (c := c)).smul (hf a).1,fun x y e => ?_⟩
    simp only [Pi.smul_apply,(hf a).2 x y e]
variable [Fintype J]

lemma value_periodic (v : Local J d) (a : J) : Periodic (value v a) := by
  intro x y e
  rw [← series_value,← series_value,e]

lemma value_add (v u : Local J d) (a : J) (x : V d) :
    value (v+u) a x = value v a x + value u a x := by
  apply (value_sum (v+u) a x).unique
  refine ((value_sum v a x).add (value_sum u a x)).congr_fun ?_
  intro k
  exact add_mul _ _ _

lemma value_smul (c : ℝ) (v : Local J d) (a : J) (x : V d) :
    value (c • v) a x = c • value v a x := by
  apply (value_sum (c • v) a x).unique
  refine ((value_sum v a x).const_smul c).congr_fun ?_
  intro k
  exact smul_mul_assoc c (v.val (a,k)) (wave k x)

def synthesis (J : Type) [Fintype J] (d : ℕ) : Local J d →ₗ[ℝ] Functions J d where
  toFun v := ⟨value v,fun a => ⟨value_smooth v a,value_periodic v a⟩⟩
  map_add' v u := Subtype.ext (funext fun a => funext (value_add v u a))
  map_smul' c v := Subtype.ext (funext fun a => funext (value_smul c v a))

lemma value_ext {v u : Local J d} (e : ∀ a, value v a = value u a) : v = u := by
  apply Subtype.ext
  funext ⟨a,k⟩
  have coe : series v a = series u a := by
    ext1 y
    obtain ⟨x,rfl⟩ := torus_surj d y
    rw [series_value,series_value,e]
  rw [← series_coeff,← series_coeff,coe]

lemma synth_surj : Function.Surjective (synthesis J d) := by
  classical
  intro f
  cases isEmpty_or_nonempty J with
  | inl e => exact ⟨0,Subtype.ext (funext fun a => isEmptyElim a)⟩
  | inr e =>
    obtain ⟨b⟩ := e
    let F : J → J → Family d := fun a _ t => f.val a t.2
    have h : ∀ a c, Joint (F a c) :=
      fun a _ => ⟨(f.property a).1.comp contDiff_snd,fun _ => (f.property a).2⟩
    refine ⟨op h (pulse wt (b,0) 1),Subtype.ext ?_⟩
    funext a x
    exact (op_read h a b 0 1 x).trans (by simp [wave,mFourier_zero,τ,normalize,freq,F])

def expansion (J : Type) [Fintype J] (d : ℕ) : Functions J d ≃ₗ[ℝ] Local J d :=
  (LinearEquiv.ofBijective (synthesis J d)
    ⟨fun _ _ h => value_ext (congrFun (congrArg Subtype.val h)),synth_surj⟩).symm

lemma expansion_value (f : Functions J d) (a : J) : value (expansion J d f) a = f.val a :=
  congrFun (congrArg Subtype.val ((expansion J d).symm_apply_apply f)) a
end SmallHodge.Spectral.Lattice

-- IntegralPair
namespace SmallHodge.Spectral.Lattice
open UnitAddTorus MeasureTheory Complex
open scoped ComplexConjugate
variable {d : ℕ} {J : Type}

def cellPair (f g : V d → ℂ) := ∫ x in cell d, (star (f x) * g x).re
variable [Fintype J]

lemma cell_pair_sum (v u : Local J d) (a : J) :
    HasSum (fun k : Z d => (star (v.val (a,k)) * u.val (a,k)).re)
      (cellPair (value v a) (value u a)) := by
  let F := series v a
  let G := series u a
  let L := ContinuousMap.toLp (E := ℂ) (α := T d) 2 volume ℂ
  have hs := hasSum_prod_mFourierCoeff (L F) (L G)
  have e : ∫ t, conj (L F t) * L G t = ∫ t, conj (F t) * G t := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume G] with t h k
    exact congrArg₂ (fun z w => conj z * w) h k
  have h := hasSum_re hs
  rw [e,integral_preimage (fun t => conj (F t) * G t) (0 : V d)] at h
  simp only [Pi.zero_apply,zero_add,L,F,G,mFourierCoeff_toLp,series_coeff] at h
  have ic : IntegrableOn (fun x => conj (value v a x) * value u a x) (cell d) :=
    integrable_cell ((continuous_star.comp (value_smooth v a).continuous).mul
      (value_smooth u a).continuous)
  unfold cellPair
  simp only [Complex.star_def]
  have re : (∫ x in cell d, (conj (value v a x) * value u a x).re) =
      (∫ x in cell d, conj (value v a x) * value u a x).re := integral_re ic
  rw [re]
  simp_rw [← series_value]
  exact h

theorem pairing_cell (v u : Local J d) :
    pairing (read wt) v u = ∑ a, cellPair (value v a) (value u a) := by
  have h : Summable (fun j => (star (v.val j) * u.val j).re) := by
    apply Summable.of_norm_bounded
      ((hasSum_L2 (level wt 0 v)).summable.add (hasSum_L2 (level wt 0 u)).summable)
    intro j
    rw [zero_apply,zero_apply,Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_star]
    nlinarith [sq_nonneg (‖v.val j‖-‖u.val j‖),sq_nonneg ‖v.val j‖,sq_nonneg ‖u.val j‖]
  exact (h.hasSum.prod_fiberwise (cell_pair_sum v u)).unique (hasSum_fintype _)
end SmallHodge.Spectral.Lattice

-- PeriodicTest
namespace SmallHodge.Spectral.Lattice
open MeasureTheory Complex
open scoped ContDiff
variable {d : ℕ} {f g h : V d → ℂ}

structure Test (f : V d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  per : Periodic f

namespace Test

lemma const (z : ℂ) : Test (fun _ : V d => z) :=
  ⟨contDiff_const,fun _ _ _ => rfl⟩

lemma mul (u : Test f) (v : Test g) : Test (fun x => f x * g x) := by
  exact ⟨u.smooth.mul v.smooth,fun x y e => congrArg₂ _ (u.per x y e) (v.per x y e)⟩

lemma add (u : Test f) (v : Test g) : Test (fun x => f x + g x) := by
  exact ⟨u.smooth.add v.smooth,fun x y e => congrArg₂ _ (u.per x y e) (v.per x y e)⟩

lemma conj (u : Test f) : Test (fun x => star (f x)) :=
  ⟨Complex.conjCLE.contDiff.comp u.smooth,fun x y e => congrArg star (u.per x y e)⟩

lemma deriv (u : Test f) (i : Fin d) : Test (D i f) :=
  ⟨d_smooth u.smooth i,d_periodic u.per i⟩

lemma sum {I : Type} (s : Finset I) (F : I → V d → ℂ)
    (hF : ∀ i, Test (F i)) : Test (fun x => ∑ i ∈ s, F i x) := by
  refine ⟨ContDiff.sum fun i _ => (hF i).smooth,?_⟩
  intro x y e
  exact Finset.sum_congr rfl fun i _ => (hF i).per x y e

def coeff (u : Test f) : Local Unit d :=
  expansion Unit d ⟨fun _ => f,fun _ => ⟨u.smooth,u.per⟩⟩

lemma value_coeff (u : Test f) : value u.coeff () = f :=
  expansion_value (J := Unit) ⟨fun _ => f,fun _ => ⟨u.smooth,u.per⟩⟩ ()

lemma commute (u : Test f) (i j : Fin d) : D i (D j f) = D j (D i f) := by
  have e : diffMode i (diffMode j u.coeff) = diffMode j (diffMode i u.coeff) := by
    apply Subtype.ext
    funext k
    exact mul_left_comm (k.2 i : ℂ) (k.2 j : ℂ) (u.coeff.val k)
  rw [← u.value_coeff,value_d,value_d,value_d,value_d,e]

theorem transpose (u : Test f) (v : Test g) (i : Fin d) :
    cellPair (D i f) g = cellPair f (D i g) := by
  rw [← u.value_coeff,← v.value_coeff,value_d,value_d]
  apply (cell_pair_sum (diffMode i u.coeff) v.coeff ()).unique
  refine (cell_pair_sum u.coeff (diffMode i v.coeff) ()).congr_fun ?_
  intro k
  change (star ((k i:ℂ) * u.coeff.val ((),k)) * v.coeff.val ((),k)).re =
    (star (u.coeff.val ((),k)) * ((k i:ℂ) * v.coeff.val ((),k))).re
  rw [star_mul,star_intCast,mul_assoc]

lemma pair_integrable (u : Test f) (v : Test g) :
    IntegrableOn (fun x => (star (f x) * g x).re) (cell d) :=
  integrable_cell (Complex.continuous_re.comp (u.conj.smooth.continuous.mul v.smooth.continuous))

lemma pair_add (u : Test f) (v : Test g) (w : Test h) :
    cellPair (fun x => f x + g x) h = cellPair f h + cellPair g h := by
  unfold cellPair
  simp only [star_add,add_mul,add_re]
  exact integral_add (u.pair_integrable w) (v.pair_integrable w)

lemma add_pair (u : Test f) (v : Test g) (w : Test h) :
    cellPair f (fun x => g x + h x) = cellPair f g + cellPair f h := by
  unfold cellPair
  simp only [mul_add,add_re]
  exact integral_add (u.pair_integrable v) (u.pair_integrable w)

lemma pair_sum {I : Type} (s : Finset I) (F : I → V d → ℂ)
    (hF : ∀ i, Test (F i)) (u : Test f) :
    cellPair (fun x => ∑ i ∈ s, F i x) f = ∑ i ∈ s, cellPair (F i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cellPair]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [(hF i).pair_add (sum s F hF) u,ih]

lemma sum_pair {I : Type} (s : Finset I) (F : I → V d → ℂ)
    (hF : ∀ i, Test (F i)) (u : Test f) :
    cellPair f (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, cellPair f (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cellPair]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [u.add_pair (hF i) (sum s F hF),ih]

lemma pair_mul (a f g : V d → ℂ) :
    cellPair (fun x => a x * f x) g = cellPair f (fun x => star (a x) * g x) := by
  simp only [cellPair,star_mul,mul_assoc]
end Test
end SmallHodge.Spectral.Lattice

-- FirstOrderDual
namespace SmallHodge.Spectral.Lattice
variable {d : ℕ} {f g : V d → ℂ}

namespace LowerOrder
variable (A : LowerOrder d)

def build (b : Fin d → V d → ℂ) (c : V d → ℂ)
    (hb : ∀ i, Test (b i)) (hc : Test c) : LowerOrder d :=
  ⟨b,c,fun i => (hb i).smooth,hc.smooth,fun i => (hb i).per,hc.per⟩

lemma test_b (i : Fin d) : Test (A.b i) := ⟨A.sm_b i,A.per_b i⟩
lemma test_c : Test A.c := ⟨A.sm_c,A.per_c⟩

def act (f : V d → ℂ) (x : V d) := (∑ i, A.b i x * D i f x) + A.c x * f x

lemma active (h : Test f) : Test (A.act f) :=
  (Test.sum Finset.univ (fun i y => A.b i y * D i f y)
    (fun i => (A.test_b i).mul (h.deriv i))).add (A.test_c.mul h)

def div (x : V d) := ∑ i, D i (fun y => star (A.b i y)) x

lemma test_div : Test A.div := Test.sum Finset.univ
  (fun i => D i (fun y => star (A.b i y))) fun i => (A.test_b i).conj.deriv i

def dual : LowerOrder d := build (fun i y => star (A.b i y))
  (fun x => A.div x + star (A.c x)) (fun i => (A.test_b i).conj) (A.test_div.add A.test_c.conj)

lemma dual_apply (h : Test g) :
    A.dual.act g = fun x =>
      (∑ i, D i (fun y => star (A.b i y) * g y) x) + star (A.c x) * g x := by
  funext x
  change (∑ i, star (A.b i x) * D i g x) + (A.div x + star (A.c x)) * g x = _
  simp only [d_mul (A.test_b _).conj.smooth h.smooth,div,add_mul,Finset.sum_mul,
    Finset.sum_add_distrib]
  ring

theorem transpose (hf : Test f) (hg : Test g) :
    cellPair (A.act f) g = cellPair f (A.dual.act g) := by
  rw [A.dual_apply hg]
  unfold act
  let P := fun i y => A.b i y * D i f y
  let Q := fun i => D i (fun y => star (A.b i y) * g y)
  have p (i) : Test (P i) := (A.test_b i).mul (hf.deriv i)
  have q (i) : Test (Q i) := ((A.test_b i).conj.mul hg).deriv i
  rw [(Test.sum Finset.univ P p).pair_add (A.test_c.mul hf) hg,
    hf.add_pair (Test.sum Finset.univ Q q) (A.test_c.conj.mul hg),
    Test.pair_sum Finset.univ P p hg,Test.sum_pair Finset.univ Q q hf,Test.pair_mul A.c]
  apply congrArg (fun t => t + _)
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold P Q
  rw [Test.pair_mul,hf.transpose ((A.test_b i).conj.mul hg)]
end LowerOrder
end SmallHodge.Spectral.Lattice

-- SmoothChanges
namespace SmallHodge.Spectral.Lattice
open Filter
open scoped ContDiff Topology
variable {d : ℕ} {J : Type}

structure Term (J : Type) (d : ℕ) where
  patch : Patch d
  a : V d → ℂ
  cut : patch.Cut a
  input : J

def Term.act (t : Term J d) := t.patch.piece t.a t.input

def Formula (f : Local J d → V d → ℂ) : Prop :=
  ∃ (N : ℕ) (T : Fin N → Term J d),
    ∀ v x, x ∈ cell d → (∑ i, (T i).act) v =ᶠ[𝓝 x] f v

def Changes (u : Local J d → Local J d) : Prop :=
  ∀ a, Formula (fun v => value (u v) a)
variable [Fintype J]

theorem Formula.control {f : Local J d → V d → ℂ} (h : Formula f)
    (s : ∀ v, ContDiff ℝ ∞ (f v)) (m : ℕ) : Controlled m m f := by
  obtain ⟨N,T,e⟩ := h
  exact (Controlled.sum Finset.univ (fun i => (T i).act)
    (fun i => (T i).patch.piece_control (T i).cut (T i).input m)).congr s e

theorem Changes.bound {u : Local J d → Local J d} (h : Changes u) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖level wt m (u v)‖ ≤ C * ‖level wt m v‖ :=
  Controlled.bound u fun a => (h a).control (fun v => value_smooth (u v) a) m
end SmallHodge.Spectral.Lattice

-- Locality
namespace SmallHodge.Spectral.Lattice
open Filter
open scoped ContDiff Topology
variable {d : ℕ} {J : Type}

def mult (c : Functions J d) : Functions J d →ₗ[ℝ] Functions J d where
  toFun f := ⟨fun a x => c.val a x * f.val a x,fun a =>
    ⟨(c.property a).1.mul (f.property a).1,fun x y e => by
      dsimp only
      rw [(c.property a).2 x y e,(f.property a).2 x y e]⟩⟩
  map_add' f g := Subtype.ext (funext fun a => funext fun x => mul_add _ _ _)
  map_smul' r f := by
    apply Subtype.ext
    funext a x
    change c.val a x * (r • f.val a x) = r • (c.val a x * f.val a x)
    rw [Complex.real_smul,Complex.real_smul,mul_left_comm]

lemma mult_apply (c f : Functions J d) (a : J) (x : V d) :
    (mult c f).val a x = c.val a x * f.val a x := rfl

def Term.eval (t : Term J d) (f : Functions J d) (x : V d) :=
  t.a x * f.val t.input (t.patch.φ x)

def Term.pre (t : Term J d) (c : Functions J d) : Term J d where
  patch := t.patch
  a := fun x => t.a x * c.val t.input (t.patch.φ x)
  cut := ⟨t.cut.1.mul ((c.property _).1.comp t.patch.smooth),
    fun x hx => by dsimp only; rw [t.cut.2 x hx,zero_mul]⟩
  input := t.input

def Term.post (t : Term J d) (c : Functions J d) (a : J) : Term J d where
  patch := t.patch
  a := fun x => c.val a x * t.a x
  cut := ⟨(c.property a).1.mul t.cut.1,fun x hx => by dsimp only; rw [t.cut.2 x hx,mul_zero]⟩
  input := t.input

def Locality (U : Functions J d → Functions J d) :=
  ∀ a, ∃ (N : ℕ) (T : Fin N → Term J d), ∀ (f : Functions J d) x, x ∈ cell d →
    ∀ᶠ y in 𝓝 x, (∑ i, (T i).eval f y) = (U f).val a y

namespace Locality
variable {U : Functions J d → Functions J d}

theorem pre (h : Locality U) (c : Functions J d) :
    Locality (fun f => U (mult c f)) := by
  intro a
  obtain ⟨N,T,e⟩ := h a
  refine ⟨N,fun i => (T i).pre c,fun f x hx => ?_⟩
  filter_upwards [e (mult c f) x hx] with y hy
  simp only [Term.eval,Term.pre,mult_apply,mul_assoc] at hy ⊢
  exact hy

theorem post (h : Locality U) (c : Functions J d) :
    Locality (fun f => mult c (U f)) := by
  intro a
  obtain ⟨N,T,e⟩ := h a
  refine ⟨N,fun i => (T i).post c a,fun f x hx => ?_⟩
  filter_upwards [e f x hx] with y hy
  rw [mult_apply,← hy,Finset.mul_sum]
  simp only [Term.eval,Term.post,mul_assoc]
variable [Fintype J]

theorem changes (h : Locality U) :
    Changes (fun v => expansion J d (U (synthesis J d v))) := by
  intro a
  obtain ⟨N,T,e⟩ := h a
  refine ⟨N,T,fun v x hx => ?_⟩
  filter_upwards [e (synthesis J d v) x hx] with y hy
  rw [expansion_value,Finset.sum_apply,Finset.sum_apply]
  exact hy
end Locality
end SmallHodge.Spectral.Lattice

-- SymbolSystem
namespace SmallHodge.Spectral.Lattice
open scoped Classical ContDiff
variable {J : Type} {d : ℕ}

structure Coefficients (J : Type) (d : ℕ) where
  G : J → Principal d
  B : J → J → LowerOrder d
  χ : J → V d → ℂ
  sm : ∀ b, ContDiff ℝ ∞ (χ b)
  per : ∀ b, Periodic (χ b)

namespace Coefficients
variable (C : Coefficients J d)

def amp (b : J) := (C.G b).amplitude (C.χ b)
def approx (a b : J) : Family d := fun u => sel a b * (τ u.1 * C.amp b u)
def defect (a b : J) := residualFamily (C.G b) (C.B a b) (sel a b) (C.amp b)

lemma ja (b : J) : Joint (C.amp b) := (C.G b).joint (C.sm b) (C.per b)
lemma jn (a b : J) : Joint (C.approx a b) :=
  (Joint.const _).mul (joint_tau.mul (C.ja b))
lemma jm (a b : J) : Joint (C.defect a b) :=
  (C.ja b).residual _ _ _

def component (a b : J) := entry (C.G b) (C.B a b) (sel a b)
def test (b : J) (k : Z d) (z : ℂ) := packet k z (slice (C.amp b) (normalize k))

theorem test_smooth (b : J) (k : Z d) (z : ℂ) :
    ContDiff ℝ ∞ (C.test b k z) :=
  contDiff_const.mul (oscillate_smooth k ((C.ja b).eval _))

lemma test_per (b : J) (k : Z d) (z : ℂ) : Periodic (C.test b k z) := by
  intro x y eq
  simp only [test,packet,oscillate,wave,eq,(C.ja b).periodic _ _ _ eq]

lemma test_small (b : J) (k : Z d) (z : ℂ) (x : V d) (h : C.χ b x = 0) :
    C.test b k z x = 0 := by
  simp [test,packet,oscillate,slice,amp,Principal.amplitude,h]
variable [Fintype J]

theorem approx_value (b : J) (k : Z d) (z : ℂ) (a : J) (x : V d) :
    value (op C.jn (pulse wt (b,k) z)) a x = sel a b * C.test b k z x := by
  rw [op_read]
  simp only [approx,test,packet,oscillate,slice]
  ring

theorem residual_value (b : J) (k : Z d) (z : ℂ) (a : J) (x : V d) :
    C.χ a x * value (pulse wt (b,k) z) a x -
      value (op C.jm (pulse wt (b,k) z)) a x =
      C.component a b (C.test b k z) x := by
  rw [op_read,value_pulse,component,test,entry_packet _ _ _ _ _
    ((C.ja b).eval _) (C.χ b) ((C.G b).amplitude_exact (C.χ b) k)]
  simp only [defect,residualFamily,sel]
  by_cases e : a = b
  · subst a
    simp
    ring
  · simp [e]
end Coefficients
end SmallHodge.Spectral.Lattice

-- CutoffFrames
namespace SmallHodge.Spectral.Lattice
variable {J E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ}
  {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

def Coefficients.cut (C : Coefficients J d) : Functions J d :=
  ⟨C.χ,fun a => ⟨C.sm a,C.per a⟩⟩
variable [Fintype J]

def combine (p : J → (V d → ℂ) →ₗ[ℝ] E) : Functions J d →ₗ[ℝ] E where
  toFun f := ∑ a, p a (f.val a)
  map_add' f g := by
    change (∑ a, p a (f.val a + g.val a)) = _
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' r f := by
    change (∑ a, p a (r • f.val a)) = r • ∑ a, p a (f.val a)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

structure CutoffFrames (C : Coefficients J d) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) where
  restrict : E →ₗ[ℝ] Functions J d
  put : J → (V d → ℂ) →ₗ[ℝ] E
  real : ∀ a x, star (C.χ a x) = C.χ a x
  identity : ∀ x, combine put (mult C.cut (mult C.cut (restrict x))) = x
  dual : ∀ x f, B x (combine put f) = ∑ a, cellPair ((restrict x).val a) (f.val a)
  overlap : Locality (fun f => restrict (combine put f))

namespace CutoffFrames
variable {C : Coefficients J d} (A : CutoffFrames C B)

def recordOuter := (expansion J d).toLinearMap.comp A.restrict
def recordInner := (expansion J d).toLinearMap.comp ((mult C.cut).comp A.restrict)
def glueOuter := (combine A.put).comp (synthesis J d)
def glueInner := (combine A.put).comp ((mult C.cut).comp (synthesis J d))
include A in
lemma move (a : J) (f g : V d → ℂ) :
    cellPair f (fun x => C.χ a x * g x) = cellPair (fun x => C.χ a x * f x) g := by
  unfold cellPair
  apply MeasureTheory.setIntegral_congr_fun (cell_measurable _)
  intro x _
  dsimp only
  rw [star_mul,A.real,mul_assoc]

theorem adjOuter (x : E) (v : Local J d) :
    B x (A.glueOuter v) = pairing (read wt) (A.recordOuter x) v := by
  rw [glueOuter,LinearMap.comp_apply,A.dual,pairing_cell]
  apply Finset.sum_congr rfl
  intro a _
  change cellPair ((A.restrict x).val a) (value v a) =
    cellPair (value (expansion J d (A.restrict x)) a) (value v a)
  rw [expansion_value]

theorem adjInner (x : E) (v : Local J d) :
    B x (A.glueInner v) = pairing (read wt) (A.recordInner x) v := by
  rw [glueInner,LinearMap.comp_apply,LinearMap.comp_apply,A.dual,pairing_cell]
  apply Finset.sum_congr rfl
  intro a _
  change cellPair ((A.restrict x).val a) (fun y => C.χ a y * value v a y) =
    cellPair (value (expansion J d (mult C.cut (A.restrict x))) a) (value v a)
  rw [expansion_value]
  exact A.move _ _ _

theorem recover (x : E) : A.glueInner (A.recordInner x) = x := by
  have eq (f : Functions J d) : synthesis J d (expansion J d f) = f :=
    (expansion J d).symm_apply_apply f
  change combine A.put (mult C.cut (synthesis J d (expansion J d (mult C.cut (A.restrict x))))) = _
  rw [eq,A.identity]
include A in
def innerPair : Analysis (wt (J := J) (d := d)) B where
  W := weights J d
  record := A.recordInner
  glue := A.glueInner
  recover := A.recover
  adj := A.adjInner
  change := ((A.overlap.pre C.cut).post C.cut).changes.bound

def pair : Partner A.innerPair where
  record := A.recordOuter
  glue := A.glueOuter
  adj := A.adjOuter
  incoming := (A.overlap.pre C.cut).changes.bound
  outgoing := (A.overlap.post C.cut).changes.bound
end CutoffFrames
end SmallHodge.Spectral.Lattice

-- SlotFrame
namespace SmallHodge.Spectral.Lattice
open Filter Set
open scoped Topology
variable {d : ℕ} {f : V d → ℂ} {K : Set (V d)}

structure Supported (K : Set (V d)) (f : V d → ℂ) : Prop extends Test f where
  vanishes : ∀ x, x ∉ K → f x = 0

namespace Supported
variable {K' : Set (V d)}

lemma deriv_zero (u : Supported K f) (closed : IsClosed K) (i : Fin d)
    (x : V d) (hx : x ∉ K) : D i f x = 0 := by
  have h : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [closed.isOpen_compl.mem_nhds hx] with y hy
    exact u.vanishes y hy
  rw [D,h.fderiv_eq]
  simp

lemma active (u : Supported K f) (closed : IsClosed K) (A : LowerOrder d)
    (gap : K ≠ K' → ∀ x, A.c x = 0 ∧ ∀ i, A.b i x = 0) :
    Supported K' (A.act f) := by
  refine ⟨A.active u.toTest,fun x hx => ?_⟩
  by_cases e : K = K'
  · subst K'
    simp [LowerOrder.act,u.vanishes x hx,fun i => u.deriv_zero closed i x hx]
  simp [LowerOrder.act,(gap e x).1,(gap e x).2]
end Supported
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

structure Slots (d : ℕ) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) where
  J : Type
  [finite : Fintype J]
  K : J → Set (V d)
  closed : ∀ a, IsClosed (K a)
  G : J → Principal d
  χ : Functions J d
  supp : ∀ a x, x ∉ K a → χ.val a x = 0
  real : ∀ a x, star (χ.val a x) = χ.val a x
  restrict : E →ₗ[ℝ] Functions J d
  put : J → (V d → ℂ) →ₗ[ℝ] E
  identity : ∀ x, combine put (mult χ (mult χ (restrict x))) = x
  dual : ∀ x f, B x (combine put f) = ∑ a, cellPair ((restrict x).val a) (f.val a)
  overlap : Locality (fun f => restrict (combine put f))

instance (R : Slots d B) : Fintype R.J := R.finite

namespace Slots
variable (S : Slots d B)

def data (H : S.J → S.J → LowerOrder d) : Coefficients S.J d :=
  ⟨S.G,H,S.χ.val,fun a => (S.χ.property a).1,fun a => (S.χ.property a).2⟩

def frames (H : S.J → S.J → LowerOrder d) : CutoffFrames (S.data H) B :=
  ⟨S.restrict,S.put,S.real,S.identity,S.dual,S.overlap⟩

def zero : LowerOrder d :=
  LowerOrder.build (fun _ _ => 0) (fun _ => 0) (fun _ => Test.const _) (Test.const _)

def analysis := (S.frames fun _ _ => zero).innerPair
include S in
lemma sym (x y) : B x y = B y x := S.analysis.metric.sym _ _
include S in
lemma nonneg (x) : 0 ≤ B x x := (S.analysis.metric.diag x).symm ▸ sq_nonneg _
include S in
lemma definite (x) : B x x = 0 → x = 0 := S.analysis.metric.definite x

def view (x : E) (a : S.J) := (S.restrict x).val a
def weight (x : E) (a : S.J) := (mult S.χ (mult S.χ (S.restrict x))).val a

lemma test_view (x : E) (a : S.J) : Test (S.view x a) :=
  ⟨((S.restrict x).property a).1,((S.restrict x).property a).2⟩

lemma test_weight (x : E) (a : S.J) : Supported (S.K a) (S.weight x a) := by
  have h := (mult S.χ (mult S.χ (S.restrict x))).property a
  refine ⟨⟨h.1,h.2⟩,fun z hz => ?_⟩
  rw [weight,mult_apply,S.supp a z hz,zero_mul]

lemma decomposition (x : E) : ∑ a, S.put a (S.weight x a) = x := S.identity x

lemma put_dual (x : E) (a : S.J) (h : Test f) :
    B x (S.put a f) = cellPair (S.view x a) f := by
  classical
  let y : Functions S.J d :=
    ⟨fun b => if b = a then f else 0,by
      intro b
      dsimp only
      by_cases e : b = a
      · rw [if_pos e]
        exact ⟨h.smooth,h.per⟩
      rw [if_neg e]
      exact ⟨contDiff_const,fun _ _ _ => rfl⟩⟩
  have eq : combine S.put y = S.put a f := by
    change ∑ b, S.put b (if b = a then f else 0) = _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne
      simp [ne]
    · simp
  rw [← eq,S.dual,Finset.sum_eq_single a]
  · simp only [y,ite_true,view]
  · intro b _ ne
    simp [y,ne,cellPair]
  · simp
end Slots
end SmallHodge.Spectral.Lattice

-- FirstOrderArrow
namespace SmallHodge.Spectral.Lattice
open Set MeasureTheory
variable {d : ℕ} {f g h : V d → ℂ} {K : Set (V d)}

lemma Supported.pair_congr (u : Supported K f) (e : EqOn g h K) :
    cellPair g f = cellPair h f := by
  apply setIntegral_congr_fun (cell_measurable _)
  intro x _
  dsimp only
  by_cases hx : x ∈ K
  · rw [e hx]
  rw [u.vanishes x hx,mul_zero,mul_zero]
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : F →ₗ[ℝ] F →ₗ[ℝ] ℝ}

structure Arrow (S : Slots d B) (T : Slots d C) (L : E →ₗ[ℝ] F) (M : F →ₗ[ℝ] E) where
  A : T.J → S.J → LowerOrder d
  gap : ∀ a b, S.K b ≠ T.K a →
    ∀ x, (A a b).c x = 0 ∧ ∀ i, (A a b).b i x = 0
  push : ∀ b (f : V d → ℂ), Supported (S.K b) f →
    L (S.put b f) = ∑ a, T.put a ((A a b).act f)
  pull : ∀ x a t, t ∈ T.K a →
    T.view (L x) a t = ∑ b, (A a b).act (S.view x b) t
  lower : ∀ a (f : V d → ℂ), Supported (T.K a) f →
    M (T.put a f) = ∑ b, S.put b ((A a b).dual.act f)

namespace Arrow
variable {S : Slots d B} {T : Slots d C} {L : E →ₗ[ℝ] F} {M : F →ₗ[ℝ] E}
  (U : Arrow S T L M)

lemma push_supp (a b) (u : Supported (S.K b) f) :
    Supported (T.K a) ((U.A a b).act f) :=
  u.active (S.closed b) _ (U.gap a b)

lemma lower_supp (a b) (u : Supported (T.K a) f) :
    Supported (S.K b) ((U.A a b).dual.act f) := by
  apply u.active (T.closed a)
  intro e x
  have z (i) : (fun y => star ((U.A a b).b i y)) = 0 := by
    funext y
    rw [(U.gap a b (Ne.symm e) y).2 i,star_zero]
    rfl
  change (U.A a b).div x + star ((U.A a b).c x) = 0 ∧ ∀ i, star ((U.A a b).b i x) = 0
  constructor
  · rw [(U.gap a b (Ne.symm e) x).1,star_zero,add_zero]
    unfold LowerOrder.div
    apply Finset.sum_eq_zero
    intro i _
    rw [z]
    simp [D]
  intro i
  exact congrFun (z i) x
include U in
theorem local_adjoint (x : E) (a : T.J) (u : Supported (T.K a) f) :
    C (L x) (T.put a f) = B x (M (T.put a f)) := by
  rw [T.put_dual _ _ u.toTest,U.lower a f u,map_sum]
  let P := fun b => (U.A a b).act (S.view x b)
  have h (b) : Test (P b) := (U.A a b).active (S.test_view x b)
  have eq : EqOn (T.view (L x) a) (fun y => ∑ b, P b y) (T.K a) :=
    fun t ht => U.pull x a t ht
  rw [u.pair_congr eq,Test.pair_sum Finset.univ P h u.toTest]
  apply Finset.sum_congr rfl
  intro b _
  rw [S.put_dual _ _ ((U.A a b).dual.active u.toTest)]
  exact (U.A a b).transpose (S.test_view x b) u.toTest
include U in
theorem adjoint (x : E) (y : F) : C (L x) y = B x (M y) := by
  rw [← T.decomposition y,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a _ => U.local_adjoint x a (T.test_weight _ a)
end Arrow
end SmallHodge.Spectral.Lattice

-- EntryArray
namespace SmallHodge.Spectral.Lattice
open scoped Matrix
abbrev Entries (d : ℕ) (I J : Type) := I → J → LowerOrder d

namespace Entries
variable {d : ℕ} {I J K M : Type} {f : V d → ℂ}

def top (A : Entries d I J) (i : Fin d) (x : V d) : Matrix I J ℂ :=
  Matrix.of fun a b => (A a b).b i x

def base (A : Entries d I J) (x : V d) : Matrix I J ℂ :=
  Matrix.of fun a b => (A a b).c x

def dual (A : Entries d I J) : Entries d J I := fun a b => (A b a).dual

def divergence (A : Entries d I J) (x : V d) : Matrix J I ℂ :=
  Matrix.of fun a b => (A b a).div x

lemma top_dual (A : Entries d I J) (i x) : top (dual A) i x = (top A i x)ᴴ := rfl
lemma base_dual (A : Entries d I J) (x) :
    base (dual A) x = divergence A x + (base A x)ᴴ := rfl

def first (A : Entries d I J) (a : I) (b : J) (f : V d → ℂ) (x : V d) :=
    (∑ i, top A i x a b * D i f x) + base A x a b * f x

lemma act (A : Entries d I J) (a b f x) : (A a b).act f x = first A a b f x := rfl
variable [Fintype K] [Fintype M]

lemma left (R : Matrix I K ℂ) (A : Entries d K J) (a b) (f : V d → ℂ) (x : V d) :
    (∑ t, R a t * (A t b).act f x) =
      (∑ i, (R * top A i x) a b * D i f x) + (R * base A x) a b * f x := by
  simp only [act,first,Matrix.mul_apply,mul_add,Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

lemma right (A : Entries d I M) (R : Matrix M J ℂ) (a b) (h : Test f) (x : V d) :
    (∑ t, (A a t).act (fun y => R t b * f y) x) =
      (∑ i, (top A i x * R) a b * D i f x) + (base A x * R) a b * f x := by
  simp only [act,first,Matrix.mul_apply,d_const_mul h.smooth,
    Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
variable {S : Set (V d)}

lemma start (R : Matrix I K ℂ) (A : Entries d K J) (C : Entries d I J) (a b)
    (u : Supported S f) (closed : IsClosed S)
    (p : ∀ i x, x ∈ S → (R * top A i x) a b = top C i x a b)
    (z : ∀ x, x ∈ S → (R * base A x) a b = base C x a b) :
    (fun x => ∑ t, R a t * (A t b).act f x) = (C a b).act f := by
  funext x
  rw [left,act,first]
  by_cases hx : x ∈ S
  · simp only [fun i => p i x hx,z x hx]
  simp [u.vanishes x hx,fun i => u.deriv_zero closed i x hx]

lemma difference (R : Matrix I K ℂ) (A : Entries d K J)
    (U : Entries d I M) (V' : Matrix M J ℂ) (C : Entries d I J) (a b)
    (u : Supported S f) (closed : IsClosed S)
    (p : ∀ i x, x ∈ S → (R * top A i x - top U i x * V') a b = top C i x a b)
    (z : ∀ x, x ∈ S → (R * base A x - base U x * V') a b = base C x a b) :
    (fun x => (∑ t, R a t * (A t b).act f x) -
      ∑ t, (U a t).act (fun y => V' t b * f y) x) = (C a b).act f := by
  funext x
  rw [left,right _ _ _ _ u.toTest,act,first]
  by_cases hx : x ∈ S
  · simp only [fun i => (p i x hx).symm,(z x hx).symm,Matrix.sub_apply,sub_mul,
      Finset.sum_sub_distrib]
    abel
  simp [u.vanishes x hx,fun i => u.deriv_zero closed i x hx]
end Entries
end SmallHodge.Spectral.Lattice

-- ConnectionArrays
namespace SmallHodge.Spectral.Lattice.Entries
open Matrix
open scoped Matrix
variable {d : ℕ} {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M]

abbrev Connection (d : ℕ) (I : Type) := Fin d → V d → Matrix I I ℂ

def Covariant (A : Entries d I J) (Γ : Connection d J) : Prop :=
  ∀ x, base A x = ∑ i, top A i x * Γ i x

def Balance (A : Entries d I J) (Γ : Connection d J) (Δ : Connection d I)
    (S : I → Set (V d)) : Prop :=
  ∀ a b x, x ∈ S b → divergence A x a b =
    (∑ i, ((top A i x)ᴴ * Δ i x - (Γ i x)ᴴ * (top A i x)ᴴ)) a b

theorem dual_base {A : Entries d I J} {Γ : Connection d J} {Δ : Connection d I}
    {S : I → Set (V d)} (c : Covariant A Γ) (p : Balance A Γ Δ S)
    (a b x) (h : x ∈ S b) :
    base (dual A) x a b = (∑ i, (top A i x)ᴴ * Δ i x) a b := by
  rw [base_dual,Matrix.add_apply,p a b x h,c x,conjTranspose_sum,Finset.sum_sub_distrib,
    Matrix.sub_apply]
  simp only [conjTranspose_mul,sub_add_cancel]

theorem start_base (R : Matrix J K ℂ) {U : Entries d K I} {A : Entries d I J}
    {Γ : Connection d J} {Δ : Connection d I} {S : I → Set (V d)}
    (c : Covariant A Γ) (p : Balance A Γ Δ S) (w : Covariant U Δ)
    (lead : ∀ i x, R * top U i x = (top A i x)ᴴ)
    (a b x) (h : x ∈ S b) :
    (R * base U x) a b = base (dual A) x a b := by
  rw [dual_base c p a b x h,w x,Matrix.mul_sum]
  simp only [← Matrix.mul_assoc,lead]

theorem difference_base (R : Matrix J K ℂ) (V' : Matrix M I ℂ)
    {U : Entries d K I} {W : Entries d J M} {A : Entries d I J}
    {Γ : Connection d J} {Δ : Connection d I} {Θ : Connection d M} {S : I → Set (V d)}
    (c : Covariant A Γ) (p : Balance A Γ Δ S) (u : Covariant U Δ) (w : Covariant W Θ)
    (preserved : ∀ i x, V' * Δ i x = Θ i x * V')
    (lead : ∀ i x, R * top U i x - top W i x * V' = (top A i x)ᴴ)
    (a b x) (h : x ∈ S b) :
    (R * base U x - base W x * V') a b = base (dual A) x a b := by
  rw [dual_base c p a b x h,u x,w x,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib]
  refine congrArg (fun Z : Matrix J I ℂ => Z a b) (Finset.sum_congr rfl ?_)
  intro i _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (top W i x),← preserved,
    ← Matrix.mul_assoc (top W i x),← Matrix.sub_mul,lead]
end SmallHodge.Spectral.Lattice.Entries

-- DifferentialTable
namespace SmallHodge.Spectral.Lattice
open scoped Matrix
variable {r : ℕ} {I J : Type} [Fintype J]

structure Table (r : ℕ) (I J : Type) where
  A : Fin r → V r → Matrix I J ℂ
  G : Entries.Connection r J
  regA : ∀ i a b, Test (fun x => A i x a b)
  regG : ∀ i a b, Test (fun x => G i x a b)

namespace Table
variable (P : Table r I J)

def entries : Entries r I J := fun a b =>
  LowerOrder.build (fun i x => P.A i x a b)
    (fun x => ∑ i, ∑ t, P.A i x a t * P.G i x t b)
    (fun i => P.regA i a b) (Test.sum _ _ fun i =>
      Test.sum _ _ fun t => (P.regA i a t).mul (P.regG i t b))

lemma top (i x) : Entries.top P.entries i x = P.A i x := rfl

lemma base (x) : Entries.base P.entries x = ∑ i, P.A i x * P.G i x := by
  ext a b
  rw [Matrix.sum_apply]
  rfl

lemma evaluation (a : I) (f : J → V r → ℂ) (x) :
    (∑ b, (P.entries a b).act (f b) x) =
    ∑ i, (P.A i x *ᵥ (fun b => D i (f b) x + (P.G i x *ᵥ (fun t => f t x)) b)) a := by
  have t (i) : (fun b => D i (f b) x + (P.G i x *ᵥ (fun t => f t x)) b) =
      (fun b => D i (f b) x) + (P.G i x *ᵥ (fun t => f t x)) := rfl
  simp only [t,Matrix.mulVec_add,Matrix.mulVec_mulVec,Pi.add_apply,
    Entries.act,Entries.first,P.top,P.base,Matrix.sum_apply,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> rfl

lemma local_eq (a : I) (x : V r) {u v : J → V r → ℂ}
    (h : ∀ b, u b =ᶠ[nhds x] v b) :
    (∑ b, (P.entries a b).act (u b) x) = ∑ b, (P.entries a b).act (v b) x := by
  apply Finset.sum_congr rfl
  intro b _
  simp only [LowerOrder.act,D,(h b).fderiv_eq,(h b).self_of_nhds]
end Table
end SmallHodge.Spectral.Lattice

-- PeriodicCell
namespace SmallHodge.Spectral.Lattice
open Filter Set Metric
open scoped ContDiff Topology
variable {d : ℕ} {E : Type}

def wrap (x : V d) : V d := fun i => Int.fract (x i)
def slab (d : ℕ) := ball (mid d) (2/3)
def plate (f : V d → E) (x : V d) := f (wrap x)

lemma slab_room (d : ℕ) : slab d ⊆ room d := ball_subset_ball (by norm_num)
lemma core_slab (d : ℕ) : core d ⊆ slab d := closedBall_subset_ball (by norm_num)

lemma bounded_slab {x : V d} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : x ∈ slab d := by
  apply (show closedBall (mid d) (1/2) ⊆ slab d from closedBall_subset_ball (by norm_num))
  rw [mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  unfold mid
  constructor <;> linarith [h i]

lemma cell_slab (d : ℕ) : cell d ⊆ slab d := fun _ h =>
  bounded_slab fun i => ⟨(h i).1.le,(h i).2⟩
lemma wrap_slab (x : V d) : wrap x ∈ slab d :=
  bounded_slab fun i => ⟨Int.fract_nonneg (x i),(Int.fract_lt_one (x i)).le⟩

lemma coords {x : V d} {r : ℝ} (h : x ∈ closedBall (mid d) r) (i) :
    1/2 - r ≤ x i ∧ x i ≤ 1/2 + r := by
  rw [mem_closedBall,dist_eq_norm] at h
  have a := (norm_le_pi_norm (x-mid d) i).trans h
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at a
  unfold mid at a
  constructor <;> linarith

lemma wrap_core {x : V d} (h : x ∈ core d) : wrap x = x := by
  funext i
  apply Int.fract_eq_self.mpr
  have e := coords h i
  constructor <;> linarith

lemma unwrap_core {x : V d} (h : x ∈ slab d) (e : wrap x ∈ core d) : wrap x = x := by
  funext i
  have l := coords (ball_subset_closedBall h) i
  have b := coords e i
  unfold wrap at b
  have h₀ : (-1:ℝ) < ⌊x i⌋ := by linarith [Int.fract_add_floor (x i)]
  have h₁ : (⌊x i⌋ : ℝ) < 1 := by linarith [Int.fract_add_floor (x i)]
  have h₂ : (-1:ℤ) < ⌊x i⌋ := by exact_mod_cast h₀
  have h₃ : ⌊x i⌋ < 1 := by exact_mod_cast h₁
  simpa only [wrap,show ⌊x i⌋ = 0 by omega,Int.cast_zero,add_zero] using Int.fract_add_floor (x i)

lemma torus_wrap (x : V d) : torus (wrap x) = torus x :=
  funext fun _ => AddCircle.coe_fract _

lemma plate_periodic (f : V d → E) : Periodic (plate f) := by
  intro x y h
  apply congrArg f
  funext i
  have z (x : V d) : wrap x i ∈ Ico (0:ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (z x) (z y)).mp
    (congrFun ((torus_wrap x).trans (h.trans (torus_wrap y).symm)) i)

lemma plate_eq {f : V d → E} {c : E}
    (h : ∀ x ∈ slab d, x ∉ core d → f x = c) : EqOn (plate f) f (slab d) := by
  intro x hx
  unfold plate
  by_cases e : wrap x = x
  · rw [e]
  exact (h _ (wrap_slab _) (mt (unwrap_core hx) e)).trans (h _ hx (mt wrap_core e)).symm

lemma torus_translate (x y : V d) : torus (y+(wrap x-x)) = torus y := by
  have e := torus_add (wrap x-x) x
  rw [sub_add_cancel,torus_wrap] at e
  rw [torus_add,show torus (wrap x-x) = 0 from add_right_cancel (e.symm.trans (zero_add _).symm),
    add_zero]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem plate_smooth {f : V d → E} {c : E}
    (h : ∀ x ∈ slab d, x ∉ core d → f x = c)
    (s : ∀ x ∈ slab d, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ (plate f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let g := fun y => y + (wrap x - x)
  have m : g x ∈ slab d := by simpa [g,add_comm] using wrap_slab x
  have r : ContDiff ℝ ∞ g := contDiff_id.add contDiff_const
  apply ((s _ m).comp x r.contDiffAt).congr_of_eventuallyEq
  filter_upwards [r.continuous.continuousAt.eventually (isOpen_ball.eventually_mem m)] with y hy
  exact (plate_periodic f y (g y) (torus_translate _ _).symm).trans (plate_eq h hy)
end SmallHodge.Spectral.Lattice

-- CollapseCell
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {d : ℕ}

def bump : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
def shade (x : V d) := ∏ i, bump (x i - 1/2)
def shrink (x : V d) := mid d + shade x • (x - mid d)
def collapse (x : V d) := plate shrink x

lemma shade_smooth (d : ℕ) : ContDiff ℝ ∞ (shade (d := d)) := by
  unfold shade
  apply contDiff_prod (f := fun (i : Fin d) (x : V d) => bump (x i - 1/2))
  intro i _
  exact bump.contDiff.comp ((ContinuousLinearMap.proj i : V d →L[ℝ] ℝ).contDiff.sub contDiff_const)

lemma shade_one {x : V d} (h : x ∈ inner d) : shade x = 1 := by
  have u : ‖x - mid d‖ < 1/8 := by rw [← dist_eq_norm];exact h
  apply Finset.prod_eq_one
  intro i _
  apply bump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_pi_norm (x-mid d) i).trans u.le

lemma shade_zero {x : V d} (h : x ∉ core d) : shade x = 0 := by
  have e : ∃ i, 1/4 < ‖x i-1/2‖ := by
    by_contra! l
    apply h
    rw [core,mem_closedBall,dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)).mpr l
  obtain ⟨i,hi⟩ := e
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply bump.zero_of_le_dist
  rw [dist_zero_right]
  exact hi.le

lemma shade_le (x : V d) : ‖shade x‖ ≤ 1 := by
  unfold shade
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun _ _ => bump.nonneg)]
  exact Finset.prod_le_one (fun _ _ => bump.nonneg) (fun _ _ => bump.le_one)

lemma shrink_fixed {x : V d} (h : x ∈ inner d) : shrink x = x := by
  rw [shrink,shade_one h,one_smul,add_sub_cancel]

lemma shrink_constant {x : V d} (h : x ∉ core d) : shrink x = mid d := by
  rw [shrink,shade_zero h,zero_smul,add_zero]

lemma shrink_core (x : V d) : shrink x ∈ core d := by
  by_cases m : x ∈ core d
  · rw [core,mem_closedBall,shrink,dist_eq_norm,add_sub_cancel_left,norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (shade_le x)).trans ?_
    rw [← dist_eq_norm]
    exact m
  rw [shrink_constant m]
  exact inner_core _ (inner_mid _)

lemma collapse_core (x : V d) : collapse x ∈ core d := shrink_core (wrap x)
lemma collapse_room (x : V d) : collapse x ∈ room d := core_room _ (collapse_core _)
lemma collapse_periodic (d : ℕ) : Periodic (collapse (d := d)) := plate_periodic _
lemma collapse_smooth (d : ℕ) : ContDiff ℝ ∞ (collapse (d := d)) := by
  apply plate_smooth (c := mid d) (fun _ _ n => shrink_constant n)
  have s := shade_smooth d
  have h : ContDiff ℝ ∞ (shrink (d := d)) := by unfold shrink; fun_prop
  exact fun _ _ => h.contDiffAt

lemma collapse_fixed {x : V d} (m : x ∈ inner d) : collapse x = x := by
  rw [collapse,plate,wrap_core (inner_core _ m),shrink_fixed m]
end SmallHodge.Spectral.Lattice

-- NestedCut
namespace SmallHodge.Spectral.Lattice
open Set Filter
open scoped Topology ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

structure Nested (A : Grid X d) where
  b : E → ℝ
  ψ : E → ℝ
  sm : ContDiff ℝ ∞ b
  big : ContDiff ℝ ∞ ψ
  K : Set E
  L : Set E
  closed : IsClosed K
  outer : IsClosed L
  sub : K ⊆ L
  left : ∀ z, z ∉ K → b z = 0
  right : ∀ z, z ∉ L → ψ z = 0
  one : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ψ w = 1
  fit : ∀ z ∈ L, z ∈ X → A.G z ∈ inner d ∧ A.F (A.G z) = z

namespace Nested
variable {A : Grid X d} (H : Nested A)

def central := interior {x | H.b x = 1}

lemma value {x} (h : x ∈ H.central) : H.b x = 1 := (show x ∈ {x | H.b x = 1} from interior_subset h)

lemma outer_at {x} (h : x ∈ X) (hx : H.b x ≠ 0) :
    A.G x ∈ inner d ∧ A.F (A.G x) = x ∧ H.ψ x = 1 := by
  have m : x ∈ H.K := Classical.byContradiction fun e => hx (H.left _ e)
  obtain ⟨t,w⟩ := H.fit _ (H.sub m) h
  exact ⟨t,w,(H.one _ m).self_of_nhds⟩
variable [FiniteDimensional ℝ E]
set_option maxHeartbeats 500000 in
theorem exists_cut (A : Grid X d) (x : E) (center : A.F (mid d) = x) :
    ∃ H : Nested A, x ∈ H.central := by
  have inroom := core_room _ (inner_core _ (inner_mid d))
  have e : A.G x = mid d := by rw [← center,A.coord _ inroom]
  have t : ∀ᶠ z in 𝓝 x, z ∈ X → A.G z ∈ inner d ∧ A.F (A.G z) = z := by
    have near := A.near _ inroom
    rw [center] at near
    have m : A.G x ∈ inner d := e.symm ▸ inner_mid _
    filter_upwards [near,A.regG.continuous.continuousAt.eventually
      (Metric.isOpen_ball.eventually_mem m)] with z hz h
    exact fun hX => ⟨h,hz hX⟩
  obtain ⟨r,hr,h⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp t
  let c : ContDiffBump (toEuclidean x) := ⟨r/8,r/4,by positivity,by linarith only [hr]⟩
  let p : ContDiffBump (toEuclidean x) := ⟨r/2,r,by positivity,by linarith only [hr]⟩
  have cc : ContDiff ℝ ∞ (fun z => c (toEuclidean z)) :=
    c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
  have cp : ContDiff ℝ ∞ (fun z => p (toEuclidean z)) :=
    p.contDiff.comp (ContinuousLinearEquiv.contDiff _)
  let H : Nested A := {
    b := fun z => c (toEuclidean z)
    ψ := fun z => p (toEuclidean z)
    sm := cc
    big := cp
    K := Euclidean.closedBall x (r/4)
    L := Euclidean.closedBall x r
    closed := Euclidean.isClosed_closedBall
    outer := Euclidean.isClosed_closedBall
    sub := fun z m => le_trans (show dist (toEuclidean z) (toEuclidean x) ≤ r/4 from m) (by linarith only [hr] : r/4 ≤ r)
    left := fun z n => c.zero_of_le_dist (show r/4 ≤ dist (toEuclidean z) (toEuclidean x) from (lt_of_not_ge n).le)
    right := fun z n => p.zero_of_le_dist (show r ≤ dist (toEuclidean z) (toEuclidean x) from (lt_of_not_ge n).le)
    one := by
      intro z hz
      have q : z ∈ Euclidean.ball x (r/2) := lt_of_le_of_lt (show dist (toEuclidean z) (toEuclidean x) ≤ r/4 from hz) (by linarith only [hr] : r/4 < r/2)
      filter_upwards [Euclidean.isOpen_ball.mem_nhds q] with w hw
      exact p.one_of_mem_closedBall (Metric.ball_subset_closedBall (show toEuclidean w ∈ Metric.ball (toEuclidean x) (r/2) from hw))
    fit := fun _ hL => h hL }
  refine ⟨H,?_⟩
  change x ∈ interior {w | c (toEuclidean w) = 1}
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Euclidean.ball_mem_nhds (x := x) (by positivity : 0 < r/8)] with y hy
  change c (toEuclidean y) = 1
  exact c.one_of_mem_closedBall (Metric.ball_subset_closedBall (show toEuclidean y ∈ Metric.ball (toEuclidean x) (r/8) from hy))
end Nested
end SmallHodge.Spectral.Lattice

-- PeriodicSupport
namespace SmallHodge.Spectral.Lattice
open Filter Set Metric
open scoped ContDiff Topology
variable {d : ℕ} {K : Set (V d)}

def periodicSet (K : Set (V d)) := wrap ⁻¹' K

lemma periodicSet_closed (ck : IsClosed K) (sub : K ⊆ core d) : IsClosed (periodicSet K) := by
  have ct := (quotient d).continuous
  have e : periodicSet K = torus ⁻¹' (torus '' K) := by
    ext x
    constructor
    · intro hx
      exact ⟨wrap x,hx,torus_wrap x⟩
    rintro ⟨y,hy,eq⟩
    have w : wrap x = wrap y := plate_periodic id x y eq.symm
    change wrap x ∈ K
    rw [w,wrap_core (sub hy)]
    exact hy
  rw [e]
  exact (((core_compact d).of_isClosed_subset ck sub).image ct).isClosed.preimage ct
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {A : Grid X d}

namespace Nested
variable (H : Nested A)

lemma small {x : V d} (h : x ∈ room d) (m : A.F x ∈ H.L) : x ∈ inner d := by
  have a := (H.fit _ m (A.lands h)).1
  rw [A.coord x h] at a
  exact a

lemma vanish {x : V d} (h : x ∈ slab d) (e : x ∉ core d) : H.ψ (A.F x) = 0 :=
  H.right _ fun m => e (inner_core _ (H.small (slab_room _ h) m))

def active := periodicSet (core d ∩ A.F ⁻¹' H.K)

lemma closed_active : IsClosed H.active :=
  periodicSet_closed ((core_compact d).isClosed.inter
    (H.closed.preimage A.regF.continuous)) inter_subset_left

lemma in_active {x : V d} (h : x ∈ slab d) (e : x ∈ H.active) :
    x ∈ core d ∧ A.F x ∈ H.K := by
  change wrap x ∈ core d ∧ A.F (wrap x) ∈ H.K at e
  rwa [unwrap_core h e.1] at e

lemma near_active {x : V d} (h : x ∈ slab d) (e : x ∈ H.active) :
    ∀ᶠ y in 𝓝 x, H.ψ (A.F y) = 1 :=
  A.regF.continuous.continuousAt.eventually (H.one _ (H.in_active h e).2)

def outerField (f : V d → ℂ) := plate (fun x => (H.ψ (A.F x) : ℂ) * f x)

lemma outer_slab (f : V d → ℂ) {x : V d} (h : x ∈ slab d) :
    H.outerField f x = (H.ψ (A.F x) : ℂ) * f x :=
  plate_eq (c := 0) (f := fun x => (H.ψ (A.F x) : ℂ) * f x)
    (fun y hy ey => by simp [H.vanish hy ey]) h

lemma test_outer {f : V d → ℂ} (s : ∀ x ∈ slab d, ContDiffAt ℝ ∞ f x) :
    Test (H.outerField f) := by
  refine ⟨plate_smooth (c := 0) (fun x hx ex => by simp [H.vanish hx ex]) ?_,
    plate_periodic _⟩
  intro x hx
  exact (Complex.ofRealCLM.contDiff.comp (H.big.comp A.regF)).contDiffAt.mul (s x hx)

lemma outer_active (f : V d → ℂ) {x : V d} (h : x ∈ slab d) (e : x ∈ H.active) :
    H.outerField f =ᶠ[𝓝 x] f := by
  filter_upwards [H.near_active h e,isOpen_ball.mem_nhds h] with y hy m
  rw [H.outer_slab f m,hy,Complex.ofReal_one,one_mul]
end Nested
end SmallHodge.Spectral.Lattice

-- WindowReverse
namespace SmallHodge.Spectral.Lattice
open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ}

structure Window (d : ℕ) where
  P : Patch d
  w : V d → ℂ
  smooth : P.Cut w

namespace Window
variable (U W : Window d)

def act (f : V d → ℂ) (x : V d) := U.w x * f (U.P.φ x)

lemma reg {f : V d → ℂ} (hf : Continuous f) : Continuous (U.act f) :=
  U.smooth.1.continuous.mul (hf.comp U.P.smooth.continuous)

lemma zero (f : V d → ℂ) (x : V d) (hx : x ∉ U.P.K) : U.act f x = 0 := by
  rw [act,U.smooth.2 x hx,zero_mul]

structure Reverse (U W : Window d) : Prop where
  image : U.P.φ '' U.P.K = W.P.K
  inverse : ∀ x ∈ U.P.K, W.P.φ (U.P.φ x) = x
  density : ∀ x ∈ U.P.K, star (U.w x) = (U.P.density x : ℂ) * W.w (U.P.φ x)

lemma restrict {f : V d → ℝ} (h : ∀ x, x ∉ U.P.K → f x = 0) :
    ∫ x in cell d, f x = ∫ x in U.P.K, f x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell d)
        (fun x hx => h x (mt (@U.P.domain x) hx)),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := U.P.K) h]

theorem transpose (h : U.Reverse W) (f g : V d → ℂ) :
    cellPair (U.act f) g = cellPair f (W.act g) := by
  let u := fun x => (star (U.act f x) * g x).re
  let w := fun y => (star (f y) * W.act g y).re
  have zu (x) (hx : x ∉ U.P.K) : u x = 0 := by simp [u,U.zero f x hx]
  have zw (y) (hy : y ∉ W.P.K) : w y = 0 := by simp [w,W.zero g y hy]
  unfold cellPair
  rw [U.restrict zu,W.restrict zw,← h.image,
    integral_image_eq_integral_abs_det_fderiv_smul (f' := fderiv ℝ U.P.φ) volume
      U.P.compact.measurableSet
      (fun x _ => (U.P.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) U.P.inj]
  apply setIntegral_congr_fun U.P.compact.measurableSet
  intro x hx
  change (star (U.w x * f (U.P.φ x)) * g x).re =
    U.P.density x * (star (f (U.P.φ x)) * (W.w (U.P.φ x) * g (W.P.φ (U.P.φ x)))).re
  rw [star_mul,h.density _ hx,h.inverse _ hx,← Complex.re_ofReal_mul]
  exact congrArg Complex.re (by ring)
end Window
end SmallHodge.Spectral.Lattice

-- WeightedWindow
namespace SmallHodge.Spectral.Lattice
open Filter Set
open scoped ContDiff Topology
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

structure Density (d : ℕ) where
  val : V d → ℝ
  reg : ∀ x ∈ room d, ContDiffAt ℝ ∞ val x
  pos : ∀ x ∈ room d, 0 < val x

structure Port (X : Set E) (d : ℕ) where
  A : Grid X d
  cut : Nested A
  ρ : Density d

namespace Port
variable (P Q : Port X d)

def factor (x : V d) := shade x * P.cut.ψ (P.A.F x) * Q.cut.ψ (P.A.F x) *
  P.ρ.val x / Q.ρ.val (P.A.change Q.A x)

lemma factor_zero (x : V d) (e : x ∉ P.A.overlap Q.A) : P.factor Q x = 0 := by
  unfold factor
  by_cases m : x ∈ core d
  · have zero : Q.cut.ψ (P.A.F x) = 0 := by
      apply Q.cut.right
      intro h
      obtain ⟨s,t⟩ := Q.cut.fit _ h (P.A.lands (core_room _ m))
      exact e ⟨m,_,inner_core _ s,t⟩
    rw [zero,mul_zero,zero_mul,zero_div]
  rw [shade_zero m,zero_mul,zero_mul,zero_mul,zero_div]

lemma factor_slab {x} (h : x ∈ slab d) : P.factor Q x =
    P.cut.ψ (P.A.F x) * Q.cut.ψ (P.A.F x) * P.ρ.val x / Q.ρ.val (P.A.change Q.A x) := by
  unfold factor
  by_cases e : P.A.F x ∈ P.cut.L
  · rw [shade_one (P.cut.small (slab_room _ h) e),one_mul]
  rw [P.cut.right _ e,mul_zero]

lemma factor_smooth (x) (hx : x ∈ P.A.overlap Q.A) : ContDiffAt ℝ ∞ (P.factor Q) x := by
  have y := core_room _ (P.A.on_overlap Q.A hx).1
  exact ((((shade_smooth d).contDiffAt.mul
    (P.cut.big.comp P.A.regF).contDiffAt).mul
    (Q.cut.big.comp P.A.regF).contDiffAt).mul (P.ρ.reg _ (core_room d hx.1))).div
      ((Q.ρ.reg _ y).comp x (P.A.change_reg Q.A).contDiffAt) (Q.ρ.pos _ y).ne'

def window (u : V d → ℂ) (reg : ∀ x ∈ P.A.overlap Q.A, ContDiffAt ℝ ∞ u x) :
    Window d where
  P := P.A.patch Q.A
  w := fun x => (P.factor Q x : ℂ) * u x
  smooth := by
    have out (x) (hx : x ∉ P.A.overlap Q.A) : (P.factor Q x : ℂ) * u x = 0 := by
      rw [P.factor_zero Q x hx,Complex.ofReal_zero,zero_mul]
    refine ⟨contDiff_iff_contDiffAt.mpr ?_,out⟩
    intro x
    by_cases m : x ∈ P.A.overlap Q.A
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (P.factor_smooth Q x m)).mul (reg _ m)
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(P.A.overlap_compact Q.A).isClosed.isOpen_compl.mem_nhds m] with y hy
    exact out _ hy

def Compatible : Prop := ∀ x ∈ P.A.overlap Q.A, P.ρ.val x ^ 2 =
  (P.A.patch Q.A).density x * Q.ρ.val (P.A.change Q.A x) ^ 2

theorem factor_reverse (h : P.Compatible Q) (x) (hx : x ∈ P.A.overlap Q.A) :
    P.factor Q x = (P.A.patch Q.A).density x * Q.factor P (P.A.change Q.A x) := by
  obtain ⟨t,e⟩ := P.A.on_overlap Q.A hx
  rw [P.factor_slab Q (core_slab _ hx.1),Q.factor_slab P (core_slab _ t),P.A.inverse _ hx,e]
  have a := P.ρ.pos _ (core_room _ hx.1)
  have b := Q.ρ.pos _ (core_room _ t)
  field_simp
  linear_combination P.cut.ψ (P.A.F x) * Q.cut.ψ (P.A.F x) * h x hx

theorem reverse (h : P.Compatible Q) (u v : V d → ℂ) (ru rv)
    (e : ∀ x ∈ P.A.overlap Q.A, star (u x) = v (P.A.change Q.A x)) :
    (P.window Q u ru).Reverse (Q.window P v rv) := by
  refine ⟨P.A.onto Q.A,fun _ hx => P.A.inverse Q.A hx,fun x hx => ?_⟩
  change star ((P.factor Q x : ℂ) * u x) =
    ((P.A.patch Q.A).density x:ℂ) * ((Q.factor P (P.A.change Q.A x):ℂ) * v (P.A.change Q.A x))
  rw [star_mul,P.factor_reverse Q h _ hx,e x hx,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring
end Port
end SmallHodge.Spectral.Lattice

-- MetricDensity
namespace SmallHodge.Spectral.Lattice
open scoped Matrix ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

namespace Grid
variable (A B : Grid X d) (g : AmbientMetric E)

def derivative (x : V d) := LinearMap.toMatrix' (fderiv ℝ (A.change B) x).toLinearMap

lemma derivative_det (x) : (A.derivative B x).det = (fderiv ℝ (A.change B) x).det :=
  LinearMap.det_toMatrix' _

lemma derivative_apply (x : V d) (i j) :
    A.derivative B x i j = fderiv ℝ (A.change B) x (axis j) i := rfl

lemma gram_change {x} (h : x ∈ A.overlap B) :
    A.gram g x = (A.derivative B x)ᵀ * (B.gram g (A.change B x) * A.derivative B x) := by
  ext i j
  change g.B (fderiv ℝ A.F x (axis i)) (fderiv ℝ A.F x (axis j)) = _
  rw [← A.chain B h,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    B.gram_value]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,
    derivative_apply,Pi.star_apply,star_trivial]

lemma det_change {x} (h : x ∈ A.overlap B) :
    (A.gram g x).det = (A.patch B).density x ^ 2 * (B.gram g (A.change B x)).det := by
  rw [A.gram_change B g h,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    derivative_det,Patch.density,sq_abs]
  change _ = (fderiv ℝ (A.change B) x).det ^ 2 * _
  ring

def density : Density d where
  val x := Real.sqrt (Real.sqrt (A.gram g x).det)
  pos x h := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (A.gram_pos g h).det_pos)
  reg x h := by
    have pos := (A.gram_pos g h).det_pos
    exact ((A.gram_det_smooth g).contDiffAt.sqrt pos.ne').sqrt (Real.sqrt_pos.mpr pos).ne'

lemma density_sq {x} (h : x ∈ room d) :
    (A.density g).val x ^ 2 = Real.sqrt (A.gram g x).det :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

def port (c : Nested A) : Port X d := ⟨A,c,A.density g⟩

theorem compatible (c : Nested A) (t : Nested B) :
    (A.port g c).Compatible (B.port g t) := by
  intro x h
  change x ∈ A.overlap B at h
  change (A.density g).val x ^ 2 =
    (A.patch B).density x * (B.density g).val (A.change B x) ^ 2
  rw [A.density_sq g (core_room _ h.1),B.density_sq g
    (core_room _ (A.on_overlap B h).1),A.det_change B g h,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (show 0 ≤ (A.patch B).density x from abs_nonneg _)]
end Grid
end SmallHodge.Spectral.Lattice

-- FrameVolume
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)
open scoped Matrix

def matrix (x : V r) := Matrix.of (fun i => P.w i x)
def volume (x : V r) := (P.matrix x).det

lemma congruence {x} (hx : x ∈ room r) :
    P.matrix x * (A.gram g x * (P.matrix x)ᵀ) = 1 := by
  ext i j
  rw [Matrix.one_apply,← P.orth x hx,A.gram_value]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,
    Pi.star_apply,star_trivial,matrix,Matrix.of_apply]

lemma density_relation {x} (hx : x ∈ room r) :
    (A.density g).val x ^ 4 * P.volume x ^ 2 = 1 := by
  have h := congrArg Matrix.det (P.congruence hx)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,A.density_sq g hx,
    Real.sq_sqrt (A.gram_pos g hx).det_pos.le,volume,← h]
  ring

def traceTerm (x h : V r) :=
  ∑ i, P.dual i x (fderiv ℝ A.F x (fderiv ℝ (P.w i) x h))

lemma update_det {x} (hx : x ∈ room r) (i : Fin r) (v : V r) :
    detAlt r (Function.update (fun j => P.w j x) i v) =
      P.dual i x (fderiv ℝ A.F x v) * P.volume x := by
  let T := (detAlt r).toContinuousLinearMap (fun j => P.w j x) i
  change T v = _
  conv_lhs => rw [← P.expand hx v]
  rw [map_sum,Finset.sum_eq_single i]
  · rw [map_smul]
    have e : T (P.w i x) = P.volume x := by
      change detAlt r (Function.update (fun j => P.w j x) i ((fun j => P.w j x) i)) = _
      rw [Function.update_eq_self]
      rfl
    rw [e,smul_eq_mul]
  · intro j _ ne
    rw [map_smul]
    have z : T (P.w j x) = 0 := by
      apply (detAlt r).map_eq_zero_of_eq (i := i) (j := j) _ _ ne.symm
      simp [ne]
    rw [z,smul_zero]
  · simp

lemma regular_volume {x} (hx : x ∈ room r) : DifferentiableAt ℝ P.volume x :=
  (differentiableAt_const (detAlt r)).continuousAlternatingMap_apply
    (g := P.w) (fun i => (P.reg i x hx).differentiableAt (by simp))

lemma derivative_volume {x} (hx : x ∈ room r) (h : V r) :
    fderiv ℝ P.volume x h = P.traceTerm x h * P.volume x := by
  have e := fderiv_continuousAlternatingMap_apply_apply
    (differentiableAt_const (𝕜 := ℝ) (x := x) (detAlt r))
    (g := P.w) (fun i => (P.reg i x hx).differentiableAt (by simp)) h
  simp only [fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,
    P.update_det hx,← Finset.sum_mul] at e
  change fderiv ℝ P.volume x h = 0 + P.traceTerm x h * P.volume x at e
  rwa [zero_add] at e
end GridFrame
end SmallHodge.Spectral.Lattice

-- DensityTrace
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)

def logSlope (A : Grid X r) (g : AmbientMetric E) (x h : V r) :=
  fderiv ℝ (A.density g).val x h / (A.density g).val x

lemma slope_reg (A : Grid X r) (g : AmbientMetric E) (h : V r) {x} (hx : x ∈ room r) :
    ContDiffAt ℝ ∞ (fun y => logSlope A g y h) x := by
  have s := (A.density g).reg x hx
  exact ((s.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).div s
    ((A.density g).pos _ hx).ne'

lemma logarithm {x} (hx : x ∈ room r) (h : V r) :
    2 * logSlope A g x h + P.traceTerm x h = 0 := by
  let R := (A.density g).val
  have e : R ^ 4 * P.volume ^ 2 =ᶠ[𝓝 x] (fun _ => 1) :=
    (isOpen_ball.eventually_mem hx).mono fun _ hy => P.density_relation hy
  have r' : DifferentiableAt ℝ R x := ((A.density g).reg _ hx).differentiableAt (by simp)
  have v' := P.regular_volume hx
  have t := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_mul (r'.pow 4) (v'.pow 2),fderiv_pow 4 r',fderiv_pow 2 v',fderiv_fun_const] at t
  have u := DFunLike.congr_fun t h
  simp only [Pi.pow_apply,Pi.zero_apply,_root_.zero_apply,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul,nsmul_eq_mul,P.derivative_volume hx] at u
  norm_num at u
  have z : R x ^ 4 * P.volume x ^ 2 = 1 := P.density_relation hx
  have m : R x ≠ 0 := ((A.density g).pos _ hx).ne'
  change 2 * (fderiv ℝ R x h / R x) + P.traceTerm x h = 0
  field_simp
  linear_combination (R x / 2) * u -
    (2 * fderiv ℝ R x h + R x * P.traceTerm x h) * z
end GridFrame
end SmallHodge.Spectral.Lattice

-- FrameConnection
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}

namespace GridFrame
variable (P : GridFrame A g)

def spin (x h : V r) (a b : Fin r) : ℝ :=
  P.dual a x (fderiv ℝ (P.tangent b) x h)

def conn (x h : V r) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b => (P.spin x h a b : ℂ)

lemma spin_reg (a b : Fin r) (h : V r) {x} (hx : x ∈ room r) :
    ContDiffAt ℝ ∞ (fun y => P.spin y h a b) x :=
  (P.smooth_dual a hx).clm_apply
    (((P.smooth_tangent b hx).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

lemma skew_add {x} (hx : x ∈ room r) (h : V r) (a b) :
    P.spin x h a b + P.spin x h b a = 0 := by
  have e : (fun y => P.dual a y (P.tangent b y)) =ᶠ[𝓝 x]
      (fun _ => if a = b then 1 else 0) :=
    (isOpen_ball.eventually_mem hx).mono (fun _ hy => P.coord hy a b)
  have d := (P.smooth_tangent a hx).differentiableAt (by simp)
  have t : HasFDerivAt (P.dual a) (g.B.comp (fderiv ℝ (P.tangent a) x)) x :=
    g.B.hasFDerivAt.comp x d.hasFDerivAt
  have u := (P.smooth_tangent b hx).differentiableAt (by simp)
  have l := e.fderiv_eq (𝕜 := ℝ)
  rw [(t.clm_apply u.hasFDerivAt).fderiv,fderiv_fun_const] at l
  have w := DFunLike.congr_fun l h
  change P.spin x h a b + g.B (fderiv ℝ (P.tangent a) x h) (P.tangent b x) = 0 at w
  rw [g.sym] at w
  exact w

lemma spin_skew {x} (hx : x ∈ room r) (h : V r) (a b) :
    P.spin x h a b = -P.spin x h b a := eq_neg_of_add_eq_zero_left (P.skew_add hx h a b)

lemma conn_skew {x} (hx : x ∈ room r) (h : V r) (a b) :
    P.conn x h a b = -P.conn x h b a := by
  simp only [conn,Matrix.of_apply,P.spin_skew hx h a b,Complex.ofReal_neg]

lemma conn_adjoint {x} (hx : x ∈ room r) (h : V r) :
    (P.conn x h).conjTranspose = -P.conn x h := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply]
  rw [← P.conn_skew hx h]
  exact Complex.conj_ofReal _
end GridFrame
end SmallHodge.Spectral.Lattice

-- FrameDivergence
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)

lemma trace_change {x} (hx : x ∈ room r) (L : V r →L[ℝ] V r) :
    (∑ i, L (axis i) i) = ∑ a, P.dual a x (fderiv ℝ A.F x (L (P.w a x))) := by
  have e (i : Fin r) : L (axis i) i =
      ∑ a, P.w a x i * P.dual a x (fderiv ℝ A.F x (L (axis i))) := by
    have t := congrFun (P.expand hx (L (axis i))) i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at t
    exact t.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [axis_expand (P.w a x)]
  simp only [map_sum,map_smul,smul_eq_mul]

lemma spin_diag {x} (hx : x ∈ room r) (h) (i) : P.spin x h i i = 0 := by
  linarith [P.skew_add hx h i i]

lemma spin_derivative {x} (hx : x ∈ room r) (h : V r) (b a) :
    P.spin x h b a =
      P.dual b x (fderiv ℝ A.F x (fderiv ℝ (P.w a) x h)) +
      P.dual b x (fderiv ℝ (fderiv ℝ A.F) x h (P.w a x)) := by
  have d : DifferentiableAt ℝ (fderiv ℝ A.F) x :=
    (A.regF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  unfold spin tangent
  rw [fderiv_clm_apply d ((P.reg a x hx).differentiableAt (by simp)),
    _root_.add_apply,map_add]
  rfl

lemma torsion {x} (hx : x ∈ room r) (b a) :
    P.spin x (P.w b x) b a =
      P.dual b x (fderiv ℝ A.F x (fderiv ℝ (P.w a) x (P.w b x))) -
      P.dual b x (fderiv ℝ A.F x (fderiv ℝ (P.w b) x (P.w a x))) := by
  have sym := A.regF.contDiffAt (x := x) |>.isSymmSndFDerivAt (by
    simp <;> exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have e := P.spin_diag hx (P.w a x) b
  rw [P.spin_derivative hx] at e
  rw [P.spin_derivative hx,sym.eq (P.w b x) (P.w a x)]
  linarith

theorem divergence {x} (hx : x ∈ room r) (a) :
    (∑ i, fderiv ℝ (P.w a) x (axis i) i) + 2 * logSlope A g x (P.w a x) =
      ∑ b, P.spin x (P.w b x) b a := by
  simp only [P.torsion hx,Finset.sum_sub_distrib]
  rw [P.trace_change hx,eq_neg_of_add_eq_zero_left (P.logarithm hx (P.w a x)),← sub_eq_add_neg]
  rfl
end GridFrame
end SmallHodge.Spectral.Lattice

-- ExteriorConnection
namespace SmallHodge.Exterior
open Finset Matrix
open scoped Matrix
variable {ι : Type} [LinearOrder ι] {q : ℕ}
  {H : Type} [AddCommGroup H] [Module ℝ H]
variable [Fintype ι]

def action (K : Matrix ι ι ℂ) : ∀ q, Matrix (Sector ι q) (Sector ι q) ℂ
  | 0 => 0
  | q+1 => ∑ i, ∑ j, K i j • (create q i * contract q j)

lemma action_adjoint (K : Matrix ι ι ℂ) (q : ℕ) : (action K q)ᴴ = action Kᴴ q := by
  cases q with
  | zero => simp [action]
  | succ q =>
    simp only [action,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
      contract,conjTranspose_conjTranspose,conjTranspose_apply]
    rw [sum_comm]

lemma action_neg (K : Matrix ι ι ℂ) (q : ℕ) : action (-K) q = -action K q := by
  cases q <;> simp [action,Finset.sum_neg_distrib]

lemma skew (K : Matrix ι ι ℂ) (h : Kᴴ = -K) (q : ℕ) :
    (action K q)ᴴ = -action K q := by rw [action_adjoint,h,action_neg]

lemma anti_contract (q : ℕ) (i j : ι) :
    contract q i * contract (q+1) j = -(contract q j * contract (q+1) i) :=
  plane_swap q j i

lemma step (q : ℕ) (i j a : ι) :
    contract (q+1) a * (create (q+1) i * contract (q+1) j) -
      (create q i * contract q j) * contract (q+1) a =
      if i = a then contract (q+1) j else 0 := by
  have h := eq_sub_of_add_eq' (basis_identity q i a)
  rw [← Matrix.mul_assoc,h,Matrix.sub_mul,
    Matrix.mul_assoc (create q i) (contract q a),anti_contract q a j,
    Matrix.mul_neg,← Matrix.mul_assoc]
  split <;> simp

lemma commute_contract (K : Matrix ι ι ℂ) (q : ℕ) (a : ι) :
    contract q a * action K (q+1) - action K q * contract q a =
      ∑ j, K a j • contract q j := by
  cases q with
  | zero =>
    simp only [action,Matrix.zero_mul,sub_zero,Matrix.mul_sum,Matrix.mul_smul,
      ← Matrix.mul_assoc,vacuum]
    rw [sum_eq_single a]
    · simp
    · intro i _ ne
      simp [ne]
    · simp
  | succ q =>
    rw [action,action]
    simp only [Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib,Matrix.mul_smul,
      Matrix.smul_mul,← smul_sub,step]
    rw [sum_eq_single a]
    · simp
    · intro i _ ne
      simp [ne]
    · simp

lemma commute_plane (K : Matrix ι ι ℂ) (q : ℕ) (i j : ι) :
    plane q i j * action K (q+2) - action K q * plane q i j =
    (∑ b, K i b • plane q b j) + ∑ b, K j b • plane q i b := by
  have u := eq_add_of_sub_eq (commute_contract K (q+1) i)
  have t := eq_add_of_sub_eq (commute_contract K q j)
  rw [plane,Matrix.mul_assoc,u,Matrix.mul_add,← Matrix.mul_assoc (contract q j),t,
    Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc (action K q)]
  simp only [Matrix.mul_smul,Matrix.smul_mul,plane]
  abel
end SmallHodge.Exterior

-- ParallelContraction
namespace SmallHodge.Exterior
open Finset Matrix
open scoped Matrix
variable {ι : Type} [LinearOrder ι] {q : ℕ}
  {H : Type} [AddCommGroup H] [Module ℝ H]
variable [Fintype ι] {Y : Type} [Fintype Y]

namespace Planes
variable (P : Planes Y ι)

structure Unitary (K : Matrix ι ι ℂ) : Prop where
  skew : ∀ i j, K i j = -K j i
  same : ∀ i j, K (P.left i) (P.left j) = K (P.right i) (P.right j)
  cross : ∀ i j, K (P.left i) (P.right j) = -K (P.right i) (P.left j)
variable {P} {K : Matrix ι ι ℂ}
omit [LinearOrder ι] [Fintype ι] [Fintype Y] in
lemma Unitary.LR (h : P.Unitary K) (i j : Y) :
    K (P.left i) (P.right j) = K (P.left j) (P.right i) := by
  rw [h.cross,h.skew (P.right i),neg_neg]
omit [LinearOrder ι] [Fintype ι] [Fintype Y] in
lemma Unitary.RL (h : P.Unitary K) (i j : Y) :
    K (P.right i) (P.left j) = K (P.right j) (P.left i) := by
  rw [h.skew (P.right i),h.cross,neg_neg]

def piece (P : Planes Y ι) (K : Matrix ι ι ℂ) (q : ℕ) (i j : Y) :=
  (K (P.left i) (P.left j) • plane q (P.left j) (P.right i) +
    K (P.left i) (P.right j) • plane q (P.right j) (P.right i)) +
  (K (P.right i) (P.left j) • plane q (P.left i) (P.left j) +
    K (P.right i) (P.right j) • plane q (P.left i) (P.right j))
omit [Fintype Y] in
lemma Unitary.cancel (h : P.Unitary K) (q : ℕ) (i j : Y) :
    P.piece K q i j = -P.piece K q j i := by
  unfold piece
  rw [h.LR i j,h.RL i j,plane_swap q (P.right j) (P.right i),
    plane_swap q (P.left i) (P.left j),h.same i j,h.same j i,
    h.skew (P.right i) (P.right j),smul_neg,smul_neg,neg_smul,neg_smul]
  abel

theorem Unitary.preserved (h : P.Unitary K) (q : ℕ) :
    P.lower q * action K (q+2) = action K q * P.lower q := by
  have t : P.lower q * action K (q+2) - action K q * P.lower q =
      ∑ i, ∑ j, P.piece K q i j := by
    rw [lower,Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [commute_plane,← P.indices.sum_comp,← P.indices.sum_comp
      (fun b => K (P.right i) b • plane q (P.left i) b),
      Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [piece,Finset.sum_add_distrib,left,right]
  apply sub_eq_zero.mp
  rw [t]
  have e : (∑ i, ∑ j, P.piece K q i j) = -(∑ i, ∑ j, P.piece K q i j) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.cancel q i j
  apply Matrix.ext
  intro s u
  have w := congrArg (fun A => A s u) e
  rw [Matrix.neg_apply] at w
  have z := eq_neg_iff_add_eq_zero.mp w
  rw [← two_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)
end Planes
end SmallHodge.Exterior

-- NormalizedConnection
namespace SmallHodge.Exterior
open Finset Matrix
open scoped Matrix
variable {ι : Type} [LinearOrder ι] {q : ℕ}
  {H : Type} [AddCommGroup H] [Module ℝ H]
open SmallHodge.Spectral.Lattice
variable [Fintype ι]

def gamma (K : Matrix ι ι ℂ) (c : ℝ) (q : ℕ) :=
  unit⁻¹ • (action K q - (c : ℂ) • 1)

lemma unit_star : star unit = -unit := by
  simp [unit]

lemma gamma_adjoint {K : Matrix ι ι ℂ} (h : Kᴴ = -K) (c : ℝ) (q : ℕ) :
    (gamma K c q)ᴴ = unit⁻¹ • (action K q + (c : ℂ) • 1) := by
  rw [gamma,conjTranspose_smul,conjTranspose_sub,skew K h,conjTranspose_smul,
    conjTranspose_one,star_inv₀,unit_star,inv_neg,neg_smul,← smul_neg,neg_sub,
    sub_neg_eq_add,add_comm]
  simp

theorem gamma_lower {Y : Type} [Fintype Y] {P : Planes Y ι}
    {K : Matrix ι ι ℂ} (h : P.Unitary K) (c : ℝ) (q : ℕ) :
    P.lower q * gamma K c (q+2) = gamma K c q * P.lower q := by
  rw [gamma,gamma,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,h.preserved]

lemma top_adjoint (a : ι → ℝ) (q : ℕ) :
    (raise q (fun i => unit * (a i : ℂ)))ᴴ =
      (-unit) • drop q (fun i => (a i : ℂ)) := by
  rw [drop_star,drop,drop,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul,unit_star,Complex.star_def,Complex.conj_ofReal,smul_smul,mul_comm]

lemma commute_drop (K : Matrix ι ι ℂ) (q : ℕ) (a : ι → ℂ) :
    drop q a * action K (q+1) - action K q * drop q a =
      drop q (fun j => ∑ i, a i * K i j) := by
  simp only [drop,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← Finset.sum_sub_distrib,← smul_sub,commute_contract,Finset.smul_sum,
    smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

lemma top_transfer {K : Matrix ι ι ℂ} (h : Kᴴ = -K) (c : ℝ) (a : ι → ℝ) (q : ℕ) :
    let T := raise q (fun i => unit * (a i : ℂ))
    Tᴴ * gamma K c (q+1) - (gamma K c q)ᴴ * Tᴴ =
    -drop q (fun j => ∑ i, (a i : ℂ) * K i j) +
      ((2:ℂ)*c) • drop q (fun i => (a i : ℂ)) := by
  dsimp only
  rw [top_adjoint,gamma_adjoint h,gamma,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
    neg_mul,mul_inv_cancel₀ unit_ne,mul_neg,inv_mul_cancel₀ unit_ne,
    neg_one_smul,neg_one_smul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,← commute_drop,
    two_mul,add_smul]
  abel
end SmallHodge.Exterior

-- CoframeSquare
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}

namespace GridFrame
variable (P : GridFrame A g)

def eta (i : Fin r) (x : V r) (t : Fin r) : ℂ :=
  Lattice.unit * (P.w t (collapse x) i : ℂ)

def symbol : Field r := fun i j x =>
  ∑ t, (2 * Real.pi)^2 * P.w t (collapse x) i * P.w t (collapse x) j

lemma eta_star (i : Fin r) (x : V r) (t : Fin r) :
    star (P.eta i x t) = -P.eta i x t := by
  simp only [eta,Lattice.unit,Complex.star_def,map_mul,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,neg_mul]

lemma eta_gram (i j) (x : V r) :
    ∑ t, P.eta i x t * star (P.eta j x t) = (P.symbol i j x : ℂ) := by
  rw [symbol,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [P.eta_star]
  simp only [eta,Lattice.unit,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring_nf
  simp [Complex.I_sq]

lemma no_kernel {x} (hx : x ∈ room r) {ξ : V r} (nz : ξ ≠ 0) :
    ∃ t, ∑ i, P.w t x i * ξ i ≠ 0 := by
  by_contra! h
  let L : V r →ₗ[ℝ] ℝ := ∑ i, ξ i • LinearMap.proj i
  have z : L = 0 := by
    apply (P.basis hx).ext
    intro j
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,P.basis_apply,LinearMap.zero_apply]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (h j)
  apply nz
  funext i
  have e := LinearMap.congr_fun z (axis i)
  simpa [L,axis,LinearMap.sum_apply,Pi.single_apply] using e

lemma squares (x ξ : V r) :
    quadratic P.symbol x ξ =
      ∑ t, (2 * Real.pi)^2 * (∑ i, P.w t (collapse x) i * ξ i)^2 := by
  simp only [quadratic,symbol,Finset.sum_mul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_two (∑ i, P.w t (collapse x) i * ξ i),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma smooth_column (i t : Fin r) :
    ContDiff ℝ ∞ (fun x => P.w t (collapse x) i) :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_pi.mp
    ((P.reg t _ (collapse_room x)).comp x (collapse_smooth _).contDiffAt) i

def principal : Principal r where
  g := P.symbol
  smooth i j := ContDiff.sum fun t _ =>
    (contDiff_const.mul (P.smooth_column i t)).mul (P.smooth_column j t)
  periodic i j x y e := by simp only [symbol,collapse_periodic r x y e]
  positive x ξ nz := by
    rw [P.squares]
    obtain ⟨t,h⟩ := P.no_kernel (collapse_room x) nz
    exact Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨t,Finset.mem_univ _,mul_pos (by positivity) (sq_pos_of_ne_zero h)⟩
end GridFrame
end SmallHodge.Spectral.Lattice

-- ScalarBalance
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)
open scoped Matrix

def Gamma (q : ℕ) (i : Fin r) (x : V r) :=
  gamma (P.conn (collapse x) (axis i)) (logSlope A g (collapse x) (axis i)) q

def leading (q : ℕ) (i : Fin r) (x : V r) :=
  raise q (P.eta i x)

lemma spin_expansion (x h : V r) (a b) :
    P.spin x h a b = ∑ i, h i * P.spin x (axis i) a b := by
  conv_lhs => rw [axis_expand h]
  simp only [spin,map_sum,map_smul,smul_eq_mul]

lemma slope_expansion (A : Grid X r) (g : AmbientMetric E) (x h : V r) :
    logSlope A g x h = ∑ i, h i * logSlope A g x (axis i) := by
  conv_lhs => rw [axis_expand h]
  simp only [logSlope,map_sum,map_smul,smul_eq_mul,Finset.sum_div,mul_div_assoc]

lemma scalar_balance {x} (hx : x ∈ room r) (a) :
    (∑ i, (-(∑ b, P.w b x i * P.spin x (axis i) b a) +
      (2 * logSlope A g x (axis i)) * P.w a x i)) =
      -∑ i, fderiv ℝ (P.w a) x (axis i) i := by
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_comm]
  have t (i) : 2 * logSlope A g x (axis i) * P.w a x i =
      2 * (P.w a x i * logSlope A g x (axis i)) := by ring
  simp only [← P.spin_expansion,t,← Finset.mul_sum,← slope_expansion,← P.divergence hx]
  ring

lemma complex_balance {x} (hx : x ∈ room r) (a) :
    (∑ i, (-(∑ b, (P.w b x i : ℂ) * P.conn x (axis i) b a) +
      (2 * (logSlope A g x (axis i) : ℂ)) * (P.w a x i : ℂ))) =
      -∑ i, (fderiv ℝ (P.w a) x (axis i) i : ℂ) := by
  have t := congrArg Complex.ofReal (P.scalar_balance hx a)
  simp only [Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_ofNat] at t
  exact t

lemma transfer {x} (hx : x ∈ inner r) (q : ℕ) :
    (∑ i, ((P.leading q i x)ᴴ * P.Gamma (q+1) i x - (P.Gamma q i x)ᴴ * (P.leading q i x)ᴴ)) =
    -drop q (fun a => ∑ i, (fderiv ℝ (P.w a) x (axis i) i : ℂ)) := by
  have hr := core_room _ (inner_core _ hx)
  have e i := top_transfer (P.conn_adjoint hr (axis i)) (logSlope A g x (axis i))
    (fun a => P.w a x i) q
  let c := fun (i a : Fin r) => -(∑ b, (P.w b x i : ℂ) * P.conn x (axis i) b a) +
    (2 * (logSlope A g x (axis i) : ℂ)) * (P.w a x i : ℂ)
  trans ∑ i, drop q (c i)
  · apply Finset.sum_congr rfl
    intro i _
    have lead : P.leading q i x = raise q (fun a => Lattice.unit * (P.w a x i : ℂ)) := by
      unfold leading eta
      rw [collapse_fixed hx]
    rw [lead,Gamma,Gamma,collapse_fixed hx]
    refine (e i).trans ?_
    simp only [drop,c,Finset.smul_sum,smul_smul,add_smul,neg_smul,
      Finset.sum_add_distrib,Finset.sum_neg_distrib]
  simp only [drop]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_smul,← neg_smul]
  exact congrArg (· • contract q a) (P.complex_balance hr a)
end GridFrame
end SmallHodge.Spectral.Lattice

-- SymbolDivergence
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)
open scoped Matrix

lemma dsum {J : Type} [Fintype J] (F : J → V r → ℂ) (s : ∀ j, ContDiff ℝ ∞ (F j))
    (i : Fin r) (x : V r) :
    D i (fun y => ∑ j, F j y) x = ∑ j, D i (F j) x := by
  unfold D
  rw [fderiv_fun_sum (A := F) (fun j _ => (s j).differentiable (by simp) _),
    _root_.sum_apply,Finset.mul_sum]

lemma star_eta_smooth (i t) : ContDiff ℝ ∞ (fun y => star (P.eta i y t)) := by
  simp only [P.eta_star]
  exact ((contDiff_const (c := Lattice.unit)).mul (Complex.ofRealCLM.contDiff.comp (P.smooth_column i t))).neg

lemma derivative_star {x} (hx : x ∈ inner r) (i t) :
    D i (fun y => star (P.eta i y t)) x = -(fderiv ℝ (P.w t) x (axis i) i : ℂ) := by
  have h := (P.reg t x (core_room _ (inner_core _ hx))).differentiableAt (by simp)
  have e : (fun y => star (P.eta i y t)) =ᶠ[𝓝 x] fun y => -Lattice.unit * (P.w t y i : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [P.eta_star,eta,collapse_fixed hy,neg_mul]
  let l : V r →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have rc : HasFDerivAt (fun y => (P.w t y i : ℂ)) (l.comp (fderiv ℝ (P.w t) x)) x :=
    l.hasFDerivAt.comp x h.hasFDerivAt
  rw [D,e.fderiv_eq,(rc.const_mul (-Lattice.unit)).fderiv,_root_.smul_apply,smul_eq_mul]
  change Lattice.unit⁻¹ * (-Lattice.unit * (fderiv ℝ (P.w t) x (axis i) i : ℂ)) = _
  rw [← mul_assoc,mul_neg,inv_mul_cancel₀ unit_ne,neg_one_mul]

lemma adjoint_entry (s : Sector (Fin r) q) (t : Sector (Fin r) (q+1)) (i x) :
    star (P.leading q i x t s) =
      ∑ a, contract q a s t * star (P.eta i x a) := by
  rw [← Matrix.conjTranspose_apply,leading,drop_star]
  simp only [drop,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem balance {x} (hx : x ∈ inner r) (s : Sector (Fin r) q) (t : Sector (Fin r) (q+1)) :
    (∑ i, D i (fun y => star (P.leading q i y t s)) x) =
      (∑ i, ((P.leading q i x)ᴴ * P.Gamma (q+1) i x -
        (P.Gamma q i x)ᴴ * (P.leading q i x)ᴴ)) s t := by
  rw [P.transfer hx q]
  simp only [P.adjoint_entry]
  have e i := dsum (fun a y => contract q a s t * star (P.eta i y a))
    (fun a => contDiff_const.mul (P.star_eta_smooth i a)) i x
  simp only [e,d_const_mul (P.star_eta_smooth _ _),P.derivative_star hx,
    drop,Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul,mul_neg,Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
end GridFrame
end SmallHodge.Spectral.Lattice

-- GammaRegularity
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)
open Matrix

lemma test_conn (i a b : Fin r) :
    Test (fun x => P.conn (collapse x) (axis i) a b) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,fun x y h => ?_⟩
  · intro x
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((P.spin_reg a b _ (collapse_room x)).comp _ (collapse_smooth _).contDiffAt)
  · rw [collapse_periodic r x y h]

lemma test_action (s t : Sector (Fin r) q) (i) :
    Test (fun x => action (P.conn (collapse x) (axis i)) q s t) := by
  cases q with
  | zero => exact Test.const 0
  | succ q =>
    simp only [action,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Test.sum
    intro a
    apply Test.sum
    intro b
    exact (P.test_conn i a b).mul (Test.const _)

lemma test_slope (A : Grid X r) (g : AmbientMetric E) (i) :
    Test (fun x => (logSlope A g (collapse x) (axis i) : ℂ)) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,fun x y h => ?_⟩
  · intro x
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((slope_reg A g _ (collapse_room x)).comp _ (collapse_smooth _).contDiffAt)
  · rw [collapse_periodic r x y h]

lemma test_sub {f t : V r → ℂ} (s : Test f) (h : Test t) : Test (fun y => f y - t y) :=
  ⟨s.smooth.sub h.smooth,fun x y e => congrArg₂ (· - ·) (s.per _ _ e) (h.per _ _ e)⟩

lemma test_gamma (s t : Sector (Fin r) q) (i) : Test (fun x => P.Gamma q i x s t) := by
  simp only [Gamma,gamma,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  exact (Test.const _).mul (test_sub (P.test_action s t i)
    ((test_slope _ _ i).mul (Test.const _)))
end GridFrame
end SmallHodge.Spectral.Lattice

-- ActionFormula
namespace SmallHodge.Exterior
open Finset Matrix
open scoped Matrix
variable {ι : Type} [LinearOrder ι] {q : ℕ}
  {H : Type} [AddCommGroup H] [Module ℝ H]

lemma update_value (v : ι → H) (f : H [⋀^Fin (q+1)]→ₗ[ℝ] ℂ)
    (s : Sector ι (q+1)) (p : Fin (q+1)) (w : H) :
    f (Function.update (v ∘ order s) p w) =
      (-1 : ℂ)^p.val * readings v (f.curryLeft w) (omitAt s p) := by
  have h := f.map_insertNth p w (p.removeNth (v ∘ order s))
  rw [Fin.insertNth_removeNth,← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,
    Int.cast_neg,Int.cast_one,smul_eq_mul] at h
  rw [readings,← order_omit]
  exact h
variable [Fintype ι]

lemma action_succ (K : Matrix ι ι ℂ) (q : ℕ) :
    action K (q+1) = ∑ i, create q i * drop q (K i) := by
  simp only [action,drop,Matrix.mul_sum,Matrix.mul_smul]

lemma drop_read (v : ι → H) (f : H [⋀^Fin (q+1)]→ₗ[ℝ] ℂ)
    (b : ι → ℂ) (s : Sector ι q) :
    (drop q b *ᵥ readings v f) s =
      ∑ j, b j * readings v (f.curryLeft (v j)) s := by
  simp only [drop,Matrix.sum_mulVec,Matrix.smul_mulVec,contract_read,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem action_read (K : Matrix ι ι ℂ) (v : ι → H) (f : H [⋀^Fin q]→ₗ[ℝ] ℂ)
    (s : Sector ι q) :
    (action K q *ᵥ readings v f) s =
      ∑ p, ∑ j, K (order s p) j * f (Function.update (v ∘ order s) p (v j)) := by
  cases q with
  | zero => simp [action]
  | succ q =>
    rw [action_succ,Matrix.sum_mulVec,Finset.sum_apply]
    simp only [← Matrix.mulVec_mulVec]
    have e := alternate s (fun i t => (drop q (K i) *ᵥ readings v f) t)
    refine e.trans ?_
    apply sum_congr rfl
    intro p _
    rw [drop_read,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [update_value,mul_left_comm]
end SmallHodge.Exterior

-- FrameProjection
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)

def project (x : V r) : E →L[ℝ] E :=
  ∑ i, (P.dual i x).smulRight (P.tangent i x)

lemma project_value (x : V r) (v : E) :
    P.project x v = ∑ i, P.dual i x v • P.tangent i x := by
  simp only [project,_root_.sum_apply,ContinuousLinearMap.smulRight_apply]

lemma fixed {x} (hx : x ∈ room r) (v : V r) :
    P.project x (fderiv ℝ A.F x v) = fderiv ℝ A.F x v := by
  rw [P.project_value,P.expand_ambient hx]

lemma fixed_vec {x} (hx : x ∈ room r) (i) :
    P.project x (P.tangent i x) = P.tangent i x := P.fixed hx _

lemma project_regular {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {x : D} {f : D → V r} (s : ContDiffAt ℝ ∞ f x) (h : f x ∈ room r) (v : E) :
    ContDiffAt ℝ ∞ (fun y => P.project (f y) v) x := by
  simp only [P.project_value]
  apply ContDiffAt.sum
  intro i _
  exact (((P.smooth_dual _ h).comp x s).clm_apply contDiffAt_const).smul
    ((P.smooth_tangent _ h).comp x s)

lemma spin_action {x} (hx : x ∈ room r) (h : V r) (s : Sector (Fin r) q)
    (f : E [⋀^Fin q]→L[ℝ] ℂ) (p : Fin q) :
    (∑ j, P.conn x h (order s p) j *
      f (Function.update (P.vectors s x) p (P.tangent j x))) =
    -f (Function.update (P.vectors s x) p
      (P.project x (fderiv ℝ (P.tangent (order s p)) x h))) := by
  let L := f.toContinuousLinearMap (P.vectors s x) p
  change _ = -L (P.project x (fderiv ℝ (P.tangent (order s p)) x h))
  rw [P.project_value,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (P.spin x h (order s p) j : ℂ) * L (P.tangent j x) =
    -L (P.spin x h j (order s p) • P.tangent j x)
  rw [map_smul,Complex.real_smul,P.spin_skew hx h (order s p) j,
    Complex.ofReal_neg,neg_mul]

lemma projected_action {x} (hx : x ∈ room r) (h : V r) (s : Sector (Fin r) q)
    (f : E [⋀^Fin q]→L[ℝ] ℂ) :
    (Matrix.mulVec (action (P.conn x h) q) (fun t => f (P.vectors t x))) s =
    -∑ p, f (Function.update (P.vectors s x) p
      (P.project x (fderiv ℝ (P.tangent (order s p)) x h))) := by
  refine (action_read (P.conn x h) (fun i => P.tangent i x) f.toAlternatingMap s).trans ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => P.spin_action hx h s f p
end GridFrame
end SmallHodge.Spectral.Lattice

-- MovingTransition
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)
variable {B : Grid X r} (Q : GridFrame B g)

lemma regular_values (s : Sector (Fin r) q) {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {x : D} {f : D → V r} (df : ContDiffAt ℝ ∞ f x) (hf : f x ∈ room r)
    {v : D → Fin q → E} (dv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => P.omega s (f y) (v y)) x := by
  suffices e : ContDiffAt ℝ ∞
      (fun y => (Matrix.of fun i j => P.dual (order s j) (f y) (v y i)).det) x from
    Complex.ofRealCLM.contDiff.contDiffAt.comp x e
  simp only [Matrix.det_apply',Matrix.of_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  exact fun i _ => ((P.smooth_dual _ hf).comp x df).clm_apply ((contDiffAt_pi.mp dv) _)

lemma smooth_vectors (s : Sector (Fin r) q) {x : V r} (hx : x ∈ room r) :
    ContDiffAt ℝ ∞ (P.vectors s) x :=
  contDiffAt_pi.mpr fun _ => P.smooth_tangent _ hx

def entry (s t : Sector (Fin r) q) (x : V r) :=
  Q.omega t (A.change B x) (P.vectors s x)

lemma smooth_entry (s t : Sector (Fin r) q) {x : V r} (hx : x ∈ A.overlap B) :
    ContDiffAt ℝ ∞ (P.entry Q s t) x :=
  Q.regular_values t (A.change_reg B).contDiffAt (core_room _ (A.on_overlap B hx).1)
    (P.smooth_vectors _ (core_room _ hx.1))

lemma reverse_entry (s t : Sector (Fin r) q) {x : V r} (hx : x ∈ A.overlap B) :
    star (P.entry Q s t x) = Q.entry P t s (A.change B x) := by
  rw [entry,entry,A.inverse B hx,Q.formula,P.formula,Complex.star_def,Complex.conj_ofReal,
    ← Matrix.det_transpose]
  congr 2
  ext i j
  exact g.sym _ _
end GridFrame
end SmallHodge.Spectral.Lattice

-- FaceIntegral
namespace SmallHodge
open Set MeasureTheory OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {q : ℕ}

def lowerFace (i : Fin (q+1)) (x : Param q) := insertSlot i x 0

def upperFace (i : Fin (q+1)) (x : Param q) := insertSlot i x (missingMass x)

theorem lowerFace_smooth (i : Fin (q+1)) : ContDiff ℝ ∞ (lowerFace i) :=
  (slot_smooth i).comp (contDiff_const.prodMk contDiff_id)

theorem upperFace_smooth (i : Fin (q+1)) : ContDiff ℝ ∞ (upperFace i) :=
  (slot_smooth i).comp ((missingMass_smooth q).prodMk contDiff_id)

theorem adjacent_slots (i : Fin (q+1)) (x : Param q) (a b : ℝ) :
    insertSlot i.castSucc (insertSlot i x b) a =
      insertSlot i.succ (insertSlot i x a) b := by
  apply funext
  rw [i.castSucc.forall_iff_succAbove]
  refine ⟨?_,?_⟩
  · rw [slot_at]
    exact ((congrArg (insertSlot i.succ (insertSlot i x a) b)
      (Fin.succAbove_succ_self i).symm).trans
      ((slot_away _ _ _ _).trans (slot_at _ _ _))).symm
  · rw [i.forall_iff_succAbove]
    refine ⟨?_,fun j => ?_⟩
    · rw [slot_away,slot_at,Fin.succAbove_castSucc_self,slot_at]
    · have eq : i.castSucc.succAbove (i.succAbove j) = i.succ.succAbove (i.succAbove j) := by
        rcases lt_or_gt_of_ne (i.succAbove_ne j) with lt|gt
        · rw [Fin.succAbove_castSucc_of_lt _ _ lt,Fin.succAbove_succ_of_le _ _ lt.le]
        · rw [Fin.succAbove_castSucc_of_le _ _ gt.le,Fin.succAbove_succ_of_lt _ _ gt]
      rw [slot_away,slot_away,eq,slot_away,slot_away]

theorem mass_insert (i : Fin (q+1)) (x : Param q) (t : ℝ) :
    missingMass (insertSlot i x t) = missingMass x-t := by
  unfold missingMass
  rw [slot_sum]
  ring

theorem upperFace_swap (i : Fin (q+1)) (x : Param q) (t : ℝ) :
    upperFace i.castSucc (insertSlot i x t) =
      upperFace i.succ (insertSlot i x (missingMass x - t)) := by
  unfold upperFace
  rw [mass_insert,mass_insert,sub_sub_cancel,adjacent_slots]

theorem upperFace_integral_step (i : Fin (q+1)) {f : Param (q+2) → ℂ} (hf : Continuous f) :
    (∫ x in pSimplex (q+1), f (upperFace i.castSucc x)) =
      ∫ x in pSimplex (q+1), f (upperFace i.succ x) := by
  have left : Continuous (fun x => f (upperFace i.castSucc x)) :=
    hf.comp (upperFace_smooth _).continuous
  have right : Continuous (fun x => f (upperFace i.succ x)) :=
    hf.comp (upperFace_smooth _).continuous
  rw [simplex_slicing i left,simplex_slicing i right]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [upperFace_swap]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := missingMass x)
    (fun t => f (upperFace i.succ (insertSlot i x t))) (missingMass x)
  simpa only [sub_self,sub_zero] using h

theorem upperFace_integral (i : Fin (q+1)) {f : Param (q+1) → ℂ} (hf : Continuous f) :
    (∫ x in pSimplex q, f (upperFace i x)) =
      ∫ x in pSimplex q, f (upperFace 0 x) := by
  cases q with
  | zero =>
    rw [show i = 0 from by omega]
  | succ q =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (upperFace_integral_step i hf).symm.trans ih
end SmallHodge

-- BaryCoordinates
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
variable {q : ℕ}

theorem side_missing (i : Fin (q+2)) (u : BarySimplex q) : (side q i u).val i = 0 := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove u.val) i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]

theorem side_keep (i : Fin (q+2)) (u : BarySimplex q) (j : Fin (q+1)) :
    (side q i u).val (i.succAbove j) = u.val j := by
  change (FunOnFinite.linearMap ℝ ℝ i.succAbove u.val) (i.succAbove j) = u.val j
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Finset.sum_filter]

theorem side_first (i : Fin (q+1)) (u : BarySimplex q) :
    (side q i.succ u).val 0 = u.val 0 := by
  simpa using side_keep i.succ u 0

theorem side_tail (i : Fin (q+1)) (u : BarySimplex q) :
    (side q 0 u).val i.succ = u.val i := by
  simpa using side_keep 0 u i

theorem bary_tail (t : BarySimplex (q+1)) : ∑ i : Fin (q+1), t.val i.succ = 1 - t.val 0 := by
  have h := t.property.2
  rw [Fin.sum_univ_succ] at h
  exact eq_sub_of_add_eq' h
end SmallHodge

-- FaceAxes
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {q : ℕ}

def faceParam (q : ℕ) (i : Fin (q+2)) : Param q → Param (q+1) :=
  Fin.cases (upperFace 0) lowerFace i

def faceVectors (q : ℕ) (i : Fin (q+2)) : Fin q → Param (q+1) :=
  Fin.cases (slopeAxis q) (fun j => j.removeNth realAxis) i

theorem faceParam_smooth (i : Fin (q+2)) : ContDiff ℝ ∞ (faceParam q i) := by
  refine Fin.cases (upperFace_smooth _) (fun j => ?_) i
  simpa [faceParam] using lowerFace_smooth j

theorem slot_zero_tail (x : Param q) (t : ℝ) (j : Fin q) :
    insertSlot 0 x t j.succ = x j := by simpa using slot_away 0 x t j

theorem faceParam_eval (i : Fin (q+2)) (t : BarySimplex q) :
    faceParam q i (fun j => t.val j.succ) =
      fun j => (side q i t).val j.succ := by
  refine Fin.cases ?_ (fun k => ?_) i
  · apply funext
    intro j
    rw [side_tail]
    change insertSlot 0 (fun j => t.val j.succ) (missingMass _) j = t.val j
    refine Fin.cases ?_ (fun i => slot_zero_tail _ _ i) j
    rw [slot_at]
    have e := t.property.2
    rw [Fin.sum_univ_succ] at e
    exact sub_eq_iff_eq_add.mpr e.symm
  · simp only [faceParam,Fin.cases_succ,lowerFace]
    apply funext
    rw [k.forall_iff_succAbove]
    refine ⟨?_,fun j => ?_⟩
    · rw [slot_at,side_missing]
    · rw [slot_away,← Fin.succ_succAbove_succ,side_keep]

theorem missingMass_axis (x : Param q) (t : ℝ) (i : Fin q) :
    missingMass (x + t • realAxis i) = missingMass x - t := by
  unfold missingMass
  simp [Finset.sum_add_distrib,realAxis,Pi.single_apply,mul_ite,sub_add_eq_sub_sub]

theorem lower_axis (i : Fin (q+1)) (x : Param q) (j : Fin q) :
    fderiv ℝ (lowerFace i) x (realAxis j) = realAxis (i.succAbove j) := by
  apply affine_vector _ _ _ ((lowerFace_smooth i).differentiable (by simp))
  intro t
  apply funext
  rw [i.forall_iff_succAbove]
  refine ⟨?_,fun k => ?_⟩
  · simp [lowerFace,slot_at,realAxis,Pi.single_apply,i.ne_succAbove j]
  · simp [lowerFace,slot_away,realAxis,Pi.single_apply]

theorem upper_axis (x : Param q) (j : Fin q) :
    fderiv ℝ (upperFace 0) x (realAxis j) = slopeAxis q j := by
  apply affine_vector _ _ _ ((upperFace_smooth _).differentiable (by simp))
  intro t
  apply funext
  intro k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp only [upperFace,slot_at,missingMass_axis,Pi.add_apply,Pi.smul_apply,slopeAxis,
      Pi.sub_apply]
    simp [realAxis,Pi.single_apply,sub_eq_add_neg]
  · simp [upperFace,slot_zero_tail,slopeAxis,realAxis,Pi.single_apply]

theorem faceParam_axis (i : Fin (q+2)) (x : Param q) (j : Fin q) :
    fderiv ℝ (faceParam q i) x (realAxis j) = faceVectors q i j := by
  refine Fin.cases (upper_axis x j) (fun k => ?_) i
  simpa [faceParam,faceVectors,Fin.removeNth] using lower_axis k x j
end SmallHodge

-- SmoothPullback
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}

theorem smooth_form_value {η : E → F [⋀^Fin q]→L[ℝ] ℂ} (hη : ContDiff ℝ ∞ η)
    {v : E → Fin q → F} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun x => η x (v x)) := by
  let L : (F [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin q => F) ℂ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  exact (L.flipMultilinear.contDiff.comp hv).clm_apply hη

def formPull (η : AmbientForm F q) (g : E → F) : AmbientForm E q :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem formPull_eval {η : AmbientForm F q} {g : E → F}
    (hη : ContDiff ℝ ∞ η) (hg : ContDiff ℝ ∞ g) (v : Fin q → E) :
    ContDiff ℝ ∞ fun x => formPull η g x v := by
  have dd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact smooth_form_value (hη.comp hg) (v := fun x i => fderiv ℝ g x (v i))
    (contDiff_pi.mpr fun _ => dd.clm_apply contDiff_const)

theorem formPull_differentiable {η : AmbientForm F q} {g : E → F}
    (hη : ContDiff ℝ ∞ η) (hg : ContDiff ℝ ∞ g) : Differentiable ℝ (formPull η g) := by
  have dd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  intro x
  exact ((hη.comp hg).differentiable (by simp) x).continuousAlternatingMapCompContinuousLinearMap
    (dd.differentiable (by simp) x)

theorem formPull_exterior {η : AmbientForm F q} {g : E → F}
    (hη : ContDiff ℝ ∞ η) (hg : ContDiff ℝ ∞ g) :
    extDeriv (formPull η g) = formPull (extDeriv η) g := by
  funext x
  unfold formPull
  rw [extDeriv_pullback (hη.differentiable (by simp) (g x)) hg.contDiffAt (by
    simp <;> exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))]
end SmallHodge

-- FiniteForm
namespace SmallHodge
open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap
open scoped ContDiff
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] {q : ℕ}

theorem finite_form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin q]→L[ℝ] ℂ) := by
  induction q with
  | zero =>
    let L := constOfIsEmptyLIE ℝ E ℂ (Fin 0)
    exact FiniteDimensional.of_injective L.symm.toLinearEquiv.toLinearMap L.symm.injective
  | succ q ih =>
    let L := curryLeftLI (𝕜 := ℝ) (E := E) (F := ℂ) (n := q)
    exact FiniteDimensional.of_injective L.toLinearMap L.injective

theorem smooth_by_values {F : B → E [⋀^Fin q]→L[ℝ] ℂ}
    (h : ∀ v, ContDiff ℝ ∞ fun x => F x v) : ContDiff ℝ ∞ F := by
  induction q with
  | zero =>
    let L := constOfIsEmptyLIE ℝ E ℂ (Fin 0)
    have eq : F = L ∘ (fun x => F x Fin.elim0) := by
      funext x
      apply ContinuousAlternatingMap.ext
      intro v
      exact congrArg (F x) (Subsingleton.elim v Fin.elim0)
    rw [eq]
    exact L.toContinuousLinearEquiv.contDiff.comp (h _)
  | succ q ih =>
    let G := fun x => (F x).curryLeft
    have reg : ContDiff ℝ ∞ G := contDiff_clm_apply_iff.mpr fun v =>
      ih fun w => h (Matrix.vecCons v w)
    let L := alternatizeUncurryFinCLM ℝ E ℂ (n := q)
    have eq : F = fun x => ((↑(q+1:ℕ):ℝ)⁻¹) • L (G x) := by
      funext x
      change F x = _ • alternatizeUncurryFin (F x).curryLeft
      rw [alternatizeUncurryFin_curryLeft,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀]
      positivity
    rw [eq]
    have regL := (ContinuousLinearMap.contDiff (n := ∞) L).comp reg
    exact (contDiff_const (c := ((↑(q+1:ℕ):ℝ)⁻¹))).smul regL
omit [FiniteDimensional ℝ E] in
theorem formPull_smooth [FiniteDimensional ℝ B] {η : AmbientForm E q} {g : B → E}
    (hη : ContDiff ℝ ∞ η) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (formPull η g) :=
  smooth_by_values (formPull_eval hη hg)
end SmallHodge

-- ExteriorInsertion
namespace SmallHodge.Spectral.Lattice
open Filter Metric
open scoped ContDiff Topology
variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Set E} {A : Grid X r} {g : AmbientMetric E}
open SmallHodge.Exterior
variable {q : ℕ}

namespace GridFrame
variable (P : GridFrame A g)
variable (K : Nested A)

def whereAt (A : Grid X r) (z : E) := collapse (A.G z)

lemma where_smooth (A : Grid X r) : ContDiff ℝ ∞ (whereAt A) :=
  (collapse_smooth _).comp A.regG

lemma where_room (A : Grid X r) (z) : whereAt A z ∈ room r := collapse_room _

def normalizer (g : AmbientMetric E) (z : E) :=
  K.ψ z / (A.density g).val (whereAt A z)

lemma normalizer_smooth (g : AmbientMetric E) : ContDiff ℝ ∞ (normalizer K g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact K.big.contDiffAt.div
    (((A.density g).reg _ (where_room A z)).comp z (where_smooth A).contDiffAt)
    ((A.density g).pos _ (where_room A z)).ne'

def localTerm (s : Sector (Fin r) q) (f : V r → ℂ) (z : E) : E [⋀^Fin q]→L[ℝ] ℂ :=
  ((normalizer K g z : ℂ) * f (A.G z)) • P.omega s (whereAt A z)

lemma value (s : Sector (Fin r) q) (f : V r → ℂ) {z : E} (hz : z ∈ X) (v : Fin q → E) :
    P.localTerm K s f z v =
      (K.ψ z : ℂ) / ((A.density g).val (A.G z) : ℂ) * f (A.G z) * P.omega s (A.G z) v := by
  change ((normalizer K g z : ℂ) * f (A.G z)) * P.omega s (whereAt A z) v = _
  rw [normalizer,Complex.ofReal_div]
  by_cases h : z ∈ K.L
  · rw [whereAt,collapse_fixed (K.fit _ h hz).1]
  simp [K.right _ h]

lemma term_smooth [FiniteDimensional ℝ E] (s : Sector (Fin r) q)
    {f : V r → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (P.localTerm K s f) := by
  have o : ContDiff ℝ ∞ (fun z => P.omega s (whereAt A z)) := by
    apply smooth_by_values
    intro v
    exact contDiff_iff_contDiffAt.mpr fun z =>
      P.regular_values s (where_smooth A).contDiffAt (where_room A z)
        (contDiffAt_const (c := v))
  exact ((Complex.ofRealCLM.contDiff.comp (normalizer_smooth K g)).mul
    (hf.comp A.regG)).smul o
end GridFrame
end SmallHodge.Spectral.Lattice

-- RotationSmooth
namespace SmallHodge
open Complex OMA.S_wp_hodge_conjecture Set
open scoped ContDiff
variable {n d q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → HomVec n} {u : HChartSpace d}

theorem rotate_smooth (a : ℂ) (A : HSpace n) :
    ContDiff ℝ ∞ (fun P => rotate a P A) := by
  have ev (ij) : ContDiff ℝ ∞ (fun P : HSpace n => P ij) :=
    (ContinuousLinearMap.proj ij : HSpace n →L[ℝ] ℂ).contDiff
  apply contDiff_pi.mpr
  intro ij
  change ContDiff ℝ ∞ (fun P : HSpace n => a.re • A ij + a.im •
    (I * ((∑ k, A (ij.1,k) * P (k,ij.2)) - ∑ k, P (ij.1,k) * A (k,ij.2))))
  have first : ContDiff ℝ ∞ (fun P : HSpace n => ∑ k, A (ij.1,k) * P (k,ij.2)) :=
    ContDiff.sum fun k _ => (contDiff_const (c := A (ij.1,k))).mul (ev (k,ij.2))
  have second : ContDiff ℝ ∞ (fun P : HSpace n => ∑ k, P (ij.1,k) * A (k,ij.2)) :=
    ContDiff.sum fun k _ => (ev (ij.1,k)).mul (contDiff_const (c := A (k,ij.2)))
  exact contDiff_const.add ((contDiff_const (c := a.im)).smul
    ((contDiff_const (c := I)).mul (first.sub second)))

def turn (a : ℂ) (η : AmbientForm (HSpace n) q) : AmbientForm (HSpace n) q :=
  fun P => (η P).compContinuousLinearMap (rotate a P)

theorem turn_one (η : AmbientForm (HSpace n) q) : turn 1 η = η := by
  funext P
  apply ContinuousAlternatingMap.ext
  intro v
  change η P (fun i => rotate 1 P (v i)) = η P v
  simp [rotate]

theorem turn_smooth {η : AmbientForm (HSpace n) q} (h : ContDiff ℝ ∞ η) (a : ℂ) :
    ContDiff ℝ ∞ (turn a η) := by
  apply smooth_by_values
  intro v
  exact smooth_form_value h (v := fun P i => rotate a P (v i))
    (contDiff_pi.mpr fun i => rotate_smooth a (v i))

theorem turn_coord (η : AmbientForm (HSpace n) q)
    (hg : HolLiftInto X U g) (hu : u ∈ U) (a : ℂ) (v : Fin q → HChartSpace d) :
    formPull (turn a η) (fun y => projPt (g y)) u v =
    formPull η (fun y => projPt (g y)) u (a • v) := by
  let D := fderiv ℝ (fun y => projPt (g y)) u
  change η (projPt (g u)) (fun i => rotate a (projPt (g u)) (D (v i))) =
    η (projPt (g u)) (fun i => D (a • v i))
  exact congrArg _ (funext fun i => in_coordinates (hg.2.2 u hu).1
    ((hg.2.1 u hu).differentiableAt (hg.1.mem_nhds hu)) (v i) a)
end SmallHodge

-- ClosedTurns
namespace SmallHodge
open Complex Filter OMA.S_wp_hodge_conjecture
open scoped Topology ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : ℕ}

theorem resolve_direction {a : ℂ} (ha : ‖a‖ = 1) (v : E) :
    a.re • (a • v) + a.im • ((-I * a) • v) = v := by
  have h : (a.re:ℂ) * a + (a.im:ℂ) * (-I * a) = 1 := by
    have c : conj a = (a.re : ℂ) - (a.im : ℂ) * I := by apply Complex.ext <;> simp
    rw [show (a.re:ℂ) * a + (a.im:ℂ) * (-I * a) = a * conj a by rw [c]; ring,
      mul_conj,normSq_eq_norm_sq,ha,one_pow,ofReal_one]
  rw [← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← mul_smul,← add_smul,h,one_smul]

theorem exterior_turn {x : E} (F : ℂ → AmbientForm E q)
    (d : ∀ a, DifferentiableAt ℝ (F a) x)
    (h : ∀ᶠ y in 𝓝 x, ∀ a (v : Fin q → E), F a y v = F 1 y (a • v))
    {a : ℂ} (ha : ‖a‖ = 1) (v : Fin (q+1) → E) :
    extDeriv (F a) x v = a.re • extDeriv (F 1) x (a • v) +
      a.im • extDeriv (F I) x ((-I * a) • v) := by
  rw [extDeriv_apply (d a),extDeriv_apply (d 1),extDeriv_apply (d I),
    Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e₁ : (fun y => F 1 y (i.removeNth (a • v))) =ᶠ[𝓝 x]
      (fun y => F a y (i.removeNth v)) := by
    filter_upwards [h] with y hy
    exact (hy a _).symm
  have e₂ : (fun y => F I y (i.removeNth ((-I * a) • v))) =ᶠ[𝓝 x]
      (fun y => F a y (i.removeNth v)) := by
    filter_upwards [h] with y hy
    rw [hy I,hy a]
    congr 1
    funext j
    change I • ((-I * a) • v (i.succAbove j)) = a • v (i.succAbove j)
    rw [← mul_smul,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
  rw [e₁.fderiv_eq,e₂.fderiv_eq]
  simp only [Pi.smul_apply]
  rw [smul_comm a.re,smul_comm a.im,← smul_add,← map_smul _ a.re,← map_smul _ a.im,← map_add,
    resolve_direction ha]
end SmallHodge

-- SimplexDivergence
namespace SmallHodge
open MeasureTheory OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {q : ℕ}

theorem slot_divergence (i : Fin (q+1)) {f : Param (q+1) → ℂ} (hf : ContDiff ℝ ∞ f) :
    (∫ y in pSimplex (q+1), fderiv ℝ f y (realAxis i)) =
    (∫ x in pSimplex q, f (upperFace 0 x)) - ∫ x in pSimplex q, f (lowerFace i x) := by
  have d : Continuous (fun y => fderiv ℝ f y (realAxis i)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [simplex_slicing i d]
  simp_rw [slot_ftc i hf]
  change (∫ x in pSimplex q, f (upperFace i x) - f (lowerFace i x)) = _
  have hu : Continuous (fun x => f (upperFace i x)) :=
    hf.continuous.comp (upperFace_smooth i).continuous
  have hl : Continuous (fun x => f (lowerFace i x)) :=
    hf.continuous.comp (lowerFace_smooth i).continuous
  rw [integral_sub (hu.continuousOn.integrableOn_compact (param_compact _))
    (hl.continuousOn.integrableOn_compact (param_compact _)), upperFace_integral i hf.continuous]

theorem simplex_signed {m : ℕ} (f : Fin m → Param q → ℂ) (hf : ∀ i, Continuous (f i)) :
    (∫ x in pSimplex q, ∑ i : Fin m, (-1:ℤ)^i.val • f i x) =
      ∑ i : Fin m, (-1:ℤ)^i.val • ∫ x in pSimplex q, f i x := by
  have H : ∀ i : Fin m, Continuous (fun x => (-1:ℤ)^i.val • f i x) :=
    fun i => (hf i).const_smul _
  rw [integral_finsetSum _ (fun i _ => (H i).continuousOn.integrableOn_compact
    (param_compact _))]
  simp only [zsmul_eq_mul, integral_const_mul]
end SmallHodge

-- ParameterStokes
namespace SmallHodge
open MeasureTheory OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {q : ℕ}

theorem parameter_stokes {F : AmbientForm (Param (q+1)) q}
    (hF : Differentiable ℝ F)
    (hv : ∀ v, ContDiff ℝ ∞ fun y => F y v) :
    (∫ y in pSimplex (q+1), extDeriv F y realAxis) =
      ∑ i : Fin (q+2), (-1:ℤ)^i.val •
        ∫ x in pSimplex q, F (faceParam q i x) (faceVectors q i) := by
  let f (i : Fin (q+1)) := fun y => F y (i.removeNth realAxis)
  have reg (i : Fin (q+1)) : ContDiff ℝ ∞ (f i) := hv _
  have der (i : Fin (q+1)) : Continuous (fun y => fderiv ℝ (f i) y (realAxis i)) :=
    ((reg i).continuous_fderiv (by simp)).clm_apply continuous_const
  have ex (y) : extDeriv F y realAxis =
      ∑ i : Fin (q+1), (-1:ℤ)^i.val • fderiv ℝ (f i) y (realAxis i) :=
    extDeriv_apply (hF y) realAxis
  have slope (x : Param q) : F (upperFace 0 x) (slopeAxis q) =
      ∑ i : Fin (q+1), (-1:ℤ)^i.val • f i (upperFace 0 x) :=
    slope_formula (F (upperFace 0 x)).toAlternatingMap
  have hu (i : Fin (q+1)) : Continuous (fun x => f i (upperFace 0 x)) :=
    (reg i).continuous.comp (upperFace_smooth 0).continuous
  simp_rw [ex]
  rw [simplex_signed _ der]
  simp_rw [fun i => slot_divergence i (reg i), smul_sub]
  rw [Finset.sum_sub_distrib,← simplex_signed _ hu]
  simp_rw [← slope]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [faceParam,faceVectors,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,pow_zero,
    one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rfl
end SmallHodge

-- SimplexStokes
namespace SmallHodge
open Set MeasureTheory OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {n q : ℕ}

theorem simplex_integral (η : AmbientForm (HSpace n) q)
    {s : Simplex q (HSpace n)} {g : Param q → HSpace n}
    (hg : ContDiff ℝ ∞ g) (hs : ∀ t : BarySimplex q, g (fun i => t.val i.succ) = s t) :
    simplexPeriod η s = ∫ x in pSimplex q, formPull η g x realAxis := by
  obtain ⟨he,hd⟩ := param_extension hg hs
  apply setIntegral_congr_fun (param_compact q).measurableSet
  intro x hx
  dsimp only
  rw [he hx,hd hx]
  rfl

theorem face_integral (η : AmbientForm (HSpace n) q)
    {s : Simplex (q+1) (HSpace n)} {g : Param (q+1) → HSpace n}
    (hg : ContDiff ℝ ∞ g) (hs : ∀ t : BarySimplex (q+1), g (fun i => t.val i.succ) = s t)
    (i : Fin (q+2)) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in pSimplex q, formPull η g (faceParam q i x) (faceVectors q i) := by
  have agree (t : BarySimplex q) :
      (g ∘ faceParam q i) (fun j => t.val j.succ) = simplexFace s i t := by
    rw [Function.comp_apply,faceParam_eval,hs]
    rfl
  rw [simplex_integral η (hg.comp (faceParam_smooth i)) agree]
  apply setIntegral_congr_fun (param_compact q).measurableSet
  intro x _
  have d (j : Fin q) : fderiv ℝ (g ∘ faceParam q i) x (realAxis j) =
      fderiv ℝ g (faceParam q i x) (faceVectors q i j) := by
    rw [fderiv_comp x (hg.differentiable (by simp) _)
      ((faceParam_smooth i).differentiable (by simp) _),ContinuousLinearMap.comp_apply,
      faceParam_axis]
  exact congrArg (η (g (faceParam q i x))) (funext d)

theorem simplex_stokes {η : AmbientForm (HSpace n) q} (hη : ContDiff ℝ ∞ η)
    {s : Simplex (q+1) (HSpace n)} (h : IsSmoothSimplex s) :
    simplexPeriod (extDeriv η) s =
      ∑ i : Fin (q+2), (-1:ℤ)^i.val • simplexPeriod η (simplexFace s i) := by
  obtain ⟨g,hr,hs⟩ := h
  have hg := contDiff_infty.mpr hr
  rw [simplex_integral _ hg hs,← formPull_exterior hη hg,
    parameter_stokes (formPull_differentiable hη hg) (formPull_eval hη hg)]
  simp_rw [face_integral η hg hs]
end SmallHodge

-- SmoothPatches
namespace SupportDimension
open Set Filter
open scoped Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E}

theorem cut_off_retraction {x : E} (r : E → E)
    (localR : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ (y ∈ X → r y = y) ∧ r y ∈ X) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ y ∈ X, g y = y) ∧ ∀ᶠ y in 𝓝 x, g y ∈ X := by
  obtain ⟨d,pos,sub⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp localR
  let c : ContDiffBump (toEuclidean x) :=
    ⟨d/2,d,half_pos pos,half_lt_self pos⟩
  let g := fun y => y + c (toEuclidean y) • (r y - y)
  have outside (y) (hy : y ∉ Euclidean.closedBall x d) : g y = y := by
    have h : d ≤ dist (toEuclidean y) (toEuclidean x) := (lt_of_not_ge hy).le
    simp [g,c.zero_of_le_dist h]
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ Euclidean.closedBall x d
    · have cc : ContDiff ℝ ∞ (fun z => c (toEuclidean z)) :=
        c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
      exact contDiffAt_id.add (cc.contDiffAt.smul ((sub hy).1.sub contDiffAt_id))
    · apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [Euclidean.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact outside _ hz
  · intro y hx
    by_cases hy : y ∈ Euclidean.closedBall x d
    · simp [g,(sub hy).2.1 hx]
    · exact outside _ hy
  · filter_upwards [Euclidean.ball_mem_nhds (x := x) (half_pos pos)] with y hy
    have one : c (toEuclidean y) = 1 :=
      c.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simpa [g,one] using (show r y ∈ X from (sub (Euclidean.ball_subset_closedBall
      (show y ∈ Euclidean.ball x d from lt_trans hy (half_lt_self pos)))).2.2)

def FixNear (X W : Set E) : Prop :=
  ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ y ∈ X, g y = y) ∧
    ∀ x ∈ W, x ∈ X → ∀ᶠ y in 𝓝 x, g y ∈ X
omit [FiniteDimensional ℝ E] in
theorem FixNear.union {V W : Set E} (a : FixNear X V) (b : FixNear X W) :
    FixNear X (V ∪ W) := by
  obtain ⟨f,hf,ff,af⟩ := a
  obtain ⟨g,hg,gf,ag⟩ := b
  refine ⟨g ∘ f,hg.comp hf,fun x hx => by rw [Function.comp_apply,ff x hx,gf x hx],?_⟩
  intro x hx mx
  rcases hx with hv|hw
  · filter_upwards [af x hv mx] with y hy
    rw [Function.comp_apply,gf _ hy]
    exact hy
  · have lim : Tendsto f (𝓝 x) (𝓝 x) := by
      simpa only [ContinuousAt,ff x mx] using (hf.continuous.continuousAt (x := x))
    exact lim.eventually (ag x hw mx)

theorem compose_retractions (compact : IsCompact X)
    (loc : ∀ x ∈ X, ∃ r : E → E,
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ (y ∈ X → r y = y) ∧ r y ∈ X) :
    ∃ (V : Set E) (g : E → E), IsOpen V ∧ X ⊆ V ∧ ContDiff ℝ ∞ g ∧ MapsTo g V X ∧
      ∀ x ∈ X, g x = x := by
  have h : FixNear X X := by
    refine compact.induction_on (p := FixNear X)
      ⟨id,contDiff_id,fun _ _ => rfl,fun _ hx => (notMem_empty _ hx).elim⟩ ?_
      (fun _ _ => FixNear.union) ?_
    · rintro V W inc ⟨f,hf,fix,near⟩
      exact ⟨f,hf,fix,fun x hx => near _ (inc hx)⟩
    · intro x hx
      obtain ⟨r,hr⟩ := loc x hx
      obtain ⟨g,hg,fg,eg⟩ := cut_off_retraction r hr
      exact ⟨interior (g ⁻¹' X),mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr eg),
        g,hg,fg,fun _ h _ => mem_interior_iff_mem_nhds.mp h⟩
  obtain ⟨g,hg,fg,eg⟩ := h
  exact ⟨interior (g ⁻¹' X),g,isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (eg x hx hx),hg,fun y h => show y ∈ g ⁻¹' X from interior_subset h,fg⟩
end SupportDimension

-- LocalAux
namespace SmallLocal
open OMA.S_wp_hodge_conjecture
open scoped BigOperators
section

def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

private lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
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

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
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

private lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

private def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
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

private lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

private lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

private lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

private lemma affSimplex_comp {k l m : ℕ}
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

private lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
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

private lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

private def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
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

private lemma affSimplex_bary {k l m : ℕ}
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

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

private lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

private def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

private lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

private lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

private def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

private lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

private def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

private lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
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

private lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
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

private lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

private lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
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

private def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

private lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

private lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

private lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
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

private def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

private def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

private lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

private lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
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

private lemma affBoundary_subdiv :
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

private lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

private lemma affBoundary_homotop_succ :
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

private def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

private def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

private lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

private lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

private lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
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

private lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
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

private lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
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

private lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

private lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

private lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

private lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

private lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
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

private def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

private lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

private lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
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

private lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

private lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

private lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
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

private lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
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

private lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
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

private lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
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

private lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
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

private lemma subdiv_support_diam :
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

private lemma subdivAffIter_diam (k : ℕ) :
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

private lemma isCompact_barySimplex (j : ℕ) :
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

lemma diameter_subdivision {E : Type} [MetricSpace E]
    {Y : Set E} {ε : ℝ} (pos : 0 < ε)
    {j : ℕ} (a : Chain j E) (haY : ChainIn Y a) (haCyc : IsCycle a) :
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < ε) ∧
      ∃ b : Chain (j+1) E, ChainIn Y b ∧ boundary j b = a - u := by
  classical
  have hex : ∀ s ∈ a.support,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (w : Fin (j + 1) → BarySimplex j),
          (∀ p q : Fin (j + 1), dist (w p) (w q) < δ) →
          ∀ x y, dist (s (affSimplex w x)) (s (affSimplex w y)) < ε := by
    intro s _
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_barySimplex j).uniformContinuousOn_of_continuous s.continuous.continuousOn)
      ε pos
    refine ⟨δ, hδpos, fun w hw x y => hδ _ (Set.mem_univ _) _ (Set.mem_univ _) ?_⟩
    let D := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
    have hD_lt : D < δ := by
      rw [Finset.sup'_lt_iff]
      intro p _
      exact hw p.1 p.2
    have hD_nonneg : 0 ≤ D := le_trans dist_nonneg
      (Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ ((0 : Fin (j + 1)), (0 : Fin (j + 1)))))
    have hv : ∀ a c : Fin (j + 1), dist (w a) (w c) ≤ D := fun a c =>
      Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ (a, c))
    exact lt_of_le_of_lt (dist_affSimplex_le hD_nonneg w hv x y) hD_lt
  choose δf hδpos hδsmall using hex
  let δ : ℝ :=
    if hne : a.support.Nonempty then
      a.support.attach.inf' (Finset.attach_nonempty_iff.mpr hne) (fun s => δf s.1 s.2)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro s _
      exact hδpos s.1 s.2
    · exact one_pos
  have hδ_le : ∀ (s : Simplex j E) (hs : s ∈ a.support), δ ≤ δf s hs := by
    intro s hs
    have hne : a.support.Nonempty := ⟨s, hs⟩
    dsimp only [δ]
    rw [dif_pos hne]
    exact Finset.inf'_le (f := fun x : {x // x ∈ a.support} => δf x.1 x.2) (Finset.mem_attach _ ⟨s, hs⟩)
  have hq_nonneg : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have hq_lt_one : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have htend : Filter.Tendsto (fun r : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend δ hδ_pos)
  have hpow_lt : ((j : ℝ) / ((j : ℝ) + 1)) ^ r < δ := by
    have h := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nonneg r)] at h
    exact h
  refine ⟨(subdivChain j)^[r] a, chainIn_subdivIter r haY, isCycle_subdivIter r haCyc, ?_,
    exists_homotopy_subdivIter r haY haCyc⟩
  intro σ hσ
  have ha_eq : a = ∑ s ∈ a.support, a s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    have hlin : ∀ m : ℕ, ∀ (f : Simplex j E → Chain j E),
        (subdivChain j)^[m] (∑ s ∈ a.support, a s • f s) =
          ∑ s ∈ a.support, a s • (subdivChain j)^[m] (f s) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [map_smul, Function.iterate_succ_apply']
    conv_lhs => rw [ha_eq]
    exact hlin r (fun s => Finsupp.single s (1 : ℚ))
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0; exact hsne (by simp [h0])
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
  have hσ_eq : σ = s.comp (affSimplex w) := by
    by_contra hne
    exact hwne (Finsupp.single_eq_of_ne hne)
  subst hσ_eq
  have hw_diam : ∀ p q : Fin (j + 1), dist (w p) (w q) < δf s hs := fun p q =>
    lt_of_le_of_lt (subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem) p q)
      (lt_of_lt_of_le hpow_lt (hδ_le s hs))
  exact hδsmall s hs w hw_diam

private lemma succAbove_comp_succAbove_comm {k : ℕ} {i : Fin (k + 3)} {j : Fin (k + 2)}
    (hij : j.castSucc < i) :
    i.succAbove ∘ j.succAbove =
      j.castSucc.succAbove ∘ (i.pred (fun h => by subst h; exact Fin.not_lt_zero _ hij)).succAbove := by
  funext a
  ext
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def] at hij ⊢
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at * <;> omega

private lemma boundary_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 2) E) : boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [boundary_single, map_smul, map_sum]
    suffices h : (∑ i : Fin (k + 3), boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) = 0 by
      rw [h, smul_zero]
    have hterm : ∀ i : Fin (k + 3),
        boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) =
          ∑ j : Fin (k + 2),
            Finsupp.single (simplexFace (simplexFace s i) j) ((-1 : ℚ) ^ (i.val + j.val)) := by
      intro i
      rw [boundary_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, pow_add]
    simp_rw [hterm]
    let term (i : Fin (k + 3)) (j : Fin (k + 2)) : Chain k E :=
      Finsupp.single (simplexFace (simplexFace s i) j) ((-1 : ℚ) ^ (i.val + j.val))
    have hsplit : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), term i j) =
        (∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => p.2.castSucc < p.1),
          term p.1 p.2) +
        (∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => ¬ p.2.castSucc < p.1),
          term p.1 p.2) := by
      rw [Finset.sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
    rw [hsplit]
    let S₁ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => p.2.castSucc < p.1)
    let S₂ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => ¬ p.2.castSucc < p.1)
    have hne0 : ∀ {i : Fin (k + 3)} {j : Fin (k + 2)}, j.castSucc < i → i ≠ 0 :=
      fun h h0 => by subst h0; exact Fin.not_lt_zero _ h
    have hneg : ∑ p ∈ S₁, term p.1 p.2 = -(∑ p ∈ S₂, term p.1 p.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp => (p.2.castSucc, p.1.pred (hne0 (Finset.mem_filter.mp hp).2)))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_def,
          Fin.val_castSucc, Fin.val_pred]
        have : p.2.val < p.1.val := hlt
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt₁ : p₁.2.castSucc < p₁.1 := (Finset.mem_filter.mp hp₁).2
        have hlt₂ : p₂.2.castSucc < p₂.1 := (Finset.mem_filter.mp hp₂).2
        have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
        have h2 : p₁.1.pred (hne0 hlt₁) = p₂.1.pred (hne0 hlt₂) := congrArg Prod.snd heq
        apply Prod.ext
        · ext; have := congrArg Fin.val h2; simp only [Fin.val_pred] at this
          have : p₁.2.val < p₁.1.val := hlt₁
          have : p₂.2.val < p₂.1.val := hlt₂
          omega
        · ext; simpa using congrArg Fin.val h1
      · intro q hq
        have hle : q.1 ≤ q.2.castSucc := not_lt.mp (Finset.mem_filter.mp hq).2
        have hq1_lt : q.1.val < k + 2 := by
          have h1 : q.1.val ≤ q.2.val := hle
          have h2 : q.2.val < k + 2 := q.2.isLt
          omega
        refine ⟨(q.2.succ, ⟨q.1.val, hq1_lt⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_castSucc, Fin.val_succ]
          have : q.1.val ≤ q.2.val := hle
          omega
        · apply Prod.ext
          · ext; simp
          · ext; simp
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        have hface : simplexFace (simplexFace s p.1) p.2 =
            simplexFace (simplexFace s p.2.castSucc) (p.1.pred (hne0 hlt)) := by
          have hcomp := succAbove_comp_succAbove_comm hlt
          have h1 := stdSimplex_map_eq_affSimplex p.1
          have h2 := stdSimplex_map_eq_affSimplex p.2
          have h3 := stdSimplex_map_eq_affSimplex p.2.castSucc
          have h4 := stdSimplex_map_eq_affSimplex (p.1.pred (hne0 hlt))
          have hl : (⟨_root_.stdSimplex.map p.1.succAbove, _root_.stdSimplex.continuous_map p.1.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map p.2.succAbove, _root_.stdSimplex.continuous_map p.2.succAbove⟩ =
              affSimplex (stdVert (k + 2) ∘ (p.1.succAbove ∘ p.2.succAbove)) := by
            rw [h1, h2, affSimplex_comp]
            congr 1; funext a; exact affSimplex_stdVert_apply _ _
          have hr : (⟨_root_.stdSimplex.map p.2.castSucc.succAbove,
                _root_.stdSimplex.continuous_map p.2.castSucc.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map (p.1.pred (hne0 hlt)).succAbove,
                _root_.stdSimplex.continuous_map (p.1.pred (hne0 hlt)).succAbove⟩ =
              affSimplex (stdVert (k + 2) ∘
                (p.2.castSucc.succAbove ∘ (p.1.pred (hne0 hlt)).succAbove)) := by
            rw [h3, h4, affSimplex_comp]
            congr 1; funext a; exact affSimplex_stdVert_apply _ _
          have hlr : (⟨_root_.stdSimplex.map p.1.succAbove, _root_.stdSimplex.continuous_map p.1.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map p.2.succAbove, _root_.stdSimplex.continuous_map p.2.succAbove⟩ =
              (⟨_root_.stdSimplex.map p.2.castSucc.succAbove,
                _root_.stdSimplex.continuous_map p.2.castSucc.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map (p.1.pred (hne0 hlt)).succAbove,
                _root_.stdSimplex.continuous_map (p.1.pred (hne0 hlt)).succAbove⟩ := by
            rw [hl, hr, hcomp]
          ext t
          exact congrArg s (congrArg (fun f : Simplex k (BarySimplex (k + 2)) => f t) hlr)
        dsimp only [term]
        rw [hface, ← Finsupp.single_neg]
        congr 1
        have hp1 : 1 ≤ p.1.val := by have : p.2.val < p.1.val := hlt; omega
        have hexp : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.pred (hne0 hlt)).val) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_pred]; omega
        rw [hexp, pow_succ]
        ring
    rw [hneg, neg_add_cancel]

lemma chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (-c) := by
  intro s hs t; exact hc s (by simpa using hs) t

lemma chainIn_sub {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) : ChainIn X (c₁ - c₂) := by
  rw [sub_eq_add_neg]; exact chainIn_add h₁ (chainIn_neg h₂)

lemma chainIn_mono {k : ℕ} {E : Type*} [TopologicalSpace E] {X Y : Set E}
    (hXY : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) : ChainIn Y c :=
  fun s hs t => hXY (hc s hs t)

lemma chainIn_boundary {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {b : Chain (k + 1) E} (hb : ChainIn X b) : ChainIn X (boundary k b) := by
  have hsum : boundary k b =
      ∑ s ∈ b.support, b s • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
    rw [boundary, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum b.support _ fun s hs => chainIn_smul _ (chainIn_sum Finset.univ _ fun i _ => ?_)
  exact chainIn_single _ _ fun t => hb s (Finsupp.mem_support_iff.mp hs) _

lemma isCycle_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (b : Chain (k + 1) E) : IsCycle (boundary k b) := by
  cases k with
  | zero => trivial
  | succ j => exact boundary_boundary b

private lemma bary_coord_le_one {q : ℕ} (t : BarySimplex q) (i : Fin (q + 1)) :
    t.val i ≤ 1 := by
  have hle := Finset.single_le_sum (f := t.val) (fun j _ => t.property.1 j) (Finset.mem_univ i)
  linarith [t.property.2]

private lemma bary_tail_sum {q : ℕ} (t : BarySimplex (q + 1)) :
    ∑ i : Fin (q + 1), t.val i.succ = 1 - t.val 0 := by
  have h := t.property.2
  rw [Fin.sum_univ_succ] at h
  linarith

private def coneRescale {q : ℕ} (t : BarySimplex (q + 1)) (ht : t.val 0 ≠ 1) : BarySimplex q :=
  ⟨fun i => t.val i.succ / (1 - t.val 0), by
    have hpos : 0 < 1 - t.val 0 := lt_of_le_of_ne (sub_nonneg.mpr (bary_coord_le_one t 0))
      (sub_ne_zero.mpr (Ne.symm ht)).symm
    refine ⟨fun i => div_nonneg (t.property.1 i.succ) hpos.le, ?_⟩
    rw [← Finset.sum_div, bary_tail_sum, div_self hpos.ne']⟩

private def coneMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) : Simplex (q + 1) E where
  toFun t :=
    if h : t.val 0 = 1 then x₀
    else t.val 0 • x₀ + (1 - t.val 0) • s (coneRescale t h)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h1 : t.val 0 = 1
    ·
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : BarySimplex q, ‖s u - x₀‖ ≤ M := by
        have hcomp : IsCompact (Set.range (fun u : BarySimplex q => ‖s u - x₀‖)) :=
          isCompact_range (s.continuous.sub continuous_const).norm
        obtain ⟨M, hM⟩ := hcomp.bddAbove
        exact ⟨max M 0, le_max_right _ _, fun u => le_trans (hM ⟨u, rfl⟩) (le_max_left _ _)⟩
      obtain ⟨M, hMnn, hM⟩ := hbdd
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hM1 : 0 < M + 1 := by linarith
      refine ⟨ε / (M + 1), div_pos hε hM1, fun t' ht' => ?_⟩
      simp only [dif_pos h1]
      by_cases h1' : t'.val 0 = 1
      · simp only [dif_pos h1', dist_self]; exact hε
      · simp only [dif_neg h1', dist_eq_norm]
        have hdiff : t'.val 0 • x₀ + (1 - t'.val 0) • s (coneRescale t' h1') - x₀ =
            (1 - t'.val 0) • (s (coneRescale t' h1') - x₀) := by
          rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (bary_coord_le_one t' 0))]
        have hdist0 : 1 - t'.val 0 < ε / (M + 1) := by
          have h0 : dist (t'.val 0) (t.val 0) ≤ dist t' t := dist_le_pi_dist t'.val t.val 0
          rw [h1, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (bary_coord_le_one t' 0))] at h0
          exact lt_of_le_of_lt h0 ht'
        have hlt : (1 - t'.val 0) * M < ε := by
          calc (1 - t'.val 0) * M ≤ (1 - t'.val 0) * (M + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (bary_coord_le_one t' 0))
            _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hdist0 hM1
            _ = ε := div_mul_cancel₀ ε hM1.ne'
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM _) (sub_nonneg.mpr (bary_coord_le_one t' 0))) hlt
    ·
      let g : BarySimplex (q + 1) → E := fun u =>
        if hu : u.val 0 = 1 then x₀
        else u.val 0 • x₀ + (1 - u.val 0) • s (coneRescale u hu)
      have hopen : IsOpen {u : BarySimplex (q + 1) | u.val 0 ≠ 1} :=
        isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
      have hcont_res : ContinuousOn (fun u : BarySimplex (q + 1) =>
          (fun i : Fin (q + 1) => u.val i.succ / (1 - u.val 0)))
          {u | u.val 0 ≠ 1} := by
        refine continuousOn_pi.mpr fun i => ContinuousOn.div
          (((continuous_apply i.succ).comp continuous_subtype_val).continuousOn)
          (continuousOn_const.sub ((continuous_apply 0).comp continuous_subtype_val).continuousOn)
          (fun u hu => sub_ne_zero.mpr (Ne.symm hu))
      have hcont_sub : ContinuousOn (fun u : BarySimplex (q + 1) =>
          if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu)
          {u | u.val 0 ≠ 1} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        refine (continuousOn_iff_continuous_domRestrict.mp hcont_res).congr fun ⟨u, hu⟩ => ?_
        have hu' : u.val 0 ≠ 1 := hu
        change (fun i : Fin (q + 1) => u.val i.succ / (1 - u.val 0)) =
          (if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu).val
        rw [dif_neg hu']; rfl
      have hcont_f : ContinuousAt (fun u : BarySimplex (q + 1) =>
          u.val 0 • x₀ + (1 - u.val 0) •
            s (if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu)) t := by
        refine ContinuousAt.add
          ((((continuous_apply 0).comp continuous_subtype_val).continuousAt).smul continuousAt_const)
          ((continuousAt_const.sub ((continuous_apply 0).comp continuous_subtype_val).continuousAt).smul
            (s.continuous.continuousAt.comp (hcont_sub.continuousAt (hopen.mem_nhds h1))))
      refine hcont_f.congr ?_
      filter_upwards [hopen.mem_nhds h1] with u hu
      simp [hu]

private lemma coneMap_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {x₀ : E} (hconv : StarConvex ℝ x₀ A) (hx₀ : x₀ ∈ A)
    {q : ℕ} {s : Simplex q E} (hs : ∀ u, s u ∈ A) (t : BarySimplex (q + 1)) :
    coneMap x₀ s t ∈ A := by
  dsimp only [coneMap, ContinuousMap.coe_mk]
  split_ifs with h
  · exact hx₀
  · exact hconv (hs _) (t.property.1 0) (sub_nonneg.mpr (bary_coord_le_one t 0)) (by ring)

private lemma simplexFace_coneMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) :
    simplexFace (coneMap x₀ s) 0 = s := by
  ext u
  have hmap : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 = 0 := by
    have h : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 =
        (affSimplex (stdVert (q + 1) ∘ (0 : Fin (q + 2)).succAbove) u).val 0 :=
      congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex (0 : Fin (q + 2)))
    rw [h, affSimplex_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [stdVert, (Fin.succ_ne_zero i).symm]
  have hmap_succ : ∀ i : Fin (q + 1),
      (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ = u.val i := by
    intro i
    have h : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ =
        (affSimplex (stdVert (q + 1) ∘ (0 : Fin (q + 2)).succAbove) u).val i.succ :=
      congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f u).val i.succ)
        (stdSimplex_map_eq_affSimplex (0 : Fin (q + 2)))
    rw [h, affSimplex_apply]
    simp only [Function.comp_apply]
    have hsum : (∑ a : Fin (q + 1), u.val a * (stdVert (q + 1) ((0 : Fin (q + 2)).succAbove a)).val i.succ) =
        ∑ a : Fin (q + 1), if a = i then u.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [stdVert, Fin.succAbove_zero]
      by_cases ha : a = i
      · subst ha; simp
      · have hne : i.succ ≠ a.succ := fun heq => ha (Fin.succ_injective _ heq).symm
        simp [ha, hne]
    rw [hsum]; simp
  change (coneMap x₀ s) (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u) = s u
  dsimp only [coneMap, ContinuousMap.coe_mk]
  have hne : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 ≠ 1 := by rw [hmap]; norm_num
  rw [dif_neg hne, hmap, zero_smul, zero_add, sub_zero, one_smul]
  congr 1
  ext i
  change (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ /
      (1 - (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0) = u.val i
  rw [hmap, hmap_succ, sub_zero, div_one]

private lemma simplexFace_coneMap_zero_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : Simplex 0 E) :
    simplexFace (coneMap x₀ s) 1 = ContinuousMap.const (BarySimplex 0) x₀ := by
  ext u
  have hmap : (_root_.stdSimplex.map (1 : Fin 2).succAbove u).val 0 = 1 := by
    have h : (_root_.stdSimplex.map (1 : Fin 2).succAbove u).val 0 =
        (affSimplex (stdVert 1 ∘ (1 : Fin 2).succAbove) u).val 0 :=
      congrArg (fun f : Simplex 0 (BarySimplex 1) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex (1 : Fin 2))
    rw [h, affSimplex_apply, Fin.sum_univ_one]
    have hu0 : u.val 0 = 1 := by simpa using u.property.2
    simp [stdVert, hu0]
  change (coneMap x₀ s) (_root_.stdSimplex.map (1 : Fin 2).succAbove u) = x₀
  dsimp only [coneMap, ContinuousMap.coe_mk]
  rw [dif_pos hmap]

private lemma simplexFace_coneMap_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex (q + 1) E) (j : Fin (q + 2)) :
    simplexFace (coneMap x₀ s) j.succ = coneMap x₀ (simplexFace s j) := by
  have hidx_zero : j.succ.succAbove 0 = 0 := by
    ext; simp only [Fin.succAbove, Fin.lt_def]; split_ifs <;> simp_all
  have hidx_succ : ∀ i : Fin (q + 1), j.succ.succAbove i.succ = (j.succAbove i).succ := by
    intro i
    ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  ext u
  have hmap0 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 = u.val 0 := by
    have h : (_root_.stdSimplex.map j.succ.succAbove u).val 0 =
        (affSimplex (stdVert (q + 2) ∘ j.succ.succAbove) u).val 0 :=
      congrArg (fun f : Simplex (q + 1) (BarySimplex (q + 2)) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex j.succ)
    rw [h, affSimplex_apply, Fin.sum_univ_succ]
    simp only [Function.comp_apply, hidx_zero, hidx_succ]
    have h0 : (stdVert (q + 2) 0).val 0 = 1 := by simp [stdVert]
    have hrest : ∀ i : Fin (q + 1), (stdVert (q + 2) (j.succAbove i).succ).val 0 = 0 := fun i => by
      simp [stdVert, (Fin.succ_ne_zero (j.succAbove i)).symm]
    simp [h0, hrest]
  change (coneMap x₀ s) (_root_.stdSimplex.map j.succ.succAbove u) =
    (coneMap x₀ (simplexFace s j)) u
  dsimp only [coneMap, ContinuousMap.coe_mk]
  by_cases hu0 : u.val 0 = 1
  · have hm1 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 = 1 := hmap0.trans hu0
    rw [dif_pos hm1, dif_pos hu0]
  · have hm1 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 ≠ 1 := by rw [hmap0]; exact hu0
    rw [dif_neg hm1, dif_neg hu0, hmap0]
    congr 2
    change s (coneRescale (_root_.stdSimplex.map j.succ.succAbove u) hm1) =
      s (_root_.stdSimplex.map j.succAbove (coneRescale u hu0))
    congr 1
    ext r
    have hl : (_root_.stdSimplex.map j.succ.succAbove u).val r.succ =
        ∑ i : Fin (q + 1), u.val i.succ * (stdVert (q + 1) (j.succAbove i)).val r := by
      have h : (_root_.stdSimplex.map j.succ.succAbove u).val r.succ =
          (affSimplex (stdVert (q + 2) ∘ j.succ.succAbove) u).val r.succ :=
        congrArg (fun f : Simplex (q + 1) (BarySimplex (q + 2)) => (f u).val r.succ)
          (stdSimplex_map_eq_affSimplex j.succ)
      rw [h, affSimplex_apply, Fin.sum_univ_succ]
      simp only [Function.comp_apply, hidx_zero, hidx_succ]
      have h0 : (stdVert (q + 2) 0).val r.succ = 0 := by simp [stdVert, Fin.succ_ne_zero]
      rw [h0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [stdVert, Fin.succ_inj]
    have hr : (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r =
        ∑ i : Fin (q + 1), (u.val i.succ / (1 - u.val 0)) * (stdVert (q + 1) (j.succAbove i)).val r := by
      have h : (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r =
          (affSimplex (stdVert (q + 1) ∘ j.succAbove) (coneRescale u hu0)).val r :=
        congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f (coneRescale u hu0)).val r)
          (stdSimplex_map_eq_affSimplex j)
      rw [h, affSimplex_apply]
      rfl
    change (_root_.stdSimplex.map j.succ.succAbove u).val r.succ /
        (1 - (_root_.stdSimplex.map j.succ.succAbove u).val 0) =
      (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r
    rw [hmap0, hl, hr, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring

def coneChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex q E => Finsupp.single (coneMap x₀ s) (1 : ℚ))

private lemma coneChain_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) (r : ℚ) :
    coneChain x₀ q (Finsupp.single s r) = Finsupp.single (coneMap x₀ s) r := by
  simp [coneChain]

lemma chainIn_coneChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {x₀ : E} (hconv : StarConvex ℝ x₀ A) (hx₀ : x₀ ∈ A)
    {q : ℕ} {c : Chain q E} (hc : ChainIn A c) :
    ChainIn A (coneChain x₀ q c) := by
  have hsum : coneChain x₀ q c = ∑ s ∈ c.support, Finsupp.single (coneMap x₀ s) (c s) := by
    rw [coneChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  rw [hsum]
  exact chainIn_sum c.support _ fun s hs =>
    chainIn_single _ _ (coneMap_mem hconv hx₀ (hc s (Finsupp.mem_support_iff.mp hs)))

lemma boundary_coneChain_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (c : Chain 0 E) :
    boundary 0 (coneChain x₀ 0 c) =
      c - (c.sum fun _ r => r) • Finsupp.single (ContinuousMap.const (BarySimplex 0) x₀) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]
    abel
  | single s r =>
    rw [coneChain_single, boundary_single, Fin.sum_univ_two, simplexFace_coneMap_zero,
      simplexFace_coneMap_zero_const, Finsupp.sum_single_index rfl]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      smul_eq_mul, mul_one, sub_eq_add_neg, smul_neg, Finsupp.single_neg]

lemma boundary_coneChain_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (j : ℕ) (c : Chain (j + 1) E) :
    boundary (j + 1) (coneChain x₀ (j + 1) c) = c - coneChain x₀ j (boundary j c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s r =>
    rw [coneChain_single, boundary_single, boundary_single, Fin.sum_univ_succ,
      simplexFace_coneMap_zero, map_smul, map_sum, smul_add, Finsupp.smul_single,
      Fin.val_zero, pow_zero, smul_eq_mul, mul_one, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [simplexFace_coneMap_succ, coneChain_single, Fin.val_succ, pow_succ, ← Finsupp.single_neg]
    congr 1; ring

lemma split_chain_two_sets {q : ℕ} {E : Type*} [TopologicalSpace E] {U V : Set E}
    (u : Chain q E) (hu : ∀ s, u s ≠ 0 → (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ a b : Chain q E, ChainIn U a ∧ ChainIn V b ∧ u = a + b := by
  classical
  let a : Chain q E := u.filter (fun s => ∀ t, s t ∈ U)
  let b : Chain q E := u.filter (fun s => ¬ ∀ t, s t ∈ U)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact hU t
    · exact absurd rfl hs
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact absurd rfl hs
    · exact (hu s hs).resolve_left hU t
  · ext s
    simp only [a, b, Finsupp.add_apply, Finsupp.filter_apply]
    split_ifs <;> simp

lemma chain_retract {E : Type} [TopologicalSpace E]
    {X U : Set E} (hXU : X ⊆ U) (r : E → E) (hr_cont : ContinuousOn r U)
    (hr_mem : ∀ z ∈ U, r z ∈ X) (hr_fix : ∀ x ∈ X, r x = x) :
    ∃ P : ∀ k : ℕ, Chain k E →ₗ[ℚ] Chain k E,
      (∀ {k} {c : Chain k E}, ChainIn U c → ChainIn X (P k c)) ∧
      (∀ {k} {c : Chain k E}, ChainIn X c → P k c = c) ∧
      (∀ {k} {c : Chain (k+1) E}, ChainIn U c → boundary k (P (k+1) c) = P k (boundary k c)) ∧
      ∀ {k} (s : Simplex k E), (∀ t, s t ∈ U) →
        ∃ u : Simplex k E, (∀ t, u t = r (s t)) ∧
          P k (Finsupp.single s (1 : ℚ)) = Finsupp.single u 1 := by
  classical
  let pushSimplex : ∀ {k : ℕ}, Simplex k E → Simplex k E := fun s =>
    if h : ∀ t, s t ∈ U then
      ⟨fun t => r (s t), hr_cont.comp_continuous s.continuous h⟩
    else s
  let pushR (k : ℕ) : Chain k E →ₗ[ℚ] Chain k E :=
    Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (pushSimplex s) (1 : ℚ))
  have hpushR_single : ∀ {k : ℕ} (s : Simplex k E) (c : ℚ),
      pushR k (Finsupp.single s c) = Finsupp.single (pushSimplex s) c := fun s c => by
    simp [pushR]
  have hpushSimplex_mem : ∀ {k : ℕ} (s : Simplex k E), (∀ t, s t ∈ U) →
      ∀ t, pushSimplex s t ∈ X := by
    intro k s hs t
    dsimp only [pushSimplex]
    rw [dif_pos hs]
    exact hr_mem _ (hs t)
  have hpushSimplex_fix : ∀ {k : ℕ} (s : Simplex k E), (∀ t, s t ∈ X) →
      pushSimplex s = s := by
    intro k s hs
    have hsU : ∀ t, s t ∈ U := fun t => hXU (hs t)
    ext t
    dsimp only [pushSimplex]
    rw [dif_pos hsU]
    exact hr_fix _ (hs t)
  have hpushSimplex_face : ∀ {k : ℕ} (s : Simplex (k + 1) E), (∀ t, s t ∈ U) →
      ∀ i : Fin (k + 2), simplexFace (pushSimplex s) i = pushSimplex (simplexFace s i) := by
    intro k s hs i
    have hsi : ∀ t, simplexFace s i t ∈ U := fun t => hs _
    ext t
    change (pushSimplex s) (_root_.stdSimplex.map i.succAbove t) = (pushSimplex (simplexFace s i)) t
    dsimp only [pushSimplex]
    rw [dif_pos hs, dif_pos hsi]
    rfl
  have hpushR_chainIn : ∀ {k : ℕ} {c : Chain k E}, ChainIn U c → ChainIn X (pushR k c) := by
    intro k c hc
    have hsum : pushR k c = ∑ s ∈ c.support, Finsupp.single (pushSimplex s) (c s) := by
      dsimp only [pushR]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hsum]
    exact chainIn_sum c.support _ fun s hs =>
      chainIn_single _ _ (hpushSimplex_mem s (hc s (Finsupp.mem_support_iff.mp hs)))
  have hpushR_fix : ∀ {k : ℕ} {c : Chain k E}, ChainIn X c → pushR k c = c := by
    intro k c hc
    have hsum : pushR k c = ∑ s ∈ c.support, Finsupp.single (pushSimplex s) (c s) := by
      dsimp only [pushR]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hsum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hpushSimplex_fix s (hc s (Finsupp.mem_support_iff.mp hs))]
  have hpushR_bdry : ∀ {k : ℕ} {c : Chain (k + 1) E}, ChainIn U c →
      boundary k (pushR (k + 1) c) = pushR k (boundary k c) := by
    intro k c hc
    have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
      conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsU : ∀ t, s t ∈ U := hc s (Finsupp.mem_support_iff.mp hs)
    rw [hpushR_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpushR_single, hpushSimplex_face s hsU i]
  refine ⟨pushR, hpushR_chainIn, hpushR_fix, hpushR_bdry, ?_⟩
  intro k s hs
  refine ⟨pushSimplex s, ?_, hpushR_single s _⟩
  intro t
  dsimp only [pushSimplex]
  rw [dif_pos hs]
  rfl

lemma project_filling {E : Type} [TopologicalSpace E]
    {X U : Set E} (hXU : X ⊆ U) (r : E → E) (hr_cont : ContinuousOn r U)
    (hr_mem : ∀ z ∈ U, r z ∈ X) (hr_fix : ∀ x ∈ X, r x = x)
    {q : ℕ} (a : Chain q E) (ha : ChainIn X a)
    (b : Chain (q+1) E) (hb : ChainIn U b) (e : boundary q b = a) :
    ∃ t : Chain (q+1) E, ChainIn X t ∧ boundary q t = a := by
  obtain ⟨pushR,hpushR_chainIn,hpushR_fix,hpushR_bdry,_⟩ :=
    chain_retract hXU r hr_cont hr_mem hr_fix
  refine ⟨pushR (q+1) b, hpushR_chainIn hb, ?_⟩
  rw [hpushR_bdry hb, e, hpushR_fix ha]
end
end SmallLocal

-- LocalHomotopy
namespace SmallLocal
open Set Metric OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j l : ℕ} {U : Set E}

def gen (s : Simplex j E) : Chain j E := Finsupp.single s 1
omit [NormedSpace ℝ E] in
lemma expand_gen (a : Chain j E) : a = ∑ s ∈ a.support, a s • gen s := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [Finsupp.sum]
  exact Finset.sum_congr rfl fun s _ => by simp [gen]
omit [NormedSpace ℝ E] in
lemma linear_carrier (F : Chain j E →ₗ[ℚ] Chain l E)
    {a : Chain j E} {S : Set E}
    (h : ∀ s, a s ≠ 0 → ChainIn S (F (gen s))) :
    ChainIn S (F a) := by
  rw [expand_gen a, map_sum]
  apply chainIn_sum
  intro s hs
  rw [map_smul]
  exact chainIn_smul _ (h s (Finsupp.mem_support_iff.mp hs))

lemma cone_operator (D : Chain j E →ₗ[ℚ] Chain j E)
    (h : ∀ s : Simplex j E, (∀ t, s t ∈ U) →
      boundary j (coneChain (s (stdVert j 0)) j (D (gen s))) = D (gen s)) :
    ∃ H : Chain j E →ₗ[ℚ] Chain (j+1) E,
      (∀ a, ChainIn U a → boundary j (H a) = D a) ∧
      ∀ s : Simplex j E, H (gen s) = coneChain (s (stdVert j 0)) j (D (gen s)) := by
  let H : Chain j E →ₗ[ℚ] Chain (j+1) E :=
    Finsupp.linearCombination ℚ fun s => coneChain (s (stdVert j 0)) j (D (gen s))
  have g (s : Simplex j E) :
      H (gen s) = coneChain (s (stdVert j 0)) j (D (gen s)) := by
    simp [H, gen]
  refine ⟨H, ?_, g⟩
  intro a ha
  rw [expand_gen a, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, map_smul, map_smul, g, h s (ha s (Finsupp.mem_support_iff.mp hs))]

lemma cone_carrier (D : Chain j E →ₗ[ℚ] Chain j E)
    {H : Chain j E →ₗ[ℚ] Chain (j+1) E}
    (he : ∀ s : Simplex j E, H (gen s) = coneChain (s (stdVert j 0)) j (D (gen s)))
    {r : E → E} {S : Set E} (conv : Convex ℝ S)
    (hD : ∀ s, (∀ t, s t ∈ U ∩ S ∩ r ⁻¹' S) → ChainIn S (D (gen s)))
    (a : Chain j E) (ha : ChainIn (U ∩ S ∩ r ⁻¹' S) a) :
    ChainIn S (H a) := by
  refine linear_carrier H ?_
  intro s hs
  rw [he]
  have v : s (stdVert j 0) ∈ S := (ha s hs _).1.2
  exact chainIn_coneChain (conv.starConvex v) v (hD s (ha s hs))
end SmallLocal

-- VertexChain
namespace SmallHodge
open Set SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

def vertexChain (p : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain q E :=
  Finsupp.linearCombination ℚ fun s => gen (vertexModel p s)

theorem vertex_single (p : E → E) (s : Simplex q E) (r : ℚ) :
    vertexChain p q (Finsupp.single s r) = Finsupp.single (vertexModel p s) r := by
  simp [vertexChain,gen]

theorem vertex_gen (p : E → E) (s : Simplex q E) :
    vertexChain p q (gen s) = gen (vertexModel p s) := vertex_single _ _ _

theorem vertex_boundary (p : E → E) (a : Chain (q+1) E) :
    boundary q (vertexChain p (q+1) a) = vertexChain p q (boundary q a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s r =>
    simp only [vertex_single,boundary,Finsupp.linearCombination_single,map_smul,
      map_sum,vertexModel_face]

theorem vertex_cycle (p : E → E) {a : Chain q E} (za : IsCycle a) :
    IsCycle (vertexChain p q a) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at za
    change boundary j _ = 0
    rw [vertex_boundary,za,map_zero]

theorem vertex_convex (p : E → E) {S : Set E} (conv : Convex ℝ S)
    (s : Simplex q E) (hs : ∀ t, p (s t) ∈ S) : ChainIn S (vertexChain p q (gen s)) := by
  rw [vertex_gen]
  exact chainIn_single _ _ (affineModel_sub conv (fun _ => hs _))
end SmallHodge

-- RetractModel
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ}

structure RetractModel (X : Set E) (I : Type) where
  V : Set E
  radius : ℝ
  pos : 0 < radius
  ball_sub : ∀ x ∈ X, ball x (radius + radius) ⊆ V
  center : I → E
  cover : ∀ x ∈ X, ∃ i, dist (center i) x < radius
  Q : ∀ q, Chain q E →ₗ[ℚ] Chain q E
  inside : ∀ {q} {a : Chain q E}, ChainIn V a → ChainIn X (Q q a)
  fixed : ∀ {q} {a : Chain q E}, ChainIn X a → Q q a = a
  comm : ∀ {q} {a : Chain (q+1) E}, ChainIn V a → boundary q (Q (q+1) a) = Q q (boundary q a)
omit [NormedSpace ℝ E] in
theorem exists_model (cx : IsCompact X) {V : Set E} (op : IsOpen V) (sub : X ⊆ V)
    (r : E → E) (cont : ContinuousOn r V) (mem : MapsTo r V X) (fix : ∀ x ∈ X, r x = x) :
    ∃ m : ℕ, Nonempty (RetractModel X (Fin (m+1))) := by
  obtain ⟨δ,pos,near⟩ := cx.exists_thickening_subset_open op sub
  obtain ⟨s,_,sf,cov⟩ := finite_cover_balls_of_compact cx (half_pos pos)
  let := sf.fintype
  let m := Fintype.card ↥s
  let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  let a : Fin (m+1) → E := Fin.cases 0 (fun j => (e j).val)
  obtain ⟨Q,hQ,fQ,bQ,_⟩ := chain_retract sub r cont (fun _ hx => mem hx) fix
  refine ⟨m, ⟨⟨V,δ/2,half_pos pos,?_,a,?_,Q,hQ,fQ,bQ⟩⟩⟩
  · intro x hx
    rw [add_halves]
    exact fun z hz => near (mem_thickening_iff.mpr ⟨x,hx,hz⟩)
  · intro x hx
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (cov hx)
    obtain ⟨j,hj⟩ := e.surjective ⟨z,hz⟩
    exact ⟨j.succ,by simpa [a,hj,dist_comm] using mem_ball.mp h⟩
variable (M : RetractModel X I)

def RetractModel.model (v : Fin (q+1) → I) : Chain q E :=
  M.Q q (gen (affineModel (M.center ∘ v)))
end SmallHodge

-- SmoothNet
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ}

structure SmoothNet (M : RetractModel X I) where
  r : E → E
  reg : ContDiff ℝ ∞ r
  fix : ∀ x ∈ X, r x = x
  maps : MapsTo r M.V X
  equation : ∀ {j} (s : Simplex j E), lands M.V s →
    M.Q j (gen s) = gen (smoothProjection r reg s)

theorem smooth_net (cx : IsCompact X) {V : Set E} (op : IsOpen V) (sub : X ⊆ V)
    (r : E → E) (reg : ContDiff ℝ ∞ r) (mem : MapsTo r V X) (fix : ∀ x ∈ X, r x = x) :
    ∃ (m : ℕ) (M : RetractModel X (Fin (m+1))), Nonempty (SmoothNet M) := by
  obtain ⟨δ,pos,near⟩ := cx.exists_thickening_subset_open op sub
  obtain ⟨s,_,sf,cov⟩ := finite_cover_balls_of_compact cx (half_pos pos)
  let := sf.fintype
  let m := Fintype.card ↥s
  let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  let a : Fin (m+1) → E := Fin.cases 0 (fun j => (e j).val)
  obtain ⟨Q,hQ,fQ,bQ,sQ⟩ := chain_retract sub r reg.continuous.continuousOn
    (fun _ hx => mem hx) fix
  have balls : ∀ x ∈ X, ball x (δ/2+δ/2) ⊆ V := by
    intro x hx
    rw [add_halves]
    exact fun z hz => near (mem_thickening_iff.mpr ⟨x,hx,hz⟩)
  have labels : ∀ x ∈ X, ∃ i, dist (a i) x < δ/2 := by
    intro x hx
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (cov hx)
    obtain ⟨j,hj⟩ := e.surjective ⟨z,hz⟩
    exact ⟨j.succ,by simpa [a,hj,dist_comm] using mem_ball.mp h⟩
  let M : RetractModel X (Fin (m+1)) := ⟨V,δ/2,half_pos pos,balls,a,labels,Q,hQ,fQ,bQ⟩
  refine ⟨m,M,⟨⟨r,reg,fix,mem,?_⟩⟩⟩
  intro j t ht
  obtain ⟨u,hu,eq⟩ := sQ t ht
  have same : u = smoothProjection r reg t := ContinuousMap.ext hu
  rw [same] at eq
  exact eq
variable {M : RetractModel X I} (G : SmoothNet M)
include G in
theorem SmoothNet.smooth_chain {v : Fin (q+1) → E} (h : lands M.V (affineModel v)) :
    IsSmoothChain (M.Q q (gen (affineModel v))) := by
  rw [G.equation _ h]
  intro s hs
  by_cases e : s = smoothProjection G.r G.reg (affineModel v)
  · rw [e]
    exact smoothProjection_affine _ _ _
  exact (hs (Finsupp.single_eq_of_ne e)).elim
end SmallHodge

-- VertexHomotopy
namespace SmallHodge
open Set SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem vertex_homotopy (r : E → E) (j : ℕ) :
    ∃ H : Chain j E →ₗ[ℚ] Chain (j+1) E,
      (∀ a, ChainIn U a → IsCycle a → boundary j (H a) = a - vertexChain r j a) ∧
      ∀ S, Convex ℝ S → ∀ a, ChainIn (U ∩ S ∩ r ⁻¹' S) a → ChainIn S (H a) := by
  have stay {q} (s : Simplex q E) {S : Set E} (conv : Convex ℝ S)
      (hs : ∀ t, s t ∈ U ∩ S ∩ r ⁻¹' S) :
      ChainIn S (gen s - vertexChain r q (gen s)) :=
    chainIn_sub (chainIn_single _ _ fun t => (hs t).1.2)
      (vertex_convex r conv s fun t => (hs t).2)
  induction j with
  | zero =>
    let D := LinearMap.id - vertexChain r 0
    have cond (s : Simplex 0 E) (hs : ∀ t, s t ∈ U) :
        boundary 0 (coneChain (s (stdVert 0 0)) 0 (D (gen s))) = D (gen s) := by
      have e := vertex_gen r s
      change boundary 0 (coneChain _ 0 (gen s - vertexChain r 0 (gen s))) = gen s - vertexChain r 0 (gen s)
      rw [e, map_sub, map_sub, boundary_coneChain_zero, boundary_coneChain_zero]
      simp only [gen]
      rw [Finsupp.sum_single_index rfl,Finsupp.sum_single_index rfl]
      abel
    obtain ⟨H,hH,g⟩ := cone_operator D cond
    refine ⟨H, fun a ha _ => hH a ha, ?_⟩
    intro S conv a ha
    exact cone_carrier D g conv (fun s hs => stay s conv hs) a ha
  | succ j ih =>
    obtain ⟨K,hK,car⟩ := ih
    let D := LinearMap.id - vertexChain r (j+1) - K.comp (boundary j)
    have cond (s : Simplex (j+1) E) (hs : ∀ t, s t ∈ U) :
        boundary (j+1) (coneChain (s (stdVert (j+1) 0)) (j+1) (D (gen s))) = D (gen s) := by
      have h : ChainIn U (gen s) := chainIn_single _ _ hs
      have cycle : boundary j (D (gen s)) = 0 := by
        change boundary j (gen s - vertexChain r (j+1) (gen s) - K (boundary j (gen s))) = 0
        rw [map_sub, map_sub, vertex_boundary, hK _ (chainIn_boundary h) (isCycle_boundary _), sub_self]
      rw [boundary_coneChain_succ, cycle, map_zero, sub_zero]
    obtain ⟨H,hH,g⟩ := cone_operator D cond
    refine ⟨H, ?_, ?_⟩
    · intro a ha za
      rw [hH a ha]
      change a - vertexChain r (j+1) a - K (boundary j a) = _
      change boundary j a = 0 at za
      rw [za, map_zero, sub_zero]
    · intro S conv a ha
      refine cone_carrier D g conv ?_ a ha
      intro s hs
      exact chainIn_sub (stay s conv hs)
        (car S conv _ (chainIn_boundary (chainIn_single s 1 hs)))
end SmallHodge

-- SnapModel
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ}

def tiny (δ : ℝ) (a : Chain q E) :=
  ∀ s, a s ≠ 0 → ∀ x y, dist (s x) (s y) < δ
omit [NormedSpace ℝ E] in
theorem tiny.mono {δ ε : ℝ} {a : Chain q E} (h : tiny δ a) (le : δ ≤ ε) :
    tiny ε a := fun s hs x y => (h s hs x y).trans_le le
variable (M : RetractModel X I) (κ : E → I)

def RetractModel.snap (q : ℕ) : Chain q E →ₗ[ℚ] Chain q E :=
  (M.Q q).comp (vertexChain (M.center ∘ κ) q)

def simplexLabels (s : Simplex q E) (κ : E → I) := fun i => κ (s (vert q i))

theorem RetractModel.snap_gen (s : Simplex q E) :
    M.snap κ q (gen s) = M.model (simplexLabels s κ) := by
  rw [RetractModel.snap,LinearMap.comp_apply,vertex_gen]
  rfl

def RetractModel.labels := ∀ x ∈ X, dist (M.center (κ x)) x < M.radius

theorem RetractModel.nearby (hκ : M.labels κ)
    {a : Chain q E} (ha : ChainIn X a) (sm : tiny M.radius a) (s) (hs : a s ≠ 0) :
    ∃ B, Convex ℝ B ∧ B ⊆ M.V ∧
      ∀ t, s t ∈ X ∩ B ∩ (M.center ∘ κ) ⁻¹' B := by
  let x := s (vert q 0)
  refine ⟨ball x (M.radius + M.radius),convex_ball _ _,M.ball_sub _ (ha s hs _),?_⟩
  intro t
  have d : dist (s t) x < M.radius := sm s hs _ _
  exact ⟨⟨ha s hs t,mem_ball.mpr (d.trans_le (le_add_of_nonneg_right M.pos.le))⟩,
    mem_ball.mpr ((dist_triangle _ (s t) x).trans_lt (add_lt_add (hκ _ (ha s hs t)) d))⟩

theorem RetractModel.snap_cycle (hκ : M.labels κ)
    {a : Chain q E} (ha : ChainIn X a) (za : IsCycle a) (sm : tiny M.radius a) :
    ChainIn X (M.snap κ q a) ∧ IsCycle (M.snap κ q a) ∧
    ∃ b, ChainIn X b ∧ boundary q b = a - M.snap κ q a := by
  let p := M.center ∘ κ
  have inV : ChainIn M.V (vertexChain p q a) := by
    refine linear_carrier _ ?_
    intro s hs
    obtain ⟨B,conv,sub,h⟩ := M.nearby κ hκ ha sm s hs
    exact chainIn_mono sub (vertex_convex p conv s (fun t => (h t).2))
  refine ⟨M.inside inV,?_,?_⟩
  · have cyc := vertex_cycle p za
    cases q with
    | zero => trivial
    | succ j =>
      change boundary j (vertexChain p (j+1) a) = 0 at cyc
      change boundary j (M.Q (j+1) (vertexChain p (j+1) a)) = 0
      rw [M.comm inV,cyc,map_zero]
  obtain ⟨H,hH,stay⟩ := vertex_homotopy (U := X) p q
  have inH : ChainIn M.V (H a) := by
    refine linear_carrier _ ?_
    intro s hs
    obtain ⟨B,conv,sub,h⟩ := M.nearby κ hκ ha sm s hs
    exact chainIn_mono sub (stay B conv _ (chainIn_single _ _ h))
  refine ⟨M.Q (q+1) (H a),M.inside inH,?_⟩
  rw [M.comm inH,hH a ha za,map_sub,M.fixed ha]
  rfl
end SmallHodge

-- FiniteModel
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ} (M : RetractModel X I)
omit [NormedSpace ℝ E] in
theorem RetractModel.choose [Nonempty I] : ∃ κ, M.labels κ := by
  classical
  let κ : E → I := fun x => if hx : x ∈ X then Classical.choose (M.cover x hx)
    else Classical.arbitrary I
  exact ⟨κ,fun x hx => by simpa only [κ,dif_pos hx] using Classical.choose_spec (M.cover x hx)⟩
end SmallHodge

-- SmoothCycles
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ} {M : RetractModel X I}

def regularChains (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    Submodule ℚ (Chain q E) where
  carrier := {a | IsSmoothChain a}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro a b ha hb s nz
    by_cases h : a s = 0
    · exact hb s (by simpa only [Finsupp.add_apply,h,zero_add] using nz)
    · exact ha s h
  smul_mem' := by
    intro c a ha s nz
    exact ha s (fun z => nz (by simp [z]))
variable (G : SmoothNet M)
include G

theorem SmoothNet.tiny_smooth {κ : E → I} (hκ : M.labels κ)
    {a : Chain q E} (ha : ChainIn X a) (sm : tiny M.radius a) :
    IsSmoothChain (M.snap κ q a) := by
  change M.snap κ q a ∈ regularChains E q
  rw [expand_gen a,map_sum]
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨B,conv,sub,h⟩ := M.nearby κ hκ ha sm s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,M.snap_gen]
  apply Submodule.smul_mem
  exact G.smooth_chain (v := M.center ∘ simplexLabels s κ)
    (fun t => sub (affineModel_sub conv (fun i => (h (vert q i)).2) t))

theorem SmoothNet.representative [Nonempty I] (a : Chain q E)
    (ha : ChainIn X a) (za : IsCycle a) :
    ∃ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary q b = a - u := by
  obtain ⟨κ,hκ⟩ := M.choose
  obtain ⟨c,hc,zc,sm,b,hb,eb⟩ := diameter_subdivision M.pos a ha za
  obtain ⟨hu,zu,g,hg,eg⟩ := M.snap_cycle κ hκ hc zc sm
  refine ⟨M.snap κ q c,hu,G.tiny_smooth hκ hc sm,zu,b+g,chainIn_add hb hg,?_⟩
  rw [map_add,eb,eg,sub_add_sub_cancel]
end SmallHodge

-- TubeAux
namespace SmallNerve
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
section

private lemma sum_mul_star_eq_sum_norm_sq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 0 < ‖z j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))

private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_sum_norm_sq]
  exact_mod_cast (sum_norm_sq_pos_of_ne_zero hz).ne'

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  refine continuousOn_pi.mpr fun ij => ?_
  refine ContinuousOn.div
    (((continuous_apply ij.1).continuousOn).mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn)
    (continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).continuousOn).mul
        (continuous_star.comp (continuous_apply j)).continuousOn)
    (fun z hz => sum_mul_star_ne_zero hz)

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := {z | ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1}
  let SX : Set (Fin (n + 1) → ℂ) := S ∩ {z | ∀ f ∈ eqs, MvPolynomial.eval z f = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).norm.pow 2)) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℂ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hle : ‖z j‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 := hz
      linarith
    nlinarith [norm_nonneg (z j)]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hSX_closed : IsClosed {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} := by
    have heq : {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} =
        ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0} := by
      ext z; simp
    rw [heq]
    refine isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have hSX_comp : IsCompact SX := hS_comp.inter_right hSX_closed
  have hSX_ne0 : SX ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1 := hz.1
    rw [h0] at h1
    simp at h1
  have himg : projPt '' SX = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem _).mpr ⟨z, hSX_ne0 hz, rfl, hz.2⟩
    · intro hx
      obtain ⟨z, hz0, rfl, hzeq⟩ := (hmem x).mp hx
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hz0
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc0 : c ≠ 0 := by dsimp only [c]; exact_mod_cast (inv_pos.mpr hrpos).ne'
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc0 z⟩
      · change ∑ j : Fin (n + 1), ‖c * z j‖ ^ 2 = 1
        have hsq : ∀ j, ‖c * z j‖ ^ 2 = r⁻¹ ^ 2 * ‖z j‖ ^ 2 := fun j => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hrpos).le]
        simp_rw [hsq, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt hpos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hrpos.ne')]
      · intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        have hsc : MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg : ∑ i : Fin (n + 1), d i = e := by
            have := he (MvPolynomial.mem_support_iff.mp hd)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          have hprod : ∏ i : Fin (n + 1), (c • z) i ^ d i = c ^ e * ∏ i : Fin (n + 1), z i ^ d i := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, hdeg]
          rw [hprod]; ring
        rw [hsc, hzeq f hf, mul_zero]
  rw [← himg]
  exact hSX_comp.image_of_continuousOn ((continuousOn_projPt n).mono hSX_ne0)
end
end SmallNerve

-- PointCharts
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure ChartedProjective (C : Set (HSpace n)) (d : ℕ) : Prop where
  alg : ProjAlg n C
  ne : C.Nonempty
  charts : HasCharts C d

theorem ChartedProjective.cone (h : ChartedProjective C d) : (coneOf C).Nonempty := by
  obtain ⟨x,hx⟩ := h.ne
  obtain ⟨A,mem⟩ := h.charts _ hx
  exact ⟨_,A.lift.2.2 _ (A.coordinate ⟨hx,mem⟩).1⟩
end SupportDimension

-- SmoothProjective
namespace SmallHodge
open Set SmallLocal SupportDimension OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {n d q : ℕ} {X : Set (HSpace n)}

theorem projective_smooth_retract (sm : SmoothProj n d X) :
    ∃ (V : Set (HSpace n)) (g : HSpace n → HSpace n),
      IsOpen V ∧ X ⊆ V ∧ ContDiff ℝ ∞ g ∧ MapsTo g V X ∧ ∀ x ∈ X, g x = x := by
  refine compose_retractions (SmallNerve.isCompact_of_projAlg sm.1) ?_
  intro x hx
  obtain ⟨A,hA⟩ := smooth_charts sm x hx
  exact A.retract ⟨hx,hA⟩

theorem projective_smooth_net (sm : SmoothProj n d X) :
    ∃ (m : ℕ) (M : RetractModel X (Fin (m+1))), Nonempty (SmoothNet M) := by
  obtain ⟨V,g,op,sub,reg,mem,fix⟩ := projective_smooth_retract sm
  exact smooth_net (SmallNerve.isCompact_of_projAlg sm.1) op sub g reg mem fix

theorem smooth_representative (sm : SmoothProj n d X) (a : Chain q (HSpace n))
    (ha : ChainIn X a) (za : IsCycle a) :
    ∃ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary q b = a - u := by
  obtain ⟨m,M,⟨G⟩⟩ := projective_smooth_net sm
  exact G.representative a ha za

theorem smooth_homology (sm : SmoothProj n d X) (x : XHom X q) :
    ∃ a : supportedCycles X q, IsSmoothChain a.val ∧ XClass X q a = x := by
  obtain ⟨u,rfl⟩ := class_surjective (boundary q) (supportedCycles X q) (allowedChains X (q+1)) x
  obtain ⟨a,ha,sa,za,b,hb,eb⟩ := smooth_representative sm u.val u.property.1 u.property.2
  let v : supportedCycles X q := ⟨a,ha,za⟩
  exact ⟨v,sa,((class_eq_iff _ _ _ u v).mpr ⟨b,hb,eb⟩).symm⟩
end SmallHodge
end

/- Minimize the image dimension over neighborhoods, then maximize this
minimum over supports. Intersecting neighborhoods recovers inclusion
of images, even when the support and its neighborhood are singular. -/
open OMA.S_wp_hodge_conjecture Set Module SmallHodge
open SmallLocal (expand_gen diameter_subdivision)
open scoped Classical
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1.H1 := by
  classical
  intro n d X sx k _ E B A z
  let q := 2*k
  let Q := B.mkQ
  obtain ⟨m,M,_⟩ := projective_smooth_net sx
  obtain ⟨κ,e⟩ := M.choose
  let D := Submodule.span ℚ (range (fun w : Fin (q+1) → Fin (m+1) => Q (M.model w)))
  have fd : Module.Finite ℚ D :=
    (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range _))
  have le (U : Set E) : z U ≤ D := by
    dsimp only [z,A]
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,⟨ha,za⟩,rfl⟩
    have ia : ChainIn X a := fun s hs t => (ha s hs t).1
    obtain ⟨c,hc,zc,tiny,b,hb,eb⟩ := diameter_subdivision M.pos a ia za
    obtain ⟨_,_,g,hg,eg⟩ := M.snap_cycle κ e hc zc tiny
    have eq : Q a = Q (M.snap κ q c) := by
      apply (Submodule.Quotient.eq B).mpr
      exact Submodule.subset_span (show ∃ w, ChainIn X w ∧ boundary (2*k) w = a - M.snap κ q c
        from ⟨b+g,SmallLocal.chainIn_add hb hg,by rw [map_add,eb,eg,sub_add_sub_cancel]⟩)
    change Q a ∈ D
    rw [eq,expand_gen c,map_sum,map_sum]
    apply Submodule.sum_mem
    intro s _
    rw [map_smul,M.snap_gen,map_smul]
    exact D.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  have fin (U : Set E) : Module.Finite ℚ (z U) :=
    Module.Finite.of_injective (Submodule.inclusion (le U)) (Submodule.inclusion_injective _)
  have mono : Monotone z := by
    intro U V h
    apply Submodule.map_mono
    apply Submodule.span_mono
    rintro a ⟨ia,za⟩
    exact ⟨fun s hs t => ⟨(ia s hs t).1,h (ia s hs t).2⟩,za⟩
  have opt (Y : Set E) : ∃ T, IsOpen T ∧ Y ⊆ T ∧
      ∀ U, IsOpen U → Y ⊆ U → z T ≤ z U := by
    let P := fun j : ℕ => ∃ T, IsOpen T ∧ Y ⊆ T ∧ finrank ℚ (z T) = j
    have ex : ∃ j, P j := ⟨_,univ,isOpen_univ,subset_univ _,rfl⟩
    obtain ⟨T,ot,yt,eq⟩ := Nat.find_spec ex
    refine ⟨T,ot,yt,?_⟩
    intro U ou yu
    have l : z (T ∩ U) ≤ z T := mono inter_subset_left
    have r : finrank ℚ (z T) ≤ finrank ℚ (z (T ∩ U)) := by
      rw [eq]
      exact Nat.find_min' ex ⟨_,ot.inter ou,subset_inter yt yu,rfl⟩
    exact (Submodule.eq_of_le_of_finrank_le l r).ge.trans (mono inter_subset_right)
  choose T ot sub least using opt
  let P := fun j : ℕ => ∃ Y ⊆ X, SmallSupport n k Y ∧ finrank ℚ (z (T Y)) = j
  have empty : SmallSupport n k ∅ :=
    ⟨SupportProjective.projAlg_empty' n,0,fun _ _ h => (Set.notMem_empty _ h).elim⟩
  have upper (Y) := Submodule.finrank_mono (le (T Y))
  have p0 : P (finrank ℚ (z (T ∅))) := ⟨∅,empty_subset _,empty,rfl⟩
  obtain ⟨Z,zx,sz,eq⟩ := Nat.findGreatest_spec (upper ∅) p0
  refine ⟨Z,zx,sz,?_⟩
  intro Y yx sy U ou zu
  have p : P (finrank ℚ (z (T (Z ∪ Y)))) :=
    ⟨_,union_subset zx yx,SupportDimension.small_union sz sy,rfl⟩
  have r := Nat.le_findGreatest (upper (Z ∪ Y)) p
  rw [← eq] at r
  have l := least Z _ (ot (Z ∪ Y)) (subset_union_left.trans (sub _))
  refine ⟨T (Z ∪ Y),ot _,subset_union_right.trans (sub _),?_⟩
  exact (Submodule.eq_of_le_of_finrank_le l r).ge.trans (least Z U ou zu)
